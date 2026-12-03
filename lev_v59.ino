// ============================================================
//  ДЕТЕКТОР v59 | ESP32-C3 + AD8317
//  ПИНЫ — НЕ МЕНЯТЬ:
//   GPIO4 = вход AD8317   GPIO2 = кнопка   GPIO3 = зелёный LED
//   GPIO10 = красный LED  GPIO5 = пьезо    GPIO6 = вибро
//   GPIO8 = LED включения
//
//  БАЗА: v57 (финальная защита) + ТРИ ДОРАБОТКИ:
//   1. Жёсткий потолок: dVdtMax > 100 -> БЕЗУСЛОВНО не дрон,
//      в любой ветке, без баллов.
//   2. РАДАР-фильтр уточнён: режет только если сигнал НЕ растёт
//      (!rssiGrowing) и всплеск короче 5 с. Приближающийся дрон
//      сквозь фильтр проходит дальше в классификатор.
//   3. СЧЁТЧИК ЗАПОЛНЕННОСТИ: доля времени с d > 10 дБ за
//      последние 10 с. Дрон горит 50-90% времени, импульсная
//      помеха мелькает <30%. Ниже 25% -> помеха, от 35% -> +10,
//      от 50% -> +25 к score. В быстром пути нужен fill >= 50%,
//      в подтверждении — fill >= 35%.
//  Всё остальное из v57 сохранено без изменений.
// ============================================================

#include <math.h>
#include <string.h>
#include <esp_system.h>
#include <esp_timer.h>

// ---------------- КАЛИБРОВКА ----------------
const float V_BASE_MV = 1400.0;
const float P_BASE    = -36.8;
const float SLOPE     = 22.0;

// ---------------- ПОРОГИ ----------------
const float DB_HOLD  = 20.0;
const float DB_GONE  = 6.0;
const unsigned long MIN_BURST       = 300;
const unsigned long ALARM_SUSTAIN   = 2000;
const unsigned long BURST_LINK_MAX  = 3000;
const unsigned long TICK_DECISION   = 50;
const unsigned long LONG_PRESS_MS   = 5000;
const int DRONE_SCORE_MIN = 70;

// ---- пороги ФОРМЫ ----
const float CV_FLAT_MAX   = 0.06f;
const float DVDT_SPIKE    = 12.0f;
const float DVDT_HEAVY    = 3.0f;
const float DVDT_CEIL     = 100.0f;  // v59: жёсткий потолок

// ---- ЗАПОЛНЕННОСТЬ (v59) ----
#define FILL_WINDOW 200              // 200 тиков по 50 мс = 10 с
const int FILL_PCT_MIN      = 25;    // ниже 25% — помеха, отбой
const int FILL_PCT_BONUS    = 35;    // 35-49% — слабый бонус
const int FILL_PCT_STRONG   = 50;    // >=50% — сильный бонус
const int FILL_FAST_MIN     = 50;    // быстрый путь тревоги
const int FILL_CONFIRM_MIN  = 35;    // подтверждение дрона

// ---- анти-шлагбаум ----
const unsigned long GATE_MAX_PULSE = 150;
const unsigned long GATE_MIN_PAUSE = 3000;

// ---- двойное подтверждение ----
const unsigned long CONFIRM_MIN_GAP = 1000;
const unsigned long CONFIRM_MAX_GAP = 15000;
const int CONFIRM_REQUIRED = 2;

// ---- границы базы ----
const float BASE_MIN = 1100.0f;
const float BASE_MAX = 1900.0f;
const float BASE_SANITY = 150.0f;
const unsigned long FLAT_FLOOR_MS = 60000;

// ---- ЛОГИКА ПОЛЬЗОВАТЕЛЯ ----
const unsigned long HOLD_ALARM_AFTER_LOSS_MS = 120000;
const unsigned long BURST_NO_CONFIRM_MAX = 30000;

// ---- ПРОПОРЦИОНАЛЬНОЕ ОПОВЕЩЕНИЕ ----
const float NEAR_FAR_DB   = 30.0f;
const float NEAR_CLOSE_DB = 40.0f;
const float OVERLOAD_DB   = 45.0f;

// ---- БОЛЬШАЯ ЦЕЛЬ ----
const float BIG_DB_MIN        = 12.0f;
const float BIG_CV_MAX        = 0.10f;
const float BIG_DVDT_MAX      = 3.0f;
const float BIG_SPREAD_MIN    = 8.0f;
const unsigned long BIG_BURST_MIN = 3000;
const int BIG_SCORE_MIN       = 80;
const unsigned long BIG_CONFIRM_MAX_GAP = 5000;

// ---- РАДАР-ФИЛЬТР (v59) ----
const unsigned long RADAR_MAX_BURST = 5000;  // режем только всплески короче 5 с

// ---------------- ПИНЫ ----------------
#define PIN_ADC    4
#define PIN_BTN    2
#define PIN_LED_G  3
#define PIN_LED_R  10
#define PIN_BUZ    5
#define PIN_VIB    6
#define PIN_LED_ON 8

// ---------------- СОСТОЯНИЕ ----------------
float noiseFloor = V_BASE_MV;
float lastGoodBase = 0;
float mvF = -1.0;
float peakDb = 0.0;
float lastD = 0;
bool  baseDirty = false;

bool  burstActive = false;
unsigned long tBurstStart = 0, lastBurstLen = 0, tLastSignal = 0;

bool  mwFlag = false; int mwDips = 0;
float binMin = 1e9, binMax = -1e9; unsigned long tBinStart = 0;

bool  linkFlag = false; unsigned long tLink = 0;
unsigned long lastTick = 0, tLog = 0;
unsigned long sampleCount = 0, samplesAtLog = 0;
bool  alarmActive = false, muted = false, armed = false;

bool  alarmHolding = false;
unsigned long tLastDroneSeen = 0;
float lastAlarmD = 0;

bool  bigTargetFlag = false;
bool  bigAlarmActive = false;
unsigned long tBigLastSeen = 0;
int   bigConfirmCount = 0;
unsigned long tBigLastConfirm = 0;

bool  debState = false, btnDown = false, longPressFired = false;
unsigned long tDeb = 0, tBtnDown = 0;

// ---------- Мёртвая зона ----------
static unsigned long tDeadZone = 0;
static unsigned long tDeadZoneHigh = 0;

// ---------- Огибающая 1 мс ----------
#define ENV_LEN 512
float env[ENV_LEN];
int   envHead = 0;
unsigned long tEnvBin = 0;
float envSum = 0; int envN = 0;

// ---------- Заполненность (v59) ----------
uint8_t fillBuf[FILL_WINDOW];
int   fillIdx = 0;
int   fillSum = 0;
int   fillPct = 0;

// ---------- Результаты ----------
float sigPeriod = 0;
float cvFlat = 0;
float dVdtMax = 0;
int   droneScore = 0;
char  sigClass[32] = "-";
unsigned long tSig = 0;
float spreadDb = 0;

int   confirmCount = 0;
unsigned long tLastConfirm = 0;
float lastConfirmPeak = 0;
float prevConfirmCv = 0, prevConfirmDvdt = 0;
float rssiHistory[20]; int rssiIdx = 0; bool rssiGrowing = false;

int   lastCandidateScore = 0;

bool  recActive = false;
double recAcc = 0; int recN = 0;
unsigned long tRecStart = 0;

volatile uint32_t wdtTicks = 0;
void wdtIsr(void* arg) { wdtTicks++; if (wdtTicks >= 8) esp_restart(); }

float mvToDbm(float mv) { return P_BASE + (V_BASE_MV - mv) / SLOPE; }

float calibrateBase() {
  delay(300);
  double acc = 0; int n = 0;
  unsigned long t0 = millis();
  while (millis() - t0 < 5000) { acc += analogReadMilliVolts(PIN_ADC); n++; delayMicroseconds(200); }
  return constrain(acc / n, BASE_MIN, BASE_MAX);
}

void printResetReason() {
  esp_reset_reason_t rr = esp_reset_reason();
  Serial.print(">>> Причина перезапуска: ");
  switch (rr) {
    case ESP_RST_POWERON:  Serial.println("обычная подача питания"); break;
    case ESP_RST_SW:       Serial.println("перезапуск сторожевым таймером (код висел)"); break;
    case ESP_RST_BROWNOUT: Serial.println("ПРОСАДКА ПИТАНИЯ!"); break;
    case ESP_RST_PANIC:    Serial.println("падение прошивки!"); break;
    default:               Serial.println("прочее/неизвестно"); break;
  }
}

void allOff() {
  digitalWrite(PIN_LED_G, LOW);  digitalWrite(PIN_LED_R, LOW);
  digitalWrite(PIN_VIB, LOW);    digitalWrite(PIN_BUZ, LOW);
  digitalWrite(PIN_LED_ON, LOW);
}

void powerOff() {
  armed=false; alarmActive=false; alarmHolding=false; bigAlarmActive=false;
  burstActive=false; confirmCount=0; bigConfirmCount=0; bigTargetFlag=false;
  lastCandidateScore=0; tDeadZone=0; tDeadZoneHigh=0;
  allOff();
}

void applyOut(unsigned long now) {
  if (!armed) { allOff(); return; }

  if (bigAlarmActive) {
    bool together = ((now/250)%2) ? HIGH : LOW;
    digitalWrite(PIN_LED_G, together);
    digitalWrite(PIN_LED_R, together);
    digitalWrite(PIN_LED_ON, HIGH);
    if (muted) { digitalWrite(PIN_VIB, LOW); digitalWrite(PIN_BUZ, LOW); }
    else {
      bool pulse = ((now%200) < 100) ? HIGH : LOW;
      digitalWrite(PIN_VIB, pulse);
      digitalWrite(PIN_BUZ, pulse);
    }
    return;
  }

  digitalWrite(PIN_LED_G, (now/500)%2 ? HIGH:LOW);
  digitalWrite(PIN_LED_ON, HIGH);

  bool showDanger = alarmActive || alarmHolding;
  if (!showDanger) {
    digitalWrite(PIN_LED_R, LOW);
    digitalWrite(PIN_VIB, LOW);
    digitalWrite(PIN_BUZ, LOW);
    return;
  }

  float dd = lastAlarmD;
  int zone;
  if (dd > NEAR_CLOSE_DB) zone = 2;
  else if (dd > NEAR_FAR_DB) zone = 1;
  else zone = 0;

  bool rOn, vOn, bOn;
  if (zone == 2) {
    rOn = ((now/50)%2) ? HIGH : LOW;
    vOn = HIGH; bOn = HIGH;
  } else if (zone == 1) {
    rOn = ((now/250)%2) ? HIGH : LOW;
    vOn = ((now%500) < 100) ? HIGH : LOW;
    bOn = ((now%500) < 100) ? HIGH : LOW;
  } else {
    rOn = ((now/1000)%2) ? HIGH : LOW;
    vOn = ((now%2000) < 80) ? HIGH : LOW;
    bOn = ((now%2000) < 80) ? HIGH : LOW;
  }

  digitalWrite(PIN_LED_R, rOn);
  if (muted) { digitalWrite(PIN_VIB, LOW); digitalWrite(PIN_BUZ, LOW); }
  else       { digitalWrite(PIN_VIB, vOn); digitalWrite(PIN_BUZ, bOn); }
}

void envPush(float mv) {
  envSum += mv; envN++;
  unsigned long mu = micros();
  if (tEnvBin == 0) tEnvBin = mu;
  if (mu - tEnvBin >= 1000) {
    env[envHead % ENV_LEN] = envN ? envSum/envN : 0;
    envHead++; envSum=0; envN=0; tEnvBin += 1000;
  }
}

void updateRssi(float d) {
  rssiHistory[rssiIdx % 20] = d; rssiIdx++;
  if (rssiIdx >= 20) {
    float first=(rssiHistory[0]+rssiHistory[1]+rssiHistory[2])/3.0;
    float last =(rssiHistory[17]+rssiHistory[18]+rssiHistory[19])/3.0;
    rssiGrowing = (last > first + 3.0);
  }
}

void analyzeShape() {
  int n = (envHead < 300) ? envHead : 300;
  if (n < 60) { sigPeriod=0; cvFlat=0; dVdtMax=0; return; }
  static float w[300];
  for (int i=0;i<n;i++) w[i]=env[(envHead-n+i)%ENV_LEN];

  float mean=0; for(int i=0;i<n;i++) mean+=w[i]; mean/=n;
  float var=0; for(int i=0;i<n;i++){float e=w[i]-mean; var+=e*e;} var/=n;
  float sd=sqrtf(var);
  cvFlat = (fabsf(mean)>1.0) ? sd/fabsf(mean) : 0;

  dVdtMax=0; for(int i=1;i<n;i++){float s=fabsf(w[i]-w[i-1]); if(s>dVdtMax) dVdtMax=s;}

  // === v59.1: ЖЁСТКИЙ ПОТОЛОК — дальше 100 мВ/сэмпл дронов не бывает ===
  if (dVdtMax > DVDT_CEIL) {
    strcpy(sigClass,"ИМПУЛЬС/ПОМЕХА");
    droneScore=0;
    return;
  }

  static float x[300]; for(int i=0;i<n;i++) x[i]=w[i]-mean;
  float best=0; int bestLag=0;
  for(int lag=8;lag<=120 && lag<n-20;lag++){
    float c=0; for(int i=0;i+lag<n;i++) c+=x[i]*x[i+lag];
    if(c>best){best=c;bestLag=lag;}
  }
  float energy=0; for(int i=0;i<n;i++) energy+=x[i]*x[i];
  float purity=(energy>0)?best/energy:0;
  sigPeriod = (purity>0.25f)?(float)bestLag:0.0f;

  float mn=1e9,mx=-1e9; for(int i=0;i<n;i++){if(w[i]<mn)mn=w[i];if(w[i]>mx)mx=w[i];}
  spreadDb = (noiseFloor-mn)/SLOPE - (noiseFloor-mx)/SLOPE;

  droneScore=0; strcpy(sigClass,"НЕИЗВЕСТН"); bigTargetFlag=false;

  if (mwFlag && spreadDb < 15.0f && dVdtMax < 100.0f) {
      strcpy(sigClass,"МИКРОВОЛН"); droneScore=0; return;
  }

  unsigned long bl = burstActive ? (millis()-tBurstStart) : 0;
  if (bl >= BIG_BURST_MIN && cvFlat < BIG_CV_MAX && dVdtMax < BIG_DVDT_MAX
      && spreadDb > BIG_SPREAD_MIN && lastD > BIG_DB_MIN) {
    strcpy(sigClass,"БОЛЬШАЯ ЦЕЛЬ");
    bigTargetFlag = true;
    droneScore = BIG_SCORE_MIN;
    return;
  }

  if (cvFlat < CV_FLAT_MAX) {
    strcpy(sigClass,"FM/СПУТН(ровн)"); droneScore=0; return;
  }

  if (sigPeriod>=46 && sigPeriod<=54 && cvFlat<0.15f) {
    strcpy(sigClass,"ТВ(50Гц)"); droneScore=0; return;
  }

  if (sigPeriod>=96 && sigPeriod<=108) { strcpy(sigClass,"WI-FI"); droneScore=0; return; }
  if (sigPeriod>=3 && sigPeriod<=5 && spreadDb < 4.0f) { strcpy(sigClass,"ZIGBEE"); droneScore=0; return; }
  if (sigPeriod>=4 && sigPeriod<=6) { strcpy(sigClass,"GSM"); droneScore=0; return; }
  if (dVdtMax >= DVDT_SPIKE && spreadDb < 3.0f) { strcpy(sigClass,"BLE(FHSS)"); droneScore=0; return; }
  if (sigPeriod>=5 && sigPeriod<=10 && cvFlat>0.1f && cvFlat<0.3f && spreadDb>=3.0f && spreadDb<=8.0f) { strcpy(sigClass,"LTE/5G"); droneScore=0; return; }
  if (sigPeriod>=25 && sigPeriod<=35 && dVdtMax>=5.0f && dVdtMax<=10.0f) { strcpy(sigClass,"DMR"); droneScore=0; return; }

  // === v59.2: РАДАР режем ТОЛЬКО если сигнал стоит на месте ===
  // (не растёт) и всплеск ещё короткий (<5 с). Приближающийся
  // дрон даёт растущий RSSI — он проходит дальше в классификатор.
  if (dVdtMax > 20.0f && spreadDb > 15.0f
      && !rssiGrowing && bl > 0 && bl < RADAR_MAX_BURST) {
    strcpy(sigClass,"РАДАР"); droneScore=0; return;
  }
  if (bl > 0 && bl < GATE_MAX_PULSE && dVdtMax > 30.0f) { strcpy(sigClass,"ИМПУЛЬС"); droneScore=0; return; }
  if (sigPeriod>=20 && sigPeriod<=40 && cvFlat < 0.10f) { strcpy(sigClass,"БП(20-40мс)"); droneScore=0; return; }

  if (dVdtMax > 15.0f && sigPeriod == 0 && !rssiGrowing && spreadDb > 10.0f) {
    strcpy(sigClass,"ПОМЕХА/РАЦИЯ"); droneScore=0; return;
  }

  if (dVdtMax < DVDT_HEAVY && spreadDb < 6.0f) {
    strcpy(sigClass,"РЕЧЬ/СВЯЗЬ"); droneScore=10; return;
  }

  // === v59.3: ГЕЙТ ЗАПОЛНЕННОСТИ ===
  // Импульсная помеха мигает с дырами (заполненность <25%),
  // дрон горит почти непрерывно (50-90%). Физически помеха
  // не может "гореть" долго — этот признак не подделать.
  if (fillPct < FILL_PCT_MIN) {
    strcpy(sigClass,"ПОМЕХА(прерыв)");
    droneScore=0;
    return;
  }
  if (fillPct >= FILL_PCT_STRONG) droneScore += 25;
  else if (fillPct >= FILL_PCT_BONUS) droneScore += 10;

  bool videoCadence = (sigPeriod>=14 && sigPeriod<=60);
  bool fhssSpikes   = (dVdtMax >= DVDT_SPIKE);
  if (videoCadence) { strcpy(sigClass,"ДРОН(видео)"); droneScore+=40; }
  else if (fhssSpikes) { strcpy(sigClass,"ДРОН(FHSS)"); droneScore+=30; }

  if (burstActive) {
    if (bl>=2000) droneScore+=20;
    if (rssiGrowing) droneScore+=20;
    if (fhssSpikes) droneScore+=15;
    if (spreadDb>5.0f) droneScore+=10;
  }
  droneScore=constrain(droneScore,0,100);
}

bool isGateSignal(unsigned long burstLen, unsigned long pauseBefore) {
  return (burstLen<=GATE_MAX_PULSE && pauseBefore>=GATE_MIN_PAUSE);
}

void setup() {
  Serial.begin(115200);
  printResetReason();
  analogSetAttenuation(ADC_11db); analogReadResolution(12);
  pinMode(PIN_LED_G,OUTPUT);pinMode(PIN_LED_R,OUTPUT);pinMode(PIN_BUZ,OUTPUT);
  pinMode(PIN_VIB,OUTPUT);pinMode(PIN_LED_ON,OUTPUT);pinMode(PIN_BTN,INPUT_PULLUP);
  allOff(); delay(300);
  noiseFloor=calibrateBase(); mvF=noiseFloor; lastGoodBase=noiseFloor;

  memset(fillBuf, 0, sizeof(fillBuf)); fillIdx=0; fillSum=0; fillPct=0;

  esp_timer_create_args_t wdtArgs = {};
  wdtArgs.callback = &wdtIsr;
  wdtArgs.arg = NULL;
  wdtArgs.dispatch_method = ESP_TIMER_TASK;
  wdtArgs.name = "wdt";
  esp_timer_handle_t wdtH;
  esp_timer_create(&wdtArgs, &wdtH);
  esp_timer_start_periodic(wdtH, 1000000);

  Serial.print(">>> Старт v59. База: "); Serial.print((int)noiseFloor);
  Serial.print(" мВ ("); Serial.print(mvToDbm(noiseFloor),1);
  Serial.println(" дБм). v59: потолок dVdt + умный РАДАР + заполненность.");
  Serial.println(">>> Удержать 5 с = ОХРАНА");
}

void loop() {
  wdtTicks = 0;
  unsigned long now = millis();

  bool raw=(digitalRead(PIN_BTN)==LOW);
  if(raw!=debState){if(tDeb==0)tDeb=now; if(now-tDeb>=30){debState=raw;tDeb=0;}} else tDeb=0;
  if(debState&&!btnDown){btnDown=true;longPressFired=false;tBtnDown=now;}
  if(debState&&btnDown&&!longPressFired&&now-tBtnDown>=LONG_PRESS_MS){
    longPressFired=true;
    if(armed){powerOff();Serial.println(">>> ВЫКЛЮЧЕНО");}
    else{armed=true;muted=false;alarmActive=false;alarmHolding=false;bigAlarmActive=false;
         burstActive=false;confirmCount=0;bigConfirmCount=0;rssiIdx=0;lastCandidateScore=0;tDeadZone=0;tDeadZoneHigh=0;
         applyOut(now);Serial.println(">>> ОХРАНА ВКЛЮЧЕНА (v59)");}
  }
  if(!debState&&btnDown){btnDown=false;if(!longPressFired){muted=!muted;applyOut(now);
     Serial.println(muted?">>> ЗВУК/ВИБРО ОТКЛ":">>> ЗВУК/ВИБРО ВКЛ");}}

  float mvRaw=(float)analogReadMilliVolts(PIN_ADC);
  mvF=(mvF<0)?mvRaw:mvF*0.6+mvRaw*0.4;
  envPush(mvRaw); sampleCount++;
  float d=(noiseFloor-mvF)/SLOPE; float p=mvToDbm(mvF);
  lastD = d;

  applyOut(now);

  if(burstActive){
    if(mvRaw<binMin)binMin=mvRaw; if(mvRaw>binMax)binMax=mvRaw;
    if(now-tBinStart>=20){
      float level=noiseFloor-binMin, depth=binMax-binMin;
      if(level>60.0f&&depth>0.4f*level)mwDips++; else mwDips=0;
      if(mwDips>=3)mwFlag=true;
      binMin=1e9;binMax=-1e9;tBinStart=now;
    }
    if(now-tSig>=500){tSig=now;analyzeShape();}
  }

  if(now-lastTick>=TICK_DECISION){
    lastTick=now;

    // === v59.3: обновление счётчика заполненности (тик = 50 мс) ===
    int hot = (d > 10.0f) ? 1 : 0;
    fillSum += hot - fillBuf[fillIdx];
    fillBuf[fillIdx] = hot;
    fillIdx = (fillIdx + 1) % FILL_WINDOW;
    fillPct = (fillSum * 100) / FILL_WINDOW;

    if(d>DB_HOLD+2.0f)baseDirty=true;
    if(!alarmActive&&!alarmHolding&&!bigAlarmActive&&!burstActive&&d<2.0f)
      noiseFloor=noiseFloor*0.998f+mvF*0.002f;
    noiseFloor=constrain(noiseFloor,BASE_MIN,BASE_MAX);

    if(baseDirty && d<2.0f && !recActive && !burstActive
       && !alarmActive && !alarmHolding && !bigAlarmActive){
      recActive=true; recAcc=0; recN=0; tRecStart=now;
    }
    if(recActive){
      if(d>=2.0f){ recActive=false; }
      else {
        recAcc+=mvF; recN++;
        if(now-tRecStart>=2000){
          float nb=recAcc/recN;
          if(lastGoodBase==0 || fabsf(nb-lastGoodBase)<BASE_SANITY){
            noiseFloor=nb; lastGoodBase=nb; mvF=nb; baseDirty=false;
            Serial.print(">>> База перекалибрована: "); Serial.print((int)noiseFloor); Serial.println(" мВ");
          } else {
            Serial.println(">>> Перекалибровка ОТМЕНЕНА: уход >150 мВ.");
          }
          recActive=false;
        }
      }
    }

    unsigned long burstLen=burstActive?(now-tBurstStart):0;

    if(burstActive && !bigAlarmActive && !bigTargetFlag && !alarmActive && !alarmHolding && !mwFlag
       && (now-tBurstStart)>=FLAT_FLOOR_MS
       && cvFlat>0.0f && cvFlat<0.08f
       && fabsf(mvF-lastGoodBase)<BASE_SANITY){
      noiseFloor=mvF; lastGoodBase=mvF; baseDirty=false; burstActive=false;
      Serial.print(">>> 60 с ровного фона: база переустановлена на ");
      Serial.print((int)noiseFloor); Serial.println(" мВ");
    }

    if(!burstActive && !alarmActive && !alarmHolding && !bigAlarmActive
       && d>=2.0f && d<BIG_DB_MIN){
      if(tDeadZone==0) tDeadZone=now;
      if(now-tDeadZone>=60000){
        tDeadZone=0;
        noiseFloor=mvF; lastGoodBase=mvF; baseDirty=false; mvF=noiseFloor;
        Serial.print(">>> Мёртвая зона 60 с: база завышена, переустановлена на ");
        Serial.print((int)noiseFloor); Serial.println(" мВ");
      }
    } else tDeadZone=0;

    if(!burstActive && !alarmActive && !alarmHolding && !bigAlarmActive
       && d>=BIG_DB_MIN && d<20.0f && cvFlat < 0.06f){
      if(tDeadZoneHigh==0) tDeadZoneHigh=now;
      if(now-tDeadZoneHigh>=30000){
        tDeadZoneHigh=0;
        noiseFloor=mvF; lastGoodBase=mvF; baseDirty=false; mvF=noiseFloor;
        Serial.print(">>> Автокоррекция (12-20 дБ) 30 с: база переустановлена на ");
        Serial.print((int)noiseFloor); Serial.println(" мВ");
      }
    } else tDeadZoneHigh=0;

    if(burstActive && confirmCount==0 && bigConfirmCount==0
       && (now-tBurstStart)>=BURST_NO_CONFIRM_MAX
       && droneScore < DRONE_SCORE_MIN && !bigTargetFlag){
      Serial.print(">>> "); Serial.print(sigClass);
      Serial.print(" держится "); Serial.print((now-tBurstStart)/1000);
      Serial.println(" с без подтверждений — помеха, игнор");
      burstActive=false; confirmCount=0;
      lastCandidateScore=0;
      strcpy(sigClass,"-"); droneScore=0;
    }

    if(d>=BIG_DB_MIN && !burstActive){
      burstActive=true;tBurstStart=now;tSig=0;peakDb=0;
      mwFlag=false;mwDips=0;binMin=1e9;binMax=-1e9;tBinStart=now;rssiIdx=0;
    }
    if(burstActive){
      if(d>peakDb)peakDb=d; updateRssi(d);

      unsigned long bl_fast = now - tBurstStart;
      // v59: быстрый путь теперь требует fill >= 50%
      if(armed && !alarmActive && !bigAlarmActive && !alarmHolding
         && droneScore>=90 && rssiGrowing && bl_fast>=2000
         && dVdtMax < 100.0f && fillPct >= FILL_FAST_MIN && d < OVERLOAD_DB){
        alarmActive=true; alarmHolding=false;
        tLastSignal=now; tLastDroneSeen=now; lastAlarmD=d;
        lastCandidateScore=droneScore;
        bigConfirmCount=0;
        Serial.println(">>> ТРЕВОГА: ДРОН (быстрый путь, score>=90, fill>=50%)!");
      }

      if(armed && bigTargetFlag && !bigAlarmActive
         && (now-tBurstStart)>=BIG_BURST_MIN
         && (bigConfirmCount == 0 || (now-tBigLastConfirm >= CONFIRM_MIN_GAP)) ){
        bigConfirmCount++; tBigLastConfirm=now; tBigLastSeen=now;
        Serial.print(">>> БОЛЬШАЯ ЦЕЛЬ: подтв ");Serial.print(bigConfirmCount);
        Serial.print("/2 (внутри всплеска)");
        if (bigConfirmCount >= 2) {
          bigAlarmActive=true; alarmActive=false; alarmHolding=false;
          Serial.print(" -> ТРЕВОГА!");
        }
        Serial.println();
      }
    }
    else if(d<DB_GONE && burstActive){
      lastBurstLen=now-tBurstStart; burstActive=false;
      unsigned long pauseBefore=tBurstStart-tLastSignal;

      if(isGateSignal(lastBurstLen,pauseBefore)){
        Serial.println(">>> ШЛАГБАУМ — игнор"); confirmCount=0; lastCandidateScore=0;
      }
      else if(mwFlag || strcmp(sigClass,"МИКРОВОЛН")==0){Serial.println(">>> МИКРОВОЛН — игнор");confirmCount=0; lastCandidateScore=0;}
      else if(strcmp(sigClass,"FM/СПУТН(ровн)")==0){Serial.println(">>> FM/СПУТН — игнор");confirmCount=0; lastCandidateScore=0;}
      else if(strcmp(sigClass,"ТВ(50Гц)")==0){Serial.println(">>> ТВ — игнор");confirmCount=0; lastCandidateScore=0;}
      else if(strcmp(sigClass,"WI-FI")==0||strcmp(sigClass,"GSM")==0
              ||strcmp(sigClass,"ZIGBEE")==0||strcmp(sigClass,"BLE(FHSS)")==0
              ||strcmp(sigClass,"LTE/5G")==0||strcmp(sigClass,"DMR")==0
              ||strcmp(sigClass,"РАДАР")==0||strcmp(sigClass,"ИМПУЛЬС")==0
              ||strcmp(sigClass,"ИМПУЛЬС/ПОМЕХА")==0
              ||strcmp(sigClass,"ПОМЕХА(прерыв)")==0
              ||strcmp(sigClass,"БП(20-40мс)")==0||strcmp(sigClass,"ПОМЕХА/РАЦИЯ")==0){
        Serial.print(">>> ");Serial.print(sigClass);Serial.println(" — игнор");confirmCount=0; lastCandidateScore=0;}
      else if(strcmp(sigClass,"РЕЧЬ/СВЯЗЬ")==0){
        Serial.println(">>> СВЯЗЬ/РЕЧЬ — лог");
        if(armed&&!alarmActive&&!alarmHolding&&!bigAlarmActive
           &&lastBurstLen>=MIN_BURST&&lastBurstLen<=BURST_LINK_MAX){
          linkFlag=true;tLink=now;}
      }
      else if(strcmp(sigClass,"БОЛЬШАЯ ЦЕЛЬ")==0){
        if(armed && !bigAlarmActive && lastBurstLen>=BIG_BURST_MIN){
          if(bigConfirmCount==0
             ||(now-tBigLastConfirm>=CONFIRM_MIN_GAP && now-tBigLastConfirm<=BIG_CONFIRM_MAX_GAP)){
            bigConfirmCount++; tBigLastConfirm=now; tBigLastSeen=now;
            Serial.print(">>> БОЛЬШАЯ ЦЕЛЬ: подтв ");Serial.print(bigConfirmCount);
            Serial.print("/2 (конец всплеска)");
            if (bigConfirmCount >= 2) {
              bigAlarmActive=true; alarmActive=false; alarmHolding=false;
              Serial.print(" -> ТРЕВОГА!");
            }
            Serial.println();
          } else if(now-tBigLastConfirm>BIG_CONFIRM_MAX_GAP){
            bigConfirmCount=1; tBigLastConfirm=now; tBigLastSeen=now;
          }
        }
      }
      else {
        int savedScore = droneScore;
        bool qualify=(lastBurstLen>=MIN_BURST);
        if(alarmActive||alarmHolding)qualify=(lastBurstLen>=ALARM_SUSTAIN);
        if(qualify)tLastSignal=now;

        // v57: lastCandidateScore сохраняется только если dVdtMax < 100.
        // v59: + требование заполненности >= 35%.
        if(savedScore>=DRONE_SCORE_MIN && lastBurstLen>=2000
           && dVdtMax < 100.0f && fillPct >= FILL_CONFIRM_MIN){
          if(confirmCount==0||(now-tLastConfirm>=CONFIRM_MIN_GAP&&now-tLastConfirm<=CONFIRM_MAX_GAP)){
            bool stable = true;
            if(confirmCount==1){
              stable = (fabsf(cvFlat-prevConfirmCv)<0.05f)
                    && (fabsf(dVdtMax-prevConfirmDvdt)<5.0f);
            }
            if(!stable){
              Serial.println(">>> Форма нестабильна -> сброс");
              confirmCount=0; lastCandidateScore=0;
            } else {
              confirmCount++;tLastConfirm=now;lastConfirmPeak=peakDb;
              prevConfirmCv=cvFlat; prevConfirmDvdt=dVdtMax;
              lastCandidateScore = savedScore;
              Serial.print(">>> ПОДТВ ");Serial.print(confirmCount);Serial.print("/");
              Serial.print(CONFIRM_REQUIRED);Serial.print(" score=");Serial.print(savedScore);
              Serial.print(" CV=");Serial.print(cvFlat,3);Serial.print(" dVdt=");Serial.print(dVdtMax,1);
              Serial.print(" fill=");Serial.print(fillPct);Serial.println("%");
            }
          } else if(now-tLastConfirm>CONFIRM_MAX_GAP){
            confirmCount=1;tLastConfirm=now;
            prevConfirmCv=cvFlat; prevConfirmDvdt=dVdtMax;
            lastCandidateScore = savedScore;
            Serial.println(">>> Пауза >15 с, сброс");
          }
        }
      }
      strcpy(sigClass,"-");droneScore=0;sigPeriod=0;cvFlat=0;dVdtMax=0;bigTargetFlag=false;
    }

    if(armed && !alarmActive && !bigAlarmActive && confirmCount>=CONFIRM_REQUIRED
       && rssiGrowing && lastCandidateScore>=DRONE_SCORE_MIN
       && fillPct >= FILL_CONFIRM_MIN){
      alarmActive=true; alarmHolding=false;
      tLastSignal=now; tLastDroneSeen=now;
      lastAlarmD = d;
      bigConfirmCount=0;
      Serial.println(">>> ТРЕВОГА: ДРОН!");
    }

    if(armed && !bigAlarmActive && bigConfirmCount>=2){
      bigAlarmActive=true; alarmActive=false; alarmHolding=false;
      tBigLastSeen=now;
      Serial.println(">>> ТРЕВОГА: БОЛЬШАЯ ЦЕЛЬ!");
    }

    if(alarmActive && burstActive){
      tLastDroneSeen = now;
      lastAlarmD = d;
    }

    if(alarmActive && !burstActive && (now - tLastDroneSeen >= ALARM_SUSTAIN)){
      alarmActive=false; alarmHolding=true;
      Serial.println(">>> Сигнал пропал -> УДЕРЖАНИЕ 120 с");
    }

    if(alarmHolding && confirmCount>=CONFIRM_REQUIRED && lastCandidateScore>=DRONE_SCORE_MIN){
      alarmHolding=false; alarmActive=true;
      tLastDroneSeen=now; lastAlarmD = d;
      Serial.println(">>> НОВЫЙ ДРОН за время удержания -> 120 с обнулён");
    }

    if(alarmHolding && (now - tLastDroneSeen >= HOLD_ALARM_AFTER_LOSS_MS)){
      alarmHolding=false; confirmCount=0;
      lastCandidateScore=0;
      Serial.println(">>> 120 с тишины -> тревога снята.");
    }

    if(bigAlarmActive && burstActive){
      tBigLastSeen = now;
    }
    if(bigAlarmActive && !burstActive
       && (now - tBigLastSeen >= HOLD_ALARM_AFTER_LOSS_MS)){
      bigAlarmActive=false; bigConfirmCount=0;
      Serial.println(">>> БОЛЬШАЯ ЦЕЛЬ: 120 с тишины -> снята.");
    }

    if(linkFlag&&now-tLink>=3000)linkFlag=false;

    if(now-tLog>=1000){
      tLog=now;
      unsigned long rate=sampleCount-samplesAtLog;samplesAtLog=sampleCount;
      Serial.print(now/60000);Serial.print(":");
      if((now/1000)%60<10)Serial.print("0");
      Serial.print((now/1000)%60);
      Serial.print(" -> ");Serial.print(armed?"ОХРАНА":"ВЫКЛ");
      Serial.print(muted?"[MUTE]":"");
      Serial.print(" Ур=");Serial.print((int)mvF);
      Serial.print(" мВ(");Serial.print(p,1);Serial.print(" дБм)");
      Serial.print(" d=");Serial.print(d,1);
      Serial.print(" пик=");Serial.print(peakDb,1);
      Serial.print(" | ");Serial.print(sigClass);
      Serial.print(" CV=");Serial.print(cvFlat,3);
      Serial.print(" dVdt=");Serial.print(dVdtMax,1);
      Serial.print(" пер=");Serial.print(sigPeriod,1);
      Serial.print(" разбр=");Serial.print(spreadDb,1);
      Serial.print(" score=");Serial.print(droneScore);
      Serial.print(" lastScore=");Serial.print(lastCandidateScore);
      Serial.print(" подтв=");Serial.print(confirmCount);
      Serial.print(" fill=");Serial.print(fillPct);Serial.print("%");
      if(bigConfirmCount>0){Serial.print(" БЦподтв=");Serial.print(bigConfirmCount);}
      Serial.print(" RSSI=");Serial.print(rssiGrowing?"РАСТ":"СТОИТ");
      Serial.print(" база=");Serial.print((int)noiseFloor);
      if(baseDirty)Serial.print(" [БУРЯ]");
      Serial.print(" опрос=");Serial.print(rate);Serial.print("/с");
      if(alarmActive)Serial.print(" | ТРЕВОГА");
      else if(alarmHolding){
        unsigned long left=(HOLD_ALARM_AFTER_LOSS_MS-(now-tLastDroneSeen))/1000;
        Serial.print(" | УДЕРЖ ");Serial.print(left);Serial.print("с");
      }
      else if(bigAlarmActive)Serial.print(" | БОЛЬШАЯ ЦЕЛЬ");
      Serial.println();
    }
  }
}

import ElectroLean
/-!
# Diodes and transistors

Every specification lists operating modes, and one circuit has to satisfy all of them, for every
device that meets its datasheet contract.
-/
namespace Examples
open ElectroLean

def shelf : PowerKit := PowerKit.standard

/-! ## An indicator LED on a 3.3 V microcontroller pin -/

/-- Lit when the pin is high, dark when it is low, and within what the pin can deliver. -/
def ledOnPin : PowerSpec where
  modes := [
    { name := "high", source := q[3.1 V .. 3.5 V], sourceZ := q[10 Ω .. 50 Ω],
      iin := some q[2 mA .. 8 mA] },
    { name := "low", source := q[0 V .. 0.4 V], sourceZ := q[10 Ω .. 50 Ω],
      iin := some q[0 A .. 20 uA] }]

def ledOnPinImpl : PowerImpl ledOnPin := by
  synth (kit := { shelf with clamps := [.redLed] }) (size := 2)
/-- info: in ─ series 270Ω ─ shunt diode (1.4–2.4V) ─ out -/
#guard_msgs in #eval ledOnPinImpl
/--
info: high: vout ∈ [1.4V, 2.4V], iin ∈ [2.169mA, 7.573mA]
low: vout ∈ [0V, 400mV], iin ∈ [0A, 10uA]
-/
#guard_msgs in #eval IO.println (ledOnPinImpl.1.regionsIn ledOnPin)

/-! ## A 5 V supply from a car battery -/

/-- A few milliamps for a sensor, from a nominal 12 V. -/
def sensorSupply : PowerSpec where
  modes := [{ name := "run", source := q[9 V .. 15 V], load := q[0 A .. 5 mA],
              vout := some q[4.5 V .. 5.7 V], iin := some q[0 A .. 30 mA] }]
def sensorSupplyImpl : PowerImpl sensorSupply := by
  synth (kit := shelf.withZeners) (size := 2)
/-- info: in ─ series 470Ω ─ shunt diode (4.6–5.6V) ─ out -/
#guard_msgs in #eval sensorSupplyImpl

/-- 80 mA for a microcontroller and its radio, with at most 25 mA through the reference. -/
def radioSupply : PowerSpec where
  modes := [{ name := "run", source := q[9 V .. 15 V], supply := q[9 V .. 15 V],
              load := q[1 mA .. 80 mA], vout := some q[4 V .. 5.8 V], iin := some q[0 A .. 25 mA] }]
/-- No Zener circuit from this kit can do it (`zener_alone_cannot`), so the synthesizer adds a
transistor, and moves to a higher Zener voltage to make up for the base–emitter drop. At 15 V the
transistor gives off 0.88 W: small ones, and even a BD139 without a heatsink, would burn
(`smallRadio_burns` in `Ratings`). -/
def radioSupplyImpl : PowerImpl radioSupply := by
  synth (kit := { shelf.withZeners with bjts := [.generic, .power, .powerOnHeatsink] }) (size := 3)
/--
info: in ─ series 470Ω ─ shunt diode (5.1–6.1V) ─ NPN follower (β ≥ 25) ─ out
-/
#guard_msgs in #eval radioSupplyImpl
example : radioSupplyImpl.1.getLast? = some (.follower .powerOnHeatsink) := by decide +kernel

/-! ## Logic: 3.3 V in, 5 V out -/

def low3v3 : Range .voltage := q[0 V .. 0.4 V]
def high3v3 : Range .voltage := q[2.9 V .. 3.5 V]
def low5v : Range .voltage := q[0 V .. 0.4 V]
def high5v : Range .voltage := q[4 V .. 5.25 V]

def logicMode (name : String) (i o : Range .voltage) : Mode :=
  { name, source := i, supply := q[4.75 V .. 5.25 V], vout := some o, iin := some q[0 A .. 1 mA] }

def inverter : PowerSpec where
  modes := [logicMode "low" low3v3 high5v, logicMode "high" high3v3 low5v]
def npnInverter : PowerImpl inverter := by synth (kit := { shelf with bjts := [.generic] }) (size := 2)
def nmosInverter : PowerImpl inverter := by synth (kit := { shelf with mosfets := [.logic] }) (size := 2)
/-- info: in ─ series 4.7kΩ ─ NPN switch (β ≥ 30, Rc 1kΩ) ─ out -/
#guard_msgs in #eval npnInverter
/-- info: in ─ NMOS switch (on at 2.5V, Rd 1kΩ) ─ out -/
#guard_msgs in #eval nmosInverter

/-- A classic mistake: this works on the bench with a typical β of 200, and fails with a transistor
at the bottom of the datasheet range. -/
def typicalBeta : Circuit :=
  [.series ⟨47000, 1/100, some (1/4)⟩, .npnInv .generic ⟨1000, 1/100, some (1/4)⟩]
theorem typicalBeta_fails : ¬ PowerMeets typicalBeta inverter :=
  refutesPower_sound (by decide +kernel)

def levelShifter : PowerSpec where
  modes := [logicMode "low" low3v3 low5v, logicMode "high" high3v3 high5v]
def levelShifterImpl : PowerImpl levelShifter := by
  synth (kit := { shelf with mosfets := [.logic] }) (size := 3)
/--
info: in ─ NMOS switch (on at 2.5V, Rd 1kΩ) ─ NMOS switch (on at 2.5V, Rd 1kΩ) ─ out
-/
#guard_msgs in #eval levelShifterImpl

/-! ## Protecting an analog input -/

/-- Accurate to 50 mV in normal use; survives 24 V on the wire. -/
def protectedInput : PowerSpec where
  modes := [
    { name := "zero", source := q[0 V], vout := some q[0 V .. 50 mV] },
    { name := "full scale", source := q[2.5 V], vout := some q[2.45 V .. 2.55 V] },
    { name := "fault", source := q[20 V .. 24 V], vout := some q[0 V .. 6 V],
      iin := some q[0 A .. 10 mA] }]
def protectedInputImpl : PowerImpl protectedInput := by
  synth (kit := { shelf with clamps := [.zener5v1, .clamp5v1] }) (size := 2)
/-- info: in ─ series 2.2kΩ ─ shunt diode (3–5.6V) ─ out -/
#guard_msgs in #eval protectedInputImpl

end Examples

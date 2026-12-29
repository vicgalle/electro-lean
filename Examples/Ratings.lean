import Examples.Power
/-!
# Circuits that work, until they burn

A `PowerSpec` also asks that no part exceeds its ratings, in any mode, for any tolerance and any
device within its contract. So a circuit that would destroy a part does not have the type.
-/
namespace Examples
open ElectroLean

/-! ## The right values in the wrong size -/

/-- 360 Ω and a 5.1 V Zener, with a resistor that takes `w` watts. -/
def tightSupply (w : Rat) : Circuit := [.series ⟨360, 1/100, some w⟩, .shuntD .zener5v1]

/-- Electrically this is a fine sensor supply. -/
theorem tightSupply_works : PowerMeets (tightSupply 1) sensorSupply :=
  checkPower_sound (by decide +kernel)
/-- The same values with a quarter-watt resistor: at 15 V it would have to take 0.3 W. -/
theorem tightSupply_burns : ¬ PowerMeets (tightSupply (1/4)) sensorSupply :=
  refutesPower_sound (by decide +kernel)
/--
info: run:
  series 360Ω: 303.479mW of 250mW (122%) !
  shunt diode (4.6–5.6V): 163.412mW of 340mW (49%), 29.181mA of 90mA (33%)
-/
#guard_msgs in #eval IO.println ((tightSupply (1/4)).stressIn sensorSupply)

/-- What the synthesizer chose instead is fine, but only just. -/
example : sensorSupplyImpl.1 = [.series ⟨470, 1/100, some (1/4)⟩, .shuntD .zener5v1] := by
  decide +kernel
/--
info: run:
  series 470Ω: 232.452mW of 250mW (93%)
  shunt diode (4.6–5.6V): 125.167mW of 340mW (37%), 22.351mA of 90mA (25%)
-/
#guard_msgs in #eval IO.println (sensorSupplyImpl.1.stressIn sensorSupply)

/-- Careful designers use at most half of each rating. -/
def derated : PowerSpec := { sensorSupply with maxStress := 1/2 }
example : ¬ PowerMeets sensorSupplyImpl.1 derated := refutesPower_sound (by decide +kernel)
def deratedImpl : PowerImpl derated := by
  synth (kit := shelf.withZeners.withPowerResistors 1) (size := 2)
/--
info: run:
  series 680Ω: 167.43mW of 1W (17%)
  shunt diode (4.6–5.6V): 90.155mW of 340mW (27%), 16.099mA of 90mA (18%)
-/
#guard_msgs in #eval IO.println (deratedImpl.1.stressIn derated)

/-- A part of unknown rating never passes. -/
example : ¬ PowerMeets [.series ⟨470, 1/100, none⟩, .shuntD .zener5v1] sensorSupply :=
  refutesPower_sound (by decide +kernel)

/-! ## The 80 mA regulator -/

/-- What `synth` used to find when it did not look at ratings, with a transistor of choice. -/
def radioWith (q : Bjt) : Circuit := [.series ⟨1000, 1/100, some (1/4)⟩, .shuntD .zener5v6, .follower q]

/-- All voltages and currents are right, and the transistor burns. -/
theorem smallRadio_burns : ¬ PowerMeets (radioWith .generic) radioSupply :=
  refutesPower_sound (by decide +kernel)
/--
info: run:
  series 1kΩ: 99mW of 250mW (40%)
  shunt diode (5.1–6.1V): 60.988mW of 340mW (18%), 9.998mA of 80mA (13%)
  NPN follower (β ≥ 30): 872mW of 400mW (218%) !, 10.9V of 40V (28%), 80mA of 100mA (80%)
-/
#guard_msgs in #eval IO.println ((radioWith .generic).stressIn radioSupply)

/-- What it finds now: a larger transistor on a heatsink, and more base current for its lower gain. -/
def bigRadioReport : String := radioSupplyImpl.1.stressIn radioSupply
/--
info: run:
  series 470Ω: 210.638mW of 250mW (85%)
  shunt diode (5.1–6.1V): 129.763mW of 340mW (39%), 21.273mA of 80mA (27%)
  NPN follower (β ≥ 25): 879.879mW of 2.5W (36%), 11V of 60V (19%), 80mA of 500mA (16%)
-/
#guard_msgs in #eval IO.println bigRadioReport

/-- The heatsink is not a luxury. -/
theorem noHeatsink_burns :
    ¬ PowerMeets [.series ⟨470, 1/100, some (1/4)⟩, .shuntD .zener5v6, .follower .power] radioSupply :=
  refutesPower_sound (by decide +kernel)

/-! ## Specifications that would promise too little

The output of this supply could be negative: an LED may drop 1.4 V or 2.4 V, and 1.6 V go in. The
guarantees are about non-negative outputs, so a mode with a load has to ask for a positive one. -/

def weakSupply (vout : Option (Range .voltage)) : PowerSpec where
  modes := [{ source := q[1.6 V .. 1.6 V], load := q[5 mA .. 5 mA], vout := vout }]
example : checkPower [.seriesD .redLed] (weakSupply none) = false := by decide +kernel
example : checkPower [.seriesD .redLed] (weakSupply (some q[0 V .. 1 V])) = false := by decide +kernel
example : checkPower [.seriesD .redLed] (weakSupply (some q[0.1 V .. 1 V])) = false := by decide +kernel

/-! ## Jump start

A truck starts the car with its 24 V battery. The sensor supply has to survive that. -/

def jumpStart : Mode :=
  { name := "jump start", source := q[20 V .. 24 V], load := q[0 A .. 5 mA], vout := some q[4.5 V .. 5.7 V] }
def carSupply : PowerSpec where
  modes := sensorSupply.modes ++ [jumpStart]

/-- The sensor supply from above does not. -/
theorem sensorSupply_not_jumpable : ¬ PowerMeets sensorSupplyImpl.1 carSupply :=
  refutesPower_sound (by decide +kernel)

/-! No other quarter-watt resistor helps: see `quarter_watt_cannot` in `RatingLimits`. -/

def carSupplyImpl : PowerImpl carSupply := by
  synth (kit := shelf.withZeners.withPowerResistors 1) (size := 2)
/--
info: run:
  series 680Ω: 167.43mW of 1W (17%)
  shunt diode (4.6–5.6V): 90.155mW of 340mW (27%), 16.099mA of 90mA (18%)
jump start:
  series 680Ω: 582.601mW of 1W (59%)
  shunt diode (4.6–5.6V): 168.173mW of 340mW (50%), 30.031mA of 90mA (34%)
-/
#guard_msgs in #eval IO.println (carSupplyImpl.1.stressIn carSupply)

/-- A resistor that can take the heat is not enough if it lets too much through: here the Zener is
driven beyond the 90 mA up to which its datasheet promises anything. -/
theorem zener_overdriven : ¬ PowerMeets [.series ⟨100, 5/100, some 5⟩, .shuntD .zener5v1] carSupply :=
  refutesPower_sound (by decide +kernel)

/-- The radio supply, jump start included. -/
def carRadio : PowerSpec where
  modes := radioSupply.modes ++ [
    { name := "jump start", source := q[20 V .. 24 V], supply := q[20 V .. 24 V],
      load := q[1 mA .. 80 mA], vout := some q[4 V .. 5.8 V] }]
def carRadioImpl : PowerImpl carRadio := by
  synth (kit := { shelf.withZeners.withPowerResistors 1 with bjts := [.powerOnHeatsink] }) (size := 3)
/--
info: run:
  series 820Ω: 125.815mW of 1W (13%)
  shunt diode (5.1–6.1V): 77.498mW of 340mW (23%), 12.705mA of 80mA (16%)
  NPN follower (β ≥ 25): 879.879mW of 2.5W (36%), 11V of 60V (19%), 80mA of 500mA (16%)
jump start:
  series 820Ω: 458.549mW of 1W (46%)
  shunt diode (5.1–6.1V): 147.973mW of 340mW (44%), 24.258mA of 80mA (31%)
  NPN follower (β ≥ 25): 1.597W of 2.5W (64%), 20V of 60V (34%), 80mA of 500mA (16%)
-/
#guard_msgs in #eval IO.println (carRadioImpl.1.stressIn carRadio)

end Examples

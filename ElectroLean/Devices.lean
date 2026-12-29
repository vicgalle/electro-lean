import ElectroLean.Circuit
import ElectroLean.PowerSynth
/-!
# Some device contracts

Rounded outwards from typical datasheets, for 0–70 °C. Check them against the datasheet of the part
you buy: the theorems are only as good as these numbers.

`pMax` is what the part can dissipate continuously at 70 °C ambient, no heatsink. That is well below
the headline figure, which is for 25 °C: about `(Tj - 70 °C) / RθJA`.
-/
namespace ElectroLean

namespace Diode
/-- Silicon signal diode, like the 1N4148, up to 10 mA. 500 mW at 25 °C, 350 mW at 70 °C ambient. -/
def signal : Diode := ⟨0.3, 1, 1/100000, 1/100, 35/100⟩
/-- 1 A silicon rectifier, like the 1N4001. 1.5 W at 70 °C ambient, no heatsink. -/
def rectifier : Diode := ⟨0.35, 1.1, 1/20000, 1, 3/2⟩
/-- 1 A Schottky rectifier, like the 1N5819. Leaky, but it drops little.
600 mW at 70 °C ambient, no heatsink. -/
def schottky : Diode := ⟨0.1, 0.6, 1/1000, 1, 6/10⟩
/-- Red LED. 40 mW at 70 °C ambient, which allows less than the 30 mA it takes at 25 °C. -/
def redLed : Diode := ⟨1.4, 2.4, 1/100000, 3/100, 4/100⟩
/-- White LED. 50 mW at 70 °C ambient. -/
def whiteLed : Diode := ⟨2.4, 3.6, 1/100000, 3/100, 5/100⟩
/-- "500 mW" Zener diodes (E24 voltage, 5 %) used in reverse, regulating from 1 mA up. 340 mW at
70 °C ambient, no heatsink. -/
def zener3v3 : Diode := ⟨2.5, 3.7, 1/1000, 1/10, 34/100⟩
def zener5v1 : Diode := ⟨4.6, 5.6, 1/1000, 9/100, 34/100⟩
def zener5v6 : Diode := ⟨5.1, 6.1, 1/1000, 8/100, 34/100⟩
/-- The 5.1 V part again, with a contract about its leakage rather than its regulation. A part has many
types; which one is useful depends on the job. -/
def clamp5v1 : Diode := ⟨3, 5.6, 1/100000, 9/100, 34/100⟩
def zener12 : Diode := ⟨11.2, 12.9, 1/1000, 3/100, 34/100⟩
end Diode

namespace Bjt
/-- General-purpose NPN, like the 2N3904, up to 100 mA. 625 mW at 25 °C, 400 mW at 70 °C ambient, no
heatsink. -/
def generic : Bjt := ⟨0.45, 1, 30, 500, 0.4, 1/1000000, 1/2000, 1/10, 40, 4/10⟩
/-- Medium-power NPN, like the BD139, up to 500 mA. 1.25 W at 25 °C, 800 mW at 70 °C ambient, no
heatsink. -/
def power : Bjt := ⟨0.4, 1.1, 25, 250, 0.6, 1/500000, 1/2000, 1/2, 60, 8/10⟩
/-- The same part on a 20 °C/W heatsink: 2.5 W at 70 °C ambient. -/
def powerOnHeatsink : Bjt := { power with pMax := 5/2 }
end Bjt

namespace Mosfet
/-- Small logic-level switch, like the BSS138, driven from 2.5 V up. 360 mW at 25 °C, 230 mW at
70 °C ambient, no heatsink. -/
def logic : Mosfet := ⟨0.7, 2.5, 10, 1/4000, 2/10, 12, 50, 23/100⟩
end Mosfet

def PowerKit.withSwitches (k : PowerKit) : PowerKit :=
  { k with bjts := k.bjts ++ [Bjt.generic], mosfets := k.mosfets ++ [Mosfet.logic] }
def PowerKit.withZeners (k : PowerKit) : PowerKit :=
  { k with clamps := k.clamps ++ [Diode.zener3v3, Diode.zener5v1, Diode.zener5v6, Diode.zener12] }

end ElectroLean

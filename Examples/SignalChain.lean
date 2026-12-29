import ElectroLean
/-! # Mixed DC / AC specifications -/
namespace Examples
open ElectroLean

/-- Sensor (0–100 mV, up to 1 kΩ) to ADC: gain 33, flat to 100 Hz, less than a gain of 2 from
20 kHz to 1 MHz, and an output strong enough for the ADC. Holds for all tolerances, for all source
impedances, and at *every* frequency in the bands. -/
def sensorFrontEnd : Spec where
  source  := q[0 V .. 100 mV]
  sourceZ := q[0 Ω .. 1 kΩ]
  supply  := some q[-1 V .. 5 V]
  gain    := some q[33 x ± 5 %]
  zoutMax := some q[1 kΩ]
  bands   := [⟨q[0 Hz .. 100 Hz], q[30 x .. 36 x]⟩, ⟨q[20 kHz .. 1 MHz], q[0 x .. 2 x]⟩]

def sensorFrontEndImpl : Impl sensorFrontEnd := by synth
/-- info: in ─ non-inverting amp (Rf 360kΩ, Rg 11kΩ) ─ series 910Ω ─ shunt 220nF ─ out -/
#guard_msgs in #eval sensorFrontEndImpl

/-- An audio-band low-pass that no single RC can provide: at most 2 % leakage above 20 kHz. -/
def steepLowPass : Spec where
  source  := q[-1 V .. 1 V]
  sourceZ := q[0 Ω .. 50 Ω]
  gain    := some q[0.95 x .. 1.05 x]
  zoutMax := some q[1 kΩ]
  bands   := [⟨q[0 Hz .. 1 kHz], q[0.7 x .. 1.05 x]⟩, ⟨q[20 kHz .. 1 MHz], q[0 x .. 0.02 x]⟩]

def steepLowPassImpl : Impl steepLowPass := by synth
/-- info: in ─ series 330Ω ─ shunt 220nF ─ series 470Ω ─ shunt 100nF ─ out -/
#guard_msgs in #eval steepLowPassImpl

end Examples

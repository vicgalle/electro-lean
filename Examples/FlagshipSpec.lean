import ElectroLean.Spec
/-! # A demanding low-pass filter: 50 Ω terminations, 86 dB down at three times the band edge -/
namespace Examples
open ElectroLean

def flagship : Spec where
  source  := q[0 V .. 1 V]
  sourceZ := q[49 Ω .. 51 Ω]
  load    := some q[45 Ω .. 55 Ω]
  bands   := [⟨q[0 Hz .. 1 MHz], q[0.42 x .. 0.53 x]⟩,
              ⟨q[3 MHz .. 10 MHz], q[0 x .. 0.000048 x]⟩]

end Examples

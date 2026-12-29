import ElectroLean
/-! # Mistakes that are caught at compile time -/
namespace Examples
open ElectroLean

/-! Wrong dimension: a capacitance is not a resistance. -/
/--
error: Type mismatch
  { si := 10 / 1000000000 }
has type
  Q Dim.capacitance
but is expected to have type
  Resistance
-/
#guard_msgs in example : Resistance := q[10 nF]

/-! Ohm's law is dimensionally checked. -/
example : Voltage := q[2 mA] * q[3 kΩ]
example : Resistance := q[3 V] / q[2 mA]
/-- error: unknown unit 'furlongs' -/
#guard_msgs in example : Voltage := q[3 furlongs]

/-! A design that is right for nominal values but not for its tolerances is rejected. -/
def out33 : Spec where
  source := q[5 V]
  vout   := some q[3.3 V ± 1 %]
def nominallyFine (tol : Rat) : Circuit := [.series ⟨10000, tol, none⟩, .shunt ⟨19400, tol, none⟩]
example : check (nominallyFine 0) out33 = true := by decide +kernel
example : check (nominallyFine (1/1000)) out33 = true := by decide +kernel
example : check (nominallyFine (5/100)) out33 = false := by decide +kernel

/-! Asking for gain without power. -/
def freeGain : Spec where
  source := q[1 V ± 1 %]
  gain   := some q[10 x ± 5 %]
/--
error: no circuit with at most 3 stages from this kit has type
  freeGain
Every non-redundant sketch was refuted (15 sketches, 15 nodes).
-/
#guard_msgs in def x : Impl freeGain := by synth (size := 3)

/-! An amplifier that would clip: 1 V times 10 does not fit under a 5 V supply. -/
def clips : Spec where
  source := q[0 V .. 1 V]
  supply := some q[-1 V .. 5 V]
  gain   := some q[10 x ± 5 %]
example : check [.noninv ⟨90000, 1/100, none⟩ ⟨10000, 1/100, none⟩] clips = false := by decide +kernel
example : check [.noninv ⟨90000, 1/100, none⟩ ⟨10000, 1/100, none⟩]
    { clips with supply := some q[-1 V .. 12 V] } = true := by decide +kernel

end Examples

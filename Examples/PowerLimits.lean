import Examples.Power
/-! # What diodes and resistors cannot do

Theorems about all circuits of a given size, proved by refuting every sketch in the kernel. -/
namespace Examples
open ElectroLean

/-- A white LED will not do: one with the greatest forward voltage its datasheet allows stays dark. -/
theorem white_led_needs_more_than_3v3 : ∀ c : Circuit, c.length ≤ 2 →
    c.UsesP { shelf with clamps := [.whiteLed] } → ¬ PowerMeets c ledOnPin := by synth_refute

/-- Neither will resistors alone: the two modes ask for something nonlinear. A larger kit makes a
stronger theorem, so this one is a corollary. -/
theorem resistors_are_not_leds : ∀ c : Circuit, c.length ≤ 2 → c.UsesP shelf →
    ¬ PowerMeets c ledOnPin := fun c hn hc => white_led_needs_more_than_3v3 c hn fun s hs => by
  have h := hc s hs
  cases s <;> simp_all [Stage.UsesP, shelf, PowerKit.standard, PowerKit.resistors]

end Examples

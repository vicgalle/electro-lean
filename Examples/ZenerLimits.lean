import Examples.Power
/-! # Why the 80 mA supply needs a transistor -/
namespace Examples
open ElectroLean

/-- Whatever the resistor and the Zener, no circuit with at most two stages will do. -/
theorem zener_alone_cannot : ∀ c : Circuit, c.length ≤ 2 → c.UsesP shelf.withZeners →
    ¬ PowerMeets c radioSupply := by synth_refute

end Examples

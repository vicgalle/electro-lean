import ElectroLean
/-! # Uninhabited types: proofs that a circuit does not exist -/
namespace Examples
open ElectroLean

/-- 3.3 V up to 5 V, with no power supply. -/
def passiveBoost : Spec where
  source := q[3.3 V ± 1 %]
  vout   := some q[5 V ± 5 %]

/-- No circuit in this language does this, whatever its size or parts. -/
theorem no_passiveBoost : Impl passiveBoost → False :=
  passive_cannot_boost rfl rfl (by decide +kernel) (by decide +kernel)

/-- 2 % accuracy … -/
def accurate33 : Spec where
  source := q[5 V ± 1 %]
  vout   := some q[3.3 V ± 2 %]

/-- … is out of reach of the hobby kit (5 % resistors): all circuits of up to two stages are
excluded, by a refutation that the kernel replays. -/
theorem hobby_cannot : ∀ c : Circuit, c.length ≤ 2 → c.Uses Kit.hobby → ¬ Meets c accurate33 := by
  synth_refute

/-- 0.1 % resistors do it. -/
def accurate33Impl : Impl accurate33 := by synth (kit := Kit.precision) (size := 2)
/-- info: in ─ series 10kΩ ─ shunt 19.1kΩ ─ out -/
#guard_msgs in #eval accurate33Impl

end Examples

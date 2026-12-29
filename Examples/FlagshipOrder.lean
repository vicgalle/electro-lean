import ElectroLean.Order
import Examples.Filters
import Examples.FlagshipSpec
/-! # The flagship filter needs seven stages, whatever the parts -/
namespace Examples
open ElectroLean

/-- Where a sixth-order filter gets closest: 10 kHz, then the peaks and dips of its best response. -/
theorem flagship_order : orderRefute flagship 6 q[3 MHz] [q[0.01 MHz], q[0.1 MHz], q[0.45 MHz],
    q[0.69 MHz], q[0.86 MHz], q[0.96 MHz], q[1 MHz]] = true := by decide +kernel

/-- No circuit with at most six stages meets the specification, even with ideal parts of any value. -/
theorem flagship_needs_seven_stages : ∀ c : Circuit, c.length ≤ 6 → ¬ Meets c flagship :=
  fun _ hc => orderRefute_sound flagship_order (.inl hc)

/-- Nor does any circuit with at most five capacitors and inductors, however many resistors it has. -/
theorem flagship_needs_six_reactances : ∀ c : Circuit, c.order ≤ 5 → ¬ Meets c flagship :=
  fun _ hc => orderRefute_sound flagship_order (.inr (Nat.lt_succ_of_le hc))

/-! The same argument shows that both halves of the loudspeaker crossover are as small as possible. -/

theorem woofer_needs_two_stages : ∀ c : Circuit, c.length ≤ 1 → ¬ Meets c woofer :=
  fun _ hc => orderRefute_sound (f := q[10 kHz]) (fs := [q[20 Hz], q[1.5 kHz]])
    (by decide +kernel) (.inl hc)

theorem tweeter_needs_two_stages : ∀ c : Circuit, c.length ≤ 1 → ¬ Meets c tweeter :=
  fun _ hc => orderRefute_sound (f := q[800 Hz]) (fs := [q[20 kHz], q[6 kHz]])
    (by decide +kernel) (.inl hc)

/-- info: 'Examples.flagship_needs_seven_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flagship_needs_seven_stages

end Examples

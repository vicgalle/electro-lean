import ElectroLean
/-! # Composing verified blocks

Each block is synthesized against its own interface. Cascading them needs only a subtyping check
at the junction: nothing is re-verified, and loading between the blocks is accounted for. -/
namespace Examples
open ElectroLean

def stage1 : Spec where
  source  := q[5 V ± 2 %]
  supply  := some q[-1 V .. 6 V]
  vout    := some q[3.3 V ± 5 %]
  zoutMax := some q[5 kΩ]

/-- Accepts anything `stage1` may deliver, as a voltage *and* as an impedance. -/
def stage2 : Spec where
  source  := q[3.3 V ± 6 %]
  sourceZ := q[0 Ω .. 6 kΩ]
  supply  := some q[-1 V .. 6 V]
  vout    := some q[1.2 V ± 10 %]
  zoutMax := some q[10 kΩ]

def block1 : Impl stage1 := by synth
def block2 : Impl stage2 := by synth
/-- info: in ─ series 5.6kΩ ─ shunt 11kΩ ─ out -/
#guard_msgs in #eval block1
/-- info: in ─ buffer ─ series 18kΩ ─ shunt 10kΩ ─ out -/
#guard_msgs in #eval block2

/-- 5 V in, 1.2 V out: the interfaces fit (`stage1`'s output is a subtype of `stage2`'s input). -/
theorem cascade_typed : HasPortTy stage1.rails (block1.1 ++ block2.1) stage1.inPort
    ⟨(q[1.2 V ± 10 %] : Range .voltage).itv, ⟨0, q[10 kΩ].si⟩⟩ :=
  (block1.2.hasPortTy rfl rfl rfl).seq (block2.2.hasPortTy rfl rfl rfl) (by decide +kernel)

end Examples

import ElectroLean
/-! # Behavioural types and synthesis, from the simplest case up -/
namespace Examples
open ElectroLean

/-- A 5 V rail down to a 3.3 V reference: not too weak (`zoutMax`), not too hungry (`zinMin`). -/
def ref33 : Spec where
  source  := q[5 V ± 2 %]
  vout    := some q[3.3 V ± 5 %]
  zoutMax := some q[5 kΩ]
  zinMin  := some q[5 kΩ]

/-- The program is found by search; the kernel checks that it has the type. -/
def ref33Impl : Impl ref33 := by synth

/-- info: in ─ series 5.6kΩ ─ shunt 11kΩ ─ out -/
#guard_msgs in #eval ref33Impl

/-- What the certificate says, in terms of the netlist: for every actual 5.6 kΩ ± 1 % and
11 kΩ ± 1 % resistor and every actual supply voltage in 5 V ± 2 %, *any* solution of Kirchhoff's
laws with nothing connected to the output has an output voltage in 3.3 V ± 5 %. -/
example (r : Chain Rat) (hr : ref33Impl.1.Realizes r) (E : Rat) (hE : E ∈ ref33.srcV)
    (V1 I1 V2 : Rat) (h : Driven (.dc ref33.rails) r E 0 V1 I1 V2 0) :
    3.135 ≤ V2 ∧ V2 ≤ 3.465 := by
  obtain ⟨g, z, -, hv, -, -, k⟩ := (ref33Impl.2.dc r hr none trivial E hE 0 (by decide +kernel)).port
  have hv := hv _ rfl
  have e := (k V2 0).1 ⟨V1, I1, h⟩
  have hb : (q[3.3 V ± 5 %] : Range .voltage).itv = ⟨3.135, 3.465⟩ := by decide +kernel
  rw [hb, Itv.mem_def] at hv
  grind

/-- Inverting gain of ten. -/
def inv10 : Spec where
  source  := q[0 V .. 500 mV]
  sourceZ := q[0 Ω .. 100 Ω]
  supply  := some q[-12 V .. 12 V]
  gain    := some q[-10 x ± 5 %]
  zinMin  := some q[9 kΩ]

def inv10Impl : Impl inv10 := by synth
/-- info: in ─ inverting amp (Rin 10kΩ, Rf 100kΩ) ─ out -/
#guard_msgs in #eval inv10Impl

/-- Ask for a megohm of input resistance and the type forces a different topology. -/
def inv10HighZ : Spec := { inv10 with zinMin := some q[1 MΩ] }

def inv10HighZImpl : Impl inv10HighZ := by synth
/-- info: in ─ buffer ─ inverting amp (Rin 10kΩ, Rf 100kΩ) ─ out -/
#guard_msgs in #eval inv10HighZImpl

end Examples

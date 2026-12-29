import ElectroLean.Ladder
import ElectroLean.Export
/-!
# Refuting a design by example

A design does not have a type if one realization breaks a frequency mask at one frequency.
`Violation` is such an example and `violates` checks it exactly, for any circuit. `findViolation`
looks for one among the corners of the tolerance box, in floating point; `refute_design` puts the two
together. Unlike `refute` it is not limited to the ends of a band or to two corners.
-/
namespace ElectroLean

/-- One way of building and using a circuit. -/
structure Violation where
  /-- Component values. -/
  values : Chain Rat
  load : Option Rat
  sourceZ : Rat
  /-- Angular frequency. -/
  ω : Rat
  deriving Repr

instance : ToString Violation := ⟨fun v =>
  let c : Circuit := v.values.map (Stage.map fun x => ⟨x, 0, none⟩)
  let load := match v.load with | some r => s!"load {siPrefix r}Ω" | none => "no load"
  s!"{c.describe}; source {siPrefix v.sourceZ}Ω, {load}, {siPrefix (v.ω / (6283185/1000000))}Hz"⟩

instance Stage.decRel (P : α → β → Prop) [∀ a b, Decidable (P a b)] (s : Stage α) (t : Stage β) :
    Decidable (s.Rel P t) := by
  cases s <;> cases t <;> simp only [Stage.Rel] <;> infer_instance

instance Chain.decRel (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∀ (x : Chain α) (y : Chain β), Decidable (Chain.Rel P x y)
  | [], [] => isTrue trivial
  | _ :: x, _ :: y => have := Chain.decRel P x y; inferInstanceAs (Decidable (_ ∧ _))
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id

instance (S : Spec) (l : Option Rat) : Decidable (S.LoadIs l) := by
  unfold Spec.LoadIs; split <;> infer_instance

instance (c : Circuit) (r : Chain Rat) : Decidable (c.Realizes r) :=
  inferInstanceAs (Decidable (Chain.Rel _ _ _))

/-- Does `v` show that `c` breaks a mask of `S`? Computed exactly. -/
def violates (c : Circuit) (S : Spec) (v : Violation) : Bool :=
  let N := (v.values.close v.load).atten v.ω v.sourceZ
  decide (c.Realizes v.values) && decide (S.LoadIs v.load) && decide (v.sourceZ ∈ S.srcZ) &&
  (!(v.values.close v.load).singular || decide (0 < v.ω)) &&
  S.bands.any fun b => decide (v.ω ∈ b.omega) &&
    (decide (1 < b.gain.lo.si * b.gain.lo.si * N) || decide (b.gain.hi.si * b.gain.hi.si * N < 1))

/-- AC obligations bound the attenuation: the converse of `AcOk.of_atten`. -/
theorem AcOk.atten {b : Band} {r : Chain Rat} {Z ω : Rat} (hr : r.Pos)
    (hω : r.singular = true → 0 < ω) (h : AcOk b r Z ω) :
    b.gain.lo.si * b.gain.lo.si * r.atten ω Z ≤ 1 ∧ 1 ≤ b.gain.hi.si * b.gain.hi.si * r.atten ω Z := by
  obtain ⟨V1, I1, V2, hd⟩ := h.exist 1
  have hb := h.bound _ _ _ _ hd
  have ha := driven_ac hr hω hd
  have h1 : (1 : Cx).normSq = 1 := by simp [Cx.normSq]; grind
  rw [h1] at ha hb
  have hN : 0 ≤ r.atten ω Z := Cx.normSq_nonneg _
  have b1 := Rat.mul_le_mul_of_nonneg_right hb.1 hN
  have b2 := Rat.mul_le_mul_of_nonneg_right hb.2 hN
  have e : V2.normSq * r.atten ω Z = 1 := by rw [ha]; grind
  rw [e] at b1 b2
  constructor <;> grind

/-- **A single violation refutes a design.** -/
theorem violates_sound {c : Circuit} {S : Spec} {v : Violation} (h : violates c S v = true) :
    ¬ Meets c S := by
  intro m
  simp only [violates, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hr, hl⟩, hZ⟩, hs⟩, b, hb, hω, h⟩ := h
  have hrp := hr.pos m.valid m.linear m.wf hl
  have k := (m.ac _ hr _ hl _ hZ b hb _ hω).atten hrp fun h => hs.resolve_left (by simp [h])
  rcases h with h | h
  · exact Rat.not_lt.2 k.1 h
  · exact Rat.not_lt.2 k.2 h

/-! ## Finding the corner -/

/-- All ways to put each value of a stage at one end of its tolerance. -/
def Stage.ends : Stage Part → List (Stage Rat)
  | .series r => both .series r
  | .shunt r => both .shunt r
  | .shuntC r => both .shuntC r
  | .seriesC r => both .seriesC r
  | .seriesL r => both .seriesL r
  | .shuntL r => both .shuntL r
  | .buffer => [.buffer]
  | .noninv a b => (both id a).flatMap fun x => both (.noninv x) b
  | .inv a b => (both id a).flatMap fun x => both (.inv x) b
  | _ => []
where
  both {β : Type} (f : Rat → β) (p : Part) : List β := [f (p.atEnd false), f (p.atEnd true)]

def Chain.ends : Circuit → List (Chain Rat)
  | [] => [[]]
  | s :: c => let cs := Chain.ends c; s.ends.flatMap fun x => cs.map (x :: ·)

/-- `(V1, I1)` per unit of `V2` in floating point: real and imaginary parts, `Stage.acRow`. -/
def Stage.rowF (ω : Float) (p : Float × Float × Float × Float) :
    Stage Float → Float × Float × Float × Float :=
  let (a, b, c, d) := p
  fun
  | .series r => (a + r * c, b + r * d, c, d)
  | .shunt r => (a, b, c + a / r, d + b / r)
  | .shuntC x => (a, b, c - ω * x * b, d + ω * x * a)
  | .seriesL x => (a - ω * x * d, b + ω * x * c, c, d)
  | .seriesC x => (a + d / (ω * x), b - c / (ω * x), c, d)
  | .shuntL x => (a, b, c + b / (ω * x), d - a / (ω * x))
  | .buffer => (a, b, 0, 0)
  | .noninv rf rg => let k := rg / (rg + rf); (k * a, k * b, 0, 0)
  | .inv rin rf => (-rin / rf * a, -rin / rf * b, -a / rf, -b / rf)
  | _ => p

/-- Search all corners on a frequency grid for the worst violation. Frequencies are multiples of a
400th of a band, so that they are short numbers. Untrusted: `violates` has the last word. -/
def findViolation (c : Circuit) (S : Spec) : Option Violation := Id.run do
  let loads := if S.loadI.isSome then [S.loadAt false, S.loadAt true] else [none]
  let mut best : Option Violation := none
  let mut worst := 0.0
  for r in Chain.ends c do
    for l in loads do
      let r' := (r.close l).map (Stage.map Ladder.flt)
      for b in S.bands do
        let glo := Ladder.flt b.gain.lo.si
        let ghi := Ladder.flt b.gain.hi.si
        for i in [0:401] do
          let ω := b.omega.lo + (b.omega.hi - b.omega.lo) * (i / 400)
          let (x, y, u, v) := r'.foldr (fun s p => s.rowF (Ladder.flt ω) p) (1, 0, 0, 0)
          for Z in [S.srcZ.lo, S.srcZ.hi] do
            let z := Ladder.flt Z
            let n := (x + z * u) * (x + z * u) + (y + z * v) * (y + z * v)
            let excess := max (Float.log (glo * glo * n)) (-Float.log (ghi * ghi * n))
            if excess > worst then
              worst := excess
              best := some ⟨r, l, Z, ω⟩
  return best

end ElectroLean

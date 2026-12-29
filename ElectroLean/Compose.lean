import ElectroLean.Spec
/-!
# Port types: composition, subtyping, uninhabited types

`HasPortTy R c A B` is the DC fragment of the type system seen as arrows between port types:
"driven by any source in `A`, circuit `c` is a source in `B`". Arrows compose, so verified blocks
can be cascaded without re-verifying them, loading effects included.
-/
namespace ElectroLean

/-- A set of Thévenin sources: open-circuit voltage and output resistance. -/
structure Port where
  v : Itv
  z : Itv
  deriving DecidableEq, Repr

def HasPortTy (R : Itv) (c : Circuit) (A B : Port) : Prop :=
  ∀ r, c.Realizes r → ∀ E ∈ A.v, ∀ Z ∈ A.z, ∃ E' ∈ B.v, ∃ Z' ∈ B.z,
    ∀ V2 I2, (∃ V1 I1, Driven (.dc R) r E Z V1 I1 V2 I2) ↔ V2 = E' - Z' * I2

/-- A wire is the identity arrow. -/
theorem HasPortTy.wire (R : Itv) (A : Port) : HasPortTy R [] A A := by
  intro r hr E hE Z hZ
  match r, hr with
  | [], _ =>
    refine ⟨E, hE, Z, hZ, fun V2 I2 => ?_⟩
    simp only [Driven, compile_correct, Chain.den]
    constructor
    · rintro ⟨V1, I1, h, rfl, rfl⟩; exact h
    · intro h; exact ⟨V2, I2, h, rfl, rfl⟩

/-- Cascading well-typed circuits is well-typed. -/
theorem HasPortTy.comp {R : Itv} {c d : Circuit} {A B C : Port}
    (hc : HasPortTy R c A B) (hd : HasPortTy R d B C) : HasPortTy R (c ++ d) A C := by
  intro r hr E hE Z hZ
  obtain ⟨r1, r2, rfl, h1, h2⟩ := Chain.Rel.append_right hr
  obtain ⟨E', hE', Z', hZ', k1⟩ := hc r1 h1 E hE Z hZ
  obtain ⟨E'', hE'', Z'', hZ'', k2⟩ := hd r2 h2 E' hE' Z' hZ'
  refine ⟨E'', hE'', Z'', hZ'', fun V2 I2 => ?_⟩
  rw [← k2]
  simp only [Driven, compile_correct, Chain.den_append] at k1 ⊢
  constructor
  · rintro ⟨V1, I1, h, Vm, Im, a, b⟩; exact ⟨Vm, Im, (k1 Vm Im).1 ⟨V1, I1, h, a⟩, b⟩
  · rintro ⟨Vm, Im, h, b⟩
    obtain ⟨V1, I1, h', a⟩ := (k1 Vm Im).2 h
    exact ⟨V1, I1, h', Vm, Im, a, b⟩

/-- Subtyping of ports is interval inclusion. -/
def Port.sub (A B : Port) : Bool := A.v.sub B.v && A.z.sub B.z

/-- Contravariant in the source, covariant in the output. -/
theorem HasPortTy.sub {R : Itv} {c : Circuit} {A A' B B' : Port} (h : HasPortTy R c A B)
    (hA : A'.sub A = true) (hB : B.sub B' = true) : HasPortTy R c A' B' := by
  simp only [Port.sub, Bool.and_eq_true] at hA hB
  intro r hr E hE Z hZ
  obtain ⟨E', hE', Z', hZ', k⟩ := h r hr E (Itv.sub_sound hA.1 hE) Z (Itv.sub_sound hA.2 hZ)
  exact ⟨E', Itv.sub_sound hB.1 hE', Z', Itv.sub_sound hB.2 hZ', k⟩

/-- Cascade two blocks whose interfaces are compatible. -/
theorem HasPortTy.seq {R : Itv} {c d : Circuit} {A B B' C : Port} (hc : HasPortTy R c A B)
    (hd : HasPortTy R d B' C) (h : B.sub B' = true) : HasPortTy R (c ++ d) A C :=
  hc.comp (hd.sub h (by simp [Port.sub, Itv.sub]))

def Spec.inPort (S : Spec) : Port := ⟨S.srcV, S.srcZ⟩

/-- A specification that bounds output voltage and resistance gives an arrow, provided it is about
the unloaded circuit: in a cascade, the next block is the load. -/
theorem Meets.hasPortTy {c : Circuit} {S : Spec} (m : Meets c S) (hl : S.load = none) {v : Range .voltage}
    {z : Resistance} (hv : S.vout = some v) (hz : S.zoutMax = some z) :
    HasPortTy S.rails c S.inPort ⟨v.itv, ⟨0, z.si⟩⟩ := by
  intro r hr E hE Z hZ
  obtain ⟨g, z', -, h1, h2, h3, k⟩ := (m.dc r hr none (by simp [Spec.LoadIs, Spec.loadI, hl]) E hE Z hZ).port
  exact ⟨g * E, h1 v hv, z', ⟨h2, h3 z hz⟩, k⟩

/-! ## Uninhabited types

Some types have no inhabitants of any size, whatever the parts. -/

theorem Stage.thev_passive {s : Stage Rat} (hs : s.Pos) (hp : s.active = false) {t : Thev}
    (hz : 0 ≤ t.z) (hg : 0 ≤ t.g) (ha : t.g ≤ t.a) (h1 : 0 < t.a + t.z) :
    0 ≤ (s.thev t).g ∧ (s.thev t).g ≤ (s.thev t).a ∧ 0 ≤ (s.thev t).z ∧
      0 < (s.thev t).a + (s.thev t).z := by
  cases s <;> simp only [Stage.thev, Stage.active, Stage.Pos, reduceCtorEq] at *
  case series r => have := Rat.mul_nonneg (Rat.le_trans hg ha) (Rat.le_of_lt hs); grind
  case shunt r => have := Itv.div_nonneg hz hs; grind
  all_goals grind

theorem Chain.thev_passive : ∀ {c : Chain Rat}, c.Pos → c.passive = true → ∀ {t : Thev},
    0 ≤ t.z → 0 ≤ t.g → t.g ≤ t.a → 0 < t.a + t.z →
    0 ≤ (Chain.thev c t).g ∧ (Chain.thev c t).g ≤ (Chain.thev c t).a ∧ 0 ≤ (Chain.thev c t).z ∧
      0 < (Chain.thev c t).a + (Chain.thev c t).z
  | [], _, _, _, hz, hg, ha, h => ⟨hg, ha, hz, h⟩
  | s :: c, hc, hp, t, hz, hg, ha, h => by
    simp only [Chain.passive, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hp
    have h1 := Stage.thev_passive (hc s (by simp)) hp.1 hz hg ha h
    exact thev_passive (c := c) (fun x hx => hc x (by simp [hx])) hp.2 h1.2.2.1 h1.1 h1.2.1 h1.2.2.2

theorem Chain.passive_close (c : Chain α) (l : Option α) : (c.close l).passive = c.passive := by
  cases l with
  | none => rfl
  | some x => simp [Chain.close, Chain.passive, Stage.active]

/-- Without a supply, no linear circuit can output more DC voltage than its source: a "passive boost
converter" is an uninhabited type. This holds for circuits of any size built from any resistors,
capacitors and inductors, under any load. -/
theorem passive_cannot_boost {S : Spec} (hs : S.supply = none) {v : Range .voltage}
    (hv : S.vout = some v) (h0 : 0 ≤ S.srcV.hi) (h : S.srcV.hi < v.lo.si) : Impl S → False := by
  rintro ⟨c, m⟩
  have hE : S.srcV.hi ∈ S.srcV := ⟨m.wf.2.1, Rat.le_refl⟩
  have hZ : S.srcZ.lo ∈ S.srcZ := ⟨Rat.le_refl, m.wf.2.2.2.1⟩
  have hr := Circuit.corner_realizes m.valid true
  have hl := Spec.loadAt_is m.wf true
  have hrp := hr.pos m.valid m.linear m.wf hl
  have ok := m.dc _ hr _ hl _ hE _ hZ
  obtain ⟨g, z, -, h1, hz, -, k⟩ := ok.port
  have hp : (Chain.close (Chain.corner Part.atEnd true c) (S.loadAt true)).passive = true := by
    rw [Chain.passive_close, Chain.passive_corner]; exact m.powered hs
  have u := port_unique hrp ok k
  have b := Chain.thev_passive hrp hp (t := .source S.srcZ.lo) m.wf.2.2.1
    (by simp only [Thev.source]; grind) (by simp only [Thev.source]; grind)
    (Thev.source_ok m.wf.2.2.1).2.2
  have h2 := (h1 v hv).1
  simp only [Range.itv] at h2
  generalize Chain.thev _ _ = t at *
  generalize S.srcV.hi = E at *
  generalize g * E = V at *
  -- a V = g E ≤ a E, so V ≤ E; and a = 0 would make the output an open circuit
  have h3 := Rat.mul_le_mul_of_nonneg_right b.2.1 h0
  have ha := Rat.le_trans b.1 b.2.1
  by_cases ha0 : t.a = 0
  · grind
  · have h4 := Rat.mul_lt_mul_of_pos_left (a := E) (b := V) (c := t.a) (by grind) (by grind)
    grind

end ElectroLean

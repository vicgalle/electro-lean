import ElectroLean.Regions
/-!
# Liveness: nonlinear circuits have an operating point

Region inference bounds every solution; this file shows that there is one. The witness is an
idealised device inside each contract (constant forward voltage, minimal current gain). With such
devices the voltage at a port is a minimum of decreasing lines, `V = minⱼ (Eⱼ - Zⱼ I)`, and that form
is preserved by every stage. Lines are tracked up to intervals; where the witness depends on a
comparison that intervals do not decide, all alternatives are kept.
-/
namespace ElectroLean
open Itv

theorem lt_or_ge' (a b : Rat) : a < b ∨ b ≤ a := by grind

abbrev Line := Rat × Rat
abbrev LineI := Itv × Itv

/-- `V = minⱼ (Eⱼ - Zⱼ I)`. -/
def IsMin (V I : Rat) (ls : List Line) : Prop :=
  (∀ l ∈ ls, V ≤ l.1 - l.2 * I) ∧ ∃ l ∈ ls, V = l.1 - l.2 * I

theorem exists_least {α : Type} (f : α → Rat) : ∀ {xs : List α}, xs ≠ [] →
    ∃ m ∈ xs, ∀ x ∈ xs, f m ≤ f x
  | [x], _ => ⟨x, by simp, by simp⟩
  | x :: y :: ys, _ => by
    obtain ⟨m, hm, h⟩ := exists_least f (xs := y :: ys) (by simp)
    rcases Rat.le_total (a := f x) (b := f m) with h1 | h1
    · refine ⟨x, by simp, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Rat.le_refl
      · exact Rat.le_trans h1 (h z hz)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h1
      · exact h z hz

theorem exists_isMin (I : Rat) {ls : List Line} (h : ls ≠ []) : ∃ V, IsMin V I ls := by
  obtain ⟨m, hm, h⟩ := exists_least (fun l : Line => l.1 - l.2 * I) h
  exact ⟨_, h, m, hm, rfl⟩

/-- The port after one more stage. -/
def Stage.push (M : Model Rat) (s : Stage Rat) (P : Reach τ) : Reach τ :=
  fun V2 I2 t => ∃ V1 I1, P V1 I1 t ∧ s.den M V1 I1 V2 I2

/-- The port can carry the ideal characteristic `ls`, wherever that is above ground. -/
structure Canon (ls : List Line) (P : Reach Rat) : Prop where
  ne : ls ≠ []
  z : ∀ l ∈ ls, 0 ≤ l.2
  ex : ∀ I, 0 ≤ I → ∀ V, IsMin V I ls → 0 ≤ V → ∃ S, P V I S

/-! ### Interval versions -/

def Lines.In : List Line → List LineI → Prop
  | [], [] => True
  | l :: ls, L :: Ls => (l.1 ∈ L.1 ∧ l.2 ∈ L.2) ∧ Lines.In ls Ls
  | _, _ => False

theorem Lines.In.map {f : Line → Line} {F : LineI → LineI}
    (h : ∀ l L, l.1 ∈ L.1 ∧ l.2 ∈ L.2 → 0 ≤ l.2 → (f l).1 ∈ (F L).1 ∧ (f l).2 ∈ (F L).2) :
    ∀ {ls : List Line} {Ls : List LineI}, Lines.In ls Ls → (∀ l ∈ ls, 0 ≤ l.2) →
      Lines.In (ls.map f) (Ls.map F)
  | [], [], _, _ => trivial
  | l :: ls, L :: Ls, ⟨h1, h2⟩, hz => ⟨h l L h1 (hz l (by simp)),
      Lines.In.map h h2 fun x hx => hz x (by simp [hx])⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem Lines.In.append : ∀ {ls ks : List Line} {Ls Ks : List LineI}, Lines.In ls Ls →
    Lines.In ks Ks → Lines.In (ls ++ ks) (Ls ++ Ks)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, Lines.In.append h2 h⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

theorem Lines.In.all {p : LineI → Bool} {q : Line → Prop}
    (h : ∀ l L, l.1 ∈ L.1 ∧ l.2 ∈ L.2 → p L = true → q l) :
    ∀ {ls : List Line} {Ls : List LineI}, Lines.In ls Ls → Ls.all p = true → ∀ l ∈ ls, q l
  | [], _, _, _, l, hl => by simp at hl
  | l :: ls, L :: Ls, ⟨h1, h2⟩, hp, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h _ _ h1 hp.1
    · exact Lines.In.all h h2 hp.2 x hx
  | _ :: _, [], h, _, _, _ => h.elim

theorem Lines.In.any {p : LineI → Bool} {q : Line → Prop}
    (h : ∀ l L, l.1 ∈ L.1 ∧ l.2 ∈ L.2 → p L = true → q l) :
    ∀ {ls : List Line} {Ls : List LineI}, Lines.In ls Ls → Ls.any p = true → ∃ l ∈ ls, q l
  | [], [], _, hp => by simp at hp
  | l :: ls, L :: Ls, ⟨h1, h2⟩, hp => by
    simp only [List.any_cons, Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · exact ⟨l, by simp, h _ _ h1 hp⟩
    · obtain ⟨x, hx, hq⟩ := Lines.In.any h h2 hp
      exact ⟨x, List.mem_cons_of_mem _ hx, hq⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- Enclosure of the least element of a family of values enclosed by `F L`. -/
def leastI (F : LineI → Itv) : List LineI → Itv
  | [] => ⟨0, 0⟩
  | [L] => F L
  | L :: Ls => ⟨rmin (F L).lo (leastI F Ls).lo, rmin (F L).hi (leastI F Ls).hi⟩

theorem mem_leastI {f : Line → Rat} {F : LineI → Itv} (q : LineI → Bool)
    (h : ∀ l L, l.1 ∈ L.1 ∧ l.2 ∈ L.2 → q L = true → f l ∈ F L) :
    ∀ {ls : List Line} {Ls : List LineI}, Lines.In ls Ls → Ls.all q = true → ∀ m ∈ ls,
      (∀ x ∈ ls, f m ≤ f x) → f m ∈ leastI F Ls
  | [], _, _, _, _, hm, _ => by simp at hm
  | [l], [L], ⟨h1, _⟩, hq, m, hm, _ => by
    simp only [List.mem_singleton] at hm; subst hm
    exact h _ _ h1 (by simpa using hq)
  | l :: l' :: ls, L :: L' :: Ls, ⟨h1, h2⟩, hq, m, hm, hmin => by
    have hq' := hq
    simp only [List.all_cons, Bool.and_eq_true] at hq
    obtain ⟨k, hk, hkmin⟩ := exists_least f (xs := l' :: ls) (by simp)
    have ih := mem_leastI q h h2 (by simp only [List.all_cons, Bool.and_eq_true]; exact hq.2) k hk hkmin
    have a := h _ _ h1 hq.1
    have b1 := hmin l (by simp)
    have b2 := hmin k (List.mem_cons_of_mem _ hk)
    simp only [leastI]
    rw [mem_def] at a ih ⊢
    simp only [rmin]
    rcases List.mem_cons.1 hm with rfl | hm
    · grind
    · have b3 := hkmin m hm
      grind
  | _ :: _, [], h, _, _, _, _ => h.elim
  | [_], _ :: _ :: _, h, _, _, _, _ => h.2.elim
  | _ :: _ :: _, [_], h, _, _, _, _ => h.2.elim

/-- Side condition per alternative: clamps need a series resistance unless the voltage
stays below theirs anyway, a transistor's input must be
able to rise to its threshold, and a follower must stay below its supply. -/
def Stage.liveB (vc : Itv) (A : List LineI) : Stage Itv → Bool
  | .shuntD d => A.all fun L => 0 < L.2.lo || L.1.hi ≤ d.vmin
  | .follower q => A.any fun L => L.1.hi - q.vbeMin ≤ vc.lo
  | .npnInv .. => (A.all fun L => 0 < L.2.lo) && A.all fun L => 0 ≤ L.1.lo
  | .nmosInv .. => A.all fun L => 0 ≤ L.1.lo
  | _ => true

def clampZ (z : Itv) : Itv := ⟨rmax 0 z.lo, z.hi⟩
theorem mem_clampZ {x : Rat} {z : Itv} (h : x ∈ z) (h0 : 0 ≤ x) : x ∈ clampZ z := by
  simp only [clampZ, mem_def, rmax] at *; grind
theorem clampZ_nonneg (z : Itv) : 0 ≤ (clampZ z).lo := by simp only [clampZ, rmax]; grind

/-- Base current of a conducting transistor. -/
def baseI (A : List LineI) (vb : Rat) : Itv :=
  leastI (fun L => Itv.quot ⟨rmax 0 (L.1.lo - vb), rmax 0 (L.1.hi - vb)⟩ L.2) A

def linesNpn (vc : Itv) (A : List LineI) (q : Bjt) (rc : Itv) : List (List LineI) :=
  let ib := baseI A q.vbeMin
  (if A.all (fun L => q.vbeMin < L.1.lo) = true then [] else [[(vc, rc)]]) ++
  [[(⟨rmax 0 (vc.lo - rc.hi * (q.betaMin * rmax 0 ib.hi)),
      rmax 0 (vc.hi - rc.lo * (q.betaMin * rmax 0 ib.lo))⟩, rc)]]

def linesNmos (vc : Itv) (A : List LineI) (m : Mosfet) (rd : Itv) : List (List LineI) :=
  (if (leastI (·.1) A).lo < m.von then [[(vc, rd)]] else []) ++
  (if m.von ≤ (leastI (·.1) A).hi then
    [[(vc.mul ((Itv.pt m.ron).frac rd), (Itv.pt m.ron).par rd)]] else [])

/-- The alternatives for the ideal characteristic after a stage. -/
def Stage.lines (vc : Itv) (A : List LineI) : Stage Itv → List (List LineI)
  | .series r => [A.map fun L => (L.1, L.2.add r)]
  | .shunt r => [A.map fun L => (L.1.mul (r.frac (clampZ L.2)), r.par (clampZ L.2))]
  | .seriesD d => [A.map fun L => (L.1.add (.pt (-d.vmin)), L.2)]
  | .shuntD d => [A ++ [(.pt d.vmin, .pt 0)]]
  | .follower q => [A.map fun L => (L.1.add (.pt (-q.vbeMin)),
      (clampZ L.2).quot (.pt (1 + q.betaMin)))]
  | .npnInv q rc => linesNpn vc A q rc
  | .nmosInv m rd => linesNmos vc A m rd
  | _ => [A]

/-- Some alternative describes an ideal characteristic of the port. -/
def Lives (As : List (List LineI)) (P : Reach Rat) : Prop :=
  ∃ A ∈ As, ∃ ls, Lines.In ls A ∧ Canon ls P

theorem linesNpn_sound {q : Bjt} {r : Rat} {R : Itv} (h : r ∈ R) (hq : q.Valid)
    (hrp : 0 < R.lo) {vc : Itv} {vcc lo : Rat} (hvc0 : 0 ≤ vcc) (hvc : vcc ∈ vc) {P : Reach Rat}
    {A : List LineI} {ls : List Line} (hin : Lines.In ls A) (hc : Canon ls P)
    (hs : (A.all fun L => 0 < L.2.lo) = true ∧ (A.all fun L => 0 ≤ L.1.lo) = true) :
    Lives (linesNpn vc A q R) (Stage.push (.dc ⟨lo, vcc⟩) (.npnInv q r) P) := by
  obtain ⟨hne, hz, hex⟩ := hc
  have hr := h
  rw [mem_def] at hr
  simp only [Bjt.Valid] at hq
  have hr0 : 0 < r := by grind
  have hzp := Lines.In.all (q := fun l => 0 < l.2) (fun l L hl hp => by
    simp only [decide_eq_true_eq] at hp; have := hl.2.1; grind) hin hs.1
  have hep := Lines.In.all (q := fun l => 0 ≤ l.1) (fun l L hl hp => by
    simp only [decide_eq_true_eq] at hp; have := hl.1.1; grind) hin hs.2
  by_cases hoff : ∃ l ∈ ls, l.1 ≤ q.vbeMin
  · -- the base never reaches its threshold
    refine ⟨[(vc, R)], ?_, [(vcc, r)], ⟨⟨hvc, h⟩, trivial⟩, by simp, ?_, ?_⟩
    · unfold linesNpn; rw [if_neg]
      · simp
      · intro hall
        obtain ⟨l, hl, hle⟩ := hoff
        have := Lines.In.all (q := fun l => q.vbeMin < l.1) (fun l L hl hp => by
          simp only [decide_eq_true_eq] at hp; have := hl.1.1; grind) hin hall l hl
        grind
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; simp only; grind
    · rintro I hI V ⟨-, l, hl, h2⟩ hV
      simp only [List.mem_singleton] at hl; subst hl
      obtain ⟨m, hm, hmin⟩ := exists_least (fun l : Line => l.1) hne
      obtain ⟨S, hS'⟩ := hex 0 Rat.le_refl m.1 ⟨fun j hj => by have := hmin j hj; grind, m, hm,
        by grind⟩ (hep m hm)
      obtain ⟨l, hl, hle⟩ := hoff
      have a := Rat.le_trans (hmin l hl) hle
      have b := hep m hm
      refine ⟨S, m.1, 0, hS', 0, ?_, by simp only [Model.dc, id]; grind⟩
      simp only [Model.dc, Bjt.law]
      have p := Rat.mul_nonneg hq.2.2.1 hq.2.2.2.2.2.1
      grind
  · -- the base conducts
    have hon : ∀ l ∈ ls, q.vbeMin < l.1 := fun l hl => by
      rcases lt_or_ge' q.vbeMin l.1 with h | h
      · exact h
      · exact (hoff ⟨l, hl, h⟩).elim
    obtain ⟨m, hm, hmin⟩ := exists_least (fun l : Line => rmax 0 (l.1 - q.vbeMin) / l.2) hne
    have hmem : rmax 0 (m.1 - q.vbeMin) / m.2 ∈ baseI A q.vbeMin :=
      mem_leastI (f := fun l => rmax 0 (l.1 - q.vbeMin) / l.2)
        (F := fun L => Itv.quot ⟨rmax 0 (L.1.lo - q.vbeMin), rmax 0 (L.1.hi - q.vbeMin)⟩ L.2)
        (fun L => decide (0 < L.2.lo)) (fun l L hl hp => by
          simp only [decide_eq_true_eq] at hp
          refine mem_quot (by simp only [rmax]; grind) hp ?_ hl.2
          have := hl.1
          simp only [mem_def, rmax] at *; grind) hin hs.1 m hm hmin
    have pos : ∀ l ∈ ls, rmax 0 (l.1 - q.vbeMin) = l.1 - q.vbeMin := fun l hl => by
      have := hon l hl; simp only [rmax]; grind
    have hdef : ∃ ib, ib = rmax 0 (m.1 - q.vbeMin) / m.2 := ⟨_, rfl⟩
    obtain ⟨ib, hib⟩ := hdef
    rw [← hib] at hmem
    have hm2 := hzp m hm
    have hibm : ib * m.2 = m.1 - q.vbeMin := by
      rw [hib, pos m hm]; have : m.2 ≠ 0 := by grind
      grind
    have hib0 : 0 ≤ ib := by
      rw [hib, pos m hm]; exact Itv.div_nonneg (by have := hon m hm; grind) hm2
    have key : ∀ j ∈ ls, ib * j.2 ≤ j.1 - q.vbeMin := by
      intro j hj
      have a := Rat.mul_le_mul_of_nonneg_right (hmin j hj) (hz j hj)
      have b := hzp j hj
      rw [← hib, pos j hj] at a
      have c : (j.1 - q.vbeMin) / j.2 * j.2 = j.1 - q.vbeMin := by
        have : j.2 ≠ 0 := by grind
        grind
      rw [c] at a; exact a
    obtain ⟨S, hS'⟩ := hex ib hib0 q.vbeMin ⟨fun j hj => by have := key j hj; grind, m, hm,
      by grind⟩ hq.1
    have pb : 0 ≤ q.betaMin * ib := Rat.mul_nonneg hq.2.2.1 hib0
    have pr : 0 ≤ r * (q.betaMin * ib) := Rat.mul_nonneg (by grind) pb
    refine ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl),
      [(rmax 0 (vcc - r * (q.betaMin * ib)), r)], ⟨⟨?_, h⟩, trivial⟩, by simp, ?_, ?_⟩
    · rw [mem_def] at hmem hvc
      have a1 : ib ≤ rmax 0 (baseI A q.vbeMin).hi := by simp only [rmax]; grind
      have a2 : rmax 0 (baseI A q.vbeMin).lo ≤ ib := by simp only [rmax]; grind
      have a0 : 0 ≤ rmax 0 (baseI A q.vbeMin).lo := by simp only [rmax]; grind
      have b1 := Rat.mul_le_mul_of_nonneg_left a1 hq.2.2.1
      have b2 := Rat.mul_le_mul_of_nonneg_left a2 hq.2.2.1
      have b0 := Rat.mul_nonneg hq.2.2.1 a0
      have c1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left b1 (show 0 ≤ r by grind))
        (Rat.mul_le_mul_of_nonneg_right hr.2 (Rat.le_trans pb b1))
      have c2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hr.1 b0)
        (Rat.mul_le_mul_of_nonneg_left b2 (show 0 ≤ r by grind))
      have mono : ∀ x y : Rat, x ≤ y → rmax 0 x ≤ rmax 0 y := by
        intro x y h; simp only [rmax]; grind
      constructor
      · apply mono
        generalize R.hi * (q.betaMin * rmax 0 (baseI A q.vbeMin).hi) = u at c1 ⊢
        generalize r * (q.betaMin * ib) = w at c1 ⊢
        grind
      · apply mono
        generalize R.lo * (q.betaMin * rmax 0 (baseI A q.vbeMin).lo) = u at c2 ⊢
        generalize r * (q.betaMin * ib) = w at c2 ⊢
        grind
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; simp only; grind
    · rintro I hI V ⟨-, l, hl, h2⟩ hV
      simp only [List.mem_singleton] at hl; subst hl
      simp only at h2
      have p2 := Rat.mul_le_mul_of_nonneg_right hq.2.2.2.1 hib0
      have p3 : ib ≤ q.leak → q.betaMin * ib ≤ q.leakC := fun hl =>
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hl hq.2.2.1) hq.2.2.2.2.2.2
      have prI := Rat.mul_nonneg (a := r) (b := I) (by grind) hI
      rcases Rat.le_total (a := r * (q.betaMin * ib)) (b := vcc) with hc | hc
      · -- active, or saturated with minimal gain
        have e : rmax 0 (vcc - r * (q.betaMin * ib)) = vcc - r * (q.betaMin * ib) := by
          simp only [rmax]; grind
        rw [e] at h2
        refine ⟨S, q.vbeMin, ib, hS', q.betaMin * ib, ?_, by simp only [Model.dc, id]; grind⟩
        simp only [Model.dc, Bjt.law]
        generalize q.betaMin * ib = ic at pb p2 p3 ⊢
        generalize q.betaMax * ib = im at p2 ⊢
        clear h2 hmem hibm key hmin hex
        grind
      · -- deeply saturated: the output is at ground
        have e : rmax 0 (vcc - r * (q.betaMin * ib)) = 0 := by simp only [rmax]; grind
        rw [e] at h2
        have hV0 : V = 0 := by grind
        have hq0 := Itv.div_nonneg hvc0 hr0
        have hr1 : r ≠ 0 := by grind
        have hrI : r * I = 0 := by grind
        have hI0 : I = 0 := by have : I = r * I / r := by grind
                               rw [this, hrI]; grind
        subst hV0 hI0
        have hle : vcc / r ≤ q.betaMin * ib := div_le_of hr0 (by grind)
        refine ⟨S, q.vbeMin, ib, hS', vcc / r, ?_, by simp only [Model.dc, id]; grind⟩
        simp only [Model.dc, Bjt.law]
        generalize vcc / r = ic at hq0 hle ⊢
        generalize q.betaMin * ib = ig at pb p2 p3 hle ⊢
        generalize q.betaMax * ib = im at p2 ⊢
        clear h2 hmem hibm key hmin hex
        grind

theorem linesNmos_sound {m : Mosfet} {r : Rat} {R : Itv} (h : r ∈ R) (hq : m.Valid)
    (hrp : 0 < R.lo) {vc : Itv} {vcc lo : Rat} (hvc : vcc ∈ vc) {P : Reach Rat}
    {A : List LineI} {ls : List Line} (hin : Lines.In ls A) (hc : Canon ls P)
    (hs : (A.all fun L => 0 ≤ L.1.lo) = true) :
    Lives (linesNmos vc A m R) (Stage.push (.dc ⟨lo, vcc⟩) (.nmosInv m r) P) := by
  obtain ⟨hne, hz, hex⟩ := hc
  have hr := h
  rw [mem_def] at hr
  simp only [Mosfet.Valid] at hq
  have hr0 : 0 < r := by grind
  have hep := Lines.In.all (q := fun l => 0 ≤ l.1) (fun l L hl hp => by
    simp only [decide_eq_true_eq] at hp; have := hl.1.1; grind) hin hs
  obtain ⟨g, hg, hmin⟩ := exists_least (fun l : Line => l.1) hne
  have hmem := mem_leastI (f := fun l => l.1) (F := fun L => L.1) (fun _ => true)
    (fun l L hl _ => hl.1) hin (by simp) g hg hmin
  rw [mem_def] at hmem
  obtain ⟨S, hS'⟩ := hex 0 Rat.le_refl g.1 ⟨fun j hj => by have := hmin j hj; grind, g, hg,
    by grind⟩ (hep g hg)
  rcases lt_or_ge' g.1 m.von with hv | hv
  · refine ⟨[(vc, R)], ?_, [(vcc, r)], ⟨⟨hvc, h⟩, trivial⟩, by simp, ?_, ?_⟩
    · unfold linesNmos; rw [if_pos (by grind)]; simp
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; simp only; grind
    · rintro I hI V ⟨-, l, hl, h2⟩ hV
      simp only [List.mem_singleton] at hl; subst hl
      refine ⟨S, g.1, 0, hS', rfl, 0, ?_, by simp only [Model.dc, id]; grind⟩
      simp only [Model.dc, Mosfet.law]
      grind
  · refine ⟨[(vc.mul ((Itv.pt m.ron).frac R), (Itv.pt m.ron).par R)], ?_,
      [(vcc * (m.ron / (m.ron + r)), m.ron * r / (m.ron + r))],
      ⟨⟨mem_mul hvc (mem_frac (by simp only [Itv.pt]; grind) (by grind) (mem_pt _) h),
        mem_par (by simp only [Itv.pt]; grind) (by grind) (mem_pt _) h⟩, trivial⟩, by simp, ?_, ?_⟩
    · unfold linesNmos; rw [if_pos (show m.von ≤ (leastI (·.1) A).hi by grind)]; simp
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl
      exact Itv.div_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
    · rintro I hI V ⟨-, l, hl, h2⟩ hV
      simp only [List.mem_singleton] at hl; subst hl
      have hid := Itv.div_nonneg hV (show 0 < m.ron by grind)
      have hn : m.ron ≠ 0 := by grind
      have hn' : m.ron + r ≠ 0 := by grind
      refine ⟨S, g.1, 0, hS', rfl, V / m.ron, ?_, ?_⟩
      · simp only [Model.dc, Mosfet.law]
        have e : m.ron * (V / m.ron) = V := by grind
        exact .inr (.inr (.inl ⟨hv, hid, hV, by rw [e]; exact Rat.le_refl⟩))
      · simp only [Model.dc, id]; grind

theorem Stage.lines_sound {s : Stage Rat} {S : Stage Itv} (h : s.In S) (hS : S.powerB = true)
    {vc : Itv} {vcc lo : Rat} (h0 : 0 ≤ vc.lo) (hvc : vcc ∈ vc) {P : Reach Rat} {A : List LineI}
    {ls : List Line} (hin : Lines.In ls A) (hc : Canon ls P) (hs : S.liveB vc A = true) :
    Lives (S.lines vc A) (s.push (.dc ⟨lo, vcc⟩) P) := by
  obtain ⟨hne, hz, hex⟩ := hc
  have hvc0 : 0 ≤ vcc := Rat.le_trans h0 hvc.1
  cases s <;> cases S <;> simp only [Stage.Rel] at h <;>
    simp only [Stage.powerB, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at hS <;>
    simp only [Stage.liveB, Bool.and_eq_true] at hs <;> simp only [Stage.lines]
  case series.series r r' =>
    have hr := h
    rw [mem_def] at hr
    refine ⟨_, List.mem_singleton.2 rfl, ls.map fun l => (l.1, l.2 + r),
      hin.map (f := fun l => (l.1, l.2 + r)) (F := fun L => (L.1, L.2.add r'))
        (fun l L hl _ => ⟨hl.1, mem_add hl.2 h⟩) hz, by simpa using hne, ?_, ?_⟩
    · intro l hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      have := hz k hk; simp only; grind
    · rintro I hI V ⟨h1, l, hl, h2⟩ hV
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      have p := Rat.mul_nonneg (a := r) (b := I) (by grind) hI
      obtain ⟨S, hS⟩ := hex I hI (V + r * I) ⟨fun j hj => by
        have := h1 _ (List.mem_map_of_mem hj); simp only at this; grind, k, hk, by
        simp only at h2; grind⟩ (by grind)
      exact ⟨S, V + r * I, I, hS, by simp only [Model.dc, id]; grind, rfl⟩
  case shunt.shunt r r' =>
    have hr := h
    rw [mem_def] at hr
    have hrp : 0 < r := by grind
    refine ⟨_, List.mem_singleton.2 rfl,
      ls.map fun l => (l.1 * (r / (r + l.2)), r * l.2 / (r + l.2)),
      hin.map (f := fun l => (l.1 * (r / (r + l.2)), r * l.2 / (r + l.2)))
        (F := fun L => (L.1.mul (r'.frac (clampZ L.2)), r'.par (clampZ L.2)))
        (fun l L hl hl0 => ⟨mem_mul hl.1 (mem_frac hS (clampZ_nonneg _) h (mem_clampZ hl.2 hl0)),
        mem_par hS (clampZ_nonneg _) h (mem_clampZ hl.2 hl0)⟩) hz, by simpa using hne, ?_, ?_⟩
    · intro l hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      have := hz k hk
      exact Itv.div_nonneg (Rat.mul_nonneg (by grind) this) (by grind)
    · rintro I hI V ⟨h1, l, hl, h2⟩ hV
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      have hq := Itv.div_nonneg hV hrp
      have hr0 : r ≠ 0 := by grind
      obtain ⟨S, hS⟩ := hex (I + V / r) (by grind) V ⟨fun j hj => by
        have a := h1 _ (List.mem_map_of_mem hj)
        have b := hz j hj
        have c : 0 < r + j.2 := by grind
        have c0 : r + j.2 ≠ 0 := by grind
        have d := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ (r + j.2) / r from
          Itv.div_nonneg (by grind) hrp)
        have e : (j.1 * (r / (r + j.2)) - r * j.2 / (r + j.2) * I) * ((r + j.2) / r) =
          j.1 - j.2 * I := by grind
        have f : V * ((r + j.2) / r) = V + j.2 * (V / r) := by grind
        simp only at d
        rw [e, f] at d
        grind, k, hk, by
        have b := hz k hk
        have c0 : r + k.2 ≠ 0 := by grind
        have e : V * ((r + k.2) / r) = k.1 - k.2 * I := by simp only at h2; rw [h2]; grind
        have f : V * ((r + k.2) / r) = V + k.2 * (V / r) := by grind
        rw [f] at e
        grind⟩ hV
      exact ⟨S, V, I + V / r, hS, rfl, by simp only [Model.dc, id]; grind⟩
  case shuntC.shuntC =>
    refine ⟨_, List.mem_singleton.2 rfl, ls, hin, hne, hz, fun I hI V hm hV => ?_⟩
    obtain ⟨S, hS⟩ := hex I hI V hm hV
    exact ⟨S, V, I, hS, rfl, by simp only [Model.dc]; grind⟩
  case seriesL.seriesL =>
    refine ⟨_, List.mem_singleton.2 rfl, ls, hin, hne, hz, fun I hI V hm hV => ?_⟩
    obtain ⟨S, hS⟩ := hex I hI V hm hV
    exact ⟨S, V, I, hS, by simp only [Model.dc]; grind, rfl⟩
  case seriesD.seriesD d D =>
    subst h
    simp only [Diode.Valid] at hS
    refine ⟨_, List.mem_singleton.2 rfl, ls.map fun l => (l.1 + -d.vmin, l.2),
      hin.map (f := fun l => (l.1 + -d.vmin, l.2)) (F := fun L => (L.1.add (.pt (-d.vmin)), L.2))
        (fun l L hl _ => ⟨mem_add hl.1 (mem_pt _), hl.2⟩) hz, by simpa using hne, ?_, ?_⟩
    · intro l hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      exact hz k hk
    · rintro I hI V ⟨h1, l, hl, h2⟩ hV
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      obtain ⟨S, hS'⟩ := hex I hI (V + d.vmin) ⟨fun j hj => by
        have := h1 _ (List.mem_map_of_mem hj); simp only at this; grind, k, hk, by
        simp only at h2; grind⟩ (by grind)
      refine ⟨S, V + d.vmin, I, hS', ?_, rfl⟩
      have e : V + d.vmin - V = d.vmin := by grind
      simp only [Model.dc, e, Diode.law]
      grind
  case shuntD.shuntD d D =>
    subst h
    simp only [Diode.Valid] at hS
    have hzd := Lines.In.all (q := fun l => 0 < l.2 ∨ l.1 ≤ d.vmin) (fun l L hl hp => by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
      have := hl.2.1; have := hl.1.2; grind) hin hs
    refine ⟨_, List.mem_singleton.2 rfl, ls ++ [(d.vmin, 0)],
      hin.append ⟨⟨mem_pt _, mem_pt _⟩, trivial⟩, by simp, ?_, ?_⟩
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact hz l hl
      · simp only [List.mem_singleton] at hl; subst hl; exact Rat.le_refl
    · rintro I hI V ⟨h1, l, hl, h2⟩ hV
      have hle : V ≤ d.vmin := by have := h1 (d.vmin, 0) (by simp); simp only at this; grind
      rcases List.mem_append.1 hl with hl | hl
      · -- the clamp is off
        obtain ⟨S, hS'⟩ := hex I hI V ⟨fun j hj => h1 j (by simp [hj]), l, hl, h2⟩ hV
        refine ⟨S, V, I, hS', rfl, ?_⟩
        have e : I - I = 0 := by grind
        simp only [Model.dc, e, Diode.law]
        grind
      · -- the clamp conducts and holds the port at `vmin`
        simp only [List.mem_singleton] at hl; subst hl
        have hVd : V = d.vmin := by simp only at h2; grind
        subst hVd
        by_cases hlow : ∃ l ∈ ls, l.1 ≤ d.vmin
        · -- it only just conducts: some line holds the port at `vmin` without its help
          obtain ⟨k, hk, hk'⟩ := hlow
          have a := h1 k (by simp [hk])
          have b := Rat.mul_nonneg (hz k hk) hI
          obtain ⟨S, hS'⟩ := hex I hI d.vmin ⟨fun j hj => h1 j (by simp [hj]), k, hk, by grind⟩ hV
          refine ⟨S, d.vmin, I, hS', rfl, ?_⟩
          have e : I - I = 0 := by grind
          simp only [Model.dc, e, Diode.law]
          grind
        have hzp : ∀ l ∈ ls, 0 < l.2 := fun l hl => (hzd l hl).resolve_right fun h => hlow ⟨l, hl, h⟩
        obtain ⟨m, hm, hmin⟩ := exists_least (fun l : Line => (l.1 - d.vmin) / l.2) hne
        have key : ∀ j ∈ ls, (m.1 - d.vmin) / m.2 * j.2 ≤ j.1 - d.vmin := by
          intro j hj
          have a := Rat.mul_le_mul_of_nonneg_right (hmin j hj) (hz j hj)
          have b := hzp j hj
          have c : (j.1 - d.vmin) / j.2 * j.2 = j.1 - d.vmin := by have : j.2 ≠ 0 := by grind
                                                                   grind
          rw [c] at a; exact a
        have hI1 : I ≤ (m.1 - d.vmin) / m.2 := by
          apply le_div_of (hzp m hm)
          have := h1 m (by simp [hm]); grind
        obtain ⟨S, hS'⟩ := hex ((m.1 - d.vmin) / m.2) (by grind) d.vmin ⟨fun j hj => by
          have := key j hj; grind, m, hm, by
          have b := hzp m hm
          have : m.2 ≠ 0 := by grind
          grind⟩ hV
        refine ⟨S, d.vmin, _, hS', rfl, ?_⟩
        generalize (m.1 - d.vmin) / m.2 = I1 at hI1 ⊢
        have e : 0 ≤ I1 - I := by grind
        simp only [Model.dc, Diode.law]
        generalize I1 - I = x at e ⊢
        grind
  case follower.follower q Q =>
    subst h
    simp only [Bjt.Valid] at hS
    have hb : 0 < 1 + q.betaMin := by grind
    obtain ⟨t, ht, htv⟩ := Lines.In.any (q := fun l => l.1 - q.vbeMin ≤ vcc) (fun l L hl hp => by
      simp only [decide_eq_true_eq] at hp; have := hl.1.2; have := hvc.1; grind) hin hs
    refine ⟨_, List.mem_singleton.2 rfl, ls.map fun l => (l.1 + -q.vbeMin, l.2 / (1 + q.betaMin)),
      hin.map (f := fun l => (l.1 + -q.vbeMin, l.2 / (1 + q.betaMin)))
        (F := fun L => (L.1.add (.pt (-q.vbeMin)), (clampZ L.2).quot (.pt (1 + q.betaMin))))
        (fun l L hl hl0 => ⟨mem_add hl.1 (mem_pt _), mem_quot (clampZ_nonneg _)
        (by simpa only [Itv.pt] using hb) (mem_clampZ hl.2 hl0) (mem_pt _)⟩) hz,
      by simpa using hne, ?_, ?_⟩
    · intro l hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      exact Itv.div_nonneg (hz k hk) hb
    · rintro I hI V ⟨h1, l, hl, h2⟩ hV
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      have hib : 0 ≤ I / (1 + q.betaMin) := Itv.div_nonneg hI hb
      have hb0 : 1 + q.betaMin ≠ 0 := by grind
      have hVcc : V ≤ vcc := by
        have a := h1 _ (List.mem_map_of_mem ht)
        have b := Rat.mul_nonneg (Itv.div_nonneg (hz t ht) hb) hI
        simp only at a; grind
      obtain ⟨S, hS'⟩ := hex (I / (1 + q.betaMin)) hib (V + q.vbeMin) ⟨fun j hj => by
        have := h1 _ (List.mem_map_of_mem hj); simp only at this; grind, k, hk, by
        simp only at h2; grind⟩ (by grind)
      refine ⟨S, V + q.vbeMin, _, hS', q.betaMin * (I / (1 + q.betaMin)), ?_, by grind⟩
      have e : V + q.vbeMin - V = q.vbeMin := by grind
      have p1 := Rat.mul_nonneg hS.2.2.1 hib
      have p2 := Rat.mul_le_mul_of_nonneg_right hS.2.2.2.1 hib
      generalize I / (1 + q.betaMin) = ib at hib p1 p2 ⊢
      have p3 : ib ≤ q.leak → q.betaMin * ib ≤ q.leakC := fun hl =>
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hl hS.2.2.1) hS.2.2.2.2.2.2
      simp only [Model.dc, e, Bjt.law]
      generalize q.betaMin * ib = ic at p1 p2 p3 ⊢
      generalize q.betaMax * ib = im at p2 ⊢
      grind
  case npnInv.npnInv =>
    obtain ⟨rfl, h⟩ := h
    exact linesNpn_sound h hS.1 hS.2 hvc0 hvc hin ⟨hne, hz, hex⟩ hs
  case nmosInv.nmosInv =>
    obtain ⟨rfl, h⟩ := h
    exact linesNmos_sound h hS.1 hS.2 hvc hin ⟨hne, hz, hex⟩ hs

end ElectroLean

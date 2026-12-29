import ElectroLean.RegionsSound
import ElectroLean.Uses
/-!
# What parts go through, against what they can take

Region types carry probes for the quantities inside each stage. Here they are turned into *stresses*:
bounds on a power, a voltage or a current, next to the rating it must respect. The same bounds serve
three purposes: a stress that is surely within its rating is accepted, one that surely exceeds it
refutes the design, and `Circuit.stressIn` prints them.
-/
namespace ElectroLean
open Itv

/-! ## Products of windows -/

namespace Win
/-- Products of non-negative quantities. -/
def mul (w u : Win) : Win := ⟨rmax 0 w.lo * rmax 0 u.lo,
  match w.hi, u.hi with | some h, some k => some (h * k) | _, _ => none⟩
theorem mem_mul {x y : Rat} {w u : Win} (hx : x ∈ w) (hy : y ∈ u) (h0 : 0 ≤ x) (h1 : 0 ≤ y) :
    x * y ∈ w.mul u := by
  have a : rmax 0 w.lo ≤ x := by have := hx.1; simp only [rmax]; grind
  have b : rmax 0 u.lo ≤ y := by have := hy.1; simp only [rmax]; grind
  have b0 : 0 ≤ rmax 0 u.lo := by simp only [rmax]; grind
  refine ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a b0) (Rat.mul_le_mul_of_nonneg_left b h0), ?_⟩
  intro k hk
  simp only [mul] at hk
  split at hk
  · rename_i m n hm hn
    simp only [Option.some.injEq] at hk
    subst hk
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (hx.2 m hm) h1)
      (Rat.mul_le_mul_of_nonneg_left (hy.2 n hn) (Rat.le_trans h0 (hx.2 m hm)))
  · simp at hk

def add (w u : Win) : Win := ⟨w.lo + u.lo,
  match w.hi, u.hi with | some h, some k => some (h + k) | _, _ => none⟩
theorem mem_add {x y : Rat} {w u : Win} (hx : x ∈ w) (hy : y ∈ u) : x + y ∈ w.add u := by
  refine ⟨by have := hx.1; have := hy.1; simp only [add]; grind, fun k hk => ?_⟩
  simp only [add] at hk
  split at hk
  · rename_i m n hm hn
    have := hx.2 m hm
    have := hy.2 n hn
    grind
  · simp at hk

/-- The greater of two quantities, bounded above. -/
def upper (w u : Win) : Win := ⟨0,
  match w.hi, u.hi with | some h, some k => some (rmax h k) | _, _ => none⟩
end Win

/-! ## Stresses -/

inductive Quantity where
  | power | voltage | current | gate
  deriving DecidableEq, Repr

/-- Bounds on a quantity that has a rating. `above`: it is strictly greater than `w.lo`. -/
structure Stress where
  what : Quantity
  w : Win
  above : Bool := false
  /-- `none` if the rating is unknown. -/
  max : Option Rat
  deriving Repr

namespace Stress
def Holds (s : Stress) (y : Rat) : Prop := y ∈ s.w ∧ (s.above = true → s.w.lo < y)
/-- At most `k` times the rating. -/
def Sat (k : Rat) (s : Stress) (y : Rat) : Prop := ∃ m, s.max = some m ∧ y ≤ k * m

/-- Surely within the rating. -/
def okB (k : Rat) (s : Stress) : Bool := match s.max, s.w.hi with
  | some m, some h => h ≤ k * m
  | _, _ => false
theorem okB_sound {k : Rat} {s : Stress} (h : s.okB k = true) {y : Rat} (hy : s.Holds y) : s.Sat k y := by
  unfold okB at h
  split at h
  · rename_i m u hm hu
    exact ⟨m, hm, Rat.le_trans (hy.1.2 u hu) (by simpa using h)⟩
  · simp at h

/-- Surely beyond the rating, or not rated. -/
def overB (k : Rat) (s : Stress) : Bool := match s.max with
  | some m => k * m < s.w.lo || (s.above && k * m ≤ s.w.lo)
  | none => true
theorem overB_sound {k : Rat} {s : Stress} (h : s.overB k = true) {y : Rat} (hy : s.Holds y) :
    ¬ s.Sat k y := by
  rintro ⟨m, hm, hle⟩
  unfold overB at h
  rw [hm] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have a := hy.1.1
  rcases h with h | ⟨h1, h⟩
  · grind
  · have := hy.2 h1; grind
end Stress

/-- Dissipation of a resistor in `r`, by `v²/r` and by `r i²`: whichever is tighter. -/
def resPower (r : Itv) (v i : Win) : Win :=
  ((v.mul v).mul ⟨1 / r.hi, some (1 / r.lo)⟩).inter ((i.mul i).mul (.ofItv r))
theorem mem_resPower {r : Rat} {R : Itv} {v i : Win} {x y : Rat} (h0 : 0 < R.lo) (hr : r ∈ R)
    (hx : x ∈ v) (hy : y ∈ i) (h1 : 0 ≤ x) (h2 : 0 ≤ y) (e : x = r * y) : x * y ∈ resPower R v i := by
  have hp : 0 < r := by have := hr.1; grind
  have a := Win.mem_mul (Win.mem_mul hx hx h1 h1) (Win.mem_ofItv (mem_recip h0 hr))
    (mul_self_nonneg x) (Itv.div_nonneg (by grind) hp)
  have b := Win.mem_mul (Win.mem_mul hy hy h2 h2) (Win.mem_ofItv hr) (mul_self_nonneg y) (by grind)
  have ea : x * x * (1 / r) = x * y := by subst e; have : r ≠ 0 := by grind
                                          grind
  have eb : y * y * r = x * y := by subst e; grind
  rw [ea] at a; rw [eb] at b
  exact Win.mem_inter a b

def resStress (r : Itv) (m : Option Rat) (v i : Win) : List Stress :=
  [{ what := .power, w := resPower r v i, max := m }]
def diodeStress (d : Diode) (v i : Probe) : List Stress :=
  [{ what := .power, w := v.w.mul i.w, max := some d.pMax },
   { what := .current, w := i.w, above := i.above, max := some d.imax }]
/-- `p` bounds `vce ic`. The total is also at most the greater voltage times the emitter current. -/
def npnStress (q : Bjt) (vbe ib vce ie : Probe) (p : Win) : List Stress :=
  [{ what := .power, w := ((vbe.w.mul ib.w).add p).inter ((vbe.w.upper vce.w).mul ie.w),
     max := some q.pMax },
   { what := .voltage, w := vce.w, above := vce.above, max := some q.vceMax },
   { what := .current, w := ie.w, above := ie.above, max := some q.ieMax }]
def nmosStress (m : Mosfet) (vgs vds id : Probe) (p : Win) : List Stress :=
  [{ what := .power, w := p, max := some m.pMax },
   { what := .voltage, w := vds.w, above := vds.above, max := some m.vdsMax },
   { what := .current, w := id.w, above := id.above, max := some m.idMax },
   { what := .gate, w := vgs.w, above := vgs.above, max := some m.vgsMax }]

/-- Stresses in one stage, from its probes (in the order of `Stage.obs`). `S` has the component
values and `L` the ratings. -/
def Stage.stresses : Stage Itv → Stage (Option Rat) → List Probe → List Stress
  | .series r, .series m, [v, i] | .shunt r, .shunt m, [v, i] => resStress r m v.w i.w
  | .shuntC _, .shuntC m, [v, _] => [{ what := .voltage, w := v.w, max := m }]
  | .seriesL _, .seriesL m, [_, i] => [{ what := .current, w := i.w, max := m }]
  | .seriesD _, .seriesD d, [v, i] | .shuntD _, .shuntD d, [v, i] => diodeStress d v i
  | .follower _, .follower q, [vbe, ib, vce, ic, ie] => npnStress q vbe ib vce ie (vce.w.mul ic.w)
  | .npnInv _ r, .npnInv q m, [vbe, ib, vce, ic, ie, p, v, i] =>
      npnStress q vbe ib vce ie ((vce.w.mul ic.w).inter p.w) ++ resStress r m v.w i.w
  | .nmosInv _ r, .nmosInv t m, [vgs, vds, id, p, v, i] =>
      nmosStress t vgs vds id ((vds.w.mul id.w).inter p.w) ++ resStress r m v.w i.w
  | _, _, _ => []

/-- What the quantities of `Stage.obs` mean for each element. -/
def Stage.uses : Stage Part → List Rat → List (Use Rat)
  | .series p, [v, i] | .shunt p, [v, i] => [.res p v i]
  | .shuntC p, [v, i] => [.cap p v i]
  | .seriesL p, [v, i] => [.ind p v i]
  | .seriesD d, [v, i] | .shuntD d, [v, i] => [.diode d v i]
  | .follower q, [vbe, ib, vce, ic, _] => [.npn q vbe ib vce ic]
  | .npnInv q p, [vbe, ib, vce, ic, _, _, v, i] => [.npn q vbe ib vce ic, .res p v i]
  | .nmosInv m p, [vgs, vds, id, _, v, i] => [.nmos m vgs vds id, .res p v i]
  | _, _ => []

def Chain.uses : Circuit → Trace → List (Use Rat)
  | p :: c, q :: t => p.uses q ++ Chain.uses c t
  | _, _ => []

theorem Stage.hasUse_iff {M : Model Rat} {P : Rat → Part → Prop} {s : Stage Rat} {p : Stage Part}
    (h : s.Rel P p) {S : Stage Itv} (hS : s.In S) (hp : S.powerB = true) {V1 I1 V2 I2 : Rat}
    {u : Use Rat} : s.HasUse M p V1 I1 V2 I2 u ↔ ∃ q, s.obs M V1 I1 V2 I2 q ∧ u ∈ p.uses q := by
  cases s <;> cases p <;> simp only [Stage.Rel] at h <;> cases S <;> simp only [Stage.Rel] at hS <;>
    simp only [Stage.powerB, reduceCtorEq] at hp <;> simp only [Stage.HasUse, Stage.obs]
  case follower => 
    constructor
    · rintro ⟨ic, a, b, rfl⟩; exact ⟨_, ⟨ic, a, b, rfl⟩, by simp [Stage.uses]⟩
    · rintro ⟨_, ⟨ic, a, b, rfl⟩, hu⟩; exact ⟨ic, a, b, by simpa [Stage.uses] using hu⟩
  case npnInv =>
    constructor
    · rintro ⟨ic, a, b, hu⟩; exact ⟨_, ⟨ic, a, b, rfl⟩, by simpa [Stage.uses, or_comm] using hu⟩
    · rintro ⟨_, ⟨ic, a, b, rfl⟩, hu⟩; exact ⟨ic, a, b, by simpa [Stage.uses, or_comm] using hu⟩
  case nmosInv =>
    constructor
    · rintro ⟨h0, ic, a, b, hu⟩
      exact ⟨_, ⟨h0, ic, a, b, rfl⟩, by simpa [Stage.uses, or_comm] using hu⟩
    · rintro ⟨_, ⟨h0, ic, a, b, rfl⟩, hu⟩
      exact ⟨h0, ic, a, b, by simpa [Stage.uses, or_comm] using hu⟩
  all_goals
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, by simp [Stage.uses]⟩
    · rintro ⟨_, ⟨a, rfl⟩, hu⟩; exact ⟨a, by simpa [Stage.uses] using hu⟩

theorem Chain.hasUse_iff {M : Model Rat} {P : Rat → Part → Prop} : ∀ {r : Chain Rat} {c : Circuit},
    r.Rel P c → ∀ {C : Chain Itv}, r.Rel (fun x (I : Itv) => x ∈ I) C → C.all Stage.powerB = true →
    ∀ {V1 I1 V2 I2 : Rat} {u : Use Rat}, Chain.HasUse M r c V1 I1 V2 I2 u ↔
      ∃ t, r.obs M V1 I1 V2 I2 t ∧ u ∈ c.uses t
  | [], [], _, _, _, _, _, _, _, _, _ => by simp [Chain.HasUse, Chain.uses]
  | s :: r, p :: c, ⟨h1, h2⟩, S :: C, ⟨h3, h4⟩, hp, V1, I1, V2, I2, u => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [Chain.HasUse, Stage.hasUse_iff h1 h3 hp.1, Chain.hasUse_iff h2 h4 hp.2]
    constructor
    · rintro ⟨Vm, Im, ⟨⟨q, a, hu⟩, b⟩ | ⟨a, t, b, hu⟩⟩
      · obtain ⟨t, b⟩ := Chain.den_iff_obs.1 b
        exact ⟨_, ⟨Vm, Im, q, t, rfl, a, b⟩, List.mem_append_left _ hu⟩
      · obtain ⟨q, a⟩ := Stage.den_iff_obs.1 a
        exact ⟨_, ⟨Vm, Im, q, t, rfl, a, b⟩, List.mem_append_right _ hu⟩
    · rintro ⟨_, ⟨Vm, Im, q, t, rfl, a, b⟩, hu⟩
      rcases List.mem_append.1 hu with hu | hu
      · exact ⟨Vm, Im, .inl ⟨⟨q, a, hu⟩, Chain.den_iff_obs.2 ⟨t, b⟩⟩⟩
      · exact ⟨Vm, Im, .inr ⟨Stage.den_iff_obs.2 ⟨q, a⟩, t, b, hu⟩⟩
  | _ :: _, _ :: _, _, [], h, _, _, _, _, _, _ => h.elim
  | [], _ :: _, h, _, _, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _, _, _ => h.elim

/-! ## Soundness -/

/-- `m` is at least the rating of `p`. -/
def Part.Under (p : Part) (m : Option Rat) : Prop := ∀ w, p.max = some w → ∃ n, m = some n ∧ w ≤ n

theorem Probe.Has.holds {p : Probe} {V I q : Rat} (h : p.Has V I q) (a : Quantity) (m : Option Rat) :
    Stress.Holds { what := a, w := p.w, above := p.above, max := m } q := ⟨h.1, h.2.1⟩
theorem Probe.Has.nonneg {p : Probe} {V I q : Rat} (h : p.Has V I q) : 0 ≤ q := h.2.2.2

theorem npn_total {vbe ib vce ic : Rat} {a b c d : Win} (h1 : vbe ∈ a) (h3 : vce ∈ c)
    (h4 : ib + ic ∈ d) (p1 : 0 ≤ vbe) (p2 : 0 ≤ ib) (p3 : 0 ≤ vce) (p4 : 0 ≤ ic)
    (h : vbe * ib + vce * ic ∈ b) : vbe * ib + vce * ic ∈ b.inter ((a.upper c).mul d) := by
  refine Win.mem_inter h ⟨?_, fun k hk => ?_⟩
  · have e : rmax 0 (a.upper c).lo = 0 := by simp [Win.upper, rmax]
    simp only [Win.mul, e, Rat.zero_mul]
    exact Rat.add_nonneg (Rat.mul_nonneg p1 p2) (Rat.mul_nonneg p3 p4)
  · simp only [Win.mul, Win.upper] at hk
    split at hk
    · rename_i m n hm hn
      split at hm
      · rename_i x y hx hy
        simp only [Option.some.injEq] at hm hk
        subst hk
        have a1 : vbe ≤ m := by have := h1.2 x hx; simp only [rmax] at hm; grind
        have a2 : vce ≤ m := by have := h3.2 y hy; simp only [rmax] at hm; grind
        have b1 := Rat.mul_le_mul_of_nonneg_right a1 p2
        have b2 := Rat.mul_le_mul_of_nonneg_right a2 p4
        have b3 := Rat.mul_le_mul_of_nonneg_left (h4.2 n hn) (Rat.le_trans p1 a1)
        grind
      · simp at hm
    · simp at hk

theorem All2.cons_inv {P : α → β → Prop} {as : List α} {b : β} {bs : List β} (h : All2 P as (b :: bs)) :
    ∃ a as', as = a :: as' ∧ P a b ∧ All2 P as' bs := by
  cases as with
  | nil => exact h.elim
  | cons a as => exact ⟨a, as, rfl, h.1, h.2⟩
theorem All2.nil_inv {P : α → β → Prop} {as : List α} (h : All2 P as []) : as = [] := by
  cases as with
  | nil => rfl
  | cons a as => exact h.elim

theorem All2.imp_mem {P Q : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 P as bs →
    (∀ a ∈ as, ∀ b, P a b → Q a b) → All2 Q as bs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩, h => ⟨h _ (by simp) _ h1, imp_mem h2 fun a ha => h a (by simp [ha])⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem All2.zip_mem {P Q : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 P as bs →
    All2 Q as bs → ∀ a ∈ as, ∃ b, P a b ∧ Q a b
  | [], _, _, _, _, ha => by simp at ha
  | _ :: _, _ :: _, ⟨h1, h2⟩, ⟨h3, h4⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, h1, h3⟩
    · exact zip_mem h2 h4 a ha
  | _ :: _, [], h, _, _, _ => h.elim

/-- Bounds `ss` on some quantities that respect `ss` exactly when the uses `us` are within `k` times
the ratings; `exact`: the ratings in `ss` are those of the parts, and not just upper bounds. -/
def Judges (k : Rat) (exact : Prop) (ss : List Stress) (us : List (Use Rat)) : Prop :=
  ∃ ys, All2 Stress.Holds ss ys ∧ (exact → All2 (Stress.Sat k) ss ys → ∀ u ∈ us, u.Within k) ∧
    ((∀ u ∈ us, u.Within k) → All2 (Stress.Sat k) ss ys)

theorem Judges.weaken {k : Rat} {e e' : Prop} {ss : List Stress} {us : List (Use Rat)}
    (h : Judges k e ss us) (he : e' → e) : Judges k e' ss us := by
  obtain ⟨ys, a, b, c⟩ := h
  exact ⟨ys, a, fun h => b (he h), c⟩

theorem Judges.append {k : Rat} {e : Prop} {us us' : List (Use Rat)} : ∀ {ss ss' : List Stress},
    Judges k e ss us → Judges k e ss' us' → Judges k e (ss ++ ss') (us ++ us') := by
  intro ss ss' ⟨ys, h1, h2, h3⟩ ⟨ys', h1', h2', h3'⟩
  have app : ∀ {P : Stress → Rat → Prop} {ss : List Stress} {ys : List Rat}, All2 P ss ys →
      All2 P ss' ys' → All2 P (ss ++ ss') (ys ++ ys') := by
    intro P ss
    induction ss with
    | nil => intro ys h h'; cases ys with
      | nil => exact h'
      | cons => exact h.elim
    | cons s ss ih => intro ys h h'; cases ys with
      | nil => exact h.elim
      | cons y ys => exact ⟨h.1, ih h.2 h'⟩
  have split : ∀ {P : Stress → Rat → Prop} {ss : List Stress} {ys : List Rat}, All2 Stress.Holds ss ys →
      All2 P (ss ++ ss') (ys ++ ys') → All2 P ss ys ∧ All2 P ss' ys' := by
    intro P ss
    induction ss with
    | nil => intro ys h h'; cases ys with
      | nil => exact ⟨trivial, h'⟩
      | cons => exact h.elim
    | cons s ss ih => intro ys h h'; cases ys with
      | nil => exact h.elim
      | cons y ys => obtain ⟨a, b⟩ := ih h.2 h'.2; exact ⟨⟨h'.1, a⟩, b⟩
  refine ⟨ys ++ ys', app h1 h1', fun he h u hu => ?_, fun h => ?_⟩
  · obtain ⟨a, b⟩ := split h1 h
    rcases List.mem_append.1 hu with hu | hu
    · exact h2 he a u hu
    · exact h2' he b u hu
  · exact app (h3 fun u hu => h u (List.mem_append_left _ hu))
      (h3' fun u hu => h u (List.mem_append_right _ hu))

theorem Stress.Sat.mono {k m n y : Rat} {a : Quantity} {w : Win} {b : Bool} (hk : 0 ≤ k)
    (h : m ≤ n) (hy : y ≤ k * m) : Stress.Sat k ⟨a, w, b, some n⟩ y :=
  ⟨n, rfl, Rat.le_trans hy (Rat.mul_le_mul_of_nonneg_left h hk)⟩
theorem Stress.Sat.rated {k m y : Rat} {a : Quantity} {w : Win} {b : Bool}
    (h : Stress.Sat k ⟨a, w, b, some m⟩ y) : y ≤ k * m := by
  obtain ⟨_, e, h⟩ := h; cases e; exact h

section
variable {k V I : Rat}

theorem res_judges (hk : 0 ≤ k) {r x y : Rat} {R : Itv} {p : Part} {m : Option Rat} {v i : Probe} (h0 : 0 < R.lo)
    (hr : r ∈ R) (hx : v.Has V I x) (hy : i.Has V I y) (e : x = r * y) (hm : p.Under m) :
    Judges k (m = p.max) (resStress R m v.w i.w) [.res p x y] := by
  refine ⟨[x * y], ⟨⟨mem_resPower h0 hr hx.1 hy.1 hx.nonneg hy.nonneg e, by simp⟩, trivial⟩, ?_, ?_⟩
  · rintro rfl ⟨⟨w, hw, hle⟩, -⟩ u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨w, hw, hle⟩
  · intro h
    obtain ⟨w, hw, hle⟩ := h _ (List.mem_singleton.2 rfl)
    obtain ⟨n, rfl, hn⟩ := hm w hw
    exact ⟨Stress.Sat.mono hk hn hle, trivial⟩

theorem diode_judges {x y : Rat} {d : Diode} {e : Prop} {v i : Probe} (hx : v.Has V I x)
    (hy : i.Has V I y) : Judges k e (diodeStress d v i) [.diode d x y] := by
  refine ⟨[x * y, y], ⟨⟨Win.mem_mul hx.1 hy.1 hx.nonneg hy.nonneg, by simp⟩, hy.holds _ _, trivial⟩,
    ?_, fun h => ?_⟩
  · rintro - ⟨h1, h2, -⟩ u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨h1.rated, h2.rated⟩
  · have := h _ (List.mem_singleton.2 rfl)
    exact ⟨⟨_, rfl, this.1⟩, ⟨_, rfl, this.2⟩, trivial⟩

theorem npn_judges {a b c d : Rat} {q : Bjt} {e : Prop} {vbe ib vce ic ie : Probe} {p : Win}
    (ha : vbe.Has V I a) (hb : ib.Has V I b) (hc : vce.Has V I c) (hd : ic.Has V I d)
    (he : ie.Has V I (b + d)) (hp : c * d ∈ p) :
    Judges k e (npnStress q vbe ib vce ie p) [.npn q a b c d] := by
  refine ⟨[a * b + c * d, c, b + d], ⟨⟨npn_total ha.1 hc.1 he.1 ha.nonneg hb.nonneg hc.nonneg hd.nonneg
    (Win.mem_add (Win.mem_mul ha.1 hb.1 ha.nonneg hb.nonneg) hp), by simp⟩, hc.holds _ _, he.holds _ _,
    trivial⟩, ?_, fun h => ?_⟩
  · rintro - ⟨h1, h2, h3, -⟩ u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨h1.rated, h2.rated, h3.rated⟩
  · have := h _ (List.mem_singleton.2 rfl)
    exact ⟨⟨_, rfl, this.1⟩, ⟨_, rfl, this.2.1⟩, ⟨_, rfl, this.2.2⟩, trivial⟩

theorem nmos_judges {a b c : Rat} {m : Mosfet} {e : Prop} {vgs vds id : Probe} {p : Win}
    (ha : vgs.Has V I a) (hb : vds.Has V I b) (hc : id.Has V I c) (hp : b * c ∈ p) :
    Judges k e (nmosStress m vgs vds id p) [.nmos m a b c] := by
  refine ⟨[b * c, b, c, a], ⟨⟨hp, by simp⟩, hb.holds _ _, hc.holds _ _, ha.holds _ _, trivial⟩,
    ?_, fun h => ?_⟩
  · rintro - ⟨h1, h2, h3, h4, -⟩ u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨h1.rated, h2.rated, h3.rated, h4.rated⟩
  · have := h _ (List.mem_singleton.2 rfl)
    exact ⟨⟨_, rfl, this.1⟩, ⟨_, rfl, this.2.1⟩, ⟨_, rfl, this.2.2.1⟩, ⟨_, rfl, this.2.2.2⟩, trivial⟩

/-- The stresses of a stage judge its uses. -/
theorem Stage.stresses_judge (hk : 0 ≤ k) {s : Stage Rat} {p : Stage Part} {S : Stage Itv} {L : Stage (Option Rat)}
    {P : Rat → Part → Prop} (h : s.Rel P p) (hS : s.In S) (hp : S.powerB = true)
    (hL : p.Rel Part.Under L) {R : Itv} {V1 I1 V2 I2 : Rat} {q : List Rat}
    (hq : s.obs (.dc R) V1 I1 V2 I2 q) {ps : List Probe} (hf : All2 (fun p q => Probe.Has p V I q) ps q) :
    Judges k (L = p.map Part.max) (S.stresses L ps) (p.uses q) := by
  cases s <;> cases p <;> simp only [Stage.Rel] at h <;> cases S <;> simp only [Stage.Rel] at hS <;>
    cases L <;> simp only [Stage.Rel] at hL <;> simp only [Stage.powerB, reduceCtorEq] at hp <;>
    simp only [Stage.obs, Stage.den, Model.dc, id] at hq
  case series =>
    obtain ⟨⟨e, -⟩, rfl⟩ := hq
    obtain ⟨v, _, rfl, hv, hf⟩ := hf.cons_inv
    obtain ⟨i, _, rfl, hi, hf⟩ := hf.cons_inv
    obtain rfl := hf.nil_inv
    simp only [decide_eq_true_eq] at hp
    exact (res_judges hk hp hS hv hi e hL).weaken fun h => by injection h
  case shunt =>
    obtain ⟨⟨-, e⟩, rfl⟩ := hq
    obtain ⟨v, _, rfl, hv, hf⟩ := hf.cons_inv
    obtain ⟨i, _, rfl, hi, hf⟩ := hf.cons_inv
    obtain rfl := hf.nil_inv
    simp only [decide_eq_true_eq] at hp
    exact (res_judges hk hp hS hv hi e hL).weaken fun h => by injection h
  case shuntC c d _ m =>
    obtain ⟨-, rfl⟩ := hq
    obtain ⟨v, _, rfl, hv, hf⟩ := hf.cons_inv
    obtain ⟨i, _, rfl, hi, hf⟩ := hf.cons_inv
    obtain rfl := hf.nil_inv
    refine ⟨[V1], ⟨⟨hv.1, by simp⟩, trivial⟩, fun e h u hu => ?_, fun h => ?_⟩
    · simp only [Stage.map, Stage.shuntC.injEq] at e
      subst e
      obtain ⟨⟨w, hw, hle⟩, -⟩ := h
      simp only [Stage.uses, List.mem_singleton] at hu
      subst hu
      exact ⟨w, hw, by have := hv.nonneg; grind, hle⟩
    · obtain ⟨w, hw, -, hle⟩ := h _ (List.mem_singleton.2 rfl)
      obtain ⟨n, rfl, hn⟩ := hL w hw
      exact ⟨Stress.Sat.mono hk hn hle, trivial⟩
  case seriesL c d _ m =>
    obtain ⟨-, rfl⟩ := hq
    obtain ⟨v, _, rfl, hv, hf⟩ := hf.cons_inv
    obtain ⟨i, _, rfl, hi, hf⟩ := hf.cons_inv
    obtain rfl := hf.nil_inv
    refine ⟨[I1], ⟨⟨hi.1, by simp⟩, trivial⟩, fun e h u hu => ?_, fun h => ?_⟩
    · simp only [Stage.map, Stage.seriesL.injEq] at e
      subst e
      obtain ⟨⟨w, hw, hle⟩, -⟩ := h
      simp only [Stage.uses, List.mem_singleton] at hu
      subst hu
      exact ⟨w, hw, by have := hi.nonneg; grind, hle⟩
    · obtain ⟨w, hw, -, hle⟩ := h _ (List.mem_singleton.2 rfl)
      obtain ⟨n, rfl, hn⟩ := hL w hw
      exact ⟨Stress.Sat.mono hk hn hle, trivial⟩
  case seriesD =>
    subst hL
    obtain ⟨-, rfl⟩ := hq
    obtain ⟨v, _, rfl, hv, hf⟩ := hf.cons_inv
    obtain ⟨i, _, rfl, hi, hf⟩ := hf.cons_inv
    obtain rfl := hf.nil_inv
    exact diode_judges hv hi
  case shuntD =>
    subst hL
    obtain ⟨-, rfl⟩ := hq
    obtain ⟨v, _, rfl, hv, hf⟩ := hf.cons_inv
    obtain ⟨i, _, rfl, hi, hf⟩ := hf.cons_inv
    obtain rfl := hf.nil_inv
    exact diode_judges hv hi
  case follower =>
    subst hL
    obtain ⟨ic, -, -, rfl⟩ := hq
    obtain ⟨_, _, rfl, h1, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h2, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h3, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h4, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h5, hf⟩ := hf.cons_inv
    obtain rfl := hf.nil_inv
    exact npn_judges h1 h2 h3 h4 h5 (Win.mem_mul h3.1 h4.1 h3.nonneg h4.nonneg)
  case npnInv =>
    obtain ⟨rfl, hL⟩ := hL
    obtain ⟨ic, -, e, rfl⟩ := hq
    obtain ⟨_, _, rfl, h1, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h2, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h3, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h4, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h5, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h6, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h7, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h8, hf⟩ := hf.cons_inv
    obtain rfl := hf.nil_inv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ((npn_judges h1 h2 h3 h4 h5 (Win.mem_inter (Win.mem_mul h3.1 h4.1 h3.nonneg h4.nonneg) h6.1)).append
      (res_judges hk hp.2 hS.2 h7 h8 e hL)).weaken fun h => by injection h
  case nmosInv =>
    obtain ⟨rfl, hL⟩ := hL
    obtain ⟨-, id, -, e, rfl⟩ := hq
    obtain ⟨_, _, rfl, h1, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h2, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h3, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h4, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h5, hf⟩ := hf.cons_inv
    obtain ⟨_, _, rfl, h6, hf⟩ := hf.cons_inv
    obtain rfl := hf.nil_inv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ((nmos_judges h1 h2 h3 (Win.mem_inter (Win.mem_mul h2.1 h3.1 h2.nonneg h3.nonneg) h4.1)).append
      (res_judges hk hp.2 hS.2 h5 h6 e hL)).weaken fun h => by injection h
end

/-! ## Whole circuits -/

/-- Largest ratings the parts of a chain may have: `none` if unknown. -/
abbrev Ratings := Chain (Option Rat)
def Circuit.ratings (c : Circuit) : Ratings := List.map (Stage.map Part.max) c

/-- The stresses of every stage, from the probes of a region behind it. -/
def Chain.stresses : Chain Itv → Ratings → List (List Probe) → List Stress
  | S :: C, m :: L, p :: ps => S.stresses m p ++ Chain.stresses C L ps
  | _, _, _ => []

theorem Chain.stresses_judge {k V I : Rat} (hk : 0 ≤ k) {P : Rat → Part → Prop} {R : Itv} :
    ∀ {r : Chain Rat} {c : Circuit}, r.Rel P c → ∀ {C : Chain Itv}, r.Rel (fun x (I : Itv) => x ∈ I) C →
      C.all Stage.powerB = true → ∀ {L : Ratings}, c.Rel Part.Under L →
      ∀ {V1 I1 V2 I2 : Rat} {t : Trace}, r.obs (.dc R) V1 I1 V2 I2 t →
      ∀ {ps : List (List Probe)}, Fits V I ps t →
      Judges k (L = c.ratings) (C.stresses L ps) (c.uses t)
  | [], [], _, [], _, _, [], _, _, _, _, _, _, _, _, _ =>
    ⟨[], trivial, fun _ _ => by simp [Chain.uses], fun _ => trivial⟩
  | s :: r, p :: c, ⟨h1, h2⟩, S :: C, ⟨h3, h4⟩, hp, m :: L, ⟨h5, h6⟩, _, _, _, _, _,
      ⟨_, _, q, t, rfl, a, b⟩, ps, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨p', ps, rfl, hf1, hf2⟩ := hf.cons_inv
    exact ((Stage.stresses_judge hk h1 h3 hp.1 h5 a hf1).weaken fun h => (List.cons.inj h).1).append
      ((stresses_judge hk h2 h4 hp.2 h6 b hf2).weaken fun h => (List.cons.inj h).2)
  | [], _ :: _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _, _, _, _, _, _, _, _ => h.elim
  | [], _, _, _ :: _, h, _, _, _, _, _, _, _, _, _, _, _ => h.elim
  | _ :: _, _, _, [], h, _, _, _, _, _, _, _, _, _, _, _ => h.elim
  | _, [], _, _, _, _, _ :: _, h, _, _, _, _, _, _, _, _ => h.elim
  | _, _ :: _, _, _, _, _, [], h, _, _, _, _, _, _, _, _ => h.elim

end ElectroLean

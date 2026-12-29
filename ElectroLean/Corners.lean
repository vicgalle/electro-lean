import ElectroLean.Spec
import ElectroLean.Packed
/-!
# Tight worst-case AC analysis of passive circuits

Interval arithmetic forgets that the same component appears in many places, which is hopeless for a
ladder of seven reactances. This file is exact about components instead. A passive circuit is a list
of *arms*, each a series impedance or a shunt admittance that is a constant, proportional to `s = jω`
or proportional to `1 / s`. The attenuation `D = Vsource / Vout` is affine in each of these values
separately, so

* a convex set of the complex plane that contains `D` at all *corners* of the tolerance box contains
  it everywhere (`walk_sound`): a disc for a lower bound on the gain, a half-plane that excludes the
  origin for an upper bound;
* at a corner `D` is a polynomial in `s` with known coefficients, and membership for a whole band is
  the sign of a polynomial in `ω²`. In the variable `τ ≥ 0` with `ω² = (p + q τ) / (1 + τ)`, which
  runs through the band `[p, q)`, non-negative (Bernstein) coefficients suffice. Polynomials are
  packed into integers (`Rep`), so a corner costs the kernel a few multiplications;
* source and load resistance need no corners: passivity makes `|D|` monotone in both (`mag_mono`),
  and no passive circuit exceeds the available power of its source (`mag_available`).
-/
namespace ElectroLean

/-! ## Arms -/

/-- How an impedance or admittance depends on frequency: `v`, `v s` or `v / s`. -/
inductive CornerKind where
  | const | up | down
  deriving DecidableEq, Repr

/-- A series impedance or a shunt admittance. -/
structure CornerArm (α : Type) where
  shunt : Bool
  kind : CornerKind
  val : α
  deriving Repr

/-- Impedance (or admittance) at angular frequency `ω`. -/
def CornerKind.imm (ω : Rat) : CornerKind → Rat → Cx
  | .const, v => ⟨v, 0⟩
  | .up, v => ⟨0, ω * v⟩
  | .down, v => ⟨0, -(1 / ω * v)⟩

def CornerArm.imm (a : CornerArm Rat) (ω : Rat) : Cx := a.kind.imm ω a.val

/-- `(V1, I1)` per unit of `V2`, given the same for the rest of the chain. -/
def CornerArm.row (ω : Rat) (p : Cx × Cx) (a : CornerArm Rat) : Cx × Cx :=
  if a.shunt then (p.1, p.2 + a.imm ω * p.1) else (p.1 + a.imm ω * p.2, p.2)

def Arms.row (ω : Rat) : List (CornerArm Rat) → Cx × Cx
  | [] => (1, 0)
  | a :: as => a.row ω (Arms.row ω as)

/-- A passive stage as an arm; `inv` inverts a component value. -/
def Stage.arm (inv : α → α) : Stage α → Option (CornerArm α)
  | .series r => some ⟨false, .const, r⟩
  | .shunt r => some ⟨true, .const, inv r⟩
  | .shuntC c => some ⟨true, .up, c⟩
  | .seriesC c => some ⟨false, .down, inv c⟩
  | .seriesL l => some ⟨false, .up, l⟩
  | .shuntL l => some ⟨true, .down, inv l⟩
  | _ => none

def Chain.arms (inv : α → α) (c : Chain α) : List (CornerArm α) := c.filterMap (Stage.arm inv)

theorem Chain.arms_row (ω : Rat) : ∀ {c : Chain Rat}, c.Pos → c.passive = true →
    c.acRow ω = Arms.row ω (c.arms (1 / ·))
  | [], _, _ => rfl
  | s :: c, h, hp => by
    simp only [Chain.passive, List.all_cons, Bool.and_eq_true] at hp
    have ih := arms_row ω (c := c) (fun x hx => h x (by simp [hx])) hp.2
    have hs := h s (by simp)
    have inv (x : Rat) : 1 / (ω * x) = 1 / ω * (1 / x) := by grind
    cases s <;> simp only [Stage.Pos, Stage.active, Bool.not_true, Bool.false_eq_true,
      false_and] at hs hp <;>
      simp only [Chain.acRow, Stage.acRow, Chain.arms, List.filterMap_cons, Stage.arm, Arms.row,
        CornerArm.row, CornerArm.imm, CornerKind.imm, ih, jw, jwInv, Cx.ofRat, if_true, Bool.false_eq_true, if_false,
        inv]

/-! ## Passivity -/

/-- Real part of `a * conj b`. -/
def Cx.dot (a b : Cx) : Rat := a.re * b.re + a.im * b.im

/-- `p₁ · f₁ + p₂ · f₂`. -/
def pair (f p : Cx × Cx) : Cx := f.1 * p.1 + f.2 * p.2

/-- An arm seen from the source side. -/
def CornerArm.fwd (m : Cx) (shunt : Bool) (f : Cx × Cx) : Cx × Cx :=
  if shunt then (f.1 + m * f.2, f.2) else (f.1, f.2 + m * f.1)

theorem pair_row (ω : Rat) (a : CornerArm Rat) (f p : Cx × Cx) :
    pair f (a.row ω p) = pair (CornerArm.fwd (a.imm ω) a.shunt f) p := by
  cases h : a.shunt <;> simp only [pair, CornerArm.row, CornerArm.fwd, h, if_true, Bool.false_eq_true, if_false]
    <;> grind

/-- Resistances and conductances are not negative. -/
def CornerArm.Passive (a : CornerArm Rat) : Prop := 0 ≤ a.val

theorem CornerArm.imm_re {a : CornerArm Rat} (h : a.Passive) (ω : Rat) : 0 ≤ (a.imm ω).re := by
  simp only [CornerArm.imm]
  cases a.kind
  · exact h
  · exact Rat.le_refl
  · exact Rat.le_refl

theorem Cx.dot_step (m a b : Cx) :
    Cx.dot (a + m * b) b = Cx.dot a b + m.re * b.normSq ∧
    Cx.dot b (a + m * b) = Cx.dot b a + m.re * b.normSq := by
  simp only [Cx.dot, Cx.normSq, Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im]
  constructor <;> grind

/-- An ideal conductance `g` at the output. -/
def CornerArm.load (g : Rat) : CornerArm Rat := ⟨true, .const, g⟩

/-- The input absorbs at least the power that goes into the load. -/
theorem row_power {ω g : Rat} : ∀ {as : List (CornerArm Rat)}, (∀ a ∈ as, a.Passive) →
    g ≤ (Arms.row ω (as ++ [.load g])).1.dot (Arms.row ω (as ++ [.load g])).2
  | [], _ => by
    simp only [List.nil_append, Arms.row, CornerArm.row, CornerArm.load, CornerArm.imm, CornerKind.imm, Cx.dot, if_true,
      Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im, Cx.one_re, Cx.one_im, Cx.zero_re, Cx.zero_im]
    grind
  | a :: as, h => by
    have ih := row_power (ω := ω) (g := g) (as := as) (fun x hx => h x (by simp [hx]))
    simp only [List.cons_append, Arms.row, CornerArm.row]
    generalize Arms.row ω (as ++ [.load g]) = p at *
    have hm := a.imm_re (h a (by simp)) ω
    have h1 := Rat.mul_nonneg hm (Cx.normSq_nonneg p.1)
    have h2 := Rat.mul_nonneg hm (Cx.normSq_nonneg p.2)
    split
    · rw [(Cx.dot_step _ _ _).2]; grind
    · rw [(Cx.dot_step _ _ _).1]; grind

theorem mag_step (a b : Cx) (x : Rat) :
    (a + .ofRat x * b).normSq = a.normSq + 2 * (x * a.dot b) + x * x * b.normSq := by
  simp only [Cx.normSq, Cx.dot, Cx.ofRat, Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im]; grind

theorem mag_step_mono {a b : Cx} (h : 0 ≤ a.dot b) {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (a + .ofRat x * b).normSq ≤ (a + .ofRat y * b).normSq := by
  rw [mag_step, mag_step]
  have h1 := Rat.mul_le_mul_of_nonneg_right hxy h
  have h2 : x * x ≤ y * y := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hxy hx)
    (Rat.mul_le_mul_of_nonneg_right hxy (Rat.le_trans hx hxy))
  have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Cx.normSq_nonneg b)
  grind

/-- `|Vsource / Vout|²` with source resistance `Z` and load conductance `g`. -/
def mag (ω Z : Rat) (as : List (CornerArm Rat)) (g : Rat) : Rat :=
  ((Arms.row ω (as ++ [.load g])).1 + .ofRat Z * (Arms.row ω (as ++ [.load g])).2).normSq

theorem mag_mono_load {ω g g' : Rat} (hg : 0 ≤ g) (h' : g ≤ g') : ∀ {as : List (CornerArm Rat)},
    (∀ a ∈ as, a.Passive) → ∀ {f : Cx × Cx}, 0 ≤ f.1.dot f.2 →
    (pair f (Arms.row ω (as ++ [.load g]))).normSq ≤ (pair f (Arms.row ω (as ++ [.load g']))).normSq
  | [], _, f, hf => by
    have e (x : Rat) : pair f (Arms.row ω [.load x]) = f.1 + .ofRat x * f.2 := by
      simp only [Arms.row, CornerArm.row, CornerArm.load, CornerArm.imm, CornerKind.imm, pair, if_true, ← Cx.ofRat.eq_1]
      grind
    simp only [List.nil_append, e]
    exact mag_step_mono hf hg h'
  | a :: as, h, f, hf => by
    simp only [List.cons_append, Arms.row, pair_row]
    apply mag_mono_load hg h' (fun x hx => h x (by simp [hx]))
    have hm := a.imm_re (h a (by simp)) ω
    have h1 := Rat.mul_nonneg hm (Cx.normSq_nonneg f.1)
    have h2 := Rat.mul_nonneg hm (Cx.normSq_nonneg f.2)
    unfold CornerArm.fwd
    split
    · rw [(Cx.dot_step _ _ _).1]; grind
    · rw [(Cx.dot_step _ _ _).2]; grind

theorem mag_eq (ω Z : Rat) (as : List (CornerArm Rat)) (g : Rat) :
    mag ω Z as g = (pair (1, .ofRat Z) (Arms.row ω (as ++ [.load g]))).normSq := by
  simp only [mag, pair]; congr 1; grind

/-- The attenuation of a passive circuit grows with source resistance and load conductance. -/
theorem mag_mono {ω Z Z' g g' : Rat} (hZ : 0 ≤ Z) (hZ' : Z ≤ Z') (hg : 0 ≤ g) (hg' : g ≤ g')
    {as : List (CornerArm Rat)} (h : ∀ a ∈ as, a.Passive) : mag ω Z as g ≤ mag ω Z' as g' := by
  refine Rat.le_trans (mag_step_mono (Rat.le_trans hg (row_power h)) hZ hZ') ?_
  have := mag_mono_load (ω := ω) hg hg' h (f := (1, .ofRat Z'))
    (by simp only [Cx.dot, Cx.ofRat, Cx.one_re, Cx.one_im]; grind)
  rwa [← mag_eq, ← mag_eq] at this

/-- No passive circuit delivers more than the available power of the source. -/
theorem mag_available {ω Z g : Rat} (hZ : 0 ≤ Z) {as : List (CornerArm Rat)} (h : ∀ a ∈ as, a.Passive) :
    4 * (Z * g) ≤ mag ω Z as g := by
  have h1 := row_power (ω := ω) (g := g) h
  unfold mag
  generalize Arms.row ω (as ++ [.load g]) = p at *
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hZ
  have h3 := Cx.normSq_nonneg (p.1 + .ofRat (-Z) * p.2)
  rw [mag_step] at *
  grind

/-! ## Convexity -/

/-- `Q` is a convex set. -/
def Cvx (Q : Cx → Prop) : Prop :=
  ∀ a b t, 0 ≤ t → t ≤ 1 → Q a → Q b → Q (.ofRat t * a + .ofRat (1 - t) * b)

theorem cvx_disc (r : Rat) : Cvx fun D => D.normSq ≤ r := by
  intro a b t h0 h1 ha hb
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg h0 (b := 1 - t) (by grind)) (Cx.normSq_nonneg (a - b))
  have h3 := Rat.mul_le_mul_of_nonneg_left ha h0
  have h4 := Rat.mul_le_mul_of_nonneg_left hb (c := 1 - t) (by grind)
  have e : (Cx.ofRat t * a + .ofRat (1 - t) * b).normSq =
      t * a.normSq + (1 - t) * b.normSq - t * (1 - t) * (a - b).normSq := by
    simp only [Cx.normSq, Cx.ofRat, Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im, Cx.sub_re, Cx.sub_im]
    grind
  grind

/-- A half-plane, in coordinates scaled and rotated by `c`. -/
theorem cvx_half (c : Cx) (u v r : Rat) : Cvx fun D => r ≤ u * (c * D).re + v * (c * D).im := by
  intro a b t h0 h1 ha hb
  have h3 := Rat.mul_le_mul_of_nonneg_left ha h0
  have h4 := Rat.mul_le_mul_of_nonneg_left hb (c := 1 - t) (by grind)
  simp only [Cx.ofRat, Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im] at *
  grind

theorem between {x lo hi : Rat} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = t * lo + (1 - t) * hi := by
  by_cases h : lo = hi
  · exact ⟨1, by grind, by grind, by grind⟩
  · have hd : 0 < hi - lo := by grind
    refine ⟨(hi - x) / (hi - lo), Itv.div_nonneg (by grind) hd, ?_, by grind⟩
    have := Itv.div_nonneg (a := x - lo) (b := hi - lo) (by grind) hd
    have : (hi - x) / (hi - lo) + (x - lo) / (hi - lo) = 1 := by grind
    grind

/-! ## Corners as polynomials -/

/-- An arm whose value is between `lo / den` and `hi / den`. -/
structure Step where
  shunt : Bool
  kind : CornerKind
  lo : Nat
  hi : Nat
  den : Nat
  deriving Repr

def Step.Fits (a : CornerArm Rat) (s : Step) : Prop :=
  a.shunt = s.shunt ∧ a.kind = s.kind ∧ 0 < s.den ∧ s.lo ≤ a.val * s.den ∧ a.val * s.den ≤ s.hi

/-- An enclosure with about 20 significant bits, exact if the value is known exactly. -/
def Step.of (a : CornerArm Itv) : Step :=
  if a.val.lo = a.val.hi then
    ⟨a.shunt, a.kind, a.val.lo.num.toNat, a.val.lo.num.toNat, a.val.lo.den⟩
  else
    let d : Nat := 2 ^ Nat.log2 (1048576 / a.val.lo).floor.toNat
    ⟨a.shunt, a.kind, (a.val.lo * d).floor.toNat, (-(-(a.val.hi * d)).floor).toNat, d⟩

theorem num_eq (q : Rat) : (q.num : Rat) = q * q.den := by
  have h := Rat.num_divInt_den q
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at h
  have : (0 : Rat) < q.den := by exact_mod_cast q.den_pos
  grind

theorem toNat_le {i : Int} {x : Rat} (hx : 0 ≤ x) (h : (i : Rat) ≤ x) : (i.toNat : Rat) ≤ x := by
  rcases Int.le_total 0 i with h0 | h0
  · rw [← Rat.intCast_natCast, Int.toNat_of_nonneg h0]; exact h
  · rw [Int.toNat_of_nonpos h0]; exact hx

theorem le_toNat {i : Int} {x : Rat} (h : x ≤ i) : x ≤ (i.toNat : Rat) := by
  rw [← Rat.intCast_natCast]
  exact Rat.le_trans h (Rat.intCast_le_intCast.2 (Int.self_le_toNat i))

theorem Step.of_fits {a : CornerArm Rat} {A : CornerArm Itv} (h1 : a.shunt = A.shunt) (h2 : a.kind = A.kind)
    (h0 : 0 ≤ A.val.lo) (h : a.val ∈ A.val) : Step.Fits a (.of A) := by
  unfold Step.of
  split
  · rename_i e
    have e : a.val = A.val.lo := by rw [Itv.mem_def] at h; grind
    have hn := Rat.mul_nonneg h0 (Rat.natCast_nonneg (a := A.val.lo.den))
    refine ⟨h1, h2, A.val.lo.den_pos, ?_, ?_⟩ <;> rw [e]
    · exact toNat_le hn (by rw [num_eq]; exact Rat.le_refl)
    · exact le_toNat (by rw [num_eq]; exact Rat.le_refl)
  · have hd : 0 < 2 ^ Nat.log2 (1048576 / A.val.lo).floor.toNat := Nat.pow_pos (by decide)
    have hd' := Rat.natCast_nonneg (a := 2 ^ Nat.log2 (1048576 / A.val.lo).floor.toNat)
    generalize 2 ^ Nat.log2 (1048576 / A.val.lo).floor.toNat = d at *
    have h3 := Rat.mul_le_mul_of_nonneg_right h.1 hd'
    have h4 := Rat.mul_le_mul_of_nonneg_right h.2 hd'
    have h5 := Rat.floor_le (A.val.lo * d)
    have h6 := Rat.floor_le (-(A.val.hi * d))
    have h7 := Rat.mul_nonneg h0 hd'
    exact ⟨h1, h2, hd, toNat_le (by grind) (by grind),
      le_toNat (by simp only [Rat.intCast_neg]; grind)⟩

/-- A complex polynomial at `jυ`, packed: real part `a - b`, imaginary part `υ (c - d)`. Natural
numbers are what the kernel is fast at. -/
structure Pk where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Pk.re (p : Pk) : Int := p.a - p.b
def Pk.im (p : Pk) : Int := p.c - p.d

def Pk.add (p q : Pk) : Pk := ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩
def Pk.scale (x : Nat) (p : Pk) : Pk := ⟨x * p.a, x * p.b, x * p.c, x * p.d⟩
/-- Multiplication by `x S jυ`, where `Y` stands for `S υ²`. -/
def Pk.turn (S Y x : Nat) (p : Pk) : Pk := ⟨x * Y * p.d, x * Y * p.c, x * S * p.a, x * S * p.b⟩

theorem Pk.add_eq (p q : Pk) : (p.add q).re = p.re + q.re ∧ (p.add q).im = p.im + q.im := by
  simp only [Pk.add, Pk.re, Pk.im]; omega
theorem Pk.scale_eq (x : Nat) (p : Pk) : (p.scale x).re = x * p.re ∧ (p.scale x).im = x * p.im := by
  simp only [Pk.scale, Pk.re, Pk.im, Int.natCast_mul]; grind
theorem Pk.turn_eq (S Y x : Nat) (p : Pk) :
    (p.turn S Y x).re = -(x * Y * p.im) ∧ (p.turn S Y x).im = x * S * p.re := by
  simp only [Pk.turn, Pk.re, Pk.im, Int.natCast_mul]; grind

/-- Scaled polynomial of the quantity the arm leaves alone. -/
def Step.keep (S Y : Nat) (s : Step) (x : Pk) : Pk :=
  match s.kind with
  | .const => x.scale s.den
  | .up => x.scale (s.den * S)
  | .down => x.turn S Y s.den

/-- Scaled polynomial of `y + m x`, where `m` is the arm with value `v / den`. -/
def Step.next (S Y : Nat) (s : Step) (v : Nat) (x y : Pk) : Pk :=
  match s.kind with
  | .const => (y.scale s.den).add (x.scale v)
  | .up => (y.scale (s.den * S)).add (x.turn S Y v)
  | .down => (y.turn S Y s.den).add (x.scale (v * S))

/-- Does `leaf` accept the attenuation at every corner? `q₁` and `q₂` are the polynomials collected
from the source side. -/
def walk (S Y : Nat) (leaf : Pk → Bool) : List Step → Pk → Pk → Bool
  | [], q₁, _ => leaf q₁
  | s :: ss, q₁, q₂ =>
    let go (v : Nat) : Bool := match s.shunt with
      | true => walk S Y leaf ss (s.next S Y v q₂ q₁) (s.keep S Y q₂)
      | false => walk S Y leaf ss (s.keep S Y q₁) (s.next S Y v q₁ q₂)
    go s.lo && (Nat.beq s.lo s.hi || go s.hi)

/-- What packed numbers mean at frequency `υ`: `S` is `σ` and `Y` is `σ υ²`. -/
structure Grid (X : Nat) (τ υ : Rat) (K : Nat) (S Y : Nat) (σ : Rat) : Prop where
  pos : 0 < σ
  one : 1 ≤ K
  S : Rep X τ K S σ
  Y : Rep X τ K Y (σ * (υ * υ))

/-- `p` represents the complex number `w`. -/
def Pk.Is (X : Nat) (τ υ : Rat) (B : Nat) (p : Pk) (w : Cx) : Prop :=
  Rep X τ B p.re w.re ∧ ∃ i, Rep X τ B p.im i ∧ w.im = υ * i

section Walk
variable {X : Nat} {τ υ : Rat} {K : Nat} {S Y : Nat} {σ : Rat} {B B' : Nat} {p q : Pk} {w w' : Cx}

theorem Pk.Is.mono (h : p.Is X τ υ B w) (hB : B ≤ B') : p.Is X τ υ B' w :=
  let ⟨h1, i, h2, h3⟩ := h; ⟨h1.mono hB, i, h2.mono hB, h3⟩

theorem Pk.Is.add (h : p.Is X τ υ B w) (h' : q.Is X τ υ B' w') :
    (p.add q).Is X τ υ (B + B') (w + w') := by
  obtain ⟨h1, i, h2, h3⟩ := h
  obtain ⟨k1, j, k2, k3⟩ := h'
  rw [Pk.Is, (Pk.add_eq p q).1, (Pk.add_eq p q).2]
  exact ⟨h1.add k1, i + j, h2.add k2, by rw [Cx.add_im, h3, k3]; grind⟩

theorem Pk.Is.scale (h : p.Is X τ υ B w) {a A : Nat} {r : Rat} (ha : Rep X τ A a r) :
    (p.scale a).Is X τ υ (A * B) (.ofRat r * w) := by
  obtain ⟨h1, i, h2, h3⟩ := h
  rw [Pk.Is, (Pk.scale_eq a p).1, (Pk.scale_eq a p).2]
  refine ⟨?_, r * i, ha.mul h2, ?_⟩
  · have := ha.mul h1
    simpa only [Cx.ofRat, Cx.mul_re, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  · simp only [Cx.ofRat, Cx.mul_im, h3]; grind

theorem Pk.Is.turn (G : Grid X τ υ K S Y σ) (h : p.Is X τ υ B w) (a : Nat) :
    (p.turn S Y a).Is X τ υ (a * K * B) (.ofRat a * ⟨0, σ * υ⟩ * w) := by
  obtain ⟨h1, i, h2, h3⟩ := h
  rw [Pk.Is, (Pk.turn_eq S Y a p).1, (Pk.turn_eq S Y a p).2]
  refine ⟨?_, a * σ * w.re, ((Rep.nat a).mul G.S).mul h1, ?_⟩
  · have := (((Rep.nat a).mul G.Y).mul h2).neg
    have e : (Cx.ofRat a * ⟨0, σ * υ⟩ * w).re = -(a * (σ * (υ * υ)) * i) := by
      simp only [Cx.ofRat, Cx.mul_re, Cx.mul_im, h3]; grind
    rwa [e]
  · simp only [Cx.ofRat, Cx.mul_re, Cx.mul_im]; grind

/-- What an arm multiplies the common denominator by. -/
def Step.mult (σ υ : Rat) (s : Step) : Cx :=
  match s.kind with
  | .const => .ofRat s.den
  | .up => .ofRat (s.den * σ)
  | .down => .ofRat s.den * ⟨0, σ * υ⟩

def Steps.mult (σ υ : Rat) : List Step → Cx
  | [] => 1
  | s :: ss => s.mult σ υ * Steps.mult σ υ ss

/-- Bounds the growth of coefficients. -/
def Step.size (K : Nat) (s : Step) : Nat := (s.den + s.lo + s.hi) * K

def Steps.size (K : Nat) : List Step → Nat
  | [] => 1
  | s :: ss => s.size K * Steps.size K ss

theorem Step.keep_is (G : Grid X τ υ K S Y σ) (s : Step) (h : p.Is X τ υ B w) :
    (s.keep S Y p).Is X τ υ (s.size K * B) (s.mult σ υ * w) := by
  have e : s.den * K ≤ s.size K := Nat.mul_le_mul_right _ (by omega)
  have e1 : s.den ≤ s.size K :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ G.one) e
  unfold Step.keep Step.mult
  cases s.kind
  · exact (h.scale (.nat s.den)).mono (Nat.mul_le_mul_right _ e1)
  · exact (h.scale ((Rep.nat s.den).mul G.S)).mono (Nat.mul_le_mul_right _ e)
  · exact (h.turn G s.den).mono (Nat.mul_le_mul_right _ e)

theorem Step.next_is (G : Grid X τ υ K S Y σ) {s : Step} (hd : 0 < s.den)
    (hυ : s.kind = .down → υ ≠ 0) {v : Nat} (hv : v = s.lo ∨ v = s.hi)
    (hp : p.Is X τ υ B w) (hq : q.Is X τ υ B w') :
    (s.next S Y v p q).Is X τ υ (s.size K * B)
      (s.mult σ υ * (w' + s.kind.imm υ (v / s.den) * w)) := by
  have hd : (s.den : Rat) ≠ 0 := by have := Rat.natCast_pos.2 hd; grind
  have hB : s.den * K * B + v * K * B ≤ s.size K * B := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by rcases hv with rfl | rfl <;> omega))
  have hB' : s.den * B + v * B ≤ s.size K * B := by
    refine Nat.le_trans ?_ hB
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ G.one))
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ G.one))
  have key : s.mult σ υ * s.kind.imm υ (v / s.den) = match s.kind with
      | .const => .ofRat v
      | .up => .ofRat v * ⟨0, σ * υ⟩
      | .down => .ofRat (v * σ) := by
    unfold Step.mult CornerKind.imm
    cases h : s.kind <;> ext <;>
      simp only [Cx.ofRat, Cx.mul_re, Cx.mul_im] <;> first | grind | (have := hυ h; grind)
  have e : s.mult σ υ * (w' + s.kind.imm υ (v / s.den) * w) =
      s.mult σ υ * w' + (s.mult σ υ * s.kind.imm υ (v / s.den)) * w := by grind
  rw [e, key]
  unfold Step.next Step.mult
  cases s.kind
  · exact ((hq.scale (.nat s.den)).add (hp.scale (.nat v))).mono hB'
  · exact ((hq.scale ((Rep.nat s.den).mul G.S)).add (hp.turn G v)).mono hB
  · exact ((hq.turn G s.den).add (hp.scale ((Rep.nat v).mul G.S))).mono hB

def CornerFits : List (CornerArm Rat) → List Step → Prop
  | [], [] => True
  | a :: as, s :: ss => Step.Fits a s ∧ CornerFits as ss
  | _, _ => False

/-- **Corners suffice.** If the attenuation is in a convex set at every corner, then it is for all
values in between. -/
theorem walk_sound {Q : Cx → Prop} (hQ : Cvx Q) (G : Grid X τ υ K S Y σ) {leaf : Pk → Bool} :
    ∀ {as : List (CornerArm Rat)} {ss : List Step}, CornerFits as ss → (∀ s ∈ ss, s.kind = .down → υ ≠ 0) →
    ∀ {q₁ q₂ : Pk} {B : Nat} {c : Cx} {f : Cx × Cx},
      (∀ q D, leaf q = true → q.Is X τ υ (Steps.size K ss * B) (c * Steps.mult σ υ ss * D) → Q D) →
      q₁.Is X τ υ B (c * f.1) → q₂.Is X τ υ B (c * f.2) → walk S Y leaf ss q₁ q₂ = true →
      Q (pair f (Arms.row υ as))
  | [], [], _, _, q₁, q₂, B, c, f, hl, h1, h2, h => by
    refine hl q₁ _ h ?_
    have e : c * Steps.mult σ υ [] * pair f (Arms.row υ []) = c * f.1 := by
      simp only [Steps.mult, Arms.row, pair]; grind
    rw [e]
    simpa only [Steps.size, Nat.one_mul] using h1
  | a :: as, s :: ss, ⟨⟨e1, e2, hd, hlo, hhi⟩, hf⟩, hυ, q₁, q₂, B, c, f, hl, h1, h2, h => by
    have hυs := hυ s (by simp)
    have ih : ∀ v : Nat, v = s.lo ∨ v = s.hi → (match s.shunt with
          | true => walk S Y leaf ss (s.next S Y v q₂ q₁) (s.keep S Y q₂)
          | false => walk S Y leaf ss (s.keep S Y q₁) (s.next S Y v q₁ q₂)) = true →
        Q (pair (CornerArm.fwd (s.kind.imm υ (v / s.den)) s.shunt f) (Arms.row υ as)) := by
      intro v hv hw
      have hl' : ∀ q D, leaf q = true →
          q.Is X τ υ (Steps.size K ss * (s.size K * B)) (c * s.mult σ υ * Steps.mult σ υ ss * D) →
          Q D := by
        intro q D hq he
        refine hl q D hq ?_
        have e3 : c * Steps.mult σ υ (s :: ss) * D = c * s.mult σ υ * Steps.mult σ υ ss * D := by
          simp only [Steps.mult]; grind
        have e4 : Steps.size K (s :: ss) * B = Steps.size K ss * (s.size K * B) := by
          simp only [Steps.size]; grind
        rwa [e3, e4]
      have rec' := fun q₁ q₂ f => walk_sound hQ G hf (fun t ht => hυ t (by simp [ht]))
        (q₁ := q₁) (q₂ := q₂) (f := f) hl'
      have k1 := Step.keep_is G s h1
      have k2 := Step.keep_is G s h2
      have n1 := Step.next_is G hd hυs hv h1 h2
      have n2 := Step.next_is G hd hυs hv h2 h1
      have a1 (x y m : Cx) : c * s.mult σ υ * (x + m * y) = s.mult σ υ * (c * x + m * (c * y)) := by
        grind
      have a2 (x : Cx) : c * s.mult σ υ * x = s.mult σ υ * (c * x) := by grind
      cases hs : s.shunt <;> simp only [hs] at hw
      · exact rec' _ _ _ (by simpa only [CornerArm.fwd, Bool.false_eq_true, if_false, a2] using k1)
          (by simpa only [CornerArm.fwd, Bool.false_eq_true, if_false, a1] using n1) hw
      · exact rec' _ _ _ (by simpa only [CornerArm.fwd, if_true, a1] using n2)
          (by simpa only [CornerArm.fwd, if_true, a2] using k2) hw
    simp only [walk, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    have q1 := ih _ (.inl rfl) h.1
    have q2 : Q (pair (CornerArm.fwd (s.kind.imm υ (s.hi / s.den)) s.shunt f) (Arms.row υ as)) := by
      rcases h.2 with h2 | h2
      · rw [← h2]; exact q1
      · exact ih _ (.inr rfl) h2
    have hd' := Rat.natCast_pos.2 hd
    obtain ⟨t, t0, t1, ht⟩ := between hlo hhi
    have hv : a.val = t * (s.lo / s.den) + (1 - t) * (s.hi / s.den) := by grind
    have hm : a.imm υ = .ofRat t * s.kind.imm υ (s.lo / s.den) +
        .ofRat (1 - t) * s.kind.imm υ (s.hi / s.den) := by
      rw [CornerArm.imm, e2, hv]
      generalize (s.lo : Rat) / s.den = x
      generalize (s.hi : Rat) / s.den = y
      cases s.kind <;> ext <;>
        simp only [CornerKind.imm, Cx.ofRat, Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im] <;> grind
    have := hQ _ _ t t0 t1 q1 q2
    rw [Arms.row, pair_row, hm, e1]
    have ht1 : Cx.ofRat t + .ofRat (1 - t) = 1 := by
      rw [← Cx.ofRat_add]; have : t + (1 - t) = 1 := by grind
      rw [this]; rfl
    generalize Cx.ofRat t = T at *
    generalize Cx.ofRat (1 - t) = T' at *
    generalize s.kind.imm υ (s.lo / s.den) = x at *
    generalize s.kind.imm υ (s.hi / s.den) = y at *
    have e : pair (CornerArm.fwd (T * x + T' * y) s.shunt f) (Arms.row υ as) =
        T * pair (CornerArm.fwd x s.shunt f) (Arms.row υ as) +
        T' * pair (CornerArm.fwd y s.shunt f) (Arms.row υ as) := by
      cases s.shunt <;> simp only [pair, CornerArm.fwd, if_true, Bool.false_eq_true, if_false] <;> grind
    rw [e]; exact this
  | [], _ :: _, h, _, _, _, _, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _, _, _, _, _ => h.elim
end Walk

end ElectroLean

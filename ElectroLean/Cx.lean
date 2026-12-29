import ElectroLean.Interval
/-!
# Complex rationals `ℚ(i)` and complex boxes

AC analysis happens over `Cx`: `s = jω` with `ω` rational. `Box` is the interval abstraction.
-/
namespace ElectroLean

@[ext] structure Cx where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace Cx
instance : Add Cx := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Mul Cx := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : Neg Cx := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub Cx := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : NatCast Cx := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast Cx := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat Cx n := ⟨⟨n, 0⟩⟩
instance : SMul Nat Cx := ⟨fun n a => (n : Cx) * a⟩
instance : SMul Int Cx := ⟨fun n a => (n : Cx) * a⟩
def pow (a : Cx) : Nat → Cx
  | 0 => 1
  | n + 1 => pow a n * a
instance : HPow Cx Nat Cx := ⟨pow⟩

@[simp] theorem add_re (a b : Cx) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : Cx) : (a + b).im = a.im + b.im := rfl
@[simp] theorem mul_re (a b : Cx) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : Cx) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem neg_re (a : Cx) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : Cx) : (-a).im = -a.im := rfl
@[simp] theorem sub_re (a b : Cx) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : Cx) : (a - b).im = a.im - b.im := rfl
@[simp] theorem natCast_re (n : Nat) : ((n : Cx)).re = n := rfl
@[simp] theorem natCast_im (n : Nat) : ((n : Cx)).im = 0 := rfl
@[simp] theorem intCast_re (n : Int) : ((n : Cx)).re = n := rfl
@[simp] theorem intCast_im (n : Int) : ((n : Cx)).im = 0 := rfl
@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : Cx).re = (n : Rat) := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : Cx).im = 0 := rfl

@[simp] theorem zero_re : (0 : Cx).re = 0 := rfl
@[simp] theorem zero_im : (0 : Cx).im = 0 := rfl
@[simp] theorem one_re : (1 : Cx).re = 1 := rfl
@[simp] theorem one_im : (1 : Cx).im = 0 := rfl

instance : Lean.Grind.CommRing Cx where
  add_zero a := by ext <;> simp <;> grind
  add_comm a b := by ext <;> simp <;> grind
  add_assoc a b c := by ext <;> simp <;> grind
  mul_assoc a b c := by ext <;> simp <;> grind
  mul_comm a b := by ext <;> simp <;> grind
  mul_one a := by ext <;> simp <;> grind
  one_mul a := by ext <;> simp <;> grind
  left_distrib a b c := by ext <;> simp <;> grind
  right_distrib a b c := by ext <;> simp <;> grind
  zero_mul a := by ext <;> simp <;> grind
  mul_zero a := by ext <;> simp <;> grind
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := by ext <;> simp <;> grind
  neg_add_cancel a := by ext <;> simp <;> grind
  sub_eq_add_neg a b := by ext <;> simp <;> grind
  neg_zsmul i a := by
    show ((-i : Int) : Cx) * a = -((i : Cx) * a)
    ext <;> simp <;> grind
  zsmul_natCast_eq_nsmul n a := by
    show (((n : Int) : Int) : Cx) * a = (n : Cx) * a
    ext <;> simp [Rat.intCast_natCast]
  intCast_neg i := by ext <;> simp

/-- Embedding of the reals. -/
def ofRat (x : Rat) : Cx := ⟨x, 0⟩
/-- Squared magnitude. -/
def normSq (a : Cx) : Rat := a.re * a.re + a.im * a.im

theorem normSq_mul (a b : Cx) : (a * b).normSq = a.normSq * b.normSq := by
  simp [normSq]; grind

theorem normSq_nonneg (a : Cx) : 0 ≤ a.normSq := by
  have := Itv.mul_self_nonneg a.re
  have := Itv.mul_self_nonneg a.im
  simp only [normSq]; grind

end Cx

/-- A rectangle in the complex plane. -/
structure Box where
  re : Itv
  im : Itv
  deriving DecidableEq, Repr

namespace Box
instance : Membership Cx Box := ⟨fun B z => z.re ∈ B.re ∧ z.im ∈ B.im⟩
theorem mem_def {z : Cx} {B : Box} : z ∈ B ↔ z.re ∈ B.re ∧ z.im ∈ B.im := Iff.rfl

def ofReal (I : Itv) : Box := ⟨I, .pt 0⟩
theorem mem_ofReal {x : Rat} {I : Itv} (h : x ∈ I) : Cx.ofRat x ∈ ofReal I := ⟨h, Itv.mem_pt 0⟩

def add (A B : Box) : Box := ⟨A.re.add B.re, A.im.add B.im⟩
theorem mem_add {A B : Box} {a b : Cx} (ha : a ∈ A) (hb : b ∈ B) : a + b ∈ A.add B :=
  ⟨Itv.mem_add ha.1 hb.1, Itv.mem_add ha.2 hb.2⟩

/-- Multiplication by a real. -/
def smul (I : Itv) (A : Box) : Box := ⟨I.mul A.re, I.mul A.im⟩
theorem mem_smul {I : Itv} {A : Box} {x : Rat} {a : Cx} (hx : x ∈ I) (ha : a ∈ A) :
    Cx.ofRat x * a ∈ smul I A := by
  have e : Cx.ofRat x * a = ⟨x * a.re, x * a.im⟩ := by ext <;> simp [Cx.ofRat] <;> grind
  rw [e]; exact ⟨Itv.mem_mul hx ha.1, Itv.mem_mul hx ha.2⟩

/-- Multiplication by `j x`. -/
def jmul (I : Itv) (A : Box) : Box := ⟨(I.mul A.im).neg, I.mul A.re⟩
theorem mem_jmul {I : Itv} {A : Box} {x : Rat} {a : Cx} (hx : x ∈ I) (ha : a ∈ A) :
    Cx.mk 0 x * a ∈ jmul I A := by
  have e : Cx.mk 0 x * a = ⟨-(x * a.im), x * a.re⟩ := by ext <;> simp <;> grind
  rw [e]; exact ⟨Itv.mem_neg (Itv.mem_mul hx ha.2), Itv.mem_mul hx ha.1⟩

def normSq (A : Box) : Itv := A.re.sq.add A.im.sq
theorem mem_normSq {A : Box} {a : Cx} (ha : a ∈ A) : a.normSq ∈ A.normSq :=
  Itv.mem_add (Itv.mem_sq ha.1) (Itv.mem_sq ha.2)

end Box
end ElectroLean

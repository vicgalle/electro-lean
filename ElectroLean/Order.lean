import ElectroLean.Spec
/-!
# How many stages a filter needs

A lower bound on the size of a passive filter, whatever the values of its parts.

Let `N(ω) = |Vsource / Vout|²`. In a passive cascade with `n` capacitors and inductors, `k` of them
blocking DC, `ω²ᵏ N(ω)` is a polynomial in `ω²` of degree at most `n` (`Chain.atten_poly`). So its
values at `n + 1` frequencies determine all others. A passband bounds `N` from above, maximum power
transfer bounds it from below (`Chain.atten_floor`), and extrapolating these bounds to a stopband
frequency shows how much attenuation is possible there. `orderRefute` does this computation and
`orderRefute_sound` turns it into a theorem about all circuits of a given size.
-/
namespace ElectroLean

/-! ## Polynomials as lists of coefficients, constant term first -/

namespace Poly
def eval : List Rat → Rat → Rat
  | [], _ => 0
  | a :: p, x => a + x * eval p x

/-- `p + c * q`. -/
def addMul : List Rat → Rat → List Rat → List Rat
  | p, _, [] => p
  | [], c, b :: q => c * b :: addMul [] c q
  | a :: p, c, b :: q => (a + c * b) :: addMul p c q

theorem eval_addMul (c x : Rat) : ∀ p q, eval (addMul p c q) x = eval p x + c * eval q x
  | p, [] => by cases p <;> simp only [addMul, eval] <;> grind
  | [], b :: q => by have := eval_addMul c x [] q; simp only [addMul, eval] at *; grind
  | a :: p, b :: q => by have := eval_addMul c x p q; simp only [addMul, eval] at *; grind

theorem length_addMul (c : Rat) {n : Nat} : ∀ {p q : List Rat}, p.length ≤ n → q.length ≤ n →
    (addMul p c q).length ≤ n
  | p, [], h, _ => by cases p <;> exact h
  | [], b :: q, h, h' => by
    match n, h' with
    | n + 1, h' => simpa [addMul] using length_addMul c (Nat.zero_le n) (Nat.le_of_succ_le_succ h')
  | a :: p, b :: q, h, h' => by
    match n, h' with
    | n + 1, h' =>
      simpa [addMul] using length_addMul c (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ h')

/-- Sums over a list are linear. -/
theorem sum_linear (c : Rat) (f g : α → Rat) (l : List α) :
    (l.map fun w => c * f w + g w).sum = c * (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons w l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

/-- If a weighted sum over the points `ws` gives the right value at `X` for every power of `x`, it
does so for every polynomial. Each point is a pair (weight, `x`). -/
theorem extrapolate (ws : List (Rat × Rat)) (X : Rat) : ∀ (p : List Rat) (s : Nat),
    (∀ j < p.length, (ws.map fun w => w.1 * w.2 ^ (s + j)).sum = X ^ (s + j)) →
    (ws.map fun w => w.1 * (w.2 ^ s * eval p w.2)).sum = X ^ s * eval p X
  | [], s, _ => by
    have := sum_linear 1 (fun _ => 0) (fun _ => 0) ws
    simp only [eval, Rat.mul_zero, Rat.add_zero] at *; grind
  | a :: p, s, h => by
    have h0 := h 0 (by simp)
    have ih := extrapolate ws X p (s + 1) fun j hj => by
      have := h (j + 1) (by simpa using hj)
      rwa [show s + 1 + j = s + (j + 1) by omega]
    have e := sum_linear a (fun w : Rat × Rat => w.1 * w.2 ^ (s + 0))
      (fun w => w.1 * (w.2 ^ (s + 1) * eval p w.2)) ws
    rw [h0, ih] at e
    have e' : (fun w : Rat × Rat => w.1 * (w.2 ^ s * eval (a :: p) w.2)) =
        fun w => a * (w.1 * w.2 ^ (s + 0)) + w.1 * (w.2 ^ (s + 1) * eval p w.2) := by
      funext w; simp only [eval, Nat.add_zero, Rat.pow_succ]; grind
    rw [e', e]
    simp only [eval, Nat.add_zero, Rat.pow_succ]; grind
end Poly

/-! ## The attenuation of a passive cascade is a polynomial -/

/-- Capacitors and inductors. -/
def Stage.reactive : Stage α → Bool
  | .shuntC _ | .seriesC _ | .seriesL _ | .shuntL _ => true
  | _ => false

/-- Number of capacitors and inductors: the order of a passive filter. -/
def Chain.order (c : Chain α) : Nat := c.countP Stage.reactive
/-- Number of series capacitors and shunt inductors: the poles of the attenuation at DC. -/
def Chain.poles (c : Chain α) : Nat := c.countP Stage.singular

/-- What a passive stage needs to know about the port `(V, I)` behind it: `|V|²`, `|I|²`, and the
real and imaginary part of `V I*` (the latter divided by `ω`), as polynomials in `ω²`. -/
structure Quad where
  v : List Rat
  i : List Rat
  re : List Rat
  im : List Rat

/-- `q` describes the port `p` at frequency `ω`, up to the common factor `x`. -/
def Quad.Is (q : Quad) (ω x : Rat) (p : Cx × Cx) : Prop :=
  x * p.1.normSq = Poly.eval q.v (ω * ω) ∧ x * p.2.normSq = Poly.eval q.i (ω * ω) ∧
  x * (p.1.re * p.2.re + p.1.im * p.2.im) = Poly.eval q.re (ω * ω) ∧
  x * (p.1.im * p.2.re - p.1.re * p.2.im) = ω * Poly.eval q.im (ω * ω)

def Quad.length_le (q : Quad) (n : Nat) : Prop :=
  q.v.length ≤ n ∧ q.i.length ≤ n ∧ q.re.length ≤ n ∧ q.im.length ≤ n

open Poly in
def Stage.quad (q : Quad) : Stage Rat → Quad
  | .series r => { q with v := addMul (addMul q.v (2 * r) q.re) (r * r) q.i, re := addMul q.re r q.i }
  | .shunt r =>
    { q with i := addMul (addMul q.i (2 / r) q.re) (1 / r * (1 / r)) q.v, re := addMul q.re (1 / r) q.v }
  | .seriesL l =>
    { q with v := addMul (addMul q.v (2 * l) (0 :: q.im)) (l * l) (0 :: q.i), im := addMul q.im l q.i }
  | .shuntC c =>
    { q with i := addMul (addMul q.i (-2 * c) (0 :: q.im)) (c * c) (0 :: q.v), im := addMul q.im (-c) q.v }
  | .seriesC c =>
    { v := addMul (addMul (0 :: q.v) (-2 / c) (0 :: q.im)) (1 / c * (1 / c)) q.i, i := 0 :: q.i,
      re := 0 :: q.re, im := addMul (0 :: q.im) (-1 / c) q.i }
  | .shuntL l =>
    { v := 0 :: q.v, i := addMul (addMul (0 :: q.i) (2 / l) (0 :: q.im)) (1 / l * (1 / l)) q.v,
      re := 0 :: q.re, im := addMul (0 :: q.im) (1 / l) q.v }
  | _ => q

theorem Stage.quad_length {s : Stage Rat} {q : Quad} {n : Nat} (h : q.length_le n) :
    (s.quad q).length_le (n + if s.reactive then 1 else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases s <;> simp only [Stage.quad, Stage.reactive, Quad.length_le, if_true, Bool.false_eq_true,
    if_false, Nat.add_zero]
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩ <;> repeat' apply Poly.length_addMul
  all_goals first | omega | (simp only [List.length_cons]; omega)

theorem Stage.quad_is {s : Stage Rat} (hs : s.Pos) (hp : s.active = false) {ω x : Rat}
    (hω : s.singular = true → 0 < ω) {q : Quad} {p : Cx × Cx} (h : q.Is ω x p) :
    (s.quad q).Is ω (x * if s.singular then ω * ω else 1) (s.acRow ω p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  cases s <;> simp only [Stage.quad, Stage.singular, Quad.Is, Stage.Pos, Stage.active, Stage.acRow,
    Poly.eval_addMul, Poly.eval, Cx.normSq, Cx.ofRat, jw, jwInv, Cx.add_re, Cx.add_im, Cx.mul_re,
    Cx.mul_im, if_true, Bool.false_eq_true, if_false, reduceCtorEq, forall_const] at *
  case series r => refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  case shunt r =>
    have e : 2 / r = 2 * (1 / r) := by grind
    rw [e]; generalize 1 / r = y
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  case seriesL r => refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  case shuntC r => refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  case seriesC r | shuntL r =>
    have e : 1 / (ω * r) * ω = 1 / r := by grind
    have e1 : 2 / r = 2 * (1 / r) := by grind
    have e2 : -2 / r = -2 * (1 / r) := by grind
    have e3 : -1 / r = -(1 / r) := by grind
    simp only [e1, e2, e3]
    rw [← e]
    generalize 1 / (ω * r) = y
    clear e e1 e2 e3 hs
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Conductance of the load. -/
def loadG : Option Rat → Rat
  | some x => 1 / x
  | none => 0

theorem Chain.close_cons (s : Stage α) (c : Chain α) (l : Option α) :
    Chain.close (s :: c) l = s :: c.close l := by cases l <;> rfl

theorem Chain.acRow_load (ω : Rat) (l : Option Rat) :
    Chain.acRow ω (Chain.close [] l) = (1, Cx.ofRat (loadG l)) := by
  cases l with
  | none => rfl
  | some x =>
    simp only [Chain.close, List.nil_append, Chain.acRow, Stage.acRow, loadG]
    congr 1; grind

theorem Chain.quad_exists {r : Chain Rat} (hr : r.Pos) (hp : r.passive = true) (l : Option Rat) :
    ∃ q : Quad, q.length_le (r.order + 1) ∧ ∀ ω, (r.singular = true → 0 < ω) →
      q.Is ω ((ω * ω) ^ r.poles) ((r.close l).acRow ω) := by
  induction r with
  | nil =>
    refine ⟨⟨[1], [loadG l * loadG l], [loadG l], []⟩, by simp [Quad.length_le, Chain.order], ?_⟩
    intro ω _
    simp only [Chain.acRow_load, Quad.Is, Chain.poles, Poly.eval, Cx.normSq, Cx.ofRat, Cx.one_re,
      Cx.one_im, List.countP_nil, Rat.pow_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  | cons s c ih =>
    simp only [Chain.passive, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨q, h1, h2⟩ := ih (fun x hx => hr x (by simp [hx])) hp.2
    refine ⟨s.quad q, ?_, fun ω hω => ?_⟩
    · have := Stage.quad_length (s := s) h1
      simpa only [Chain.order, List.countP_cons, Nat.add_right_comm] using this
    · simp only [Chain.singular, List.any_cons, Bool.or_eq_true] at hω h2
      have := Stage.quad_is (hr s (by simp)) hp.1 (fun h => hω (.inl h)) (h2 ω fun h => hω (.inr h))
      rw [Chain.close_cons, Chain.acRow]
      have e : (ω * ω) ^ Chain.poles (s :: c) =
          (ω * ω) ^ Chain.poles c * if s.singular then ω * ω else 1 := by
        simp only [Chain.poles, List.countP_cons]
        split <;> simp [Rat.pow_succ]
      rwa [e]

/-- **Order of a passive cascade.** Up to a power of `ω²` for the parts that block DC, `|Vs / V2|²`
is a polynomial in `ω²` whose degree is at most the number of capacitors and inductors. -/
theorem Chain.atten_poly {r : Chain Rat} (hr : r.Pos) (hp : r.passive = true) (l : Option Rat)
    (Z : Rat) : ∃ q : List Rat, q.length ≤ r.order + 1 ∧ ∀ ω, (r.singular = true → 0 < ω) →
      (ω * ω) ^ r.poles * (r.close l).atten ω Z = Poly.eval q (ω * ω) := by
  obtain ⟨q, ⟨h1, h2, h3, -⟩, h⟩ := Chain.quad_exists hr hp l
  refine ⟨Poly.addMul (Poly.addMul q.v (2 * Z) q.re) (Z * Z) q.i,
    Poly.length_addMul _ (Poly.length_addMul _ h1 h3) h2, fun ω hω => ?_⟩
  obtain ⟨e1, e2, e3, -⟩ := h ω hω
  rw [Poly.eval_addMul, Poly.eval_addMul, ← e1, ← e2, ← e3]
  simp only [Chain.atten, Cx.normSq, Cx.ofRat, Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im]
  grind

/-- Power flows from the source to the load: a passive stage only consumes it. -/
theorem Stage.power_le {s : Stage Rat} (hs : s.Pos) (hp : s.active = false) (ω : Rat) (p : Cx × Cx) :
    p.1.re * p.2.re + p.1.im * p.2.im ≤
      (s.acRow ω p).1.re * (s.acRow ω p).2.re + (s.acRow ω p).1.im * (s.acRow ω p).2.im := by
  have h1 := Cx.normSq_nonneg p.1
  have h2 := Cx.normSq_nonneg p.2
  simp only [Cx.normSq] at h1 h2
  cases s <;> simp only [Stage.Pos, Stage.active, Stage.acRow, Cx.ofRat, jw, jwInv, Cx.add_re,
    Cx.add_im, Cx.mul_re, Cx.mul_im, reduceCtorEq] at *
  case series r => have := Rat.mul_nonneg (Rat.le_of_lt hs) h2; grind
  case shunt r =>
    have := Rat.mul_nonneg (Itv.div_nonneg (a := 1) (by decide) hs) h1
    generalize 1 / r = y at *
    grind
  all_goals grind

theorem Chain.power_le {r : Chain Rat} (hr : r.Pos) (hp : r.passive = true) (l : Option Rat)
    (ω : Rat) : loadG l ≤ ((r.close l).acRow ω).1.re * ((r.close l).acRow ω).2.re +
      ((r.close l).acRow ω).1.im * ((r.close l).acRow ω).2.im := by
  induction r with
  | nil => simp only [Chain.acRow_load, Cx.ofRat, Cx.one_re, Cx.one_im]; grind
  | cons s c ih =>
    simp only [Chain.passive, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hp
    rw [Chain.close_cons, Chain.acRow]
    exact Rat.le_trans (ih (fun x hx => hr x (by simp [hx])) hp.2)
      (Stage.power_le (hr s (by simp)) hp.1 ω _)

/-- **Maximum power transfer.** The load gets no more than the source can give: `|Vs|² / 4Z`. -/
theorem Chain.atten_floor {r : Chain Rat} (hr : r.Pos) (hp : r.passive = true) (l : Option Rat)
    (ω : Rat) {Z : Rat} (hZ : 0 ≤ Z) : 4 * (Z * loadG l) ≤ (r.close l).atten ω Z := by
  have h := Rat.mul_le_mul_of_nonneg_left (Chain.power_le hr hp l ω) hZ
  have h0 := Cx.normSq_nonneg (((r.close l).acRow ω).1 - .ofRat Z * ((r.close l).acRow ω).2)
  simp only [Chain.atten, Cx.normSq, Cx.ofRat, Cx.add_re, Cx.add_im, Cx.sub_re, Cx.sub_im,
    Cx.mul_re, Cx.mul_im] at *
  grind

/-- At DC, a cascade of series inductors and shunt capacitors is a wire. -/
theorem Chain.atten_dc {r : Chain Rat} (hr : ∀ s ∈ r, s.reactive = true) (hs : r.singular = false)
    (l : Option Rat) (Z : Rat) :
    (r.close l).atten 0 Z = (1 + Z * loadG l) * (1 + Z * loadG l) := by
  have e : (r.close l).acRow 0 = (1, Cx.ofRat (loadG l)) := by
    induction r with
    | nil => exact Chain.acRow_load 0 l
    | cons s c ih =>
      simp only [Chain.singular, List.any_cons, Bool.or_eq_false_iff] at hs ih
      rw [Chain.close_cons, Chain.acRow, ih (fun x hx => hr x (by simp [hx])) hs.2]
      have h := hr s (by simp)
      have h' := hs.1
      cases s <;> simp only [Stage.reactive, Stage.singular, Stage.acRow, Bool.false_eq_true,
        Bool.true_eq_false] at *
      all_goals congr 1; ext <;> simp only [jw, Cx.ofRat, Cx.add_re, Cx.add_im, Cx.mul_re,
        Cx.mul_im, Cx.one_re, Cx.one_im] <;> grind
  simp only [Chain.atten, e, Cx.normSq, Cx.ofRat, Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im,
    Cx.one_re, Cx.one_im]
  grind

/-! ## Extrapolating from the passband to the stopband -/

/-- What is known about `N` at one frequency: `lo ≤ N ≤ hi` where `ω² = x`. -/
structure Sample where
  x : Rat
  lo : Rat
  hi : Rat

/-- Lagrange weight of the point `x` when extrapolating from `xs` to `X`. -/
def lagrange (xs : List Rat) (X x : Rat) : Rat :=
  xs.foldl (fun w y => if y = x then w else w * ((X - y) / (x - y))) 1

/-- Do the samples imply `a * N < 1` at `ω² = X`, for every `N` such that `ω²ᵏ N` is a polynomial of
degree at most `n` in `ω²`? The weights are checked, so nothing is assumed about `lagrange`. -/
def tooFlat (n k : Nat) (ss : List Sample) (X a : Rat) : Bool :=
  let ws := ss.map fun s => (lagrange (ss.map Sample.x) X s.x, s)
  (List.range (n + 1)).all (fun j => (ws.map fun w => w.1 * w.2.x ^ j).sum == X ^ j) &&
  decide (a * (ws.map fun w => w.1 * (w.2.x ^ k * if 0 ≤ w.1 then w.2.hi else w.2.lo)).sum < X ^ k)

theorem sum_le {f g : α → Rat} : ∀ {l : List α}, (∀ w ∈ l, f w ≤ g w) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Rat.le_refl
  | w :: l, h => by
    have := sum_le (l := l) fun x hx => h x (by simp [hx])
    have := h w (by simp)
    simp only [List.map_cons, List.sum_cons]; grind

theorem tooFlat_sound {n k : Nat} {ss : List Sample} {X a : Rat} (h : tooFlat n k ss X a = true)
    (ha : 0 ≤ a) {q : List Rat} (hq : q.length ≤ n + 1)
    (hs : ∀ s ∈ ss, s.x ^ k * s.lo ≤ Poly.eval q s.x ∧ Poly.eval q s.x ≤ s.x ^ k * s.hi) :
    a * Poly.eval q X < X ^ k := by
  simp only [tooFlat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  generalize hws : ss.map (fun s => (lagrange (ss.map Sample.x) X s.x, s)) = ws at *
  have hs : ∀ w ∈ ws, w.2 ∈ ss := by
    rintro w hw; subst hws
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw; exact hs
  have e := Poly.extrapolate (ws.map fun w => (w.1, w.2.x)) X q 0 fun j hj => by
    simpa [Function.comp_def] using h1 j (by omega)
  simp only [List.map_map, Function.comp_def, Rat.pow_zero, Rat.one_mul] at e
  rw [← e]
  refine Std.lt_of_le_of_lt (Rat.mul_le_mul_of_nonneg_left (sum_le fun w hw => ?_) ha) h2
  have b := ‹∀ s ∈ ss, _› _ (hs w hw)
  split
  · exact Rat.mul_le_mul_of_nonneg_left b.2 ‹_›
  · have := Rat.mul_le_mul_of_nonneg_left b.1 (c := -w.1) (by grind); grind

/-- An angular frequency for `f`, inside the enclosure of `2πf` used by `Band.omega`. -/
def Frequency.omega (f : Frequency) : Rat := 6283185/1000000 * f.si

/-- What a frequency mask and maximum power transfer (`m ≤ N`) say about `N`. -/
def Band.sample (b : Band) (m : Rat) (f : Frequency) : Sample :=
  ⟨f.omega * f.omega, Itv.rmax m (1 / (b.gain.hi.si * b.gain.hi.si)),
    1 / (b.gain.lo.si * b.gain.lo.si)⟩

/-- Can a passive circuit with at most `n` stages be ruled out? Looks for a band that contains `f`
and one that contains all of `fs`, and extrapolates from `fs` to `f`.

Any `n + 1` frequencies `fs` give a sound answer. The most conclusive ones are where the best filter
of that size touches the limits of the passband, close to the points of a Chebyshev polynomial. The
first one is only used for circuits that block DC, and should be small in a low-pass filter. -/
def orderRefute (S : Spec) (n : Nat) (f : Frequency) (fs : List Frequency) : Bool :=
  let m := S.srcZ.hi * loadG (S.loadAt false)
  let X := f.omega * f.omega
  S.supply.isNone && S.bands.any fun stop => S.bands.any fun pass =>
    let ss := fs.map (pass.sample (4 * m))
    let a := stop.gain.hi.si * stop.gain.hi.si
    let inside (b : Band) (f : Frequency) : Bool :=
      0 < f.si && b.freq.lo.si ≤ f.si && f.si ≤ b.freq.hi.si
    inside stop f && 0 < pass.gain.lo.si && fs.all (inside pass) &&
    -- no part blocks DC, and fewer than `n` parts are reactive
    tooFlat (n - 1) 0 ss.tail X a &&
    -- no part blocks DC and all are reactive, so the attenuation at DC is known
    tooFlat n 0 (⟨0, (1 + m) * (1 + m), (1 + m) * (1 + m)⟩ :: ss.tail) X a &&
    (List.range n).all fun k => tooFlat n (k + 1) ss X a

theorem Chain.order_corner (f : Bool → α → β) (b : Bool) (c : Chain α) :
    (c.corner f b).order = c.order := by
  simp only [Chain.order, Chain.corner, List.countP_map]
  congr 1; funext s; cases s <;> rfl

/-- What a frequency mask says about the attenuation of a realization. -/
theorem Meets.atten_bounds {c : Circuit} {S : Spec} (m : Meets c S) {r : Chain Rat}
    (hr : c.Realizes r) {l : Option Rat} (hl : S.LoadIs l) {Z : Rat} (hZ : Z ∈ S.srcZ) {b : Band}
    (hb : b ∈ S.bands) {ω : Rat} (hω : ω ∈ b.omega) (h0 : 0 < ω) :
    b.gain.lo.si * b.gain.lo.si * (r.close l).atten ω Z ≤ 1 ∧
      1 ≤ b.gain.hi.si * b.gain.hi.si * (r.close l).atten ω Z := by
  obtain ⟨bound, exist⟩ := m.ac r hr l hl Z hZ b hb ω hω
  obtain ⟨V1, I1, V2, hd⟩ := exist 1
  have h := bound _ _ _ _ hd
  have e := driven_ac (hr.pos m.valid m.linear m.wf hl) (fun _ => h0) hd
  have h1 : (1 : Cx).normSq = 1 := by simp [Cx.normSq]; grind
  rw [h1] at e h
  have hN : 0 ≤ (r.close l).atten ω Z := Cx.normSq_nonneg _
  have b1 := Rat.mul_le_mul_of_nonneg_right h.1 hN
  have b2 := Rat.mul_le_mul_of_nonneg_right h.2 hN
  constructor <;> grind

theorem Band.sample_sound {b : Band} {m N : Rat} {f : Frequency} (hm : m ≤ N)
    (h0 : 0 < b.gain.lo.si) (h : b.gain.lo.si * b.gain.lo.si * N ≤ 1 ∧
      1 ≤ b.gain.hi.si * b.gain.hi.si * N) : (b.sample m f).lo ≤ N ∧ N ≤ (b.sample m f).hi := by
  have h1 := Rat.mul_pos h0 h0
  have h2 := Itv.mul_self_nonneg b.gain.hi.si
  simp only [Band.sample, Itv.rmax]
  generalize b.gain.lo.si * b.gain.lo.si = p at *
  generalize b.gain.hi.si * b.gain.hi.si = q at *
  have hq : 0 < q := by
    have : q ≠ 0 := by rintro rfl; grind
    grind
  have e1 : 1 / q ≤ N := by
    have := Rat.mul_le_mul_of_nonneg_left h.2 (Itv.div_nonneg (a := 1) (by decide) hq)
    rw [← Rat.mul_assoc, Rat.div_mul_cancel (by grind)] at this
    grind
  have e2 : N ≤ 1 / p := by
    have := Rat.mul_le_mul_of_nonneg_left h.1 (Itv.div_nonneg (a := 1) (by decide) h1)
    rw [← Rat.mul_assoc, Rat.div_mul_cancel (by grind)] at this
    grind
  constructor
  · split <;> assumption
  · exact e2

/-- **A passive filter needs enough stages.** If `orderRefute` succeeds, no circuit with at most `n`
stages has type `S`, and none with fewer than `n` capacitors and inductors, however many resistors
it has. The values and tolerances of the parts are arbitrary. -/
theorem orderRefute_sound {S : Spec} {n : Nat} {f : Frequency} {fs : List Frequency}
    (h : orderRefute S n f fs = true) {c : Circuit} (hc : c.length ≤ n ∨ c.order < n) :
    ¬ Meets c S := by
  intro m
  simp only [orderRefute, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Option.isNone_iff_eq_none] at h
  obtain ⟨hS, stop, hstop, pass, hpass, ⟨⟨⟨⟨⟨⟨hf, hf1⟩, hf2⟩, hlo⟩, hfs⟩, t1⟩, t2⟩, t3⟩ := h
  -- one realization, with the least load resistance and the greatest source resistance
  have hr := Circuit.corner_realizes m.valid true
  have hl := Spec.loadAt_is m.wf false
  have hZ : S.srcZ.hi ∈ S.srcZ := ⟨m.wf.2.2.2.1, Rat.le_refl⟩
  have hZ0 : 0 ≤ S.srcZ.hi := Rat.le_trans m.wf.2.2.1 m.wf.2.2.2.1
  have hp := (Chain.passive_corner Part.atEnd true c).trans (m.powered hS)
  have hrp : (Chain.corner Part.atEnd true c).Pos := fun s hs =>
    hr.pos m.valid m.linear m.wf hl s (by
      generalize S.loadAt false = l
      cases l <;> simp [Chain.close, hs])
  have ho := Chain.order_corner Part.atEnd true c
  have hlen : (Chain.corner Part.atEnd true c).length = c.length := List.length_map _
  have omega_mem : ∀ {b : Band} {g : Frequency}, 0 < g.si → b.freq.lo.si ≤ g.si →
      g.si ≤ b.freq.hi.si → g.omega ∈ b.omega ∧ 0 < g.omega := by
    intro b g h0 h1 h2
    simp only [Frequency.omega, Band.omega, Itv.mem_def]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> grind
  have bounds := fun {b} hb {ω} => m.atten_bounds hr hl hZ (b := b) hb (ω := ω)
  rw [← hlen, ← ho] at hc
  generalize Chain.corner Part.atEnd true c = r at *
  generalize S.loadAt false = l at *
  generalize S.srcZ.hi = Z at *
  obtain ⟨q, hq, hN⟩ := Chain.atten_poly hrp hp l Z
  -- the attenuation at `f`
  have hX := omega_mem hf hf1 hf2
  have hstopN := (bounds hstop hX.1 hX.2).2
  have hXk := Rat.pow_pos (n := r.poles) (Rat.mul_pos hX.2 hX.2)
  have absurd' : stop.gain.hi.si * stop.gain.hi.si * Poly.eval q (f.omega * f.omega) <
      (f.omega * f.omega) ^ r.poles → False := by
    intro h
    rw [← hN _ fun _ => hX.2] at h
    have := Rat.mul_le_mul_of_nonneg_left hstopN (Rat.le_of_lt hXk)
    grind
  have ha := Itv.mul_self_nonneg stop.gain.hi.si
  -- the samples in the passband
  have samples : ∀ s ∈ fs.map (pass.sample (4 * (Z * loadG l))),
      s.x ^ r.poles * s.lo ≤ Poly.eval q s.x ∧ Poly.eval q s.x ≤ s.x ^ r.poles * s.hi := by
    intro s hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
    obtain ⟨⟨h0, h1⟩, h2⟩ := hfs g hg
    have hg := omega_mem h0 h1 h2
    have b := Band.sample_sound (f := g) (Chain.atten_floor hrp hp l g.omega hZ0) hlo (bounds hpass hg.1 hg.2)
    have hx := Rat.le_of_lt (Rat.pow_pos (n := r.poles) (Rat.mul_pos hg.2 hg.2))
    have e : (pass.sample (4 * (Z * loadG l)) g).x = g.omega * g.omega := rfl
    rw [e, ← hN _ fun _ => hg.2]
    exact ⟨Rat.mul_le_mul_of_nonneg_left b.1 hx, Rat.mul_le_mul_of_nonneg_left b.2 hx⟩
  have hon : r.order ≤ r.length := List.countP_le_length
  have hko : r.poles ≤ r.order := List.countP_mono_left fun s _ h => by
    cases s <;> simp_all [Stage.singular, Stage.reactive]
  by_cases hk : r.poles = 0
  · rw [hk] at samples absurd'
    have tail := fun s hs => samples s (List.mem_of_mem_tail hs)
    by_cases hall : r.order < n
    · exact absurd' (tooFlat_sound t1 ha (by omega) tail)
    · refine absurd' (tooFlat_sound t2 ha (by omega) ?_)
      have hs : r.singular = false := by
        simpa [Chain.poles, Chain.singular] using hk
      have hall : ∀ s ∈ r, s.reactive = true :=
        List.countP_eq_length.1 (show r.order = r.length by omega)
      have h0 := hN 0 fun h => by simp [hs] at h
      rw [Chain.atten_dc hall hs, hk] at h0
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · simp only [Rat.pow_zero, Rat.mul_zero, Rat.one_mul] at h0 ⊢
        rw [h0]; exact ⟨Rat.le_refl, Rat.le_refl⟩
      · exact tail s hs
  · have := t3 (r.poles - 1) (by omega)
    rw [show r.poles - 1 + 1 = r.poles by omega] at this
    exact absurd' (tooFlat_sound this ha (by omega) samples)

end ElectroLean

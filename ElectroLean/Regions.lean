import ElectroLean.Netlist
/-!
# Region types for nonlinear circuits

Diodes and transistors have operating regions. An engineer *assumes* a region, solves the resulting
linear circuit, and *checks* the assumption. Here that reasoning is a type system: the type of a
port is a **union** of regions, each a Thévenin line together with windows for voltage and current.
A nonlinear stage splits every region into one per operating mode of the device; regions whose
windows are empty are impossible and disappear, as impossible branches do in occurrence typing.

Everything here concerns the *sourcing quadrant*: voltages above ground, currents flowing from
source to load. That circuits stay in it is part of what is proved, not assumed.
-/
namespace ElectroLean
open Itv

theorem div_le_of {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have := Itv.div_le_div (a := a) (b := c) (c := b) (d := 1) hb (by grind) (by grind); grind
theorem le_div_of {a b c : Rat} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  have := Itv.div_le_div (a := c) (b := a) (c := 1) (d := b) (by grind) hb (by grind); grind

/-! ## Windows: intervals that may be unbounded above -/

structure Win where
  lo : Rat
  hi : Option Rat
  deriving DecidableEq, Repr

namespace Win
def Mem (x : Rat) (w : Win) : Prop := w.lo ≤ x ∧ ∀ h, w.hi = some h → x ≤ h
instance : Membership Rat Win := ⟨fun w x => Mem x w⟩
theorem mem_def {x : Rat} {w : Win} : x ∈ w ↔ w.lo ≤ x ∧ ∀ h, w.hi = some h → x ≤ h := Iff.rfl

def ofItv (I : Itv) : Win := ⟨I.lo, some I.hi⟩
theorem mem_ofItv {x : Rat} {I : Itv} (h : x ∈ I) : x ∈ ofItv I :=
  ⟨h.1, fun _ e => by cases e; exact h.2⟩

def cap (w : Win) (h : Rat) : Win := ⟨w.lo, some (match w.hi with | none => h | some k => rmin h k)⟩
theorem mem_cap {x h : Rat} {w : Win} (hx : x ∈ w) (hh : x ≤ h) : x ∈ w.cap h := by
  refine ⟨hx.1, fun k e => ?_⟩
  have h2 := hx.2
  simp only [cap, Option.some.injEq] at e
  split at e
  · grind
  · rename_i q hq; have := h2 q hq; simp only [rmin] at e; grind

def raise (w : Win) (l : Rat) : Win := ⟨rmax w.lo l, w.hi⟩
theorem mem_raise {x l : Rat} {w : Win} (hx : x ∈ w) (hl : l ≤ x) : x ∈ w.raise l := by
  refine ⟨?_, hx.2⟩
  have := hx.1
  simp only [raise, rmax]; grind

def inter (w u : Win) : Win := match u.hi with
  | none => w.raise u.lo
  | some h => (w.raise u.lo).cap h
theorem mem_inter {x : Rat} {w u : Win} (hx : x ∈ w) (hu : x ∈ u) : x ∈ w.inter u := by
  unfold inter
  split
  · exact mem_raise hx hu.1
  · rename_i h e; exact mem_cap (mem_raise hx hu.1) (hu.2 h e)

/-- Non-negative differences. -/
def sub (w a : Win) : Win :=
  ⟨match a.hi with | some h => rmax 0 (w.lo - h) | none => 0, w.hi.map (· - a.lo)⟩
theorem mem_sub {x a : Rat} {w A : Win} (hx : x ∈ w) (ha : a ∈ A) (h0 : 0 ≤ x - a) :
    x - a ∈ w.sub A := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := ha
  constructor
  · simp only [sub]
    split
    · rename_i h e; have := h4 h e; simp only [rmax]; grind
    · exact h0
  · intro h e
    simp only [sub, Option.map_eq_some_iff] at e
    obtain ⟨k, hk, rfl⟩ := e
    have := h2 k hk
    grind

def empty (w : Win) : Bool := match w.hi with | some h => h < w.lo | none => false
theorem not_empty {x : Rat} {w : Win} (hx : x ∈ w) : w.empty = false := by
  unfold empty
  split
  · rename_i h e; have := hx.2 h e; have := hx.1; simp; grind
  · rfl
end Win

/-! ## Probes

What a part goes through is only known once the load is, several stages later. So a region carries a
*probe* for every quantity met on the way (the current drawn from the source, the voltage across and
the current through each part): bounds, and if known how it depends on the port. Each stage rewrites
that dependence in terms of its own output. -/

/-- A quantity `q = a I + g V + d` in terms of the current and voltage at the port. -/
structure Form where
  a : Itv
  g : Itv
  d : Itv
  deriving DecidableEq, Repr

def Form.Rel (x : Form) (V I q : Rat) : Prop :=
  ∃ a g d, a ∈ x.a ∧ g ∈ x.g ∧ d ∈ x.d ∧ q = a * I + g * V + d

/-- Values of a non-negative quantity compatible with the windows of the port. -/
def Form.win (x : Form) (v : Itv) (i : Win) : Win :=
  let k := (x.g.mul v).add x.d
  match i.hi with
  | some h => .ofItv ((x.a.mul ⟨i.lo, h⟩).add k)
  | none => if 0 ≤ x.a.lo ∧ 0 ≤ i.lo then ⟨x.a.lo * i.lo + k.lo, none⟩ else ⟨0, none⟩

theorem Form.mem_win {x : Form} {v : Itv} {i : Win} {V I q : Rat} (h : x.Rel V I q) (hv : V ∈ v)
    (hi : I ∈ i) (hI : 0 ≤ I) (hq : 0 ≤ q) : q ∈ x.win v i := by
  obtain ⟨a, g, d, ha, hg, hd, rfl⟩ := h
  have hk := mem_add (mem_mul hg hv) hd
  have e : a * I + g * V + d = a * I + (g * V + d) := by grind
  unfold win
  dsimp only
  split
  · rename_i h hh
    rw [e]
    exact Win.mem_ofItv (mem_add (mem_mul ha ⟨hi.1, hi.2 h hh⟩) hk)
  · split
    · rename_i hc
      refine ⟨?_, by simp⟩
      have b := Rat.mul_le_mul_of_nonneg_right ha.1 hI
      have c := Rat.mul_le_mul_of_nonneg_left hi.1 hc.1
      have f := hk.1
      simp only
      generalize ((x.g.mul v).add x.d).lo = k at f ⊢
      grind
    · exact ⟨hq, by simp⟩

/-- Bounds for a non-negative quantity. `above`: it is strictly greater than `w.lo`, as in a part
beyond its rating. -/
structure Probe where
  w : Win
  above : Bool := false
  x : Option Form := none
  deriving DecidableEq, Repr

namespace Probe
def Has (p : Probe) (V I q : Rat) : Prop :=
  q ∈ p.w ∧ (p.above = true → p.w.lo < q) ∧ (∀ x, p.x = some x → x.Rel V I q) ∧ 0 ≤ q

/-- Known only through the port. -/
def form (a g d : Itv) : Probe := { w := ⟨0, none⟩, x := some ⟨a, g, d⟩ }
theorem has_form {A G D : Itv} {V I q : Rat} (a g d : Rat) (ha : a ∈ A) (hg : g ∈ G) (hd : d ∈ D)
    (e : q = a * I + g * V + d) (h0 : 0 ≤ q) : (form A G D).Has V I q :=
  ⟨⟨h0, by simp [form]⟩, by simp [form], fun x hx => by cases hx; exact ⟨a, g, d, ha, hg, hd, e⟩, h0⟩

/-- Bounds that no longer depend on the port. -/
def freeze (p : Probe) : Probe := { p with x := none }
theorem has_freeze {p : Probe} {V I q V' I' : Rat} (h : p.Has V I q) : p.freeze.Has V' I' q :=
  ⟨h.1, h.2.1, by simp [freeze], h.2.2.2⟩

theorem has_win {w : Win} {V I q : Rat} (h : q ∈ w) (h0 : 0 ≤ q) :
    Probe.Has { w } V I q :=
  ⟨h, by simp, by simp, h0⟩

/-- Use the windows of the port. -/
def settle (v : Itv) (i : Win) (p : Probe) : Probe := match p.x with
  | some x =>
    let w := p.w.inter (x.win v i)
    { p with w, above := p.above && w.lo == p.w.lo }
  | none => p
theorem has_settle {p : Probe} {v : Itv} {i : Win} {V I q : Rat} (h : p.Has V I q) (hv : V ∈ v)
    (hi : I ∈ i) (hI : 0 ≤ I) : (p.settle v i).Has V I q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold settle
  split
  · rename_i x hx
    refine ⟨Win.mem_inter h1 (Form.mem_win (h3 x hx) hv hi hI h4), fun ha => ?_, h3, h4⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
    simp only [ha.2]; exact h2 ha.1
  · exact ⟨h1, h2, h3, h4⟩

/-- Behind a series voltage drop `V1 - V2 = r I2 + k` that passes the fraction `t` of the output
current: `I1 = t I2`. -/
def drop (t r k : Itv) (p : Probe) : Probe :=
  { p with x := p.x.map fun x => ⟨(x.a.mul t).add (x.g.mul r), x.g, x.d.add (x.g.mul k)⟩ }
theorem has_drop {p : Probe} {V1 V2 I1 I2 q t r k : Rat} {T R K : Itv} (h : p.Has V1 I1 q)
    (ht : t ∈ T) (hr : r ∈ R) (hk : k ∈ K) (e : I1 = t * I2) (e' : V1 = V2 + r * I2 + k) :
    (p.drop T R K).Has V2 I2 q := by
  refine ⟨h.1, h.2.1, fun x hx => ?_, h.2.2.2⟩
  simp only [drop, Option.map_eq_some_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨a, g, d, ha, hg, hd, h⟩ := h.2.2.1 y hy
  exact ⟨a * t + g * r, g, d + g * k, mem_add (mem_mul ha ht) (mem_mul hg hr), hg,
    mem_add hd (mem_mul hg hk), by rw [h, e, e']; grind⟩

/-- Behind a branch that takes the current `I1 - I2 = y V + k`. -/
def tap (y : Itv) (k : Win) (p : Probe) : Probe := match k.hi with
  | some h => { p with x := p.x.map fun x =>
      ⟨x.a, x.g.add (x.a.mul y), x.d.add (x.a.mul ⟨k.lo, h⟩)⟩ }
  | none => p.freeze
theorem has_tap {p : Probe} {V I1 I2 q y k : Rat} {Y : Itv} {K : Win} (h : p.Has V I1 q)
    (hy : y ∈ Y) (hk : k ∈ K) (e : I1 = I2 + y * V + k) : (p.tap Y K).Has V I2 q := by
  unfold tap
  split
  · rename_i m hm
    refine ⟨h.1, h.2.1, fun x hx => ?_, h.2.2.2⟩
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨a, g, d, ha, hg, hd, h⟩ := h.2.2.1 z hz
    exact ⟨a, g + a * y, d + a * k, ha, mem_add hg (mem_mul ha hy),
      mem_add hd (mem_mul ha ⟨hk.1, hk.2 m hm⟩), by rw [h, e]; grind⟩
  · exact has_freeze h
end Probe

/-- Lists that correspond element by element. -/
def All2 (P : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => P a b ∧ All2 P as bs
  | _, _ => False

theorem All2.map {P : α → β → Prop} {Q : γ → β → Prop} {f : α → γ} (h : ∀ a b, P a b → Q (f a) b) :
    ∀ {as : List α} {bs : List β}, All2 P as bs → All2 Q (as.map f) bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ h1, All2.map h h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem All2.snoc {P : α → β → Prop} {a : α} {b : β} (h : P a b) :
    ∀ {as : List α} {bs : List β}, All2 P as bs → All2 P (as ++ [a]) (bs ++ [b])
  | [], [], _ => ⟨h, trivial⟩
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1, All2.snoc h h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- The quantities met on the way to a port: the source current, then those of each stage. -/
abbrev Trace := List (List Rat)

def Fits (V I : Rat) : List (List Probe) → Trace → Prop := All2 (All2 fun p q => Probe.Has p V I q)

theorem Fits.map {V I V' I' : Rat} {f : Probe → Probe} {ps : List (List Probe)} {T : Trace}
    (h : Fits V I ps T) (hf : ∀ p q, Probe.Has p V I q → (f p).Has V' I' q) :
    Fits V' I' (ps.map (·.map f)) T :=
  All2.map (P := All2 fun p q => Probe.Has p V I q) (fun _ _ h => All2.map hf h) h

/-! ## Regions -/

/-- `V = E - Z I` with `E ∈ e`, `Z ∈ z`, inside the windows `v` and `i`, and probes for the
quantities met on the way. -/
structure Region where
  e : Itv
  z : Itv
  v : Itv
  i : Win
  ps : List (List Probe)
  deriving DecidableEq, Repr

namespace Region

/-- Port voltage `V` and current `I` are possible in region `R`, with trace `T`. -/
def Has (R : Region) (V I : Rat) (T : Trace) : Prop :=
  ∃ E Z, E ∈ R.e ∧ Z ∈ R.z ∧ 0 ≤ Z ∧ V = E - Z * I ∧ V ∈ R.v ∧ I ∈ R.i ∧ Fits V I R.ps T ∧
    0 ≤ V ∧ 0 ≤ I

/-- Narrow the probes with the windows of the port, then apply `f`. -/
def mapProbes (R : Region) (f : Probe → Probe) : List (List Probe) :=
  R.ps.map (·.map fun p => f (p.settle R.v R.i))

theorem fits_mapProbes {R : Region} {V I V' I' : Rat} {T : Trace} {f : Probe → Probe} (h : R.Has V I T)
    (hf : ∀ p q, Probe.Has p V I q → (f p).Has V' I' q) : Fits V' I' (R.mapProbes f) T := by
  obtain ⟨_, _, _, _, _, _, hv, hi, hs, _, h1⟩ := h
  exact hs.map fun p q h => hf _ q (Probe.has_settle h hv hi h1)

/-- Use the line and the current window to narrow the voltage window. -/
def narrowV (R : Region) : Region := { R with v := ⟨
  match R.i.hi with
    | some h => rmax (rmax 0 R.v.lo) (R.e.lo - R.z.hi * h)
    | none => rmax (rmax 0 R.v.lo) (if R.z.hi ≤ 0 then R.e.lo else 0),
  rmin R.v.hi (if 0 ≤ R.z.lo ∧ 0 ≤ R.i.lo then R.e.hi - R.z.lo * R.i.lo else R.e.hi)⟩ }

theorem has_narrowV {R : Region} {V I : Rat} {T : Trace} (h : R.Has V I T) : R.narrowV.Has V I T := by
  obtain ⟨E, Z, hE, hZ, hZ0, hV, hv, hi, hs, h0, h1⟩ := h
  refine ⟨E, Z, hE, hZ, hZ0, hV, ?_, hi, hs, h0, h1⟩
  simp only [mem_def] at hE hZ hv
  constructor
  · simp only [narrowV]
    split
    · rename_i h e
      have a := hi.2 h e
      have b := Rat.mul_le_mul_of_nonneg_right hZ.2 h1
      have c := Rat.mul_le_mul_of_nonneg_left a (Rat.le_trans hZ0 hZ.2)
      simp only [rmax]; grind
    · have b := Rat.mul_le_mul_of_nonneg_right hZ.2 h1
      have c := Rat.mul_nonneg hZ0 h1
      have d : R.z.hi ≤ 0 → Z * I ≤ 0 := fun h => by
        have := Rat.mul_nonneg (a := -R.z.hi) (b := I) (by grind) h1; grind
      simp only [rmax]; grind
  · simp only [narrowV, rmin]
    have p := Rat.mul_nonneg hZ0 h1
    by_cases hc : 0 ≤ R.z.lo ∧ 0 ≤ R.i.lo
    · have b := Rat.mul_le_mul_of_nonneg_right hZ.1 h1
      have c := Rat.mul_le_mul_of_nonneg_left hi.1 hc.1
      grind
    · grind

/-- Use the line and the voltage window to narrow the current window. -/
def narrowI (R : Region) : Region :=
  let i := if 0 < R.z.hi then R.i.raise ((R.e.lo - R.v.hi) / R.z.hi) else R.i
  { R with i := if 0 < R.z.lo then i.cap ((R.e.hi - R.v.lo) / R.z.lo) else i }

theorem has_narrowI {R : Region} {V I : Rat} {T : Trace} (h : R.Has V I T) : R.narrowI.Has V I T := by
  obtain ⟨E, Z, hE, hZ, hZ0, hV, hv, hi, hs, h0, h1⟩ := h
  refine ⟨E, Z, hE, hZ, hZ0, hV, hv, ?_, hs, h0, h1⟩
  simp only [mem_def] at hE hZ hv
  simp only [narrowI]
  have a : I ∈ (if 0 < R.z.hi then R.i.raise ((R.e.lo - R.v.hi) / R.z.hi) else R.i) := by
    split
    · rename_i hz
      apply Win.mem_raise hi
      apply div_le_of hz
      have b := Rat.mul_le_mul_of_nonneg_right hZ.2 h1
      grind
    · exact hi
  split
  · rename_i hz
    apply Win.mem_cap a
    apply le_div_of hz
    have b := Rat.mul_le_mul_of_nonneg_right hZ.1 h1
    grind
  · exact a

def empty (R : Region) : Bool := R.v.hi < R.v.lo || R.i.empty

/-- Narrow the windows; drop the region if nothing is left. -/
def tighten (R : Region) : Option Region :=
  let R := R.narrowV.narrowI.narrowV.narrowI
  if R.empty then none else some R

theorem has_tighten {R : Region} {V I : Rat} {T : Trace} (h : R.Has V I T) :
    ∃ R', R.tighten = some R' ∧ R'.Has V I T := by
  have h := has_narrowI (has_narrowV (has_narrowI (has_narrowV h)))
  unfold tighten
  dsimp only
  generalize R.narrowV.narrowI.narrowV.narrowI = Q at h ⊢
  obtain ⟨E, Z, hE, hZ, hZ0, hV, hv, hi, hs, h0, h1⟩ := h
  have a := Win.not_empty hi
  refine ⟨_, if_neg ?_, E, Z, hE, hZ, hZ0, hV, hv, hi, hs, h0, h1⟩
  rw [mem_def] at hv
  simp only [empty, a, Bool.or_false, decide_eq_true_eq]
  grind

/-- Restrict to a voltage range and a current window. -/
def within (R : Region) (v : Itv) (i : Win) : Region :=
  { R with v := ⟨rmax R.v.lo v.lo, rmin R.v.hi v.hi⟩, i := R.i.inter i }
theorem has_within {R : Region} {V I : Rat} {T : Trace} {v : Itv} {i : Win} (h : R.Has V I T)
    (hv' : V ∈ v) (hi' : I ∈ i) : (R.within v i).Has V I T := by
  obtain ⟨E, Z, hE, hZ, hZ0, hV, hv, hi, hs, h0, h1⟩ := h
  refine ⟨E, Z, hE, hZ, hZ0, hV, ?_, Win.mem_inter hi hi', hs, h0, h1⟩
  simp only [mem_def, within, rmax, rmin] at *; grind

/-- A region where the port is a voltage in `v` whatever the current. -/
def stiff (v : Itv) (i : Win) (ps : List (List Probe)) : Region := ⟨v, .pt 0, v, i, ps⟩
theorem has_stiff {v : Itv} {i : Win} {ps : List (List Probe)} {V I : Rat} {T : Trace} (hv : V ∈ v)
    (hi : I ∈ i) (h0 : 0 ≤ V) (h1 : 0 ≤ I) (hs : Fits V I ps T) : (stiff v i ps).Has V I T :=
  ⟨V, 0, hv, mem_pt 0, by grind, by grind, hv, hi, hs, h0, h1⟩
end Region

/-! ## Validity of contracts and values -/

def Diode.Valid (d : Diode) : Prop := 0 ≤ d.vmin ∧ d.vmin ≤ d.vmax ∧ 0 ≤ d.leak ∧ d.leak ≤ d.imax
instance Diode.decValid (d : Diode) : Decidable d.Valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
def Bjt.Valid (q : Bjt) : Prop := 0 ≤ q.vbeMin ∧ q.vbeMin ≤ q.vbeMax ∧ 0 ≤ q.betaMin ∧
  q.betaMin ≤ q.betaMax ∧ 0 ≤ q.vceSat ∧ 0 ≤ q.leak ∧ q.betaMin * q.leak ≤ q.leakC
instance Bjt.decValid (q : Bjt) : Decidable q.Valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
def Mosfet.Valid (m : Mosfet) : Prop := 0 ≤ m.vth ∧ m.vth ≤ m.von ∧ 0 < m.ron ∧ 0 ≤ m.leak
instance Mosfet.decValid (m : Mosfet) : Decidable m.Valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Positive values, sensible contracts, and only stages that region types cover. -/
def Stage.powerB : Stage Itv → Bool
  | .series r | .shunt r | .shuntC r | .seriesL r => 0 < r.lo
  | .seriesD d | .shuntD d => decide d.Valid
  | .follower q => decide q.Valid
  | .npnInv q r => decide q.Valid && 0 < r.lo
  | .nmosInv m r => decide m.Valid && 0 < r.lo
  | .seriesC _ | .shuntL _ | .buffer | .noninv .. | .inv .. => false

/-! ## Inference -/

/-- The type of a port. `strict`: the port sources current whenever it is pulled below ground, so a
MOSFET gate connected to it cannot float. -/
structure PowerTy where
  regions : List Region
  strict : Bool
  deriving Repr

def Diode.boxOff (d : Diode) : Itv × Win := (⟨0, d.vmax⟩, .ofItv ⟨0, d.leak⟩)
def Diode.boxOn (d : Diode) : Itv × Win := (⟨d.vmin, d.vmax⟩, .ofItv ⟨d.leak, d.imax⟩)

/-- The interval `[1/r.hi, 1/r.lo]`. -/
def Itv.recip (r : Itv) : Itv := ⟨1 / r.hi, 1 / r.lo⟩

/-! Successor regions of `R` through each kind of stage, with supply voltage in `vc`. Each adds the
probes of its own parts, in the order of `Stage.obs`. -/

def Region.viaSeries (R : Region) (r : Itv) : List Region := [{ R with
      z := R.z.add r
      v := ⟨0, if 0 ≤ R.i.lo then R.v.hi - r.lo * R.i.lo else R.v.hi⟩
      ps := R.mapProbes (·.drop (.pt 1) r (.pt 0)) ++
        [[.form R.z.neg (.pt (-1)) R.e, .form (.pt 1) (.pt 0) (.pt 0)]] }]

def Region.viaShunt (R : Region) (r : Itv) : List Region := [⟨R.e.mul (r.frac ⟨rmax 0 R.z.lo, R.z.hi⟩), r.par ⟨rmax 0 R.z.lo, R.z.hi⟩, R.v,
      R.i.sub (.ofItv ⟨rmax 0 R.v.lo / r.hi, R.v.hi / r.lo⟩),
      R.mapProbes (·.tap r.recip (.ofItv (.pt 0))) ++
        [[.form (.pt 0) (.pt 1) (.pt 0), .form (.pt 0) r.recip (.pt 0)]]⟩]

def Region.viaCapP (R : Region) : List Region :=
  [{ R with ps := R.ps ++ [[.form (.pt 0) (.pt 1) (.pt 0), { w := .ofItv (.pt 0) }]] }]

def Region.viaIndS (R : Region) : List Region :=
  [{ R with ps := R.ps ++ [[{ w := .ofItv (.pt 0) }, .form (.pt 1) (.pt 0) (.pt 0)]] }]

def Region.viaDiodeS (R : Region) (d : Diode) : List Region :=
  let mode (dv : Itv) (di : Win) (above : Bool) : Region := { R with
    e := R.e.add dv.neg, v := ⟨rmax 0 (R.v.lo - dv.hi), R.v.hi - dv.lo⟩, i := R.i.inter di,
    ps := R.mapProbes (·.drop (.pt 1) (.pt 0) dv) ++
      [[{ w := .ofItv dv }, ⟨di, above, some ⟨.pt 1, .pt 0, .pt 0⟩⟩]] }
  [mode d.boxOff.1 d.boxOff.2 false, mode d.boxOn.1 d.boxOn.2 false,
    mode ⟨0, R.v.hi⟩ ⟨d.imax, none⟩ true]

/-- Probes behind a clamp that takes a current in `di`. -/
def Region.clampProbes (Q : Region) (di : Win) (above : Bool) : List (List Probe) :=
  let k := match Q.i.hi with | some h => di.cap h | none => di
  Q.mapProbes (·.tap (.pt 0) k) ++ [[.form (.pt 0) (.pt 1) (.pt 0),
    ⟨k, above, Q.i.hi.map fun h => ⟨.pt (-1), .pt 0, ⟨Q.i.lo, h⟩⟩⟩]]

def Region.viaDiodeP (R : Region) (d : Diode) : List Region :=
  let mode (dv : Itv) (di : Win) (f : Region → Region) : List Region :=
    ((R.within dv ⟨di.lo, none⟩).tighten.map f).toList
  mode d.boxOff.1 d.boxOff.2 (fun Q =>
    ⟨Q.e.add (Q.z.mul ⟨0, d.leak⟩).neg, Q.z, Q.v, Q.i.sub d.boxOff.2, Q.clampProbes d.boxOff.2 false⟩) ++
  mode d.boxOn.1 d.boxOn.2 (fun Q =>
    .stiff Q.v (Q.i.sub d.boxOn.2) (Q.clampProbes d.boxOn.2 false)) ++
  mode ⟨0, R.v.hi⟩ ⟨d.imax, none⟩ (fun Q =>
    .stiff Q.v (Q.i.sub ⟨d.imax, none⟩) (Q.clampProbes ⟨d.imax, none⟩ true))

/-- Probes behind a follower with base–emitter voltage in `vbe`, given those for its collector current,
collector–emitter voltage and emitter current. -/
def Region.emitterProbes (Q : Region) (vbe : Itv) (vce ic ie : Probe) : List (List Probe) :=
  Q.mapProbes .freeze ++ [[{ w := .ofItv vbe }, { w := Q.i }, vce, ic, ie]]

/-- Collector current as the difference of emitter and base current. -/
def Region.icProbe (Q : Region) : Probe :=
  { w := ⟨0, none⟩, x := Q.i.hi.map fun h => ⟨.pt 1, .pt 0, ⟨-h, -Q.i.lo⟩⟩ }

def Region.viaFollower (vc : Itv) (R : Region) (q : Bjt) : List Region :=
  let mode (i : Win) (f : Region → Region) : List Region :=
    ((R.within R.v i).tighten.map f).toList
  let up (w : Win) : Win := ⟨rmax 0 w.lo, w.hi.map (· * (1 + q.betaMax))⟩
  let vce : Probe := .form (.pt 0) (.pt (-1)) vc
  let ie : Probe := .form (.pt 1) (.pt 0) (.pt 0)
  let vbe : Itv := ⟨q.vbeMin, q.vbeMax⟩
  let t : Itv := ⟨1 / (1 + q.betaMax), 1 / (1 + q.betaMin)⟩
  mode (.ofItv ⟨0, q.leak⟩) (fun Q =>
    .stiff ⟨Q.v.lo - q.vbeMax, Q.v.hi⟩ (.ofItv ⟨0, q.leak + q.leakC⟩)
      (Q.emitterProbes ⟨0, q.vbeMax⟩ vce { w := .ofItv ⟨0, q.leakC⟩ } ie)) ++
  mode ⟨q.leak, none⟩ (fun Q =>
    ⟨Q.e.add ⟨-q.vbeMax, -q.vbeMin⟩, ⟨rmax 0 Q.z.lo / (1 + q.betaMax), Q.z.hi / (1 + q.betaMin)⟩,
      ⟨Q.v.lo - q.vbeMax, rmin (Q.v.hi - q.vbeMin) (vc.hi - q.vceSat)⟩,
      ⟨rmax 0 Q.i.lo * (1 + q.betaMin), Q.i.hi.map (· * (1 + q.betaMax))⟩,
      Q.mapProbes (·.drop t (.pt 0) vbe) ++ [[{ w := .ofItv vbe }, ⟨Q.i, false, some ⟨t, .pt 0, .pt 0⟩⟩,
        vce, .form (Itv.add (.pt 1) t.neg) (.pt 0) (.pt 0), ie]]⟩) ++
  mode ⟨q.leak, none⟩ (fun Q =>
    .stiff ⟨rmax (Q.v.lo - q.vbeMax) (vc.lo - q.vceSat), Q.v.hi - q.vbeMin⟩ (up Q.i)
      (Q.emitterProbes vbe vce Q.icProbe ie)) ++
  mode ⟨0, none⟩ (fun Q => .stiff ⟨0, Q.v.hi⟩ ⟨q.ieMax, none⟩
    (Q.emitterProbes ⟨0, Q.v.hi⟩ vce Q.icProbe { ie with w := ⟨q.ieMax, none⟩, above := true })) ++
  mode ⟨0, none⟩ (fun Q => .stiff ⟨0, rmin Q.v.hi (vc.hi - q.vceMax)⟩ ⟨0, none⟩
    (Q.emitterProbes ⟨0, Q.v.hi⟩ { vce with w := ⟨q.vceMax, none⟩, above := true } Q.icProbe ie))

/-- Current `(vcc - V) / r - I + k` into the switch below a resistor `r` to the supply. -/
def switchForm (vc r k : Itv) : Form := ⟨.pt (-1), r.recip.neg, (vc.mul r.recip).add k⟩
/-- Voltage across that resistor and current through it. -/
def pullupProbes (vc r : Itv) : List Probe :=
  [.form (.pt 0) (.pt (-1)) vc, .form (.pt 0) r.recip.neg (vc.mul r.recip)]

/-- Power in a switch below a resistor `r` when the output is in `v`: at most `V (vcc - V) / r`, which
peaks half way. -/
def switchPower (vcc : Rat) (r v : Itv) : Win := ⟨0, some ((
  if v.hi ≤ vcc / 2 then v.hi * (vcc - v.hi)
  else if vcc / 2 ≤ v.lo then v.lo * (vcc - v.lo)
  else vcc * vcc / 4) / r.lo)⟩

/-- Probes behind an NPN switch with output in `v`, given bounds for its base–emitter voltage and
collector and emitter currents. -/
def Region.switchProbes (vc : Itv) (Q : Region) (rc v vbe : Itv) (ic ie : Win) (over : Bool)
    (vce : Win) (high : Bool) : List (List Probe) :=
  Q.mapProbes .freeze ++ [[{ w := .ofItv vbe }, { w := Q.i }, ⟨vce, high, some ⟨.pt 0, .pt 1, .pt 0⟩⟩,
    ⟨ic, false, some (switchForm vc rc (.pt 0))⟩,
    ⟨ie, over, Q.i.hi.map fun h => switchForm vc rc ⟨Q.i.lo, h⟩⟩,
    { w := switchPower vc.hi rc v }] ++ pullupProbes vc rc]

def Region.viaNpn (vc : Itv) (R : Region) (q : Bjt) (rc : Itv) : List Region :=
  let mode (v : Itv) (i : Win) (f : Region → List Region) : List Region :=
    match (R.within v i).tighten with | some Q => f Q | none => []
  let imax := vc.hi / rc.lo
  let out : Win := .ofItv ⟨0, imax⟩
  let any : Win := ⟨0, none⟩
  let vbe : Itv := ⟨q.vbeMin, q.vbeMax⟩
  let most (Q : Region) (b : Rat) : Win := ⟨0, Q.i.hi.map (b * ·)⟩
  mode ⟨0, q.vbeMax⟩ (.ofItv ⟨0, q.leak⟩) (fun Q =>
    [⟨⟨vc.lo - rc.hi * q.leakC, vc.hi⟩, rc, ⟨0, vc.hi⟩, out,
      Q.switchProbes vc rc ⟨0, vc.hi⟩ ⟨0, q.vbeMax⟩ (.ofItv ⟨0, q.leakC⟩) any false any false⟩]) ++
  mode ⟨q.vbeMin, q.vbeMax⟩ ⟨q.leak, none⟩ (fun Q =>
    let ps (v : Itv) :=
      Q.switchProbes vc rc v vbe (most Q q.betaMax) (most Q (1 + q.betaMax)) false any false
    [⟨⟨match Q.i.hi with | some h => vc.lo - rc.hi * (q.betaMax * h) | none => 0,
        vc.hi - rc.lo * (q.betaMin * rmax 0 Q.i.lo)⟩, rc, ⟨q.vceSat, vc.hi⟩, out,
        ps ⟨q.vceSat, vc.hi⟩⟩,
     ⟨⟨match Q.i.hi with | some h => vc.lo - rc.hi * (q.betaMax * h) | none => 0, vc.hi⟩, rc,
        ⟨0, q.vceSat⟩, out, ps ⟨0, q.vceSat⟩⟩]) ++
  mode ⟨0, R.v.hi⟩ ⟨0, none⟩ (fun Q =>
    let hot : Region := .stiff ⟨0, vc.hi⟩ out
      (Q.switchProbes vc rc ⟨0, vc.hi⟩ ⟨0, Q.v.hi⟩ any ⟨q.ieMax, none⟩ true any false)
    match Q.i.hi with
    | some h => if h + imax ≤ q.ieMax then [] else [hot]
    | none => [hot]) ++
  mode ⟨0, R.v.hi⟩ ⟨0, none⟩ (fun Q => [.stiff ⟨q.vceMax, vc.hi⟩ out
    (Q.switchProbes vc rc ⟨q.vceMax, vc.hi⟩ ⟨0, Q.v.hi⟩ any any false ⟨q.vceMax, none⟩ true)])

/-- Probes behind a MOSFET switch with output in `v`: gate voltage, drain voltage and current, then its resistor. -/
def Region.drainProbes (vc : Itv) (Q : Region) (rd v : Itv) (vgs vds id : Probe) : List (List Probe) :=
  Q.mapProbes .freeze ++ [[vgs, { vds with x := some ⟨.pt 0, .pt 1, .pt 0⟩ },
    { id with x := some (switchForm vc rd (.pt 0)) },
    { w := switchPower vc.hi rd v }] ++ pullupProbes vc rd]

def Region.viaNmos (vc : Itv) (R : Region) (m : Mosfet) (rd : Itv) : List Region :=
  let imax := vc.hi / rd.lo
  let out : Win := .ofItv ⟨0, imax⟩
  let any : Probe := { w := ⟨0, none⟩ }
  let beyond (x : Rat) : Probe := { w := ⟨x, none⟩, above := true }
  match (R.within ⟨0, R.v.hi⟩ (.ofItv ⟨0, 0⟩)).tighten with
  | none => []
  | some Q =>
    let vgs : Probe := { w := .ofItv Q.v }
    let stiff (v : Itv) (vgs vds id : Probe) : Region := .stiff v out (Q.drainProbes vc rd v vgs vds id)
    let low : Itv := ⟨0, vc.hi * (m.ron / (m.ron + rd.lo))⟩
    (if Q.v.lo ≤ m.vth then
      [⟨⟨vc.lo - rd.hi * m.leak, vc.hi⟩, rd, ⟨0, vc.hi⟩, out,
        Q.drainProbes vc rd ⟨0, vc.hi⟩ vgs any { w := .ofItv ⟨0, m.leak⟩ }⟩] else []) ++
    (if m.vth ≤ Q.v.hi ∧ Q.v.lo ≤ m.von then [stiff ⟨0, vc.hi⟩ vgs any any] else []) ++
    (if m.von ≤ Q.v.hi then [stiff low vgs any any] else []) ++
    (if m.idMax < imax then [stiff ⟨0, vc.hi⟩ vgs any (beyond m.idMax)] else []) ++
    (if m.vgsMax < Q.v.hi then [stiff ⟨0, vc.hi⟩ (beyond m.vgsMax) any any] else []) ++
    [stiff ⟨m.vdsMax, vc.hi⟩ vgs (beyond m.vdsMax) any]

def Stage.regions (vc : Itv) (R : Region) : Stage Itv → List Region
  | .series r => R.viaSeries r
  | .shunt r => R.viaShunt r
  | .shuntC _ => R.viaCapP
  | .seriesL _ => R.viaIndS
  | .seriesD d => R.viaDiodeS d
  | .shuntD d => R.viaDiodeP d
  | .follower q => R.viaFollower vc q
  | .npnInv q rc => R.viaNpn vc q rc
  | .nmosInv m rd => R.viaNmos vc m rd
  | _ => [R]

/-- Side conditions: a follower's base must not rise above its collector supply, and a MOSFET gate
must not float. -/
def Stage.sideB (vc : Itv) (T : PowerTy) : Stage Itv → Bool
  | .follower _ => T.regions.all fun R => R.v.hi ≤ vc.lo
  | .nmosInv .. => T.strict
  | _ => true

def Stage.strict (b : Bool) : Stage α → Bool
  | .seriesD _ | .follower _ => false
  | .shunt _ | .shuntD _ | .npnInv .. | .nmosInv .. => true
  | _ => b

def Stage.power (vc : Itv) (T : PowerTy) (s : Stage Itv) : Option PowerTy :=
  if s.powerB && s.sideB vc T then
    some ⟨T.regions.flatMap fun R => (s.regions vc R).filterMap Region.tighten, s.strict T.strict⟩
  else none

def Chain.power (vc : Itv) : Chain Itv → PowerTy → Option PowerTy
  | [], T => some T
  | s :: c, T => match s.power vc T with
    | some T' => Chain.power vc c T'
    | none => none

/-! ## Soundness -/

/-- What is possible at a port: voltage, current, and something about how it comes about. -/
abbrev Reach (τ : Type) := Rat → Rat → τ → Prop

/-- The port typing invariant. -/
structure PowerTy.Models (T : PowerTy) (P : Reach Trace) : Prop where
  neg : ∀ V I t, P V I t → V < 0 → 0 ≤ I ∧ (T.strict = true → 0 < I)
  pos : ∀ V I t, P V I t → 0 ≤ V → 0 ≤ I → ∃ R ∈ T.regions, R.Has V I t

/-- `Stage.den` together with the quantities `q` that decide whether its parts survive: voltage and
current of a two-terminal part; `vbe ib vce ic ie` of a transistor; `vgs vds id` of a MOSFET. A switch
adds the power in its output and its resistor. -/
def Stage.obs (M : Model Rat) : Stage Rat → Rat → Rat → Rat → Rat → List Rat → Prop
  | .series r, V1, I1, V2, I2, q => (Stage.series r).den M V1 I1 V2 I2 ∧ q = [V1 - V2, I1]
  | .shunt r, V1, I1, V2, I2, q => (Stage.shunt r).den M V1 I1 V2 I2 ∧ q = [V1, I1 - I2]
  | .shuntC r, V1, I1, V2, I2, q => (Stage.shuntC r).den M V1 I1 V2 I2 ∧ q = [V1, I1 - I2]
  | .seriesL r, V1, I1, V2, I2, q => (Stage.seriesL r).den M V1 I1 V2 I2 ∧ q = [V1 - V2, I1]
  | .seriesD d, V1, I1, V2, I2, q => (Stage.seriesD d).den M V1 I1 V2 I2 ∧ q = [V1 - V2, I1]
  | .shuntD d, V1, I1, V2, I2, q => (Stage.shuntD d).den M V1 I1 V2 I2 ∧ q = [V1, I1 - I2]
  | .follower d, V1, I1, V2, I2, q => ∃ ic, M.npn d (V1 - V2) I1 (M.vcc - V2) ic ∧ I2 = I1 + ic ∧
      q = [V1 - V2, I1, M.vcc - V2, ic, I1 + ic]
  | .npnInv d rc, V1, I1, V2, I2, q => ∃ ic, M.npn d V1 I1 V2 ic ∧
      M.vcc - V2 = M.res rc * (ic + I2) ∧ q = [V1, I1, V2, ic, I1 + ic, V2 * ic, M.vcc - V2, ic + I2]
  | .nmosInv m rd, V1, I1, V2, I2, q => I1 = 0 ∧ ∃ id, M.nmos m V1 V2 id ∧
      M.vcc - V2 = M.res rd * (id + I2) ∧ q = [V1, V2, id, V2 * id, M.vcc - V2, id + I2]
  | s, V1, I1, V2, I2, q => s.den M V1 I1 V2 I2 ∧ q = []

theorem Stage.den_iff_obs {M : Model Rat} {s : Stage Rat} {V1 I1 V2 I2 : Rat} :
    s.den M V1 I1 V2 I2 ↔ ∃ q, s.obs M V1 I1 V2 I2 q := by
  cases s
  case follower =>
    exact ⟨fun ⟨ic, a, b⟩ => ⟨_, ic, a, b, rfl⟩, fun ⟨_, ic, a, b, _⟩ => ⟨ic, a, b⟩⟩
  case npnInv => exact ⟨fun ⟨ic, a, b⟩ => ⟨_, ic, a, b, rfl⟩, fun ⟨_, ic, a, b, _⟩ => ⟨ic, a, b⟩⟩
  case nmosInv =>
    exact ⟨fun ⟨h, ic, a, b⟩ => ⟨_, h, ic, a, b, rfl⟩, fun ⟨_, h, ic, a, b, _⟩ => ⟨h, ic, a, b⟩⟩
  all_goals exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- `Chain.den` together with the quantities of every stage. -/
def Chain.obs (M : Model Rat) : Chain Rat → Rat → Rat → Rat → Rat → Trace → Prop
  | [], V1, I1, V2, I2, t => V2 = V1 ∧ I2 = I1 ∧ t = []
  | s :: c, V1, I1, V2, I2, t => ∃ Vm Im q t', t = q :: t' ∧ s.obs M V1 I1 Vm Im q ∧
      Chain.obs M c Vm Im V2 I2 t'

theorem Chain.den_iff_obs {M : Model Rat} : ∀ {c : Chain Rat} {V1 I1 V2 I2 : Rat},
    c.den M V1 I1 V2 I2 ↔ ∃ t, c.obs M V1 I1 V2 I2 t
  | [], _, _, _, _ => ⟨fun ⟨a, b⟩ => ⟨_, a, b, rfl⟩, fun ⟨_, a, b, _⟩ => ⟨a, b⟩⟩
  | s :: c, _, _, _, _ => by
    constructor
    · rintro ⟨Vm, Im, a, b⟩
      obtain ⟨q, a⟩ := Stage.den_iff_obs.1 a
      obtain ⟨t, b⟩ := Chain.den_iff_obs.1 b
      exact ⟨_, Vm, Im, q, t, rfl, a, b⟩
    · rintro ⟨_, Vm, Im, q, t, -, a, b⟩
      exact ⟨Vm, Im, Stage.den_iff_obs.2 ⟨q, a⟩, Chain.den_iff_obs.2 ⟨t, b⟩⟩

theorem ofItv_mem' {x a b : Rat} (h1 : a ≤ x) (h2 : x ≤ b) : x ∈ Win.ofItv ⟨a, b⟩ :=
  Win.mem_ofItv ⟨h1, h2⟩
theorem from_mem {x a : Rat} (h : a ≤ x) : x ∈ (⟨a, none⟩ : Win) := ⟨h, by simp⟩

abbrev Stage.In (s : Stage Rat) (S : Stage Itv) : Prop := s.Rel (fun x (I : Itv) => x ∈ I) S

/-- Below ground: the sourcing invariant is preserved. -/
theorem Stage.den_neg {s : Stage Rat} {S : Stage Itv} (h : s.In S) (hS : S.powerB = true)
    {R : Itv} (hvc : 0 ≤ R.hi) {b : Bool} {V1 I1 V2 I2 : Rat}
    (hP : V1 < 0 → 0 ≤ I1 ∧ (b = true → 0 < I1)) (hd : s.den (.dc R) V1 I1 V2 I2) (hV : V2 < 0) :
    0 ≤ I2 ∧ (S.strict b = true → 0 < I2) := by
  cases s <;> cases S <;> simp only [Stage.Rel] at h <;>
    simp only [Stage.powerB, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at hS <;>
    simp only [Stage.den, Model.dc, id, Stage.strict] at hd ⊢
  case series.series r R =>
    simp only [mem_def] at h
    obtain ⟨h1, rfl⟩ := hd
    rcases Rat.le_total (a := 0) (b := I2) with hi | hi
    · refine ⟨hi, fun hb => ?_⟩
      rcases Rat.le_total (a := I2) (b := 0) with hi' | hi'
      · have e : I2 = 0 := by grind
        subst e
        have := (hP (by grind)).2 hb; grind
      · by_cases e : I2 = 0
        · subst e; have := (hP (by grind)).2 hb; grind
        · grind
    · have hm := Rat.mul_nonneg (a := r) (b := -I2) (by grind) (by grind)
      have := hP (by grind)
      grind
  case shunt.shunt r R =>
    simp only [mem_def] at h
    obtain ⟨rfl, h1⟩ := hd
    have := hP hV
    have h2 : V2 / r = I1 - I2 := by have : r ≠ 0 := by grind
                                     grind
    have h3 := Itv.div_pos (a := -V2) (b := r) (by grind) (by grind)
    grind
  case shuntC.shuntC => obtain ⟨rfl, h1⟩ := hd; have := hP hV; grind
  case seriesL.seriesL => obtain ⟨h1, rfl⟩ := hd; have := hP (by grind); grind
  case seriesD.seriesD d D =>
    subst h
    obtain ⟨h1, rfl⟩ := hd
    refine ⟨?_, by simp⟩
    simp only [Diode.law, Diode.Valid] at h1 hS
    rcases h1 with h1 | h1 | h1 | h1
    · grind
    · grind
    · grind
    · have := hP (by grind); grind
  case shuntD.shuntD d D =>
    subst h
    obtain ⟨rfl, h1⟩ := hd
    have := hP hV
    simp only [Diode.law, Diode.Valid] at h1 hS
    grind
  case follower.follower q Q =>
    subst h
    obtain ⟨ic, h1, rfl⟩ := hd
    refine ⟨?_, by simp⟩
    simp only [Bjt.law, Bjt.Valid] at h1 hS
    have hb := Rat.mul_nonneg (a := q.betaMin) (b := I1)
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
    · grind
    · have := hb (by grind) (by grind); grind
    · grind
    · grind
    · have := hP (by grind); grind
    · grind
  case npnInv.npnInv q rc Q RC =>
    obtain ⟨rfl, h⟩ := h
    simp only [mem_def] at h
    obtain ⟨ic, h1, h2⟩ := hd
    have h3 : 0 < ic + I2 := by
      have e : ic + I2 = (R.hi - V2) / rc := by have : rc ≠ 0 := by grind
                                                grind
      rw [e]; exact Itv.div_pos (by grind) (by grind)
    simp only [Bjt.law, Bjt.Valid] at h1 hS
    grind
  case nmosInv.nmosInv m rd M RD =>
    obtain ⟨rfl, h⟩ := h
    simp only [mem_def] at h
    obtain ⟨h0, ic, h1, h2⟩ := hd
    have h3 : 0 < ic + I2 := by
      have e : ic + I2 = (R.hi - V2) / rd := by have : rd ≠ 0 := by grind
                                                grind
      rw [e]; exact Itv.div_pos (by grind) (by grind)
    simp only [Mosfet.law, Mosfet.Valid] at h1 hS
    grind

/-- In the sourcing quadrant at the output, a stage is in the sourcing quadrant at its input. -/
theorem Stage.den_back {s : Stage Rat} {S : Stage Itv} (h : s.In S) (hS : S.powerB = true)
    {R : Itv} {P : Reach Trace} {T : PowerTy} (hT : T.Models P) {vc : Itv} (side : S.sideB vc T = true)
    {V1 I1 V2 I2 : Rat} {t : Trace} (hp : P V1 I1 t) (hd : s.den (.dc R) V1 I1 V2 I2)
    (hV : 0 ≤ V2) (hI : 0 ≤ I2) : 0 ≤ V1 ∧ 0 ≤ I1 := by
  have hn := hT.neg _ _ _ hp
  cases s <;> cases S <;> simp only [Stage.Rel] at h <;>
    simp only [Stage.powerB, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at hS <;>
    simp only [Stage.den, Model.dc, id, Stage.sideB] at hd side
  case series.series r R =>
    simp only [mem_def] at h
    obtain ⟨h1, rfl⟩ := hd
    have := Rat.mul_nonneg (a := r) (b := I2) (by grind) hI
    grind
  case shunt.shunt r R =>
    simp only [mem_def] at h
    obtain ⟨rfl, h1⟩ := hd
    have h2 : V2 / r = I1 - I2 := by have : r ≠ 0 := by grind
                                     grind
    have h3 := Itv.div_nonneg (a := V2) (b := r) hV (by grind)
    grind
  case shuntC.shuntC => grind
  case seriesL.seriesL => grind
  case seriesD.seriesD d D => subst h; simp only [Diode.law, Diode.Valid] at hd hS; grind
  case shuntD.shuntD d D => subst h; simp only [Diode.law, Diode.Valid] at hd hS; grind
  case follower.follower q Q =>
    subst h
    obtain ⟨ic, h1, rfl⟩ := hd
    simp only [Bjt.law, Bjt.Valid] at h1 hS
    grind
  case npnInv.npnInv q rc Q RC =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨ic, h1, h2⟩ := hd
    simp only [Bjt.law, Bjt.Valid] at h1 hS
    grind
  case nmosInv.nmosInv m rd M RD => grind

/-- Current gain of a follower: the source resistance seen at the emitter. -/
theorem emitter_resistance {Z ib ic bm bM : Rat} {z : Itv} (hZ : Z ∈ z) (hZ0 : 0 ≤ Z) (hb0 : 0 ≤ bm)
    (hbM : bm ≤ bM) (hib : 0 ≤ ib) (h1 : bm * ib ≤ ic) (h2 : ic ≤ bM * ib) :
    ∃ Z', Z' ∈ (⟨rmax 0 z.lo / (1 + bM), z.hi / (1 + bm)⟩ : Itv) ∧ 0 ≤ Z' ∧
      Z' * (ib + ic) = Z * ib := by
  rw [mem_def] at hZ
  have hzl : rmax 0 z.lo ≤ Z := by simp only [rmax]; grind
  have hz0 : 0 ≤ rmax 0 z.lo := by simp only [rmax]; grind
  by_cases e : ib = 0
  · subst e
    refine ⟨Z / (1 + bm), ⟨?_, ?_⟩, Itv.div_nonneg hZ0 (by grind), by grind⟩
    · apply Itv.div_le_div (by grind) (by grind)
      have a := Rat.mul_le_mul_of_nonneg_right hzl (show 0 ≤ 1 + bm by grind)
      have b := Rat.mul_le_mul_of_nonneg_left (show 1 + bm ≤ 1 + bM by grind) hZ0
      grind
    · apply Itv.div_le_div (by grind) (by grind)
      exact Rat.mul_le_mul_of_nonneg_right hZ.2 (by grind)
  · have hp : 0 < ib := by grind
    have hm := Rat.mul_nonneg hb0 hib
    have hs : 0 < ib + ic := by grind
    refine ⟨Z * ib / (ib + ic), ⟨?_, ?_⟩, Itv.div_nonneg (Rat.mul_nonneg hZ0 hib) hs, by grind⟩
    · apply Itv.div_le_div (by grind) hs
      have a := Rat.mul_le_mul_of_nonneg_right hzl (show 0 ≤ ib + ic by grind)
      have b := Rat.mul_le_mul_of_nonneg_left (show ib + ic ≤ (1 + bM) * ib by grind) hZ0
      grind
    · apply Itv.div_le_div hs (by grind)
      have a := Rat.mul_le_mul_of_nonneg_left (show (1 + bm) * ib ≤ ib + ic by grind) hZ0
      have b := Rat.mul_le_mul_of_nonneg_right hZ.2 (show 0 ≤ ib + ic by grind)
      grind

theorem mem_map_some {α β : Type} {o : Option α} {x : α} (f : α → β) (h : o = some x) :
    f x ∈ (o.map f).toList := by subst h; simp

end ElectroLean

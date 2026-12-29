import ElectroLean.Netlist
/-!
# What each element is put through

Port behaviour says nothing about the parts in between. A `Use` is one element together with the
voltages across it and the currents through it. `Netlist.HasUse` reads uses off a solution of
Kirchhoff's laws; `Chain.HasUse` is the same thing for cascades, and `hasUse_correct` relates the two.
-/
namespace ElectroLean

/-- An element in operation. Two-terminal elements: voltage across, current through. -/
inductive Use (K : Type) where
  | res (p : Part) (v i : K)
  | cap (p : Part) (v i : K)
  | ind (p : Part) (v i : K)
  | diode (d : Diode) (v i : K)
  | npn (q : Bjt) (vbe ib vce ic : K)
  | nmos (m : Mosfet) (vgs vds id : K)

/-- At most `k` times every rating: `k = 1` for the datasheet limits, less for derating. A part of
unknown rating never passes. -/
def Use.Within (k : Rat) : Use Rat → Prop
  | .res p v i => ∃ w, p.max = some w ∧ v * i ≤ k * w
  | .cap p v _ => ∃ w, p.max = some w ∧ -(k * w) ≤ v ∧ v ≤ k * w
  | .ind p _ i => ∃ w, p.max = some w ∧ -(k * w) ≤ i ∧ i ≤ k * w
  | .diode d v i => v * i ≤ k * d.pMax ∧ i ≤ k * d.imax
  | .npn q vbe ib vce ic =>
      vbe * ib + vce * ic ≤ k * q.pMax ∧ vce ≤ k * q.vceMax ∧ ib + ic ≤ k * q.ieMax
  | .nmos m vgs vds id =>
      vds * id ≤ k * m.pMax ∧ vds ≤ k * m.vdsMax ∧ id ≤ k * m.idMax ∧ vgs ≤ k * m.vgsMax

section
variable {K : Type} [Lean.Grind.CommRing K]

/-- The use of an element, given node voltages and its branch currents. Op-amps have no ratings here. -/
def Elem.use (v : Nat → K) (i : K × K) : Elem Part → Option (Use K)
  | .res a b p => some (.res p (v a - v b) i.1)
  | .cap a b p => some (.cap p (v a - v b) i.1)
  | .ind a b p => some (.ind p (v a - v b) i.1)
  | .diode a b d => some (.diode d (v a - v b) i.1)
  | .npn c b e q => some (.npn q (v b - v e) i.1 (v c - v e) i.2)
  | .nmos d g s m => some (.nmos m (v g - v s) (v d - v s) i.1)
  | .opamp .. | .supply _ => none

/-- Some solution of the netlist with these port values puts an element of the design through `u`.
`nl` has the actual component values, `np` the parts. The first five conditions are `Behaves`. -/
def Netlist.HasUse (M : Model K) (nl : Netlist Rat) (np : Netlist Part) (inp out : Nat)
    (V1 I1 V2 I2 : K) (u : Use K) : Prop :=
  ∃ (v : Nat → K) (is : List (K × K)), (v 0 = 0 ∧ v inp = V1 ∧ v out = V2 ∧ nl.Laws M v is ∧
    ∀ n, n ≠ 0 → nl.leaving is n = (if n = inp then I1 else 0) - (if n = out then I2 else 0)) ∧
    ∃ x ∈ np.zip is, x.1.use v x.2 = some u

/-- Uses in one stage with the given port values. Implies `Stage.den`. -/
def Stage.HasUse (M : Model K) : Stage Rat → Stage Part → K → K → K → K → Use K → Prop
  | .series r, .series p, V1, I1, V2, I2, u =>
      (Stage.series r).den M V1 I1 V2 I2 ∧ u = .res p (V1 - V2) I1
  | .shunt r, .shunt p, V1, I1, V2, I2, u =>
      (Stage.shunt r).den M V1 I1 V2 I2 ∧ u = .res p V1 (I1 - I2)
  | .shuntC r, .shuntC p, V1, I1, V2, I2, u =>
      (Stage.shuntC r).den M V1 I1 V2 I2 ∧ u = .cap p V1 (I1 - I2)
  | .seriesC r, .seriesC p, V1, I1, V2, I2, u =>
      (Stage.seriesC r).den M V1 I1 V2 I2 ∧ u = .cap p (V1 - V2) I1
  | .seriesL r, .seriesL p, V1, I1, V2, I2, u =>
      (Stage.seriesL r).den M V1 I1 V2 I2 ∧ u = .ind p (V1 - V2) I1
  | .shuntL r, .shuntL p, V1, I1, V2, I2, u =>
      (Stage.shuntL r).den M V1 I1 V2 I2 ∧ u = .ind p V1 (I1 - I2)
  | .noninv rf rg, .noninv pf pg, V1, I1, V2, _, u =>
      I1 = 0 ∧ ∃ Vx i, M.amp V1 Vx V2 ∧ V2 - Vx = M.res rf * i ∧ Vx = M.res rg * i ∧
        (u = .res pf (V2 - Vx) i ∨ u = .res pg Vx i)
  | .inv rin rf, .inv pin pf, V1, I1, V2, _, u =>
      ∃ Vx, V1 - Vx = M.res rin * I1 ∧ M.amp 0 Vx V2 ∧ Vx - V2 = M.res rf * I1 ∧
        (u = .res pin (V1 - Vx) I1 ∨ u = .res pf (Vx - V2) I1)
  | .seriesD d, .seriesD e, V1, I1, V2, I2, u =>
      (Stage.seriesD d).den M V1 I1 V2 I2 ∧ u = .diode e (V1 - V2) I1
  | .shuntD d, .shuntD e, V1, I1, V2, I2, u =>
      (Stage.shuntD d).den M V1 I1 V2 I2 ∧ u = .diode e V1 (I1 - I2)
  | .follower q, .follower p, V1, I1, V2, I2, u =>
      ∃ ic, M.npn q (V1 - V2) I1 (M.vcc - V2) ic ∧ I2 = I1 + ic ∧
        u = .npn p (V1 - V2) I1 (M.vcc - V2) ic
  | .npnInv q rc, .npnInv p pc, V1, I1, V2, I2, u =>
      ∃ ic, M.npn q V1 I1 V2 ic ∧ M.vcc - V2 = M.res rc * (ic + I2) ∧
        (u = .res pc (M.vcc - V2) (ic + I2) ∨ u = .npn p V1 I1 V2 ic)
  | .nmosInv m rd, .nmosInv n pd, V1, I1, V2, I2, u =>
      I1 = 0 ∧ ∃ id, M.nmos m V1 V2 id ∧ M.vcc - V2 = M.res rd * (id + I2) ∧
        (u = .res pd (M.vcc - V2) (id + I2) ∨ u = .nmos n V1 V2 id)
  | _, _, _, _, _, _, _ => False

/-- Uses anywhere in a cascade. -/
def Chain.HasUse (M : Model K) : Chain Rat → Chain Part → K → K → K → K → Use K → Prop
  | s :: c, p :: d, V1, I1, V2, I2, u => ∃ Vm Im,
      (s.HasUse M p V1 I1 Vm Im u ∧ Chain.den M c Vm Im V2 I2) ∨
      (s.den M V1 I1 Vm Im ∧ Chain.HasUse M c d Vm Im V2 I2 u)
  | _, _, _, _, _, _, _ => False

/-! ## Correctness

A solution of a compiled cascade splits into solutions of its first stage and of the rest, and two
solutions that agree at the node in between can be glued. That leaves one stage at a time. -/

/-- A solution of the netlist: node voltages and branch currents, with the given port values. -/
def Netlist.Solves (M : Model K) (nl : Netlist Rat) (inp out : Nat) (V1 I1 V2 I2 : K)
    (v : Nat → K) (is : List (K × K)) : Prop :=
  v 0 = 0 ∧ v inp = V1 ∧ v out = V2 ∧ nl.Laws M v is ∧
    ∀ n, n ≠ 0 → nl.leaving is n = (if n = inp then I1 else 0) - (if n = out then I2 else 0)

/-- An element of the design goes through `u` in this solution. -/
def Netlist.UseAt (np : Netlist Part) (v : Nat → K) (is : List (K × K)) (u : Use K) : Prop :=
  ∃ x ∈ np.zip is, x.1.use v x.2 = some u

open Netlist

theorem Netlist.laws_append (M : Model K) (v : Nat → K) (b : Netlist Rat) :
    ∀ (a : Netlist Rat) (is : List (K × K)), Laws M v (a ++ b) is ↔
      ∃ i1 i2, is = i1 ++ i2 ∧ i1.length = a.length ∧ Laws M v a i1 ∧ Laws M v b i2
  | [], is => by
    constructor
    · intro h; exact ⟨[], is, rfl, rfl, trivial, h⟩
    · rintro ⟨i1, i2, rfl, h1, -, h⟩
      obtain rfl := List.length_eq_zero_iff.1 h1
      exact h
  | e :: a, [] => by simp [Laws]
  | e :: a, i :: is => by
    simp only [List.cons_append, Laws, laws_append M v b a is]
    constructor
    · rintro ⟨h, i1, i2, rfl, h1, h2, h3⟩
      exact ⟨i :: i1, i2, rfl, by simp [h1], ⟨h, h2⟩, h3⟩
    · rintro ⟨_ | ⟨j, i1⟩, i2, h, h1, h2, h3⟩
      · simp at h1
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨h2.1, i1, i2, rfl, by simpa using h1, h2.2, h3⟩

theorem Netlist.leaving_append (b : Netlist Rat) (i2 : List (K × K)) (n : Nat) :
    ∀ (a : Netlist Rat) (i1 : List (K × K)), i1.length = a.length →
      leaving (a ++ b) (i1 ++ i2) n = leaving a i1 n + leaving b i2 n
  | [], [], _ => by simp only [List.nil_append, leaving]; grind
  | e :: a, i :: i1, h => by
    simp only [List.cons_append, leaving, leaving_append b i2 n a i1 (by simpa using h)]; grind
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- A stage does not touch nodes beyond its output. -/
theorem Stage.leaving_high (s : Stage Rat) (k n : Nat) (hn : s.next k < n) (is : List (K × K)) :
    leaving (s.elems k) is n = 0 := by
  cases s <;> simp only [Stage.next, Stage.elems] at * <;>
    rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨l, is⟩⟩⟩ <;> simp only [leaving, Elem.out] <;> grind

theorem Chain.compile_single (s : Stage α) (k : Nat) : Chain.compile [s] k = s.elems k := by
  simp only [Chain.compile, List.append_nil]

theorem Stage.next_ge (s : Stage α) (k : Nat) : k ≤ s.next k := by
  cases s <;> simp only [Stage.next] <;> omega

/-- The laws of a stage only look at nodes up to its output. -/
theorem Stage.laws_congr (M : Model K) (s : Stage Rat) (k : Nat) (v w : Nat → K)
    (h : ∀ n, n ≤ s.next k → v n = w n) (is : List (K × K)) (hl : Laws M v (s.elems k) is) :
    Laws M w (s.elems k) is := by
  have h0 := h 0 (by omega)
  have h1 := h k (s.next_ge k)
  cases s <;> simp only [Stage.next, Stage.elems] at * <;>
    have h2 := h (k + 1) <;> have h3 := h (k + 2) <;>
    rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨l, _ | ⟨m, is⟩⟩⟩⟩ <;>
    simp only [Laws, Elem.law, and_false] at hl ⊢ <;> grind

theorem Stage.use_congr (s : Stage Part) (k : Nat) (v w : Nat → K)
    (h : ∀ n, n = 0 ∨ (k ≤ n ∧ n ≤ s.next k) → v n = w n) (e : Elem Part) (he : e ∈ s.elems k)
    (i : K × K) : e.use v i = e.use w i := by
  have h0 := h 0 (.inl rfl)
  have h1 := h k (.inr ⟨by omega, s.next_ge k⟩)
  cases s <;> simp only [Stage.next, Stage.elems] at * <;>
    have h2 := h (k + 1) <;> have h3 := h (k + 2) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
    first
      | (subst he; simp_all [Elem.use])
      | (rcases he with rfl | rfl <;> simp_all [Elem.use])
      | (rcases he with rfl | rfl | rfl <;> simp_all [Elem.use])

theorem Chain.use_congr (v w : Nat → K) (h0 : v 0 = w 0) : ∀ (c : Chain Part) (k : Nat),
    (∀ n, k ≤ n → v n = w n) → ∀ e ∈ c.compile k, ∀ i, e.use v i = e.use w i
  | [], _, _, _, he, _ => by simp [Chain.compile] at he
  | s :: c, k, h, e, he, i => by
    rcases List.mem_append.1 he with he | he
    · exact s.use_congr k v w (fun n hn => hn.elim (· ▸ h0) fun hn => h n hn.1) e he i
    · exact Chain.use_congr v w h0 c _
        (fun n hn => h n (Nat.le_trans (s.next_ge k) hn)) e he i

theorem Netlist.UseAt.congr {np : Netlist Part} {v w : Nat → K} {is : List (K × K)} {u : Use K}
    (h : ∀ e ∈ np, ∀ i, e.use v i = e.use w i) : UseAt np v is u → UseAt np w is u
  | ⟨x, hx, hu⟩ => ⟨x, hx, by rw [← h x.1 (List.of_mem_zip hx).1]; exact hu⟩

theorem Netlist.useAt_append {a b : Netlist Part} {v : Nat → K} {i1 i2 : List (K × K)} {u : Use K}
    (h : i1.length = a.length) : UseAt (a ++ b) v (i1 ++ i2) u ↔ UseAt a v i1 u ∨ UseAt b v i2 u := by
  simp only [UseAt, List.zip_append h.symm, List.mem_append]
  constructor
  · rintro ⟨x, hx | hx, hu⟩
    · exact .inl ⟨x, hx, hu⟩
    · exact .inr ⟨x, hx, hu⟩
  · rintro (⟨x, hx, hu⟩ | ⟨x, hx, hu⟩)
    · exact ⟨x, .inl hx, hu⟩
    · exact ⟨x, .inr hx, hu⟩

/-- A solution of a cascade solves its first stage and the rest, for some current in between. -/
theorem Netlist.Solves.split {M : Model K} {s : Stage Rat} {c : Chain Rat} {k : Nat}
    {V1 I1 V2 I2 : K} {v : Nat → K} {is : List (K × K)}
    (h : Solves M (Chain.compile (s :: c) k) k (Chain.outNode (s :: c) k) V1 I1 V2 I2 v is) :
    ∃ i1 i2 Im, is = i1 ++ i2 ∧ i1.length = (s.elems k).length ∧
      Solves M (s.elems k) k (s.next k) V1 I1 (v (s.next k)) Im v i1 ∧
      Solves M (c.compile (s.next k)) (s.next k) (c.outNode (s.next k)) (v (s.next k)) Im V2 I2 v i2 := by
  obtain ⟨h0, h1, h2, hl, hn⟩ := h
  obtain ⟨i1, i2, rfl, hlen, l1, l2⟩ := (laws_append M v _ _ is).1 hl
  have ge := Chain.le_outNode c (s.next k)
  have kn := s.next_ge k
  simp only [Chain.compile, Chain.outNode, leaving_append _ i2 _ _ i1 hlen] at hn h2
  refine ⟨i1, i2, leaving (c.compile (s.next k)) i2 (s.next k) +
    (if s.next k = c.outNode (s.next k) then I2 else 0), rfl, hlen,
    ⟨h0, h1, rfl, l1, fun n hn0 => ?_⟩, h0, rfl, h2, l2, fun n hn0 => ?_⟩
  all_goals
    have a := hn n hn0
    rcases Nat.lt_trichotomy n (s.next k) with lt | rfl | gt
    · have b := leaving_low M v c (s.next k) i2 n hn0 lt l2
      grind
    · grind
    · have b := s.leaving_high k n gt i1
      grind

/-- Solutions of a first stage and of the rest that agree in between give one of the cascade. -/
theorem Netlist.Solves.glue {M : Model K} {s : Stage Rat} {c : Chain Rat} {k : Nat}
    {V1 I1 Vm Im V2 I2 : K} {v w : Nat → K} {i1 i2 : List (K × K)}
    (hs : Solves M (s.elems k) k (s.next k) V1 I1 Vm Im v i1) (hlen : i1.length = (s.elems k).length)
    (hc : Solves M (c.compile (s.next k)) (s.next k) (c.outNode (s.next k)) Vm Im V2 I2 w i2) :
    ∃ x : Nat → K, (∀ n, n ≤ s.next k → v n = x n) ∧ (∀ n, s.next k ≤ n → w n = x n) ∧ w 0 = x 0 ∧
      Solves M (Chain.compile (s :: c) k) k (Chain.outNode (s :: c) k) V1 I1 V2 I2 x (i1 ++ i2) := by
  obtain ⟨h0, h1, h2, l1, hn⟩ := hs
  obtain ⟨g0, g1, g2, l2, gn⟩ := hc
  have ge := Chain.le_outNode c (s.next k)
  have kn := s.next_ge k
  have e1 : ∀ n, n ≤ s.next k → v n = (fun n => if n < s.next k then v n else w n) n := by grind
  have e2 : ∀ n, s.next k ≤ n → w n = (fun n => if n < s.next k then v n else w n) n := by grind
  have e3 : w 0 = (fun n => if n < s.next k then v n else w n) 0 := by grind
  refine ⟨_, e1, e2, e3, by grind, by grind, by simp only [Chain.outNode]; grind,
    (laws_append M _ _ _ _).2 ⟨i1, i2, rfl, hlen, s.laws_congr M k _ _ e1 i1 l1,
      ElectroLean.laws_congr M _ _ e3 c _ i2 e2 l2⟩, fun n hn0 => ?_⟩
  simp only [Chain.compile, Chain.outNode, leaving_append _ i2 _ _ i1 hlen]
  have a := hn n hn0
  have b := gn n hn0
  grind

theorem Netlist.laws_length {M : Model K} {v : Nat → K} : ∀ {nl : Netlist Rat} {is : List (K × K)},
    Laws M v nl is → is.length = nl.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [laws_length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Stage.Rel.next {P : α → β → Prop} : ∀ {s : Stage α} {p : Stage β}, s.Rel P p → ∀ k,
    p.next k = s.next k := by
  intro s p h k; cases s <;> cases p <;> first | rfl | exact h.elim

theorem Stage.Rel.length {P : α → β → Prop} : ∀ {s : Stage α} {p : Stage β}, s.Rel P p → ∀ k,
    (p.elems k).length = (s.elems k).length := by
  intro s p h k; cases s <;> cases p <;> first | rfl | exact h.elim

/-- One stage: the netlist's uses are those of `Stage.HasUse`. -/
theorem Stage.use_sound (M : Model K) {P : Rat → Part → Prop} {s : Stage Rat} {p : Stage Part}
    (hp : s.Rel P p) {k : Nat} (hk : 0 < k) {V1 I1 V2 I2 : K} {v : Nat → K} {is : List (K × K)}
    {u : Use K} (h : Solves M (s.elems k) k (s.next k) V1 I1 V2 I2 v is)
    (hu : UseAt (p.elems k) v is u) : s.HasUse M p V1 I1 V2 I2 u := by
  obtain ⟨h0, h1, h2, hl, hn⟩ := h
  have n0 := hn k (by omega)
  have n1 := hn (k + 1) (by omega)
  have n2 := hn (k + 2) (by omega)
  obtain ⟨x, hx, hu⟩ := hu
  cases s <;> cases p <;> (first | exact hp.elim | skip) <;>
    simp only [Stage.elems, Stage.next] at * <;>
    rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨l, _ | ⟨m, is⟩⟩⟩⟩ <;>
    simp only [Laws, and_false, and_true, Elem.law, leaving, Elem.out] at hl n0 n1 n2 <;>
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
      at hx <;>
    simp only [Stage.HasUse, Stage.den]
  case buffer.buffer => subst hx; simp [Elem.use] at hu
  case noninv.noninv =>
    refine ⟨by grind, v (k + 1), j.1, by grind, by grind, by grind, ?_⟩
    rcases hx with rfl | rfl | rfl <;> simp only [Elem.use] at hu <;> grind
  case inv.inv =>
    refine ⟨v (k + 1), by grind, by grind, by grind, ?_⟩
    rcases hx with rfl | rfl | rfl <;> simp only [Elem.use] at hu <;> grind
  case follower.follower =>
    refine ⟨j.2, by grind, by grind, ?_⟩
    rcases hx with rfl | rfl <;> simp only [Elem.use] at hu <;> grind
  case npnInv.npnInv =>
    have e : v (k + 2) - v 0 = V2 := by grind
    have e' : v k - v 0 = V1 := by grind
    refine ⟨l.2, by grind, by grind, ?_⟩
    rcases hx with rfl | rfl | rfl <;> simp only [Elem.use] at hu <;> grind
  case nmosInv.nmosInv =>
    have e : v (k + 2) - v 0 = V2 := by grind
    have e' : v k - v 0 = V1 := by grind
    refine ⟨by grind, l.1, by grind, by grind, ?_⟩
    rcases hx with rfl | rfl | rfl <;> simp only [Elem.use] at hu <;> grind
  case series.series | seriesC.seriesC | seriesL.seriesL | seriesD.seriesD =>
    have e : i.1 = I1 := by grind
    have e' : I2 = I1 := by grind
    subst hx; simp only [Elem.use] at hu
    grind
  all_goals
    have e : i.1 = I1 - I2 := by grind
    have e' : v k - v 0 = V1 := by grind
    subst hx; simp only [Elem.use] at hu
    grind

theorem Stage.HasUse.den {M : Model K} {s : Stage Rat} {p : Stage Part} {V1 I1 V2 I2 : K} {u : Use K}
    (h : s.HasUse M p V1 I1 V2 I2 u) : s.den M V1 I1 V2 I2 := by
  cases s <;> cases p <;> simp only [Stage.HasUse] at h
  case noninv.noninv => obtain ⟨h1, Vx, i, h2, h3, h4, -⟩ := h; exact ⟨h1, Vx, i, h2, h3, h4⟩
  case inv.inv => obtain ⟨Vx, h1, h2, h3, -⟩ := h; exact ⟨Vx, h1, h2, h3⟩
  case follower.follower => obtain ⟨ic, h1, h2, -⟩ := h; exact ⟨ic, h1, h2⟩
  case npnInv.npnInv => obtain ⟨ic, h1, h2, -⟩ := h; exact ⟨ic, h1, h2⟩
  case nmosInv.nmosInv => obtain ⟨h0, id, h1, h2, -⟩ := h; exact ⟨h0, id, h1, h2⟩
  all_goals exact h.1

/-- One stage: every use of `Stage.HasUse` occurs in a solution of the netlist. -/
theorem Stage.use_complete (M : Model K) {s : Stage Rat} {p : Stage Part} {k : Nat} (hk : 0 < k)
    {V1 I1 V2 I2 : K} {u : Use K} (h : s.HasUse M p V1 I1 V2 I2 u) :
    ∃ v is, Solves M (s.elems k) k (s.next k) V1 I1 V2 I2 v is ∧ UseAt (p.elems k) v is u := by
  cases s <;> cases p <;> simp only [Stage.HasUse, Stage.den] at h <;>
    simp only [Solves, UseAt, Stage.elems, Stage.next]
  case series.series | seriesC.seriesC | seriesL.seriesL | seriesD.seriesD =>
    refine ⟨fun n => if n = 0 then 0 else if n = k then V1 else V2, [(I1, 0)],
      ⟨by simp, by grind, by grind, ⟨?_, trivial⟩, ?_⟩, _, List.mem_singleton.2 rfl, ?_⟩
    · simp only [Elem.law]; grind
    · intro n hn; simp only [leaving, Elem.out]; grind
    · simp only [Elem.use]; grind
  case shunt.shunt | shuntC.shuntC | shuntL.shuntL | shuntD.shuntD =>
    have e : V1 - 0 = V1 := by grind
    refine ⟨fun n => if n = 0 then 0 else V1, [(I1 - I2, 0)],
      ⟨by simp, by grind, by grind, ⟨?_, trivial⟩, ?_⟩, _, List.mem_singleton.2 rfl, ?_⟩
    · simp only [Elem.law]; grind
    · intro n hn; simp only [leaving, Elem.out]; grind
    · simp only [Elem.use]; grind
  case noninv.noninv =>
    obtain ⟨h1, Vx, i, h2, h3, h4, hu⟩ := h
    have e : Vx - 0 = Vx := by grind
    refine ⟨fun n => if n = 0 then 0 else if n = k then V1 else if n = k + 1 then Vx else V2,
      [(I2 + i, 0), (i, 0), (i, 0)],
      ⟨by simp, by grind, by grind, ⟨?_, ?_, ?_, trivial⟩, ?_⟩, ?_⟩
    any_goals simp only [Elem.law]; grind
    · intro n hn; simp only [leaving, Elem.out]; grind
    · rcases hu with rfl | rfl
      · exact ⟨_, .tail _ (.head _), by simp only [Elem.use]; grind⟩
      · exact ⟨_, .tail _ (.tail _ (.head _)), by simp only [Elem.use]; grind⟩
  case inv.inv =>
    obtain ⟨Vx, h1, h2, h3, hu⟩ := h
    refine ⟨fun n => if n = 0 then 0 else if n = k then V1 else if n = k + 1 then Vx else V2,
      [(I1, 0), (I2 - I1, 0), (I1, 0)],
      ⟨by simp, by grind, by grind, ⟨?_, ?_, ?_, trivial⟩, ?_⟩, ?_⟩
    any_goals simp only [Elem.law]; grind
    · intro n hn; simp only [leaving, Elem.out]; grind
    · rcases hu with rfl | rfl
      · exact ⟨_, .head _, by simp only [Elem.use]; grind⟩
      · exact ⟨_, .tail _ (.tail _ (.head _)), by simp only [Elem.use]; grind⟩
  case follower.follower =>
    obtain ⟨ic, h1, h2, hu⟩ := h
    refine ⟨fun n => if n = 0 then 0 else if n = k then V1 else if n = k + 1 then M.vcc else V2,
      [(ic, 0), (I1, ic)], ⟨by simp, by grind, by grind, ⟨?_, ?_, trivial⟩, ?_⟩,
      _, .tail _ (.head _), by simp only [Elem.use]; grind⟩
    any_goals simp only [Elem.law]; grind
    intro n hn; simp only [leaving, Elem.out]; grind
  case npnInv.npnInv =>
    obtain ⟨ic, h1, h2, hu⟩ := h
    have e : V1 - 0 = V1 := by grind
    have e' : V2 - 0 = V2 := by grind
    refine ⟨fun n => if n = 0 then 0 else if n = k then V1 else if n = k + 1 then M.vcc else V2,
      [(ic + I2, 0), (ic + I2, 0), (I1, ic)],
      ⟨by simp, by grind, by grind, ⟨?_, ?_, ?_, trivial⟩, ?_⟩, ?_⟩
    any_goals simp only [Elem.law]; grind
    · intro n hn; simp only [leaving, Elem.out]; grind
    · rcases hu with rfl | rfl
      · exact ⟨_, .tail _ (.head _), by simp only [Elem.use]; grind⟩
      · exact ⟨_, .tail _ (.tail _ (.head _)), by simp only [Elem.use]; grind⟩
  case nmosInv.nmosInv =>
    obtain ⟨h0, id, h1, h2, hu⟩ := h
    have e : V1 - 0 = V1 := by grind
    have e' : V2 - 0 = V2 := by grind
    refine ⟨fun n => if n = 0 then 0 else if n = k then V1 else if n = k + 1 then M.vcc else V2,
      [(id + I2, 0), (id + I2, 0), (id, 0)],
      ⟨by simp, by grind, by grind, ⟨?_, ?_, ?_, trivial⟩, ?_⟩, ?_⟩
    any_goals simp only [Elem.law]; grind
    · intro n hn; simp only [leaving, Elem.out]; grind
    · rcases hu with rfl | rfl
      · exact ⟨_, .tail _ (.head _), by simp only [Elem.use]; grind⟩
      · exact ⟨_, .tail _ (.tail _ (.head _)), by simp only [Elem.use]; grind⟩

/-- Netlist uses, from a solution on. -/
theorem hasUse_sound (M : Model K) (P : Rat → Part → Prop) : ∀ (r : Chain Rat) (c : Circuit) (k : Nat)
    (V1 I1 V2 I2 : K) (u : Use K) (v : Nat → K) (is : List (K × K)), 0 < k → r.Rel P c →
    Solves M (r.compile k) k (r.outNode k) V1 I1 V2 I2 v is → UseAt (Chain.compile c k) v is u →
    Chain.HasUse M r c V1 I1 V2 I2 u
  | [], [], _, _, _, _, _, _, _, _, _, _, _, ⟨_, hx, _⟩ => by simp [Chain.compile] at hx
  | s :: r, p :: c, k, V1, I1, V2, I2, u, v, is, hk, ⟨hp, hr⟩, h, hu => by
    obtain ⟨i1, i2, Im, rfl, hlen, h1, h2⟩ := h.split
    have hk' := Nat.lt_of_lt_of_le hk (s.next_ge k)
    rcases (useAt_append (hlen.trans (hp.length k).symm)).1 hu with hu | hu
    · exact ⟨_, Im, .inl ⟨s.use_sound M hp hk h1 hu, compile_sound M r _ _ _ _ _ hk' ⟨v, i2, h2⟩⟩⟩
    · rw [hp.next k] at hu
      refine ⟨_, Im, .inr ⟨?_, hasUse_sound M P r c _ _ _ _ _ u v i2 hk' hr h2 hu⟩⟩
      obtain ⟨_, _, h, rfl, rfl⟩ := compile_sound M [s] k V1 I1 (v (s.next k)) Im hk
        ⟨v, i1, by rw [Chain.compile_single]; exact h1⟩
      exact h
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _ => h.elim

theorem hasUse_complete (M : Model K) (P : Rat → Part → Prop) : ∀ (r : Chain Rat) (c : Circuit)
    (k : Nat) (V1 I1 V2 I2 : K) (u : Use K), 0 < k → r.Rel P c → Chain.HasUse M r c V1 I1 V2 I2 u →
    ∃ v is, Solves M (r.compile k) k (r.outNode k) V1 I1 V2 I2 v is ∧ UseAt (Chain.compile c k) v is u
  | s :: r, p :: c, k, V1, I1, V2, I2, u, hk, ⟨hp, hr⟩, ⟨Vm, Im, h⟩ => by
    have hk' := Nat.lt_of_lt_of_le hk (s.next_ge k)
    have key : ∃ v i1 w i2, Solves M (s.elems k) k (s.next k) V1 I1 Vm Im v i1 ∧
        Solves M (Chain.compile r (s.next k)) (s.next k) (Chain.outNode r (s.next k)) Vm Im V2 I2 w i2 ∧
        (UseAt (p.elems k) v i1 u ∨ UseAt (Chain.compile c (s.next k)) w i2 u) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨v, i1, h1, hu⟩ := Stage.use_complete M hk h1
        obtain ⟨w, i2, h2⟩ := compile_complete M r _ _ _ _ _ hk' h2
        exact ⟨v, i1, w, i2, h1, h2, .inl hu⟩
      · obtain ⟨v, i1, h1⟩ := compile_complete M [s] k V1 I1 Vm Im hk ⟨_, _, h1, rfl, rfl⟩
        obtain ⟨w, i2, h2, hu⟩ := hasUse_complete M P r c _ _ _ _ _ u hk' hr h2
        rw [Chain.compile_single] at h1
        exact ⟨v, i1, w, i2, h1, h2, .inr hu⟩
    obtain ⟨v, i1, w, i2, h1, h2, hu⟩ := key
    have hlen := laws_length h1.2.2.2.1
    obtain ⟨x, e1, e2, e3, hx⟩ := h1.glue hlen h2
    refine ⟨x, i1 ++ i2, hx, (useAt_append (hlen.trans (hp.length k).symm)).2 (hu.imp ?_ ?_)⟩
    · refine UseAt.congr (p.use_congr k v x fun n hn => e1 n ?_)
      rw [hp.next k] at hn; omega
    · rw [hp.next k]
      exact UseAt.congr (Chain.use_congr w x e3 c _ e2)
  | [], _, _, _, _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, h, _ => h.elim

/-- Elements of the netlist go through exactly what the cascade semantics says. -/
theorem hasUse_correct (M : Model K) (P : Rat → Part → Prop) (r : Chain Rat) (c : Circuit)
    (h : r.Rel P c) (V1 I1 V2 I2 : K) (u : Use K) :
    Netlist.HasUse M (r.compile 1) (Chain.compile c 1) 1 (r.outNode 1) V1 I1 V2 I2 u ↔
      Chain.HasUse M r c V1 I1 V2 I2 u :=
  ⟨fun ⟨v, is, h1, h2⟩ => hasUse_sound M P r c 1 _ _ _ _ u v is (by omega) h h1 h2,
    fun h' => hasUse_complete M P r c 1 _ _ _ _ u (by omega) h h'⟩
end

end ElectroLean

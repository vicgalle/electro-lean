import ElectroLean.Circuit
import ElectroLean.Units
/-!
# Netlists: the ground truth

A netlist is a bag of elements between numbered nodes, exactly as in SPICE. Its meaning is given
by element laws plus Kirchhoff's current law, over any commutative ring. `compile` lowers a
circuit to a netlist and `compile_correct` proves that this preserves behaviour *exactly*, so
everything proved about cascades is a statement about Kirchhoff's laws on the emitted netlist.
-/
namespace ElectroLean

inductive Elem (α : Type) where
  | res (a b : Nat) (r : α)
  | cap (a b : Nat) (c : α)
  /-- Non-inverting input, inverting input, output. -/
  | opamp (p n o : Nat)
  | ind (a b : Nat) (l : α)
  /-- Anode, cathode (for a Zener in breakdown: cathode, anode). -/
  | diode (a b : Nat) (d : Diode)
  /-- Collector, base, emitter. -/
  | npn (c b e : Nat) (q : Bjt)
  /-- Drain, gate, source. -/
  | nmos (d g s : Nat) (m : Mosfet)
  /-- Holds node `n` at the positive supply. -/
  | supply (n : Nat)
  deriving DecidableEq, Repr

abbrev Netlist (α : Type) := List (Elem α)

section Semantics
variable {K : Type} [Lean.Grind.CommRing K]

/-- Element law, given node voltages `v` and the element's branch currents `i`. Two-terminal
elements use `i.1` only; a transistor has a base current `i.1` and a collector current `i.2`. -/
def Elem.law (M : Model K) (v : Nat → K) (i : K × K) : Elem Rat → Prop
  | .res a b r => v a - v b = M.res r * i.1
  | .cap a b c => i.1 = M.adm c * (v a - v b)
  | .opamp p n o => M.amp (v p) (v n) (v o)
  | .ind a b l => v a - v b = M.imp l * i.1
  | .diode a b d => M.diode d (v a - v b) i.1
  | .npn c b e q => M.npn q (v b - v e) i.1 (v c - v e) i.2
  | .nmos d g s m => M.nmos m (v g - v s) (v d - v s) i.1
  | .supply n => v n = M.vcc

/-- Current leaving node `n` through the element. Op-amp inputs draw nothing. -/
def Elem.out (i : K × K) (n : Nat) : Elem Rat → K
  | .res a b _ | .cap a b _ | .ind a b _ | .diode a b _ =>
      (if n = a then i.1 else 0) - (if n = b then i.1 else 0)
  | .opamp _ _ o => if n = o then -i.1 else 0
  | .npn c b e _ => (if n = b then i.1 else 0) + (if n = c then i.2 else 0)
      - (if n = e then i.1 + i.2 else 0)
  | .nmos d _ s _ => (if n = d then i.1 else 0) - (if n = s then i.1 else 0)
  | .supply m => if n = m then -i.1 else 0

def Netlist.Laws (M : Model K) (v : Nat → K) : Netlist Rat → List (K × K) → Prop
  | [], [] => True
  | e :: es, i :: is => e.law M v i ∧ Netlist.Laws M v es is
  | _, _ => False

/-- Total current leaving node `n`. -/
def Netlist.leaving : Netlist Rat → List (K × K) → Nat → K
  | e :: es, i :: is, n => e.out i n + Netlist.leaving es is n
  | _, _, _ => 0

/-- The netlist admits port voltages and currents `V1 I1 V2 I2` at nodes `inp`, `out`: some
assignment of node voltages and branch currents satisfies every element law, and Kirchhoff's
current law at every node but ground (node 0). -/
def Netlist.Behaves (M : Model K) (nl : Netlist Rat) (inp out : Nat) (V1 I1 V2 I2 : K) : Prop :=
  ∃ (v : Nat → K) (is : List (K × K)), v 0 = 0 ∧ v inp = V1 ∧ v out = V2 ∧ nl.Laws M v is ∧
    ∀ n, n ≠ 0 → nl.leaving is n = (if n = inp then I1 else 0) - (if n = out then I2 else 0)
end Semantics

/-! ## Compilation -/

/-- Elements of a stage whose input is node `k`. -/
def Stage.elems (k : Nat) : Stage α → Netlist α
  | .series r => [.res k (k+1) r]
  | .shunt r => [.res k 0 r]
  | .shuntC c => [.cap k 0 c]
  | .buffer => [.opamp k (k+1) (k+1)]
  | .noninv rf rg => [.opamp k (k+1) (k+2), .res (k+2) (k+1) rf, .res (k+1) 0 rg]
  | .inv rin rf => [.res k (k+1) rin, .opamp 0 (k+1) (k+2), .res (k+1) (k+2) rf]
  | .seriesC c => [.cap k (k+1) c]
  | .seriesL l => [.ind k (k+1) l]
  | .shuntL l => [.ind k 0 l]
  | .seriesD d => [.diode k (k+1) d]
  | .shuntD d => [.diode k 0 d]
  | .follower q => [.supply (k+1), .npn (k+1) k (k+2) q]
  | .npnInv q rc => [.supply (k+1), .res (k+1) (k+2) rc, .npn (k+2) k 0 q]
  | .nmosInv m rd => [.supply (k+1), .res (k+1) (k+2) rd, .nmos (k+2) k 0 m]

/-- Output node of a stage whose input is node `k`. -/
def Stage.next (k : Nat) : Stage α → Nat
  | .series _ | .seriesC _ | .seriesL _ | .seriesD _ | .buffer => k + 1
  | .shunt _ | .shuntC _ | .shuntL _ | .shuntD _ => k
  | .noninv .. | .inv .. | .follower _ | .npnInv .. | .nmosInv .. => k + 2

def Chain.compile : Chain α → Nat → Netlist α
  | [], _ => []
  | s :: c, k => s.elems k ++ Chain.compile c (s.next k)

def Chain.outNode : Chain α → Nat → Nat
  | [], k => k
  | s :: c, k => Chain.outNode c (s.next k)

theorem Chain.le_outNode : ∀ (c : Chain α) (k : Nat), k ≤ c.outNode k
  | [], _ => Nat.le_refl _
  | s :: c, k => by
    have := le_outNode c (s.next k)
    cases s <;> simp only [Stage.next, Chain.outNode] at * <;> omega

section Correctness
variable {K : Type} [Lean.Grind.CommRing K] (M : Model K)
open Chain Netlist

/-- A compiled chain does not touch nodes below its input. -/
theorem leaving_low (v : Nat → K) : ∀ (c : Chain Rat) (k : Nat) (is : List (K × K)) (n : Nat),
    n ≠ 0 → n < k → Laws M v (c.compile k) is → leaving (c.compile k) is n = 0
  | [], _, is, _, _, _, _ => by cases is <;> rfl
  | s :: c, k, is, n, h0, hk, h => by
    have ih := leaving_low v c (s.next k)
    cases s <;> simp only [compile, Stage.elems, Stage.next, List.cons_append, List.nil_append] at *
    case series | shunt | shuntC | buffer | seriesC | seriesL | shuntL | seriesD | shuntD =>
      match is, h with
      | i :: is, ⟨_, h⟩ =>
        have := ih is n h0 (by omega) h
        simp only [leaving, Elem.out, this]; grind
    case follower =>
      match is, h with
      | i :: j :: is, ⟨_, _, h⟩ =>
        have := ih is n h0 (by omega) h
        simp only [leaving, Elem.out, this]; grind
    case noninv | inv | npnInv | nmosInv =>
      match is, h with
      | i :: j :: l :: is, ⟨_, _, _, h⟩ =>
        have := ih is n h0 (by omega) h
        simp only [leaving, Elem.out, this]; grind

/-- The laws of a compiled chain only look at ground and at nodes from its input up. -/
theorem laws_congr (v w : Nat → K) (h00 : v 0 = w 0) : ∀ (c : Chain Rat) (k : Nat) (is : List (K × K)),
    (∀ n, k ≤ n → v n = w n) → Laws M v (c.compile k) is → Laws M w (c.compile k) is
  | [], _, is, _, h => by cases is <;> exact h
  | s :: c, k, is, hv, h => by
    have ih := laws_congr v w h00 c (s.next k)
    have e0 := hv k (by omega)
    have e1 := hv (k+1) (by omega)
    have e2 := hv (k+2) (by omega)
    cases s <;> simp only [compile, Stage.elems, Stage.next, List.cons_append, List.nil_append] at *
    case series | shunt | shuntC | buffer | seriesC | seriesL | shuntL | seriesD | shuntD =>
      match is, h with
      | i :: is, ⟨h1, h⟩ =>
        exact ⟨by simpa only [Elem.law, h00, e0, e1] using h1,
          ih is (fun n hn => hv n (by omega)) h⟩
    case follower =>
      match is, h with
      | i :: j :: is, ⟨h1, h2, h⟩ =>
        exact ⟨by simpa only [Elem.law, h00, e0, e1, e2] using h1,
          by simpa only [Elem.law, h00, e0, e1, e2] using h2,
          ih is (fun n hn => hv n (by omega)) h⟩
    case noninv | inv | npnInv | nmosInv =>
      match is, h with
      | i :: j :: l :: is, ⟨h1, h2, h3, h⟩ =>
        exact ⟨by simpa only [Elem.law, h00, e0, e1, e2] using h1,
          by simpa only [Elem.law, h00, e0, e1, e2] using h2,
          by simpa only [Elem.law, h00, e0, e1, e2] using h3,
          ih is (fun n hn => hv n (by omega)) h⟩

theorem compile_sound : ∀ (c : Chain Rat) (k : Nat) (V1 I1 V2 I2 : K), 0 < k →
    Behaves M (c.compile k) k (c.outNode k) V1 I1 V2 I2 → c.den M V1 I1 V2 I2
  | [], k, V1, I1, V2, I2, hk, ⟨v, is, _, h1, h2, _, hn⟩ => by
    have := hn k (by omega)
    have e : leaving (compile ([] : Chain Rat) k) is k = 0 := by cases is <;> rfl
    simp only [outNode] at *
    refine ⟨by grind, by grind⟩
  | s :: c, k, V1, I1, V2, I2, hk, ⟨v, is, h0, h1, h2, hl, hn⟩ => by
    have ih := fun I => compile_sound c (s.next k) (v (s.next k)) I V2 I2
    have low := leaving_low M v c (s.next k)
    have ge := le_outNode c (s.next k)
    cases s <;>
      simp only [compile, outNode, Stage.elems, Stage.next, List.cons_append, List.nil_append] at *
    case series r =>
      match is, hl with
      | i :: is, ⟨l1, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        have a := low is k (by omega) (by omega) hl
        have b := hn k (by omega)
        refine ⟨v (k+1), i.1, ⟨by grind, by grind⟩, ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have := hn n hn0
        grind
    case shunt r =>
      match is, hl with
      | i :: is, ⟨l1, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        refine ⟨v k, I1 - i.1, ⟨by grind, by grind⟩, ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have := hn n hn0
        grind
    case shuntC r =>
      match is, hl with
      | i :: is, ⟨l1, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        refine ⟨v k, I1 - i.1, ⟨by grind, by grind⟩, ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have := hn n hn0
        grind
    case buffer =>
      match is, hl with
      | i :: is, ⟨l1, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        have a := low is k (by omega) (by omega) hl
        have b := hn k (by omega)
        refine ⟨v (k+1), i.1, ⟨by grind, by simpa [h1] using l1⟩,
          ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have := hn n hn0
        grind
    case noninv rf rg =>
      match is, hl with
      | i :: j :: l :: is, ⟨l1, l2, l3, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        have a := low is k (by omega) (by omega) hl
        have a' := low is (k+1) (by omega) (by omega) hl
        have b := hn k (by omega)
        have b' := hn (k+1) (by omega)
        refine ⟨v (k+2), i.1 - j.1, ⟨by grind, v (k+1), j.1, by simpa [h1] using l1, l2, by grind⟩,
          ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have := hn n hn0
        grind
    case inv rin rf =>
      match is, hl with
      | i :: j :: l :: is, ⟨l1, l2, l3, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        have a := low is k (by omega) (by omega) hl
        have a' := low is (k+1) (by omega) (by omega) hl
        have b := hn k (by omega)
        have b' := hn (k+1) (by omega)
        refine ⟨v (k+2), j.1 + l.1, ⟨v (k+1), by grind, by simpa [h0] using l2, by grind⟩,
          ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have := hn n hn0
        grind

    case seriesC c | seriesL l =>
      match is, hl with
      | i :: is, ⟨l1, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        have a := low is k (by omega) (by omega) hl
        have b := hn k (by omega)
        refine ⟨v (k+1), i.1, ⟨by grind, by grind⟩, ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have := hn n hn0
        grind
    case shuntL l =>
      match is, hl with
      | i :: is, ⟨l1, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        refine ⟨v k, I1 - i.1, ⟨by grind, by grind⟩, ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have := hn n hn0
        grind
    case seriesD d =>
      match is, hl with
      | i :: is, ⟨l1, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        have a := low is k (by omega) (by omega) hl
        have b := hn k (by omega)
        have e : I1 = i.1 := by grind
        refine ⟨v (k+1), i.1, ⟨by rw [e, ← h1]; exact l1, e.symm⟩,
          ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have := hn n hn0
        grind
    case shuntD d =>
      match is, hl with
      | i :: is, ⟨l1, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        have e : I1 - (I1 - i.1) = i.1 := by grind
        have e' : v k - v 0 = V1 := by grind
        refine ⟨v k, I1 - i.1, ⟨by grind, by rw [e, ← e']; exact l1⟩,
          ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have := hn n hn0
        grind
    case follower q =>
      match is, hl with
      | i :: j :: is, ⟨l1, l2, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        have a := low is k (by omega) (by omega) hl
        have b := hn k (by omega)
        have e : I1 = j.1 := by grind
        refine ⟨v (k+2), j.1 + j.2, ⟨j.2, by rw [e, ← h1, ← l1]; exact l2, by grind⟩,
          ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have a' := low is (k+1) (by omega) (by omega) hl
        have := hn n hn0
        grind
    case npnInv q rc =>
      match is, hl with
      | i :: j :: l :: is, ⟨l1, l2, l3, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        have a := low is k (by omega) (by omega) hl
        have b := hn k (by omega)
        have e : I1 = l.1 := by grind
        have e' : v k - v 0 = V1 := by grind
        have e'' : v (k+2) - v 0 = v (k+2) := by grind
        refine ⟨v (k+2), j.1 - l.2, ⟨l.2, by rw [e, ← e', ← e'']; exact l3, by grind⟩,
          ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have a' := low is (k+1) (by omega) (by omega) hl
        have := hn n hn0
        grind
    case nmosInv m rd =>
      match is, hl with
      | i :: j :: l :: is, ⟨l1, l2, l3, hl⟩ =>
        simp only [leaving, Elem.out, Elem.law] at *
        have a := low is k (by omega) (by omega) hl
        have b := hn k (by omega)
        have e' : v k - v 0 = V1 := by grind
        have e'' : v (k+2) - v 0 = v (k+2) := by grind
        refine ⟨v (k+2), j.1 - l.1, ⟨by grind, l.1, by rw [← e', ← e'']; exact l3, by grind⟩,
          ih _ (by omega) ⟨v, is, h0, rfl, h2, hl, ?_⟩⟩
        intro n hn0
        have a' := low is (k+1) (by omega) (by omega) hl
        have := hn n hn0
        grind

theorem compile_complete : ∀ (c : Chain Rat) (k : Nat) (V1 I1 V2 I2 : K), 0 < k →
    c.den M V1 I1 V2 I2 → Behaves M (c.compile k) k (c.outNode k) V1 I1 V2 I2
  | [], k, V1, I1, V2, I2, hk, ⟨h1, h2⟩ => by
    refine ⟨fun n => if n = 0 then 0 else V1, [], by simp, ?_, ?_, trivial, ?_⟩
    · simp; omega
    · simp only [outNode]; grind
    · intro n _; simp only [compile, leaving, outNode]; grind
  | s :: c, k, V1, I1, V2, I2, hk, ⟨Vm, Im, hs, hc⟩ => by
    obtain ⟨w, is, h0, h1, h2, hl, hn⟩ :=
      compile_complete c (s.next k) Vm Im V2 I2 (by cases s <;> simp only [Stage.next] <;> omega) hc
    have low := leaving_low M w c (s.next k) is
    have ge := le_outNode c (s.next k)
    have cong := fun u h00 => laws_congr M w u h00 c (s.next k) is
    cases s <;>
      simp only [compile, outNode, Stage.elems, Stage.next, List.cons_append, List.nil_append] at *
    case series r =>
      obtain ⟨e1, e2⟩ := hs
      refine ⟨fun n => if n = k then V1 else w n, (I1, 0) :: is, by grind, by simp, by grind,
        ⟨?_, cong _ (by grind) (by grind) hl⟩, ?_⟩
      · simp only [Elem.law]; grind
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case shunt r =>
      obtain ⟨e1, e2⟩ := hs
      refine ⟨w, (I1 - Im, 0) :: is, h0, by grind, h2, ⟨?_, hl⟩, ?_⟩
      · simp only [Elem.law]; grind
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case shuntC r =>
      obtain ⟨e1, e2⟩ := hs
      refine ⟨w, (I1 - Im, 0) :: is, h0, by grind, h2, ⟨?_, hl⟩, ?_⟩
      · simp only [Elem.law]; grind
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case buffer =>
      obtain ⟨e1, e2⟩ := hs
      refine ⟨fun n => if n = k then V1 else w n, (Im, 0) :: is, by grind, by simp, by grind,
        ⟨?_, cong _ (by grind) (by grind) hl⟩, ?_⟩
      · simpa [Elem.law, h1] using e2
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case noninv rf rg =>
      obtain ⟨e1, Vx, j, e2, e3, e4⟩ := hs
      refine ⟨fun n => if n = k then V1 else if n = k + 1 then Vx else w n,
        (Im + j, 0) :: (j, 0) :: (j, 0) :: is, by grind, by simp, by grind,
        ⟨?_, ?_, ?_, cong _ (by grind) (by grind) hl⟩, ?_⟩
      · simpa [Elem.law, h1] using e2
      · simpa [Elem.law, h1] using e3
      · simp only [Elem.law]; grind
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case inv rin rf =>
      obtain ⟨Vx, e2, e3, e4⟩ := hs
      refine ⟨fun n => if n = k then V1 else if n = k + 1 then Vx else w n,
        (I1, 0) :: (Im - I1, 0) :: (I1, 0) :: is, by grind, by simp, by grind,
        ⟨?_, ?_, ?_, cong _ (by grind) (by grind) hl⟩, ?_⟩
      · simpa [Elem.law, h1] using e2
      · have : ¬ (0 = k) := by omega
        simpa [Elem.law, h1, h0, this] using e3
      · simpa [Elem.law, h1] using e4
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind

    case seriesC c | seriesL l =>
      obtain ⟨e1, e2⟩ := hs
      refine ⟨fun n => if n = k then V1 else w n, (I1, 0) :: is, by grind, by simp, by grind,
        ⟨?_, cong _ (by grind) (by grind) hl⟩, ?_⟩
      · simp only [Elem.law]; grind
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case shuntL l =>
      obtain ⟨e1, e2⟩ := hs
      refine ⟨w, (I1 - Im, 0) :: is, h0, by grind, h2, ⟨?_, hl⟩, ?_⟩
      · simp only [Elem.law]; grind
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case seriesD d =>
      obtain ⟨e1, e2⟩ := hs
      refine ⟨fun n => if n = k then V1 else w n, (I1, 0) :: is, by grind, by simp, by grind,
        ⟨?_, cong _ (by grind) (by grind) hl⟩, ?_⟩
      · simpa [Elem.law, h1] using e1
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case shuntD d =>
      obtain ⟨e1, e2⟩ := hs
      have e : w k - w 0 = V1 := by grind
      refine ⟨w, (I1 - Im, 0) :: is, h0, by grind, h2, ⟨?_, hl⟩, ?_⟩
      · simp only [Elem.law, e]; exact e2
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case follower q =>
      obtain ⟨ic, e1, e2⟩ := hs
      refine ⟨fun n => if n = k then V1 else if n = k + 1 then M.vcc else w n,
        (ic, 0) :: (I1, ic) :: is, by grind, by simp, by grind,
        ⟨?_, ?_, cong _ (by grind) (by grind) hl⟩, ?_⟩
      · simp [Elem.law]
      · simpa [Elem.law, h1] using e1
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case npnInv q rc =>
      obtain ⟨ic, e1, e2⟩ := hs
      have e : ¬ (0 = k) := by omega
      have e3 : V1 - 0 = V1 := by grind
      have e4 : Vm - 0 = Vm := by grind
      refine ⟨fun n => if n = k then V1 else if n = k + 1 then M.vcc else w n,
        (ic + Im, 0) :: (ic + Im, 0) :: (I1, ic) :: is, by grind, by simp, by grind,
        ⟨?_, ?_, ?_, cong _ (by grind) (by grind) hl⟩, ?_⟩
      · simp [Elem.law]
      · simpa [Elem.law, h1] using e2
      · simpa [Elem.law, h1, h0, e, e3, e4] using e1
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind
    case nmosInv m rd =>
      obtain ⟨e0, id, e1, e2⟩ := hs
      have e : ¬ (0 = k) := by omega
      have e3 : V1 - 0 = V1 := by grind
      have e4 : Vm - 0 = Vm := by grind
      refine ⟨fun n => if n = k then V1 else if n = k + 1 then M.vcc else w n,
        (id + Im, 0) :: (id + Im, 0) :: (id, 0) :: is, by grind, by simp, by grind,
        ⟨?_, ?_, ?_, cong _ (by grind) (by grind) hl⟩, ?_⟩
      · simp [Elem.law]
      · simpa [Elem.law, h1] using e2
      · simpa [Elem.law, h1, h0, e, e3, e4] using e1
      · intro n hn0
        have := hn n hn0
        simp only [leaving, Elem.out]; grind

/-- **Compiler correctness.** The netlist and the cascade have the same port behaviour, in every
analysis (`M`) and over every commutative ring. -/
theorem compile_correct (c : Chain Rat) (V1 I1 V2 I2 : K) :
    Behaves M (c.compile 1) 1 (c.outNode 1) V1 I1 V2 I2 ↔ c.den M V1 I1 V2 I2 :=
  ⟨compile_sound M c 1 V1 I1 V2 I2 (by omega), compile_complete M c 1 V1 I1 V2 I2 (by omega)⟩
end Correctness

end ElectroLean

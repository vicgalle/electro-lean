import ElectroLean.Spec
/-!
# Type-directed synthesis

The search is generic in the type system (`Goal`): anything that can accept circuits and soundly
reject sketches will do. `synthesize` is the instance for linear specifications.

Search over *sketches*: circuits whose components are holes ranging over a kit of real parts.
Running type inference on a sketch gives the type of **everything** it could become; if that is
incompatible with the goal, the whole subtree is discarded. Otherwise a hole is split in two.

Both outcomes of `search` are certified: `found c` gives `Meets c S`, and `empty` means that no way
of filling the sketch has the goal type. `refuteAll` lifts the latter to all circuits up to a size.
`synthesize` additionally skips sketches it considers redundant (`Sketch.normal`); that filter is
not proved complete, so its `empty` answer is a diagnosis and `refuteAll` is the theorem.
-/
namespace ElectroLean

/-! ## Holes -/

/-- A set of parts as a binary tree. Nodes cache enclosures of the values at the top and at the
bottom of the tolerance range. The left subtree is explored first. -/
inductive Dom where
  | leaf (p : Part)
  | node (top bot : Itv) (l r : Dom)
  deriving Repr

namespace Dom
def parts : Dom → List Part
  | leaf p => [p]
  | node _ _ l r => l.parts ++ r.parts

def atEnd (hi : Bool) : Dom → Itv
  | leaf p => .pt (p.atEnd hi)
  | node top bot _ _ => if hi then top else bot

def join (l r : Dom) : Dom :=
  node ((l.atEnd true).hull (r.atEnd true)) ((l.atEnd false).hull (r.atEnd false)) l r

/-- Some member. -/
def pick : Dom → Part
  | leaf p => p
  | node _ _ l _ => l.pick

def WF : Dom → Prop
  | leaf _ => True
  | node top bot l r => l.WF ∧ r.WF ∧
      top = (l.atEnd true).hull (r.atEnd true) ∧ bot = (l.atEnd false).hull (r.atEnd false)

theorem atEnd_sound : ∀ {D : Dom}, D.WF → ∀ {p}, p ∈ D.parts → ∀ b, p.atEnd b ∈ D.atEnd b
  | leaf q, _, p, hp, b => by
    simp only [parts, List.mem_singleton] at hp; subst hp; exact Itv.mem_pt _
  | node _ _ l r, ⟨hl, hr, h1, h2⟩, p, hp, b => by
    subst h1 h2
    simp only [parts, List.mem_append] at hp
    rcases hp with hp | hp
    · have := atEnd_sound hl hp b
      cases b <;> exact Itv.mem_hull_left this
    · have := atEnd_sound hr hp b
      cases b <;> exact Itv.mem_hull_right this

def linear : Part → List Part → Dom
  | p, [] => leaf p
  | p, q :: ps => join (leaf p) (linear q ps)

theorem linear_wf : ∀ p ps, (linear p ps).WF
  | _, [] => trivial
  | _, q :: ps => ⟨trivial, linear_wf q ps, rfl, rfl⟩

theorem mem_linear (x : Part) : ∀ p ps, x ∈ (linear p ps).parts ↔ x ∈ p :: ps
  | _, [] => Iff.rfl
  | p, q :: ps => by
    simp only [linear, join, parts, List.mem_append, mem_linear x q ps]
    simp

/-- Balanced tree over `p :: ps` (sorted), exploring first the half closest to `target`. -/
def build (target : Rat) : Nat → Part → List Part → Dom
  | 0, p, ps => linear p ps
  | _ + 1, p, [] => leaf p
  | n + 1, p, q :: ps =>
    let k := (ps.length + 1) / 2
    let l := build target n p ((q :: ps).take k)
    match (q :: ps).drop k with
    | [] => l
    | m :: rs =>
      let r := build target n m rs
      if m.nominal ≤ target then join r l else join l r

theorem build_wf (t : Rat) : ∀ n p ps, (build t n p ps).WF
  | 0, p, ps => linear_wf p ps
  | _ + 1, _, [] => trivial
  | n + 1, p, q :: ps => by
    simp only [build]
    split
    · exact build_wf t n _ _
    · split
      · exact ⟨build_wf t n _ _, build_wf t n _ _, rfl, rfl⟩
      · exact ⟨build_wf t n _ _, build_wf t n _ _, rfl, rfl⟩

theorem mem_build (t : Rat) (x : Part) : ∀ n p ps, x ∈ (build t n p ps).parts ↔ x ∈ p :: ps
  | 0, p, ps => mem_linear x p ps
  | _ + 1, _, [] => Iff.rfl
  | n + 1, p, q :: ps => by
    simp only [build]
    have e := List.take_append_drop ((ps.length + 1) / 2) (q :: ps)
    have hx : x ∈ q :: ps ↔ x ∈ (q :: ps).take ((ps.length + 1) / 2) ∨
        x ∈ (q :: ps).drop ((ps.length + 1) / 2) := by
      rw [← List.mem_append, e]
    rw [List.mem_cons, hx]
    split
    · rename_i h; simp only [mem_build t x n, h]; simp
    · rename_i m rs h
      rw [h]
      split <;> simp only [join, parts, List.mem_append, mem_build t x n, List.mem_cons] <;> grind
end Dom

/-! ## Kits -/

/-- Parts on the shelf; non-empty lists. Search prefers values near the targets. -/
structure Kit where
  r0 : Part
  rs : List Part
  c0 : Part
  cs : List Part
  l0 : Part := ⟨1/10000, 5/100, none⟩
  ls : List Part := []
  /-- Inductors are bulky and expensive: the synthesizer only uses them when asked. -/
  useL : Bool := false
  /-- Winding resistance to put in series with every series inductor. Only ladder synthesis does. -/
  winding : Option Part := none

namespace Kit
def rDom (k : Kit) : Dom := .build 10000 16 k.r0 k.rs
def cDom (k : Kit) : Dom := .build (1/100000000) 16 k.c0 k.cs
def lDom (k : Kit) : Dom := .build (1/10000) 16 k.l0 k.ls
def withInductors (k : Kit) : Kit := { k with useL := true }

/-- `mantissas × 10^e` for `e` in `[emin, emax]`, plus the top decade point. -/
def series (mantissas : List Rat) (emin : Int) (decades : Nat) (tol : Rat) : List Part :=
  (List.range decades).flatMap fun (d : Nat) =>
    mantissas.map fun m => ⟨m * (10 : Rat) ^ (emin + (d : Int)), tol, none⟩

def e6 : List Rat := [1, 1.5, 2.2, 3.3, 4.7, 6.8]
def e12 : List Rat := [1, 1.2, 1.5, 1.8, 2.2, 2.7, 3.3, 3.9, 4.7, 5.6, 6.8, 8.2]
def e24 : List Rat := [1, 1.1, 1.2, 1.3, 1.5, 1.6, 1.8, 2, 2.2, 2.4, 2.7, 3, 3.3, 3.6, 3.9, 4.3,
  4.7, 5.1, 5.6, 6.2, 6.8, 7.5, 8.2, 9.1]
def e96 : List Rat := [1, 1.02, 1.05, 1.07, 1.1, 1.13, 1.15, 1.18, 1.21, 1.24, 1.27, 1.3, 1.33, 1.37,
  1.4, 1.43, 1.47, 1.5, 1.54, 1.58, 1.62, 1.65, 1.69, 1.74, 1.78, 1.82, 1.87, 1.91, 1.96, 2, 2.05,
  2.1, 2.15, 2.21, 2.26, 2.32, 2.37, 2.43, 2.49, 2.55, 2.61, 2.67, 2.74, 2.8, 2.87, 2.94, 3.01, 3.09,
  3.16, 3.24, 3.32, 3.4, 3.48, 3.57, 3.65, 3.74, 3.83, 3.92, 4.02, 4.12, 4.22, 4.32, 4.42, 4.53,
  4.64, 4.75, 4.87, 4.99, 5.11, 5.23, 5.36, 5.49, 5.62, 5.76, 5.9, 6.04, 6.19, 6.34, 6.49, 6.65,
  6.81, 6.98, 7.15, 7.32, 7.5, 7.68, 7.87, 8.06, 8.25, 8.45, 8.66, 8.87, 9.09, 9.31, 9.53, 9.76]

/-- Resistors from `10^rmin` over `rdec` decades; E6 capacitors from 100 pF to 6.8 µF (`cdec`
decades); E6 inductors from 1 µH to 6.8 mH. -/
def ofSeries (rm : List Rat) (rtol ctol : Rat) (rmin : Int := 2) (rdec : Nat := 4)
    (ltol : Rat := 5/100) (cdec : Nat := 5) : Kit :=
  let rs := series rm rmin rdec rtol
  let cs := series e6 (-10) cdec ctol
  let ls := series e6 (-6) 4 ltol
  ⟨rs.headD ⟨10000, rtol, none⟩, rs.tail, cs.headD ⟨1/10000000, ctol, none⟩, cs.tail,
    ls.headD ⟨1/10000, ltol, none⟩, ls.tail, false, none⟩

/-- E12 resistors 100 Ω – 820 kΩ at 5 %, E6 capacitors and inductors at 10 %. -/
def hobby : Kit := ofSeries e12 (5/100) (10/100) (ltol := 10/100)
/-- E24 resistors 100 Ω – 910 kΩ at 1 %, E6 capacitors at 5 %. -/
def standard : Kit := ofSeries e24 (1/100) (5/100)
/-- E96 resistors 100 Ω – 976 kΩ at 0.1 %, E6 capacitors at 1 %. -/
def precision : Kit := ofSeries e96 (1/1000) (1/100)
end Kit

/-- Every component of `c` is on the shelf. -/
def Stage.Uses (k : Kit) : Stage Part → Prop
  | .series r | .shunt r => r ∈ k.r0 :: k.rs
  | .shuntC c | .seriesC c => c ∈ k.c0 :: k.cs
  | .seriesL l | .shuntL l => k.useL = true ∧ l ∈ k.l0 :: k.ls
  | .buffer => True
  | .noninv a b | .inv a b => a ∈ k.r0 :: k.rs ∧ b ∈ k.r0 :: k.rs
  | .seriesD _ | .shuntD _ | .follower _ | .npnInv .. | .nmosInv .. => False
def Circuit.Uses (k : Kit) (c : Circuit) : Prop := ∀ s ∈ c, Stage.Uses k s

/-! ## Sketches -/

abbrev Sketch := Chain Dom
/-- `c` is obtained from the sketch by filling its holes. -/
abbrev Sketch.Fills (c : Circuit) (k : Sketch) : Prop :=
  Chain.Rel (fun (p : Part) (D : Dom) => p ∈ D.parts ∧ D.WF) c k

def Sketch.boxes (k : Sketch) (b : Bool) : Chain Itv := Chain.corner Dom.atEnd b k

theorem Sketch.boxes_sound : ∀ {c : Circuit} {k : Sketch}, Sketch.Fills c k → ∀ b,
    (Chain.corner Part.atEnd b c).In (Sketch.boxes k b)
  | [], [], _, _ => trivial
  | s :: c, S :: k, ⟨h1, h2⟩, b => by
    refine ⟨?_, boxes_sound h2 b⟩
    cases s <;> cases S <;> simp only [Stage.Rel, Stage.corner] at *
    all_goals first
      | exact h1
      | exact Dom.atEnd_sound h1.2 h1.1 _
      | exact ⟨h1.1, Dom.atEnd_sound h1.2.2 h1.2.1 _⟩
      | exact ⟨Dom.atEnd_sound h1.1.2 h1.1.1 _, Dom.atEnd_sound h1.2.2 h1.2.1 _⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- Ways to split one hole, each with a priority (the ratio between its extreme values). -/
def Dom.splits (D : Dom) (f : Dom → γ) : List (Rat × γ × γ) :=
  match D with
  | .leaf _ => []
  | .node top _ l r => [(top.hi / top.lo, f l, f r)]

def Stage.splits (ac : Bool) : Stage Dom → List (Rat × Stage Dom × Stage Dom)
  | .series r => r.splits .series
  | .shunt r => r.splits .shunt
  -- capacitors and inductors are invisible at DC: split them last if there is no AC goal
  | .shuntC c => (c.splits .shuntC).map fun x => (if ac then x.1 else 0, x.2)
  | .seriesC c => (c.splits .seriesC).map fun x => (if ac then x.1 else 0, x.2)
  | .seriesL l => (l.splits .seriesL).map fun x => (if ac then x.1 else 0, x.2)
  | .shuntL l => (l.splits .shuntL).map fun x => (if ac then x.1 else 0, x.2)
  | .buffer => []
  | .noninv a b => a.splits (.noninv · b) ++ b.splits (.noninv a ·)
  | .inv a b => a.splits (.inv · b) ++ b.splits (.inv a ·)
  | .seriesD _ | .shuntD _ | .follower _ => []
  | .npnInv q r => r.splits (.npnInv q)
  | .nmosInv m r => r.splits (.nmosInv m)

def Sketch.splits (ac : Bool) : Sketch → List (Rat × Sketch × Sketch)
  | [] => []
  | s :: k => ((s.splits ac).map fun x => (x.1, x.2.1 :: k, x.2.2 :: k)) ++
      ((Sketch.splits ac k).map fun x => (x.1, s :: x.2.1, s :: x.2.2))

theorem Dom.splits_sound {p : Part} {D : Dom} (h : p ∈ D.parts ∧ D.WF) {γ} (f : Dom → γ) :
    ∀ x ∈ D.splits f, ∃ l r : Dom, x.2 = (f l, f r) ∧
      ((p ∈ l.parts ∧ l.WF) ∨ (p ∈ r.parts ∧ r.WF)) := by
  cases D with
  | leaf => intro x hx; simp [Dom.splits] at hx
  | node t b l r =>
    intro x hx
    simp only [Dom.splits, List.mem_singleton] at hx
    subst hx
    refine ⟨l, r, rfl, ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := h
    simp only [Dom.parts, List.mem_append] at h1
    exact h1.imp (⟨·, h2⟩) (⟨·, h3⟩)

theorem Stage.splits_sound {ac : Bool} {s : Stage Part} {S : Stage Dom}
    (h : s.Rel (fun (p : Part) (D : Dom) => p ∈ D.parts ∧ D.WF) S) : ∀ x ∈ S.splits ac,
    s.Rel (fun (p : Part) (D : Dom) => p ∈ D.parts ∧ D.WF) x.2.1 ∨
    s.Rel (fun (p : Part) (D : Dom) => p ∈ D.parts ∧ D.WF) x.2.2 := by
  intro x hx
  cases s <;> cases S <;> simp only [Stage.Rel, Stage.splits] at h hx
  case series.series | shunt.shunt =>
    obtain ⟨l, r, e, h⟩ := Dom.splits_sound h _ x hx
    rw [e]; exact h
  case shuntC.shuntC | seriesC.seriesC | seriesL.seriesL | shuntL.shuntL =>
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨l, r, e, h⟩ := Dom.splits_sound h _ y hy
    rw [e]; exact h
  case buffer.buffer | seriesD.seriesD | shuntD.shuntD | follower.follower => simp at hx
  case npnInv.npnInv | nmosInv.nmosInv =>
    obtain ⟨l, r, e, h'⟩ := Dom.splits_sound h.2 _ x hx
    rw [e]; exact h'.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)
  case noninv.noninv | inv.inv =>
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨l, r, e, h'⟩ := Dom.splits_sound h.1 _ x hx
      rw [e]; exact h'.imp (⟨·, h.2⟩) (⟨·, h.2⟩)
    · obtain ⟨l, r, e, h'⟩ := Dom.splits_sound h.2 _ x hx
      rw [e]; exact h'.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)

theorem Sketch.splits_sound {ac : Bool} : ∀ {c : Circuit} {k : Sketch}, Sketch.Fills c k →
    ∀ x ∈ Sketch.splits ac k, Sketch.Fills c x.2.1 ∨ Sketch.Fills c x.2.2
  | [], [], _, x, hx => by simp [Sketch.splits] at hx
  | s :: c, S :: k, ⟨h1, h2⟩, x, hx => by
    simp only [Sketch.splits, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (Stage.splits_sound h1 y hy).imp (⟨·, h2⟩) (⟨·, h2⟩)
    · exact (splits_sound h2 y hy).imp (⟨h1, ·⟩) (⟨h1, ·⟩)
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

def best : List (Rat × γ) → Option (Rat × γ)
  | [] => none
  | x :: xs => match best xs with
    | none => some x
    | some y => if y.1 ≤ x.1 then some x else some y

theorem best_mem : ∀ {l : List (Rat × γ)} {x}, best l = some x → x ∈ l
  | [], _, h => by simp [best] at h
  | y :: ys, x, h => by
    simp only [best] at h
    split at h
    · simp at h; simp [h]
    · rename_i z hz
      split at h <;> simp at h
      · simp [h]
      · subst h; exact List.mem_cons_of_mem _ (best_mem hz)

/-! ## Search -/

inductive Outcome where
  /-- A circuit that passed the type checker. -/
  | found (c : Circuit)
  /-- Everything was refuted. -/
  | empty
  /-- Neither: out of budget, or some candidate was neither accepted nor refuted. -/
  | unknown
  deriving Repr

/-- What a type system must offer to drive the search. -/
structure Goal where
  /-- No way of filling the sketch has the goal type. -/
  reject : Sketch → Bool
  /-- The circuit has the goal type. -/
  accept : Circuit → Bool
  /-- Do capacitor and inductor values matter? -/
  ac : Bool

/-- `reject` is sound with respect to a predicate on circuits. -/
def Goal.RejectSound (G : Goal) (P : Circuit → Prop) : Prop :=
  ∀ k c, Sketch.Fills c k → G.reject k = true → ¬ P c

/-- Branch and prune over one sketch. `fuel` bounds the depth, `budget` the number of nodes. -/
def search (G : Goal) : Nat → Sketch → Nat → Outcome × Nat
  | 0, _, b => (.unknown, b)
  | _, _, 0 => (.unknown, 0)
  | fuel + 1, k, b + 1 =>
    if G.reject k then (.empty, b) else
    let c : Circuit := List.map (Stage.map Dom.pick) k
    if G.accept c then (.found c, b) else
    match best (Sketch.splits G.ac k) with
    | none => (.unknown, b)
    | some (_, l, r) =>
      match search G fuel l b with
      | (.found c, b) => (.found c, b)
      | (.empty, b) => search G fuel r b
      | (.unknown, b) =>
        match search G fuel r b with
        | (.found c, b) => (.found c, b)
        | (_, b) => (.unknown, b)

theorem search_found {G : Goal} : ∀ {fuel : Nat} {k : Sketch} {b b' : Nat} {c : Circuit},
    search G fuel k b = (.found c, b') → G.accept c = true
  | 0, _, _, _, _, h => by simp [search] at h
  | _ + 1, _, 0, _, _, h => by simp [search] at h
  | fuel + 1, k, b + 1, b', c, h => by
    simp only [search] at h
    split at h
    · simp at h
    · split at h
      · rename_i hc; simp at h; rw [← h.1]; exact hc
      · split at h
        · simp at h
        · split at h
          · rename_i hl; simp at h; rw [← h.1]; exact search_found hl
          · exact search_found h
          · split at h
            · rename_i hr; simp at h; rw [← h.1]; exact search_found hr
            · simp at h

theorem search_empty {G : Goal} {P : Circuit → Prop} (hG : G.RejectSound P) : ∀ {fuel : Nat} {k : Sketch} {b b' : Nat},
    search G fuel k b = (.empty, b') → ∀ c, Sketch.Fills c k → ¬ P c
  | 0, _, _, _, h => by simp [search] at h
  | _ + 1, _, 0, _, h => by simp [search] at h
  | fuel + 1, k, b + 1, b', h => by
    intro c hc
    simp only [search] at h
    split at h
    · rename_i hr; exact hG k c hc hr
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i hb
          split at h
          · simp at h
          · rename_i hl
            rcases Sketch.splits_sound hc _ (best_mem hb) with hc | hc
            · exact search_empty hG hl c hc
            · exact search_empty hG h c hc
          · split at h <;> simp at h

/-- Statistics for the curious. -/
structure Report where
  outcome : Outcome
  sketches : Nat
  nodes : Nat
  deriving Repr

/-- Try sketches in order. `budget` bounds the nodes spent on each. -/
def runSketches (G : Goal) (ks : List Sketch) (budget : Nat) : Report :=
  go ks .empty 0 0
where
  go : List Sketch → Outcome → Nat → Nat → Report
    | [], o, i, n => ⟨o, i, n⟩
    | k :: ks, o, i, n => match search G 64 k budget with
      | (.found c, b) => ⟨.found c, i + 1, n + (budget - b)⟩
      | (.empty, b) => go ks o (i + 1) (n + (budget - b))
      | (.unknown, b) => go ks .unknown (i + 1) (n + (budget - b))

theorem runSketches_found {G : Goal} {ks : List Sketch} {budget : Nat} {c : Circuit}
    (h : (runSketches G ks budget).outcome = .found c) : G.accept c = true := by
  suffices ∀ ks o i n, (runSketches.go G budget ks o i n).outcome = .found c →
      o = .found c ∨ G.accept c = true by
    rcases this _ _ _ _ h with h | h
    · simp at h
    · exact h
  intro ks
  induction ks with
  | nil => intro o i n h; exact .inl h
  | cons k ks ih =>
    intro o i n h
    simp only [runSketches.go] at h
    split at h
    · rename_i hs; simp at h; subst h; exact .inr (search_found hs)
    · exact ih _ _ _ h
    · rcases ih _ _ _ h with h | h
      · simp at h
      · exact .inr h

/-- A quick pass over all sketches with a tenth of the budget, then a thorough one if that was
inconclusive: one stubborn topology does not hold up the others. -/
def runSketchesTwice (G : Goal) (ks : List Sketch) (budget : Nat) : Report :=
  let r := runSketches G ks (budget / 10)
  match r.outcome with
  | .unknown =>
    let r' := runSketches G ks budget
    ⟨r'.outcome, r'.sketches, r.nodes + r'.nodes⟩
  | _ => r

theorem runSketchesTwice_found {G : Goal} {ks : List Sketch} {budget : Nat} {c : Circuit}
    (h : (runSketchesTwice G ks budget).outcome = .found c) : G.accept c = true := by
  simp only [runSketchesTwice] at h
  split at h
  · exact runSketches_found h
  · exact runSketches_found h

theorem runSketches_empty {G : Goal} {P : Circuit → Prop} (hG : G.RejectSound P)
    {ks : List Sketch} {budget : Nat} (h : (runSketches G ks budget).outcome = .empty) :
    ∀ k ∈ ks, ∀ c, Sketch.Fills c k → ¬ P c := by
  suffices ∀ ks o i n, (runSketches.go G budget ks o i n).outcome = .empty →
      o = .empty ∧ ∀ k ∈ ks, ∀ c, Sketch.Fills c k → ¬ P c from (this _ _ _ _ h).2
  intro ks
  induction ks with
  | nil => intro o i n h; exact ⟨h, by simp⟩
  | cons k ks ih =>
    intro o i n h
    simp only [runSketches.go] at h
    split at h
    · simp at h
    · rename_i hs
      obtain ⟨h1, h2⟩ := ih _ _ _ h
      refine ⟨h1, fun k' hk c hc => ?_⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · exact search_empty hG hs c hc
      · exact h2 k' hk c hc
    · have := (ih _ _ _ h).1; simp at this

/-! ## Topologies -/

/-- The stages available, with every component a hole. -/
def Kit.holes (k : Kit) : List (Stage Dom) :=
  [.series k.rDom, .shunt k.rDom, .shuntC k.cDom, .seriesC k.cDom, .buffer,
    .noninv k.rDom k.rDom, .inv k.rDom k.rDom] ++
  (if k.useL then [.seriesL k.lDom, .shuntL k.lDom] else [])

/-- All sketches with at most `n` stages. -/
def sketchesFrom (hs : List (Stage Dom)) : Nat → List Sketch
  | 0 => [[]]
  | n + 1 => [] :: (sketchesFrom hs n).flatMap fun k => hs.map (· :: k)

theorem mem_sketchesFrom {hs : List (Stage Dom)}
    (P : Stage Part → Prop) (hP : ∀ s, P s → ∃ S ∈ hs,
      s.Rel (fun (p : Part) (D : Dom) => p ∈ D.parts ∧ D.WF) S) :
    ∀ (n : Nat) (c : Circuit), c.length ≤ n → (∀ s ∈ c, P s) →
      ∃ k ∈ sketchesFrom hs n, Sketch.Fills c k := by
  intro n
  induction n with
  | zero =>
    intro c hn _
    cases c with
    | nil => exact ⟨[], by simp [sketchesFrom], trivial⟩
    | cons s c => simp at hn
  | succ n ih =>
    intro c hn hc
    cases c with
    | nil => exact ⟨[], by simp [sketchesFrom], trivial⟩
    | cons s c =>
      obtain ⟨k, hk, h1⟩ := ih c (by simpa using hn) (fun x hx => hc x (by simp [hx]))
      obtain ⟨S, hS, h2⟩ := hP s (hc s (by simp))
      refine ⟨S :: k, ?_, h2, h1⟩
      simp only [sketchesFrom, List.mem_cons, List.mem_flatMap, List.mem_map]
      exact .inr ⟨k, hk, S, hS, rfl⟩

theorem Kit.holes_complete (k : Kit) (s : Stage Part) (h : s.Uses k) :
    ∃ S ∈ k.holes, s.Rel (fun (p : Part) (D : Dom) => p ∈ D.parts ∧ D.WF) S := by
  have hr : ∀ p, p ∈ k.r0 :: k.rs → p ∈ k.rDom.parts ∧ k.rDom.WF := fun p hp =>
    ⟨(Dom.mem_build _ p _ _ _).2 hp, Dom.build_wf _ _ _ _⟩
  have hc : ∀ p, p ∈ k.c0 :: k.cs → p ∈ k.cDom.parts ∧ k.cDom.WF := fun p hp =>
    ⟨(Dom.mem_build _ p _ _ _).2 hp, Dom.build_wf _ _ _ _⟩
  have hl : ∀ p, p ∈ k.l0 :: k.ls → p ∈ k.lDom.parts ∧ k.lDom.WF := fun p hp =>
    ⟨(Dom.mem_build _ p _ _ _).2 hp, Dom.build_wf _ _ _ _⟩
  cases s <;> simp only [Stage.Uses] at h
  case seriesC r => exact ⟨.seriesC k.cDom, by simp [Kit.holes], hc _ h⟩
  case seriesL r => exact ⟨.seriesL k.lDom, by simp [Kit.holes, h.1], hl _ h.2⟩
  case shuntL r => exact ⟨.shuntL k.lDom, by simp [Kit.holes, h.1], hl _ h.2⟩
  case series r => exact ⟨.series k.rDom, by simp [Kit.holes], hr _ h⟩
  case shunt r => exact ⟨.shunt k.rDom, by simp [Kit.holes], hr _ h⟩
  case shuntC r => exact ⟨.shuntC k.cDom, by simp [Kit.holes], hc _ h⟩
  case buffer => exact ⟨.buffer, by simp [Kit.holes], trivial⟩
  case noninv a b => exact ⟨.noninv k.rDom k.rDom, by simp [Kit.holes], hr _ h.1, hr _ h.2⟩
  case inv a b => exact ⟨.inv k.rDom k.rDom, by simp [Kit.holes], hr _ h.1, hr _ h.2⟩

/-! ### Impossibility -/

/-- Reject every circuit with at most `n` stages taken from `hs`. -/
def Goal.refuteAll (G : Goal) (hs : List (Stage Dom)) (n budget : Nat) : Bool :=
  (sketchesFrom hs n).all fun k => match (search G 64 k budget).1 with
    | .empty => true
    | _ => false

theorem Goal.refuteAll_sound {G : Goal} {P : Circuit → Prop} (hG : G.RejectSound P)
    {hs : List (Stage Dom)} (U : Stage Part → Prop) (hU : ∀ s, U s → ∃ S ∈ hs,
      s.Rel (fun (p : Part) (D : Dom) => p ∈ D.parts ∧ D.WF) S)
    {n budget : Nat} (h : G.refuteAll hs n budget = true) :
    ∀ c : Circuit, c.length ≤ n → (∀ s ∈ c, U s) → ¬ P c := by
  intro c hn hc
  obtain ⟨k, hk, hf⟩ := mem_sketchesFrom U hU n c hn hc
  have := List.all_eq_true.1 h k hk
  match hs : search G 64 k budget with
  | (.empty, _) => exact search_empty hG hs c hf
  | (.found _, _) | (.unknown, _) => simp [hs] at this

/-- The goal of having a linear specification. -/
def Spec.goal (S : Spec) : Goal where
  reject k := refute (Sketch.boxes k) S
  accept c := check c S
  ac := !S.bands.isEmpty

theorem Spec.goal_sound (S : Spec) : S.goal.RejectSound (Meets · S) :=
  fun _ _ hf h => refute_sound (Sketch.boxes_sound hf) h

/-- Refute every circuit with at most `n` stages from the kit. -/
def refuteAll (kit : Kit) (S : Spec) (n : Nat) (budget : Nat := 100000) : Bool :=
  S.goal.refuteAll kit.holes n budget

/-- **Bounded completeness**: a certificate that a type has no small inhabitants. -/
theorem refuteAll_sound {kit : Kit} {S : Spec} {n budget : Nat}
    (h : refuteAll kit S n budget = true) :
    ∀ c : Circuit, c.length ≤ n → c.Uses kit → ¬ Meets c S :=
  Goal.refuteAll_sound S.goal_sound (Stage.Uses kit) (Kit.holes_complete kit) h

/-! ### The synthesizer -/

/-- Rough bill-of-materials cost, used to try simple circuits first. -/
def Stage.cost : Stage α → Nat
  | .series _ | .shunt _ | .shuntC _ | .seriesC _ | .seriesD _ | .shuntD _ => 2
  | .seriesL _ | .shuntL _ | .buffer | .follower _ => 3
  | .npnInv .. | .nmosInv .. => 4
  | .noninv .. | .inv .. => 7

def Sketch.cost (k : Sketch) : Nat := (k.map Stage.cost).sum

/-- Skip sketches equivalent to a smaller or reordered one: nothing useful can be done to an ideal
op-amp output by a follower or by a load to ground, adjacent shunts commute, and so do adjacent
reactances in series. -/
def Sketch.normal : Sketch → Bool
  | a :: b :: k =>
    (match a, b with
      | .shuntC _, .shunt _ | .shuntL _, .shunt _ | .shuntL _, .shuntC _ => false
      | .seriesC _, .series _ | .seriesL _, .series _ | .seriesL _, .seriesC _ => false
      | a, .buffer | a, .shunt _ | a, .shuntC _ | a, .shuntL _ => !a.active
      | _, _ => true) && Sketch.normal (b :: k)
  | _ => true

/-- Topological version of DC well-posedness: is there a voltage (`a`) and a resistance (`z`) at
each point where one is needed, and a DC path at the output? -/
def Sketch.wellPosed (loaded : Bool) : Sketch → (a z : Bool) → Bool
  | [], a, z => a || (loaded && z)
  | s :: k, a, z => match s with
    | .series _ => wellPosed loaded k a (a || z)
    | .shunt _ => wellPosed loaded k (a || z) z
    | .seriesC _ => a && wellPosed loaded k false true
    | .shuntL _ => z && wellPosed loaded k true false
    | .buffer | .noninv .. => a && wellPosed loaded k a false
    | .inv .. => wellPosed loaded k true false
    | _ => wellPosed loaded k a z

def sketches (kit : Kit) (S : Spec) (n : Nat) : List Sketch :=
  let hs := kit.holes.filter fun s => (S.supply.isSome || !s.active) &&
    (!S.bands.isEmpty || match s with
      | .shuntC _ | .seriesC _ | .seriesL _ | .shuntL _ => false
      | _ => true)
  ((sketchesFrom hs n).filter fun k => Sketch.normal k &&
    Sketch.wellPosed S.load.isSome k true (0 < S.srcZ.lo)).mergeSort fun a b =>
      Sketch.cost a ≤ Sketch.cost b

/-- Find a circuit of type `S` with at most `size` stages. `budget` bounds nodes per sketch. -/
def synthesize (kit : Kit) (S : Spec) (size : Nat := 4) (budget : Nat := 4000) : Report :=
  runSketchesTwice S.goal (sketches kit S size) budget

/-- **Synthesis is correct by construction.** -/
theorem synthesize_sound {kit : Kit} {S : Spec} {size budget : Nat} {c : Circuit}
    (h : (synthesize kit S size budget).outcome = .found c) : Meets c S :=
  check_sound (runSketchesTwice_found h)

end ElectroLean

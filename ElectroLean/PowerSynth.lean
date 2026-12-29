import ElectroLean.Power
import ElectroLean.Synth
/-!
# Synthesis with diodes and transistors

The search of `Synth.lean`, driven by region types: `powerGoal S` rejects a sketch when some mode has
an operating point and every region it could lie in is unacceptable.
-/
namespace ElectroLean

def Stage.powerOk : Stage α → Bool
  | .seriesC _ | .shuntL _ | .buffer | .noninv .. | .inv .. => false
  | _ => true

/-- The greatest rating among the parts, `none` if they have none. -/
def Dom.rating : Dom → Option Rat
  | .leaf p => p.max
  | .node _ _ l r => match l.rating, r.rating with
    | some a, some b => some (Itv.rmax a b)
    | some a, none => some a
    | none, b => b

theorem Dom.rating_under : ∀ {D : Dom} {p : Part}, p ∈ D.parts → p.Under D.rating
  | .leaf q, p, h => by
    simp only [Dom.parts, List.mem_singleton] at h
    subst h
    exact fun w hw => ⟨w, hw, Rat.le_refl⟩
  | .node _ _ l r, p, h => by
    intro w hw
    simp only [Dom.parts, List.mem_append] at h
    simp only [Dom.rating]
    rcases h with h | h
    · obtain ⟨n, hn, hle⟩ := rating_under h w hw
      rw [hn]
      cases r.rating with
      | none => exact ⟨n, rfl, hle⟩
      | some b => exact ⟨_, rfl, by simp only [Itv.rmax]; grind⟩
    · obtain ⟨n, hn, hle⟩ := rating_under h w hw
      rw [hn]
      cases l.rating with
      | none => exact ⟨n, rfl, hle⟩
      | some b => exact ⟨_, rfl, by simp only [Itv.rmax]; grind⟩

def Sketch.ratings (k : Sketch) : Ratings := List.map (Stage.map Dom.rating) k

theorem Sketch.ratings_sound : ∀ {c : Circuit} {k : Sketch}, Sketch.Fills c k →
    c.Rel Part.Under k.ratings
  | [], [], _ => trivial
  | s :: c, S :: k, ⟨h1, h2⟩ => by
    refine ⟨?_, ratings_sound h2⟩
    cases s <;> cases S <;> simp only [Stage.Rel, Stage.map] at *
    all_goals first
      | exact h1
      | exact Dom.rating_under h1.1
      | exact ⟨h1.1, Dom.rating_under h1.2.1⟩
      | exact ⟨Dom.rating_under h1.1.1, Dom.rating_under h1.2.1⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

def powerGoal (S : PowerSpec) : Goal where
  reject k := !(k.all Stage.powerOk) || refutePower (Sketch.boxes k) (Sketch.ratings k) S
  accept c := checkPower c S
  ac := false

theorem Stage.powerValid.ok {s : Stage Part} (h : s.powerValid) : s.powerOk = true := by
  cases s <;> simp_all [Stage.powerValid, Stage.powerOk]

theorem Stage.powerValid.all {s : Stage Part} (h : s.powerValid) : Stage.All Part.Valid s := by
  cases s <;> simp_all [Stage.powerValid, Stage.All]

theorem Sketch.powerOk_eq : ∀ {c : Circuit} {k : Sketch}, Sketch.Fills c k →
    k.all Stage.powerOk = c.all Stage.powerOk
  | [], [], _ => rfl
  | s :: c, S :: k, ⟨h1, h2⟩ => by
    simp only [List.all_cons, powerOk_eq h2]
    cases s <;> cases S <;> simp only [Stage.Rel] at h1 <;> rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- **Soundness of refutation** for nonlinear specifications. -/
theorem refutePower_sound {c : Circuit} {S : PowerSpec} {C : Bool → Chain Itv}
    (hC : ∀ b, (c.corner Part.atEnd b).In (C b)) {L : Ratings} (hL : c.Rel Part.Under L)
    (h : refutePower C L S = true) : ¬ PowerMeets c S := by
  intro M
  have hr := Circuit.corner_realizes (c := c) fun s hs => (M.valid s hs).all
  simp only [refutePower, List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨m, hm, J, hJ, h⟩ := h
  obtain ⟨⟨-, w1⟩, ⟨-, w2⟩, ⟨-, w3⟩, ⟨-, w4⟩, -⟩ := M.wf m hm
  have hJ : J ∈ m.load.itv := by
    split at hJ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    · subst hJ; exact ⟨Rat.le_refl, w4⟩
    · rcases hJ with rfl | rfl
      · exact ⟨Rat.le_refl, w4⟩
      · exact ⟨w4, Rat.le_refl⟩
  have lo : ∀ {d} {x : Range d}, x.lo.si ≤ x.hi.si → x.lo.si ∈ x.itv := fun h => ⟨Rat.le_refl, h⟩
  have hi : ∀ {d} {x : Range d}, x.lo.si ≤ x.hi.si → x.hi.si ∈ x.itv := fun h => ⟨h, Rat.le_refl⟩
  rcases h with ((h | h) | h) | h
  · exact Mode.rejectsAt_sound hm (hr true) (hC true) hL (lo w1) (hi w2) (lo w3) hJ h M
  · exact Mode.rejectsAt_sound hm (hr false) (hC false) hL (hi w1) (lo w2) (hi w3) hJ h M
  · exact Mode.rejectsAt_sound hm (hr false) (hC false) hL (lo w1) (lo w2) (lo w3) hJ h M
  · exact Mode.rejectsAt_sound hm (hr true) (hC true) hL (hi w1) (hi w2) (hi w3) hJ h M

/-- Refute one given circuit. -/
def refutesPower (c : Circuit) (S : PowerSpec) : Bool :=
  refutePower (fun b => (c.corner Part.atEnd b).map (Stage.map Itv.pt)) c.ratings S

theorem refutesPower_sound {c : Circuit} {S : PowerSpec} (h : refutesPower c S = true) :
    ¬ PowerMeets c S := by
  refine refutePower_sound (fun b => ?_) c.ratings_under h
  generalize Chain.corner Part.atEnd b c = r
  induction r with
  | nil => trivial
  | cons s r ih =>
    refine ⟨?_, ih⟩
    cases s <;> simp [Stage.Rel, Stage.map, Itv.mem_pt]

theorem powerGoal_sound (S : PowerSpec) : (powerGoal S).RejectSound (PowerMeets · S) := by
  intro k c hf h M
  simp only [powerGoal, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · rw [Sketch.powerOk_eq hf, List.all_eq_false] at h
    obtain ⟨s, hs, h⟩ := h
    exact h (M.valid s hs).ok
  · exact refutePower_sound (Sketch.boxes_sound hf) (Sketch.ratings_sound hf) h M

/-! ## Kits -/

/-- Resistors and semiconductors on the shelf. -/
structure PowerKit where
  r0 : Part
  rs : List Part
  /-- For use in series: rectifiers, LEDs. -/
  diodes : List Diode := []
  /-- For use across the output: Zeners, LEDs, clamps. -/
  clamps : List Diode := []
  bjts : List Bjt := []
  mosfets : List Mosfet := []
  /-- Larger resistors: one non-empty list per size. -/
  power : List (Part × List Part) := []

def PowerKit.resistors (k : PowerKit) : List Part :=
  (k.r0 :: k.rs) ++ k.power.flatMap fun p => p.1 :: p.2
/-- One hole per size, so that a sketch says which resistors have to be large. -/
def PowerKit.rDoms (k : PowerKit) : List Dom :=
  ((k.r0, k.rs) :: k.power).map fun p => .build 1000 16 p.1 p.2

/-- E24 resistors 10 Ω – 910 kΩ at 1 %, 1/4 W. -/
def PowerKit.standard : PowerKit :=
  let rs := (Kit.series Kit.e24 1 5 (1/100)).map ({ · with max := some (1/4) })
  { r0 := rs.headD ⟨1000, 1/100, some (1/4)⟩, rs := rs.tail }

/-- The same resistors with another rating, in watts. -/
def PowerKit.rated (k : PowerKit) (w : Rat) : PowerKit :=
  { k with r0 := { k.r0 with max := some w }, rs := k.rs.map ({ · with max := some w }) }

/-- Add E12 resistors 10 Ω – 8.2 kΩ at 5 % that take `w` watts. The synthesizer reaches for them when
smaller ones overheat. -/
def PowerKit.withPowerResistors (k : PowerKit) (w : Rat) : PowerKit :=
  let rs := (Kit.series Kit.e12 1 3 (5/100)).map ({ · with max := some w })
  { k with power := k.power ++ [(rs.headD ⟨1000, 5/100, some w⟩, rs.tail)] }

def Stage.UsesP (k : PowerKit) : Stage Part → Prop
  | .series r | .shunt r => r ∈ k.resistors
  | .seriesD d => d ∈ k.diodes
  | .shuntD d => d ∈ k.clamps
  | .follower q => q ∈ k.bjts
  | .npnInv q r => q ∈ k.bjts ∧ r ∈ k.resistors
  | .nmosInv m r => m ∈ k.mosfets ∧ r ∈ k.resistors
  | _ => False
def Circuit.UsesP (k : PowerKit) (c : Circuit) : Prop := ∀ s ∈ c, Stage.UsesP k s

def PowerKit.holes (k : PowerKit) : List (Stage Dom) :=
  k.rDoms.flatMap (fun D => [.series D, .shunt D]) ++ k.diodes.map .seriesD ++ k.clamps.map .shuntD ++
  k.bjts.map .follower ++ k.rDoms.flatMap fun D =>
    k.bjts.map (.npnInv · D) ++ k.mosfets.map (.nmosInv · D)

theorem PowerKit.rDoms_complete {k : PowerKit} {p : Part} (h : p ∈ k.resistors) :
    ∃ D ∈ k.rDoms, p ∈ D.parts ∧ D.WF := by
  have hp : ∃ x ∈ (k.r0, k.rs) :: k.power, p ∈ x.1 :: x.2 := by
    rcases List.mem_append.1 h with h | h
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
  obtain ⟨x, hx, h⟩ := hp
  exact ⟨_, List.mem_map_of_mem hx, (Dom.mem_build _ p _ _ _).2 h, Dom.build_wf _ _ _ _⟩

theorem PowerKit.holes_complete (k : PowerKit) (s : Stage Part) (h : s.UsesP k) :
    ∃ S ∈ k.holes, s.Rel (fun (p : Part) (D : Dom) => p ∈ D.parts ∧ D.WF) S := by
  cases s <;> simp only [Stage.UsesP] at h
  case series r =>
    obtain ⟨D, hD, h⟩ := rDoms_complete h
    exact ⟨.series D, by simp [PowerKit.holes, hD], h⟩
  case shunt r =>
    obtain ⟨D, hD, h⟩ := rDoms_complete h
    exact ⟨.shunt D, by simp [PowerKit.holes, hD], h⟩
  case seriesD d => exact ⟨.seriesD d, by simp [PowerKit.holes, h], rfl⟩
  case shuntD d => exact ⟨.shuntD d, by simp [PowerKit.holes, h], rfl⟩
  case follower q => exact ⟨.follower q, by simp [PowerKit.holes, h], rfl⟩
  case npnInv q r =>
    obtain ⟨D, hD, h'⟩ := rDoms_complete h.2
    exact ⟨.npnInv q D, by simp [PowerKit.holes]; exact ⟨D, hD, q, h.1, rfl, rfl⟩, rfl, h'⟩
  case nmosInv m r =>
    obtain ⟨D, hD, h'⟩ := rDoms_complete h.2
    exact ⟨.nmosInv m D, by simp [PowerKit.holes]; exact ⟨D, hD, m, h.1, rfl, rfl⟩, rfl, h'⟩

/-- Refute every circuit with at most `n` stages from the kit. -/
def refuteAllPower (kit : PowerKit) (S : PowerSpec) (n : Nat) (budget : Nat := 100000) : Bool :=
  (powerGoal S).refuteAll kit.holes n budget

theorem refuteAllPower_sound {kit : PowerKit} {S : PowerSpec} {n budget : Nat}
    (h : refuteAllPower kit S n budget = true) :
    ∀ c : Circuit, c.length ≤ n → c.UsesP kit → ¬ PowerMeets c S :=
  Goal.refuteAll_sound (powerGoal_sound S) (Stage.UsesP kit) (PowerKit.holes_complete kit) h

/-- Skip merged resistors, and clamps or bases driven without any series resistance. Like
`Sketch.normal`, a heuristic filter. -/
def Sketch.powerNormal (z : Bool) : Sketch → Bool
  | [] => true
  | s :: k => (match s with
      | .shuntD _ | .npnInv .. => z
      | _ => true) &&
    (match s, k with
      | .series _, .series _ :: _ | .shunt _, .shunt _ :: _ => false
      | .series _, .nmosInv .. :: _ => false
      | _, _ => true) &&
    Sketch.powerNormal (match s with
      | .series _ | .npnInv .. | .nmosInv .. => true
      | .shuntD _ => false
      | _ => z) k

/-- Every eighth resistor: 1, 2.2 and 4.7 per decade for E24. -/
def PowerKit.coarse (k : PowerKit) : PowerKit :=
  let thin (rs : List Part) := (rs.zipIdx.filter fun x => x.2 % 8 = 7).map (·.1)
  { k with rs := thin k.rs, power := k.power.map fun p => (p.1, thin p.2) }

/-- For each topology, first with coarse values and then with all of them. Candidates that fail only
through leakage or an exceeded rating cannot be refuted, since the contract promises nothing there;
the coarse pass jumps over them. -/
def powerSketches (kit : PowerKit) (S : PowerSpec) (n : Nat) : List Sketch :=
  let powered := S.modes.any fun m => 0 < m.supply.hi.si
  let z := S.modes.all fun m => 0 < m.sourceZ.lo.si
  let pass (kit : PowerKit) :=
    let hs := kit.holes.filter fun s => powered || !(match s with
      | .follower _ | .npnInv .. | .nmosInv .. => true
      | _ => false)
    (sketchesFrom hs n).filter (Sketch.powerNormal z)
  (pass kit.coarse ++ pass kit).mergeSort fun a b => Sketch.cost a ≤ Sketch.cost b

def synthesizePower (kit : PowerKit) (S : PowerSpec) (size : Nat := 4) (budget : Nat := 4000) :
    Report :=
  runSketchesTwice (powerGoal S) (powerSketches kit S size) budget

/-- **Nonlinear synthesis is correct by construction.** -/
theorem synthesizePower_sound {kit : PowerKit} {S : PowerSpec} {size budget : Nat} {c : Circuit}
    (h : (synthesizePower kit S size budget).outcome = .found c) : PowerMeets c S :=
  checkPower_sound (runSketchesTwice_found h)

end ElectroLean

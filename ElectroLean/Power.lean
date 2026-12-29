import ElectroLean.Stress
import ElectroLean.Live
import ElectroLean.Spec
/-!
# Behavioural types for nonlinear circuits

A `PowerSpec` lists operating *modes*: "input low", "input high", "no load", "24 V fault". Each mode
bounds what is connected to the circuit and what the circuit must then do. One circuit has to satisfy
all of them, without overloading any part.

* `checkPower c S = true → PowerMeets c S`: every region compatible with the load is acceptable,
  parts included, and an operating point exists;
* `refutePower C S = true →` nothing described by `C` meets `S`: some mode has an operating point,
  and every region it could lie in is unacceptable.
-/
namespace ElectroLean

structure Mode where
  name : String := ""
  /-- Open-circuit voltage of whatever drives the input. -/
  source : Range .voltage
  sourceZ : Range .resistance := ⟨⟨0⟩, ⟨0⟩⟩
  /-- Supply for transistor stages. -/
  supply : Range .voltage := ⟨⟨0⟩, ⟨0⟩⟩
  /-- Current drawn from the output. -/
  load : Range .current := ⟨⟨0⟩, ⟨0⟩⟩
  vout : Option (Range .voltage) := none
  /-- Current delivered by the input source. -/
  iin : Option (Range .current) := none
  deriving DecidableEq, Repr

/-- Everything here is steady state: a rating is for continuous use in each mode. Pulses, start-up and
safe operating areas beyond `vceMax`, `ieMax` and `pMax` are not covered. -/
structure PowerSpec where
  modes : List Mode
  /-- Greatest fraction of each rating that may be used: below 1 to derate. -/
  maxStress : Rat := 1
  deriving DecidableEq, Repr

/-- The mode guarantees a positive output voltage. -/
def Mode.positive (m : Mode) : Bool := match m.vout with | some v => 0 < v.lo.si | none => false

/-- Non-empty, non-negative ranges. `ModeOk.safe` is about non-negative outputs, and a load that draws
current could pull the output of a weak supply below zero. So a mode with a load has to ask for a
positive output. -/
def Mode.WF (m : Mode) : Prop :=
  (0 ≤ m.source.lo.si ∧ m.source.lo.si ≤ m.source.hi.si) ∧
  (0 ≤ m.sourceZ.lo.si ∧ m.sourceZ.lo.si ≤ m.sourceZ.hi.si) ∧
  (0 ≤ m.supply.lo.si ∧ m.supply.lo.si ≤ m.supply.hi.si) ∧
  (0 ≤ m.load.lo.si ∧ m.load.lo.si ≤ m.load.hi.si) ∧
  (m.load.hi.si = 0 ∨ m.positive = true)
instance (m : Mode) : Decidable m.WF := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Real parts, sensible contracts, and only stages that region types cover. -/
def Stage.powerValid : Stage Part → Prop
  | .series r | .shunt r | .shuntC r | .seriesL r => r.Valid
  | .seriesD d | .shuntD d => d.Valid
  | .follower q => q.Valid
  | .npnInv q r => q.Valid ∧ r.Valid
  | .nmosInv m r => m.Valid ∧ r.Valid
  | .seriesC _ | .shuntL _ | .buffer | .noninv .. | .inv .. => False
instance (s : Stage Part) : Decidable s.powerValid := by
  cases s <;> simp only [Stage.powerValid] <;> infer_instance

/-- What one realization must do in one mode, for one source and supply. Conforming devices may have
any characteristic within their contracts: `safe` and `rated` hold for all of them. The contracts admit
operating points beyond the ratings, so an overload cannot go unnoticed. -/
structure ModeOk (m : Mode) (c : Circuit) (k : Rat) (r : Chain Rat) (E Z vcc : Rat) : Prop where
  /-- Every operating point is acceptable. -/
  safe : ∀ V1 I1 V2 I2, Driven (.dc ⟨0, vcc⟩) r E Z V1 I1 V2 I2 → 0 ≤ V2 → I2 ∈ m.load.itv →
    (∀ x, m.vout = some x → V2 ∈ x.itv) ∧ (∀ x, m.iin = some x → I1 ∈ x.itv)
  /-- Every part of the netlist stays within `k` times its ratings. -/
  rated : ∀ V1 I1 V2 I2 u, V1 = E - Z * I1 → Netlist.HasUse (.dc ⟨0, vcc⟩) (r.compile 1)
    (Chain.compile c 1) 1 (r.outNode 1) V1 I1 V2 I2 u → 0 ≤ V2 → I2 ∈ m.load.itv → u.Within k
  /-- The contracts admit an operating point at every load. -/
  live : ∀ I2 ∈ m.load.itv, ∃ V1 I1 V2, 0 ≤ V2 ∧ Driven (.dc ⟨0, vcc⟩) r E Z V1 I1 V2 I2

structure PowerMeets (c : Circuit) (S : PowerSpec) : Prop where
  modes : S.modes ≠ []
  wf : ∀ m ∈ S.modes, m.WF
  stress : 0 < S.maxStress ∧ S.maxStress ≤ 1
  valid : ∀ s ∈ c, Stage.powerValid s
  ok : ∀ m ∈ S.modes, ∀ r, c.Realizes r → ∀ E ∈ m.source.itv, ∀ Z ∈ m.sourceZ.itv,
    ∀ vcc ∈ m.supply.itv, ModeOk m c S.maxStress r E Z vcc

/-- Circuits of type `S`. -/
def PowerImpl (S : PowerSpec) := { c : Circuit // PowerMeets c S }

/-! ## Inferred types at the output -/

/-- The type of the driving source. Its current is the first quantity traced. -/
def sourceTy (e z : Itv) : PowerTy :=
  ⟨[⟨e, z, ⟨0, e.hi⟩, ⟨0, none⟩, [[.form (.pt 1) (.pt 0) (.pt 0)]]⟩], true⟩

theorem sourceTy_models {e z : Itv} {E Z : Rat} (hE : E ∈ e) (hZ : Z ∈ z) (h0 : 0 ≤ E) (h1 : 0 ≤ Z) :
    (sourceTy e z).Models (fun V I t => V = E - Z * I ∧ t = [[I]]) := by
  constructor
  · rintro V I t ⟨rfl, rfl⟩ hV
    have : 0 < I := by
      rcases lt_or_ge' 0 I with h | h
      · exact h
      · have := Rat.mul_nonneg (a := Z) (b := -I) h1 (by grind); grind
    exact ⟨by grind, fun _ => this⟩
  · rintro V I t ⟨rfl, rfl⟩ hV hI
    refine ⟨_, List.mem_singleton.2 rfl, E, Z, hE, hZ, h1, rfl, ⟨hV, ?_⟩, ⟨hI, by simp⟩,
      ⟨⟨has_current ⟨hI, by simp⟩ (by simp) hI, trivial⟩, trivial⟩, hV, hI⟩
    have := Rat.mul_nonneg h1 hI
    have := hE.2
    simp only; grind

/-- Bounds for the current drawn from the source. -/
def Region.source (R : Region) : Win := match R.ps with
  | (p :: _) :: _ => p.w
  | _ => ⟨0, none⟩

theorem Fits.source {R : Region} {V I x : Rat} {t : Trace} (h : Fits V I R.ps ([x] :: t)) :
    x ∈ R.source ∧ Fits V I R.ps.tail t := by
  obtain ⟨p, ps, e, h1, h2⟩ := h.cons_inv
  obtain ⟨p, _, rfl, h1, -⟩ := h1.cons_inv
  unfold Region.source
  rw [e]
  exact ⟨h1.1, h2⟩

/-- Regions at the output that are compatible with a load current in `J`. -/
def Chain.outcomes (C : Chain Itv) (e z vc J : Itv) : Option (List Region) :=
  (Chain.power vc C (sourceTy e z)).map fun T =>
    T.regions.filterMap fun R =>
      (R.within ⟨0, R.v.hi⟩ (.ofItv J)).tighten.map fun R => { R with ps := R.mapProbes id }

theorem Chain.power_powerB {vc : Itv} : ∀ {C : Chain Itv} {T T' : PowerTy}, C.power vc T = some T' →
    C.all Stage.powerB = true
  | [], _, _, _ => rfl
  | S :: C, T, T', h => by
    simp only [Chain.power] at h
    split at h
    · rename_i T1 hT1
      simp only [Stage.power] at hT1
      split at hT1
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [List.all_cons, hc.1, power_powerB h, Bool.and_self]
      · simp at hT1
    · simp at h
theorem Chain.outcomes_powerB {C : Chain Itv} {e z vc J : Itv} {Rs : List Region}
    (h : C.outcomes e z vc J = some Rs) : C.all Stage.powerB = true := by
  simp only [Chain.outcomes, Option.map_eq_some_iff] at h
  obtain ⟨T, hT, -⟩ := h
  exact power_powerB hT

/-- Every operating point lies in some outcome, with everything that happens inside. -/
theorem Chain.outcomes_sound {r : Chain Rat} {C : Chain Itv}
    (hr : r.Rel (fun x (I : Itv) => x ∈ I) C) {e z vc J : Itv} {Rs : List Region}
    (h : C.outcomes e z vc J = some Rs) {E Z vcc : Rat} (hE : E ∈ e) (hZ : Z ∈ z) (hvc : vcc ∈ vc)
    (h0 : 0 ≤ E) (h1 : 0 ≤ Z) (h2 : 0 ≤ vc.lo) (h3 : 0 ≤ J.lo) {V1 I1 V2 I2 : Rat} {t : Trace}
    (hs : V1 = E - Z * I1) (ht : r.obs (.dc ⟨0, vcc⟩) V1 I1 V2 I2 t) (hV : 0 ≤ V2) (hI : I2 ∈ J) :
    ∃ R ∈ Rs, V2 ∈ R.v ∧ I1 ∈ R.source ∧ Fits V2 I2 R.ps.tail t := by
  simp only [Chain.outcomes, Option.map_eq_some_iff] at h
  obtain ⟨T, hT, rfl⟩ := h
  have m := Chain.power_sound (lo := 0) h2 hvc hr (sourceTy_models hE hZ h0 h1) hT
  obtain ⟨R, hR, hh⟩ := m.pos V2 I2 ([I1] :: t) ⟨V1, I1, [[I1]], t, rfl, ⟨hs, rfl⟩, ht⟩ hV
    (Rat.le_trans h3 hI.1)
  have hv : V2 ∈ R.v := by obtain ⟨_, _, -, -, -, -, hv, -⟩ := hh; exact hv
  obtain ⟨Q, hQ, hq⟩ := Region.has_tighten
    (Region.has_within (v := ⟨0, R.v.hi⟩) hh ⟨hV, hv.2⟩ (Win.mem_ofItv hI))
  refine ⟨_, List.mem_filterMap.2 ⟨R, hR, by rw [hQ]; rfl⟩, ?_⟩
  have b := Region.fits_mapProbes (f := id) hq fun _ _ h => h
  obtain ⟨_, _, -, -, -, -, a, -⟩ := hq
  exact ⟨a, Fits.source (R := { Q with ps := Q.mapProbes id }) b⟩

/-- Ideal characteristics after a chain. -/
def Chain.lines (vc : Itv) : Chain Itv → List (List LineI) → Option (List (List LineI))
  | [], As => some As
  | s :: c, As =>
    if As.all (fun A => s.liveB vc A) then Chain.lines vc c (As.flatMap fun A => s.lines vc A) else none

theorem Lives.mono {As : List (List LineI)} {P Q : Reach Rat} (h : Lives As P)
    (hPQ : ∀ V I S, P V I S → Q V I S) : Lives As Q := by
  obtain ⟨A, hA, ls, hin, hne, hz, hex⟩ := h
  exact ⟨A, hA, ls, hin, hne, hz, fun I hI V hm hV => by
    obtain ⟨S, hS⟩ := hex I hI V hm hV; exact ⟨S, hPQ _ _ _ hS⟩⟩

theorem Chain.lines_sound {vc : Itv} {vcc lo : Rat} (h0 : 0 ≤ vc.lo) (hvc : vcc ∈ vc) :
    ∀ {c : Chain Rat} {C : Chain Itv}, c.Rel (fun x (I : Itv) => x ∈ I) C →
      (C.all Stage.powerB) = true → ∀ {P : Reach Rat} {As Bs : List (List LineI)}, Lives As P →
      C.lines vc As = some Bs →
      Lives Bs (fun V2 I2 S => ∃ V1 I1, P V1 I1 S ∧ c.den (.dc ⟨lo, vcc⟩) V1 I1 V2 I2)
  | [], [], _, _, P, As, Bs, h, hl => by
    simp only [Chain.lines, Option.some.injEq] at hl
    subst hl
    exact h.mono fun V I S hp => ⟨V, I, hp, rfl, rfl⟩
  | s :: c, S :: C, ⟨h1, h2⟩, hp, P, As, Bs, h, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [Chain.lines] at hl
    split at hl
    case isFalse => simp at hl
    rename_i hside
    obtain ⟨A, hA, ls, hin, hc⟩ := h
    obtain ⟨B, hB, ls', hin', hc'⟩ := Stage.lines_sound (lo := lo) h1 hp.1 h0 hvc hin hc
      (List.all_eq_true.1 hside A hA)
    have ih := lines_sound (lo := lo) h0 hvc h2 hp.2
      ⟨B, List.mem_flatMap.2 ⟨A, hA, hB⟩, ls', hin', hc'⟩ hl
    refine ih.mono ?_
    rintro V I S' ⟨Vm, Im, ⟨V1, I1, a, b⟩, d⟩
    exact ⟨V1, I1, a, Vm, Im, b, d⟩
  | [], _ :: _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _ => h.elim

/-! ## Checking -/

def Win.subB (w : Win) (I : Itv) : Bool :=
  I.lo ≤ w.lo && (match w.hi with | some h => h ≤ I.hi | none => false)
theorem Win.subB_sound {w : Win} {I : Itv} (h : w.subB I = true) {x : Rat} (hx : x ∈ w) : x ∈ I := by
  simp only [Win.subB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i k hk
    have := hx.2 k hk
    simp only [decide_eq_true_eq] at h2
    exact ⟨Rat.le_trans h1 hx.1, Rat.le_trans this h2⟩
  · simp at h2

def Win.disjB (w : Win) (I : Itv) : Bool :=
  I.hi < w.lo || (match w.hi with | some h => h < I.lo | none => false)
theorem Win.disjB_sound {w : Win} {I : Itv} (h : w.disjB I = true) {x : Rat} (hx : x ∈ w) : x ∉ I := by
  intro hi
  simp only [Win.disjB, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [Itv.mem_def] at hi
  rcases h with h | h
  · have := hx.1; grind
  · split at h
    · rename_i k hk
      have := hx.2 k hk
      simp only [decide_eq_true_eq] at h
      grind
    · simp at h

/-- With at most `J` drawn from the output, there is an operating point. -/
def Chain.liveB (C : Chain Itv) (e z vc : Itv) (J : Rat) : Bool :=
  match C.lines vc [[(e, z)]] with
  | some As => As.all fun A => A.all fun L => 0 ≤ L.1.lo && 0 ≤ L.1.lo - L.2.hi * J
  | none => false

theorem Chain.liveB_sound {r : Chain Rat} {C : Chain Itv}
    (hin : r.Rel (fun x (I : Itv) => x ∈ I) C) (hp : C.all Stage.powerB = true) {e z vc : Itv} {J : Rat}
    (h : C.liveB e z vc J = true) {E Z vcc I2 : Rat} (hE : E ∈ e) (hZ : Z ∈ z) (hvc : vcc ∈ vc)
    (hZ0 : 0 ≤ Z) (h0 : 0 ≤ vc.lo) (hI0 : 0 ≤ I2) (hI : I2 ≤ J) :
    ∃ V1 I1 V2, 0 ≤ V2 ∧ Driven (.dc ⟨0, vcc⟩) r E Z V1 I1 V2 I2 := by
  simp only [Chain.liveB] at h
  split at h
  · rename_i As hAs
    have start : Lives [[(e, z)]] (fun V I S => V = E - Z * I ∧ S = I) := by
      refine ⟨_, List.mem_singleton.2 rfl, [(E, Z)], ⟨⟨hE, hZ⟩, trivial⟩, by simp, ?_, ?_⟩
      · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hZ0
      · rintro I hI V ⟨-, l, hl, h⟩ hV
        simp only [List.mem_singleton] at hl; subst hl
        exact ⟨I, h, rfl⟩
    obtain ⟨A, hA, ls, hls, hne, hz, hex⟩ := Chain.lines_sound (lo := 0) h0 hvc hin hp start hAs
    obtain ⟨V, hV⟩ := exists_isMin I2 hne
    have pos : 0 ≤ V := by
      obtain ⟨-, l, hl', rfl⟩ := hV
      refine Lines.In.all (q := fun l => 0 ≤ l.1 - l.2 * I2) (fun l L hL hp => ?_) hls
        (List.all_eq_true.1 h A hA) l hl'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have a := hL.1.1
      have d := Rat.mul_le_mul_of_nonneg_right hL.2.2 hI0
      rcases Rat.le_total (a := 0) (b := L.2.hi) with e | e
      · have f := Rat.mul_le_mul_of_nonneg_left hI e; grind
      · have f := Rat.mul_nonneg (a := -L.2.hi) (b := I2) (by grind) hI0; grind
    obtain ⟨I1, V1, I1', ⟨hs, rfl⟩, hd⟩ := hex I2 hI0 V hV pos
    exact ⟨V1, I1, V, pos, hs, (compile_correct _ _ _ _ _ _).2 hd⟩
  · simp at h

/-- `L` has the ratings of the parts, `k` the fraction of them that may be used. -/
def Mode.accepts (m : Mode) (C : Chain Itv) (L : Ratings) (k : Rat) : Bool :=
  let vc := m.supply.itv
  (match C.outcomes m.source.itv m.sourceZ.itv vc m.load.itv with
    | some Rs => Rs.all fun R => optB m.vout (fun x => R.v.sub x.itv) &&
        optB m.iin (fun x => R.source.subB x.itv) && (C.stresses L R.ps.tail).all (·.okB k)
    | none => false) &&
  C.liveB m.source.itv m.sourceZ.itv vc m.load.hi.si

/-- The type checker for nonlinear circuits. -/
def checkPower (c : Circuit) (S : PowerSpec) : Bool :=
  !S.modes.isEmpty && S.modes.all (fun m => decide m.WF) &&
  decide (0 < S.maxStress ∧ S.maxStress ≤ 1) &&
  decide (∀ s ∈ c, Stage.powerValid s) && S.modes.all fun m => m.accepts c.itvs c.ratings S.maxStress

theorem Circuit.itvs_powerB {c : Circuit} (h : ∀ s ∈ c, Stage.powerValid s) :
    (Circuit.itvs c).all Stage.powerB = true := by
  simp only [Circuit.itvs, List.all_map, List.all_eq_true, Function.comp]
  intro s hs
  have := h s hs
  cases s <;> simp only [Stage.map, Stage.powerB, Stage.powerValid, Part.itv,
    Bool.and_eq_true, decide_eq_true_eq] at *
  all_goals first
    | exact this
    | exact this.pos
    | exact ⟨this.1, this.2.pos⟩

theorem Circuit.ratings_under : ∀ c : Circuit, c.Rel Part.Under c.ratings
  | [] => trivial
  | s :: c => ⟨by
      cases s <;> simp only [Stage.map, Stage.Rel, Part.Under, true_and] <;>
        first | exact fun w h => ⟨w, h, Rat.le_refl⟩ | exact ⟨fun w h => ⟨w, h, Rat.le_refl⟩,
          fun w h => ⟨w, h, Rat.le_refl⟩⟩, ratings_under c⟩

/-- **Soundness of the nonlinear type checker.** -/
theorem checkPower_sound {c : Circuit} {S : PowerSpec} (h : checkPower c S = true) :
    PowerMeets c S := by
  simp only [checkPower, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hne, wf⟩, stress⟩, valid⟩, acc⟩ := h
  refine ⟨by intro h; simp [h] at hne, wf, stress, valid, ?_⟩
  intro m hm r hr E hE Z hZ vcc hvcc
  have ha := acc m hm
  obtain ⟨⟨w1, w1'⟩, ⟨w2, w2'⟩, ⟨w3, w3'⟩, ⟨w4, w4'⟩, _⟩ := wf m hm
  have hE0 : 0 ≤ E := Rat.le_trans w1 hE.1
  have hZ0 : 0 ≤ Z := Rat.le_trans w2 hZ.1
  have hin := Circuit.Realizes.itvs hr
  have hpb := Circuit.itvs_powerB valid
  simp only [Mode.accepts, Bool.and_eq_true] at ha
  obtain ⟨ha, hl⟩ := ha
  split at ha
  case h_2 => simp at ha
  rename_i Rs hRs
  -- the outcome that a solution lies in, and what the checker found there
  have good : ∀ {V1 I1 V2 I2 : Rat} {t : Trace}, V1 = E - Z * I1 →
      r.obs (.dc ⟨0, vcc⟩) V1 I1 V2 I2 t → 0 ≤ V2 → I2 ∈ m.load.itv →
      (∀ x, m.vout = some x → V2 ∈ x.itv) ∧ (∀ x, m.iin = some x → I1 ∈ x.itv) ∧
      ∀ u ∈ c.uses t, u.Within S.maxStress := by
    intro V1 I1 V2 I2 t hs ht hV hI
    obtain ⟨R, hR, hv, hi, hf⟩ := Chain.outcomes_sound hin hRs hE hZ hvcc hE0 hZ0 w3 w4 hs ht hV hI
    have := List.all_eq_true.1 ha R hR
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    obtain ⟨ys, a, b, -⟩ := Chain.stresses_judge (Rat.le_of_lt stress.1) hr hin hpb
      (Circuit.ratings_under c) ht hf
    exact ⟨fun x hx => Itv.sub_sound (optB_some h1 hx) hv,
      fun x hx => Win.subB_sound (optB_some h2 hx) hi,
      b rfl (a.imp_mem fun s hs y hy => Stress.okB_sound (List.all_eq_true.1 h3 s hs) hy)⟩
  constructor
  · intro V1 I1 V2 I2 ⟨hs, hb⟩ hV hI
    rw [compile_correct] at hb
    obtain ⟨t, ht⟩ := Chain.den_iff_obs.1 hb
    exact ⟨(good hs ht hV hI).1, (good hs ht hV hI).2.1⟩
  · intro V1 I1 V2 I2 u hs hu hV hI
    rw [hasUse_correct _ _ _ _ hr, Chain.hasUse_iff hr hin hpb] at hu
    obtain ⟨t, ht, hu⟩ := hu
    exact (good hs ht hV hI).2.2 u hu
  · intro I2 hI
    exact Chain.liveB_sound hin hpb hl hE hZ hvcc hZ0 w3 (Rat.le_trans w4 hI.1) hI.2

/-! ## Refuting

A circuit has to work with every device that meets its contract, so one bad device refutes it. The
adversary below replaces every device by an idealised one at an end of its contract. -/

def Diode.sharp (weak : Bool) (d : Diode) : Diode :=
  let v := if weak then d.vmax else d.vmin
  if d.Valid then { d with vmin := v, vmax := v, leak := 0 } else d
def Bjt.sharp (weak : Bool) (q : Bjt) : Bjt :=
  let v := if weak then q.vbeMax else q.vbeMin
  let b := if weak then q.betaMin else q.betaMax
  if q.Valid ∧ q.betaMax * q.leak ≤ q.leakC then { q with vbeMin := v, vbeMax := v, betaMin := b, betaMax := b, leak := 0, leakC := 0 } else q
def Mosfet.sharp (weak : Bool) (m : Mosfet) : Mosfet :=
  let v := if weak then m.von else m.vth
  if m.Valid then { m with vth := v, von := v, leak := 0 } else m

/-- The adversary's diode satisfies the original contract. -/
theorem Diode.sharp_law {w : Bool} {d : Diode} {v i : Rat} (h : (d.sharp w).law v i) : d.law v i := by
  unfold Diode.sharp at h
  dsimp only at h
  split at h
  · rename_i hv
    simp only [Diode.Valid] at hv
    cases w <;> simp only [Diode.law, if_true, Bool.false_eq_true, if_false] at h ⊢ <;> grind
  · exact h

theorem Bjt.sharp_law {w : Bool} {q : Bjt} {vbe ib vce ic : Rat} (h : (q.sharp w).law vbe ib vce ic) :
    q.law vbe ib vce ic := by
  unfold Bjt.sharp at h
  dsimp only at h
  split at h
  · rename_i hv
    obtain ⟨hv, hl⟩ := hv
    simp only [Bjt.Valid] at hv
    have a : 0 ≤ ib → q.betaMin * ib ≤ q.betaMax * ib := Rat.mul_le_mul_of_nonneg_right hv.2.2.2.1
    have b : ib ≤ q.leak → q.betaMax * ib ≤ q.leakC := fun hi =>
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hi (by grind)) hl
    have c : 0 ≤ ib → 0 ≤ q.betaMin * ib := Rat.mul_nonneg hv.2.2.1
    have d : 0 ≤ q.betaMin * q.leak := Rat.mul_nonneg hv.2.2.1 (by grind)
    cases w <;> simp only [Bjt.law, if_true, Bool.false_eq_true, if_false] at h ⊢ <;>
      generalize q.betaMin * ib = x at * <;> generalize q.betaMax * ib = y at * <;>
      rcases h with h | h | h | h | h | h <;> grind
  · exact h

theorem Mosfet.sharp_law {w : Bool} {m : Mosfet} {vgs vds id : Rat} (h : (m.sharp w).law vgs vds id) :
    m.law vgs vds id := by
  unfold Mosfet.sharp at h
  dsimp only at h
  split at h
  · rename_i hv
    simp only [Mosfet.Valid] at hv
    cases w <;> simp only [Mosfet.law, if_true, Bool.false_eq_true, if_false] at h ⊢ <;> grind
  · exact h

def Stage.sharp (w : Bool) : Stage α → Stage α
  | .seriesD d => .seriesD (d.sharp w)
  | .shuntD d => .shuntD (d.sharp w)
  | .follower q => .follower (q.sharp w)
  | .npnInv q r => .npnInv (q.sharp w) r
  | .nmosInv m r => .nmosInv (m.sharp w) r
  | s => s
def Chain.sharp (w : Bool) (c : Chain α) : Chain α := c.map (Stage.sharp w)

theorem Chain.sharp_rel {w : Bool} {R : α → β → Prop} : ∀ {c : Chain α} {C : Chain β}, c.Rel R C →
    (c.sharp w).Rel R (C.sharp w)
  | [], [], _ => trivial
  | s :: c, S :: C, ⟨h1, h2⟩ => by
    refine ⟨?_, Chain.sharp_rel h2⟩
    cases s <;> cases S <;> simp only [Stage.Rel, Stage.sharp] at * <;> grind
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Chain.sharp_obs {w : Bool} {R : Itv} : ∀ {c : Chain Rat} {V1 I1 V2 I2 : Rat} {t : Trace},
    (c.sharp w).obs (.dc R) V1 I1 V2 I2 t → c.obs (.dc R) V1 I1 V2 I2 t
  | [], _, _, _, _, _, h => h
  | s :: c, V1, I1, V2, I2, _, ⟨Vm, Im, q, t, e, h1, h2⟩ => by
    refine ⟨Vm, Im, q, t, e, ?_, Chain.sharp_obs h2⟩
    cases s <;> simp only [Stage.sharp, Stage.obs, Stage.den, Model.dc] at h1 ⊢
    case seriesD => exact ⟨⟨Diode.sharp_law h1.1.1, h1.1.2⟩, h1.2⟩
    case shuntD => exact ⟨⟨h1.1.1, Diode.sharp_law h1.1.2⟩, h1.2⟩
    case follower => obtain ⟨ic, a, b⟩ := h1; exact ⟨ic, Bjt.sharp_law a, b⟩
    case npnInv => obtain ⟨ic, a, b⟩ := h1; exact ⟨ic, Bjt.sharp_law a, b⟩
    case nmosInv => obtain ⟨h0, ic, a, b⟩ := h1; exact ⟨h0, ic, Mosfet.sharp_law a, b⟩
    all_goals exact h1

theorem Diode.sharp_valid {w : Bool} {d : Diode} (h : (d.sharp w).Valid) : d.Valid := by
  by_cases hv : d.Valid
  · exact hv
  · simpa only [Diode.sharp, if_neg hv] using h
theorem Bjt.sharp_valid {w : Bool} {q : Bjt} (h : (q.sharp w).Valid) : q.Valid := by
  by_cases hv : q.Valid
  · exact hv
  · have hn : ¬ (q.Valid ∧ q.betaMax * q.leak ≤ q.leakC) := fun h => hv h.1
    simpa only [Bjt.sharp, if_neg hn] using h
theorem Mosfet.sharp_valid {w : Bool} {m : Mosfet} (h : (m.sharp w).Valid) : m.Valid := by
  by_cases hv : m.Valid
  · exact hv
  · simpa only [Mosfet.sharp, if_neg hv] using h

theorem Chain.sharp_powerB {w : Bool} : ∀ {C : Chain Itv}, (C.sharp w).all Stage.powerB = true →
    C.all Stage.powerB = true
  | [], _ => rfl
  | S :: C, h => by
    simp only [Chain.sharp, List.map_cons, List.all_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, sharp_powerB h.2⟩
    replace h := h.1
    cases S <;> simp only [Stage.sharp, Stage.powerB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    case seriesD | shuntD => exact Diode.sharp_valid h
    case follower => exact Bjt.sharp_valid h
    case npnInv => exact ⟨Bjt.sharp_valid h.1, h.2⟩
    case nmosInv => exact ⟨Mosfet.sharp_valid h.1, h.2⟩
    all_goals exact h

/-- A sharp device has the ratings of the original. -/
theorem Chain.sharp_stresses {w : Bool} : ∀ (C : Chain Itv) (L : Ratings) (ps : List (List Probe)),
    (C.sharp w).stresses L ps = C.stresses L ps
  | [], _, _ => rfl
  | S :: C, [], _ => rfl
  | S :: C, _ :: _, [] => rfl
  | S :: C, m :: L, p :: ps => by
    simp only [Chain.sharp, List.map_cons, Chain.stresses]
    rw [show Chain.stresses (List.map (Stage.sharp w) C) L ps = Chain.stresses C L ps from
      sharp_stresses C L ps]
    congr 1
    -- at most eight probes per stage
    rcases p with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      cases S <;> cases m <;> rfl

/-- Every possible outcome at one point (source, supply, load) of a mode is unacceptable. -/
def Mode.badAt (m : Mode) (C : Chain Itv) (L : Ratings) (k E Z vcc J : Rat) : Bool :=
  match C.outcomes (.pt E) (.pt Z) (.pt vcc) (.pt J) with
  | some Rs => Rs.all fun R => !optB m.vout (fun x => !R.v.disj x.itv) ||
      !optB m.iin (fun x => !R.source.disjB x.itv) || (C.stresses L R.ps.tail).any (·.overB k)
  | none => false

def Mode.rejectsAt (m : Mode) (C : Chain Itv) (L : Ratings) (k E Z vcc J : Rat) : Bool :=
  m.badAt C L k E Z vcc J || !C.linear && [true, false].any fun w =>
    let K := C.sharp w
    K.all Stage.powerB && K.liveB (.pt E) (.pt Z) (.pt vcc) J && m.badAt K L k E Z vcc J

/-- Refute a sketch from enclosures of its tolerance corners and the greatest ratings of its parts. -/
def refutePower (C : Bool → Chain Itv) (L : Ratings) (S : PowerSpec) : Bool :=
  S.modes.any fun m =>
    let j := if m.load.lo.si = m.load.hi.si then [m.load.lo.si] else [m.load.lo.si, m.load.hi.si]
    j.any fun J =>
      m.rejectsAt (C true) L S.maxStress m.source.lo.si m.sourceZ.hi.si m.supply.lo.si J ||
      m.rejectsAt (C false) L S.maxStress m.source.hi.si m.sourceZ.lo.si m.supply.hi.si J ||
      m.rejectsAt (C false) L S.maxStress m.source.lo.si m.sourceZ.lo.si m.supply.lo.si J ||
      m.rejectsAt (C true) L S.maxStress m.source.hi.si m.sourceZ.hi.si m.supply.hi.si J

/-- What a solution with trace `t` must satisfy. -/
def Mode.Good (m : Mode) (c : Circuit) (k I1 V2 : Rat) (t : Trace) : Prop :=
  (∀ x, m.vout = some x → V2 ∈ x.itv) ∧ (∀ x, m.iin = some x → I1 ∈ x.itv) ∧
    ∀ u ∈ c.uses t, u.Within k

theorem Mode.badAt_sound {m : Mode} {r : Chain Rat} {C : Chain Itv} {L : Ratings} {k : Rat}
    (hC : r.Rel (fun x (I : Itv) => x ∈ I) C) {E Z vcc J : Rat} (h1 : 0 ≤ E) (h2 : 0 ≤ Z)
    (h3 : 0 ≤ vcc) (h4 : 0 ≤ J) (h : m.badAt C L k E Z vcc J = true) {V1 I1 V2 : Rat} {t : Trace}
    (hV : 0 ≤ V2) (hs : V1 = E - Z * I1) (ht : r.obs (.dc ⟨0, vcc⟩) V1 I1 V2 J t) {c : Circuit}
    (judge : C.all Stage.powerB = true → ∀ {ps : List (List Probe)}, Fits V2 J ps t →
      Judges k (L = c.ratings) (C.stresses L ps) (c.uses t)) : ¬ m.Good c k I1 V2 t := by
  rintro ⟨s1, s2, s3⟩
  simp only [Mode.badAt] at h
  split at h
  · rename_i Rs hRs
    obtain ⟨R, hR, a, b, hf⟩ := Chain.outcomes_sound hC hRs (Itv.mem_pt E) (Itv.mem_pt Z)
      (Itv.mem_pt vcc) h1 h2 h3 h4 hs ht hV (Itv.mem_pt J)
    have := List.all_eq_true.1 h R hR
    simp only [Bool.or_eq_true] at this
    rcases this with (this | this) | this
    · obtain ⟨x, hx, hxd⟩ := not_optB this
      exact Itv.disj_sound hxd a (s1 x hx)
    · obtain ⟨x, hx, hxd⟩ := not_optB this
      exact Win.disjB_sound hxd b (s2 x hx)
    · obtain ⟨s, hs, hover⟩ := List.any_eq_true.1 this
      obtain ⟨ys, a, -, b⟩ := judge (Chain.outcomes_powerB hRs) hf
      obtain ⟨y, hy1, hy2⟩ := a.zip_mem (b s3) s hs
      exact Stress.overB_sound hover hy1 hy2
  · simp at h

theorem Mode.rejectsAt_sound {c : Circuit} {S : PowerSpec} {m : Mode} (hm : m ∈ S.modes)
    {r : Chain Rat} (hr : c.Realizes r) {C : Chain Itv} (hC : r.Rel (fun x (I : Itv) => x ∈ I) C)
    {L : Ratings} (hL : c.Rel Part.Under L)
    {E Z vcc J : Rat} (hE : E ∈ m.source.itv) (hZ : Z ∈ m.sourceZ.itv) (hv : vcc ∈ m.supply.itv)
    (hJ : J ∈ m.load.itv) (h : m.rejectsAt C L S.maxStress E Z vcc J = true) : ¬ PowerMeets c S := by
  intro M
  obtain ⟨⟨w1, -⟩, ⟨w2, -⟩, ⟨w3, -⟩, ⟨w4, -⟩, -⟩ := M.wf m hm
  have h1 := Rat.le_trans w1 hE.1
  have h2 := Rat.le_trans w2 hZ.1
  have h3 := Rat.le_trans w3 hv.1
  have h4 := Rat.le_trans w4 hJ.1
  have ok := M.ok m hm r hr E hE Z hZ vcc hv
  have hk := Rat.le_of_lt M.stress.1
  have hin := Circuit.Realizes.itvs hr
  have hpb := Circuit.itvs_powerB M.valid
  -- every solution is good
  have good : ∀ {V1 I1 V2 : Rat} {t : Trace}, V1 = E - Z * I1 → r.obs (.dc ⟨0, vcc⟩) V1 I1 V2 J t →
      0 ≤ V2 → m.Good c S.maxStress I1 V2 t := by
    intro V1 I1 V2 t hs ht hV
    obtain ⟨a, b⟩ := ok.safe V1 I1 V2 J
      ⟨hs, (compile_correct _ _ _ _ _ _).2 (Chain.den_iff_obs.2 ⟨t, ht⟩)⟩ hV hJ
    exact ⟨a, b, fun u hu => ok.rated V1 I1 V2 J u hs ((hasUse_correct _ _ _ _ hr _ _ _ _ _).2
      ((Chain.hasUse_iff hr hin hpb).2 ⟨t, ht, hu⟩)) hV hJ⟩
  simp only [Mode.rejectsAt, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, w, -, ⟨p, l⟩, h⟩
  · obtain ⟨V1, I1, V2, hV, hs, hb⟩ := ok.live J hJ
    obtain ⟨t, ht⟩ := Chain.den_iff_obs.1 ((compile_correct _ _ _ _ _ _).1 hb)
    exact Mode.badAt_sound hC h1 h2 h3 h4 h hV hs ht
      (fun hp => Chain.stresses_judge hk hr hC hp hL ht) (good hs ht hV)
  · have hK := Chain.sharp_rel (w := w) hC
    obtain ⟨V1, I1, V2, hV, hs, hb⟩ := Chain.liveB_sound hK p l (Itv.mem_pt E) (Itv.mem_pt Z)
      (Itv.mem_pt vcc) h2 h3 h4 Rat.le_refl
    obtain ⟨t, ht⟩ := Chain.den_iff_obs.1 ((compile_correct _ _ _ _ _ _).1 hb)
    have ht' := Chain.sharp_obs ht
    exact Mode.badAt_sound hK h1 h2 h3 h4 h hV hs ht (fun _ _ hf => by
      rw [Chain.sharp_stresses]
      exact Chain.stresses_judge hk hr hC (Chain.sharp_powerB p) hL ht' hf) (good hs ht' hV)

end ElectroLean

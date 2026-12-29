import ElectroLean.Export
import ElectroLean.PowerSynth
import ElectroLean.LinearRatings
import ElectroLean.Violation
import Lean
/-!
# `by synth`

Runs the synthesizer at elaboration time and leaves a circuit plus a certificate that the Lean
*kernel* re-checks by evaluating `check`. Neither the search nor this file is trusted.
-/
namespace ElectroLean

instance : ToString (Impl S) := ⟨fun c => Circuit.describe c.1⟩
instance : Repr (Impl S) := ⟨fun c _ => Circuit.describe c.1⟩
instance : ToString (PowerImpl S) := ⟨fun c => Circuit.describe c.1⟩
instance : Repr (PowerImpl S) := ⟨fun c _ => Circuit.describe c.1⟩
instance : ToString (RatedImpl S) := ⟨fun c => Circuit.describe c.1⟩
instance : Repr (RatedImpl S) := ⟨fun c _ => Circuit.describe c.1⟩

/-- The regions inferred for `c` in every mode of `S`, one line each. -/
def Circuit.regionsIn (c : Circuit) (S : PowerSpec) : String :=
  let win (w : Win) (u : String) := s!"[{siPrefix w.lo}{u}, {match w.hi with
    | some h => siPrefix h ++ u | none => "∞"}]"
  "\n".intercalate <| S.modes.map fun m =>
    let body := match Chain.outcomes c.itvs m.source.itv m.sourceZ.itv m.supply.itv m.load.itv with
      | none => "ill-typed"
      | some [] => "no operating point"
      | some Rs => " ∪ ".intercalate <| Rs.map fun (R : Region) =>
          s!"vout ∈ [{siPrefix R.v.lo}V, {siPrefix R.v.hi}V], iin ∈ {win R.source "A"}"
    s!"{m.name}: {body}"

/-- What the type checker infers for `c` when driven by `S`'s source, with `S`'s load. -/
def Circuit.typeIn (c : Circuit) (S : Spec) : String :=
  let T := Chain.infer (Chain.close c.itvs S.loadI) (.source S.srcZ)
  let show' (I : Itv) (u : String) := s!"[{siPrefix I.lo}{u}, {siPrefix I.hi}{u}]"
  s!"gain ∈ {show' T.gain ""}, vout ∈ {show' (T.gain.mul S.srcV) "V"}, zout ∈ {show' T.zout "Ω"}"

open Lean Meta Elab Tactic

instance : ToExpr Rat where
  toTypeExpr := .const ``Rat []
  toExpr q :=
    -- `mkRat n d`, which the kernel evaluates quickly
    mkApp2 (.const ``mkRat []) (toExpr q.num) (toExpr q.den)

instance : ToExpr Part where
  toTypeExpr := .const ``Part []
  toExpr p := mkApp3 (.const ``Part.mk []) (toExpr p.nominal) (toExpr p.tol) (toExpr p.max)

instance : ToExpr Diode where
  toTypeExpr := .const ``Diode []
  toExpr d := mkAppN (.const ``Diode.mk []) (#[d.vmin, d.vmax, d.leak, d.imax, d.pMax].map toExpr)

instance : ToExpr Bjt where
  toTypeExpr := .const ``Bjt []
  toExpr q := mkAppN (.const ``Bjt.mk []) (#[q.vbeMin, q.vbeMax, q.betaMin, q.betaMax,
    q.vceSat, q.leak, q.leakC, q.ieMax, q.vceMax, q.pMax].map toExpr)

instance : ToExpr Mosfet where
  toTypeExpr := .const ``Mosfet []
  toExpr m := mkAppN (.const ``Mosfet.mk []) (#[m.vth, m.von, m.ron, m.leak, m.idMax,
    m.vgsMax, m.vdsMax, m.pMax].map toExpr)

instance [ToExpr α] : ToExpr (Stage α) where
  toTypeExpr := .app (.const ``Stage []) (toTypeExpr α)
  toExpr s :=
    let P := toTypeExpr α
    match s with
    | .series r => mkApp2 (.const ``Stage.series []) P (toExpr r)
    | .shunt r => mkApp2 (.const ``Stage.shunt []) P (toExpr r)
    | .shuntC r => mkApp2 (.const ``Stage.shuntC []) P (toExpr r)
    | .seriesC r => mkApp2 (.const ``Stage.seriesC []) P (toExpr r)
    | .seriesL r => mkApp2 (.const ``Stage.seriesL []) P (toExpr r)
    | .shuntL r => mkApp2 (.const ``Stage.shuntL []) P (toExpr r)
    | .seriesD d => mkApp2 (.const ``Stage.seriesD []) P (toExpr d)
    | .shuntD d => mkApp2 (.const ``Stage.shuntD []) P (toExpr d)
    | .follower q => mkApp2 (.const ``Stage.follower []) P (toExpr q)
    | .npnInv q r => mkApp3 (.const ``Stage.npnInv []) P (toExpr q) (toExpr r)
    | .nmosInv m r => mkApp3 (.const ``Stage.nmosInv []) P (toExpr m) (toExpr r)
    | .buffer => .app (.const ``Stage.buffer []) P
    | .noninv a b => mkApp3 (.const ``Stage.noninv []) P (toExpr a) (toExpr b)
    | .inv a b => mkApp3 (.const ``Stage.inv []) P (toExpr a) (toExpr b)

instance : ToExpr Violation where
  toTypeExpr := .const ``Violation []
  toExpr v := mkApp4 (.const ``Violation.mk []) (toExpr (v.values : List (Stage Rat))) (toExpr v.load)
    (toExpr v.sourceZ) (toExpr v.ω)

/-- Render a circuit as Lean source. -/
def Circuit.source (c : Circuit) : String :=
  let q (r : Rat) := if r.den == 1 then toString r.num else s!"{r.num}/{r.den}"
  let tuple (xs : List Rat) := "⟨" ++ ", ".intercalate (xs.map q) ++ "⟩"
  let p (r : Part) := s!"⟨{q r.nominal}, {q r.tol}, {match r.max with | some w => s!"some ({q w})" | none => "none"}⟩"
  let dio (d : Diode) := tuple [d.vmin, d.vmax, d.leak, d.imax, d.pMax]
  let bjt (t : Bjt) :=
    tuple [t.vbeMin, t.vbeMax, t.betaMin, t.betaMax, t.vceSat, t.leak, t.leakC, t.ieMax,
      t.vceMax, t.pMax]
  let mos (m : Mosfet) := tuple [m.vth, m.von, m.ron, m.leak, m.idMax, m.vgsMax, m.vdsMax, m.pMax]
  "[" ++ ", ".intercalate (c.map fun
    | .series r => s!".series {p r}"
    | .shunt r => s!".shunt {p r}"
    | .shuntC r => s!".shuntC {p r}"
    | .seriesC r => s!".seriesC {p r}"
    | .seriesL r => s!".seriesL {p r}"
    | .shuntL r => s!".shuntL {p r}"
    | .seriesD d => s!".seriesD {dio d}"
    | .shuntD d => s!".shuntD {dio d}"
    | .follower t => s!".follower {bjt t}"
    | .npnInv t r => s!".npnInv {bjt t} {p r}"
    | .nmosInv m r => s!".nmosInv {mos m} {p r}"
    | .buffer => ".buffer"
    | .noninv a b => s!".noninv {p a} {p b}"
    | .inv a b => s!".inv {p a} {p b}") ++ "]"

unsafe def evalReportImpl (e : Expr) : MetaM Report := evalExpr Report (.const ``Report []) e
@[implemented_by evalReportImpl]
opaque evalReport (e : Expr) : MetaM Report

declare_syntax_cat synthOpt
syntax (name := optKit) atomic("(" &"kit" " := ") term ")" : synthOpt
syntax (name := optSize) atomic("(" &"size" " := ") num ")" : synthOpt
syntax (name := optBudget) atomic("(" &"budget" " := ") num ")" : synthOpt
syntax (name := optLadder) atomic("(" &"ladder" " := ") num ")" : synthOpt

/-- `by synth` proves `Impl S` by finding a circuit of type `S`.

Options: `(kit := Kit.precision)`, `(size := 5)` stages, `(budget := 10000)` nodes per topology.
`(ladder := 7)` looks for an LC ladder with at most seven elements instead, with a search and a type
checker made for filters whose masks leave little room: use it with `Kit.reactive`. -/
syntax (name := synthTac) "synth" (ppSpace synthOpt)* : tactic

/-- Like `synth`, but also reports the circuit and suggests a term that pins it in the source. -/
syntax (name := synthTac?) "synth?" (ppSpace synthOpt)* : tactic

/-- One of the type systems, as seen by the tactic. -/
structure System where
  impl : Name
  kitTy : Name
  kit : Name
  synthesize : Name
  check : Name
  sound : Name
  meets : Name

def systems : List System := [
  ⟨``Impl, ``Kit, ``Kit.standard, ``synthesize, ``check, ``check_sound, ``Meets⟩,
  ⟨``PowerImpl, ``PowerKit, ``PowerKit.standard, ``synthesizePower, ``checkPower, ``checkPower_sound,
    ``PowerMeets⟩,
  ⟨``RatedImpl, ``Kit, ``Kit.crossover, ``synthesizeRated, ``checkRated, ``checkRated_sound,
    ``RatedMeets⟩]

/-- Linear specifications again, for ladder filters. -/
def ladderSystem : System :=
  ⟨``Impl, ``Kit, ``Kit.reactive, ``synthesizeLadder, ``checkTight, ``checkTight_sound, ``Meets⟩

def findSystem (ty : Expr) : Option (System × Expr) :=
  systems.findSome? fun s => if ty.isAppOfArity s.impl 1 then some (s, ty.appArg!) else none

def runSynth (stx : Syntax) (opts : Array Syntax) (report : Bool) : TacticM Unit :=
    withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let ty ← if (findSystem ty).isSome then pure ty else whnfCore ty
  let some (sys, S) := findSystem ty
    | throwError "`synth` expects a goal of the form `Impl S`, `RatedImpl S` or `PowerImpl S`, got{indentExpr ty}"
  let ladder := opts.find? (·.isOfKind ``optLadder)
  if ladder.isSome && sys.impl != ``Impl then throwError "`ladder` is for goals of the form `Impl S`"
  let sys := if ladder.isSome then ladderSystem else sys
  if S.hasFVar || S.hasMVar then throwError "`synth` needs a closed specification, got{indentExpr S}"
  let mut kit := mkConst sys.kit
  let mut size := 4
  let mut budget := 4000
  for o in opts do
    -- children: "(" keyword ":=" value ")"
    if o.isOfKind ``optKit then
      kit ← instantiateMVars (← elabTermEnsuringType o[3] (mkConst sys.kitTy))
    else if o.isOfKind ``optSize || o.isOfKind ``optLadder then size := o[3].toNat
    else budget := o[3].toNat
  -- the search has a budget of its own, so it does not count as elaboration effort
  let beats ← IO.getNumHeartbeats
  let r ← evalReport (mkApp4 (mkConst sys.synthesize) kit S (toExpr size) (toExpr budget))
  IO.setNumHeartbeats beats
  match r.outcome with
  | .found c =>
    let ce := toExpr (c : List (Stage Part))
    let chk ← mkEq (mkApp2 (mkConst sys.check) ce S) (mkConst ``true)
    let pf ← mkFreshExprMVar chk
    let gs ← Tactic.run pf.mvarId! (evalTactic (← `(tactic| decide +kernel)))
    unless gs.isEmpty do throwError "synth: the kernel rejected the certificate"
    let pf ← instantiateMVars pf
    let meets := mkApp3 (mkConst sys.sound) ce S pf
    let motive := .lam `c (mkConst ``Circuit) (mkApp2 (mkConst sys.meets) (.bvar 0) S) .default
    let val := mkApp4 (mkConst ``Subtype.mk [1]) (mkConst ``Circuit) motive ce meets
    goal.assign val
    if report then
      logInfoAt stx m!"{c.describe}\n({r.sketches} sketches, {r.nodes} nodes)"
      let sugg := s!"exact ⟨{Circuit.source c}, {sys.sound.replacePrefix `ElectroLean .anonymous
        } (by decide +kernel)⟩"
      TryThis.addSuggestion stx { suggestion := .string sugg }
  | .empty => throwError "no circuit with at most {size} stages from this kit has type{indentExpr S
      }\nEvery non-redundant sketch was refuted ({r.sketches} sketches, {r.nodes} nodes)."
  | .unknown => throwError "no circuit found with at most {size} stages ({r.sketches} sketches, {
      r.nodes} nodes).\nSome candidates were neither accepted nor refuted: try a larger `budget`, {
      ""}a larger `size` or a kit with tighter tolerances."

elab_rules : tactic
  | `(tactic| synth $opts*) => do runSynth (← getRef) (opts.map (·.raw)) false
  | `(tactic| synth? $opts*) => do runSynth (← getRef) (opts.map (·.raw)) true

/-- Proves `∀ c, c.length ≤ n → c.Uses kit → ¬ Meets c S` (or its nonlinear version) by exhaustive refutation, replayed in the
kernel. Practical for small `n` and small kits. -/
macro "synth_refute" : tactic =>
  `(tactic| first
    | exact refuteAll_sound (budget := 100000) (by decide +kernel)
    | exact refuteAllPower_sound (budget := 100000) (by decide +kernel))

unsafe def evalViolationImpl (e : Expr) : MetaM (Option Violation) :=
  evalExpr (Option Violation) (mkApp (.const ``Option [0]) (.const ``Violation [])) e
@[implemented_by evalViolationImpl]
opaque evalViolation (e : Expr) : MetaM (Option Violation)

/-- Proves `¬ Meets c S` by finding component values within tolerance, a source, a load and a
frequency for which `c` breaks a mask of `S`. The kernel checks the example. -/
elab "refute_design" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some m := ty.not? | throwError "`refute_design` expects a goal of the form `¬ Meets c S`"
  let some (c, S) := m.app2? ``Meets
    | throwError "`refute_design` expects a goal of the form `¬ Meets c S`"
  match ← evalViolation (mkApp2 (mkConst ``findViolation) c S) with
  | none => throwError "no violation found at the corners of the tolerance box"
  | some v =>
    let v := toExpr v
    let pf ← mkFreshExprMVar (← mkEq (mkApp3 (mkConst ``violates) c S v) (mkConst ``true))
    let gs ← Tactic.run pf.mvarId! (evalTactic (← `(tactic| decide +kernel)))
    unless gs.isEmpty do throwError "refute_design: the kernel rejected the example"
    goal.assign (mkApp4 (mkConst ``violates_sound) c S v (← instantiateMVars pf))

end ElectroLean

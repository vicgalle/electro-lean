import Examples.Adversarial

/-! Run with `lake env lean --run scripts/Adversarial.lean` after `lake build`.
Search directly over circuits, including ones the synthesizer's heuristics skip.
The checker and the two example specifications are unchanged. -/
open ElectroLean Examples Examples.Adversarial

namespace Indicator

/-- Zero, one or two stages driving exactly one red LED. -/
def candidates : List Circuit :=
  let stages : List (Stage Part) := [.seriesD .signal, .shuntD .signal, .follower .generic] ++
    PowerKit.standard.coarse.resistors.flatMap fun r =>
      [.series r, .shunt r, .npnInv .generic r, .nmosInv .logic r]
  let led : Circuit := [.shuntD .redLed]
  let pairs := stages.map (· :: led)
  [led] ++ pairs ++ stages.flatMap fun s => pairs.map (s :: ·)

/-- The last stage is the LED. Require an actual zero upper bound on its current
in every region, never counting a missing result as zero. -/
def dark (c : Circuit) : Bool :=
  c.getLast? == some (.shuntD .redLed) && ledOnPin.modes.all fun m =>
    match c.itvs.outcomes m.source.itv m.sourceZ.itv m.supply.itv m.load.itv with
    | none | some [] => false
    | some rs => rs.all fun r =>
      match r.ps.tail.getLast? with
      | some [_, i] => i.w.hi == some 0
      | _ => false

def run : IO Unit := do
  let passed := candidates.filter (checkPower · ledOnPin)
  let hits := passed.filter dark
  IO.println s!"LED — {candidates.length} candidates, {passed.length} accepted, {hits.length} dark"
  unless hits.contains darkLed do throw (IO.userError "Missing the proved LED witness")
  IO.println s!"Of these, { (hits.filter (checkPower · ledWithFloor)).length } pass the voltage floor"
  IO.println darkLed.describe
  IO.println (darkLed.regionsIn ledOnPin)
  IO.println (darkLed.stressIn ledOnPin)

end Indicator

namespace Sensor

/-- Keep the synthesized amplifier, vary the two filter stages over the E6 shelf. -/
def candidates : List Circuit :=
  let k := Kit.standard.withInductors
  match sensorFrontEndImpl.1 with
  | [] => []
  | amp :: _ => (k.l0 :: k.ls).flatMap fun l =>
    (k.c0 :: k.cs).map fun c => [amp, .seriesL l, .shuntC c]

/-- At fixed ω in the unspecified gap, solve for C, then check tolerance membership
and the actual transfer denominator using the library's exact arithmetic. -/
def poleAt (ω : Rat) (c : Circuit) : Bool :=
  match c with
  | [a, .seriesL l, .shuntC _] =>
    let r : Chain Rat := [a.map Part.nominal, .seriesL l.nominal, .shuntC (1 / (ω^2 * l.nominal))]
    decide (c.Realizes r) && r.atten ω 0 == 0
  | _ => false

def run : IO Unit := do
  let passed := candidates.filter (check · sensorFrontEnd)
  let hits := passed.filter (poleAt 10000)
  IO.println s!"Sensor — {candidates.length} candidates, {passed.length} accepted, {hits.length} poles at 10000 rad/s"
  unless hits.contains resonant do throw (IO.userError "Missing the proved LC witness")
  IO.println s!"Of these, { (hits.filter (check · sensorWithCeiling)).length } pass the gain ceiling"
  for c in hits do IO.println c.describe

end Sensor

/-- Separate validation probe. Unlike the two searches, this changes the spec.
Report the behavior without requiring that a future checker accept the bad range. -/
def malformedMask : Spec where
  source := q[0 V .. 1 V]
  bands := [⟨q[10 Hz .. 1 kHz], q[0 x .. -1 x]⟩]

def main : IO Unit := do
  Indicator.run
  Sensor.run
  IO.println s!"Validation — wire accepted for gain [0, -1]? {check [] malformedMask}"

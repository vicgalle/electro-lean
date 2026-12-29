import Examples.Basics
import Examples.SignalChain
import Examples.Filters
import Examples.Modular
import Examples.Impossible
import Examples.Errors
import Examples.Power
import Examples.PowerCrossover
import Examples.Ratings
import Examples.Flagship
/-! Writes `out/random.json` (random circuits with Lean's exact predictions) and `out/designs.json`
(synthesized designs with their specifications) and `out/power.json` (the same for diodes and
transistors) for `scripts/crosscheck.py`.
Run with `lake lean scripts/Export.lean`. -/
open ElectroLean Lean

/-- Exact, as a fraction: printing a `Float` keeps only six decimals. -/
def num (q : Rat) : Json := s!"{q.num}/{q.den}"
def itv (I : Itv) : Json := .arr #[num I.lo, num I.hi]
def opt (o : Option α) (f : α → Json) : Json := match o with | some x => f x | none => .null

/-! ### Random circuits -/
abbrev Gen := StateM Nat
def next (n : Nat) : Gen Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((s / 2 ^ 33) % n, s)
def value (e : Int) (decades : Nat) : Gen Part := do
  return ⟨(100 + (← next 900) : Nat) / 100 * (10 : Rat) ^ (e + ((← next decades : Nat) : Int)), 0, none⟩
def stage : Gen (Stage Part) := do
  match ← next 9 with
  | 0 => return .series (← value 2 4)
  | 1 => return .shunt (← value 2 4)
  | 2 => return .shuntC (← value (-10) 4)
  | 3 => return .buffer
  | 5 => return .seriesC (← value (-10) 4)
  | 6 => return .seriesL (← value (-6) 4)
  | 7 => return .shuntL (← value (-6) 4)
  | 4 => return .noninv (← value 2 4) (← value 2 4)
  | _ => return .inv (← value 2 4) (← value 2 4)
def circuit : Gen Circuit := do
  let n ← next 7
  (List.range (n + 1)).mapM fun _ => stage

/-- `none` if the circuit has a floating node or shorts an ideal source at DC. -/
def randomCase : Gen (Option Json) := do
  let c ← circuit
  let zs ← (do if (← next 3) = 0 then return 0 else return (← value 0 4).nominal : Gen Rat)
  let load ← (do if (← next 2) = 0 then return none else return some (← value 1 4).nominal :
    Gen (Option Rat))
  let r : Chain Rat := Chain.close (c.map (Stage.map Part.nominal)) load
  let t := Chain.thev r (.source zs)
  let ok := Chain.wpB (r.map (Stage.map Itv.pt)) (.source (.pt zs)) && t.a != 0
  let ws ← (List.range 4).mapM fun (d : Nat) => return (← value ((d : Int) + 1) 1).nominal
  if !ok then return none
  return some <| .mkObj [("deck", c.spice), ("zs", num zs), ("load", opt load num),
    ("g", num t.gain), ("z", num t.zout),
    ("gin", if Chain.ginB r then num (Chain.gin r) else .null),
    ("ac", .arr (ws.map fun w => .arr #[num w, num (Chain.atten r w zs)]).toArray)]

def randomCases : Gen (List Json) := do
  return (← (List.range 800).mapM fun _ => randomCase).filterMap id

/-! ### Designs -/
/-- `maxStress` is the greatest allowed fraction of each part's ratings; without it they are not checked. -/
def design (name : String) (c : Circuit) (S : Spec) (maxStress : Option Rat := none)
    (accepted : Bool := check c S) (drives : List Drive := []) : Json :=
  .mkObj [("name", name), ("accepted", accepted), ("deck", c.spice name), ("maxStress", opt maxStress num),
    ("drives", .arr (drives.map fun d =>
      .mkObj [("freq", itv d.freq.itv), ("amplitude", num d.amplitude.si)]).toArray),
    ("source", itv S.srcV), ("sourceZ", itv S.srcZ),
    ("load", opt S.loadI itv),
    ("rails", opt S.supply fun x => itv x.itv),
    ("gain", opt S.gain fun x => itv x.itv), ("vout", opt S.vout fun x => itv x.itv),
    ("zoutMax", opt S.zoutMax fun x => num x.si), ("zinMin", opt S.zinMin fun x => num x.si),
    ("bands", .arr (S.bands.map fun b =>
      .mkObj [("freq", itv b.freq.itv), ("gain", itv b.gain.itv)]).toArray)]

def rated (name : String) (c : Circuit) (S : RatedSpec) : Json :=
  design name c S.toSpec (some S.maxStress) (checkRated c S) S.drives

open Examples in
def designs : List Json := [
  design "ref33" ref33Impl.1 ref33,
  design "inv10" inv10Impl.1 inv10,
  design "inv10HighZ" inv10HighZImpl.1 inv10HighZ,
  design "sensorFrontEnd" sensorFrontEndImpl.1 sensorFrontEnd,
  design "steepLowPass" steepLowPassImpl.1 steepLowPass,
  design "block2" block2.1 stage2,
  design "accurate33" accurate33Impl.1 accurate33,
  design "acCoupling" acCouplingImpl.1 acCoupling,
  design "woofer" wooferImpl.1 woofer,
  design "tweeter" tweeterImpl.1 tweeter,
  design "voicePreamp" voicePreampImpl.1 voicePreamp,
  design "flagship" flagshipImpl.1 flagship none (checkTight flagshipImpl.1 flagship),
  design "flagship-lossy" lossyImpl.1 lossy none (checkTight lossyImpl.1 lossy),
  design "highPass" highPassImpl.1 highPass none (checkTight highPassImpl.1 highPass),
  rated "powerWoofer" powerWooferImpl.1 powerWoofer,
  rated "powerTweeter" powerTweeterImpl.1 powerTweeter,
  rated "paddedTweeter" paddedTweeterImpl.1 paddedTweeter,
  rated "twoAmps" twoAmps ratedAmp,
  rated "in-band-drive" (textbook 5) inBandOnly,
  -- negative controls: rejected by the checker, and the simulator must agree
  design "bad-chebyshev" chebyshev flagship none (checkTight chebyshev flagship),
  rated "bad-small-core" (textbook 3.2) powerWoofer,
  rated "bad-resonance" (textbook 5) powerWoofer,
  design "bad-tolerance" (nominallyFine (5/100)) out33,
  design "bad-loading" [.inv ⟨1000, 1/100, none⟩ ⟨10000, 1/100, none⟩] inv10,
  design "bad-filter" [.noninv ⟨360000, 1/100, none⟩ ⟨11000, 1/100, none⟩, .series ⟨910, 1/100, none⟩,
    .shuntC ⟨1/10000000, 5/100, none⟩] sensorFrontEnd]

/-! ### Diodes and transistors -/
def power (name : String) (c : Circuit) (S : PowerSpec) : Json :=
  .mkObj [("name", name), ("accepted", checkPower c S), ("deck", c.spice name),
    ("maxStress", num S.maxStress),
    ("modes", .arr (S.modes.map fun m => .mkObj [("name", m.name), ("source", itv m.source.itv),
      ("sourceZ", itv m.sourceZ.itv), ("supply", itv m.supply.itv), ("load", itv m.load.itv),
      ("vout", opt m.vout fun x => itv x.itv), ("iin", opt m.iin fun x => itv x.itv)]).toArray)]

open Examples in
def powerDesigns : List Json := [
  power "ledOnPin" ledOnPinImpl.1 ledOnPin,
  power "sensorSupply" sensorSupplyImpl.1 sensorSupply,
  power "radioSupply" radioSupplyImpl.1 radioSupply,
  power "npnInverter" npnInverter.1 inverter,
  power "nmosInverter" nmosInverter.1 inverter,
  power "levelShifter" levelShifterImpl.1 levelShifter,
  power "protectedInput" protectedInputImpl.1 protectedInput,
  power "deratedSupply" deratedImpl.1 derated,
  power "carSupply" carSupplyImpl.1 carSupply,
  power "carRadio" carRadioImpl.1 carRadio,
  -- negative controls: these work, but burn a part
  power "burns-transistor" (radioWith .generic) radioSupply,
  power "burns-resistor" (tightSupply (1/4)) sensorSupply,
  power "burns-at-24V" sensorSupplyImpl.1 carSupply,
  -- and these do not work
  power "bad-beta" typicalBeta inverter,
  power "bad-white-led" [.series ⟨100, 1/100, some (1/4)⟩, .shuntD .whiteLed] ledOnPin,
  power "bad-zener-overload" [.series ⟨470, 1/100, some (1/4)⟩, .shuntD .zener5v1]
    { modes := sensorSupply.modes.map fun m => { m with load := q[0 A .. 20 mA] } }]

#eval show IO Unit from do
  IO.FS.createDirAll "out"
  IO.FS.writeFile "out/random.json" (Json.arr ((randomCases 20261229).1).toArray).compress
  IO.FS.writeFile "out/designs.json" (Json.arr designs.toArray).compress
  IO.FS.writeFile "out/power.json" (Json.arr powerDesigns.toArray).compress
  IO.println "wrote out/random.json, out/designs.json and out/power.json"

import ElectroLean.Export
import ElectroLean.Power
/-! # Worst-case stress on every part, for reading (display only, not verified) -/
namespace ElectroLean

def Quantity.unit : Quantity → String
  | .power => "W" | .voltage | .gate => "V" | .current => "A"

/-- Worst case, rating and the share of the rating used; `!` marks what the checker rejects. -/
def Stress.describe (k : Rat) (s : Stress) : String :=
  let u := s.what.unit
  let name := if s.what = .gate then "gate " else ""
  let worst := match s.w.hi with | some h => siPrefix h ++ u | none => "unbounded"
  let of' := match s.max, s.w.hi with
    | some m, some h => s!" of {siPrefix m}{u}" ++
        (if 0 < m then s!" ({(h / m * 100).ceil}%)" else "")
    | some m, none => s!" of {siPrefix m}{u}"
    | none, _ => ", not rated"
  s!"{name}{worst}{of'}{if s.okB k then "" else " !"}"

/-- The worse of two bounds for the same quantity. -/
def Stress.worse (s t : Stress) : Stress := match s.w.hi, t.w.hi with
  | some h, some k => if h ≤ k then t else s
  | none, _ => s
  | _, none => t

/-- Stresses stage by stage, each the worst over all regions. -/
def Chain.worstStresses (C : Chain Itv) (L : Ratings) (Rs : List Region) : List (List Stress) :=
  let table (R : Region) := (C.zip (L.zip R.ps.tail)).map fun (S, m, p) => S.stresses m p
  match Rs.map table with
  | [] => []
  | T :: Ts => Ts.foldl (List.zipWith (List.zipWith Stress.worse)) T

/-- What every part of `c` goes through in every mode of `S`, in the worst case, next to its rating.
Percentages are rounded up. The bounds are the ones the checker uses. -/
def Circuit.stressIn (c : Circuit) (S : PowerSpec) : String :=
  "\n".intercalate <| S.modes.map fun m =>
    match Chain.outcomes c.itvs m.source.itv m.sourceZ.itv m.supply.itv m.load.itv with
    | none => s!"{m.name}: ill-typed"
    | some [] => s!"{m.name}: no operating point"
    | some Rs =>
      let part (p : Stage Part × List Stress) :=
        s!"\n  {(p.1.map fun r => { r with max := none }).describe}: {", ".intercalate (p.2.map (Stress.describe S.maxStress))}"
      s!"{m.name}:{String.join ((c.zip (Chain.worstStresses c.itvs c.ratings Rs)).map part)}"

end ElectroLean

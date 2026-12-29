import ElectroLean.StressReport
import ElectroLean.LinearRatings
import ElectroLean.Devices
/-!
# Schematics (display only, not verified)

`Circuit.svg` draws the very value the theorems are about. A cascade needs no placement or routing: the
signal runs along one horizontal wire, supplies are above it and ground is below.
-/
namespace ElectroLean

/-- Something to say about a part. `hot` marks it as overloaded. -/
structure Note where
  text : String
  hot : Bool := false

namespace Draw

/-- `680uH 5.4A` becomes `680 µH 5.4 A`, with narrow no-break spaces. -/
def pretty (s : String) : String :=
  String.ofList (go false s.toList)
where go (digit : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
    let c' := if digit && c == 'u' then 'µ' else c
    let sep := digit && (c.isAlpha || c == 'Ω' || c == '%')
    (if sep then ['\u202f', c'] else [c']) ++ go c.isDigit cs

/-- Rounded up to three digits. -/
def short (x : Rat) (unit : String) : String :=
  let step (x : Rat) : Rat := Id.run do
    let mut s : Rat := 1/1000000000000
    for _ in [0:24] do if s * 1000 ≤ x then s := s * 10
    return s
  let s := step x
  pretty (siPrefix ((x / s).ceil * s) ++ unit)

/-- Estimated width of a label. -/
def width (s : String) (note := false) : Int := (s.length * (if note then 62 else 73) + 9) / 10

structure State where
  x : Int
  /-- Where the text below and above the wire ends. -/
  below : Int := 0
  above : Int := 0
  /-- Extent above and below the wire. -/
  up : Int := 40
  down : Int := 40
  out : Array String := #[]
abbrev M := StateM State

def emit (s : String) : M Unit := modify fun t => { t with out := t.out.push s }
def reach (up down : Int) : M Unit := modify fun t => { t with up := max t.up up, down := max t.down down }
def wire (d : String) : M Unit := emit s!"<path class=\"w\" d=\"{d}\"/>"
def dot (x y : Int) : M Unit := emit s!"<circle class=\"d\" cx=\"{x}\" cy=\"{y}\" r=\"3\"/>"

/-- Move along the signal wire. -/
def go (x : Int) : M Unit := do
  wire s!"M{(← get).x} 0H{x}"
  modify ({ · with x })

/-- A symbol that points right, turned by `turn` degrees. -/
def symbol (x y : Int) (d : String) (turn : Int := 0) (hot := false) : M Unit := do
  if hot then emit s!"<circle class=\"glow\" cx=\"{x}\" cy=\"{y}\" r=\"30\"/>"
  let r := if turn = 0 then "" else s!" rotate({turn})"
  emit s!"<path class=\"p{if hot then " hot" else ""}\" transform=\"translate({x} {y}){r}\" d=\"{d}\"/>"

def text (x y : Int) (anchor cls s : String) : M Unit :=
  emit s!"<text class=\"{cls}\" x=\"{x}\" y=\"{y}\" text-anchor=\"{anchor}\">{s}</text>"
def noteText (x y : Int) (anchor : String) (n : Note) : M Unit :=
  text x y anchor (if n.hot then "n hot" else "n") n.text

def widest (s : String) : Option Note → Int
  | some n => max (width s) (width n.text true)
  | none => width s

def resistor := "M-21 0L-17.5-7L-10.5 7L-3.5-7L3.5 7L10.5-7L17.5 7L21 0"
def capacitor := "M-21 0H-4M4 0H21M-4-11V11M4-11V11"
def inductor := "M-21 0a5.25 5.25 0 0 1 10.5 0a5.25 5.25 0 0 1 10.5 0a5.25 5.25 0 0 1 10.5 0a5.25 5.25 0 0 1 10.5 0"
def diode := "M-21 0H-8M8 0H21M-8-8L8 0L-8 8ZM8-9V9"
def zener := "M-21 0H-8M8 0H21M-8-8L8 0L-8 8ZM3-12L8-9V9L13 12"
def led := diode ++ "M-4 12L-10 20M-10 20l.6-4.6M-10 20l4.2-1.9M5 12L-1 20M-1 20l.6-4.6M-1 20l4.2-1.9"
def npn := "M-22 0H-8M-8-12V12M-8-5L8-15V-26M-8 5L8 15V26M7 14.5l-6.5-.6M7 14.5l-3-5.6M20 0a20 20 0 1 1-40 0a20 20 0 1 1 40 0"
def nmos := "M-22 0H-12M-12-9V9M-6-13V-7M-6-3V3M-6 7V13M-6-10H8V-26M-6 10H8V26M-6 0H8V10M-5 0l5-3.5M-5 0l5 3.5M20 0a20 20 0 1 1-40 0a20 20 0 1 1 40 0"

def ground (x y : Int) : M Unit := do
  emit s!"<path class=\"w\" d=\"M{x-10} {y}H{x+10}M{x-6} {y+4}H{x+6}M{x-2} {y+8}H{x+2}\"/>"
  reach 0 (y + 18)
def supply (x y : Int) : M Unit := do
  emit s!"<path class=\"w\" d=\"M{x-10} {y}H{x+10}\"/>"
  text x (y - 7) "middle" "n" "supply"
  reach (-y + 28) 0

/-- A part in the signal path, labelled above. -/
def series (d label : String) (n : Option Note) : M Unit := do
  let s ← get
  let w := widest label n
  let c := max (s.x + max 34 (w / 2 + 6)) (s.above + 10 + w / 2)
  go (c - 21)
  symbol c 0 d 0 (n.any (·.hot))
  match n with
  | none => text c (-17) "middle" "v" label
  | some n => text c (-32) "middle" "v" label; noteText c (-17) "middle" n
  reach (if n.isSome then 58 else 44) 0
  modify ({ · with x := c + 21, above := c + w / 2 })
  go (c + max 34 (w / 2 + 6))

/-- A part to ground, labelled on its right. -/
def shunt (d label : String) (turn : Int) (n : Option Note) : M Unit := do
  let s ← get
  let c := max (s.x + 12) (s.below + 24)
  go c
  dot c 0
  wire s!"M{c} 0V21M{c} 63V76"
  symbol c 42 d turn (n.any (·.hot))
  text (c + 17) (if n.isSome then 40 else 47) "start" "v" label
  if let some n := n then noteText (c + 17) 55 "start" n
  ground c 76
  modify ({ · with below := c + 17 + widest label n })
  go (c + 12)

/-- Output of an amplifier: back to the signal wire at `x`. -/
def land (x : Int) : M Unit := do modify ({ · with x }); go (x + 10)

def opamp (x : Int) (plusOnTop : Bool) : M Unit := do
  symbol x 0 ("M0-14V38L44 12Z" ++ if plusOnTop then "M5 0H13M9-4V4M5 24H13" else "M5 0H13M5 24H13M9 20V28")

def transistor (d label : String) (n : Option Note) (labelY : Int) : M Int := do
  let s ← get
  let c := max (s.x + 32) (max (s.below + 6) (s.above + 28))
  go (c - 22)
  symbol c 0 d 0 (n.any (·.hot))
  text (c + 28) labelY "start" "v" label
  if let some n := n then noteText (c + 28) (labelY + 15) "start" n
  return c

inductive Look where | plain | zener | led

/-- A contract does not say what kind of diode it describes, so the ones from `Devices` are looked up. -/
def look (d : Diode) : Look × String :=
  let known : List (Diode × Look × String) := [
    (.redLed, .led, "red LED"), (.whiteLed, .led, "white LED"), (.signal, .plain, "signal diode"),
    (.rectifier, .plain, "rectifier"), (.schottky, .plain, "Schottky"), (.zener3v3, .zener, "3.3V Zener"),
    (.zener5v1, .zener, "5.1V Zener"), (.clamp5v1, .zener, "5.1V Zener"), (.zener5v6, .zener, "5.6V Zener"),
    (.zener12, .zener, "12V Zener")]
  match known.find? (·.1 = d) with
  | some (_, l, s) => (l, pretty s)
  | none => (.plain, pretty d.describe)

/-- Pull-up from the collector or drain, which is also the output. -/
def pullup (c : Int) (r : Part) (n : Option Note) (below : Int) : M Unit := do
  wire s!"M{c+8}-26V-59M{c+8}-38H{c+46}V0M{c+8}-101V-110"
  wire s!"M{c+8} 26V40"
  dot (c + 8) (-38)
  symbol (c + 8) (-80) resistor 90 (n.any (·.hot))
  let l := pretty r.ohms
  text (c + 25) (if n.isSome then -82 else -75) "start" "v" l
  if let some n := n then noteText (c + 25) (-67) "start" n
  supply (c + 8) (-110)
  ground (c + 8) 40
  -- the label of the transistor is level with the next one
  modify fun s => { s with above := c + 25 + widest l n, below := below + 22 }
  land (c + 46)

def stage (s : Stage Part) (ns : List Note) : M Unit := do
  let n := ns[0]?
  match s with
  | .series r => series resistor (pretty r.ohms) n
  | .seriesC r => series capacitor (pretty r.farads) n
  | .seriesL r => series inductor (pretty r.henries) n
  | .shunt r => shunt resistor (pretty r.ohms) 90 n
  | .shuntC r => shunt capacitor (pretty r.farads) 90 n
  | .shuntL r => shunt inductor (pretty r.henries) 90 n
  | .seriesD d => match look d with
    | (.led, l) => series led l n
    | (_, l) => series diode l n
  | .shuntD d => match look d with
    -- a Zener conducts backwards: its cathode is at the top
    | (.zener, l) => shunt zener l (-90) n
    | (.led, l) => shunt led l 90 n
    | (.plain, l) => shunt diode l 90 n
  | .follower q =>
    let l := s!"NPN, β ≥ {siPrefix q.betaMin}"
    let c ← transistor npn l n (if n.isSome then -32 else -17)
    wire s!"M{c+8}-26V-56M{c+8} 26V36H{c+40}V0"
    supply (c + 8) (-56)
    reach 0 56
    modify fun s => { s with above := c + 28 + widest l n, below := c + 40 }
    land (c + 40)
  | .npnInv q r =>
    let l := s!"NPN, β ≥ {siPrefix q.betaMin}"
    pullup (← transistor npn l n 28) r ns[1]? ((← get).x + 50 + widest l n)
  | .nmosInv _ r =>
    let l := "N-MOSFET"
    pullup (← transistor nmos l n 28) r ns[1]? ((← get).x + 50 + widest l n)
  | .buffer =>
    let x := max ((← get).x + 26) ((← get).below + 26)
    go x
    opamp x true
    wire s!"M{x} 24H{x-12}V54H{x+60}V0M{x+44} 12H{x+60}"
    dot (x + 60) 12
    reach 0 72
    modify ({ · with below := x + 60 })
    land (x + 60)
  | .noninv rf rg =>
    let x := max ((← get).x + 36) ((← get).below + 40)
    let m := x - 18
    go x
    opamp x true
    wire s!"M{x} 24H{m}V77M{m} 66H{x+1}M{x+43} 66H{x+62}V0M{x+44} 12H{x+62}M{m} 119V128"
    dot (x + 62) 12; dot m 66
    symbol (x + 22) 66 resistor
    symbol m 98 resistor 90
    let g := pretty rg.ohms
    text (x + 22) 54 "middle" "v" (pretty rf.ohms)
    text (m + 17) 103 "start" "v" g
    ground m 128
    modify ({ · with below := max (x + 62) (m + 17 + width g) })
    land (x + 62)
  | .inv ri rf =>
    series resistor (pretty ri.ohms) none
    let m := (← get).x
    let x := max (m + 24) ((← get).below + 26)
    go x
    dot m 0; dot (x + 62) 0
    opamp x false
    wire s!"M{x} 24H{x-12}V46M{m} 0V-50H{x+1}M{x+43}-50H{x+62}V12M{x+44} 12H{x+62}"
    symbol (x + 22) (-50) resistor
    let l := pretty rf.ohms
    text (x + 22) (-64) "middle" "v" l
    ground (x - 12) 46
    reach 92 0
    modify ({ · with below := x + 62, above := x + 22 + width l / 2 })
    land (x + 62)

/-- Written out for each scheme, since not every viewer knows CSS variables. -/
def colours (bg edge ink mute part hot : String) : String :=
  s!".card\{fill:{bg};stroke:{edge}}.w,.p\{stroke:{mute}}.p\{stroke:{part}}.p.hot\{stroke:{hot}}.d\{fill:{mute}}" ++
  s!".t\{fill:{bg};stroke:{mute}}.glow\{fill:{hot}}text\{fill:{ink}}.n\{fill:{mute}}.n.hot\{fill:{hot}}"

def style : String := "
.w,.p{fill:none;stroke-width:1.5;stroke-linecap:round;stroke-linejoin:round}.p{stroke-width:2}
.t{stroke-width:1.5}.glow{opacity:.14}
text{font-family:system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif}
.v{font-size:13px;font-weight:600}.n{font-size:11px}.n.hot{font-weight:700}
" ++ colours "#ffffff" "#d0d7de" "#1f2328" "#59636e" "#0969da" "#cf222e" ++
  "\n@media (prefers-color-scheme:dark){" ++
  colours "#0d1117" "#30363d" "#e6edf3" "#9198a1" "#58a6ff" "#ff6a61" ++ "}\n"

def terminal (x : Int) (anchor name note : String) : M Unit := do
  emit s!"<circle class=\"t\" cx=\"{x}\" cy=\"0\" r=\"4\"/>"
  let t := if anchor = "end" then x - 11 else x + 11
  text t (if note.isEmpty then 4 else -3) anchor "v" name
  unless note.isEmpty do text t 12 anchor "n" note

def escape (s : String) : String := ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"

end Draw

open Draw in
/-- The circuit as an SVG image, for light and dark backgrounds. `source` and `load` are shown at the
terminals. `notes` has a list per stage: one note per part, transistors before their resistor. -/
def Circuit.svg (c : Circuit) (title : String := "electro-lean") (source load : String := "")
    (notes : List (List Note) := []) : String :=
  let side (name note : String) := max (width name) (width note true) + 11
  let left := side "in" source
  let draw : M Unit := do
    for (s, i) in c.zipIdx do stage s (notes[i]?.getD [])
    go (max ((← get).x + 24) (← get).above)
    terminal 0 "end" "in" (escape source)
    terminal (← get).x "start" "out" (escape load)
  let s := (draw.run { x := 0 }).2
  let right := max (s.x + side "out" load) (max s.above s.below)
  let (x, y, w, h) := (-left - 20, -s.up - 4, left + right + 40, s.up + s.down + 8)
  s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{w}\" height=\"{h}\" viewBox=\"{x} {y} {w} {h}\" role=\"img\">\n" ++
  s!"<title>{escape title}: {escape c.describe}</title>\n<style>{style}</style>\n" ++
  s!"<rect class=\"card\" x=\"{x}.5\" y=\"{y}.5\" width=\"{w-1}\" height=\"{h-1}\" rx=\"8\"/>\n" ++
  "\n".intercalate s.out.toList ++ "\n</svg>\n"

/-- The rating a part comes closest to, among all modes. -/
def Stress.note (k : Rat) (l : List Stress) : Note :=
  let share (s : Stress) : Option Rat := match s.w.hi, s.max with
    | some h, some m => if 0 < m then some (h / m) else none
    | _, _ => none
  match l.foldl (init := (none : Option (Rat × Stress))) fun best s => match best, share s with
      | some (x, t), some y => some (if x < y then (y, s) else (x, t))
      | none, some y => some (y, s)
      | b, none => b with
  | some (x, s) =>
    { text := s!"{Draw.short (s.w.hi.getD 0) s.what.unit}, {(x * 100).ceil}\u202f% of rating"
      hot := !l.all (·.okB k) }
  | none => { text := "not rated", hot := true }

/-- Notes with the worst case of every part, at DC and wherever the source drives. Amplifiers get none. -/
def Circuit.stressNotesAc (c : Circuit) (S : RatedSpec) : List (List Note) :=
  let parts := (c.worstAc S).map fun (_, k, p, dc, ac, _) =>
    match p.max, dc, ac with
    | some w, some x, some y =>
      let m := Itv.rmax x y
      { text := s!"{Draw.short m k.unit}, {(m / w * 100).ceil}\u202f% of rating", hot := S.maxStress * w < m }
    | none, _, _ => { text := "not rated", hot := true }
    | _, _, _ => { text := "no bound", hot := true : Note }
  (c.foldl (init := (#[], parts)) fun (out, l) s =>
    if s.two.isSome then (out.push (l.take 1), l.drop 1)
    else match s with
      | .noninv .. | .inv .. => (out.push [], l.drop 2)
      | _ => (out.push [], l)).1.toList

/-- Notes with the worst case of every part over all modes. -/
def Circuit.stressNotes (c : Circuit) (S : PowerSpec) : List (List Note) :=
  let modes := S.modes.filterMap fun m =>
    match Chain.outcomes c.itvs m.source.itv m.sourceZ.itv m.supply.itv m.load.itv with
    | some (R :: Rs) => some (Chain.worstStresses c.itvs c.ratings (R :: Rs))
    | _ => none
  c.zipIdx.map fun (s, i) =>
    let all := modes.map fun m => m[i]?.getD []
    -- in a switch, the last stress is that of its resistor
    match s with
    | .npnInv .. | .nmosInv .. =>
      [Stress.note S.maxStress (all.flatMap (·.dropLast)), Stress.note S.maxStress (all.flatMap (·.getLast?.toList))]
    | _ => [Stress.note S.maxStress all.flatten]

end ElectroLean

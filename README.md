# electro-lean ⚡️

[![Proofs and simulations](https://img.shields.io/github/actions/workflow/status/vicgalle/electro-lean/check.yml?branch=main&style=for-the-badge&logo=githubactions&logoColor=white&label=proofs%20%2B%20simulations)](https://github.com/vicgalle/electro-lean/actions/workflows/check.yml)

electro-lean is a Lean 4 library for designing small electronic circuits from a specification. You
describe the electrical behaviour you need as a type, and `by synth` searches for a circuit made of
standard component values that has it. The result comes with a proof, checked by Lean, that the circuit
meets the specification for every component value within tolerance, every source and load in the given
ranges, and every frequency in each band.

It has no dependencies beyond Lean itself. It is a research prototype: the proofs are about idealised
components, and the device limits in the library are typical figures written from memory. Check them
against the datasheets of the parts you use, and don't rely on this library alone where a mistake could
hurt someone.

## A first example

This specification asks for an amplifier and anti-aliasing filter between a sensor and an ADC:

```lean
import ElectroLean
open ElectroLean

def frontEnd : Spec where
  source  := q[0 V .. 100 mV]
  sourceZ := q[0 Ω .. 1 kΩ]
  supply  := some q[-1 V .. 5 V]
  gain    := some q[33 x ± 5 %]
  zoutMax := some q[1 kΩ]
  bands   := [⟨q[0 Hz .. 100 Hz], q[30 x .. 36 x]⟩,     -- signal
              ⟨q[20 kHz .. 1 MHz], q[0 x .. 2 x]⟩]      -- noise to remove

def frontEndImpl : Impl frontEnd := by synth
#eval frontEndImpl
-- in ─ non-inverting amp (Rf 360kΩ, Rg 11kΩ) ─ series 910Ω ─ shunt 220nF ─ out

#eval IO.println (Circuit.spice frontEndImpl.1)   -- SPICE deck
#eval IO.println (Circuit.svg frontEndImpl.1)     -- schematic
```

![Non-inverting amplifier with 360 kΩ and 11 kΩ, then 910 Ω in series and 220 nF to ground](docs/circuits/front-end.svg)

Lean drew this schematic, and the others on this page, from the circuits in `Examples`.

Quantities carry their dimensions, so writing `q[10 nF]` where a resistance is expected is a type error.

## A harder example

An engineer could design the circuit above by hand in a few minutes. The next one is a low-pass filter
that has to be flat up to 1 MHz and attenuate by a factor of about 10,000 from 3 MHz, using parts with
5 % tolerance. The specification leaves little more room than the tolerances themselves take up.

```lean
def filter : Spec where
  source  := q[0 V .. 1 V]
  sourceZ := q[49 Ω .. 51 Ω]
  load    := some q[45 Ω .. 55 Ω]
  bands   := [⟨q[0 Hz .. 1 MHz], q[0.42 x .. 0.53 x]⟩, ⟨q[3 MHz .. 10 MHz], q[0 x .. 0.000048 x]⟩]

def filterImpl : Impl filter := by synth (ladder := 7)     -- takes about 7 s
```

![Seven-element ladder: 4.7 nF, 9.1 µH, 8.2 nF, 9.1 µH, 9.1 nF, 8.2 µH, 4.3 nF](docs/circuits/flagship.svg)

The usual approach is to take a Chebyshev or Butterworth prototype, round it to standard values and run
a Monte Carlo simulation. We tried this with 1326 prototypes (`scripts/flagship_baseline.py`). After
rounding, 52 of them pass a simulation with 10,000 samples, but every one of those violates the
specification at some corner of the tolerances that the samples missed. For one of them,
`Examples/Flagship.lean` proves it (`chebyshev_fails`).

The same file proves that seven stages is the minimum: no circuit with six or fewer of the library's
stages meets this specification, whatever its component values (`flagship_minimal`).

An expert who optimised the values against the worst corner could also find a working filter, though
without a proof that it works. The model leaves out self-resonance and capacitor losses. It can include
the winding resistance of the inductors: with 2.5 to 497.5 mΩ in each, `lossyImpl` guarantees a gain
of at least 0.41 instead of 0.42.

## Diodes and transistors

A datasheet gives limits for a diode, not an exact curve, so the library describes a device by those
limits. For example, `Diode.redLed` drops between 1.4 V and 2.4 V when it conducts up to 30 mA, and
passes at most 10 µA below that. A proof covers every device that stays within the limits.

Circuits with diodes and transistors use a `PowerSpec`, which lists operating modes. One circuit has to
satisfy all of them:

```lean
/-- An LED on a 3.3 V microcontroller pin: lit when the pin is high, dark when it is low. -/
def led : PowerSpec where
  modes := [
    { name := "high", source := q[3.1 V .. 3.5 V], sourceZ := q[10 Ω .. 50 Ω],
      iin := some q[2 mA .. 8 mA] },
    { name := "low", source := q[0 V .. 0.4 V], sourceZ := q[10 Ω .. 50 Ω],
      iin := some q[0 A .. 20 uA] }]

def ledImpl : PowerImpl led := by
  synth (kit := { PowerKit.standard with clamps := [.redLed] }) (size := 2)
#eval ledImpl                                     -- in ─ series 270Ω ─ shunt diode (1.4–2.4V) ─ out
#eval IO.println (ledImpl.1.regionsIn led)        -- high: … iin ∈ [2.169mA, 7.573mA], low: … [0A, 10uA]
```

![270 Ω in series with a red LED to ground](docs/circuits/led.svg)

## Power dissipation and ratings

A circuit can produce the right voltages and still overheat one of its parts. A `PowerSpec` therefore
also requires every part to stay within its ratings: power for resistors, power and current for diodes,
and power, voltage and current for transistors. A part with no rating is rejected.

This supply for a car sensor has to survive a 24 V jump start:

```lean
def robust : PowerSpec where
  modes := [
    { name := "run", source := q[9 V .. 15 V], load := q[0 A .. 5 mA], vout := some q[4.5 V .. 5.7 V] },
    { name := "jump start", source := q[20 V .. 24 V], load := q[0 A .. 5 mA],
      vout := some q[4.5 V .. 5.7 V] }]

def robustImpl : PowerImpl robust := by
  synth (kit := { PowerKit.standard.withPowerResistors 1 with clamps := [.zener5v1] }) (size := 2)
#eval IO.println (robustImpl.1.stressIn robust)   -- worst case of every part, next to its rating
```

![680 Ω, 1 W in series, at 59 % of its rating, and a 5.1 V Zener to ground, at 50 %](docs/circuits/jump-start.svg)

The search needed the 1 W resistors here. `quarter_watt_cannot` proves that no circuit of one or two
stages works with the same Zener and 1/4 W resistors from the 1 % E24 series. To keep parts well below
their limits, set `maxStress`: with `maxStress := 1/2`, no part may use more than half of its rating.

The next circuit is an 80 mA regulator that an earlier version of this library proposed, before it
checked ratings. Its voltages and currents are all correct, but the transistor can dissipate 0.87 W and
is rated for 0.4 W:

![Regulator whose transistor takes 872 mW, 218 % of its rating](docs/circuits/regulator-burns.svg)

With ratings checked, `by synth` uses a larger transistor on a heatsink:

![Regulator whose transistor takes 880 mW, 36 % of its rating](docs/circuits/regulator.svg)

Linear circuits can be checked the same way with a `RatedSpec`, which adds voltage ratings for capacitors
and current ratings for inductors. The loudspeaker crossover below uses textbook values. It has the right
response in both of its frequency bands, but a resonance between them takes the inductor to about 166 % of
its rated current in simulation. The 170 % in the drawing is the upper bound that Lean computes; the
percentages in all these drawings are such bounds.

![Crossover with 470 µH, 3.2 A inductor at 170 % of its rating](docs/circuits/crossover-burns.svg)

For this reason the library checks stress over the whole range from the lowest to the highest band,
unless you specify the frequencies the source can produce. `by synth` finds values that avoid the problem:

![Crossover with 680 µH, 5.4 A inductor at 70 % of its rating](docs/circuits/crossover.svg)

## Proving that a circuit does not exist

The library can also prove that no circuit from a given set of parts meets a specification. Here, 5 %
resistors are not accurate enough, but 1 % resistors are:

```lean
def accurate : Spec where
  source := q[5 V ± 1 %]
  vout   := some q[3.3 V ± 2 %]

theorem hobby_cannot : ∀ c : Circuit, c.length ≤ 2 → c.Uses Kit.hobby → ¬ Meets c accurate := by
  synth_refute

def accurateImpl : Impl accurate := by synth (kit := Kit.precision)
```

For circuits with diodes and transistors, a single device that is within its limits and breaks the
specification is enough to refute a design. `typicalBeta_fails` uses this to reject a transistor switch
that works with a typical current gain but not with the lowest one the datasheet allows.

## How it works

The library treats a circuit like a program and its specification like a type.

A circuit is a chain of stages: series and shunt components, op-amp amplifiers, and transistor followers
and switches. It compiles to a netlist whose meaning is given by the component laws and Kirchhoff's
current law. `compile_correct` proves that the netlist behaves exactly like the chain, and
specifications are statements about the netlist.

To check a circuit, the library computes its behaviour with intervals instead of numbers, so that one
calculation covers all tolerances. If the resulting intervals fit the specification, so does every
circuit they cover. For diodes and transistors, the calculation splits into the regions in which each
device can operate and discards the impossible ones.

Synthesis uses the same calculation on incomplete circuits. A component that has not been chosen yet
stands for the whole range of available values. If even that range cannot meet the specification, all of
its values are ruled out at once. This makes the search fast, and it is also how the non-existence proofs
work.

| Programming languages | Here |
|---|---|
| program | `Circuit`, a chain of stages |
| machine code and its semantics | `Netlist`, component laws and Kirchhoff's current law |
| compiler correctness | `compile_correct` |
| type, typing judgement | `Spec`, `Meets c S` |
| type inference | interval arithmetic (`Chain.infer`, `ginI`, `acRowI`, `Chain.power`) |
| type soundness | `check_sound : check c S = true → Meets c S` |
| union types | operating regions of diodes and transistors |
| effects | `supply`: only circuits that have one may use op-amps |
| composition | `HasPortTy.seq` joins verified blocks without checking them again |
| program with holes | a circuit whose component values are still open |

## Examples

| File | Contents |
|---|---|
| `Basics`, `SignalChain` | dividers, amplifiers, the sensor front end |
| `Filters` | AC coupling, a loudspeaker crossover, a voice preamplifier |
| `Flagship`, `FlagshipOrder` | the seven-stage filter, a version with winding resistance, a high-pass filter, and the proof that fewer stages are not enough |
| `Power` | LED on a pin, Zener supply, 80 mA regulator, inverters, level shifter, protected analog input |
| [`Adversarial`](docs/adversarial.md) | Searching for circuits that pass the LED and sensor specifications while defeating their intended purpose |
| `Ratings`, `PowerCrossover` | designs that overload a part and designs that don't: supplies, jump start, a crossover for a 49 W amplifier |
| `Impossible`, `RatingLimits`, `PowerLimits`, `ZenerLimits` | proofs that no small circuit meets a specification |
| `Modular`, `Errors` | combining verified blocks; what error messages look like |

The voice preamplifier:

![330 nF in series, inverting amplifier with 10 kΩ and 910 kΩ, 820 Ω and 10 nF to ground](docs/circuits/voice-preamp.svg)

The level shifter:

![Two N-MOSFET inverters in a row, each with a 1 kΩ pull-up](docs/circuits/level-shifter.svg)

## Usage

`by synth` accepts these options:

| Option | Meaning |
|---|---|
| `(kit := …)` | the parts to choose from: `Kit.hobby`, `Kit.standard`, `Kit.precision`, or a `PowerKit` with the diodes and transistors you list |
| `(size := n)` | the largest number of stages (default 4) |
| `(budget := n)` | how many steps to search for each arrangement of stages (default 4000) |
| `(ladder := n)` | search for an LC low-pass or high-pass ladder with at most `n` elements, using a more precise checker |

Inductors are only used if you ask for them, with `Kit.standard.withInductors`. `by synth?` shows the
circuit it found and suggests a term to paste into your source, so that the search doesn't run again.

To check a circuit you designed yourself, use `check c S`; `check_sound (by decide +kernel)` turns a
successful check into a proof. `refute_design` proves `¬ Meets c S` by looking for a combination of
tolerances that fails.

Fields you leave out of a `Spec` are unconstrained. If the search returns something impractical, the
specification is probably too loose. Setting `zoutMax` and `zinMin` often helps.

```
lake build              # library, proofs and examples
./scripts/check.sh      # the same, plus the simulations below (needs Python with NumPy)
```

## What is proved and what is tested

The proofs use only Lean's three standard axioms, with no `sorry` and no `native_decide`;
`Examples/Audit.lean` checks this. The search does not have to be trusted, because Lean's kernel checks
each circuit it returns.

The proofs cannot show that the model matches real circuits. As a partial check,
`scripts/crosscheck.py` simulates the SPICE decks that Lean writes, using separate code. It compares
about 500 random circuits with Lean's exact predictions, looks for the worst case of each synthesized
design, and confirms that rejected designs do break their specification. Diodes and transistors are
simulated with textbook models (Shockley, Ebers–Moll, square law) whose parameters stay within the device
limits. `scripts/selftest.py` tests the simulator against cases worked out on paper.

Nothing in this repository has been compared with measurements of a real circuit. The code that writes
SPICE decks and draws schematics is not verified.

## Limits

* **Op-amps** are ideal except for clipping at the supply. Bandwidth, offset, input and output current
  and stability are not modelled.
* **Time and noise** are not modelled. AC analysis is small-signal and steady-state, and clipping is only
  checked at DC. The checker rejects any op-amp that clips there, but the theorem only speaks about the
  input and output, so it would not mention clipping hidden behind a series capacitor.
* **Outputs of a `PowerSpec`** are assumed not to be negative. A mode that draws a load current must
  therefore ask for a positive output voltage.
* **Ratings** apply to steady operation, not to pulses or start-up. Power ratings are fixed numbers for
  70 °C ambient temperature. In linear circuits, stress from DC and from the signal is checked separately
  and not added together. Heating of capacitors by ripple current and dissipation in op-amps are left out.
* **Circuit structure** is limited to chains with one supply. The only feedback is inside the op-amp
  stages.
* **Mixed circuits** are not supported: `Spec` covers op-amps, capacitors and inductors, `PowerSpec`
  covers diodes and transistors at DC, and nothing covers both. An amplifier with a transistor output
  stage, or a rectifier with a smoothing capacitor, cannot be specified yet.
* **Device descriptions** are coarse, so the guaranteed ranges are wide. Negative sources, reverse current
  and breakdown are left out, which rules out reverse-polarity protection. A Zener needs one description
  for its regulation and another for its leakage.
* **The search can fail** without an answer in either direction, for example when a design is borderline.
  With `(ladder := n)`, finding nothing does not mean that no ladder exists.
* **Numbers** are rational. Converting frequencies uses bounds for 2π that are assumed, because core Lean
  does not define π.

## Source files

| File | Contents |
|---|---|
| `Units` | dimensions, quantities, `q[…]` literals |
| `Interval`, `Cx` | interval arithmetic, complex numbers and boxes |
| `Circuit`, `Netlist` | circuits, their meaning, compilation to netlists |
| `Eval`, `Typing` | exact evaluation, and the same with intervals |
| `Spec`, `Compose` | `Spec`, `Meets`, `check`, `refute`; joining blocks |
| `Synth`, `Tactic` | kits, search, `by synth` |
| `Packed`, `Corners`, `Tight` | the more precise checker for ladder filters |
| `Ladder`, `Violation` | ladder search, counterexamples |
| `Order` | lower bounds on the number of stages |
| `Uses`, `LinearRatings`, `Stress`, `StressReport` | ratings |
| `Regions`, `RegionsSound`, `Live` | operating regions of diodes and transistors; existence of an operating point |
| `Power`, `PowerSynth`, `Devices` | `PowerSpec`, its checker and search, device descriptions |
| `Export`, `Draw` | text descriptions, SPICE, schematics |

## Licence

[MIT](LICENSE)

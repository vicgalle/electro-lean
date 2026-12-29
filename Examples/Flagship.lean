import ElectroLean
import Examples.FlagshipOrder
/-!
# A filter that Monte Carlo gets wrong

A seventh-order low-pass filter between 50 Ω terminations, from E24 parts at 5 %. The mask leaves
room for hardly more than the tolerances, so the usual way of working is not enough: of 1326
Chebyshev and Butterworth prototypes rounded to E24 values, 52 pass a 10,000-sample Monte Carlo and
none holds in the worst case (`scripts/flagship_baseline.py`). `synth` finds a design, and the kernel
checks it for every tolerance, source, load and frequency.
-/
namespace Examples
open ElectroLean

def flagshipImpl : Impl flagship := by synth (ladder := 7)
/--
info: in ─ shunt 4.7nF ─ series 9.1uH ─ shunt 8.2nF ─ series 9.1uH ─ shunt 9.1nF ─ series 8.2uH ─ shunt 4.3nF ─ out
-/
#guard_msgs in #eval flagshipImpl

/-- Seven stages are enough, and nothing smaller is: not with any kind of stage, any values or any
tolerances. -/
theorem flagship_minimal : Meets flagshipImpl.1 flagship ∧ flagshipImpl.1.length = 7 ∧
    ∀ c : Circuit, Meets c flagship → 7 ≤ c.length :=
  ⟨flagshipImpl.2, by decide +kernel, fun c h => by
    have := flagship_needs_seven_stages c
    by_cases hc : c.length ≤ 6
    · exact absurd h (this hc)
    · omega⟩

/-- The textbook design: a Chebyshev prototype with 0.3 dB ripple, scaled to 50 Ω and 1.05 MHz and
rounded to E24 values. It passes a 10,000-sample Monte Carlo. -/
def chebyshev : Circuit :=
  [.seriesL (uH 11), .shuntC (nF 3.9), .seriesL (uH 18), .shuntC (nF 4.3), .seriesL (uH 18),
    .shuntC (nF 3.9), .seriesL (uH 11)]
where
  uH (x : Rat) : Part := ⟨x / 1000000, 5/100, none⟩
  nF (x : Rat) : Part := ⟨x / 1000000000, 5/100, none⟩

/-- It is wrong all the same: here is a corner of the tolerances where the gain is too low. -/
theorem chebyshev_fails : ¬ Meets chebyshev flagship := by refute_design
/--
info: in ─ series 11.55uH ─ shunt 4.095nF ─ series 17.1uH ─ shunt 4.085nF ─ series 17.1uH ─ shunt 4.095nF ─ series 11.55uH ─ out; source 51Ω, load 45Ω, 995kHz
-/
#guard_msgs in #eval (findViolation chebyshev flagship).forM fun v => IO.println v

/-! ## Winding resistance

Real inductors have some. With up to half an ohm in each, a floor of 0.41 can still be guaranteed. -/

def lossy : Spec := { flagship with
  bands := [⟨q[0 Hz .. 1 MHz], q[0.41 x .. 0.53 x]⟩, ⟨q[3 MHz .. 10 MHz], q[0 x .. 0.000048 x]⟩] }

/-- Between 2.5 mΩ and 497.5 mΩ. -/
def winding : Part := ⟨1/4, 99/100, none⟩

def lossyImpl : Impl lossy := by
  synth (kit := { Kit.reactive with winding := some winding }) (ladder := 7)
/--
info: in ─ shunt 4.3nF ─ series 9.1uH ─ series 250mΩ ─ shunt 7.5nF ─ series 10uH ─ series 250mΩ ─ shunt 8.2nF ─ series 8.2uH ─ series 250mΩ ─ shunt 5.1nF ─ out
-/
#guard_msgs in #eval lossyImpl

/-! ## A high-pass filter, with the same search -/

def highPass : Spec where
  source  := q[0 V .. 1 V]
  sourceZ := q[49 Ω .. 51 Ω]
  load    := some q[45 Ω .. 55 Ω]
  bands   := [⟨q[3 MHz .. 30 MHz], q[0.42 x .. 0.54 x]⟩, ⟨q[100 kHz .. 1 MHz], q[0 x .. 0.004 x]⟩]

def highPassImpl : Impl highPass := by synth (ladder := 5)
/-- info: in ─ series 1.2nF ─ shunt 2.2uH ─ series 620pF ─ shunt 2uH ─ series 1.2nF ─ out -/
#guard_msgs in #eval highPassImpl

end Examples

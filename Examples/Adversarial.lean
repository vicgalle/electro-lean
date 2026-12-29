import Examples.Power
import Examples.SignalChain

/-! # Adversarial designs found by scripts/Adversarial.lean

The original specifications admit both circuits. The extra observations below
use the same device laws and netlist semantics as the positive proofs.
-/
namespace Examples.Adversarial
open ElectroLean

/-! ## Pin current without LED current -/

def darkLed : Circuit :=
  [.series ⟨470, 1/100, some (1/4)⟩, .npnInv .generic ⟨10, 1/100, some (1/4)⟩, .shuntD .redLed]

theorem darkLed_passes : PowerMeets darkLed ledOnPin :=
  checkPower_sound (by decide +kernel)

/-- Both modes specify a nonnegative input current, zero supply and no load.
For every realization and nonnegative output, the LED carries no current.
The collector resistor goes to 0 V. -/
theorem darkLed_zero {rb rc V₁ I₁ V₂ v i : Rat}
    (hr : darkLed.Realizes [.series rb, .npnInv .generic rc, .shuntD .redLed])
    (hin : 0 ≤ I₁) (hv : 0 ≤ V₂)
    (hu : Netlist.HasUse (.dc ⟨0, 0⟩)
      (Chain.compile [.series rb, .npnInv .generic rc, .shuntD .redLed] 1)
      (Chain.compile darkLed 1) 1 4 V₁ I₁ V₂ 0 (.diode .redLed v i)) :
    i = 0 := by
  have hrc : 0 < rc := by
    have h := hr.2.1.2.1
    have hp : 0 < (Part.mk 10 (1/100) (some (1/4))).itv.lo := by decide +kernel
    grind
  replace hu := (hasUse_correct (.dc ⟨0, 0⟩) _ _ _ hr V₁ I₁ V₂ 0 (.diode .redLed v i)).mp hu
  simp [darkLed, Chain.HasUse, Stage.HasUse, Stage.den, Chain.den, Model.dc] at hu
  obtain ⟨_, _, ⟨_, rfl⟩, _, j, ⟨ic, hb, eq⟩, ⟨rfl, hd⟩, rfl, rfl⟩ := hu
  have hc : 0 ≤ ic := by
    simp only [Bjt.law, Bjt.generic] at hb
    grind
  have hj : 0 ≤ j := by
    simp only [Diode.law, Diode.redLed] at hd
    grind
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_pos hrc (show 0 < ic + j by grind)
  grind

/-- A voltage floor in high mode rules out this witness. A general indicator
contract should constrain LED branch current directly. -/
def ledWithFloor : PowerSpec :=
  { ledOnPin with modes := ledOnPin.modes.map fun m =>
      if m.name == "high" then { m with vout := some q[1.4 V .. 2.4 V] } else m }

example : PowerMeets ledOnPinImpl.1 ledWithFloor := checkPower_sound (by decide +kernel)
example : ¬ PowerMeets darkLed ledWithFloor := refutesPower_sound (by decide +kernel)

/-! ## No steady-state solution between two AC masks -/

def resonant : Circuit :=
  [.noninv ⟨360000, 1/100, none⟩ ⟨11000, 1/100, none⟩,
   .seriesL ⟨15/10000, 1/20, none⟩, .shuntC ⟨68/10000000, 1/20, none⟩]

theorem resonant_passes : Meets resonant sensorFrontEnd :=
  check_sound (by decide +kernel)

/-- Even without tuning, the nominal gain magnitude is 18550/11 (about 1686)
at the same frequency. `atten` stores the inverse squared magnitude. -/
theorem nominal_peak_sample :
    Chain.atten (resonant.map (Stage.map Part.nominal)) 10000 0 = (11/18550)^2 := by
  decide +kernel

/-- Nominal L and an in-tolerance C such that ω²LC = 1 at 10000 rad/s. -/
def tuned : Chain Rat := [.noninv 360000 11000, .seriesL (3/2000), .shuntC (1/150000)]

theorem tuned_allowed : resonant.Realizes tuned ∧ sensorFrontEnd.LoadIs none ∧
    (0 : Rat) ∈ sensorFrontEnd.srcZ ∧ ∀ b ∈ sensorFrontEnd.bands, (10000 : Rat) ∉ b.omega := by
  decide +kernel

/-- The denominator vanishes. No phasor solution exists for a nonzero drive. -/
theorem no_response {Vs V₁ I₁ V₂ : Cx} (hs : Vs.normSq ≠ 0) :
    ¬ Driven (.ac 10000) tuned Vs (.ofRat 0) V₁ I₁ V₂ 0 := by
  intro hd
  have hp := tuned_allowed.1.pos resonant_passes.valid resonant_passes.linear
    resonant_passes.wf tuned_allowed.2.1
  have h := driven_ac (r := tuned) hp (by intros; decide +kernel) hd
  rw [show tuned.atten 10000 0 = 0 by decide +kernel, Rat.zero_mul] at h
  exact hs h

def sensorWithCeiling : Spec :=
  { sensorFrontEnd with bands := ⟨q[100 Hz .. 20 kHz], q[0 x .. 36 x]⟩ :: sensorFrontEnd.bands }

example : Meets sensorFrontEndImpl.1 sensorWithCeiling := check_sound (by decide +kernel)
example : ¬ Meets resonant sensorWithCeiling :=
  violates_sound (v := ⟨tuned, none, 0, 10000⟩) (by decide +kernel)

end Examples.Adversarial

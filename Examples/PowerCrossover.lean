import ElectroLean
/-! # A loudspeaker crossover whose parts survive a 50 W amplifier

`Filters` finds crossovers with the right frequency response. Here the parts have ratings too: 28 V
peak into 8 Ω is 49 W. The amplifier may play any frequency from the lowest to the highest band
frequency, 20 Hz to 20 kHz. Between the bands the filters resonate, and parts suffer most there. -/
namespace Examples
open ElectroLean

def powerSpeaker : RatedSpec where
  source  := q[-28 V .. 28 V]
  sourceZ := q[10 mohm .. 100 mohm]
  load    := some q[8 Ω ± 5 %]

def powerWoofer : RatedSpec := { powerSpeaker with
  gain  := some q[0.95 x .. 1 x]
  bands := [⟨q[20 Hz .. 1.5 kHz], q[0.8 x .. 1.2 x]⟩, ⟨q[10 kHz .. 20 kHz], q[0 x .. 0.1 x]⟩] }

/-- With derating: parts are used at 75 % of their ratings at most. -/
def powerTweeter : RatedSpec := { powerSpeaker with
  gain  := some q[0 x .. 0 x]
  bands := [⟨q[20 Hz .. 800 Hz], q[0 x .. 0.1 x]⟩, ⟨q[6 kHz .. 20 kHz], q[0.8 x .. 1.2 x]⟩]
  maxStress := 3/4 }

/-- For a tweeter that is 3 dB more sensitive than the woofer. -/
def paddedTweeter : RatedSpec := { powerSpeaker with
  gain  := some q[0 x .. 0 x]
  bands := [⟨q[20 Hz .. 800 Hz], q[0 x .. 0.1 x]⟩, ⟨q[6 kHz .. 20 kHz], q[0.6 x .. 0.8 x]⟩] }

def powerWooferImpl : RatedImpl powerWoofer := by synth (size := 2)
def powerTweeterImpl : RatedImpl powerTweeter := by synth (size := 2)
def paddedTweeterImpl : RatedImpl paddedTweeter := by synth (size := 3)

/-! Upper bounds over all tolerances, loads and frequencies, next to the ratings. -/
/-- info: in ─ series 680uH 5.4A ─ shunt 4.7uF ─ out -/
#guard_msgs in #eval powerWooferImpl
/--
info: series 680uH: 70 % of 5.4A (DC 3.68A, AC 3.766A at 1.292kHz)
shunt 4.7uF: 58 % of 50V (DC 27.967V, AC 28.505V at 1.17kHz)
-/
#guard_msgs in #eval IO.println (powerWooferImpl.1.stressAc powerWoofer)
/-- info: in ─ series 3.3uF 100V ─ shunt 330uH 3.8A ─ out -/
#guard_msgs in #eval powerTweeterImpl
/--
info: series 3.3uF: 41 % of 100V (DC 28V, AC 40.143V at 4.325kHz)
shunt 330uH: 70 % of 3.8A (DC 0A, AC 2.65A at 5.068kHz)
-/
#guard_msgs in #eval IO.println (powerTweeterImpl.1.stressAc powerTweeter)
/-- info: in ─ series 3.3uF ─ shunt 680uH 2.7A ─ series 4.7Ω 25W ─ out -/
#guard_msgs in #eval paddedTweeterImpl
/--
info: series 3.3uF: 85 % of 50V (DC 28V, AC 42.346V at 2.969kHz)
shunt 680uH: 76 % of 2.7A (DC 0A, AC 2.042A at 3.548kHz)
series 4.7Ω: 67 % of 25W (DC 0W, AC 16.506W at 5.378kHz)
-/
#guard_msgs in #eval IO.println (paddedTweeterImpl.1.stressAc paddedTweeter)

/-! ## The right response is not enough -/

/-- A textbook crossover, with an inductor that saturates at `isat` amperes. -/
def textbook (isat : Rat) : Circuit :=
  [.seriesL ⟨470/1000000, 5/100, some isat⟩, .shuntC ⟨68/10000000, 5/100, some 50⟩]

/-- Its response is fine, but a small core would have to carry far more than its 3.2 A. -/
example : check (textbook 3.2) powerWoofer.toSpec = true := by decide +kernel
example : checkRated (textbook 3.2) powerWoofer = false := by decide +kernel
/--
info: series 470uH: 170 % of 3.2A (DC 3.68A, AC 5.425A at 2.435kHz)
shunt 6.8uF: 71 % of 50V (DC 27.967V, AC 35.438V at 2.079kHz)
-/
#guard_msgs in #eval IO.println ((textbook 3.2).stressAc powerWoofer)

/-- This is no artefact of a cautious checker: a source at 28 V DC already saturates it. -/
theorem smallCore_saturates : ¬ RatedMeets (textbook 3.2) powerWoofer := by
  intro h
  let i : Rat := 2800/761
  have hu := h.rated.dc [.seriesL (470/1000000), .shuntC (68/10000000)]
    ⟨show _ ∈ Part.itv _ by decide +kernel, show _ ∈ Part.itv _ by decide +kernel, trivial⟩
    (some (38/5)) (show (38/5 : Rat) ∈ Range.itv _ by decide +kernel) 28 (by decide +kernel)
    (1/100) (by decide +kernel) (38/5 * i) i (38/5 * i) (.ind ⟨470/1000000, 5/100, some 3.2⟩ 0 i)
    ⟨by decide +kernel, fun n => if n = 0 then 0 else 38/5 * i, [(i, 0), (0, 0), (i, 0)],
      ⟨by simp, by simp, by simp [Chain.outNode, Chain.close, Stage.next], ?_, fun n hn => ?_⟩,
      _, .head _, by simp [Elem.use]; grind⟩
  · obtain ⟨w, hw, -, h⟩ := hu
    simp at hw; subst hw
    revert h; decide +kernel
  · simp [Chain.compile, Chain.close, Stage.elems, Stage.next, Netlist.Laws, Elem.law, Model.dc]; grind
  · simp [Chain.compile, Chain.close, Chain.outNode, Stage.elems, Stage.next, Netlist.leaving,
      Elem.out]; grind

/-- A 5 A core is large enough for every frequency in the two bands … -/
def inBandOnly : RatedSpec := { powerWoofer with
  drive := some (powerWoofer.bands.map fun b => ⟨b.freq, q[28 V]⟩) }
example : checkRated (textbook 5) inBandOnly = true := by decide +kernel
/-- … but not for the resonance between them, which is why the default is the whole span. -/
example : checkRated (textbook 5) powerWoofer = false := by decide +kernel
example : checkRated (textbook 5.5) powerWoofer = true := by decide +kernel

/-- Parts without a rating never pass. -/
example : checkRated [.seriesL ⟨470/1000000, 5/100, none⟩, .shuntC ⟨68/10000000, 5/100, some 50⟩]
    powerWoofer = false := by decide +kernel

/-! ## DC across a coupling capacitor

A 1 V signal on top of up to 48 V. DC and signal are checked separately, not their sum. -/
def phantom : RatedSpec where
  source  := q[0 V .. 48 V]
  sourceZ := q[0 Ω .. 600 Ω]
  load    := some q[47 kΩ ± 5 %]
  bands   := [⟨q[20 Hz .. 20 kHz], q[0.89 x .. 1 x]⟩]
  drive   := some [⟨q[0 Hz .. 20 kHz], q[1 V]⟩]
example : checkRated [.seriesC ⟨1/1000000, 5/100, some 63⟩] phantom = true := by decide +kernel
example : checkRated [.seriesC ⟨1/1000000, 5/100, some 35⟩] phantom = false := by decide +kernel

/-! ## Resistors around op-amps -/
def ratedAmp : RatedSpec where
  source := q[-1 V .. 1 V]
  supply := some q[-15 V .. 15 V]
  gain   := some q[-10 x ± 5 %]
def twoAmps : Circuit :=
  [.noninv ⟨9100, 1/100, some (1/8)⟩ ⟨1000, 1/100, some (1/8)⟩, .buffer,
    .inv ⟨1000, 1/100, some (1/8)⟩ ⟨1000, 1/100, some (1/8)⟩]
example : checkRated twoAmps ratedAmp = true := by decide +kernel
/--
info: amp Rf 9.1kΩ: 8 % of 125mW (DC 10mW)
amp Rg 1kΩ: 1 % of 125mW (DC 2mW)
amp Rin 1kΩ: 86 % of 125mW (DC 107mW)
amp Rf 1kΩ: 88 % of 125mW (DC 109mW)
-/
#guard_msgs in #eval IO.println (twoAmps.stressAc ratedAmp)

/-- info: 'ElectroLean.hasUse_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasUse_correct
/-- info: 'ElectroLean.synthesizeRated_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms synthesizeRated_sound
/-- info: 'Examples.powerWooferImpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms powerWooferImpl
/-- info: 'Examples.smallCore_saturates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smallCore_saturates
/-- A "sine wave" of 0 Hz is a constant voltage. It has to be in the source range, where it counts in full. -/
def constantDrive : RatedSpec where
  source := q[0 V .. 0 V]
  drive := some [⟨q[0 Hz .. 0 Hz], q[1 V]⟩]
example : checkRated [.shunt ⟨1, 0, some 0.6⟩] constantDrive = false := by decide +kernel

end Examples

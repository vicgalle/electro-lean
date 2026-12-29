import ElectroLean
/-! # Reactive circuits: AC coupling, a loudspeaker crossover, a band-pass preamplifier -/
namespace Examples
open ElectroLean

/-- AC coupling into a 47 kΩ amplifier input: blocks DC exactly, passes the audio band. -/
def acCoupling : Spec where
  source  := q[-1 V .. 1 V]
  sourceZ := q[0 Ω .. 600 Ω]
  load    := some q[47 kΩ ± 5 %]
  gain    := some q[0 x .. 0 x]
  bands   := [⟨q[1 mHz .. 1 Hz], q[0 x .. 0.15 x]⟩, ⟨q[20 Hz .. 20 kHz], q[0.89 x .. 1 x]⟩]

def acCouplingImpl : Impl acCoupling := by synth
/-- info: in ─ series 470nF ─ shunt 240kΩ ─ out -/
#guard_msgs in #eval acCouplingImpl

/-- A power amplifier driving an 8 Ω loudspeaker. -/
def speaker : Spec where
  source  := q[-1 V .. 1 V]
  sourceZ := q[10 mohm .. 100 mohm]
  load    := some q[8 Ω ± 5 %]

/-- Low frequencies to the woofer … -/
def woofer : Spec := { speaker with
  gain  := some q[0.95 x .. 1 x]
  bands := [⟨q[20 Hz .. 1.5 kHz], q[0.8 x .. 1.2 x]⟩, ⟨q[10 kHz .. 20 kHz], q[0 x .. 0.1 x]⟩] }
/-- … and high frequencies, without any DC, to the tweeter. -/
def tweeter : Spec := { speaker with
  gain  := some q[0 x .. 0 x]
  bands := [⟨q[20 Hz .. 800 Hz], q[0 x .. 0.1 x]⟩, ⟨q[6 kHz .. 20 kHz], q[0.8 x .. 1.2 x]⟩] }

def wooferImpl : Impl woofer := by synth (kit := Kit.standard.withInductors) (size := 2)
def tweeterImpl : Impl tweeter := by synth (kit := Kit.standard.withInductors) (size := 2)
/-- info: in ─ series 470uH ─ shunt 6.8uF ─ out -/
#guard_msgs in #eval wooferImpl
/-- info: in ─ series 3.3uF ─ shunt 330uH ─ out -/
#guard_msgs in #eval tweeterImpl

/-- Voice-band microphone preamplifier: gain 100 from 300 Hz to 3 kHz. -/
def voicePreamp : Spec where
  source  := q[-10 mV .. 10 mV]
  sourceZ := q[0 Ω .. 1 kΩ]
  supply  := some q[-5 V .. 5 V]
  gain    := some q[0 x .. 0 x]
  zoutMax := some q[1 kΩ]
  bands   := [⟨q[1 mHz .. 5 Hz], q[0 x .. 25 x]⟩, ⟨q[300 Hz .. 3 kHz], q[80 x .. 110 x]⟩,
    ⟨q[100 kHz .. 1 MHz], q[0 x .. 20 x]⟩]

def voicePreampImpl : Impl voicePreamp := by synth
/--
info: in ─ series 330nF ─ inverting amp (Rin 10kΩ, Rf 910kΩ) ─ series 820Ω ─ shunt 10nF ─ out
-/
#guard_msgs in #eval voicePreampImpl

/-! Ill-posed circuits are type errors: a node floating between two capacitors, and an inductor
that shorts an ideal source at DC. -/
def loose : Spec where
  source := q[1 V]
example : check [.seriesC ⟨1/1000000, 5/100, none⟩, .seriesC ⟨1/1000000, 5/100, none⟩] loose = false := by
  decide +kernel
example : check [.shuntL ⟨1/1000, 5/100, none⟩] loose = false := by decide +kernel
example : check [.series ⟨100, 5/100, none⟩, .shuntL ⟨1/1000, 5/100, none⟩] loose = true := by decide +kernel

end Examples

import Examples.Filters
import Examples.Flagship
import Examples.PowerCrossover
import Examples.Ratings
import Examples.SignalChain
/-! Draws the circuits in the README. `lake lean scripts/Draw.lean` writes them to `out/draw`, and
`scripts/check.sh` compares them with `docs/circuits`. -/
open ElectroLean Examples

def rated (c : Circuit) (S : PowerSpec) (title source load : String) : String :=
  c.svg title source load (c.stressNotes S)

#eval show IO Unit from do
  IO.FS.createDirAll "out/draw"
  let put (name svg : String) : IO Unit := IO.FS.writeFile s!"out/draw/{name}.svg" svg
  put "front-end" (sensorFrontEndImpl.1.svg "Sensor front end" "0–100 mV" "to ADC")
  put "voice-preamp" (voicePreampImpl.1.svg "Voice preamplifier" "microphone" "300 Hz – 3 kHz")
  put "led" (ledOnPinImpl.1.svg "LED on a microcontroller pin" "3.3 V pin")
  put "level-shifter" (levelShifterImpl.1.svg "Level shifter" "3.3 V logic" "5 V logic")
  put "regulator-burns" (rated (radioWith .generic) radioSupply "Regulator, overloaded" "9–15 V" "≤ 80 mA")
  put "regulator" (rated radioSupplyImpl.1 radioSupply "Regulator" "9–15 V" "≤ 80 mA")
  put "jump-start" (rated carSupplyImpl.1 carSupply "Supply that survives a jump start" "9–24 V" "≤ 5 mA")
  put "crossover-burns" ((textbook 3.2).svg "Textbook crossover, overloaded" "±28 V" "8 Ω woofer"
    ((textbook 3.2).stressNotesAc powerWoofer))
  put "crossover" (powerWooferImpl.1.svg "Crossover" "±28 V" "8 Ω woofer"
    (powerWooferImpl.1.stressNotesAc powerWoofer))
  put "flagship" (flagshipImpl.1.svg "Seventh-order low-pass" "49–51 Ω" "45–55 Ω")
  IO.println "wrote out/draw"

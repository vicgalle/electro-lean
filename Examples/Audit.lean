import ElectroLean
import Examples.Basics
import Examples.Impossible
import Examples.Modular
import Examples.SignalChain
import Examples.Filters
import Examples.PowerLimits
import Examples.ZenerLimits
import Examples.RatingLimits
import Examples.PowerCrossover
import Examples.Flagship
/-! # Trust audit: only Lean's three standard axioms, no `sorry`, no `native_decide` -/
open ElectroLean

/-- info: 'ElectroLean.compile_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compile_correct
/-- info: 'ElectroLean.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_sound
/-- info: 'ElectroLean.refute_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refute_sound
/-- info: 'ElectroLean.refuteAll_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refuteAll_sound
/-- info: 'ElectroLean.synthesize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms synthesize_sound
/-- info: 'ElectroLean.passive_cannot_boost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms passive_cannot_boost
/-- info: 'Examples.sensorFrontEndImpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.sensorFrontEndImpl
/-- info: 'Examples.hobby_cannot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.hobby_cannot
/-- info: 'Examples.cascade_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.cascade_typed
/-- info: 'ElectroLean.checkPower_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkPower_sound
/-- info: 'ElectroLean.refutePower_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refutePower_sound
/-- info: 'ElectroLean.refuteAllPower_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refuteAllPower_sound
/-- info: 'ElectroLean.synthesizePower_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms synthesizePower_sound
/-- info: 'Examples.radioSupplyImpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.radioSupplyImpl
/-- info: 'Examples.typicalBeta_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.typicalBeta_fails
/-- info: 'Examples.white_led_needs_more_than_3v3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.white_led_needs_more_than_3v3
/-- info: 'Examples.zener_alone_cannot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.zener_alone_cannot
/-- info: 'Examples.wooferImpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.wooferImpl
/-- info: 'ElectroLean.hasUse_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasUse_correct
/-- info: 'ElectroLean.checkRated_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkRated_sound
/-- info: 'ElectroLean.orderRefute_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms orderRefute_sound
/-- info: 'Examples.smallRadio_burns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.smallRadio_burns
/-- info: 'Examples.quarter_watt_cannot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.quarter_watt_cannot
/-- info: 'Examples.carRadioImpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.carRadioImpl
/-- info: 'ElectroLean.checkTight_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkTight_sound
/-- info: 'ElectroLean.synthesizeLadder_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms synthesizeLadder_sound
/-- info: 'ElectroLean.violates_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms violates_sound
/-- info: 'Examples.flagship_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.flagship_minimal
/-- info: 'Examples.lossyImpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.lossyImpl
/-- info: 'Examples.chebyshev_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.chebyshev_fails

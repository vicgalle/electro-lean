# Adversarial circuit search

Can a circuit pass an existing specification and still defeat its purpose? We kept
`ledOnPin`, `sensorFrontEnd` and both checkers fixed. We searched over a wider set
of components than the example synthesis calls, then asked Lean to verify one
witness per search against the compiled netlist.

Run from the repository root with Lean alone.

```sh
lake build
lake env lean --run scripts/Adversarial.lean
```

| Search | Candidates | Accepted | Also meet adversarial objective | Of those, accepted after tightening |
|---|---:|---:|---:|---:|
| Zero LED current in both modes | 4,033 | 17 | 15 | 0 |
| No AC solution at 10,000 rad/s for an allowed realization | 720 | 55 | 4 | 0 |

These counts describe the finite searches in [the script](../scripts/Adversarial.lean).
The [proofs](../Examples/Adversarial.lean) check the witnesses independently of
the search and show that the original synthesized designs still meet the tighter specs.

## An indicator that never lights

```text
                              0 V (default supply)
                               │
                              10 Ω
                               │
                    ┌──────────┴──── out
                    C                 │
pin ── 470 Ω ── B  NPN              red LED
                    E                 │
                    │                GND
                   GND
```

[The spec](../Examples/Power.lean) requires 2–8 mA **from the pin** when high and
at most 20 µA when low. The NPN takes the pin current through its base. Its
collector resistor goes to the default 0 V rail. The checker bounds high-mode
pin current at approximately 4.002–6.417 mA and low-mode current at 0–1 µA.
The LED gets exactly zero in both modes. `darkLed_zero` derives this from
current balance and the device laws. `darkLed_passes` includes the guarantee
that operating points exist.

The search appends a red LED to every sequence of zero, one or two stages from
63 choices. These include the coarse E24 resistor values, signal diodes and
transistors. The original two-stage example only offers resistors and red LED
clamps. Even with an expanded kit, `powerSketches` skips transistors without
a positive supply. A candidate submitted directly to `checkPower` has no such
restriction.

A 1.4–2.4 V requirement at the output when high eliminates all 15 hits.
For a general indicator task, require the intended LED to be present and
constrain the current through that branch. Output voltage alone cannot
guarantee that current under `Diode.law`.

## A filter with a pole in the gap

[The sensor spec](../Examples/SignalChain.lean) limits gain from DC to 100 Hz
and from 20 kHz to 1 MHz. Keep the example's amplifier and replace its RC filter
with a series inductor and shunt capacitor. The search tries all 24 × 30 E6
pairs in `Kit.standard.withInductors`.

For 1.5 mH and 6.8 µF, the nominal gain magnitude at 10,000 rad/s (about
1,592 Hz) is **1,686×**. In the ideal unloaded model the gain magnitude is
`(1 + Rf/Rg) / |1 − ω²LC|`. Setting C to 1/150,000 F (about 6.667 µF)
is within the specified 5% tolerance and makes the denominator exactly zero.
`no_response` proves that a nonzero drive then has no steady-state phasor
solution at zero source impedance. The frequency is outside both bands.
This result concerns the lossless model. Real losses and loading would change
the response.

The search fixes ω and L, solves for C, and checks both tolerance membership
and the exact denominator. Other frequencies could expose more candidates.
A 36× ceiling over 100 Hz–20 kHz closes this gap for the four hits.

## Separate input validation finding

The script also tests a malformed magnitude range, `q[0 x .. -1 x]`.
At the time of this experiment even a wire passes. In
[`Spec.lean`](../ElectroLean/Spec.lean), `Spec.WF` checks the lower magnitude
bound for nonnegativity and both `Band.okOn` and `AcOk` square the upper bound.
Requiring `b.gain.lo.si ≤ b.gain.hi.si` in `Spec.WF` would reject the input
before squaring. This probe changes the specification and is excluded from
the two search counts.

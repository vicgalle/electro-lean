#!/usr/bin/env python3
"""Tests of crosscheck.py on small circuits whose worst case can be worked out on paper."""
import numpy as np

from crosscheck import check_linear, check_power

ZENER = "vmin=4.6 vmax=5.6 leak=0.001 imax=0.09 pmax=0.5"
NPN = "vbemin=0.45 vbemax=1 betamin=30 betamax=500 vcesat=0.4 leak=0.000001 leakc=0.0005 iemax=0.1 vcemax=40"
NMOS = "vth=0.7 von=2.5 ron=10 leak=0.00025 idmax=0.2 vgsmax=12 vdsmax=50 pmax=0.3"


def linear(cards, out, source, sourceZ=(0, 0), load=None, bands=(), maxStress=1):
    return check_linear({
        "deck": f"* in=1 out={out}\n{cards}\n.end\n", "source": source, "sourceZ": sourceZ, "load": load,
        "gain": None, "vout": None, "zoutMax": None, "zinMin": None, "rails": None, "maxStress": maxStress,
        "bands": [{"freq": b, "gain": (0, 1e9)} for b in bands]})


def power(cards, out, source, supply=(0, 0), load=(0, 0), maxStress=1):
    return check_power({
        "name": "test", "deck": f"* in=1 out={out}\n{cards}\n.end\n", "maxStress": maxStress,
        "modes": [{"name": "run", "source": source, "sourceZ": (0, 0), "supply": supply, "load": load,
                   "vout": None, "iin": None}]})


failed = 0


def expect(what, report, part, quantity, lo, hi, good):
    """The worst stress lies in [lo, hi], and the verdict on all ratings is `good`."""
    global failed
    x = report.stress[part, quantity][0]
    ok = lo <= x <= hi and report.good == good
    failed += not ok
    print(f"{'ok ' if ok else 'BAD'} {what}: {part} {quantity} {x:.5g}, on paper {lo:.5g} to {hi:.5g}; "
          f"{'within' if report.good else 'exceeds'} ratings")


def near(x, rel=1e-3):
    return x * (1 - rel), x * (1 + rel)


# Resistor into a Zener: most power at 15 V, least resistance and least Zener voltage.
cards = f"R1 1 2 470 ; tol=1% max=0.25W\nD2 2 0 DM2 ; diode {ZENER}"
worst = (15 - 4.6) ** 2 / (470 * 0.99)
r = power(cards, 2, (9, 15), load=(0, 0.005))
expect("470 ohm into a Zener", r, "R1", "power", *near(worst, 0.01), True)
# The Zener gets most when nothing else does. At 5.6 V it passes (15 - 5.6) / 465.3 ohm.
expect("470 ohm into a Zener", r, "D2", "power", *near(5.6 * 9.4 / 465.3, 0.01), True)
expect("the same, derated to 80 %", power(cards, 2, (9, 15), load=(0, 0.005), maxStress=0.8),
       "R1", "power", *near(worst, 0.01), False)

# 100 ohm across 12 V.
expect("100 ohm across 12 V", linear("R1 1 0 100 ; tol=0% max=0.25W", 1, (0, 12)), "R1", "power", *near(1.44), False)
expect("100 ohm across 12 V", power("R1 1 0 100 ; tol=0% max=0.25W", 1, (0, 12)), "R1", "power", *near(1.44), False)

# Zener and emitter follower. The contracts allow outputs down to 5.1 - 1 V, so at most 10.9 V across the
# transistor at 80 mA (and 1 V at the base current). A junction needs part of the 0.55 V window
# between cut-off and full current, so real transistors stay a little below.
cards = "\n".join(["R1 1 2 1000 ; tol=1% max=0.25W",
                   "D2 2 0 DM2 ; diode vmin=5.1 vmax=6.1 leak=0.001 imax=0.08 pmax=0.5", "V3 3 0 5 ; supply",
                   "Q4 3 2 4 QM4 ; npn " + NPN + " pmax={}"])
for rating, good in (0.5, False), (1, True):
    r = power(cards.format(rating), 4, (9, 15), supply=(9, 15), load=(0.001, 0.08))
    expect(f"follower with a {rating} W transistor", r, "Q4", "power", 0.8, 0.08 * 10.9, good)
expect("follower", r, "Q4", "emitter current", *near(0.08, 1e-6), True)
expect("follower", r, "R1", "power", *near((15 - 5.1) ** 2 / 990, 0.01), True)

# A MOSFET switch dissipates most neither on nor off, but halfway: Vcc^2 / 4 Rd.
r = power(f"V1 3 0 5 ; supply\nM2 2 1 0 0 MM2 ; nmos {NMOS}\nR3 3 2 50 ; tol=0% max=0.25W", 2, (0, 3), supply=(5, 5))
expect("MOSFET half on", r, "M2", "power", *near(25 / 200, 1e-4), False)
expect("its drain resistor, fully on", r, "R3", "power", 0.49, 0.5, False)

# Matched load: a resistor of 50 to 150 ohm takes most from a 100 ohm source at 100 ohm, V^2 / 4 R.
expect("matched load", linear("R1 1 0 100 ; tol=50% max=0.25W", 1, (-5, 3), sourceZ=(100, 100)),
       "R1", "power", *near(25 / 400, 1e-6), True)

# Capacitor voltages at DC, with either sign of the source.
r = linear("R1 1 2 1000 ; tol=1%\nC2 2 0 0.000001 ; tol=5% max=10V", 2, (-12, 5))
expect("capacitor at DC", r, "C2", "voltage", *near(12), False)

# Second-order low-pass from an ideal source: L in series, C and the load R across the output.
#   H = 1 / (1 - w^2 LC + j w L / R),  I = V (1/R + j w C) H,  max |H| = 2 Q^2 / sqrt(4 Q^2 - 1)
# with Q = R sqrt(C / L), greatest for large R and C and small L.
L, C, R, V = 1e-3, 1e-6, 100.0, 10.0
cards = f"L1 1 2 {L:.4f} ; tol={{0}}% max=1A\nC2 2 0 {C:.6f} ; tol={{0}}% max=30V"
w = 2 * np.pi * np.linspace(1000, 20000, 2_000_001)
for tol, load in (0, (R, R)), (5, (R * 0.9, R * 1.1)), (5, (R * 10, R * 10)):   # the last with Q = 33
    e = tol / 100
    r = linear(cards.format(tol), 2, (0, V), load=load, bands=[(1000, 20000)])
    q = load[1] * np.sqrt(C * (1 + e) / (L * (1 - e)))
    expect(f"LC filter, {tol} % parts, Q {q:.1f}", r, "C2", "voltage", *near(V * 2 * q * q / np.sqrt(4 * q * q - 1), 1e-5), False)
    # the inductor current is greatest at a corner of the tolerances too; search them by the formula
    worst = max(np.max(abs(V * (1 / rl + 1j * w * c) / (1 - w * w * l * c + 1j * w * l / rl)))
                for l in (L * (1 - e), L * (1 + e)) for c in (C * (1 - e), C * (1 + e)) for rl in load)
    expect(f"LC filter, {tol} % parts, Q {q:.1f}", r, "L1", "current", *near(worst, 1e-5), False)

# Average power at AC: 10 V peak across 100 ohm is 0.5 W, half of what 10 V at DC gives.
r = linear("C1 1 2 0.001 ; tol=0% max=50V\nR2 2 0 100 ; tol=0% max=1W", 2, (0, 10), bands=[(1000, 10000)])
expect("resistor at AC", r, "R2", "power", *near(0.5), True)

assert not failed, f"{failed} tests failed"

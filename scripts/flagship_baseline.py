#!/usr/bin/env python3
"""What the usual design flow makes of the specification in Examples/Flagship.lean.

  flagship_baseline.py            textbook prototypes: Monte Carlo against the worst case
  flagship_baseline.py L C L ...  worst case of one design, e.g. 11uH 3.9nF 18uH 4.3nF 18uH 3.9nF 11uH

Usual flow: take a Chebyshev or Butterworth prototype of order seven, scale it to 50 ohm and a cutoff
frequency, round to the nearest E24 value and run a 10,000-sample Monte Carlo. The sweep covers ripple,
cutoff and both ways to start the ladder. The worst case is the minimum over all 2^7 corners of the
components, the 4 of the terminations and a frequency grid: for the passband floor corners are enough
(ElectroLean/Corners.lean); for the stopband they are only a lower bound on the worst gain, so a design
listed as good here is good as far as this script can tell. Shares no code with the Lean development.
"""
import itertools
import re
import sys

import numpy as np

R0, PASS, STOP, FLOOR, CEIL, LEAK = 50.0, 1e6, (3e6, 10e6), 0.420, 0.530, 0.000048
RS, RL, TOL, SAMPLES = (49.0, 51.0), (45.0, 55.0), 0.05, 10_000
E24 = np.array([10, 11, 12, 13, 15, 16, 18, 20, 22, 24, 27, 30, 33, 36, 39, 43, 47, 51, 56, 62, 68, 75, 82, 91])
SERIES = np.sort(np.concatenate([E24 * 10.0 ** e for e in range(-13, -3)]))
CORNERS = np.array(list(itertools.product((1 - TOL, 1 + TOL), repeat=7)))


def chebyshev(n, ripple_db):
    """Low-pass prototype values g1..gn between equal terminations (n odd)."""
    beta = np.log(1 / np.tanh(ripple_db * np.log(10) / 40))
    gamma = np.sinh(beta / (2 * n))
    a = [np.sin((2 * k - 1) * np.pi / (2 * n)) for k in range(1, n + 1)]
    b = [gamma ** 2 + np.sin(k * np.pi / n) ** 2 for k in range(1, n + 1)]
    g = [2 * a[0] / gamma]
    for k in range(1, n):
        g.append(4 * a[k - 1] * a[k] / (b[k - 1] * g[-1]))
    return np.array(g)


def butterworth(n):
    return np.array([2 * np.sin((2 * k - 1) * np.pi / (2 * n)) for k in range(1, n + 1)])


def round_e24(x):
    return SERIES[np.abs(np.log(SERIES / x)).argmin()]


def gain(vals, coil_first, rs, rl, w):
    """|Vout / Vsource|; `vals` has one column per element, everything broadcasts against `w`."""
    a, b = np.ones(1, complex), rs + 0j        # Vsource = a V + b I at the current node
    for k in range(vals.shape[1]):
        z = 1j * w * vals[:, k, None]
        if (k % 2 == 0) == coil_first:
            b = b + a * z
        else:
            a = a + b * z
    return 1 / np.abs(a + b / rl)


def holds(vals, coil_first, rs, rl, pb, sb):
    """Do all rows meet the mask?  Also the least passband and the greatest stopband gain."""
    p, s = gain(vals, coil_first, rs, rl, pb), gain(vals, coil_first, rs, rl, sb)
    return p.min() >= FLOOR and p.max() <= CEIL and s.max() <= LEAK, p.min(), s.max()


def grid(n):
    return 2 * np.pi * np.linspace(1e3, PASS, n), 2 * np.pi * np.geomspace(*STOP, n)


def worst(design, coil_first, n):
    pb, sb = grid(n)
    r = [holds(design * CORNERS, coil_first, rs, rl, pb, sb) for rs in RS for rl in RL]
    return all(x[0] for x in r), min(x[1] for x in r), max(x[2] for x in r)


def monte_carlo(design, coil_first, rng, n=201):
    """10,000 circuits.  Batches stop early once one fails."""
    pb, sb = grid(n)
    lo, hi = 9.0, 0.0
    for _ in range(SAMPLES // 500):
        v = design * rng.uniform(1 - TOL, 1 + TOL, (500, 7))
        rs, rl = rng.uniform(*RS, (500, 1)), rng.uniform(*RL, (500, 1))
        ok, l, h = holds(v, coil_first, rs, rl, pb, sb)
        lo, hi = min(lo, l), max(hi, h)
        if not ok:
            return False, lo, hi
    return True, lo, hi


def show(design, coil_first):
    return " ".join(f"{v * 1e6:.3g}uH" if (k % 2 == 0) == coil_first else f"{v * 1e9:.3g}nF"
                    for k, v in enumerate(design))


def sweep():
    ripples = (0.01, 0.02, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.4, 0.5, 0.75, 1.0)
    families = [(f"Chebyshev {r} dB", chebyshev(7, r)) for r in ripples] + [("Butterworth", butterworth(7))]
    cutoffs = np.arange(1.00, 1.5001, 0.01) * 1e6
    choices, designs = 0, {}
    for name, g in families:
        for fc in cutoffs:
            for coil_first in (True, False):
                w = 2 * np.pi * fc
                d = tuple(round_e24(x * R0 / w if (k % 2 == 0) == coil_first else x / (R0 * w))
                          for k, x in enumerate(g))
                choices += 1
                designs.setdefault((d, coil_first), []).append(f"{name}, {fc / 1e6:.2f} MHz")
    rng = np.random.default_rng(42)
    nominal = passed = 0
    survivors = []
    for (d, coil_first), origin in designs.items():
        d = np.array(d)
        if not holds(d[None, :], coil_first, R0, R0, *grid(401))[0]:
            continue
        nominal += len(origin)
        ok, mc_lo, mc_hi = monte_carlo(d, coil_first, rng)
        if ok:
            passed += len(origin)
            survivors.append((d, coil_first, origin, mc_lo, mc_hi, worst(d, coil_first, 1500)))
    print(f"{choices} prototypes (ripple, cutoff, first element), {len(designs)} different designs after rounding")
    print(f"meet the mask with nominal values: {nominal} prototypes")
    print(f"pass a {SAMPLES}-sample Monte Carlo: {passed} prototypes, {len(survivors)} designs")
    good = [s for s in survivors if s[5][0]]
    print(f"hold in the worst case: {sum(len(s[2]) for s in good)} prototypes, {len(good)} designs\n")
    print("designs that pass Monte Carlo")
    for d, cf, origin, lo, hi, (ok, wlo, whi) in sorted(survivors, key=lambda s: -s[5][1]):
        print(f"  {'holds' if ok else 'FAILS'}  {show(d, cf)}")
        print(f"         floor {lo:.4f} sampled, {wlo:.4f} worst;  stopband {hi:.3g} sampled, {whi:.3g} worst")
        print(f"         {origin[0]}" + (f" and {len(origin) - 1} more" if len(origin) > 1 else ""))


def one(args):
    unit = {"uH": 1e-6, "nF": 1e-9}
    vals = [re.fullmatch(r"([\d.]+)(uH|nF)", a).groups() for a in args]
    d, cf = np.array([float(x) * unit[u] for x, u in vals]), vals[0][1] == "uH"
    ok, lo, hi = worst(d, cf, 4000)
    _, mlo, mhi = monte_carlo(d, cf, np.random.default_rng(42))
    print(f"{'holds' if ok else 'FAILS'}: floor {lo:.5f}, stopband {hi:.4g} at the worst corner; "
          f"{mlo:.5f} and {mhi:.4g} in Monte Carlo")


if __name__ == "__main__":
    one(sys.argv[1:]) if len(sys.argv) > 1 else sweep()

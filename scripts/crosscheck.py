#!/usr/bin/env python3
"""Independent check of the Lean development, sharing no code with it.

Parses the SPICE decks Lean emits and solves them by modified nodal analysis.

  crosscheck.py random   exact predictions of the Lean evaluator, on random linear circuits
  crosscheck.py designs  worst cases (tolerances, source, load, frequency) of linear designs
  crosscheck.py power    worst cases of circuits with diodes and transistors, using physical device
                         models (Shockley, Ebers-Moll, square law) chosen inside their contracts

An optional second argument names a JSON file to read instead of the one in out/.

Worst cases are searched for at the corners of all ranges, at random points and on a frequency grid,
and then by climbing from the worst points found. A design with a "maxStress" also has the ratings of its
parts checked: no part may see more than that fraction of any of its ratings.
"""
import json
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import NamedTuple

import numpy as np

OUT = Path(__file__).resolve().parent.parent / "out"
VT = 0.025852


def load_cases(path):
    """Numbers are exported as exact fractions "p/q"."""
    def conv(x):
        if isinstance(x, dict):
            return {k: conv(v) for k, v in x.items()}
        if isinstance(x, list):
            return [conv(v) for v in x]
        if isinstance(x, str) and re.fullmatch(r"-?\d+/\d+", x):
            return float(Fraction(x))
        return x
    return conv(json.loads(Path(path).read_text()))


class Elem(NamedTuple):
    kind: str       # first letter of its card
    nodes: tuple
    value: float
    tol: float
    params: dict    # contract and ratings, from the comment
    name: str


def parse(deck):
    """-> (elements, output node)"""
    out = int(re.search(r"out=(\d+)", deck).group(1))
    elems = []
    for line in deck.splitlines():
        body, _, comment = line.partition(";")
        f = body.split()
        if not f or f[0][0] in "*.":
            continue
        kind = f[0][0]
        params = {k: float(v) for k, v in re.findall(r"(\w+)=([-\d.]+)", comment)}
        value, tol = 0.0, 0.0
        if kind == "E":  # Ename out 0 plus minus gain -> plus, minus, out
            nodes = int(f[3]), int(f[4]), int(f[1])
        elif kind in "RCL":
            nodes, value, tol = (int(f[1]), int(f[2])), float(f[3]), params["tol"] / 100
        elif kind == "V":
            nodes = int(f[1]),
        elif kind == "D":
            nodes = int(f[1]), int(f[2])
        elif kind in "QM":
            nodes = int(f[1]), int(f[2]), int(f[3])
        else:
            raise ValueError(f"unknown card: {line}")
        elems.append(Elem(kind, nodes, value, tol, params, f[0]))
    return elems, out


class System:
    """Batched MNA matrix. Unknowns: node voltages, one internal node per diode and transistor, a
    branch current per op-amp, inductor, supply and for the source."""

    def __init__(self, elems, out, values, w, vs, zs, sink=0, rload=None, vcc=None, gmin=0.0, dtype=complex):
        b = values.shape[0]
        nodes = max([out, 1] + [max(e[1]) for e in elems])
        inner = [i for i, e in enumerate(elems) if e[0] in "DQ"]
        branch = [i for i, e in enumerate(elems) if e[0] in "ELV"]
        self.inner = {i: nodes + k for k, i in enumerate(inner)}
        self.n = nodes + len(inner)
        self.branch = {i: self.n + k for k, i in enumerate(branch)}
        self.size = self.n + len(branch) + 1
        self.A = np.zeros((b, self.size, self.size), dtype)
        self.rhs = np.zeros((b, self.size), dtype)
        for k in range(self.n):
            self.A[:, k, k] += gmin
        for i, (kind, nd, *_) in enumerate(elems):
            nd = [k - 1 for k in nd]
            if kind in "RC":
                self.admittance(nd[0], nd[1], 1 / values[:, i] if kind == "R" else
                                (1j * w * values[:, i] if dtype is complex else 0.0))
                continue
            if kind not in "ELV":
                continue
            row = self.branch[i]
            if kind == "E":     # ideal: V+ = V-, output current enters node o
                self.add(nd[2], row, -1)
                self.add(row, nd[0], 1)
                self.add(row, nd[1], -1)
            elif kind == "L":   # va - vb = jwL i, a short at DC
                self.add(nd[0], row, 1)
                self.add(nd[1], row, -1)
                self.add(row, nd[0], 1)
                self.add(row, nd[1], -1)
                if dtype is complex:
                    self.add(row, row, -1j * w * values[:, i])
            else:               # supply
                self.add(nd[0], row, -1)
                self.add(row, nd[0], 1)
                self.rhs[:, row] = vcc
        self.s = self.size - 1  # source: v1 + zs i = vs, i enters node 1
        self.add(0, self.s, -1)
        self.add(self.s, 0, 1)
        self.add(self.s, self.s, zs)
        self.rhs[:, self.s] = vs
        self.rhs[:, out - 1] -= sink
        if rload is not None:
            self.admittance(out - 1, -1, 1 / rload)
        self.out = out - 1

    def add(self, i, j, x):
        if i >= 0 and j >= 0:
            self.A[:, i, j] += x

    def admittance(self, p, q, y):
        self.add(p, p, y)
        self.add(q, q, y)
        self.add(p, q, -y)
        self.add(q, p, -y)


def solve(*args, **kw):
    """Linear solution: node voltages (index = node - 1), source current, inductor currents."""
    m = System(*args, **kw)
    x = np.linalg.solve(m.A, m.rhs[..., None])[..., 0]
    return x[:, :m.n], x[:, m.s], {i: x[:, k] for i, k in m.branch.items()}


# ---------------------------------------------------------------- linear modes

def random_mode(path=OUT / "random.json"):
    cases = load_cases(path)
    worst, compared, skipped = 0.0, 0, 0
    for k, c in enumerate(cases):
        elems, out = parse(c["deck"])
        val = np.array([[e.value for e in elems]])
        one, zero = np.ones(1), np.zeros(1)
        zs = np.full(1, float(c["zs"]))
        load = c.get("load")
        load = None if load is None else np.full(1, float(load))

        floors = {"g": 1e-7, "z": 1e-3, "gin": 1e-7}   # below this, compare absolutely

        def measure(f, w, vs, sink, floor=0.0):
            """Quantity f(v, i); nan if the circuit does not determine it (floating node, shorted
            source). A tiny leak to ground at every node must not make a difference."""
            got = []
            for leak in (1e-16, 1e-15):
                try:
                    v, i, _ = solve(elems, out, val, np.full(1, w), vs, zs, sink, load, gmin=leak)
                except np.linalg.LinAlgError:
                    return np.nan
                with np.errstate(all="ignore"):
                    got.append(f(v[0], i[0]))
            if not np.isfinite(got[0]) or abs(got[0] - got[1]) > 1e-6 * max(abs(got[0]), floor):
                return np.nan
            return got[0]

        pairs = []
        if c["g"] is not None:
            pairs.append(("g", measure(lambda v, i: v[out - 1], 0.0, one, 0, floors["g"]), c["g"]))
        if c["z"] is not None:
            pairs.append(("z", measure(lambda v, i: -v[out - 1], 0.0, zero, 1, floors["z"]), c["z"]))
        if c["gin"] is not None:
            pairs.append(("gin", measure(lambda v, i: i / v[0], 0.0, one, 0, floors["gin"]), c["gin"]))
        for w, att in c["ac"]:
            if att is not None:
                pairs.append((f"atten@{w}", measure(lambda v, i: 1 / abs(v[out - 1]) ** 2, w, one, 0), att))
        skipped += 3 + len(c["ac"]) - len(pairs)
        for what, got, want in pairs:
            err = abs(got - want) / max(abs(want), floors.get(what, 0))
            assert err < 1e-6, f"case {k} {what}: simulated {got}, Lean says {want}, zs={c['zs']} load={c.get('load')}\n{c['deck']}"
            worst = max(worst, err)
            compared += 1
    print(f"random: {len(cases)} circuits, {compared} predictions agree "
          f"(worst relative error {worst:.1e}; {skipped} undefined by Lean)")


# ---------------------------------------------------------------- searching for the worst case

class Cube:
    """Everything that can vary in a design, as coordinates in [0, 1]. Each method adds coordinates and
    returns the function that reads their meaning off a batch of points."""

    def __init__(self):
        self.dim = 0

    def coordinates(self, n):
        self.dim += n
        k = slice(self.dim - n, self.dim)
        return lambda u: u[:, k]

    def range(self, lo, hi):
        if lo == hi:
            return lambda u: np.full(len(u), lo)
        t = self.coordinates(1)
        return lambda u: lo + (hi - lo) * t(u)[:, 0]

    def log_range(self, lo, hi):
        """Logarithmic over at most six decades below `hi`, and `lo` itself at 0."""
        if lo == hi:
            return self.range(lo, hi)
        t = self.coordinates(1)
        least = max(lo, hi * 1e-6)
        return lambda u: np.where(t(u)[:, 0] == 0, lo, least * (hi / least) ** t(u)[:, 0])

    def values(self, elems):
        """Component values within tolerance, one column per element."""
        cols = [self.range(e.value * (1 - e.tol), e.value * (1 + e.tol)) for e in elems]
        return lambda u: np.stack([c(u) for c in cols], axis=1)

    def points(self, rng, n):
        """Corners (all of them if at most n/2, otherwise a random choice), then points with some
        coordinates at an end and the others anywhere."""
        if 2 ** self.dim <= n // 2:
            corners = (np.arange(2 ** self.dim)[:, None] >> np.arange(self.dim)) & 1
        else:
            corners = rng.integers(0, 2, (n // 2, self.dim))
        inside = rng.uniform(0, 1, (n - len(corners), self.dim))
        at_end = rng.uniform(0, 1, inside.shape) < rng.uniform(0, 1, (len(inside), 1))
        return np.concatenate([corners, np.where(at_end, np.round(inside), inside)]).astype(float)


def search(evaluate, points, goals, climbers=4, rounds=16, grid=1):
    """Least and greatest value seen of every quantity. `evaluate` maps points to {name: values}, nan
    where it has no answer. `goals` lists (name, sign): climb towards large values of sign * name, from
    the best point in each of `climbers` parts of the batch, one coordinate at a time, either straight
    to an end of its range or by a step that shrinks when nothing helps.
    With `grid` > 1 the last coordinate is a frequency: every point is tried at that many frequencies
    and then tuned to its own worst one. Without that, a corner whose sharp resonance falls between grid
    points would look harmless."""
    seen = {}

    def look(u):
        found = evaluate(u)
        for name, x in found.items():
            x = x[~np.isnan(x)]
            lo, hi = seen.get(name, (np.inf, -np.inf))
            seen[name] = min(lo, x.min(initial=np.inf)), max(hi, x.max(initial=-np.inf))
        return found

    def height(found, goal, k):
        return np.nan_to_num(goal[1] * found[goal[0]][k], nan=-np.inf)

    def at_frequencies(t):
        """The points, each at its own row of frequencies."""
        u = np.repeat(points, t.shape[1], axis=0)
        u[:, -1] = t.ravel()
        return u

    def tune(h):
        """The points at their worst frequency, by zooming in around the best of the grid."""
        t = np.linspace(0, 1, grid)[h.reshape(-1, grid).argmax(axis=1)]
        width, rows = 1 / (grid - 1), np.arange(len(points))
        for _ in range(5):
            near = np.clip(t[:, None] + width * np.linspace(-1, 1, 9), 0, 1)
            h = height(look(at_frequencies(near)), goal, slice(None)).reshape(near.shape)
            t, width = near[rows, h.argmax(axis=1)], width / 4
        return at_frequencies(t[:, None]), h.max(axis=1)

    found = look(points if grid == 1 else at_frequencies(np.tile(np.linspace(0, 1, grid), (len(points), 1))))
    at, best, aims = [], [], []
    for goal in goals:
        start, h = points, height(found, goal, slice(None))
        if grid > 1:
            start, h = tune(h)
        for part in np.array_split(np.arange(len(start)), min(climbers, len(start))):
            at.append(start[part[h[part].argmax()]])
            best.append(h[part].max())
            aims.append(goal)
    dim = points.shape[1]
    if not aims or not dim:
        return seen
    at, step = np.array(at), np.full(len(at), 0.25)
    axis = np.arange(dim)
    for _ in range(rounds):
        trial = np.tile(at[:, None, None], (1, 4, dim, 1))   # climber, kind of move, axis moved, point
        trial[:, 0, axis, axis] = 0
        trial[:, 1, axis, axis] = 1
        trial[:, 2, axis, axis] = np.maximum(at - step[:, None], 0)
        trial[:, 3, axis, axis] = np.minimum(at + step[:, None], 1)
        found = look(trial.reshape(-1, dim))
        for c, goal in enumerate(aims):
            h = height(found, goal, slice(c * 4 * dim, (c + 1) * 4 * dim))
            if h.max() > best[c]:
                at[c], best[c] = trial[c].reshape(-1, dim)[h.argmax()], h.max()
            else:
                step[c] /= 3
    return seen


# ---------------------------------------------------------------- ratings

# What may not be exceeded, per kind of element: quantity, name of the rating in the deck, unit.
RATINGS = {
    "R": [("power", "max", "W")],
    "C": [("voltage", "max", "V")],
    "L": [("current", "max", "A")],
    "D": [("power", "pmax", "W"), ("current", "imax", "A")],
    "Q": [("power", "pmax", "W"), ("vce", "vcemax", "V"), ("emitter current", "iemax", "A")],
    "M": [("power", "pmax", "W"), ("vds", "vdsmax", "V"), ("current", "idmax", "A"), ("vgs", "vgsmax", "V")],
}


def ratings(elems):
    """{(part, quantity): (rating, unit)}. Only resistors, capacitors and inductors may lack one."""
    return {(e.name, what): (e.params[key], unit) for e in elems for what, key, unit in RATINGS.get(e.kind, [])
            if e.kind in "DQM" or key in e.params}


def stress(elems, val, v, current, ac=False):
    """{(part, quantity): values}, from node voltages and the currents of inductors, diodes, transistors
    (base, collector) and MOSFETs. With `ac`, voltages and currents are complex amplitudes: capacitors
    and inductors have to stand the peak, resistors heat up by the average, half the peak power."""
    s = {}
    for i, e in enumerate(elems):
        if e.kind not in RATINGS:
            continue
        at = [v[:, n - 1] if n else np.zeros(len(v)) for n in e.nodes]
        if e.kind == "R":
            s[e.name, "power"] = abs(at[0] - at[1]) ** 2 / val[:, i] / (2 if ac else 1)
        elif e.kind == "C":
            s[e.name, "voltage"] = abs(at[0] - at[1])
        elif e.kind == "L":
            s[e.name, "current"] = abs(current[i])
        elif e.kind == "D":
            s[e.name, "power"] = (at[0] - at[1]) * current[i]
            s[e.name, "current"] = current[i]
        elif e.kind == "Q":
            ib, ic = current[i]
            s[e.name, "power"] = (at[1] - at[2]) * ib + (at[0] - at[2]) * ic
            s[e.name, "vce"] = at[0] - at[2]
            s[e.name, "emitter current"] = ib + ic
        else:
            s[e.name, "power"] = (at[0] - at[2]) * current[i]
            s[e.name, "vds"] = at[0] - at[2]
            s[e.name, "current"] = current[i]
            s[e.name, "vgs"] = at[1] - at[2]
    return s


class Report:
    """Collects the extremes found in each part of a specification and compares them with the limits."""

    def __init__(self, design, elems):
        self.maxStress = design.get("maxStress")
        self.ratings = {} if self.maxStress is None else ratings(elems)
        self.lines, self.good = [], True
        if self.maxStress is not None:
            for e in elems:
                if e.kind in "RCL" and "max" not in e.params:
                    self.good = False
                    self.lines.append(f"{e.name + ' has no rating':36s}   <- violated")
        self.stress = {}    # (part, quantity) -> (greatest value, where)

    def explore(self, where, evaluate, points, limits, **options):
        """`limits` maps names to (lo, hi, slack)."""
        goals = [(name, sign) for name, (lo, hi, _) in limits.items() for sign in (1, -1)
                 if np.isfinite(hi if sign > 0 else lo)]
        seen = search(evaluate, points, goals + [(name, 1) for name in self.ratings], **options)
        for name, (lo, hi, slack) in limits.items():
            a, b = seen[name]
            slack += 1e-9 * max([abs(x) for x in (lo, hi) if np.isfinite(x)], default=0)
            ok = lo - slack <= a and b <= hi + slack
            self.good &= ok
            self.lines.append(f"{where + name:36s} [{a:.5g}, {b:.5g}]{'' if ok else '   <- violated'}")
        for name in self.ratings:
            if name not in self.stress or seen[name][1] > self.stress[name][0]:
                self.stress[name] = seen[name][1], where

    def finish(self):
        """Ratings are judged at the end, over all parts of the specification."""
        for (part, what), (x, where) in self.stress.items():
            rating, unit = self.ratings[part, what]
            ok = x <= self.maxStress * rating * (1 + 1e-6)   # the operating points are not exact
            self.good &= ok
            self.lines.append(f"{part + ' ' + what:36s} {x:.4g} {unit} = {100 * x / rating:.1f} % of {rating:.4g} {unit}, "
                              f"allowed {100 * self.maxStress:g} % ({where.strip(' :')}){'' if ok else '   <- violated'}")
        return self

    def show(self, name, accepted):
        """Prints the verdict and says whether Lean and the simulation agree."""
        print(f"{'ok ' if self.good == accepted else 'BAD'} {name}: Lean {'accepts' if accepted else 'rejects'}, "
              f"simulation {'finds no violation' if self.good else 'finds a violation'}")
        for line in self.lines:
            print("      " + line)
        return self.good == accepted


# ---------------------------------------------------------------- linear designs

def check_linear(d):
    rng = np.random.default_rng(0)
    elems, out = parse(d["deck"])
    r = Report(d, elems)

    def setup():
        cube = Cube()
        load = cube.range(*d["load"]) if d.get("load") else lambda u: None
        return cube, cube.values(elems), cube.range(*d["sourceZ"]), load

    leak = 1e-16   # siemens from every node to ground: a series capacitor may leave a node floating
    cube, value, Z, load = setup()
    E = cube.range(*d["source"])

    def dc(u):
        val, z, one, zero = value(u), Z(u), np.ones(len(u)), np.zeros(len(u))
        v, i, il = solve(elems, out, val, zero, one, z, 0, load(u), gmin=leak)
        v, i, e = v.real, i.real, E(u)
        found = {"gain": v[:, out - 1], "vout": v[:, out - 1] * e, "gin": i / v[:, 0]}
        found["zout"] = -solve(elems, out, val, zero, zero, z, 1, load(u), gmin=leak)[0][:, out - 1].real
        for x in elems:
            if x.kind == "E":
                found[f"rails {x.name}"] = v[:, x.nodes[2] - 1] * e
        if r.ratings:
            found |= stress(elems, val, v * e[:, None], {k: x.real * e for k, x in il.items()})
        return found

    limits = {}
    if d["gain"]:
        limits["gain"] = *d["gain"], 1e-12
    if d["vout"]:
        limits["vout"] = *d["vout"], 1e-12
    if d["zoutMax"] is not None:
        limits["zout"] = 0, d["zoutMax"], 1e-9
    if d["zinMin"] is not None:
        limits["gin"] = 0, 1 / d["zinMin"], 1e-15
    if d["rails"]:
        limits |= {f"rails {x.name}": (*d["rails"], 0) for x in elems if x.kind == "E"}
    r.explore("DC ", dc, cube.points(rng, 6000), limits)

    # The response in each band, then the stress wherever the source may drive: over the whole span of the bands
    # unless the design says otherwise.
    freqs = [f for b in d["bands"] for f in b["freq"]]
    span = [{"freq": (min(freqs), max(freqs)), "amplitude": max(abs(x) for x in d["source"])}] if freqs else []
    rated, r.ratings = r.ratings, {}
    sweeps = [(b["freq"], {"|H|": (*b["gain"], 0)}, 1) for b in d["bands"]]
    sweeps += [(x["freq"], {}, x["amplitude"]) for x in (d.get("drives") or span) if rated]
    for freq, limits, amplitude in sweeps:
        r.ratings = {} if limits else rated
        cube, value, Z, load = setup()
        f = cube.log_range(*freq)

        def ac(u):
            val = value(u)
            v, _, il = solve(elems, out, val, 2 * np.pi * f(u), np.ones(len(u)), Z(u), 0, load(u), gmin=leak)
            found = {"|H|": abs(v[:, out - 1])}
            if r.ratings:
                found |= stress(elems, val, v * amplitude, {k: x * amplitude for k, x in il.items()}, ac=True)
            return found

        name = f"{freq[0]:g}-{freq[1]:g} Hz "
        grid = 120 if freq[0] < freq[1] else 1
        r.explore(name, ac, cube.points(rng, 600), limits, grid=grid)
    r.ratings = rated
    return r.finish()


def designs_mode(path=OUT / "designs.json"):
    agree = [check_linear(d).show(d["name"], d["accepted"]) for d in load_cases(path)]
    assert all(agree), "Lean and the simulator disagree"


# ---------------------------------------------------------------- physical devices
# Each model takes its parameters from points of a unit cube, which it maps into the contract. It evaluates currents
# and conductances, and can check its own curve against the contract on a grid. `notes` collects contracts no real part meets.

def limit_junction(new, old, nvt, vcrit):
    """SPICE's pnjlim: slow down steps that would explode the exponential."""
    big = (new > vcrit) & (abs(new - old) > 2 * nvt)
    step = np.where(old > 0, 1 + (new - old) / nvt, 1)
    lim = np.where(old > 0, np.where(step > 0, old + nvt * np.log(np.maximum(step, 1e-300)), vcrit), vcrit)
    return np.where(big, lim, new)


class DiodeModel:
    """i = leak (exp((vj - v0)/nVt) - exp(-v0/nVt)), v = vj + Rs i, so that v(leak) = v0. Zeners are
    simply steep. The log and resistive parts share the drop between leak and imax."""
    AXES = 3   # lowest or highest curve, steepest or flattest, exponential or resistive

    def __init__(self, c, u):
        self.c = c
        dec = np.log(c["imax"] / c["leak"])
        span = c["vmax"] - c["vmin"]
        a, b, share = u.T
        floor = min(1e-3, span / (20 * dec))  # smallest nVt
        rmin = min(1e-3, span / 100 / c["imax"])
        least = 2 * floor * dec + 2 * rmin * c["imax"]
        lo = c["vmin"] + a * (span - least)              # v(leak)
        hi = lo + least + b * (c["vmax"] - lo - least)   # v(imax)
        self.nvt = np.maximum(floor, share * (hi - lo) / dec)
        self.nvt = np.minimum(self.nvt, (hi - lo - rmin * c["imax"]) / dec)
        self.rs = np.maximum((hi - lo - self.nvt * dec) / (c["imax"] - c["leak"]), rmin)
        self.v0 = lo - self.rs * c["leak"]

    def current(self, vj, k=slice(None)):
        e = np.exp(np.minimum((vj - self.v0[k]) / self.nvt[k], 200))
        i = self.c["leak"] * (e - np.exp(-self.v0[k] / self.nvt[k]))
        return i, self.c["leak"] * e / self.nvt[k]

    def conforms(self):
        c = self.c
        i = np.concatenate([np.geomspace(c["leak"] * 1e-4, c["imax"], 60), [c["leak"], c["imax"]]])
        v = self.v0[:, None] + self.nvt[:, None] * np.log(
            i / c["leak"] + np.exp(-self.v0 / self.nvt)[:, None]) + self.rs[:, None] * i
        eps = 1e-6
        ok = ((v >= -eps) & (v <= c["vmax"] + eps) & (i <= c["leak"])) | \
             ((v >= c["vmin"] - eps) & (v <= c["vmax"] + eps) & (i >= c["leak"]))
        return bool(ok.all())


class BjtModel:
    """Ebers-Moll transport model with a base resistance."""
    AXES = 5   # forward beta, threshold, base resistance, reverse beta, temperature

    def __init__(self, c, u, notes):
        self.c = c
        bmin, bmax = c["betamin"], c["betamax"]
        if bmax * c["leak"] > c["leakc"] * (1 + 1e-9):
            notes.add("NPN leakc < betamax*leak: a high-beta part exceeds leakc before leak")
            bmax = max(bmin, c["leakc"] / c["leak"])
        a, b, h, r, t = u.T
        n = len(u)
        self.br = 0.5 + 4.5 * r
        # vbe is lowest, for a given base current, at vce = 0, and highest in the active region
        def span(nvt):
            lo = c["leak"] / (1 / (bmin + a * (bmax - bmin)) + 1 / self.br)
            # in deep saturation the forward junction carries up to (1 + br) iemax
            return nvt * np.log(c["iemax"] * (1 + self.br) / lo)
        nvt = VT * (1 + 0.1 * t)
        width = c["vbemax"] - c["vbemin"]
        need = span(np.full(n, VT)).max()
        if need > width:
            notes.add(f"NPN vbe window {width*1e3:.0f} mV is narrower than the {need*1e3:.0f} mV a room-temperature "
                      "junction needs between leak and iemax")
        nvt = np.minimum(nvt, 0.97 * width / (span(np.ones(n))))
        self.nvt = nvt
        # beta at vce = vcesat must still be at least betamin
        x = np.exp(-c["vcesat"] / nvt)
        want = bmin + a * (bmax - bmin)
        def beta(bf):
            return (1 - x - x / self.br) / (1 / bf + x / self.br)
        bf = want.copy()
        for _ in range(60):
            bf = np.where(beta(bf) < bmin, bf * 1.02, bf)
        if (beta(bf) < bmin).any():
            notes.add("NPN vcesat too small for betamin: transistor is not yet active there")
        self.bf = np.minimum(bf, bmax)
        slack = width - span(nvt)
        lo = c["vbemin"] + b * slack * 0.999
        icc = c["leak"] / (1 / self.bf + 1 / self.br)
        self.v0, self.i0 = lo, icc           # icc = i0 exp((vbe' - v0)/nvt)
        # base resistance: the remaining window, spent at ib = iemax (deep saturation)
        rest = c["vbemax"] - (lo + span(nvt))
        self.rb = np.maximum(h * rest / c["iemax"], 1e-3)

    def currents(self, vbe, vbc, k=slice(None)):
        nvt, i0, v0 = self.nvt[k], self.i0[k], self.v0[k]
        ef = i0 * np.exp(np.minimum((vbe - v0) / nvt, 100))
        er = i0 * np.exp(np.minimum((vbc - v0) / nvt, 100))
        off = i0 * np.exp(-v0 / nvt)
        f, r = ef - off, er - off
        bf, br = self.bf[k], self.br[k]
        ib = f / bf + r / br
        ic = f - r - r / br
        # d ib/d vbe, d ib/d vbc, d ic/d vbe, d ic/d vbc
        return ib, ic, ef / nvt / bf, er / nvt / br, ef / nvt, -er / nvt * (1 + 1 / br)

    def conforms(self, stats):
        c = self.c
        u = np.linspace(-0.25, 1.3, 90)[None, :, None] * (c["vbemax"] - c["vbemin"]) + c["vbemin"]
        vce = np.concatenate([[0], np.geomspace(1e-3, c["vcesat"], 10), [c["vcesat"] * 1.01, 1, 5]])[None, None, :]
        k = (slice(None), None, None)
        ib, ic, *_ = self.currents(u, u - vce, k)
        vbe = u + self.rb[k] * ib
        vce = np.broadcast_to(vce, vbe.shape)
        eps = 1e-6
        def le(x, y):
            return x <= y + eps * (abs(x) + abs(y)) + 1e-15
        off = le(vbe, c["vbemax"]) & le(ib, c["leak"]) & le(ic, c["leakc"])
        cond = le(c["vbemin"], vbe) & le(vbe, c["vbemax"]) & le(c["leak"], ib) & le(ic, c["betamax"] * ib)
        active = cond & le(c["betamin"] * ib, ic) & le(c["vcesat"], vce)
        sat = cond & le(vce, c["vcesat"])
        over = c["iemax"] < ib + ic
        quadrant = (vbe >= 0) & (ib >= 0) & (ic >= 0)
        stats["ib<0 at vbe>=0"] = min(stats.get("ib<0 at vbe>=0", 0), float(np.where(vbe >= 0, ib, 0).min()))
        return bool((off | active | sat | over | ~quadrant).all())


class MosModel:
    """Square law with a threshold between vth and von, and a leakage conductance."""
    AXES = 3   # threshold, on-resistance, leakage

    def __init__(self, c, u, vds_max):
        self.c = c
        t, r, h = u.T
        self.vt = c["vth"] + 0.9 * t * (c["von"] - c["vth"])
        ron = c["ron"] * (0.05 + 0.95 * r)
        vov = c["von"] - self.vt
        vds = ron * c["idmax"]
        self.k = np.maximum(1 / (ron * (vov - np.minimum(vds, vov) / 2)), 2 * c["idmax"] / vov ** 2)
        self.gl = h * c["leak"] / max(vds_max, 1e-3)

    def current(self, vgs, vds, k=slice(None)):
        vt, kp, gl = self.vt[k], self.k[k], self.gl[k]
        vov = np.maximum(vgs - vt, 0)
        x = np.clip(vds, None, vov)
        i = kp * (vov * x - x * x / 2)
        gds = np.where(vds < vov, kp * (vov - vds), 0) + gl
        gm = np.where(vov > 0, kp * x, 0)
        return i + gl * vds, gm, gds

    def conforms(self, vds_max):
        c = self.c
        k = (slice(None), None, None)
        vgs = np.linspace(0, c["vgsmax"], 60)[None, :, None]
        vds = np.concatenate([np.geomspace(1e-4, max(vds_max, 1e-2), 40)])[None, None, :]
        i, _, _ = self.current(vgs, vds, k)
        e = 1 + 1e-9
        ok = ((vgs <= c["vth"]) & (i <= c["leak"] * e)) | ((vgs >= c["vth"]) & (vgs <= c["von"])) | \
             ((vgs >= c["von"]) & (vds <= c["ron"] * i * e)) | (i > c["idmax"])
        return bool(ok.all())


def newton(elems, out, val, vs, zs, vcc, sink, models, steps):
    """Batched DC operating points with source stepping. Returns x, system, converged mask."""
    n = val.shape[0]
    m = System(elems, out, val, None, vs, zs, sink, vcc=vcc, gmin=1e-12, dtype=float)
    x = np.zeros((n, m.size))
    last = {i: None for i in models}   # previous controlling voltages, for limiting
    for i, (kind, *_) in enumerate(elems):
        if i in models:
            last[i] = np.zeros((n, 2))
    def volt(xx, node):
        return xx[:, node] if node >= 0 else 0.0
    done = np.zeros(n, bool)
    for level in np.linspace(1 / steps, 1, steps):
        done[:] = False
        for it in range(150 if level < 1 else 400):
            k = np.flatnonzero(~done)
            if not len(k):
                break
            A, rhs = m.A[k].copy(), m.rhs[k] * level
            xk = x[k]
            moving = np.zeros(len(k), bool)   # linearised away from the iterate
            r = np.arange(len(k))
            def stamp(i, j, g):
                if i >= 0 and j >= 0:
                    A[r, i, j] += g
            def inject(node, i):
                if node >= 0:
                    rhs[r, node] -= i
            damp = 1.0 if it < 60 else 0.5 if it < 150 else 0.2
            for i, mod in models.items():
                kind, nd = elems[i][0], [q - 1 for q in elems[i][1]]
                old = last[i][k]
                if kind == "D":
                    a, b = nd
                    j = m.inner[i]
                    gs = 1 / mod.rs[k]
                    stamp(a, a, gs); stamp(j, j, gs); stamp(a, j, -gs); stamp(j, a, -gs)
                    raw = vj = volt(xk, j) - volt(xk, b)
                    vj = old[:, 0] + damp * (vj - old[:, 0])
                    vj = limit_junction(vj, old[:, 0], mod.nvt[k], mod.v0[k])
                    moving |= abs(vj - raw) > 1e-7
                    cur, g = mod.current(vj, k)
                    ieq = cur - g * vj
                    stamp(j, j, g); stamp(b, b, g); stamp(j, b, -g); stamp(b, j, -g)
                    inject(j, ieq); inject(b, -ieq)
                    last[i][k, 0] = vj
                elif kind == "Q":
                    c, b, e = nd
                    j = m.inner[i]
                    gb = 1 / mod.rb[k]
                    stamp(b, b, gb); stamp(j, j, gb); stamp(b, j, -gb); stamp(j, b, -gb)
                    vbe = volt(xk, j) - volt(xk, e)
                    vbc = volt(xk, j) - volt(xk, c)
                    raw1, raw2 = vbe, vbc
                    vbe = old[:, 0] + damp * (vbe - old[:, 0])
                    vbc = old[:, 1] + damp * (vbc - old[:, 1])
                    vbe = limit_junction(vbe, old[:, 0], mod.nvt[k], mod.v0[k])
                    vbc = limit_junction(vbc, old[:, 1], mod.nvt[k], mod.v0[k])
                    moving |= (abs(vbe - raw1) > 1e-7) | (abs(vbc - raw2) > 1e-7)
                    ib, ic, bbe, bbc, cbe, cbc = mod.currents(vbe, vbc, k)
                    for node, cur, gbe, gbc in ((j, ib, bbe, bbc), (c, ic, cbe, cbc), (e, -(ib + ic), -(bbe + cbe), -(bbc + cbc))):
                        stamp(node, j, gbe + gbc); stamp(node, e, -gbe); stamp(node, c, -gbc)
                        inject(node, cur - gbe * vbe - gbc * vbc)
                    last[i][k, 0], last[i][k, 1] = vbe, vbc
                else:
                    d, g_, s = nd
                    vgs = volt(xk, g_) - volt(xk, s)
                    vds = volt(xk, d) - volt(xk, s)
                    raw1, raw2 = vgs, vds
                    vgs = old[:, 0] + damp * np.clip(vgs - old[:, 0], -1, 1)
                    vds = old[:, 1] + damp * np.clip(vds - old[:, 1], -2, 2)
                    moving |= (abs(vgs - raw1) > 1e-7) | (abs(vds - raw2) > 1e-7)
                    cur, gm, gds = mod.current(vgs, vds, k)
                    stamp(d, g_, gm); stamp(d, s, -(gm + gds)); stamp(d, d, gds)
                    stamp(s, g_, -gm); stamp(s, s, gm + gds); stamp(s, d, -gds)
                    ieq = cur - gm * vgs - gds * vds
                    inject(d, ieq); inject(s, -ieq)
                    last[i][k, 0], last[i][k, 1] = vgs, vds
            # equilibrate rows: conductances span many decades
            scale = np.abs(A).max(axis=2)
            new = np.linalg.solve(A / scale[..., None], (rhs / scale)[..., None])[..., 0]
            delta = np.abs(new - xk)
            nv = m.n
            x[k] = new
            done[k] = ~moving & (delta[:, :nv].max(axis=1) < 1e-7) & (
                delta[:, nv:].max(axis=1) < 1e-11 + 1e-6 * np.abs(new[:, nv:]).max(axis=1))
    return x, m, done


def operating_points(elems, out, val, vs, zs, vcc, sink, models):
    """Newton's method, once more with finer source stepping where it does not converge."""
    x, m, done = newton(elems, out, val, vs, zs, vcc, sink, models, steps=4)
    k = np.flatnonzero(~done)
    if len(k):
        sub = {i: _take(mod, k) for i, mod in models.items()}
        x[k], _, done[k] = newton(elems, out, val[k], vs[k], zs[k], vcc[k], sink[k], sub, steps=40)
    return x, m, done


def device_currents(elems, x, m, models):
    """Current of each inductor, diode and MOSFET, (base, collector) of each transistor. Through the
    series resistances of the models where there is one: those currents satisfy Kirchhoff's law."""
    current = {i: x[:, k] for i, k in m.branch.items()}
    for i, mod in models.items():
        at = [x[:, n - 1] if n else 0.0 for n in elems[i].nodes]
        if elems[i].kind == "D":
            current[i] = (at[0] - x[:, m.inner[i]]) / mod.rs
        elif elems[i].kind == "Q":
            vb = x[:, m.inner[i]]
            current[i] = (at[1] - vb) / mod.rb, mod.currents(vb - at[2], vb - at[0])[1]
        else:
            current[i] = mod.current(at[1] - at[2], at[0] - at[2])[0]
    return current


def check_power(d):
    rng = np.random.default_rng(0)
    elems, out = parse(d["deck"])
    r = Report(d, elems)
    notes, stats, unsolved = set(), {}, 0
    for mode in d["modes"]:
        cube = Cube()
        value = cube.values(elems)
        E, Z, vcc, sink = (cube.range(*mode[k]) for k in ("source", "sourceZ", "supply", "load"))
        kinds = {"D": DiodeModel, "Q": BjtModel, "M": MosModel}
        params = {i: cube.coordinates(kinds[e.kind].AXES) for i, e in enumerate(elems) if e.kind in kinds}
        vds_max = max(mode["supply"][1], mode["source"][1])

        def evaluate(u):
            nonlocal unsolved
            models = {}
            for i, p in params.items():
                c = elems[i].params
                if elems[i].kind == "D":
                    models[i] = DiodeModel(c, p(u))
                    assert models[i].conforms(), f"{d['name']}: sampled diode leaves its contract {c}"
                elif elems[i].kind == "Q":
                    models[i] = BjtModel(c, p(u), notes)
                    if not models[i].conforms(stats):
                        notes.add(f"sampled NPN leaves its contract {c}")
                else:
                    models[i] = MosModel(c, p(u), vds_max)
                    assert models[i].conforms(vds_max), f"{d['name']}: sampled MOSFET leaves its contract {c}"
            val = value(u)
            x, m, done = operating_points(elems, out, val, E(u), Z(u), vcc(u), sink(u), models)
            unsolved += int((~done).sum())
            found = {"vout": x[:, m.out], "iin": x[:, m.s]}
            if r.ratings:
                found |= stress(elems, val, x, device_currents(elems, x, m, models))
            return {name: np.where(done, q, np.nan) for name, q in found.items()}

        # the contracts ignore reverse leakage of junctions; allow for nanoamps
        limits = {"vout": (*(mode["vout"] or (0, np.inf)), 1e-6), "iin": (*(mode["iin"] or (-np.inf, np.inf)), 1e-9)}
        r.explore(f"{mode['name']}: ", evaluate, cube.points(rng, 3000), limits, climbers=2, rounds=12)
    r.finish()
    if unsolved:
        r.good = False
        r.lines.append(f"NOT CONVERGED: {unsolved} operating points")
    r.lines += [f"note: {note}" for note in sorted(notes)]
    if stats.get("ib<0 at vbe>=0", 0) < 0:
        r.lines.append(f"note: reverse base leakage down to {stats['ib<0 at vbe>=0']:.1g} A, outside the contract")
    return r


def power_mode(path=OUT / "power.json"):
    agree = [check_power(d).show(d["name"], d["accepted"]) for d in load_cases(path)]
    assert all(agree), "Lean and the simulator disagree"


def _take(mod, k):
    new = object.__new__(type(mod))
    for name, v in mod.__dict__.items():
        setattr(new, name, v[k] if isinstance(v, np.ndarray) else v)
    return new


if __name__ == "__main__":
    {"random": random_mode, "designs": designs_mode, "power": power_mode}[sys.argv[1]](*sys.argv[2:3])

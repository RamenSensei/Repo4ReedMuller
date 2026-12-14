#!/usr/bin/env python3
"""Check numerical margins in the Reed–Muller manuscript.

From the checks directory, run
  python3 constants.py --output constants.json
  python3 constants.py --check constants.json

Pass --source-dir to select a different directory of TeX sources.

This is a numerical audit. Each formula is transcribed below, with its source
anchor. The estimates reducing the proof to these formulas still require
mathematical review. In particular a positive limiting margin is not a
finite-length bound. No external Python packages or network access are used.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction as F
from pathlib import Path

PREC = 80
DISPLAY = 25


def decimal(q, rounding, digits=PREC):
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = digits, rounding
        return Decimal(q.numerator) / Decimal(q.denominator)


def elementary(q, name, upper):
    """Use monotonicity and a one-neighbor enclosure of a correctly rounded result."""
    arg = decimal(q, ROUND_CEILING if upper else ROUND_FLOOR)
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = PREC, ROUND_HALF_EVEN
        z = getattr(arg, name)()
        return F(z.next_plus() if upper else z.next_minus())


class I:
    """Closed interval with exact rational endpoints."""
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(hi) if hi is not None else self.lo
        if self.lo > self.hi:
            raise ValueError("Reversed interval")

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, b):
        return I(self.lo + b.lo, self.hi + b.hi)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        c = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I(min(c), max(c))

    def __truediv__(self, b):
        if b.lo <= 0 <= b.hi:
            raise ZeroDivisionError("Denominator contains zero")
        return self * I(1/b.hi, 1/b.lo)

    def __pow__(self, b):
        if b.lo == b.hi and b.lo.denominator == 1:
            n = int(b.lo)
            if n < 0:
                return I(1) / (self ** I(-n))
            lo, hi = sorted((self.lo**n, self.hi**n))
            if n > 0 and n % 2 == 0 and self.lo <= 0 <= self.hi:
                lo = F(0)
            return I(lo, hi)
        return (b * self.fn("ln")).fn("exp")

    def fn(self, name):
        if name == "ln" and self.lo <= 0 or name == "sqrt" and self.lo < 0:
            raise ValueError("Domain error for " + name)
        return I(elementary(self.lo, name, False), elementary(self.hi, name, True))

    def show(self):
        if self.lo == self.hi and self.lo.denominator == 1:
            return str(self.lo.numerator)
        lo = str(decimal(self.lo, ROUND_FLOOR, DISPLAY))
        hi = str(decimal(self.hi, ROUND_CEILING, DISPLAY))
        return lo if lo == hi else [lo, hi]


def calculate(raw, env):
    """Parse only the arithmetic subset needed here. Never evaluate TeX or Python code."""
    source = raw.replace("^", "**")
    def visit(n):
        if isinstance(n, ast.Constant):
            return I(F(ast.get_source_segment(source, n)))
        if isinstance(n, ast.Name):
            return env[n.id]
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return -visit(n.operand)
        if isinstance(n, ast.BinOp):
            x, y = visit(n.left), visit(n.right)
            if isinstance(n.op, ast.Add): return x+y
            if isinstance(n.op, ast.Sub): return x-y
            if isinstance(n.op, ast.Mult): return x*y
            if isinstance(n.op, ast.Div): return x/y
            if isinstance(n.op, ast.Pow): return x**y
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            name = n.func.id
            args = [visit(a) for a in n.args]
            if name in ("ln", "exp", "sqrt") and len(args) == 1:
                return args[0].fn(name)
            if name == "log2" and len(args) == 1:
                return args[0].fn("ln") / env["ln2"]
            if name in ("max", "min"):
                op = max if name == "max" else min
                return I(op(x.lo for x in args), op(x.hi for x in args))
        raise ValueError("Unsupported expression " + raw)
    return visit(ast.parse(source, mode="eval").body)


def example():
    # The eight columns are (1, x1, x2, x3), encoded as four-bit integers.
    counts = [0]*9
    for mask in range(256):
        span = {0}
        for x in range(8):
            if (mask >> x) & 1:
                span |= {z ^ (8+x) for z in span}
        if len(span) < 16:
            counts[bin(mask).count("1")] += 1
    return counts


def audit(folder):
    main = folder / "tit.tex"
    if not main.is_file():
        candidates = [p for p in folder.glob("*.tex")
                      if r"\input{coarse}" in p.read_text(encoding="utf-8")]
        if len(candidates) != 1:
            raise FileNotFoundError("Pass --source-dir with the directory containing the TeX files.")
        main = candidates[0]
    paths = [main] + [folder / (s + ".tex") for s in ("coarse", "blocks", "signed", "end")]
    sources = {p.name: p.read_bytes() for p in paths}
    lines = {k: v.decode("utf-8").splitlines() for k, v in sources.items()}
    digests = {k: hashlib.sha256(v).hexdigest() for k, v in sources.items()}
    rows, definitions = [], {}
    counts = example()
    env = {"bad4": I(counts[4]), "badAll": I(sum(counts))}
    source_numbers = []

    def number(file, left, right):
        """Read a unique unsigned number between two literal TeX fragments."""
        filename = main.name if file == "main" else file + ".tex"
        pattern = re.compile(re.escape(left) + r"([0-9]+(?:\.[0-9]+)?)" + re.escape(right))
        hits = [(j, m) for j, text in enumerate(lines[filename], 1)
                for m in pattern.finditer(text)]
        if len(hits) != 1:
            raise ValueError(f"{filename} needs a unique number between {left!r} and {right!r}")
        line, match = hits[0]
        source_numbers.append({"source": filename, "line": line, "anchor": match[0], "literal": match[1]})
        return match[1]

    def define(name, expr):
        if name in env:
            raise ValueError(name)
        env[name] = calculate(expr, env)
        definitions[name] = expr
    def at(file, snippet):
        filename = main.name if file == "main" else file + ".tex"
        hits = [j for j, line in enumerate(lines[filename], 1) if snippet in line]
        if len(hits) != 1:
            raise ValueError(f"{filename} needs a unique anchor for {snippet!r}. Found lines {hits}")
        def check(lhs, rel, rhs, reason, mode="bound"):
            x, y = calculate(lhs, env), calculate(rhs, env)
            if rel not in ("<", ">", "=", "<=", ">="):
                raise ValueError(rel)
            gap = x-y if rel.startswith(">") else y-x
            if rel == "=":
                ok = gap.lo == gap.hi == 0
            elif rel in ("<=", ">="):
                ok = gap.lo >= 0
            else:
                ok = gap.lo > 0
            rows.append({"id": len(rows)+1, "source": filename, "line": hits[0],
                         "anchor": snippet, "purpose": reason, "kind": mode,
                         "formula": f"{lhs} {rel} {rhs}", "lhs": x.show(), "rhs": y.show(),
                         "slack": gap.show(), "pass": ok})
        return check

    define("ln2", "ln(2)")
    define("mu", "10^(-" + number("main", r"\mu=10^{-", "}") + ")")
    define("gamma", number("main", r"\gamma=", r"\mu=1/") + "*mu")
    define("T", number("coarse", r"\ge2^{-", r"\mu d}") + "*mu")
    define("hi", number("coarse", r"\epsilon_{\rm out}=N^{-", r"\mu}") + "*mu")
    define("cent", "1/" + number("coarse", r"\ge N^{-1/", "}"))
    define("mmin", "10^" + number("coarse", r"Let $m\ge10^{", "}"))
    define("dmin", "5*10^" + number("coarse", r"Let $d\ge5\cdot10^{", "}"))
    define("Wmin", "10^12")
    define("dl", "29*mu")           # upper bound on b/m in the center
    define("ep", "1/2500")          # upper bound on W/m
    define("kfac", "2^(-" + number("blocks", r"\kappa&=2^{-", "}a") + ")")
    define("shift", number("coarse", r"t=\lfloor", r"W\rfloor"))
    define("beta", number("coarse", r"\beta=2^{-", "W}"))
    define("width", number("coarse", r"w_*=2^{-", "W}"))
    define("err", number("coarse", r"e_\star=2^{-", "W}"))

    c = at("main", r"\lead{Example.}")
    c("bad4/70", "=", "1/5", "Uniform four-set failure from exhaustive binary rank enumeration", "exact")
    c("badAll/256", "=", "107/256", "Bernoulli half-density failure from all masks", "exact")
    c = at("main", r"\label{main}")
    c("gamma", "=", "1/50000", "Gap exponent", "exact")
    c("gamma*50000", "=", "1", "Number of additional variables per halving", "exact")
    c("1-21*mu", ">", "1/2", "Square-root coupling error is lower order")

    # Threshold constants and the change of order.
    c = at("coarse", r"\label{co:functional}")
    c("2+4", "<=", "4^2", "Bound on pq(b_2+b_1)/b_3 after rationalizing b_2-b_1")
    c = at("coarse", r"\label{co:quantile}")
    c("sqrt(1+ln2)", ">", "5/4", "Lower bound on U when g <= 1/2")
    c("(1-4/5)/8", "=", "1/40", "Integrated slope multiplier", "exact")
    c("40^2", "=", "1600", "Tail denominator", "exact")
    c = at("coarse", r"\label{co:discard}")
    c("2/3+(1/2)/9", "<=", "1", "Squared lower bound on U when 1-g <= 1/2")
    c("(1/2)/3", "=", "1/6", "Linear lower bound on the profile", "exact")
    c("4*6", "=", "24", "Logarithmic slope denominator", "exact")
    c("2*24", "=", "48", "Half-interval denominator", "exact")
    c("128*sqrt(2)/48", ">", "1", "First half covers the full log-reciprocal budget of m")
    c("4*1600", "=", "6400", "Second half of the threshold shift", "exact")
    c("2*128^2/6400", ">", "4", "Quadratic tail constant")
    c = at("coarse", r"\label{co:ratio}")
    c("12/(1-6/200)", "<", "13", "Logarithmic loss per step on the full strip")
    c = at("coarse", r"\label{co:window}")
    c("Wmin^2", "=", "mmin", "Minimum W squared at depth one", "exact")
    c("1-dl", ">", ".999", "Available free coordinates in a mixed minor")
    c("sqrt(cent)", "<", "1/1000", "Upper bound on W/m")
    c("sqrt(cent)", "<", "1/2800", "Upper bound on lambda/W")
    c("ln2-ln(1.000001)", ">", ".69", "Lower bound on -ln(a)/lambda for lambda >= 1")
    c("ln2-ln(.999999)", "<", ".70", "Upper bound on -ln(a)/lambda for lambda >= 1")
    c("2*(.5-.499)^2", "=", "2*mu", "Rate tail if either order is too small", "exact")
    c("2*mu", ">", "cent*ln2", "The discarded tail is below the central cutoff")
    c("shift/1000", "<", ".499", "Both order changes fit on the cube")
    c = at("coarse", r"\label{co:shift}")
    c("shift^2", "<", ".012*.69*.999", "Quadratic cost of the terminal order change")
    c("3*.70/2800+11/Wmin", "<", ".33*(shift-1/Wmin)", "Large-atom bound with the integer floor loss")
    c = at("coarse", r"\label{co:atom}")
    c("2^(1/5)", "<", "6/5", "Positive minimum of 1+z^6/12-z")
    c("5*13", "<", "66", "Exponential majorant for the ratio remainder")
    c("66/200", "=", ".33", "Exponent at the end of the ratio strip", "exact")
    c("ln(12)", "<", "11", "Constant in the large-atom bound")
    c("66/3", "=", "2*11", "Slope in the moment generating function", "exact")
    c("22^2/8", "=", "121/2", "Quadratic moment generating function coefficient", "exact")
    c("(22+121/2)*.012", "<", "1", "Exponential moment is at most 1/a")
    c("2^3/12", "=", "2/3", "Remainder after summation and q^2 <= 2a", "exact")
    c = at("coarse", r"\label{co:pair}")
    c("1+1/4", "=", "5/4", "Majorant of (1+q)/(1+q^2) from the square at 1/2", "exact")
    c("1-(5/4)*(2/3)", ">", "1/100", "Remaining two-orientation margin per a^2")
    c = at("coarse", r"\label{co:raise}")
    c("2/4", "=", "1/2", "Upper-tail coefficient after q >= 2a", "exact")
    c("(2/3)/4", "<", "1/4", "Permitted additive loss on the raised tail")
    c = at("coarse", r"\label{co:choose}")
    c("beta*.69", "=", ".000552", "Logarithmic decay of beta per W", "exact")
    c("ln(200)", "<", "5.30", "Fixed loss converting 2 beta to a^2/100")
    c("5.30/Wmin-.000552", "<", "-1.4/2800", "Uniform exponent margin for the orientation choice")
    c = at("coarse", r"\label{co:checks}")
    c("1/2-1/4", ">", "3/200", "Available checks after imposing the deterministic constraint")
    c = at("coarse", r"\label{co:budget}")
    c("beta", "<", "width", "Displacement is at most beta")
    c("beta*ln2/1000", "<", "1", "Log-reciprocal budget for discarded sites")
    c("err-beta-width", ">", "1/Wmin", "Twice the center error fits in beta times the displacement")
    c("ln(1+exp(-1))", ">", "1/8", "Smoothing gain at distance one in units of width")
    c("err-width", ">", "3/Wmin", "Center error is at most one eighth of the displacement")
    c("mmin/40000^4", ">", "512", "Fourth-power majorant of the polynomial prefactor per variable")
    c("4/40000", "<", "ln2/5000", "Exponential majorant of the fourth power")
    c("shift/2-1/5000", "=", "beta+err", "Exponential budget for the shift", "exact")
    c("128*sqrt(2)/512", "<", "1/2", "Multiplicative budget for the integer floor in t")
    c("4*mmin", ">", "3*ln2", "Gaussian tail below 2^(-3m)")
    c("3", ">", "(beta+err)/1000+1/mmin", "Gaussian tail fits in half the center budget")
    c("3", ">", "beta/1000+.92", "Gaussian tail fits in the outer budget even with b=m")

    # Transitive full cubes. These estimates also feed the local rank calculation.
    c = at("coarse", r"\label{co:fullmean}")
    c("1-1/100-1/10", "=", ".89", "Coefficient of the retention factor in the weighted rate margin", "exact")
    c(".99*6/5-1", "=", ".188", "Constant left by the squared retention factor in the weighted rate margin", "exact")
    c("min(.188,.188+.89-.99)", ">", "0", "Minimum of the concave quadratic at the two endpoints")
    c(".1*(1-.5/100)-1/100", ">", "0", "Strict mark deficit after multiplying by 1-a/100")
    c = at("coarse", r"\label{co:cell}")
    c("(1/200)^2", "=", "1/40000", "Exact upper bound on x squared in the cell argument", "exact")
    c("26/50", "=", ".52", "Logarithmic loss in the retained ratio squared", "exact")
    c("2^(1-.52)", ">", "6/5", "Smallest retained ratio squared relative to a")
    c("2*2.5^2", "=", "12.5", "Exponent of the discarded binomial mass", "exact")
    c("2^(-(12.5-1))", "<", "1/100", "Discarded mass relative to a")
    c("2.5+1/50", "<", "3", "Shifted indices stay inside the ratio strip")
    c("ln2", ">", "1/2", "D_cell squared is at least d/2")
    c("dmin/(4*3000^4)", ">", "128*10^7", "Fourth-power majorant per free variable")
    c("4/3000-(1/50-1/sqrt(dmin/2))*ln2/2", "<", "-1/200", "Discard shift including floor loss, normalized by D_cell")
    c("ln(100)/dmin+1/40000", "<", "1", "Full-cube mark budget")
    c("4*dmin-2*ln2", ">", "7*ln(10)/dmin", "n squared times the Gaussian tail is below 10^(-7)")
    c = at("coarse", r"\label{co:floor}")
    c("dmin/40000", ">", "ln(100)", "Low-rate cutoff below one percent")
    c("6/5", ">", "5^2/100", "The retention factor is at least 5a for tiny rates")
    c("1/5+1/10000", "<", "1/2", "Raised rate in the tiny-rate argument")
    c("10/2-1", "=", "4", "Density gap in units of the tiny-rate cutoff", "exact")
    c("1/(4*(1/2))", "=", "1/2", "Per-site mark at half the sampling density", "exact")
    c("2*10^(-7)", "<", "10^(-5)/2", "Error conversion for n times the smaller rate at least one")
    c("1/40000-T*ln2", ">", "ln(10)/dmin", "Sufficient sampling range in the cell estimate")
    c = at("coarse", r"\label{co:exterior}")
    c("hi*ln2", "<", "1/40000", "Upper endpoint for x squared in the exterior range")
    c("cent*ln2", ">", ".000294^2", "Lower endpoint for x squared in the exterior range")
    c("dmin*cent*ln2", ">", "10^5", "Minimum negative logarithm of the exterior rate")
    c(".0000421", "<", ".1433*.000294", "Linear order increment fits the exterior strip")
    c(".285/200", "=", ".001425", "Maximum rescaled strip parameter", "exact")
    c("12/(1-6*.001425)", "<", "12.12", "Refined one-step comparison")
    c("2*12.12*.285*.1433", "<", ".995", "Retained ratio squared exponent")
    c(".005*10^5", ">", "ln(6/5)", "Conversion from a^.995 to 6a/5")
    c("(2*.71^2-1)*10^5", ">", "ln(100)", "Exterior tail loss relative to a")
    c(".71+.1433", "<", "3*.285", "Shifted exterior indices stay inside the refined strip")
    c("dmin^2/(2*10^8)^3", ">", "128*10^7", "Third-power majorant per ambient variable")
    c(".0000421/2", "=", "21.05*mu", "Linear decay exponent before floor correction", "exact")
    c("3/(2*10^8)+ln2/(2*dmin)", "<", ".05*mu*ln2", "Slack after absorbing the prefactor and integer floor")
    c("2*10^(-7)", "<", "8", "Critical mean prefactor when N times the scale is at least one")

    # Central histories, support recursion, and the two tilt bounds.
    define("db", "28*mu+5*cent")
    define("ds", "27*mu")
    define("A", number("blocks", r"A&=", "W,"))
    define("Amin", "10^10")
    define("slackUnit", "1/10000")        # multiplier of sqrt(m)
    define("sigloss", number("blocks", r"(1+6\delta)\le", "$"))
    define("near", "1/" + number("blocks", r"|p-R_0|\le a/", ","))
    c = at("blocks", r"\label{bl:basics}")
    c("28*mu-2/mmin", ">", "ds", "Label fraction after rounding down to an even integer")
    c("db", "=", "28.625*mu", "Largest central label fraction", "exact")
    c("db", "<", "dl", "Slack in the rounded label-fraction bound")
    c("1-8*dl", ">", ".99", "Fraction of free bits after cell subdivision")
    c(".92*28", "=", "25.76", "Coefficient of mu times m in the initial exponent", "exact")
    c(".92*5-3", "=", "1.6", "Coefficient of lambda in the initial exponent", "exact")
    c(".92*2", "<", "2", "Even-floor correction in the width exponent")
    c = at("blocks", r"\label{bl:uncapped}")
    c("sqrt(cent)", "<", "1/2700", "Largest ratio of W to m or lambda to W")
    c("1/2700", "<", "ep", "Strip bound used for the hazard estimates")
    c("A*Wmin", ">", "Amin", "Minimum scale of A")
    c("A/2700", "<", ".8*ds", "The cap on A is inactive in the whole central range")
    c("1/2700", "<", "A/100", "Depth is at most one percent of A")
    c("A^2/db", ">", "53", "Minimum of A squared over b times lambda")
    c("(1-.8)*ds*mmin", ">", "1", "At least two unrounded steps even with the cap on A")
    c("(1-.85*.8)*ds*mmin", ">", "0", "Small-set cutoff U_0 is at least one")
    c = at("blocks", r"\label{bl:slack}")
    c("mmin", ">", "200000^4", "Fourth power of sqrt(m)/200000 dominates m")
    c("4/200000", "<", "slackUnit*ln2/2", "Exponential budget for the fourth power")
    c("Wmin*slackUnit/2", ">", "256", "Power of two reserved after absorbing m")
    c("25.76*mu*Wmin-2/Wmin", ">", "slackUnit", "Initial exponent minus depth in units of sqrt(m)")
    c("(1-.85-.01)*A", ">", "slackUnit", "Both the deletion fraction and its ratio to u_0 beat the depth")
    c("2^256", ">", "10^6", "Power budget for h_* relative to a U_0/m")
    c = at("blocks", r"\label{bl:drift}")
    c("1/(1-1/2)", "=", "2", "Rate drift prefactor when theta <= 1/2", "exact")
    c = at("blocks", r"\label{bl:small}")
    c(".85*Amin", ">", "2", "Sign of the log-size discount before the tilt")
    c(".08*1.36+1.36^2/8-(.85-2/Amin)*1.36/2", "<", "-.23", "Tilted log dimension per A squared over b, including the factor four")
    c(".23*53", ">", "ln2+ln(20000)", "Uniform shortening bound after division by the support size")
    c("1/20000", "=", "(1/5000)/4", "Small-set bound as a fraction of omega", "exact")
    c = at("blocks", r"\label{bl:regular}")
    c("1+3", "=", "4", "Support size budget for a maximal exceptional set and deleted labels", "exact")
    c("(1/2)/(1/4)-1", "=", "1", "Exceptional labels per previously deleted label", "exact")
    c("1/2/5000/2", "<", "1", "A positive integer jump covers one extra label")

    # Binomial mass, hazards and the transition between the two lengths.
    c = at("blocks", r"\label{bl:lower}")
    c("2", ">", "ln2", "Codimension bound at depth x plus three")
    c("2*.35", ">", "ln2", "Lower bound on both original orders")
    c = at("blocks", r"\label{bl:atoms}")
    c("1/2-1/40", "=", "19/40", "Minimum denominator in the binomial mass ratio", "exact")
    c("2/(19/40)", "<", "17/4", "Linear loss in each shift of the binomial atom")
    c("(17/4)/2", "=", "17/8", "Quadratic shift cost after summation", "exact")
    c = at("blocks", r"\label{bl:tailshift}")
    c(".5-exp(-2)", ">", "1/4", "Mass of the lower half within one square-root length")
    c("(1.15-1)*(8-1)", ">", "1", "Positive determinant in the weighted square bound")
    c("1.15*.35", "<", ".41", "Coefficient of m times lambda in the square bound")
    c("2*(1+3)", "=", "8", "Coefficient of bx in the remaining square for x >= 1", "exact")
    c("2*(1+3/sqrt(.999*mmin))^2", "<", "8", "Coefficient of d including the ceiling error")
    c(".41*cent+64*dl^2+64/mmin", "<", "(.999/40)^2", "Shift remains within d/40 for x <= b")
    c("(17/8)*64", "<", "222*.69", "Constant logarithmic loss after shifting atoms")
    c("(17/8)*.41/.999", "<", "1.5*.69", "Loss per unit depth")
    c("(17/8)*64/.999", "<", "220*.69", "Loss per delta times x")
    c("222+2", "=", "224", "Additional two binary powers for the lower quarter of the mass", "exact")
    c = at("blocks", r"\label{bl:hazard}")
    c("sqrt(.35)", "<", ".7", "Starting distance below the mode in units of W")
    c(".1+1/sqrt(8)+3/Wmin", "<", ".46", "Large-depth shift including ceiling loss")
    c(".46*ep", "<", "1/40", "Validity of the large-depth atom comparison")
    c("(17/8)*.46^2", "<", ".46", "Cost in the lower tail at large depth")
    c("8*(ln2-.46)", ">", "ln(4)", "Contradiction from the lower tail for every depth at least eight")
    c(".1-.0031", ">", ".09", "Index remains below the mode after the hazard shift")
    c("2*.09/(.5+.09*ep+1/mmin)", ">", ".3", "Geometric-series hazard below the mode")
    c(".0031*sqrt(8)", "<", ".011", "Largest positive displacement in square-root units at small depth")
    c(".5+.5/Wmin+1/mmin", "<", ".52", "Backward geometric bound at the start of the small-depth strip")
    c("2*.011/(.5-.011/Wmin)", "<", ".05", "Maximum rescaled fall of consecutive atom masses")
    c("1+2*.05", "=", "1.1", "One-step increment in the cumulative-to-atom ratio", "exact")
    c(".5+.011", "<", ".52", "Width of the small-depth strip")
    c(".52+1/Wmin", "<", ".53", "Integer ceiling in the number of steps")
    c(".52+1.1*.53", "<", "1.12", "Cumulative ratio remains within its bootstrap bound")
    c(".3*1.12*sqrt(8)", "<", "1", "Uniform small-depth hazard")
    c = at("blocks", r"\label{bl:drop}")
    c(".0031-1/Wmin", ">", ".00309", "Effective order shift after the integer floor")
    c(".3*.00309", "=", ".000927", "Logarithmic drop after the full shift", "exact")
    c = at("blocks", r"\label{bl:length}")
    c(".999/2-ep", ">", ".49", "Smallest index in the consecutive ratio estimate")
    c("2/.49", "<", "5", "Coefficient of W/m in the one-step mass growth")
    c(".7+1/5", "<", "1", "The entire block of preceding ratios stays in range")
    c("5*2", "=", "10", "Atom over cumulative mass from the block sum", "exact")
    c("5*10/4", "<", "13", "Cost of two extra fair bits in units of (W/m) squared")
    c("13*dl/2", "<", ".00019", "Total log cost per lambda over b/2 changes")
    c = at("blocks", r"\label{bl:margin}")
    c("14*dl", "=", "sigloss", "Maximum permitted loss from the overlap exponent", "exact")
    c("dl/2+.0031*ep", "<", ".5-.7*ep", "The shifted index is nonnegative")
    c(".08*A", ">", ".0031", "Each admissible label degree supplies the hazard shift")
    c("sigloss*ln2-.000927*(1-sigloss)", "<", "-.0005", "Exponent for the lower-rate orientation")
    c("exp(-.0005)", "<", "1-1/4000", "Lower-rate power margin")
    c(".000927-.00019", "=", ".000737", "Reflected gain after changing the length", "exact")
    c("exp(-.000737)", "<", "1-.00073", "Convert the reflected logarithmic gain to a linear gain")
    c(".00073-sigloss", "=", ".000324", "Remaining reflected gain after the tangent estimate", "exact")
    c(".000324", ">", "1/4000", "Common power margin in the higher-rate orientation")
    c("1/4000", ">", "11/50000", "Common linear gap after the power bound")
    c = at("blocks", r"\label{bl:cut}")
    c("11/50000-1/5000", "=", "1/50000", "Slack for rank drift on small unions", "exact")
    c("2/2^256", "<", "1/50000", "Maximum drift relative to a on small unions")
    c = at("blocks", r"\label{bl:pair}")
    c("(1-.5)/2", "=", "1/4", "Gain on unions occupying at most half the cube", "exact")
    c("1/4-1/10^6", ">", "2/2^256", "Large-union gain after deletions and drift, relative to a/m")

    # Cell averaging, the noise comparison and the independent rank gain.
    c = at("blocks", r"\label{bl:tau}")
    c("(2*3-1+800*ds*A*Wmin)*ln2", ">", "ln(100000)", "Tau squared relative to the smaller rate")
    c = at("blocks", r"\label{bl:taylor}")
    c("(.08-400*dl)*ds", ">", "1/(2*10^6)", "Taylor exponent divided by m at the first deletion")
    c("ln2/(2*10^6)", ">", "3/10^7", "Power-of-two majorant of (m/10^7)^3")
    c("mmin/(10^7)^3", ">", "100", "Cubic majorant of 100m squared")
    c = at("blocks", r"\label{bl:edit}")
    c("7/3-2", "=", "1/3", "Remaining cell-size exponent after paying for M squared", "exact")
    c("ds/3-cent", ">", "4/mmin", "Four binary powers retained after the factor a")
    c = at("blocks", r"\label{bl:bessel}")
    c("1-near", ">", "1/2", "Both biases stay above alpha = a/2")
    c = at("blocks", r"\label{bl:couple}")
    c("3*(1/3)-1", "=", "0", "Cancellation in B cubed times the collision probability", "exact")
    c("2*(1+1)", "=", "4", "Large-class and small-class contributions after the change of variable", "exact")
    c("4*2*2", "=", "16", "Covariance bound, class sum and inverse alpha in the cell budget", "exact")
    c = at("blocks", r"\label{bl:cell}")
    c(".5*.5", "=", "1/4", "Base density relative to the smaller rate", "exact")
    c("cent+2/mmin", "<", ".99*T", "Sampling density after both thinnings in the admissible cell range")
    c(".99*mmin", ">", "dmin", "Minimum cell dimension")
    c = at("blocks", r"\label{bl:gain}")
    c("11/50000-near", ">", "kfac", "Positive rate gap after the density drift and gain")
    c("(1/4000-1/5000)/2", ">", "near", "Room for the density drift in the power ratio")
    c("(1/5000-1/100000)/4", ">", "1/25000", "Gain after subtracting tau squared and enlarging the denominator")
    c("1/25000-2*10^(-5)", "=", "1/50000", "Gain left after the independent cell rank error", "exact")
    c("1/50000", ">", "kfac", "Final gain exceeds kappa per unit a")

    # Width accumulation, density choice, smooth comparison and terminal bounds.
    c = at("signed", r"\label{si:critical}")
    c(number("signed", "w_*=2^{-", "W}"), "=", "width", "Terminal displacement is identical in both sections", "exact")
    c("4*(1+ln2)", "<", "8", "Central prefactor after rounding the initial width")
    c = at("signed", r"\label{si:sum}")
    c("1-2/8", "=", "3/4", "Summed nullity increments after two codimension losses", "exact")
    c("3/4", ">", "1/2", "Slack in the cumulative supported rate")
    c = at("signed", r"\label{si:interval}")
    c("1/(2*100)-1/400", "=", "1/400", "Lower bound on the net width increase after summation", "exact")
    c("3-1-1.5", "=", ".5", "Depth exponent available for the negative width increments", "exact")
    c("400-220", "=", "180", "Residual exponent per delta times log horizon ratio", "exact")
    c("224+16", "=", "240", "Constant cost of the rate lower bound and kappa", "exact")
    c("8*400", "=", "3200", "Prefactor to absorb when comparing the negative increments", "exact")
    c("180*ds*A", ">", "slackUnit", "Logarithmic slack in units of sqrt(m)")
    c("3200*2^240", "<", "2^256", "The common size bound absorbs the prefactor")
    c = at("signed", r"\label{si:terminal}")
    c("1+1.5", "=", "2.5", "Depth multiplier after including kappa", "exact")
    c("(1+220*dl+2.5/100)*A", "<", ".0418", "Worst terminal exponent per W before rounding and logarithms")
    c("1+220*dl+240+log2(400)", "<", "256", "Size budget for all fixed factors and the rounded horizon")
    c(".0418+slackUnit", "<", "width", "Terminal width dominates the displacement in the coarse estimate")
    c = at("signed", r"\label{si:logratio}")
    c(".92*dl*ln2", "<", "1", "Natural logarithm of the inverse starting width divided by m")
    c("(2+2/mmin)/2^256", "<", "near", "Contact density stays within the local rank margin")
    c = at("signed", r"\label{si:actual}")
    c("1+1", "=", "2", "Loss from eligibility and the rank comparison in units of s times tau", "exact")
    c = at("signed", r"\label{si:smooth}")
    c("2/mmin+1", "<", "2", "Entropy upper bound in units of m times the contact slope")
    c("2/100", "<", "1", "Positive entropy correction relative to s times kappa times L")
    c("8/2", "=", "4", "Guaranteed negative entropy correction per s times tau", "exact")
    c("kfac/(100*mmin)", "<", "8", "Positive part of M times the width change")
    c("2+8", "=", "10", "Perturbation coefficient for the scaled log odds", "exact")
    c("10^2", "=", "100", "Required quadratic error budget", "exact")
    c("10/(100*mmin)", "<", "1", "The perturbed argument stays in the Taylor range")
    c("exp(1)-2", "<", "1", "Remainder on the unit interval after factoring out t squared")
    c("4-1-2", "=", "1", "Strict residual gain after Taylor and actual rank losses", "exact")
    c = at("signed", r"\subsection{A safe sequence of eligible punctures}")
    c("(1/2)/(1+1)", "=", "1/4", "Eligible fraction of all labels per unit tau", "exact")
    c("(1-400*dl-3/100)*Amin", ">", "2", "Eligible labels exceed the number of excluded labels")
    c = at("signed", r"\subsection{The terminal bound}")
    c("2/(mmin*2^256)", "<", "10^(-6)", "Terminal rate drift relative to the original smaller rate")
    c("1-10^(-6)", "=", ".999999", "Lower endpoint in the coarse comparison", "exact")
    c("1+10^(-6)", "=", "1.000001", "Upper endpoint in the coarse comparison", "exact")
    c("width", ">", "A", "Terminal test displacement is below the deletion fraction")
    c("1/2^256", "<", ".999999", "Both terminal sampling densities belong to the unit interval")

    # Reduction and final exponents.
    define("lastShift", number("end", r"t_{\rm rec}&=\lfloor", r"\mu m\rfloor"))
    define("preSize", number("end", r"\le 2\exp(-N^{", r"})\le"))
    define("conclusion", number("end", r"\le\exp(-N^{", "})"))
    define("claim", number("main", r"\le\exp(-N^{", "})"))
    c = at("end", r"w_0\le4N")
    c("hi", "=", "21*mu", "The exterior and recovery exponents agree", "exact")
    c("25.76*mu", ">", "21*mu", "Initial exponent dominates the critical estimate")
    c("2^2*(1+ln2)", "<", "8", "Critical prefactor with the two-bit rounding correction")
    c = at("end", r"Both means are at most")
    c("8+.5", "<", "9", "Prefactor after coupling to fixed size")
    c = at("end", r"\label{rec:rho}")
    c("3/4", "<", "1", "Third shifted bias remains interior at feasibility equality")
    c("2*(.5-.497)^2", "=", ".000018", "Discarded mass exponent before raising the order", "exact")
    c(".000018", ">", "gamma*ln2", "Discarded mass is negligible compared with the dual rate")
    c(".497-lastShift*mu", "=", ".496956", "Lower bound on the shifted numerator", "exact")
    c(".503+lastShift*mu", "=", ".503044", "Upper bound on the shifted denominator", "exact")
    c(".503044-.496956", "=", ".006088", "Difference used in the logarithm estimate", "exact")
    c("ln2", ">", ".69", "Lower estimate for the logarithmic conversion factor")
    c("lastShift*log2(.503044/.496956)", "<", "lastShift*.006088/(.496956*.69)", "Upper bound for the dual-rate exponent in units of mu")
    c("lastShift*.006088/(.496956*.69)", "<", ".8", "Slack after bounding the logarithm")
    c = at("end", r"\label{rec:marks}")
    c("21*mu-gamma", "=", "mu", "Decay exponent after the first density increment", "exact")
    c("21*mu-gamma-.8*mu", "=", ".2*mu", "Decay exponent after division by the raised dual rate", "exact")
    c = at("end", r"\label{rec:first}")
    c("lastShift*mu-2*gamma", "=", "4*mu", "First threshold exponent after paying for the squared displacement", "exact")
    c("1600*4^2", "=", "25600", "Denominator after substituting delta_p", "exact")
    c = at("end", r"\label{rec:slack}")
    define("loss", "1/10^" + number("main", r"\left\lceil 10^", r"\log_2(1/c_0)"))
    define("worst", "gamma+loss")
    c("loss", "=", ".1*mu", "Power paid to absorb an arbitrary fixed gap constant", "exact")
    c("(.69*loss)^2*mmin/2", ">", "10^6", "Uniform lower bound on z_rec/m from the quadratic term of exp")
    c("ln2", "<", ".6932", "Upper bound on ln(2) for the explicit cutoff")
    c("worst*.6932", "<", ".000013934", "Feasibility exponent in natural logarithms")
    c(".000013934", "<", "2*.00264^2", "Uniform exponent margin for the minimum distance")
    c(".000018-worst*ln2", ">", "4*mu", "Discarded mass relative to Q")
    c("4*mu*mmin", ">", "ln2", "Discarded mass is below half of Q")
    c("21*mu-worst-.8*mu", "=", "loss", "Mark probability exponent after all losses", "exact")
    c("64/(10^6*mmin)", "<", "1/2", "Initial mark probability")
    c("44*mu-2*worst", "=", "38*loss", "First threshold exponent including c_0", "exact")
    c("10^6/25600", ">", "2*ln2", "z_rec^38/25600 dominates ln(2N) already using z_rec >= 10^6 m")
    c(".5+.00264", "=", ".50264", "Upper bound on the order ratio", "exact")
    c("1-.50264", "=", ".49736", "Minimum distance exponent", "exact")
    c(".49736-2*gamma", "=", ".49732", "Second threshold exponent after the squared shift", "exact")
    c(".49736-2*worst-preSize", "=", "98*loss", "Reserve in powers of z_rec before conditioning", "exact")
    c("10^6*mmin", ">", "25600", "Enough to absorb the tail prefactor using z_rec alone")
    c("preSize-conclusion", "=", "100*loss", "Last reserve in powers of z_rec", "exact")
    c("10^6*mmin-1", ">", "ln2", "Enough to absorb the fixed-sample factor two")
    c("preSize", ">", "conclusion", "Second slack after conditioning on size")
    c("conclusion", "=", "claim", "The final exponent agrees with the theorem statement", "exact")
    c = at("end", r"1/(4N\delta_p^2)")
    c("1-2*worst", ">", "loss", "Chebyshev bound fits within 4/z_rec")
    c = at("end", r"\label{app:tails}")
    c("-4+4^2/8", "=", "-2", "Optimized Chernoff exponent", "exact")
    c = at("end", r"\label{app:count}")
    c("(1/2)*(1-1/2)", "=", "1/4", "Maximum Bernoulli variance", "exact")

    return {
        "script_version": 3,
        "scope": [
            "Numerical margins in the five indicated sources. Selected literal parameters are read from TeX and listed in source_numbers. The remaining formulas are manually transcribed.",
            "The anchors locate the relevant arguments. A hash change requires reviewing the transcription.",
            "The proof steps reducing the mathematics to the formulas, the uniformity of small errors and the derivation of the sufficient cutoff require a separate proof."
        ],
        "method": [
            "The formula parser treats finite decimals and rational operations exactly. A caret denotes exponentiation.",
            f"Square roots, natural logs and exponentials use {PREC}-digit Decimal inputs rounded outwards. The correctly rounded result at each endpoint is widened by one adjacent number.",
            "Other real powers use the composition of natural log and exponential.",
            f"Displayed bounds use {DISPLAY} significant digits rounded outwards. The underlying tests compare the rational endpoints before display rounding.",
            "A two-element array means a closed interval. Slack is lhs minus rhs for > or >= and rhs minus lhs otherwise. Only a singleton zero passes an equality.",
            "The kind 'exact' records an identity. 'bound' records a numerical inequality. 'limit' records a coefficient after vanishing corrections are omitted."
        ],
        "source_sha256": digests,
        "source_numbers": source_numbers,
        "definitions": {
            "bad4": "Number of size-four masks of rank below 4 for RM(1,3)",
            "badAll": "Number of all masks of rank below 4 for RM(1,3)",
            **definitions,
        },
        "values": {k: v.show() for k, v in env.items()},
        "example_bad_masks_by_size": counts,
        "summary": {
            "checks": len(rows),
            "passed": sum(r["pass"] for r in rows),
            "failed": sum(not r["pass"] for r in rows),
            "by_source": {s: sum(r["source"] == s for r in rows) for s in sources},
            "by_kind": {k: sum(r["kind"] == k for r in rows) for k in ("exact", "bound", "limit")},
        },
        "checks": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    default = Path.cwd() if (Path.cwd() / "coarse.tex").is_file() else Path(__file__).resolve().parents[2] / "latex"
    parser.add_argument("--source-dir", type=Path, default=default, help="directory of the five TeX files")
    dest = parser.add_mutually_exclusive_group()
    dest.add_argument("--output", type=Path, help="write the full numerical report")
    dest.add_argument("--check", type=Path, help="compare against a saved report, including source hashes")
    args = parser.parse_args()
    report = audit(args.source_dir)
    data = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.write_bytes(data.encode("utf-8"))
    elif args.check:
        if json.loads(args.check.read_text(encoding="utf-8")) != report:
            raise SystemExit("Report mismatch. Review the formulas, the source hashes and the anchors.")
    else:
        print(data, end="")
    if args.output or args.check:
        print(json.dumps(report["summary"], ensure_ascii=False))
    if report["summary"]["failed"]:
        for r in report["checks"]:
            if not r["pass"]:
                print(f"{r['source']}:{r['line']}  {r['formula']}  slack {r['slack']}")
        raise SystemExit(1)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exhaustive mixed-minor checks, Python 3.10+ standard library.

    python3 mixed_check.py > mixed_check.json
    python3 -O mixed_check.py | cmp - mixed_check.json

The b low bits are the label. We choose b freely to test finite identities,
including nontrivial fibers. No asymptotic parameter or coupling is tested.
Coordinates, binary words and subsets are packed in integers. Position x
in a word is its value at x. There is no random or floating-point step.
"""
import json
from collections import Counter
from functools import cache
from math import comb


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


@cache
def subsets(u):
    out = [u]
    while out[-1]:
        out.append((out[-1] - 1) & u)
    return tuple(out)


@cache
def rm(m, r):
    # Enumerate functions by adding the evaluation table of each monomial.
    words = [0]
    for i in range(1 << m):
        if i.bit_count() <= r:
            row = sum(1 << x for x in range(1 << m) if i & x == i)
            words += [w ^ row for w in words]
    return frozenset(words)


@cache
def minor(code, live, zeros):
    return frozenset(w & live for w in code if not w & zeros)


@cache
def ranks(code, u):
    # Count distinct restrictions instead of performing matrix elimination.
    out = {}
    for o in subsets(u):
        size = len({w & o for w in code})
        require(size & (size - 1) == 0, 'nonlinear image', code, o)
        out[o] = size.bit_length() - 1
    return out


@cache
def profile(code, u, rev):
    """Coefficients of |U| red(p) in p^j (1-p)^(n-j), n=|U|."""
    k = ranks(code, u)
    n = u.bit_count()
    a = [0] * (n + 1)
    for o, rank in k.items():
        a[o.bit_count()] += o.bit_count() - rank
    if not rev:
        return a
    # n red*(p) = n red(1-p) + np - (n-k(U)).
    return [a[n-j] + (j - n + k[u]) * comb(n, j) for j in range(n+1)]


@cache
def dependencies(dual, o):
    support = 0
    for w in dual:
        if not w & ~o:
            support |= w
    return support


@cache
def lift(b, d, z, t):
    return frozenset(sum(1 << (z + (i << b)) for i in range(1 << d)
                         if w >> i & 1) for w in rm(d, t))


def step(m, b, order, punc, z, u, fiber, base, dual, rev, count):
    h, orth = (dual, base) if rev else (base, dual)
    k = ranks(h, u)
    rest = u ^ fiber
    f = fiber.bit_count()
    n = u.bit_count()
    where = m, b, order, punc, z, u, rev
    # The next state uses the original orientation for its storage.
    after = minor(base, rest, fiber if rev else 0)
    expected = minor(h, rest, 0)
    ka = ranks(after, rest)
    for o, rank in ka.items():
        new = o.bit_count() + ka[rest ^ o] - ka[rest] if rev else rank
        require(new == k[o], 'post-deletion rank', where, o)
    require(profile(after, rest, rev) == profile(expected, rest, False),
            'next orientation', where)
    t = next(j for j in range(b+1) if any(w & ~punc == 1 << z for w in rm(b, j)))
    q = minor(h, fiber, rest)
    require(q == lift(b, m-b, z, order-t), 'fiber code at first order', where, t)
    qr = ranks(q, fiber)
    for a in subsets(fiber):
        require(qr[a] == k[rest | a] - k[rest], 'fiber rank', where, a)
    count['fiber_rank_tests'] += len(qr)
    count['steps'] += 1
    count['proper_nonzero_fiber_codes'] += int(1 < len(q) < (1 << f))

    loss, dep, col = ([0] * (n+1) for _ in range(3))
    j0 = 1 << z
    for o, rank in k.items():
        i = o.bit_count()
        j = o & rest
        s = dependencies(orth, o) & fiber
        drop = (o & fiber).bit_count() - rank + k[j]
        bound = s.bit_count() - qr[s]
        require(0 <= drop <= bound, 'projection_mask', where, o, drop, bound)
        count['strict_projections'] += int(drop < bound)
        loss[i] += drop
        dep[i] += s.bit_count()
        col[i] += int(k[o | j0] == k[o & ~j0])
    count['projection_masks'] += len(k)

    # Clear the common denominator f. Elevate the post-deletion polynomial
    # by (p + (1-p))^f to compare all coefficients in degree n.
    x = profile(base, u, rev)
    y = profile(after, rest, rev)
    for i in range(n+1):
        post = sum(v * comb(f, i-j) for j, v in enumerate(y) if 0 <= i-j <= f)
        require(x[i] - post == loss[i], 'hloss', where, i)
    # Multiply the dependency polynomial by p + (1-p) to reach degree n+1.
    left = [a+b for a, b in zip(dep+[0], [0]+dep)]
    require(left == [0] + [f*c for c in col], 'hdep', where)
    count['hloss_coefficients'] += n+1
    count['hdep_coefficients'] += n+2


def run(m, b):
    count = Counter()
    labels = (1 << (1 << b)) - 1
    full = (1 << (1 << m)) - 1
    expand = {s: sum(s << (i << b) for i in range(1 << (m-b))) for s in subsets(labels)}
    for r in range(m+1):
        code = rm(m, r)
        original = ranks(code, full)
        for live in subsets(labels):
            u = expand[live]
            for p in subsets(labels ^ live):
                s = labels ^ live ^ p
                base = minor(code, u, expand[s])
                dual = minor(rm(m, m-1-r), u, expand[p])
                k, kd = ranks(base, u), ranks(dual, u)
                where = m, b, r, live, p, s
                require(all(not (v & w).bit_count() % 2 for v in base for w in dual),
                        'swapped operations', where)
                for o, rank in k.items():
                    require(rank == original[expand[s] | o] - original[expand[s]],
                            'shortening', where, o)
                    require(kd[o] == o.bit_count() + k[u ^ o] - k[u], 'dual rank', where, o)
                    for rho, orth in ((k, dual), (kd, base)):
                        dep = sum(1 << i for i in range(1 << m)
                                  if o >> i & 1 and rho[o ^ (1 << i)] == rho[o])
                        require(dep == dependencies(orth, o), 'dependency support', where, o)
                require(profile(base, u, True) == profile(dual, u, False), 'dual profile', where)
                count['states'] += 1
                count['mixed_states'] += int(bool(p and s))
                count['state_masks'] += len(k)
                for z in range(1 << b):
                    if live >> z & 1:
                        for rev in (False, True):
                            step(m, b, m-1-r if rev else r, s if rev else p, z,
                                 u, expand[1 << z], base, dual, rev, count)
    size = 1 << b
    require(count['states'] == (m+1)*3**size, 'state coverage')
    require(count['steps'] == 2*(m+1)*size*3**(size-1), 'step coverage')
    return count


if __name__ == '__main__':
    rows, totals = [], Counter()
    for m in range(4):
        for b in range(m+1):
            c = run(m, b)
            rows.append(dict(m=m, b=b, **c))
            totals.update(c)
    print(json.dumps(dict(
        status='PASS', scope='Finite algebra only. No asymptotic parameters or coupling tested.',
        coverage='0 <= b,r <= m <= 3. All disjoint puncture/shorten sets, surviving targets, orientations and masks.',
        method='Exact integer coefficients in p^j (1-p)^(n-j) for both projection identities.',
        totals=totals, cases=rows), sort_keys=True, indent=2))

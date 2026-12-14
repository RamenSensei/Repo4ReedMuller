#!/usr/bin/env python3
"""Exhaustive finite checks of the Reed--Muller definitions and pivotal claims.

Run with Python 3.10+ and the standard library only.
    python3 mask_check.py > mask_check.json
    python3 -O mask_check.py | cmp - mask_check.json

The output is deterministic. A failed identity exits nonzero. There is no
random sampling or floating-point arithmetic. The tests cover all m=0,...,4
and all observation sets. They do not prove an asymptotic statement.

Points x are integers from 0 to 2**m-1. Position x in a mask stores the bit
for that point. A polynomial is also a mask, with bit I for the coefficient
of the monomial indexed by the subset I. Leftmost displayed bits come first.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial
import json


def check(ok, *context):
    # A real exception is used so that checks also run under python -O.
    if not ok:
        raise ArithmeticError(context)


def gf2_rank(vectors):
    """XOR elimination on packed rows or packed columns."""
    basis = {}
    for value in vectors:
        while value:
            pivot = value.bit_length()
            old = basis.get(pivot)
            if old is None:
                basis[pivot] = value
                break
            value ^= old
    return len(basis)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low
        mask ^= low


def transform(a, stages):
    """Binary subset zeta transform of the coefficient table, in parallel."""
    for shift, zero in stages:
        a ^= (a & zero) << shift
    return a


def build(m, r, cardinalities):
    n = 1 << m
    size = 1 << n
    full = size - 1
    k = sum(comb(m, j) for j in range(r + 1))
    indices = [i for i in range(n) if i.bit_count() <= r]
    check(len(indices) == k, "dimension formula", m, r)
    rows = [sum(1 << x for x in range(n) if i & x == i) for i in indices]
    columns = [sum(1 << j for j, i in enumerate(indices) if not (i & ~x))
               for x in range(n)]
    check(gf2_rank(rows) == gf2_rank(columns) == k, "full rank", m, r)

    # Independently map every allowed coefficient table to its truth table.
    # This route does not use either of the elimination routines below.
    stages = [(1 << j, sum(1 << x for x in range(n) if not x & (1 << j)))
              for j in range(m)]
    allowed = sum(1 << i for i in indices)
    counts, supports = [0] * size, [0] * size
    weights = Counter()
    a = allowed
    while True:
        w = transform(a, stages)
        check(transform(w, stages) == a and not counts[w], "ANF injection", m, r, a)
        weights[cardinalities[w]] += 1
        counts[w], supports[w] = 1, w
        if not a:
            break
        a = (a - 1) & allowed
    check(sum(weights.values()) == 1 << k, "code size", m, r)
    minimum = min((w for w in weights if w), default=None)
    check(minimum == (None if r == -1 else 1 << (m - r)), "distance", m, r)

    # Integer subset sums count codewords supported in U. The same transform
    # with OR records the union of all their supports, which gives V(O) at U=O^c.
    for j in range(n):
        bit = 1 << j
        for start in range(0, size, bit << 1):
            for lo in range(start, start + bit):
                hi = lo + bit
                counts[hi] += counts[lo]
                supports[hi] |= supports[lo]

    ranks = bytearray(size)
    for o in range(size):
        row_rank = gf2_rank(row & o for row in rows)
        column_rank = gf2_rank(columns[b.bit_length() - 1] for b in bits(o))
        check(row_rank == column_rank, "row/column", m, r, o)
        check(counts[full ^ o] == 1 << (k - row_rank), "kernel count", m, r, o)
        ranks[o] = row_rank
    return dict(k=k, rows=rows, weights=dict(weights), ranks=ranks,
                counts=counts, live=supports[::-1], distance=minimum)


def law(sums, n, k, denominator=None):
    """Expectation at p=k/denominator for counts already grouped by size."""
    den = n if denominator is None else denominator
    check(len(sums) == n + 1 and 0 <= k <= den, "invalid product law")
    return Fraction(sum(s * k**j * (den-k)**(n-j) for j, s in enumerate(sums)), den**n)


def rank_checks(m, r, tables, card):
    n = 1 << m
    size = 1 << n
    full = size - 1
    data, dual = tables[r], tables[m-r-1]
    k = data["k"]
    rho = dual["k"]
    ranks, live = data["ranks"], data["live"]
    check(k + rho == n, "complementary dimensions", m, r)
    check(all((a & b).bit_count() % 2 == 0 for a in data["rows"] for b in dual["rows"]),
          "dual orthogonality", m, r)
    failures, defects, redundant, active = [[0] * (n+1) for _ in range(4)]
    histogram = [Counter() for _ in range(n+1)]
    block_counts = Counter()
    insertions = classes = classes_nontrivial = 0
    for o in range(size):
        j, rank = card[o], ranks[o]
        v, d, x = live[o], k - rank, j - rank
        check(d - x == k - j and bool(v) == bool(d) and not (v & o),
              "residual support", m, r, o)
        check(dual["counts"][o] == 1 << x and
              dual["ranks"][full ^ o] == rho - x, "dual shortening", m, r, o)
        check(n * rank >= k * j, "rank density", m, r, o)
        histogram[j][d] += 1
        failures[j] += int(d > 0)
        defects[j] += d
        redundant[j] += x
        active[j] += card[v]
        pivotal = seen = 0
        for b in bits(full ^ o):
            insertions += 1
            new = o | b
            change = ranks[new] - rank
            check(change == int(bool(v & b)), "one-coordinate rank", m, r, o, b)
            if d > 0 and k == ranks[new]:
                pivotal |= b
            if change == 0:
                check(live[new] == v, "inactive insertion", m, r, o, b)
            elif not seen & b:
                group = v & ~live[new]
                check((group & b) and not (group & seen) and live[new] == v ^ group,
                      "functional class", m, r, o, b)
                for other in bits(group):
                    check(live[o | other] == live[new] and ranks[o | other] == ranks[new],
                          "functional class insertion", m, r, o, b, other)
                classes += 1
                classes_nontrivial += int(card[group] > 1)
                seen |= group
        check(seen == v, "class partition", m, r, o)
        check(pivotal == (v if d == 1 else 0), "block pivot support", m, r, o)
        check(not pivotal or card[pivotal] >= data["distance"], "block pivots", m, r, o)
        block_counts[card[pivotal]] += 1


    for j in range(n+1):
        check(sum(histogram[j].values()) == comb(n, j), "layer size", m, r, j)
        if j:
            check(failures[j] * comb(n, j-1) <= failures[j-1] * comb(n, j),
                  "fixed-count monotonicity", m, r, j)
    check(insertions == n * 2**(n-1), "number of insertion tests", m, r)
    mean = law(defects, n, k)
    check(mean == law(redundant, n, k), "critical identity", m, r)
    p = Fraction(k, n)
    neg_derivative = sum(
        s * (((n-j)*p**j*(1-p)**(n-j-1) if j < n else 0)
             - (j*p**(j-1)*(1-p)**(n-j) if j else 0))
        for j, s in enumerate(defects)
    )
    check(law(active, n, k) == (1-p)*neg_derivative, "support derivative", m, r)
    check(mean <= min(k, n-k), "mean bound", m, r)
    fixed_mean = Fraction(defects[k], comb(n, k))
    check((mean - fixed_mean)**2 <= Fraction(n, 4), "fixed mean comparison", m, r)
    return {
        "m": m, "r": r, "N": n, "K": k, "critical_p": str(p),
        "dual_order": m-r-1, "distance": data["distance"],
        "word_count_by_weight": data["weights"],
        "masks": size, "single_insertions": insertions,
        "active_classes": classes, "nonsingleton_active_classes": classes_nontrivial,
        "block_masks_by_pivot_count": dict(block_counts),
        "masks_by_sample_size_then_defect": [dict(row) for row in histogram],
        "failures_by_sample_size": failures,
        "failure_at_fixed_K": str(Fraction(failures[k], comb(n, k))),
        "failure_at_iid_R": str(law(failures, n, k)),
        "mean_defect_at_fixed_K": str(fixed_mean),
        "mean_defect_at_iid_R": str(mean),
        "negative_derivative_at_R": str(neg_derivative),
        "expected_active_at_iid_R": str(law(active, n, k))
    }


def mark_checks(m, r, t, tables, card):
    """Use actual dual words for marks, then test the column-span criterion."""
    n = 1 << m
    size = 1 << n
    full = size - 1
    base, raised, dual = tables[r], tables[r+t], tables[m-r-t-1]
    k = base["k"]
    kd = dual["k"]
    live = base["live"]
    # A missing mark is a check word that vanishes on V but is nonzero at i.
    marks = [full ^ dual["live"][v] for v in live]
    rank = dual["ranks"]
    hist = Counter()
    marked_by_size, absent_by_size, live_by_size = [[0] * (n+1) for _ in range(3)]
    mark_insertions = hits = 0
    by_site = [[0] * (n+1) for _ in range(n)]
    for o in range(size):
        v, g = live[o], marks[o]
        nv, ng, na = card[v], card[g], card[g & ~o]
        check(not (v & ~g) and rank[g] == rank[v] <= nv,
              "mark closure rank", m, r, t, o)
        check(kd * ng <= n * nv and na <= nv + raised["k"] - k,
              "deterministic mark inequalities", m, r, t, o)
        j = card[o]
        marked_by_size[j] += ng
        absent_by_size[j] += na
        live_by_size[j] += nv
        site_counts = [0] * n
        for b in bits(full ^ o):
            mark_insertions += 1
            g2 = marks[o | b]
            check(not (g2 & ~g), "decreasing mark", m, r, t, o, b)
            lost = g ^ g2
            check(not lost or card[v & ~live[o | b]] >= 1 << (t+1),
                  "pivotal class lower bound", m, r, t, o, b)
            for bit in bits(lost):
                hits += 1
                site_counts[bit.bit_length()-1] += 1
        for i, count in enumerate(site_counts):
            hist[count] += 1
            check(not count or count >= 1 << (t+1),
                  "mark pivot lower bound", m, r, t, o, i)
            check(bool(g & (1 << i)) == (rank[v | (1 << i)] == rank[v]),
                  "dual column-span definition", m, r, t, o, i)
            if g & (1 << i):
                by_site[i][j] += 1
    check(sum(hist.values()) == size * n, "mark test total", m, r, t)
    check(sum(count * masks for count, masks in hist.items()) == hits,
          "pivotal incidence count", m, r, t)
    check(all(row == by_site[0] for row in by_site), "transitivity in every layer", m, r, t)
    for num, den in ((1, 2), (k, n)):
        p = Fraction(num, den)
        ng = law(marked_by_size, n, num, den)
        na = law(absent_by_size, n, num, den)
        nv = law(live_by_size, n, num, den)
        check((1-p)*ng <= na <= nv + raised["k"] - k and kd * ng <= n * nv,
              "mean mark inequalities", m, r, t, str(p))
    return {
        "t": t, "raised_dimension": raised["k"], "dual_dimension": kd,
        "masks": size, "mark_events_checked": size * n,
        "single_insertions": mark_insertions, "pivotal_incidences": hits,
        "site_mask_pairs_by_pivot_count": dict(hist),
        "one_mark_probability_at_iid_half": str(Fraction(sum(by_site[0]), size)),
        "one_mark_probability_at_iid_R": str(law(by_site[0], n, k)),
    }


def examples(table, result):
    ranks = table["ranks"]
    sets = [
        ["000", "100", "010", "110"],
        ["000", "100", "010", "001"],
    ]
    first, second = [sum(1 << int(x, 2) for x in group) for group in sets]
    x3 = sum(1 << x for x in range(8) if x & 1)
    check(ranks[first] == 3 and table["live"][first] == x3,
          "first example must have only the x3 ambiguity")
    check(ranks[second] == 4 and table["live"][second] == 0,
          "second example must interpolate")
    fixed = Fraction(result["failure_at_fixed_K"])
    independent = Fraction(result["failure_at_iid_R"])
    check(fixed == Fraction(1, 5) and independent == Fraction(107, 256),
          "published example fractions")
    check(result["failures_by_sample_size"] == [1,8,28,56,14,0,0,0,0],
          "published failure layer counts")
    ordered = duplicates = 0
    for sample in product(range(8), repeat=4):
        distinct = set(sample)
        mask = sum(1 << x for x in distinct)
        ordered += int(ranks[mask] != 4)
        duplicates += int(len(distinct) < 4)
    check(ordered == duplicates + 14 * factorial(4), "ordered samples")
    replacement = Fraction(ordered, 8**4)
    check(replacement == Fraction(43, 64), "replacement fraction")
    # Negative controls. A script that accidentally makes two of these laws
    # identical must terminate with an error.
    rejected = {
        "fixed_size_equals_independent_at_same_mean": fixed != independent,
        "fixed_size_equals_four_draws_with_replacement": fixed != replacement,
        "independent_equals_four_draws_with_replacement": independent != replacement,
        "size_K_alone_forces_full_rank": ranks[first] < 4,
        "all_size_K_masks_are_singular": ranks[second] == 4,
    }
    check(all(rejected.values()), "negative control unexpectedly passed", rejected)
    return {
        "code": "RM(1,3)",
        "sets": [{"points": group, "rank": ranks[mask], "defect": 4-ranks[mask]}
                 for group, mask in zip(sets, (first, second))],
        "uniform_distinct_4": {"failures": 14, "total": 70, "probability": str(fixed)},
        "independent_p_half": {"failures": 107, "total": 256, "probability": str(independent)},
        "ordered_4_with_replacement": {"failures": ordered, "total": 8**4,
                                        "duplicate_tuples": duplicates, "probability": str(replacement)},
        "false_claims_rejected": rejected,
    }


def main():
    report = {
        "scope": "Exhaustive finite test only. No asymptotic conclusion.",
        "run": "python3 mask_check.py > mask_check.json",
        "cases": [],
    }
    for m in range(5):
        n = 1 << m
        card = bytearray(i.bit_count() for i in range(1 << n))
        tables = {r: build(m, r, card) for r in range(-1, m+1)}
        for r in range(m+1):
            case = rank_checks(m, r, tables, card)
            case["marks"] = [mark_checks(m, r, t, tables, card)
                             for t in range(m-r+1)]
            if (m, r) == (3, 1):
                report["worked_examples"] = examples(tables[r], case)
            report["cases"].append(case)
    cases = report["cases"]
    marks = [record for row in cases for record in row["marks"]]
    report["totals"] = {
        "nonnegative_order_cases": len(cases),
        "code_mask_pairs": sum(row["masks"] for row in cases),
        "single_insertions": sum(row["single_insertions"] for row in cases),
        "raised_order_cases_including_t_zero": len(marks),
        "mask_order_shift_triples": sum(row["masks"] for row in marks),
        "mark_events_checked": sum(row["mark_events_checked"] for row in marks),
        "mark_mask_insertions": sum(row["single_insertions"] for row in marks),
        "nonzero_mark_pivotal_incidences": sum(row["pivotal_incidences"] for row in marks),
    }
    report["status"] = "passed"
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()


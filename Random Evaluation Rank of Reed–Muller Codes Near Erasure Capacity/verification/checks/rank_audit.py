#!/usr/bin/env python3
"""Independent finite tests for (50), (57), (58) and Lemma 11. Python 3.10+.

All ranks are binary and all comparisons are exact. These tests use no Lean
output. They exercise constituent inequalities, not the asymptotic theorem.
"""
from functools import cache
from itertools import combinations
from math import comb
import json


def require(test, *case):
    if not test:
        raise ArithmeticError(case)


def rank(columns):
    pivots = {}
    for c in columns:
        while c:
            b = c.bit_length()
            if b not in pivots:
                pivots[b] = c
                break
            c ^= pivots[b]
    return len(pivots)


@cache
def cols(d, order):
    rows = [i for i in range(1 << d) if i.bit_count() <= order]
    return tuple(sum(1 << k for k, i in enumerate(rows) if x & i == i)
                 for x in range(1 << d))


def rank_table(d, order):
    c = cols(d, order)
    return [rank(c[i] for i in range(len(c)) if s >> i & 1)
            for s in range(1 << len(c))]


def pair():
    count = 0
    for m in range(1, 5):
        n = 1 << m
        for r in range(m):
            dim = sum(comb(m, i) for i in range(r + 1))
            table = rank_table(m, r)
            for U in range(1 << n):
                size = U.bit_count()
                supported = dim - table[(1 << n) - 1 - U]
                require(2*m*n*(dim*size - n*supported) >=
                        min(dim, n-dim)*size*(n-size), 50, m, r, U)
                count += 1
    return count


def cell(x, u, b, matrix):
    # The low b bits of x are y. The high u bits are the old prefix.
    v = x >> b
    y = x & ((1 << b) - 1)
    for i in range(u):
        v ^= ((y & (matrix >> (i*b))).bit_count() & 1) << i
    return v, y


def shear():
    triangular = mixed = singles = 0
    for d, u in [(2, 1), (3, 1), (3, 2)]:
        n, b = 1 << d, d-u
        ng = 1 << (u*b)
        peak = 0
        for r in range(d+1):
            t = rank_table(d, r)
            sums = [0] * len(t)
            for matrix in range(ng):
                # Disjoint bit ranges put different cell ranks in direct sum.
                labels = [cell(x, u, b, matrix) for x in range(n)]
                c = [cols(b, r - v.bit_count())[y] << (v*(1 << b))
                     for v, y in labels]
                for U in range(1 << n):
                    value = rank(c[i] for i in range(n) if U >> i & 1)
                    require(value <= t[U], 57, d, u, r, matrix, U)
                    triangular += 1
                    sums[U] += value
            for U, value in enumerate(sums):
                absent = [1 << i for i in range(n) if not U >> i & 1]
                for j in absent:
                    require(0 <= sums[U+j] - value <= ng, 58, d, u, r, U, j)
                    singles += 1
                for j, k in combinations(absent, 2):
                    diff = sums[U+j] + sums[U+k] - sums[U+j+k] - value
                    require(0 <= diff*(1 << u) <= ng, 58, d, u, r, U, j, k)
                    peak = max(peak, diff)
                    mixed += 1
        require(peak*(1 << u) == ng, "maximum", d, u)
    return triangular, singles, mixed


@cache
def volume(d, r):
    return sum(comb(d, j) for j in range(min(r, d)+1))


def moments():
    count = 0
    for d in range(1, 81):
        for u in range(d):
            weights = [comb(u, j) for j in range(u+1)]
            for r in range(d+1):
                D = volume(d, r)
                sizes = [volume(d-u, r-j) for j in range(u+1)]
                require(sum(w*k for w, k in zip(weights, sizes)) == D, 11, d, u, r)
                S = sum(w*k*k for w, k in zip(weights, sizes))
                # S / 2^(2d-u) <= (D / 2^d)^(2d/(d+u)).
                require(S**(d+u) <= (D**(2*d) << (u*(d-u))), 11, d, u, r)
                count += 1
    return count


if __name__ == "__main__":
    triangular, first, mixed = shear()
    print(json.dumps({"eq50": pair(), "eq57_per_matrix": triangular,
                      "eq58_first": first, "eq58_mixed": mixed,
                      "lemma11": moments()}, indent=2))


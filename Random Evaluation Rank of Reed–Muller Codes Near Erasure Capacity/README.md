# Random Evaluation Rank of Reed–Muller Codes Near Erasure Capacity

[All Reed–Muller projects](../README.md)

A binary multilinear polynomial of degree at most $r$ in $m$ variables has $K$ coefficients. Observing its values gives a linear system. Even $K$ distinct evaluations can leave the system underdetermined. How many extra evaluations make the solution unique with high probability?

| Manuscript | Pages | References | Coverage |
| --- | ---: | ---: | --- |
| [Full paper · tit.pdf](pdf/tit.pdf) | 41 | 13 | Random evaluation rank, critical nullity and block recovery on the binary erasure channel |

[LaTeX sources and build instructions](latex/README.md) · [Manuscript index and verification](verification/README.md)

## Main result

Write $N=2^m$ and $R=K/N$. Fix $c_0>0$ and set $\varepsilon=c_0 N^{-1/50000}$. For all sufficiently large $m$, uniformly over $0\le r\le m$, the probability of nonunique recovery is at most $\exp(-N^{0.4973})$ in either model.

- **Independent observations.** Observe each point independently with the same probability $p\ge R+\varepsilon$.
- **Fixed sample size.** Choose a uniform subset of $\ell$ distinct points with $K+\lceil N\varepsilon\rceil\le\ell\le N$.

The overhead is additive in density. Both ranges require $1-R\ge\varepsilon$. The sufficient threshold in Theorem 1 is $m\ge\max\{10^{24},\lceil 10^7\log_2(1/c_0)\rceil\}$. This is an asymptotic result.

At the critical density $p=R$, or with exactly $K$ uniformly sampled points, the expected rank deficiency is at most $9N^{0.999979}$ for $m\ge10^{24}$. Section IX explains how to pass from the mean to block recovery. Corollary 1 gives the consequences for [Błasiok, Lou, Rosen and Sudan, Conjectures 14 and 16 and Remark 15](https://arxiv.org/pdf/2604.04188v2#page=9).

## Read the formalization

- [Theorem 1](RM/Explicit.lean#L329) gives the explicit cutoff. [RM.paper](RM/Contract.lean#L14) spells out the four bounds as finite sums.
- [The critical mean](RM/Unconditional.lean#L13) separates exterior and central rates. [Recovery from the mean](RM/Explicit.lean#L268) handles the two sampling models.
- [The expanded statement](verification/checks/Expanded.lean) checks the explicit theorem against an evaluation matrix. [An equivalent formulation](RM/Specification.lean#L60) uses the space of polynomials vanishing on the sample.
- [The manuscript index](verification/README.md) links each numbered result and equation to the relevant Lean source. Appendix C explains the scope of the correspondence.

## Build and check

From this directory, alongside [lakefile.toml](lakefile.toml), use [elan](https://github.com/leanprover/elan), Bash, Python 3.10 or later, `cmp` and either `shasum` or `sha256sum`.

```sh
lake exe cache get
bash verification/check.sh
```

To build just the library, run `lake build RM`. The entry point [RM.lean](RM.lean) imports the project. For the finite tests and checksums alone, run `bash verification/check.sh --finite` without Lean.

The project pins Lean 4.33.1 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The [verification record](verification/results.json) covers 108 project modules and 1,286 public theorem roots. Nanoda checked 36,859 declarations including dependencies. [Reproduction instructions](verification/README.md#independent-proof-checking) explain how to export the terms and check them again.

## Citation

Hongren Chen, “Random Evaluation Rank of Reed–Muller Codes Near Erasure Capacity,” manuscript with Lean 4 formalization, Dec. 2026. [Online]. Available at [github.com/RamenSensei/Repo4ReedMuller](https://github.com/RamenSensei/Repo4ReedMuller).

[Download BibTeX](citation.bib) · [Copy BibTeX](../README.md#citation)

## Contributions and contact

Contact [hungjenchen@telswarm.com](mailto:hungjenchen@telswarm.com).

The author identified the problem, wrote the initial prompts, monitored the agents in real time, suggested theoretical directions and designed the verification protocol. Astra-6.3-max assisted with the mathematical arguments, writing, Lean proofs and verification scripts. Gemini-4-Neon-Xhigh, accessed through Antigravity, helped draft the abstract and Section III. The author is responsible for reviewing and verifying the work and takes full responsibility for the manuscript and supplementary materials. The acknowledgment on page 41 gives the full disclosure.

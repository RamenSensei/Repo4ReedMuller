# Manuscript index and verification

[Project overview](../README.md) · [Full paper](../pdf/tit.pdf) · [LaTeX sources](../latex/) · [Results](results.json)

The index covers the theorem, corollary, four propositions, eleven lemmas and 82 numbered equations in the paper. Each row points to one place to start reading. The [full index](manuscript.tsv) gives 180 links with the TeX labels, source paths and line numbers. Names in the tables omit the `RM.` prefix.

**Scope.** Several equations define notation or combine earlier bounds. The index includes related definitions, special cases used in the proof and alternative derivations. In particular, the formal support estimate uses finite differences as in Appendix A. A link does not assert a separate Lean theorem with identical wording for each display. Appendix C gives details on pages 38–40.

## Numbered results

| Item | PDF page | Subject | Lean entry point |
| --- | ---: | --- | --- |
| Theorem 1 | 3 | Uniform erasure scaling with the explicit cutoff | [`Explicit.main_theorem`](../RM/Explicit.lean#L329) |
| Corollary 1 | 4 | BLRS erasures and interpolation | [`conjecture14_proved`](../RM/Unconditional.lean#L30) |
| Proposition 1 | 4 | Recovery from the critical mean | [`Explicit.recovery_from_mean`](../RM/Explicit.lean#L268) |
| Lemma 1 | 9 | Duality, distance and interpolation | [`Pivotal.rm_dual`](../RM/Pivotal.lean#L533) |
| Lemma 2 | 10 | Comparison on mixed minors | [`Coarse.Piece.center_bound`](../RM/MinorDiscard.lean#L91) |
| Lemma 3 | 11 | Marks and pivotal coordinates | [`Pivotal.mark_pivots`](../RM/Pivotal.lean#L191) |
| Lemma 4 | 12 | Threshold estimate uniform in the bias | [`threshold`](../RM/Scaling.lean#L11) |
| Lemma 5 | 14 | Changing the order in binomial tails | [`History.Contact.window_pair`](../RM/Window.lean#L72) |
| Lemma 6 | 17 | Rank under independent sampling on a cell | [`Transitive.floor_int`](../RM/Transitive.lean#L94) |
| Proposition 2 | 18 | Critical mean at exterior rates | [`square_exterior`](../RM/TransitiveExterior.lean#L164) |
| Lemma 7 | 20 | Shortening on small label sets | [`Small.dimension_bound`](../RM/SmallPower.lean#L67) |
| Lemma 8 | 21 | Keeping a deletion history safe | [`History.Guard.Safe.avoid`](../RM/Guard.lean#L96) |
| Lemma 9 | 21 | Rate bounds for a single fiber | [`History.Contact.cutoff_tail`](../RM/ContactNumeric.lean#L19) |
| Proposition 3 | 24 | Rank and shortening after safe deletions | [`History.Plan.Secure.rank`](../RM/Cut.lean#L130) |
| Proposition 4 | 26 | Rank gain on one eligible fiber | [`History.LocalData.rank_loss`](../RM/LocalBridge.lean#L79) |
| Lemma 10 | 27 | Replacing dependent indicators | [`Noise.Test.comparison`](../RM/Hybrid.lean#L135) |
| Lemma 11 | 29 | First and second moments of cell rates | [`Overlap.second_moment`](../RM/Overlap.lean#L443) |

[Expanded.lean](checks/Expanded.lean) checks that the proof term of `RM.Explicit.main_theorem` has the stated type after expanding the threshold, sampling weights and collision event. [Limits.lean](checks/Limits.lean) checks the finite bounds and convergence along arbitrary feasible sequences for the three parts of Corollary 1.

## Check a checkout

Run from the [project directory](../README.md) containing `lakefile.toml`.

```sh
lake exe cache get
bash verification/check.sh
lake env leanchecker -v RM
```

[check.sh](check.sh) checks [library inputs](library.sha256) and [manuscript files](papers.sha256), audits 265 numerical relations and runs the finite tests. It then builds the library, checks the two supplementary statements, compares the [public theorem inventory](public-roots.txt) and tests the response to six changes in the target statement. A failed direct assignment to a changed type does not imply the modified proposition is false.

For just the checksums, constants and finite tests, run `bash verification/check.sh --finite`. The tests use Python 3.10 or later and its standard library.

| Test | Scope |
| --- | --- |
| [Constants](checks/constants.py) | Exact arithmetic and interval bounds for selected inequalities. Some expressions are transcribed by hand. |
| [Observation masks](checks/mask_check.py) | Rank, nullity and pivotal events on binary cubes through dimension four |
| [Mixed minors](checks/mixed_check.py) | Puncturing and shortening histories through dimension three |
| [Rank inequalities](checks/rank_audit.py) | Equations 50, 57, 58 and the moments in Lemma 11 over finite parameter ranges |

## Independent proof checking

The [recorded run](results.json) used Lean 4.33.1 with the pinned Mathlib dependencies, [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) at `15f6055e299ad5b89345e533cc2192f4cc00f659` and [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929`. The two tools are optional for the checkout checks above. To reproduce the export, build the linked revisions using `lake build lean4export` and `cargo build --locked --release` in their respective repositories. Put `lean4export` and `nanoda_bin` on your PATH or set `LEAN4EXPORT` and `NANODA_BIN` to absolute executable paths.

After fetching Mathlib as above, run these additional commands in the project directory.

```sh
lake env python3 verification/verify.py
lake env sh -ec 'LEAN_PATH="$PWD/.check:$LEAN_PATH" leanchecker -v --fresh RM'
lake env sh -ec 'LEAN_PATH="$PWD/.check:$LEAN_PATH" python3 verification/checks/limits.py' > .check/limits.json
python3 verification/proof_paths.py > .check/dependencies.json
```

[verify.py](verify.py) builds the project modules into `.check/`, replays them with Lean, inspects public theorem types and axiom dependencies, exports proof terms and runs Nanoda. Only `propext`, `Quot.sound` and `Classical.choice` are allowed. The two negative controls check that Lean rejects a missing premise and that Nanoda rejects an [altered proof term](mutation.json). New evidence goes to `.check/evidence/`. The two uncompressed streams together need about 520 MB of disk space in addition to the build and checker resources.

The original export includes all 1,286 public theorem roots. Nanoda checked 36,859 declarations including dependencies. The six supplementary targets in [Limits.lean](checks/Limits.lean) have their own export with overlapping dependencies. The [reference paths](dependencies.json) record syntactic references in proof terms, including type annotations. They do not establish logical necessity. Kernel checks require a faithful statement and export. They do not establish novelty, bibliographic accuracy or practical decoding performance.

## Numbered equations

| Item | PDF page | Subject | Lean entry point |
| --- | ---: | --- | --- |
| Equation 1 | 1 | Multilinear evaluation | [`eval`](../RM/Code.lean#L41) |
| Equation 2 | 2 | Nullity and message ambiguity | [`rank_nullity`](../RM/Code.lean#L89) |
| Equation 3 | 3 | Explicit length threshold | [`Explicit.cutoff`](../RM/Explicit.lean#L21) |
| Equation 4 | 4 | Critical mean for every order | [`square_all`](../RM/Unconditional.lean#L13) |
| Equation 5 | 8 | Rank and shortening identities | [`Coarse.Piece.dual_rank`](../RM/MinorSpace.lean#L101) |
| Equation 6 | 9 | Deterministic cut constraints | [`Coarse.Piece.Bound`](../RM/MinorSpace.lean#L145) |
| Equation 7 | 9 | Duality and excess rank | [`Coarse.Piece.J_dual`](../RM/MinorSpace.lean#L126) |
| Equation 8 | 9 | Density derivative and its finite-difference version | [`History.Plan.red_deriv`](../RM/ContactDeriv.lean#L242) |
| Equation 9 | 9 | Residual support and absence probability | [`support_difference`](../RM/Support.lean#L148) |
| Equation 10 | 10 | Fiber expansion | [`FiberProduct.expand`](../RM/FiberProduct.lean#L180) |
| Equation 11 | 10 | Center estimate | [`Coarse.Piece.center_bound`](../RM/MinorDiscard.lean#L91) |
| Equation 12 | 10 | Shifted estimate | [`Coarse.Piece.shifted`](../RM/MinorDiscard.lean#L129) |
| Equation 13 | 11 | Binomial mixture for the rate | [`Coarse.Piece.mixture`](../RM/MinorMixture.lean#L80) |
| Equation 14 | 11 | Counting marks on a minor | [`Coarse.Piece.expected_mark`](../RM/MinorMarks.lean#L190) |
| Equation 15 | 11 | Mark bound used on the full cube | [`Pivotal.mark_vs_active`](../RM/MarkBound.lean#L188) |
| Equation 16 | 12 | Differential threshold inequality | [`Iso.differential`](../RM/Iso.lean#L230) |
| Equation 17 | 12 | Tensorization on the biased cube | [`Iso.tensor`](../RM/Iso.lean#L114) |
| Equation 18 | 13 | Tail bound for one mark | [`Iso.discard`](../RM/Discard.lean#L81) |
| Equation 19 | 14 | Exponential moment and binomial tail | [`Feasible.mgf`](../RM/Feasible.lean#L30) |
| Equation 20 | 14 | Ratios of binomial masses | [`Transitive.ratio_iter`](../RM/TransitiveShift.lean#L45) |
| Equation 21 | 14 | Logarithmic window for the order shift | [`History.Contact.log_window`](../RM/Window.lean#L13) |
| Equation 22 | 14 | Paired tail bound | [`History.Contact.window_pair`](../RM/Window.lean#L72) |
| Equation 23 | 14 | Raised order bound | [`History.Contact.window_raise`](../RM/Window.lean#L83) |
| Equation 24 | 14 | Pointwise comparison of masses | [`Window.Tilt.atom`](../RM/WindowTilt.lean#L64) |
| Equation 25 | 14 | Summed retention estimate | [`Window.Tilt.retention`](../RM/WindowRate.lean#L55) |
| Equation 26 | 15 | Choosing an orientation | [`Coarse.Piece.either_way`](../RM/MinorDiscard.lean#L43) |
| Equation 27 | 15 | Available checks on a minor | [`Coarse.Piece.checks_eq`](../RM/MinorMixture.lean#L97) |
| Equation 28 | 15 | Schedule for the two inductions | [`History.Contact.window_schedule`](../RM/WindowSchedule.lean#L128) |
| Equation 29 | 16 | Comparison after shortening | [`Coarse.Piece.short_mean`](../RM/MinorShort.lean#L97) |
| Equation 30 | 16 | Three terminal tests | [`History.Plan.last_three`](../RM/FinalPiece.lean#L134) |
| Equation 31 | 17 | Expected rank on a full cube | [`Transitive.floor_int`](../RM/Transitive.lean#L94) |
| Equation 32 | 17 | Shift conditions for the full cube | [`Transitive.Window`](../RM/TransitiveShift.lean#L168) |
| Equation 33 | 17 | Critical mean on the full cube | [`Transitive.Window.mean_at`](../RM/TransitiveMean.lean#L89) |
| Equation 34 | 19 | Parameters and deletion horizon | [`History.horizon`](../RM/SignedBridge.lean#L161) |
| Equation 35 | 19 | Width and scale bounds | [`width_le`](../RM/SignedBridge.lean#L120) |
| Equation 36 | 19 | Bounds on the deletion exponent | [`History.Contact.A_large`](../RM/ContactHorizon.lean#L38) |
| Equation 37 | 19 | Slack for small label sets | [`History.Contact.initial_slack`](../RM/ContactDrift.lean#L39) |
| Equation 38 | 20 | Rate drift | [`History.Plan.drift`](../RM/ContactDrift.lean#L122) |
| Equation 39 | 20 | Safety condition | [`History.Guard.Safe`](../RM/Guard.lean#L30) |
| Equation 40 | 20 | Dimension on a small label set | [`Small.dimension_bound`](../RM/SmallPower.lean#L67) |
| Equation 41 | 21 | Label cutoff and retained rate | [`History.Contact.cutoff_tail`](../RM/ContactNumeric.lean#L19) |
| Equation 42 | 21 | Two rate margins | [`History.Margin.binomial`](../RM/Margin.lean#L124) |
| Equation 43 | 22 | Lower bound on a shifted binomial mass | [`History.Contact.atom_shift_lower`](../RM/ContactBinomial.lean#L110) |
| Equation 44 | 22 | Lower bound on a shifted tail | [`History.Contact.shift_lower`](../RM/ContactBinomial.lean#L124) |
| Equation 45 | 22 | Hazard bound | [`History.Margin.Window.hazard`](../RM/MarginHazard.lean#L116) |
| Equation 46 | 23 | Drop in the binomial tail | [`History.Margin.Window.drop_e`](../RM/MarginShift.lean#L41) |
| Equation 47 | 23 | Two-step change of length | [`History.Margin.cdf_change`](../RM/MarginAtoms.lean#L48) |
| Equation 48 | 24 | Rank and supported dimension | [`History.Plan.Secure.rank`](../RM/Cut.lean#L130) |
| Equation 49 | 24 | Single-fiber rank and rate | [`History.Plan.fiberRank_eq`](../RM/FiberMinor.lean#L94) |
| Equation 50 | 24 | Paired rank surplus | [`Cut.pair_surplus`](../RM/CutPair.lean#L90) |
| Equation 51 | 25 | Tolerance for eligible labels | [`History.τ`](../RM/SignedBridge.lean#L157) |
| Equation 52 | 25 | Slack for the quadratic error | [`History.error_scale`](../RM/Frame.lean#L63) |
| Equation 53 | 25 | Slack for indicator replacement | [`History.error_budget`](../RM/Coupling.lean#L44) |
| Equation 54 | 26 | Dependency support and site probabilities | [`History.Plan.derivative_sum`](../RM/ContactEligible.lean#L78) |
| Equation 55 | 26 | Contact conditions | [`History.Plan.tangency`](../RM/ContactMax.lean#L148) |
| Equation 56 | 26 | Gain in rank at a contact | [`History.LocalData.thinned`](../RM/LocalBridge.lean#L55) |
| Equation 57 | 26 | Triangular lower bound averaged over shears | [`History.Plan.shearMean_le`](../RM/FiberAverage.lean#L20) |
| Equation 58 | 26 | First and mixed differences | [`History.Plan.shearMean_change`](../RM/FiberAverage.lean#L46) |
| Equation 59 | 27 | Total size of dependency classes | [`History.Plan.total_eq`](../RM/Classes.lean#L126) |
| Equation 60 | 28 | Covariance comparison | [`Noise.covariance`](../RM/NoiseCov.lean#L104) |
| Equation 61 | 28 | Bessel bound | [`Noise.bessel`](../RM/Noise.lean#L109) |
| Equation 62 | 29 | Overlap moments | [`Overlap.first_moment`](../RM/Overlap.lean#L422) |
| Equation 63 | 30 | Full-cube bound before thinning | [`Transitive.floor_int`](../RM/Transitive.lean#L94) |
| Equation 64 | 31 | Critical mean for central rates | [`critical_iid`](../RM/SignedBridge.lean#L342) |
| Equation 65 | 31 | Width change | [`History.Plan.width_change`](../RM/SignedBridge.lean#L296) |
| Equation 66 | 31 | Cumulative loss of dimension | [`History.Plan.loss_sum`](../RM/ContactGrowth.lean#L125) |
| Equation 67 | 32 | Upper and lower width bounds | [`History.Plan.width_accumulated`](../RM/ContactInterval.lean#L121) |
| Equation 68 | 32 | Terminal width | [`History.Plan.width_terminal`](../RM/ContactTerminal.lean#L59) |
| Equation 69 | 32 | Tangency and curvature | [`History.Plan.gap_deriv`](../RM/ContactMax.lean#L81) |
| Equation 70 | 32 | Log odds at a contact | [`History.Plan.Tangency.near`](../RM/ContactDrift.lean#L170) |
| Equation 71 | 33 | Rate and width increments | [`History.Plan.rate_change`](../RM/SignedBridge.lean#L283) |
| Equation 72 | 33 | Change in actual redundancy | [`Signed.Step.loss`](../RM/Signed.lean#L226) |
| Equation 73 | 33 | Change in the smooth comparison | [`Signed.Step.majorant`](../RM/Signed.lean#L235) |
| Equation 74 | 35 | Critical input to block recovery | [`square_all`](../RM/Unconditional.lean#L13) |
| Equation 75 | 35 | Duality of the two critical means | [`critical_duality`](../RM/DualMean.lean#L90) |
| Equation 76 | 35 | Feasibility and the exponent budget | [`Explicit.power_bound`](../RM/Explicit.lean#L322) |
| Equation 77 | 35 | Dual rate after raising the order | [`Feasible.raised`](../RM/Feasible.lean#L193) |
| Equation 78 | 36 | Single mark at the first density | [`Pivotal.mark_vs_active`](../RM/MarkBound.lean#L188) |
| Equation 79 | 36 | Amplification for each mark | [`mark_to_block`](../RM/Recovery.lean#L53) |
| Equation 80 | 36 | Amplification for the block event | [`block_tail`](../RM/Recovery.lean#L66) |
| Equation 81 | 37 | Binomial tail bound | [`Feasible.tail`](../RM/Feasible.lean#L48) |
| Equation 82 | 37 | Variance and fixed-size transfer | [`variance`](../RM/Sampling.lean#L148) |

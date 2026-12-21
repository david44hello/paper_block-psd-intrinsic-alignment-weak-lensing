# Lean proofs: block-PSD intrinsic-alignment semidefinite programs and tomographic ranks for weak lensing

The paper is *Cosmic Clumpiness Range Narrows Without Guessing How Galaxies Behave* ([Concept DOI 10.5281/zenodo.25325012](https://doi.org/10.5281/zenodo.25325012); second edition [v2, DOI 10.5281/zenodo.25454812](https://doi.org/10.5281/zenodo.25454812)), posted on the [main repository](https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing).

This folder proves in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) all **47 mathematical declarations** across the paper's five theorems: the closed pointed cone of pure-shear spectra (for continuous nowhere-zero `q` on `[a, c]`) and its Farkas–Moreau certificate (Theorem 1), the convexity, strong duality, attained minimum, and conditional loss walls of the `2 × 2` block-PSD profile (Theorem 2), the convexity, Cauchy–Schwarz / Schur minors, separation and lower-wall `ε–δ` bound, Cholesky upper bound, and CMB-lensing Schur bounds (under positive definite joint covariance and the amplitude-only CMB prediction law `hκ`, plus disjoint `S3`, `S_κ` and zero cross-covariance for the additive bound `(3.7b)`) of the `3 × 3` infimum profile (Theorem 3), non-Limber finite-grid block-kernel PSD, positivity of the finite-grid integrated positive linear congruence for pointwise PSD kernels and arbitrary `W` and `μ` with `μ`-integrable entries of `W Mk Wᵀ`, NLA boundary (rank at most one) and PSD equal-time interiority (relative to symmetric matrix coordinates), piecewise-constant PSD kernels, and exact fixed-simple-null Monte Carlo calibration `(3.9)` (Theorem 4), and flat-FLRW Limber disjoint-bin foreground-IA ranks (`≤ B - 1` piecewise-constant with equality conditional on nonzero directions; `≤ 2B - 3` continuous-radial with exact realization by row-indexed vectors from `P_{δI} ≡ 1` and `P_{δI}(χ) = χ` for positive continuous `F`) plus matching-angular-design geometric-nulling duality (Theorem 5).

Forty-six declarations are proved directly from Mathlib with no external cited theorem hypothesis (subject to each declaration's stated mathematical hypotheses). One declaration (`thm1_3_borellTIS`, display `(3.2)`) takes Gaussian concentration for 1-Lipschitz functions (`BorellTIS`; Borell 1975; Tsirelson, Ibragimov, and Sudakov 1976; Bandeira, Boedihardjo, and van Handel, Lemma 4.13, p. 29, `arXiv:2108.06312`) as an explicit hypothesis. Zero custom axioms are introduced. The physical construction of the angular spectra, the Theorem 3 Part 3 `n_κ = 0` modeling statement, the Theorem 4 Part 1 extended-Limber `O((ℓ + ½)^{-2})` rate, the real-space nulling lift `Hᵀ u = v`, the empirical survey analyses in Sections 4–7, and the Section 8 open questions remain outside the formalization.

Detailed scope, proof routes, and theorem-by-theorem mappings: [the proof guide](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), and [AUDIT.md](AUDIT.md). Registry comparison inputs: [RegistryChallenge.lean](RegistryChallenge.lean) (Mathlib-only imports, 47 intentional proof openings), [RegistrySolution.lean](RegistrySolution.lean) (zero proof openings), [comparator.json](comparator.json), and [formalization.yaml](formalization.yaml).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies the frozen statement digests, scans Lean sources (allowing `sorry` only in `RegistryChallenge.lean`), builds `WeakLensingIACone`, `RegistrySolution`, and `RegistryChallenge`, and checks Lean's kernel axiom reports against [AUDIT.md](AUDIT.md). It ends with:

       Audited 47 distinct declarations across 48 mapped rows (2 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

3. To run the sandboxed `lake comparator` check directly in this folder:

       lake comparator --config=comparator.json
       lake comparator --config=comparator.json --paranoid

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](../LICENSE).

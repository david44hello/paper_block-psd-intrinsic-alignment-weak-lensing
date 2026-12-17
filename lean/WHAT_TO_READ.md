# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), mathematical results from the five theorems of the paper *Nonparametric Block-PSD Intrinsic-Alignment Semidefinite Programs, Sharp Quadratic Cauchy–Schwarz Constraints, and a Four-Survey Stage-III Weak Gravitational Lensing Audit*: cones of positive semidefinite (PSD) matrices, convex profiles of least-squares fits over PSD blocks, their duals, Gaussian tail bounds, Monte Carlo calibration and ranks of tomographic bin designs.

The data space is a complete real inner product space (Theorem 2; in the paper it is finite-dimensional), a Euclidean space (Theorem 1) or a finite set of observables with a positive definite covariance (Theorem 3). The forward models are linear, with the structural assumptions stated for each result, and integrals carry the stated integrability conditions. For (3.8), positivity of the integrated congruence is proved on finite radial grids. The physical construction of the angular spectra from the matter, intrinsic-alignment and galaxy fields is not formalized; where a theorem uses a consequence of that construction (for example that a foreground lens bin and a background source bin do not overlap), the consequence is an explicit hypothesis of the Lean statement.

One cited result is taken as given: Gaussian concentration for 1-Lipschitz functions under the standard Gaussian measure, P(f ≥ E f + t) ≤ exp(−t²/2) for t > 0 (Borell 1975; Tsirelson, Ibragimov and Sudakov 1976; in this form Bandeira, Boedihardjo and van Handel, *Matrix Concentration Inequalities and Free Probability*, Lemma 4.13, p. 29, arXiv:2108.06312). It is the hypothesis `BorellTIS` of the single theorem `thm1_3_borellTIS`, display (3.2). It is not an axiom. The Lean files contain no axioms of their own, and no computer check is taken as given.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv), each with its Lean theorem or the reason it is outside the formalization. The statements are in [WeakLensingIACone/Paper/Statements.lean](WeakLensingIACone/Paper/Statements.lean), the definitions in [WeakLensingIACone/Defs/](WeakLensingIACone/Defs). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem.

## Proved

Theorem 1 (the pure-shear cone):

- `thm1_1_cone`, `thm1_1_caratheodory`: for a radial kernel q that is continuous and nonzero on [χ_min, χ_cut], the set K_GG of matrices ∫ q qᵀ dν over finite measures ν carried by that interval is a closed, pointed convex cone of PSD matrices, and each of its elements is a nonnegative combination of at most (B+1 choose 2) rank-one matrices q(χ_r) q(χ_r)ᵀ.
- `thm1_1_finCone_closed`, `thm1_1_inner`: the finite cone K̃_B = {W a : a ≥ 0} is closed, and it lies in the whitened image of K_GG when each block column is the whitened image of an element of K_GG.
- `thm1_2_invariance`: every pure-shear model with a nonnegative integrable matter spectrum carried by the interval lies in K_GG.
- `thm1_3_farkas`, `thm1_3_attained`, `thm1_3_sigma`: display (3.1) in both forms, for every data vector, with the maximum attained as stated.
- `thm1_3_borellTIS`, `thm1_3_delta_le`: display (3.2) given Gaussian concentration, and δ ≤ D.

Theorem 2 (the 2×2 block-PSD profile):

- `thm2_block_psd_iff`, `thm2_min_attained`: for A > 0 a block is PSD exactly when β_b² ≤ A γ_b, and the minimum in (3.3) is attained.
- `thm2_1_convex`, `thm2_1_slater`, `thm2_1_sublevel`: the profile is convex on (0, ∞), strictly feasible, and each sublevel set is an interval.
- `thm2_2_weak`, `thm2_2_strong`: every feasible dual pair of (3.4) bounds the profile from below, and strong duality holds with the dual maximum attained.
- `thm2_3a`, `thm2_3b_kappa`, `thm2_3b_walls`: Part 3, including the constant κ₁ under (H_pt) and both loss walls of (3.5). The local quartic wall holds for every c₀ > 0; A in (3.5) is the evaluated amplitude A₀ + δA.

Theorem 3 (the 3×3 block-PSD profile and CMB lensing):

- `thm3_1_convex`, `thm3_1_slater`, `thm3_1_minors`: convexity, strict feasibility, (3.6a) and (3.6b).
- `thm3_1_separation`, `thm3_1_lowerWall`: strict radial separation makes the gI integrand vanish almost everywhere and the magnification-GI integrand vanish everywhere; (3.6c) in ε–δ form, with the form of the γ_t and clustering predictions and global clustering coercivity as hypotheses.
- `thm3_2_chol`, `thm3_3a`, `thm3_3b`: Part 2, (3.7a) and (3.7b).

Theorem 4 (operator PSD, inclusions, calibration):

- `thm4_1_kernel_psd`, `thm4_1_congruence`: the unequal-time block kernel of square-integrable fields on every finite radial grid is PSD (and so is its real part), and spectra built from PSD kernels by positive linear congruence, integrated against any measure in k with integrable entries, are PSD (for (3.8), positivity of the integrated congruence is proved on finite radial grids). The kernel statement covers every square-integrable TATT field.
- `thm4_2a_nla`, `thm4_2a_interior`, `thm4_2a_coherent`, `thm4_2b_blocks`, `thm4_2b_kernel`: the pure linear-NLA block has rank at most one (rank one for positive matter power) and lies on the boundary; pointwise interiority of the 2×2 symmetric equal-time block where P_II^B > 0 and det M > 0; two coherent time slices can be jointly singular; piecewise-constant PSD families are PSD pointwise and their same-cell unequal-time kernels are PSD on every finite grid.
- `thm4_3_calibration`: display (3.9) for independent, identically distributed statistics at a fixed simple null.

Theorem 5 (disjoint tomographic bins):

- `thm5_1_II_diag`, `thm5_1_GI_upper`: Part 1.
- `thm5_2_counts`, `thm5_2a_rank`: (3.10a), with equality when every bin's direction is nonzero.
- `thm5_2b_kernel`, `thm5_2b_moments`, `thm5_2b_rank`, `thm5_2b_mu_strict`, `thm5_2b_exact`, `thm5_2b_generic`: (3.10b), the moment identity, (3.10c), μ₂ > ⋯ > μ_B > 0, the exact rank 2B − 3, and its realization: for positive continuous F, the spectra P_δI ≡ 1 and P_δI(χ) = χ span each foreground row, of dimension min(2, B − a).
- `thm5_dual`: geometric nulling vectors give dual-feasible points of (3.4), for the matching angular design.

## Not formalized

- The physical construction of the spectra: Bochner positivity of the 3D fields, parity invariance and the reality of the kernels it implies, the spherical-Bessel and helicity transfer functions, and the statement that CMB lensing adds no new PSD dimension.
- The continuum radial limit of (3.8): Lean proves the congruence for radial integrals on every finite radial grid.
- The extended-Limber rate O((ℓ + ½)^{−2}) of Theorem 4 Part 1, which rests on LoVerde and Afshordi (2008) and Kilbinger et al. (2017).
- The remarks after the theorems, Sections 4–7 (data, numerics and forecasts) and the open questions and conjecture of Section 8.

## Where the Lean proofs take another route

- Theorem 1 Part 1: the closedness of the finite cone K̃_B is derived as a special case of the attainment argument for Theorem 2.
- Theorem 2: the minimum in (3.3) is shown to be attained by removing the exact translation directions of the fit and bounding the remaining auto-spectrum mass; strong duality (3.4) is proved through the nearest point of the closure of the feasible predictions and the exact support function of each 2×2 block; the walls of (3.5) are proved with the active simplex, sums of column norms and Young's inequality instead of the paper's split by the smallest singular value, which gives the local wall for every c₀ > 0.
- Theorem 3 Part 3: the marginal bound rᵀΣ⁻¹r ≥ r_Sᵀ Σ_SS⁻¹ r_S is proved from the variational inequality 2vᵀr − vᵀΣv ≤ rᵀΣ⁻¹r rather than from a block-LDU factorization.
- Theorem 4 Part 3: exchangeability is obtained from independence and equal laws (the joint law is a product measure), and the count #{i : p_i ≤ α} ≤ α(N + 1) is proved by taking the index with the smallest statistic among those with p_i ≤ α.
- Theorem 5 Part 2(b): the realization of the full span uses the two spectra P_δI ≡ 1 and P_δI(χ) = χ and the strict Cauchy–Schwarz inequality for the weight F n_a / χ².

## How this release was checked

The library was built from a clean checkout with Lean 4.35.0 and the pinned Mathlib dependencies. All 47 declaration types were checked against the statement list. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for every declaration. The Gaussian concentration hypothesis in (3.2) is part of the theorem statement.

The compiled modules were replayed with `leanchecker`. A separate export included all 523 project declarations and their dependencies. All seven checker runs passed on that export, using Lean’s default and paranoid kernels, lean4lean, con-leche, con-ron, the bundled NanoDa and NanoDa 0.4.32.

The sandboxed `lake comparator` run accepted all 47 theorem statements with the supplied configuration. The same challenge and solution exports were checked again in `--paranoid` mode and in a separate run with NanoDa 0.4.32 selected explicitly. Both passed. Comparator checks agreement between the Lean statements and the proofs. The correspondence with the paper was reviewed separately.

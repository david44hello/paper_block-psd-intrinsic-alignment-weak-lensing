# Proof guide (`WeakLensingIACone`)

This guide maps all **62 proved declarations** in `WeakLensingIACone` to Theorems 1–5 of *Cosmic
Clumpiness Range Narrows Without Guessing How Galaxies Behave* (version 3,
[DOI 10.5281/zenodo.25551207](https://doi.org/10.5281/zenodo.25551207); concept
[DOI 10.5281/zenodo.25325012](https://doi.org/10.5281/zenodo.25325012)), proved on Lean `v4.35.0`
and Mathlib `v4.35.0` using only Lean's three standard axioms and no cited-theorem hypotheses,
each under the mathematical hypotheses written in `RegistryChallenge.lean`.

The Lean type signatures in `RegistryChallenge.lean` name all hypotheses. Comments above declarations
and at the head of a file (including comments in `RegistryChallenge.lean` and `LiftStatements.lean`)
are short descriptions and do not always repeat every hypothesis; in particular, `thm5_dual_realspace`
assumes the same supplied column span and auto-support conditions as `thm5_dual`, and standalone bridge
lemmas (`thm3_1_separation_ggamma`, `thm3_3_cmb_linear`, `thm5_1_II_diag`, `thm5_2b_rank`) do not supply
the abstract map, row, fiducial, or column premises of `thm3_1_lowerWall`, `thm3_3a`/`thm3_3b`, or
`thm5_dual`/`thm5_dual_realspace`. What is proved is the Lean statement below the comment.

## Conventions and normalizations

- **Farkas–Moreau (`thm1_3_*`):** `Z_Farkas(w, w_obs) := inf_{a ≥ 0} ‖w_obs - ∑_b a_b w_b‖_2`
  (unsquared Euclidean norm) and negative polar cone `polar w := {u : ⟨u, w_b⟩ ≤ 0 ∀ b}`.
- **`2 × 2` profile and dual (`thm2_*`, `thm5_dual*`):** `χ²_{2×2}(A) := inf ‖w_obs - A w_GG - pred‖²`
  (no `1/2` factor); `dualObj2 = 2⟨λ, w_obs - A w_GG⟩ - ‖λ‖² - A ∑_b t_b` under `t_b ≥ 0`,
  `⟨λ, w_{II,b}⟩ ≤ 0`, `⟨λ, w_{IIB,b}⟩ ≤ 0`, and `⟨λ, w_{GI,b}⟩² ≤ -2 t_b ⟨λ, w_{II,b}⟩`.
- **`3 × 3` profile and dual (`thm3_*`):** `1`-indexed matrix entries `m_{ij}` (`(1,2,3) = (δ,I,g)`)
  correspond to `0`-indexed `M (i-1) (j-1)` in Lean; `qform Σ r = rᵀ Σ⁻¹ r` (no `1/2` factor);
  `dualObj3 = 2 λᵀ y - λᵀ Σ λ - A ∑_b t_b` under `Z_b ⪰ 0`,
  `2 λᵀ pred(M, 0) = ∑_b (t_b M_{b,00} - Tr(Z_b M_b))`, and `λᵀ pred(0, g) ≤ 0` for `g ≥ 0`.
- **Random-field integrals (`thm4_*`):** `blockKernel` and `contCrossPower` are unnormalized
  `L²(P)` Gram integrals against any finite measure `P` (rescaled by `P(Ω)`);
  `curvedSkySpec W M = (2/π) ∫_0^∞ k² dk ∬_{ℝ²} W(k, χ₁) M(k; χ₁, χ₂) W(k, χ₂)ᵀ dχ₁ dχ₂`.
- **Monte Carlo calibration (`thm4_3_*`):** `p_cal = (1 + #{1 ≤ m ≤ N : T_m ≥ T_0}) / (1 + N)`
  and `Δχ²(A_0; y) := χ²(A_0; y) - inf_{A ∈ I} χ²(A; y)` (signed baseline `inf_{A ∈ I}`).
- **Disjoint bins (`thm5_*`):** `DisjointBins B edge n` requires strictly increasing bin edges
  with `0 < edge 0` and unit-normalized densities `∫_{edge (i-1)}^{edge i} n_i(χ) dχ = 1`.

## Module layout

- `WeakLensingIACone/Defs/Unified.lean` — all 69 mathematical definitions for Theorems 1–5
  matching the definition prefix of `RegistryChallenge.lean` byte-for-byte (re-exported by
  `Defs/Thm1.lean` through `Defs/Thm5.lean` and `Defs/Lifts.lean`).
- `WeakLensingIACone/Paper/Statements.lean` — 47 baseline declarations (including `thm1_3_borellTIS`
  proved directly from Mathlib without any external hypothesis).
- `WeakLensingIACone/Paper/LiftStatements.lean` — 15 continuum, physical-kernel, and bridge
  declarations.
- `WeakLensingIACone/Proofs/GaussianConcentration/` — 6-module Apache-2.0 Gaussian Lipschitz
  concentration proof (adapted from `nitromannitol/Lattice-Probability` / Leonardo Bonanno's
  `leobon12/lean-formalizations`) discharging Borell–TIS inside `Proofs/Thm1Part3Gaussian.lean`.
- `WeakLensingIACone/Proofs/LiftThm1.lean`, `LiftThm3.lean`, `LiftThm4.lean`, `LiftThm5.lean` —
  proofs of the 15 lift declarations.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `PrintAxioms.lean`,
  `CLAIM_MAP.tsv`, `formalization.yaml` — standalone Mathlib-only statement file (62 compared
  theorems, under 1,000 lines and 100 KiB), solution entry point, comparator configuration,
  axiom-check script, claim map, and registry metadata.

## Theorem-by-theorem summary

### Theorem 1 (12 declarations)
- `thm1_1_cone`, `thm1_1_caratheodory`, `thm1_1_finCone_closed`, `thm1_1_inner`,
  `thm1_1_inner_multi`: closed pointedness, convexity, and Carathéodory decomposition of `K_GG`
  for continuous nowhere-zero `q` on `[a, c]`; closed polyhedral `K̃_B`; `thm1_1_inner` proves
  single-multipole containment for blocks assumed to lie in `K_GG`; `thm1_1_inner_multi` proves,
  for `0 < a` and continuous `q` on `[a, c]`, multi-multipole real-space cone `K_GG^obs`
  convexity, scaling, and closed polyhedral inner approximation `K̃_B ⊆ L⁻¹ K_GG^obs` for
  measurable nonnegative integrable block spectra carried by `[a, c]`.
- `thm1_2_invariance`, `thm1_2_invariance_obs`: for `0 < a`, continuous `q` on `[a, c]`, and
  measurable nonnegative integrable `Pdd` carried by `[a, c]`, single- and multi-multipole
  matter-power and bounded measurable baryonic-suppression invariance (`0 ≤ S ≤ M`), including
  finite weighted `J_0`/`J_4` Hankel sums over finitely many multipoles
  (`hankelObs (pureShearHankelWeight ...)`). Unrestricted continuous radial Hankel integrals are
  not constructed.
- `thm1_3_farkas`, `thm1_3_attained`, `thm1_3_sigma`, `thm1_3_borellTIS`, `thm1_3_delta_le`:
  Farkas–Moreau duality `(3.1)`, attainment of primal and dual optima, whitened-to-covariance
  equivalence, Gaussian tail concentration `(3.2)` for `a_0 ≥ 0`, `t > 0` via
  `GaussLipConcentration`, and statistical dimension bound `δ ≤ D`.

### Theorem 2 (10 declarations)
- `thm2_block_psd_iff`, `thm2_min_attained`, `thm2_1_convex`, `thm2_1_slater`, `thm2_1_sublevel`,
  `thm2_2_weak`, `thm2_2_strong`, `thm2_3a`, `thm2_3b_kappa`, `thm2_3b_walls`: in a complete real
  inner product space `V`, `2 × 2` block-PSD convexity, Slater feasibility, sublevel connectedness,
  attained minimum (`A > 0`), exact strong duality `(3.4)` (`A > 0`), unconstrained no-PSD collapse
  (`A_0 > 0`, noiseless `A_0 w_GG`, `w_GG ∈ span(range(W_GI))`), and conditional local quartic
  (`A > 0`, `|A - A_0| ≤ c_0 A`, with `c_CS` depending on `c_0, A_0, η` and the design) / global
  quadratic (`A ≥ 2 A_0`, with `c_∞` depending on `A_0, η` and the design) loss walls `(3.5)`
  under `(H_pt)` when `w_GG = -W_GI η ≠ 0`.

### Theorem 3 (12 declarations)
- `thm3_1_convex`, `thm3_1_slater`, `thm3_1_minors`, `thm3_1_separation`,
  `thm3_1_separation_ggamma`, `thm3_1_lowerWall`: for `Sig.PosDef`, global convexity on `(0, ∞)`,
  Slater feasibility, Cauchy–Schwarz / Schur minors `(3.6a)`–`(3.6b)` (`A > 0`), strict radial
  separation (`s ≤ χ_max`, `n_L = 0` above `s`, `n_S = 0` below `s`) vanishing and standalone Eq.
  `(2.3)` `C_ggamma` elimination of `gI` and magnification-`GI` for arbitrary `α` (plus linear
  `(m_13, m_11)` reduction on interval-integrable `K`-block weights), and the `ε–δ` lower-wall
  limit `(3.6c)` under global clustering coercivity and the assumed linear `γ_t` and clustering
  prediction forms.
- `thm3_2_chol`, `thm3_2_nonattainment`, `thm3_2_primal_dual_cert`: Cholesky upper bound on
  infima (`Sig.PosDef`, `A > 0`), explicit non-attainment at `A = 1` with target `(0, 1)` on
  `1`-indexed `(m_33, m_23)`, and `3 × 3` conic weak duality with primal–dual attainment certificate.
- `thm3_3_cmb_linear`, `thm3_3a`, `thm3_3b`: standalone `n_κ ≡ 0` CMB-lensing linearity in
  `Blocks3 K` with `C_kk = A C_kk^fid` under five interval-integrability hypotheses, plus the
  `6 × 2pt` Schur lower bounds `(3.7a)`–`(3.7b)` (`Sig.PosDef`, `A > 0`, for an abstract linear map
  `pred` and independent fiducial vector `y_fid`, assuming `h_κ` on `S_κ`, and disjoint `S_3, S_κ`
  with zero cross-covariance for `(3.7b)`; standalone `thm3_3_cmb_linear` constructs one
  three-coordinate map and does not supply `h_κ` for every selected coordinate inside `thm3_3a`/`thm3_3b`).

### Theorem 4 (13 declarations)
- `thm4_1_kernel_psd`, `thm4_1_congruence`, `thm4_1_continuous_eq38`, `thm4_1_curved_sky_kernels`:
  finite-grid unnormalized `L²(P)` Gram-kernel PSD under finite measure `P`, finite-grid
  integrated congruence positivity, continuous Eq. `(3.8)` triple-integral `curvedSkySpec` PSD
  (under Fubini and `k`-integrability) together with finite-grid `RadialPSD` under pointwise
  `L²(P)`, and specialization to `curvedSkyTransfer` combining `sphericalBessel`,
  `spin2GradKernel`, and `tattHelicityKernel` (`h = 0, 1, 2`) for every `ℓ ≥ 2`.
- `thm4_2a_tatt_continuum`, `thm4_2a_nla`, `thm4_2a_interior`, `thm4_2a_coherent`: for
  real-valued fields `δ, δ_m, δ_g, s` on a finite radial grid `Fin R` (no wavenumber `k`; not
  identified with the complex Fourier-mode TATT model),
  symmetric traceless `tattTensor` with concrete sky-plane spin-2 projections `skyProjE`/`skyProjB`,
  unnormalized `L²(P)` PSD Gram kernels for square-integrable fields, pure linear-NLA boundary
  (`γ_E = (C_1 (k̂·e₁)²/2) δ_m`, `γ_B = 0`, `det = 0`, `P_II^B = 0`, rank `1` when
  `∫ |δ_m|² dP > 0` and `0` when `= 0`) derived directly from `C_{1δ} = C_2 = 0`, orthonormal
  `(e₁, e₂)` with `k̂·e₂ = 0`, and `tidalTensor`, positive definiteness of the `3 × 3` equal-time
  block from `det M_eq > 0` (while open-neighborhood strict interiority in symmetric matrix and
  B-mode coordinates is proved for `2 × 2` blocks in `thm4_2a_interior`), and coherent-slice
  singularity counterexample.
- `thm4_2b_blocks`, `thm4_2b_kernel`, `thm4_2b_continuum_kblock`: finite `K`-block
  piecewise-constant PSD cone inclusion (uncorrelated cells) pointwise, on finite grids, via
  `RadialPSD`, and through `curvedSkySpec` under radial cell-wise and `k`-integrability.
- `thm4_3_calibration`, `thm4_3_gaussian_sdp_calibration`: exact finite-sample rank-exchangeable
  calibration `(3.9)` (`P(p_cal ≤ α) ≤ max(α, 0)`), plus continuity, measurability, nonnegativity
  for `A_0 ∈ I`, and exact Type-I control of `deltaChi2_2x2` and `deltaChi2_3x3` for nonempty
  `I ⊆ (0, ∞)`, `A_0 > 0`, `Sig.PosDef`, and measurable i.i.d. draws `y_0 + L z^(m)`.

### Theorem 5 (15 declarations)
- `thm5_1_II_diag`, `thm5_1_GI_upper`: unit-normalized disjoint-bin `II` diagonalization and the
  three upper-triangular `GI` support ingredients (`edge B ≤ χ_max`: earlier kernels vanish on
  bin `a`, other densities integrate to `0` on bin `a`, and `{a+1,…,B}` has `B - a` elements; no
  `GI` matrix is defined).
- `thm5_2_counts`, `thm5_2a_rank`, `thm5_2a_generic`: cross-pair excess counts (`28` at `B = 10`,
  second excess identity for `B ≥ 2`) and piecewise-constant rank `≤ B - 1` (natural subtraction),
  upgraded in `thm5_2a_generic` to exact rank `B - 1` and excess `(B - 1 choose 2)` from
  `DisjointBins`, positive continuous `F` on `(0, ∞)`, `edge B ≤ χ_max`, and `B ≥ 2`.
- `thm5_2b_kernel`, `thm5_2b_moments`, `thm5_2b_rank`, `thm5_2b_mu_strict`, `thm5_2b_exact`,
  `thm5_2b_generic`, `thm5_2b_exact_from_bins`: kernel factorization `(3.10b)` and moment identity
  (`1 ≤ a < b ≤ B`, `edge B ≤ χ_max`), strict ordering `μ_2 > ⋯ > μ_B > 0`, and exact equality
  `S = giSpan` with rank `2B - 3` and excess `(B - 2 choose 2)` over all moment-integrable `P`
  from `DisjointBins`, positive continuous `F` on `(0, ∞)`, `edge B ≤ χ_max`, and `B ≥ 2`.
- `thm5_dual`, `thm5_dual_realspace`, `thm5_dual_realspace_obstruction`: geometric-nulling
  dual-cone embedding in `(3.4)` for abstract angular and real-space (`Hᵀ u = v`) designs (for
  invertible `L`, taking supplied auto-supported `II`/`II^B` columns and `GI` cross parts in `U`
  as hypotheses, without identifying those arrays with the integral and rank constructions of
  `thm5_1_II_diag`/`thm5_2b_rank`), plus the non-injective `H` obstruction (concrete `B = 3, D = 1,
  H = 1ᵀ` counterexample for `dim U ≤ 2`).

## Not formalized

- The shear spectra `C_ℓ^E, C_ℓ^B` of Eq. `(2.3)` and deriving from `(2.3)` the column vectors
  `w_GG, w_GI, w_II, w_II^B` and the linear map `pred` (Lean takes arbitrary vectors and an
  arbitrary linear map), plus `w* = L^{-⊤} u*` in Theorem 1 Part 3.
- Deriving Eq. `(3.8)` as an identity from the random field; deriving kernel reality and B-mode
  decoupling in general from statistical parity (for pure linear NLA `C_{1δ} = C_2 = 0`, `γ_B = 0`
  is derived directly from `skyProjB` on `tidalTensor` and an orthonormal sky frame `(e₁, e₂)`
  with `k̂ · e₂ = 0`); open-neighborhood strict interiority for `3 × 3` TATT blocks; composing the
  standalone separation, CMB-linearity, `II`-diagonalization, and `GI`-span (`thm5_2b_rank`)
  bridges into `thm3_1_lowerWall` (and defining `C^gg`), `thm3_3a`/`thm3_3b`, and
  `thm5_dual`/`thm5_dual_realspace`.
- The cited LoVerde & Afshordi (2008) / Kilbinger et al. (2017) extended-Limber
  `O((ℓ + 1/2)^{-2})` asymptotic expansion noted at the end of Theorem 4 Part 1.
- The unnumbered one-slice finer-grid remark in Theorem 5, the free-matter remark, all empirical
  Stage-III survey analyses in Sections 4–7 (DES Y3, KiDS-1000, HSC Y1, DES Y1), and the Section
  8 open questions and §8.3 inequality/conjecture.

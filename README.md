# Cosmic Clumpiness Range Narrows Without Guessing How Galaxies Behave

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/IZMTH.HGATF  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25639718  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25325012  
**Hexagon Math:** https://hexagonmath.org/2612.04532

## Abstract

Weak-lensing surveys infer a matter-clustering amplitude S_8 that lies 2–3σ below the value inferred from the cosmic microwave background (CMB), but these analyses model galaxy intrinsic alignments (IA) and galaxy bias with low-dimensional parametric templates. We ask which constraints on the matter-power amplitude survive, at a fixed background expansion history, when every parametric IA and bias model is dropped and only positive semidefiniteness (PSD) of the three-dimensional matter–IA–galaxy cross-spectral matrices is imposed. We prove five theorems. Zero-IA cosmic shear forms a closed, pointed convex cone that contains the predictions of every nonnegative matter power spectrum on the analyzed radial range, including arbitrary baryonic feedback, and its finite polyhedral inner approximations yield Farkas-type test statistics with Gaussian concentration bounds. Fixed-template profiles in the matter-power amplitude A are convex semidefinite programs: 2×2 blocks for cosmic shear, with a closed-form dual and, for noiseless pure-shear data under an explicit pointedness hypothesis, quartic local and quadratic global loss walls; and 3×3 blocks for joint shear, galaxy–galaxy lensing and clustering (3×2pt), where opposing Cauchy–Schwarz constraints pinch the amplitude under strict lens–source separation and IA-free CMB lensing adds exact lower bounds. The PSD structure persists on the curved sky without the Limber approximation, and in disjoint tomographic bins the foreground IA contamination of the cross-bin spectra has rank at most 2B−3 at each multipole, however it varies in redshift. Applied to DES Y3, KiDS-1000, HSC Y1 and DES Y1 data with matched Monte Carlo calibration, the nonparametric 3×2pt program narrows the DES Y3 95% reference-threshold region for the linear amplitude proxy S_{8,lin} from [0.525, 0.821] (cosmic shear alone) to [0.772, 0.816], a factor of 6.8. We also find that the KiDS-1000 covariance in a public reanalysis archive is rank-deficient (rank 135 of 270) and replace it with the full-rank official release.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/tree/main/lean (62 declarations checked with lake comparator and nanoda 0.4.32). All 62 compared declarations across Theorems 1–5 of version 3 are proved from Lean's three standard axioms alone, with no cited-theorem hypotheses, no custom axioms, and no native_decide, each under the mathematical hypotheses written in its statement in lean/RegistryChallenge.lean (with Theorems 3 and 5 — specifically thm3_1_lowerWall, thm3_3a/thm3_3b, and thm5_dual/thm5_dual_realspace — proved for abstract linear maps and supplied row, column, and fiducial premises rather than composed with a concrete physical survey design; thm1_2_invariance_obs covering finite weighted J_0/J_4 Hankel sums over finitely many multipoles rather than unrestricted continuous radial integrals; and thm4_2a_tatt_continuum modeling real-valued fields on a finite radial grid rather than the complex Fourier-mode model); in particular, Gaussian concentration for 1-Lipschitz functions (Borell–TIS) in WeakLensingIACone.thm1_3_borellTIS is proved directly from Mathlib v4.35.0 via the Apache-2.0 modules in lean/WeakLensingIACone/Proofs/GaussianConcentration/ (attributed in NOTICE). Not formalized: the shear spectra C_l^E, C_l^B of Eq. (2.3) and deriving from (2.3) the column vectors w_GG, w_GI, w_II, w_II^B and linear map pred (plus w* = L^{-T} u* in Theorem 1 Part 3); deriving Eq. (3.8) as an identity from the random field; deriving kernel reality and B-mode decoupling in general from statistical parity (for pure linear NLA C_{1delta} = C_2 = 0, gamma_B = 0 is derived directly in thm4_2a_tatt_continuum); open-neighborhood strict interiority for 3 x 3 TATT blocks (proved for 2 x 2 blocks in thm4_2a_interior); composing the standalone separation, CMB-linearity, II-diagonalization, and GI-span bridges into thm3_1_lowerWall (and defining C^gg), thm3_3a/thm3_3b (where standalone thm3_3_cmb_linear does not supply h_kappa inside the bounds), and thm5_dual/thm5_dual_realspace; the cited extended-Limber O((l + 1/2)^{-2}) asymptotic expansion in Theorem 4 Part 1; the unnumbered one-slice finer-grid remark and other post-theorem remarks; and all empirical Stage-III survey analyses in Sections 4–7 (DES Y3, KiDS-1000, HSC Y1, DES Y1) and Section 8 open questions / §8.3 inequality.

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_block-psd-intrinsic-alignment-weak-lensing/

## Contents

- `paper/block_psd_intrinsic_alignment_weak_lensing_v4.pdf`: the paper (v4, 21 pages).
- `paper/block_psd_intrinsic_alignment_weak_lensing_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/blob/main/timestamps/v2/SHA256SUMS.txt) (53 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:20:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:12:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 20:15:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981597** (`2026-12-25 20:43:43 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

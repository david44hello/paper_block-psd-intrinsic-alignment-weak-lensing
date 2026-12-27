# Cosmic Clumpiness Range Narrows Without Guessing How Galaxies Behave

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/IZMTH.HGATF  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25688831  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25325012  
**Hexagon Math:** https://hexagonmath.org/2612.04532

## Abstract

Weak-lensing surveys often infer a matter-clustering amplitude S_8 lying 1.5–3σ below the cosmic microwave background value, yet standard pipelines assume parametric galaxy intrinsic-alignment (IA) and galaxy-bias templates. At a fixed expansion history and redshift distributions, we drop all parametric IA and bias models and impose finite-block positive semidefiniteness (PSD) of the three-dimensional matter–IA–galaxy cross-spectra. Five theorems establish the zero-IA pure-shear convex cone (covering arbitrary nonnegative matter spectra and baryonic feedback), convex fixed-template semidefinite programs for cosmic shear and joint 3×2pt with conditional two-sided walls and CMB-lensing lower bounds, curved-sky non-Limber operator PSD, and Stage-IV foreground-IA ranks. Applied to DES Y3, KiDS-1000, HSC Y1, and DES Y1 with matched Monte Carlo calibration, nonparametric 3×2pt narrows the DES Y3 95% benchmark region for the linear amplitude proxy S_{8,lin} from [0.525, 0.821] (cosmic shear) to [0.772, 0.816], a factor of 6.8, while uncovering and replacing a rank-135/270 KiDS-1000 covariance in a public reanalysis archive.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/tree/main/lean (62 declarations checked with lake comparator and nanoda 0.4.32). All 62 compared declarations across Theorems 1–5 of version 3 are proved from Lean's three standard axioms alone, with no cited-theorem hypotheses, no custom axioms, and no native_decide, each under the mathematical hypotheses written in its statement in lean/RegistryChallenge.lean (with Theorems 3 and 5 — specifically thm3_1_lowerWall, thm3_3a/thm3_3b, and thm5_dual/thm5_dual_realspace — proved for abstract linear maps and supplied row, column, and fiducial premises rather than composed with a concrete physical survey design; thm1_2_invariance_obs covering finite weighted J_0/J_4 Hankel sums over finitely many multipoles rather than unrestricted continuous radial integrals; and thm4_2a_tatt_continuum modeling real-valued fields on a finite radial grid rather than the complex Fourier-mode model); in particular, Gaussian concentration for 1-Lipschitz functions (Borell–TIS) in WeakLensingIACone.thm1_3_borellTIS is proved directly from Mathlib v4.35.0 via the Apache-2.0 modules in lean/WeakLensingIACone/Proofs/GaussianConcentration/ (attributed in NOTICE). Not formalized: the shear spectra C_l^E, C_l^B of Eq. (2.3) and deriving from (2.3) the column vectors w_GG, w_GI, w_II, w_II^B and linear map pred (plus w* = L^{-T} u* in Theorem 1 Part 3); deriving Eq. (3.8) as an identity from the random field; deriving kernel reality and B-mode decoupling in general from statistical parity (for pure linear NLA C_{1delta} = C_2 = 0, gamma_B = 0 is derived directly in thm4_2a_tatt_continuum); open-neighborhood strict interiority for 3 x 3 TATT blocks (proved for 2 x 2 blocks in thm4_2a_interior); composing the standalone separation, CMB-linearity, II-diagonalization, and GI-span bridges into thm3_1_lowerWall (and defining C^gg), thm3_3a/thm3_3b (where standalone thm3_3_cmb_linear does not supply h_kappa inside the bounds), and thm5_dual/thm5_dual_realspace; the cited extended-Limber O((l + 1/2)^{-2}) asymptotic expansion in Theorem 4 Part 1; the unnumbered one-slice finer-grid remark and other post-theorem remarks; and all empirical Stage-III survey analyses in Sections 4–7 (DES Y3, KiDS-1000, HSC Y1, DES Y1) and Section 8 open questions / §8.3 inequality.

Theorem numbers as in version 5 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_block-psd-intrinsic-alignment-weak-lensing/

## Contents

- `paper/block_psd_intrinsic_alignment_weak_lensing_v5.pdf`: the paper (v5, 26 pages).
- `paper/block_psd_intrinsic_alignment_weak_lensing_v5.tex`: its LaTeX source.
- `paper/figs/fig1_desy3_s8_pinch.pdf, paper/figs/fig2_multiprobe_tails.pdf, paper/figs/fig3_nonlimber_stage4.pdf`: the figures.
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
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 14:25:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981851** (`2026-12-27 14:38:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

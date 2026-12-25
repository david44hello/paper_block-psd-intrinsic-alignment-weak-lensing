# Cosmic Clumpiness Range Narrows Without Guessing How Galaxies Behave

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/IZMTH.HGATF  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25551207  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25325012  
**Preprint (Hexagon):** https://hexagonmath.org/2612.04532

This repository contains the manuscript, its LaTeX source, and the Lean 4 formalization (`lean/`).

## Summary

Weak-lensing surveys infer a matter-clustering amplitude `S_8` that lies `2–3σ` below the value inferred from the cosmic microwave background (CMB), while modeling galaxy intrinsic alignments (IA) and galaxy bias with low-dimensional parametric templates. We determine which constraints on the matter-power amplitude survive, at a fixed background expansion history, when every parametric IA and bias model is dropped and only positive semidefiniteness (PSD) of the three-dimensional matter–IA–galaxy cross-spectral matrices is imposed. Across five theorems, we prove that zero-IA cosmic shear forms a closed, pointed convex cone whose finite polyhedral inner approximations yield Farkas-type test statistics with Gaussian concentration bounds; that fixed-template profiles in the matter-power amplitude `A` are convex semidefinite programs (`2 × 2` blocks for cosmic shear with a closed-form dual and, for noiseless pure-shear data under an explicit pointedness hypothesis, quartic local / quadratic global loss walls, and `3 × 3` blocks for `3 × 2pt` where opposing Cauchy–Schwarz constraints pinch `A` under strict lens–source separation and IA-free CMB lensing adds exact lower bounds); and that the PSD structure persists on the curved sky without the Limber approximation with foreground IA contamination of rank at most `2B − 3` per multipole in disjoint tomographic bins. Applied to DES Y3, KiDS-1000, HSC Y1, and DES Y1 data with matched Monte Carlo calibration, the nonparametric `3 × 2pt` program narrows the DES Y3 95% reference-threshold region for `S_8,lin` from `[0.525, 0.821]` to `[0.772, 0.816]`, a factor of `6.8`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/block_psd_intrinsic_alignment_weak_lensing_v3.pdf` | Manuscript PDF (`v3`, 21 pages) |
| `paper/block_psd_intrinsic_alignment_weak_lensing_v3.tex` | LaTeX source (`v3`) |
| `lean/` | Lean 4 formalization, statement by statement in `lean/CLAIM_MAP.tsv` |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/tree/main/lean (62 declarations checked with lake comparator and nanoda 0.4.32). All 62 compared declarations across Theorems 1–5 of version 3 are proved from Lean's three standard axioms alone, with no cited-theorem hypotheses, no custom axioms, and no native_decide, each under the mathematical hypotheses written in its statement in lean/RegistryChallenge.lean; in particular, Gaussian concentration for 1-Lipschitz functions (Borell–TIS) in WeakLensingIACone.thm1_3_borellTIS is proved directly from Mathlib v4.35.0 via the Apache-2.0 modules in lean/WeakLensingIACone/Proofs/GaussianConcentration/ (attributed in NOTICE). Not formalized: the shear spectra C_l^E, C_l^B of Eq. (2.3) and deriving from (2.3) the column vectors w_GG, w_GI, w_II, w_II^B and linear map pred (plus w* = L^{-T} u* in Theorem 1 Part 3); deriving Eq. (3.8) as an identity from the random field; deriving kernel reality and B-mode decoupling in general from statistical parity (for pure linear NLA C_{1delta} = C_2 = 0, gamma_B = 0 is derived directly in thm4_2a_tatt_continuum); open-neighborhood strict interiority for 3 x 3 TATT blocks (proved for 2 x 2 blocks in thm4_2a_interior); composing the standalone separation, CMB-linearity, II-diagonalization, and GI-span bridges into thm3_1_lowerWall (and defining C^gg), thm3_3a/thm3_3b, and thm5_dual/thm5_dual_realspace; the cited extended-Limber O((l + 1/2)^{-2}) asymptotic expansion in Theorem 4 Part 1; the unnumbered one-slice finer-grid remark and other post-theorem remarks; and all empirical Stage-III survey analyses in Sections 4–7 (DES Y3, KiDS-1000, HSC Y1, DES Y1) and Section 8 open questions / §8.3 inequality.

Theorem numbers as in version 3 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_block-psd-intrinsic-alignment-weak-lensing/

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
(cd lean && lake comparator --config=comparator.json)
```

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (53 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:20:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:12:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

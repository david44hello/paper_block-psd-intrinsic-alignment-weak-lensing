# Cosmic Clumpiness Range Narrows Without Guessing How Galaxies Behave

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/IZMTH.HGATF  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25551207  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25325012  
**Preprint (Hexagon):** https://hexagonmath.org/2612.04532

This repository contains the manuscript, its LaTeX source, and the Lean 4 formalization (`lean/`, `comparator/`).

## Summary

Weak-lensing surveys infer a matter-clustering amplitude `S_8` that lies `2–3σ` below the value inferred from the cosmic microwave background (CMB), while modeling galaxy intrinsic alignments (IA) and galaxy bias with low-dimensional parametric templates. We determine which constraints on the matter-power amplitude survive, at a fixed background expansion history, when every parametric IA and bias model is dropped and only positive semidefiniteness (PSD) of the three-dimensional matter–IA–galaxy cross-spectral matrices is imposed. Across five theorems, we prove that zero-IA cosmic shear forms a closed, pointed convex cone whose finite polyhedral inner approximations yield Farkas-type test statistics with Gaussian concentration bounds; that fixed-template profiles in the matter-power amplitude `A` are convex semidefinite programs (`2 × 2` blocks for cosmic shear with a closed-form dual and, for noiseless pure-shear data under an explicit pointedness hypothesis, quartic local / quadratic global loss walls, and `3 × 3` blocks for `3 × 2pt` where opposing Cauchy–Schwarz constraints pinch `A` under strict lens–source separation and IA-free CMB lensing adds exact lower bounds); and that the PSD structure persists on the curved sky without the Limber approximation with foreground IA contamination of rank at most `2B − 3` per multipole in disjoint tomographic bins. Applied to DES Y3, KiDS-1000, HSC Y1, and DES Y1 data with matched Monte Carlo calibration, the nonparametric `3 × 2pt` program narrows the DES Y3 95% reference-threshold region for `S_8,lin` from `[0.525, 0.821]` to `[0.772, 0.816]`, a factor of `6.8`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/block_psd_intrinsic_alignment_weak_lensing_v3.pdf` | Manuscript PDF (`v3`, 21 pages) |
| `paper/block_psd_intrinsic_alignment_weak_lensing_v3.tex` | LaTeX source (`v3`) |
| `lean/` | Lean 4 formalization, statement by statement in `lean/CLAIM_MAP.tsv` |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`; byte-identical to `v1`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 41 of 47 checked statements are proved unconditionally (Theorem 2, and in matrix form the parts of Theorems 1 and 3–5 on cones, convexity, duality, the Cholesky loss bound, ranks, with equality in Equation 3.10a when the vector of every foreground bin is nonzero, and calibration for independent, identically distributed statistics, where spectra and integrands are assumed integrable and the positivity in Equation 3.8 and the kernels of Theorem 4 are taken on finite radial grids), and 6 (the tail bound in Equation 3.2, the inner approximation in Part 1 of Theorem 1, the lower bound in Equation 3.6c under the clustering coercivity supposed in Theorem 3, the lower bounds in Equations 3.7a and 3.7b, and the nulling statement of Theorem 5 for angular data) are proved from Gaussian concentration for Lipschitz functions, cited from Borell, 1975, and from Tsirelson, Ibragimov, and Sudakov, 1976, and from the form of the block columns and predictions, which this paper derives by hand, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1 and 3–5 with their multipole sums, continuous radial integrals, and random fields, the extended-Limber rate in Theorem 4, the example without a minimizer and the primal–dual certificate in Part 2 of Theorem 3, and the survey analyses are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (53 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:20:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:12:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

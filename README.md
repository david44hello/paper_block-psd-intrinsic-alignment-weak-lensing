# Cosmic Clumpiness Range Narrows Without Guessing How Galaxies Behave

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 20, 2026; wording update, mathematics and Lean source unchanged from `v1`)  
**Zenodo DOI:** [`v2`: 10.5281/zenodo.25454812](https://doi.org/10.5281/zenodo.25454812) · [`v1`: 10.5281/zenodo.25325013](https://doi.org/10.5281/zenodo.25325013) · [Latest version: 10.5281/zenodo.25325012](https://doi.org/10.5281/zenodo.25325012)

This repository contains the frozen manuscript (`v2`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`, unchanged from `v1`) for *Cosmic Clumpiness Range Narrows Without Guessing How Galaxies Behave*.

## Summary

Weak-lensing surveys infer a matter-clustering amplitude `S_8` that lies `2–3σ` below the value inferred from the cosmic microwave background (CMB), while modeling galaxy intrinsic alignments (IA) and galaxy bias with low-dimensional parametric templates. We determine which constraints on the matter-power amplitude survive, at a fixed background expansion history, when every parametric IA and bias model is dropped and only positive semidefiniteness (PSD) of the three-dimensional matter–IA–galaxy cross-spectral matrices is imposed. Across five theorems, we prove that zero-IA cosmic shear forms a closed, pointed convex cone whose finite polyhedral inner approximations yield Farkas-type test statistics with Gaussian concentration bounds; that fixed-template profiles in the matter-power amplitude `A` are convex semidefinite programs (`2 × 2` blocks for cosmic shear with a closed-form dual and, for noiseless pure-shear data under an explicit pointedness hypothesis, quartic local / quadratic global loss walls, and `3 × 3` blocks for `3 × 2pt` where opposing Cauchy–Schwarz constraints pinch `A` under strict lens–source separation and IA-free CMB lensing adds exact lower bounds); and that the PSD structure persists on the curved sky without the Limber approximation with foreground IA contamination of rank at most `2B − 3` per multipole in disjoint tomographic bins. Applied to DES Y3, KiDS-1000, HSC Y1, and DES Y1 data with matched Monte Carlo calibration, the nonparametric `3 × 2pt` program narrows the DES Y3 95% reference-threshold region for `S_8,lin` from `[0.525, 0.821]` to `[0.772, 0.816]`, a factor of `6.8`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/block_psd_intrinsic_alignment_weak_lensing_v2.pdf` | Frozen `v2` manuscript PDF (21 pages; MD5 `cc0f410664f8d7ad5e97755f7a1aeab9`) |
| `paper/block_psd_intrinsic_alignment_weak_lensing_v2.tex` | Public LaTeX source for `v2` (MD5 `426ebac200762ca25bab30a7e27a700f`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`47` mapped declarations across `35` `.lean` files, `0` custom axioms; byte-identical to `v1`) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`; byte-identical to `v1`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

The main results are verified in Lean 4 given the stated hypotheses described next, checked with `lake comparator` using `nanoda 0.4.32` (zero custom axioms; `47` mapped declarations across `35` `.lean` files: `46` proved directly and `1` proved given Gaussian concentration for Lipschitz functions [Borell 1975; Tsirelson, Ibragimov, and Sudakov 1976]). Specifically, Theorems 1–5 are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), including positivity in (3.8) on finite radial grids; display (3.2) uses Gaussian concentration for Lipschitz functions as an explicit hypothesis. The physical construction of the spectra, the extended-Limber rate, the numerical analyses of Sections 4–7, and the Section 8 open questions remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

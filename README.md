# Cosmic Clumpiness Range Narrows Without Guessing How Galaxies Behave

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Cosmic Clumpiness Range Narrows Without Guessing How Galaxies Behave*.

## Summary

Weak-lensing surveys infer a matter-clustering amplitude `S_8` that lies `2–3σ` below the value inferred from the cosmic microwave background (CMB), while modeling galaxy intrinsic alignments (IA) and galaxy bias with low-dimensional parametric templates. We determine which constraints on the matter-power amplitude survive, at a fixed background expansion history, when every parametric IA and bias model is dropped and only positive semidefiniteness (PSD) of the three-dimensional matter–IA–galaxy cross-spectral matrices is imposed. Across five theorems, we prove that zero-IA cosmic shear forms a closed, pointed convex cone whose finite polyhedral inner approximations yield Farkas-type test statistics with Gaussian concentration bounds; that fixed-template profiles in the matter-power amplitude `A` are convex semidefinite programs (`2 × 2` blocks for cosmic shear with a closed-form dual and, for noiseless pure-shear data under an explicit pointedness hypothesis, quartic local / quadratic global loss walls, and `3 × 3` blocks for `3 × 2pt` where opposing Cauchy–Schwarz constraints pinch `A` under strict lens–source separation and IA-free CMB lensing adds exact lower bounds); and that the PSD structure persists on the curved sky without the Limber approximation with foreground IA contamination of rank at most `2B − 3` per multipole in disjoint tomographic bins. Applied to DES Y3, KiDS-1000, HSC Y1, and DES Y1 data with matched Monte Carlo calibration, the nonparametric `3 × 2pt` program narrows the DES Y3 95% reference-threshold region for `S_8,lin` from `[0.525, 0.821]` to `[0.772, 0.816]`, a factor of `6.8`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/block_psd_intrinsic_alignment_weak_lensing_v1.pdf` | Frozen `v1` manuscript PDF (21 pages) |
| `paper/block_psd_intrinsic_alignment_weak_lensing.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`47` mapped declarations across `35` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`47` mapped declarations: `46` proved directly and `1` proved given Gaussian concentration for Lipschitz functions [Borell 1975; Tsirelson, Ibragimov, and Sudakov 1976], `0` custom axioms; physical spectrum construction, extended-Limber rate, numerical survey analyses, and Section 8 open questions remain in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, mathematical results from Theorems 1–5: the closed pointed cone of pure-shear spectra and its Farkas–Moreau certificate (Theorem 1); convexity, strong duality, attained minimum, and loss walls of the `2 × 2` block-PSD profile (Theorem 2); the Cauchy–Schwarz pinch and CMB-lensing Schur bounds of the `3 × 3` profile (Theorem 3); operator positivity (including positivity in (3.8) on finite radial grids), boundary and interior statements, and exact Monte Carlo calibration (Theorem 4); and the foreground intrinsic-alignment rank bounds for disjoint tomographic bins (Theorem 5), with display (3.2) proved given Gaussian concentration for Lipschitz functions. The physical construction of the spectra, the extended-Limber rate, the numerical analyses of Sections 4–7, and the Section 8 open questions remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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

# Lean proofs: block-PSD intrinsic-alignment semidefinite programs in weak gravitational lensing

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing).

This folder proves in Lean 4, with Lean's mathematical library, mathematical results from the paper's five theorems: the closed pointed cone of pure-shear spectra and its Farkas–Moreau certificate (Theorem 1), the convexity, strong duality, attained minimum and loss walls of the 2×2 block-PSD profile (Theorem 2), the Cauchy–Schwarz pinch and the CMB-lensing Schur bounds of the 3×3 profile (Theorem 3), operator positivity, the boundary and interior statements and the exact Monte Carlo calibration (Theorem 4), and the ranks of the foreground intrinsic-alignment spectra for disjoint tomographic bins (Theorem 5). The forward models are linear, with the structural assumptions stated for each result; for (3.8), positivity of the integrated congruence is proved on finite radial grids. One tail bound, display (3.2), takes Gaussian concentration for Lipschitz functions as a hypothesis. The physical construction of the spectra and the extended-Limber rate are not formalized. No result is assumed as an axiom.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 47 distinct declarations across 48 mapped rows (2 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

# Kernel axiom audit

Lean reported dependencies for 47 distinct declarations in 48 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `WeakLensingIACone.thm1_1_caratheodory` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_1_cone` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_1_finCone_closed` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_1_inner` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_2_invariance` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_3_attained` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_3_borellTIS` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_3_delta_le` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_3_farkas` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_3_sigma` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_1_convex` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_1_slater` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_1_sublevel` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_2_strong` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_2_weak` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_3a` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_3b_kappa` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_3b_walls` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_block_psd_iff` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_min_attained` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_convex` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_lowerWall` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_minors` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_separation` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_slater` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_2_chol` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_3a` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_3b` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_1_congruence` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_1_kernel_psd` | 31, 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2a_coherent` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2a_interior` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2a_nla` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2b_blocks` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2b_kernel` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_3_calibration` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_1_GI_upper` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_1_II_diag` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2_counts` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2a_rank` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_exact` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_generic` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_kernel` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_moments` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_mu_strict` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_rank` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_dual` | 51 | `Classical.choice`, `Quot.sound`, `propext` |

# Kernel axiom audit

Lean reported dependencies for 62 distinct declarations in 62 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `WeakLensingIACone.thm1_1_caratheodory` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_1_cone` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_1_finCone_closed` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_1_inner` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_1_inner_multi` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_2_invariance` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_2_invariance_obs` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_3_attained` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_3_borellTIS` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_3_delta_le` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_3_farkas` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm1_3_sigma` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_1_convex` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_1_slater` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_1_sublevel` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_2_strong` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_2_weak` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_3a` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_3b_kappa` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_3b_walls` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_block_psd_iff` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm2_min_attained` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_convex` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_lowerWall` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_minors` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_separation` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_separation_ggamma` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_1_slater` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_2_chol` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_2_nonattainment` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_2_primal_dual_cert` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_3_cmb_linear` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_3a` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm3_3b` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_1_congruence` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_1_continuous_eq38` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_1_curved_sky_kernels` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_1_kernel_psd` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2a_coherent` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2a_interior` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2a_nla` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2a_tatt_continuum` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2b_blocks` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2b_continuum_kblock` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_2b_kernel` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_3_calibration` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm4_3_gaussian_sdp_calibration` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_1_GI_upper` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_1_II_diag` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2_counts` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2a_generic` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2a_rank` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_exact` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_exact_from_bins` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_generic` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_kernel` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_moments` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_mu_strict` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_2b_rank` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_dual` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_dual_realspace` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeakLensingIACone.thm5_dual_realspace_obstruction` | 64 | `Classical.choice`, `Quot.sound`, `propext` |

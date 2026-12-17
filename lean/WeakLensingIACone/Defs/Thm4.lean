-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Definitions for Theorem 4

* `blockKernel P X` is the `(mR) × (mR)` unequal-time block kernel on a radial grid of `R` points:
  `[𝓜]_{(r,i),(s,j)} = E[X_r,i · conj(X_s,j)]` for complex random vectors `X r : Ω → (Fin m → ℂ)`
  (the Fourier modes `X̂(k, χ_r)` at one wavenumber).
* `nlaBlock P C₁` is the rank-one pure linear-NLA equal-time block
  `P_δδ · [[1, C₁], [C₁, C₁²]]`.
* `pcal t` is the Monte Carlo p-value (3.9) for the vector `t = (Δχ²_obs, Δχ²_MC,1, …, Δχ²_MC,N)`
  (index `0` is the observed value).
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory

/-- The unequal-time block kernel on a radial grid: entry `((r, i), (s, j))` is
`E[X_{r,i} · conj X_{s,j}]`. -/
def blockKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {R m : ℕ}
    (X : Fin R → Ω → Fin m → ℂ) : Matrix (Fin R × Fin m) (Fin R × Fin m) ℂ :=
  Matrix.of fun ri sj => ∫ ω, X ri.1 ω ri.2 * (starRingEnd ℂ) (X sj.1 ω sj.2) ∂P

/-- The pure linear-NLA equal-time block `P_δδ [[1, C₁], [C₁, C₁²]]`. -/
def nlaBlock (Pdd C₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Pdd, C₁ * Pdd; C₁ * Pdd, C₁ ^ 2 * Pdd]

open Classical in
/-- The Monte Carlo p-value (3.9): `(1 + #{m ≥ 1 : t_m ≥ t_0}) / (1 + N)`. -/
def pcal {N : ℕ} (t : Fin (N + 1) → ℝ) : ℝ :=
  (1 + ((Finset.univ.filter fun m : Fin (N + 1) => m ≠ 0 ∧ t 0 ≤ t m).card : ℝ)) / (1 + N)

end WeakLensingIACone

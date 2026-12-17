-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Definitions for Theorem 3: the 3×3 block-PSD profile with a covariance matrix

Observables are indexed by a finite type `ι`; `Sig` is their covariance `Σ`, `y` the data.
The model is a linear map `pred` from the block variables `(M_b, γ_b^B)` to predictions.

* `qform Sig r = rᵀ Σ⁻¹ r`.
* `Feasible3 A M g`: every `M_b ⪰ 0` (3×3), `M_b 0 0 = A`, `g b = γ_b^B ≥ 0`.
* `chi2Prof Sig y pred A` is the profile `inf rᵀ Σ⁻¹ r` over the feasible set with `r = y - pred`
  (the paper's `χ²_{3×3}(A)`, and `χ²_{6×2pt}(A)` for the 6×2pt data; an infimum).
* `subMat Sig S`, `subVec y S` restrict a matrix / vector to a set `S` of observables (marginal
  covariance `Σ_SS` and data block `y_S`); `subPred pred S` restricts the model.
* `FeasibleChol A L g`: Cholesky parameterization with lower-triangular `L_b`, `L_b 0 0 = √A`;
  `chi2Chol` is the corresponding profile.
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Fintype K]

/-- The block variables `(M_b, γ_b^B)`. -/
abbrev Blocks3 (K : Type*) := (K → Matrix (Fin 3) (Fin 3) ℝ) × (K → ℝ)

/-- `rᵀ Σ⁻¹ r`. -/
def qform {κ : Type*} [Fintype κ] [DecidableEq κ] (Sig : Matrix κ κ ℝ) (r : κ → ℝ) : ℝ :=
  r ⬝ᵥ (Sig⁻¹ *ᵥ r)

/-- Feasibility: `M_b ⪰ 0`, `(M_b)_{11} = A`, `γ_b^B ≥ 0`. -/
def Feasible3 (A : ℝ) (M : K → Matrix (Fin 3) (Fin 3) ℝ) (g : K → ℝ) : Prop :=
  ∀ b, (M b).PosSemidef ∧ M b 0 0 = A ∧ 0 ≤ g b

/-- The profile `inf {(y - pred(M, γ^B))ᵀ Σ⁻¹ (y - pred(M, γ^B)) : feasible}`. -/
def chi2Prof (Sig : Matrix ι ι ℝ) (y : ι → ℝ) (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (A : ℝ) : ℝ :=
  sInf {x | ∃ M g, Feasible3 A M g ∧ x = qform Sig (y - pred (M, g))}

/-- The marginal covariance `Σ_SS` on a set `S` of observables. -/
def subMat (Sig : Matrix ι ι ℝ) (S : Finset ι) : Matrix S S ℝ := Sig.submatrix Subtype.val Subtype.val

/-- The data block `y_S`. -/
def subVec (y : ι → ℝ) (S : Finset ι) : S → ℝ := fun i => y i

/-- The model restricted to the observables `S`. -/
def subPred (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (S : Finset ι) : Blocks3 K →ₗ[ℝ] (S → ℝ) :=
  LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ pred

/-- Cholesky feasibility: `L_b` lower triangular with `(L_b)_{11} = √A`, `γ_b^B ≥ 0`. -/
def FeasibleChol (A : ℝ) (L : K → Matrix (Fin 3) (Fin 3) ℝ) (g : K → ℝ) : Prop :=
  ∀ b, (∀ i j : Fin 3, i < j → L b i j = 0) ∧ L b 0 0 = Real.sqrt A ∧ 0 ≤ g b

/-- The Cholesky profile: the infimum over `M_b = L_b L_bᵀ` with Cholesky-feasible `L`. -/
def chi2Chol (Sig : Matrix ι ι ℝ) (y : ι → ℝ) (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (A : ℝ) : ℝ :=
  sInf {x | ∃ L g, FeasibleChol A L g ∧
    x = qform Sig (y - pred (fun b => L b * (L b).transpose, g))}

end WeakLensingIACone

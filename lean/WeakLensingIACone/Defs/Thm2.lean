-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Definitions for Theorem 2: the 2×2 block-PSD profile (3.3) and its dual (3.4)

The data live in a real inner product space `V` (the whitened data space `ℝ^D` of the paper).
For each of finitely many blocks `b : K` the columns `wGI b`, `wII b`, `wIIB b` are the whitened
`GI`, `II` and `II^B` columns; `wGG` is the summed `GG` column and `wobs` the whitened data.

* `block2 A β γ` is the 2×2 matrix `M_b` of (3.3).
* `Feasible2 A β γ g` says every block `M_b = block2 A (β b) (γ b)` is positive semidefinite and
  `g b = γ_b^B ≥ 0`.
* `chi2_2x2` is the profile (3.3), defined as an infimum; `thm2_min_attained` shows that the
  minimum is attained.
* `DualFeasible2` and `dualObj2` are the constraint set and objective of (3.4).
* `chi2_noPSD` is the profile of Theorem 2 Part 3(a): `γ ≡ 0`, `γ^B ≡ 0`, `β` free.
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {K : Type*} [Fintype K]

/-- The 2×2 block `M_b = [[A, β], [β, γ]]` of (3.3). -/
def block2 (A β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![A, β; β, γ]

/-- Feasibility in (3.3): every `M_b ⪰ 0` and every `γ_b^B ≥ 0`. -/
def Feasible2 (A : ℝ) (β γ g : K → ℝ) : Prop :=
  ∀ b, (block2 A (β b) (γ b)).PosSemidef ∧ 0 ≤ g b

/-- The model term `∑_b (β_b w_{GI,b} + γ_b w_{II,b} + γ_b^B w^B_{II,b})` of (3.3). -/
def pred2 (wGI wII wIIB : K → V) (β γ g : K → ℝ) : V :=
  ∑ b, (β b • wGI b + γ b • wII b + g b • wIIB b)

/-- The profile `χ²_{2×2}(A)` of (3.3), as an infimum over the feasible set. -/
def chi2_2x2 (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) : ℝ :=
  sInf {x | ∃ β γ g : K → ℝ, Feasible2 A β γ g ∧
    x = ‖wobs - A • wGG - pred2 wGI wII wIIB β γ g‖ ^ 2}

/-- The constraints of (3.4): `t ≥ 0`, `λᵀw_{II,b} ≤ 0`, `λᵀw^B_{II,b} ≤ 0`,
`(λᵀw_{GI,b})² ≤ 2 t_b (-λᵀw_{II,b})` for every block `b`. -/
def DualFeasible2 (wGI wII wIIB : K → V) (lam : V) (t : K → ℝ) : Prop :=
  ∀ b, 0 ≤ t b ∧ ⟪lam, wII b⟫ ≤ 0 ∧ ⟪lam, wIIB b⟫ ≤ 0 ∧
    ⟪lam, wGI b⟫ ^ 2 ≤ 2 * t b * (-⟪lam, wII b⟫)

/-- The objective of (3.4): `2λᵀ(w_obs - A w_GG) - ‖λ‖² - A ∑_b t_b`. -/
def dualObj2 (wobs wGG : V) (A : ℝ) (lam : V) (t : K → ℝ) : ℝ :=
  2 * ⟪lam, wobs - A • wGG⟫ - ‖lam‖ ^ 2 - A * ∑ b, t b

/-- The set of dual values of (3.4) over all feasible dual pairs. -/
def dualValues2 (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) : Set ℝ :=
  {x | ∃ (lam : V) (t : K → ℝ), DualFeasible2 wGI wII wIIB lam t ∧ x = dualObj2 wobs wGG A lam t}

/-- The profile of Theorem 2 Part 3(a) with the PSD constraint dropped: `γ ≡ 0`, `γ^B ≡ 0`,
`β` free. -/
def chi2_noPSD (wobs wGG : V) (wGI : K → V) (A : ℝ) : ℝ :=
  sInf {x | ∃ β : K → ℝ, x = ‖wobs - A • wGG - ∑ b, β b • wGI b‖ ^ 2}

end WeakLensingIACone

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm2Walls
public import Mathlib.Analysis.Convex.Function
import WeakLensingIACone.Proofs.Thm2Attain
import WeakLensingIACone.Proofs.Thm2Projection
import WeakLensingIACone.Proofs.Thm2Dual
import WeakLensingIACone.Proofs.Thm2Geometry
import WeakLensingIACone.Proofs.Thm2Walls

/-! Proofs of the block profile, both attainment results and the loss walls. -/

public section
noncomputable section
namespace WeakLensingIACone
section Thm2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {K : Type*} [Fintype K]

/-- For `A > 0` the 2×2 block `M_b` is positive semidefinite exactly when `β_b² ≤ A γ_b`
(the quadratic Cauchy–Schwarz constraint `γ_b ≥ β_b²/A`). -/
theorem thm2_block_psd_iff_proved (A β γ : ℝ) (hA : 0 < A) :
    (block2 A β γ).PosSemidef ↔ β ^ 2 ≤ A * γ := by
  exact Two.psd_iff hA

/-- Theorem 2 Part 1: `A ↦ χ²_{2×2}(A)` is convex on `(0, ∞)`. -/
theorem thm2_1_convex_proved [CompleteSpace V] (wobs wGG : V) (wGI wII wIIB : K → V) :
    ConvexOn ℝ (Set.Ioi 0) (chi2_2x2 wobs wGG wGI wII wIIB) := by
  exact (Two.profile_convex wGI wII wIIB wobs wGG).congr
    (fun _ h => (Two.chi_eq wGI wII wIIB wobs wGG h).symm)

omit [Fintype K] in
/-- Theorem 2 Part 1: strict Slater feasibility. -/
theorem thm2_1_slater_proved (A : ℝ) (hA : 0 < A) :
    ∃ β γ g : K → ℝ, ∀ b, (block2 A (β b) (γ b)).PosDef ∧ 0 < g b := by
  exact ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => ⟨Two.diag_strict hA, one_pos⟩⟩

/-- Theorem 2 Part 1: every sublevel set `{A > 0 : χ²_{2×2}(A) ≤ c}` is an interval. -/
theorem thm2_1_sublevel_proved [CompleteSpace V] (wobs wGG : V) (wGI wII wIIB : K → V) (c : ℝ) :
    (Set.Ioi (0 : ℝ) ∩ {A | chi2_2x2 wobs wGG wGI wII wIIB A ≤ c}).OrdConnected := by
  exact ((thm2_1_convex_proved wobs wGG wGI wII wIIB).convex_le c).ordConnected

/-- The minimum in (3.3) is attained. -/
theorem thm2_min_attained_proved (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) :
    ∃ β γ g : K → ℝ, Feasible2 A β γ g ∧
      chi2_2x2 wobs wGG wGI wII wIIB A = ‖wobs - A • wGG - pred2 wGI wII wIIB β γ g‖ ^ 2 := by
  obtain ⟨_, ⟨β, γ, g, h, rfl⟩, hmin⟩ := Two.attained wGI wII wIIB hA wobs wGG
  exact ⟨β, γ, g, (Two.feasible_iff hA β γ g).mpr h,
    (Two.chi_eq wGI wII wIIB wobs wGG hA).trans hmin.symm⟩

/-- Theorem 2 Part 2: every feasible dual pair gives a lower bound (affine in `A`). -/
theorem thm2_2_weak_proved (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) (lam : V)
    (t : K → ℝ) (h : DualFeasible2 wGI wII wIIB lam t) :
    dualObj2 wobs wGG A lam t ≤ chi2_2x2 wobs wGG wGI wII wIIB A := by
  rw [Two.chi_eq wGI wII wIIB wobs wGG hA]
  exact Two.weak_bound (cost := fun u : K → ℝ => A * ∑ b, u b)
    (Two.fit_nonempty wGI wII wIIB A) (wobs - A • wGG) lam t (Two.fit_upper wGI wII wIIB hA lam t h)

/-- Theorem 2 Part 2, display (3.4): strong duality with zero gap; the dual maximum is attained. -/
theorem thm2_2_strong_proved [CompleteSpace V] (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) :
    IsGreatest (dualValues2 wobs wGG wGI wII wIIB A) (chi2_2x2 wobs wGG wGI wII wIIB A) := by
  rw [Two.chi_eq wGI wII wIIB wobs wGG hA]
  exact Two.exact_dual wGI wII wIIB wobs wGG hA

/-- Theorem 2 Part 3(a): with the PSD constraint dropped, noiseless pure-shear data
`w_obs = A₀ w_GG` are fitted exactly at every `A > 0` when `w_GG ∈ range(W_GI)`. -/
theorem thm2_3a_proved (wGG : V) (wGI : K → V) (hGG : wGG ∈ Submodule.span ℝ (Set.range wGI))
    (A0 A : ℝ) (_hA0 : 0 < A0) (_hA : 0 < A) :
    chi2_noPSD (A0 • wGG) wGG wGI A = 0 := by
  exact Two.no_psd hGG A A0

/-- Theorem 2 Part 3(b): under `(H_pt)` there is `κ₁ > 0` with
`‖P_⊥(W_II γ + W^B_II γ^B)‖ ≥ κ₁ (‖γ_{I_E}‖₁ + ‖γ^B_{I_B}‖₁)` for all `γ, γ^B ≥ 0`. -/
theorem thm2_3b_kappa_proved (wGI wII wIIB : K → V) (P : V → V) (hP : IsPerpProj wGI P)
    (hH : Hpt wGI wII wIIB P) :
    ∃ κ1 : ℝ, 0 < κ1 ∧ ∀ γ g : K → ℝ, (∀ b, 0 ≤ γ b) → (∀ b, 0 ≤ g b) →
      κ1 * (∑ b ∈ activeE P wII, γ b + ∑ b ∈ activeB P wIIB, g b) ≤
        ‖P (∑ b, γ b • wII b + ∑ b, g b • wIIB b)‖ := by
  exact Two.coercive hP hH

/-- Theorem 2 Part 3(b), display (3.5): under `(H_pt)` and worst-case tangent degeneracy
`w_GG = -W_GI η` with `W_GI η ≠ 0` (equivalently `η_⊥ ≠ 0`), the local quartic wall holds for
every `c₀ > 0` (with `A = A₀ + δA` the evaluated amplitude) and the global quadratic wall holds
for `A ≥ 2A₀`. -/
theorem thm2_3b_walls_proved (wGG : V) (wGI wII wIIB : K → V) (P : V → V) (hP : IsPerpProj wGI P)
    (hH : Hpt wGI wII wIIB P) (A0 : ℝ) (hA0 : 0 < A0) (η : K → ℝ)
    (hη : wGG = -∑ b, η b • wGI b) (hGG : wGG ≠ 0) :
    (∀ c0 : ℝ, 0 < c0 → ∃ cCS : ℝ, 0 < cCS ∧ ∀ A : ℝ, 0 < A → |A - A0| ≤ c0 * A →
      cCS * (A - A0) ^ 4 / A ^ 2 ≤ chi2_2x2 (A0 • wGG) wGG wGI wII wIIB A) ∧
    (∃ cinf : ℝ, 0 < cinf ∧ ∀ A : ℝ, 2 * A0 ≤ A →
      cinf * A ^ 2 ≤ chi2_2x2 (A0 • wGG) wGG wGI wII wIIB A) := by
  have hw := Two.wall hP hH hGG η hη A0
  exact ⟨hw, Two.quadratic _ hA0 hw⟩

end Thm2

end WeakLensingIACone

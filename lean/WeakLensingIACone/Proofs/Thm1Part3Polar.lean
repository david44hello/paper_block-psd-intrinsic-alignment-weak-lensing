-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm1Part3Moreau
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Polar projections and the stochastic domination used in the null bound. -/

public section
namespace WeakLensingIACone.One
open Real InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Type*} {w : K → E}

private theorem polar_convex (w : K → E) : Convex ℝ (polar w) := by
  intro u hu v hv a b ha hb _ i
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu i))
    (mul_nonpos_of_nonneg_of_nonpos hb (hv i))

/-- A metric projection onto the polar exists, so the choice of projector
in the concentration statement can always be made. -/
theorem polar_projector_exists [CompleteSpace E] (w : K → E) :
    ∃ P : E → E, ∀ z, IsProjOnto (polar w) z (P z) := by
  classical
  have hclosed : IsClosed (polar w) := by
    unfold polar
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le
      (continuous_id.inner (continuous_const (y := w i))) continuous_const)
  have hne : (polar w).Nonempty := ⟨0, fun i => by simp⟩
  choose P hp hm using exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete
    (polar_convex w)
  refine ⟨P, fun z => ⟨hp z, ?_⟩⟩
  intro y hy
  rw [hm]
  exact ciInf_le (f := fun p : polar w => ‖z - (p : E)‖)
    ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ ⟨y, hy⟩

private theorem polar_normal {z p : E} (hp : IsProjOnto (polar w) z p) :
    ⟪z-p, p⟫ = 0 ∧ ∀ u ∈ polar w, ⟪z-p, u⟫ ≤ 0 := by
  refine cone_normal (polar_convex w) (fun i => by simp) ?_ hp
  intro u hu v hv i
  rw [inner_add_left]
  exact add_nonpos (hu i) (hv i)

theorem contraction {z p : E} (hp : IsProjOnto (polar w) z p) : ‖p‖ ≤ ‖z‖ := by
  have ho := (polar_normal hp).1
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at ho
  have hr := sq_nonneg ‖z-p‖
  rw [norm_sub_sq_real] at hr
  exact (sq_le_sq₀ (norm_nonneg p) (norm_nonneg z)).mp (by linarith)

theorem lip_norm {P : E → E} (hp : ∀ z, IsProjOnto (polar w) z (P z)) :
    LipschitzWith 1 (fun z => ‖P z‖) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have hx := normal (polar_convex w) (hp x) (P y) (hp y).1
  have hy := normal (polar_convex w) (hp y) (P x) (hp x).1
  rw [← neg_sub (P x) (P y), inner_neg_right, inner_sub_left] at hx
  rw [inner_sub_left] at hy
  have hm : ‖P x - P y‖^2 ≤ ⟪x-y, P x-P y⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left]
    linarith
  by_cases h : P x - P y = 0
  · rw [h, norm_zero]
    exact norm_nonneg _
  rw [sq] at hm
  exact le_of_mul_le_mul_right (hm.trans (real_inner_le_norm _ _)) (norm_pos_iff.mpr h)

theorem shift_le [Fintype K] {z p : E} (hp : IsProjOnto (polar w) z p)
    {a : K → ℝ} (ha : ∀ b, 0 ≤ a b) :
    Zfarkas w (coneComb w a + z) ≤ ‖p‖ := by
  obtain ⟨u, hu, hn, he⟩ := (polar_ball w (coneComb w a + z)).1
  have hz := (polar_normal hp).2 u hu
  rw [real_inner_comm, inner_sub_right] at hz
  have he' := polar_value hu (show coneComb w a ∈ finCone w from ⟨a, ha, rfl⟩)
  have hup := (real_inner_le_norm u p).trans (mul_le_of_le_one_left (norm_nonneg p) hn)
  rw [he, inner_add_right]
  linarith only [hz, he', hup]

end WeakLensingIACone.One

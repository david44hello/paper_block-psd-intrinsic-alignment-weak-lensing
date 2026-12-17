-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm3ProfileConvex
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Marginal lower bounds by completing the square in precision coordinates. -/

public section
open Matrix Finset
namespace WeakLensingIACone
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Fintype K]
variable {Sig : Matrix ι ι ℝ}

namespace Profile

theorem solve (h : Sig.PosDef) (x : ι → ℝ) : Sig *ᵥ (Sig⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.isUnit), one_mulVec]

theorem lower_linear (h : Sig.PosDef) (r z : ι → ℝ) :
    2 * (r ⬝ᵥ z) - z ⬝ᵥ (Sig *ᵥ z) ≤ qform Sig r := by
  let u := Sig⁻¹ *ᵥ r
  have hu : Sig *ᵥ u = r := solve h r
  have hs : u ⬝ᵥ (Sig *ᵥ z) = r ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.isHermitian.isSymm.eq, hu]
  have hn : 0 ≤ (u-z) ⬝ᵥ (Sig *ᵥ (u-z)) := by
    simpa using h.posSemidef.dotProduct_mulVec_nonneg (u-z)
  rw [mulVec_sub, hu, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs,
    dotProduct_comm u r, dotProduct_comm z r] at hn
  change _ ≤ r ⬝ᵥ u
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem restrict_pos (h : Sig.PosDef) (S : Finset ι) : (subMat Sig S).PosDef :=
  h.submatrix Subtype.val_injective

private theorem extend_dot (S : Finset ι) (z : S → ℝ) (r : ι → ℝ) :
    r ⬝ᵥ (∑ i : S, Pi.single i.val (z i)) = subVec r S ⬝ᵥ z := by
  rw [dotProduct_sum]
  exact sum_congr rfl (fun i _ => dotProduct_single _ _ _)

theorem marginal (h : Sig.PosDef) (r : ι → ℝ) (S : Finset ι) :
    qform (subMat Sig S) (subVec r S) ≤ qform Sig r := by
  let z := (subMat Sig S)⁻¹ *ᵥ subVec r S
  let v : ι → ℝ := ∑ i : S, Pi.single i.val (z i)
  have he : subVec (Sig *ᵥ v) S = subVec r S := by
    calc
      _ = (subMat Sig S) *ᵥ z := by
        funext i
        exact extend_dot S z (Sig i.val)
      _ = _ := solve (restrict_pos h S) _
  have eq (x : ι → ℝ) : x ⬝ᵥ v = subVec x S ⬝ᵥ z := extend_dot S z x
  have hl := lower_linear h r v
  rw [dotProduct_comm v (Sig *ᵥ v), eq, eq, he] at hl
  change subVec r S ⬝ᵥ z ≤ _
  linarith

theorem loss_sub (h : Sig.PosDef) (x z : ι → ℝ) :
    qform Sig (x - z) ≤ 2 * qform Sig x + 2 * qform Sig z := by
  have hn := nonneg h (x+z)
  simp only [qform, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub] at hn ⊢
  linarith only [hn]

theorem loss_shift (h : Sig.PosDef) (x z : ι → ℝ) :
    qform Sig x - 2 * (z ⬝ᵥ (Sig⁻¹ *ᵥ x)) ≤ qform Sig (x-z) := by
  have hh := lower_linear h (x-z) (Sig⁻¹ *ᵥ x)
  rw [solve h, sub_dotProduct, dotProduct_comm _ x] at hh
  unfold qform at hh ⊢
  linarith only [hh]

theorem cross_minor {M : Matrix (Fin 3) (Fin 3) ℝ} (h : M.PosSemidef)
    {A : ℝ} (hA : 0 < A) (he : M 0 0 = A) : M 0 2 ^ 2 ≤ A * M 2 2 := by
  have ht := h.dotProduct_mulVec_nonneg ![-M 0 2, 0, A]
  have hs : M 2 0 = M 0 2 := h.isHermitian.isSymm.apply 0 2
  simp [dotProduct, mulVec, Fin.sum_univ_succ, he, hs] at ht
  apply le_of_mul_le_mul_left _ hA
  linarith only [ht]

end Profile
end WeakLensingIACone

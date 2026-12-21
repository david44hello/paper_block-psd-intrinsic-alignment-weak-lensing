-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Convex.PathConnected

/-! Projection onto the closure suffices to construct the maximizing dual point.
No claim of closedness of the linear image is needed for the value identity. -/

public section
open Real InnerProductSpace
namespace WeakLensingIACone.Two

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {T : Type*} {K : Set V} {D : V → T → Prop} {cost : T → ℝ}

theorem weak_bound (hne : K.Nonempty) (w u : V) (t : T)
    (h : ∀ y ∈ K, 2 * ⟪u, y⟫_ℝ ≤ cost t) :
    2 * ⟪u, w⟫_ℝ - ‖u‖^2 - cost t ≤ sInf ((fun y => ‖w-y‖^2) '' K) := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hs := sq_nonneg ‖u - (w-y)‖
  rw [norm_sub_sq_real, inner_sub_right] at hs
  linarith only [hs, h y hy]

theorem projection_duality [CompleteSpace V] (hne : K.Nonempty) (hc : Convex ℝ K) (w : V)
    (bound : ∀ u t, D u t → ∀ y ∈ K, 2 * ⟪u, y⟫_ℝ ≤ cost t)
    (support : ∀ u : V, ∀ C : ℝ, (∀ y ∈ K, 2 * ⟪u, y⟫_ℝ ≤ C) →
       ∃ t, D u t ∧ ∃ y ∈ K, 2 * ⟪u, y⟫_ℝ = cost t) :
    IsGreatest {q | ∃ u t, D u t ∧ q = 2 * ⟪u, w⟫_ℝ - ‖u‖^2 - cost t}
      (sInf ((fun y => ‖w-y‖^2) '' K)) := by
  have hw : ∀ u t, D u t →
      2 * ⟪u, w⟫_ℝ - ‖u‖^2 - cost t ≤ sInf ((fun y => ‖w-y‖^2) '' K) :=
    fun u t ht => weak_bound hne w u t (bound u t ht)
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne.closure
      isClosed_closure.isComplete hc.closure w
    have hp' := (norm_eq_iInf_iff_real_inner_le_zero hc.closure hp).mp hmin
    have supp : ∀ y ∈ K, 2 * ⟪w-p, y⟫_ℝ ≤ 2 * ⟪w-p, p⟫_ℝ := by
      intro y hy
      have hi := hp' y (subset_closure hy)
      rw [inner_sub_right] at hi
      linarith
    obtain ⟨t, ht, y, hy, hty⟩ := support _ _ supp
    refine ⟨w-p, t, ht, le_antisymm ?_ (hw _ _ ht)⟩
    have hlow : ∀ z ∈ K, sInf ((fun y => ‖w-y‖^2) '' K) ≤ ‖w-z‖^2 :=
      fun z hz => csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg _⟩
        ⟨z, hz, rfl⟩
    have hpc : sInf ((fun y => ‖w-y‖^2) '' K) ≤ ‖w-p‖^2 :=
      closure_minimal (t := {z | sInf ((fun y => ‖w-y‖^2) '' K) ≤ ‖w-z‖^2})
        (fun z hz => hlow z hz)
        (isClosed_le continuous_const ((continuous_const.sub continuous_id).norm.pow 2)) hp
    have hii := real_inner_self_eq_norm_sq (w-p)
    rw [inner_sub_right] at hii
    linarith only [hii, hpc, hty, supp y hy]
  · rintro _ ⟨u, t, ht, rfl⟩
    exact hw u t ht

end WeakLensingIACone.Two

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm2Basic
import WeakLensingIACone.Proofs.Thm2Block
import WeakLensingIACone.Proofs.Thm2Projection
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The profile of a finite family of blocks is the upper envelope
of an amplitude-independent family of affine functions. -/

public section
open Real InnerProductSpace
namespace WeakLensingIACone.Two

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι] (G E B : ι → V)

theorem fit_nonempty (A : ℝ) : (fit G E B A).Nonempty :=
  ⟨_, fun _ => 0, fun _ => 0, fun _ => 0, by simp, rfl⟩

theorem fit_convex {A : ℝ} (hA : 0 < A) : Convex ℝ (fit G E B A) := by
  rintro _ ⟨x, y, z, h, rfl⟩ _ ⟨x', y', z', h', rfl⟩ a b ha hb hab
  refine ⟨fun i => a*x i+b*x' i, fun i => a*y i+b*y' i, fun i => a*z i+b*z' i, ?_, ?_⟩
  · intro i
    have hm := mix_feasible hA hA (h i).1 (h' i).1 ha hb
    rw [← add_mul, hab, one_mul] at hm
    exact ⟨hm, add_nonneg (mul_nonneg ha (h i).2) (mul_nonneg hb (h' i).2)⟩
  · unfold pred2
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    module

private theorem one_block {A : ℝ} (i : ι) (x y z : ℝ)
    (h : x^2 ≤ A*y) (hz : 0 ≤ z) :
    x • G i + y • E i + z • B i ∈ fit G E B A := by
  classical
  refine ⟨fun j => if j = i then x else 0, fun j => if j = i then y else 0,
    fun j => if j = i then z else 0, ?_, ?_⟩
  · intro j
    by_cases hj : j = i <;> simp [hj, h, hz]
  · unfold pred2
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

private theorem signal_pairing (u : V) (x y z : ι → ℝ) :
    2 * ⟪u, pred2 G E B x y z⟫_ℝ =
      ∑ i, 2 * (x i * ⟪u, G i⟫_ℝ + y i * ⟪u, E i⟫_ℝ + z i * ⟪u, B i⟫_ℝ) := by
  simp only [pred2, inner_sum, inner_add_right, real_inner_smul_right, Finset.mul_sum]

theorem fit_upper {A : ℝ} (hA : 0 < A) (u : V) (t : ι → ℝ) (ht : DualFeasible2 G E B u t) :
    ∀ v ∈ fit G E B A, 2 * ⟪u, v⟫_ℝ ≤ A * ∑ i, t i := by
  rintro _ ⟨x, y, z, h, rfl⟩
  rw [signal_pairing, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨htn, he, hd, hg⟩ := ht i
  exact support_upper hA (h i).1 (h i).2 he hd htn hg

theorem fit_support {A : ℝ} (hA : 0 < A) (u : V) (C : ℝ)
    (hb : ∀ v ∈ fit G E B A, 2 * ⟪u, v⟫_ℝ ≤ C) :
    ∃ t, DualFeasible2 G E B u t ∧ ∃ v ∈ fit G E B A, 2 * ⟪u, v⟫_ℝ = A * ∑ i, t i := by
  have signs (i : ι) : ⟪u, E i⟫_ℝ ≤ 0 ∧ ⟪u, B i⟫_ℝ ≤ 0 ∧
      (⟪u, E i⟫_ℝ = 0 → ⟪u, G i⟫_ℝ = 0) := by
    apply support_signs (C := C) hA
    intro x y z h hz
    simpa only [inner_add_right, real_inner_smul_right] using
      hb _ (one_block G E B i x y z h hz)
  choose t x y z ht using fun i => support_attained (d := ⟪u, B i⟫_ℝ) hA
    (signs i).1 (signs i).2.2
  refine ⟨t, fun i => ⟨(ht i).1, (signs i).1, (signs i).2.1, (ht i).2.1⟩,
    pred2 G E B x y z, ⟨x, y, z, fun i => ⟨(ht i).2.2.1, (ht i).2.2.2.1⟩, rfl⟩, ?_⟩
  rw [signal_pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (ht i).2.2.2.2)

variable [CompleteSpace V] (w g : V)

/-- The maximizing pair exists even for degenerate columns and zero residual. -/
theorem exact_dual {A : ℝ} (hA : 0 < A) :
    IsGreatest {q | ∃ u t, DualFeasible2 G E B u t ∧ q = dualObj2 w g A u t}
      (profile G E B w g A) :=
  projection_duality (cost := fun t : ι → ℝ => A * ∑ i, t i) (fit_nonempty G E B A)
    (fit_convex G E B hA) (w - A • g) (fit_upper G E B hA) (fit_support G E B hA)

theorem profile_convex : ConvexOn ℝ (Set.Ioi 0) (profile G E B w g) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro A hA F hF a b ha hb hab
  have hpos : 0 < a • A + b • F := convex_Ioi (𝕜 := ℝ) (0 : ℝ) hA hF ha hb hab
  obtain ⟨u, t, ht, hmax⟩ := (exact_dual G E B w g hpos).1
  have h1 := (exact_dual G E B w g hA).2
    (show dualObj2 w g A u t ∈ _ from ⟨u, t, ht, rfl⟩)
  have h2 := (exact_dual G E B w g hF).2
    (show dualObj2 w g F u t ∈ _ from ⟨u, t, ht, rfl⟩)
  rw [hmax]
  simp only [smul_eq_mul]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
    (mul_le_mul_of_nonneg_left h2 hb))
  simp only [dualObj2, inner_sub_right, real_inner_smul_right]
  linear_combination (‖u‖^2 - 2 * ⟪u, w⟫_ℝ) * hab

theorem profile_intervals (c : ℝ) :
    Set.OrdConnected {A | A ∈ Set.Ioi (0 : ℝ) ∧ profile G E B w g A ≤ c} ∧
    IsPreconnected {A | A ∈ Set.Ioi (0 : ℝ) ∧ profile G E B w g A ≤ c} :=
  let hc := (profile_convex G E B w g).convex_le c
  ⟨hc.ordConnected, hc.isPreconnected⟩

end WeakLensingIACone.Two

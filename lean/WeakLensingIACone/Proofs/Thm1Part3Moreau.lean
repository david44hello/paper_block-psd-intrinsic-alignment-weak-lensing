-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm1Part3Finite
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Nearest points of the finite cone, the polar ball and the zero residual. -/

public section
open Real InnerProductSpace Finset
open scoped RealInnerProductSpace
namespace WeakLensingIACone.One
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Type*} [Fintype K] {w : K → E}

theorem normal {S : Set E} (hc : Convex ℝ S) {v p : E}
    (hp : IsProjOnto S v p) : ∀ y ∈ S, ⟪v-p, y-p⟫ ≤ 0 := by
  have : Nonempty S := ⟨⟨p, hp.1⟩⟩
  apply (norm_eq_iInf_iff_real_inner_le_zero hc hp.1).mp
  exact le_antisymm (le_ciInf fun y => hp.2 _ y.2)
    (ciInf_le (f := fun y : S => ‖v - (y : E)‖)
      ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨p, hp.1⟩ : S))

/-- The nearest-point residual is orthogonal to the fitted point and is
nonpositive against every vector in the cone. -/
theorem cone_normal {S : Set E} (hc : Convex ℝ S) (hz : (0 : E) ∈ S)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) {v p : E} (hp : IsProjOnto S v p) :
    ⟪v-p, p⟫ = 0 ∧ ∀ y ∈ S, ⟪v-p, y⟫ ≤ 0 := by
  have hn := normal hc hp
  have hu (y : E) (hy : y ∈ S) : ⟪v-p, y⟫ ≤ 0 := by
    simpa only [add_sub_cancel_right] using hn (y+p) (ha y hy p hp.1)
  refine ⟨le_antisymm (hu p hp.1) ?_, hu⟩
  simpa using hn 0 hz

theorem cone_convex (w : K → E) : Convex ℝ (finCone w) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht _
  refine ⟨fun i => s * a i + t * b i,
    fun i => add_nonneg (mul_nonneg hs (ha i)) (mul_nonneg ht (hb i)), ?_⟩
  simp only [coneComb, smul_sum, smul_smul, add_smul, sum_add_distrib]

theorem polar_value {u p : E} (hu : u ∈ polar w) (hp : p ∈ finCone w) : ⟪u, p⟫ ≤ 0 := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [coneComb, inner_sum]
  apply sum_nonpos
  intro i _
  rw [real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (hx i) (hu i)

theorem nearest_properties {v p : E} (hp : IsProjOnto (finCone w) v p) :
    ⟪v-p, p⟫ = 0 ∧ v-p ∈ polar w := by
  classical
  have hz : (0 : E) ∈ finCone w := ⟨fun _ => 0, by simp, by simp [coneComb]⟩
  have hadd : ∀ x ∈ finCone w, ∀ y ∈ finCone w, x + y ∈ finCone w := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨fun i => a i + b i, fun i => add_nonneg (ha i) (hb i),
      by simp only [coneComb, add_smul, sum_add_distrib]⟩
  obtain ⟨ho, hneg⟩ := cone_normal (cone_convex w) hz hadd hp
  refine ⟨ho, fun i => hneg (w i) ?_⟩
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
  · intro j
    by_cases h : i = j <;> simp [h]
  · rw [coneComb, sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

theorem nearest_value {v p : E} (hp : IsProjOnto (finCone w) v p) :
    ‖v-p‖ = Zfarkas w v := by
  obtain ⟨⟨a, ha, he⟩, hmin⟩ := hp
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨a, ha, by rw [he]⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact hmin _ ⟨b, hb, rfl⟩

theorem value_nearest {v p : E} (hp : p ∈ finCone w) (he : ‖v-p‖ = Zfarkas w v) :
    IsProjOnto (finCone w) v p := by
  refine ⟨hp, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  rw [he]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨b, hb, rfl⟩

theorem witness {v p : E} (hp : IsProjOnto (finCone w) v p) :
    ‖v-p‖⁻¹ • (v-p) ∈ polar w ∧ ‖‖v-p‖⁻¹ • (v-p)‖ ≤ 1 ∧
    ⟪‖v-p‖⁻¹ • (v-p), v⟫ = Zfarkas w v := by
  obtain ⟨ho, hr⟩ := nearest_properties hp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hr i)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases h : ‖v-p‖ = 0
    · simp [h]
    · exact (inv_mul_cancel₀ h).le
  · have hh := real_inner_self_eq_norm_sq (v-p)
    rw [inner_sub_right, ho, sub_zero] at hh
    rw [real_inner_smul_left, hh, ← nearest_value hp, sq]
    by_cases h : ‖v-p‖ = 0
    · simp [h]
    · rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]

theorem polar_ball (w : K → E) (v : E) :
    IsGreatest {s | ∃ u ∈ polar w, ‖u‖ ≤ 1 ∧ s = ⟪u, v⟫} (Zfarkas w v) := by
  obtain ⟨p, hp⟩ := finite_cone_nearest w v
  obtain ⟨hu, hn, he⟩ := witness hp
  refine ⟨⟨_, hu, hn, he.symm⟩, ?_⟩
  rintro _ ⟨u, hup, hun, rfl⟩
  have hl := (real_inner_le_norm u (v-p)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hun)
  rw [inner_sub_right, nearest_value hp] at hl
  linarith only [hl, polar_value hup hp.1]

end WeakLensingIACone.One

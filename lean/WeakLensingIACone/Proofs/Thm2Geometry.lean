-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm2Walls
import WeakLensingIACone.Proofs.Thm2Walls
import WeakLensingIACone.Proofs.Thm2Cone
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Relate the geometric projection in the hypotheses to the orthogonal
projection, then apply coercivity and the amplitude estimates. -/

public section
open Finset
open scoped InnerProductSpace
namespace WeakLensingIACone.Two
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι] {G E B : ι → V}

private theorem projection_linear {P : V → V} (h : IsPerpProj G P) :
    ∃ Q : V →L[ℝ] V, P = ⇑Q ∧ (∀ v, ‖Q v‖ ≤ ‖v‖) ∧ ∀ i, Q (G i) = 0 := by
  let L := Submodule.span ℝ (Set.range G)
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range G)
  refine ⟨Lᗮ.starProjection, ?_, Lᗮ.norm_starProjection_apply_le, ?_⟩
  · funext v
    exact (Submodule.eq_starProjection_of_mem_orthogonal (h v).1
      (L.le_orthogonal_orthogonal (h v).2)).symm
  · intro i
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact L.le_orthogonal_orthogonal (Submodule.subset_span ⟨i, rfl⟩)

private theorem projected_mem {P : V →L[ℝ] V} (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∑ i, x i • P (E i)) + (∑ i, y i • P (B i)) ∈ projCone P E B := by
  refine ⟨x, y, hx, hy, ?_⟩
  simp only [map_add, map_sum, map_smul]
  congr 1
  · refine (sum_subset (subset_univ _) ?_).symm
    intro i _ hi
    have hz : P (E i) = 0 := by simpa [activeE] using hi
    rw [hz, smul_zero]
  · refine (sum_subset (subset_univ _) ?_).symm
    intro i _ hi
    have hz : P (B i) = 0 := by simpa [activeB] using hi
    rw [hz, smul_zero]

private theorem projected_lower {P : V →L[ℝ] V} (h : Hpt G E B P) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x y : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      κ * ((∑ i ∈ activeE P E, x i) + ∑ i ∈ activeB P B, y i) ≤
        ‖(∑ i, x i • P (E i)) + ∑ i, y i • P (B i)‖ := by
  apply paired_lower (fun i => P (E i)) (fun i => P (B i)) _ _
    (by simp [activeE]) (by simp [activeB])
  intro x y a b hx hy ha hb hz
  apply h.2.2 _ (projected_mem x y hx hy)
  rw [neg_eq_of_add_eq_zero_right hz]
  exact projected_mem a b ha hb

theorem coercive {P : V → V} (hp : IsPerpProj G P) (h : Hpt G E B P) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x y : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      κ * ((∑ i ∈ activeE P E, x i) + ∑ i ∈ activeB P B, y i) ≤
        ‖P ((∑ i, x i • E i) + ∑ i, y i • B i)‖ := by
  obtain ⟨Q, rfl, _, _⟩ := projection_linear hp
  simpa only [map_add, map_sum, map_smul] using projected_lower (P := Q) h

theorem wall {P : V → V} (hp : IsPerpProj G P) (h : Hpt G E B P)
    {g : V} (hne : g ≠ 0) (η : ι → ℝ) (hη : g = -(∑ i, η i • G i)) (A0 : ℝ) :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → |A-A0| ≤ c*A →
      C*(A-A0)^4/A^2 ≤ chi2_2x2 (A0 • g) g G E B A := by
  obtain ⟨Q, rfl, hQ, hG⟩ := projection_linear hp
  obtain ⟨κ, hk, hl⟩ := projected_lower (P := Q) h
  have offG : ∀ i, i ∉ activeE Q E → G i = 0 :=
    fun i hi => Classical.byContradiction fun hn => hi (h.1 i (.inl hn))
  have offE : ∀ i, i ∉ activeE Q E → E i = 0 :=
    fun i hi => Classical.byContradiction fun hn => hi (h.1 i (.inr hn))
  have offB : ∀ i, i ∉ activeB Q B → B i = 0 :=
    fun i hi => Classical.byContradiction fun hn => hi (h.2.1 i hn)
  have hg : Q g = 0 := by simp [hη, map_sum, hG]
  intro c hc
  obtain ⟨C, hC, hb⟩ := quartic G E B _ _ offG offE offB Q hQ hG hk hl g hne hg A0 c hc
  refine ⟨C, hC, ?_⟩
  intro A hA hδ
  rw [chi_eq G E B _ _ hA]
  exact hb A hA hδ

end WeakLensingIACone.Two

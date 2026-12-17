-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm2Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import WeakLensingIACone.Proofs.Thm2Cone
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Lineality of the attainable predictions for fixed positive amplitude.
First remove the directions of exact translation invariance. This argument
uses the one-cross-coefficient structure of each two-dimensional block. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace WeakLensingIACone.Two
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι] (G E B : ι → V) {A : ℝ}

private def lines (K : Set V) : Submodule ℝ V where
  carrier := {v | ∀ r : ℝ, ∀ w ∈ K, w + r • v ∈ K}
  zero_mem' := by intro r w hw; simpa using hw
  add_mem' := by
    intro u v hu hv r w hw
    rw [smul_add, ← add_assoc]
    exact hv r _ (hu r _ hw)
  smul_mem' := by
    intro c v hv r w hw
    rw [smul_smul]
    exact hv _ _ hw

public theorem zero_fit (A : ℝ) : (0 : V) ∈ fit G E B A :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simp, by simp [pred2]⟩

private theorem finite_lines (A : ℝ) : FiniteDimensional ℝ (lines (fit G E B A)) := by
  let U := Set.range G ∪ Set.range E ∪ Set.range B
  let L := Submodule.span ℝ U
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite _
    (((Set.finite_range G).union (Set.finite_range E)).union (Set.finite_range B))
  apply Submodule.finiteDimensional_of_le (S₂ := L)
  intro v hv
  have h : v ∈ fit G E B A := by simpa using hv 1 0 (zero_fit G E B A)
  obtain ⟨x, y, z, _, rfl⟩ := h
  refine L.sum_mem ?_
  intro i _
  exact L.add_mem (L.add_mem (L.smul_mem _ (Submodule.subset_span
    (show G i ∈ U from .inl (.inl ⟨i, rfl⟩))))
    (L.smul_mem _ (Submodule.subset_span (show E i ∈ U from .inl (.inr ⟨i, rfl⟩)))))
    (L.smul_mem _ (Submodule.subset_span (show B i ∈ U from .inr ⟨i, rfl⟩)))

/-- Nonnegative auto contributions are recession directions of the fit set. -/
private theorem slide (hA : 0 < A) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (t : ℝ) (ht : 0 ≤ t) :
    ∀ w ∈ fit G E B A, w + t • ((∑ i, a i • E i) + ∑ i, b i • B i) ∈ fit G E B A := by
  rintro _ ⟨x, y, z, h, rfl⟩
  refine ⟨x, fun i => y i + t*a i, fun i => z i + t*b i, fun i => ⟨?_,
    add_nonneg (h i).2 (mul_nonneg ht (hb i))⟩, ?_⟩
  · exact (h i).1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg ht (ha i))) hA.le)
  · simp only [pred2, smul_add, smul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by module)

/-- If the auto column is freely adjustable then its paired cross column
is also freely adjustable. Change a single cross coordinate, raise its
auto value to the required square, and undo the auto shift. -/
private theorem cross_line (hA : 0 < A) (i : ι) (hi : E i ∈ lines (fit G E B A)) :
    G i ∈ lines (fit G E B A) := by
  classical
  rintro t _ ⟨x, y, z, h, rfl⟩
  let a := (x i + t)^2/A - y i
  have hmove : pred2 G E B x y z + t • G i + a • E i ∈ fit G E B A := by
    refine ⟨fun j => x j + if i = j then t else 0,
      fun j => y j + if i = j then a else 0, z, ?_, ?_⟩
    · intro j
      by_cases hj : i = j
      · subst j
        simp [a, add_comm (y i), mul_div_cancel₀ _ hA.ne', (h i).2]
      · simpa [hj] using h j
    · have hs : ∀ (F : ι → V) (c : ℝ), c • F i =
          ∑ j, (if i = j then c else 0) • F j := by
        intro F c
        rw [sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      rw [hs G t, hs E a, pred2, pred2, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      module
  simpa only [neg_smul, add_neg_cancel_right] using hi (-a) _ hmove

/-- Quotienting exact lines leaves a pointed projected auto cone.
Each surviving cross coefficient therefore has a surviving auto coefficient. -/
public theorem reduction (hA : 0 < A) :
    ∃ (P : V →L[ℝ] V) (S T : Finset ι) (κ : ℝ), 0 < κ ∧
      (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, ∀ w ∈ fit G E B A, v - P (v-w) ∈ fit G E B A) ∧
      (∀ i, i ∉ S → P (G i) = 0) ∧ (∀ i, i ∉ S → P (E i) = 0) ∧
      (∀ i, i ∉ T → P (B i) = 0) ∧
      ∀ y z : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ z i) →
      κ * ((∑ i ∈ S, y i) + ∑ i ∈ T, z i) ≤
        ‖(∑ i, y i • P (E i)) + ∑ i, z i • P (B i)‖ := by
  classical
  let L := lines (fit G E B A)
  have : FiniteDimensional ℝ L := finite_lines G E B A
  let P := Lᗮ.starProjection
  have kerP (v : V) : P v = 0 ↔ v ∈ L := by
    rw [show P = Lᗮ.starProjection from rfl, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
  let S := univ.filter fun i => P (E i) ≠ 0
  let T := univ.filter fun i => P (B i) ≠ 0
  have hs : ∀ i, i ∈ S ↔ P (E i) ≠ 0 := by simp [S]
  have ht : ∀ i, i ∈ T ↔ P (B i) ≠ 0 := by simp [T]
  have h : ∃ κ : ℝ, 0 < κ ∧ ∀ y z : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ z i) →
      κ * ((∑ i ∈ S, y i) + ∑ i ∈ T, z i) ≤
        ‖(∑ i, y i • P (E i)) + ∑ i, z i • P (B i)‖ := by
    apply paired_lower (fun i => P (E i)) (fun i => P (B i)) S T hs ht
    intro x y a b hx hy ha hb hz
    let u := (∑ i, x i • E i) + ∑ i, y i • B i
    let v := (∑ i, a i • E i) + ∑ i, b i • B i
    have hu : u + v ∈ L := (kerP _).mp (by simpa only [u, v, map_add, map_sum, map_smul] using hz)
    have hline : u ∈ L := by
      intro t w hw
      rcases le_total 0 t with hpos | hneg
      · exact slide G E B hA x y hx hy t hpos _ hw
      · have hm : w + (-t) • v ∈ fit G E B A :=
          slide G E B hA a b ha hb (-t) (neg_nonneg.mpr hneg) _ hw
        rw [show w + t • u = w + (-t) • v + t • (u + v) by module]
        exact hu t _ hm
    simpa only [u, map_add, map_sum, map_smul] using (kerP _).mpr hline
  obtain ⟨κ, hk, hl⟩ := h
  have offE : ∀ i, i ∉ S → P (E i) = 0 := fun i hi => not_ne_iff.mp (mt (hs i).mpr hi)
  refine ⟨P, S, T, κ, hk, Lᗮ.norm_starProjection_apply_le, ?_, ?_, offE,
    fun i hi => not_ne_iff.mp (mt (ht i).mpr hi), hl⟩
  · intro v w hw
    have hi : L.starProjection (v-w) ∈ lines (fit G E B A) :=
      L.starProjection_apply_mem _
    rw [show P = Lᗮ.starProjection from rfl, Submodule.starProjection_orthogonal_val,
      show v - (v-w-L.starProjection (v-w)) = w + (1 : ℝ) • L.starProjection (v-w) by module]
    exact hi 1 w hw
  · intro i hi
    exact (kerP _).mpr (cross_line G E B hA i ((kerP _).mp (offE i hi)))

end WeakLensingIACone.Two

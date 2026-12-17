-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Coercivity of a finite cone on its nonzero generators. The empty active
set is allowed, and repeated generators need not be independent. -/

public section
open Finset
namespace WeakLensingIACone.Two
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]

/-- A nonnegative sum in a cone containing no lines can vanish only when
each individual summand vanishes. -/
theorem no_cancellation (U : ι → W)
    (pointed : ∀ x y : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∑ i, x i • U i) + (∑ i, y i • U i) = 0 → (∑ i, x i • U i) = 0)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hz : ∑ i, v i • U i = 0) (i : ι) :
    v i • U i = 0 := by
  classical
  let x : ι → ℝ := fun j => if i = j then v j else 0
  let y : ι → ℝ := fun j => if i = j then 0 else v j
  have hx : ∀ j, 0 ≤ x j := by intro j; unfold x; split <;> simp [hv]
  have hy : ∀ j, 0 ≤ y j := by intro j; unfold y; split <;> simp [hv]
  have hxy : (∑ j, x j • U j) + (∑ j, y j • U j) = 0 := by
    rw [← sum_add_distrib, ← hz]
    apply sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [x, y, h]
  have h := pointed x y hx hy hxy
  rw [sum_eq_single i] at h
  · simpa [x] using h
  · intro j _ hj
    simp [x, Ne.symm hj]
  · simp

/-- Compactness on the simplex produces a common strictly positive minimum,
or an arbitrary positive lower bound when the simplex is empty. -/
theorem cone_lower (U : ι → W) (S : Finset ι)
    (off : ∀ i, i ∉ S → U i = 0)
    (nonzero : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i • U i) = 0 →
      ∀ i ∈ S, v i = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      κ * (∑ i ∈ S, x i) ≤ ‖∑ i, x i • U i‖ := by
  classical
  let T := Set.Icc (0 : ι → ℝ) 1 ∩ {v : ι → ℝ | ∑ i ∈ S, v i = 1}
  have compact : IsCompact T := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  let f := fun v : ι → ℝ => ‖∑ i, v i • U i‖
  have cont : Continuous f := (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul (continuous_const (y := U i))).norm
  have pos : ∀ v ∈ T, 0 < f v := by
    intro v hv
    refine norm_pos_iff.mpr ?_
    intro hz
    have bad : (1 : ℝ) = 0 :=
      (show ∑ i ∈ S, v i = 1 from hv.2).symm.trans
        (sum_eq_zero (nonzero v hv.1.1 hz))
    exact one_ne_zero bad
  have lower : ∃ κ : ℝ, 0 < κ ∧ ∀ v ∈ T, κ ≤ f v := by
    by_cases ht : T.Nonempty
    · obtain ⟨v, hv, hl⟩ := compact.exists_isMinOn ht cont.continuousOn
      exact ⟨f v, pos v hv, fun _ h => hl h⟩
    · exact ⟨1, one_pos, fun v hv => (ht ⟨v, hv⟩).elim⟩
  obtain ⟨κ, hκ, hmin⟩ := lower
  refine ⟨κ, hκ, ?_⟩
  intro x hx
  let m := ∑ i ∈ S, x i
  have hm : 0 ≤ m := sum_nonneg fun i _ => hx i
  rcases hm.eq_or_lt with hzero | hm'
  · change κ*m ≤ _
    rw [← hzero, mul_zero]
    exact norm_nonneg _
  let v : ι → ℝ := fun i => if i ∈ S then x i / m else 0
  have vs : ∑ i ∈ S, v i = 1 := by
    calc
      _ = ∑ i ∈ S, x i / m := sum_congr rfl fun i hi => ite_eq_left hi
      _ = 1 := by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ hm'.ne'
  have hv : v ∈ T := by
    refine ⟨⟨?_, ?_⟩, vs⟩
    · intro i
      unfold v
      split
      · exact div_nonneg (hx i) hm
      · exact le_rfl
    · intro i
      change v i ≤ 1
      by_cases hi : i ∈ S
      · simpa only [v, ite_eq_left hi] using
          (div_le_one hm').mpr (single_le_sum (f := x) (fun j _ => hx j) hi)
      · simp [v, hi]
  have scale : m • (∑ i, v i • U i) = ∑ i, x i • U i := by
    rw [smul_sum]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ S
    · simp only [v, ite_eq_left hi, smul_smul, mul_div_cancel₀ _ hm'.ne']
    · simp [off i hi]
  have hs := mul_le_mul_of_nonneg_right (hmin v hv) hm
  change κ*m ≤ _
  rw [← scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, mul_comm m]
  exact hs

/-- Apply the simplex estimate to the disjoint union of the two auto families. -/
theorem paired_lower (U Z : ι → W) (S T : Finset ι)
    (hs : ∀ i, i ∈ S ↔ U i ≠ 0) (ht : ∀ i, i ∈ T ↔ Z i ≠ 0)
    (pointed : ∀ x y a b : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      ((∑ i, x i • U i) + ∑ i, y i • Z i) + ((∑ i, a i • U i) + ∑ i, b i • Z i) = 0 →
      (∑ i, x i • U i) + ∑ i, y i • Z i = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x y : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      κ * ((∑ i ∈ S, x i) + ∑ i ∈ T, y i) ≤ ‖(∑ i, x i • U i) + ∑ i, y i • Z i‖ := by
  classical
  let L : ι ⊕ ι → W := Sum.elim U Z
  let D := S.disjSum T
  have active : ∀ i, i ∈ D ↔ L i ≠ 0 := by
    rintro (i|i)
    · simpa [D, L] using hs i
    · simpa [D, L] using ht i
  have pt : ∀ x y : ι ⊕ ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∑ i, x i • L i) + (∑ i, y i • L i) = 0 → (∑ i, x i • L i) = 0 := by
    intro x y hx hy hz
    simp only [Fintype.sum_sum_type, L, Sum.elim_inl, Sum.elim_inr] at hz ⊢
    exact pointed _ _ _ _ (fun i => hx (.inl i)) (fun i => hx (.inr i))
      (fun i => hy (.inl i)) (fun i => hy (.inr i)) hz
  obtain ⟨κ, hk, hl⟩ := cone_lower L D
    (fun i hi => not_ne_iff.mp (mt (active i).mpr hi))
    (fun v hv hz i hi => (smul_eq_zero.mp (no_cancellation L pt v hv hz i)).resolve_right
      ((active i).mp hi))
  refine ⟨κ, hk, ?_⟩
  intro x y hx hy
  have hh := hl (Sum.elim x y) (by rintro (i|i); exact hx i; exact hy i)
  simpa only [D, sum_disjSum, Fintype.sum_sum_type, L, Sum.elim_inl, Sum.elim_inr] using hh

end WeakLensingIACone.Two

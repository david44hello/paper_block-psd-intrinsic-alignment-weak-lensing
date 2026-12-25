-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm5
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat

public section
noncomputable section
namespace WeakLensingIACone

/-!
# Proofs: Theorem 3 Part 1 (separation), Theorem 4 Part 2(b) (kernel), Theorem 5 Part 1 (GI upper)

* `thm4_2b_kernel_proved`: the cell kernel is a finite sum of congruences `Sᶜᴴ · blk c · Sᶜ`
  of PSD blocks by the selector `Sᶜ` of cell `c`, hence PSD.
* `thm3_1_separation_proved`: `nL · n` vanishes off the single point `s`, and the lensing
  integral from any `χ ≥ s` runs over points `> s` where `nL = 0`.
* `thm5_1_GI_upper_proved`: monotonicity of the edges puts the kernel integrals of the bins
  `b < a` outside their supports everywhere on bin `a`, and puts the other densities outside their
  supports on the open interior `(edge (a - 1), edge a)` (vanishing almost everywhere on bin `a`,
  allowing endpoint contact).
-/

open MeasureTheory Matrix

/-! ## Theorem 4 Part 2(b) -/

/-- The selector of cell `c`: row `k` picks the `k`-th component at the grid points of `c`. -/
private def cellSel {K : Type*} {R : ℕ} [DecidableEq K] (cell : Fin R → K) (c : K) :
    Matrix (Fin 2) (Fin R × Fin 2) ℝ :=
  Matrix.of fun k sj => if cell sj.1 = c ∧ k = sj.2 then 1 else 0

private lemma cellBlock_apply {K : Type*} {R : ℕ} [DecidableEq K] (cell : Fin R → K) (c : K)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (ri sj : Fin R × Fin 2) :
    ((cellSel cell c)ᴴ * M * cellSel cell c) ri sj =
      if cell ri.1 = c then (if cell sj.1 = c then M ri.2 sj.2 else 0) else 0 := by
  have hA : ∀ k : Fin 2, ((cellSel cell c)ᴴ) ri k = if cell ri.1 = c ∧ k = ri.2 then 1 else 0 := by
    intro k
    simp [cellSel, Matrix.conjTranspose_apply]
  have hAM : ∀ l : Fin 2, ((cellSel cell c)ᴴ * M) ri l = if cell ri.1 = c then M ri.2 l else 0 := by
    intro l
    rw [Matrix.mul_apply]
    by_cases hr : cell ri.1 = c
    · simp only [hA, hr, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    · simp only [hA, hr, false_and, ite_false, zero_mul, Finset.sum_const_zero]
  rw [Matrix.mul_apply]
  simp only [hAM]
  by_cases hr : cell ri.1 = c
  · by_cases hs : cell sj.1 = c
    · simp only [cellSel, Matrix.of_apply, hr, hs, true_and, ite_true, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [cellSel, Matrix.of_apply, hr, hs, false_and, ite_true, ite_false, mul_zero,
        Finset.sum_const_zero]
  · simp only [hr, ite_false, zero_mul, Finset.sum_const_zero]

theorem thm4_2b_kernel_proved {K : Type*} {R : ℕ} (blk : K → Matrix (Fin 2) (Fin 2) ℝ)
    (hblk : ∀ k, (blk k).PosSemidef) (cell : Fin R → K) [DecidableEq K] :
    (Matrix.of fun (ri sj : Fin R × Fin 2) =>
      if cell ri.1 = cell sj.1 then blk (cell ri.1) ri.2 sj.2 else 0).PosSemidef := by
  have hsum : (Matrix.of fun (ri sj : Fin R × Fin 2) =>
      if cell ri.1 = cell sj.1 then blk (cell ri.1) ri.2 sj.2 else 0) =
      ∑ c ∈ Finset.univ.image cell, (cellSel cell c)ᴴ * blk c * cellSel cell c := by
    ext ri sj
    rw [Matrix.sum_apply]
    simp only [cellBlock_apply]
    rw [Finset.sum_ite_eq]
    simp [eq_comm]
  rw [hsum]
  exact posSemidef_sum _ fun c _ => (hblk c).conjTranspose_mul_mul_same _

/-! ## Theorem 3 Part 1 -/

theorem thm3_1_separation_proved (F : ℝ → ℝ) (χmax : ℝ) (nL n : ℝ → ℝ) (s : ℝ)
    (hmax : s ≤ χmax)
    (hL : ∀ χ, s < χ → nL χ = 0) (hS : ∀ χ, χ < s → n χ = 0) :
    (∀ᵐ χ ∂(volume : Measure ℝ), nL χ * n χ = 0) ∧
      ∀ χ, lensKer F χmax (fun _ => nL) 0 χ * n χ = 0 := by
  refine ⟨?_, fun χ => ?_⟩
  · have hs : ∀ᵐ χ ∂(volume : Measure ℝ), χ ≠ s := by
      rw [ae_iff]
      simp
    filter_upwards [hs] with χ hχ
    rcases lt_or_gt_of_ne hχ with h | h
    · rw [hS χ h, mul_zero]
    · rw [hL χ h, zero_mul]
  · rcases lt_or_ge χ s with h | h
    · rw [hS χ h, mul_zero]
    · have hk : lensKer F χmax (fun _ => nL) 0 χ = 0 := by
        unfold lensKer
        rw [intervalIntegral.integral_zero_ae, mul_zero]
        refine Filter.Eventually.of_forall fun x hx => ?_
        have hx1 : min χ χmax < x := hx.1
        have hsx : s < x := lt_of_le_of_lt (le_min h hmax) hx1
        simp only [hL x hsx, zero_mul]
      rw [hk, zero_mul]

/-! ## Theorem 5 Part 1 -/

private lemma edge_mono_add {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (i : ℕ) : ∀ k, i + k ≤ B → edge i ≤ edge (i + k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hb.edge_lt (i + k) (by omega)
    rw [← add_assoc]
    linarith

private lemma edge_mono {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {i j : ℕ} (hij : i ≤ j) (hjB : j ≤ B) : edge i ≤ edge j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact edge_mono_add hb i k hjB

theorem thm5_1_GI_upper_proved {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (a : ℕ) (ha1 : 1 ≤ a) (haB : a ≤ B) :
    (∀ b, 1 ≤ b → b < a → ∀ χ ∈ Set.Icc (edge (a - 1)) (edge a), lensKer F χmax n b χ = 0) ∧
    (∀ i, 1 ≤ i → i ≤ B → i ≠ a → ∀ w : ℝ → ℝ, ∫ χ in edge (a - 1)..edge a, n i χ * w χ = 0) ∧
    (Finset.Ioc a B).card = B - a := by
  refine ⟨?_, ?_, by simp⟩
  · intro b hb1 hba χ hχ
    have hbB : b ≤ B := by omega
    have h1 : edge b ≤ edge (a - 1) := edge_mono hb (by omega) (by omega)
    have h2 : edge a ≤ edge B := edge_mono hb haB le_rfl
    have hχmax : χ ≤ χmax := hχ.2.trans (h2.trans hmax)
    unfold lensKer
    rw [intervalIntegral.integral_zero_ae, mul_zero]
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le hχmax] at hx
    have hn : n b x = 0 :=
      hb.supp b hb1 hbB x fun hmem => by linarith [hmem.2, hx.1, hχ.1]
    rw [hn, zero_mul]
  · intro i hi1 hiB hia w
    have hlt : edge (a - 1) < edge a := by
      have := hb.edge_lt (a - 1) (by omega)
      rwa [Nat.sub_add_cancel ha1] at this
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hn : n i x = 0 := by
      refine hb.supp i hi1 hiB x fun hmem => ?_
      rcases Nat.lt_or_gt_of_ne hia with h' | h'
      · have : edge i ≤ edge (a - 1) := edge_mono hb (by omega) (by omega)
        linarith [hmem.2, hx.1]
      · have : edge a ≤ edge (i - 1) := edge_mono hb (by omega) (by omega)
        linarith [hmem.1, hx.2]
    rw [hn, zero_mul]

end WeakLensingIACone

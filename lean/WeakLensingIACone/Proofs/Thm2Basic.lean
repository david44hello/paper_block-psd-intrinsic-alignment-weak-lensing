-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section
open Matrix Finset
namespace WeakLensingIACone.Two

theorem psd_iff {A x y : ℝ} (hA : 0 < A) :
    (!![A, x; x, y]).PosSemidef ↔ x^2 ≤ A * y := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, h⟩
    have hi := h ![-x, A]
    simp [dotProduct, mulVec, Fin.sum_univ_two] at hi
    apply le_of_mul_le_mul_left _ hA
    linarith only [hi]
  · intro h
    refine ⟨IsHermitian.ext ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    intro v
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    apply le_of_mul_le_mul_left _ hA
    linarith only [sq_nonneg (A*v 0 + x*v 1), mul_le_mul_of_nonneg_right h (sq_nonneg (v 1))]

theorem diag_strict {A : ℝ} (hA : 0 < A) :
    (!![A, (0 : ℝ); 0, 1]).PosDef := by
  have hm : !![A, (0 : ℝ); 0, 1] = diagonal ![A, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal]
  rw [hm]
  apply PosDef.diagonal
  intro i
  fin_cases i <;> simp [hA]

theorem no_psd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] {g : V} {G : ι → V} (h : g ∈ Submodule.span ℝ (Set.range G))
    (A A0 : ℝ) :
    sInf {r : ℝ | ∃ x : ι → ℝ, r = ‖A0 • g - A • g - ∑ i, x i • G i‖^2} = 0 := by
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((Submodule.span ℝ (Set.range G)).sub_mem
      (Submodule.smul_mem _ A0 h) (Submodule.smul_mem _ A h))
  apply IsLeast.csInf_eq
  exact ⟨⟨x, by simp [hx]⟩, by rintro _ ⟨z, rfl⟩; exact sq_nonneg _⟩


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι]

/-- Attainable nuisance predictions in scalar perspective coordinates. -/
@[expose] noncomputable def fit (G E B : ι → V) (A : ℝ) : Set V :=
  {v | ∃ x y z : ι → ℝ, (∀ i, (x i)^2 ≤ A * y i ∧ 0 ≤ z i) ∧ v = pred2 G E B x y z}

/-- Squared distance to the attainable predictions. -/
@[expose] noncomputable def profile (G E B : ι → V) (w g : V) (A : ℝ) : ℝ :=
  sInf ((fun v => ‖w - A • g - v‖^2) '' fit G E B A)

omit [Fintype ι] in
theorem feasible_iff {A : ℝ} (hA : 0 < A) (x y z : ι → ℝ) :
    Feasible2 A x y z ↔ (∀ i, (x i)^2 ≤ A*y i ∧ 0 ≤ z i) := by
  simp only [Feasible2, block2, psd_iff hA]

theorem chi_eq (G E B : ι → V) (w g : V) {A : ℝ} (hA : 0 < A) :
    chi2_2x2 w g G E B A = profile G E B w g A := by
  unfold chi2_2x2 profile
  congr 1
  ext q
  constructor
  · rintro ⟨x, y, z, h, rfl⟩
    exact ⟨_, ⟨x, y, z, (feasible_iff hA x y z).mp h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, y, z, h, rfl⟩, rfl⟩
    exact ⟨x, y, z, (feasible_iff hA x y z).mpr h, rfl⟩

end WeakLensingIACone.Two

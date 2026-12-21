-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm3ProfileMarginal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Bounds for the two types of terms that remain after radial separation.
The coefficient estimates permit vanishing operators and empty index sets. -/

public section
open Matrix Finset
namespace WeakLensingIACone
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Fintype K]
variable {Sig : Matrix ι ι ℝ}

namespace Profile

@[expose] noncomputable def noise (C D : ι → K → ℝ) (x : K → ℝ) (A : ℝ) (i : ι) :=
  ∑ b, (C i b * x b + D i b * A)

noncomputable def weight (C D : ι → K → ℝ) (i : ι) :=
  ∑ b, (|C i b| + |D i b|)

omit [Fintype ι] [DecidableEq ι] in
theorem weight_nonneg (C D : ι → K → ℝ) (i : ι) : 0 ≤ weight C D i :=
  sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
theorem noise_bound (C D : ι → K → ℝ) {x : K → ℝ} {A t : ℝ}
    (ha : |A| ≤ t) (hx : ∀ b, |x b| ≤ t) (i : ι) :
    |noise C D x A i| ≤ weight C D i * t := by
  rw [noise, weight, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx b) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ha (abs_nonneg _))

/-- A fixed matrix gives a uniform bound for the squared loss of a
prediction whose coordinates are bounded by fixed multiples of t. -/
theorem q_upper (Sig : Matrix ι ι ℝ) (C D : ι → K → ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x : K → ℝ) (A t : ℝ), |A| ≤ t → (∀ b, |x b| ≤ t) →
      qform Sig (noise C D x A) ≤ L*t^2 := by
  let W := weight C D
  have hn : ∀ i, 0 ≤ W i := weight_nonneg C D
  refine ⟨∑ i, ∑ j, W i * (|Sig⁻¹ i j| * W j), ?_, ?_⟩
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hn i) (mul_nonneg (abs_nonneg _) (hn j))
  intro x A t ha hx
  let v := noise C D x A
  have h (i : ι) : |v i| ≤ W i*t := noise_bound C D ha hx i
  simp only [qform, mulVec, dotProduct, mul_sum, sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  calc
    v i * (Sig⁻¹ i j * v j) ≤ |v i * (Sig⁻¹ i j * v j)| := le_abs_self _
    _ ≤ (W i*t) * (|Sig⁻¹ i j| * (W j*t)) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (h i) (mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
        (by positivity) ((abs_nonneg _).trans (h i))
    _ = _ := by ring

omit [DecidableEq ι] in
theorem linear_upper (u : ι → ℝ) (C D : ι → K → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (x : K → ℝ) (A t : ℝ), |A| ≤ t → (∀ b, |x b| ≤ t) →
      2 * (noise C D x A ⬝ᵥ u) ≤ L*t := by
  let W := weight C D
  have hn : 0 ≤ ∑ i, W i*|u i| :=
    sum_nonneg fun i _ => mul_nonneg (weight_nonneg C D i) (abs_nonneg _)
  refine ⟨1 + 2 * ∑ i, W i * |u i|, by positivity, ?_⟩
  intro x A t ha hx
  have ht := (abs_nonneg A).trans ha
  rw [add_mul, mul_assoc, sum_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (noise_bound C D ha hx i) (abs_nonneg (u i))).trans
    (le_of_eq (by dsimp [W]; ring))

theorem coord_bounds {A : ℝ} (hA : 0 < A) (h1 : A ≤ 1)
    {M : K → Matrix (Fin 3) (Fin 3) ℝ} {g : K → ℝ} (hf : Feasible3 A M g) :
    let m := ∑ b, M b 2 2
    0 ≤ m ∧ |A| ≤ Real.sqrt (A*(m+1)) ∧ ∀ b, |M b 0 2| ≤ Real.sqrt (A*(m+1)) := by
  intro m
  have hn (b : K) : 0 ≤ M b 2 2 := (hf b).1.diag_nonneg
  have hm : 0 ≤ m := sum_nonneg fun b _ => hn b
  refine ⟨hm, Real.abs_le_sqrt ?_, fun b => Real.abs_le_sqrt ?_⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hA.le
  · have hb : M b 2 2 ≤ m := single_le_sum (f := fun j => M j 2 2) (fun i _ => hn i)
      (mem_univ b)
    exact (cross_minor (hf b).1 hA (hf b).2.1).trans
      (mul_le_mul_of_nonneg_left (by linarith) hA.le)

end Profile
end WeakLensingIACone

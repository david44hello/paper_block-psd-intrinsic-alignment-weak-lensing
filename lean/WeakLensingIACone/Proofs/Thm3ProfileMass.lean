-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm3ProfileBounds
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! The global coercivity hypothesis bounds clustering mass uniformly
on any feasible sublevel set as the matter amplitude decreases to zero. -/

public section
open Matrix Finset
namespace WeakLensingIACone
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Fintype K]
variable {Sig : Matrix ι ι ℝ}

namespace Profile

private lemma absorb {m c L Y R : ℝ} (hc : 0 < c) (hl : 0 ≤ L)
    (hy : 0 ≤ Y) (hr : 0 ≤ R) (h : c^2*m^2 ≤ 4*Y + 4*(L*(m+1)) + 2*R) :
    m ≤ 1 + (4*Y+8*L+2*R)/c^2 := by
  by_cases hm : m ≤ 1
  · exact hm.trans (le_add_of_nonneg_right (by positivity))
  have hm1 : 1 < m := lt_of_not_ge hm
  refine le_add_of_nonneg_of_le zero_le_one ?_
  rw [le_div_iff₀ (sq_pos_of_pos hc)]
  apply le_of_mul_le_mul_right _ (show 0 < m by linarith)
  linarith only [h, mul_le_mul_of_nonneg_left hm1.le
    (show 0 ≤ 4*Y + 4*L + 2*R by positivity)]

/-- The cross prediction has at most square-root growth in the auto mass,
even in the presence of a nonzero magnification term. -/
theorem uniform_mass (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (Sw : Finset ι)
    (Xgg X13 Xdd : Sw → K → ℝ)
    (hw : ∀ M g, ∀ i : Sw, pred (M, g) i = ∑ b, (Xgg i b * M b 2 2 + X13 i b * M b 0 2 +
      Xdd i b * M b 0 0))
    (cgg : ℝ) (hcgg : 0 < cgg)
    (hcoer : ∀ m : K → ℝ, (∀ b, 0 ≤ m b) →
      cgg * ∑ b, m b ≤ Real.sqrt (qform (subMat Sig Sw) (fun i => ∑ b, Xgg i b * m b)))
    {R : ℝ} (hr : 0 ≤ R) :
    ∃ U : ℝ, 0 < U ∧ ∀ (A : ℝ), 0 < A → A ≤ 1 → ∀ M g, Feasible3 A M g →
      qform Sig (y - pred (M,g)) ≤ R → (∑ b, M b 2 2) ≤ U := by
  let W := subMat Sig Sw
  let Y := subVec y Sw
  have hW : W.PosDef := restrict_pos hSig Sw
  have hY := nonneg hW Y
  obtain ⟨L, hl, hb⟩ := q_upper W X13 Xdd
  refine ⟨1 + (4*qform W Y+8*L+2*R)/cgg^2, by positivity, ?_⟩
  intro A hA h1 M g hf hR
  let m := ∑ b, M b 2 2
  let x := fun b => M b 0 2
  let Q := fun i : Sw => ∑ b, Xgg i b * M b 2 2
  let D := noise X13 Xdd x A
  let r := subVec (y - pred (M,g)) Sw
  obtain ⟨hm, ha, hx⟩ := coord_bounds hA h1 hf
  have hco : cgg*m ≤ Real.sqrt (qform W Q) :=
    hcoer _ (fun b => (hf b).1.diag_nonneg)
  have hsq : cgg^2*m^2 ≤ qform W Q := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg hcgg.le hm) hco 2).trans_eq
      (Real.sq_sqrt (nonneg hW Q))
  have hD : qform W D ≤ L*(m+1) := by
    refine (hb x A _ ha hx).trans (mul_le_mul_of_nonneg_left ?_ hl)
    rw [Real.sq_sqrt (mul_nonneg hA.le (add_nonneg hm zero_le_one))]
    exact mul_le_of_le_one_left (by positivity) h1
  have heq : Q = Y - D - r := by
    funext i
    simp only [Q, Y, D, noise, r, subVec, Pi.sub_apply, hw M g i, x, (hf _).2.1, sum_add_distrib]
    ring
  have hQ : qform W Q ≤ 4*qform W Y + 4*(L*(m+1)) + 2*R := by
    rw [heq]
    have hr' : qform W r ≤ R := (marginal hSig _ Sw).trans hR
    linarith only [loss_sub hW (Y-D) r, loss_sub hW Y D, hr', hD]
  exact absorb hcgg hl hY hr (hsq.trans hQ)

end Profile
end WeakLensingIACone

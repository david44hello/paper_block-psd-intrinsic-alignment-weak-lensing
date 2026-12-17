-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm3ProfileMass
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! The lower wall with magnification. For each positive tolerance,
the same small-amplitude cutoff works for every feasible prediction. -/

public section
open Matrix Finset
namespace WeakLensingIACone
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Fintype K]
variable {Sig : Matrix ι ι ℝ}

open Profile

theorem thm3_1_lowerWall_proved (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (Sγ Sw : Finset ι)
    (cγ dγ : Sγ → K → ℝ)
    (hγ : ∀ M g, ∀ i : Sγ, pred (M, g) i = ∑ b, (cγ i b * M b 0 2 + dγ i b * M b 0 0))
    (Xgg X13 Xdd : Sw → K → ℝ)
    (hw : ∀ M g, ∀ i : Sw, pred (M, g) i = ∑ b, (Xgg i b * M b 2 2 + X13 i b * M b 0 2 +
      Xdd i b * M b 0 0))
    (cgg : ℝ) (hcgg : 0 < cgg)
    (hcoer : ∀ m : K → ℝ, (∀ b, 0 ≤ m b) →
      cgg * ∑ b, m b ≤ Real.sqrt (qform (subMat Sig Sw) (fun i => ∑ b, Xgg i b * m b))) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 < A → A < δ →
      qform (subMat Sig Sγ) (subVec y Sγ) - ε ≤ chi2Prof Sig y pred A := by
  let S := subMat Sig Sγ
  let Y := subVec y Sγ
  have hS : S.PosDef := restrict_pos hSig Sγ
  obtain ⟨U, hU, hu⟩ := uniform_mass hSig y pred Sw Xgg X13 Xdd hw cgg hcgg hcoer
    (Profile.nonneg hS Y)
  obtain ⟨L, hL, hlin⟩ := linear_upper (S⁻¹ *ᵥ Y) cγ dγ
  intro ε hε
  refine ⟨min 1 ((ε/L)^2/(U+1)), by positivity, ?_⟩
  intro A hA hδ
  obtain ⟨h1, hsmall⟩ := lt_min_iff.mp hδ
  apply value_ge Sig y pred hA
  intro M g hf
  by_cases hr : qform Sig (y - pred (M,g)) ≤ qform S Y
  · let m := ∑ b, M b 2 2
    let x := fun b => M b 0 2
    let q := noise cγ dγ x A
    have hm : m ≤ U := hu A hA h1.le M g hf hr
    have ht : Real.sqrt (A*(m+1)) ≤ ε / L := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, (mul_le_mul_of_nonneg_left (by linarith : m+1 ≤ U+1)
        hA.le).trans ((lt_div_iff₀ (by positivity : 0 < U+1)).mp hsmall).le⟩
    obtain ⟨_, ha, hx⟩ := coord_bounds hA h1.le hf
    have hb : 2 * (q ⬝ᵥ (S⁻¹ *ᵥ Y)) ≤ ε := by
      refine (hlin x A _ ha hx).trans ?_
      simpa only [mul_div_cancel₀ _ hL.ne'] using mul_le_mul_of_nonneg_left ht hL.le
    have he : subVec (y - pred (M,g)) Sγ = Y - q := by
      funext i
      simp only [Y, q, x, noise, subVec, Pi.sub_apply, hγ M g i, (hf _).2.1]
    refine le_trans ?_ (marginal hSig _ Sγ)
    rw [he]
    exact (sub_le_sub_left hb _).trans (loss_shift hS Y q)
  · exact (sub_le_self _ hε.le).trans (le_of_not_ge hr)

end WeakLensingIACone

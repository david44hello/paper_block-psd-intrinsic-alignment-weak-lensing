-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm3
public import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Positive-definite quadratic losses. Taking infima over the joint convex
feasibility set does not require attainment by the block variables. -/

public section
open Matrix Finset
namespace WeakLensingIACone
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*}
variable {Sig : Matrix ι ι ℝ}

namespace Profile

theorem nonneg (h : Sig.PosDef) (r : ι → ℝ) : 0 ≤ qform Sig r := by
  simpa [qform] using h.inv.posSemidef.dotProduct_mulVec_nonneg r

theorem realizable (K : Type*) {A : ℝ} (hA : 0 < A) :
    ∃ M : K → Matrix (Fin 3) (Fin 3) ℝ, ∃ g : K → ℝ, Feasible3 A M g :=
  ⟨fun _ => A • 1, fun _ => 0, fun _ =>
    ⟨PosSemidef.one.smul hA.le, by simp, le_rfl⟩⟩

theorem value_le (h : Sig.PosDef) (y : ι → ℝ) (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ))
    {A : ℝ} {M : K → Matrix (Fin 3) (Fin 3) ℝ} {g : K → ℝ} (hm : Feasible3 A M g) :
    chi2Prof Sig y pred A ≤ qform Sig (y - pred (M,g)) := by
  refine csInf_le ⟨0, ?_⟩ ⟨M, g, hm, rfl⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact nonneg h _

theorem value_ge (Sig : Matrix ι ι ℝ) (y : ι → ℝ) (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ))
    {A s : ℝ} (hA : 0 < A)
    (hl : ∀ M g, Feasible3 A M g → s ≤ qform Sig (y - pred (M,g))) :
    s ≤ chi2Prof Sig y pred A := by
  obtain ⟨M, g, hm⟩ := realizable K hA
  refine le_csInf ⟨_, M, g, hm, rfl⟩ ?_
  rintro _ ⟨N, f, hn, rfl⟩
  exact hl N f hn

theorem approx (Sig : Matrix ι ι ℝ) (y : ι → ℝ) (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ))
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ M g, Feasible3 A M g ∧ qform Sig (y - pred (M,g)) < chi2Prof Sig y pred A + ε := by
  by_contra! hc
  exact (not_le.mpr (lt_add_of_pos_right (chi2Prof Sig y pred A) hε))
    (value_ge Sig y pred hA hc)

private theorem qmix (h : Sig.PosDef) (x z : ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    qform Sig (a • x + b • z) ≤ a * qform Sig x + b * qform Sig z := by
  have hn := mul_nonneg (mul_nonneg ha hb) (nonneg h (x-z))
  simp only [qform, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn ⊢
  have hx := congrArg (fun r => r * (a * qform Sig x + b * qform Sig z)) hab
  change (a+b) * (a * qform Sig x + b * qform Sig z) = _ at hx
  unfold qform at hx
  linarith only [hn, hx]

private theorem mix {A B : ℝ} {M N : K → Matrix (Fin 3) (Fin 3) ℝ} {f g : K → ℝ}
    (hm : Feasible3 A M f) (hn : Feasible3 B N g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Feasible3 (a • A + b • B) (a • M + b • N) (a • f + b • g) := by
  intro i
  refine ⟨((hm i).1.smul ha).add ((hn i).1.smul hb), ?_,
    add_nonneg (mul_nonneg ha (hm i).2.2) (mul_nonneg hb (hn i).2.2)⟩
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    (hm i).2.1, (hn i).2.1]

end Profile

theorem thm3_1_convex_proved (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) :
    ConvexOn ℝ (Set.Ioi 0) (chi2Prof Sig y pred) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro A hA B hB a b ha hb hab
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M, f, hm, hx⟩ := Profile.approx Sig y pred hA hε
  obtain ⟨N, g, hn, hz⟩ := Profile.approx Sig y pred hB hε
  refine (Profile.value_le hSig y pred (Profile.mix hm hn ha hb)).trans ?_
  have hr : y - pred (a • M + b • N, a • f + b • g) =
      a • (y - pred (M,f)) + b • (y - pred (N,g)) := by
    change y - pred (a • (M,f) + b • (N,g)) = _
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul,
      hab, one_smul]
  rw [hr]
  refine (Profile.qmix hSig _ _ ha hb hab).trans ?_
  simp only [smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hx.le ha, mul_le_mul_of_nonneg_left hz.le hb,
    congrArg (fun r => r*ε) hab]

end WeakLensingIACone

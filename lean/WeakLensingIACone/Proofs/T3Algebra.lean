-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm3
public import WeakLensingIACone.Defs.Thm5
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section
noncomputable section
namespace WeakLensingIACone

open Matrix

/-! ## Generic quadratic-form facts -/

section Generic
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A real positive definite matrix is symmetric. -/
private lemma posDef_transpose_eq {N : Matrix κ κ ℝ} (hN : N.PosDef) : Nᵀ = N := by
  have h1 : Nᴴ = N := hN.isHermitian
  rwa [conjTranspose_eq_transpose_of_trivial] at h1

/-- Variational lower bound: `rᵀ N⁻¹ r ≥ 2 vᵀ r - vᵀ N v` for every `v` (`N ≻ 0`). -/
private lemma qform_ge {N : Matrix κ κ ℝ} (hN : N.PosDef) (r v : κ → ℝ) :
    2 * (v ⬝ᵥ r) - v ⬝ᵥ (N *ᵥ v) ≤ qform N r := by
  have hdet : IsUnit N.det := (isUnit_iff_isUnit_det N).mp hN.isUnit
  have hT : Nᵀ = N := posDef_transpose_eq hN
  have hNz : N *ᵥ (N⁻¹ *ᵥ r - v) = r - N *ᵥ v := by
    rw [mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hcross : (N⁻¹ *ᵥ r) ⬝ᵥ (N *ᵥ v) = r ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, mulVec_mulVec, mul_nonsing_inv _ hdet,
      one_mulVec]
  have h0 : 0 ≤ (N⁻¹ *ᵥ r - v) ⬝ᵥ (N *ᵥ (N⁻¹ *ᵥ r - v)) := by
    simpa only [star_trivial] using hN.posSemidef.dotProduct_mulVec_nonneg (N⁻¹ *ᵥ r - v)
  rw [hNz, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross] at h0
  have e1 : (N⁻¹ *ᵥ r) ⬝ᵥ r = qform N r := dotProduct_comm _ _
  have e2 : v ⬝ᵥ r = r ⬝ᵥ v := dotProduct_comm _ _
  linarith

/-- `rᵀ N⁻¹ r ≥ 0` for `N ≻ 0`. -/
private lemma qform_nonneg {N : Matrix κ κ ℝ} (hN : N.PosDef) (r : κ → ℝ) : 0 ≤ qform N r := by
  simpa using qform_ge hN r 0

/-- With `u = N⁻¹ s`: `N u = s` and `sᵀ N⁻¹ s = uᵀ s`. -/
private lemma inv_aux {N : Matrix κ κ ℝ} (hN : N.PosDef) (s : κ → ℝ) :
    N *ᵥ (N⁻¹ *ᵥ s) = s ∧ qform N s = (N⁻¹ *ᵥ s) ⬝ᵥ s := by
  have hdet : IsUnit N.det := (isUnit_iff_isUnit_det N).mp hN.isUnit
  exact ⟨by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec], dotProduct_comm _ _⟩

variable {K : Type*} [Fintype K]

/-- The 3×3 feasible set is nonempty (for `A ≥ 0`). -/
private lemma prof_nonempty (Sig : Matrix κ κ ℝ) (y : κ → ℝ) (pred : Blocks3 K →ₗ[ℝ] (κ → ℝ))
    {A : ℝ} (hA : 0 ≤ A) :
    {x | ∃ M g, Feasible3 A M g ∧ x = qform Sig (y - pred (M, g))}.Nonempty :=
  ⟨_, fun _ => diagonal fun _ => A, fun _ => 0,
    fun _ => ⟨PosSemidef.diagonal fun _ => hA, diagonal_apply_eq _ _, le_rfl⟩, rfl⟩

/-- The 3×3 feasible values are bounded below by `0` when `Σ ≻ 0`. -/
private lemma prof_bddBelow {Sig : Matrix κ κ ℝ} (hSig : Sig.PosDef) (y : κ → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (κ → ℝ)) (A : ℝ) :
    BddBelow {x | ∃ M g, Feasible3 A M g ∧ x = qform Sig (y - pred (M, g))} :=
  ⟨0, by rintro x ⟨M, g, -, rfl⟩; exact qform_nonneg hSig _⟩

end Generic

/-! ## Extension by zero and marginal (Schur) bounds -/

section Marginal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extension by zero of a vector on `S` to all observables. -/
private def extZ (S : Finset ι) (u : S → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ S then u ⟨i, h⟩ else 0

private lemma extZ_dot (S : Finset ι) (u : S → ℝ) (w : ι → ℝ) :
    extZ S u ⬝ᵥ w = u ⬝ᵥ (fun i : S => w i) := by
  symm
  calc ∑ i : S, u i * w i = ∑ i : S, extZ S u i * w i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [extZ, i.2]
    _ = ∑ i ∈ S, extZ S u i * w i := Finset.sum_coe_sort S (fun i => extZ S u i * w i)
    _ = ∑ i, extZ S u i * w i := by
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
        simp [extZ, hi]

private lemma extZ_dot_mulVec (S T : Finset ι) (Sig : Matrix ι ι ℝ) (u : S → ℝ) (w : T → ℝ) :
    extZ S u ⬝ᵥ (Sig *ᵥ extZ T w) =
      u ⬝ᵥ (Sig.submatrix (Subtype.val : S → ι) (Subtype.val : T → ι) *ᵥ w) := by
  rw [extZ_dot]
  congr 1
  funext i
  change (fun j => Sig i j) ⬝ᵥ extZ T w = (fun j : T => Sig i j) ⬝ᵥ w
  rw [dotProduct_comm, extZ_dot, dotProduct_comm]

/-- Marginal bound: `r_Sᵀ Σ_SS⁻¹ r_S ≤ rᵀ Σ⁻¹ r` for `Σ ≻ 0`. -/
private lemma qform_sub_le {Sig : Matrix ι ι ℝ} (hSig : Sig.PosDef) (S : Finset ι) (r : ι → ℝ) :
    qform (subMat Sig S) (fun i : S => r i) ≤ qform Sig r := by
  have hS : (subMat Sig S).PosDef := hSig.submatrix Subtype.val_injective
  obtain ⟨hu1, hu2⟩ := inv_aux hS (fun i : S => r i)
  generalize (subMat Sig S)⁻¹ *ᵥ (fun i : S => r i) = u at hu1 hu2
  have hu1' : Sig.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) *ᵥ u =
      fun i : S => r i := hu1
  have h := qform_ge hSig r (extZ S u)
  rw [extZ_dot_mulVec, extZ_dot, hu1'] at h
  linarith

/-- Block split: if `Σ_{S,T} = 0` then `r_Sᵀ Σ_SS⁻¹ r_S + r_Tᵀ Σ_TT⁻¹ r_T ≤ rᵀ Σ⁻¹ r`. -/
private lemma qform_split {Sig : Matrix ι ι ℝ} (hSig : Sig.PosDef) (S T : Finset ι)
    (hblock : ∀ i ∈ S, ∀ j ∈ T, Sig i j = 0) (r : ι → ℝ) :
    qform (subMat Sig S) (fun i : S => r i) + qform (subMat Sig T) (fun i : T => r i) ≤
      qform Sig r := by
  have hT : Sigᵀ = Sig := posDef_transpose_eq hSig
  have hS : (subMat Sig S).PosDef := hSig.submatrix Subtype.val_injective
  have hTT : (subMat Sig T).PosDef := hSig.submatrix Subtype.val_injective
  obtain ⟨hu1, hu2⟩ := inv_aux hS (fun i : S => r i)
  obtain ⟨hw1, hw2⟩ := inv_aux hTT (fun i : T => r i)
  generalize (subMat Sig S)⁻¹ *ᵥ (fun i : S => r i) = u at hu1 hu2
  generalize (subMat Sig T)⁻¹ *ᵥ (fun i : T => r i) = w at hw1 hw2
  have hu1' : Sig.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) *ᵥ u =
      fun i : S => r i := hu1
  have hw1' : Sig.submatrix (Subtype.val : T → ι) (Subtype.val : T → ι) *ᵥ w =
      fun i : T => r i := hw1
  have z1 : Sig.submatrix (Subtype.val : S → ι) (Subtype.val : T → ι) = 0 := by
    ext i j
    simp [hblock i.1 i.2 j.1 j.2]
  have z2 : Sig.submatrix (Subtype.val : T → ι) (Subtype.val : S → ι) = 0 := by
    ext i j
    have h1 : Sigᵀ i.1 j.1 = Sig i.1 j.1 := by rw [hT]
    rw [transpose_apply] at h1
    rw [submatrix_apply, Matrix.zero_apply, ← h1]
    exact hblock j.1 j.2 i.1 i.2
  have h := qform_ge hSig r (extZ S u + extZ T w)
  simp only [add_dotProduct, dotProduct_add, mulVec_add] at h
  simp only [extZ_dot_mulVec] at h
  simp only [extZ_dot] at h
  rw [hu1', hw1', z1, z2, zero_mulVec, zero_mulVec, dotProduct_zero, dotProduct_zero] at h
  linarith

end Marginal

/-! ## Theorem 3 -/

section Thm3
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Fintype K]

/-- Theorem 3 Part 1: strict Slater feasibility. -/
theorem thm3_1_slater_proved (A : ℝ) (hA : 0 < A) :
    ∃ (M : K → Matrix (Fin 3) (Fin 3) ℝ) (g : K → ℝ), ∀ b, (M b).PosDef ∧ M b 0 0 = A ∧ 0 < g b :=
  ⟨fun _ => diagonal fun _ => A, fun _ => 1, fun _ =>
    ⟨PosDef.diagonal fun _ => hA, diagonal_apply_eq _ _, one_pos⟩⟩

/-- Theorem 3 Part 1, displays (3.6a)–(3.6b). -/
theorem thm3_1_minors_proved (M : Matrix (Fin 3) (Fin 3) ℝ) (A : ℝ) (hA : 0 < A)
    (hM : M.PosSemidef) (h00 : M 0 0 = A) :
    M 0 1 ^ 2 ≤ A * M 1 1 ∧ M 0 2 ^ 2 ≤ A * M 2 2 ∧
      (M 1 2 - M 0 1 * M 0 2 / A) ^ 2 ≤ (M 1 1 - M 0 1 ^ 2 / A) * (M 2 2 - M 0 2 ^ 2 / A) := by
  have hT : Mᵀ = M := by
    have h1 : Mᴴ = M := hM.isHermitian
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have h1 : Mᵀ i j = M i j := by rw [hT]
    rwa [transpose_apply] at h1
  have e10 := hsym 0 1
  have e20 := hsym 0 2
  have e21 := hsym 1 2
  have hq : ∀ p q r : ℝ, 0 ≤ A * p ^ 2 + 2 * p * q * M 0 1 + 2 * p * r * M 0 2 +
      q ^ 2 * M 1 1 + 2 * q * r * M 1 2 + r ^ 2 * M 2 2 := by
    intro p q r
    have h := hM.dotProduct_mulVec_nonneg ![p, q, r]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    rw [e10, e20, e21, h00] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := hq (M 0 1) (-A) 0
    nlinarith
  · have h := hq (M 0 2) 0 (-A)
    nlinarith
  · set u := M 1 1 - M 0 1 ^ 2 / A with hu_def
    set v := M 2 2 - M 0 2 ^ 2 / A with hv_def
    set w := M 1 2 - M 0 1 * M 0 2 / A with hw_def
    have hQ2 : ∀ q r : ℝ, 0 ≤ q ^ 2 * u + 2 * q * r * w + r ^ 2 * v := by
      intro q r
      have h := hq (-(q * M 0 1 + r * M 0 2) / A) q r
      have key : A * (-(q * M 0 1 + r * M 0 2) / A) ^ 2 +
          2 * (-(q * M 0 1 + r * M 0 2) / A) * q * M 0 1 +
          2 * (-(q * M 0 1 + r * M 0 2) / A) * r * M 0 2 +
          q ^ 2 * M 1 1 + 2 * q * r * M 1 2 + r ^ 2 * M 2 2 =
          q ^ 2 * u + 2 * q * r * w + r ^ 2 * v := by
        rw [hu_def, hv_def, hw_def]
        field_simp
        ring
      linarith
    have hu : 0 ≤ u := by simpa using hQ2 1 0
    have hv : 0 ≤ v := by simpa using hQ2 0 1
    rcases hu.lt_or_eq with hu' | hu'
    · have h := hQ2 (-w) u
      nlinarith
    · rcases eq_or_ne w 0 with hw | hw
      · rw [hw, ← hu']
        simp
      · exfalso
        have h := hQ2 (-(v + 1) / (2 * w)) 1
        have key : (-(v + 1) / (2 * w)) ^ 2 * u + 2 * (-(v + 1) / (2 * w)) * 1 * w +
            1 ^ 2 * v = -1 := by
          rw [← hu']
          field_simp
          ring
        linarith

/-- Theorem 3 Part 2: `χ²_Chol(A) ≥ χ²_{3×3}(A)`. -/
theorem thm3_2_chol_proved (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (A : ℝ) (hA : 0 < A) :
    chi2Prof Sig y pred A ≤ chi2Chol Sig y pred A := by
  have hne : {x | ∃ L g, FeasibleChol A L g ∧
      x = qform Sig (y - pred (fun b => L b * (L b).transpose, g))}.Nonempty :=
    ⟨_, fun _ => diagonal fun _ => Real.sqrt A, fun _ => 0,
      fun _ => ⟨fun i j hij => diagonal_apply_ne _ (ne_of_lt hij), diagonal_apply_eq _ _,
        le_rfl⟩, rfl⟩
  apply csInf_le_csInf (prof_bddBelow hSig y pred A) hne
  rintro x ⟨L, g, hL, rfl⟩
  refine ⟨fun b => L b * (L b).transpose, g, fun b => ⟨?_, ?_, (hL b).2.2⟩, rfl⟩
  · have h := posSemidef_self_mul_conjTranspose (L b)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · have h01 : L b 0 1 = 0 := (hL b).1 0 1 (by decide)
    have h02 : L b 0 2 = 0 := (hL b).1 0 2 (by decide)
    simp only [mul_apply, transpose_apply, Fin.sum_univ_three, h01, h02, (hL b).2.1]
    rw [Real.mul_self_sqrt hA.le]
    ring

/-- Theorem 3 Part 3(a), display (3.7a). -/
theorem thm3_3a_proved (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (Sκ : Finset ι) (yfid : Sκ → ℝ)
    (hκ : ∀ A M g, Feasible3 A M g → ∀ i : Sκ, pred (M, g) i = A * yfid i) (A : ℝ) (hA : 0 < A) :
    qform (subMat Sig Sκ) (fun i => y i - A * yfid i) ≤ chi2Prof Sig y pred A := by
  apply le_csInf (prof_nonempty Sig y pred hA.le)
  rintro x ⟨M, g, hF, rfl⟩
  have h := qform_sub_le hSig Sκ (y - pred (M, g))
  have hv : (fun i : Sκ => (y - pred (M, g)) i) = fun i : Sκ => y i - A * yfid i := by
    funext i
    simp [hκ A M g hF i]
  rwa [hv] at h

/-- Theorem 3 Part 3(b), display (3.7b). -/
theorem thm3_3b_proved (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (S3 Sκ : Finset ι) (hdisj : Disjoint S3 Sκ)
    (hblock : ∀ i ∈ S3, ∀ j ∈ Sκ, Sig i j = 0) (yfid : Sκ → ℝ)
    (hκ : ∀ A M g, Feasible3 A M g → ∀ i : Sκ, pred (M, g) i = A * yfid i) (A : ℝ) (hA : 0 < A) :
    chi2Prof (subMat Sig S3) (subVec y S3) (subPred pred S3) A +
        qform (subMat Sig Sκ) (fun i => y i - A * yfid i) ≤ chi2Prof Sig y pred A := by
  have h3 : (subMat Sig S3).PosDef := hSig.submatrix Subtype.val_injective
  apply le_csInf (prof_nonempty Sig y pred hA.le)
  rintro x ⟨M, g, hF, rfl⟩
  have h := qform_split hSig S3 Sκ hblock (y - pred (M, g))
  have hκv : (fun i : Sκ => (y - pred (M, g)) i) = fun i : Sκ => y i - A * yfid i := by
    funext i
    simp [hκ A M g hF i]
  have h3v : (fun i : S3 => (y - pred (M, g)) i) = subVec y S3 - subPred pred S3 (M, g) := by
    funext i
    simp [subVec, subPred]
  rw [hκv, h3v] at h
  have hle : chi2Prof (subMat Sig S3) (subVec y S3) (subPred pred S3) A ≤
      qform (subMat Sig S3) (subVec y S3 - subPred pred S3 (M, g)) :=
    csInf_le (prof_bddBelow h3 _ _ A) ⟨M, g, hF, rfl⟩
  linarith

end Thm3


end WeakLensingIACone

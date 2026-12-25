-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Lifts
public import WeakLensingIACone.Proofs.T4All
public import WeakLensingIACone.Proofs.T46Extra
public import WeakLensingIACone.Proofs.Thm2
public import WeakLensingIACone.Proofs.T3Algebra
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Matrix.Order

/-!
# Proofs of the Theorem 4 continuous Eq. (3.8), TATT continuum, K-block, and Gaussian-SDP lifts
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ComplexOrder

/-! ### Continuous Bochner–Fubini Eq. (3.8) PSD -/

private lemma posSemidef_setIntegral_Ioi {B : ℕ} (M : ℝ → Matrix (Fin B) (Fin B) ℝ)
    (hM : ∀ k > (0 : ℝ), (M k).PosSemidef)
    (hInt : ∀ a b : Fin B, IntegrableOn (fun k => M k a b) (Set.Ioi (0 : ℝ)) volume) :
    (Matrix.of fun a b => ∫ k in Set.Ioi (0 : ℝ), M k a b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk => ?_
    have hsymm := (hM k hk).isHermitian.eq
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hsymm a) b
  · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
    have hexp : ∑ a : Fin B, v a * ∑ b : Fin B, (∫ k in Set.Ioi (0 : ℝ), M k a b) * v b =
        ∫ k in Set.Ioi (0 : ℝ), ∑ a : Fin B, v a * ∑ b : Fin B, M k a b * v b := by
      have hInt_inner : ∀ a b : Fin B, IntegrableOn (fun k => v a * (M k a b * v b)) (Set.Ioi 0) volume :=
        fun a b => ((hInt a b).mul_const (v b)).const_mul (v a)
      have h1 : ∀ a : Fin B, v a * ∑ b : Fin B, (∫ k in Set.Ioi (0 : ℝ), M k a b) * v b =
          ∫ k in Set.Ioi (0 : ℝ), v a * ∑ b : Fin B, M k a b * v b := by
        intro a
        rw [Finset.mul_sum]
        have hstep : ∑ b : Fin B, v a * ((∫ k in Set.Ioi (0 : ℝ), M k a b) * v b) =
            ∑ b : Fin B, ∫ k in Set.Ioi (0 : ℝ), v a * (M k a b * v b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_const_mul, integral_mul_const]
        rw [hstep, ← integral_finsetSum _ (fun b _ => hInt_inner a b)]
        congr 1; ext k; rw [Finset.mul_sum]
      simp_rw [h1]
      rw [← integral_finsetSum]
      intro a _
      have : (fun k => v a * ∑ b : Fin B, M k a b * v b) = fun k => ∑ b : Fin B, v a * (M k a b * v b) := by
        ext k; rw [Finset.mul_sum]
      rw [this]
      exact integrable_finsetSum _ fun b _ => hInt_inner a b
    rw [hexp]
    refine setIntegral_nonneg measurableSet_Ioi fun k hk => ?_
    simpa [dotProduct, Matrix.mulVec, star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM k hk)).2 v

theorem thm4_1_continuous_eq38_proved {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {B m : ℕ} (X : ℝ → ℝ → Ω → Fin m → ℂ)
    (W : ℝ → ℝ → Matrix (Fin B) (Fin m) ℝ)
    (hProd : ∀ k > (0 : ℝ), ∀ a b : Fin B, ∀ i j : Fin m,
      Integrable (fun p : (ℝ × ℝ) × Ω =>
        ((W k p.1.1 a i : ℂ) * X k p.1.1 p.2 i) *
          (starRingEnd ℂ) ((W k p.1.2 b j : ℂ) * X k p.1.2 p.2 j))
        ((volume.prod volume).prod P))
    (hK : ∀ a b : Fin B, IntegrableOn
      (fun k => k ^ 2 * (∫ χ₁, (∫ χ₂, (W k χ₁ * contCrossPower P X k χ₁ χ₂ * (W k χ₂).transpose) a b)))
      (Set.Ioi (0 : ℝ)) volume) :
    (curvedSkySpec W (contCrossPower P X)).PosSemidef ∧
    ((∀ k > (0 : ℝ), ∀ χ > (0 : ℝ), ∀ i : Fin m, MemLp (fun ω => X k χ ω i) 2 P) →
      RadialPSD (contCrossPower P X)) := by
  have hInnerPSD : ∀ k > (0 : ℝ),
      (Matrix.of fun a b : Fin B =>
        ∫ χ₁, (∫ χ₂, (W k χ₁ * contCrossPower P X k χ₁ χ₂ * (W k χ₂).transpose) a b)).PosSemidef := by
    intro k hk
    let Z : Ω → Fin B → ℂ := fun ω a => ∑ i : Fin m, ∫ χ, (W k χ a i : ℂ) * X k χ ω i
    have hEntry : ∀ a b : Fin B,
        ∫ χ₁, (∫ χ₂, (W k χ₁ * contCrossPower P X k χ₁ χ₂ * (W k χ₂).transpose) a b) =
        (∫ ω, Z ω a * (starRingEnd ℂ) (Z ω b) ∂P).re ∧
        Integrable (fun ω => Z ω a * (starRingEnd ℂ) (Z ω b)) P := by
      intro a b
      -- First prove each (i, j) term swaps by Fubini
      have hij : ∀ i j : Fin m,
          (∫ χ₁, ∫ χ₂, (W k χ₁ a i * contCrossPower P X k χ₁ χ₂ i j * W k χ₂ b j)) =
          (∫ ω, (∫ χ₁, (W k χ₁ a i : ℂ) * X k χ₁ ω i) *
            (starRingEnd ℂ) (∫ χ₂, (W k χ₂ b j : ℂ) * X k χ₂ ω j) ∂P).re ∧
          Integrable (fun ω => (∫ χ₁, (W k χ₁ a i : ℂ) * X k χ₁ ω i) *
            (starRingEnd ℂ) (∫ χ₂, (W k χ₂ b j : ℂ) * X k χ₂ ω j)) P := by
        intro i j
        let F : (ℝ × ℝ) × Ω → ℂ := fun p =>
          ((W k p.1.1 a i : ℂ) * X k p.1.1 p.2 i) *
            (starRingEnd ℂ) ((W k p.1.2 b j : ℂ) * X k p.1.2 p.2 j)
        have hFint : Integrable F ((volume.prod volume).prod P) := hProd k hk a b i j
        have hF_eval : ∀ χ₁ χ₂ ω, F ((χ₁, χ₂), ω) =
            ((W k χ₁ a i * W k χ₂ b j : ℝ) : ℂ) * (X k χ₁ ω i * (starRingEnd ℂ) (X k χ₂ ω j)) := by
          intro χ₁ χ₂ ω
          simp only [F, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
        have hSwap : ∫ p : ℝ × ℝ, (∫ ω, F (p, ω) ∂P) ∂(volume.prod volume) =
            ∫ ω, (∫ p : ℝ × ℝ, F (p, ω) ∂(volume.prod volume)) ∂P :=
          MeasureTheory.integral_integral_swap hFint
        have hLHS_pair : ∫ p : ℝ × ℝ, (∫ ω, F (p, ω) ∂P) ∂(volume.prod volume) =
            ∫ χ₁, (∫ χ₂, (∫ ω, F ((χ₁, χ₂), ω) ∂P)) :=
          MeasureTheory.integral_prod _ hFint.integral_prod_left
        have hRHS_pair : ∀ ω, ∫ p : ℝ × ℝ, F (p, ω) ∂(volume.prod volume) =
            (∫ χ₁, (W k χ₁ a i : ℂ) * X k χ₁ ω i) *
              (starRingEnd ℂ) (∫ χ₂, (W k χ₂ b j : ℂ) * X k χ₂ ω j) := by
          intro ω
          have h1 : ∫ p : ℝ × ℝ, F (p, ω) ∂(volume.prod volume) =
              (∫ χ₁, (W k χ₁ a i : ℂ) * X k χ₁ ω i) *
                ∫ χ₂, (starRingEnd ℂ) ((W k χ₂ b j : ℂ) * X k χ₂ ω j) :=
            MeasureTheory.integral_prod_mul
              (fun χ₁ => (W k χ₁ a i : ℂ) * X k χ₁ ω i)
              (fun χ₂ => (starRingEnd ℂ) ((W k χ₂ b j : ℂ) * X k χ₂ ω j))
          rw [h1]
          congr 1
          exact (Complex.conjCLE.integral_comp_comm (fun χ₂ => (W k χ₂ b j : ℂ) * X k χ₂ ω j))
        have hIntΩ : Integrable (fun ω => (∫ χ₁, (W k χ₁ a i : ℂ) * X k χ₁ ω i) *
            (starRingEnd ℂ) (∫ χ₂, (W k χ₂ b j : ℂ) * X k χ₂ ω j)) P := by
          have := hFint.integral_prod_right
          simpa only [hRHS_pair] using this
        have hIntχ₁ : Integrable (fun χ₁ => ∫ χ₂, (∫ ω, F ((χ₁, χ₂), ω) ∂P)) volume :=
          (hFint.integral_prod_left).integral_prod_left
        have hIntχ₂ : ∀ᵐ χ₁ ∂volume, Integrable (fun χ₂ => ∫ ω, F ((χ₁, χ₂), ω) ∂P) volume :=
          (hFint.integral_prod_left).prod_right_ae
        have hReEq : ∫ χ₁, ∫ χ₂, (W k χ₁ a i * contCrossPower P X k χ₁ χ₂ i j * W k χ₂ b j) =
            (∫ χ₁, ∫ χ₂, ∫ ω, F ((χ₁, χ₂), ω) ∂P).re := by
          have hre1 : (∫ χ₁, ∫ χ₂, ∫ ω, F ((χ₁, χ₂), ω) ∂P).re =
              ∫ χ₁, (∫ χ₂, ∫ ω, F ((χ₁, χ₂), ω) ∂P).re := by
            simpa using (Complex.reCLM.integral_comp_comm hIntχ₁).symm
          rw [hre1]
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [hIntχ₂] with χ₁ hχ₁
          have hre2 : (∫ χ₂, ∫ ω, F ((χ₁, χ₂), ω) ∂P).re =
              ∫ χ₂, (∫ ω, F ((χ₁, χ₂), ω) ∂P).re := by
            simpa using (Complex.reCLM.integral_comp_comm hχ₁).symm
          rw [hre2]
          congr 1; ext χ₂
          simp only [contCrossPower, Matrix.of_apply, hF_eval, integral_const_mul]
          rw [Complex.re_ofReal_mul]
          ring
        refine ⟨?_, hIntΩ⟩
        rw [hReEq, ← hLHS_pair, hSwap]
        congr 1; congr 1; ext ω; exact hRHS_pair ω
      -- Sum over i, j
      have hInt_sum : Integrable (fun ω => Z ω a * (starRingEnd ℂ) (Z ω b)) P := by
        have hfun : (fun ω => Z ω a * (starRingEnd ℂ) (Z ω b)) =
            fun ω => ∑ i : Fin m, ∑ j : Fin m,
              (∫ χ₁, (W k χ₁ a i : ℂ) * X k χ₁ ω i) *
                (starRingEnd ℂ) (∫ χ₂, (W k χ₂ b j : ℂ) * X k χ₂ ω j) := by
          ext ω; simp only [Z, map_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hfun]
        exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hij i j).2
      have hMat_expand : ∀ χ₁ χ₂,
          (W k χ₁ * contCrossPower P X k χ₁ χ₂ * (W k χ₂).transpose) a b =
          ∑ i : Fin m, ∑ j : Fin m, W k χ₁ a i * contCrossPower P X k χ₁ χ₂ i j * W k χ₂ b j := by
        intro χ₁ χ₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hInt_term : ∀ i j : Fin m,
          Integrable (fun p : ℝ × ℝ => W k p.1 a i * contCrossPower P X k p.1 p.2 i j * W k p.2 b j)
            (volume.prod volume) := by
        intro i j
        have h0 := (hProd k hk a b i j).integral_prod_left
        have hre := Complex.reCLM.integrable_comp h0
        refine hre.congr (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [Function.comp_apply, Complex.reCLM_apply]
        have hF_eval : ∀ ω, ((W k p.1 a i : ℂ) * X k p.1 ω i) *
            (starRingEnd ℂ) ((W k p.2 b j : ℂ) * X k p.2 ω j) =
            ((W k p.1 a i * W k p.2 b j : ℝ) : ℂ) * (X k p.1 ω i * (starRingEnd ℂ) (X k p.2 ω j)) := by
          intro ω; simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
        simp_rw [hF_eval, integral_const_mul, Complex.re_ofReal_mul, contCrossPower, Matrix.of_apply]
        ring
      have hLHS : ∫ χ₁, (∫ χ₂, (W k χ₁ * contCrossPower P X k χ₁ χ₂ * (W k χ₂).transpose) a b) =
          ∑ i : Fin m, ∑ j : Fin m, ∫ χ₁, ∫ χ₂, W k χ₁ a i * contCrossPower P X k χ₁ χ₂ i j * W k χ₂ b j := by
        have hprod_sum : Integrable (fun p : ℝ × ℝ => ∑ i : Fin m, ∑ j : Fin m,
            W k p.1 a i * contCrossPower P X k p.1 p.2 i j * W k p.2 b j) (volume.prod volume) :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt_term i j
        calc ∫ χ₁, (∫ χ₂, (W k χ₁ * contCrossPower P X k χ₁ χ₂ * (W k χ₂).transpose) a b)
            = ∫ χ₁, (∫ χ₂, ∑ i : Fin m, ∑ j : Fin m,
                W k χ₁ a i * contCrossPower P X k χ₁ χ₂ i j * W k χ₂ b j) := by
                simp_rw [hMat_expand]
          _ = ∫ p : ℝ × ℝ, ∑ i : Fin m, ∑ j : Fin m,
                W k p.1 a i * contCrossPower P X k p.1 p.2 i j * W k p.2 b j ∂(volume.prod volume) :=
                (MeasureTheory.integral_prod _ hprod_sum).symm
          _ = ∑ i : Fin m, ∑ j : Fin m, ∫ p : ℝ × ℝ,
                W k p.1 a i * contCrossPower P X k p.1 p.2 i j * W k p.2 b j ∂(volume.prod volume) := by
                rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt_term i j]
                refine Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hInt_term i j
          _ = ∑ i : Fin m, ∑ j : Fin m, ∫ χ₁, ∫ χ₂,
                W k χ₁ a i * contCrossPower P X k χ₁ χ₂ i j * W k χ₂ b j := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                  MeasureTheory.integral_prod _ (hInt_term i j)
      refine ⟨?_, hInt_sum⟩
      rw [hLHS]
      have hRHS : (∫ ω, Z ω a * (starRingEnd ℂ) (Z ω b) ∂P).re =
          ∑ i : Fin m, ∑ j : Fin m,
            (∫ ω, (∫ χ₁, (W k χ₁ a i : ℂ) * X k χ₁ ω i) *
              (starRingEnd ℂ) (∫ χ₂, (W k χ₂ b j : ℂ) * X k χ₂ ω j) ∂P).re := by
        have hfun : (fun ω => Z ω a * (starRingEnd ℂ) (Z ω b)) =
            fun ω => ∑ i : Fin m, ∑ j : Fin m,
              (∫ χ₁, (W k χ₁ a i : ℂ) * X k χ₁ ω i) *
                (starRingEnd ℂ) (∫ χ₂, (W k χ₂ b j : ℂ) * X k χ₂ ω j) := by
          ext ω; simp only [Z, map_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hfun, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hij i j).2,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hij i j).2, Complex.re_sum]
      rw [hRHS]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hij i j).1
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, (hEntry a b).1, (hEntry b a).1]
      have hconj : ∀ ω, Z ω b * (starRingEnd ℂ) (Z ω a) = (starRingEnd ℂ) (Z ω a * (starRingEnd ℂ) (Z ω b)) := by
        intro ω; simp [mul_comm]
      simp_rw [hconj]
      have hc := Complex.conjCLE.integral_comp_comm (μ := P) (fun ω => Z ω a * (starRingEnd ℂ) (Z ω b))
      change (∫ ω, Complex.conjCLE (Z ω a * (starRingEnd ℂ) (Z ω b)) ∂P).re = _
      rw [hc]
      simp
    · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
      have hsum : ∑ a : Fin B, v a * ∑ b : Fin B,
          (∫ χ₁, (∫ χ₂, (W k χ₁ * contCrossPower P X k χ₁ χ₂ * (W k χ₂).transpose) a b)) * v b =
          (∫ ω, (∑ a : Fin B, (v a : ℂ) * Z ω a) *
            (starRingEnd ℂ) (∑ b : Fin B, (v b : ℂ) * Z ω b) ∂P).re := by
        have h1 : ∀ a b : Fin B,
            v a * ((∫ χ₁, (∫ χ₂, (W k χ₁ * contCrossPower P X k χ₁ χ₂ * (W k χ₂).transpose) a b)) * v b) =
            (∫ ω, ((v a : ℂ) * Z ω a) * (starRingEnd ℂ) ((v b : ℂ) * Z ω b) ∂P).re := by
          intro a b
          rw [(hEntry a b).1]
          have hpull : ∀ ω, ((v a : ℂ) * Z ω a) * (starRingEnd ℂ) ((v b : ℂ) * Z ω b) =
              ((v a * v b : ℝ) : ℂ) * (Z ω a * (starRingEnd ℂ) (Z ω b)) := by
            intro ω; simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
          simp_rw [hpull, integral_const_mul, Complex.re_ofReal_mul]
          ring
        have hInt_ab : ∀ a b : Fin B,
            Integrable (fun ω => ((v a : ℂ) * Z ω a) * (starRingEnd ℂ) ((v b : ℂ) * Z ω b)) P := by
          intro a b
          have hpull : (fun ω => ((v a : ℂ) * Z ω a) * (starRingEnd ℂ) ((v b : ℂ) * Z ω b)) =
              fun ω => ((v a * v b : ℝ) : ℂ) * (Z ω a * (starRingEnd ℂ) (Z ω b)) := by
            ext ω; simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
          rw [hpull]
          exact (hEntry a b).2.const_mul _
        have hexp : (fun ω => (∑ a : Fin B, (v a : ℂ) * Z ω a) *
            (starRingEnd ℂ) (∑ b : Fin B, (v b : ℂ) * Z ω b)) =
            fun ω => ∑ a : Fin B, ∑ b : Fin B,
              ((v a : ℂ) * Z ω a) * (starRingEnd ℂ) ((v b : ℂ) * Z ω b) := by
          ext ω; simp only [map_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hexp, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hInt_ab a b,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, integral_finsetSum _ fun b _ => hInt_ab a b, Complex.re_sum]
        exact Finset.sum_congr rfl fun b _ => h1 a b
      rw [hsum]
      have hInt_tot : Integrable (fun ω => (∑ a : Fin B, (v a : ℂ) * Z ω a) *
          (starRingEnd ℂ) (∑ b : Fin B, (v b : ℂ) * Z ω b)) P := by
        have hexp : (fun ω => (∑ a : Fin B, (v a : ℂ) * Z ω a) *
            (starRingEnd ℂ) (∑ b : Fin B, (v b : ℂ) * Z ω b)) =
            fun ω => ∑ a : Fin B, ∑ b : Fin B,
              ((v a * v b : ℝ) : ℂ) * (Z ω a * (starRingEnd ℂ) (Z ω b)) := by
          ext ω; simp only [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, Complex.conj_ofReal,
            Complex.ofReal_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hexp]
        exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hEntry a b).2.const_mul _
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hInt_tot]
      refine integral_nonneg fun ω => ?_
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [Complex.mul_conj]
      simp [Complex.normSq_nonneg]
  refine ⟨?_, fun hX k hk R χ hχ => ?_⟩
  · unfold curvedSkySpec
    refine Matrix.PosSemidef.smul ?_ (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    exact posSemidef_setIntegral_Ioi
      (fun k => k ^ 2 • Matrix.of fun a b =>
        ∫ χ₁, (∫ χ₂, (W k χ₁ * contCrossPower P X k χ₁ χ₂ * (W k χ₂).transpose) a b))
      (fun k hk => (hInnerPSD k hk).smul (sq_nonneg k))
      (fun a b => hK a b)
  · exact (thm4_1_kernel_psd_proved P (fun r ω i => X k (χ r) ω i)
      (fun r i => hX k hk (χ r) (hχ r) i)).2

theorem thm4_1_curved_sky_kernels_proved {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {B : ℕ} (X : ℝ → ℝ → Ω → Fin 5 → ℂ) (q nI nG : ℝ → Fin B → ℝ)
    (hProd : ∀ ℓ, 2 ≤ ℓ → ∀ k > (0 : ℝ), ∀ a b : Fin B, ∀ i j : Fin 5,
      Integrable (fun p : (ℝ × ℝ) × Ω =>
        ((curvedSkyTransfer q nI nG ℓ k p.1.1 a i : ℂ) * X k p.1.1 p.2 i) *
          (starRingEnd ℂ) ((curvedSkyTransfer q nI nG ℓ k p.1.2 b j : ℂ) * X k p.1.2 p.2 j))
        ((volume.prod volume).prod P))
    (hK : ∀ ℓ, 2 ≤ ℓ → ∀ a b : Fin B, IntegrableOn
      (fun k => k ^ 2 * (∫ χ₁, (∫ χ₂,
        (curvedSkyTransfer q nI nG ℓ k χ₁ * contCrossPower P X k χ₁ χ₂ *
          (curvedSkyTransfer q nI nG ℓ k χ₂).transpose) a b)))
      (Set.Ioi (0 : ℝ)) volume) :
    ∀ ℓ, 2 ≤ ℓ →
      (curvedSkySpec (curvedSkyTransfer q nI nG ℓ) (contCrossPower P X)).PosSemidef :=
  fun ℓ hℓ => (thm4_1_continuous_eq38_proved P X (curvedSkyTransfer q nI nG ℓ) (hProd ℓ hℓ) (hK ℓ hℓ)).1

private lemma posDef_of_posSemidef_det_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (hdet : 0 < M.det) : M.PosDef := by
  rw [hM.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  have hnn : ∀ j, 0 ≤ hM.isHermitian.eigenvalues j := hM.eigenvalues_nonneg
  have hprod : ∏ j, hM.isHermitian.eigenvalues j = M.det := hM.isHermitian.det_eq_prod_eigenvalues.symm
  refine lt_of_le_of_ne (hnn i) fun h0 => ?_
  have hprod0 : ∏ j, hM.isHermitian.eigenvalues j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
  linarith

private lemma tidal_quad (khat u v : Fin 3 → ℝ) (dm : ℝ) :
    u ⬝ᵥ ((tidalTensor khat dm) *ᵥ v) =
      ((khat ⬝ᵥ u) * (khat ⬝ᵥ v) - (1 / 3 : ℝ) * (u ⬝ᵥ v)) * dm := by
  simp only [tidalTensor, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

theorem thm4_2a_tatt_continuum_proved {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (C1 C1d C2 : ℝ) (e₁ e₂ : Fin 3 → ℝ) {R : ℕ}
    (δ δm δg : Fin R → Ω → ℝ) (s : Fin R → Ω → Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ r ω, (s r ω).IsSymm) (htr : ∀ r ω, (s r ω).trace = 0)
    (hδm : ∀ r, MemLp (fun ω => (δm r ω : ℂ)) 2 P)
    (hδg : ∀ r, MemLp (fun ω => (δg r ω : ℂ)) 2 P)
    (hγE : ∀ r, MemLp (fun ω => (skyProjE e₁ e₂ (tattTensor C1 C1d C2 (δ r ω) (s r ω)) : ℂ)) 2 P)
    (hγB : ∀ r, MemLp (fun ω => (skyProjB e₁ e₂ (tattTensor C1 C1d C2 (δ r ω) (s r ω)) : ℂ)) 2 P) :
    let δmC : Fin R → Ω → ℂ := fun r ω => (δm r ω : ℂ)
    let δgC : Fin R → Ω → ℂ := fun r ω => (δg r ω : ℂ)
    let γE : Fin R → Ω → ℂ := fun r ω => (skyProjE e₁ e₂ (tattTensor C1 C1d C2 (δ r ω) (s r ω)) : ℂ)
    let γB : Fin R → Ω → ℂ := fun r ω => (skyProjB e₁ e₂ (tattTensor C1 C1d C2 (δ r ω) (s r ω)) : ℂ)
    (∀ r ω, (tattTensor C1 C1d C2 (δ r ω) (s r ω)).IsSymm ∧
      (tattTensor C1 C1d C2 (δ r ω) (s r ω)).trace = 0) ∧
    ((blockKernel P (fun r ω => ![δmC r ω, γE r ω, δgC r ω])).map Complex.re).PosSemidef ∧
    ((blockKernel P (fun r ω => ![γB r ω])).map Complex.re).PosSemidef ∧
    (∀ (r : Fin R) (khat : Fin 3 → ℝ),
      C1d = 0 → C2 = 0 →
      e₁ ⬝ᵥ e₁ = 1 → e₂ ⬝ᵥ e₂ = 1 → e₁ ⬝ᵥ e₂ = 0 → khat ⬝ᵥ e₂ = 0 →
      (∀ ω, s r ω = tidalTensor khat (δm r ω)) →
      let ceff : ℝ := C1 * (khat ⬝ᵥ e₁) ^ 2 / 2
      let Pdd : ℝ := (∫ ω, δmC r ω * (starRingEnd ℂ) (δmC r ω) ∂P).re
      let Meq2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
        (∫ ω, (![δmC r ω, γE r ω] i) * (starRingEnd ℂ) (![δmC r ω, γE r ω] j) ∂P).re
      (∀ ω, γE r ω = (ceff : ℂ) * δmC r ω) ∧ (∀ ω, γB r ω = 0) ∧
      Meq2 = nlaBlock Pdd ceff ∧ Meq2.det = 0 ∧
      (0 < Pdd → Meq2.rank = 1) ∧ (Pdd = 0 → Meq2.rank = 0) ∧
      (∫ ω, γB r ω * (starRingEnd ℂ) (γB r ω) ∂P).re = 0) ∧
    (∀ r : Fin R,
      let Meq : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
        (∫ ω, (![δmC r ω, γE r ω, δgC r ω] i) * (starRingEnd ℂ) (![δmC r ω, γE r ω, δgC r ω] j) ∂P).re
      0 < Meq.det → Meq.PosDef) := by
  intro δmC δgC γE γB
  have hJointPSD : ((blockKernel P (fun r ω => ![δmC r ω, γE r ω, δgC r ω])).map Complex.re).PosSemidef := by
    refine (thm4_1_kernel_psd_proved P (fun r ω => ![δmC r ω, γE r ω, δgC r ω]) fun r i => ?_).2
    fin_cases i
    · exact hδm r
    · exact hγE r
    · exact hδg r
  refine ⟨fun r ω => ⟨?_, ?_⟩, hJointPSD, ?_, ?_, ?_⟩
  · unfold tattTensor
    have hs2 : (s r ω * s r ω).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, (hs r ω).eq]
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, (hs r ω).eq, hs2.eq]
  · unfold tattTensor
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, htr r ω, mul_zero, add_zero]
    ring
  · refine (thm4_1_kernel_psd_proved P (fun r ω => ![γB r ω]) fun r i => ?_).2
    fin_cases i; exact hγB r
  · intro r khat hC1d hC2 he11 he22 he12 hk2 htid ceff Pdd Meq2
    have hlin : ∀ ω, γE r ω = (ceff : ℂ) * δmC r ω := by
      intro ω
      change (skyProjE e₁ e₂ (tattTensor C1 C1d C2 (δ r ω) (s r ω)) : ℂ) =
        (ceff : ℂ) * (δm r ω : ℂ)
      rw [← Complex.ofReal_mul]
      congr 1
      rw [htid ω, hC1d, hC2]
      simp only [tattTensor, zero_mul, zero_smul, add_zero, skyProjE,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ceff]
      rw [tidal_quad, tidal_quad, he11, he22, hk2]
      ring
    have hB0 : ∀ ω, γB r ω = 0 := by
      intro ω
      change (skyProjB e₁ e₂ (tattTensor C1 C1d C2 (δ r ω) (s r ω)) : ℂ) = 0
      rw [Complex.ofReal_eq_zero, htid ω, hC1d, hC2]
      simp only [tattTensor, zero_mul, zero_smul, add_zero, skyProjB,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [tidal_quad, he12, hk2]
      ring
    have hMeq2 : Meq2 = nlaBlock Pdd ceff := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Meq2, Matrix.of_apply, nlaBlock, hlin]
      · rfl
      · change (∫ ω, δmC r ω * (starRingEnd ℂ) ((ceff : ℂ) * δmC r ω) ∂P).re = ceff * Pdd
        have h1 : (fun ω => δmC r ω * (starRingEnd ℂ) ((ceff : ℂ) * δmC r ω)) =
            fun ω => (ceff : ℂ) * (δmC r ω * (starRingEnd ℂ) (δmC r ω)) := by
          ext ω; simp only [map_mul, Complex.conj_ofReal]; ring
        rw [h1, integral_const_mul, Complex.re_ofReal_mul]
      · change (∫ ω, ((ceff : ℂ) * δmC r ω) * (starRingEnd ℂ) (δmC r ω) ∂P).re = ceff * Pdd
        have h1 : (fun ω => ((ceff : ℂ) * δmC r ω) * (starRingEnd ℂ) (δmC r ω)) =
            fun ω => (ceff : ℂ) * (δmC r ω * (starRingEnd ℂ) (δmC r ω)) := by
          ext ω; ring
        rw [h1, integral_const_mul, Complex.re_ofReal_mul]
      · change (∫ ω, ((ceff : ℂ) * δmC r ω) * (starRingEnd ℂ) ((ceff : ℂ) * δmC r ω) ∂P).re = ceff ^ 2 * Pdd
        have h1 : (fun ω => ((ceff : ℂ) * δmC r ω) * (starRingEnd ℂ) ((ceff : ℂ) * δmC r ω)) =
            fun ω => ((ceff ^ 2 : ℝ) : ℂ) * (δmC r ω * (starRingEnd ℂ) (δmC r ω)) := by
          ext ω; simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_pow]; ring
        rw [h1, integral_const_mul, Complex.re_ofReal_mul]
    refine ⟨hlin, hB0, hMeq2, ?_, ?_, ?_, ?_⟩
    · rw [hMeq2]; exact (thm4_2a_nla_proved Pdd ceff).1
    · intro hPpos
      rw [hMeq2]
      have hfac : nlaBlock Pdd ceff =
          Matrix.of (fun i (_ : Fin 1) => (![1, ceff] : Fin 2 → ℝ) i) *
          Matrix.of (fun (_ : Fin 1) j => (![Pdd, ceff * Pdd] : Fin 2 → ℝ) j) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nlaBlock, Matrix.mul_apply]
        ring
      have hle : (nlaBlock Pdd ceff).rank ≤ 1 := by
        rw [hfac]
        exact le_trans (Matrix.rank_mul_le_left _ _) (by simpa using Matrix.rank_le_width (Matrix.of (fun i (_ : Fin 1) => (![1, ceff] : Fin 2 → ℝ) i)))
      have hne0 : (nlaBlock Pdd ceff).rank ≠ 0 := by
        intro hr0
        have hzero : nlaBlock Pdd ceff = 0 := by
          have hker : LinearMap.range (nlaBlock Pdd ceff).mulVecLin = ⊥ := by
            rw [← Submodule.finrank_eq_zero]; exact hr0
          ext i j
          have hmem : (nlaBlock Pdd ceff).mulVecLin (Pi.single j 1) = 0 := by
            have : (nlaBlock Pdd ceff).mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) :=
              hker ▸ LinearMap.mem_range_self _ _
            simpa using this
          have := congrFun hmem i
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this
        have h00 : nlaBlock Pdd ceff 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
          congrFun (congrFun hzero 0) 0
        simp [nlaBlock] at h00; linarith
      omega
    · intro hP0
      rw [hMeq2]
      have hzero : nlaBlock Pdd ceff = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nlaBlock, hP0]
      rw [hzero]; simp
    · simp [hB0]
  · intro r Meq hdet
    have hMeqPSD : Meq.PosSemidef := by
      have hsub : Meq = ((blockKernel P (fun r0 ω => ![δmC r0 ω, γE r0 ω, δgC r0 ω])).map Complex.re).submatrix
          (fun i : Fin 3 => (r, i)) (fun j : Fin 3 => (r, j)) := by
        ext i j; rfl
      rw [hsub]
      exact hJointPSD.submatrix (fun i : Fin 3 => (r, i))
    exact posDef_of_posSemidef_det_pos hMeqPSD hdet

theorem thm4_2b_continuum_kblock_proved {B m : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    (blk : K → Matrix (Fin m) (Fin m) ℝ) (hblk : ∀ c, (blk c).PosSemidef)
    (assign : ℝ × ℝ → K) (W : ℝ → ℝ → Matrix (Fin B) (Fin m) ℝ)
    (hW : ∀ k > (0 : ℝ), ∀ c : K, ∀ a : Fin B, ∀ i : Fin m,
      Integrable (fun χ => if assign (k, χ) = c then W k χ a i else 0) volume)
    (hK : ∀ a b : Fin B, IntegrableOn
      (fun k => k ^ 2 * (∫ χ₁, (∫ χ₂,
        (W k χ₁ * (if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0) *
          (W k χ₂).transpose) a b)))
      (Set.Ioi (0 : ℝ)) volume) :
    RadialPSD (fun k χ₁ χ₂ =>
      if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0) ∧
    (curvedSkySpec W (fun k χ₁ χ₂ =>
      if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0)).PosSemidef := by
  have hRad : RadialPSD (fun k χ₁ χ₂ =>
      if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0) := by
    intro k _ R χ _
    let E : K → Matrix (Fin R × Fin m) (Fin m) ℝ := fun c =>
      Matrix.of fun p j => if assign (k, χ p.1) = c ∧ p.2 = j then 1 else 0
    have hMat : (Matrix.of fun p q : Fin R × Fin m =>
        (if assign (k, χ p.1) = assign (k, χ q.1) then blk (assign (k, χ p.1)) else 0) p.2 q.2) =
        ∑ c : K, E c * blk c * (E c).transpose := by
      ext p q
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, E]
      rw [Finset.sum_eq_single (assign (k, χ p.1))]
      · by_cases heq : assign (k, χ p.1) = assign (k, χ q.1)
        · simp [heq]
        · have hne : ¬ (assign (k, χ q.1) = assign (k, χ p.1)) := fun h => heq h.symm
          simp [heq, hne]
      · intro c _ hc
        have : ¬ (assign (k, χ p.1) = c) := fun h => hc h.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hMat]
    have hsum : ∀ s : Finset K, (∑ c ∈ s, E c * blk c * (E c).transpose).PosSemidef := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | @insert c s hc ih =>
        rw [Finset.sum_insert hc]
        exact ((hblk c).mul_mul_conjTranspose_same (E c)).add ih
    exact hsum Finset.univ
  refine ⟨hRad, ?_⟩
  have hInnerPSD : ∀ k > (0 : ℝ),
      (Matrix.of fun a b : Fin B =>
        ∫ χ₁, (∫ χ₂,
          (W k χ₁ * (if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0) *
            (W k χ₂).transpose) a b)).PosSemidef := by
    intro k hk
    let A : K → Matrix (Fin B) (Fin m) ℝ := fun c =>
      Matrix.of fun a i => ∫ χ, if assign (k, χ) = c then W k χ a i else 0
    have hEq : (Matrix.of fun a b : Fin B =>
        ∫ χ₁, (∫ χ₂,
          (W k χ₁ * (if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0) *
            (W k χ₂).transpose) a b)) =
        ∑ c : K, A c * blk c * (A c).transpose := by
      ext a b
      simp only [Matrix.of_apply, Matrix.sum_apply]
      have hpoint : ∀ χ₁ χ₂,
          (W k χ₁ * (if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0) *
            (W k χ₂).transpose) a b =
          ∑ c : K, ∑ i : Fin m, ∑ j : Fin m,
            (if assign (k, χ₁) = c then W k χ₁ a i else 0) * blk c i j *
              (if assign (k, χ₂) = c then W k χ₂ b j else 0) := by
        intro χ₁ χ₂
        rw [Finset.sum_eq_single (assign (k, χ₁))]
        · by_cases heq : assign (k, χ₁) = assign (k, χ₂)
          · simp only [heq, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
          · have hne : ¬ (assign (k, χ₂) = assign (k, χ₁)) := fun h => heq h.symm
            simp [heq, hne]
        · intro c _ hc
          have : ¬ (assign (k, χ₁) = c) := fun h => hc h.symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpoint]
      have hInt2 : ∀ χ₁, ∀ c : K, ∀ i j : Fin m,
          Integrable (fun χ₂ => (if assign (k, χ₁) = c then W k χ₁ a i else 0) * blk c i j *
            (if assign (k, χ₂) = c then W k χ₂ b j else 0)) volume :=
        fun χ₁ c i j => (hW k hk c b j).const_mul _
      have hstep2 : ∀ χ₁,
          ∫ χ₂, (∑ c : K, ∑ i : Fin m, ∑ j : Fin m,
            (if assign (k, χ₁) = c then W k χ₁ a i else 0) * blk c i j *
              (if assign (k, χ₂) = c then W k χ₂ b j else 0)) =
          ∑ c : K, ∑ i : Fin m, ∑ j : Fin m,
            (if assign (k, χ₁) = c then W k χ₁ a i else 0) * (blk c i j * A c b j) := by
        intro χ₁
        rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => hInt2 χ₁ c i j]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt2 χ₁ c i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hInt2 χ₁ c i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]; simp only [A, Matrix.of_apply]; ring
      simp_rw [hstep2]
      have hInt1 : ∀ c : K, ∀ i j : Fin m,
          Integrable (fun χ₁ => (if assign (k, χ₁) = c then W k χ₁ a i else 0) *
            (blk c i j * A c b j)) volume :=
        fun c i j => (hW k hk c a i).mul_const _
      rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => hInt1 c i j]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt1 c i j]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hInt1 c i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const]; simp only [A, Matrix.of_apply]; ring
    rw [hEq]
    have hsum_psd : ∀ s : Finset K, (∑ c ∈ s, A c * blk c * (A c).transpose).PosSemidef := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | @insert c s hc ih =>
        rw [Finset.sum_insert hc]
        have hc_psd : (A c * blk c * (A c).transpose).PosSemidef := by
          have := (hblk c).mul_mul_conjTranspose_same (A c)
          rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
        exact hc_psd.add ih
    exact hsum_psd Finset.univ
  unfold curvedSkySpec
  refine Matrix.PosSemidef.smul ?_ (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
  exact posSemidef_setIntegral_Ioi
    (fun k => k ^ 2 • Matrix.of fun a b =>
      ∫ χ₁, (∫ χ₂,
        (W k χ₁ * (if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0) *
          (W k χ₂).transpose) a b))
    (fun k hk => (hInnerPSD k hk).smul (sq_nonneg k))
    (fun a b => hK a b)

/-! ### Gaussian-SDP Continuity, Measurability, and Eq. (3.9) Calibration Bridge -/

private lemma chi2_2x2_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Type*} [Fintype K] (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) :
    0 ≤ chi2_2x2 wobs wGG wGI wII wIIB A := by
  obtain ⟨β0, γ0, g0, h0⟩ := thm2_1_slater_proved (K := K) A hA
  have hfeas0 : Feasible2 A β0 γ0 g0 := fun b => ⟨(h0 b).1.posSemidef, (h0 b).2.le⟩
  refine le_csInf ⟨_, β0, γ0, g0, hfeas0, rfl⟩ ?_
  rintro _ ⟨_, _, _, _, rfl⟩
  exact sq_nonneg _

private lemma sqrt_chi2_2x2_lip {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Type*} [Fintype K] (wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A)
    (w₁ w₂ : V) :
    Real.sqrt (chi2_2x2 w₁ wGG wGI wII wIIB A) - ‖w₁ - w₂‖ ≤
      Real.sqrt (chi2_2x2 w₂ wGG wGI wII wIIB A) := by
  have hbdd₁ : BddBelow {x | ∃ β γ g : K → ℝ, Feasible2 A β γ g ∧
      x = ‖w₁ - A • wGG - pred2 wGI wII wIIB β γ g‖ ^ 2} :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨β0, γ0, g0, h0⟩ := thm2_1_slater_proved (K := K) A hA
  have hfeas0 : Feasible2 A β0 γ0 g0 := fun b => ⟨(h0 b).1.posSemidef, (h0 b).2.le⟩
  have hne₂ : {x | ∃ β γ g : K → ℝ, Feasible2 A β γ g ∧
      x = ‖w₂ - A • wGG - pred2 wGI wII wIIB β γ g‖ ^ 2}.Nonempty :=
    ⟨_, β0, γ0, g0, hfeas0, rfl⟩
  by_cases hneg : Real.sqrt (chi2_2x2 w₁ wGG wGI wII wIIB A) - ‖w₁ - w₂‖ ≤ 0
  · exact le_trans hneg (Real.sqrt_nonneg _)
  · push Not at hneg
    rw [Real.le_sqrt hneg.le (chi2_2x2_nonneg w₂ wGG wGI wII wIIB A hA)]
    refine le_csInf hne₂ ?_
    rintro _ ⟨β, γ, g, hfeas, rfl⟩
    have hle1 : chi2_2x2 w₁ wGG wGI wII wIIB A ≤ ‖w₁ - A • wGG - pred2 wGI wII wIIB β γ g‖ ^ 2 :=
      csInf_le hbdd₁ ⟨β, γ, g, hfeas, rfl⟩
    have hsqrt1 : Real.sqrt (chi2_2x2 w₁ wGG wGI wII wIIB A) ≤
        ‖w₁ - A • wGG - pred2 wGI wII wIIB β γ g‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hle1
    have htri : ‖w₁ - A • wGG - pred2 wGI wII wIIB β γ g‖ ≤
        ‖w₁ - w₂‖ + ‖w₂ - A • wGG - pred2 wGI wII wIIB β γ g‖ := by
      have : w₁ - A • wGG - pred2 wGI wII wIIB β γ g =
          (w₁ - w₂) + (w₂ - A • wGG - pred2 wGI wII wIIB β γ g) := by abel
      rw [this]; exact norm_add_le _ _
    have hdiff : Real.sqrt (chi2_2x2 w₁ wGG wGI wII wIIB A) - ‖w₁ - w₂‖ ≤
        ‖w₂ - A • wGG - pred2 wGI wII wIIB β γ g‖ := by linarith
    nlinarith [norm_nonneg (w₂ - A • wGG - pred2 wGI wII wIIB β γ g)]

private lemma continuous_chi2_2x2_of_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Type*} [Fintype K] (wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) :
    Continuous (fun wobs => chi2_2x2 wobs wGG wGI wII wIIB A) := by
  have hlip : LipschitzWith 1 (fun wobs => Real.sqrt (chi2_2x2 wobs wGG wGI wII wIIB A)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
    rw [abs_le]
    have h1 := sqrt_chi2_2x2_lip wGG wGI wII wIIB A hA w₁ w₂
    have h2 := sqrt_chi2_2x2_lip wGG wGI wII wIIB A hA w₂ w₁
    rw [norm_sub_rev] at h2
    exact ⟨by linarith, by linarith⟩
  have hsq : (fun wobs => chi2_2x2 wobs wGG wGI wII wIIB A) =
      fun wobs => (Real.sqrt (chi2_2x2 wobs wGG wGI wII wIIB A)) ^ 2 := by
    ext wobs; exact (Real.sq_sqrt (chi2_2x2_nonneg wobs wGG wGI wII wIIB A hA)).symm
  rw [hsq]
  exact hlip.continuous.pow 2

private lemma continuous_sInf_chi2_2x2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Type*} [Fintype K] (wGG : V) (wGI wII wIIB : K → V)
    (I : Set ℝ) (hIne : I.Nonempty) (hIpos : ∀ A ∈ I, 0 < A) :
    Continuous (fun wobs => sInf (chi2_2x2 wobs wGG wGI wII wIIB '' I)) := by
  have hnn : ∀ wobs, 0 ≤ sInf (chi2_2x2 wobs wGG wGI wII wIIB '' I) := fun wobs =>
    le_csInf (hIne.image _) (by rintro _ ⟨A, hA, rfl⟩; exact chi2_2x2_nonneg wobs wGG wGI wII wIIB A (hIpos A hA))
  have hstep : ∀ w₁ w₂,
      Real.sqrt (sInf (chi2_2x2 w₁ wGG wGI wII wIIB '' I)) - ‖w₁ - w₂‖ ≤
        Real.sqrt (sInf (chi2_2x2 w₂ wGG wGI wII wIIB '' I)) := by
    intro w₁ w₂
    by_cases hneg : Real.sqrt (sInf (chi2_2x2 w₁ wGG wGI wII wIIB '' I)) - ‖w₁ - w₂‖ ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [Real.le_sqrt hneg.le (hnn w₂)]
      refine le_csInf (hIne.image _) ?_
      rintro _ ⟨A, hA, rfl⟩
      have hbdd₁ : BddBelow (chi2_2x2 w₁ wGG wGI wII wIIB '' I) :=
        ⟨0, by rintro _ ⟨A', hA', rfl⟩; exact chi2_2x2_nonneg w₁ wGG wGI wII wIIB A' (hIpos A' hA')⟩
      have hleA : Real.sqrt (sInf (chi2_2x2 w₁ wGG wGI wII wIIB '' I)) ≤
          Real.sqrt (chi2_2x2 w₁ wGG wGI wII wIIB A) :=
        Real.sqrt_le_sqrt (csInf_le hbdd₁ ⟨A, hA, rfl⟩)
      have hlipA := sqrt_chi2_2x2_lip wGG wGI wII wIIB A (hIpos A hA) w₁ w₂
      have hdiff : Real.sqrt (sInf (chi2_2x2 w₁ wGG wGI wII wIIB '' I)) - ‖w₁ - w₂‖ ≤
          Real.sqrt (chi2_2x2 w₂ wGG wGI wII wIIB A) := by linarith
      have := mul_self_le_mul_self hneg.le hdiff
      rw [Real.mul_self_sqrt (chi2_2x2_nonneg w₂ wGG wGI wII wIIB A (hIpos A hA))] at this
      simpa [sq] using this
  have hlip : LipschitzWith 1 (fun wobs => Real.sqrt (sInf (chi2_2x2 wobs wGG wGI wII wIIB '' I))) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
    rw [abs_le]
    have h1 := hstep w₁ w₂
    have h2 := hstep w₂ w₁
    rw [norm_sub_rev] at h2
    exact ⟨by linarith, by linarith⟩
  have hsq : (fun wobs => sInf (chi2_2x2 wobs wGG wGI wII wIIB '' I)) =
      fun wobs => (Real.sqrt (sInf (chi2_2x2 wobs wGG wGI wII wIIB '' I))) ^ 2 := by
    ext wobs; exact (Real.sq_sqrt (hnn wobs)).symm
  rw [hsq]
  exact hlip.continuous.pow 2

open scoped MatrixOrder in
private lemma continuous_deltaChi2_3x3_aux {D : ℕ} {K : Type*} [Fintype K]
    (Sig : Matrix (Fin D) (Fin D) ℝ) (hSig : Sig.PosDef)
    (pred : Blocks3 K →ₗ[ℝ] (Fin D → ℝ))
    (I : Set ℝ) (hIne : I.Nonempty) (hIpos : ∀ A ∈ I, 0 < A) (A0 : ℝ) (hA0 : 0 < A0) :
    Continuous (deltaChi2_3x3 Sig pred I A0) := by
  have hinv_psd := hSig.inv.posSemidef
  obtain ⟨R, hR, -, hR2⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hinv_psd.isHermitian
      (QuasispectrumRestricts.nnreal_of_nonneg hinv_psd.nonneg)
  have hRs : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hR.star_eq
  have hR2' : R * R = Sig⁻¹ := hR2
  have hq : ∀ r : Fin D → ℝ,
      qform Sig r = ‖Matrix.toEuclideanLin R (WithLp.toLp 2 r)‖ ^ 2 := fun r => by
    have hinner : ‖Matrix.toEuclideanLin R (WithLp.toLp 2 r)‖ ^ 2 =
        ⟪Matrix.toEuclideanLin R (WithLp.toLp 2 r), Matrix.toEuclideanLin R (WithLp.toLp 2 r)⟫ :=
      (real_inner_self_eq_norm_sq _).symm
    rw [hinner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, qform]
    calc r ⬝ᵥ (Sig⁻¹ *ᵥ r)
        = r ⬝ᵥ ((R * R) *ᵥ r) := by rw [hR2']
      _ = r ⬝ᵥ (R *ᵥ (R *ᵥ r)) := by rw [Matrix.mulVec_mulVec]
      _ = (r ᵥ* R) ⬝ᵥ (R *ᵥ r) := by rw [Matrix.dotProduct_mulVec]
      _ = (r ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ r) := by rw [hRs]
      _ = (R *ᵥ r) ⬝ᵥ (R *ᵥ r) := by rw [Matrix.vecMul_transpose]
  -- Define L := ‖toLinearMap R‖_op via ContinuousLinearMap
  let Rclm : (Fin D → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    LinearMap.toContinuousLinearMap
      ((Matrix.toEuclideanLin R).comp (WithLp.linearEquiv 2 ℝ (Fin D → ℝ)).symm.toLinearMap)
  have hqR : ∀ r : Fin D → ℝ, qform Sig r = ‖Rclm r‖ ^ 2 := fun r => hq r
  have hnnA : ∀ A > (0 : ℝ), ∀ y : Fin D → ℝ, 0 ≤ chi2Prof Sig y pred A := by
    intro A hA y
    obtain ⟨M0, g0, h0⟩ := thm3_1_slater_proved (K := K) A hA
    have hfeas0 : Feasible3 A M0 g0 := fun b => ⟨(h0 b).1.posSemidef, (h0 b).2.1, (h0 b).2.2.le⟩
    refine le_csInf ⟨_, M0, g0, hfeas0, rfl⟩ ?_
    rintro _ ⟨_, _, _, rfl⟩
    rw [hqR]; exact sq_nonneg _
  have hlipA : ∀ A > (0 : ℝ), ∀ y₁ y₂ : Fin D → ℝ,
      Real.sqrt (chi2Prof Sig y₁ pred A) - ‖Rclm (y₁ - y₂)‖ ≤
        Real.sqrt (chi2Prof Sig y₂ pred A) := by
    intro A hA y₁ y₂
    obtain ⟨M0, g0, h0⟩ := thm3_1_slater_proved (K := K) A hA
    have hfeas0 : Feasible3 A M0 g0 := fun b => ⟨(h0 b).1.posSemidef, (h0 b).2.1, (h0 b).2.2.le⟩
    have hbdd₁ : BddBelow {x | ∃ M g, Feasible3 A M g ∧ x = qform Sig (y₁ - pred (M, g))} :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; rw [hqR]; exact sq_nonneg _⟩
    by_cases hneg : Real.sqrt (chi2Prof Sig y₁ pred A) - ‖Rclm (y₁ - y₂)‖ ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [Real.le_sqrt hneg.le (hnnA A hA y₂)]
      refine le_csInf ⟨_, M0, g0, hfeas0, rfl⟩ ?_
      rintro _ ⟨M, g, hfeas, rfl⟩
      have hle1 : chi2Prof Sig y₁ pred A ≤ ‖Rclm (y₁ - pred (M, g))‖ ^ 2 := by
        rw [← hqR]; exact csInf_le hbdd₁ ⟨M, g, hfeas, rfl⟩
      have hsqrt1 : Real.sqrt (chi2Prof Sig y₁ pred A) ≤ ‖Rclm (y₁ - pred (M, g))‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hle1
      have htri : ‖Rclm (y₁ - pred (M, g))‖ ≤ ‖Rclm (y₁ - y₂)‖ + ‖Rclm (y₂ - pred (M, g))‖ := by
        have : Rclm (y₁ - pred (M, g)) = Rclm (y₁ - y₂) + Rclm (y₂ - pred (M, g)) := by
          rw [← map_add]; congr 1; abel
        rw [this]; exact norm_add_le _ _
      rw [hqR]
      have hdiff : Real.sqrt (chi2Prof Sig y₁ pred A) - ‖Rclm (y₁ - y₂)‖ ≤
          ‖Rclm (y₂ - pred (M, g))‖ := by linarith
      nlinarith [norm_nonneg (Rclm (y₂ - pred (M, g)))]
  have hcontA : ∀ A > (0 : ℝ), Continuous (fun y => chi2Prof Sig y pred A) := by
    intro A hA
    have hlip : LipschitzWith ‖Rclm‖₊ (fun y => Real.sqrt (chi2Prof Sig y pred A)) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro y₁ y₂
      simp only [coe_nnnorm, dist_eq_norm, Real.norm_eq_abs]
      rw [abs_le]
      have h1 := hlipA A hA y₁ y₂
      have h2 := hlipA A hA y₂ y₁
      have hR1 : ‖Rclm (y₁ - y₂)‖ ≤ ‖Rclm‖ * ‖y₁ - y₂‖ := Rclm.le_opNorm (y₁ - y₂)
      have hR2 : ‖Rclm (y₂ - y₁)‖ ≤ ‖Rclm‖ * ‖y₁ - y₂‖ := by
        rw [norm_sub_rev y₁ y₂]; exact Rclm.le_opNorm (y₂ - y₁)
      exact ⟨by linarith, by linarith⟩
    have hsq : (fun y => chi2Prof Sig y pred A) = fun y => (Real.sqrt (chi2Prof Sig y pred A)) ^ 2 := by
      ext y; exact (Real.sq_sqrt (hnnA A hA y)).symm
    rw [hsq]; exact hlip.continuous.pow 2
  have hcontInf : Continuous (fun y => sInf (chi2Prof Sig y pred '' I)) := by
    have hnnI : ∀ y, 0 ≤ sInf (chi2Prof Sig y pred '' I) := fun y =>
      le_csInf (hIne.image _) (by rintro _ ⟨A, hA, rfl⟩; exact hnnA A (hIpos A hA) y)
    have hstep : ∀ y₁ y₂,
        Real.sqrt (sInf (chi2Prof Sig y₁ pred '' I)) - ‖Rclm (y₁ - y₂)‖ ≤
          Real.sqrt (sInf (chi2Prof Sig y₂ pred '' I)) := by
      intro y₁ y₂
      by_cases hneg : Real.sqrt (sInf (chi2Prof Sig y₁ pred '' I)) - ‖Rclm (y₁ - y₂)‖ ≤ 0
      · exact le_trans hneg (Real.sqrt_nonneg _)
      · push Not at hneg
        rw [Real.le_sqrt hneg.le (hnnI y₂)]
        refine le_csInf (hIne.image _) ?_
        rintro _ ⟨A, hA, rfl⟩
        have hbdd₁ : BddBelow (chi2Prof Sig y₁ pred '' I) :=
          ⟨0, by rintro _ ⟨A', hA', rfl⟩; exact hnnA A' (hIpos A' hA') y₁⟩
        have hleA : Real.sqrt (sInf (chi2Prof Sig y₁ pred '' I)) ≤
            Real.sqrt (chi2Prof Sig y₁ pred A) :=
          Real.sqrt_le_sqrt (csInf_le hbdd₁ ⟨A, hA, rfl⟩)
        have hlip1 := hlipA A (hIpos A hA) y₁ y₂
        have hdiff : Real.sqrt (sInf (chi2Prof Sig y₁ pred '' I)) - ‖Rclm (y₁ - y₂)‖ ≤
            Real.sqrt (chi2Prof Sig y₂ pred A) := by linarith
        have := mul_self_le_mul_self hneg.le hdiff
        rw [Real.mul_self_sqrt (hnnA A (hIpos A hA) y₂)] at this
        simpa [sq] using this
    have hlip : LipschitzWith ‖Rclm‖₊ (fun y => Real.sqrt (sInf (chi2Prof Sig y pred '' I))) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro y₁ y₂
      simp only [coe_nnnorm, dist_eq_norm, Real.norm_eq_abs]
      rw [abs_le]
      have h1 := hstep y₁ y₂
      have h2 := hstep y₂ y₁
      have hR1 : ‖Rclm (y₁ - y₂)‖ ≤ ‖Rclm‖ * ‖y₁ - y₂‖ := Rclm.le_opNorm (y₁ - y₂)
      have hR2 : ‖Rclm (y₂ - y₁)‖ ≤ ‖Rclm‖ * ‖y₁ - y₂‖ := by
        rw [norm_sub_rev y₁ y₂]; exact Rclm.le_opNorm (y₂ - y₁)
      exact ⟨by linarith, by linarith⟩
    have hsq : (fun y => sInf (chi2Prof Sig y pred '' I)) =
        fun y => (Real.sqrt (sInf (chi2Prof Sig y pred '' I))) ^ 2 := by
      ext y; exact (Real.sq_sqrt (hnnI y)).symm
    rw [hsq]; exact hlip.continuous.pow 2
  exact (hcontA A0 hA0).sub hcontInf

theorem thm4_3_gaussian_sdp_calibration_proved {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D N : ℕ} {K : Type*} [Fintype K]
    (y0 : EuclideanSpace ℝ (Fin D)) (L : Matrix (Fin D) (Fin D) ℝ)
    (z : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin D))
    (hzm : ∀ m, Measurable (z m)) (hind : iIndepFun z P)
    (hid : ∀ m, IdentDistrib (z m) (z 0) P P)
    (I : Set ℝ) (hIne : I.Nonempty) (hIpos : ∀ A ∈ I, 0 < A) (A0 : ℝ) (hA0 : 0 < A0)
    (wGG : EuclideanSpace ℝ (Fin D)) (wGI wII wIIB : K → EuclideanSpace ℝ (Fin D))
    (Sig : Matrix (Fin D) (Fin D) ℝ) (hSig : Sig.PosDef)
    (pred : Blocks3 K →ₗ[ℝ] (Fin D → ℝ)) (α : ℝ) :
    Continuous (deltaChi2_2x2 wGG wGI wII wIIB I A0) ∧
    Continuous (deltaChi2_3x3 Sig pred I A0) ∧
    (A0 ∈ I → (∀ wobs, 0 ≤ deltaChi2_2x2 wGG wGI wII wIIB I A0 wobs) ∧
      (∀ y, 0 ≤ deltaChi2_3x3 Sig pred I A0 y)) ∧
    P {ω | pcal (fun m => deltaChi2_2x2 wGG wGI wII wIIB I A0
      (y0 + Matrix.toEuclideanLin L (z m ω))) ≤ α} ≤ ENNReal.ofReal α ∧
    P {ω | pcal (fun m => deltaChi2_3x3 Sig pred I A0
      (fun i => (y0 + Matrix.toEuclideanLin L (z m ω)) i)) ≤ α} ≤ ENNReal.ofReal α := by
  have hc2 : Continuous (deltaChi2_2x2 wGG wGI wII wIIB I A0) :=
    (continuous_chi2_2x2_of_pos wGG wGI wII wIIB A0 hA0).sub
      (continuous_sInf_chi2_2x2 wGG wGI wII wIIB I hIne hIpos)
  have hc3 : Continuous (deltaChi2_3x3 Sig pred I A0) :=
    continuous_deltaChi2_3x3_aux Sig hSig pred I hIne hIpos A0 hA0
  have haff : Continuous (fun v : EuclideanSpace ℝ (Fin D) => y0 + Matrix.toEuclideanLin L v) :=
    continuous_const.add (Matrix.toEuclideanLin L).continuous_of_finiteDimensional
  have hcomp2_cont : Continuous (fun v : EuclideanSpace ℝ (Fin D) =>
      deltaChi2_2x2 wGG wGI wII wIIB I A0 (y0 + Matrix.toEuclideanLin L v)) :=
    hc2.comp haff
  have hcomp3_cont : Continuous (fun v : EuclideanSpace ℝ (Fin D) =>
      deltaChi2_3x3 Sig pred I A0 (fun i => (y0 + Matrix.toEuclideanLin L v) i)) := by
    have hofLp : Continuous (fun v : EuclideanSpace ℝ (Fin D) => (fun i => v i)) :=
      continuous_pi fun i => EuclideanSpace.proj i |>.continuous
    exact hc3.comp (hofLp.comp haff)
  refine ⟨hc2, hc3, ?_, ?_, ?_⟩
  · intro hA0I
    refine ⟨fun wobs => ?_, fun y => ?_⟩
    · refine sub_nonneg.mpr (csInf_le ⟨0, ?_⟩ ⟨A0, hA0I, rfl⟩)
      rintro _ ⟨A, _, rfl⟩
      exact Real.sInf_nonneg fun _ ⟨_, _, _, _, hx⟩ => hx ▸ sq_nonneg _
    · refine sub_nonneg.mpr (csInf_le ⟨0, ?_⟩ ⟨A0, hA0I, rfl⟩)
      rintro _ ⟨A, _, rfl⟩
      refine Real.sInf_nonneg fun _ ⟨_, _, _, hx⟩ => ?_
      rw [hx, qform]
      simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSig.inv.posSemidef).2 _
  · let g2 : EuclideanSpace ℝ (Fin D) → ℝ := fun v =>
      deltaChi2_2x2 wGG wGI wII wIIB I A0 (y0 + Matrix.toEuclideanLin L v)
    have hg2m : Measurable g2 := hcomp2_cont.measurable
    exact thm4_3_calibration_proved P (fun m ω => g2 (z m ω))
      (fun m => hg2m.comp (hzm m))
      (hind.comp (fun _ => g2) (fun _ => hg2m))
      (fun m => (hid m).comp hg2m) α
  · let g3 : EuclideanSpace ℝ (Fin D) → ℝ := fun v =>
      deltaChi2_3x3 Sig pred I A0 (fun i => (y0 + Matrix.toEuclideanLin L v) i)
    have hg3m : Measurable g3 := hcomp3_cont.measurable
    exact thm4_3_calibration_proved P (fun m ω => g3 (z m ω))
      (fun m => hg3m.comp (hzm m))
      (hind.comp (fun _ => g3) (fun _ => hg3m))
      (fun m => (hid m).comp hg3m) α

end WeakLensingIACone

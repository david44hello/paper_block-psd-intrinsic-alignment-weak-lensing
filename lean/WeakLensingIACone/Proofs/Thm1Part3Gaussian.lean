-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm1Part3Polar
import WeakLensingIACone.Proofs.GaussianConcentration.GaussLipConcentration
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance

/-! The mean squared projection, its dimension bound, and unconditional Gaussian
concentration (proving Borell-TIS via `GaussLipConcentration.tail_le_of_lipschitz`). -/

public section
namespace WeakLensingIACone
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

private theorem gaussian_energy (D : ℕ) :
    ∫ x, ‖x‖^2 ∂stdGaussian (EuclideanSpace ℝ (Fin D)) = (D : ℝ) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin D))
  have hmem (i : Fin D) : MemLp (fun x : EuclideanSpace ℝ (Fin D) => x i) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
  have hunit (i : Fin D) : ∫ x : EuclideanSpace ℝ (Fin D), x i ^ 2 ∂μ = 1 := by
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin D)) := EuclideanSpace.proj i
    have hv := variance_dual_stdGaussian L
    rw [variance_eq_sub (IsGaussian.memLp_dual _ _ 2 (by simp)),
      integral_strongDual_stdGaussian, zero_pow (by decide : 2 ≠ 0), sub_zero,
      (EuclideanSpace.basisFun (Fin D) ℝ).norm_dual L] at hv
    change (∫ x : EuclideanSpace ℝ (Fin D), L x ^ 2 ∂stdGaussian _) = 1
    refine hv.trans ?_
    simp [L, EuclideanSpace.basisFun_apply]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => (hmem i).integrable_sq)]
  simp_rw [hunit]
  simp

private theorem projected_memLp {D : ℕ} {K : Type*} {w : K → EuclideanSpace ℝ (Fin D)}
    {P : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ z, IsProjOnto (polar w) z (P z)) :
    MemLp (fun x => ‖P x‖) 2 (stdGaussian (EuclideanSpace ℝ (Fin D))) := by
  apply IsGaussian.memLp_two_id.mono (One.lip_norm hp).continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by simpa using One.contraction (hp x)

private theorem borellTIS_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∀ f : E → ℝ, LipschitzWith 1 f → ∀ t : ℝ, 0 < t →
      stdGaussian E {x | (∫ y, f y ∂stdGaussian E) + t ≤ f x} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  intro f hf t ht
  have htail := LatticeProb.GaussConc.tail_le_of_lipschitz (E := E) (L := 1) hf ht.le
  have hset : {x : E | (∫ y, f y ∂stdGaussian E) + t ≤ f x} =
      {x : E | t ≤ f x - ∫ y, f y ∂stdGaussian E} := by
    ext x; simp [le_sub_iff_add_le']
  rw [hset, ← MeasureTheory.ofReal_measureReal (μ := stdGaussian E)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using htail

theorem thm1_3_borellTIS_proved {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (Pp : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hPp : ∀ z, IsProjOnto (polar w) z (Pp z)) (a0 : K → ℝ) (ha0 : ∀ b, 0 ≤ a0 b)
    (t : ℝ) (ht : 0 < t) :
    stdGaussian (EuclideanSpace ℝ (Fin D))
        {z | Real.sqrt (∫ x, ‖Pp x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin D))) + t ≤
          Zfarkas w (coneComb w a0 + z)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  have hm := projected_memLp hPp
  have hmean : (∫ x, ‖Pp x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin D))) ≤
      √(∫ x, ‖Pp x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin D))) := by
    apply Real.le_sqrt_of_sq_le
    have hv := variance_nonneg (fun x => ‖Pp x‖) (stdGaussian (EuclideanSpace ℝ (Fin D)))
    rw [variance_eq_sub hm] at hv
    exact sub_nonneg.mp hv
  refine le_trans (measure_mono ?_)
    (borellTIS_stdGaussian (EuclideanSpace ℝ (Fin D)) (fun z => ‖Pp z‖) (One.lip_norm hPp) t ht)
  intro z hz
  exact (add_le_add_left hmean t).trans (hz.trans (One.shift_le (hPp z) ha0))

theorem thm1_3_delta_le_proved {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (Pp : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hPp : ∀ z, IsProjOnto (polar w) z (Pp z)) :
    ∫ x, ‖Pp x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin D)) ≤ D := by
  refine le_trans ?_ (gaussian_energy D).le
  refine integral_mono (projected_memLp hPp).integrable_sq
    IsGaussian.memLp_two_id.norm.integrable_sq ?_
  exact fun z => pow_le_pow_left₀ (norm_nonneg _) (One.contraction (hPp z)) 2

end WeakLensingIACone

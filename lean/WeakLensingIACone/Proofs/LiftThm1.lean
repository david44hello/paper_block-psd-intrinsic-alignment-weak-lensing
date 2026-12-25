-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Lifts
public import WeakLensingIACone.Proofs.T1Cone
public import WeakLensingIACone.Proofs.Thm1Part3Witness

/-!
# Proofs of the Theorem 1 multi-multipole real-space cone lifts
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ComplexOrder

private lemma kgg_zero {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ) : (0 : Matrix (Fin B) (Fin B) ℝ) ∈ KGG q a c := by
  refine ⟨0, inferInstance, by simp, ?_⟩
  ext i j; simp

private lemma kgg_smul {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ) {C : Matrix (Fin B) (Fin B) ℝ}
    (hC : C ∈ KGG q a c) {t : ℝ} (ht : 0 ≤ t) : t • C ∈ KGG q a c := by
  rcases hC with ⟨ν, hfin, hsupp, rfl⟩
  have hfin' : IsFiniteMeasure (ENNReal.ofReal t • ν) :=
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)]⟩
  refine ⟨ENNReal.ofReal t • ν, hfin', by simp [hsupp], ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal ht]

private lemma kgg_add {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ) (hq : ContinuousOn q (Set.Icc a c))
    {C₁ C₂ : Matrix (Fin B) (Fin B) ℝ} (h₁ : C₁ ∈ KGG q a c) (h₂ : C₂ ∈ KGG q a c) :
    C₁ + C₂ ∈ KGG q a c := by
  rcases h₁ with ⟨ν₁, hfin₁, hsupp₁, rfl⟩
  rcases h₂ with ⟨ν₂, hfin₂, hsupp₂, rfl⟩
  have hcont : ∀ i j : Fin B, ContinuousOn (fun χ => q χ i * q χ j) (Set.Icc a c) := fun i j =>
    ((continuous_apply i).comp_continuousOn hq).mul ((continuous_apply j).comp_continuousOn hq)
  have hint : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν (Set.Icc a c)ᶜ = 0 →
      ∀ i j, Integrable (fun χ => q χ i * q χ j) ν := by
    intro ν _ hs i j
    have hcomp : IsCompact (Set.Icc a c) := isCompact_Icc
    rcases (hcomp.image_of_continuousOn (hcont i j).norm).bddAbove with ⟨M, hM⟩
    refine Integrable.mono' (integrable_const (max M 0)) ?_ ?_
    · have hrest : ν.restrict (Set.Icc a c) = ν :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)
      rw [← hrest]
      exact (hcont i j).aestronglyMeasurable isClosed_Icc.measurableSet
    · filter_upwards [ae_iff.mpr hs] with χ hχ
      exact le_trans (hM ⟨χ, hχ, rfl⟩) (le_max_left M 0)
  refine ⟨ν₁ + ν₂, inferInstance, by simp [hsupp₁, hsupp₂], ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply]
  exact (MeasureTheory.integral_add_measure (hint ν₁ hsupp₁ i j) (hint ν₂ hsupp₂ i j)).symm

private lemma kgg_sum {B : ℕ} {K : Type*} [Fintype K] (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (hq : ContinuousOn q (Set.Icc a c)) (f : K → Matrix (Fin B) (Fin B) ℝ)
    (hf : ∀ b, f b ∈ KGG q a c) : (∑ b, f b) ∈ KGG q a c := by
  classical
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simpa using kgg_zero q a c
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact kgg_add q a c hq (hf b) ih

theorem thm1_1_inner_multi_proved {B D : ℕ} {L K : Type*} [Fintype K] (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (ha : 0 < a) (hq : ContinuousOn q (Set.Icc a c))
    (obs : (L → Matrix (Fin B) (Fin B) ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Linv : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Pb : K → L → ℝ → ℝ) (hPm : ∀ b ℓ, Measurable (Pb b ℓ)) (hP0 : ∀ b ℓ χ, 0 ≤ Pb b ℓ χ)
    (hPsupp : ∀ b ℓ χ, χ ∉ Set.Icc a c → Pb b ℓ χ = 0) (hPi : ∀ b ℓ, Integrable (Pb b ℓ)) :
    (0 ∈ KGGobs q a c obs ∧ Convex ℝ (KGGobs q a c obs) ∧
      ∀ y ∈ KGGobs q a c obs, ∀ t : ℝ, 0 ≤ t → t • y ∈ KGGobs q a c obs) ∧
    IsClosed (finCone (fun b => Linv (obs (fun ℓ => pureShearSpec q (Pb b ℓ))))) ∧
    finCone (fun b => Linv (obs (fun ℓ => pureShearSpec q (Pb b ℓ)))) ⊆
      Linv '' KGGobs q a c obs := by
  refine ⟨⟨?_, ?_, ?_⟩, thm1_1_finCone_closed_proved _, ?_⟩
  · exact ⟨0, fun _ => kgg_zero q a c, by simp⟩
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ u v hu hv _
    refine ⟨fun ℓ => u • C₁ ℓ + v • C₂ ℓ,
      fun ℓ => kgg_add q a c hq (kgg_smul q a c (hC₁ ℓ) hu) (kgg_smul q a c (hC₂ ℓ) hv), ?_⟩
    have hlin : (fun ℓ => u • C₁ ℓ + v • C₂ ℓ) = u • C₁ + v • C₂ := rfl
    rw [hlin, map_add, map_smul, map_smul]
  · rintro _ ⟨C, hC, rfl⟩ t ht
    refine ⟨fun ℓ => t • C ℓ, fun ℓ => kgg_smul q a c (hC ℓ) ht, ?_⟩
    have hlin : (fun ℓ => t • C ℓ) = t • C := rfl
    rw [hlin, map_smul]
  · rintro x ⟨wt, hwt, rfl⟩
    refine ⟨obs (fun ℓ => ∑ b, wt b • pureShearSpec q (Pb b ℓ)), ?_, ?_⟩
    · refine ⟨fun ℓ => ∑ b, wt b • pureShearSpec q (Pb b ℓ), fun ℓ => ?_, rfl⟩
      refine kgg_sum q a c hq _ fun b => kgg_smul q a c ?_ (hwt b)
      exact thm1_2_invariance_proved q a c ha hq (Pb b ℓ) (hPm b ℓ) (hP0 b ℓ) (hPsupp b ℓ) (hPi b ℓ)
    · have hsum : (fun ℓ => ∑ b, wt b • pureShearSpec q (Pb b ℓ)) =
          ∑ b, wt b • (fun ℓ => pureShearSpec q (Pb b ℓ)) := by
        ext ℓ i j; simp
      rw [hsum, map_sum, map_sum]
      simp only [coneComb, map_smul]

theorem thm1_2_invariance_obs_proved {B D : ℕ} {L : Type*} [Fintype L] (q : ℝ → Fin B → ℝ) (a c : ℝ) (ha : 0 < a)
    (hq : ContinuousOn q (Set.Icc a c))
    (obs : (L → Matrix (Fin B) (Fin B) ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Pdd S : L → ℝ → ℝ) (hPm : ∀ ℓ, Measurable (Pdd ℓ)) (hP0 : ∀ ℓ χ, 0 ≤ Pdd ℓ χ)
    (hPsupp : ∀ ℓ χ, χ ∉ Set.Icc a c → Pdd ℓ χ = 0) (hPi : ∀ ℓ, Integrable (Pdd ℓ))
    (hSm : ∀ ℓ, Measurable (S ℓ)) (M : ℝ) (hS0 : ∀ ℓ χ, 0 ≤ S ℓ χ) (hSM : ∀ ℓ χ, S ℓ χ ≤ M) :
    obs (fun ℓ => pureShearSpec q (Pdd ℓ)) ∈ KGGobs q a c obs ∧
    obs (fun ℓ => pureShearSpec q (fun χ => S ℓ χ * Pdd ℓ χ)) ∈ KGGobs q a c obs ∧
    ∀ (ell wℓ : L → ℝ) (θ : Fin D → ℝ) (binI binJ : Fin D → Fin B) (isPlus : Fin D → Bool),
      let hObs := hankelObs (pureShearHankelWeight ell wℓ θ binI binJ isPlus)
      hObs (fun ℓ => pureShearSpec q (fun χ => S ℓ χ * Pdd ℓ χ)) ∈ KGGobs q a c hObs := by
  have hSP : ∀ ℓ, pureShearSpec q (fun χ => S ℓ χ * Pdd ℓ χ) ∈ KGG q a c := fun ℓ => by
    have hIntSP : Integrable (fun χ => S ℓ χ * Pdd ℓ χ) := by
      refine Integrable.mono' ((hPi ℓ).const_mul (max M 0))
        ((hSm ℓ).mul (hPm ℓ)).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun χ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS0 ℓ χ) (hP0 ℓ χ))]
      exact mul_le_mul_of_nonneg_right (le_trans (hSM ℓ χ) (le_max_left M 0)) (hP0 ℓ χ)
    exact thm1_2_invariance_proved q a c ha hq (fun χ => S ℓ χ * Pdd ℓ χ)
      ((hSm ℓ).mul (hPm ℓ)) (fun χ => mul_nonneg (hS0 ℓ χ) (hP0 ℓ χ))
      (fun χ hχ => by simp [hPsupp ℓ χ hχ]) hIntSP
  exact ⟨⟨fun ℓ => pureShearSpec q (Pdd ℓ), fun ℓ =>
      thm1_2_invariance_proved q a c ha hq (Pdd ℓ) (hPm ℓ) (hP0 ℓ) (hPsupp ℓ) (hPi ℓ), rfl⟩,
    ⟨fun ℓ => pureShearSpec q (fun χ => S ℓ χ * Pdd ℓ χ), hSP, rfl⟩,
    fun ell wℓ θ binI binJ isPlus =>
      ⟨fun ℓ => pureShearSpec q (fun χ => S ℓ χ * Pdd ℓ χ), hSP, rfl⟩⟩

end WeakLensingIACone

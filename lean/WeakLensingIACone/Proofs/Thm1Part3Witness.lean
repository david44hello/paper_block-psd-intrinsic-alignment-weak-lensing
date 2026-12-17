-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm1Part3Moreau
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! The polar-ball optimum in whitened and original coordinates. -/

public section
namespace WeakLensingIACone
open Matrix Real InnerProductSpace
open scoped RealInnerProductSpace

theorem thm1_1_finCone_closed_proved {D : ℕ} {K : Type*} [Fintype K]
    (w : K → EuclideanSpace ℝ (Fin D)) : IsClosed (finCone w) := by
  exact finite_cone_closed w

theorem thm1_3_farkas_proved {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (wobs : EuclideanSpace ℝ (Fin D)) :
    IsGreatest {s | ∃ u ∈ polar w, ‖u‖ ≤ 1 ∧ s = ⟪u, wobs⟫} (Zfarkas w wobs) := by
  exact One.polar_ball w wobs

theorem thm1_3_attained_proved {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (wobs : EuclideanSpace ℝ (Fin D)) :
    (∃ a : K → ℝ, (∀ b, 0 ≤ a b) ∧ ‖wobs - coneComb w a‖ = Zfarkas w wobs) ∧
    ∀ a : K → ℝ, (∀ b, 0 ≤ a b) → ‖wobs - coneComb w a‖ = Zfarkas w wobs →
      (wobs - coneComb w a ≠ 0 →
        ‖wobs - coneComb w a‖⁻¹ • (wobs - coneComb w a) ∈ polar w ∧
        ⟪‖wobs - coneComb w a‖⁻¹ • (wobs - coneComb w a), wobs⟫ = Zfarkas w wobs) ∧
      (wobs - coneComb w a = 0 → Zfarkas w wobs = ⟪(0 : EuclideanSpace ℝ (Fin D)), wobs⟫) := by
  constructor
  · obtain ⟨p, hp⟩ := finite_cone_nearest w wobs
    obtain ⟨a, ha, rfl⟩ := hp.1
    exact ⟨a, ha, One.nearest_value hp⟩
  · intro a ha hmin
    have hp := One.value_nearest (w := w) ⟨a, ha, rfl⟩ hmin
    obtain ⟨hu, _, he⟩ := One.witness hp
    refine ⟨fun _ => ⟨hu, he⟩, ?_⟩
    intro hz
    rw [← hmin, hz, norm_zero, inner_zero_left]

private theorem act_mul {D : ℕ} (L M : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    toEuclideanLin (L*M) x = toEuclideanLin L (toEuclideanLin M x) := by
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

private theorem act_transpose {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    ⟪toEuclideanLin L.transpose x, y⟫ = ⟪x, toEuclideanLin L y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

theorem thm1_3_sigma_proved {D : ℕ} {K : Type*} [Fintype K] (L : Matrix (Fin D) (Fin D) ℝ)
    (hL : IsUnit L.det) (X : K → EuclideanSpace ℝ (Fin D)) (y : EuclideanSpace ℝ (Fin D)) :
    IsGreatest {s | ∃ v : EuclideanSpace ℝ (Fin D), (∀ b, ⟪v, X b⟫ ≤ 0) ∧
        ⟪v, Matrix.toEuclideanLin (L * L.transpose) v⟫ ≤ 1 ∧ s = ⟪v, y⟫}
      (Zfarkas (fun b => Matrix.toEuclideanLin L⁻¹ (X b)) (Matrix.toEuclideanLin L⁻¹ y)) := by
  let W := fun b => toEuclideanLin L⁻¹ (X b)
  let z := toEuclideanLin L⁻¹ y
  have hmax := One.polar_ball W z
  have hpair (v x : EuclideanSpace ℝ (Fin D)) :
      ⟪toEuclideanLin L.transpose v, toEuclideanLin L⁻¹ x⟫ = ⟪v, x⟫ := by
    rw [act_transpose, ← act_mul, mul_nonsing_inv L hL]
    simp [toEuclideanLin]
  have hnorm (v : EuclideanSpace ℝ (Fin D)) :
      ⟪v, toEuclideanLin (L * L.transpose) v⟫ ≤ 1 ↔ ‖toEuclideanLin L.transpose v‖ ≤ 1 := by
    rw [act_mul, ← act_transpose, real_inner_self_eq_norm_sq]
    simp
  constructor
  · obtain ⟨u, hu, hn, he⟩ := hmax.1
    let v := toEuclideanLin (L.transpose)⁻¹ u
    have hv : toEuclideanLin L.transpose v = u := by
      unfold v
      rw [← act_mul, mul_nonsing_inv _ (isUnit_det_transpose L hL)]
      simp [toEuclideanLin]
    refine ⟨v, ?_, (hnorm v).mpr (hv.symm ▸ hn), ?_⟩
    · intro b
      rw [← hpair v (X b), hv]
      exact hu b
    · rw [← hpair v y, hv]
      exact he
  · rintro _ ⟨v, hsign, hq, rfl⟩
    refine hmax.2 ⟨toEuclideanLin L.transpose v, ?_, (hnorm v).mp hq, (hpair v y).symm⟩
    intro b
    change ⟪toEuclideanLin L.transpose v, toEuclideanLin L⁻¹ (X b)⟫ ≤ 0
    rw [hpair]
    exact hsign b

end WeakLensingIACone

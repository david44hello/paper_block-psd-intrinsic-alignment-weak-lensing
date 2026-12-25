-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Geometric duality for fixed matter amplitude. Each block support is a
quadratic perspective. We include vanishing auto-coefficients explicitly. -/

public section

namespace WeakLensingIACone.Two

private theorem nonpos_of_bounded_ray {u C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t * u ≤ C) : u ≤ 0 := by
  by_contra! hu
  have hC : 0 ≤ C := by simpa using h 0 le_rfl
  have hi := h ((C + 1) / u) (by positivity)
  rw [div_mul_cancel₀ _ hu.ne'] at hi
  linarith

/-- A finite support bound determines both polar signs and rules out
a nonzero cross coefficient on the zero-auto face. -/
theorem support_signs {A g e d C : ℝ} (hA : 0 < A)
    (bound : ∀ x y z : ℝ, x^2 ≤ A*y → 0 ≤ z → 2 * (x*g + y*e + z*d) ≤ C) :
    e ≤ 0 ∧ d ≤ 0 ∧ (e = 0 → g = 0) := by
  have he : 2*e ≤ 0 := nonpos_of_bounded_ray (C := C) fun t ht => by
    linarith only [bound 0 t 0 (by simpa using mul_nonneg hA.le ht) le_rfl]
  have hd : 2*d ≤ 0 := nonpos_of_bounded_ray (C := C) fun t ht => by
    linarith only [bound 0 0 t (by simp) ht]
  refine ⟨by linarith, by linarith, ?_⟩
  rintro rfl
  have hg : 2*g^2 ≤ 0 := nonpos_of_bounded_ray (C := C) fun t _ht => by
    have hi := bound (t*g) ((t*g)^2/A) 0 (by rw [mul_div_cancel₀ _ hA.ne']) le_rfl
    linarith only [hi]
  nlinarith

/-- For `e ≤ 0` with `e = 0 → g = 0`, produces `t ≥ 0` with `g² ≤ 2 t (-e)` and a feasible point
`(x, y, z = 0)` with `2(xg + ye + zd) = A t` (realizing the support when `d ≤ 0`, supplied by the caller). -/
theorem support_attained {A g e d : ℝ} (hA : 0 < A)
    (he : e ≤ 0) (hz : e = 0 → g = 0) :
    ∃ t x y z : ℝ, 0 ≤ t ∧ g^2 ≤ 2*t*(-e) ∧ x^2 ≤ A*y ∧ 0 ≤ z ∧
      2 * (x*g + y*e + z*d) = A*t := by
  by_cases heq : e = 0
  · exact ⟨0, 0, 0, 0, by simp [hz heq]⟩
  have hs : 0 < -e := neg_pos.mpr (lt_of_le_of_ne he heq)
  let x := A*g / (2*(-e))
  refine ⟨g^2/(2*(-e)), x, x^2/A, 0, by positivity, ?_, ?_, le_rfl, ?_⟩
  · field_simp
    exact le_of_eq (by ring)
  · rw [mul_div_cancel₀ _ hA.ne']
  · dsimp [x]
    field_simp
    ring

/-- A single rotated-cone inequality bounds every primal block. -/
theorem support_upper {A g e d t x y z : ℝ} (hA : 0 < A)
    (hxy : x^2 ≤ A*y) (hz : 0 ≤ z)
    (he : e ≤ 0) (hd : d ≤ 0) (ht : 0 ≤ t) (hg : g^2 ≤ 2*t*(-e)) :
    2 * (x*g + y*e + z*d) ≤ A*t := by
  have hzd := mul_nonpos_of_nonneg_of_nonpos hz hd
  rcases he.eq_or_lt with heq | he'
  · have gg : g = 0 := by rw [heq] at hg; nlinarith
    rw [gg, heq]
    nlinarith [mul_nonneg hA.le ht]
  have hs : 0 < -e := neg_pos.mpr he'
  apply le_of_mul_le_mul_left _ (show 0 < 2 * A * (-e) by positivity)
  linarith only [sq_nonneg (A*g - 2*x*(-e)), mul_le_mul_of_nonneg_left hxy
    (show 0 ≤ 4*e^2 by positivity), mul_le_mul_of_nonneg_left hg (sq_nonneg A),
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*A*(-e) by positivity) hzd]

/-- Convexity of the positive-amplitude perspective, including both endpoint weights. -/
theorem mix_feasible {A B x y u v a b : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hxy : x^2 ≤ A*y) (huv : u^2 ≤ B*v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*x + b*u)^2 ≤ (a*A+b*B)*(a*y+b*v) := by
  have cross : 2*x*u ≤ A*v+B*y := by
    apply le_of_mul_le_mul_left _ (mul_pos hA hB)
    linarith only [sq_nonneg (B*x-A*u), mul_le_mul_of_nonneg_left hxy (sq_nonneg B),
      mul_le_mul_of_nonneg_left huv (sq_nonneg A)]
  linarith only [mul_le_mul_of_nonneg_left cross (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left hxy (sq_nonneg a), mul_le_mul_of_nonneg_left huv (sq_nonneg b)]

end WeakLensingIACone.Two

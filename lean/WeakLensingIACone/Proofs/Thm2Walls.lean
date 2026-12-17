-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm2Basic
import WeakLensingIACone.Proofs.Thm2Dual
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative lower bounds for the noiseless loss profile. We use a
weighted square inequality in place of a split by the size of the tangent. -/

public section
open Finset Real
namespace WeakLensingIACone.Two

/-- Eliminate the total active auto weight m and its square-root term. -/
private theorem eliminate_mass {d κ M N c : ℝ}
    (hd : 0 < d) (hk : 0 < κ) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ A t m r : ℝ, 0 < A → 0 ≤ t → t ≤ c*A → 0 ≤ m → 0 ≤ r →
      κ*m ≤ r → t*d ≤ r + M*m + N*√(A*m) → C*t^4/A^2 ≤ r^2 := by
  let D := 2*c*d*(κ+M) + N^2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(κ*d^2/D)^2, by positivity, ?_⟩
  intro A t m r hA ht hct hm hr hkr hb
  have hsq : κ*d^2*t^2 ≤ A*r*D := by
    let p := √(A*m)
    have h1 : 2*κ*d*t*(t*d) ≤ 2*κ*d*t*(r + M*m + N*p) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hct
      (show 0 ≤ 2*κ*d*(r + M*m) by positivity)
    have h3 := mul_le_mul_of_nonneg_right hkr
      (show 0 ≤ A*(2*c*d*M + N^2) by positivity)
    have h4 := mul_nonneg hk.le (sq_nonneg (d*t-N*p))
    have h5 := congrArg (fun x => κ*N^2*x) (sq_sqrt (mul_nonneg hA.le hm))
    change κ*N^2*p^2 = _ at h5
    dsimp [D]
    linarith only [h1, h2, h3, h4, h5]
  have hh : (κ*d^2/D)*t^2 ≤ A*r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    exact hsq
  rw [div_le_iff₀ (by positivity : 0 < A^2)]
  calc
    _ = ((κ*d^2/D)*t^2)^2 := by ring
    _ ≤ (A*r)^2 := pow_le_pow_left₀ (by positivity) hh _
    _ = _ := by ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι]

theorem norm_le_mass (U : ι → V) (S : Finset ι) (x : ι → ℝ)
    (off : ∀ i, i ∉ S → U i = 0) {m : ℝ}
    (hx : ∀ i ∈ S, |x i| ≤ m) :
    ‖∑ i, x i • U i‖ ≤ (∑ i, ‖U i‖) * m := by
  rw [sum_mul]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => ?_)
  by_cases hi : i ∈ S
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (hx i hi) (norm_nonneg _)
  · simp [off i hi]

private theorem signal_norm (G E B : ι → V) (S T : Finset ι)
    (offG : ∀ i, i ∉ S → G i = 0) (offE : ∀ i, i ∉ S → E i = 0)
    (offB : ∀ i, i ∉ T → B i = 0)
    {A : ℝ} (hA : 0 < A) (x y z : ι → ℝ) (h : ∀ i, (x i)^2 ≤ A*y i ∧ 0 ≤ z i)
    {m : ℝ} (hm : m = (∑ i ∈ S, y i) + ∑ i ∈ T, z i) :
    ‖pred2 G E B x y z‖ ≤ ((∑ i, ‖E i‖) + ∑ i, ‖B i‖) * m +
      (∑ i, ‖G i‖) * √(A*m) := by
  have hy : ∀ i, 0 ≤ y i :=
    fun i => nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h i).1) hA
  have hz : ∀ i, 0 ≤ z i := fun i => (h i).2
  have he := sum_nonneg (s := S) (fun i _ => hy i)
  have hb := sum_nonneg (s := T) (fun i _ => hz i)
  have hy' : ∀ i ∈ S, y i ≤ m := fun i hi => by
    rw [hm]
    exact le_add_of_le_of_nonneg (single_le_sum (f := y) (fun j _ => hy j) hi) hb
  have hx' : ∀ i ∈ S, |x i| ≤ √(A*m) := fun i hi =>
    abs_le_sqrt ((h i).1.trans (mul_le_mul_of_nonneg_left (hy' i hi) hA.le))
  have hG := norm_le_mass G S x offG hx'
  have hE := norm_le_mass E S y offE (fun i hi => by
    rw [abs_of_nonneg (hy i)]
    exact hy' i hi)
  have hB := norm_le_mass B T z offB (m := m) (fun i hi => by
    rw [abs_of_nonneg (hz i), hm]
    exact le_add_of_nonneg_of_le he (single_le_sum (f := z) (fun j _ => hz j) hi))
  rw [pred2, sum_add_distrib, sum_add_distrib]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add hG hE)) hB).trans ?_
  exact le_of_eq (by ring)

/-- There is a quartic lower wall on every fixed relative-amplitude range.
Only the nonvanishing of the template and its disappearance after projection
are used in the tangent assumption. -/
theorem quartic (G E B : ι → V) (S T : Finset ι)
    (offG : ∀ i, i ∉ S → G i = 0) (offE : ∀ i, i ∉ S → E i = 0)
    (offB : ∀ i, i ∉ T → B i = 0)
    (P : V →L[ℝ] V) (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (hG : ∀ i, P (G i) = 0)
    {κ : ℝ} (hk : 0 < κ)
    (lower : ∀ y z : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ z i) →
      κ * ((∑ i ∈ S, y i) + ∑ i ∈ T, z i) ≤
        ‖(∑ i, y i • P (E i)) + ∑ i, z i • P (B i)‖)
    (g : V) (hne : g ≠ 0) (hg : P g = 0) (A0 : ℝ) :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → |A-A0| ≤ c*A →
      C*(A-A0)^4/A^2 ≤ profile G E B (A0 • g) g A := by
  intro c hc
  obtain ⟨C, hC, hb⟩ := eliminate_mass (N := ∑ i, ‖G i‖) (norm_pos_iff.mpr hne) hk
    (show 0 ≤ (∑ i, ‖E i‖) + ∑ i, ‖B i‖ from
      add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)) hc
  refine ⟨C, hC, ?_⟩
  intro A hA hcA
  unfold profile
  refine le_csInf ((fit_nonempty G E B A).image _) ?_
  rintro _ ⟨_, ⟨x, y, z, h, rfl⟩, rfl⟩
  let m := (∑ i ∈ S, y i) + ∑ i ∈ T, z i
  let r := A0 • g - A • g - pred2 G E B x y z
  have hy : ∀ i, 0 ≤ y i :=
    fun i => nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h i).1) hA
  have hz : ∀ i, 0 ≤ z i := fun i => (h i).2
  have hm : 0 ≤ m := add_nonneg (sum_nonneg fun i _ => hy i) (sum_nonneg fun i _ => hz i)
  have hr : κ*m ≤ ‖r‖ := by
    refine le_trans ?_ (hP r)
    simpa only [r, pred2, map_sub, map_smul, hg, smul_zero, sub_zero, map_sum,
      map_add, hG, m, sum_const_zero, zero_add, sum_add_distrib, zero_sub, norm_neg] using lower y z hy hz
  have hpow : |A-A0|^4 = (A-A0)^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [← hpow]
  apply hb A |A-A0| m ‖r‖ hA (abs_nonneg _) hcA hm (norm_nonneg _) hr
  have hsignal := signal_norm G E B S T offG offE offB hA x y z h (m := m) rfl
  have hnorm : |A-A0| * ‖g‖ = ‖r + pred2 G E B x y z‖ := by
    dsimp [r]
    rw [sub_add_cancel, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  rw [hnorm, add_assoc]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hsignal)

/-- Taking relative radius one also controls every A at least twice the
positive reference amplitude, with a uniform quadratic lower bound. -/
theorem quadratic (f : ℝ → ℝ) {A0 : ℝ} (h0 : 0 < A0)
    (h : ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → |A-A0| ≤ c*A →
      C*(A-A0)^4/A^2 ≤ f A) :
    ∃ D : ℝ, 0 < D ∧ ∀ A : ℝ, 2*A0 ≤ A → D*A^2 ≤ f A := by
  obtain ⟨C, hC, hb⟩ := h 1 one_pos
  refine ⟨C/16, by positivity, ?_⟩
  intro A hA
  have ha : 0 < A := by linarith
  refine le_trans ?_ (hb A ha (by rw [abs_le]; constructor <;> linarith))
  rw [le_div_iff₀ (by positivity : 0 < A^2)]
  calc
    _ = C*(A/2)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le

end WeakLensingIACone.Two

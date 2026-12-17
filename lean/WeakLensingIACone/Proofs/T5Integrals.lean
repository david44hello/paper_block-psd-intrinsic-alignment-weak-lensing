-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm5
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Module

public section
noncomputable section
namespace WeakLensingIACone

/-!
# Theorem 5: integral identities for disjoint tomographic bins

Proofs of the rows `thm5_1_II_diag`, `thm5_2b_kernel`, `thm5_2b_moments`, `thm5_2b_mu_strict`
and `thm5_2b_generic` of `WeakLensingIACone.Paper.Statements`.
-/

open MeasureTheory

/-! ## Bin edges and supports -/

private lemma edge_mono {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {i j : ℕ} (hij : i ≤ j) (hjB : j ≤ B) : edge i ≤ edge j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (by omega)).trans (hb.edge_lt (i + k) (by omega)).le

private lemma edge_pos' {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {i : ℕ} (hiB : i ≤ B) : 0 < edge i :=
  lt_of_lt_of_le hb.edge_pos (edge_mono hb (Nat.zero_le i) hiB)

/-- Bin `i` has a positive lower edge below its upper edge. -/
private lemma bin_facts {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {i : ℕ} (hi1 : 1 ≤ i) (hiB : i ≤ B) : 0 < edge (i - 1) ∧ edge (i - 1) < edge i := by
  refine ⟨edge_pos' hb (by omega), ?_⟩
  have := hb.edge_lt (i - 1) (by omega)
  rwa [Nat.sub_add_cancel hi1] at this

private lemma n_eq_zero_of_lt {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {i : ℕ} (hi1 : 1 ≤ i) (hiB : i ≤ B) {χ : ℝ} (h : χ < edge (i - 1)) : n i χ = 0 :=
  hb.supp i hi1 hiB χ (fun hχ => absurd hχ.1 (not_le.mpr h))

private lemma n_eq_zero_of_gt {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {i : ℕ} (hi1 : 1 ≤ i) (hiB : i ≤ B) {χ : ℝ} (h : edge i < χ) : n i χ = 0 :=
  hb.supp i hi1 hiB χ (fun hχ => absurd hχ.2 (not_le.mpr h))

private lemma ae_ne_real (c : ℝ) : ∀ᵐ χ ∂(volume : Measure ℝ), χ ≠ c := by
  rw [ae_iff]; simp

/-! ## Integrability on a bin -/

private lemma bin_intervalIntegrable {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n) {i : ℕ} (hi1 : 1 ≤ i) (hiB : i ≤ B) :
    IntervalIntegrable (n i) volume (edge (i - 1)) (edge i) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (bin_facts hb hi1 hiB).2.le).2
    (hb.integrable i hi1 hiB)

private lemma bin_intervalIntegrable_mul {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n) {i : ℕ} (hi1 : 1 ≤ i) (hiB : i ≤ B) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (edge (i - 1)) (edge i))) :
    IntervalIntegrable (fun x => n i x * g x) volume (edge (i - 1)) (edge i) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (bin_facts hb hi1 hiB).2.le).2
    ((hb.integrable i hi1 hiB).mul_continuousOn hg isCompact_Icc)

/-- An interval integral of a function vanishing off `[e1, e2] ⊆ [c, d]` is its integral over
`[e1, e2]`. -/
private lemma intervalIntegral_eq_of_supp {f : ℝ → ℝ} {c d e1 e2 : ℝ} (hc : c ≤ e1)
    (h12 : e1 ≤ e2) (hd : e2 ≤ d) (hf : ∀ x, x ∉ Set.Icc e1 e2 → f x = 0) :
    ∫ x in c..d, f x = ∫ x in e1..e2, f x := by
  rw [intervalIntegral.integral_of_le (hc.trans (h12.trans hd)),
    intervalIntegral.integral_of_le h12, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_real e1] with x hx
  by_cases h : x ∈ Set.Icc e1 e2
  · have h1 : x ∈ Set.Ioc e1 e2 := ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩
    have h2 : x ∈ Set.Ioc c d := ⟨lt_of_le_of_lt hc h1.1, h.2.trans hd⟩
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · simp [Set.indicator_apply, hf x h]

/-- Strict positivity: a unit-mass nonnegative density against a weight that is positive on the
bin except at one point. -/
private lemma integral_pos_of_mass {n g : ℝ → ℝ} {e1 e2 c : ℝ} (h12 : e1 ≤ e2)
    (hn : ∀ x, 0 ≤ n x) (hint : IntegrableOn n (Set.Icc e1 e2))
    (hmass : ∫ x in e1..e2, n x = 1) (hg : ContinuousOn g (Set.Icc e1 e2))
    (hg0 : ∀ x ∈ Set.Icc e1 e2, 0 ≤ g x) (hgpos : ∀ x ∈ Set.Ioc e1 e2, x ≠ c → 0 < g x) :
    0 < ∫ x in e1..e2, n x * g x := by
  rw [intervalIntegral.integral_of_le h12] at hmass ⊢
  have hngI : IntegrableOn (fun x => n x * g x) (Set.Ioc e1 e2) :=
    (hint.mul_continuousOn hg isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnI : IntegrableOn n (Set.Ioc e1 e2) := hint.mono_set Set.Ioc_subset_Icc_self
  have hn0 : 0 ≤ᵐ[volume.restrict (Set.Ioc e1 e2)] n := ae_of_all _ hn
  have hng0 : 0 ≤ᵐ[volume.restrict (Set.Ioc e1 e2)] fun x => n x * g x :=
    ae_restrict_of_forall_mem measurableSet_Ioc
      (fun x hx => mul_nonneg (hn x) (hg0 x (Set.Ioc_subset_Icc_self hx)))
  have hsupp : 0 < volume (Function.support n ∩ Set.Ioc e1 e2) :=
    (setIntegral_pos_iff_support_of_nonneg_ae hn0 hnI).1 (by rw [hmass]; exact one_pos)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hng0 hngI]
  calc 0 < volume (Function.support n ∩ Set.Ioc e1 e2) := hsupp
    _ = volume ((Function.support n ∩ Set.Ioc e1 e2) \ {c}) :=
      (measure_sdiff_null (measure_singleton c)).symm
    _ ≤ volume (Function.support (fun x => n x * g x) ∩ Set.Ioc e1 e2) := by
      apply measure_mono
      rintro x ⟨⟨hnx, hx⟩, hxc⟩
      refine ⟨?_, hx⟩
      have hxc' : x ≠ c := fun h => hxc (Set.mem_singleton_iff.mpr h)
      simp only [Function.mem_support] at hnx ⊢
      exact mul_ne_zero hnx (ne_of_gt (hgpos x hx hxc'))

/-! ## Part 1: `II` spectra of distinct bins vanish -/

private lemma II_zero_of_lt {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hbB : b ≤ B) (hab : a < b) (w : ℝ → ℝ) (χ : ℝ)
    (hχ : χ ≠ edge a) : n a χ * n b χ * w χ = 0 := by
  have hea : edge a ≤ edge (b - 1) := edge_mono hb (by omega) (by omega)
  rcases lt_or_gt_of_ne hχ with h | h
  · rw [n_eq_zero_of_lt hb hb1 hbB (lt_of_lt_of_le h hea)]; ring
  · rw [n_eq_zero_of_gt hb ha1 (by omega) h]; ring

theorem thm5_1_II_diag_proved {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n)
    (a b : ℕ) (ha1 : 1 ≤ a) (haB : a ≤ B) (hb1 : 1 ≤ b) (hbB : b ≤ B) (hab : a ≠ b)
    (w : ℝ → ℝ) : ∫ χ, n a χ * n b χ * w χ = 0 := by
  apply integral_eq_zero_of_ae
  rcases lt_or_gt_of_ne hab with h | h
  · filter_upwards [ae_ne_real (edge a)] with χ hχ
    exact II_zero_of_lt hb ha1 hb1 hbB h w χ hχ
  · filter_upwards [ae_ne_real (edge b)] with χ hχ
    have := II_zero_of_lt hb hb1 ha1 haB h w χ hχ
    show n a χ * n b χ * w χ = 0
    rw [mul_comm (n a χ)]; exact this

/-! ## Part 2(b): the kernel and the moments -/

private lemma kernel_aux {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (χmax : ℝ) (hmax : edge B ≤ χmax) (b : ℕ) (hb1 : 1 ≤ b) (hbB : b ≤ B) (χ : ℝ)
    (hχ : χ ≤ edge (b - 1)) :
    ∫ χ' in χ..χmax, n b χ' * ((χ' - χ) / χ') = 1 - χ * invMean edge n b := by
  obtain ⟨h0, h12⟩ := bin_facts hb hb1 hbB
  have hbmax : edge b ≤ χmax := (edge_mono hb hbB le_rfl).trans hmax
  rw [intervalIntegral_eq_of_supp hχ h12.le hbmax
    (fun x hx => by rw [hb.supp b hb1 hbB x hx, zero_mul])]
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (edge (b - 1)) (edge b)) :=
    continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le h0 hx.1).ne'
  have hI1 := bin_intervalIntegrable hb hb1 hbB
  have hI2 := bin_intervalIntegrable_mul hb hb1 hbB hinv
  have hcongr : ∫ x in edge (b - 1)..edge b, n b x * ((x - χ) / x) =
      ∫ x in edge (b - 1)..edge b, (n b x - χ * (n b x * x⁻¹)) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le h12.le] at hx
    have : x ≠ 0 := (lt_of_lt_of_le h0 hx.1).ne'
    field_simp
  rw [hcongr, intervalIntegral.integral_sub hI1 (hI2.const_mul χ),
    intervalIntegral.integral_const_mul, hb.mass b hb1 hbB]
  simp only [invMean, div_eq_mul_inv]

theorem thm5_2b_kernel_proved {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (a b : ℕ) (ha1 : 1 ≤ a) (hab : a < b)
    (hbB : b ≤ B) :
    ∀ χ ∈ Set.Icc (edge (a - 1)) (edge a),
      lensKer F χmax n b χ = F χ * (1 - χ * invMean edge n b) := by
  intro χ hχ
  unfold lensKer
  rw [kernel_aux hb χmax hmax b (by omega) hbB χ
    (hχ.2.trans (edge_mono hb (by omega) (by omega)))]

theorem thm5_2b_moments_proved {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (P : ℝ → ℝ) (a b : ℕ) (ha1 : 1 ≤ a)
    (hab : a < b) (hbB : b ≤ B)
    (hi0 : IntervalIntegrable (fun χ => χ ^ 0 * F χ * n a χ * P χ / χ ^ 2) volume
      (edge (a - 1)) (edge a))
    (hi1 : IntervalIntegrable (fun χ => χ ^ 1 * F χ * n a χ * P χ / χ ^ 2) volume
      (edge (a - 1)) (edge a)) :
    gi edge F χmax n P a b = moment edge F n P 0 a - moment edge F n P 1 a * invMean edge n b := by
  unfold gi moment
  have hle : edge (a - 1) ≤ edge a := (bin_facts hb ha1 (by omega)).2.le
  have hcongr : ∫ χ in edge (a - 1)..edge a, lensKer F χmax n b χ * n a χ * P χ / χ ^ 2 =
      ∫ χ in edge (a - 1)..edge a, (χ ^ 0 * F χ * n a χ * P χ / χ ^ 2 -
        invMean edge n b * (χ ^ 1 * F χ * n a χ * P χ / χ ^ 2)) := by
    refine intervalIntegral.integral_congr (fun χ hχ => ?_)
    rw [Set.uIcc_of_le hle] at hχ
    rw [thm5_2b_kernel_proved hb F χmax hmax a b ha1 hab hbB χ hχ]
    ring
  rw [hcongr, intervalIntegral.integral_sub hi0 (hi1.const_mul _),
    intervalIntegral.integral_const_mul]
  ring

/-! ## Part 2(b): strict ordering of the inverse means -/

private lemma invMean_gt {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (b : ℕ) (hb1 : 1 ≤ b) (hbB : b ≤ B) : (edge b)⁻¹ < invMean edge n b := by
  obtain ⟨h0, h12⟩ := bin_facts hb hb1 hbB
  have hpos : ∀ x ∈ Set.Icc (edge (b - 1)) (edge b), 0 < x := fun x hx => lt_of_lt_of_le h0 hx.1
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (edge (b - 1)) (edge b)) :=
    continuousOn_inv₀.mono fun x hx => (hpos x hx).ne'
  have hI := integral_pos_of_mass (n := n b) (g := fun x => x⁻¹ - (edge b)⁻¹) (c := edge b)
    h12.le (hb.nonneg b) (hb.integrable b hb1 hbB) (hb.mass b hb1 hbB)
    (hinv.sub continuousOn_const)
    (fun x hx => sub_nonneg.mpr (inv_anti₀ (hpos x hx) hx.2))
    (fun x hx hxc => sub_pos.mpr
      (inv_strictAnti₀ (lt_trans h0 hx.1) (lt_of_le_of_ne hx.2 hxc)))
  have hsplit : ∫ x in edge (b - 1)..edge b, n b x * (x⁻¹ - (edge b)⁻¹) =
      invMean edge n b - (edge b)⁻¹ := by
    have h1 := bin_intervalIntegrable_mul hb hb1 hbB hinv
    have h2 := bin_intervalIntegrable hb hb1 hbB
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub h1 (h2.mul_const _), intervalIntegral.integral_mul_const,
      hb.mass b hb1 hbB, one_mul]
    simp only [invMean, div_eq_mul_inv]
  linarith

private lemma invMean_lt {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (b : ℕ) (hb1 : 1 ≤ b) (hbB : b ≤ B) : invMean edge n b < (edge (b - 1))⁻¹ := by
  obtain ⟨h0, h12⟩ := bin_facts hb hb1 hbB
  have hpos : ∀ x ∈ Set.Icc (edge (b - 1)) (edge b), 0 < x := fun x hx => lt_of_lt_of_le h0 hx.1
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (edge (b - 1)) (edge b)) :=
    continuousOn_inv₀.mono fun x hx => (hpos x hx).ne'
  have hI := integral_pos_of_mass (n := n b) (g := fun x => (edge (b - 1))⁻¹ - x⁻¹)
    (c := edge (b - 1)) h12.le (hb.nonneg b) (hb.integrable b hb1 hbB) (hb.mass b hb1 hbB)
    (continuousOn_const.sub hinv)
    (fun x hx => sub_nonneg.mpr (inv_anti₀ h0 hx.1))
    (fun x hx _ => sub_pos.mpr (inv_strictAnti₀ h0 hx.1))
  have hsplit : ∫ x in edge (b - 1)..edge b, n b x * ((edge (b - 1))⁻¹ - x⁻¹) =
      (edge (b - 1))⁻¹ - invMean edge n b := by
    have h1 := bin_intervalIntegrable_mul hb hb1 hbB hinv
    have h2 := bin_intervalIntegrable hb hb1 hbB
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (h2.mul_const _) h1, intervalIntegral.integral_mul_const,
      hb.mass b hb1 hbB, one_mul]
    simp only [invMean, div_eq_mul_inv]
  linarith

theorem thm5_2b_mu_strict_proved {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n) :
    (∀ b, 1 ≤ b → b < B → invMean edge n (b + 1) < invMean edge n b) ∧
      (1 ≤ B → 0 < invMean edge n B) := by
  refine ⟨fun b hb1 hbB => ?_, fun hB => ?_⟩
  · have h1 := invMean_lt hb (b + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h1
    exact h1.trans (invMean_gt hb b hb1 hbB.le)
  · exact lt_trans (inv_pos.mpr (edge_pos' hb le_rfl)) (invMean_gt hb B hB le_rfl)

/-! ## Part 2(b): realizability of the span -/

/-- `A_k = ∫_{bin a} n_a(χ) χ^k F(χ)/χ² dχ`. -/
private def Amom (edge : ℕ → ℝ) (F : ℝ → ℝ) (n : ℕ → ℝ → ℝ) (a k : ℕ) : ℝ :=
  ∫ x in edge (a - 1)..edge a, n a x * (x ^ k * (F x / x ^ 2))

private lemma Amom_det {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ioi 0)) (hFpos : ∀ χ, 0 < χ → 0 < F χ)
    {a : ℕ} (ha1 : 1 ≤ a) (haB : a ≤ B) :
    0 < Amom edge F n a 0 * Amom edge F n a 2 - Amom edge F n a 1 ^ 2 := by
  obtain ⟨h0, h12⟩ := bin_facts hb ha1 haB
  have hpos : ∀ x ∈ Set.Icc (edge (a - 1)) (edge a), 0 < x := fun x hx => lt_of_lt_of_le h0 hx.1
  have hwc : ContinuousOn (fun x => F x / x ^ 2) (Set.Icc (edge (a - 1)) (edge a)) :=
    (hF.mono fun x hx => hpos x hx).div (continuous_pow 2).continuousOn
      (fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  have hwpos : ∀ x ∈ Set.Icc (edge (a - 1)) (edge a), 0 < F x / x ^ 2 :=
    fun x hx => div_pos (hFpos x (hpos x hx)) (pow_pos (hpos x hx) 2)
  have hkc : ∀ k : ℕ, ContinuousOn (fun x => x ^ k * (F x / x ^ 2))
      (Set.Icc (edge (a - 1)) (edge a)) := fun k => (continuous_pow k).continuousOn.mul hwc
  have hI : ∀ k : ℕ, IntervalIntegrable (fun x => n a x * (x ^ k * (F x / x ^ 2))) volume
      (edge (a - 1)) (edge a) := fun k => bin_intervalIntegrable_mul hb ha1 haB (hkc k)
  have hA0 : 0 < Amom edge F n a 0 :=
    integral_pos_of_mass (c := edge a) h12.le (hb.nonneg a) (hb.integrable a ha1 haB)
      (hb.mass a ha1 haB) (hkc 0) (fun x hx => by simpa using (hwpos x hx).le)
      (fun x hx _ => by simpa using hwpos x (Set.Ioc_subset_Icc_self hx))
  obtain ⟨c, hc⟩ : ∃ c, c = Amom edge F n a 1 / Amom edge F n a 0 := ⟨_, rfl⟩
  have hq : 0 < ∫ x in edge (a - 1)..edge a, n a x * ((x - c) ^ 2 * (F x / x ^ 2)) :=
    integral_pos_of_mass (c := c) h12.le (hb.nonneg a) (hb.integrable a ha1 haB)
      (hb.mass a ha1 haB) (((continuous_id.sub continuous_const).pow 2).continuousOn.mul hwc)
      (fun x hx => mul_nonneg (sq_nonneg _) (hwpos x hx).le)
      (fun x hx hxc => mul_pos
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hxc))))
        (hwpos x (Set.Ioc_subset_Icc_self hx)))
  have hexp : ∫ x in edge (a - 1)..edge a, n a x * ((x - c) ^ 2 * (F x / x ^ 2)) =
      Amom edge F n a 2 - 2 * c * Amom edge F n a 1 + c ^ 2 * Amom edge F n a 0 := by
    have hpt : ∀ x, n a x * ((x - c) ^ 2 * (F x / x ^ 2)) =
        (n a x * (x ^ 2 * (F x / x ^ 2)) - 2 * c * (n a x * (x ^ 1 * (F x / x ^ 2)))) +
          c ^ 2 * (n a x * (x ^ 0 * (F x / x ^ 2))) := fun x => by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add ((hI 2).sub ((hI 1).const_mul _)) ((hI 0).const_mul _),
      intervalIntegral.integral_sub (hI 2) ((hI 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hexp] at hq
  have key : Amom edge F n a 0 * (Amom edge F n a 2 - 2 * c * Amom edge F n a 1 +
      c ^ 2 * Amom edge F n a 0) = Amom edge F n a 0 * Amom edge F n a 2 - Amom edge F n a 1 ^ 2 := by
    subst hc
    field_simp
    ring
  rw [← key]
  exact mul_pos hA0 hq

private lemma mom_integrable {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ioi 0)) {a : ℕ} (ha1 : 1 ≤ a) (haB : a ≤ B)
    (P : ℝ → ℝ) (hP : Continuous P) (k : ℕ) :
    IntervalIntegrable (fun χ => χ ^ k * F χ * n a χ * P χ / χ ^ 2) volume
      (edge (a - 1)) (edge a) := by
  have heq : (fun χ => χ ^ k * F χ * n a χ * P χ / χ ^ 2) =
      fun χ => n a χ * (χ ^ k * F χ * P χ / χ ^ 2) := by
    funext χ; ring
  rw [heq]
  apply bin_intervalIntegrable_mul hb ha1 haB
  have hpos : ∀ x ∈ Set.Icc (edge (a - 1)) (edge a), 0 < x :=
    fun x hx => lt_of_lt_of_le (bin_facts hb ha1 haB).1 hx.1
  exact ((((continuous_pow k).continuousOn).mul (hF.mono fun x hx => hpos x hx)).mul
    hP.continuousOn).div (continuous_pow 2).continuousOn
    (fun x hx => pow_ne_zero 2 (hpos x hx).ne')

/-- The `GI` vector of bin `a` is `I₀ 𝟏_{b>a} - I₁ μ_{b>a}`. -/
private lemma giVec_eq {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (P : ℝ → ℝ) (a : ℕ) (ha1 : 1 ≤ a)
    (hi0 : IntervalIntegrable (fun χ => χ ^ 0 * F χ * n a χ * P χ / χ ^ 2) volume
      (edge (a - 1)) (edge a))
    (hi1 : IntervalIntegrable (fun χ => χ ^ 1 * F χ * n a χ * P χ / χ ^ 2) volume
      (edge (a - 1)) (edge a)) :
    giVec B edge F χmax n P a = moment edge F n P 0 a • rowOne B a -
      moment edge F n P 1 a • rowMu B (invMean edge n) a := by
  ext p
  simp only [giVec, rowOne, rowMu, PiLp.sub_apply, PiLp.smul_apply, PiLp.toLp_apply,
    smul_eq_mul]
  split_ifs with h
  · have hlt : a < p.1.2.val := by rw [← h]; exact p.2.2
    rw [thm5_2b_moments_proved hb F χmax hmax P a p.1.2.val ha1 hlt
      (Nat.lt_succ_iff.mp p.1.2.isLt) hi0 hi1]
    ring
  · ring

private lemma giVec_one {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ioi 0)) (χmax : ℝ) (hmax : edge B ≤ χmax)
    {a : ℕ} (ha1 : 1 ≤ a) (haB : a ≤ B) :
    giVec B edge F χmax n (fun _ => 1) a = Amom edge F n a 0 • rowOne B a -
      Amom edge F n a 1 • rowMu B (invMean edge n) a := by
  rw [giVec_eq hb F χmax hmax _ a ha1 (mom_integrable hb hF ha1 haB _ continuous_const 0)
    (mom_integrable hb hF ha1 haB _ continuous_const 1)]
  congr 2
  · simp only [moment, Amom]; congr 1; funext x; ring
  · simp only [moment, Amom]; congr 1; funext x; ring

private lemma giVec_id {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ioi 0)) (χmax : ℝ) (hmax : edge B ≤ χmax)
    {a : ℕ} (ha1 : 1 ≤ a) (haB : a ≤ B) :
    giVec B edge F χmax n (fun χ => χ) a = Amom edge F n a 1 • rowOne B a -
      Amom edge F n a 2 • rowMu B (invMean edge n) a := by
  rw [giVec_eq hb F χmax hmax (fun χ => χ) a ha1
    (mom_integrable hb hF ha1 haB (fun χ => χ) continuous_id 0)
    (mom_integrable hb hF ha1 haB (fun χ => χ) continuous_id 1)]
  congr 2
  · simp only [moment, Amom]; congr 1; funext x; ring
  · simp only [moment, Amom]; congr 1; funext x; ring

theorem thm5_2b_generic_proved {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Ioi 0)) (hFpos : ∀ χ, 0 < χ → 0 < F χ)
    (χmax : ℝ) (hmax : edge B ≤ χmax) (hB : 2 ≤ B) :
    Submodule.span ℝ ((fun aP : ℕ × (ℝ → ℝ) => giVec B edge F χmax n aP.2 aP.1) ''
        (Set.Icc 1 (B - 1) ×ˢ {fun _ => 1, fun χ => χ})) = giSpan B (invMean edge n) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨a, P⟩, ⟨haI, hP⟩, rfl⟩
    obtain ⟨ha1, haB⟩ := haI
    have hr1 : rowOne B a ∈ giSpan B (invMean edge n) :=
      Submodule.subset_span (Or.inl ⟨a, ⟨ha1, haB⟩, rfl⟩)
    have hrm : rowMu B (invMean edge n) a ∈ giSpan B (invMean edge n) :=
      Submodule.subset_span (Or.inr ⟨a, ⟨ha1, haB⟩, rfl⟩)
    rcases hP with rfl | rfl
    · show giVec B edge F χmax n (fun _ => 1) a ∈ giSpan B (invMean edge n)
      rw [giVec_one hb hF χmax hmax ha1 (by omega)]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hr1) (Submodule.smul_mem _ _ hrm)
    · show giVec B edge F χmax n (fun χ => χ) a ∈ giSpan B (invMean edge n)
      rw [giVec_id hb hF χmax hmax ha1 (by omega)]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hr1) (Submodule.smul_mem _ _ hrm)
  · rw [giSpan, Submodule.span_le]
    set S := Submodule.span ℝ ((fun aP : ℕ × (ℝ → ℝ) => giVec B edge F χmax n aP.2 aP.1) ''
        (Set.Icc 1 (B - 1) ×ˢ {fun _ => 1, fun χ => χ})) with hS
    have hrows : ∀ a ∈ Set.Icc 1 (B - 1), rowOne B a ∈ S ∧ rowMu B (invMean edge n) a ∈ S := by
      rintro a ⟨ha1, haB⟩
      have hv1 : giVec B edge F χmax n (fun _ => 1) a ∈ S :=
        Submodule.subset_span ⟨(a, fun _ => 1), ⟨⟨ha1, haB⟩, Set.mem_insert _ _⟩, rfl⟩
      have hvχ : giVec B edge F χmax n (fun χ => χ) a ∈ S :=
        Submodule.subset_span ⟨(a, fun χ => χ), ⟨⟨ha1, haB⟩, Set.mem_insert_of_mem _ rfl⟩, rfl⟩
      rw [giVec_one hb hF χmax hmax ha1 (by omega)] at hv1
      rw [giVec_id hb hF χmax hmax ha1 (by omega)] at hvχ
      have hD := Amom_det hb hF hFpos ha1 (show a ≤ B by omega)
      set A0 := Amom edge F n a 0
      set A1 := Amom edge F n a 1
      set A2 := Amom edge F n a 2
      set r := rowOne B a
      set m := rowMu B (invMean edge n) a
      have hD' : A0 * A2 - A1 ^ 2 ≠ 0 := hD.ne'
      have e1 : r = (A0 * A2 - A1 ^ 2)⁻¹ • (A2 • (A0 • r - A1 • m) - A1 • (A1 • r - A2 • m)) := by
        rw [show A2 • (A0 • r - A1 • m) - A1 • (A1 • r - A2 • m) = (A0 * A2 - A1 ^ 2) • r by
          module, smul_smul, inv_mul_cancel₀ hD', one_smul]
      have e2 : m = (A0 * A2 - A1 ^ 2)⁻¹ • (A1 • (A0 • r - A1 • m) - A0 • (A1 • r - A2 • m)) := by
        rw [show A1 • (A0 • r - A1 • m) - A0 • (A1 • r - A2 • m) = (A0 * A2 - A1 ^ 2) • m by
          module, smul_smul, inv_mul_cancel₀ hD', one_smul]
      constructor
      · rw [e1]
        exact Submodule.smul_mem _ _
          (Submodule.sub_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hvχ))
      · rw [e2]
        exact Submodule.smul_mem _ _
          (Submodule.sub_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hvχ))
    rintro _ (⟨a, haI, rfl⟩ | ⟨a, haI, rfl⟩)
    · exact (hrows a haI).1
    · exact (hrows a haI).2

end WeakLensingIACone

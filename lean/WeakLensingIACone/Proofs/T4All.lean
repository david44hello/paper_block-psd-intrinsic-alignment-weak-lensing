-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm4
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

public section
noncomputable section
namespace WeakLensingIACone

/-!
# Proofs of Theorem 4 (rows `thm4_*`)

Part 1: the unequal-time block kernel is PSD (and so is its real part); positive linear
congruence preserves PSD. Part 2: the rank-at-most-one NLA block, interior of the PSD cone, coherent
slices, piecewise-constant blocks. Part 3: the Monte Carlo p-value is calibrated under iid.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ComplexOrder

/-! ## Part 1: kernel PSD -/

private lemma kernel_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {R m : ℕ} (X : Fin R → Ω → Fin m → ℂ) (hX : ∀ r i, MemLp (fun ω => X r ω i) 2 P)
    (a b : Fin R × Fin m) :
    Integrable (fun ω => X a.1 ω a.2 * (starRingEnd ℂ) (X b.1 ω b.2)) P := by
  have h2 : MemLp (fun ω => (starRingEnd ℂ) (X b.1 ω b.2)) 2 P := (hX b.1 b.2).star
  exact (hX a.1 a.2).integrable_mul h2

private lemma kernel_quad {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {R m : ℕ} (X : Fin R → Ω → Fin m → ℂ) (hX : ∀ r i, MemLp (fun ω => X r ω i) 2 P)
    (x : Fin R × Fin m → ℂ) :
    star x ⬝ᵥ (blockKernel P X *ᵥ x) =
      ((∫ ω, Complex.normSq (∑ a, star (x a) * X a.1 ω a.2) ∂P : ℝ) : ℂ) := by
  have hint := kernel_integrable P X hX
  rw [← integral_complex_ofReal]
  have hpt : ∀ ω, ((Complex.normSq (∑ a, star (x a) * X a.1 ω a.2) : ℝ) : ℂ) =
      ∑ a, ∑ b, star (x a) * (X a.1 ω a.2 * (starRingEnd ℂ) (X b.1 ω b.2) * x b) := by
    intro ω
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, Complex.star_def, Complex.conj_conj]
    ring
  simp_rw [hpt]
  simp only [blockKernel, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, integral_mul_const]
    · intro b _
      exact ((hint a b).mul_const _).const_mul _
  · intro a _
    exact integrable_finsetSum _ fun b _ => ((hint a b).mul_const _).const_mul _

theorem thm4_1_kernel_psd_proved {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P]
    {R m : ℕ} (X : Fin R → Ω → Fin m → ℂ) (hX : ∀ r i, MemLp (fun ω => X r ω i) 2 P) :
    (blockKernel P X).PosSemidef ∧ ((blockKernel P X).map Complex.re).PosSemidef := by
  have hHerm : (blockKernel P X).IsHermitian := by
    refine Matrix.IsHermitian.ext fun a b => ?_
    simp only [blockKernel, Matrix.of_apply]
    rw [Complex.star_def, ← integral_conj]
    congr 1
    funext ω
    rw [map_mul, Complex.conj_conj, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x => ?_⟩
    rw [kernel_quad P X hX x, Complex.zero_le_real]
    exact integral_nonneg fun ω => Complex.normSq_nonneg _
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.ext fun a b => ?_, fun x => ?_⟩
    · simp only [Matrix.map_apply, star_trivial]
      rw [← hHerm.apply a b, Complex.star_def, Complex.conj_re]
    · have hre_eq : star x ⬝ᵥ ((blockKernel P X).map Complex.re *ᵥ x) =
          (star (fun a => (x a : ℂ)) ⬝ᵥ (blockKernel P X *ᵥ fun a => (x a : ℂ))).re := by
        simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, star_trivial,
          Complex.star_def, Complex.conj_ofReal, Complex.re_sum, Complex.re_ofReal_mul,
          Complex.re_mul_ofReal]
      rw [hre_eq, kernel_quad P X hX, Complex.ofReal_re]
      exact integral_nonneg fun ω => Complex.normSq_nonneg _

/-! ## Part 1: congruence -/

theorem thm4_1_congruence_proved {n B : Type*} [Fintype n] [Fintype B] (μ : Measure ℝ)
    (Mk : ℝ → Matrix n n ℝ) (W : ℝ → Matrix B n ℝ) (hM : ∀ k, (Mk k).PosSemidef)
    (hint : ∀ i j, Integrable (fun k => (W k * Mk k * (W k).transpose) i j) μ) :
    (Matrix.of fun i j => ∫ k, (W k * Mk k * (W k).transpose) i j ∂μ).PosSemidef := by
  have hA : ∀ k, (W k * Mk k * (W k).transpose).PosSemidef := fun k => by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hM k).mul_mul_conjTranspose_same (W k)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x => ?_⟩
  · simp only [star_trivial, Matrix.of_apply]
    congr 1
    funext k
    simpa using (hA k).1.apply i j
  · have hrw : star x ⬝ᵥ ((Matrix.of fun i j => ∫ k, (W k * Mk k * (W k).transpose) i j ∂μ) *ᵥ x)
        = ∫ k, star x ⬝ᵥ ((W k * Mk k * (W k).transpose) *ᵥ x) ∂μ := by
      simp only [dotProduct, mulVec, Matrix.of_apply]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, integral_finsetSum]
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_mul_const]
        · intro j _
          exact (hint i j).mul_const _
      · intro i _
        exact (integrable_finsetSum _ fun j _ => (hint i j).mul_const _).const_mul _
    rw [hrw]
    exact integral_nonneg fun k => (hA k).dotProduct_mulVec_nonneg x

/-! ## Part 2(a): the NLA block -/

theorem thm4_2a_nla_proved (Pdd C₁ : ℝ) :
    (nlaBlock Pdd C₁).det = 0 ∧ (0 ≤ Pdd → (nlaBlock Pdd C₁).PosSemidef) ∧
      ¬ (nlaBlock Pdd C₁).PosDef := by
  have hdet : (nlaBlock Pdd C₁).det = 0 := by
    simp only [nlaBlock, Matrix.det_fin_two_of]
    ring
  refine ⟨hdet, fun hP => ?_, fun hPD => ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · refine Matrix.IsHermitian.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [nlaBlock]
    · simp only [nlaBlock, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      nlinarith [mul_nonneg hP (sq_nonneg (x 0 + C₁ * x 1))]
  · have := hPD.det_pos
    rw [hdet] at this
    exact lt_irrefl _ this

/-! ## Part 2(a): interior -/

private lemma posDef_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (hH : M.IsHermitian)
    (h0 : 0 < M 0 0) (hd : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx => ?_⟩
  have h10 : M 1 0 = M 0 1 := by simpa using hH.apply 0 1
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial]
  rw [h10] at hd ⊢
  by_cases h1 : x 1 = 0
  · have h0' : x 0 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i
      · simpa using h
      · simpa using h1
    rw [h1]
    nlinarith [mul_pos h0 (mul_pos (sq_pos_of_ne_zero h0') (sq_pos_of_ne_zero h0')),
      sq_pos_of_ne_zero h0', mul_pos h0 (sq_pos_of_ne_zero h0')]
  · nlinarith [mul_pos hd (sq_pos_of_ne_zero h1), sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]

theorem thm4_2a_interior_proved (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosSemidef)
    (hdet : 0 < M.det) (pB : ℝ) (hpB : 0 < pB) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ M' : Matrix (Fin 2) (Fin 2) ℝ, M'.IsHermitian → (∀ i j, |M' i j - M i j| < ε) →
        M'.PosDef) ∧
      ∀ p : ℝ, |p - pB| < ε → 0 < p := by
  have hPD : M.PosDef := hM.posDef_iff_det_ne_zero.mpr hdet.ne'
  let S : Set (Fin 2 → Fin 2 → ℝ) :=
    {N | 0 < N 0 0} ∩ {N | 0 < N 0 0 * N 1 1 - N 0 1 * N 1 0}
  have hS : IsOpen S := by
    refine IsOpen.inter (isOpen_lt continuous_const ?_) (isOpen_lt continuous_const ?_) <;>
      fun_prop
  have hMS : (fun i j => M i j : Fin 2 → Fin 2 → ℝ) ∈ S := by
    refine ⟨hPD.diag_pos, ?_⟩
    rw [Matrix.det_fin_two] at hdet
    exact hdet
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS _ hMS
  refine ⟨min ε pB, lt_min hε hpB, fun M' hH' hclose => ?_, fun p hp => ?_⟩
  · have hmem : (fun i j => M' i j : Fin 2 → Fin 2 → ℝ) ∈ S := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [dist_pi_lt_iff hε]
      intro j
      rw [Real.dist_eq]
      exact lt_of_lt_of_le (hclose i j) (min_le_left _ _)
    exact posDef_fin_two M' hH' hmem.1 hmem.2
  · have h1 := lt_of_lt_of_le hp (min_le_right _ _)
    have h2 := neg_abs_le (p - pB)
    linarith

/-! ## Part 2(a): coherent slices -/

theorem thm4_2a_coherent_proved :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosDef ∧ (Matrix.fromBlocks M M M M).PosSemidef ∧
      ¬ (Matrix.fromBlocks M M M M).PosDef := by
  refine ⟨1, Matrix.PosDef.one, ?_, fun hPD => ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one
      (by simp) Matrix.isHermitian_one, fun x => ?_⟩
    simp only [Matrix.fromBlocks_mulVec, Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two, Pi.star_apply, star_trivial, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Function.comp_apply]
    nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
      sq_nonneg (x (Sum.inl 1) + x (Sum.inr 1))]
  · let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
    have hv : v ≠ 0 := by
      intro h
      have := congrFun h (Sum.inl 0)
      simp [v] at this
    have := hPD.dotProduct_mulVec_pos hv
    simp only [Matrix.fromBlocks_mulVec, Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two, Pi.star_apply, star_trivial, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Function.comp_apply, v] at this
    norm_num at this

/-! ## Part 2(b): piecewise-constant blocks -/

theorem thm4_2b_blocks_proved {α : Type*} {K : Type*} (blk : K → Matrix (Fin 2) (Fin 2) ℝ)
    (pB : K → ℝ) (hblk : ∀ k, (blk k).PosSemidef) (hpB : ∀ k, 0 ≤ pB k) (assign : α → K) :
    ∀ x, (blk (assign x)).PosSemidef ∧ 0 ≤ pB (assign x) :=
  fun _ => ⟨hblk _, hpB _⟩

/-! ## Part 3: calibration of the Monte Carlo p-value -/

open Classical in
/-- The p-value of index `i` against the other `N` entries. -/
private def pAt {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  (1 + ((Finset.univ.filter fun m : Fin (N + 1) => m ≠ i ∧ t i ≤ t m).card : ℝ)) / (1 + N)

private lemma pcal_swap {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    pcal (fun m => t (Equiv.swap 0 i m)) = pAt t i := by
  classical
  unfold pcal pAt
  congr 3
  refine Finset.card_nbij' (fun m => Equiv.swap 0 i m) (fun m => Equiv.swap 0 i m)
    ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Equiv.swap_apply_left] at hm ⊢
    refine ⟨?_, hm.2⟩
    intro h
    apply hm.1
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
    exact h
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Equiv.swap_apply_left, Equiv.swap_apply_self] at hm ⊢
    refine ⟨?_, hm.2⟩
    intro h
    apply hm.1
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact h
  · intro m _
    exact Equiv.swap_apply_self _ _ _
  · intro m _
    exact Equiv.swap_apply_self _ _ _

private lemma pAt_pos {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : 0 < pAt t i := by
  unfold pAt
  positivity

private lemma card_pAt_le {N : ℕ} (t : Fin (N + 1) → ℝ) (α : ℝ) (hα : 0 ≤ α) :
    (((Finset.univ.filter fun i => pAt t i ≤ α).card : ℕ) : ℝ) ≤ α * (N + 1) := by
  classical
  set S := Finset.univ.filter fun i => pAt t i ≤ α with hSdef
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image S t hS
  have hpi : pAt t i ≤ α := (Finset.mem_filter.mp hiS).2
  set C := Finset.univ.filter fun m : Fin (N + 1) => m ≠ i ∧ t i ≤ t m with hCdef
  have hsub : S.erase i ⊆ C := by
    intro m hm
    rw [Finset.mem_erase] at hm
    rw [hCdef, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hm.1, hmin m hm.2⟩
  have hcard : S.card ≤ C.card + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hiS
    omega
  have hpAt : pAt t i = (1 + (C.card : ℝ)) / (1 + N) := by
    unfold pAt
    rw [hCdef]
  rw [hpAt, div_le_iff₀ (by positivity)] at hpi
  have hcard' : (S.card : ℝ) ≤ C.card + 1 := by exact_mod_cast hcard
  linarith

private lemma measurable_pcal {N : ℕ} : Measurable (pcal : (Fin (N + 1) → ℝ) → ℝ) := by
  classical
  have hcard : (fun t : Fin (N + 1) → ℝ =>
      (((Finset.univ.filter fun m : Fin (N + 1) => m ≠ 0 ∧ t 0 ≤ t m).card : ℕ) : ℝ)) =
      fun t => ∑ m : Fin (N + 1), if m ≠ 0 ∧ t 0 ≤ t m then (1 : ℝ) else 0 := by
    funext t
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  have hmc : Measurable (fun t : Fin (N + 1) → ℝ =>
      (((Finset.univ.filter fun m : Fin (N + 1) => m ≠ 0 ∧ t 0 ≤ t m).card : ℕ) : ℝ)) := by
    rw [hcard]
    refine Finset.measurable_sum _ fun m _ => Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_le (measurable_pi_apply 0)
      (measurable_pi_apply m))
  unfold pcal
  convert (measurable_const.add hmc).div_const ((1 : ℝ) + N) using 2

private lemma law_swap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (T : Fin (N + 1) → Ω → ℝ) (hTm : ∀ m, Measurable (T m))
    (hind : iIndepFun T P) (hid : ∀ m, IdentDistrib (T m) (T 0) P P) (σ : Equiv.Perm (Fin (N + 1))) :
    P.map (fun ω m => T (σ m) ω) = P.map (fun ω m => T m ω) := by
  have hσ : iIndepFun (fun m => T (σ m)) P := hind.precomp σ.injective
  rw [hσ.map_fun_eq_pi_map (fun m => (hTm (σ m)).aemeasurable),
    hind.map_fun_eq_pi_map (fun m => (hTm m).aemeasurable)]
  congr 1
  funext m
  rw [(hid (σ m)).map_eq, (hid m).map_eq]

theorem thm4_3_calibration_proved {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    {N : ℕ} (T : Fin (N + 1) → Ω → ℝ) (hTm : ∀ m, Measurable (T m))
    (hind : iIndepFun T P) (hid : ∀ m, IdentDistrib (T m) (T 0) P P) (α : ℝ) :
    P {ω | pcal (fun m => T m ω) ≤ α} ≤ ENNReal.ofReal α := by
  classical
  -- the negative-level case: the event is empty
  rcases lt_or_ge α 0 with hα | hα
  · have hempty : {ω | pcal (fun m => T m ω) ≤ α} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have := pAt_pos (fun m => T m ω) 0
      rw [← pcal_swap] at this
      simp only [Equiv.swap_self, Equiv.refl_apply] at this
      linarith
    rw [hempty, measure_empty]
    exact zero_le
  have hTvec : Measurable (fun ω m => T m ω) := Measurable.of_eval hTm
  have hpm : MeasurableSet {t : Fin (N + 1) → ℝ | pcal t ≤ α} :=
    measurableSet_le measurable_pcal measurable_const
  set E := {ω | pcal (fun m => T m ω) ≤ α} with hEdef
  set A : Fin (N + 1) → Set Ω := fun i => {ω | pAt (fun m => T m ω) i ≤ α} with hAdef
  -- exchangeability: every `A i` has the probability of `E`
  have hAeq : ∀ i, A i = (fun ω m => T (Equiv.swap 0 i m) ω) ⁻¹' {t | pcal t ≤ α} := by
    intro i
    ext ω
    simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [pcal_swap (fun m => T m ω) i]
  have hAmeas : ∀ i, MeasurableSet (A i) := by
    intro i
    rw [hAeq i]
    exact (Measurable.of_eval fun m => hTm _) hpm
  have hPA : ∀ i, P (A i) = P E := by
    intro i
    rw [hAeq i, ← Measure.map_apply (Measurable.of_eval fun m => hTm _) hpm,
      law_swap P T hTm hind hid, Measure.map_apply hTvec hpm]
    rfl
  -- deterministic count, integrated
  have hsum : ∑ i, P (A i) ≤ ENNReal.ofReal (α * (N + 1)) := by
    calc ∑ i, P (A i) = ∫⁻ ω, ∑ i, (A i).indicator 1 ω ∂P := by
          rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (hAmeas i)]
          exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hAmeas i)).symm
      _ ≤ ∫⁻ _, ENNReal.ofReal (α * (N + 1)) ∂P := by
          refine lintegral_mono fun ω => ?_
          have hpt : ∑ i, (A i).indicator (1 : Ω → ENNReal) ω =
              (((Finset.univ.filter fun i => pAt (fun m => T m ω) i ≤ α).card : ℕ) : ENNReal) := by
            simp only [Set.indicator_apply, hAdef, Set.mem_ofPred_eq, Pi.one_apply]
            rw [Finset.sum_boole]
          rw [hpt, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (card_pAt_le _ α hα)
      _ = ENNReal.ofReal (α * (N + 1)) := by
          rw [lintegral_const, measure_univ, mul_one]
  simp only [hPA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [ENNReal.ofReal_mul hα, mul_comm (ENNReal.ofReal α)] at hsum
  have hN : ENNReal.ofReal ((N : ℝ) + 1) = ((N + 1 : ℕ) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  rw [hN] at hsum
  exact (ENNReal.mul_le_mul_iff_right (by positivity) (ENNReal.natCast_ne_top _)).mp hsum

end WeakLensingIACone

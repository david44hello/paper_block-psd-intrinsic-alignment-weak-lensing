-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Lifts
public import WeakLensingIACone.Proofs.T5Integrals
public import WeakLensingIACone.Proofs.T5Rank

/-!
# Proofs of the Theorem 5 generic rank equalities and real-space dual-cone lifts
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ComplexOrder

private lemma edge_lt_of_lt {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n) {i j : ℕ} (hij : i < j) (hj : j ≤ B) :
    edge i < edge j := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases h : i = k
    · subst h; exact hb.edge_lt i (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (hb.edge_lt k (by omega))

private lemma edge_pos_of_le {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n) {i : ℕ} (hi : i ≤ B) : 0 < edge i := by
  cases i with
  | zero => exact hb.edge_pos
  | succ k => exact lt_trans hb.edge_pos (edge_lt_of_lt hb (Nat.succ_pos k) hi)

private lemma invMean_lt_inv_edge {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n) {b : ℕ} (hb1 : 1 ≤ b) (hbB : b ≤ B) :
    invMean edge n b < (edge (b - 1))⁻¹ := by
  have he_lt : edge (b - 1) < edge b := by
    have := hb.edge_lt (b - 1) (by omega)
    rwa [Nat.sub_add_cancel hb1] at this
  have he0 : 0 < edge (b - 1) := edge_pos_of_le hb (by omega)
  have hnb_int : IntervalIntegrable (n b) volume (edge (b - 1)) (edge b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le he_lt.le).mpr (hb.integrable b hb1 hbB)
  have hinv_cont : ContinuousOn (fun χ' : ℝ => χ'⁻¹) (Set.uIcc (edge (b - 1)) (edge b)) := by
    rw [Set.uIcc_of_le he_lt.le]
    exact fun χ' hχ' => continuousAt_inv₀ (ne_of_gt (lt_of_lt_of_le he0 hχ'.1)) |>.continuousWithinAt
  have hdiv_int : IntervalIntegrable (fun χ' => n b χ' / χ') volume (edge (b - 1)) (edge b) := by
    simpa [div_eq_mul_inv] using hnb_int.mul_continuousOn hinv_cont
  have hdiff_int : IntervalIntegrable (fun χ' => n b χ' * ((edge (b - 1))⁻¹ - χ'⁻¹))
      volume (edge (b - 1)) (edge b) := by
    have h1 : IntervalIntegrable (fun χ' => n b χ' * (edge (b - 1))⁻¹) volume (edge (b - 1)) (edge b) :=
      hnb_int.mul_const _
    simpa [mul_sub, div_eq_mul_inv] using h1.sub hdiv_int
  have hdiff_eq : (edge (b - 1))⁻¹ - invMean edge n b =
      ∫ χ' in edge (b - 1)..edge b, n b χ' * ((edge (b - 1))⁻¹ - χ'⁻¹) := by
    have h1 : ∫ χ' in edge (b - 1)..edge b, n b χ' * (edge (b - 1))⁻¹ = (edge (b - 1))⁻¹ := by
      rw [intervalIntegral.integral_mul_const, hb.mass b hb1 hbB, one_mul]
    calc (edge (b - 1))⁻¹ - invMean edge n b
        = (∫ χ' in edge (b - 1)..edge b, n b χ' * (edge (b - 1))⁻¹) -
            ∫ χ' in edge (b - 1)..edge b, n b χ' / χ' := by rw [h1, invMean]
      _ = ∫ χ' in edge (b - 1)..edge b, (n b χ' * (edge (b - 1))⁻¹ - n b χ' / χ') :=
            (intervalIntegral.integral_sub (hnb_int.mul_const _) hdiv_int).symm
      _ = ∫ χ' in edge (b - 1)..edge b, n b χ' * ((edge (b - 1))⁻¹ - χ'⁻¹) := by
            congr 1; ext χ'; ring
  have hpos_int : 0 < ∫ χ' in edge (b - 1)..edge b, n b χ' * ((edge (b - 1))⁻¹ - χ'⁻¹) := by
    have hnonneg : ∀ᵐ χ' ∂volume, χ' ∈ Set.Ioc (edge (b - 1)) (edge b) →
        0 ≤ n b χ' * ((edge (b - 1))⁻¹ - χ'⁻¹) := Filter.Eventually.of_forall fun χ' hχ' => by
      have hlt : χ'⁻¹ < (edge (b - 1))⁻¹ := inv_strictAnti₀ he0 hχ'.1
      exact mul_nonneg (hb.nonneg b χ') (sub_nonneg.mpr hlt.le)
    rw [intervalIntegral.integral_of_le he_lt.le]
    have hnn : 0 ≤ ∫ χ' in Set.Ioc (edge (b - 1)) (edge b), n b χ' * ((edge (b - 1))⁻¹ - χ'⁻¹) :=
      setIntegral_nonneg measurableSet_Ioc (fun χ' hχ' =>
        mul_nonneg (hb.nonneg b χ') (sub_nonneg.mpr (inv_strictAnti₀ he0 hχ'.1).le))
    refine lt_of_le_of_ne hnn fun hzero => ?_
    have hae : (fun χ' => n b χ' * ((edge (b - 1))⁻¹ - χ'⁻¹)) =ᵐ[volume.restrict (Set.Ioc (edge (b - 1)) (edge b))] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae]
      · exact hzero.symm
      · exact (ae_restrict_iff' measurableSet_Ioc).mpr hnonneg
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le he_lt.le).mp hdiff_int
    have hae_nb : n b =ᵐ[volume.restrict (Set.Ioc (edge (b - 1)) (edge b))] 0 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with χ' hχ' hmem
      have hne : (edge (b - 1))⁻¹ - χ'⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (inv_strictAnti₀ he0 hmem.1))
      exact (mul_eq_zero.mp hχ').resolve_right hne
    have hmass0 : ∫ χ' in edge (b - 1)..edge b, n b χ' = 0 := by
      rw [intervalIntegral.integral_of_le he_lt.le,
        setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hae_nb)]
      exact integral_zero _ _
    linarith [hb.mass b hb1 hbB]
  linarith

theorem thm5_2a_generic_proved {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Ioi 0)) (hFpos : ∀ χ, 0 < χ → 0 < F χ)
    (χmax : ℝ) (hmax : edge B ≤ χmax) (hB : 2 ≤ B) :
    let v := fun a => giVec B edge F χmax n (fun _ => 1) a
    (∀ a ∈ Set.Icc 1 (B - 1), v a ≠ 0) ∧
    Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1))) = B - 1 ∧
    Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1)))ᗮ = (B - 1).choose 2 := by
  have hv_ne : ∀ a ∈ Set.Icc 1 (B - 1), giVec B edge F χmax n (fun _ => 1) a ≠ 0 := by
    intro a ha
    have ha1 : 1 ≤ a := ha.1
    have haB : a < B := by have := ha.2; omega
    have hlt_a : edge (a - 1) < edge a := by
      have := hb.edge_lt (a - 1) (by omega)
      rwa [Nat.sub_add_cancel ha1] at this
    have he_pos : 0 < edge (a - 1) := edge_pos_of_le hb (by omega)
    -- Look at pair (a, B) since a < B
    let p : Pairs B := ⟨(⟨a, by omega⟩, ⟨B, by omega⟩), ⟨ha1, by simp [Fin.lt_def]; omega⟩⟩
    intro hzero
    have hp0 : (giVec B edge F χmax n (fun _ => 1) a) p = 0 := by simp [hzero]
    change (if p.1.1.val = a then gi edge F χmax n (fun _ => 1) a p.1.2.val else 0) = 0 at hp0
    simp only [p, ite_true] at hp0
    -- On [edge (a-1), edge a], lensKer F χmax n B χ = F χ * (1 - χ * invMean edge n B) > 0
    have hμ_lt : invMean edge n B < (edge (B - 1))⁻¹ := invMean_lt_inv_edge hb (by omega) le_rfl
    have h_eb : edge a ≤ edge (B - 1) := by
      by_cases hEq : a = B - 1
      · rw [hEq]
      · exact (edge_lt_of_lt hb (by omega) (by omega)).le
    have h_eb_pos : 0 < edge (B - 1) := edge_pos_of_le hb (by omega)
    have hker_pos : ∀ χ ∈ Set.Icc (edge (a - 1)) (edge a),
        0 < F χ * (1 - χ * invMean edge n B) / χ ^ 2 := by
      intro χ hχ
      have hχpos : 0 < χ := lt_of_lt_of_le he_pos hχ.1
      have hχle : χ ≤ edge (B - 1) := le_trans hχ.2 h_eb
      have hprod_lt : χ * invMean edge n B < 1 := by
        calc χ * invMean edge n B
            < χ * (edge (B - 1))⁻¹ := mul_lt_mul_of_pos_left hμ_lt hχpos
          _ ≤ edge (B - 1) * (edge (B - 1))⁻¹ := mul_le_mul_of_nonneg_right hχle (inv_nonneg.mpr h_eb_pos.le)
          _ = 1 := mul_inv_cancel₀ h_eb_pos.ne'
      exact div_pos (mul_pos (hFpos χ hχpos) (sub_pos.mpr hprod_lt)) (sq_pos_of_pos hχpos)
    have hgi_eq : gi edge F χmax n (fun _ => 1) a B =
        ∫ χ in Set.Ioc (edge (a - 1)) (edge a), n a χ * (F χ * (1 - χ * invMean edge n B) / χ ^ 2) := by
      unfold gi
      rw [intervalIntegral.integral_of_le hlt_a.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun χ hχ => ?_
      have hmem : χ ∈ Set.Icc (edge (a - 1)) (edge a) := ⟨hχ.1.le, hχ.2⟩
      rw [thm5_2b_kernel_proved hb F χmax hmax a B ha1 haB le_rfl χ hmem]
      ring
    have hcont_g : ContinuousOn (fun χ => F χ * (1 - χ * invMean edge n B) / χ ^ 2)
        (Set.Icc (edge (a - 1)) (edge a)) := by
      have hsub : Set.Icc (edge (a - 1)) (edge a) ⊆ Set.Ioi 0 :=
        fun χ hχ => lt_of_lt_of_le he_pos hχ.1
      refine ((hF.mono hsub).mul (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))).div
        (continuousOn_pow 2) fun χ hχ => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le he_pos hχ.1))
    have hint_gi : IntegrableOn (fun χ => n a χ * (F χ * (1 - χ * invMean edge n B) / χ ^ 2))
        (Set.Ioc (edge (a - 1)) (edge a)) volume := by
      have hna := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt_a.le).mpr (hb.integrable a ha1 (by omega))
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hlt_a.le]
      exact hna.mul_continuousOn (by rwa [Set.uIcc_of_le hlt_a.le])
    have hae_zero : (fun χ => n a χ * (F χ * (1 - χ * invMean edge n B) / χ ^ 2)) =ᵐ[
        volume.restrict (Set.Ioc (edge (a - 1)) (edge a))] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae _ hint_gi]
      · linarith [hgi_eq, hp0]
      · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun χ hχ =>
          mul_nonneg (hb.nonneg a χ) (hker_pos χ ⟨hχ.1.le, hχ.2⟩).le)
    have hae_na : n a =ᵐ[volume.restrict (Set.Ioc (edge (a - 1)) (edge a))] 0 := by
      filter_upwards [hae_zero, ae_restrict_mem measurableSet_Ioc] with χ hχ hmem
      exact (mul_eq_zero.mp hχ).resolve_right (ne_of_gt (hker_pos χ ⟨hmem.1.le, hmem.2⟩))
    have hmass0 : ∫ χ in edge (a - 1)..edge a, n a χ = 0 := by
      rw [intervalIntegral.integral_of_le hlt_a.le,
        setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hae_na)]
      exact integral_zero _ _
    linarith [hb.mass a ha1 (by omega)]
  have hrank := (thm5_2a_rank_proved (B := B) edge F χmax n).2.2.2 hv_ne
  exact ⟨hv_ne, hrank.1, hrank.2⟩

theorem thm5_2b_exact_from_bins_proved {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ}
    (hb : DisjointBins B edge n) (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Ioi 0))
    (hFpos : ∀ χ, 0 < χ → 0 < F χ) (χmax : ℝ) (hmax : edge B ≤ χmax) (hB : 2 ≤ B) :
    let S := Submodule.span ℝ {v : PairSpace B | ∃ a ∈ Set.Icc 1 (B - 1),
      ∃ P : ℝ → ℝ,
        IntervalIntegrable (fun χ => F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) ∧
        IntervalIntegrable (fun χ => χ * F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) ∧
        v = giVec B edge F χmax n P a}
    S = giSpan B (invMean edge n) ∧
    Module.finrank ℝ S = 2 * B - 3 ∧ Module.finrank ℝ Sᗮ = (B - 2).choose 2 := by
  intro S
  have hS_eq : S = giSpan B (invMean edge n) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v ⟨a, ha, P, hi0, hi1, rfl⟩
      have hrank := (thm5_2b_rank_proved hb F χmax hmax hB
        (fun P' a' b' h1 h2 h3 h0 h1' => thm5_2b_moments_proved hb F χmax hmax P' a' b' h1 h2 h3 h0 h1')).1
      exact hrank a ha P (by simpa using hi0) (by simpa using hi1)
    · rw [← thm5_2b_generic_proved hb F hF hFpos χmax hmax hB]
      refine Submodule.span_mono ?_
      rintro _ ⟨⟨a, P⟩, ⟨ha, hP⟩, rfl⟩
      have ha1 : 1 ≤ a := ha.1
      have haB : a < B := by have := ha.2; omega
      have hlt_a : edge (a - 1) < edge a := by
        have := hb.edge_lt (a - 1) (by omega)
        rwa [Nat.sub_add_cancel ha1] at this
      have he_pos : 0 < edge (a - 1) := edge_pos_of_le hb (by omega)
      have hna : IntervalIntegrable (n a) volume (edge (a - 1)) (edge a) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hlt_a.le).mpr (hb.integrable a ha1 (by omega))
      have hsub : Set.Icc (edge (a - 1)) (edge a) ⊆ Set.Ioi 0 :=
        fun χ hχ => lt_of_lt_of_le he_pos hχ.1
      have hPcont : ContinuousOn P (Set.Icc (edge (a - 1)) (edge a)) := by
        rcases hP with rfl | rfl
        · exact continuousOn_const
        · exact continuousOn_id
      have hIntm : ∀ m : ℕ, IntervalIntegrable
          (fun χ => χ ^ m * F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) := by
        intro m
        have hcont : ContinuousOn (fun χ => χ ^ m * F χ * P χ / χ ^ 2)
            (Set.uIcc (edge (a - 1)) (edge a)) := by
          rw [Set.uIcc_of_le hlt_a.le]
          exact (((continuousOn_pow m).mul (hF.mono hsub)).mul hPcont).div
            (continuousOn_pow 2) fun χ hχ => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le he_pos hχ.1))
        exact (hna.mul_continuousOn hcont).congr fun χ _ => by ring
      exact ⟨a, ha, P, by simpa using hIntm 0, by simpa using hIntm 1, rfl⟩
  have hμ_step := (thm5_2b_mu_strict_proved hb).1
  have hμ : ∀ b c, 2 ≤ b → b < c → c ≤ B → invMean edge n c < invMean edge n b := by
    intro b c hb2 hbc hcB
    induction c with
    | zero => omega
    | succ k ih =>
      by_cases h : b = k
      · subst h; exact hμ_step b (by omega) (by omega)
      · exact lt_trans (hμ_step k (by omega) (by omega)) (ih (by omega) (by omega))
  have hex := thm5_2b_exact_proved B hB (invMean edge n) hμ
  rw [hS_eq]
  exact ⟨rfl, hex.1, hex.2⟩

theorem thm5_dual_realspace_proved {B D : ℕ} {K : Type*} [Fintype K]
    (U : Submodule ℝ (PairSpace B)) (H : Matrix (Fin D) (Pairs B ⊕ Fin B) ℝ)
    (xGI xII xIIB : K → EuclideanSpace ℝ (Pairs B ⊕ Fin B))
    (hGI : ∀ k, offPart B (xGI k) ∈ U)
    (hII : ∀ k p, xII k (Sum.inl p) = 0) (hIIB : ∀ k p, xIIB k (Sum.inl p) = 0)
    (v : EuclideanSpace ℝ (Pairs B ⊕ Fin B)) (hv0 : ∀ i, v (Sum.inr i) = 0)
    (hv : offPart B v ∈ Uᗮ) (u : EuclideanSpace ℝ (Fin D))
    (hu : Matrix.toEuclideanLin H.transpose u = v)
    (L : Matrix (Fin D) (Fin D) ℝ) (hL : IsUnit L.det) (c : ℝ) :
    let lam := c • Matrix.toEuclideanLin L.transpose u
    let w := fun x => Matrix.toEuclideanLin L⁻¹ (Matrix.toEuclideanLin H x)
    DualFeasible2 (fun k => w (xGI k)) (fun k => w (xII k)) (fun k => w (xIIB k)) lam 0 ∧
      ∀ k, ⟪lam, w (xII k)⟫ = 0 ∧ ⟪lam, w (xGI k)⟫ = 0 ∧ ⟪lam, w (xIIB k)⟫ = 0 := by
  intro lam w
  have hinner : ∀ x : EuclideanSpace ℝ (Pairs B ⊕ Fin B), ⟪lam, w x⟫ = c * ⟪v, x⟫ := by
    intro x
    have hLmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL
    have h1 : ⟪Matrix.toEuclideanLin L.transpose u,
        Matrix.toEuclideanLin L⁻¹ (Matrix.toEuclideanLin H x)⟫ =
        ⟪u, Matrix.toEuclideanLin H x⟫ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        star_trivial]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hLmul,
        Matrix.one_mulVec]
    have h2 : ⟪u, Matrix.toEuclideanLin H x⟫ = ⟪v, x⟫ := by
      rw [← hu]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        star_trivial]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [real_inner_smul_left, h1, h2]
  have hv_xII : ∀ k, ⟪v, xII k⟫ = 0 := by
    intro k
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type]
    have h1 : ∑ p : Pairs B, (xII k).ofLp (Sum.inl p) * v.ofLp (Sum.inl p) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [hII k p]
    have h2 : ∑ i : Fin B, (xII k).ofLp (Sum.inr i) * v.ofLp (Sum.inr i) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hv0 i]
    linarith
  have hv_xIIB : ∀ k, ⟪v, xIIB k⟫ = 0 := by
    intro k
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type]
    have h1 : ∑ p : Pairs B, (xIIB k).ofLp (Sum.inl p) * v.ofLp (Sum.inl p) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [hIIB k p]
    have h2 : ∑ i : Fin B, (xIIB k).ofLp (Sum.inr i) * v.ofLp (Sum.inr i) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hv0 i]
    linarith
  have hv_xGI : ∀ k, ⟪v, xGI k⟫ = 0 := by
    intro k
    have horth : ⟪offPart B v, offPart B (xGI k)⟫ = 0 :=
      (Submodule.mem_orthogonal' U (offPart B v)).mp hv (offPart B (xGI k)) (hGI k)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth ⊢
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type] at horth ⊢
    have h2 : ∑ i : Fin B, (xGI k).ofLp (Sum.inr i) * v.ofLp (Sum.inr i) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hv0 i]
    have h1 : ∑ p : Pairs B, (xGI k).ofLp (Sum.inl p) * v.ofLp (Sum.inl p) = 0 := by
      simpa [offPart] using horth
    linarith
  refine ⟨fun k => ?_, fun k => ⟨?_, ?_, ?_⟩⟩
  · rw [hinner, hinner, hinner, hv_xII k, hv_xIIB k, hv_xGI k]
    simp
  · rw [hinner, hv_xII k, mul_zero]
  · rw [hinner, hv_xGI k, mul_zero]
  · rw [hinner, hv_xIIB k, mul_zero]

theorem thm5_dual_realspace_obstruction_proved :
    (∀ {B D : ℕ} (H : Matrix (Fin D) (Pairs B ⊕ Fin B) ℝ),
      ¬ Function.Injective (Matrix.toEuclideanLin H) →
      ∃ v : EuclideanSpace ℝ (Pairs B ⊕ Fin B), v ≠ 0 ∧
        ∀ u : EuclideanSpace ℝ (Fin D), Matrix.toEuclideanLin H.transpose u ≠ v) ∧
    ∀ U : Submodule ℝ (PairSpace 3), Module.finrank ℝ U ≤ 2 →
      ∃ v : EuclideanSpace ℝ (Pairs 3 ⊕ Fin 3), v ≠ 0 ∧ (∀ i, v (Sum.inr i) = 0) ∧
        offPart 3 v ∈ Uᗮ ∧
        ∀ u : EuclideanSpace ℝ (Fin 1),
          Matrix.toEuclideanLin (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin 1) (Pairs 3 ⊕ Fin 3) ℝ).transpose u ≠ v := by
  constructor
  · intro B D H hnotinj
    have hker : ∃ v : EuclideanSpace ℝ (Pairs B ⊕ Fin B), v ≠ 0 ∧ Matrix.toEuclideanLin H v = 0 := by
      by_contra h
      push Not at h
      apply hnotinj
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      exact h v hv0 hv
    rcases hker with ⟨v, hv0, hHv⟩
    refine ⟨v, hv0, fun u hu => ?_⟩
    have hnorm : ⟪v, v⟫ = 0 := by
      rw [← hu]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        star_trivial]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hHv' : H *ᵥ (Hᵀ *ᵥ u.ofLp) = 0 := by
        have h1 : (Matrix.toEuclideanLin H (Matrix.toEuclideanLin Hᵀ u)).ofLp = 0 := by
          rw [hu, hHv]; rfl
        simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] using h1
      simp [hHv']
    exact hv0 (inner_self_eq_zero.mp hnorm)
  · intro U hU
    have hcard : Module.finrank ℝ (PairSpace 3) = 3 := by
      rw [finrank_euclideanSpace]
      have hc := (thm5_2_counts_proved 3).1
      simpa using hc
    have hsum := Submodule.finrank_add_finrank_orthogonal U
    have hperp_pos : 0 < Module.finrank ℝ Uᗮ := by omega
    have hne : ∃ w : PairSpace 3, w ∈ Uᗮ ∧ w ≠ 0 := by
      by_contra h
      push Not at h
      have hbot : Uᗮ = ⊥ := eq_bot_iff.mpr fun w hw => h w hw
      rw [hbot, finrank_bot] at hperp_pos
      omega
    rcases hne with ⟨w, hwU, hw0⟩
    let v : EuclideanSpace ℝ (Pairs 3 ⊕ Fin 3) :=
      WithLp.toLp 2 fun x => Sum.elim (fun p => w p) (fun _ => 0) x
    have hv_off : offPart 3 v = w := by ext p; rfl
    have hv_ne : v ≠ 0 := by
      intro hv0'
      apply hw0
      rw [← hv_off, hv0']
      ext p; rfl
    refine ⟨v, hv_ne, fun i => rfl, by rwa [hv_off], fun u hu => ?_⟩
    have hu0 : u 0 = 0 := by
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Pairs 3 ⊕ Fin 3) => z (Sum.inr (0 : Fin 3))) hu
      simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, v] using h1
    apply hv_ne
    rw [← hu]
    ext x
    simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hu0]

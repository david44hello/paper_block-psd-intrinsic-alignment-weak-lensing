-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm1
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Order.Compact

public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ComplexOrder

/-! ## Basic closure properties of `KGG` -/

section KGGBasic

variable {B : ℕ}

private lemma ae_mem_Icc {ν : Measure ℝ} {a c : ℝ} (hν : ν (Set.Icc a c)ᶜ = 0) :
    ∀ᵐ χ ∂ν, χ ∈ Set.Icc a c := by
  rw [ae_iff]; exact hν

private lemma integrable_of_contOn {ν : Measure ℝ} [IsFiniteMeasure ν] {a c : ℝ}
    (hν : ν (Set.Icc a c)ᶜ = 0) {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc a c)) : Integrable f ν := by
  have h1 : IntegrableOn f (Set.Icc a c) ν := hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc hν)] at h1

private lemma entry_contOn {q : ℝ → Fin B → ℝ} {a c : ℝ} (hq : ContinuousOn q (Set.Icc a c))
    (i j : Fin B) : ContinuousOn (fun χ => q χ i * q χ j) (Set.Icc a c) :=
  ((continuous_apply i).comp_continuousOn hq).mul ((continuous_apply j).comp_continuousOn hq)

private lemma KGG_zero (q : ℝ → Fin B → ℝ) (a c : ℝ) :
    (0 : Matrix (Fin B) (Fin B) ℝ) ∈ KGG q a c :=
  ⟨0, inferInstance, by simp, by ext i j; simp⟩

private lemma KGG_add {q : ℝ → Fin B → ℝ} {a c : ℝ} (hq : ContinuousOn q (Set.Icc a c))
    {X Y : Matrix (Fin B) (Fin B) ℝ} (hX : X ∈ KGG q a c) (hY : Y ∈ KGG q a c) :
    X + Y ∈ KGG q a c := by
  obtain ⟨ν₁, h₁, hν₁, rfl⟩ := hX
  obtain ⟨ν₂, h₂, hν₂, rfl⟩ := hY
  refine ⟨ν₁ + ν₂, inferInstance, by simp [hν₁, hν₂], ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply]
  rw [integral_add_measure (integrable_of_contOn hν₁ (entry_contOn hq i j))
    (integrable_of_contOn hν₂ (entry_contOn hq i j))]

private lemma KGG_smul {q : ℝ → Fin B → ℝ} {a c : ℝ} {X : Matrix (Fin B) (Fin B) ℝ}
    (hX : X ∈ KGG q a c) {t : ℝ} (ht : 0 ≤ t) : t • X ∈ KGG q a c := by
  obtain ⟨ν, h, hν, rfl⟩ := hX
  refine ⟨ENNReal.ofReal t • ν, ⟨?_⟩, by simp [hν], ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, integral_smul_measure,
      ENNReal.toReal_ofReal ht, smul_eq_mul]

private lemma KGG_outer {q : ℝ → Fin B → ℝ} {a c χ0 : ℝ} (h0 : χ0 ∈ Set.Icc a c) :
    outerSelf (q χ0) ∈ KGG q a c := by
  refine ⟨Measure.dirac χ0, inferInstance, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    exact Set.indicator_of_notMem (by simpa using h0) _
  · ext i j
    simp [outerSelf, Matrix.vecMulVec_apply, integral_dirac]

private lemma KGG_sum {q : ℝ → Fin B → ℝ} {a c : ℝ} (hq : ContinuousOn q (Set.Icc a c))
    {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin B) (Fin B) ℝ)
    (hf : ∀ i ∈ s, f i ∈ KGG q a c) : ∑ i ∈ s, f i ∈ KGG q a c :=
  Finset.sum_induction f (· ∈ KGG q a c) (fun _ _ => KGG_add hq) (KGG_zero q a c) hf

private lemma KGG_congr {q Q : ℝ → Fin B → ℝ} {a c : ℝ} (h : Set.EqOn q Q (Set.Icc a c)) :
    KGG q a c = KGG Q a c := by
  ext X
  constructor
  · rintro ⟨ν, hfin, hν, rfl⟩
    refine ⟨ν, hfin, hν, ?_⟩
    ext i j
    simp only [Matrix.of_apply]
    refine integral_congr_ae ((ae_mem_Icc hν).mono fun χ hχ => ?_)
    simp [h hχ]
  · rintro ⟨ν, hfin, hν, rfl⟩
    refine ⟨ν, hfin, hν, ?_⟩
    ext i j
    simp only [Matrix.of_apply]
    refine integral_congr_ae ((ae_mem_Icc hν).mono fun χ hχ => ?_)
    simp [h hχ]

private lemma KGG_eq_zero_of_not_le {q : ℝ → Fin B → ℝ} {a c : ℝ} (hac : ¬ a ≤ c)
    {X : Matrix (Fin B) (Fin B) ℝ} (hX : X ∈ KGG q a c) : X = 0 := by
  obtain ⟨ν, hfin, hν, rfl⟩ := hX
  have : ν = 0 := by
    rw [Set.Icc_eq_empty hac, Set.compl_empty] at hν
    exact Measure.measure_univ_eq_zero.1 hν
  subst this
  ext i j; simp

end KGGBasic

/-! ## Linear algebra: rank-one matrices and the Carathéodory count -/

section LinAlg

variable {B : ℕ}

private lemma trace_outerSelf (v : Fin B → ℝ) : (outerSelf v).trace = ∑ i, v i * v i := by
  simp [outerSelf, Matrix.trace, Matrix.vecMulVec_apply]

private lemma trace_outerSelf_pos {v : Fin B → ℝ} (hv : v ≠ 0) : 0 < (outerSelf v).trace := by
  rw [trace_outerSelf]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hi' : v i ≠ 0 := hi
  exact lt_of_lt_of_le (mul_self_pos.2 hi')
    (Finset.single_le_sum (f := fun i => v i * v i) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i))

private lemma posSemidef_outerSelf (v : Fin B → ℝ) : (outerSelf v).PosSemidef := by
  simpa [outerSelf] using Matrix.posSemidef_vecMulVec_self_star v

/-- The linear map `M ↦ (s(i,j) ↦ M i j + M j i)`, injective on symmetric matrices. -/
private def symPart (B : ℕ) : Matrix (Fin B) (Fin B) ℝ →ₗ[ℝ] (Sym2 (Fin B) → ℝ) where
  toFun M z := Sym2.lift ⟨fun i j => M i j + M j i, fun i j => add_comm _ _⟩ z
  map_add' M M' := by
    funext z
    induction z using Sym2.ind
    simp only [Sym2.lift_mk, Matrix.add_apply, Pi.add_apply]
    ring
  map_smul' r M := by
    funext z
    induction z using Sym2.ind
    simp only [Sym2.lift_mk, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
    ring

private lemma card_le_of_affInd {ι : Type*} [Fintype ι] (z : ι → Matrix (Fin B) (Fin B) ℝ)
    (hz : AffineIndependent ℝ z) (hsym : ∀ i, (z i)ᵀ = z i) (htr : ∀ i, (z i).trace = 1) :
    Fintype.card ι ≤ (B + 1).choose 2 := by
  have hlin : LinearIndependent ℝ z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : ∑ i, g i = 0 := by
      have := congrArg Matrix.trace hg
      simpa [Matrix.trace_sum, Matrix.trace_smul, htr] using this
    have hw : (Finset.univ : Finset ι).weightedVSub z g = (0 : Matrix (Fin B) (Fin B) ℝ) := by
      rw [Finset.univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero g z hsum 0,
        Finset.weightedVSubOfPoint_apply]
      simpa using hg
    exact hz Finset.univ g hsum hw i (Finset.mem_univ i)
  have hdisj : Disjoint (Submodule.span ℝ (Set.range z)) (LinearMap.ker (symPart B)) := by
    rw [Submodule.disjoint_def]
    intro x hx hker
    have hxs : xᵀ = x := by
      clear hker
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hsym i
      | zero => simp
      | add y y' _ _ h h' => rw [Matrix.transpose_add, h, h']
      | smul r y _ h => rw [Matrix.transpose_smul, h]
    ext i j
    have h1 := congrFun (LinearMap.mem_ker.1 hker) s(i, j)
    have h2 := congrFun (congrFun hxs i) j
    simp only [symPart, LinearMap.coe_mk, AddHom.coe_mk, Sym2.lift_mk, Pi.zero_apply] at h1
    simp only [Matrix.transpose_apply] at h2
    simp only [Matrix.zero_apply]
    linarith
  have h3 := (hlin.map hdisj).fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card, Sym2.card] using h3

end LinAlg

/-! ## The finite cone with `n` generators, for a continuous nowhere-zero `Q` -/

section Internal

variable {B : ℕ}

/-- Nonnegative combinations of `n` rank-one rays `Q(χ_k) Q(χ_k)ᵀ` with `χ_k ∈ [a, c]`. -/
private def coneN (Q : ℝ → Fin B → ℝ) (a c : ℝ) (n : ℕ) : Set (Matrix (Fin B) (Fin B) ℝ) :=
  {X | ∃ t χ : Fin n → ℝ, (∀ k, 0 ≤ t k) ∧ (∀ k, χ k ∈ Set.Icc a c) ∧
    X = ∑ k, t k • outerSelf (Q (χ k))}

private lemma trace_comb (Q : ℝ → Fin B → ℝ) {n : ℕ} (t χ : Fin n → ℝ) :
    (∑ k, t k • outerSelf (Q (χ k))).trace = ∑ k, t k * (outerSelf (Q (χ k))).trace := by
  simp [Matrix.trace_sum, Matrix.trace_smul]

private lemma coneN_isClosed (Q : ℝ → Fin B → ℝ) (a c : ℝ) (hQ : Continuous Q)
    (hQ0 : ∀ χ ∈ Set.Icc a c, Q χ ≠ 0) (hac : a ≤ c) (n : ℕ) :
    IsClosed (coneN Q a c n) := by
  have hG : Continuous fun χ => outerSelf (Q χ) := by
    simp only [outerSelf]; exact Continuous.matrix_vecMulVec hQ hQ
  have hτc : Continuous fun χ => (outerSelf (Q χ)).trace := hG.matrix_trace
  obtain ⟨χm, hχm, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hac) hτc.continuousOn
  have hm : 0 < (outerSelf (Q χm)).trace := trace_outerSelf_pos (hQ0 χm hχm)
  refine isClosed_of_closure_subset fun x hx => ?_
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) → Matrix (Fin B) (Fin B) ℝ :=
    fun p => ∑ k, p.1 k • outerSelf (Q (p.2 k))
  have hΦ : Continuous Φ := continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp continuous_fst).smul
      (hG.comp ((continuous_apply k).comp continuous_snd))
  let R := (x.trace + 1) / (outerSelf (Q χm)).trace
  let P : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) R) ×ˢ
      (Set.univ.pi fun _ : Fin n => Set.Icc a c)
  have hPc : IsCompact P :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hK : IsClosed (Φ '' P) := (hPc.image hΦ).isClosed
  have hU : IsOpen {y : Matrix (Fin B) (Fin B) ℝ | y.trace < x.trace + 1} :=
    isOpen_lt continuous_id.matrix_trace continuous_const
  have hsub : {y : Matrix (Fin B) (Fin B) ℝ | y.trace < x.trace + 1} ∩ coneN Q a c n ⊆
      Φ '' P := by
    rintro y ⟨hy, t, χ, ht, hχ, rfl⟩
    refine ⟨(t, χ), ⟨fun k _ => ⟨ht k, ?_⟩, fun k _ => hχ k⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, trace_comb] at hy
    rw [le_div_iff₀ hm]
    calc t k * (outerSelf (Q χm)).trace ≤ t k * (outerSelf (Q (χ k))).trace :=
          mul_le_mul_of_nonneg_left (hmin (hχ k)) (ht k)
      _ ≤ ∑ k, t k * (outerSelf (Q (χ k))).trace :=
          Finset.single_le_sum (f := fun k => t k * (outerSelf (Q (χ k))).trace)
            (fun j _ => mul_nonneg (ht j) (trace_outerSelf_pos (hQ0 _ (hχ j))).le)
            (Finset.mem_univ k)
      _ ≤ x.trace + 1 := hy.le
  have hxK : x ∈ Φ '' P := by
    have h1 : x ∈ closure ({y : Matrix (Fin B) (Fin B) ℝ | y.trace < x.trace + 1} ∩
        coneN Q a c n) := hU.inter_closure ⟨by simp, hx⟩
    exact hK.closure_subset (closure_mono hsub h1)
  obtain ⟨⟨t, χ⟩, ⟨ht, hχ⟩, rfl⟩ := hxK
  exact ⟨t, χ, fun k => (ht k (Set.mem_univ k)).1, fun k => hχ k (Set.mem_univ k), rfl⟩

/-- Conic Carathéodory: `n` generators can be reduced to `(B+1 choose 2)`. -/
private lemma coneN_reduce (Q : ℝ → Fin B → ℝ) (a c : ℝ) (hQ0 : ∀ χ ∈ Set.Icc a c, Q χ ≠ 0)
    (hac : a ≤ c) (n : ℕ) : coneN Q a c n ⊆ coneN Q a c ((B + 1).choose 2) := by
  rintro x ⟨f, χ, hf, hχ, rfl⟩
  have hτ : ∀ y ∈ Set.Icc a c, 0 < (outerSelf (Q y)).trace :=
    fun y hy => trace_outerSelf_pos (hQ0 y hy)
  have hT0 : 0 ≤ ∑ k, f k * (outerSelf (Q (χ k))).trace :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hf k) (hτ _ (hχ k)).le
  rcases hT0.eq_or_lt with hT | hT
  · have hfk : ∀ k, f k = 0 := by
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (hf k) (hτ _ (hχ k)).le)).1 hT.symm k (Finset.mem_univ k)
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (hτ _ (hχ k)).ne'
    refine ⟨0, fun _ => a, fun _ => le_rfl, fun _ => ⟨le_rfl, hac⟩, ?_⟩
    simp [hfk]
  set T := ∑ k, f k * (outerSelf (Q (χ k))).trace with hTdef
  let nrm : ℝ → Matrix (Fin B) (Fin B) ℝ := fun y => ((outerSelf (Q y)).trace)⁻¹ • outerSelf (Q y)
  have hy : T⁻¹ • ∑ k, f k • outerSelf (Q (χ k)) ∈ convexHull ℝ (nrm '' Set.Icc a c) := by
    have : T⁻¹ • ∑ k, f k • outerSelf (Q (χ k)) =
        ∑ k, (T⁻¹ * (f k * (outerSelf (Q (χ k))).trace)) • nrm (χ k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [nrm, smul_smul]
      congr 1
      field_simp [(hτ _ (hχ k)).ne']
    rw [this]
    refine (convex_convexHull ℝ _).sum_mem (fun k _ => ?_) ?_
      (fun k _ => subset_convexHull ℝ _ ⟨χ k, hχ k, rfl⟩)
    · exact mul_nonneg (inv_nonneg.2 hT.le) (mul_nonneg (hf k) (hτ _ (hχ k)).le)
    · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hT.ne'
  obtain ⟨ι, hι, z, w, hzS, hzind, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hz' : ∀ i, ∃ y ∈ Set.Icc a c, nrm y = z i := fun i => hzS ⟨i, rfl⟩
  choose χ' hχ' hzχ using hz'
  have hcard : Fintype.card ι ≤ (B + 1).choose 2 := by
    refine card_le_of_affInd z hzind (fun i => ?_) (fun i => ?_)
    · rw [← hzχ i]
      ext k l
      simp [nrm, outerSelf, Matrix.vecMulVec_apply, mul_comm]
    · rw [← hzχ i]
      simp only [nrm, Matrix.trace_smul, smul_eq_mul]
      exact inv_mul_cancel₀ (hτ _ (hχ' i)).ne'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin ((B + 1).choose 2))
    (by simpa using hcard)
  let coef : ι → ℝ := fun i => T * w i * ((outerSelf (Q (χ' i))).trace)⁻¹
  have hx : ∑ k, f k • outerSelf (Q (χ k)) = ∑ i, coef i • outerSelf (Q (χ' i)) := by
    have h1 : ∑ k, f k • outerSelf (Q (χ k)) = T • (T⁻¹ • ∑ k, f k • outerSelf (Q (χ k))) :=
      (smul_inv_smul₀ hT.ne' _).symm
    rw [h1, ← hwz, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hzχ i]
    simp only [nrm, coef, smul_smul]
    congr 1
    ring
  refine ⟨Function.extend e coef 0, Function.extend e χ' (fun _ => a), fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [e.injective.extend_apply]
      exact mul_nonneg (mul_nonneg hT.le (hw0 i).le) (inv_nonneg.2 (hτ _ (hχ' i)).le)
    · rw [Function.extend_apply' _ _ _ hk]; exact le_rfl
  · by_cases hk : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [e.injective.extend_apply]
      exact hχ' i
    · rw [Function.extend_apply' _ _ _ hk]; exact ⟨le_rfl, hac⟩
  · rw [hx]
    refine Fintype.sum_of_injective e e.injective _ _ (fun k hk => ?_) (fun i => ?_)
    · rw [Function.extend_apply' _ _ _ hk, Pi.zero_apply, zero_smul]
    · rw [e.injective.extend_apply, e.injective.extend_apply]

private lemma KGG_subset_of (Q : ℝ → Fin B → ℝ) (a c : ℝ) (hQ : Continuous Q)
    {S : Set (Matrix (Fin B) (Fin B) ℝ)}
    (hSc : IsClosed S) (hSconv : Convex ℝ S) (hS0 : (0 : Matrix (Fin B) (Fin B) ℝ) ∈ S)
    (hSsmul : ∀ X ∈ S, ∀ t : ℝ, 0 ≤ t → t • X ∈ S)
    (hSG : ∀ χ ∈ Set.Icc a c, outerSelf (Q χ) ∈ S) : KGG Q a c ⊆ S := by
  rintro X ⟨ν, hfin, hν, rfl⟩
  let F : ℝ → (Fin B → Fin B → ℝ) := fun χ i j => Q χ i * Q χ j
  have hFc : Continuous F := continuous_pi fun i => continuous_pi fun j =>
    ((continuous_apply i).comp hQ).mul ((continuous_apply j).comp hQ)
  have hFi : Integrable F ν := integrable_of_contOn hν hFc.continuousOn
  let S' : Set (Fin B → Fin B → ℝ) := {G | Matrix.of G ∈ S}
  have hofc : Continuous fun G : Fin B → Fin B → ℝ => Matrix.of G :=
    continuous_matrix fun i j => by
      simp only [Matrix.of_apply]; exact (continuous_apply j).comp (continuous_apply i)
  have hS'c : IsClosed S' := hSc.preimage hofc
  have hS'conv : Convex ℝ S' := by
    intro x hx y hy α β hα hβ hαβ
    have hx' : Matrix.of x ∈ S := hx
    have hy' : Matrix.of y ∈ S := hy
    have := hSconv hx' hy' hα hβ hαβ
    show Matrix.of (α • x + β • y) ∈ S
    rwa [← Matrix.of_add_of, ← Matrix.smul_of, ← Matrix.smul_of]
  have hX : (Matrix.of fun i j => ∫ χ, Q χ i * Q χ j ∂ν) = Matrix.of (∫ χ, F χ ∂ν) := by
    ext i j
    let L : (Fin B → Fin B → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B => Fin B → ℝ) i)
    have := L.integral_comp_comm hFi
    simpa [L, F] using this
  rw [hX]
  rcases eq_or_ne ν 0 with h0 | h0
  · subst h0
    rw [integral_zero_measure, Matrix.of_zero]
    exact hS0
  have : NeZero ν := ⟨h0⟩
  have hFS : ∀ᵐ χ ∂ν, F χ ∈ S' := (ae_mem_Icc hν).mono fun χ hχ => by
    have h := hSG χ hχ
    have he : Matrix.of (F χ) = outerSelf (Q χ) := by
      ext i j; simp [F, outerSelf, Matrix.vecMulVec_apply]
    show Matrix.of (F χ) ∈ S
    rw [he]; exact h
  have hav := Convex.average_mem (μ := ν) hS'conv hS'c hFS hFi
  rw [average_eq] at hav
  have hav' : Matrix.of ((ν.real Set.univ)⁻¹ • ∫ χ, F χ ∂ν) ∈ S := hav
  have h1 := hSsmul _ hav' (ν.real Set.univ) measureReal_nonneg
  rwa [Matrix.smul_of, smul_inv_smul₀ measureReal_univ_pos.ne'] at h1

private lemma KGG_eq_coneN (Q : ℝ → Fin B → ℝ) (a c : ℝ) (hQ : Continuous Q)
    (hQ0 : ∀ χ ∈ Set.Icc a c, Q χ ≠ 0) (hac : a ≤ c) :
    KGG Q a c = coneN Q a c ((B + 1).choose 2) := by
  apply Set.Subset.antisymm
  · refine KGG_subset_of Q a c hQ (coneN_isClosed Q a c hQ hQ0 hac _) ?_ ?_ ?_ ?_
    · intro x hx y hy α β hα hβ _
      obtain ⟨t, χ, ht, hχ, rfl⟩ := hx
      obtain ⟨t', χ', ht', hχ', rfl⟩ := hy
      apply coneN_reduce Q a c hQ0 hac
      refine ⟨Fin.append (α • t) (β • t'), Fin.append χ χ', fun k => ?_, fun k => ?_, ?_⟩
      · induction k using Fin.addCases with
        | left k => simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hα (ht k)
        | right k => simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hβ (ht' k)
      · induction k using Fin.addCases with
        | left k => simp only [Fin.append_left]; exact hχ k
        | right k => simp only [Fin.append_right]; exact hχ' k
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, Finset.smul_sum, smul_smul,
          smul_eq_mul]
    · exact ⟨0, fun _ => a, fun _ => le_rfl, fun _ => ⟨le_rfl, hac⟩, by simp⟩
    · rintro x ⟨t, χ, ht, hχ, rfl⟩ s hs
      exact ⟨s • t, χ, fun k => mul_nonneg hs (ht k), hχ, by
        simp [Finset.smul_sum, smul_smul]⟩
    · intro χ0 hχ0
      exact coneN_reduce Q a c hQ0 hac 1
        ⟨fun _ => 1, fun _ => χ0, fun _ => zero_le_one, fun _ => hχ0, by simp⟩
  · rintro x ⟨t, χ, ht, hχ, rfl⟩
    exact KGG_sum hQ.continuousOn _ _ fun k _ => KGG_smul (KGG_outer (hχ k)) (ht k)

private lemma exists_ext {q : ℝ → Fin B → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hq : ContinuousOn q (Set.Icc a c)) (hq0 : ∀ χ ∈ Set.Icc a c, q χ ≠ 0) :
    ∃ Q : ℝ → Fin B → ℝ, Continuous Q ∧ (∀ χ ∈ Set.Icc a c, Q χ ≠ 0) ∧
      Set.EqOn q Q (Set.Icc a c) := by
  refine ⟨fun χ => q (Set.projIcc a c hac χ),
    hq.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun χ => (Set.projIcc a c hac χ).2), fun χ hχ => ?_, fun χ hχ => ?_⟩
  · simp only [Set.projIcc_of_mem hac hχ]; exact hq0 χ hχ
  · simp only [Set.projIcc_of_mem hac hχ]

private lemma toFinset_form (q : ℝ → Fin B → ℝ) {a c : ℝ} {n : ℕ} (t χ : Fin n → ℝ)
    (ht : ∀ k, 0 ≤ t k) (hχ : ∀ k, χ k ∈ Set.Icc a c) :
    ∃ s : Finset ℝ, s.card ≤ n ∧ (∀ x ∈ s, x ∈ Set.Icc a c) ∧ ∃ wt : ℝ → ℝ,
      (∀ x ∈ s, 0 ≤ wt x) ∧ ∑ k, t k • outerSelf (q (χ k)) = ∑ x ∈ s, wt x • outerSelf (q x) := by
  classical
  refine ⟨Finset.univ.image χ, Finset.card_image_le.trans (by simp), ?_,
    fun x => ∑ k ∈ Finset.univ.filter (fun k => χ k = x), t k, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact hχ k
  · intro x _
    exact Finset.sum_nonneg fun k _ => ht k
  · rw [← Finset.sum_fiberwise_of_maps_to (g := χ) (t := Finset.univ.image χ)
      (fun k _ => Finset.mem_image_of_mem χ (Finset.mem_univ k))
      (fun k => t k • outerSelf (q (χ k)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2]

end Internal

/-! ## Theorem 1, Part 1 -/

theorem thm1_1_caratheodory_proved {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (hq : ContinuousOn q (Set.Icc a c)) (hq0 : ∀ χ ∈ Set.Icc a c, q χ ≠ 0) :
    ∀ C ∈ KGG q a c, ∃ s : Finset ℝ, s.card ≤ (B + 1).choose 2 ∧ (∀ χ ∈ s, χ ∈ Set.Icc a c) ∧
      ∃ wt : ℝ → ℝ, (∀ χ ∈ s, 0 ≤ wt χ) ∧ C = ∑ χ ∈ s, wt χ • outerSelf (q χ) := by
  intro C hC
  by_cases hac : a ≤ c
  · obtain ⟨Q, hQ, hQ0, hEq⟩ := exists_ext hac hq hq0
    rw [KGG_congr hEq, KGG_eq_coneN Q a c hQ hQ0 hac] at hC
    obtain ⟨t, χ, ht, hχ, rfl⟩ := hC
    have hsum : ∑ k, t k • outerSelf (Q (χ k)) = ∑ k, t k • outerSelf (q (χ k)) :=
      Finset.sum_congr rfl fun k _ => by rw [hEq (hχ k)]
    rw [hsum]
    exact toFinset_form q t χ ht hχ
  · refine ⟨∅, by simp, by simp, fun _ => 0, by simp, ?_⟩
    simp [KGG_eq_zero_of_not_le hac hC]

theorem thm1_1_cone_proved {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (hq : ContinuousOn q (Set.Icc a c)) (hq0 : ∀ χ ∈ Set.Icc a c, q χ ≠ 0) :
    IsClosed (KGG q a c) ∧ Convex ℝ (KGG q a c) ∧
      (∀ C ∈ KGG q a c, ∀ t : ℝ, 0 ≤ t → t • C ∈ KGG q a c) ∧
      (∀ C ∈ KGG q a c, -C ∈ KGG q a c → C = 0) ∧
      (∀ C ∈ KGG q a c, C.PosSemidef) := by
  have hpsd : ∀ C ∈ KGG q a c, C.PosSemidef := by
    intro C hC
    obtain ⟨s, -, -, wt, hwt, rfl⟩ := thm1_1_caratheodory_proved q a c hq hq0 C hC
    exact Matrix.posSemidef_sum s fun χ hχ => (posSemidef_outerSelf _).smul (hwt χ hχ)
  refine ⟨?_, ?_, fun C hC t ht => KGG_smul hC ht, ?_, hpsd⟩
  · by_cases hac : a ≤ c
    · obtain ⟨Q, hQ, hQ0, hEq⟩ := exists_ext hac hq hq0
      rw [KGG_congr hEq, KGG_eq_coneN Q a c hQ hQ0 hac]
      exact coneN_isClosed Q a c hQ hQ0 hac _
    · have : KGG q a c = {0} := Set.eq_singleton_iff_unique_mem.2
        ⟨KGG_zero q a c, fun X hX => KGG_eq_zero_of_not_le hac hX⟩
      rw [this]; exact isClosed_singleton
  · intro X hX Y hY α β hα hβ _
    exact KGG_add hq (KGG_smul hX hα) (KGG_smul hY hβ)
  · intro C hC hnC
    have h1 := (hpsd C hC).trace_nonneg
    have h2 := (hpsd _ hnC).trace_nonneg
    rw [Matrix.trace_neg] at h2
    exact ((hpsd C hC).trace_eq_zero_iff).1 (le_antisymm (by linarith) h1)

theorem thm1_1_inner_proved {B D : ℕ} {K : Type*} [Fintype K] (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (hq : ContinuousOn q (Set.Icc a c))
    (obs : Matrix (Fin B) (Fin B) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Linv : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Cb : K → Matrix (Fin B) (Fin B) ℝ) (hCb : ∀ b, Cb b ∈ KGG q a c) :
    finCone (fun b => Linv (obs (Cb b))) ⊆ (fun C => Linv (obs C)) '' KGG q a c := by
  rintro x ⟨w, hw, rfl⟩
  refine ⟨∑ b, w b • Cb b, KGG_sum hq _ _ fun b _ => KGG_smul (hCb b) (hw b), ?_⟩
  simp [coneComb, map_sum, map_smul]

/-! ## Theorem 1, Part 2 -/

theorem thm1_2_invariance_proved {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ) (ha : 0 < a)
    (hq : ContinuousOn q (Set.Icc a c)) (P : ℝ → ℝ) (hPm : Measurable P) (hP0 : ∀ χ, 0 ≤ P χ)
    (hPsupp : ∀ χ, χ ∉ Set.Icc a c → P χ = 0) (hPi : Integrable P) :
    (Matrix.of fun i j => ∫ χ, q χ i * q χ j * P χ / χ ^ 2) ∈ KGG q a c := by
  have hdm : Measurable fun χ : ℝ => Real.toNNReal (P χ / χ ^ 2) :=
    (hPm.div (measurable_id.pow_const 2)).real_toNNReal
  have hint : IntegrableOn (fun χ => P χ / χ ^ 2) (Set.Icc a c) := by
    refine Integrable.mono' (hPi.integrableOn.div_const (a ^ 2))
      (hPm.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with χ hχ
    have hP := hP0 χ
    have hχ0 : 0 < χ := lt_of_lt_of_le ha hχ.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hP (sq_nonneg χ))]
    gcongr
    exact hχ.1
  refine ⟨(volume.restrict (Set.Icc a c)).withDensity
    (fun χ => ((Real.toNNReal (P χ / χ ^ 2) : NNReal) : ENNReal)), ⟨?_⟩, ?_, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hint.lintegral_lt_top
  · rw [withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl]
    simp
  · ext i j
    simp only [Matrix.of_apply]
    have h1 : ∫ χ, q χ i * q χ j * P χ / χ ^ 2 =
        ∫ χ in Set.Icc a c, q χ i * q χ j * P χ / χ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun χ hχ => by simp [hPsupp χ hχ]).symm
    rw [h1, integral_withDensity_eq_integral_smul hdm]
    refine setIntegral_congr_fun measurableSet_Icc fun χ hχ => ?_
    simp only [NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (div_nonneg (hP0 χ) (sq_nonneg χ))]
    ring

end WeakLensingIACone

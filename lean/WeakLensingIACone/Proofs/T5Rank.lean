-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm2
public import WeakLensingIACone.Defs.Thm5
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ComplexOrder

/-! ## Counting -/

/-- Cross-bin pairs `1 ≤ a < b ≤ B` correspond to ordered pairs `a - 1 < b - 1` in `Fin B`. -/
private def pairsEquiv (B : ℕ) : Pairs B ≃ {x : Fin B × Fin B // x.1 < x.2} where
  toFun p :=
    have h1 : 1 ≤ p.1.1.val := p.2.1
    have h2 : p.1.1.val < p.1.2.val := p.2.2
    have h3 : p.1.2.val < B + 1 := p.1.2.isLt
    ⟨(⟨p.1.1.val - 1, by omega⟩, ⟨p.1.2.val - 1, by omega⟩), by
      show p.1.1.val - 1 < p.1.2.val - 1
      omega⟩
  invFun q :=
    have h2 : q.1.1.val < q.1.2.val := q.2
    have h3 : q.1.2.val < B := q.1.2.isLt
    ⟨(⟨q.1.1.val + 1, by omega⟩, ⟨q.1.2.val + 1, by omega⟩), by
      refine ⟨?_, ?_⟩
      · show 1 ≤ q.1.1.val + 1
        omega
      · show q.1.1.val + 1 < q.1.2.val + 1
        omega⟩
  left_inv p := by
    have h1 : 1 ≤ p.1.1.val := p.2.1
    have h2 : p.1.1.val < p.1.2.val := p.2.2
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      show p.1.1.val - 1 + 1 = p.1.1.val
      omega
    · apply Fin.ext
      show p.1.2.val - 1 + 1 = p.1.2.val
      omega
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      show q.1.1.val + 1 - 1 = q.1.1.val
      omega
    · apply Fin.ext
      show q.1.2.val + 1 - 1 = q.1.2.val
      omega

private lemma card_pairs (B : ℕ) : Fintype.card (Pairs B) = B.choose 2 := by
  rw [Fintype.card_congr (pairsEquiv B), Fintype.card_subtype,
    Fintype.card_product_filter_lt, Fintype.card_fin]

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m + m.choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]

private lemma choose_sub_one (B : ℕ) : B.choose 2 - (B - 1) = (B - 1).choose 2 := by
  rcases B with _ | m
  · simp
  · have := choose_two_succ m
    simp only [Nat.add_sub_cancel]
    omega

private lemma choose_sub_two (B : ℕ) (hB : 2 ≤ B) :
    B.choose 2 - (2 * B - 3) = (B - 2).choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 2 := ⟨B - 2, by omega⟩
  have h1 : (m + 2).choose 2 = (m + 1) + (m + 1).choose 2 := choose_two_succ (m + 1)
  have h2 := choose_two_succ m
  simp only [Nat.add_sub_cancel]
  omega

theorem thm5_2_counts_proved (B : ℕ) :
    Fintype.card (Pairs B) = B.choose 2 ∧ B.choose 2 - (B - 1) = (B - 1).choose 2 ∧
      (2 ≤ B → B.choose 2 - (2 * B - 3) = (B - 2).choose 2) ∧
      (3 ≤ B → 1 ≤ (B - 1).choose 2) ∧ (4 ≤ B → 1 ≤ (B - 2).choose 2) ∧
      (10 - 2).choose 2 = 28 := by
  refine ⟨card_pairs B, choose_sub_one B, choose_sub_two B, ?_, ?_, by decide⟩
  · intro h
    exact Nat.choose_pos (by omega)
  · intro h
    exact Nat.choose_pos (by omega)


/-! ## Row vectors and basic linear algebra -/

private lemma rowOne_apply (B a : ℕ) (p : Pairs B) :
    rowOne B a p = if p.1.1.val = a then 1 else 0 := rfl

private lemma rowMu_apply (B : ℕ) (μ : ℕ → ℝ) (a : ℕ) (p : Pairs B) :
    rowMu B μ a p = if p.1.1.val = a then μ p.1.2.val else 0 := rfl

private lemma giVec_apply (B : ℕ) (edge : ℕ → ℝ) (F : ℝ → ℝ) (χmax : ℝ) (n : ℕ → ℝ → ℝ)
    (P : ℝ → ℝ) (a : ℕ) (p : Pairs B) :
    giVec B edge F χmax n P a p = if p.1.1.val = a then gi edge F χmax n P a p.1.2.val else 0 :=
  rfl

private lemma pair_facts (B : ℕ) (p : Pairs B) :
    1 ≤ p.1.1.val ∧ p.1.1.val < p.1.2.val ∧ p.1.2.val ≤ B :=
  ⟨p.2.1, p.2.2, Nat.lt_succ_iff.mp p.1.2.isLt⟩

/-- On the last row `a = B - 1` the only pair is `(B - 1, B)`, so `μ_{b>a} = μ_B 𝟏_{b>a}`. -/
private lemma rowMu_last (B : ℕ) (μ : ℕ → ℝ) :
    rowMu B μ (B - 1) = μ B • rowOne B (B - 1) := by
  ext p
  obtain ⟨h1, h2, h3⟩ := pair_facts B p
  rw [PiLp.smul_apply, rowMu_apply, rowOne_apply]
  split_ifs with h
  · have hb : p.1.2.val = B := by omega
    rw [hb, smul_eq_mul, mul_one]
  · rw [smul_zero]

private lemma finrank_span_pair_le {B : ℕ} (x y : PairSpace B) :
    Module.finrank ℝ (Submodule.span ℝ {x, y}) ≤ 2 := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset (PairSpace B))
  rw [Finset.coe_insert, Finset.coe_singleton] at h
  exact h.trans Finset.card_le_two

private lemma finrank_span_single_le {B : ℕ} (x : PairSpace B) :
    Module.finrank ℝ (Submodule.span ℝ {x}) ≤ 1 := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) ({x} : Finset (PairSpace B))
  rw [Finset.coe_singleton, Finset.card_singleton] at h
  exact h

/-- `dim S + dim Sᗮ = (B choose 2)` in the pair space. -/
private lemma finrank_orth {B : ℕ} (S : Submodule ℝ (PairSpace B)) :
    Module.finrank ℝ S + Module.finrank ℝ Sᗮ = B.choose 2 := by
  rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace, card_pairs]

/-- Vectors with disjoint supports are orthogonal. -/
private lemma inner_eq_zero_of_disj {B : ℕ} (x y : PairSpace B) (h : ∀ p, x p = 0 ∨ y p = 0) :
    ⟪x, y⟫ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro p _
  rcases h p with h | h <;> simp [h]

open Classical in
/-- The `GI` span is spanned by the `B - 1` vectors `𝟏_{b>a}` and the `B - 2` vectors `μ_{b>a}`
with `a ≤ B - 2`. -/
private lemma giSpan_le {B : ℕ} (μ : ℕ → ℝ) :
    giSpan B μ ≤ Submodule.span ℝ
      (↑((Finset.Icc 1 (B - 1)).image (rowOne B) ∪ (Finset.Icc 1 (B - 2)).image (rowMu B μ)) :
        Set (PairSpace B)) := by
  unfold giSpan
  rw [Submodule.span_le]
  rintro x (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · apply Submodule.subset_span
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_Icc]
    exact Or.inl ⟨a, ha, rfl⟩
  · obtain ⟨ha1, ha2⟩ := ha
    by_cases h : a = B - 1
    · simp only [h]
      rw [rowMu_last]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_Icc]
      exact Or.inl ⟨B - 1, ⟨by omega, le_refl _⟩, rfl⟩
    · apply Submodule.subset_span
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_Icc]
      exact Or.inr ⟨a, ⟨ha1, by omega⟩, rfl⟩

private lemma finrank_giSpan_le {B : ℕ} (hB : 2 ≤ B) (μ : ℕ → ℝ) :
    Module.finrank ℝ (giSpan B μ) ≤ 2 * B - 3 := by
  calc _ ≤ _ := Submodule.finrank_mono (giSpan_le μ)
    _ ≤ _ := finrank_span_finset_le_card _
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (Finset.Icc 1 (B - 1)).card + (Finset.Icc 1 (B - 2)).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * B - 3 := by rw [Nat.card_Icc, Nat.card_Icc]; omega

/-! ## Theorem 5 Part 2(b): rank bound -/

theorem thm5_2b_rank_proved {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (hB : 2 ≤ B)
    (hmom : ∀ (P : ℝ → ℝ) (a b : ℕ), 1 ≤ a → a < b → b ≤ B →
      IntervalIntegrable (fun χ => χ ^ 0 * F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) →
      IntervalIntegrable (fun χ => χ ^ 1 * F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) →
      gi edge F χmax n P a b = moment edge F n P 0 a - moment edge F n P 1 a * invMean edge n b) :
    (∀ a ∈ Set.Icc 1 (B - 1), ∀ P : ℝ → ℝ,
      IntervalIntegrable (fun χ => χ ^ 0 * F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) →
      IntervalIntegrable (fun χ => χ ^ 1 * F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) →
      giVec B edge F χmax n P a ∈ giSpan B (invMean edge n)) ∧
    (∀ a ∈ Set.Icc 1 (B - 1), Module.finrank ℝ
      (Submodule.span ℝ {rowOne B a, rowMu B (invMean edge n) a}) ≤ min 2 (B - a)) ∧
    Module.finrank ℝ (giSpan B (invMean edge n)) ≤ 2 * B - 3 ∧
    (B - 2).choose 2 ≤ Module.finrank ℝ (giSpan B (invMean edge n))ᗮ := by
  refine ⟨?_, ?_, finrank_giSpan_le hB _, ?_⟩
  · intro a ha P h0 h1
    have hrow : giVec B edge F χmax n P a = moment edge F n P 0 a • rowOne B a -
        moment edge F n P 1 a • rowMu B (invMean edge n) a := by
      ext p
      obtain ⟨hp1, hp2, hp3⟩ := pair_facts B p
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, rowOne_apply, rowMu_apply,
        giVec_apply]
      split_ifs with h
      · rw [hmom P a p.1.2.val ha.1 (by omega) hp3 h0 h1, smul_eq_mul, smul_eq_mul, mul_one]
      · simp
    rw [hrow]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨a, ha, rfl⟩)))
  · intro a ha
    refine le_min (finrank_span_pair_le _ _) ?_
    obtain ⟨ha1, ha2⟩ := ha
    by_cases h : a = B - 1
    · rw [h, rowMu_last]
      have hsub : Submodule.span ℝ {rowOne B (B - 1), invMean edge n B • rowOne B (B - 1)} ≤
          Submodule.span ℝ {rowOne B (B - 1)} := by
        rw [Submodule.span_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact Submodule.subset_span rfl
        · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      refine (Submodule.finrank_mono hsub).trans ((finrank_span_single_le _).trans ?_)
      omega
    · exact (finrank_span_pair_le _ _).trans (by omega)
  · have h1 := finrank_orth (giSpan B (invMean edge n))
    have h2 := finrank_giSpan_le hB (invMean edge n)
    have h3 := choose_sub_two B hB
    omega

/-! ## Theorem 5 Part 2(a): piecewise-constant foreground IA -/

theorem thm5_2a_rank_proved {B : ℕ} (edge : ℕ → ℝ) (F : ℝ → ℝ) (χmax : ℝ) (n : ℕ → ℝ → ℝ) :
    let v := fun a => giVec B edge F χmax n (fun _ => 1) a
    (∀ a c, giVec B edge F χmax n (fun _ => c) a = c • v a) ∧
    Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1))) ≤ B - 1 ∧
    (B - 1).choose 2 ≤ Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1)))ᗮ ∧
    ((∀ a ∈ Set.Icc 1 (B - 1), v a ≠ 0) →
      Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1))) = B - 1 ∧
      Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1)))ᗮ = (B - 1).choose 2) := by
  intro v
  have hle : Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1))) ≤ B - 1 := by
    classical
    have hs : v '' Set.Icc 1 (B - 1) = ↑((Finset.Icc 1 (B - 1)).image v) := by
      rw [Finset.coe_image, Finset.coe_Icc]
    rw [hs]
    calc _ ≤ _ := finrank_span_finset_le_card _
      _ ≤ (Finset.Icc 1 (B - 1)).card := Finset.card_image_le
      _ = B - 1 := by rw [Nat.card_Icc]; omega
  have horth := finrank_orth (Submodule.span ℝ (v '' Set.Icc 1 (B - 1)))
  have hc := choose_sub_one B
  refine ⟨?_, hle, by omega, ?_⟩
  · intro a c
    ext p
    simp only [v, PiLp.smul_apply, giVec_apply, smul_eq_mul]
    split_ifs
    · simp only [gi]
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext χ
      ring
    · simp
  · intro hne
    have hli : LinearIndependent ℝ (fun x : Set.Icc 1 (B - 1) => v x) := by
      apply linearIndependent_of_ne_zero_of_inner_eq_zero
      · intro x
        exact hne x x.2
      · intro x y hxy
        apply inner_eq_zero_of_disj
        intro p
        simp only [v, giVec_apply]
        by_cases hx : p.1.1.val = x.1
        · right
          rw [ite_eq_right_iff]
          intro hy
          exact absurd (Subtype.ext (hx.symm.trans hy)) hxy
        · left
          rw [ite_eq_right_iff]
          intro hx'
          exact absurd hx' hx
    have hcard := finrank_span_eq_card hli
    rw [← Set.image_eq_range, Fintype.card_Icc, Nat.card_Icc] at hcard
    have heq : Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1))) = B - 1 := by
      rw [hcard]
      omega
    exact ⟨heq, by omega⟩


/-! ## Theorem 5 Part 2(b): exact dimension -/

/-- The `2B - 3` candidate basis vectors: `𝟏_{b>a}` for `a = 1, …, B - 1` and `μ_{b>a}` for
`a = 1, …, B - 2`. -/
private def exactFam (B : ℕ) (μ : ℕ → ℝ) : Fin (B - 1) ⊕ Fin (B - 2) → PairSpace B :=
  Sum.elim (fun i => rowOne B (i.val + 1)) (fun j => rowMu B μ (j.val + 1))

/-- The pair `(a, b)` with `1 ≤ a < b ≤ B`. -/
private def mkPair (B a b : ℕ) (h1 : 1 ≤ a) (h2 : a < b) (h3 : b ≤ B) : Pairs B :=
  ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), h1, Fin.mk_lt_mk.mpr h2⟩

private lemma rowOne_mkPair (B a b : ℕ) (h1 : 1 ≤ a) (h2 : a < b) (h3 : b ≤ B) (r : ℕ) :
    rowOne B r (mkPair B a b h1 h2 h3) = if a = r then 1 else 0 := rfl

private lemma rowMu_mkPair (B : ℕ) (μ : ℕ → ℝ) (a b : ℕ) (h1 : 1 ≤ a) (h2 : a < b) (h3 : b ≤ B)
    (r : ℕ) : rowMu B μ r (mkPair B a b h1 h2 h3) = if a = r then μ b else 0 := rfl

private lemma sum_rowOne_mk (B a b : ℕ) (h1 : 1 ≤ a) (h2 : a < b) (h3 : b ≤ B)
    (g : Fin (B - 1) → ℝ) (i : Fin (B - 1)) (ha : a = i.val + 1) :
    ∑ k : Fin (B - 1), g k * rowOne B (k.val + 1) (mkPair B a b h1 h2 h3) = g i := by
  rw [Finset.sum_eq_single i]
  · rw [rowOne_mkPair]
    simp [ha]
  · intro k _ hk
    rw [rowOne_mkPair, ite_eq_right_iff.mpr, mul_zero]
    intro h
    exact absurd (Fin.ext (by have h' : a = k.val + 1 := h; omega)) hk
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma sum_rowMu_mk (B : ℕ) (μ : ℕ → ℝ) (a b : ℕ) (h1 : 1 ≤ a) (h2 : a < b) (h3 : b ≤ B)
    (g : Fin (B - 2) → ℝ) (j : Fin (B - 2)) (ha : a = j.val + 1) :
    ∑ k : Fin (B - 2), g k * rowMu B μ (k.val + 1) (mkPair B a b h1 h2 h3) = g j * μ b := by
  rw [Finset.sum_eq_single j]
  · rw [rowMu_mkPair]
    simp [ha]
  · intro k _ hk
    rw [rowMu_mkPair, ite_eq_right_iff.mpr, mul_zero]
    intro h
    exact absurd (Fin.ext (by have h' : a = k.val + 1 := h; omega)) hk
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma sum_rowMu_mk_zero (B : ℕ) (μ : ℕ → ℝ) (a b : ℕ) (h1 : 1 ≤ a) (h2 : a < b)
    (h3 : b ≤ B) (g : Fin (B - 2) → ℝ) (ha : B - 1 ≤ a) :
    ∑ k : Fin (B - 2), g k * rowMu B μ (k.val + 1) (mkPair B a b h1 h2 h3) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [rowMu_mkPair, ite_eq_right_iff.mpr, mul_zero]
  intro h
  have h' : a = k.val + 1 := h
  have := k.isLt
  omega

/-- With `μ` strictly decreasing on `2, …, B`, the `2B - 3` vectors are linearly independent:
on row `a ≤ B - 2` the pairs `(a, a+1)` and `(a, B)` separate `𝟏` from `μ`. -/
private lemma exactFam_linIndep (B : ℕ) (μ : ℕ → ℝ)
    (hμ : ∀ b c, 2 ≤ b → b < c → c ≤ B → μ c < μ b) :
    LinearIndependent ℝ (exactFam B μ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ a b (h1 : 1 ≤ a) (h2 : a < b) (h3 : b ≤ B),
      ∑ i : Fin (B - 1), g (Sum.inl i) * rowOne B (i.val + 1) (mkPair B a b h1 h2 h3) +
      ∑ j : Fin (B - 2), g (Sum.inr j) * rowMu B μ (j.val + 1) (mkPair B a b h1 h2 h3) = 0 := by
    intro a b h1 h2 h3
    have h := congrArg (fun x : PairSpace B => x (mkPair B a b h1 h2 h3)) hg
    simp only [Fintype.sum_sum_type, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, exactFam, Sum.elim_inl, Sum.elim_inr, PiLp.zero_apply] at h
    exact h
  have hmu : ∀ j : Fin (B - 2), g (Sum.inr j) = 0 := by
    intro j
    have hj := j.isLt
    have e1 := hcoord (j.val + 1) (j.val + 2) (by omega) (by omega) (by omega)
    have e2 := hcoord (j.val + 1) B (by omega) (by omega) le_rfl
    rw [sum_rowOne_mk B _ _ _ _ _ (fun i => g (Sum.inl i)) ⟨j.val, by omega⟩ rfl,
      sum_rowMu_mk B μ _ _ _ _ _ (fun i => g (Sum.inr i)) j rfl] at e1 e2
    have hlt := hμ (j.val + 2) B (by omega) (by omega) le_rfl
    have hprod : g (Sum.inr j) * (μ (j.val + 2) - μ B) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · linarith
  rintro (i | j)
  · have hi := i.isLt
    have e := hcoord (i.val + 1) B (by omega) (by omega) le_rfl
    rw [sum_rowOne_mk B _ _ _ _ _ (fun k => g (Sum.inl k)) i rfl] at e
    by_cases hlt : i.val < B - 2
    · rw [sum_rowMu_mk B μ _ _ _ _ _ (fun k => g (Sum.inr k)) ⟨i.val, hlt⟩ rfl, hmu] at e
      simpa using e
    · rw [sum_rowMu_mk_zero B μ _ _ _ _ _ (fun k => g (Sum.inr k)) (by omega)] at e
      simpa using e
  · exact hmu j

theorem thm5_2b_exact_proved (B : ℕ) (hB : 2 ≤ B) (μ : ℕ → ℝ)
    (hμ : ∀ b c, 2 ≤ b → b < c → c ≤ B → μ c < μ b) :
    Module.finrank ℝ (giSpan B μ) = 2 * B - 3 ∧
      Module.finrank ℝ (giSpan B μ)ᗮ = (B - 2).choose 2 := by
  have hrange : Submodule.span ℝ (Set.range (exactFam B μ)) ≤ giSpan B μ := by
    rw [Submodule.span_le]
    rintro x ⟨i | j, rfl⟩
    · apply Submodule.subset_span
      exact Or.inl ⟨i.val + 1, ⟨by omega, by have := i.isLt; omega⟩, rfl⟩
    · apply Submodule.subset_span
      exact Or.inr ⟨j.val + 1, ⟨by omega, by have := j.isLt; omega⟩, rfl⟩
  have hlo := Submodule.finrank_mono hrange
  rw [finrank_span_eq_card (exactFam_linIndep B μ hμ), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hlo
  have hup := finrank_giSpan_le hB μ
  have heq : Module.finrank ℝ (giSpan B μ) = 2 * B - 3 := by omega
  have h1 := finrank_orth (giSpan B μ)
  have h2 := choose_sub_two B hB
  exact ⟨heq, by omega⟩

/-! ## Theorem 5: dual-cone embedding of geometric nulling -/

theorem thm5_dual_proved {B : ℕ} {K : Type*} [Fintype K] (U : Submodule ℝ (PairSpace B))
    (xGI xII xIIB : K → EuclideanSpace ℝ (Pairs B ⊕ Fin B))
    (hGI : ∀ k, offPart B (xGI k) ∈ U)
    (hII : ∀ k p, xII k (Sum.inl p) = 0) (hIIB : ∀ k p, xIIB k (Sum.inl p) = 0)
    (v : EuclideanSpace ℝ (Pairs B ⊕ Fin B)) (hv0 : ∀ i, v (Sum.inr i) = 0)
    (hv : offPart B v ∈ Uᗮ) (L : Matrix (Pairs B ⊕ Fin B) (Pairs B ⊕ Fin B) ℝ)
    (hL : IsUnit L.det) (c : ℝ) :
    let lam := c • Matrix.toEuclideanLin L.transpose v
    let w := fun x => Matrix.toEuclideanLin L⁻¹ x
    DualFeasible2 (fun k => w (xGI k)) (fun k => w (xII k)) (fun k => w (xIIB k)) lam 0 ∧
      ∀ k, ⟪lam, w (xII k)⟫ = 0 ∧ ⟪lam, w (xGI k)⟫ = 0 ∧ ⟪lam, w (xIIB k)⟫ = 0 := by
  intro lam w
  have key : ∀ x, ⟪lam, w x⟫ = c * ⟪v, x⟫ := by
    intro x
    simp only [lam, w]
    rw [real_inner_smul_left]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      star_trivial]
    congr 1
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hL, Matrix.one_mulVec]
  have hauto : ∀ x : EuclideanSpace ℝ (Pairs B ⊕ Fin B), (∀ p, x (Sum.inl p) = 0) →
      ⟪v, x⟫ = 0 := by
    intro x hx
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    rintro (p | i) _
    · simp [hx p]
    · simp [hv0 i]
  have hGI0 : ∀ k, ⟪v, xGI k⟫ = 0 := by
    intro k
    have h0 : ⟪offPart B v, offPart B (xGI k)⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (hGI k) hv
    rw [PiLp.inner_apply] at h0
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin B, ⟪v (Sum.inr i), xGI k (Sum.inr i)⟫ = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [hv0 i])
    rw [h1, add_zero]
    exact h0
  have hII0 : ∀ k, ⟪lam, w (xII k)⟫ = 0 := fun k => by
    rw [key, hauto _ (hII k), mul_zero]
  have hIIB0 : ∀ k, ⟪lam, w (xIIB k)⟫ = 0 := fun k => by
    rw [key, hauto _ (hIIB k), mul_zero]
  have hGI0' : ∀ k, ⟪lam, w (xGI k)⟫ = 0 := fun k => by
    rw [key, hGI0 k, mul_zero]
  refine ⟨?_, fun k => ⟨hII0 k, hGI0' k, hIIB0 k⟩⟩
  intro k
  refine ⟨le_refl _, (hII0 k).le, (hIIB0 k).le, ?_⟩
  rw [hGI0' k, hII0 k]
  simp

end WeakLensingIACone

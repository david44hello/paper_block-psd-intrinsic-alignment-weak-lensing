-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Lifts
public import WeakLensingIACone.Proofs.T3Algebra
public import WeakLensingIACone.Proofs.T46Extra
public import Mathlib.Analysis.Matrix.Order

/-!
# Proofs of the Theorem 3 bridges, Part 2 non-attainment & primal–dual certificate, and CMB linearity
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ComplexOrder

theorem thm3_1_separation_ggamma_proved {K : Type*} [Fintype K] (F : ℝ → ℝ) (χmax s : ℝ)
    (hmax : s ≤ χmax) (nL nS : ℝ → ℝ) (hL : ∀ χ, s < χ → nL χ = 0) (hS : ∀ χ, χ < s → nS χ = 0)
    (α : ℝ) (Pdg PIg Pdd PdI : ℝ → ℝ) (wb : K → ℝ → ℝ)
    (hInt1 : ∀ b, IntervalIntegrable
      (fun χ => nL χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2) volume 0 χmax)
    (hInt2 : ∀ b, IntervalIntegrable
      (fun χ => α * lensKer F χmax (fun _ => nL) 0 χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2)
      volume 0 χmax) :
    C_ggamma F χmax nL nS α Pdg PIg Pdd PdI =
      ∫ χ in (0 : ℝ)..χmax,
        (nL χ * lensKer F χmax (fun _ => nS) 0 χ * Pdg χ +
          α * lensKer F χmax (fun _ => nL) 0 χ * lensKer F χmax (fun _ => nS) 0 χ * Pdd χ) / χ ^ 2 ∧
    ∃ cγ dγ : K → ℝ, ∀ (M : K → Matrix (Fin 3) (Fin 3) ℝ),
      C_ggamma F χmax nL nS α
        (fun χ => ∑ b, M b 0 2 * wb b χ) (fun χ => ∑ b, M b 1 2 * wb b χ)
        (fun χ => ∑ b, M b 0 0 * wb b χ) (fun χ => ∑ b, M b 0 1 * wb b χ) =
      ∑ b, (cγ b * M b 0 2 + dγ b * M b 0 0) := by
  have hsep := thm3_1_separation_proved F χmax nL nS s hmax hL hS
  have hred : ∀ (P1 P2 P3 P4 : ℝ → ℝ),
      C_ggamma F χmax nL nS α P1 P2 P3 P4 =
      ∫ χ in (0 : ℝ)..χmax,
        (nL χ * lensKer F χmax (fun _ => nS) 0 χ * P1 χ +
          α * lensKer F χmax (fun _ => nL) 0 χ * lensKer F χmax (fun _ => nS) 0 χ * P3 χ) / χ ^ 2 := by
    intro P1 P2 P3 P4
    unfold C_ggamma
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hsep.1] with χ hχ _
    have hq0 := hsep.2 χ
    have hterm1 : nL χ * nS χ * P2 χ = 0 := by rw [hχ, zero_mul]
    have hterm2 : α * lensKer F χmax (fun _ => nL) 0 χ *
        (lensKer F χmax (fun _ => nS) 0 χ * P3 χ + nS χ * P4 χ) =
        α * lensKer F χmax (fun _ => nL) 0 χ * lensKer F χmax (fun _ => nS) 0 χ * P3 χ := by
      have : lensKer F χmax (fun _ => nL) 0 χ * (nS χ * P4 χ) = 0 := by
        rw [← mul_assoc, hq0, zero_mul]
      linear_combination α * this
    rw [hterm1, add_zero, hterm2]
  refine ⟨hred Pdg PIg Pdd PdI, ?_⟩
  refine ⟨fun b => ∫ χ in (0 : ℝ)..χmax, nL χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2,
    fun b => ∫ χ in (0 : ℝ)..χmax,
      α * lensKer F χmax (fun _ => nL) 0 χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2,
    fun M => ?_⟩
  rw [hred]
  have hsplit : (fun χ =>
      (nL χ * lensKer F χmax (fun _ => nS) 0 χ * (∑ b, M b 0 2 * wb b χ) +
        α * lensKer F χmax (fun _ => nL) 0 χ * lensKer F χmax (fun _ => nS) 0 χ *
          (∑ b, M b 0 0 * wb b χ)) / χ ^ 2) =
      (fun χ => ∑ b, (M b 0 2 * (nL χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2) +
        M b 0 0 * (α * lensKer F χmax (fun _ => nL) 0 χ *
          lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2))) := by
    ext χ
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;> refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsplit, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [intervalIntegral.integral_add ((hInt1 b).const_mul _) ((hInt2 b).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  · intro b _
    exact ((hInt1 b).const_mul _).add ((hInt2 b).const_mul _)

theorem thm3_2_nonattainment_proved :
    let y : Fin 2 → ℝ := ![0, 1]
    let pred : Blocks3 Unit →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun Mg => ![Mg.1 () 2 2, Mg.1 () 1 2]
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    (∀ n : ℕ, 0 < n →
      let Mn : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, (n : ℝ), 1; 0, 1, 1 / (n : ℝ)]
      Feasible3 (K := Unit) 1 (fun _ : Unit => Mn) (fun _ : Unit => 0) ∧
        qform (1 : Matrix (Fin 2) (Fin 2) ℝ) (y - pred (fun _ : Unit => Mn, fun _ : Unit => 0)) = 1 / (n : ℝ) ^ 2) ∧
    chi2Prof (1 : Matrix (Fin 2) (Fin 2) ℝ) y pred 1 = 0 ∧
    ¬ ∃ M g, Feasible3 1 M g ∧ qform (1 : Matrix (Fin 2) (Fin 2) ℝ) (y - pred (M, g)) = 0 := by
  intro y pred
  have hqform1 : ∀ r : Fin 2 → ℝ, qform (1 : Matrix (Fin 2) (Fin 2) ℝ) r = r 0 ^ 2 + r 1 ^ 2 := by
    intro r
    simp [qform, dotProduct, Fin.sum_univ_two, sq]
  have hseq : ∀ n : ℕ, 0 < n →
      let Mn : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, (n : ℝ), 1; 0, 1, 1 / (n : ℝ)]
      Feasible3 (K := Unit) 1 (fun _ : Unit => Mn) (fun _ : Unit => 0) ∧
        qform (1 : Matrix (Fin 2) (Fin 2) ℝ) (y - pred (fun _ : Unit => Mn, fun _ : Unit => 0)) = 1 / (n : ℝ) ^ 2 := by
    intro n hn Mn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    constructor
    · intro _
      refine ⟨?_, rfl, le_rfl⟩
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Mn], fun x => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial]
      rw [show Mn 0 0 = 1 from rfl, show Mn 0 1 = 0 from rfl, show Mn 0 2 = 0 from rfl,
        show Mn 1 0 = 0 from rfl, show Mn 1 1 = (n : ℝ) from rfl, show Mn 1 2 = 1 from rfl,
        show Mn 2 0 = 0 from rfl, show Mn 2 1 = 1 from rfl, show Mn 2 2 = 1 / (n : ℝ) from rfl]
      have hsq : 0 ≤ ((n : ℝ) * x 1 + x 2) ^ 2 / (n : ℝ) :=
        div_nonneg (sq_nonneg _) hn_pos.le
      have halg : x 0 * (1 * x 0 + 0 * x 1 + 0 * x 2) +
          x 1 * (0 * x 0 + (n : ℝ) * x 1 + 1 * x 2) +
          x 2 * (0 * x 0 + 1 * x 1 + 1 / (n : ℝ) * x 2) =
          x 0 ^ 2 + ((n : ℝ) * x 1 + x 2) ^ 2 / (n : ℝ) := by
        field_simp [hn_pos.ne']
        ring
      rw [halg]
      linarith [sq_nonneg (x 0)]
    · rw [hqform1]
      have h0 : (y - pred (fun _ : Unit => Mn, fun _ : Unit => 0)) 0 = -(1 / (n : ℝ)) := by
        simp [y, pred, Mn]
      have h1 : (y - pred (fun _ : Unit => Mn, fun _ : Unit => 0)) 1 = 0 := by
        simp [y, pred, Mn]
      rw [h0, h1]
      ring
  refine ⟨hseq, ?_, ?_⟩
  · apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hn_pos : 0 < n := by
        have hpos : (0 : ℝ) < (n : ℝ) := lt_trans (div_pos one_pos hε) hn
        exact Nat.cast_pos.mp hpos
      have h1 : chi2Prof (1 : Matrix (Fin 2) (Fin 2) ℝ) y pred 1 ≤ 1 / (n : ℝ) ^ 2 := by
        have hbdd : BddBelow {x | ∃ M g, Feasible3 1 M g ∧ x = qform (1 : Matrix (Fin 2) (Fin 2) ℝ) (y - pred (M, g))} :=
          ⟨0, by rintro _ ⟨M, g, _, rfl⟩; rw [hqform1]; positivity⟩
        exact csInf_le hbdd ⟨_, _, (hseq n hn_pos).1, (hseq n hn_pos).2.symm⟩
      have h2 : 1 / (n : ℝ) ^ 2 ≤ ε := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
        have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hεn : 1 / (n : ℝ) < ε := (div_lt_iff₀ hn_pos').mpr (by
          have := (div_lt_iff₀ hε).mp hn; linarith)
        have h12 : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) :=
          one_div_le_one_div_of_le hn_pos' hsq
        linarith
      linarith
    · refine le_csInf ?_ ?_
      · exact ⟨_, _, _, (hseq 1 one_pos).1, rfl⟩
      · rintro _ ⟨M, g, _, rfl⟩
        rw [hqform1]; positivity
  · rintro ⟨M, g, hfeas, hzero⟩
    rw [hqform1] at hzero
    simp only [Pi.sub_apply, y, pred, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq] at hzero
    have hm22 : M () 2 2 = 0 := by nlinarith [sq_nonneg (M () 2 2), sq_nonneg (1 - M () 1 2)]
    have hm12 : M () 1 2 = 1 := by nlinarith [sq_nonneg (M () 2 2), sq_nonneg (1 - M () 1 2)]
    have hpsd := (hfeas ()).1
    have hsymm : M () 2 1 = M () 1 2 := by
      have := congrFun (congrFun hpsd.isHermitian.eq 1) 2
      simpa [Matrix.conjTranspose_apply] using this
    let t : ℝ := -(M () 1 1 + 1) / 2
    let v : Fin 3 → ℝ := ![0, 1, t]
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
      show v 0 = 0 from rfl, show v 1 = 1 from rfl, show v 2 = t from rfl,
      hm22, hm12, hsymm] at hquad
    dsimp only [t] at hquad
    linarith

open scoped MatrixOrder in
private lemma trace_mul_posSemidef_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨X, hX, -, hX2⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hA.isHermitian
      (QuasispectrumRestricts.nnreal_of_nonneg hA.nonneg)
  have h1 : (A * B).trace = (X * B * X).trace := by
    calc (A * B).trace = (X * X * B).trace := by rw [hX2]
      _ = (X * (X * B)).trace := by rw [Matrix.mul_assoc]
      _ = (X * B * X).trace := Matrix.trace_mul_comm X (X * B)
  rw [h1]
  have hXh : Xᴴ = X := hX.star_eq
  have hconj : (X * B * X).PosSemidef := by
    have := hB.mul_mul_conjTranspose_same X
    rwa [hXh] at this
  exact Finset.sum_nonneg fun i _ => hconj.diag_nonneg

private lemma fenchel_qform_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (lam r : ι → ℝ) :
    2 * (lam ⬝ᵥ r) - lam ⬝ᵥ (Sig *ᵥ lam) ≤ qform Sig r := by
  have hinv_psd : Sig⁻¹.PosSemidef := hSig.inv.posSemidef
  have hquad : 0 ≤ qform Sig (r - Sig *ᵥ lam) := by
    simpa [qform] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hinv_psd).2 (r - Sig *ᵥ lam)
  have hSig_mul : Sig⁻¹ * Sig = 1 := Matrix.nonsing_inv_mul Sig (isUnit_iff_ne_zero.mpr hSig.det_pos.ne')
  have hSymm : Sigᵀ = Sig := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSig.isHermitian.eq
  have hSymmInv : Sig⁻¹ᵀ = Sig⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSig.inv.isHermitian.eq
  have h1 : Sig⁻¹ *ᵥ (Sig *ᵥ lam) = lam := by rw [Matrix.mulVec_mulVec, hSig_mul, Matrix.one_mulVec]
  have h2 : (Sig *ᵥ lam) ⬝ᵥ (Sig⁻¹ *ᵥ r) = lam ⬝ᵥ r := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, hSymmInv, hSig_mul, Matrix.one_mulVec]
  have hexp : qform Sig (r - Sig *ᵥ lam) =
      qform Sig r - 2 * (lam ⬝ᵥ r) + lam ⬝ᵥ (Sig *ᵥ lam) := by
    unfold qform
    rw [Matrix.mulVec_sub, h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2]
    have hcomm : r ⬝ᵥ lam = lam ⬝ᵥ r := dotProduct_comm r lam
    have hcomm2 : (Sig *ᵥ lam) ⬝ᵥ lam = lam ⬝ᵥ (Sig *ᵥ lam) := dotProduct_comm _ _
    linarith
  linarith

theorem thm3_2_primal_dual_cert_proved {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
    (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ) (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ))
    (A : ℝ) (hA : 0 < A) (lam : ι → ℝ) (t : K → ℝ) (Z : K → Matrix (Fin 3) (Fin 3) ℝ)
    (hdual : DualFeasible3 pred lam t Z) :
    dualObj3 Sig y A lam t ≤ chi2Prof Sig y pred A ∧
    ∀ M g, Feasible3 A M g → qform Sig (y - pred (M, g)) = dualObj3 Sig y A lam t →
      chi2Prof Sig y pred A = qform Sig (y - pred (M, g)) := by
  have hweak : ∀ M g, Feasible3 A M g → dualObj3 Sig y A lam t ≤ qform Sig (y - pred (M, g)) := by
    intro M g hfeas
    have hfenchel := fenchel_qform_le Sig hSig lam (y - pred (M, g))
    have hM_symm : ∀ b, (M b).IsSymm := fun b => by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (hfeas b).1.isHermitian.eq
    have hpred_split : pred (M, g) = pred (M, 0) + pred (0, g) := by
      have : (M, g) = (M, (0 : K → ℝ)) + ((0 : K → Matrix (Fin 3) (Fin 3) ℝ), g) := by ext <;> simp
      rw [this, map_add]
    have hM_bound : 2 * (lam ⬝ᵥ pred (M, 0)) ≤ A * ∑ b, t b := by
      rw [hdual.2.1 M hM_symm, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have htr : 0 ≤ (Z b * M b).trace := trace_mul_posSemidef_nonneg (hdual.1 b) (hfeas b).1
      rw [(hfeas b).2.1]
      linarith
    have hg_bound : lam ⬝ᵥ pred (0, g) ≤ 0 := hdual.2.2 g fun b => (hfeas b).2.2
    have hdot : lam ⬝ᵥ (y - pred (M, g)) = lam ⬝ᵥ y - lam ⬝ᵥ pred (M, 0) - lam ⬝ᵥ pred (0, g) := by
      rw [hpred_split, dotProduct_sub, dotProduct_add]; ring
    unfold dualObj3
    linarith
  have hle : dualObj3 Sig y A lam t ≤ chi2Prof Sig y pred A := by
    obtain ⟨M0, g0, h0⟩ := thm3_1_slater_proved (K := K) A hA
    have hfeas0 : Feasible3 A M0 g0 := fun b => ⟨(h0 b).1.posSemidef, (h0 b).2.1, (h0 b).2.2.le⟩
    refine le_csInf ⟨_, M0, g0, hfeas0, rfl⟩ ?_
    rintro _ ⟨M, g, hfeas, rfl⟩
    exact hweak M g hfeas
  refine ⟨hle, fun M g hfeas heq => le_antisymm ?_ (by linarith)⟩
  have hbdd : BddBelow {x | ∃ M g, Feasible3 A M g ∧ x = qform Sig (y - pred (M, g))} :=
    ⟨dualObj3 Sig y A lam t, by rintro _ ⟨M', g', hf', rfl⟩; exact hweak M' g' hf'⟩
  exact csInf_le hbdd ⟨M, g, hfeas, rfl⟩

theorem thm3_3_cmb_linear_proved {K : Type*} [Fintype K] (F : ℝ → ℝ) (χmax χstar : ℝ)
    (nS nL : ℝ → ℝ) (α : ℝ) (wb : K → ℝ → ℝ)
    (hkk : ∀ b, IntervalIntegrable (fun χ => qCMB F χstar χ ^ 2 * wb b χ / χ ^ 2) volume 0 χmax)
    (hkg1 : ∀ b, IntervalIntegrable
      (fun χ => qCMB F χstar χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2) volume 0 χmax)
    (hkg2 : ∀ b, IntervalIntegrable
      (fun χ => qCMB F χstar χ * nS χ * wb b χ / χ ^ 2) volume 0 χmax)
    (hkL1 : ∀ b, IntervalIntegrable
      (fun χ => qCMB F χstar χ * nL χ * wb b χ / χ ^ 2) volume 0 χmax)
    (hkL2 : ∀ b, IntervalIntegrable
      (fun χ => qCMB F χstar χ * (α * lensKer F χmax (fun _ => nL) 0 χ) * wb b χ / χ ^ 2) volume 0 χmax) :
    ∃ (predCMB : Blocks3 K →ₗ[ℝ] (Fin 3 → ℝ)) (Ckk_fid : ℝ),
      (∀ (M : K → Matrix (Fin 3) (Fin 3) ℝ) (g : K → ℝ),
        predCMB (M, g) 0 = C_kk F χmax χstar (fun χ => ∑ b, M b 0 0 * wb b χ) ∧
        predCMB (M, g) 1 = C_kgamma F χmax χstar nS (fun χ => ∑ b, M b 0 0 * wb b χ)
          (fun χ => ∑ b, M b 0 1 * wb b χ) ∧
        predCMB (M, g) 2 = C_kg F χmax χstar nL α (fun χ => ∑ b, M b 0 2 * wb b χ)
          (fun χ => ∑ b, M b 0 0 * wb b χ)) ∧
      (∀ A M g, Feasible3 A M g → predCMB (M, g) 0 = A * Ckk_fid) := by
  let c0 : K → ℝ := fun b => ∫ χ in (0 : ℝ)..χmax, qCMB F χstar χ ^ 2 * wb b χ / χ ^ 2
  let c1a : K → ℝ := fun b =>
    ∫ χ in (0 : ℝ)..χmax, qCMB F χstar χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2
  let c1b : K → ℝ := fun b =>
    ∫ χ in (0 : ℝ)..χmax, qCMB F χstar χ * nS χ * wb b χ / χ ^ 2
  let c2a : K → ℝ := fun b =>
    ∫ χ in (0 : ℝ)..χmax, qCMB F χstar χ * nL χ * wb b χ / χ ^ 2
  let c2b : K → ℝ := fun b =>
    ∫ χ in (0 : ℝ)..χmax, qCMB F χstar χ * (α * lensKer F χmax (fun _ => nL) 0 χ) * wb b χ / χ ^ 2
  let predCMB : Blocks3 K →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun Mg => ![∑ b, Mg.1 b 0 0 * c0 b,
        ∑ b, (Mg.1 b 0 0 * c1a b + Mg.1 b 0 1 * c1b b),
        ∑ b, (Mg.1 b 0 2 * c2a b + Mg.1 b 0 0 * c2b b)]
      map_add' := fun x y => by
        ext i; fin_cases i <;>
          simp [Finset.sum_add_distrib, add_mul] <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;>
          simp [Finset.mul_sum, mul_add, mul_assoc] }
  refine ⟨predCMB, ∑ b, c0 b, fun M g => ⟨?_, ?_, ?_⟩, fun A M g hfeas => ?_⟩
  · simp only [predCMB, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, C_kk]
    have hfun : (fun χ => qCMB F χstar χ ^ 2 * (∑ b, M b 0 0 * wb b χ) / χ ^ 2) =
        (fun χ => ∑ b, M b 0 0 * (qCMB F χstar χ ^ 2 * wb b χ / χ ^ 2)) := by
      ext χ; rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ => (intervalIntegral.integral_const_mul _ _).symm
    · intro b _; exact (hkk b).const_mul _
  · simp only [predCMB, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one, C_kgamma]
    have hfun : (fun χ => qCMB F χstar χ *
          (lensKer F χmax (fun _ => nS) 0 χ * (∑ b, M b 0 0 * wb b χ) +
            nS χ * (∑ b, M b 0 1 * wb b χ)) / χ ^ 2) =
        (fun χ => ∑ b, (M b 0 0 * (qCMB F χstar χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2) +
          M b 0 1 * (qCMB F χstar χ * nS χ * wb b χ / χ ^ 2))) := by
      ext χ
      rw [mul_add, add_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [intervalIntegral.integral_add ((hkg1 b).const_mul _) ((hkg2 b).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · intro b _; exact ((hkg1 b).const_mul _).add ((hkg2 b).const_mul _)
  · simp only [predCMB, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, C_kg]
    have hfun : (fun χ => qCMB F χstar χ *
          (nL χ * (∑ b, M b 0 2 * wb b χ) +
            α * lensKer F χmax (fun _ => nL) 0 χ * (∑ b, M b 0 0 * wb b χ)) / χ ^ 2) =
        (fun χ => ∑ b, (M b 0 2 * (qCMB F χstar χ * nL χ * wb b χ / χ ^ 2) +
          M b 0 0 * (qCMB F χstar χ * (α * lensKer F χmax (fun _ => nL) 0 χ) * wb b χ / χ ^ 2))) := by
      ext χ
      rw [mul_add, add_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [intervalIntegral.integral_add ((hkL1 b).const_mul _) ((hkL2 b).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · intro b _; exact ((hkL1 b).const_mul _).add ((hkL2 b).const_mul _)
  · simp only [predCMB, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by rw [(hfeas b).2.1]

end WeakLensingIACone

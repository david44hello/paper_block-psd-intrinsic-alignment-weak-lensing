-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Proofs.Thm2Basic
import WeakLensingIACone.Proofs.Thm2Lines
import WeakLensingIACone.Proofs.Thm2Walls
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Attainment without assuming a priori coercivity or closedness.
In the quotient by the translation space, bounded loss bounds all
active coefficients. The remaining coordinates can be set to zero. -/
noncomputable section
open Finset Real
namespace WeakLensingIACone.Two
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι] (G E B : ι → V) {A : ℝ}

private theorem mass_bound (hA : 0 < A) {κ m r N : ℝ} (hk : 0 < κ) (hm : 0 ≤ m)
    (hb : κ*m ≤ 2*r + N * √(A*m)) :
    m ≤ (4*κ*r + N^2*A) / κ^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hk)]
  apply le_of_mul_le_mul_left _ hA
  have he := congrArg (fun s => κ^2*s) (sq_sqrt (mul_nonneg hA.le hm))
  linarith only [he, mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*A*κ by positivity),
    sq_nonneg (κ*√(A*m)-N*A)]

private abbrev Tuple (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

private def box (ι : Type*) (R M A : ℝ) : Set (Tuple ι) :=
  Set.Icc ((fun _ => -R), 0, 0) ((fun _ => R), (fun _ => M), (fun _ => M)) ∩
    {p | ∀ i, (p.1 i)^2 ≤ A * p.2.1 i}

omit [Fintype ι] in
private lemma box_compact (R M A : ℝ) : IsCompact (box ι R M A) := by
  apply isCompact_Icc.inter_right
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_le ?_ ?_
  · exact ((continuous_apply i).comp continuous_fst).pow 2
  · exact continuous_const.mul ((continuous_apply i).comp continuous_snd.fst)

omit [Fintype ι] in
private lemma box_zero {M R A : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ R) :
    (0 : Tuple ι) ∈ box ι R M A := by
  refine ⟨⟨⟨fun i => neg_nonpos.mpr hr, le_rfl, le_rfl⟩,
    fun i => hr, fun i => hm, fun i => hm⟩, ?_⟩
  simp

private lemma box_mem {M R : ℝ} (p : Tuple ι) (hp : p ∈ box ι R M A) :
    pred2 G E B p.1 p.2.1 p.2.2 ∈ fit G E B A :=
  ⟨_, _, _, fun i => ⟨hp.2 i, hp.1.1.2.2 i⟩, rfl⟩

private lemma signal_cont :
    Continuous (fun p : Tuple ι => pred2 G E B p.1 p.2.1 p.2.2) := by
  unfold pred2
  apply continuous_finsetSum
  intro i _
  exact ((((continuous_apply i).comp continuous_fst).smul continuous_const).add
    (((continuous_apply i).comp continuous_snd.fst).smul continuous_const)).add
    (((continuous_apply i).comp continuous_snd.snd).smul continuous_const)

private lemma mask (hA : 0 < A) (P : V →L[ℝ] V) (S T : Finset ι)
    (offG : ∀ i, i ∉ S → P (G i) = 0) (offE : ∀ i, i ∉ S → P (E i) = 0)
    (offB : ∀ i, i ∉ T → P (B i) = 0)
    (x y z : ι → ℝ) (h : ∀ i, (x i)^2 ≤ A*y i ∧ 0 ≤ z i) {M : ℝ}
    (hM : 0 ≤ M) (hy : ∀ i ∈ S, y i ≤ M) (hz : ∀ i ∈ T, z i ≤ M) :
    ∃ p ∈ box ι (√(A*M)) M A,
      P (pred2 G E B p.1 p.2.1 p.2.2) = P (pred2 G E B x y z) := by
  classical
  let a := fun i => if i ∈ S then x i else 0
  let b := fun i => if i ∈ S then y i else 0
  let c := fun i => if i ∈ T then z i else 0
  have hb (i : ι) : 0 ≤ b i ∧ b i ≤ M ∧ (a i)^2 ≤ A*b i := by
    have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h i).1) hA
    by_cases hi : i ∈ S
    · simpa only [a, b, ite_eq_left hi] using And.intro hn (And.intro (hy i hi) (h i).1)
    · simp [a, b, hi, hM]
  have hc (i : ι) : 0 ≤ c i ∧ c i ≤ M := by
    by_cases hi : i ∈ T
    · simpa only [c, ite_eq_left hi] using And.intro (h i).2 (hz i hi)
    · simp [c, hi, hM]
  have ha (i : ι) : -√(A*M) ≤ a i ∧ a i ≤ √(A*M) := abs_le.mp
    (abs_le_sqrt ((hb i).2.2.trans (mul_le_mul_of_nonneg_left (hb i).2.1 hA.le)))
  refine ⟨(a, b, c), ⟨⟨⟨fun i => (ha i).1, fun i => (hb i).1, fun i => (hc i).1⟩,
    fun i => (ha i).2, fun i => (hb i).2.1, fun i => (hc i).2⟩, fun i => (hb i).2.2⟩, ?_⟩
  simp only [pred2, map_sum, map_add, map_smul]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · by_cases hj : i ∈ T
    · simp [a, b, c, hi, hj]
    · simp [a, b, c, hi, hj, offB i hj]
  · by_cases hj : i ∈ T
    · simp [a, b, c, hi, hj, offG i hi, offE i hi]
    · simp [a, b, c, hi, hj, offG i hi, offE i hi, offB i hj]

private lemma bound_coeffs (hA : 0 < A) (P : V →L[ℝ] V) (S T : Finset ι)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    (offG : ∀ i, i ∉ S → P (G i) = 0) (offE : ∀ i, i ∉ S → P (E i) = 0)
    (offB : ∀ i, i ∉ T → P (B i) = 0) {κ : ℝ} (hk : 0 < κ)
    (lower : ∀ y z : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ z i) →
      κ * ((∑ i ∈ S, y i) + ∑ i ∈ T, z i) ≤
        ‖(∑ i, y i • P (E i)) + ∑ i, z i • P (B i)‖)
    (w : V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ fit G E B A, ‖w-v‖ ≤ ‖w‖ →
      ∃ p ∈ box ι (√(A*M)) M A, P (pred2 G E B p.1 p.2.1 p.2.2) = P v := by
  let N := ∑ i, ‖P (G i)‖
  let M := (4*κ*‖w‖ + N^2*A)/κ^2
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M, hM, ?_⟩
  rintro _ ⟨x, y, z, h, rfl⟩ hw
  let m := (∑ i ∈ S, y i) + ∑ i ∈ T, z i
  have hy (i : ι) := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h i).1) hA
  have hz (i : ι) := (h i).2
  have he := sum_nonneg (s := S) (fun i _ => hy i)
  have hb := sum_nonneg (s := T) (fun i _ => hz i)
  have hm : 0 ≤ m := add_nonneg he hb
  have hy' : ∀ i ∈ S, y i ≤ m := fun i hi =>
    le_add_of_le_of_nonneg (single_le_sum (f := y) (fun j _ => hy j) hi) hb
  have hz' : ∀ i ∈ T, z i ≤ m := fun i hi =>
    le_add_of_nonneg_of_le he (single_le_sum (f := z) (fun j _ => hz j) hi)
  have hv : ‖P (pred2 G E B x y z)‖ ≤ 2*‖w‖ := by
    refine (hP _).trans ?_
    have htri := norm_sub_le w (w - pred2 G E B x y z)
    rw [sub_sub_cancel] at htri
    linarith
  have hcross := norm_le_mass (fun i => P (G i)) S x offG (m := √(A*m))
    (fun i hi => abs_le_sqrt ((h i).1.trans (mul_le_mul_of_nonneg_left (hy' i hi) hA.le)))
  have hbound : m ≤ M := by
    apply mass_bound hA hk hm
    refine (lower y z hy hz).trans ?_
    have hi := norm_sub_le (P (pred2 G E B x y z)) (∑ i, x i • P (G i))
    refine le_trans (le_of_eq ?_) (hi.trans (add_le_add hv hcross))
    simp only [pred2, map_sum, map_add, map_smul, sum_add_distrib, add_assoc, add_sub_cancel_left]
  exact mask G E B hA P S T offG offE offB x y z h hM (fun i hi => (hy' i hi).trans hbound)
    (fun i hi => (hz' i hi).trans hbound)

/-- The infimum spelling of the fixed-amplitude profile is an actual minimum,
including degenerate designs, with no extra pointedness assumption. -/
public theorem primal_min (hA : 0 < A) (w : V) :
    ∃ v ∈ fit G E B A, ∀ y ∈ fit G E B A, ‖w-v‖ ≤ ‖w-y‖ := by
  obtain ⟨P, S, T, κ, hk, hP, lift, offG, offE, offB, hl⟩ := reduction G E B hA
  obtain ⟨M, hM, hbox⟩ := bound_coeffs G E B hA P S T hP offG offE offB hk hl w
  let f (p : Tuple ι) := ‖P (w - pred2 G E B p.1 p.2.1 p.2.2)‖
  have hc : Continuous f := (P.continuous.comp (continuous_const.sub (signal_cont G E B))).norm
  have hzero : (0 : Tuple ι) ∈ box ι (√(A*M)) M A := box_zero hM (sqrt_nonneg _)
  obtain ⟨p, hp, hmin⟩ := (box_compact _ _ _).exists_isMinOn ⟨0, hzero⟩ hc.continuousOn
  refine ⟨_, lift w _ (box_mem G E B p hp), ?_⟩
  intro y hy
  rw [sub_sub_cancel]
  change f p ≤ _
  rcases le_total ‖w-y‖ ‖w‖ with h | h
  · obtain ⟨q, hq, he⟩ := hbox y hy h
    refine (hmin hq).trans ?_
    unfold f
    rw [map_sub, he, ← map_sub]
    exact hP _
  · refine (hmin hzero).trans ?_
    simpa [f, pred2] using (hP w).trans h

public theorem attained (hA : 0 < A) (w g : V) :
    ∃ v ∈ fit G E B A, ‖w - A • g - v‖^2 = profile G E B w g A := by
  obtain ⟨v, hv, hmin⟩ := primal_min G E B hA (w - A • g)
  refine ⟨v, hv, Eq.symm (IsLeast.csInf_eq ⟨⟨v, hv, rfl⟩, ?_⟩)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (hmin y hy) _

end WeakLensingIACone.Two

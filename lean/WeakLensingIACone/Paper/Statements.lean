-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm1
public import WeakLensingIACone.Defs.Thm2
public import WeakLensingIACone.Defs.Thm2Walls
public import WeakLensingIACone.Defs.Thm3
public import WeakLensingIACone.Defs.Thm4
public import WeakLensingIACone.Defs.Thm5
public import WeakLensingIACone.Proofs.Thm2
public import WeakLensingIACone.Proofs.Thm1Part3Witness
public import WeakLensingIACone.Proofs.Thm1Part3Gaussian
public import WeakLensingIACone.Proofs.T4All
public import WeakLensingIACone.Proofs.T3Algebra
public import WeakLensingIACone.Proofs.T46Extra
public import WeakLensingIACone.Proofs.T5Integrals
public import WeakLensingIACone.Proofs.T5Rank
public import WeakLensingIACone.Proofs.Thm3ProfileWall
public import WeakLensingIACone.Proofs.T1Cone
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# The paper's statements

47 declarations covering the 48 formalized rows across Theorems 1–5 of the paper, named by the
paper's numbering. Each body links to a proof elsewhere. Linear-algebra and probability statements
are stated in the finite-dimensional (or general inner product space) setting in which the paper's
proofs work.
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ComplexOrder

/-! ## Theorem 1 -/

/-- Theorem 1 Part 1: `K_GG` is a closed, pointed convex cone of positive semidefinite matrices. -/
theorem thm1_1_cone {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (hq : ContinuousOn q (Set.Icc a c)) (hq0 : ∀ χ ∈ Set.Icc a c, q χ ≠ 0) :
    IsClosed (KGG q a c) ∧ Convex ℝ (KGG q a c) ∧
      (∀ C ∈ KGG q a c, ∀ t : ℝ, 0 ≤ t → t • C ∈ KGG q a c) ∧
      (∀ C ∈ KGG q a c, -C ∈ KGG q a c → C = 0) ∧
      (∀ C ∈ KGG q a c, C.PosSemidef) :=
  thm1_1_cone_proved q a c hq hq0

/-- Theorem 1 Part 1 (Carathéodory): every element of `K_GG` is a nonnegative combination of at
most `(B+1 choose 2)` rank-one rays `q(χ_r) q(χ_r)ᵀ` with `χ_r ∈ [a, c]`. -/
theorem thm1_1_caratheodory {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (hq : ContinuousOn q (Set.Icc a c)) (hq0 : ∀ χ ∈ Set.Icc a c, q χ ≠ 0) :
    ∀ C ∈ KGG q a c, ∃ s : Finset ℝ, s.card ≤ (B + 1).choose 2 ∧ (∀ χ ∈ s, χ ∈ Set.Icc a c) ∧
      ∃ wt : ℝ → ℝ, (∀ χ ∈ s, 0 ≤ wt χ) ∧ C = ∑ χ ∈ s, wt χ • outerSelf (q χ) :=
  thm1_1_caratheodory_proved q a c hq hq0

/-- Theorem 1 Part 1: the finite cone `K̃_B` is closed. -/
theorem thm1_1_finCone_closed {D : ℕ} {K : Type*} [Fintype K]
    (w : K → EuclideanSpace ℝ (Fin D)) : IsClosed (finCone w) :=
  thm1_1_finCone_closed_proved w

/-- Theorem 1 Part 1: `K̃_B ⊂ L⁻¹ K_GG^obs` when every block column is the whitened real-space
image of an element of `K_GG` (each block weight induces a nonnegative continuum measure). -/
theorem thm1_1_inner {B D : ℕ} {K : Type*} [Fintype K] (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (hq : ContinuousOn q (Set.Icc a c))
    (obs : Matrix (Fin B) (Fin B) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Linv : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Cb : K → Matrix (Fin B) (Fin B) ℝ) (hCb : ∀ b, Cb b ∈ KGG q a c) :
    finCone (fun b => Linv (obs (Cb b))) ⊆ (fun C => Linv (obs C)) '' KGG q a c :=
  thm1_1_inner_proved q a c hq obs Linv Cb hCb

/-- Theorem 1 Part 2: for positive lower radius `a > 0`, continuous `q` on `[a, c]`, and any
measurable nonnegative integrable matter spectrum `P(χ) = P_δδ((ℓ+½)/χ, χ)` carried by `[a, c]`,
the matrix integral `∫ q_i q_j P / χ²` lies in `K_GG`. -/
theorem thm1_2_invariance {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ) (ha : 0 < a)
    (hq : ContinuousOn q (Set.Icc a c)) (P : ℝ → ℝ) (hPm : Measurable P) (hP0 : ∀ χ, 0 ≤ P χ)
    (hPsupp : ∀ χ, χ ∉ Set.Icc a c → P χ = 0) (hPi : Integrable P) :
    (Matrix.of fun i j => ∫ χ, q χ i * q χ j * P χ / χ ^ 2) ∈ KGG q a c :=
  thm1_2_invariance_proved q a c ha hq P hPm hP0 hPsupp hPi

/-- Theorem 1 Part 3, display (3.1), first equality: `Z_Farkas` is the maximum of `uᵀ w_obs`
over the polar cone intersected with the unit ball. -/
theorem thm1_3_farkas {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (wobs : EuclideanSpace ℝ (Fin D)) :
    IsGreatest {s | ∃ u ∈ polar w, ‖u‖ ≤ 1 ∧ s = ⟪u, wobs⟫} (Zfarkas w wobs) :=
  thm1_3_farkas_proved w wobs

/-- Theorem 1 Part 3: a minimizer `a*` exists, and the maximum in (3.1) is attained at
`u* = r*/‖r*‖` when `r* ≠ 0` and at `u* = 0` when `r* = 0`. -/
theorem thm1_3_attained {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (wobs : EuclideanSpace ℝ (Fin D)) :
    (∃ a : K → ℝ, (∀ b, 0 ≤ a b) ∧ ‖wobs - coneComb w a‖ = Zfarkas w wobs) ∧
    ∀ a : K → ℝ, (∀ b, 0 ≤ a b) → ‖wobs - coneComb w a‖ = Zfarkas w wobs →
      (wobs - coneComb w a ≠ 0 →
        ‖wobs - coneComb w a‖⁻¹ • (wobs - coneComb w a) ∈ polar w ∧
        ⟪‖wobs - coneComb w a‖⁻¹ • (wobs - coneComb w a), wobs⟫ = Zfarkas w wobs) ∧
      (wobs - coneComb w a = 0 → Zfarkas w wobs = ⟪(0 : EuclideanSpace ℝ (Fin D)), wobs⟫) :=
  thm1_3_attained_proved w wobs

/-- Theorem 1 Part 3, display (3.1), second equality: with `Σ = L Lᵀ`, `W = L⁻¹ X`,
`w_obs = L⁻¹ y`, `Z_Farkas = max {wᵀ y : wᵀ X ≤ 0, wᵀ Σ w ≤ 1}`. -/
theorem thm1_3_sigma {D : ℕ} {K : Type*} [Fintype K] (L : Matrix (Fin D) (Fin D) ℝ)
    (hL : IsUnit L.det) (X : K → EuclideanSpace ℝ (Fin D)) (y : EuclideanSpace ℝ (Fin D)) :
    IsGreatest {s | ∃ v : EuclideanSpace ℝ (Fin D), (∀ b, ⟪v, X b⟫ ≤ 0) ∧
        ⟪v, Matrix.toEuclideanLin (L * L.transpose) v⟫ ≤ 1 ∧ s = ⟪v, y⟫}
      (Zfarkas (fun b => Matrix.toEuclideanLin L⁻¹ (X b)) (Matrix.toEuclideanLin L⁻¹ y)) :=
  thm1_3_sigma_proved L hL X y

/-- Theorem 1 Part 3, display (3.2): under `H₀` (whitened data `W a₀ + z`, `z` standard
Gaussian), `P(Z_Farkas ≥ √δ + t) ≤ exp(-t²/2)` with `δ = E‖P_{K̃°}(z)‖²`, proved unconditionally
via Gaussian concentration for 1-Lipschitz functions (Borell–TIS). -/
theorem thm1_3_borellTIS {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (a0 : K → ℝ) (ha0 : ∀ b, 0 ≤ a0 b) (t : ℝ) (ht : 0 < t) :
    (∃ Pp : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
      ∀ z, IsProjOnto (polar w) z (Pp z)) ∧
    ∀ Pp : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
      (∀ z, IsProjOnto (polar w) z (Pp z)) →
      stdGaussian (EuclideanSpace ℝ (Fin D))
          {z | Real.sqrt (∫ x, ‖Pp x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin D))) + t ≤
            Zfarkas w (coneComb w a0 + z)} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
  ⟨One.polar_projector_exists w, fun Pp hPp => thm1_3_borellTIS_proved w Pp hPp a0 ha0 t ht⟩

/-- Theorem 1 Part 3: a polar projector exists and `δ(K̃°) = E‖P_{K̃°}(z)‖² ≤ D`. -/
theorem thm1_3_delta_le {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D)) :
    (∃ Pp : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
      ∀ z, IsProjOnto (polar w) z (Pp z)) ∧
    ∀ Pp : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
      (∀ z, IsProjOnto (polar w) z (Pp z)) →
      ∫ x, ‖Pp x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin D)) ≤ D :=
  ⟨One.polar_projector_exists w, fun Pp hPp => thm1_3_delta_le_proved w Pp hPp⟩

/-! ## Theorem 2 -/

section Thm2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {K : Type*} [Fintype K]

/-- For `A > 0` the 2×2 block `M_b` is positive semidefinite exactly when `β_b² ≤ A γ_b`
(the quadratic Cauchy–Schwarz constraint `γ_b ≥ β_b²/A`). -/
theorem thm2_block_psd_iff (A β γ : ℝ) (hA : 0 < A) :
    (block2 A β γ).PosSemidef ↔ β ^ 2 ≤ A * γ :=
  thm2_block_psd_iff_proved A β γ hA

/-- Theorem 2 Part 1: `A ↦ χ²_{2×2}(A)` is convex on `(0, ∞)`. -/
theorem thm2_1_convex (wobs wGG : V) (wGI wII wIIB : K → V) :
    ConvexOn ℝ (Set.Ioi 0) (chi2_2x2 wobs wGG wGI wII wIIB) :=
  thm2_1_convex_proved wobs wGG wGI wII wIIB

/-- Theorem 2 Part 1: strict Slater feasibility. -/
theorem thm2_1_slater (A : ℝ) (hA : 0 < A) :
    ∃ β γ g : K → ℝ, ∀ b, (block2 A (β b) (γ b)).PosDef ∧ 0 < g b :=
  thm2_1_slater_proved (K := K) A hA

/-- Theorem 2 Part 1: every sublevel set `{A > 0 : χ²_{2×2}(A) ≤ c}` is an interval. -/
theorem thm2_1_sublevel (wobs wGG : V) (wGI wII wIIB : K → V) (c : ℝ) :
    (Set.Ioi (0 : ℝ) ∩ {A | chi2_2x2 wobs wGG wGI wII wIIB A ≤ c}).OrdConnected :=
  thm2_1_sublevel_proved wobs wGG wGI wII wIIB c

/-- The minimum in (3.3) is attained. -/
theorem thm2_min_attained (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) :
    ∃ β γ g : K → ℝ, Feasible2 A β γ g ∧
      chi2_2x2 wobs wGG wGI wII wIIB A = ‖wobs - A • wGG - pred2 wGI wII wIIB β γ g‖ ^ 2 :=
  thm2_min_attained_proved wobs wGG wGI wII wIIB A hA

/-- Theorem 2 Part 2: every feasible dual pair gives a lower bound (affine in `A`). -/
theorem thm2_2_weak (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) (lam : V)
    (t : K → ℝ) (h : DualFeasible2 wGI wII wIIB lam t) :
    dualObj2 wobs wGG A lam t ≤ chi2_2x2 wobs wGG wGI wII wIIB A :=
  thm2_2_weak_proved wobs wGG wGI wII wIIB A hA lam t h

/-- Theorem 2 Part 2, display (3.4): strong duality with zero gap; the dual maximum is attained. -/
theorem thm2_2_strong (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) :
    IsGreatest (dualValues2 wobs wGG wGI wII wIIB A) (chi2_2x2 wobs wGG wGI wII wIIB A) :=
  thm2_2_strong_proved wobs wGG wGI wII wIIB A hA

/-- Theorem 2 Part 3(a): with the PSD constraint dropped, noiseless pure-shear data
`w_obs = A₀ w_GG` are fitted exactly at every `A > 0` when `w_GG ∈ range(W_GI)`. -/
theorem thm2_3a (wGG : V) (wGI : K → V) (hGG : wGG ∈ Submodule.span ℝ (Set.range wGI))
    (A0 A : ℝ) (hA0 : 0 < A0) (hA : 0 < A) :
    chi2_noPSD (A0 • wGG) wGG wGI A = 0 :=
  thm2_3a_proved wGG wGI hGG A0 A hA0 hA

/-- Theorem 2 Part 3(b): under `(H_pt)` there is `κ₁ > 0` with
`‖P_⊥(W_II γ + W^B_II γ^B)‖ ≥ κ₁ (‖γ_{I_E}‖₁ + ‖γ^B_{I_B}‖₁)` for all `γ, γ^B ≥ 0`. -/
theorem thm2_3b_kappa (wGI wII wIIB : K → V) (P : V → V) (hP : IsPerpProj wGI P)
    (hH : Hpt wGI wII wIIB P) :
    ∃ κ1 : ℝ, 0 < κ1 ∧ ∀ γ g : K → ℝ, (∀ b, 0 ≤ γ b) → (∀ b, 0 ≤ g b) →
      κ1 * (∑ b ∈ activeE P wII, γ b + ∑ b ∈ activeB P wIIB, g b) ≤
        ‖P (∑ b, γ b • wII b + ∑ b, g b • wIIB b)‖ :=
  thm2_3b_kappa_proved wGI wII wIIB P hP hH

/-- Theorem 2 Part 3(b), display (3.5): under `(H_pt)` and worst-case tangent degeneracy
`w_GG = -W_GI η` with `W_GI η ≠ 0` (equivalently `η_⊥ ≠ 0`), the local quartic wall holds for
every `c₀ > 0` (with `A = A₀ + δA` the evaluated amplitude) and the global quadratic wall holds
for `A ≥ 2A₀`. -/
theorem thm2_3b_walls (wGG : V) (wGI wII wIIB : K → V) (P : V → V) (hP : IsPerpProj wGI P)
    (hH : Hpt wGI wII wIIB P) (A0 : ℝ) (hA0 : 0 < A0) (η : K → ℝ)
    (hη : wGG = -∑ b, η b • wGI b) (hGG : wGG ≠ 0) :
    (∀ c0 : ℝ, 0 < c0 → ∃ cCS : ℝ, 0 < cCS ∧ ∀ A : ℝ, 0 < A → |A - A0| ≤ c0 * A →
      cCS * (A - A0) ^ 4 / A ^ 2 ≤ chi2_2x2 (A0 • wGG) wGG wGI wII wIIB A) ∧
    (∃ cinf : ℝ, 0 < cinf ∧ ∀ A : ℝ, 2 * A0 ≤ A →
      cinf * A ^ 2 ≤ chi2_2x2 (A0 • wGG) wGG wGI wII wIIB A) :=
  thm2_3b_walls_proved wGG wGI wII wIIB P hP hH A0 hA0 η hη hGG

end Thm2

/-! ## Theorem 3 -/

section Thm3
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Fintype K]

/-- Theorem 3 Part 1: `A ↦ χ²_{3×3}(A)` is convex on `(0, ∞)`. -/
theorem thm3_1_convex (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) :
    ConvexOn ℝ (Set.Ioi 0) (chi2Prof Sig y pred) :=
  thm3_1_convex_proved Sig hSig y pred

/-- Theorem 3 Part 1: strict Slater feasibility. -/
theorem thm3_1_slater (A : ℝ) (hA : 0 < A) :
    ∃ (M : K → Matrix (Fin 3) (Fin 3) ℝ) (g : K → ℝ), ∀ b, (M b).PosDef ∧ M b 0 0 = A ∧ 0 < g b :=
  thm3_1_slater_proved (K := K) A hA

/-- Theorem 3 Part 1, displays (3.6a)–(3.6b): every feasible block obeys the two Cauchy–Schwarz
minors and the coupled Schur constraint. -/
theorem thm3_1_minors (M : Matrix (Fin 3) (Fin 3) ℝ) (A : ℝ) (hA : 0 < A) (hM : M.PosSemidef)
    (h00 : M 0 0 = A) :
    M 0 1 ^ 2 ≤ A * M 1 1 ∧ M 0 2 ^ 2 ≤ A * M 2 2 ∧
      (M 1 2 - M 0 1 * M 0 2 / A) ^ 2 ≤ (M 1 1 - M 0 1 ^ 2 / A) * (M 2 2 - M 0 2 ^ 2 / A) :=
  thm3_1_minors_proved M A hA hM h00

/-- Theorem 3 Part 1: strict radial separation of a lens bin and a source bin (all lens weight at
or below `s`, all source weight at or above `s`, with `s ≤ χ_max`) kills the `gI` integrand almost everywhere and
the magnification-`GI` integrand `q_a^{(L)} n_i` everywhere. -/
theorem thm3_1_separation (F : ℝ → ℝ) (χmax : ℝ) (nL n : ℝ → ℝ) (s : ℝ) (hmax : s ≤ χmax)
    (hL : ∀ χ, s < χ → nL χ = 0) (hS : ∀ χ, χ < s → n χ = 0) :
    (∀ᵐ χ ∂(volume : Measure ℝ), nL χ * n χ = 0) ∧
      ∀ χ, lensKer F χmax (fun _ => nL) 0 χ * n χ = 0 :=
  thm3_1_separation_proved F χmax nL n s hmax hL hS

/-- Theorem 3 Part 1, display (3.6c): if the predictions on the `γ_t` observables `Sγ` involve only
`m_{13}` and `A` (strict separation) and those on the clustering observables `Sw` only `m_{33}`,
`m_{13}` and `A`, and the whitened clustering operator is coercive on nonnegative `m_{33}`, then
`liminf_{A→0⁺} χ²_{3×3}(A) ≥ y_{γ_t}ᵀ Σ_{γ_t}⁻¹ y_{γ_t}` (stated in ε–δ form). -/
theorem thm3_1_lowerWall (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (Sγ Sw : Finset ι)
    (cγ dγ : Sγ → K → ℝ)
    (hγ : ∀ M g, ∀ i : Sγ, pred (M, g) i = ∑ b, (cγ i b * M b 0 2 + dγ i b * M b 0 0))
    (Xgg X13 Xdd : Sw → K → ℝ)
    (hw : ∀ M g, ∀ i : Sw, pred (M, g) i = ∑ b, (Xgg i b * M b 2 2 + X13 i b * M b 0 2 +
      Xdd i b * M b 0 0))
    (cgg : ℝ) (hcgg : 0 < cgg)
    (hcoer : ∀ m : K → ℝ, (∀ b, 0 ≤ m b) →
      cgg * ∑ b, m b ≤ Real.sqrt (qform (subMat Sig Sw) (fun i => ∑ b, Xgg i b * m b))) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 < A → A < δ →
      qform (subMat Sig Sγ) (subVec y Sγ) - ε ≤ chi2Prof Sig y pred A :=
  thm3_1_lowerWall_proved Sig hSig y pred Sγ Sw cγ dγ hγ Xgg X13 Xdd hw cgg hcgg hcoer

/-- Theorem 3 Part 2: the Cholesky-parameterized profile upper-bounds the 3×3 SDP infimum,
`χ²_{3×3}(A) ≤ χ²_Chol(A)` (one-sided bound; makes no claim about strictness or reverse inequality). -/
theorem thm3_2_chol (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (A : ℝ) (hA : 0 < A) :
    chi2Prof Sig y pred A ≤ chi2Chol Sig y pred A :=
  thm3_2_chol_proved Sig hSig y pred A hA

/-- Theorem 3 Part 3(a), display (3.7a): if the CMB-lensing auto-spectrum observables `Sκ` are
predicted as `A y^fid_κκ`, then `χ²_{6×2pt}(A) ≥ (y_κκ - A y^fid)ᵀ Σ_κκ⁻¹ (y_κκ - A y^fid)`. -/
theorem thm3_3a (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (Sκ : Finset ι) (yfid : Sκ → ℝ)
    (hκ : ∀ A M g, Feasible3 A M g → ∀ i : Sκ, pred (M, g) i = A * yfid i) (A : ℝ) (hA : 0 < A) :
    qform (subMat Sig Sκ) (fun i => y i - A * yfid i) ≤ chi2Prof Sig y pred A :=
  thm3_3a_proved Sig hSig y pred Sκ yfid hκ A hA

/-- Theorem 3 Part 3(b), display (3.7b): if moreover `Σ_{κκ,3×2} = 0`, then
`χ²_{6×2pt}(A) ≥ χ²_{3×3}(A) + (y_κκ - A y^fid)ᵀ Σ_κκ⁻¹ (y_κκ - A y^fid)`, where `χ²_{3×3}` is the
profile of the 3×2pt observables `S3` with their marginal covariance. -/
theorem thm3_3b (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (S3 Sκ : Finset ι) (hdisj : Disjoint S3 Sκ)
    (hblock : ∀ i ∈ S3, ∀ j ∈ Sκ, Sig i j = 0) (yfid : Sκ → ℝ)
    (hκ : ∀ A M g, Feasible3 A M g → ∀ i : Sκ, pred (M, g) i = A * yfid i) (A : ℝ) (hA : 0 < A) :
    chi2Prof (subMat Sig S3) (subVec y S3) (subPred pred S3) A +
        qform (subMat Sig Sκ) (fun i => y i - A * yfid i) ≤ chi2Prof Sig y pred A :=
  thm3_3b_proved Sig hSig y pred S3 Sκ hdisj hblock yfid hκ A hA

end Thm3

/-! ## Theorem 4 -/

/-- Theorem 4 Part 1: on every finite radial grid the unequal-time block kernel of a
square-integrable random field is positive semidefinite, and so is its real part (the real
symmetric kernel of a parity-invariant field). -/
theorem thm4_1_kernel_psd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {R m : ℕ} (X : Fin R → Ω → Fin m → ℂ) (hX : ∀ r i, MemLp (fun ω => X r ω i) 2 P) :
    (blockKernel P X).PosSemidef ∧ ((blockKernel P X).map Complex.re).PosSemidef :=
  thm4_1_kernel_psd_proved P X hX

/-- Theorem 4 Part 1, display (3.8) positivity: for pointwise positive semidefinite kernels
`𝓜(k)` and arbitrary weights `W(k)` and measure `μ` for which every entry of `W(k) 𝓜(k) W(k)ᵀ`
is `μ`-integrable, the integrated positive linear congruence `∫ W(k) 𝓜(k) W(k)ᵀ dμ(k)` is positive
semidefinite (matching the positivity structure of (3.8) on finite radial grids). -/
theorem thm4_1_congruence {n B : Type*} [Fintype n] [Fintype B] (μ : Measure ℝ)
    (Mk : ℝ → Matrix n n ℝ) (W : ℝ → Matrix B n ℝ) (hM : ∀ k, (Mk k).PosSemidef)
    (hint : ∀ i j, Integrable (fun k => (W k * Mk k * (W k).transpose) i j) μ) :
    (Matrix.of fun i j => ∫ k, (W k * Mk k * (W k).transpose) i j ∂μ).PosSemidef :=
  thm4_1_congruence_proved μ Mk W hM hint

/-- Theorem 4 Part 2(a): the pure linear-NLA block has rank at most one (rank one for positive
matter power `P_δδ > 0`): `det = 0`, it is not positive definite, and it is PSD when `P_δδ ≥ 0`, so it
lies on the boundary of the PSD cone. -/
theorem thm4_2a_nla (Pdd C₁ : ℝ) :
    (nlaBlock Pdd C₁).det = 0 ∧ (0 ≤ Pdd → (nlaBlock Pdd C₁).PosSemidef) ∧
      ¬ (nlaBlock Pdd C₁).PosDef :=
  thm4_2a_nla_proved Pdd C₁

/-- Theorem 4 Part 2(a): a PSD `2 × 2` equal-time block `M` with `det M > 0` and `P^B_II > 0`
admits an open neighborhood of positive definite symmetric blocks and positive B-mode values. -/
theorem thm4_2a_interior (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosSemidef) (hdet : 0 < M.det)
    (pB : ℝ) (hpB : 0 < pB) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ M' : Matrix (Fin 2) (Fin 2) ℝ, M'.IsHermitian → (∀ i j, |M' i j - M i j| < ε) →
        M'.PosDef) ∧
      ∀ p : ℝ, |p - pB| < ε → 0 < p :=
  thm4_2a_interior_proved M hM hdet pB hpB

/-- Theorem 4 Part 2(a): two perfectly coherent time slices can be jointly singular although each
equal-time block is positive definite. -/
theorem thm4_2a_coherent :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosDef ∧ (Matrix.fromBlocks M M M M).PosSemidef ∧
      ¬ (Matrix.fromBlocks M M M M).PosDef :=
  thm4_2a_coherent_proved

/-- Theorem 4 Part 2(b): a finite piecewise-constant family of PSD blocks is PSD at every point. -/
theorem thm4_2b_blocks {α : Type*} {K : Type*} (blk : K → Matrix (Fin 2) (Fin 2) ℝ)
    (pB : K → ℝ) (hblk : ∀ k, (blk k).PosSemidef) (hpB : ∀ k, 0 ≤ pB k) (assign : α → K) :
    ∀ x, (blk (assign x)).PosSemidef ∧ 0 ≤ pB (assign x) :=
  thm4_2b_blocks_proved blk pB hblk hpB assign

/-- Theorem 4 Part 2(b), unequal-time form: on every finite radial grid, the kernel of a
piecewise-constant family whose cells are mutually uncorrelated (block `blk c` between two grid
points of the same cell `c`, zero between different cells) is positive semidefinite. -/
theorem thm4_2b_kernel {K : Type*} {R : ℕ} (blk : K → Matrix (Fin 2) (Fin 2) ℝ)
    (hblk : ∀ k, (blk k).PosSemidef) (cell : Fin R → K) [DecidableEq K] :
    (Matrix.of fun (ri sj : Fin R × Fin 2) =>
      if cell ri.1 = cell sj.1 then blk (cell ri.1) ri.2 sj.2 else 0).PosSemidef :=
  thm4_2b_kernel_proved blk hblk cell

/-- Theorem 4 Part 3, display (3.9): for independent, identically distributed statistics
`(Δχ²_obs, Δχ²_MC,1, …, Δχ²_MC,N)` (a fixed simple null with matched estimator),
`P(p̂_cal ≤ α) ≤ α`. -/
theorem thm4_3_calibration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (T : Fin (N + 1) → Ω → ℝ) (hTm : ∀ m, Measurable (T m))
    (hind : iIndepFun T P) (hid : ∀ m, IdentDistrib (T m) (T 0) P P) (α : ℝ) :
    P {ω | pcal (fun m => T m ω) ≤ α} ≤ ENNReal.ofReal α :=
  thm4_3_calibration_proved P T hTm hind hid α

/-! ## Theorem 5 -/

/-- Theorem 5 Part 1: the `II` spectra of distinct disjoint bins vanish (`[C^II]_{ab} = 0`,
`a ≠ b`), for every radial weight. -/
theorem thm5_1_II_diag {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (a b : ℕ) (ha1 : 1 ≤ a) (haB : a ≤ B) (hb1 : 1 ≤ b) (hbB : b ≤ B) (hab : a ≠ b)
    (w : ℝ → ℝ) : ∫ χ, n a χ * n b χ * w χ = 0 :=
  thm5_1_II_diag_proved hb a b ha1 haB hb1 hbB hab w

/-- Theorem 5 Part 1: on foreground bin `a`, every other bin's density `n_i` (`i ≠ a`) vanishes
almost everywhere (sharing at most a boundary endpoint, so `∫_{bin a} n_i w = 0`), and for
`edge B ≤ χmax` the kernels of the bins `b < a` vanish everywhere on `[edge (a - 1), edge a]`,
leaving `B - a` cross-bin pairs `(a, b)` with `b > a`. -/
theorem thm5_1_GI_upper {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (a : ℕ) (ha1 : 1 ≤ a) (haB : a ≤ B) :
    (∀ b, 1 ≤ b → b < a → ∀ χ ∈ Set.Icc (edge (a - 1)) (edge a), lensKer F χmax n b χ = 0) ∧
    (∀ i, 1 ≤ i → i ≤ B → i ≠ a → ∀ w : ℝ → ℝ, ∫ χ in edge (a - 1)..edge a, n i χ * w χ = 0) ∧
    (Finset.Ioc a B).card = B - a :=
  thm5_1_GI_upper_proved hb F χmax hmax a ha1 haB

/-- Theorem 5 Part 2, display (3.10b): for `b > a` the kernel on bin `a` is
`q_b(χ) = F(χ)(1 - χ μ_b)`. -/
theorem thm5_2b_kernel {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (a b : ℕ) (ha1 : 1 ≤ a) (hab : a < b)
    (hbB : b ≤ B) :
    ∀ χ ∈ Set.Icc (edge (a - 1)) (edge a), lensKer F χmax n b χ = F χ * (1 - χ * invMean edge n b) :=
  thm5_2b_kernel_proved hb F χmax hmax a b ha1 hab hbB

/-- Theorem 5 Part 2(b): `C_ℓ^{GI,ab} = I₀^{(a)} - I₁^{(a)} μ_b` for every `b > a`, for any
radial `P_{δI}` with integrable weighted moments. -/
theorem thm5_2b_moments {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (P : ℝ → ℝ) (a b : ℕ) (ha1 : 1 ≤ a)
    (hab : a < b) (hbB : b ≤ B)
    (hi0 : IntervalIntegrable (fun χ => χ ^ 0 * F χ * n a χ * P χ / χ ^ 2) volume
      (edge (a - 1)) (edge a))
    (hi1 : IntervalIntegrable (fun χ => χ ^ 1 * F χ * n a χ * P χ / χ ^ 2) volume
      (edge (a - 1)) (edge a)) :
    gi edge F χmax n P a b = moment edge F n P 0 a - moment edge F n P 1 a * invMean edge n b :=
  thm5_2b_moments_proved hb F χmax hmax P a b ha1 hab hbB hi0 hi1

/-- Counting facts used in Theorem 5 Part 2: there are `(B choose 2)` cross pairs,
`(B choose 2) - (B - 1) = (B-1 choose 2)`, `(B choose 2) - (2B - 3) = (B-2 choose 2)` for `B ≥ 2`,
the excesses are `≥ 1` for `B ≥ 3` resp. `B ≥ 4`, and `(10-2 choose 2) = 28`. -/
theorem thm5_2_counts (B : ℕ) :
    Fintype.card (Pairs B) = B.choose 2 ∧ B.choose 2 - (B - 1) = (B - 1).choose 2 ∧
      (2 ≤ B → B.choose 2 - (2 * B - 3) = (B - 2).choose 2) ∧
      (3 ≤ B → 1 ≤ (B - 1).choose 2) ∧ (4 ≤ B → 1 ≤ (B - 2).choose 2) ∧
      (10 - 2).choose 2 = 28 :=
  thm5_2_counts_proved B

/-- Theorem 5 Part 2(a), display (3.10a): piecewise-constant foreground IA. Each bin spans at most
one direction; the total rank is `≤ B - 1` and the excess is `≥ (B-1 choose 2)`, with equality
when every bin's direction is nonzero. -/
theorem thm5_2a_rank {B : ℕ} (edge : ℕ → ℝ) (F : ℝ → ℝ) (χmax : ℝ) (n : ℕ → ℝ → ℝ) :
    let v := fun a => giVec B edge F χmax n (fun _ => 1) a
    (∀ a c, giVec B edge F χmax n (fun _ => c) a = c • v a) ∧
    Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1))) ≤ B - 1 ∧
    (B - 1).choose 2 ≤ Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1)))ᗮ ∧
    ((∀ a ∈ Set.Icc 1 (B - 1), v a ≠ 0) →
      Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1))) = B - 1 ∧
      Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1)))ᗮ = (B - 1).choose 2) :=
  thm5_2a_rank_proved edge F χmax n

/-- Theorem 5 Part 2(b), display (3.10c): every continuous-radial foreground `GI` vector lies in
`span{𝟏_{b>a}, μ_{b>a}}`; bin `a` contributes rank `≤ min(2, B - a)`; the total rank is `≤ 2B - 3`
and the excess is `≥ (B-2 choose 2)`. -/
theorem thm5_2b_rank {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (hB : 2 ≤ B) :
    (∀ a ∈ Set.Icc 1 (B - 1), ∀ P : ℝ → ℝ,
      IntervalIntegrable (fun χ => χ ^ 0 * F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) →
      IntervalIntegrable (fun χ => χ ^ 1 * F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) →
      giVec B edge F χmax n P a ∈ giSpan B (invMean edge n)) ∧
    (∀ a ∈ Set.Icc 1 (B - 1), Module.finrank ℝ
      (Submodule.span ℝ {rowOne B a, rowMu B (invMean edge n) a}) ≤ min 2 (B - a)) ∧
    Module.finrank ℝ (giSpan B (invMean edge n)) ≤ 2 * B - 3 ∧
    (B - 2).choose 2 ≤ Module.finrank ℝ (giSpan B (invMean edge n))ᗮ :=
  thm5_2b_rank_proved hb F χmax hmax hB (fun P a b h1 h2 h3 hi0 hi1 => thm5_2b_moments hb F χmax hmax P a b h1 h2 h3 hi0 hi1)

/-- Theorem 5 Part 2(b): strictly ordered disjoint bins have `μ_2 > μ_3 > ⋯ > μ_B > 0`. -/
theorem thm5_2b_mu_strict {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n) :
    (∀ b, 1 ≤ b → b < B → invMean edge n (b + 1) < invMean edge n b) ∧
      (1 ≤ B → 0 < invMean edge n B) :=
  thm5_2b_mu_strict_proved hb

/-- Theorem 5 Part 2(b), exact equality (linear algebra): when `μ_2 > ⋯ > μ_B`, the span of
`{𝟏_{b>a}, μ_{b>a}}` has dimension exactly `2B - 3` and codimension exactly `(B-2 choose 2)`. -/
theorem thm5_2b_exact (B : ℕ) (hB : 2 ≤ B) (μ : ℕ → ℝ)
    (hμ : ∀ b c, 2 ≤ b → b < c → c ≤ B → μ c < μ b) :
    Module.finrank ℝ (giSpan B μ) = 2 * B - 3 ∧
      Module.finrank ℝ (giSpan B μ)ᗮ = (B - 2).choose 2 :=
  thm5_2b_exact_proved B hB μ hμ

/-- Theorem 5 Part 2(b), exact equality (realizability): with a positive continuous `F`, the
`GI` vectors obtained from `P_{δI} ≡ 1` and `P_{δI}(χ) = χ` already span `span{𝟏_{b>a}, μ_{b>a}}`
(the moments `(I₀, I₁)` span `ℝ²` on every positive-measure bin). -/
theorem thm5_2b_generic {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Ioi 0)) (hFpos : ∀ χ, 0 < χ → 0 < F χ)
    (χmax : ℝ) (hmax : edge B ≤ χmax) (hB : 2 ≤ B) :
    Submodule.span ℝ ((fun aP : ℕ × (ℝ → ℝ) => giVec B edge F χmax n aP.2 aP.1) ''
        (Set.Icc 1 (B - 1) ×ˢ {fun _ => 1, fun χ => χ})) = giSpan B (invMean edge n) :=
  thm5_2b_generic_proved hb F hF hFpos χmax hmax hB

/-- Theorem 5, dual-cone embedding of geometric nulling (matching angular design): if every `GI`
column's cross-bin part lies in a subspace `U` (for instance `span{𝟏_{b>a}, μ_{b>a}}`, or the span
of the one-slice directions) and every `II`, `II^B` column is carried by the auto pairs, then for a
nulling vector `v` (cross-bin support, orthogonal to `U`) the pair `(c Lᵀ v, 0)` is feasible for
the dual (3.4) of the whitened design, with equality `λᵀ w_{II,b} = 0`. -/
theorem thm5_dual {B : ℕ} {K : Type*} [Fintype K] (U : Submodule ℝ (PairSpace B))
    (xGI xII xIIB : K → EuclideanSpace ℝ (Pairs B ⊕ Fin B))
    (hGI : ∀ k, offPart B (xGI k) ∈ U)
    (hII : ∀ k p, xII k (Sum.inl p) = 0) (hIIB : ∀ k p, xIIB k (Sum.inl p) = 0)
    (v : EuclideanSpace ℝ (Pairs B ⊕ Fin B)) (hv0 : ∀ i, v (Sum.inr i) = 0)
    (hv : offPart B v ∈ Uᗮ) (L : Matrix (Pairs B ⊕ Fin B) (Pairs B ⊕ Fin B) ℝ)
    (hL : IsUnit L.det) (c : ℝ) :
    let lam := c • Matrix.toEuclideanLin L.transpose v
    let w := fun x => Matrix.toEuclideanLin L⁻¹ x
    DualFeasible2 (fun k => w (xGI k)) (fun k => w (xII k)) (fun k => w (xIIB k)) lam 0 ∧
      ∀ k, ⟪lam, w (xII k)⟫ = 0 ∧ ⟪lam, w (xGI k)⟫ = 0 ∧ ⟪lam, w (xIIB k)⟫ = 0 :=
  thm5_dual_proved U xGI xII xIIB hGI hII hIIB v hv0 hv L hL c

end WeakLensingIACone

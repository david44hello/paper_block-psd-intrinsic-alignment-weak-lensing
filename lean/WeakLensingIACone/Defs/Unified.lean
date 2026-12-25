-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# Shared definitions for Theorems 1–5 (`WeakLensingIACone`)
Mathematical definitions for the pure-shear cone and polar certificate (Theorem 1), the 2×2
block-PSD profile, its dual, and the pointedness hypothesis `(H_pt)` (Theorem 2), the 3×3
block-PSD and Cholesky profiles with a covariance matrix (Theorem 3), unequal-time finite-grid
block kernels, linear-NLA blocks, and Monte Carlo calibration (Theorem 4), and disjoint
tomographic bins and foreground-IA subspaces (Theorem 5).
* `KGG q a c` is the continuum single-multipole pure-shear cone
  `{∫ q(χ) q(χ)ᵀ dν(χ) : ν a finite measure carried by [a, c]}` (entrywise integrals).
* `coneComb w a = ∑_b a_b w_b`, `finCone w = {coneComb w a : a ≥ 0}`, and
  `polar w = {u : uᵀ w_b ≤ 0 ∀ b}` for whitened columns `w`.
* `Zfarkas w wobs = inf_{a ≥ 0} ‖wobs - ∑_b a_b w_b‖` (attained per `thm1_3_attained`).
* `IsProjOnto S z p` says `p` is a nearest point of `S` to `z`.
* `block2 A β γ`, `Feasible2`, `pred2`, `chi2_2x2` (infimum; attained per `thm2_min_attained`),
  `DualFeasible2`, `dualObj2`, `dualValues2`, `chi2_noPSD`, and `(H_pt)` (`IsPerpProj`, `activeE`,
  `activeB`, `projCone`, `Hpt`) define the 2×2 profile and dual in a real inner product space `V`.
* `Blocks3`, `qform`, `Feasible3`, `chi2Prof` (infimum), `subMat`, `subVec`, `subPred`,
  `FeasibleChol`, and `chi2Chol` define the 3×3 and Cholesky profiles over finite observables `ι`.
* `blockKernel P X` is the `(mR) × (mR)` unequal-time block kernel on a finite radial grid of `R`
  points; `nlaBlock Pdd C₁` is the pure linear-NLA equal-time block
  `P_δδ · [[1, C₁], [C₁, C₁²]]` (rank at most one: rank one when `P_δδ > 0`, rank zero when
  `P_δδ = 0`); `pcal t` is the Monte Carlo p-value (3.9) with index `0` observed.
* `DisjointBins B edge n`, `lensKer`, `invMean`, `gi`, `moment`, `Pairs`, `PairSpace`, `rowOne`,
  `rowMu`, `giSpan`, `giVec`, and `offPart` define the disjoint tomographic bin setup of Theorem 5
  (bins `1, …, B` carried by `[edge (i-1), edge i]`, with `F : ℝ → ℝ` left arbitrary except where
  positivity and continuity are assumed in `thm5_2b_generic`).
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ComplexOrder

/-! ## Shared Definitions: Theorem 1 -/
/-- The outer product `v vᵀ` (rank one when `v ≠ 0`, zero when `v = 0`). -/
def outerSelf {B : ℕ} (v : Fin B → ℝ) : Matrix (Fin B) (Fin B) ℝ := Matrix.vecMulVec v v
/-- The continuum pure-shear cone `K_GG` on `[a, c]`: all matrices `∫ q qᵀ dν` for finite
measures `ν` carried by `[a, c]`. -/
def KGG {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ) : Set (Matrix (Fin B) (Fin B) ℝ) :=
  {C | ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Set.Icc a c)ᶜ = 0 ∧
    C = Matrix.of fun i j => ∫ χ, q χ i * q χ j ∂ν}

section DefsThm1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Type*} [Fintype K]
/-- `∑_b a_b w_b`. -/
def coneComb (w : K → E) (a : K → ℝ) : E := ∑ b, a b • w b
/-- The finite inner-approximation cone `K̃_B = {W a : a ≥ 0}`. -/
def finCone (w : K → E) : Set E := {x | ∃ a : K → ℝ, (∀ b, 0 ≤ a b) ∧ x = coneComb w a}
/-- The polar cone `K̃_B° = {u : uᵀ w_b ≤ 0 for every b}`. -/
def polar (w : K → E) : Set E := {u | ∀ b, ⟪u, w b⟫ ≤ 0}
/-- `Z_Farkas = inf_{a ≥ 0} ‖w_obs - W a‖`. -/
def Zfarkas (w : K → E) (wobs : E) : ℝ :=
  sInf {s | ∃ a : K → ℝ, (∀ b, 0 ≤ a b) ∧ s = ‖wobs - coneComb w a‖}
/-- `p` is a nearest point of `S` to `z`. -/
def IsProjOnto (S : Set E) (z p : E) : Prop := p ∈ S ∧ ∀ x ∈ S, ‖z - p‖ ≤ ‖z - x‖

end DefsThm1

/-! ## Shared Definitions: Theorem 2 -/

section DefsThm2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {K : Type*} [Fintype K]
/-- The 2×2 block `M_b = [[A, β], [β, γ]]` of (3.3). -/
def block2 (A β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![A, β; β, γ]
/-- Feasibility in (3.3): every `M_b ⪰ 0` and every `γ_b^B ≥ 0`. -/
def Feasible2 (A : ℝ) (β γ g : K → ℝ) : Prop :=
  ∀ b, (block2 A (β b) (γ b)).PosSemidef ∧ 0 ≤ g b
/-- The model term `∑_b (β_b w_{GI,b} + γ_b w_{II,b} + γ_b^B w^B_{II,b})` of (3.3). -/
def pred2 (wGI wII wIIB : K → V) (β γ g : K → ℝ) : V :=
  ∑ b, (β b • wGI b + γ b • wII b + g b • wIIB b)
/-- The profile `χ²_{2×2}(A)` of (3.3), as an infimum over the feasible set. -/
def chi2_2x2 (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) : ℝ :=
  sInf {x | ∃ β γ g : K → ℝ, Feasible2 A β γ g ∧
    x = ‖wobs - A • wGG - pred2 wGI wII wIIB β γ g‖ ^ 2}
/-- The constraints of (3.4): `t ≥ 0`, `λᵀw_{II,b} ≤ 0`, `λᵀw^B_{II,b} ≤ 0`,
`(λᵀw_{GI,b})² ≤ 2 t_b (-λᵀw_{II,b})` for every block `b`. -/
def DualFeasible2 (wGI wII wIIB : K → V) (lam : V) (t : K → ℝ) : Prop :=
  ∀ b, 0 ≤ t b ∧ ⟪lam, wII b⟫ ≤ 0 ∧ ⟪lam, wIIB b⟫ ≤ 0 ∧
    ⟪lam, wGI b⟫ ^ 2 ≤ 2 * t b * (-⟪lam, wII b⟫)
/-- The objective of (3.4): `2λᵀ(w_obs - A w_GG) - ‖λ‖² - A ∑_b t_b`. -/
def dualObj2 (wobs wGG : V) (A : ℝ) (lam : V) (t : K → ℝ) : ℝ :=
  2 * ⟪lam, wobs - A • wGG⟫ - ‖lam‖ ^ 2 - A * ∑ b, t b
/-- The set of dual values of (3.4) over all feasible dual pairs. -/
def dualValues2 (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) : Set ℝ :=
  {x | ∃ (lam : V) (t : K → ℝ), DualFeasible2 wGI wII wIIB lam t ∧ x = dualObj2 wobs wGG A lam t}
/-- The profile of Theorem 2 Part 3(a) with the PSD constraint dropped: `γ ≡ 0`, `γ^B ≡ 0`,
`β` free. -/
def chi2_noPSD (wobs wGG : V) (wGI : K → V) (A : ℝ) : ℝ :=
  sInf {x | ∃ β : K → ℝ, x = ‖wobs - A • wGG - ∑ b, β b • wGI b‖ ^ 2}
/-- `P` is the orthogonal projection onto `range(W_GI)^⊥`. -/
def IsPerpProj (wGI : K → V) (P : V → V) : Prop :=
  ∀ v, P v ∈ (Submodule.span ℝ (Set.range wGI))ᗮ ∧ v - P v ∈ Submodule.span ℝ (Set.range wGI)

open Classical in
/-- `I_E = {b : P_⊥ w_{II,b} ≠ 0}`. -/
def activeE (P : V → V) (wII : K → V) : Finset K := Finset.univ.filter fun b => P (wII b) ≠ 0

open Classical in
/-- `I_B = {b : P_⊥ w^B_{II,b} ≠ 0}`. -/
def activeB (P : V → V) (wIIB : K → V) : Finset K := Finset.univ.filter fun b => P (wIIB b) ≠ 0
/-- `C_{II,⊥} = P_⊥ cone({w_{II,b}}_{b ∈ I_E}, {w^B_{II,b}}_{b ∈ I_B})`. -/
def projCone (P : V → V) (wII wIIB : K → V) : Set V :=
  {x | ∃ γ g : K → ℝ, (∀ b, 0 ≤ γ b) ∧ (∀ b, 0 ≤ g b) ∧
    x = P (∑ b ∈ activeE P wII, γ b • wII b + ∑ b ∈ activeB P wIIB, g b • wIIB b)}
/-- The hypothesis `(H_pt)` of Theorem 2 Part 3(b): (i) every block with a nonzero `GI` or `II`
column lies in `I_E` and every block with a nonzero `II^B` column lies in `I_B`; (ii)
`projCone P wII wIIB` contains no nonzero opposite pair (meaning pointedness of the projected cone
`C_{II,⊥}` when `P` satisfies `IsPerpProj wGI P`, supplied separately). -/
def Hpt (wGI wII wIIB : K → V) (P : V → V) : Prop :=
  (∀ b, (wGI b ≠ 0 ∨ wII b ≠ 0) → b ∈ activeE P wII) ∧
  (∀ b, wIIB b ≠ 0 → b ∈ activeB P wIIB) ∧
  (∀ x, x ∈ projCone P wII wIIB → -x ∈ projCone P wII wIIB → x = 0)

end DefsThm2

/-! ## Shared Definitions: Theorem 3 -/

section DefsThm3
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Fintype K]
/-- The block variables `(M_b, γ_b^B)`. -/
abbrev Blocks3 (K : Type*) := (K → Matrix (Fin 3) (Fin 3) ℝ) × (K → ℝ)
/-- `rᵀ Σ⁻¹ r`. -/
def qform {κ : Type*} [Fintype κ] [DecidableEq κ] (Sig : Matrix κ κ ℝ) (r : κ → ℝ) : ℝ :=
  r ⬝ᵥ (Sig⁻¹ *ᵥ r)
/-- Feasibility: `M_b ⪰ 0`, `(M_b)_{11} = A`, `γ_b^B ≥ 0`. -/
def Feasible3 (A : ℝ) (M : K → Matrix (Fin 3) (Fin 3) ℝ) (g : K → ℝ) : Prop :=
  ∀ b, (M b).PosSemidef ∧ M b 0 0 = A ∧ 0 ≤ g b
/-- The profile `inf {(y - pred(M, γ^B))ᵀ Σ⁻¹ (y - pred(M, γ^B)) : feasible}`. -/
def chi2Prof (Sig : Matrix ι ι ℝ) (y : ι → ℝ) (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (A : ℝ) : ℝ :=
  sInf {x | ∃ M g, Feasible3 A M g ∧ x = qform Sig (y - pred (M, g))}
/-- The marginal covariance `Σ_SS` on a set `S` of observables. -/
def subMat (Sig : Matrix ι ι ℝ) (S : Finset ι) : Matrix S S ℝ := Sig.submatrix Subtype.val Subtype.val
/-- The data block `y_S`. -/
def subVec (y : ι → ℝ) (S : Finset ι) : S → ℝ := fun i => y i
/-- The model restricted to the observables `S`. -/
def subPred (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (S : Finset ι) : Blocks3 K →ₗ[ℝ] (S → ℝ) :=
  LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ pred
/-- Cholesky feasibility: `L_b` lower triangular with `(L_b)_{11} = √A`, `γ_b^B ≥ 0`. -/
def FeasibleChol (A : ℝ) (L : K → Matrix (Fin 3) (Fin 3) ℝ) (g : K → ℝ) : Prop :=
  ∀ b, (∀ i j : Fin 3, i < j → L b i j = 0) ∧ L b 0 0 = Real.sqrt A ∧ 0 ≤ g b
/-- The Cholesky profile: the infimum over `M_b = L_b L_bᵀ` with Cholesky-feasible `L`. -/
def chi2Chol (Sig : Matrix ι ι ℝ) (y : ι → ℝ) (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (A : ℝ) : ℝ :=
  sInf {x | ∃ L g, FeasibleChol A L g ∧
    x = qform Sig (y - pred (fun b => L b * (L b).transpose, g))}

end DefsThm3

/-! ## Shared Definitions: Theorem 4 -/
/-- The unequal-time Gram block kernel on a radial grid: entry `((r, i), (s, j))` is the
unnormalized integral `∫ X_{r,i} · conj X_{s,j} dP` against `P` (a probabilistic second moment
when `P` is a probability measure, and a covariance for centered amplitudes). -/
def blockKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {R m : ℕ}
    (X : Fin R → Ω → Fin m → ℂ) : Matrix (Fin R × Fin m) (Fin R × Fin m) ℂ :=
  Matrix.of fun ri sj => ∫ ω, X ri.1 ω ri.2 * (starRingEnd ℂ) (X sj.1 ω sj.2) ∂P
/-- The pure linear-NLA equal-time block `P_δδ [[1, C₁], [C₁, C₁²]]` (rank at most one: rank one
when `P_δδ > 0`, rank zero when `P_δδ = 0`). -/
def nlaBlock (Pdd C₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Pdd, C₁ * Pdd; C₁ * Pdd, C₁ ^ 2 * Pdd]

open Classical in
/-- The Monte Carlo p-value (3.9): `(1 + #{m ≥ 1 : t_m ≥ t_0}) / (1 + N)`. -/
def pcal {N : ℕ} (t : Fin (N + 1) → ℝ) : ℝ :=
  (1 + ((Finset.univ.filter fun m : Fin (N + 1) => m ≠ 0 ∧ t 0 ≤ t m).card : ℝ)) / (1 + N)

/-! ## Shared Definitions: Theorem 5 -/
/-- The hypotheses of Theorem 5 on bin edges `edge 0 < ⋯ < edge B` and densities `n 1, …, n B`. -/
structure DisjointBins (B : ℕ) (edge : ℕ → ℝ) (n : ℕ → ℝ → ℝ) : Prop where
  edge_pos : 0 < edge 0
  edge_lt : ∀ i, i < B → edge i < edge (i + 1)
  nonneg : ∀ i χ, 0 ≤ n i χ
  supp : ∀ i, 1 ≤ i → i ≤ B → ∀ χ, χ ∉ Set.Icc (edge (i - 1)) (edge i) → n i χ = 0
  integrable : ∀ i, 1 ≤ i → i ≤ B → IntegrableOn (n i) (Set.Icc (edge (i - 1)) (edge i))
  mass : ∀ i, 1 ≤ i → i ≤ B → ∫ χ in edge (i - 1)..edge i, n i χ = 1
/-- The lensing kernel `q_b(χ) = F(χ) ∫_χ^{χmax} n_b(χ') (χ' - χ)/χ' dχ'`. -/
def lensKer (F : ℝ → ℝ) (χmax : ℝ) (n : ℕ → ℝ → ℝ) (b : ℕ) (χ : ℝ) : ℝ :=
  F χ * ∫ χ' in χ..χmax, n b χ' * ((χ' - χ) / χ')
/-- `μ_b = ∫_{χ_{b-1}}^{χ_b} n_b(χ')/χ' dχ'`. -/
def invMean (edge : ℕ → ℝ) (n : ℕ → ℝ → ℝ) (b : ℕ) : ℝ :=
  ∫ χ' in edge (b - 1)..edge b, n b χ' / χ'
/-- The `GI` contribution of foreground bin `a` to the pair `(a, b)`:
`∫_{χ_{a-1}}^{χ_a} q_b(χ) n_a(χ) P(χ) dχ/χ²`. -/
def gi (edge : ℕ → ℝ) (F : ℝ → ℝ) (χmax : ℝ) (n : ℕ → ℝ → ℝ) (P : ℝ → ℝ) (a b : ℕ) : ℝ :=
  ∫ χ in edge (a - 1)..edge a, lensKer F χmax n b χ * n a χ * P χ / χ ^ 2
/-- The radial moment `I_m^{(a)} = ∫_{χ_{a-1}}^{χ_a} χ^m F(χ) n_a(χ) P(χ) dχ/χ²`. -/
def moment (edge : ℕ → ℝ) (F : ℝ → ℝ) (n : ℕ → ℝ → ℝ) (P : ℝ → ℝ) (m a : ℕ) : ℝ :=
  ∫ χ in edge (a - 1)..edge a, χ ^ m * F χ * n a χ * P χ / χ ^ 2
/-- The cross-bin pairs `(a, b)` with `1 ≤ a < b ≤ B`. -/
def Pairs (B : ℕ) : Type := {p : Fin (B + 1) × Fin (B + 1) // 1 ≤ p.1.val ∧ p.1 < p.2}
instance (B : ℕ) : Fintype (Pairs B) := by unfold Pairs; infer_instance
instance (B : ℕ) : DecidableEq (Pairs B) := by unfold Pairs; infer_instance
/-- `ℝ^{(B choose 2)}` indexed by cross-bin pairs, with its Euclidean inner product. -/
abbrev PairSpace (B : ℕ) := EuclideanSpace ℝ (Pairs B)

open Classical in
/-- `𝟏_{b>a}` on row `a`: `1` at every pair `(a, b)`, `0` elsewhere. -/
def rowOne (B : ℕ) (a : ℕ) : PairSpace B :=
  WithLp.toLp 2 fun p => if p.1.1.val = a then 1 else 0

open Classical in
/-- `μ_{b>a}` on row `a`: `μ_b` at every pair `(a, b)`, `0` elsewhere. -/
def rowMu (B : ℕ) (μ : ℕ → ℝ) (a : ℕ) : PairSpace B :=
  WithLp.toLp 2 fun p => if p.1.1.val = a then μ p.1.2.val else 0
/-- The span of the continuous-radial foreground `GI` directions `{𝟏_{b>a}, μ_{b>a}}`,
`a = 1, …, B - 1`. -/
def giSpan (B : ℕ) (μ : ℕ → ℝ) : Submodule ℝ (PairSpace B) :=
  Submodule.span ℝ ((fun a => rowOne B a) '' Set.Icc 1 (B - 1) ∪
    (fun a => rowMu B μ a) '' Set.Icc 1 (B - 1))

open Classical in
/-- The `GI` vector of foreground bin `a`: `C_ℓ^{GI,ab}` (its bin-`a` part) at every pair `(a, b)`,
`0` at pairs not on row `a`. -/
def giVec (B : ℕ) (edge : ℕ → ℝ) (F : ℝ → ℝ) (χmax : ℝ) (n : ℕ → ℝ → ℝ) (P : ℝ → ℝ) (a : ℕ) :
    PairSpace B :=
  WithLp.toLp 2 fun p => if p.1.1.val = a then gi edge F χmax n P a p.1.2.val else 0
/-- The off-diagonal (cross-bin) part of an angular data vector indexed by
`Pairs B ⊕ Fin B` (cross pairs, then the `B` auto pairs). -/
def offPart (B : ℕ) (x : EuclideanSpace ℝ (Pairs B ⊕ Fin B)) : PairSpace B :=
  WithLp.toLp 2 fun p => x (Sum.inl p)

/-! ## Theorem 1: Multi-Multipole Real-Space Cone and Hankel Map -/
/-- Real-valued Bessel function `J_n(x)` from Mathlib's `Complex.besselJ`. -/
def hankelBessel (n : ℕ) (x : ℝ) : ℝ := (Complex.besselJ (n : ℂ) (x : ℂ)).re
/-- Single-multipole continuum pure-shear matrix `∫ q_i(χ) q_j(χ) P(χ) dχ / χ²`. -/
def pureShearSpec {B : ℕ} (q : ℝ → Fin B → ℝ) (P : ℝ → ℝ) : Matrix (Fin B) (Fin B) ℝ :=
  Matrix.of fun i j => ∫ χ, q χ i * q χ j * P χ / χ ^ 2
/-- Linear real-space map from multipole spectra `C : L → Matrix (Fin B) (Fin B) ℝ` to `ℝ^D`. -/
def hankelObs {B D : ℕ} {L : Type*} [Fintype L] (weight : Fin D → L → Fin B → Fin B → ℝ) :
    (L → Matrix (Fin B) (Fin B) ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) where
  toFun C := WithLp.toLp 2 fun d => ∑ ℓ, ∑ i, ∑ j, weight d ℓ i j * C ℓ i j
  map_add' C₁ C₂ := by ext d; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r C := by ext d; simp [Finset.mul_sum, mul_left_comm]
/-- Pure-shear Hankel weight (`J_0` for `ξ_+`, `J_4` for `ξ_-`) at scale `θ d`, bins `(binI d, binJ d)`. -/
def pureShearHankelWeight {B D : ℕ} {L : Type*} (ell wℓ : L → ℝ) (θ : Fin D → ℝ)
    (binI binJ : Fin D → Fin B) (isPlus : Fin D → Bool) (d : Fin D) (ℓ : L) (i j : Fin B) : ℝ :=
  if i = binI d ∧ j = binJ d then wℓ ℓ * hankelBessel (if isPlus d then 0 else 4) (ell ℓ * θ d) else 0
/-- Multi-multipole continuum real-space pure-shear cone `K_GG^obs`. -/
def KGGobs {B D : ℕ} {L : Type*} (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (obs : (L → Matrix (Fin B) (Fin B) ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {y | ∃ C : L → Matrix (Fin B) (Fin B) ℝ, (∀ ℓ, C ℓ ∈ KGG q a c) ∧ y = obs C}

/-! ## Theorem 3: Eq. (2.3) Separation, 3×3 SDP Dual, and CMB Lensing -/
/-- Eq. (2.3) galaxy–galaxy lensing spectrum `C_ℓ^{gγ,ai}` with `gI` and magnification `α`. -/
def C_ggamma (F : ℝ → ℝ) (χmax : ℝ) (nL nS : ℝ → ℝ) (α : ℝ) (Pdg PIg Pdd PdI : ℝ → ℝ) : ℝ :=
  ∫ χ in (0 : ℝ)..χmax,
    (nL χ * lensKer F χmax (fun _ => nS) 0 χ * Pdg χ + nL χ * nS χ * PIg χ +
      α * lensKer F χmax (fun _ => nL) 0 χ *
        (lensKer F χmax (fun _ => nS) 0 χ * Pdd χ + nS χ * PdI χ)) / χ ^ 2
/-- Dual feasibility for the `3 × 3` block-PSD SDP `chi2Prof Sig y pred A`. -/
def DualFeasible3 {ι K : Type*} [Fintype ι] [Fintype K]
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (lam : ι → ℝ) (t : K → ℝ)
    (Z : K → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ b, (Z b).PosSemidef) ∧
  (∀ M : K → Matrix (Fin 3) (Fin 3) ℝ, (∀ b, (M b).IsSymm) →
    2 * (lam ⬝ᵥ pred (M, 0)) = ∑ b, (t b * M b 0 0 - (Z b * M b).trace)) ∧
  (∀ g : K → ℝ, (∀ b, 0 ≤ g b) → lam ⬝ᵥ pred (0, g) ≤ 0)
/-- Dual objective `2 λᵀ y - λᵀ Σ λ - A ∑_b t_b` for the `3 × 3` block-PSD SDP. -/
def dualObj3 {ι K : Type*} [Fintype ι] [Fintype K] (Sig : Matrix ι ι ℝ) (y : ι → ℝ) (A : ℝ)
    (lam : ι → ℝ) (t : K → ℝ) : ℝ :=
  2 * (lam ⬝ᵥ y) - lam ⬝ᵥ (Sig *ᵥ lam) - A * ∑ b, t b
/-- CMB lensing convergence kernel `q_κ(χ) = F(χ)((χ_* - χ)/χ_*) 1_{(0, χ_*)}(χ)` (`n_κ ≡ 0`). -/
def qCMB (F : ℝ → ℝ) (χstar χ : ℝ) : ℝ :=
  if 0 < χ ∧ χ < χstar then F χ * ((χstar - χ) / χstar) else 0
/-- CMB lensing auto-spectrum `C_ℓ^{κκ}` (`n_κ ≡ 0`). -/
def C_kk (F : ℝ → ℝ) (χmax χstar : ℝ) (Pdd : ℝ → ℝ) : ℝ :=
  ∫ χ in (0 : ℝ)..χmax, qCMB F χstar χ ^ 2 * Pdd χ / χ ^ 2
/-- CMB lensing × shear cross-spectrum `C_ℓ^{κγ_i}` (`n_κ ≡ 0`). -/
def C_kgamma (F : ℝ → ℝ) (χmax χstar : ℝ) (nS Pdd PdI : ℝ → ℝ) : ℝ :=
  ∫ χ in (0 : ℝ)..χmax,
    qCMB F χstar χ * (lensKer F χmax (fun _ => nS) 0 χ * Pdd χ + nS χ * PdI χ) / χ ^ 2
/-- CMB lensing × clustering cross-spectrum `C_ℓ^{κg_a}` (`n_κ ≡ 0`). -/
def C_kg (F : ℝ → ℝ) (χmax χstar : ℝ) (nL : ℝ → ℝ) (α : ℝ) (Pdg Pdd : ℝ → ℝ) : ℝ :=
  ∫ χ in (0 : ℝ)..χmax,
    qCMB F χstar χ * (nL χ * Pdg χ + α * lensKer F χmax (fun _ => nL) 0 χ * Pdd χ) / χ ^ 2

/-! ## Theorem 4: Spherical Bessel, Continuous Eq. (3.8), TATT, and Gaussian-SDP Bridge -/
/-- Spherical Bessel function `j_ℓ(x) = √(π/(2x)) J_{ℓ+1/2}(x)` from `Complex.besselJ` (with
removable singularity `j_0(0) = 1`, `j_ℓ(0) = 0` for `ℓ ≥ 1` at `x = 0`). -/
def sphericalBessel (ℓ : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then (if ℓ = 0 then 1 else 0)
  else Real.sqrt (Real.pi / (2 * x)) * (Complex.besselJ ((ℓ : ℂ) + 1 / 2) (x : ℂ)).re
/-- Inside-integral spin-2 gradient transfer kernel `√((ℓ+2)!/(ℓ-2)!) j_ℓ(kχ)/(kχ)²` (Kilbinger et al. 2017). -/
def spin2GradKernel (ℓ : ℕ) (k χ : ℝ) : ℝ :=
  Real.sqrt (((ℓ + 2).factorial : ℝ) / ((ℓ - 2).factorial : ℝ)) *
    sphericalBessel ℓ (k * χ) / (k * χ) ^ 2
/-- Curved-sky helicity-`0, ±1, ±2` spherical-Bessel E-mode radial transfer kernels for 3D spin-2
TATT fields (Hu & White 1997; Schmidt & Jeong 2012; Blazek et al. 2019). -/
def tattHelicityKernel (h : Fin 3) (ℓ : ℕ) (k χ : ℝ) : ℝ :=
  let x := k * χ
  match h with
  | ⟨0, _⟩ => spin2GradKernel ℓ k χ
  | ⟨1, _⟩ => (1 / 2) * Real.sqrt (((ℓ - 1 : ℕ) * (ℓ + 2) : ℝ)) *
      (((ℓ + 1 : ℝ) * sphericalBessel ℓ x) / x ^ 2 - sphericalBessel (ℓ + 1) x / x)
  | ⟨2, _⟩ => (1 / 4) *
      ((-2 + (((ℓ + 1 : ℝ) * ((ℓ : ℝ) + 2)) / x ^ 2)) * sphericalBessel ℓ x -
        2 * sphericalBessel (ℓ + 1) x / x)
/-- Physical curved-sky radial transfer matrix combining exact spherical-Bessel kernels for
gravitational lensing (`spin2GradKernel`), helicity-`0, ±1, ±2` spin-2 TATT intrinsic alignments
(`tattHelicityKernel`), and galaxy clustering (`sphericalBessel`). -/
def curvedSkyTransfer {B : ℕ} (q nI nG : ℝ → Fin B → ℝ) (ℓ : ℕ) (k χ : ℝ) :
    Matrix (Fin B) (Fin 5) ℝ :=
  Matrix.of fun a i =>
    match i with
    | ⟨0, _⟩ => q χ a * spin2GradKernel ℓ k χ
    | ⟨1, _⟩ => nI χ a * tattHelicityKernel 0 ℓ k χ
    | ⟨2, _⟩ => nI χ a * tattHelicityKernel 1 ℓ k χ
    | ⟨3, _⟩ => nI χ a * tattHelicityKernel 2 ℓ k χ
    | ⟨4, _⟩ => nG χ a * sphericalBessel ℓ (k * χ)
/-- Unequal-time real-part cross-power kernel `Re E[X(k, χ₁) X(k, χ₂)†]` of an `L²` 3D field. -/
def contCrossPower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (X : ℝ → ℝ → Ω → Fin m → ℂ) (k χ₁ χ₂ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (∫ ω, X k χ₁ ω i * (starRingEnd ℂ) (X k χ₂ ω j) ∂P).re
/-- Continuum unequal-time kernel PSD: on every finite positive radial grid `χ : Fin R → ℝ`,
the `(R × m) × (R × m)` block kernel `[M(k; χ_r, χ_s)]` is real symmetric positive semidefinite. -/
def RadialPSD {m : ℕ} (M : ℝ → ℝ → ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → ∀ R : ℕ, ∀ χ : Fin R → ℝ, (∀ r, 0 < χ r) →
    (Matrix.of fun p q : Fin R × Fin m => M k (χ p.1) (χ q.1) p.2 q.2).PosSemidef
/-- Exact curved-sky continuous triple integral (3.8):
`(2/π) ∫_0^∞ k² dk ∬ W(k, χ₁) M(k; χ₁, χ₂) W(k, χ₂)ᵀ dχ₁ dχ₂`. -/
def curvedSkySpec {B m : ℕ} (W : ℝ → ℝ → Matrix (Fin B) (Fin m) ℝ)
    (M : ℝ → ℝ → ℝ → Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin B) (Fin B) ℝ :=
  (2 / Real.pi) • Matrix.of fun a b =>
    ∫ k in Set.Ioi (0 : ℝ),
      (k ^ 2 * (∫ χ₁, (∫ χ₂, (W k χ₁ * M k χ₁ χ₂ * (W k χ₂).transpose) a b)))
/-- Continuum TATT symmetric traceless tensor `C₁ s + C_{1δ} δ s + C₂ (s² - (Tr(s²)/3) I)` (Blazek et al. 2019). -/
def tattTensor (C1 C1d C2 δ : ℝ) (s : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  C1 • s + (C1d * δ) • s + C2 • (s * s - ((s * s).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
/-- Sky-plane spin-2 E-mode projection `(e₁ᵀ T e₁ - e₂ᵀ T e₂) / 2` in frame `(e₁, e₂)`. -/
def skyProjE (e₁ e₂ : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (e₁ ⬝ᵥ (T *ᵥ e₁) - e₂ ⬝ᵥ (T *ᵥ e₂)) / 2
/-- Sky-plane spin-2 B-mode projection `e₁ᵀ T e₂` in frame `(e₁, e₂)`. -/
def skyProjB (e₁ e₂ : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  e₁ ⬝ᵥ (T *ᵥ e₂)
/-- Linear tidal tensor `s_{ij} = (k̂_i k̂_j - (1/3) δ_{ij}) δ_m` along wavevector `k̂`. -/
def tidalTensor (khat : Fin 3 → ℝ) (δm : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (khat i * khat j - if i = j then (1 : ℝ) / 3 else 0) * δm
/-- Matched `2 × 2` SDP profile likelihood-ratio statistic `Δχ²_{2×2}(A₀; wobs)` over range `I`. -/
def deltaChi2_2x2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Type*} [Fintype K] (wGG : V) (wGI wII wIIB : K → V)
    (I : Set ℝ) (A0 : ℝ) (wobs : V) : ℝ :=
  chi2_2x2 wobs wGG wGI wII wIIB A0 - sInf (chi2_2x2 wobs wGG wGI wII wIIB '' I)
/-- Matched `3 × 3` SDP profile likelihood-ratio statistic `Δχ²_{3×3}(A₀; y)` over range `I`. -/
def deltaChi2_3x3 {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
    (Sig : Matrix ι ι ℝ) (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ))
    (I : Set ℝ) (A0 : ℝ) (y : ι → ℝ) : ℝ :=
  chi2Prof Sig y pred A0 - sInf (chi2Prof Sig y pred '' I)

end WeakLensingIACone

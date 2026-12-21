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
* `BorellTIS E` is the Gaussian concentration inequality for 1-Lipschitz functions under the
  standard Gaussian measure on `E` (Borell 1975; Tsirelson, Ibragimov and Sudakov 1976): a cited
  result passed strictly as an explicit hypothesis to `thm1_3_borellTIS` (not postulated).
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

/-- Gaussian concentration for 1-Lipschitz functions (Borell 1975; Tsirelson, Ibragimov and
Sudakov 1976): under the standard Gaussian measure on `E`,
`P(f ≥ E f + t) ≤ exp(-t²/2)` for every 1-Lipschitz `f` and every `t > 0`. -/
def BorellTIS (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ f : E → ℝ, LipschitzWith 1 f → ∀ t : ℝ, 0 < t →
    ProbabilityTheory.stdGaussian E {x | (∫ y, f y ∂ProbabilityTheory.stdGaussian E) + t ≤ f x} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2))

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

/-!
# Compared theorem statements (`RegistryChallenge`)

All 47 mathematical declarations across Theorems 1–5 of *Cosmic Clumpiness Range Narrows Without
Guessing How Galaxies Behave* (v2), named by the paper's numbering. This file imports only Mathlib
and leaves every theorem body intentionally open for sandboxed comparison against
`RegistrySolution.lean` (which exports the complete proof library with zero proof openings and
only Lean's three standard axioms).

Navigation: Shared Definitions (L1–291), Theorem 1 (L306), Theorem 2 (L398), Theorem 3 (L473),
Theorem 4 (L553), Theorem 5 (L622).
-/

/-! ## Theorem 1 -/

/-- Theorem 1 Part 1: `K_GG` is a closed, pointed convex cone of positive semidefinite matrices. -/
theorem thm1_1_cone {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (hq : ContinuousOn q (Set.Icc a c)) (hq0 : ∀ χ ∈ Set.Icc a c, q χ ≠ 0) :
    IsClosed (KGG q a c) ∧ Convex ℝ (KGG q a c) ∧
      (∀ C ∈ KGG q a c, ∀ t : ℝ, 0 ≤ t → t • C ∈ KGG q a c) ∧
      (∀ C ∈ KGG q a c, -C ∈ KGG q a c → C = 0) ∧
      (∀ C ∈ KGG q a c, C.PosSemidef) := by
  sorry

/-- Theorem 1 Part 1 (Carathéodory): every element of `K_GG` is a nonnegative combination of at
most `(B+1 choose 2)` rank-one rays `q(χ_r) q(χ_r)ᵀ` with `χ_r ∈ [a, c]`. -/
theorem thm1_1_caratheodory {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (hq : ContinuousOn q (Set.Icc a c)) (hq0 : ∀ χ ∈ Set.Icc a c, q χ ≠ 0) :
    ∀ C ∈ KGG q a c, ∃ s : Finset ℝ, s.card ≤ (B + 1).choose 2 ∧ (∀ χ ∈ s, χ ∈ Set.Icc a c) ∧
      ∃ wt : ℝ → ℝ, (∀ χ ∈ s, 0 ≤ wt χ) ∧ C = ∑ χ ∈ s, wt χ • outerSelf (q χ) := by
  sorry

/-- Theorem 1 Part 1: the finite cone `K̃_B` is closed. -/
theorem thm1_1_finCone_closed {D : ℕ} {K : Type*} [Fintype K]
    (w : K → EuclideanSpace ℝ (Fin D)) : IsClosed (finCone w) := by
  sorry

/-- Theorem 1 Part 1: `K̃_B ⊂ L⁻¹ K_GG^obs` when every block column is the whitened real-space
image of an element of `K_GG` (each block weight induces a nonnegative continuum measure). -/
theorem thm1_1_inner {B D : ℕ} {K : Type*} [Fintype K] (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (hq : ContinuousOn q (Set.Icc a c))
    (obs : Matrix (Fin B) (Fin B) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Linv : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Cb : K → Matrix (Fin B) (Fin B) ℝ) (hCb : ∀ b, Cb b ∈ KGG q a c) :
    finCone (fun b => Linv (obs (Cb b))) ⊆ (fun C => Linv (obs C)) '' KGG q a c := by
  sorry

/-- Theorem 1 Part 2: for positive lower radius `a > 0`, continuous `q` on `[a, c]`, and any
measurable nonnegative integrable matter spectrum `P(χ) = P_δδ((ℓ+½)/χ, χ)` carried by `[a, c]`,
the matrix integral `∫ q_i q_j P / χ²` lies in `K_GG`. -/
theorem thm1_2_invariance {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ) (ha : 0 < a)
    (hq : ContinuousOn q (Set.Icc a c)) (P : ℝ → ℝ) (hPm : Measurable P) (hP0 : ∀ χ, 0 ≤ P χ)
    (hPsupp : ∀ χ, χ ∉ Set.Icc a c → P χ = 0) (hPi : Integrable P) :
    (Matrix.of fun i j => ∫ χ, q χ i * q χ j * P χ / χ ^ 2) ∈ KGG q a c := by
  sorry

/-- Theorem 1 Part 3, display (3.1), first equality: `Z_Farkas` is the maximum of `uᵀ w_obs`
over the polar cone intersected with the unit ball. -/
theorem thm1_3_farkas {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (wobs : EuclideanSpace ℝ (Fin D)) :
    IsGreatest {s | ∃ u ∈ polar w, ‖u‖ ≤ 1 ∧ s = ⟪u, wobs⟫} (Zfarkas w wobs) := by
  sorry

/-- Theorem 1 Part 3: a minimizer `a*` exists, and the maximum in (3.1) is attained at
`u* = r*/‖r*‖` when `r* ≠ 0` and at `u* = 0` when `r* = 0`. -/
theorem thm1_3_attained {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (wobs : EuclideanSpace ℝ (Fin D)) :
    (∃ a : K → ℝ, (∀ b, 0 ≤ a b) ∧ ‖wobs - coneComb w a‖ = Zfarkas w wobs) ∧
    ∀ a : K → ℝ, (∀ b, 0 ≤ a b) → ‖wobs - coneComb w a‖ = Zfarkas w wobs →
      (wobs - coneComb w a ≠ 0 →
        ‖wobs - coneComb w a‖⁻¹ • (wobs - coneComb w a) ∈ polar w ∧
        ⟪‖wobs - coneComb w a‖⁻¹ • (wobs - coneComb w a), wobs⟫ = Zfarkas w wobs) ∧
      (wobs - coneComb w a = 0 → Zfarkas w wobs = ⟪(0 : EuclideanSpace ℝ (Fin D)), wobs⟫) := by
  sorry

/-- Theorem 1 Part 3, display (3.1), second equality: with `Σ = L Lᵀ`, `W = L⁻¹ X`,
`w_obs = L⁻¹ y`, `Z_Farkas = max {wᵀ y : wᵀ X ≤ 0, wᵀ Σ w ≤ 1}`. -/
theorem thm1_3_sigma {D : ℕ} {K : Type*} [Fintype K] (L : Matrix (Fin D) (Fin D) ℝ)
    (hL : IsUnit L.det) (X : K → EuclideanSpace ℝ (Fin D)) (y : EuclideanSpace ℝ (Fin D)) :
    IsGreatest {s | ∃ v : EuclideanSpace ℝ (Fin D), (∀ b, ⟪v, X b⟫ ≤ 0) ∧
        ⟪v, Matrix.toEuclideanLin (L * L.transpose) v⟫ ≤ 1 ∧ s = ⟪v, y⟫}
      (Zfarkas (fun b => Matrix.toEuclideanLin L⁻¹ (X b)) (Matrix.toEuclideanLin L⁻¹ y)) := by
  sorry

/-- Theorem 1 Part 3, display (3.2): under `H₀` (whitened data `W a₀ + z`, `z` standard
Gaussian), `P(Z_Farkas ≥ √δ + t) ≤ exp(-t²/2)` with `δ = E‖P_{K̃°}(z)‖²`, given Gaussian
concentration for Lipschitz functions (Borell–TIS, a cited result). -/
theorem thm1_3_borellTIS {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (hBTIS : BorellTIS (EuclideanSpace ℝ (Fin D)))
    (Pp : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hPp : ∀ z, IsProjOnto (polar w) z (Pp z)) (a0 : K → ℝ) (ha0 : ∀ b, 0 ≤ a0 b)
    (t : ℝ) (ht : 0 < t) :
    stdGaussian (EuclideanSpace ℝ (Fin D))
        {z | Real.sqrt (∫ x, ‖Pp x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin D))) + t ≤
          Zfarkas w (coneComb w a0 + z)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  sorry

/-- Theorem 1 Part 3: `δ(K̃°) = E‖P_{K̃°}(z)‖² ≤ D`. -/
theorem thm1_3_delta_le {D : ℕ} {K : Type*} [Fintype K] (w : K → EuclideanSpace ℝ (Fin D))
    (Pp : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hPp : ∀ z, IsProjOnto (polar w) z (Pp z)) :
    ∫ x, ‖Pp x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin D)) ≤ D := by
  sorry

/-! ## Theorem 2 -/

section Thm2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {K : Type*} [Fintype K]

/-- For `A > 0` the 2×2 block `M_b` is positive semidefinite exactly when `β_b² ≤ A γ_b`
(the quadratic Cauchy–Schwarz constraint `γ_b ≥ β_b²/A`). -/
theorem thm2_block_psd_iff (A β γ : ℝ) (hA : 0 < A) :
    (block2 A β γ).PosSemidef ↔ β ^ 2 ≤ A * γ := by
  sorry

/-- Theorem 2 Part 1: `A ↦ χ²_{2×2}(A)` is convex on `(0, ∞)`. -/
theorem thm2_1_convex (wobs wGG : V) (wGI wII wIIB : K → V) :
    ConvexOn ℝ (Set.Ioi 0) (chi2_2x2 wobs wGG wGI wII wIIB) := by
  sorry

/-- Theorem 2 Part 1: strict Slater feasibility. -/
theorem thm2_1_slater (A : ℝ) (hA : 0 < A) :
    ∃ β γ g : K → ℝ, ∀ b, (block2 A (β b) (γ b)).PosDef ∧ 0 < g b := by
  sorry

/-- Theorem 2 Part 1: every sublevel set `{A > 0 : χ²_{2×2}(A) ≤ c}` is an interval. -/
theorem thm2_1_sublevel (wobs wGG : V) (wGI wII wIIB : K → V) (c : ℝ) :
    (Set.Ioi (0 : ℝ) ∩ {A | chi2_2x2 wobs wGG wGI wII wIIB A ≤ c}).OrdConnected := by
  sorry

/-- The minimum in (3.3) is attained. -/
theorem thm2_min_attained (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) :
    ∃ β γ g : K → ℝ, Feasible2 A β γ g ∧
      chi2_2x2 wobs wGG wGI wII wIIB A = ‖wobs - A • wGG - pred2 wGI wII wIIB β γ g‖ ^ 2 := by
  sorry

/-- Theorem 2 Part 2: every feasible dual pair gives a lower bound (affine in `A`). -/
theorem thm2_2_weak (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) (lam : V)
    (t : K → ℝ) (h : DualFeasible2 wGI wII wIIB lam t) :
    dualObj2 wobs wGG A lam t ≤ chi2_2x2 wobs wGG wGI wII wIIB A := by
  sorry

/-- Theorem 2 Part 2, display (3.4): strong duality with zero gap; the dual maximum is attained. -/
theorem thm2_2_strong (wobs wGG : V) (wGI wII wIIB : K → V) (A : ℝ) (hA : 0 < A) :
    IsGreatest (dualValues2 wobs wGG wGI wII wIIB A) (chi2_2x2 wobs wGG wGI wII wIIB A) := by
  sorry

/-- Theorem 2 Part 3(a): with the PSD constraint dropped, noiseless pure-shear data
`w_obs = A₀ w_GG` are fitted exactly at every `A > 0` when `w_GG ∈ range(W_GI)`. -/
theorem thm2_3a (wGG : V) (wGI : K → V) (hGG : wGG ∈ Submodule.span ℝ (Set.range wGI))
    (A0 A : ℝ) (hA0 : 0 < A0) (hA : 0 < A) :
    chi2_noPSD (A0 • wGG) wGG wGI A = 0 := by
  sorry

/-- Theorem 2 Part 3(b): under `(H_pt)` there is `κ₁ > 0` with
`‖P_⊥(W_II γ + W^B_II γ^B)‖ ≥ κ₁ (‖γ_{I_E}‖₁ + ‖γ^B_{I_B}‖₁)` for all `γ, γ^B ≥ 0`. -/
theorem thm2_3b_kappa (wGI wII wIIB : K → V) (P : V → V) (hP : IsPerpProj wGI P)
    (hH : Hpt wGI wII wIIB P) :
    ∃ κ1 : ℝ, 0 < κ1 ∧ ∀ γ g : K → ℝ, (∀ b, 0 ≤ γ b) → (∀ b, 0 ≤ g b) →
      κ1 * (∑ b ∈ activeE P wII, γ b + ∑ b ∈ activeB P wIIB, g b) ≤
        ‖P (∑ b, γ b • wII b + ∑ b, g b • wIIB b)‖ := by
  sorry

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
      cinf * A ^ 2 ≤ chi2_2x2 (A0 • wGG) wGG wGI wII wIIB A) := by
  sorry

end Thm2

/-! ## Theorem 3 -/

section Thm3
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Fintype K]

/-- Theorem 3 Part 1: `A ↦ χ²_{3×3}(A)` is convex on `(0, ∞)`. -/
theorem thm3_1_convex (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) :
    ConvexOn ℝ (Set.Ioi 0) (chi2Prof Sig y pred) := by
  sorry

/-- Theorem 3 Part 1: strict Slater feasibility. -/
theorem thm3_1_slater (A : ℝ) (hA : 0 < A) :
    ∃ (M : K → Matrix (Fin 3) (Fin 3) ℝ) (g : K → ℝ), ∀ b, (M b).PosDef ∧ M b 0 0 = A ∧ 0 < g b := by
  sorry

/-- Theorem 3 Part 1, displays (3.6a)–(3.6b): every feasible block obeys the two Cauchy–Schwarz
minors and the coupled Schur constraint. -/
theorem thm3_1_minors (M : Matrix (Fin 3) (Fin 3) ℝ) (A : ℝ) (hA : 0 < A) (hM : M.PosSemidef)
    (h00 : M 0 0 = A) :
    M 0 1 ^ 2 ≤ A * M 1 1 ∧ M 0 2 ^ 2 ≤ A * M 2 2 ∧
      (M 1 2 - M 0 1 * M 0 2 / A) ^ 2 ≤ (M 1 1 - M 0 1 ^ 2 / A) * (M 2 2 - M 0 2 ^ 2 / A) := by
  sorry

/-- Theorem 3 Part 1: strict radial separation of a lens bin and a source bin (all lens weight at
or below `s`, all source weight at or above `s`, with `s ≤ χ_max`) kills the `gI` integrand almost everywhere and
the magnification-`GI` integrand `q_a^{(L)} n_i` everywhere. -/
theorem thm3_1_separation (F : ℝ → ℝ) (χmax : ℝ) (nL n : ℝ → ℝ) (s : ℝ) (hmax : s ≤ χmax)
    (hL : ∀ χ, s < χ → nL χ = 0) (hS : ∀ χ, χ < s → n χ = 0) :
    (∀ᵐ χ ∂(volume : Measure ℝ), nL χ * n χ = 0) ∧
      ∀ χ, lensKer F χmax (fun _ => nL) 0 χ * n χ = 0 := by
  sorry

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
      qform (subMat Sig Sγ) (subVec y Sγ) - ε ≤ chi2Prof Sig y pred A := by
  sorry

/-- Theorem 3 Part 2: the Cholesky-parameterized profile upper-bounds the 3×3 SDP infimum,
`χ²_{3×3}(A) ≤ χ²_Chol(A)` (one-sided bound; makes no claim about strictness or reverse inequality). -/
theorem thm3_2_chol (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (A : ℝ) (hA : 0 < A) :
    chi2Prof Sig y pred A ≤ chi2Chol Sig y pred A := by
  sorry

/-- Theorem 3 Part 3(a), display (3.7a): if the CMB-lensing auto-spectrum observables `Sκ` are
predicted as `A y^fid_κκ`, then `χ²_{6×2pt}(A) ≥ (y_κκ - A y^fid)ᵀ Σ_κκ⁻¹ (y_κκ - A y^fid)`. -/
theorem thm3_3a (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (Sκ : Finset ι) (yfid : Sκ → ℝ)
    (hκ : ∀ A M g, Feasible3 A M g → ∀ i : Sκ, pred (M, g) i = A * yfid i) (A : ℝ) (hA : 0 < A) :
    qform (subMat Sig Sκ) (fun i => y i - A * yfid i) ≤ chi2Prof Sig y pred A := by
  sorry

/-- Theorem 3 Part 3(b), display (3.7b): if moreover `Σ_{κκ,3×2} = 0`, then
`χ²_{6×2pt}(A) ≥ χ²_{3×3}(A) + (y_κκ - A y^fid)ᵀ Σ_κκ⁻¹ (y_κκ - A y^fid)`, where `χ²_{3×3}` is the
profile of the 3×2pt observables `S3` with their marginal covariance. -/
theorem thm3_3b (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ)
    (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ)) (S3 Sκ : Finset ι) (hdisj : Disjoint S3 Sκ)
    (hblock : ∀ i ∈ S3, ∀ j ∈ Sκ, Sig i j = 0) (yfid : Sκ → ℝ)
    (hκ : ∀ A M g, Feasible3 A M g → ∀ i : Sκ, pred (M, g) i = A * yfid i) (A : ℝ) (hA : 0 < A) :
    chi2Prof (subMat Sig S3) (subVec y S3) (subPred pred S3) A +
        qform (subMat Sig Sκ) (fun i => y i - A * yfid i) ≤ chi2Prof Sig y pred A := by
  sorry

end Thm3

/-! ## Theorem 4 -/

/-- Theorem 4 Part 1: on every finite radial grid the unequal-time block kernel of a
square-integrable random field is positive semidefinite, and so is its real part (the real
symmetric kernel of a parity-invariant field). -/
theorem thm4_1_kernel_psd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {R m : ℕ} (X : Fin R → Ω → Fin m → ℂ) (hX : ∀ r i, MemLp (fun ω => X r ω i) 2 P) :
    (blockKernel P X).PosSemidef ∧ ((blockKernel P X).map Complex.re).PosSemidef := by
  sorry

/-- Theorem 4 Part 1, display (3.8) positivity: for pointwise positive semidefinite kernels
`𝓜(k)` and arbitrary weights `W(k)` and measure `μ` for which every entry of `W(k) 𝓜(k) W(k)ᵀ`
is `μ`-integrable, the integrated positive linear congruence `∫ W(k) 𝓜(k) W(k)ᵀ dμ(k)` is positive
semidefinite (matching the positivity structure of (3.8) on finite radial grids). -/
theorem thm4_1_congruence {n B : Type*} [Fintype n] [Fintype B] (μ : Measure ℝ)
    (Mk : ℝ → Matrix n n ℝ) (W : ℝ → Matrix B n ℝ) (hM : ∀ k, (Mk k).PosSemidef)
    (hint : ∀ i j, Integrable (fun k => (W k * Mk k * (W k).transpose) i j) μ) :
    (Matrix.of fun i j => ∫ k, (W k * Mk k * (W k).transpose) i j ∂μ).PosSemidef := by
  sorry

/-- Theorem 4 Part 2(a): the pure linear-NLA block has rank at most one (rank one for positive
matter power `P_δδ > 0`): `det = 0`, it is not positive definite, and it is PSD when `P_δδ ≥ 0`, so it
lies on the boundary of the PSD cone. -/
theorem thm4_2a_nla (Pdd C₁ : ℝ) :
    (nlaBlock Pdd C₁).det = 0 ∧ (0 ≤ Pdd → (nlaBlock Pdd C₁).PosSemidef) ∧
      ¬ (nlaBlock Pdd C₁).PosDef := by
  sorry

/-- Theorem 4 Part 2(a): a PSD `2 × 2` equal-time block `M` with `det M > 0` and `P^B_II > 0`
admits an open neighborhood of positive definite symmetric blocks and positive B-mode values. -/
theorem thm4_2a_interior (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosSemidef) (hdet : 0 < M.det)
    (pB : ℝ) (hpB : 0 < pB) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ M' : Matrix (Fin 2) (Fin 2) ℝ, M'.IsHermitian → (∀ i j, |M' i j - M i j| < ε) →
        M'.PosDef) ∧
      ∀ p : ℝ, |p - pB| < ε → 0 < p := by
  sorry

/-- Theorem 4 Part 2(a): two perfectly coherent time slices can be jointly singular although each
equal-time block is positive definite. -/
theorem thm4_2a_coherent :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosDef ∧ (Matrix.fromBlocks M M M M).PosSemidef ∧
      ¬ (Matrix.fromBlocks M M M M).PosDef := by
  sorry

/-- Theorem 4 Part 2(b): a finite piecewise-constant family of PSD blocks is PSD at every point. -/
theorem thm4_2b_blocks {α : Type*} {K : Type*} (blk : K → Matrix (Fin 2) (Fin 2) ℝ)
    (pB : K → ℝ) (hblk : ∀ k, (blk k).PosSemidef) (hpB : ∀ k, 0 ≤ pB k) (assign : α → K) :
    ∀ x, (blk (assign x)).PosSemidef ∧ 0 ≤ pB (assign x) := by
  sorry

/-- Theorem 4 Part 2(b), unequal-time form: on every finite radial grid, the kernel of a
piecewise-constant family whose cells are mutually uncorrelated (block `blk c` between two grid
points of the same cell `c`, zero between different cells) is positive semidefinite. -/
theorem thm4_2b_kernel {K : Type*} {R : ℕ} (blk : K → Matrix (Fin 2) (Fin 2) ℝ)
    (hblk : ∀ k, (blk k).PosSemidef) (cell : Fin R → K) [DecidableEq K] :
    (Matrix.of fun (ri sj : Fin R × Fin 2) =>
      if cell ri.1 = cell sj.1 then blk (cell ri.1) ri.2 sj.2 else 0).PosSemidef := by
  sorry

/-- Theorem 4 Part 3, display (3.9): for independent, identically distributed statistics
`(Δχ²_obs, Δχ²_MC,1, …, Δχ²_MC,N)` (a fixed simple null with matched estimator),
`P(p̂_cal ≤ α) ≤ α`. -/
theorem thm4_3_calibration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (T : Fin (N + 1) → Ω → ℝ) (hTm : ∀ m, Measurable (T m))
    (hind : iIndepFun T P) (hid : ∀ m, IdentDistrib (T m) (T 0) P P) (α : ℝ) :
    P {ω | pcal (fun m => T m ω) ≤ α} ≤ ENNReal.ofReal α := by
  sorry

/-! ## Theorem 5 -/

/-- Theorem 5 Part 1: the `II` spectra of distinct disjoint bins vanish (`[C^II]_{ab} = 0`,
`a ≠ b`), for every radial weight. -/
theorem thm5_1_II_diag {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (a b : ℕ) (ha1 : 1 ≤ a) (haB : a ≤ B) (hb1 : 1 ≤ b) (hbB : b ≤ B) (hab : a ≠ b)
    (w : ℝ → ℝ) : ∫ χ, n a χ * n b χ * w χ = 0 := by
  sorry

/-- Theorem 5 Part 1: on foreground bin `a`, every other bin's density `n_i` (`i ≠ a`) vanishes
almost everywhere (sharing at most a boundary endpoint, so `∫_{bin a} n_i w = 0`), and for
`edge B ≤ χmax` the kernels of the bins `b < a` vanish everywhere on `[edge (a - 1), edge a]`,
leaving `B - a` cross-bin pairs `(a, b)` with `b > a`. -/
theorem thm5_1_GI_upper {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (a : ℕ) (ha1 : 1 ≤ a) (haB : a ≤ B) :
    (∀ b, 1 ≤ b → b < a → ∀ χ ∈ Set.Icc (edge (a - 1)) (edge a), lensKer F χmax n b χ = 0) ∧
    (∀ i, 1 ≤ i → i ≤ B → i ≠ a → ∀ w : ℝ → ℝ, ∫ χ in edge (a - 1)..edge a, n i χ * w χ = 0) ∧
    (Finset.Ioc a B).card = B - a := by
  sorry

/-- Theorem 5 Part 2, display (3.10b): for `b > a` the kernel on bin `a` is
`q_b(χ) = F(χ)(1 - χ μ_b)`. -/
theorem thm5_2b_kernel {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (a b : ℕ) (ha1 : 1 ≤ a) (hab : a < b)
    (hbB : b ≤ B) :
    ∀ χ ∈ Set.Icc (edge (a - 1)) (edge a), lensKer F χmax n b χ = F χ * (1 - χ * invMean edge n b) := by
  sorry

/-- Theorem 5 Part 2(b): `C_ℓ^{GI,ab} = I₀^{(a)} - I₁^{(a)} μ_b` for every `b > a`, for any
radial `P_{δI}` with integrable weighted moments. -/
theorem thm5_2b_moments {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (χmax : ℝ) (hmax : edge B ≤ χmax) (P : ℝ → ℝ) (a b : ℕ) (ha1 : 1 ≤ a)
    (hab : a < b) (hbB : b ≤ B)
    (hi0 : IntervalIntegrable (fun χ => χ ^ 0 * F χ * n a χ * P χ / χ ^ 2) volume
      (edge (a - 1)) (edge a))
    (hi1 : IntervalIntegrable (fun χ => χ ^ 1 * F χ * n a χ * P χ / χ ^ 2) volume
      (edge (a - 1)) (edge a)) :
    gi edge F χmax n P a b = moment edge F n P 0 a - moment edge F n P 1 a * invMean edge n b := by
  sorry

/-- Counting facts used in Theorem 5 Part 2: there are `(B choose 2)` cross pairs,
`(B choose 2) - (B - 1) = (B-1 choose 2)`, `(B choose 2) - (2B - 3) = (B-2 choose 2)` for `B ≥ 2`,
the excesses are `≥ 1` for `B ≥ 3` resp. `B ≥ 4`, and `(10-2 choose 2) = 28`. -/
theorem thm5_2_counts (B : ℕ) :
    Fintype.card (Pairs B) = B.choose 2 ∧ B.choose 2 - (B - 1) = (B - 1).choose 2 ∧
      (2 ≤ B → B.choose 2 - (2 * B - 3) = (B - 2).choose 2) ∧
      (3 ≤ B → 1 ≤ (B - 1).choose 2) ∧ (4 ≤ B → 1 ≤ (B - 2).choose 2) ∧
      (10 - 2).choose 2 = 28 := by
  sorry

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
      Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1)))ᗮ = (B - 1).choose 2) := by
  sorry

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
    (B - 2).choose 2 ≤ Module.finrank ℝ (giSpan B (invMean edge n))ᗮ := by
  sorry

/-- Theorem 5 Part 2(b): strictly ordered disjoint bins have `μ_2 > μ_3 > ⋯ > μ_B > 0`. -/
theorem thm5_2b_mu_strict {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n) :
    (∀ b, 1 ≤ b → b < B → invMean edge n (b + 1) < invMean edge n b) ∧
      (1 ≤ B → 0 < invMean edge n B) := by
  sorry

/-- Theorem 5 Part 2(b), exact equality (linear algebra): when `μ_2 > ⋯ > μ_B`, the span of
`{𝟏_{b>a}, μ_{b>a}}` has dimension exactly `2B - 3` and codimension exactly `(B-2 choose 2)`. -/
theorem thm5_2b_exact (B : ℕ) (hB : 2 ≤ B) (μ : ℕ → ℝ)
    (hμ : ∀ b c, 2 ≤ b → b < c → c ≤ B → μ c < μ b) :
    Module.finrank ℝ (giSpan B μ) = 2 * B - 3 ∧
      Module.finrank ℝ (giSpan B μ)ᗮ = (B - 2).choose 2 := by
  sorry

/-- Theorem 5 Part 2(b), exact equality (realizability): with a positive continuous `F`, the
`GI` vectors obtained from `P_{δI} ≡ 1` and `P_{δI}(χ) = χ` already span `span{𝟏_{b>a}, μ_{b>a}}`
(the moments `(I₀, I₁)` span `ℝ²` on every positive-measure bin). -/
theorem thm5_2b_generic {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Ioi 0)) (hFpos : ∀ χ, 0 < χ → 0 < F χ)
    (χmax : ℝ) (hmax : edge B ≤ χmax) (hB : 2 ≤ B) :
    Submodule.span ℝ ((fun aP : ℕ × (ℝ → ℝ) => giVec B edge F χmax n aP.2 aP.1) ''
        (Set.Icc 1 (B - 1) ×ˢ {fun _ => 1, fun χ => χ})) = giSpan B (invMean edge n) := by
  sorry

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
      ∀ k, ⟪lam, w (xII k)⟫ = 0 ∧ ⟪lam, w (xGI k)⟫ = 0 ∧ ⟪lam, w (xIIB k)⟫ = 0 := by
  sorry

end WeakLensingIACone

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Theorem 5: disjoint tomographic bins

Bins are numbered `1, …, B` as in the paper; bin `i` is carried by `[edge (i-1), edge i]`.

* `DisjointBins B edge n` collects the hypotheses of Theorem 5 on the edges and densities:
  `0 < edge 0`, the edges strictly increase, every `n i ≥ 0`, `n i` vanishes off its bin, is
  integrable on its bin and has total mass `1`.
* `lensKer F χmax n b χ = F χ · ∫_χ^{χmax} n_b(χ') (χ' - χ)/χ' dχ'` is the lensing kernel `q_b`
  (with `F(χ) = (3 Ω_m H₀² / 2c²) χ / a(χ)` left arbitrary).
* `invMean edge n b = μ_b = ∫_{bin b} n_b(χ')/χ' dχ'`.
* `gi edge F χmax n P a b = ∫_{bin a} q_b n_a P dχ/χ²` is the `GI` contribution of foreground bin
  `a` to the pair `(a, b)`, with `P(χ) = P_{δI}((ℓ+½)/χ, χ)` at the fixed multipole.
* `moment edge F n P m a = I_m^{(a)} = ∫_{bin a} χ^m F n_a P dχ/χ²`.
* `Pairs B` are the cross-bin pairs `1 ≤ a < b ≤ B`; `PairSpace B` is `ℝ^{(B choose 2)}` with its
  Euclidean structure; `rowOne a` and `rowMu μ a` are the vectors `𝟏_{b>a}` and `μ_{b>a}` placed
  on row `a`.
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory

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

end WeakLensingIACone

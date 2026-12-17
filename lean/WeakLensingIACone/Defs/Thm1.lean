-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Definitions for Theorem 1: the pure-shear cone and its finite inner approximation

* `KGG q a c` is the continuum single-multipole pure-shear cone
  `{∫ q(χ) q(χ)ᵀ dν(χ) : ν a finite measure carried by [a, c]}` (entrywise integrals).
* `coneComb w a = ∑_b a_b w_b` and `polar w = {u : uᵀ w_b ≤ 0 ∀ b}` for whitened columns `w`;
  the finite cone `K̃_B` is `{coneComb w a : a ≥ 0}`.
* `Zfarkas w wobs = min_{a ≥ 0} ‖wobs - ∑_b a_b w_b‖` (as an infimum).
* `IsProjOnto S z p` says `p` is a nearest point of `S` to `z` (for closed convex `S` this is the
  metric projection `P_S(z)`).
* `BorellTIS E` is the Gaussian concentration inequality for 1-Lipschitz functions under the
  standard Gaussian measure on `E` (Borell 1975; Tsirelson, Ibragimov and Sudakov 1976): a cited
  result, used only as an explicit hypothesis.
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory
open scoped RealInnerProductSpace

/-- The rank-one matrix `q qᵀ`. -/
def outerSelf {B : ℕ} (v : Fin B → ℝ) : Matrix (Fin B) (Fin B) ℝ := Matrix.vecMulVec v v

/-- The continuum pure-shear cone `K_GG` on `[a, c]`: all matrices `∫ q qᵀ dν` for finite
measures `ν` carried by `[a, c]`. -/
def KGG {B : ℕ} (q : ℝ → Fin B → ℝ) (a c : ℝ) : Set (Matrix (Fin B) (Fin B) ℝ) :=
  {C | ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Set.Icc a c)ᶜ = 0 ∧
    C = Matrix.of fun i j => ∫ χ, q χ i * q χ j ∂ν}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Type*} [Fintype K]

/-- `∑_b a_b w_b`. -/
def coneComb (w : K → E) (a : K → ℝ) : E := ∑ b, a b • w b

/-- The finite inner-approximation cone `K̃_B = {W a : a ≥ 0}`. -/
def finCone (w : K → E) : Set E := {x | ∃ a : K → ℝ, (∀ b, 0 ≤ a b) ∧ x = coneComb w a}

/-- The polar cone `K̃_B° = {u : uᵀ w_b ≤ 0 for every b}`. -/
def polar (w : K → E) : Set E := {u | ∀ b, ⟪u, w b⟫ ≤ 0}

/-- `Z_Farkas = min_{a ≥ 0} ‖w_obs - W a‖`, as an infimum. -/
def Zfarkas (w : K → E) (wobs : E) : ℝ :=
  sInf {s | ∃ a : K → ℝ, (∀ b, 0 ≤ a b) ∧ s = ‖wobs - coneComb w a‖}

/-- `p` is a nearest point of `S` to `z`. -/
def IsProjOnto (S : Set E) (z p : E) : Prop := p ∈ S ∧ ∀ x ∈ S, ‖z - p‖ ≤ ‖z - x‖

/-- Gaussian concentration for 1-Lipschitz functions (Borell 1975; Tsirelson, Ibragimov and
Sudakov 1976): under the standard Gaussian measure on `E`,
`P(f ≥ E f + t) ≤ exp(-t²/2)` for every 1-Lipschitz `f` and every `t > 0`. -/
def BorellTIS (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ f : E → ℝ, LipschitzWith 1 f → ∀ t : ℝ, 0 < t →
    ProbabilityTheory.stdGaussian E {x | (∫ y, f y ∂ProbabilityTheory.stdGaussian E) + t ≤ f x} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2))

end WeakLensingIACone

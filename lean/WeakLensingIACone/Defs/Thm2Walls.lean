-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm2

/-!
# Definitions for Theorem 2 Part 3(b): the hypothesis `(H_pt)`

* `IsPerpProj wGI P` says `P` is the orthogonal projection `P_⊥` onto `range(W_GI)^⊥`:
  for every `v`, `P v ∈ (span (range wGI))ᗮ` and `v - P v ∈ span (range wGI)`.
* `activeE P wII` and `activeB P wIIB` are the index sets `I_E`, `I_B` of Theorem 2 Part 3(b).
* `projCone P wII wIIB` is the cone `C_{II,⊥}`: the `P`-images of nonnegative combinations of
  the active `II` and `II^B` columns.
* `Hpt` is the conjunction of `(H_pt)(i)` and `(H_pt)(ii)` as printed.
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {K : Type*} [Fintype K]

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
column lies in `I_E` and every block with a nonzero `II^B` column lies in `I_B`; (ii) the cone
`C_{II,⊥}` is pointed. -/
def Hpt (wGI wII wIIB : K → V) (P : V → V) : Prop :=
  (∀ b, (wGI b ≠ 0 ∨ wII b ≠ 0) → b ∈ activeE P wII) ∧
  (∀ b, wIIB b ≠ 0 → b ∈ activeB P wIIB) ∧
  (∀ x, x ∈ projCone P wII wIIB → -x ∈ projCone P wII wIIB → x = 0)

end WeakLensingIACone

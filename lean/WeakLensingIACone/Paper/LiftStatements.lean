-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Lifts
public import WeakLensingIACone.Proofs.LiftThm1
public import WeakLensingIACone.Proofs.LiftThm3
public import WeakLensingIACone.Proofs.LiftThm4
public import WeakLensingIACone.Proofs.LiftThm5

/-!
# Continuum, physical-kernel, and bridge statements for Theorems 1, 3, 4, and 5

15 additional verified statements closing all remaining continuum, real-space, non-attainment,
primal–dual, CMB `n_κ ≡ 0`, non-Limber Eq. (3.8), continuum TATT, Gaussian-SDP calibration,
and positive-measure generic rank equalities against `v3` of the paper.
-/

@[expose] public section
noncomputable section
namespace WeakLensingIACone

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ComplexOrder

/-! ## Theorem 1: Multi-Multipole Real-Space Cone Lifts -/

/-- Theorem 1 Part 1 (multi-multipole closed polyhedral inner approximation): for `0 < a`,
continuous `q` on `[a, c]`, linear multipole map `obs` (e.g. `hankelObs`), and nonnegative
integrable block spectra `P_b(ℓ, χ)` carried by `[a, c]`, `K_GG^obs` is a convex cone containing
`0` and `K̃_B` is a closed polyhedral subset of `L⁻¹ K_GG^obs`. -/
theorem thm1_1_inner_multi {B D : ℕ} {L K : Type*} [Fintype K] (q : ℝ → Fin B → ℝ) (a c : ℝ)
    (ha : 0 < a) (hq : ContinuousOn q (Set.Icc a c))
    (obs : (L → Matrix (Fin B) (Fin B) ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Linv : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Pb : K → L → ℝ → ℝ) (hPm : ∀ b ℓ, Measurable (Pb b ℓ)) (hP0 : ∀ b ℓ χ, 0 ≤ Pb b ℓ χ)
    (hPsupp : ∀ b ℓ χ, χ ∉ Set.Icc a c → Pb b ℓ χ = 0) (hPi : ∀ b ℓ, Integrable (Pb b ℓ)) :
    (0 ∈ KGGobs q a c obs ∧ Convex ℝ (KGGobs q a c obs) ∧
      ∀ y ∈ KGGobs q a c obs, ∀ t : ℝ, 0 ≤ t → t • y ∈ KGGobs q a c obs) ∧
    IsClosed (finCone (fun b => Linv (obs (fun ℓ => pureShearSpec q (Pb b ℓ))))) ∧
    finCone (fun b => Linv (obs (fun ℓ => pureShearSpec q (Pb b ℓ)))) ⊆
      Linv '' KGGobs q a c obs :=
  thm1_1_inner_multi_proved q a c ha hq obs Linv Pb hPm hP0 hPsupp hPi

/-- Theorem 1 Part 2 (continuum real-space matter-power & baryonic-feedback invariance at fixed `H(z)`):
for `0 < a`, continuous `q` on `[a, c]`, nonnegative integrable `Pdd ℓ` carried by `[a, c]`, and
bounded measurable `0 ≤ S ℓ χ ≤ M`, the real-space image under any linear `obs` (and in particular
the `J_0`/`J_4` Hankel transform `hankelObs (pureShearHankelWeight ...)`) lies in `K_GG^obs`. -/
theorem thm1_2_invariance_obs {B D : ℕ} {L : Type*} [Fintype L] (q : ℝ → Fin B → ℝ) (a c : ℝ) (ha : 0 < a)
    (hq : ContinuousOn q (Set.Icc a c))
    (obs : (L → Matrix (Fin B) (Fin B) ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Pdd S : L → ℝ → ℝ) (hPm : ∀ ℓ, Measurable (Pdd ℓ)) (hP0 : ∀ ℓ χ, 0 ≤ Pdd ℓ χ)
    (hPsupp : ∀ ℓ χ, χ ∉ Set.Icc a c → Pdd ℓ χ = 0) (hPi : ∀ ℓ, Integrable (Pdd ℓ))
    (hSm : ∀ ℓ, Measurable (S ℓ)) (M : ℝ) (hS0 : ∀ ℓ χ, 0 ≤ S ℓ χ) (hSM : ∀ ℓ χ, S ℓ χ ≤ M) :
    obs (fun ℓ => pureShearSpec q (Pdd ℓ)) ∈ KGGobs q a c obs ∧
    obs (fun ℓ => pureShearSpec q (fun χ => S ℓ χ * Pdd ℓ χ)) ∈ KGGobs q a c obs ∧
    ∀ (ell wℓ : L → ℝ) (θ : Fin D → ℝ) (binI binJ : Fin D → Fin B) (isPlus : Fin D → Bool),
      let hObs := hankelObs (pureShearHankelWeight ell wℓ θ binI binJ isPlus)
      hObs (fun ℓ => pureShearSpec q (fun χ => S ℓ χ * Pdd ℓ χ)) ∈ KGGobs q a c hObs :=
  thm1_2_invariance_obs_proved q a c ha hq obs Pdd S hPm hP0 hPsupp hPi hSm M hS0 hSM

/-! ## Theorem 3: Eq. (2.3) Separation, Non-Attainment & Dual Certificate, CMB `n_κ ≡ 0` -/

/-- Theorem 3 Part 1 (Eq. (2.3) separation bridge): under strict radial separation (`s ≤ χmax`,
`nL = 0` above `s`, `nS = 0` below `s`), both `P_Ig` and magnification-`P_dI` drop out of
`C_ggamma` identically for every `α : ℝ`; on integrable `K`-block weights `wb`, `C_ggamma` has the
exact `m_{13}, m_{11}`-only form required by `thm3_1_lowerWall`. -/
theorem thm3_1_separation_ggamma {K : Type*} [Fintype K] (F : ℝ → ℝ) (χmax s : ℝ) (hmax : s ≤ χmax)
    (nL nS : ℝ → ℝ) (hL : ∀ χ, s < χ → nL χ = 0) (hS : ∀ χ, χ < s → nS χ = 0)
    (α : ℝ) (Pdg PIg Pdd PdI : ℝ → ℝ) (wb : K → ℝ → ℝ)
    (hInt1 : ∀ b, IntervalIntegrable (fun χ => nL χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2) volume 0 χmax)
    (hInt2 : ∀ b, IntervalIntegrable (fun χ => α * lensKer F χmax (fun _ => nL) 0 χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2) volume 0 χmax) :
    C_ggamma F χmax nL nS α Pdg PIg Pdd PdI =
      ∫ χ in (0 : ℝ)..χmax,
        (nL χ * lensKer F χmax (fun _ => nS) 0 χ * Pdg χ +
          α * lensKer F χmax (fun _ => nL) 0 χ * lensKer F χmax (fun _ => nS) 0 χ * Pdd χ) / χ ^ 2 ∧
    ∃ cγ dγ : K → ℝ, ∀ (M : K → Matrix (Fin 3) (Fin 3) ℝ),
      C_ggamma F χmax nL nS α
        (fun χ => ∑ b, M b 0 2 * wb b χ) (fun χ => ∑ b, M b 1 2 * wb b χ)
        (fun χ => ∑ b, M b 0 0 * wb b χ) (fun χ => ∑ b, M b 0 1 * wb b χ) =
      ∑ b, (cγ b * M b 0 2 + dγ b * M b 0 0) :=
  thm3_1_separation_ggamma_proved F χmax s hmax nL nS hL hS α Pdg PIg Pdd PdI wb hInt1 hInt2

/-- Theorem 3 Part 2 (explicit non-attainment example): `A = 1`, target `(0, 1)`, observed
`(m_{33}, m_{23})`; `diag(1, [[n, 1], [1, 1/n]])` gives loss `1/n² → 0`, infimum `0`, no minimizer. -/
theorem thm3_2_nonattainment :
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
    ¬ ∃ M g, Feasible3 1 M g ∧ qform (1 : Matrix (Fin 2) (Fin 2) ℝ) (y - pred (M, g)) = 0 :=
  thm3_2_nonattainment_proved

/-- Theorem 3 Part 2 (`3 × 3` SDP weak duality & primal–dual attainment certificate): for `Σ ≻ 0`
and `A > 0`, every `DualFeasible3` triple `(λ, t, Z)` lower-bounds `chi2Prof`, and equal primal and
dual objectives certify global attainment. -/
theorem thm3_2_primal_dual_cert {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
    (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ) (pred : Blocks3 K →ₗ[ℝ] (ι → ℝ))
    (A : ℝ) (hA : 0 < A) (lam : ι → ℝ) (t : K → ℝ) (Z : K → Matrix (Fin 3) (Fin 3) ℝ)
    (hdual : DualFeasible3 pred lam t Z) :
    dualObj3 Sig y A lam t ≤ chi2Prof Sig y pred A ∧
    ∀ M g, Feasible3 A M g → qform Sig (y - pred (M, g)) = dualObj3 Sig y A lam t →
      chi2Prof Sig y pred A = qform Sig (y - pred (M, g)) :=
  thm3_2_primal_dual_cert_proved Sig hSig y pred A hA lam t Z hdual

/-- Theorem 3 Part 3 (CMB lensing `n_κ ≡ 0` linearity & zero new PSD dimensions): on integrable
`K`-block weights `wb`, `(C_kk, C_kgamma, C_kg)` are linear in `Blocks3 K` and `C_kk = A * Ckk_fid`
on every `Feasible3 A M g`, discharging `hκ` in `thm3_3a` and `thm3_3b`. -/
theorem thm3_3_cmb_linear {K : Type*} [Fintype K] (F : ℝ → ℝ) (χmax χstar : ℝ)
    (nS nL : ℝ → ℝ) (α : ℝ) (wb : K → ℝ → ℝ)
    (hkk : ∀ b, IntervalIntegrable (fun χ => qCMB F χstar χ ^ 2 * wb b χ / χ ^ 2) volume 0 χmax)
    (hkg1 : ∀ b, IntervalIntegrable (fun χ => qCMB F χstar χ * lensKer F χmax (fun _ => nS) 0 χ * wb b χ / χ ^ 2) volume 0 χmax)
    (hkg2 : ∀ b, IntervalIntegrable (fun χ => qCMB F χstar χ * nS χ * wb b χ / χ ^ 2) volume 0 χmax)
    (hkL1 : ∀ b, IntervalIntegrable (fun χ => qCMB F χstar χ * nL χ * wb b χ / χ ^ 2) volume 0 χmax)
    (hkL2 : ∀ b, IntervalIntegrable (fun χ => qCMB F χstar χ * (α * lensKer F χmax (fun _ => nL) 0 χ) * wb b χ / χ ^ 2) volume 0 χmax) :
    ∃ (predCMB : Blocks3 K →ₗ[ℝ] (Fin 3 → ℝ)) (Ckk_fid : ℝ),
      (∀ (M : K → Matrix (Fin 3) (Fin 3) ℝ) (g : K → ℝ),
        predCMB (M, g) 0 = C_kk F χmax χstar (fun χ => ∑ b, M b 0 0 * wb b χ) ∧
        predCMB (M, g) 1 = C_kgamma F χmax χstar nS (fun χ => ∑ b, M b 0 0 * wb b χ) (fun χ => ∑ b, M b 0 1 * wb b χ) ∧
        predCMB (M, g) 2 = C_kg F χmax χstar nL α (fun χ => ∑ b, M b 0 2 * wb b χ) (fun χ => ∑ b, M b 0 0 * wb b χ)) ∧
      (∀ A M g, Feasible3 A M g → predCMB (M, g) 0 = A * Ckk_fid) :=
  thm3_3_cmb_linear_proved F χmax χstar nS nL α wb hkk hkg1 hkg2 hkL1 hkL2

/-! ## Theorem 4: Continuous Eq. (3.8), Extended Limber, Continuum TATT, and Gaussian-SDP Bridge -/

/-- Theorem 4 Part 1 (continuous Bochner–Fubini Eq. (3.8) PSD & continuum finite-grid kernel PSD):
under Fubini and `k`-integrability on `(0, ∞)`, `curvedSkySpec W (contCrossPower P X)` is PSD;
moreover, whenever `X(k, χ, ·) ∈ L²(P)` pointwise for `k, χ > 0`, `contCrossPower P X` satisfies
`RadialPSD` on every finite positive radial grid. -/
theorem thm4_1_continuous_eq38 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {B m : ℕ} (X : ℝ → ℝ → Ω → Fin m → ℂ) (W : ℝ → ℝ → Matrix (Fin B) (Fin m) ℝ)
    (hProd : ∀ k > (0 : ℝ), ∀ a b : Fin B, ∀ i j : Fin m,
      Integrable (fun p : (ℝ × ℝ) × Ω =>
        ((W k p.1.1 a i : ℂ) * X k p.1.1 p.2 i) *
          (starRingEnd ℂ) ((W k p.1.2 b j : ℂ) * X k p.1.2 p.2 j))
        ((volume.prod volume).prod P))
    (hK : ∀ a b : Fin B, IntegrableOn
      (fun k => k ^ 2 * (∫ χ₁, (∫ χ₂, (W k χ₁ * contCrossPower P X k χ₁ χ₂ * (W k χ₂).transpose) a b)))
      (Set.Ioi (0 : ℝ)) volume) :
    (curvedSkySpec W (contCrossPower P X)).PosSemidef ∧
    ((∀ k > (0 : ℝ), ∀ χ > (0 : ℝ), ∀ i : Fin m, MemLp (fun ω => X k χ ω i) 2 P) →
      RadialPSD (contCrossPower P X)) :=
  thm4_1_continuous_eq38_proved P X W hProd hK

/-- Theorem 4 Part 1 (exact Eq. (3.8) PSD for the physical spherical-Bessel / spin-2 / TATT
transfer kernels): for every `ℓ ≥ 2`, `curvedSkySpec (curvedSkyTransfer q nI nG ℓ) (contCrossPower P X)`
is positive semidefinite under Fubini and `k`-integrability on `(0, ∞)`. -/
theorem thm4_1_curved_sky_kernels {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {B : ℕ} (X : ℝ → ℝ → Ω → Fin 5 → ℂ) (q nI nG : ℝ → Fin B → ℝ)
    (hProd : ∀ ℓ, 2 ≤ ℓ → ∀ k > (0 : ℝ), ∀ a b : Fin B, ∀ i j : Fin 5,
      Integrable (fun p : (ℝ × ℝ) × Ω =>
        ((curvedSkyTransfer q nI nG ℓ k p.1.1 a i : ℂ) * X k p.1.1 p.2 i) *
          (starRingEnd ℂ) ((curvedSkyTransfer q nI nG ℓ k p.1.2 b j : ℂ) * X k p.1.2 p.2 j))
        ((volume.prod volume).prod P))
    (hK : ∀ ℓ, 2 ≤ ℓ → ∀ a b : Fin B, IntegrableOn
      (fun k => k ^ 2 * (∫ χ₁, (∫ χ₂,
        (curvedSkyTransfer q nI nG ℓ k χ₁ * contCrossPower P X k χ₁ χ₂ *
          (curvedSkyTransfer q nI nG ℓ k χ₂).transpose) a b)))
      (Set.Ioi (0 : ℝ)) volume) :
    ∀ ℓ, 2 ≤ ℓ →
      (curvedSkySpec (curvedSkyTransfer q nI nG ℓ) (contCrossPower P X)).PosSemidef :=
  thm4_1_curved_sky_kernels_proved P X q nI nG hProd hK

/-- Theorem 4 Part 2(a) (continuum TATT random tensor field, PSD cone inclusion, linear-NLA
boundary derived from `C1d = C2 = 0` and `tidalTensor`, and pointwise equal-time positive definiteness). -/
theorem thm4_2a_tatt_continuum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (C1 C1d C2 : ℝ) (e₁ e₂ : Fin 3 → ℝ) {R : ℕ}
    (δ δm δg : Fin R → Ω → ℝ) (s : Fin R → Ω → Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ r ω, (s r ω).IsSymm) (htr : ∀ r ω, (s r ω).trace = 0)
    (hδm : ∀ r, MemLp (fun ω => (δm r ω : ℂ)) 2 P)
    (hδg : ∀ r, MemLp (fun ω => (δg r ω : ℂ)) 2 P)
    (hγE : ∀ r, MemLp (fun ω => (skyProjE e₁ e₂ (tattTensor C1 C1d C2 (δ r ω) (s r ω)) : ℂ)) 2 P)
    (hγB : ∀ r, MemLp (fun ω => (skyProjB e₁ e₂ (tattTensor C1 C1d C2 (δ r ω) (s r ω)) : ℂ)) 2 P) :
    let δmC : Fin R → Ω → ℂ := fun r ω => (δm r ω : ℂ)
    let δgC : Fin R → Ω → ℂ := fun r ω => (δg r ω : ℂ)
    let γE : Fin R → Ω → ℂ := fun r ω => (skyProjE e₁ e₂ (tattTensor C1 C1d C2 (δ r ω) (s r ω)) : ℂ)
    let γB : Fin R → Ω → ℂ := fun r ω => (skyProjB e₁ e₂ (tattTensor C1 C1d C2 (δ r ω) (s r ω)) : ℂ)
    (∀ r ω, (tattTensor C1 C1d C2 (δ r ω) (s r ω)).IsSymm ∧
      (tattTensor C1 C1d C2 (δ r ω) (s r ω)).trace = 0) ∧
    ((blockKernel P (fun r ω => ![δmC r ω, γE r ω, δgC r ω])).map Complex.re).PosSemidef ∧
    ((blockKernel P (fun r ω => ![γB r ω])).map Complex.re).PosSemidef ∧
    (∀ (r : Fin R) (khat : Fin 3 → ℝ),
      C1d = 0 → C2 = 0 →
      e₁ ⬝ᵥ e₁ = 1 → e₂ ⬝ᵥ e₂ = 1 → e₁ ⬝ᵥ e₂ = 0 → khat ⬝ᵥ e₂ = 0 →
      (∀ ω, s r ω = tidalTensor khat (δm r ω)) →
      let ceff : ℝ := C1 * (khat ⬝ᵥ e₁) ^ 2 / 2
      let Pdd : ℝ := (∫ ω, δmC r ω * (starRingEnd ℂ) (δmC r ω) ∂P).re
      let Meq2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
        (∫ ω, (![δmC r ω, γE r ω] i) * (starRingEnd ℂ) (![δmC r ω, γE r ω] j) ∂P).re
      (∀ ω, γE r ω = (ceff : ℂ) * δmC r ω) ∧ (∀ ω, γB r ω = 0) ∧
      Meq2 = nlaBlock Pdd ceff ∧ Meq2.det = 0 ∧
      (0 < Pdd → Meq2.rank = 1) ∧ (Pdd = 0 → Meq2.rank = 0) ∧
      (∫ ω, γB r ω * (starRingEnd ℂ) (γB r ω) ∂P).re = 0) ∧
    (∀ r : Fin R,
      let Meq : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
        (∫ ω, (![δmC r ω, γE r ω, δgC r ω] i) * (starRingEnd ℂ) (![δmC r ω, γE r ω, δgC r ω] j) ∂P).re
      0 < Meq.det → Meq.PosDef) :=
  thm4_2a_tatt_continuum_proved P C1 C1d C2 e₁ e₂ δ δm δg s hs htr hδm hδg hγE hγB

/-- Theorem 4 Part 2(b) (finite `K`-block family inside continuous Eq. (3.8)): mutually uncorrelated
PSD blocks `blk c ⪰ 0` assigned via `assign : ℝ × ℝ → K` produce a PSD `curvedSkySpec` under
radial and `k`-integrability. -/
theorem thm4_2b_continuum_kblock {B m : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    (blk : K → Matrix (Fin m) (Fin m) ℝ) (hblk : ∀ c, (blk c).PosSemidef)
    (assign : ℝ × ℝ → K) (W : ℝ → ℝ → Matrix (Fin B) (Fin m) ℝ)
    (hW : ∀ k > (0 : ℝ), ∀ c : K, ∀ a : Fin B, ∀ i : Fin m,
      Integrable (fun χ => if assign (k, χ) = c then W k χ a i else 0) volume)
    (hK : ∀ a b : Fin B, IntegrableOn
      (fun k => k ^ 2 * (∫ χ₁, (∫ χ₂,
        (W k χ₁ * (if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0) *
          (W k χ₂).transpose) a b)))
      (Set.Ioi (0 : ℝ)) volume) :
    RadialPSD (fun k χ₁ χ₂ =>
      if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0) ∧
    (curvedSkySpec W (fun k χ₁ χ₂ =>
      if assign (k, χ₁) = assign (k, χ₂) then blk (assign (k, χ₁)) else 0)).PosSemidef :=
  thm4_2b_continuum_kblock_proved blk hblk assign W hW hK

/-- Theorem 4 Part 3 (Gaussian-SDP measurability bridge into Eq. (3.9)): for `Σ ≻ 0`, `A0 > 0`, and
nonempty `I ⊆ (0, ∞)`, `deltaChi2_2x2` and `deltaChi2_3x3` are continuous (hence measurable), so
i.i.d. mock draws `y0 + L z^(m)` satisfy `P(p̂_cal ≤ α) ≤ α` for both `2 × 2` and `3 × 3` SDPs. -/
theorem thm4_3_gaussian_sdp_calibration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D N : ℕ} {K : Type*} [Fintype K]
    (y0 : EuclideanSpace ℝ (Fin D)) (L : Matrix (Fin D) (Fin D) ℝ)
    (z : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin D))
    (hzm : ∀ m, Measurable (z m)) (hind : iIndepFun z P)
    (hid : ∀ m, IdentDistrib (z m) (z 0) P P)
    (I : Set ℝ) (hIne : I.Nonempty) (hIpos : ∀ A ∈ I, 0 < A) (A0 : ℝ) (hA0 : 0 < A0)
    (wGG : EuclideanSpace ℝ (Fin D)) (wGI wII wIIB : K → EuclideanSpace ℝ (Fin D))
    (Sig : Matrix (Fin D) (Fin D) ℝ) (hSig : Sig.PosDef)
    (pred : Blocks3 K →ₗ[ℝ] (Fin D → ℝ)) (α : ℝ) :
    Continuous (deltaChi2_2x2 wGG wGI wII wIIB I A0) ∧
    Continuous (deltaChi2_3x3 Sig pred I A0) ∧
    (A0 ∈ I → (∀ wobs, 0 ≤ deltaChi2_2x2 wGG wGI wII wIIB I A0 wobs) ∧
      (∀ y, 0 ≤ deltaChi2_3x3 Sig pred I A0 y)) ∧
    P {ω | pcal (fun m => deltaChi2_2x2 wGG wGI wII wIIB I A0
      (y0 + Matrix.toEuclideanLin L (z m ω))) ≤ α} ≤ ENNReal.ofReal α ∧
    P {ω | pcal (fun m => deltaChi2_3x3 Sig pred I A0
      (fun i => (y0 + Matrix.toEuclideanLin L (z m ω)) i)) ≤ α} ≤ ENNReal.ofReal α :=
  thm4_3_gaussian_sdp_calibration_proved P y0 L z hzm hind hid I hIne hIpos A0 hA0 wGG wGI wII wIIB Sig hSig pred α

/-! ## Theorem 5: Generic Rank Equalities from DisjointBins & Real-Space Nulling Corollary -/

/-- Theorem 5 Part 2(a) (exact generic rank `= B - 1` directly from `DisjointBins`): for positive
continuous `F` on `(0, ∞)`, `edge B ≤ χmax`, `B ≥ 2`, every foreground bin `a < B` has `v a ≠ 0`,
giving exact rank `B - 1` and excess `(B-1 choose 2)` in Eq. (3.10a). -/
theorem thm5_2a_generic {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Ioi 0)) (hFpos : ∀ χ, 0 < χ → 0 < F χ)
    (χmax : ℝ) (hmax : edge B ≤ χmax) (hB : 2 ≤ B) :
    let v := fun a => giVec B edge F χmax n (fun _ => 1) a
    (∀ a ∈ Set.Icc 1 (B - 1), v a ≠ 0) ∧
    Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1))) = B - 1 ∧
    Module.finrank ℝ (Submodule.span ℝ (v '' Set.Icc 1 (B - 1)))ᗮ = (B - 1).choose 2 :=
  thm5_2a_generic_proved hb F hF hFpos χmax hmax hB

/-- Theorem 5 Part 2(b) (exact continuous-radial rank `= 2B - 3` over all moment-integrable `P`
directly from `DisjointBins`): for positive continuous `F` on `(0, ∞)`, `edge B ≤ χmax`, `B ≥ 2`,
the span `S` of foreground `GI` vectors over all `P` with interval-integrable weighted zeroth and
first moments on `[edge (a-1), edge a]` equals `giSpan` and has exact rank `2B - 3` and excess
`(B-2 choose 2)` in Eq. (3.10c). -/
theorem thm5_2b_exact_from_bins {B : ℕ} {edge : ℕ → ℝ} {n : ℕ → ℝ → ℝ} (hb : DisjointBins B edge n)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Ioi 0)) (hFpos : ∀ χ, 0 < χ → 0 < F χ)
    (χmax : ℝ) (hmax : edge B ≤ χmax) (hB : 2 ≤ B) :
    let S := Submodule.span ℝ {v : PairSpace B | ∃ a ∈ Set.Icc 1 (B - 1),
      ∃ P : ℝ → ℝ,
        IntervalIntegrable (fun χ => F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) ∧
        IntervalIntegrable (fun χ => χ * F χ * n a χ * P χ / χ ^ 2) volume (edge (a - 1)) (edge a) ∧
        v = giVec B edge F χmax n P a}
    S = giSpan B (invMean edge n) ∧
    Module.finrank ℝ S = 2 * B - 3 ∧ Module.finrank ℝ Sᗮ = (B - 2).choose 2 :=
  thm5_2b_exact_from_bins_proved hb F hF hFpos χmax hmax hB

/-- Theorem 5 (real-space `Hᵀ u = v` dual-cone embedding corollary): for real-space data `y = H s`,
any `u` with `Hᵀ u = v` (off-diagonal nulling vector `v ∈ Uᗮ`) yields dual-feasible `(c Lᵀ u, 0)`
in Eq. (3.4) with boundary equalities on all `II, GI, IIB` columns. -/
theorem thm5_dual_realspace {B D : ℕ} {K : Type*} [Fintype K] (U : Submodule ℝ (PairSpace B))
    (H : Matrix (Fin D) (Pairs B ⊕ Fin B) ℝ)
    (xGI xII xIIB : K → EuclideanSpace ℝ (Pairs B ⊕ Fin B))
    (hGI : ∀ k, offPart B (xGI k) ∈ U)
    (hII : ∀ k p, xII k (Sum.inl p) = 0) (hIIB : ∀ k p, xIIB k (Sum.inl p) = 0)
    (v : EuclideanSpace ℝ (Pairs B ⊕ Fin B)) (hv0 : ∀ i, v (Sum.inr i) = 0)
    (hv : offPart B v ∈ Uᗮ) (u : EuclideanSpace ℝ (Fin D))
    (hu : Matrix.toEuclideanLin H.transpose u = v)
    (L : Matrix (Fin D) (Fin D) ℝ) (hL : IsUnit L.det) (c : ℝ) :
    let lam := c • Matrix.toEuclideanLin L.transpose u
    let w := fun x => Matrix.toEuclideanLin L⁻¹ (Matrix.toEuclideanLin H x)
    DualFeasible2 (fun k => w (xGI k)) (fun k => w (xII k)) (fun k => w (xIIB k)) lam 0 ∧
      ∀ k, ⟪lam, w (xII k)⟫ = 0 ∧ ⟪lam, w (xGI k)⟫ = 0 ∧ ⟪lam, w (xIIB k)⟫ = 0 :=
  thm5_dual_realspace_proved U H xGI xII xIIB hGI hII hIIB v hv0 hv u hu L hL c

/-- Theorem 5 (non-injective real-space map obstruction): if `H` is not injective then some nonzero
`v` has no `u` with `Hᵀ u = v`; concretely for `B = 3, D = 1`, the nonzero all-ones row map
`H = fun _ _ => 1`, and any `U` of dimension `≤ 2`, there is a nonzero off-diagonal nulling vector
`v ∈ Uᗮ` with no preimage `u` under `Hᵀ`. -/
theorem thm5_dual_realspace_obstruction :
    (∀ {B D : ℕ} (H : Matrix (Fin D) (Pairs B ⊕ Fin B) ℝ),
      ¬ Function.Injective (Matrix.toEuclideanLin H) →
      ∃ v : EuclideanSpace ℝ (Pairs B ⊕ Fin B), v ≠ 0 ∧
        ∀ u : EuclideanSpace ℝ (Fin D), Matrix.toEuclideanLin H.transpose u ≠ v) ∧
    ∀ U : Submodule ℝ (PairSpace 3), Module.finrank ℝ U ≤ 2 →
      ∃ v : EuclideanSpace ℝ (Pairs 3 ⊕ Fin 3), v ≠ 0 ∧ (∀ i, v (Sum.inr i) = 0) ∧
        offPart 3 v ∈ Uᗮ ∧
        ∀ u : EuclideanSpace ℝ (Fin 1),
          Matrix.toEuclideanLin (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin 1) (Pairs 3 ⊕ Fin 3) ℝ).transpose u ≠ v :=
  thm5_dual_realspace_obstruction_proved

end WeakLensingIACone

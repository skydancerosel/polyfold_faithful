import SFT.StableHamiltonian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The symplectic forms `Ω_φ` on `ℝ × Q` and compatible almost complex structures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.1.2–18.1.3: Remark 18.2,
Lemma 18.3, Definition 18.4, formulas (39), (40) and Lemma 18.5.

## Main definitions and results

* `Omega H φ`: the form `Ω_φ = p^*ω + d(φ p^*λ)` on `ℝ × Q`; `Omega_apply`: its value
  `ω + φ dλ + φ' ds ∧ λ`.
* `IsAdmissible H ε`: `ω + t dλ` is non-degenerate on `ξ` for `|t| ≤ ε`; `exists_isAdmissible`: such an
  `ε > 0` exists if `Q` is compact; `isSymplecticForm_Omega`; **`lemma_18_3`**.
* `Sigma ε`: **Definition 18.4**.
* `CompatibleJ H`: a compatible complex structure on `(ξ, ω)` (§18.1.3); `Jtilde`: the `ℝ`-invariant
  almost complex structure (39) on `ℝ × Q`; `Jtilde_Jtilde`: its square is `-1`; `Qform_eq`: (40).
* **`lemma_18_5`**, and `exists_isAdmissibleFor`: one `ε > 0` for both lemmas.
* `IsContactForm`, `StableHamiltonian.ofContact`: **Remark 18.2**, a contact form `λ` gives the stable
  Hamiltonian structure `(λ, dλ)`; `isSymplecticForm_Omega_contact`: then `Ω_φ` is symplectic for all
  `φ ≥ -1` with `φ' > 0`.

## Reading of Lemma 18.5

The source takes for `ε` a number for which all `Ω_φ` with `φ' > 0` are symplectic, and concludes that
`(ω + φ dλ)(Δ, JΔ) ≥ 0` from the non-degeneracy of `ω + φ dλ` on `ξ`.  If `dim ξ ≥ 4` and `dλ` is not
`J`-invariant, this does not hold as we read it: `ω + t dλ` can be non-degenerate for all `t` while
its `J`-invariant part changes sign (`SFT.lemma_18_5_dependence_on_J` in
`SFT/StableHamiltonianExamples.lean`).  The statement holds, with the computation (40) of the source, for
the `ε` for which `(ω + t dλ)(Δ, JΔ) > 0` whenever `|t| ≤ ε` and `Δ ≠ 0`; such an `ε`, which depends on
`J`, exists when `Q` is compact.  This is `IsAdmissibleFor`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module
open scoped Manifold
open Polyfold Polyfold.ManifoldForm

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

namespace StableHamiltonian

variable {n : ℕ}

/-! ## 1. The form `Ω_φ` -/

/-- **The two-form** `Ω_φ = p^*ω + d(φ p^*λ)` on `ℝ × Q`, `p : ℝ × Q → Q` the projection (§18.1.2). -/
def Omega (H : StableHamiltonian E Q n) (φ : ℝ → ℝ) :
    ManifoldForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × Q) 2 :=
  pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd H.om +
    ManifoldForm.extDeriv (smulFun (fun x : ℝ × Q => φ x.1)
      (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd H.lam))

variable (H : StableHamiltonian E Q n) {φ : ℝ → ℝ}

theorem isSmooth_pull {k : ℕ} {η : Form E Q k} (hη : IsSmoothForm η) :
    ContMDiffForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) η) :=
  SFT.ContMDiffForm.pull contMDiff_snd hη

theorem isSmooth_smul_pull (hφ : ContDiff ℝ ∞ φ) :
    ContMDiffForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (smulFun (fun x : ℝ × Q => φ x.1)
      (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd H.lam)) :=
  ContMDiffForm.smulFun le_rfl (hφ.contMDiff.comp contMDiff_fst) (isSmooth_pull H.smooth_lam)

/-- **`Ω_φ` is smooth.** -/
theorem isSmooth_Omega (hφ : ContDiff ℝ ∞ φ) :
    ContMDiffForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (H.Omega φ) :=
  (isSmooth_pull H.smooth_om).add
    (ManifoldForm.ContMDiffForm.extDeriv (r := ∞) (H.isSmooth_smul_pull hφ))

/-- **`Ω_φ` is closed.** -/
theorem extDeriv_Omega (hφ : ContDiff ℝ ∞ φ) : ManifoldForm.extDeriv (H.Omega φ) = 0 := by
  rw [Omega, ManifoldForm.extDeriv_add ((isSmooth_pull H.smooth_om).of_le (by norm_cast))
    ((ManifoldForm.ContMDiffForm.extDeriv (r := ∞) (H.isSmooth_smul_pull hφ)).of_le (by norm_cast)),
    ManifoldForm.extDeriv_extDeriv ((H.isSmooth_smul_pull hφ).of_le (by norm_cast)), add_zero]
  funext x
  rw [extDeriv_pull (ContMDiffForm.of_le (I := 𝓘(ℝ, E)) (M := Q) H.smooth_om (by norm_cast))
    contMDiffAt_snd]
  have h : ManifoldForm.extDeriv (I := 𝓘(ℝ, E)) (M := Q) H.om = 0 := H.closed
  rw [h]
  rfl

/-- **The value of `Ω_φ`**: `Ω_φ(s, q) = ω_q + φ(s) dλ_q + φ'(s) ds ∧ λ`. -/
theorem Omega_apply (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (q : Q) (x y : ℝ × E) :
    H.Omega φ (s, q) ![x, y] = H.om q ![x.2, y.2] + φ s * dForm H.lam q ![x.2, y.2] +
      deriv φ s * (x.1 * H.lam q ![y.2] - y.1 * H.lam q ![x.2]) := by
  have hd : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (fun x : ℝ × Q => φ x.1) (s, q)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv φ s)).comp (ContinuousLinearMap.fst ℝ ℝ E)) :=
    ((hφ.differentiable (by simp) s).hasDerivAt.hasFDerivAt.hasMFDerivAt).comp (s, q)
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (s, q))
  have h0 : ∀ u : ℝ × E, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) (s, q) u =
      u.2 := fun u => by rw [mfderiv_snd]; rfl
  have hp2 : ∀ (η : Form E Q 2) (u v : ℝ × E),
      pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) η (s, q) ![u, v] =
        η q ![u.2, v.2] := fun η u v =>
    congrArg (η q) (by funext i; fin_cases i <;> exact h0 _)
  have hp1 : ∀ (η : Form E Q 1) (u : ℝ × E),
      pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) η (s, q) ![u] = η q ![u.2] :=
      fun η u => congrArg (η q) (by funext i; fin_cases i; exact h0 _)
  have h1 := extDeriv_smulFun_one (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) hd.mdifferentiableAt
    ((isSmooth_pull H.smooth_lam).of_le (by norm_cast)) x y
  have h2 : dfun (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun x : ℝ × Q => φ x.1) (s, q) =
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv φ s)).comp (ContinuousLinearMap.fst ℝ ℝ E) :=
    hd.mfderiv
  have h3 : ∀ u : ℝ × E, dfun (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun x : ℝ × Q => φ x.1) (s, q) u =
      u.1 * deriv φ s := fun u => by rw [h2]; rfl
  have h4 := extDeriv_pull (J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (f := (Prod.snd : ℝ × Q → Q)) (x := (s, q))
    (ContMDiffForm.of_le (I := 𝓘(ℝ, E)) (M := Q) H.smooth_lam (by norm_cast)) contMDiffAt_snd
  rw [h3, h3, hp1, hp1, h4] at h1
  have h5 := hp2 (dForm H.lam) x y
  have h6 : H.Omega φ (s, q) ![x, y] =
      pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) H.om (s, q) ![x, y] +
        ManifoldForm.extDeriv (smulFun (fun x : ℝ × Q => φ x.1)
          (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd H.lam)) (s, q) ![x, y] := rfl
  refine h6.trans ?_
  refine (congrArg₂ (· + ·) (hp2 H.om x y) h1).trans ?_
  refine (congrArg (fun r => H.om q ![x.2, y.2] + (φ s * r + _)) h5).trans ?_
  ring

/-! ## 2. Lemma 18.3 -/

/-- **Definition 18.4**: `Σ_ε`, the smooth maps `φ : ℝ → [-ε, ε]` with `φ' ≥ 0`. -/
def _root_.SFT.Sigma (ε : ℝ) : Set (ℝ → ℝ) :=
  {φ | ContDiff ℝ ∞ φ ∧ (∀ s, φ s ∈ Icc (-ε) ε) ∧ ∀ s, 0 ≤ deriv φ s}

/-- `ε > 0` is **admissible** for `(λ, ω)`: for `|t| ≤ ε` the form `ω + t dλ` is non-degenerate on
`ξ = ker λ`. -/
def IsAdmissible (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ t, |t| ≤ ε → ∀ q, ∀ v ∈ H.xi q,
    (∀ u ∈ H.xi q, H.om q ![v, u] + t * dForm H.lam q ![v, u] = 0) → v = 0

/-- The point values needed for `Ω_φ` to be non-degenerate. -/
theorem eq_zero_of_Omega [FiniteDimensional ℝ E] (hφ : ContDiff ℝ ∞ φ) {s : ℝ}
    (hs : 0 < deriv φ s) {q : Q}
    (h : ∀ v ∈ H.xi q, (∀ u ∈ H.xi q, H.om q ![v, u] + φ s * dForm H.lam q ![v, u] = 0) → v = 0)
    {x : ℝ × E} (hx : ∀ y : ℝ × E, H.Omega φ (s, q) ![x, y] = 0) : x = 0 := by
  have h1 := hx (0, H.reeb q)
  have h2 := hx (1, 0)
  have e0 : H.lam q ![(0 : E)] = 0 := by rw [← oneL_apply, map_zero]
  have e1 : H.om q ![x.2, (0 : E)] = 0 := by rw [← twoL_apply, map_zero]
  have e2 : dForm H.lam q ![x.2, (0 : E)] = 0 := by rw [← twoL_apply, map_zero]
  rw [H.Omega_apply hφ] at h1 h2
  simp only [H.om_reeb', H.dlam_reeb', H.lam_reeb, e0, e1, e2] at h1 h2
  have h3 : x.1 = 0 := by
    have : deriv φ s * x.1 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  have h4 : H.lam q ![x.2] = 0 := by
    have : deriv φ s * H.lam q ![x.2] = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  have h5 : x.2 = 0 := h x.2 (H.mem_xi.2 h4) fun u hu => by
    have := hx (0, u)
    rw [H.Omega_apply hφ] at this
    simp only [h3, H.mem_xi.1 hu] at this
    linarith
  exact Prod.ext h3 h5

/-- **Lemma 18.3 for an admissible `ε`**: if `φ : ℝ → [-ε, ε]` is smooth with `φ' > 0`, then `Ω_φ` is
a symplectic form on `ℝ × Q`. -/
theorem isSymplecticForm_Omega [FiniteDimensional ℝ E] {ε : ℝ} (hε : H.IsAdmissible ε)
    (hφ : ContDiff ℝ ∞ φ) (hφε : ∀ s, φ s ∈ Icc (-ε) ε) (hφ' : ∀ s, 0 < deriv φ s) :
    IsSymplecticForm (H.Omega φ) where
  smooth := H.isSmooth_Omega hφ
  closed := H.extDeriv_Omega hφ
  nondeg := fun ⟨s, q⟩ _ hx =>
    H.eq_zero_of_Omega hφ (hφ' s) (hε.2 _ (abs_le.2 (hφε s)) q) hx

section Admissible

variable [FiniteDimensional ℝ E]

/-- `ω + t dλ`, with the Reeb vector `R` of `(λ, ω)`. -/
theorem isReebVector_add (t : ℝ) (q : Q) :
    IsReebVector (H.lam q) (H.om q + t • dForm H.lam q) (H.reeb q) where
  one := H.lam_reeb q
  ker v := by
    change H.om q _ + t * dForm H.lam q _ = 0
    rw [H.om_reeb, H.dlam_reeb]; ring

omit [IsManifold 𝓘(ℝ, E) ∞ Q] [FiniteDimensional ℝ E] in
theorem _root_.SFT.continuousAt_chart_snd {F : Type*} [TopologicalSpace F] {g : E → F} {q₀ : Q}
    (hg : ContinuousAt g (extChartAt 𝓘(ℝ, E) q₀ q₀)) :
    ContinuousAt (fun z : ℝ × Q => g (extChartAt 𝓘(ℝ, E) q₀ z.2)) (0, q₀) := by
  have h : ContinuousAt (fun q => g (extChartAt 𝓘(ℝ, E) q₀ q)) q₀ :=
    ContinuousAt.comp (g := g) hg (continuousAt_extChartAt q₀)
  exact ContinuousAt.comp (g := fun q => g (extChartAt 𝓘(ℝ, E) q₀ q)) (f := Prod.snd) (x := (0, q₀)) h
    continuousAt_snd

omit [FiniteDimensional ℝ E] in
/-- `reebMap` in a chart. -/
theorem _root_.SFT.reebMap_chart {l : Form E Q 1} {w w' : Form E Q 2} {q p : Q} (t : ℝ)
    (hp : p ∈ (chartAt E q).source) (u v : E) :
    reebMap (formChart l q (extChartAt 𝓘(ℝ, E) q p))
      (formChart w q (extChartAt 𝓘(ℝ, E) q p) + t • formChart w' q (extChartAt 𝓘(ℝ, E) q p)) u v =
      reebMap (l p) (w p + t • w' p) (frameAt q p u) (frameAt q p v) := by
  rw [reebMap_apply, reebMap_apply]
  change formChart w q _ _ + t * formChart w' q _ _ + _ = w p _ + t * w' p _ + _
  rw [chartForm_two_at w hp, chartForm_two_at w' hp, chartForm_one_at l hp, chartForm_one_at l hp]

/-- **The non-degeneracy of `ω + t dλ` on `ξ` is an open condition** in `(t, q)`. -/
theorem eventually_injective (q₀ : Q) : ∀ᶠ z : ℝ × Q in 𝓝 (0, q₀),
    Injective (reebMap (H.lam z.2) (H.om z.2 + z.1 • dForm H.lam z.2)) := by
  have hq := mem_extChartAt_target (I := 𝓘(ℝ, E)) q₀
  let B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun z => reebMap (formChart H.lam q₀ z.2)
    (formChart H.om q₀ z.2 + z.1 • formChart (dForm H.lam) q₀ z.2)
  have hc : ContinuousAt (fun z : ℝ × Q => B (z.1, extChartAt 𝓘(ℝ, E) q₀ z.2)) (0, q₀) := by
    have h1 := (oneL E).continuous.continuousAt.comp
      (continuousAt_chart_snd (H.smooth_lam.contDiffAt q₀ hq).continuousAt)
    have h2 := continuousAt_chart_snd (H.smooth_om.contDiffAt q₀ hq).continuousAt
    have h3 := continuousAt_chart_snd (H.smooth_lam.dForm.contDiffAt q₀ hq).continuousAt
    have h4 := (twoL E).continuous.continuousAt.comp
      (h2.add ((continuousAt_fst (p := ((0 : ℝ), q₀))).smul h3))
    exact h4.add (((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).continuous.continuousAt.comp
      h1).clm_apply h1)
  have h0 : Injective (B (0, extChartAt 𝓘(ℝ, E) q₀ q₀)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := (H.isReebVector_add 0 q₀).injective_iff.2 fun v hv hu =>
      H.om_nondeg_xi q₀ (H.mem_xi.2 hv) fun u hu' => by
        have := hu u (H.mem_xi.1 hu')
        rwa [zero_smul, add_zero] at this
    have hid : ∀ v : E, frameAt q₀ q₀ v = v := fun v =>
      tangentCoordChange_self (mem_extChartAt_source q₀)
    refine h1 (a₂ := 0) ?_
    rw [map_zero]
    ext u
    have := reebMap_chart (l := H.lam) (w := H.om) (w' := dForm H.lam) 0 (mem_chart_source E q₀) v u
    rw [hid, hid] at this
    rw [← this]
    exact congrArg (fun L : E →L[ℝ] ℝ => L u) hv
  have hev := hc.eventually ((ContinuousLinearMap.isOpen_injective).mem_nhds h0)
  have hs : ∀ᶠ z : ℝ × Q in 𝓝 (0, q₀), z.2 ∈ (chartAt E q₀).source :=
    continuousAt_snd.eventually ((chartAt E q₀).open_source.mem_nhds (mem_chart_source E q₀))
  filter_upwards [hev, hs] with z hz hz2
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : coframeAt q₀ z.2 v = 0 := by
    refine hz (a₂ := 0) ?_
    rw [map_zero]
    ext u
    refine (reebMap_chart (l := H.lam) (w := H.om) (w' := dForm H.lam) z.1 hz2 _ u).trans ?_
    rw [frameAt_coframeAt hz2, hv]; rfl
  rw [← frameAt_coframeAt hz2 v, h1, map_zero]

/-- **An admissible `ε > 0` exists on a compact `Q`.** -/
theorem exists_isAdmissible [CompactSpace Q] : ∃ ε, H.IsAdmissible ε := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun (t : ℝ) (q : Q) => Injective (reebMap (H.lam q) (H.om q + t • dForm H.lam q)))
    (x₀ := (0 : ℝ)) (K := (univ : Set Q)) fun q _ => H.eventually_injective q
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ / 2, half_pos hδ, fun t ht q v hv hu => ?_⟩
  have h1 := h (y := t) (by rw [Real.dist_eq, sub_zero]; linarith) q (mem_univ q)
  exact (H.isReebVector_add t q).injective_iff.1 h1 v (H.mem_xi.1 hv)
    fun u hu' => hu u (H.mem_xi.2 hu')

/-- **Lemma 18.3**: for a closed manifold `Q` with a stable Hamiltonian structure `(λ, ω)` there is
`ε > 0` such that for every smooth `φ : ℝ → [-ε, ε]` with `φ' > 0` the form `Ω_φ` is symplectic. -/
theorem lemma_18_3 [CompactSpace Q] : ∃ ε > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
    (∀ s, φ s ∈ Icc (-ε) ε) → (∀ s, 0 < deriv φ s) → IsSymplecticForm (H.Omega φ) := by
  obtain ⟨ε, hε⟩ := H.exists_isAdmissible
  exact ⟨ε, hε.1, fun φ hφ h1 h2 => H.isSymplecticForm_Omega hε hφ h1 h2⟩

end Admissible

/-! ## 3. Compatible almost complex structures -/

/-- A field of endomorphisms of `TQ` read in the chart at `q`. -/
def _root_.SFT.endChart (J : Q → E →L[ℝ] E) (q : Q) (y : E) : E →L[ℝ] E :=
  (coframeAt q ((extChartAt 𝓘(ℝ, E) q).symm y)).comp ((J ((extChartAt 𝓘(ℝ, E) q).symm y)).comp
    (frameAt q ((extChartAt 𝓘(ℝ, E) q).symm y)))

/-- **A compatible complex structure on the symplectic vector bundle `(ξ, ω)`** (§18.1.3): a smooth
fibre-preserving map `J : ξ → ξ` with `J² = -1` such that `g_J(h, k) = ω(h, Jk)` is a positive
definite inner product on each `ξ_q`.  It is given here on `TQ`, extended by `J R = 0`. -/
structure CompatibleJ [FiniteDimensional ℝ E] where
  /-- the field of endomorphisms -/
  J : Q → E →L[ℝ] E
  smooth : ∀ q, ContDiffOn ℝ ∞ (endChart J q) (extChartAt 𝓘(ℝ, E) q).target
  reeb : ∀ q, J q (H.reeb q) = 0
  mem_xi : ∀ q v, J q v ∈ H.xi q
  sq : ∀ q, ∀ v ∈ H.xi q, J q (J q v) = -v
  symm : ∀ q, ∀ u ∈ H.xi q, ∀ v ∈ H.xi q, H.om q ![u, J q v] = H.om q ![v, J q u]
  pos : ∀ q, ∀ v ∈ H.xi q, v ≠ 0 → 0 < H.om q ![v, J q v]

section Compatible

variable [FiniteDimensional ℝ E] {H} (J : H.CompatibleJ)

/-- **The `ℝ`-invariant almost complex structure** (39) on `ℝ × Q`:
`J̃(h, k R + Δ) = (-k, h R + J Δ)` for `Δ ∈ ξ`. -/
def CompatibleJ.Jtilde (q : Q) : ℝ × E →L[ℝ] ℝ × E :=
  (-((oneL E (H.lam q)).comp (ContinuousLinearMap.snd ℝ ℝ E))).prod
    ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (H.reeb q) +
      (J.J q).comp (ContinuousLinearMap.snd ℝ ℝ E))

theorem CompatibleJ.Jtilde_apply (q : Q) (x : ℝ × E) :
    J.Jtilde q x = (-H.lam q ![x.2], x.1 • H.reeb q + J.J q x.2) := by
  rw [← oneL_apply]; rfl

/-- **Formula (39)**: `J̃(h, k R + Δ) = (-k, h R + J Δ)`. -/
theorem CompatibleJ.Jtilde_eq (q : Q) (h k : ℝ) {Δ : E} (hΔ : Δ ∈ H.xi q) :
    J.Jtilde q (h, k • H.reeb q + Δ) = (-k, h • H.reeb q + J.J q Δ) := by
  rw [J.Jtilde_apply, H.lam_add, H.lam_smul, H.lam_reeb, H.mem_xi.1 hΔ, map_add, map_smul, J.reeb]
  simp

/-- `J̃² = -1`. -/
theorem CompatibleJ.Jtilde_Jtilde (q : Q) (x : ℝ × E) : J.Jtilde q (J.Jtilde q x) = -x := by
  obtain ⟨h, v⟩ := x
  have hv : v = H.lam q ![v] • H.reeb q + (v - H.lam q ![v] • H.reeb q) := by abel
  have hΔ := H.sub_mem_xi q v
  set k := H.lam q ![v]
  set Δ := v - k • H.reeb q
  rw [hv, J.Jtilde_eq q h k hΔ, J.Jtilde_eq q (-k) h (J.mem_xi q Δ), J.sq q Δ hΔ]
  refine Prod.ext rfl ?_
  simp only [Prod.snd_neg, neg_smul, neg_add]

/-- **The quadratic form** `Q_φ(x) = Ω_φ(x, J̃ x)` of Lemma 18.5. -/
def CompatibleJ.Qform (φ : ℝ → ℝ) (s : ℝ) (q : Q) (x : ℝ × E) : ℝ :=
  H.Omega φ (s, q) ![x, J.Jtilde q x]

/-- **Formula (40)**: `Ω_φ((h, kR + Δ), J̃(h, kR + Δ)) = (ω + φ(s) dλ)(Δ, JΔ) + φ'(s)(h² + k²)`. -/
theorem CompatibleJ.Qform_eq (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (q : Q) (h k : ℝ) {Δ : E}
    (hΔ : Δ ∈ H.xi q) :
    J.Qform φ s q (h, k • H.reeb q + Δ) =
      (H.om q ![Δ, J.J q Δ] + φ s * dForm H.lam q ![Δ, J.J q Δ]) +
        deriv φ s * (h ^ 2 + k ^ 2) := by
  have hJ := J.mem_xi q Δ
  rw [Qform, J.Jtilde_eq q h k hΔ, H.Omega_apply hφ]
  have e : ∀ w : E [⋀^Fin 2]→L[ℝ] ℝ, (∀ v, w ![H.reeb q, v] = 0) → (∀ v, w ![v, H.reeb q] = 0) →
      w ![k • H.reeb q + Δ, h • H.reeb q + J.J q Δ] = w ![Δ, J.J q Δ] := fun w h1 h2 => by
    simp only [← twoL_apply] at h1 h2 ⊢
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, h1, h2, smul_zero,
      zero_add]
  simp only
  rw [e _ (H.om_reeb q) (H.om_reeb' q), e _ (H.dlam_reeb q) (H.dlam_reeb' q)]
  simp only [H.lam_add, H.lam_smul, H.lam_reeb, H.mem_xi.1 hΔ, H.mem_xi.1 hJ]
  ring

/-- `ε > 0` is **admissible for `(λ, ω)` and `J`**: `(ω + t dλ)(Δ, JΔ) > 0` for `|t| ≤ ε` and
`0 ≠ Δ ∈ ξ`. -/
def CompatibleJ.IsAdmissibleFor (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ t, |t| ≤ ε → ∀ q, ∀ v ∈ H.xi q, v ≠ 0 →
    0 < H.om q ![v, J.J q v] + t * dForm H.lam q ![v, J.J q v]

/-- Such an `ε` is admissible in the sense of Lemma 18.3. -/
theorem CompatibleJ.IsAdmissibleFor.isAdmissible {ε : ℝ} (hε : J.IsAdmissibleFor ε) :
    H.IsAdmissible ε :=
  ⟨hε.1, fun t ht q v hv hu => by_contra fun h0 =>
    (hε.2 t ht q v hv h0).ne' (hu _ (J.mem_xi q v))⟩

/-- **Lemma 18.5** for an `ε` admissible for `J`: `Q_φ ≥ 0` for `φ ∈ Σ_ε`, and `Q_φ > 0` on nonzero
vectors if moreover `φ' > 0`. -/
theorem CompatibleJ.Qform_nonneg_and_pos {ε : ℝ} (hε : J.IsAdmissibleFor ε) (hφ : φ ∈ Sigma ε) :
    (∀ s q x, 0 ≤ J.Qform φ s q x) ∧
      ((∀ s, 0 < deriv φ s) → ∀ s q x, x ≠ 0 → 0 < J.Qform φ s q x) := by
  have key : ∀ s q (x : ℝ × E), ∃ Δ ∈ H.xi q, x = (x.1, H.lam q ![x.2] • H.reeb q + Δ) ∧
      J.Qform φ s q x = (H.om q ![Δ, J.J q Δ] + φ s * dForm H.lam q ![Δ, J.J q Δ]) +
        deriv φ s * (x.1 ^ 2 + H.lam q ![x.2] ^ 2) := fun s q x => by
    have hx : x = (x.1, H.lam q ![x.2] • H.reeb q + (x.2 - H.lam q ![x.2] • H.reeb q)) :=
      Prod.ext rfl (by simp)
    refine ⟨_, H.sub_mem_xi q x.2, hx, ?_⟩
    conv_lhs => rw [hx]
    exact J.Qform_eq hφ.1 s q _ _ (H.sub_mem_xi q x.2)
  have hnn : ∀ s q, ∀ Δ ∈ H.xi q, 0 ≤ H.om q ![Δ, J.J q Δ] + φ s * dForm H.lam q ![Δ, J.J q Δ] :=
      fun s q Δ hΔ => by
    by_cases h0 : Δ = 0
    · have e : ∀ w : E [⋀^Fin 2]→L[ℝ] ℝ, w ![(0 : E), J.J q 0] = 0 := fun w => by
        rw [← twoL_apply, map_zero]; rfl
      rw [h0, e, e]; simp
    · exact (hε.2 _ (abs_le.2 (hφ.2.1 s)) q Δ hΔ h0).le
  refine ⟨fun s q x => ?_, fun hφ' s q x hx => ?_⟩
  · obtain ⟨Δ, hΔ, -, h⟩ := key s q x
    rw [h]
    exact add_nonneg (hnn s q Δ hΔ) (mul_nonneg (hφ.2.2 s) (by positivity))
  · obtain ⟨Δ, hΔ, hx', h⟩ := key s q x
    rw [h]
    by_cases h0 : Δ = 0
    · have : 0 < x.1 ^ 2 + H.lam q ![x.2] ^ 2 := by
        by_contra hneg
        have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg (H.lam q ![x.2])]
        have h2 : H.lam q ![x.2] = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg (H.lam q ![x.2])]
        exact hx (by rw [hx', h0, h1, h2]; simp)
      exact add_pos_of_nonneg_of_pos (hnn s q Δ hΔ) (mul_pos (hφ' s) this)
    · exact add_pos_of_pos_of_nonneg (hε.2 _ (abs_le.2 (hφ.2.1 s)) q Δ hΔ h0)
        (mul_nonneg (hφ' s).le (by positivity))

/-- Positivity of a continuous family of quadratic forms on `E` is an open condition. -/
theorem _root_.SFT.eventually_pos_def {F : Type*} [TopologicalSpace F] {G : F → E →L[ℝ] E →L[ℝ] ℝ}
    {a : F} (hG : ContinuousAt G a) (h0 : ∀ v ≠ 0, 0 < G a v v) :
    ∀ᶠ z in 𝓝 a, ∀ v ≠ 0, 0 < G z v v := by
  have h1 : ∀ᶠ z in 𝓝 a, ∀ v ∈ Metric.sphere (0 : E) 1, 0 < G z v v := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have hc : ContinuousAt (fun p : F × E => G p.1 p.2 p.2) (a, v) :=
      ((ContinuousAt.comp (g := G) (f := Prod.fst) hG continuousAt_fst).clm_apply
        continuousAt_snd).clm_apply continuousAt_snd
    exact hc.eventually (lt_mem_nhds (h0 v (by rintro rfl; simp at hv)))
  filter_upwards [h1] with z hz v hv
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h2 := hz (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h2
  have h3 : 0 < ‖v‖⁻¹ := inv_pos.2 hn
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 h3.le) h3.le

/-- **The positivity of `(ω + t dλ)(·, J·)` on `ξ` is an open condition** in `(t, q)`. -/
theorem CompatibleJ.eventually_pos (q₀ : Q) : ∀ᶠ z : ℝ × Q in 𝓝 (0, q₀), ∀ v ∈ H.xi z.2, v ≠ 0 →
    0 < H.om z.2 ![v, J.J z.2 v] + z.1 * dForm H.lam z.2 ![v, J.J z.2 v] := by
  have hq := mem_extChartAt_target (I := 𝓘(ℝ, E)) q₀
  -- the bilinear form `(ω + t dλ)(u, J v) + λ(u) λ(v)` in the chart
  let G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun z =>
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip (endChart J.J q₀ z.2)).comp
      (twoL E (formChart H.om q₀ z.2 + z.1 • formChart (dForm H.lam) q₀ z.2)) +
      (oneL E (formChart H.lam q₀ z.2)).smulRight (oneL E (formChart H.lam q₀ z.2))
  have hGv : ∀ (t : ℝ) {p : Q}, p ∈ (chartAt E q₀).source → ∀ v : E,
      G (t, extChartAt 𝓘(ℝ, E) q₀ p) (coframeAt q₀ p v) (coframeAt q₀ p v) =
        H.om p ![v, J.J p v] + t * dForm H.lam p ![v, J.J p v] + H.lam p ![v] * H.lam p ![v] :=
      fun t p hp v => by
    change twoL E (formChart H.om q₀ _ + t • formChart (dForm H.lam) q₀ _) (coframeAt q₀ p v)
      (endChart J.J q₀ _ (coframeAt q₀ p v)) + oneL E _ _ * oneL E _ _ = _
    have hJ : endChart J.J q₀ (extChartAt 𝓘(ℝ, E) q₀ p) (coframeAt q₀ p v) =
        coframeAt q₀ p (J.J p v) := by
      rw [endChart, symm_extChartAt hp]
      change coframeAt q₀ p (J.J p (frameAt q₀ p (coframeAt q₀ p v))) = _
      rw [frameAt_coframeAt hp]
    rw [hJ, twoL_apply, oneL_apply]
    change formChart H.om q₀ _ _ + t * formChart (dForm H.lam) q₀ _ _ + _ = _
    rw [chartForm_two_at _ hp, chartForm_two_at _ hp, chartForm_one_at _ hp, frameAt_coframeAt hp,
      frameAt_coframeAt hp]
  have hc : ContinuousAt (fun z : ℝ × Q => G (z.1, extChartAt 𝓘(ℝ, E) q₀ z.2)) (0, q₀) := by
    have h1 := (oneL E).continuous.continuousAt.comp
      (continuousAt_chart_snd (H.smooth_lam.contDiffAt q₀ hq).continuousAt)
    have h2 := continuousAt_chart_snd (H.smooth_om.contDiffAt q₀ hq).continuousAt
    have h3 := continuousAt_chart_snd (H.smooth_lam.dForm.contDiffAt q₀ hq).continuousAt
    have h4 := (twoL E).continuous.continuousAt.comp
      (h2.add ((continuousAt_fst (p := ((0 : ℝ), q₀))).smul h3))
    have h5 : ContinuousAt (fun z : ℝ × Q => endChart J.J q₀ (extChartAt 𝓘(ℝ, E) q₀ z.2)) (0, q₀) :=
      continuousAt_chart_snd ((J.smooth q₀).contDiffAt
        ((isOpen_extChartAt_target q₀).mem_nhds hq)).continuousAt
    exact (((ContinuousLinearMap.compL ℝ E E ℝ).flip.continuous.continuousAt.comp h5).clm_comp h4).add
      (((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).continuous.continuousAt.comp
        h1).clm_apply h1)
  have hid : ∀ v : E, coframeAt q₀ q₀ v = v := fun v =>
    tangentCoordChange_self (mem_extChartAt_source q₀)
  have h0 : ∀ v ≠ 0, 0 < G (0, extChartAt 𝓘(ℝ, E) q₀ q₀) v v := fun v hv => by
    have h1 := hGv 0 (mem_chart_source E q₀) v
    rw [hid] at h1
    rw [h1, zero_mul, add_zero]
    -- split `v` along `R` and `ξ`
    have hΔ := H.sub_mem_xi q₀ v
    set k := H.lam q₀ ![v]
    set Δ := v - k • H.reeb q₀ with hΔdef
    have hvd : v = k • H.reeb q₀ + Δ := by rw [hΔdef]; abel
    have e : H.om q₀ ![v, J.J q₀ v] = H.om q₀ ![Δ, J.J q₀ Δ] := by
      rw [hvd, map_add, map_smul, J.reeb, smul_zero, zero_add, ← twoL_apply, map_add, map_smul]
      simp only [_root_.add_apply, _root_.smul_apply, twoL_apply, H.om_reeb, smul_zero, zero_add]
    rw [e]
    by_cases hΔ0 : Δ = 0
    · have hk : k ≠ 0 := by
        rintro hk; exact hv (by rw [hvd, hΔ0, hk]; simp)
      have e0 : H.om q₀ ![(0 : E), J.J q₀ 0] = 0 := by rw [← twoL_apply, map_zero]; rfl
      rw [hΔ0, e0, zero_add]
      exact mul_self_pos.2 hk
    · exact add_pos_of_pos_of_nonneg (J.pos q₀ Δ hΔ hΔ0) (mul_self_nonneg k)
  have hs : ∀ᶠ z : ℝ × Q in 𝓝 (0, q₀), z.2 ∈ (chartAt E q₀).source :=
    continuousAt_snd.eventually ((chartAt E q₀).open_source.mem_nhds (mem_chart_source E q₀))
  filter_upwards [eventually_pos_def hc h0, hs] with z hz hz2 v hv hv0
  have h1 := hz (coframeAt q₀ z.2 v) fun h => hv0 (by
    rw [← frameAt_coframeAt hz2 v, h, map_zero])
  have h2 := hGv z.1 hz2 v
  rw [H.mem_xi.1 hv, mul_zero, add_zero] at h2
  exact h2 ▸ h1

/-- **On a compact `Q` there is `ε > 0` admissible for `(λ, ω)` and `J`**; it serves for Lemma 18.3
and for Lemma 18.5. -/
theorem CompatibleJ.exists_isAdmissibleFor [CompactSpace Q] : ∃ ε, J.IsAdmissibleFor ε := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun (t : ℝ) (q : Q) => ∀ v ∈ H.xi q, v ≠ 0 →
      0 < H.om q ![v, J.J q v] + t * dForm H.lam q ![v, J.J q v])
    (x₀ := (0 : ℝ)) (K := (univ : Set Q)) fun q _ => J.eventually_pos q
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨δ / 2, half_pos hδ, fun t ht q v hv hv0 =>
    h (y := t) (by rw [Real.dist_eq, sub_zero]; linarith) q (mem_univ q) v hv hv0⟩

/-- **Lemma 18.5** (with Lemma 18.3), on a closed manifold `Q`: there is `ε > 0`, depending on
`(λ, ω)` and `J`, such that for every `φ ∈ Σ_ε` the quadratic form `Q_φ(x) = Ω_φ(x, J̃ x)` satisfies
`Q_φ ≥ 0`; if `φ' > 0`, then `Q_φ > 0` on nonzero vectors, and `Ω_φ` is symplectic. -/
theorem CompatibleJ.lemma_18_5 [CompactSpace Q] : ∃ ε > 0, ∀ φ ∈ Sigma ε,
    (∀ s q x, 0 ≤ J.Qform φ s q x) ∧ ((∀ s, 0 < deriv φ s) →
      IsSymplecticForm (H.Omega φ) ∧ ∀ s q x, x ≠ 0 → 0 < J.Qform φ s q x) := by
  obtain ⟨ε, hε⟩ := J.exists_isAdmissibleFor
  refine ⟨ε, hε.1, fun φ hφ => ?_⟩
  have h := J.Qform_nonneg_and_pos hε hφ
  exact ⟨h.1, fun h' => ⟨H.isSymplecticForm_Omega hε.isAdmissible hφ.1 hφ.2.1 h', h.2 h'⟩⟩

end Compatible

end StableHamiltonian

/-! ## 4. Contact forms -/

/-- **A contact form** on a manifold of dimension `2n - 1`: a smooth `1`-form `λ` for which
`λ ∧ (dλ)^{n-1}` is a volume form. -/
structure IsContactForm (n : ℕ) (l : Form E Q 1) : Prop where
  smooth : IsSmoothForm l
  volume : IsVolume (n - 1) l (dForm l)

namespace StableHamiltonian

variable {n : ℕ} [FiniteDimensional ℝ E]

/-- **Remark 18.2**: a contact form `λ` gives the stable Hamiltonian structure `(λ, dλ)`. -/
def ofContact {l : Form E Q 1} (hl : IsContactForm n l) (hn : 1 ≤ n)
    (hE : finrank ℝ E = 2 * n - 1) : StableHamiltonian E Q n where
  lam := l
  om := dForm l
  one_le := hn
  dim := hE
  smooth_lam := hl.smooth
  smooth_om := hl.smooth.dForm
  closed := dForm_dForm hl.smooth
  rank q := finrank_range_of_lamOmPow_ne_zero (by omega) (twoLin_swap _) (hl.volume q)
  volume := hl.volume
  stable R hR q v := by
    have hRs : IsSmoothField R := isSmoothField_of_reeb (m := n - 1) (by omega) hl.smooth
      hl.smooth.dForm hl.volume hR
    have h2 : (fun p => l p ![R p]) = fun _ => (1 : ℝ) := funext fun p => (hR p).one
    have h3 : dfun 𝓘(ℝ, E) (fun _ : Q => (1 : ℝ)) q v = 0 :=
      congrArg (fun L : E →L[ℝ] ℝ => L v) (mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)))
    rw [lieDerivOne_eq hRs hl.smooth, h2, h3, (hR q).ker, add_zero]

variable {l : Form E Q 1} (hl : IsContactForm n l) (hn : 1 ≤ n) (hE : finrank ℝ E = 2 * n - 1)
  {φ : ℝ → ℝ}

/-- For a contact form `Ω_φ = d((1 + φ) λ)`. -/
theorem Omega_contact_eq (hφ : ContDiff ℝ ∞ φ) :
    (ofContact hl hn hE).Omega φ = ManifoldForm.extDeriv (smulFun (fun x : ℝ × Q => 1 + φ x.1)
      (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd l)) := by
  have h1 : smulFun (fun x : ℝ × Q => 1 + φ x.1)
      (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) l) =
      pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) l +
        smulFun (fun x : ℝ × Q => φ x.1)
          (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) l) := by
    funext x
    simp only [smulFun_apply, Pi.add_apply, add_smul, one_smul]
  have h3 := ManifoldForm.extDeriv_add ((isSmooth_pull hl.smooth).of_le (by norm_cast))
    (((ofContact hl hn hE).isSmooth_smul_pull hφ).of_le (by norm_cast))
  rw [h1]
  refine Eq.trans ?_ h3.symm
  have h2 : ManifoldForm.extDeriv
      (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) l) =
      pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) (dForm l) := funext fun x =>
    extDeriv_pull (ContMDiffForm.of_le (I := 𝓘(ℝ, E)) (M := Q) hl.smooth (by norm_cast))
      contMDiffAt_snd
  rw [h2]
  rfl

/-- **For a contact form `Ω_φ` is symplectic for every smooth `φ : ℝ → [-1, ∞)` with `φ' > 0`**
(§18.1.2); for `φ(s) = e^s - 1` this is `d(e^s λ)`. -/
theorem isSymplecticForm_Omega_contact (hφ : ContDiff ℝ ∞ φ) (h1 : ∀ s, -1 ≤ φ s)
    (hφ' : ∀ s, 0 < deriv φ s) : IsSymplecticForm ((ofContact hl hn hE).Omega φ) where
  smooth := isSmooth_Omega _ hφ
  closed := extDeriv_Omega _ hφ
  nondeg := fun ⟨s, q⟩ _ hx => by
    refine eq_zero_of_Omega (ofContact hl hn hE) hφ (hφ' s) (fun v hv hu => ?_) hx
    have h2 : -1 < φ s :=
      (h1 (s - 1)).trans_lt (strictMono_of_deriv_pos hφ' (by linarith))
    refine (ofContact hl hn hE).om_nondeg_xi q hv fun u hu' => ?_
    have h3 := hu u hu'
    have h4 : (1 + φ s) * dForm l q ![v, u] = 0 := by
      have h5 : dForm l q ![v, u] + φ s * dForm l q ![v, u] = 0 := h3
      linarith
    exact (mul_eq_zero.1 h4).resolve_left (by linarith)

include hl hn hE in
/-- The symplectization form `d(e^s λ)` is symplectic. -/
theorem isSymplecticForm_exp : IsSymplecticForm (ManifoldForm.extDeriv
    (smulFun (fun x : ℝ × Q => Real.exp x.1)
      (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) l))) := by
  have hφ : ContDiff ℝ ∞ fun s : ℝ => Real.exp s - 1 := Real.contDiff_exp.sub contDiff_const
  have h1 := isSymplecticForm_Omega_contact hl hn hE hφ
    (fun s => by have := Real.exp_pos s; linarith)
    (fun s => by simpa using Real.exp_pos s)
  rw [Omega_contact_eq hl hn hE hφ] at h1
  simpa using h1

end StableHamiltonian

end SFT

import SFT.SpecialCoordinates
import SFT.LoopConjugation

/-!
# Changes of special coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, 18.16–18.18.  Let `φ`, `ψ` be special
coordinates for the same periodic orbit and `c` the phase: `γ^ψ(t) = γ^φ(t + c)`.

## Main definitions

* `IsPhase φ ψ c`.
* **`transU φ ψ c t : F → F`**, the map `U_{(φ,ψ)}(t)`: the part along `F` of the derivative of
  `σ = ψ ∘ φ⁻¹` at `γ₀(t)`; `transLoop`: the unitary loop.

## Main results

* **`lemma_18_16`**: `ψ ∘ φ⁻¹(γ₀(t + c)) = γ₀(t)`.
* `transU_unitary`, `D_transU`: `Dσ(t, 0)(h, k) = (h, U(t) k)`.
* **`lemma_18_17`**: `U_{(φ,χ)}(t) = U_{(ψ,χ)}(t - c(φ,ψ)) ∘ U_{(φ,ψ)}(t)`.
* **`hasDerivAt_transU`**: `U'(t) + U(t) B^φ(t) = B^ψ(t - c) U(t)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J : H.CompatibleJ} {J₀ : ComplexStr F}

namespace SpecialCoord

/-- **The phase**: `γ^ψ(t) = γ^φ(t + c)`; `c` is taken in `ℝ`. -/
def IsPhase (φ ψ : SpecialCoord J J₀) (c : ℝ) : Prop := ∀ t : S¹, ψ.loop t = φ.loop (t + (c : S¹))

theorem loop_injective (φ : SpecialCoord J J₀) : Injective φ.loop := fun s t h => by
  have := congrArg φ.φ h
  rw [φ.apply_loop, φ.apply_loop] at this
  exact congrArg Prod.fst this

/-- Two special coordinates for the same periodic orbit have a phase. -/
theorem exists_phase {φ ψ : SpecialCoord J J₀} {P : PeriodicOrbit E Q} (hφ : φ.IsFor P)
    (hψ : ψ.IsFor P) : ∃ c : ℝ, IsPhase φ ψ c := by
  obtain ⟨γ, hγ, e⟩ := hφ
  obtain ⟨γ', hγ', e'⟩ := hψ
  obtain ⟨c, hc⟩ := (P.mem_reps_iff hγ).1 hγ'
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact ⟨c, fun t => by rw [e, e']; exact hc t⟩

/-- The phase is unique in `S¹`. -/
theorem IsPhase.unique {φ ψ : SpecialCoord J J₀} {c c' : ℝ} (h : IsPhase φ ψ c)
    (h' : IsPhase φ ψ c') : (c : S¹) = (c' : S¹) := by
  have := φ.loop_injective ((h 0).symm.trans (h' 0))
  simpa using this

/-- **Lemma 18.16**: `ψ ∘ φ⁻¹(γ₀(t + c)) = γ₀(t)`. -/
theorem lemma_18_16 {φ ψ : SpecialCoord J J₀} {c : ℝ} (h : IsPhase φ ψ c) (t : S¹) :
    ψ.φ (φ.φ.symm (t + (c : S¹), 0)) = (t, 0) := by
  have : φ.φ.symm (t + (c : S¹), 0) = ψ.loop t := (h t).symm
  rw [this, ψ.apply_loop]

variable {φ ψ : SpecialCoord J J₀} {c τ : ℝ}

theorem IsPhase.lift (h : IsPhase φ ψ c) (t : ℝ) : ψ.lift (t - c, 0) = φ.lift (t, 0) := by
  rw [ψ.lift_axis, φ.lift_axis, h]
  congr 1
  rw [← AddCircle.coe_add, sub_add_cancel]

/-- `ψ.loop` solves the Reeb equation if `φ.loop` does. -/
theorem IsPhase.solves (h : IsPhase φ ψ c) (hγ : SolvesReeb H φ.loop τ) : SolvesReeb H ψ.loop τ := by
  rw [show ψ.loop = fun t => φ.loop (t + (c : S¹)) from funext h]
  exact hγ.rotate _

variable (φ ψ c) in
/-- **`U_{(φ,ψ)}(t)`**: the part along `F` of the derivative of `ψ ∘ φ⁻¹` at `γ₀(t)`. -/
def transU (t : ℝ) : F →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ ℝ F).comp ((ψ.D (t - c, 0)).inverse.comp
    ((φ.D (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)))

/-- `Tφ⁻¹(γ₀(t))(0, v) = Tψ⁻¹(γ₀(t - c))(0, U(t) v)`. -/
theorem D_transU (h : IsPhase φ ψ c) (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (t : ℝ) (v : F) :
    ψ.D (t - c, 0) (0, transU φ ψ c t v) = φ.D (t, 0) (0, v) := by
  have hy := ψ.axis_mem (t - c)
  set w := (ψ.D (t - c, 0)).inverse (φ.D (t, 0) (0, v)) with hw
  have h1 : ψ.D (t - c, 0) w = φ.D (t, 0) (0, v) := ψ.D_inverse hy _
  have e : ψ.loop ((t - c : ℝ) : S¹) = φ.loop (t : S¹) := h.lift t
  have h2 := lam_axis (h.solves hγ) (t - c) w
  rw [pullV_one] at h2
  change H.lam (ψ.loop ((t - c : ℝ) : S¹)) ![ψ.D (t - c, 0) w] = _ at h2
  rw [e, h1, show H.lam (φ.loop (t : S¹)) ![φ.D (t, 0) (0, v)] = 0 from H.mem_xi.1 (φ.xi t v)] at h2
  have h3 : w.1 = 0 := (mul_eq_zero.1 h2.symm).resolve_right hτ
  have h4 : ((0 : ℝ), transU φ ψ c t v) = w := Prod.ext h3.symm rfl
  rw [h4, h1]

/-- **`Dσ(t, 0)(h, k) = (h, U(t) k)`** for `σ = ψ ∘ φ⁻¹`. -/
theorem D_change (h : IsPhase φ ψ c) (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (t a : ℝ) (v : F) :
    φ.D (t, 0) (a, v) = ψ.D (t - c, 0) (a, transU φ ψ c t v) := by
  rw [D_apply hγ, D_apply (h.solves hγ), D_transU h hγ hτ,
    show ψ.loop ((t - c : ℝ) : S¹) = φ.loop (t : S¹) from h.lift t]

theorem inr_injective (t : ℝ) {v w : F} (h : ψ.D (t, 0) (0, v) = ψ.D (t, 0) (0, w)) : v = w :=
  congrArg Prod.snd ((ψ.bij _ (ψ.axis_mem t)).1 h)

/-- `U(t)` commutes with `J₀`. -/
theorem transU_complex (h : IsPhase φ ψ c) (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (t : ℝ) (v : F) :
    transU φ ψ c t (J₀.J v) = J₀.J (transU φ ψ c t v) := by
  refine inr_injective (ψ := ψ) (t - c) ?_
  have h1 := ψ.complex (t - c) (transU φ ψ c t v)
  have h2 := φ.complex t v
  have e : ψ.φ.symm (((t - c : ℝ) : S¹), 0) = φ.φ.symm ((t : S¹), 0) := h.lift t
  rw [e] at h1
  rw [D_transU h hγ hτ]
  refine h2.symm.trans (Eq.trans ?_ h1)
  exact congrArg (J.J _) (D_transU h hγ hτ t v).symm

/-- `U(t)` is isometric. -/
theorem transU_isom (h : IsPhase φ ψ c) (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (t : ℝ) (u v : F) :
    ⟪transU φ ψ c t u, transU φ ψ c t v⟫ = ⟪u, v⟫ := by
  have h1 := ψ.om_D (t - c) (transU φ ψ c t (J₀.J u)) (transU φ ψ c t v)
  have h2 := φ.om_D t (J₀.J u) v
  rw [D_transU h hγ hτ, D_transU h hγ hτ,
    show ψ.loop ((t - c : ℝ) : S¹) = φ.loop (t : S¹) from h.lift t, h2, transU_complex h hγ hτ, J₀.sq,
    J₀.sq, inner_neg_left, inner_neg_left] at h1
  linarith

theorem transU_add_one (t : ℝ) : transU φ ψ c (t + 1) = transU φ ψ c t := by
  have e1 := φ.D_add_one (φ.axis_mem t)
  have e2 := ψ.D_add_one (ψ.axis_mem (t - c))
  have a1 : (t, (0 : F)) + (1, 0) = (t + 1, 0) := by simp
  have a2 : (t - c, (0 : F)) + (1, 0) = (t + 1 - c, 0) := by
    rw [Prod.mk_add_mk, add_zero]; congr 1; ring
  rw [a1] at e1; rw [a2] at e2
  rw [transU, e1, e2, transU]

/-- **Lemma 18.17**: `U_{(φ,χ)}(t) = U_{(ψ,χ)}(t - c(φ,ψ)) ∘ U_{(φ,ψ)}(t)`; the phases add up. -/
theorem lemma_18_17 {χ : SpecialCoord J J₀} {d : ℝ} (h : IsPhase φ ψ c) (h' : IsPhase ψ χ d)
    (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) :
    IsPhase φ χ (c + d) ∧ ∀ t : ℝ,
      transU φ χ (c + d) t = (transU ψ χ d (t - c)).comp (transU φ ψ c t) := by
  have h2 : IsPhase φ χ (c + d) := fun t => by
    rw [h', h, AddCircle.coe_add]; congr 1; abel
  refine ⟨h2, fun t => ContinuousLinearMap.ext fun v => ?_⟩
  refine inr_injective (ψ := χ) (t - (c + d)) ?_
  rw [D_transU h2 hγ hτ, ← sub_sub]
  change _ = χ.D (t - c - d, 0) (0, transU ψ χ d (t - c) (transU φ ψ c t v))
  rw [D_transU h' (h.solves hγ) hτ, D_transU h hγ hτ]

/-! ### The transition map near the axis -/

/-- **The transition map `σ = ψ ∘ φ⁻¹`**, lifted to `ℝ × F`, near `γ₀(t)`. -/
theorem exists_transition (h : IsPhase φ ψ c) (t : ℝ) : ∃ σ : ℝ × F → ℝ × F,
    ContDiffAt ℝ ∞ σ (t, 0) ∧ (∀ᶠ y in 𝓝 (t, (0 : F)), σ y ∈ ψ.dom ∧ ψ.lift (σ y) = φ.lift y) ∧
    ∀ᶠ s in 𝓝 t, σ (s, 0) = (s - c, 0) := by
  set q := φ.lift (t, 0) with hq
  have hqψ : ψ.lift (t - c, 0) = q := h.lift t
  have hφs := φ.lift_smooth (φ.axis_mem t)
  have hψs := ψ.lift_smooth (ψ.axis_mem (t - c))
  -- the maps in the chart at `q`
  let g : ℝ × F → E := fun y => extChartAt 𝓘(ℝ, E) q (ψ.lift y)
  let f : ℝ × F → E := fun y => extChartAt 𝓘(ℝ, E) q (φ.lift y)
  have hg : ContDiffAt ℝ ∞ g (t - c, 0) :=
    (ContMDiffAt.comp (t - c, (0 : F)) (g := extChartAt 𝓘(ℝ, E) q)
      (by rw [hqψ]; exact contMDiffAt_extChartAt) hψs).contDiffAt
  have hf : ContDiffAt ℝ ∞ f (t, 0) :=
    (ContMDiffAt.comp (t, (0 : F)) (g := extChartAt 𝓘(ℝ, E) q) contMDiffAt_extChartAt hφs).contDiffAt
  -- the derivative of `g` is invertible
  have hg' : HasFDerivAt g ((coframeAt (E := E) q q).comp (ψ.D (t - c, 0))) (t - c, 0) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q) (ψ.lift (t - c, 0))
        (coframeAt (E := E) q q) := by
      rw [hqψ]; exact hasMFDerivAt_chart (mem_chart_source E q)
    exact (HasMFDerivAt.comp _ h1 (ψ.hasMFDerivAt (ψ.axis_mem (t - c)))).hasFDerivAt
  have hid : ∀ v : E, coframeAt (E := E) q q v = v := fun v =>
    tangentCoordChange_self (mem_extChartAt_source _)
  have hg'' : HasFDerivAt g ((ψ.Dequiv (ψ.axis_mem (t - c)) : (ℝ × F) ≃L[ℝ] E) : ℝ × F →L[ℝ] E)
      (t - c, 0) := by
    refine hg'.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    exact hid _
  have hst := hg.hasStrictFDerivAt' hg'' (by simp)
  let k : E → ℝ × F := hg.localInverse hg'' (by simp)
  have hgt : g (t - c, 0) = f (t, 0) := congrArg (extChartAt 𝓘(ℝ, E) q) hqψ
  have hk : ContDiffAt ℝ ∞ k (f (t, 0)) := hgt ▸ hg.to_localInverse hg'' (by simp)
  have hkl : ∀ᶠ z in 𝓝 (t - c, (0 : F)), k (g z) = z := hst.eventually_left_inverse
  have hkr : ∀ᶠ e in 𝓝 (f (t, 0)), g (k e) = e := hgt ▸ hst.eventually_right_inverse
  have hk0 : k (f (t, 0)) = (t - c, 0) := by rw [← hgt]; exact hkl.self_of_nhds
  have hσc : ContinuousAt (k ∘ f) (t, 0) := (hk.comp (t, 0) hf).continuousAt
  refine ⟨k ∘ f, hk.comp (t, 0) hf, ?_, ?_⟩
  · have hσt : Tendsto (k ∘ f) (𝓝 (t, 0)) (𝓝 (t - c, 0)) := by
      have := hσc.tendsto; rwa [Function.comp_apply, hk0] at this
    have hsrc := (chartAt E q).open_source.mem_nhds (mem_chart_source E q)
    have h1 : ∀ᶠ y in 𝓝 (t, (0 : F)), φ.lift y ∈ (chartAt E q).source :=
      hφs.continuousAt.eventually hsrc
    have h2 : ∀ᶠ z in 𝓝 (t - c, (0 : F)), ψ.lift z ∈ (chartAt E q).source :=
      hψs.continuousAt.eventually (by rw [hqψ]; exact hsrc)
    filter_upwards [h1, hσt.eventually h2, hf.continuousAt.eventually hkr,
      hσt.eventually (ψ.isOpen_dom.mem_nhds (ψ.axis_mem (t - c)))] with y a1 a2 a3 a4
    refine ⟨a4, ?_⟩
    refine (extChartAt 𝓘(ℝ, E) q).injOn (by rwa [extChartAt_source]) (by rwa [extChartAt_source]) a3
  · have h1 : Tendsto (fun s : ℝ => (s - c, (0 : F))) (𝓝 t) (𝓝 (t - c, 0)) := by
      have : Continuous fun s : ℝ => (s - c, (0 : F)) := by fun_prop
      exact this.tendsto t
    filter_upwards [h1.eventually hkl] with s hs
    change k (extChartAt 𝓘(ℝ, E) q (φ.lift (s, 0))) = _
    rw [← h.lift s]; exact hs

/-- **`U'(t) + U(t) B^φ(t) = B^ψ(t - c) U(t)`**: the differentiated form of the relation
`Tσ ∘ (Tφ R) = (Tψ R) ∘ σ`. -/
theorem hasDerivAt_transU (h : IsPhase φ ψ c) (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (t : ℝ) :
    HasDerivAt (transU φ ψ c) ((ψ.B τ ((t - c : ℝ) : S¹)).comp (transU φ ψ c t) -
      (transU φ ψ c t).comp (φ.B τ (t : S¹))) t := by
  obtain ⟨σ, hσ, hσl, hσa⟩ := exists_transition h t
  have hσa0 : σ (t, 0) = (t - c, 0) := hσa.self_of_nhds
  have hev : ∀ᶠ y in 𝓝 (t, (0 : F)), HasFDerivAt σ (fderiv ℝ σ y) y := by
    filter_upwards [(hσ.of_le (m := 1) (by norm_cast)).eventually (by simp)] with y hy
    exact (hy.differentiableAt (by simp)).hasFDerivAt
  -- `Tφ⁻¹ = Tψ⁻¹ ∘ Dσ`
  have hD : ∀ᶠ y in 𝓝 (t, (0 : F)), ∀ v, ψ.D (σ y) (fderiv ℝ σ y v) = φ.D y v := by
    filter_upwards [hσl.eventually_nhds, hev, φ.isOpen_dom.mem_nhds (φ.axis_mem t)] with y a1 a2 a3 v
    have h1 := HasMFDerivAt.comp y (ψ.hasMFDerivAt a1.self_of_nhds.1) a2.hasMFDerivAt
    have h2 : ψ.lift ∘ σ =ᶠ[𝓝 y] φ.lift := a1.mono fun z hz => hz.2
    have h3 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq h2.symm) (φ.hasMFDerivAt a3)
    exact congrArg (fun L : ℝ × F →L[ℝ] E => L v) h3
  -- the fields are related
  have hS : ∀ᶠ y in 𝓝 (t, (0 : F)), fderiv ℝ σ y (φ.field τ y) = ψ.field τ (σ y) := by
    filter_upwards [hσl, hD, φ.isOpen_dom.mem_nhds (φ.axis_mem t)] with y a1 a2 a3
    refine (ψ.bij _ a1.1).1 ?_
    refine (a2 _).trans ((φ.D_field τ a3).trans (Eq.trans ?_ (ψ.D_field τ a1.1).symm))
    rw [a1.2]
  -- the second derivative
  have h2 : HasFDerivAt (fderiv ℝ σ) (fderiv ℝ (fderiv ℝ σ) (t, 0)) (t, 0) :=
    ((hσ.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  set D2 := fderiv ℝ (fderiv ℝ σ) (t, 0) with hD2
  have hsymm : ∀ v w, D2 v w = D2 w v := second_derivative_symmetric_of_eventually_of_real hev h2
  -- differentiate the relation of the fields
  have h3 := h2.clm_apply (φ.hasFDerivAt_field τ t)
  have h4 : HasFDerivAt (ψ.field τ) (ψ.Bhat τ (t - c)) (σ (t, 0)) := by
    rw [hσa0]; exact ψ.hasFDerivAt_field τ (t - c)
  have h5 := h4.comp (t, (0 : F)) hev.self_of_nhds
  have h6 := h3.unique (h5.congr_of_eventuallyEq hS)
  -- along the axis `Dσ(s, 0)(0, v) = (0, U(s) v)`
  have hax : Tendsto (fun s : ℝ => (s, (0 : F))) (𝓝 t) (𝓝 (t, 0)) := by
    have : Continuous fun s : ℝ => (s, (0 : F)) := by fun_prop
    exact this.tendsto t
  have hU : ∀ᶠ s in 𝓝 t, ∀ v : F, fderiv ℝ σ (s, 0) (0, v) = (0, transU φ ψ c s v) := by
    filter_upwards [hax.eventually hD, hσa] with s a1 a2 v
    refine (ψ.bij _ (ψ.axis_mem (s - c))).1 ?_
    have a3 := a1 (0, v)
    rw [a2] at a3
    exact a3.trans (D_transU h hγ hτ s v).symm
  have h7 : HasDerivAt (fun s : ℝ => fderiv ℝ σ (s, 0)) (D2 (1, 0)) t :=
    h2.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : F)))
  have h8 : HasDerivAt (fun s : ℝ => (ContinuousLinearMap.snd ℝ ℝ F).comp
      ((fderiv ℝ σ (s, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)))
      ((ContinuousLinearMap.snd ℝ ℝ F).comp ((D2 (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F))) t := by
    have h9 := (hasDerivAt_const t (ContinuousLinearMap.snd ℝ ℝ F)).clm_comp
      (h7.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ F)))
    refine h9.congr_deriv ?_
    ext v; simp
  have h9 : (fun s : ℝ => (ContinuousLinearMap.snd ℝ ℝ F).comp
      ((fderiv ℝ σ (s, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F))) =ᶠ[𝓝 t] transU φ ψ c := by
    filter_upwards [hU] with s hs
    refine ContinuousLinearMap.ext fun v => ?_
    have := congrArg Prod.snd (hs v)
    exact this
  refine (h8.congr_of_eventuallyEq h9.symm).congr_deriv (ContinuousLinearMap.ext fun v => ?_)
  -- compare the values at `(0, v)`
  have h10 := congrArg (fun L : ℝ × F →L[ℝ] ℝ × F => L (0, v)) h6
  have h11 : fderiv ℝ σ (t, 0) (φ.Bhat τ t (0, v)) + D2 (0, v) (φ.field τ (t, 0)) =
      ψ.Bhat τ (t - c) (fderiv ℝ σ (t, 0) (0, v)) := h10
  rw [Bhat_apply hγ hτ, hU.self_of_nhds, hU.self_of_nhds, field_axis hγ, hsymm,
    Bhat_apply (h.solves hγ) hτ] at h11
  have h12 := congrArg Prod.snd h11
  change transU φ ψ c t (φ.B τ (t : S¹) v) + (D2 (1, 0) (0, v)).2 =
    ψ.B τ ((t - c : ℝ) : S¹) (transU φ ψ c t v) at h12
  change (D2 (1, 0) (0, v)).2 = ψ.B τ ((t - c : ℝ) : S¹) (transU φ ψ c t v) -
    transU φ ψ c t (φ.B τ (t : S¹) v)
  rw [← h12]; abel

/-- **The unitary loop `U_{(φ,ψ)}`.** -/
def transLoop (h : IsPhase φ ψ c) (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) : UnitaryLoop J₀ where
  U := loopLift (transU φ ψ c) (fun t => transU_add_one t)
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_transU h hγ hτ t).continuousAt)
  complex x v := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact transU_complex h hγ hτ t v
  isom x u v := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact transU_isom h hγ hτ t u v

theorem transLoop_coe (h : IsPhase φ ψ c) (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (t : ℝ) :
    (transLoop h hγ hτ).U (t : S¹) = transU φ ψ c t := rfl

end SpecialCoord

end SFT

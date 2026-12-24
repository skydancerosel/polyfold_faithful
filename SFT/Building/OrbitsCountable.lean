import SFT.Building.EndClass
import SFT.SmoothFlow

/-!
# Countability of the set of periodic orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3 and 18: the periodic orbits
of a non-degenerate stable Hamiltonian structure are the labels of the punctures of a stable building; the space of
buildings has countably many types of labels.

* `eq_of_common_point`: two orbits with a common point and the same period are equal.
* **`IsReebOrbit.isolated`**: **a non-degenerate orbit is isolated**: if `γ` is a parametrization of the non-degenerate orbit
  `P`, then every periodic orbit `P'` with a parametrization `γ'` for which `(γ'(0), T')` is near `(γ(0), T)` is `P`.
* **`countable_orbits`**: if all periodic orbits are non-degenerate and the topology of `Q` has a countable base, the set of
  periodic orbits is countable.  `Q` need not be compact, and the flow of the Reeb field need not be complete.

The proof of the second statement: with a linear form `ℓ` that is `λ` at `q = γ(0)`, read in the chart at `q`, the map
`(s, p) ↦ (φ_s(p) - p, ℓ(p))` has an injective derivative at `(T, q)`, since `Tφ_T - 1` is injective on `ξ_q`.  So it is
injective near `(T, q)`, and a trajectory near `q` can be moved by a small time to the set `ℓ = ℓ(q)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module
open scoped Manifold ContDiff

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {P P' : PeriodicOrbit E Q}

/-! ## 1. Orbits with a common point -/

/-- The trajectory `t ↦ γ(t k/T)` of a periodic orbit. -/
def PeriodicOrbit.traj (P : PeriodicOrbit E Q) (γ : S¹ → Q) (t : ℝ) : Q := γ ((t / P.minPeriod : ℝ) : S¹)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] in
theorem PeriodicOrbit.traj_zero (P : PeriodicOrbit E Q) (γ : S¹ → Q) : P.traj γ 0 = γ 0 := by
  rw [traj, zero_div, AddCircle.coe_zero]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] in
theorem PeriodicOrbit.traj_add_T (P : PeriodicOrbit E Q) (γ : S¹ → Q) (t : ℝ) : P.traj γ (t + P.T) = P.traj γ t := by
  have h : (t + P.T) / P.minPeriod = t / P.minPeriod + P.k := by
    rw [add_div, ← P.k_mul_minPeriod, mul_div_cancel_right₀ _ P.minPeriod_pos.ne']
  rw [traj, traj, h, AddCircle.coe_add]
  have h2 : ((P.k : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨P.k, by simp⟩
  rw [h2, add_zero]

omit [T2Space Q] in
theorem IsReebOrbit.traj (h : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) :
    IsCurveOn H.reeb (P.traj γ.1) univ := (h γ hγ).curve P.minPeriod_pos

/-- **Two periodic orbits with a common point and the same period are equal.** -/
theorem eq_of_common_point (h : IsReebOrbit H P) (h' : IsReebOrbit H P') {γ γ' : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    (hγ' : γ' ∈ P'.reps) {σ : ℝ} (hσ : P'.traj γ'.1 σ = γ.1 0) (hT : P'.T = P.T) : P' = P := by
  have hX := H.isSmoothField_reeb
  have h1 : ∀ t : ℝ, P.traj γ.1 t = P'.traj γ'.1 (σ + t) := fun t => by
    have a1 := fl_curve hX (h.traj hγ) 0 t
    have a2 := fl_curve hX (h'.traj hγ') σ t
    rw [P.traj_zero, zero_add] at a1
    rw [hσ] at a2
    exact a1.symm.trans a2
  obtain ⟨γ₁, hγ₁, hr⟩ : ∃ γ₁ : EmbeddedLoop E Q, γ₁ ∈ P'.reps ∧
      ∀ t : S¹, γ₁.1 t = γ'.1 (t + ((σ / P'.minPeriod : ℝ) : S¹)) :=
    ⟨loopRot γ' ((σ / P'.minPeriod : ℝ) : S¹), loopRot_mem hγ' _, fun t => loopRot_apply _ _ _⟩
  have h2 := NodedSurface.loop_eq_of_cover P.one_le P'.one_le (γ := γ) (γ' := γ₁) fun t => by
    have a1 := h1 (P.T * t)
    have hp := P.minPeriod_pos.ne'
    have hp' := P'.minPeriod_pos.ne'
    have e1 : P.T * t / P.minPeriod = P.k * t := by
      rw [← P.k_mul_minPeriod]; field_simp
    have e2 : (σ + P.T * t) / P'.minPeriod = P'.k * t + σ / P'.minPeriod := by
      rw [← hT, ← P'.k_mul_minPeriod]; field_simp; ring
    rw [PeriodicOrbit.traj, PeriodicOrbit.traj, e1, e2, AddCircle.coe_add] at a1
    rw [a1, hr]
  obtain ⟨hk, rfl⟩ := h2
  obtain ⟨cls, T, k, _, _⟩ := P
  obtain ⟨cls', T', k', _, _⟩ := P'
  obtain rfl : cls = cls' := (show ⟦γ⟧ = cls from hγ).symm.trans hγ₁
  obtain rfl : T' = T := hT
  obtain rfl : k = k' := hk
  rfl

/-! ## 2. The derivative of the return map -/

omit [FiniteDimensional ℝ E] [T2Space Q] in
theorem coframeAt_center (q : Q) : coframeAt (E := E) q q = ContinuousLinearMap.id ℝ E := by
  ext v
  exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source q)

/-- The flow in the chart at `q`. -/
def flChart (H : StableHamiltonian E Q n) (q : Q) (z : ℝ × E) : E :=
  extChartAt 𝓘(ℝ, E) q (fl H.reeb (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2))

variable {c : ℝ → Q}

theorem contDiffAt_flChart (hc : IsCurveOn H.reeb c univ) {T : ℝ} (hT : c T ∈ (chartAt E (c 0)).source) :
    ContDiffAt ℝ ∞ (flChart H (c 0)) (T, extChartAt 𝓘(ℝ, E) (c 0) (c 0)) := by
  have h1 := (fl_good H.isSmoothField_reeb hc T).self_of_nhds.2
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) (c 0)).symm (extChartAt 𝓘(ℝ, E) (c 0) (c 0)) :=
    (contMDiffOn_extChartAt_symm (c 0)).contMDiffAt ((isOpen_extChartAt_target (c 0)).mem_nhds (mem_extChartAt_target (c 0)))
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × E => (z.1, (extChartAt 𝓘(ℝ, E) (c 0)).symm z.2)) (T, extChartAt 𝓘(ℝ, E) (c 0) (c 0)) :=
    (contMDiffAt_iff_contDiffAt.2 contDiffAt_fst).prodMk
      (ContMDiffAt.comp (T, extChartAt 𝓘(ℝ, E) (c 0) (c 0)) h2 (contMDiffAt_iff_contDiffAt.2 contDiffAt_snd))
  have e : ((extChartAt 𝓘(ℝ, E) (c 0)).symm (extChartAt 𝓘(ℝ, E) (c 0) (c 0))) = c 0 := extChartAt_to_inv (c 0)
  have h4 : fl H.reeb (T, c 0) = c T := by rw [fl_curve H.isSmoothField_reeb hc, zero_add]
  have h5 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) (c 0)) (fl H.reeb (T, c 0)) := by
    rw [h4]
    exact contMDiffAt_extChartAt' hT
  have h6 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (flChart H (c 0)) (T, extChartAt 𝓘(ℝ, E) (c 0) (c 0)) := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (T, extChartAt 𝓘(ℝ, E) (c 0) (c 0))
      (g := fun y : ℝ × Q => extChartAt 𝓘(ℝ, E) (c 0) (fl H.reeb y)) ?_ h3
    simp only [e]
    exact ContMDiffAt.comp (T, c 0) h5 h1
  exact contMDiffAt_iff_contDiffAt.1 h6

/-- The derivative of the flow in time, in the chart. -/
theorem fderiv_flChart_time (hc : IsCurveOn H.reeb c univ) {T : ℝ} (hT : c T = c 0) :
    fderiv ℝ (flChart H (c 0)) (T, extChartAt 𝓘(ℝ, E) (c 0) (c 0)) (1, 0) = H.reeb (c 0) := by
  have h0 : c T ∈ (chartAt E (c 0)).source := by rw [hT]; exact mem_chart_source E _
  have h1 := ((contDiffAt_flChart hc h0).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s, extChartAt 𝓘(ℝ, E) (c 0) (c 0))) ((1 : ℝ), (0 : E)) T :=
    (hasDerivAt_id T).prodMk (hasDerivAt_const T _)
  have h3 := h1.comp_hasDerivAt T h2
  have h4 := IsCurveOn.hasDerivAt_chart hc (t := T) univ_mem (q := c 0) h0
  have e : flChart H (c 0) ∘ (fun s : ℝ => (s, extChartAt 𝓘(ℝ, E) (c 0) (c 0))) =
      fun s => extChartAt 𝓘(ℝ, E) (c 0) (c s) := funext fun s => by
    rw [comp_apply, flChart, extChartAt_to_inv, fl_curve H.isSmoothField_reeb hc, zero_add]
  rw [e] at h3
  have h5 := h3.unique h4
  rw [h5, fieldChart_at H.reeb h0, hT, coframeAt_center]
  rfl

/-- The derivative of the flow in the initial value, in the chart, is the one of `φ_T`. -/
theorem fderiv_flChart_space (hc : IsCurveOn H.reeb c univ) {T : ℝ} (hT0 : 0 ≤ T) (hT : c T = c 0) {A : E →L[ℝ] E}
    (hA : FlowGerm H T (c 0) (c 0) A) (v : E) :
    fderiv ℝ (flChart H (c 0)) (T, extChartAt 𝓘(ℝ, E) (c 0) (c 0)) (0, v) = A v := by
  have hX := H.isSmoothField_reeb
  have h0 : c T ∈ (chartAt E (c 0)).source := by rw [hT]; exact mem_chart_source E _
  have h1 := ((contDiffAt_flChart hc h0).differentiableAt (by simp)).hasFDerivAt
  set y₀ := extChartAt 𝓘(ℝ, E) (c 0) (c 0) with hy₀
  have h2 : HasFDerivAt (fun y : E => (T, y)) (ContinuousLinearMap.inr ℝ ℝ E) y₀ := hasFDerivAt_prodMk_right T y₀
  have h3 := h1.comp y₀ h2
  have e0 : (extChartAt 𝓘(ℝ, E) (c 0)).symm y₀ = c 0 := extChartAt_to_inv (c 0)
  -- the same map, by `flowMap`
  have a1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (c 0)).symm y₀ (frameAt (E := E) (c 0) (c 0)) :=
    hasMFDerivAt_chart_symm (mem_chart_source E _)
  have a2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (flowMap H.reeb T) ((extChartAt 𝓘(ℝ, E) (c 0)).symm y₀) A := by
    rw [e0]; exact hA.deriv
  have a3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (c 0))
      (flowMap H.reeb T ((extChartAt 𝓘(ℝ, E) (c 0)).symm y₀)) (coframeAt (E := E) (c 0) (c 0)) := by
    rw [e0, hA.map]; exact hasMFDerivAt_chart (mem_chart_source E _)
  have a4 := (a3.comp _ a2).comp _ a1
  have e1 : (fun y : E => flChart H (c 0) (T, y)) =ᶠ[𝓝 y₀]
      (extChartAt 𝓘(ℝ, E) (c 0) ∘ flowMap H.reeb T) ∘ (extChartAt 𝓘(ℝ, E) (c 0)).symm := by
    have b1 : Tendsto (extChartAt 𝓘(ℝ, E) (c 0)).symm (𝓝 y₀) (𝓝 (c 0)) := by
      have := a1.continuousAt.tendsto; rwa [e0] at this
    filter_upwards [b1.eventually hA.traj] with y hy
    obtain ⟨d, ε, hε, d0, d1, hd⟩ := hy
    have : Joins H.reeb T ((extChartAt 𝓘(ℝ, E) (c 0)).symm y) (flowMap H.reeb T ((extChartAt 𝓘(ℝ, E) (c 0)).symm y)) :=
      ⟨d, -ε, T + ε, by linarith, by linarith, ⟨by linarith, by linarith⟩, hd, d0, d1⟩
    rw [flChart, comp_apply, comp_apply, this.fl_eq hX]
  have h4 := (a4.congr_of_eventuallyEq e1).hasFDerivAt
  have h5 := congrArg (fun L : E →L[ℝ] E => L v) (h3.unique h4)
  have h6 : (coframeAt (E := E) (c 0) (c 0)) (A (frameAt (E := E) (c 0) (c 0) v)) = A v := by
    have b := coframeAt_frameAt (E := E) (mem_chart_source E (c 0)) v
    rw [coframeAt_center] at b ⊢
    exact congrArg A b
  exact h5.trans h6

/-! ## 3. Non-degenerate orbits are isolated -/

omit [T2Space Q] in
/-- `Tφ_T - 1` is injective on `ξ`, for a non-degenerate orbit. -/
theorem eq_zero_of_isNondegenerate (hN : P.IsNondegenerate H) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    {A : E →L[ℝ] E} (hA : FlowGerm H P.T (γ.1 0) (γ.1 0) A) {v : E} (hv : v ∈ H.xi (γ.1 0)) (hAv : A v = v) : v = 0 := by
  by_contra h0
  refine hN γ hγ 0 ?_
  rw [linReturn_eq hA, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (⟨v, hv⟩ : H.xi (γ.1 0))) ⟨?_, fun h => h0 (congrArg Subtype.val h)⟩
  rw [Module.End.mem_eigenspace_iff, one_smul]
  exact Subtype.ext ((xiMap_apply hA.preserves _).trans hAv)

/-- **A non-degenerate periodic orbit is isolated**: every periodic orbit which passes near `γ(0)` and has a period near `T` is
the given one. -/
theorem IsReebOrbit.isolated (h : IsReebOrbit H P) (hN : P.IsNondegenerate H) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) :
    ∀ᶠ z in 𝓝 (γ.1 0, P.T), ∀ P' : PeriodicOrbit E Q, IsReebOrbit H P' → ∀ γ' ∈ P'.reps, γ'.1 0 = z.1 → P'.T = z.2 →
      P' = P := by
  have hX := H.isSmoothField_reeb
  set c : ℝ → Q := P.traj γ.1 with hcdef
  have hc : IsCurveOn H.reeb c univ := h.traj hγ
  have hc0 : c 0 = γ.1 0 := P.traj_zero _
  have hcT : c P.T = c 0 := by have := P.traj_add_T γ.1 0; rwa [zero_add] at this
  rw [← hc0]
  obtain ⟨A, hA⟩ := h.exists_germ hγ 0
  have hA' : FlowGerm H P.T (c 0) (c 0) A := by rw [hc0]; exact hA
  set χ := extChartAt 𝓘(ℝ, E) (c 0)
  set y₀ := χ (c 0) with hy₀
  set ℓ : E →L[ℝ] ℝ := oneL E (H.lam (c 0)) with hℓ
  have hℓR : ℓ (H.reeb (c 0)) = 1 := by rw [hℓ, oneL_apply, H.lam_reeb]
  have hs0 : c 0 ∈ (chartAt E (c 0)).source := mem_chart_source E _
  -- the map with an injective derivative
  let G : ℝ × E → E × ℝ := fun z => (flChart H (c 0) z - z.2, ℓ z.2)
  have hF := contDiffAt_flChart hc (T := P.T) (by rw [hcT]; exact hs0)
  have hG : ContDiffAt ℝ ∞ G (P.T, y₀) := (hF.sub contDiffAt_snd).prodMk (ℓ.contDiff.contDiffAt.comp _ contDiffAt_snd)
  have hGs := hG.hasStrictFDerivAt (by simp)
  set L := fderiv ℝ G (P.T, y₀) with hLdef
  have hL : ∀ (τ : ℝ) (v : E), L (τ, v) = (τ • H.reeb (c 0) + A v - v, ℓ v) := fun τ v => by
    have a1 : HasFDerivAt G (((fderiv ℝ (flChart H (c 0)) (P.T, y₀)) - ContinuousLinearMap.snd ℝ ℝ E).prod
        (ℓ.comp (ContinuousLinearMap.snd ℝ ℝ E))) (P.T, y₀) :=
      ((hF.differentiableAt (by simp)).hasFDerivAt.sub hasFDerivAt_snd).prodMk
        (ℓ.hasFDerivAt.comp _ hasFDerivAt_snd)
    rw [hLdef, a1.fderiv]
    have a2 : ((τ, v) : ℝ × E) = τ • ((1 : ℝ), (0 : E)) + ((0 : ℝ), v) := by simp
    have a3 : fderiv ℝ (flChart H (c 0)) (P.T, y₀) (τ, v) = τ • H.reeb (c 0) + A v := by
      rw [a2, map_add, map_smul, fderiv_flChart_time hc hcT, fderiv_flChart_space hc P.T_pos.le hcT hA']
    exact Prod.ext (congrArg (· - v) a3) rfl
  have hLi : Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨τ, v⟩ hz
    rw [hL] at hz
    have b1 : τ • H.reeb (c 0) + A v - v = 0 := congrArg Prod.fst hz
    have b2 : ℓ v = 0 := congrArg Prod.snd hz
    have b3 : ℓ (A v) = ℓ v := by rw [hℓ, oneL_apply, oneL_apply]; exact hA'.preserves.lam v
    have b4 : τ = 0 := by
      have := congrArg ℓ b1
      rwa [map_sub, map_add, map_smul, hℓR, b3, b2, map_zero, smul_eq_mul, mul_one, add_zero, sub_zero] at this
    rw [b4, zero_smul, zero_add, sub_eq_zero] at b1
    have b5 : v = 0 := by
      refine eq_zero_of_isNondegenerate hN hγ hA (v := v) ?_ b1
      rw [← hc0, H.mem_xi, ← oneL_apply]; exact b2
    rw [b4, b5]; rfl
  have hdim : finrank ℝ (ℝ × E) = finrank ℝ (E × ℝ) := by rw [finrank_prod, finrank_prod, add_comm]
  let e : (ℝ × E) ≃L[ℝ] (E × ℝ) := (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hLi hdim).toContinuousLinearEquiv
  have heL : (e : ℝ × E →L[ℝ] E × ℝ) = L := ContinuousLinearMap.ext fun _ => rfl
  have hGs' : HasStrictFDerivAt G (e : ℝ × E →L[ℝ] E × ℝ) (P.T, y₀) := by rw [heL]; exact hGs
  set Θ := hGs'.toOpenPartialHomeomorph G
  have hΘ : ∀ᶠ z in 𝓝 (P.T, y₀), z ∈ Θ.source :=
    Θ.open_source.mem_nhds hGs'.mem_toOpenPartialHomeomorph_source
  have hΘinj : ∀ z ∈ Θ.source, ∀ z' ∈ Θ.source, G z = G z' → z = z' := fun z hz z' hz' h => Θ.injOn hz hz' h
  -- the flow for small times
  obtain ⟨δ, hδ, hloc⟩ := exists_flGood hX (c 0)
  have hfl0 : fl H.reeb (0, c 0) = c 0 := by rw [fl_curve hX hc, zero_add]
  have hnear : ∀ᶠ w : (ℝ × Q) × ℝ in 𝓝 ((0, c 0), P.T), fl H.reeb w.1 ∈ (chartAt E (c 0)).source ∧
      (w.2, χ (fl H.reeb w.1)) ∈ Θ.source := by
    have c1 : ContinuousAt (fun w : (ℝ × Q) × ℝ => fl H.reeb w.1) ((0, c 0), P.T) :=
      ContinuousAt.comp (f := Prod.fst) (g := fl H.reeb) (fl_good hX hc 0).self_of_nhds.2.continuousAt continuousAt_fst
    have c2 : ContinuousAt (fun w : (ℝ × Q) × ℝ => (w.2, χ (fl H.reeb w.1))) ((0, c 0), P.T) := by
      refine continuousAt_snd.prodMk (ContinuousAt.comp (g := χ) ?_ c1)
      rw [hfl0]; exact continuousAt_extChartAt (c 0)
    have c1' := c1.tendsto
    have c2' := c2.tendsto
    simp only [hfl0] at c1' c2'
    exact (c1'.eventually ((chartAt E (c 0)).open_source.mem_nhds hs0)).and (c2'.eventually hΘ)
  rw [nhds_prod_eq] at hnear
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := Filter.mem_prod_iff.1 hnear
  rw [nhds_prod_eq] at hU₁
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := Filter.mem_prod_iff.1 hU₁
  obtain ⟨η₀, hη₀, hηV⟩ := Metric.mem_nhds_iff.1 hV₁
  -- the function `s ↦ ℓ(φ_s(c 0))` has derivative `1` at `0`
  have hder : HasDerivAt (fun s : ℝ => ℓ (χ (c s))) 1 0 := by
    have d1 := IsCurveOn.hasDerivAt_chart hc (t := 0) univ_mem (q := c 0) hs0
    have d2 := ℓ.hasFDerivAt.comp_hasDerivAt 0 d1
    rw [fieldChart_at H.reeb hs0, coframeAt_center] at d2
    exact d2.congr_deriv hℓR
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, ℓ y₀ < ℓ (χ (c s)) := by
    have := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds one_pos)
    filter_upwards [this.filter_mono (nhdsWithin_mono 0 fun x hx => ne_of_gt hx), self_mem_nhdsWithin] with s hs hs0'
    rw [slope_def_field, sub_zero] at hs
    exact sub_pos.1 ((div_pos_iff_of_pos_right hs0').1 hs)
  have hneg : ∀ᶠ s : ℝ in 𝓝[<] 0, ℓ (χ (c s)) < ℓ y₀ := by
    have := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds one_pos)
    filter_upwards [this.filter_mono (nhdsWithin_mono 0 fun x hx => ne_of_lt hx), self_mem_nhdsWithin] with s hs hs0'
    rw [slope_def_field, sub_zero] at hs
    by_contra hcon
    exact absurd hs (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (not_lt.1 hcon)) (le_of_lt hs0')))
  have hη : 0 < min η₀ δ := lt_min hη₀ hδ
  obtain ⟨s₁, hs₁, hs₁'⟩ := (hpos.and (Ioo_mem_nhdsGT hη)).exists
  obtain ⟨s₂, hs₂, hs₂'⟩ := (hneg.and (Ioo_mem_nhdsLT (neg_lt_zero.2 hη))).exists
  have hcont : ∀ s : ℝ, |s| < min η₀ δ → ContinuousAt (fun p : Q => ℓ (χ (fl H.reeb (s, p)))) (c 0) := fun s hs => by
    have d0 : fl H.reeb (s, c 0) ∈ (chartAt E (c 0)).source :=
      (hU (mk_mem_prod (hV (mk_mem_prod (hηV (by simpa using hs.trans_le (min_le_left _ _))) (mem_of_mem_nhds hV₂)))
        (mem_of_mem_nhds hU₂))).1
    have d1 : ContinuousAt (fun p : Q => fl H.reeb (s, p)) (c 0) :=
      ContinuousAt.comp (f := fun p : Q => (s, p)) (g := fl H.reeb)
        (hloc.self_of_nhds s (hs.trans_le (min_le_right _ _))).self_of_nhds.2.continuousAt (by fun_prop)
    have d2 : ContinuousAt χ (fl H.reeb (s, c 0)) := continuousAt_extChartAt' (by rwa [extChartAt_source])
    exact ℓ.continuous.continuousAt.comp (ContinuousAt.comp (g := χ) d2 d1)
  have e₁ : ∀ᶠ p in 𝓝 (c 0), ℓ y₀ < ℓ (χ (fl H.reeb (s₁, p))) :=
    (hcont s₁ (by rw [abs_of_pos hs₁'.1]; exact hs₁'.2)).eventually_const_lt (by
      change ℓ y₀ < ℓ (χ (fl H.reeb (s₁, c 0)))
      rw [fl_curve hX hc, zero_add]; exact hs₁)
  have e₂ : ∀ᶠ p in 𝓝 (c 0), ℓ (χ (fl H.reeb (s₂, p))) < ℓ y₀ :=
    (hcont s₂ (by rw [abs_of_neg hs₂'.2]; linarith [hs₂'.1])).eventually_lt_const (by
      change ℓ (χ (fl H.reeb (s₂, c 0))) < ℓ y₀
      rw [fl_curve hX hc, zero_add]; exact hs₂)
  have f₁ : ∀ᶠ z in 𝓝 (c 0, P.T), (z.1 ∈ V₂ ∧ ℓ y₀ < ℓ (χ (fl H.reeb (s₁, z.1))) ∧
      ℓ (χ (fl H.reeb (s₂, z.1))) < ℓ y₀) ∧ z.2 ∈ U₂ := by
    rw [nhds_prod_eq]
    exact (Filter.Eventually.and hV₂ (e₁.and e₂)).prod_mk hU₂
  filter_upwards [f₁] with z hz P' hP' γ' hγ' hz1 hz2
  obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hz
  set c' : ℝ → Q := P'.traj γ'.1
  have hc' : IsCurveOn H.reeb c' univ := hP'.traj hγ'
  have hc'0 : c' 0 = z.1 := (P'.traj_zero _).trans hz1
  have hfl : ∀ s, fl H.reeb (s, z.1) = c' s := fun s => by rw [← hc'0, fl_curve hX hc', zero_add]
  rw [hfl] at g2 g3
  have hin : ∀ s ∈ Icc s₂ s₁, c' s ∈ (chartAt E (c 0)).source ∧ (z.2, χ (c' s)) ∈ Θ.source := fun s hs => by
    rw [← hfl]
    have h1 : |s| < η₀ := abs_lt.2 ⟨by linarith [hs.1, hs₂'.1, min_le_left η₀ δ], by linarith [hs.2, hs₁'.2, min_le_left η₀ δ]⟩
    exact hU (mk_mem_prod (hV (mk_mem_prod (hηV (by simpa using h1)) g1)) g4)
  have hcc : ContinuousOn (fun s => ℓ (χ (c' s))) (Icc s₂ s₁) := fun s hs => by
    have d2 : ContinuousAt χ (c' s) := continuousAt_extChartAt' (by rw [extChartAt_source]; exact (hin s hs).1)
    exact (ℓ.continuous.continuousAt.comp (ContinuousAt.comp (g := χ) d2
      (hc'.continuousOn.continuousAt univ_mem))).continuousWithinAt
  obtain ⟨σ, hσ, hσ0⟩ := intermediate_value_Icc (hs₂'.2.trans hs₁'.1).le hcc ⟨g3.le, g2.le⟩
  have hret : fl H.reeb (z.2, c' σ) = c' σ := by
    rw [fl_curve hX hc', ← hz2]; exact P'.traj_add_T _ _
  have hsrc : c' σ ∈ χ.source := by rw [extChartAt_source]; exact (hin σ hσ).1
  have key := hΘinj _ (hin σ hσ).2 _ hΘ.self_of_nhds (by
    refine Prod.ext ?_ hσ0
    change χ (fl H.reeb (z.2, χ.symm (χ (c' σ)))) - χ (c' σ) = χ (fl H.reeb (P.T, χ.symm (χ (c 0)))) - χ (c 0)
    rw [χ.left_inv hsrc, hret, χ.left_inv (mem_extChartAt_source _), fl_curve hX hc, zero_add, hcT, sub_self, sub_self])
  have k1 : z.2 = P.T := congrArg Prod.fst key
  have k2 : c' σ = c 0 := χ.injOn hsrc (mem_extChartAt_source _) (congrArg Prod.snd key)
  exact eq_of_common_point h hP' hγ hγ' (k2.trans hc0) (hz2.trans k1)

/-! ## 4. Countability -/

/-- **The set of periodic orbits of a non-degenerate stable Hamiltonian structure is countable.** -/
theorem countable_orbits [SecondCountableTopology Q] (hN : H.IsNondegenerate) : Countable (orbits H) := by
  choose γ hγ using fun P : orbits H => P.1.reps_nonempty
  let F : orbits H → Q × ℝ := fun P => ((γ P).1 0, P.1.T)
  have key : ∀ P : orbits H, ∀ᶠ z in 𝓝 (F P), ∀ P' : orbits H, F P' = z → P' = P := fun P => by
    filter_upwards [IsReebOrbit.isolated P.2 (hN P.1 P.2) (hγ P)] with z hz P' hP'
    exact Subtype.ext (hz P'.1 P'.2 _ (hγ P') (congrArg Prod.fst hP') (congrArg Prod.snd hP'))
  let _ : TopologicalSpace (orbits H) := TopologicalSpace.induced F inferInstance
  have hF : IsInducing F := ⟨rfl⟩
  have : SecondCountableTopology (orbits H) := hF.secondCountableTopology
  have : DiscreteTopology (orbits H) := by
    rw [discreteTopology_iff_singleton_mem_nhds]
    intro P
    rw [hF.nhds_eq_comap]
    exact ⟨_, key P, fun P' hP' => hP' P' rfl⟩
  exact countable_of_Lindelof_of_discrete

/-- The set `P(Q, λ, ω) ∪ {∅}` of labels is countable. -/
theorem countable_orbitsStar [SecondCountableTopology Q] (hN : H.IsNondegenerate) : Countable (OrbitsStar H) := by
  have := countable_orbits hN
  infer_instance

end SFT

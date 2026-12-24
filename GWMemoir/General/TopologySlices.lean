import GWMemoir.General.GoodDataNear

/-!
# Good discs with prescribed slices and a prescribed deformation

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6, Lemma 3.7, Theorem 3.8,
used for Lemmas 3.32–3.34.

In Definition 3.6 (4) one chooses submanifolds `M_w` transversal to the image of `Tu`.  For countably many
families it is convenient to take them from a countable collection.  Here `M_w` is given near `w = u(z)`, `z ∈ Σ`,
by an equation `Λ_w(e_w(q)) = Λ_w(e_w(w))`, with a chart `e_w` of `Q` and a linear map `Λ_w : E → ℝ²`.

* `SliceChoice`: such equations; `exists_disjoint_charts_slices`: charts `ψ_w` as in Definition 3.6 (2) in which the
  equation is linear.
* **`exists_targetCharts_of_slices`**: Definition 3.6 (2), (4) with these submanifolds.
* `GoodDeformation.Contains`: a deformation contains a given family of complex structures.
* **`exists_goodDiscs_of_slices`**: Lemma 3.7 with prescribed slices and a prescribed deformation.
* **`exists_goodData_near_of_slices`**: Theorem 3.8 with prescribed slices and a prescribed deformation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m k : ℕ} {om : SymplecticForm E Q} {δ₀ : ℝ}

/-! ## 1. Charts in which the slices are linear -/

lemma univBall_apply_of_pos (c x : E) {r : ℝ} (hr : 0 < r) :
    OpenPartialHomeomorph.univBall c r x = c + (r * (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) • x := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  simp [OpenPartialHomeomorph.univUnitBall, OpenPartialHomeomorph.unitBallBall, smul_smul, add_comm]

/-- In the chart `ballChart e (e q) r` the equation `Λ(e(x)) = Λ(e(q))` is linear. -/
lemma ballChart_mem_ker_iff (e : OpenPartialHomeomorph Q E) (c : E) {r : ℝ} (hr : 0 < r) (Λ : E →L[ℝ] E2)
    {x : Q} (hx : x ∈ (ballChart e c r).source) :
    ballChart e c r x ∈ LinearMap.ker (Λ : E →ₗ[ℝ] E2) ↔ Λ (e x) = Λ c := by
  rw [ballChart_source e c hr] at hx
  have h1 : e x = OpenPartialHomeomorph.univBall c r (ballChart e c r x) := by
    have := (OpenPartialHomeomorph.univBall c r).right_inv (x := e x)
      (by rw [OpenPartialHomeomorph.univBall_target c hr]; exact hx.2)
    exact this.symm
  rw [h1, univBall_apply_of_pos _ _ hr, map_add, map_smul]
  have h2 : r * (Real.sqrt (1 + ‖ballChart e c r x‖ ^ 2))⁻¹ ≠ 0 :=
    mul_ne_zero hr.ne' (inv_ne_zero (Real.sqrt_ne_zero'.2 (by positivity)))
  constructor
  · intro h
    have h3 : Λ (ballChart e c r x) = 0 := h
    rw [h3, smul_zero, add_zero]
  · intro h
    exact (smul_eq_zero.1 (add_eq_left.1 h)).resolve_left h2

/-- **Charts as in Definition 3.6 (2) in which given equations are linear.** -/
theorem exists_disjoint_charts_slices [T2Space Q] (W : Finset Q) (e : Q → OpenPartialHomeomorph Q E)
    (he : ∀ w, e w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hw : ∀ w, w ∈ (e w).source) :
    ∃ ψ : Q → OpenPartialHomeomorph Q E,
      (∀ w ∈ W, ψ w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) ∧
      (∀ w ∈ W, w ∈ (ψ w).source ∧ ψ w w = 0) ∧ (∀ w ∈ W, (ψ w).target = univ) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (closure (ψ w).source) (closure (ψ w').source)) ∧
      ∀ w, (ψ w).source ⊆ (e w).source ∧ ∀ (Λ : E →L[ℝ] E2), ∀ x ∈ (ψ w).source,
        ψ w x ∈ LinearMap.ker (Λ : E →ₗ[ℝ] E2) ↔ Λ (e w x) = Λ (e w w) := by
  have : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace E Q
  obtain ⟨V, hV, hVd⟩ := W.finite_toSet.t2_separation
  have h : ∀ w : Q, ∃ r : ℝ, 0 < r ∧ ball (e w w) r ⊆ (e w).target ∧
      closure (ballChart (e w) (e w w) r).source ⊆ V w := by
    intro w
    obtain ⟨N', hN', hc, hsub⟩ := exists_mem_nhds_isClosed_subset ((hV w).2.mem_nhds (hV w).1)
    have h1 : (e w).target ∩ (e w).symm ⁻¹' N' ∈ 𝓝 (e w w) :=
      inter_mem ((e w).open_target.mem_nhds ((e w).map_source (hw w)))
        (((e w).continuousAt_symm ((e w).map_source (hw w))).preimage_mem_nhds
          (by rwa [(e w).left_inv (hw w)]))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨r, hr, hball.trans inter_subset_left, (closure_minimal ?_ hc).trans hsub⟩
    rw [ballChart_source _ _ hr]
    rintro x ⟨hx, hxr⟩
    have := (hball hxr).2
    rwa [mem_preimage, (e w).left_inv hx] at this
  choose r hr h1 h2 using h
  refine ⟨fun w => ballChart (e w) (e w w) (r w), fun w _ => ballChart_mem (he w) _ (hr w),
    fun w _ => ⟨?_, ballChart_center _ _ _⟩, fun w _ => ballChart_target _ _ (hr w) (h1 w),
    fun w hw w' hw' hne => (hVd hw hw' hne).mono (h2 w) (h2 w'), fun w => ⟨?_, fun Λ x hx =>
      ballChart_mem_ker_iff _ _ (hr w) Λ hx⟩⟩
  · rw [ballChart_source _ _ (hr w)]; exact ⟨hw w, mem_ball_self (hr w)⟩
  · rw [ballChart_source _ _ (hr w)]; exact inter_subset_left

/-! ## 2. The slices -/

/-- **Equations for the submanifolds `M_w`**, `w ∈ u(Σ)`: charts `e_w` of `Q` about `w` and linear maps
`Λ_w : E → ℝ²` such that `Λ_w ∘ Te_w ∘ T_z u` is injective for `z ∈ Σ` over `w`. -/
structure IsSliceChoice (α : StableMap om m k δ₀) (A : Set α.dom.S) (e : Q → OpenPartialHomeomorph Q E)
    (Λ : Q → E →L[ℝ] E2) : Prop where
  mem : ∀ w, e w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q
  source : ∀ w, w ∈ (e w).source
  inj : ∀ z ∈ A, Injective fun ξ : E2 =>
    Λ (α.u z) ((dAt (e (α.u z)) (α.u z) : E →L[ℝ] E) ((dAt α.u z : E2 →L[ℝ] E) ξ))

/-- The submanifolds `M_w`, `w ∈ u(Σ)`, of the target charts are given by the equations. -/
def TargetCharts.HasSlices {α : StableMap om m k δ₀} {A : Set α.dom.S} (T : TargetCharts α A)
    (e : Q → OpenPartialHomeomorph Q E) (Λ : Q → E →L[ℝ] E2) : Prop :=
  ∀ w ∈ α.u '' A, ∀ q ∈ (T.chart w).source, q ∈ T.slice w ↔ Λ w (e w q) = Λ w (e w w)

/-- **Definition 3.6 (2), (4) with prescribed submanifolds.** -/
theorem exists_targetCharts_of_slices {α : StableMap om m k δ₀} {A : Set α.dom.S}
    {e : Q → OpenPartialHomeomorph Q E} {Λ : Q → E →L[ℝ] E2} (s : IsSliceChoice α A e Λ)
    (ψ : Q → OpenPartialHomeomorph Q E)
    (hψ : ∀ w ∈ sliceValues α A, ψ w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧ w ∈ (ψ w).source ∧ ψ w w = 0 ∧
      (ψ w).target = univ)
    (hdisj : (sliceValues α A).PairwiseDisjoint fun w => closure (ψ w).source)
    (hs : ∀ w, (ψ w).source ⊆ (e w).source ∧ ∀ (Λ : E →L[ℝ] E2), ∀ x ∈ (ψ w).source,
      ψ w x ∈ LinearMap.ker (Λ : E →ₗ[ℝ] E2) ↔ Λ (e w x) = Λ (e w w)) :
    ∃ T : TargetCharts α A, T.chart = ψ ∧ T.HasSlices e Λ := by
  refine ⟨⟨ψ, fun w hw => isSmoothChart_of_mem_maximalAtlas (hψ w hw).1, fun w hw => (hψ w hw).2.1,
    fun w hw => (hψ w hw).2.2.1, fun w hw => (hψ w hw).2.2.2, hdisj,
    fun w => LinearMap.ker (Λ w : E →ₗ[ℝ] E2), fun z hz => ?_⟩, rfl, ?_⟩
  · set w := α.u z
    have hw : w ∈ sliceValues α A := mem_image_of_mem _ (Or.inr hz)
    obtain ⟨h1, h2, h3, h4⟩ := hψ w hw
    set D : E →L[ℝ] E := dAt (ψ w) w
    set U : E2 →L[ℝ] E := dAt α.u z
    have hψs := isSmoothChart_of_mem_maximalAtlas h1
    -- `Λ ∘ Te` vanishes on the vectors which `Tψ` maps into the kernel of `Λ`
    have key : ∀ ζ : E, D ζ ∈ LinearMap.ker (Λ w : E →ₗ[ℝ] E2) →
        Λ w ((dAt (e w) w : E →L[ℝ] E) ζ) = 0 := by
      intro ζ hζ
      -- the curve `t ↦ ψ⁻¹(t Tψ ζ)` lies in the submanifold
      let c : ℝ → Q := fun t => (ψ w).symm (t • D ζ)
      have ht : ∀ x : E, x ∈ (ψ w).target := fun x => h4 ▸ mem_univ x
      have hconst : (fun t : ℝ => Λ w (e w (c t))) = fun _ => Λ w (e w w) := funext fun t =>
        ((hs w).2 (Λ w) (c t) ((ψ w).map_target (ht _))).1 (by
          rw [(ψ w).right_inv (ht _)]; exact Submodule.smul_mem _ _ hζ)
      have hc0 : c 0 = w := by
        change (ψ w).symm ((0 : ℝ) • D ζ) = w
        rw [zero_smul, ← h3]; exact (ψ w).left_inv h2
      have hsy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ w).symm 0 :=
        (((contMDiffOn_symm_of_mem_maximalAtlas h1) 0 (ht 0)).contMDiffAt
          ((ψ w).open_target.mem_nhds (ht 0))).mdifferentiableAt (by simp)
      have hy0 : (ψ w).symm 0 = w := by rw [← h3]; exact (ψ w).left_inv h2
      have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => t • D ζ) 0 :=
        ((differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ))).smul_const (D ζ)).mdifferentiableAt
      have hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ w) w :=
        ((contMDiffOn_of_mem_maximalAtlas h1).contMDiffAt ((ψ w).open_source.mem_nhds h2)).mdifferentiableAt (by simp)
      have hed : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (e w) w :=
        ((contMDiffOn_of_mem_maximalAtlas (s.mem w)).contMDiffAt
          ((e w).open_source.mem_nhds (s.source w))).mdifferentiableAt (by simp)
      have hsy' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ w).symm ((0 : ℝ) • D ζ) := by rwa [zero_smul]
      have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 :=
        MDifferentiableAt.comp (I' := 𝓘(ℝ, E)) (0 : ℝ) hsy' hl
      -- the derivative of the curve is `ζ`
      have hcv : (dAt c 0 : ℝ →L[ℝ] E) 1 = ζ := by
        have e1 : (fun t : ℝ => ψ w (c t)) = fun t => t • D ζ := funext fun t => (ψ w).right_inv (ht _)
        have e2 := dAt_comp (f := c) (g := ψ w) (x := (0 : ℝ)) (by rw [hc0]; exact hψd) hcd
        rw [e1, hc0] at e2
        have e3 := congrArg (fun T : ℝ →L[ℝ] E => T 1) e2
        have e4 : (dAt (fun t : ℝ => t • D ζ) 0 : ℝ →L[ℝ] E) 1 = D ζ := by
          have h5 : HasFDerivAt (fun t : ℝ => t • D ζ) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (D ζ)) 0 :=
            (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (D ζ)
          change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => t • D ζ) 0) 1 = _
          rw [mfderiv_eq_fderiv]
          exact (congrArg (fun T : ℝ →L[ℝ] E => T 1) h5.fderiv).trans (one_smul ℝ _)
        exact (hψs.dAt_injective h2 (e4.symm.trans e3)).symm
      have hΛ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E2) (Λ w) (e w w) :=
        (Λ w).differentiableAt.mdifferentiableAt
      have f1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E2) (fun q => Λ w (e w q)) w := hΛ.comp w hed
      have f2 := dAt_comp (f := c) (g := fun q => Λ w (e w q)) (x := (0 : ℝ)) (by rw [hc0]; exact f1) hcd
      rw [hconst, hc0] at f2
      have f3 := dAt_comp (f := e w) (g := Λ w) (x := w) hΛ hed
      have f4 := congrArg (fun T : ℝ →L[ℝ] E2 => T 1) f2
      have f5 : (dAt (fun _ : ℝ => Λ w (e w w)) 0 : ℝ →L[ℝ] E2) 1 = 0 := by
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun _ : ℝ => Λ w (e w w)) 0) 1 = 0
        rw [mfderiv_const]; rfl
      have f6 : (dAt (fun q => Λ w (e w q)) w : E →L[ℝ] E2) ((dAt c 0 : ℝ →L[ℝ] E) 1) = 0 :=
        f4.symm.trans f5
      rw [hcv, f3] at f6
      have f7 : (dAt (Λ w) (e w w) : E →L[ℝ] E2) = Λ w := by
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E2) (Λ w) (e w w) = _
        rw [mfderiv_eq_fderiv]; exact (Λ w).fderiv
      rw [f7] at f6
      exact f6
    have hinj := s.inj z hz
    have hUinj : Injective U := fun a b hab => hinj (by
      change Λ w ((dAt (e w) w : E →L[ℝ] E) (U a)) = Λ w ((dAt (e w) w : E →L[ℝ] E) (U b))
      rw [hab])
    have hDinj : Injective D := hψs.dAt_injective h2
    have hrk : finrank ℝ ((LinearMap.range (U : E2 →ₗ[ℝ] E)).map (D : E →ₗ[ℝ] E)) = 2 := by
      rw [← LinearMap.range_comp, LinearMap.finrank_range_of_inj, finrank_euclideanSpace_fin]
      exact hDinj.comp hUinj
    have hker : finrank ℝ E ≤ 2 + finrank ℝ (LinearMap.ker (Λ w : E →ₗ[ℝ] E2)) := by
      have h5 := LinearMap.finrank_range_add_finrank_ker (Λ w : E →ₗ[ℝ] E2)
      have h6 := Submodule.finrank_le (LinearMap.range (Λ w : E →ₗ[ℝ] E2))
      rw [finrank_euclideanSpace_fin] at h6
      omega
    have hd : Disjoint ((LinearMap.range (U : E2 →ₗ[ℝ] E)).map (D : E →ₗ[ℝ] E))
        (LinearMap.ker (Λ w : E →ₗ[ℝ] E2)) := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨_, ⟨ξ, rfl⟩, rfl⟩ hξ
      have h5 := key (U ξ) hξ
      have h6 : ξ = 0 := hinj (by
        change Λ w ((dAt (e w) w : E →L[ℝ] E) (U ξ)) = Λ w ((dAt (e w) w : E →L[ℝ] E) (U 0))
        rw [h5, map_zero, map_zero, map_zero])
      rw [h6, map_zero, map_zero]
    exact (Submodule.isCompl_iff_disjoint _ _ (by omega)).2 hd
  · rintro w - q hq
    exact ⟨fun h => ((hs _).2 _ q hq).1 h.2, fun h => ⟨hq, ((hs _).2 _ q hq).2 h⟩⟩

/-! ## 3. A prescribed deformation -/

namespace GoodDeformation

/-- **The deformation contains the family `J` of complex structures** near `0`: `J(w) = j(θ(w))` with a map `θ`
which is continuous at `0`, `θ(0) = 0`. -/
def Contains {L : Type} {β : MarkedSurface L} (𝔡 : GoodDeformation β) {W : Type*} [TopologicalSpace W] [Zero W]
    (J : W → AlmostComplexStructure E2 β.X.S) : Prop :=
  ∃ θ : W → 𝔡.E, ContinuousAt θ 0 ∧ θ 0 = 0 ∧ ∀ᶠ w in 𝓝 0, 𝔡.j (θ w) = J w

/-- `exists_restrict_oriented` for a deformation which contains a given family. -/
theorem exists_restrict_oriented_contains {L : Type} {β : MarkedSurface L} (hst : β.IsStable)
    (𝔡 : GoodDeformation β) {W : Type*} [TopologicalSpace W] [Zero W]
    {J : W → AlmostComplexStructure E2 β.X.S} (hJ : 𝔡.Contains J) :
    ∃ 𝔡' : GoodDeformation β, (∀ v ∈ 𝔡'.V, PreservesOrientation β.X (𝔡'.j v)) ∧ 𝔡'.Contains J := by
  have : Finite β.Aut := hst
  let : NormedSpace ℝ 𝔡.E := NormedSpace.restrictScalars ℝ ℂ 𝔡.E
  obtain ⟨t, ht, hto, h0t⟩ := _root_.eventually_nhds_iff.1
    (eventually_preservesOrientation (𝔡.smooth 0 𝔡.zero_mem) 𝔡.j_zero)
  have ho : IsOpen (𝔡.V ∩ ⋂ g : β.Aut, 𝔡.ρ g ⁻¹' t) :=
    𝔡.isOpen_V.inter (isOpen_iInter_of_finite fun g => hto.preimage (𝔡.ρ g).continuous)
  refine ⟨𝔡.restrict _ ho ⟨𝔡.zero_mem, mem_iInter.2 fun g => ?_⟩ inter_subset_left
    fun g v hv => ⟨𝔡.invariant g v hv.1, mem_iInter.2 fun h => ?_⟩, fun v hv => ?_, hJ⟩
  · rw [mem_preimage, map_zero]; exact h0t
  · have h1 := mem_iInter.1 hv.2 (h * g)
    rw [mem_preimage, map_mul] at h1
    exact h1
  · have h1 : ∀ v : 𝔡.E, 𝔡.ρ 1 v = v := fun v => by rw [map_one]; rfl
    have h2 : 𝔡.ρ 1 v ∈ t := mem_iInter.1 hv.2 1
    exact ht v (h1 v ▸ h2)

end GoodDeformation

/-! ## 4. Good discs and good data -/

/-- **Lemma 3.7 with prescribed slices and a prescribed deformation**: as `exists_goodDiscs_with_room`, for given
equations of the submanifolds `M_w` and a given good deformation of `(S, j, M ∪ Σ, D)`. -/
theorem exists_goodDiscs_of_slices [CompactSpace Q] [T2Space Q]
    (h213 : Theorem_2_13 Unit .exponential) (α : StableMap om m 3 δ₀) {A : Set α.dom.S}
    (hA : IsStabilization α A) {W : Type*} [TopologicalSpace W] [Zero W]
    {J : W → AlmostComplexStructure E2 α.dom.S} (𝔡₀ : GoodDeformation (stabSurface α A)) (hJ : 𝔡₀.Contains J)
    {e : Q → OpenPartialHomeomorph Q E} {Λ : Q → E →L[ℝ] E2} (s : IsSliceChoice α A e Λ) :
    ∃ G : GoodDiscs α, G.stabSet = A ∧ G.HasRoom ∧ G.family.𝔡.Contains J ∧ G.T.HasSlices e Λ := by
  classical
  have hP := hA.toIsPartialStabilization
  have hadm := admissible_stabSurface hP
  have hst := isStable_stabSurface hA
  have hfinG : Finite (stabSurface α A).Aut := hst
  obtain ⟨𝔡, hor, hJ'⟩ := 𝔡₀.exists_restrict_oriented_contains hst hJ
  -- the charts of `Q`, the slices and the exponential map
  set W' : Finset Q := (finite_sliceValues hP).toFinset
  have hW : ∀ w, w ∈ W' ↔ w ∈ sliceValues α A := fun w => Finite.mem_toFinset _
  obtain ⟨ψ, hψ, hψc, hψt, hψd, hψs⟩ := exists_disjoint_charts_slices W' e s.mem s.source
  obtain ⟨T, hT, hTs⟩ := exists_targetCharts_of_slices s ψ
    (fun w hw => ⟨hψ w ((hW w).2 hw), (hψc w ((hW w).2 hw)).1, (hψc w ((hW w).2 hw)).2,
      hψt w ((hW w).2 hw)⟩)
    (fun w hw w' hw' hne => hψd w ((hW w).2 hw) w' ((hW w').2 hw') hne) hψs
  obtain ⟨D, g, ε, hD, hflat, -, -, hex⟩ := exists_goodExpData_of_charts W' ψ hψ hψc hψt hψd
  have hball : ∀ w ∈ sliceValues α A, chartBall (ψ w) (1 / 4) ∈ 𝓝 w := fun w hw =>
    (isOpen_chartBall' _ _).mem_nhds ⟨(hψc w ((hW w).2 hw)).1, by
      rw [mem_preimage, (hψc w ((hW w).2 hw)).2]; exact mem_ball_self (by norm_num)⟩
  -- disjoint neighbourhoods of the special points
  have hZ : ((range α.dom.marked ∪ A) ∪ nodalPts α.dom).Finite :=
    hP.finite_marks.union (finite_nodalPts _)
  obtain ⟨O, hO, hOd⟩ := hZ.t2_separation
  -- the small disk structure
  obtain ⟨F, hF, hun, hor', hsrc⟩ : ∃ F : LocalFamily (stabSurface α A), F.𝔡.Contains J ∧
      IsUniformizing .exponential F ∧
      (∀ v ∈ F.𝔡.V, PreservesOrientation α.dom (F.𝔡.j v)) ∧
      ∀ x : nodalPts α.dom, (F.𝒟.chart x).source ⊆
        O x.1 ∩ α.u ⁻¹' chartBall (ψ (α.u x.1)) (1 / 4) := by
    obtain ⟨U, hU, hZU, hj⟩ := 𝔡.constant
    have hO' : IsOpen (U ∩ (stabSurface α A).marksᶜ) := hU.inter hadm.finite.isClosed.isOpen_compl
    have hm : ∀ x : nodalPts (stabSurface α A).X, (U ∩ (stabSurface α A).marksᶜ) ∩
        (O x.1 ∩ α.u ⁻¹' chartBall (ψ (α.u x.1)) (1 / 4)) ∈ 𝓝 x.1 := fun x =>
      inter_mem (hO'.mem_nhds ⟨hZU (Or.inr x.2), fun h => disjoint_left.1 hadm.off_nodes h x.2⟩)
        (inter_mem ((hO x.1).2.mem_nhds (hO x.1).1) (α.continuous.continuousAt.preimage_mem_nhds
          (hball _ (mem_image_of_mem _ (Or.inl x.2)))))
    obtain ⟨𝒟, h1, h2⟩ := exists_smallDiskStructure_invariant (stabSurface α A).X
      (stabSurface α A).Aut (@toFinite _ _ hst) (stabSurface α A).Aut.one_mem
      (fun g hg h hh => (stabSurface α A).Aut.mul_mem hh hg)
      (fun g hg => (stabSurface α A).Aut.inv_mem hg) hm
    have h3 : 𝒟.union ⊆ U ∩ (stabSurface α A).marksᶜ :=
      SmallDiskStructure.union_subset fun x => (h1 x).trans inter_subset_left
    obtain ⟨F, hF, hun⟩ := h213 _ hadm hst ⟨𝔡, 𝒟, fun g => h2 g.1 g.2,
      disjoint_left.2 fun p hp => (h3 hp).2,
      fun v hv x p hp => hj v hv p (h3 (SmallDiskStructure.mem_union.2 ⟨x, hp⟩)).1⟩
    refine ⟨F, ?_, hun, ?_, ?_⟩
    · rw [hF]; exact hJ'
    · rw [hF]; exact hor
    · rw [hF]; exact fun x => (h1 x).trans inter_subset_right
  -- the coordinates about the marked points
  let P : Set (α.dom.unmarked).S := range α.dom.marked ∪ A
  have hfinP : Finite (PermIso P) := Finite.of_injective
    (fun g => (⟨g.1, fun _ => g.2⟩ : (stabSurface α A).Aut)) fun g h hgh =>
      Subtype.ext (congrArg (fun a : (stabSurface α A).Aut => a.1) hgh)
  have hsp : IsClosed α.dom.special :=
    ((finite_range α.dom.marked).union (finite_nodalPts α.dom)).isClosed
  obtain ⟨κ₀, hκ, hκG⟩ := exists_invariant_charts_two (X := α.dom.unmarked) (P := P)
    hP.finite_marks univ finite_univ (mem_univ _) (fun _ _ _ _ => mem_univ _)
    (fun _ _ => mem_univ _)
    (N := fun z => {y | y ∈ O z.1 ∧ (z.1 ∈ A → y ∈ α.dom.specialᶜ ∩ α.u ⁻¹' chartBall (ψ (α.u z.1)) (1 / 4))})
    fun z => by
      by_cases hz : z.1 ∈ A
      · have h1 : α.dom.specialᶜ ∩ α.u ⁻¹' chartBall (ψ (α.u z.1)) (1 / 4) ∈ 𝓝 z.1 :=
          inter_mem (hsp.isOpen_compl.mem_nhds fun h => disjoint_left.1 hP.disjoint_special hz h)
            (α.continuous.continuousAt.preimage_mem_nhds (hball _
              (mem_image_of_mem _ (Or.inr hz))))
        filter_upwards [(hO z.1).2.mem_nhds (hO z.1).1, h1] with y h2 h3 using ⟨h2, fun _ => h3⟩
      · filter_upwards [(hO z.1).2.mem_nhds (hO z.1).1] with y h2 using ⟨h2, fun h => absurd h hz⟩
  let κ : α.dom.S → OpenPartialHomeomorph α.dom.S ℂ := fun z =>
    if h : z ∈ range α.dom.marked ∪ A then κ₀ ⟨z, h⟩ else (p1so_exists_holChart α.dom z).choose
  have hκe : ∀ z (h : z ∈ range α.dom.marked ∪ A), κ z = κ₀ ⟨z, h⟩ := fun z h => dif_pos h
  have hκ' : ∀ z ∈ A, P1soHolChart α.dom (κ z) ∧ z ∈ (κ z).source ∧ κ z z = 0 ∧
      closedBall 0 2 ⊆ (κ z).target ∧ (κ z).source ⊆ O z ∩ (α.dom.specialᶜ ∩
        α.u ⁻¹' chartBall (ψ (α.u z)) (1 / 4)) := fun z hz => by
    have h := hκ ⟨z, Or.inr hz⟩
    rw [hκe z (Or.inr hz)]
    exact ⟨P1soHolChart_of_unmarked h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y hy =>
      ⟨(h.2.2.2.2 hy).1, (h.2.2.2.2 hy).2 hz⟩⟩
  obtain ⟨r₀, hr₀, h1, h2, h3, h4⟩ := exists_transversal_discs le_rfl hP T κ
    (fun z hz => ⟨isSmoothChart_of_isHol (hκ' z hz).1, (hκ' z hz).2.1, (hκ' z hz).2.2.1⟩)
    (fun _ => univ) fun _ _ => univ_mem
  set r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrt : ∀ z ∈ A, closedBall 0 r ⊆ (κ z).target := fun z hz =>
    (closedBall_subset_closedBall (hr1.trans one_le_two)).trans (hκ' z hz).2.2.2.1
  subst hT
  refine ⟨{
    stabSet := A
    stab := hA
    family := F
    uniformizing := hun
    orient := hor'
    T := T
    g := g
    flat := fun w hw p hp hp4 => hflat w ((hW w).2 hw) p hp (hp4.trans (by norm_num))
    L := D.L
    ex_eq := fun w hw x hx hx4 => (hex w ((hW w).2 hw) x hx (hx4.trans (by norm_num))).1
    affine := fun w hw => by have := D.affine w ((hW w).2 hw); rwa [hD] at this
    κ := κ
    κ_hol := fun z hz => (hκ' z hz).1
    κ_mem := fun z hz => (hκ' z hz).2.1
    κ_zero := fun z hz => (hκ' z hz).2.2.1
    κ_target := fun z hz => (hκ' z hz).2.2.2.1
    κ_special := fun z hz => disjoint_left.2 fun y hy => ((hκ' z hz).2.2.2.2 hy).2.1
    κ_image := fun z hz y hy => ((hκ' z hz).2.2.2.2 hy).2.2.1
    r := r
    r' := r / 2
    r'_pos := half_pos hr
    r'_lt := half_lt_self hr
    r_le := hr1
    disc_disjoint := fun z hz z' hz' hne => (h2 hz hz' hne).mono
      (chartDisc_mono _ (min_le_left _ _)) (chartDisc_mono _ (min_le_left _ _))
    disc_off := fun z hz => ?_
    disc_invariant := fun h z hz hgz p hp => ?_
    nodal_image := fun x y hy => chartBall_subset _ (by norm_num) (hsrc x hy).2
    disc_image := fun z hz y hy => (h1 z hz).2.2.2 (chartDisc_mono _ (min_le_left _ _) hy)
    nodal_sep := fun x y hy => ?_
    slice := fun z hz => h3 z hz r hr (min_le_left _ _)
    slice_near := h4 (fun _ => r) (fun _ => r / 2) fun _ _ =>
      ⟨half_pos hr, half_lt_self hr, min_le_left _ _⟩ }, rfl, ⟨fun x y hy => (hsrc x hy).2,
    fun z hz y hy => ((hκ' z hz).2.2.2.2 hy).2.2⟩, hF, hTs⟩
  · refine disjoint_left.2 fun y hy hyD => ?_
    obtain ⟨x, hx⟩ := SmallDiskStructure.mem_union.1 hyD
    have hzx : z ≠ x.1 := fun e =>
      disjoint_left.1 hP.disjoint_nodalPts (Or.inr hz) (e ▸ x.2)
    exact disjoint_left.1 (hOd (Or.inl (Or.inr hz)) (Or.inr x.2) hzx)
      ((hκ' z hz).2.2.2.2 (chartDisc_subset_source (hrt z hz) hy)).1 (hsrc x hx.1).1
  · have h4 := hκG ⟨h.1, h.2 ()⟩ (mem_univ _) ⟨z, Or.inr hz⟩ p (by
      rw [← hκe z (Or.inr hz)]
      exact chartDisc_mono _ (hr1.trans one_le_two) hp)
    rw [hκe z (Or.inr hz), hκe _ (Or.inr hgz)]
    exact h4
  · by_contra hne
    exact disjoint_left.1 (hOd (Or.inr y.2) (Or.inr x.2) fun h => hne (Subtype.ext h))
      (hO y.1).1 (hsrc x hy).1

section Near

open NodalSurface SmallDiskStructure Polyfold Polyfold.CylinderSobolev

variable {δ : ℕ → ℝ}

/-- **Theorem 3.8 with prescribed slices and a prescribed deformation.** -/
theorem exists_goodData_near_of_slices [CompactSpace Q] [T2Space Q] (h213 : Theorem_2_13 Unit .exponential)
    (α : StableMap om m 3 (δ 0)) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) {A : Set α.dom.S} (hA : IsStabilization α A) {W : Type*} [TopologicalSpace W]
    [Zero W] {J : W → AlmostComplexStructure E2 α.dom.S} (𝔡₀ : GoodDeformation (stabSurface α A))
    (hJ : 𝔡₀.Contains J) {e : Q → OpenPartialHomeomorph Q E} {Λ : Q → E →L[ℝ] E2} (s : IsSliceChoice α A e Λ) :
    ∃ (v : C(α.dom.S, Q)) (h : IsStableMapOn α v) (D : GoodData (replaceMap α v h))
      (t : D.centre.sections 0), D.stabSet = A ∧ D.family.𝔡.Contains J ∧ D.T.HasSlices e Λ ∧
      (∀ z ∈ A, v z = α.u z) ∧ t ∈ D.U ∧ expMap D.L v (D.centre.sec t) = α.u ∧
      (∃ ρ : ExpRadius D.L D.g, ∀ z, (v z, α.u z) ∈ ρ.pair.target) ∧
      (∀ g : StableMap.Iso (replaceMap α v h) (replaceMap α v h), D.centre.act g 0 t = t) ∧
      ∀ F : α.dom.Iso α.dom, (∀ p, v (F.φ p) = v p) ↔ ∀ p, α.u (F.φ p) = α.u p := by
  obtain ⟨G, rfl, hG, hGJ, hGs⟩ := exists_goodDiscs_of_slices h213 α hA 𝔡₀ hJ s
  obtain ⟨ε, hε, hnear⟩ := G.exists_isNear hG
  obtain ⟨ε₀, hε₀, hρ⟩ := exists_expRadius G.L G.g
  obtain ⟨ρ, -⟩ := hρ ε₀ hε₀ le_rfl
  have hρN : {w : C(α.dom.S, Q) | ∀ z, (w z, α.u z) ∈ ρ.pair.target} ∈ 𝓝 (GoodDiscs.mapC α) := by
    have h1 : ∀ᶠ w : C(α.dom.S, Q) in 𝓝 (GoodDiscs.mapC α), ∀ z ∈ (univ : Set α.dom.S),
        (w z, α.u z) ∈ ρ.pair.target :=
      isCompact_univ.eventually_forall_of_forall_eventually fun z _ => by
        have h3 : Continuous fun p : C(α.dom.S, Q) × α.dom.S => (p.1 p.2, α.u p.2) :=
          continuous_eval.prodMk (α.continuous.comp continuous_snd)
        exact h3.continuousAt.preimage_mem_nhds (ρ.pair.open_target.mem_nhds (ρ.diag_mem (α.u z)))
    exact h1.mono fun w hw z => hw z (mem_univ z)
  have := finite_autGroup le_rfl α
  have := G.stab.finite.to_subtype
  have hαcl : MapClass (E := E) 3 (δ 0) α.u := StableMap.mapClass le_rfl h0.le α
  have hsp : α.dom.special.Finite := (finite_range α.dom.marked).union (finite_nodalPts α.dom)
  have hspi : ∀ g : α.dom.Iso α.dom, ∀ z ∈ α.dom.special, g.φ z ∈ α.dom.special := by
    rintro g _ (⟨i, rfl⟩ | hz)
    · exact Or.inl ⟨i, (g.marked i).symm⟩
    · exact Or.inr ((isoMap_mem_nodalPts_iff g).2 hz)
  obtain ⟨v, hvs, hvi, ⟨hvN, hvρ⟩, hvP, hvC, η, hη, hO, he, hηi, hηm⟩ := exists_smooth_centre_through ρ h0.le
    hmono hlt hαcl (G := autGroup α) ⟨fun g hg => hg, α.matching⟩
    (P := G.stabSet ∪ α.dom.special) (G.stab.finite.union hsp)
    (fun g hg z hz => hz.imp (fun hz => G.stab.apply_mem ⟨g, hg⟩ hz) (hspi g z)) (I := G.stabSet)
    (fun z => G.κ z.1) (fun z => G.κ_hol z.1 z.2) (fun z => G.κ_target z.1 z.2)
    (fun z => (G.κ_special z.1 z.2).mono_right subset_union_right)
    (fun z => G.T.chart (α.u z.1))
    (fun z => (G.T.chart _).mem_maximalAtlas_of_contMDiffOn
      (G.T.smooth _ (mem_image_of_mem _ (Or.inr z.2))).smooth
      (G.T.smooth _ (mem_image_of_mem _ (Or.inr z.2))).smooth_symm)
    (fun z y hy => (mapsTo_closure_chartBall α.continuous
      (G.T.target_univ _ (mem_image_of_mem _ (Or.inr z.2))) (hG.stab z.1 z.2) hy).1)
    (G.r_le.trans_lt (Real.lt_sqrt_of_sq_lt (by norm_num))) hε (inter_mem hnear hρN)
  have n : G.IsNear v := hvN (fun z hz => hvP z (Or.inl hz)) (fun z hz => hvP z (Or.inr hz))
    (fun z hz y hy => ⟨(hvs.contMDiffAt).mdifferentiableAt (by simp), (hvC ⟨z, hz⟩ y hy).1,
      (hvC ⟨z, hz⟩ y hy).2.1.le, (hvC ⟨z, hz⟩ y hy).2.2.le⟩) fun F hF => hvi.inv F hF
  have hδ0 : ∀ k, 0 ≤ δ k := fun k => h0.le.trans (hmono.monotone (Nat.zero_le k))
  have hvcl : MapClass (E := E) 3 (δ 0) v :=
    (IsRegularMap.of_contMDiff hvs hvi.matching hδ0 hlt).cls 0
  let s := smoothStableMap h0 (hlt 0).le α hvcl hvi.matching hη hO he
  have h : IsStableMapOn α v := ⟨s.nodal, s.regular, s.matching, s.area_nonneg, s.stable⟩
  obtain ⟨B, σ, hc, k1, k2, k3⟩ := (G.replace n h).exists_atlas hvs h0 hmono hlt
  obtain ⟨t, ht⟩ := hc.exists_sec_eq hηm hη
  have hOt : InDomain G.L v (hc.sec t) := by rw [ht]; exact hO
  have het : expMap G.L v (hc.sec t) = α.u := by rw [ht]; exact he
  -- the open set `V`
  let P : hc.sections 0 → Prop := fun w => (G.replace n h).IsSmallSection (hc.sec w)
  have hVo : IsOpen {w | ∀ᶠ w' in 𝓝 w, P w'} := isOpen_setOfPred_eventually_nhds
  have h0V : (0 : hc.sections 0) ∈ {w | ∀ᶠ w' in 𝓝 w, P w'} :=
    (G.replace n h).eventually_isSmallSection hc
  have htV : t ∈ {w | ∀ᶠ w' in 𝓝 w, P w'} :=
    GoodDiscs.eventually_isSmallSection_near n h hc hOt het hG
  have hinv : ∀ g : StableMap.Iso (replaceMap α v h) (replaceMap α v h), hc.act g 0 t = t := fun g => by
    refine (hc.push_eq_iff hc g.φ g.comm t t).2 ?_
    rw [ht]
    have hg : g.φ ∈ autGroup α := (n.preserves_iff g.φ).1 g.comm
    funext z
    have h5 := hηi g.φ hg (g.φ.φ.symm z)
    have h6 : g.φ.φ (g.φ.φ.symm z) = z := g.φ.φ.apply_symm_apply z
    rw [h6] at h5
    exact h5.symm
  refine ⟨v, h, (G.replace n h).goodDataOfOpen hc k1 k2 k3 hVo h0V fun w hw => hw.self_of_nhds, t, rfl,
    hGJ, ?_, fun z hz => n.eq_stab z hz, GoodDiscs.mem_goodDataOfOpen_U _ hc k1 k2 k3 hVo h0V _ htV hinv, het,
    ⟨ρ, hvρ⟩, hinv, n.preserves_iff⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hGs _ ⟨z, hz, (n.eq_stab z hz).symm⟩

/-- **Lemma 3.7 for smooth `u`, with prescribed slices and a prescribed deformation.** -/
theorem exists_goodData_of_slices [CompactSpace Q] [T2Space Q] (h213 : Theorem_2_13 Unit .exponential)
    (α : StableMap om m 3 (δ 0)) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u) (h0 : 0 < δ 0)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) {A : Set α.dom.S} (hA : IsStabilization α A)
    {W : Type*} [TopologicalSpace W] [Zero W] {J : W → AlmostComplexStructure E2 α.dom.S}
    (𝔡₀ : GoodDeformation (stabSurface α A)) (hJ : 𝔡₀.Contains J) {e : Q → OpenPartialHomeomorph Q E}
    {Λ : Q → E →L[ℝ] E2} (s : IsSliceChoice α A e Λ) :
    ∃ D : GoodData α, D.stabSet = A ∧ D.family.𝔡.Contains J ∧ D.T.HasSlices e Λ := by
  obtain ⟨G, rfl, -, hGJ, hGs⟩ := exists_goodDiscs_of_slices h213 α hA 𝔡₀ hJ s
  obtain ⟨D, rfl⟩ := G.exists_goodData hu h0 hmono hlt
  exact ⟨D, rfl, hGJ, hGs⟩

end Near

end GWMemoir.General

import SFT.Perturbation.CutGluing
import SFT.Perturbation.InductionForms
import SFT.Building.IndexGlobalWind

/-!
# Forms along a map, pulled back by local isomorphisms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; blueprint for the consistent perturbations, D1.4 and D1.7.

* `exists_local_homeo`, **`exists_push_local`**: a map `Θ` which is holomorphic and injective near `x` is a local homeomorphism there, and a holomorphic coordinate at `x` is `φ' ∘ Θ` near `x`, for a holomorphic coordinate `φ'` at `Θ(x)`.
* **`mem_along_of_local`**: a field of linear maps `e'` which is near every point either `0` or the pull-back of a form by such a map is a form of the same class.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Coordinates -/

section Push

variable {X Y : NodedSurface} {Θ : X.S → Y.S} {x : X.S}

/-- `Θ` is holomorphic and injective near `x`. -/
structure IsLocalHolIso (X Y : NodedSurface) (Θ : X.S → Y.S) (x : X.S) : Prop where
  hol : ∀ᶠ q in 𝓝 x, Intertwines X.j Y.j Θ q
  inj : ∃ V ∈ 𝓝 x, InjOn Θ V

namespace IsLocalHolIso

theorem eventually (h : IsLocalHolIso X Y Θ x) : ∀ᶠ q in 𝓝 x, IsLocalHolIso X Y Θ q := by
  obtain ⟨V, hV, hi⟩ := h.inj
  filter_upwards [h.hol.eventually_nhds, eventually_mem_nhds_iff.2 hV] with q h1 h2 using ⟨h1, V, h2, hi⟩

theorem good (h : IsLocalHolIso X Y Θ x) : IsGoodMap X.j Y.j Θ x := let ⟨_, hV, hi⟩ := h.inj; isGoodMap_of_injOn h.hol hV hi

theorem locInv (h : IsLocalHolIso X Y Θ x) : HasLocInv E2 E2 Θ x := h.good.inv h.inj

theorem congr {Θ' : X.S → Y.S} (h : IsLocalHolIso X Y Θ x) (e : Θ' =ᶠ[𝓝 x] Θ) : IsLocalHolIso X Y Θ' x := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.hol, e.eventually_nhds] with q h1 h2 using h1.congr h2
  · obtain ⟨V, hV, hi⟩ := h.inj
    exact ⟨_, inter_mem hV e, fun a ha b hb hab => hi ha.1 hb.1 (by rw [← show Θ' a = Θ a from ha.2, ← show Θ' b = Θ b from hb.2]; exact hab)⟩

theorem mdifferentiableAt (h : IsLocalHolIso X Y Θ x) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ x := let ⟨_, h1, _⟩ := h.hol.self_of_nhds; h1.mdifferentiableAt

/-- The differential is onto. -/
theorem tm_surjective (h : IsLocalHolIso X Y Θ x) : Surjective (tm X Y Θ x) := by
  obtain ⟨γ, c1, c2, c3, c4⟩ := h.locInv
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ (γ (Θ x)) (tm X Y Θ x) := by rw [c1]; exact h.mdifferentiableAt.hasMFDerivAt
  have h2 := (c2.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := h1.comp (Θ x) h2
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Θ ∘ γ) (Θ x) (ContinuousLinearMap.id ℝ E2) := (hasMFDerivAt_id (Θ x)).congr_of_eventuallyEq c4
  intro v
  exact ⟨_, congrArg (fun L : E2 →L[ℝ] E2 => L v) (hasMFDerivAt_unique h3 h4)⟩

/-- **`Θ` is a homeomorphism of an open neighbourhood of `x` onto an open set.** -/
theorem exists_local_homeo (h : IsLocalHolIso X Y Θ x) : ∃ e : OpenPartialHomeomorph X.S Y.S, x ∈ e.source ∧ (∀ z, e z = Θ z) ∧ ∀ z ∈ e.source, IsLocalHolIso X Y Θ z := by
  obtain ⟨γ, c1, c2, c3, c4⟩ := h.locInv
  have c5 : ∀ᶠ y in 𝓝 (Θ x), ContinuousAt γ y := by
    have := (c2.of_le (m := 0) (by simp)).continuousAt
    obtain ⟨U, hU, hc⟩ := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (c2.of_le (by simp)) |>.exists_mem
    filter_upwards [hU] with y hy using (hc y hy).continuousAt
  obtain ⟨W₀, w1, w2, w3⟩ := eventually_nhds_iff.1 (c3.and h.eventually)
  obtain ⟨V₀, v1, v2, v3⟩ := eventually_nhds_iff.1 (c4.and c5)
  have hΘ : ContinuousOn Θ W₀ := fun q hq => (w1 q hq).2.mdifferentiableAt.continuousAt.continuousWithinAt
  have hγ : ContinuousOn γ V₀ := fun q hq => (v1 q hq).2.continuousWithinAt
  let pe : PartialEquiv X.S Y.S := ⟨Θ, γ, W₀ ∩ Θ ⁻¹' V₀, V₀ ∩ γ ⁻¹' W₀, fun q hq => ⟨hq.2, by rw [mem_preimage, (w1 q hq.1).1]; exact hq.1⟩, fun q hq => ⟨hq.2, by rw [mem_preimage, (v1 q hq.1).1]; exact hq.1⟩, fun q hq => (w1 q hq.1).1, fun q hq => (v1 q hq.1).1⟩
  let e : OpenPartialHomeomorph X.S Y.S :=
    { toPartialEquiv := pe
      open_source := hΘ.isOpen_inter_preimage w2 v2
      open_target := hγ.isOpen_inter_preimage v2 w2
      continuousOn_toFun := hΘ.mono inter_subset_left
      continuousOn_invFun := hγ.mono inter_subset_left }
  exact ⟨e, ⟨w3, v3⟩, fun _ => rfl, fun z hz => (w1 z hz.1).2⟩

/-- **A holomorphic coordinate at `x` pushed forward to `Θ(x)`.** -/
theorem exists_push_local (h : IsLocalHolIso X Y Θ x) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) :
    ∃ φ' : OpenPartialHomeomorph Y.S ℂ, Y.IsHolChart φ' (Θ x) ∧ (∀ᶠ z in 𝓝 x, φ' (Θ z) = φ z ∧ Θ z ∈ φ'.source ∧ ∀ c, tm X Y Θ z (X.vec φ z c) = Y.vec φ' (Θ z) c) ∧ ∀ w, φ'.symm w = Θ (φ.symm w) := by
  obtain ⟨e, e1, e2, e3⟩ := h.exists_local_homeo
  have e2' : (e : X.S → Y.S) = Θ := funext e2
  have hsrc : ∀ z ∈ e.source, z ∈ φ.source → Θ z ∈ (e.symm ≫ₕ φ).source := fun z hz hz' => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, ← e2]
    exact ⟨e.map_source hz, by rw [mem_preimage, e.left_inv hz]; exact hz'⟩
  have hval : ∀ z ∈ e.source, (e.symm ≫ₕ φ) (Θ z) = φ z := fun z hz => by
    rw [← e2]; exact congrArg φ (e.left_inv hz)
  -- the inverse is holomorphic
  have hinv : ∀ z ∈ e.source, Intertwines Y.j X.j e.symm (Θ z) := fun z hz =>
    intertwines_of_comp (e3 z hz).locInv (e3 z hz).good (isGoodMap_of_injOn (Eventually.of_forall fun q => ⟨ContinuousLinearMap.id ℝ E2, hasMFDerivAt_id q, fun _ => rfl⟩) univ_mem injective_id.injOn : IsGoodMap X.j X.j id z)
      (by filter_upwards [e.open_source.mem_nhds hz] with q hq; rw [← e2]; exact e.left_inv hq)
  have hchart : Y.IsHolChart (e.symm ≫ₕ φ) (Θ x) := by
    refine ⟨hsrc x e1 hφ.1, (hval x e1).trans hφ.2.1, fun y hy => ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hz := e.map_target hy1
    have hy3 : Θ (e.symm y) = y := by rw [← e2]; exact e.right_inv hy1
    obtain ⟨T, t1, t2⟩ := hinv _ hz
    rw [hy3] at t1 t2
    obtain ⟨p1, p2⟩ := hφ.2.2 (e.symm y) hy2
    have p3 := p1.hasMFDerivAt.comp y t1
    refine ⟨p3.mdifferentiableAt, fun v => ?_⟩
    have p4 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (e.symm ≫ₕ φ) y = _ := p3.mfderiv
    rw [p4]
    refine (congrArg (X.dφ φ (e.symm y)) (t2 v)).trans ?_
    exact p2 _
  refine ⟨e.symm ≫ₕ φ, hchart, ?_, fun w => e2 _⟩
  filter_upwards [e.open_source.mem_nhds e1, φ.open_source.mem_nhds hφ.1] with z hz hz'
  refine ⟨hval z hz, hsrc z hz hz', fun c => ?_⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ z (Y.dφ (e.symm ≫ₕ φ) (Θ z) ∘L tm X Y Θ z) := by
    have h2 := (hchart.2.2 _ (hsrc z hz hz')).1.hasMFDerivAt.comp z (e3 z hz).mdifferentiableAt.hasMFDerivAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hz] with q hq using (hval q hq).symm
  have h3 : X.dφ φ z = Y.dφ (e.symm ≫ₕ φ) (Θ z) ∘L tm X Y Θ z := h1.mfderiv
  have h4 := hφ.dφ_vec hz' c
  rw [h3, ContinuousLinearMap.comp_apply] at h4
  rw [← hchart.vec_dφ (hsrc z hz hz') (tm X Y Θ z (X.vec φ z c)), h4]

/-- The class `H^k_loc` under `Θ`. -/
theorem hloc_comp (h : IsLocalHolIso X Y Θ x) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : Y.S → F} (hf : SobInvHloc k f (Θ x)) : SobInvHloc k (fun z => f (Θ z)) x := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  obtain ⟨φ', h1, -, h3⟩ := h.exists_push_local hφ
  rw [NodedSurface.hloc_iff_chart h1 h1.1, h1.2.1] at hf
  rw [NodedSurface.hloc_iff_chart hφ hφ.1, hφ.2.1]
  exact SobInvAt.congr hf (Eventually.of_forall fun w => congrArg f (h3 w))

end IsLocalHolIso

end Push

/-! ## 2. Forms -/

section Along

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X Y : NodedSurface} {W : EndSystem Y} {W' : EndSystem X} {J : Q → ℝ × E →L[ℝ] ℝ × E} {u : Y.S → Q} {u' : X.S → Q} {ℓ m : ℕ}

/-- **Forms which are locally `0` or a pull-back.** -/
theorem mem_along_of_local {e : Y.S → E2 →L[ℝ] ℝ × E} (he : e ∈ W.along J u ℓ m) {e' : X.S → E2 →L[ℝ] ℝ × E} (h0 : ∀ y ∈ W'.pts, e' y = 0)
    (h : ∀ y, (∀ᶠ z in 𝓝 y, e' z = 0) ∨ ∃ Θ : X.S → Y.S, IsLocalHolIso X Y Θ y ∧ (Θ y ∈ W.pts ↔ y ∈ W'.pts) ∧ (y ∈ W'.pts → W.w m (Θ y) = W'.w m y) ∧ (∀ᶠ z in 𝓝 y, z ∉ W'.pts → u' z = u (Θ z)) ∧ ∀ᶠ z in 𝓝 y, e' z = e (Θ z) ∘L tm X Y Θ z) :
    e' ∈ W'.along J u' ℓ m := by
  have hZ : (0 : X.S → E2 →L[ℝ] ℝ × E) ∈ W'.along J u' ℓ m := Submodule.zero_mem _
  refine ⟨⟨fun y hy v => ?_, h0⟩, fun c f hf => ⟨fun y hy φ hφ => ?_, fun y hy φ x hφ hs v => ?_⟩⟩
  · rcases h y with h1 | ⟨Θ, a1, a2, a3, a4, a5⟩
    · rw [h1.self_of_nhds]; simp
    · obtain ⟨T, t1, t2⟩ := a1.hol.self_of_nhds
      rw [a5.self_of_nhds, a4.self_of_nhds hy]
      have t3 : tm X Y Θ y = T := t1.mfderiv
      change e (Θ y) (tm X Y Θ y (X.j.J y v)) = -J (u (Θ y)) (e (Θ y) (tm X Y Θ y v))
      rw [t3, t2, he.1.anti _ fun h' => hy (a2.1 h')]
  · rcases h y with h1 | ⟨Θ, a1, a2, a3, a4, a5⟩
    · obtain ⟨s, hs⟩ := hφ.exists_polar_nhds h1
      refine ((hZ.2 c f hf).1 y hy φ hφ).congr (s₁ := s) fun p hpp => ?_
      rw [show e' (X.polar φ p) = 0 from (hs p hpp).2]; rfl
    · obtain ⟨φ', b1, b2, b3⟩ := a1.exists_push_local hφ
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W') y).and (nhdsWithin_le_nhds (b2.and (a4.and a5))))
      rw [← a3 hy]
      refine ((he.2 c f hf).1 _ (a2.2 hy) φ' b1).congr (s₁ := s) fun p hpp => ?_
      obtain ⟨-, h6, ⟨h7, -, h8⟩, h9, h10⟩ := hs p hpp
      have h11 : Y.polar φ' p = Θ (X.polar φ p) := b3 _
      rw [h11, h9 h6, h10, NodedSurface.ds, NodedSurface.ds, h7, ← h8]; rfl
  · rcases h y with h1 | ⟨Θ, a1, a2, a3, a4, a5⟩
    · refine NodedSurface.hloc_congr ((hZ.2 c f hf).2 y hy φ x hφ hs v) ?_
      filter_upwards [h1] with z hz
      rw [hz]; rfl
    · obtain ⟨ψ, p1, p2⟩ := Global.exists_translate hφ hs
      obtain ⟨φ', b1, b2, b3⟩ := a1.exists_push_local p1
      refine NodedSurface.hloc_congr (a1.hloc_comp ((he.2 c f hf).2 (Θ y) (fun h' => hy (a2.1 h')) φ' _ b1 b1.1 v)) ?_
      filter_upwards [b2, a4, a5, EndSystem.eventually_notMem hy, φ.open_source.mem_nhds hs, ψ.open_source.mem_nhds p1.1] with z h1 h2 h3 h4 h5 h6
      rw [h2 h4, h3, ← h1.2.2]
      have h7 : X.vec ψ z = X.vec φ z := by
        have h8 : X.dφ ψ z = X.dφ φ z := by
          have h9 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ z (X.dφ φ z) := by
            have h10 := (hφ.2.2 z h5).1.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) (φ y) z)
            exact (h10.congr_mfderiv (sub_zero _)).congr_of_eventuallyEq (Eventually.of_forall p2)
          exact h9.mfderiv
        refine ContinuousLinearMap.ext fun c => ?_
        rw [← hφ.vec_dφ h5 (X.vec ψ z c), ← h8, p1.dφ_vec h6]
      rw [h7]; rfl

end Along

end SFT

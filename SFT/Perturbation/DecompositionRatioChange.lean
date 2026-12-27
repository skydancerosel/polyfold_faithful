import SFT.Perturbation.DecompositionRatio

/-!
# The ratio of the coordinates at a free puncture under a transition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7.

* `Building.Iso.mem_free`, `isLocalHolIso_iso`: isomorphisms.
* **`FamChange.exists_ratio`**: for the isomorphisms `Ψ_p : Ψ(p) → Ψ'(f(p))` over the transition from a chart to a chart, and a free puncture `z'` of `X'`, there is a free puncture `z` with `Ψ_p([z]) = [z']` for all `p` near the centre, and the limit of `|h_z(Ψ_p⁻¹)| / |h'_{z'}|` at `[z']` is bounded above and below.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

/-- An isomorphism maps the free punctures to the free punctures. -/
theorem _root_.SFT.Building.Iso.mem_free {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (x : α.dom.S) : f.φ.φ x ∈ β.data.neg ∪ β.data.pos ↔ x ∈ α.data.neg ∪ α.data.pos := or_congr (f.mem_neg x) (f.mem_pos x)

/-- Isomorphisms of surfaces are holomorphic and injective. -/
theorem isLocalHolIso_iso {X Y : NodedSurface} (f : X.Iso Y) (x : X.S) : IsLocalHolIso X Y f.φ x :=
  ⟨Eventually.of_forall fun y => ⟨f.D y, (f.mdiff y).hasMFDerivAt, f.D_J y⟩, univ, univ_mem, f.φ.injective.injOn⟩

variable {X₁ X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem) (X'.glued p₀' hp')}

/-- **The ratio of the coordinates at a free puncture**, for the isomorphisms over the transition. -/
theorem FamChange.exists_ratio (C : FamChange X₁.toFam X' hp' Φ₀) {z' : (NodedSurface.sigma X'.Y).S} (hz' : z' ∈ X'.B.neg ∪ X'.B.pos) :
    ∃ (z : (NodedSurface.sigma X₁.Y).S) (hz : z ∈ X₁.B.neg ∪ X₁.B.pos) (a m : ℝ), 0 < a ∧ Φ₀.φ.φ (X₁.pr X₁.center z) = X'.pr p₀' z' ∧
      ∀ᶠ p in 𝓝 X₁.center, ∀ (hp : p ∈ X₁.toFam.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (X₁.toFam.glued p hp) (X'.glued (C.f p) hq)), p ∈ X₁.O → C.Over hp hq Ψ →
        Ψ.φ.φ (X₁.pr p z) = X'.pr (C.f p) z' ∧ ∃ A, a ≤ A ∧ A ≤ m ∧ Tendsto (fun x => ‖bigDisc p hz (Ψ.φ.symm.φ x)‖ / ‖bigDisc (C.f p) hz' x‖) (𝓝[≠] X'.pr (C.f p) z') (𝓝 A) := by
  -- the puncture `z`
  have h1 : Φ₀.φ.symm.φ (X'.pr p₀' z') ∈ (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem).data.neg ∪ (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem).data.pos := by
    refine (Φ₀.mem_free _).1 ?_
    rw [show Φ₀.φ.φ (Φ₀.φ.symm.φ (X'.pr p₀' z')) = X'.pr p₀' z' from Φ₀.φ.φ_symm_apply _, free_glued]
    exact mem_image_of_mem _ hz'
  rw [CenterFam.free_glued] at h1
  obtain ⟨z, hz, h2⟩ := h1
  have h2 : X₁.pr X₁.center z = Φ₀.φ.symm.φ (X'.pr p₀' z') := h2
  have h3 : Φ₀.φ.φ (X₁.pr X₁.center z) = X'.pr p₀' z' := by rw [h2]; exact Φ₀.φ.φ_symm_apply _
  -- the coordinate change at the centre
  set χ₀ : OpenPartialHomeomorph (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem).dom.S ℂ := bigDisc X₁.center hz with hχ₀
  have k1 : (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem).dom.IsHolChart χ₀ (Φ₀.φ.symm.φ (X'.pr p₀' z')) := h2 ▸ bigDisc_hol (p := X₁.center) hz
  obtain ⟨φ', p1, -, p3⟩ := (isLocalHolIso_iso Φ₀.φ.symm (X'.pr p₀' z')).exists_push_local (bigDisc_hol (p := p₀') hz')
  have d1 := deriv_chart_ne k1 p1
  have t1 : (0 : ℂ) ∈ φ'.target := p1.2.1 ▸ φ'.map_source p1.1
  have t2 : φ'.symm 0 = Φ₀.φ.symm.φ (X'.pr p₀' z') := by rw [← p1.2.1]; exact φ'.left_inv p1.1
  have d2 : DifferentiableAt ℂ (fun w => χ₀ (φ'.symm w)) 0 := differentiableAt_chart_symm k1 p1 t1 (t2 ▸ k1.1)
  have d3 : (fun w => χ₀ (φ'.symm w)) 0 = 0 := by change χ₀ (φ'.symm 0) = 0; rw [t2, k1.2.1]
  have d4 : ∀ᶠ w in 𝓝 (0 : ℂ), φ'.symm w ∈ χ₀.source := (φ'.continuousAt_symm t1).eventually (by rw [t2]; exact χ₀.open_source.mem_nhds k1.1)
  obtain ⟨r, hr, d5⟩ := Metric.eventually_nhds_iff_ball.1 d4
  set F : ℂ → ℂ := fun w => χ₀ (φ'.symm w) with hF
  have d6 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min r 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hr one_pos))
  have d7 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ, ⟨r1, r2, r3, r4⟩, r56, r7⟩ := ((exists_radii d2 d3 d1).and (d6.and d7)).exists
  obtain ⟨r5, r6⟩ := lt_min_iff.1 r56
  set m : ℝ := ‖deriv F 0‖ * ρ / 8 with hm
  set a : ℝ := ‖deriv F 0‖ * ρ / 2048 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  -- the point `y` over the point `w`
  have key : ∀ w : ℂ, ‖w‖ < r → ∀ y₀, Φ₀.φ.φ (X₁.pr X₁.center y₀) = X'.pr p₀' ((X'.𝓕.𝔅.free z' hz').symm w) → y₀ ∈ (X₁.𝓕.𝔅.free z hz).source ∧ X₁.𝓕.𝔅.free z hz y₀ = F w := fun w hw y₀ h => by
    have e1 : φ'.symm w = X₁.pr X₁.center y₀ := (p3 w).trans ((congrArg Φ₀.φ.symm.φ ((bigDisc_symm hz' w).trans h.symm)).trans (Φ₀.φ.symm_φ_apply _))
    have e2 := d5 w (mem_ball_zero_iff.2 hw)
    rw [e1] at e2
    obtain ⟨y, e3, e4, e5⟩ := exists_of_mem_bigDisc hz e2
    obtain rfl := pr_center_injective e5
    refine ⟨e3, ?_⟩
    rw [hF]; change _ = χ₀ (φ'.symm w); rw [e1]
    exact (bigDisc_pr hz e3 e4).1.symm
  have hdom : ∀ w : ℂ, ‖w‖ < 1 → ∀ q : X'.Sp 0, (X'.𝓕.𝔅.free z' hz').symm w ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar q.1) := fun w hw q => MultiDisks.core_subset_dom (free_symm_dom hz' hw.le q)
  -- the circle and the point
  have s1 : ∀ w ∈ sphere (0 : ℂ) (ρ / 16), ‖w‖ < 1 ∧ w ≠ 0 := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨by linarith, fun h => by rw [h, norm_zero] at hw; linarith⟩
  have nρ : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg r7.le]
  have s2 : ∀ w ∈ ({(ρ : ℂ)} : Set ℂ), ‖w‖ < 1 ∧ w ≠ 0 := fun w hw => by
    rw [mem_singleton_iff.1 hw]
    exact ⟨by rw [nρ]; exact r6, fun h => by rw [h, norm_zero] at nρ; linarith⟩
  obtain ⟨C₁, -, c2, c3⟩ := C.exists_near (core_free hz' (isCompact_sphere _ _) s1) (by rintro _ ⟨w, hw, rfl⟩; exact hdom w (s1 w hw).1 _) (isOpen_annulus_free hz a m) (by
    rintro _ ⟨w, hw, rfl⟩ y₀ h
    rw [mem_sphere_zero_iff_norm] at hw
    obtain ⟨e1, e2⟩ := key w (by linarith) y₀ h
    exact ⟨e1, by rw [e2]; exact r3 w (by linarith) hw.le⟩)
  obtain ⟨C₂, -, c4, c5⟩ := C.exists_near (core_free hz' isCompact_singleton s2) (by rintro _ ⟨w, hw, rfl⟩; exact hdom w (s2 w hw).1 _) (isOpen_annulus_free hz m 1) (by
    rintro _ ⟨w, hw, rfl⟩ y₀ h
    rw [mem_singleton_iff] at hw
    obtain ⟨e1, e2⟩ := key w (by rw [hw, nρ]; exact r5) y₀ h
    exact ⟨e1, by rw [e2]; exact r4 w (by rw [hw, nρ]; linarith) (by rw [hw, nρ])⟩)
  refine ⟨z, hz, a / (ρ / 16), m / (ρ / 16), by positivity, h3, ?_⟩
  filter_upwards [c3, c5] with p f1 f2 hp hq Ψ hpO hΨ
  have ht : closedBall (0 : ℂ) ρ ⊆ (bigDisc (C.f p) hz').target := by rw [bigDisc_target]; exact closedBall_subset_ball r6
  have hr' : ball (0 : ℂ) 1 ⊆ (bigDisc p hz).target := (bigDisc_target hz).ge
  have hΘ : ∀ w ∈ closedBall (0 : ℂ) ρ, IsLocalHolIso (X'.glued (C.f p) hq).dom (X₁.toFam.glued p hp).dom Ψ.φ.symm.φ ((bigDisc (C.f p) hz').symm w) := fun w _ => isLocalHolIso_iso _ _
  have hinj : InjOn (fun w => Ψ.φ.symm.φ ((bigDisc (C.f p) hz').symm w)) (closedBall 0 ρ) := fun w hw w' hw' h => (bigDisc (C.f p) hz').symm.injOn (ht hw) (ht hw') (Ψ.φ.symm.φ.injective h)
  have hci : ∀ w : ℂ, ‖w‖ = ρ / 16 → Ψ.φ.symm.φ ((bigDisc (C.f p) hz').symm w) ∈ (bigDisc p hz).source ∧ a ≤ ‖bigDisc p hz (Ψ.φ.symm.φ ((bigDisc (C.f p) hz').symm w))‖ ∧ ‖bigDisc p hz (Ψ.φ.symm.φ ((bigDisc (C.f p) hz').symm w))‖ < m := fun w hw => by
    obtain ⟨y₁, g1, g2⟩ := f1 hp hq Ψ hΨ _ ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩
    have g2 : Ψ.φ.symm.φ ((bigDisc (C.f p) hz').symm w) = X₁.pr p y₁ := (congrArg Ψ.φ.symm.φ (bigDisc_symm hz' w)).trans g2
    obtain ⟨g3, g4, g5⟩ := c2 g1
    obtain ⟨g6, g7⟩ := bigDisc_pr (p := p) hz g3 (g5.trans r2)
    rw [g2]
    exact ⟨g7, by rw [g6]; exact g4.le, by rw [g6]; exact g5⟩
  have hout : ∃ t : ℂ, ρ / 16 < ‖t‖ ∧ ‖t‖ ≤ ρ ∧ Ψ.φ.symm.φ ((bigDisc (C.f p) hz').symm t) ∈ (bigDisc p hz).source ∧ m < ‖bigDisc p hz (Ψ.φ.symm.φ ((bigDisc (C.f p) hz').symm t))‖ ∧ ‖bigDisc p hz (Ψ.φ.symm.φ ((bigDisc (C.f p) hz').symm t))‖ < 1 := by
    obtain ⟨y₁, g1, g2⟩ := f2 hp hq Ψ hΨ _ ⟨(ρ : ℂ), rfl, rfl⟩
    have g2 : Ψ.φ.symm.φ ((bigDisc (C.f p) hz').symm (ρ : ℂ)) = X₁.pr p y₁ := (congrArg Ψ.φ.symm.φ (bigDisc_symm hz' _)).trans g2
    obtain ⟨g3, g4, g5⟩ := c4 g1
    obtain ⟨g6, g7⟩ := bigDisc_pr (p := p) hz g3 g5
    refine ⟨ρ, by rw [nρ]; linarith, nρ.le, ?_⟩
    rw [g2]
    exact ⟨g7, by rw [g6]; exact g4, by rw [g6]; exact g5⟩
  have hρ' : 0 < ρ / 16 := by positivity
  have hd := image_disc (Y := (X'.glued (C.f p) hq).dom) (X := (X₁.toFam.glued p hp).dom) (h := bigDisc p hz) (φ := bigDisc (C.f p) hz') hr' hρ' (by linarith) r1 r2 ht hΘ hinj (fun w hw => ⟨(hci w hw).1, (hci w hw).2.2⟩) hout 0 (mem_closedBall_self hρ'.le)
  have e1 : (bigDisc (C.f p) hz').symm 0 = X'.pr (C.f p) z' := by rw [← (bigDisc_hol (p := C.f p) hz').2.1]; exact (bigDisc (C.f p) hz').left_inv (bigDisc_hol (p := C.f p) hz').1
  have e2 : Ψ.φ.symm.φ (X'.pr (C.f p) z') = X₁.pr p z := by
    refine eq_of_punct_bigDisc hz hpO (e1 ▸ hd.1) ?_
    refine (Ψ.mem_punct _).1 ?_
    rw [show Ψ.φ.φ (Ψ.φ.symm.φ (X'.pr (C.f p) z')) = X'.pr (C.f p) z' from Ψ.φ.φ_symm_apply _]
    exact (pr_mem_punct hq (MultiDisks.core_subset_dom (free_mem_core hz' _))).2 (hz'.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))
  refine ⟨by rw [← e2]; exact Ψ.φ.φ_symm_apply _, ?_⟩
  exact exists_ratio_circle (Y := (X'.glued (C.f p) hq).dom) (X := (X₁.toFam.glued p hp).dom) (Θ := Ψ.φ.symm.φ) (bigDisc_hol (p := C.f p) hz') (by rw [e2]; exact bigDisc_hol (p := p) hz) hr' hρ' (by linarith) ha0 r1 r2 ht hΘ hinj hci hout

end SFT.Perturbation

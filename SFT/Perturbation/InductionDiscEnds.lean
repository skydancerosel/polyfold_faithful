import SFT.Perturbation.InductionCoreDepth

/-!
# Two decompositions on the discs at the ends which are not paired

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, D1.7.

Isomorphisms `Φ_b` of the surfaces of the pieces of two decompositions, as in `Decomposition.SurfaceIso`, are compatible with the gluing maps up to the depth `L + 4`. At an end which is not paired the gluing maps are holomorphic on the whole disc, so they agree there on the whole disc.

* `eqOn_ball_of_hol`: the identity theorem for holomorphic maps of a disc into a surface.
* **`Decomposition.SurfaceIso.eq_disc`**: `Θ' ∘ Φ = Ξ ∘ Θ` on the disc at an end which is not paired.
* **`Decomposition.SurfaceIso.carriesDiscs`**: if `Θ` carries the coordinates at the free punctures to those of a field of discs, then so does `Θ'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

/-- **The identity theorem** for two maps of a connected open subset of `ℂ` into a surface, which are holomorphic in all holomorphic coordinates. -/
theorem eqOn_ball_of_hol {X : NodedSurface} {f g : ℂ → X.S} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (hf : ∀ w ∈ U, ContinuousAt f w) (hg : ∀ w ∈ U, ContinuousAt g w)
    (hf' : ∀ (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S), X.IsHolChart φ x → ∀ w ∈ U, f w ∈ φ.source → DifferentiableAt ℂ (fun w => φ (f w)) w)
    (hg' : ∀ (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S), X.IsHolChart φ x → ∀ w ∈ U, g w ∈ φ.source → DifferentiableAt ℂ (fun w => φ (g w)) w) {w₀ : ℂ} (h₀ : w₀ ∈ U) (h : f =ᶠ[𝓝 w₀] g) : EqOn f g U := by
  let A : Set ℂ := {w | f =ᶠ[𝓝 w] g}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  suffices hs : U ⊆ A from fun w hw => (hs hw).self_of_nhds
  refine hc.subset_of_closure_inter_subset hA ⟨w₀, h₀, h⟩ ?_
  rintro w ⟨hw, hwU⟩
  have hfr : ∃ᶠ v in 𝓝 w, f =ᶠ[𝓝 v] g := mem_closure_iff_frequently.1 hw
  have e : f w = g w := tendsto_nhds_unique_of_frequently_eq (hf w hwU) (hg w hwU) (hfr.mono fun v hv => hv.self_of_nhds)
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart (f w)
  have h1 : ∀ᶠ v in 𝓝 w, v ∈ U ∧ f v ∈ φ.source ∧ g v ∈ φ.source :=
    Filter.Eventually.and (hU.mem_nhds hwU) (((hf w hwU).eventually (φ.open_source.mem_nhds hφ.1)).and ((hg w hwU).eventually (φ.open_source.mem_nhds (e ▸ hφ.1))))
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨v, hv, hvr⟩ := (hfr.and_eventually (ball_mem_nhds w hr)).exists
  have a1 : DifferentiableOn ℂ (fun w => φ (f w)) (ball w r) := fun v hv => (hf' φ _ hφ v (h2 v hv).1 (h2 v hv).2.1).differentiableWithinAt
  have a2 : DifferentiableOn ℂ (fun w => φ (g w)) (ball w r) := fun v hv => (hg' φ _ hφ v (h2 v hv).1 (h2 v hv).2.2).differentiableWithinAt
  have h3 := (a1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (a2.analyticOnNhd isOpen_ball) (convex_ball w r).isPreconnected hvr (hv.mono fun u hu => congrArg φ hu)
  filter_upwards [ball_mem_nhds w hr] with u hu
  exact φ.injOn (h2 u hu).2.1 (h2 u hu).2.2 (h3 hu)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {K : Type}
  {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β β' : K → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}

/-- A coordinate times a constant. -/
theorem Perturbation.CoordAt.exists_smul {X : NodedSurface} {x : X.S} (h : CoordAt X x) {c : ℂ} (hc : c ≠ 0) : ∃ h₁ : CoordAt X x, DiscAt.mk h₁ = DiscAt.mk h ∧ ∀ᶠ y in 𝓝 x, h₁.1 y = c * h.1 y := by
  obtain ⟨φ, hφ, h1⟩ := h.2
  have hk : IsCoord fun z : ℂ => c * z := ⟨analyticAt_const.mul analyticAt_id, mul_zero c, by rw [deriv_const_mul _ differentiableAt_id]; simpa using hc⟩
  have h2 : ∀ᶠ y in 𝓝 x, (CoordAt.ofIsCoord hφ hk).1 y = c * h.1 y := h1.mono fun y hy => congrArg (c * ·) hy.symm
  exact ⟨CoordAt.ofIsCoord hφ hk, DiscAt.mk_eq.2 ⟨c, hc, h2⟩, h2⟩

namespace Decomposition

variable [Finite K]

/-- At an end which is not paired the whole disc lies in the domain of `Θ`. -/
theorem disc_dom (D : Decomposition ρ L d β α) {e p : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (hA : e ∉ D.𝔓.A) (hp : p ∈ (endDiscs D.φ).D e) : p ∈ D.𝔓.dom (endDiscs D.φ) D.r univ :=
  ⟨mem_univ _, fun e' he' _ hp' => absurd (D.discs.disj e he e' (D.ends he') p hp hp' ▸ he') hA⟩

/-- In a coordinate `Θ` is holomorphic on the disc at an end which is not paired. -/
theorem hol_disc (D : Decomposition ρ L d β α) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (hA : e ∉ D.𝔓.A) {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousAt (fun w => D.Θ ⟨e.1, (D.φ e).symm w⟩) w ∧ ∀ (φ : OpenPartialHomeomorph α.dom.S ℂ) (x : α.dom.S), α.dom.IsHolChart φ x → D.Θ ⟨e.1, (D.φ e).symm w⟩ ∈ φ.source → DifferentiableAt ℂ (fun w => φ (D.Θ ⟨e.1, (D.φ e).symm w⟩)) w := by
  have h1 := D.hol e.1 _ (D.disc_dom he hA (symm_mem_endDiscs D.discs he hw).1)
  have h2 := mem_target_of_isDiscs D.discs he hw
  refine ⟨ContinuousAt.comp (g := fun y => D.Θ ⟨e.1, y⟩) (f := (D.φ e).symm) (let ⟨_, h, _⟩ := h1; h.continuousAt) ((D.φ e).continuousAt_symm h2), fun φ x hφ hs => ?_⟩
  exact HolFun.differentiableAt (H := fun y => φ (D.Θ ⟨e.1, y⟩)) (D.isDisc e he).choose h2 (holFun_of_intertwines hφ h1 hs)

namespace SurfaceIso

variable {D : Decomposition ρ L d β α} {D' : Decomposition ρ L d β' α'} {Ξ : Building.Iso α α'} {Φ : ∀ b, (β b).dom.Iso (β' b).dom}

/-- **`Θ' ∘ Φ = Ξ ∘ Θ` on the discs at the ends which are not paired.** -/
theorem eq_disc (T : D.SurfaceIso D' Ξ Φ) (hL : 0 < L) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (hA : e ∉ D.𝔓.A) (hA' : (⟨e.1, (Φ e.1).φ e.2⟩ : Σ b, (β' b).dom.S) ∉ D'.𝔓.A) {y : (β e.1).dom.S} (hy : (⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e) :
    D'.Θ ⟨e.1, (Φ e.1).φ y⟩ = Ξ.φ.φ (D.Θ ⟨e.1, y⟩) := by
  have he' : (⟨e.1, (Φ e.1).φ e.2⟩ : Σ b, (β' b).dom.S) ∈ freeEnds β' := T.mem_freeEnds.2 he
  obtain ⟨u, hu, hg⟩ := T.coord e he
  have hs : ∀ w : ℂ, ‖w‖ < 1 → (Φ e.1).φ ((D.φ e).symm w) = (D'.φ ⟨e.1, (Φ e.1).φ e.2⟩).symm (u * w) := fun w hw =>
    symm_unit (D.isDisc e he).choose (D'.isDisc _ he').choose (fun z hz => mem_target_of_isDiscs D.discs he (mem_ball_zero_iff.1 hz)) (fun z hz => mem_target_of_isDiscs D'.discs he' (mem_ball_zero_iff.1 hz)) hu hg hw
  have hu' : ∀ w : ℂ, ‖w‖ < 1 → ‖u * w‖ < 1 := fun w hw => by rwa [norm_mul, hu, one_mul]
  let f : ℂ → α'.dom.S := fun w => D'.Θ ⟨e.1, (D'.φ ⟨e.1, (Φ e.1).φ e.2⟩).symm (u * w)⟩
  let g : ℂ → α'.dom.S := fun w => Ξ.φ.φ (D.Θ ⟨e.1, (D.φ e).symm w⟩)
  -- a point of small depth
  set r₀ : ℝ := (1 + Real.exp (-2 * Real.pi * (L + 4))) / 2 with hr₀
  have hex : Real.exp (-2 * Real.pi * (L + 4)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hex0 := Real.exp_pos (-2 * Real.pi * (L + 4))
  have h0 : ‖(r₀ : ℂ)‖ = r₀ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : ∀ᶠ w : ℂ in 𝓝 (r₀ : ℂ), Real.exp (-2 * Real.pi * (L + 4)) < ‖w‖ ∧ ‖w‖ < 1 :=
    (continuous_norm.tendsto (r₀ : ℂ)).eventually ((Ioo_mem_nhds (by rw [h0]; linarith) (by rw [h0]; linarith)))
  have key : EqOn f g (ball 0 1) := by
    refine eqOn_ball_of_hol isOpen_ball (convex_ball _ _).isPreconnected (fun w hw => ?_) (fun w hw => ?_) (fun φ x hφ w hw hs => ?_) (fun φ x hφ w hw hs => ?_) (w₀ := (r₀ : ℂ)) (mem_ball_zero_iff.2 (by rw [h0]; linarith)) ?_
    · exact ContinuousAt.comp (g := fun w => D'.Θ ⟨e.1, (D'.φ ⟨e.1, (Φ e.1).φ e.2⟩).symm w⟩) (f := fun w => u * w) (D'.hol_disc he' hA' (hu' w (mem_ball_zero_iff.1 hw))).1 (continuous_const.mul continuous_id).continuousAt
    · exact Ξ.φ.φ.continuous.continuousAt.comp (D.hol_disc he hA (mem_ball_zero_iff.1 hw)).1
    · exact DifferentiableAt.comp (g := fun w => φ (D'.Θ ⟨e.1, (D'.φ ⟨e.1, (Φ e.1).φ e.2⟩).symm w⟩)) (f := fun w => u * w) w ((D'.hol_disc he' hA' (hu' w (mem_ball_zero_iff.1 hw))).2 φ x hφ hs) (differentiableAt_id.const_mul u)
    · exact (D.hol_disc he hA (mem_ball_zero_iff.1 hw)).2 _ _ (NodedSurface.IsHolChart.comp_iso Ξ.φ (x := Ξ.φ.symm.φ x) (by rw [show Ξ.φ.φ (Ξ.φ.symm.φ x) = x from Ξ.φ.φ_symm_apply x]; exact hφ)) ⟨mem_univ _, hs⟩
    · filter_upwards [h1] with w ⟨k1, k2⟩
      obtain ⟨m1, m2⟩ := symm_mem_endDiscs D.discs he k2
      have m3 : (⟨e.1, (D.φ e).symm w⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun e' he₁ hp => by
        obtain rfl := D.discs.disj e he e' he₁ _ m1 hp
        rw [m2]; exact k1
      change D'.Θ ⟨e.1, _⟩ = _
      rw [← hs w k2]; exact T.comp e.1 _ m3
  obtain ⟨y', h2, h3, h4⟩ := exists_of_mem_endDiscs hy
  obtain rfl := eq_of_heq (Sigma.mk.inj h2).2
  have h5 := key (mem_ball_zero_iff.2 h4)
  change D'.Θ ⟨e.1, (D'.φ ⟨e.1, (Φ e.1).φ e.2⟩).symm (u * _)⟩ = Ξ.φ.φ (D.Θ ⟨e.1, (D.φ e).symm _⟩) at h5
  rwa [← hs _ h4, (D.φ e).left_inv h3] at h5

/-- **If `Θ` carries the coordinates at the free punctures to those of a field of discs, then so does `Θ'`.** -/
theorem carriesDiscs (T : D.SurfaceIso D' Ξ Φ) (hL : 0 < L) (hA : ∀ e ∈ freeEnds β, (⟨e.1, (Φ e.1).φ e.2⟩ : Σ b, (β' b).dom.S) ∉ D'.𝔓.A → e ∉ D.𝔓.A) {V : Set (Building H 3 (δ.δ 0).δ)} {d' : DiscFam δ} (hd : Natural V d') (hα : α' ∈ V)
    (h : D.CarriesDiscs d') : D'.CarriesDiscs d' := by
  intro b ζ' hζ' hA' hΘ
  obtain ⟨ζ, rfl⟩ := (Φ b).φ.surjective ζ'
  have hζ : (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∈ freeEnds β := T.mem_freeEnds.1 hζ'
  have h1 := hA _ hζ hA'
  obtain ⟨hφ, h2⟩ := D.isDisc _ hζ
  obtain ⟨hφ', h2'⟩ := D'.isDisc ⟨b, (Φ b).φ ζ⟩ hζ'
  have h3 : ∀ᶠ y in 𝓝 ζ, D'.Θ ⟨b, (Φ b).φ y⟩ = Ξ.φ.φ (D.Θ ⟨b, y⟩) := by
    have h4 : ∀ᶠ y in 𝓝 ζ, y ∈ (D.φ ⟨b, ζ⟩).source ∧ ‖D.φ ⟨b, ζ⟩ y‖ < 1 := ((D.φ ⟨b, ζ⟩).open_source.mem_nhds hφ.1 |> Filter.Eventually.and) (by
      filter_upwards [(tendsto_chart hφ).eventually (ball_mem_nhds (0 : ℂ) one_pos)] with y hy using mem_ball_zero_iff.1 hy)
    exact h4.mono fun y hy => T.eq_disc hL hζ h1 hA' (mem_endDiscs.2 hy)
  have e0 : D'.Θ ⟨b, (Φ b).φ ζ⟩ = Ξ.φ.φ (D.Θ ⟨b, ζ⟩) := h3.self_of_nhds
  have e1 : D.Θ ⟨b, ζ⟩ = Ξ.symm.φ.φ (D'.Θ ⟨b, (Φ b).φ ζ⟩) := by rw [e0]; exact (Ξ.φ.symm_φ_apply _).symm
  obtain ⟨h₀, h₀', c1, c2, c3⟩ := h b ζ hζ h1 (by rw [e1]; exact (Ξ.symm.mem_free _).2 hΘ)
  obtain ⟨c, hc, c4⟩ := DiscAt.mk_eq.1 (c1.symm.trans h2)
  obtain ⟨u, hu, hg⟩ := T.coord _ hζ
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  -- the coordinate on `α'`
  have key : ∀ x₀, ∀ h' : CoordAt α.dom x₀, d' α x₀ = Perturbation.DiscAt.mk h' → x₀ = Ξ.symm.φ.φ (D'.Θ ⟨b, (Φ b).φ ζ⟩) → ∃ h'' : CoordAt α.dom (Ξ.symm.φ.φ (D'.Θ ⟨b, (Φ b).φ ζ⟩)), d' α (Ξ.symm.φ.φ (D'.Θ ⟨b, (Φ b).φ ζ⟩)) = Perturbation.DiscAt.mk h'' ∧ h''.1 = h'.1 := by
    rintro _ h' h5 rfl; exact ⟨h', h5, rfl⟩
  obtain ⟨h₂, c5, c6⟩ := key _ h₀' c2 e1
  obtain ⟨h₁, c7, c8⟩ := Perturbation.CoordAt.exists_smul (CoordAt.pull Ξ.symm.φ h₂) (div_ne_zero hu0 hc)
  refine ⟨CoordAt.ofChart hφ', h₁, h2', ?_, ?_⟩
  · rw [c7, ← DiscAt.pull_mk, ← c5]
    exact (hd α' α Ξ.symm hα _ hΘ).symm
  · have t1 : Tendsto (Φ b).φ.symm (𝓝 ((Φ b).φ ζ)) (𝓝 ζ) := by
      have := (Φ b).φ.symm.continuous.tendsto ((Φ b).φ ζ)
      rwa [(Φ b).φ.symm_apply_apply] at this
    have t2 : Tendsto (fun y => D'.Θ ⟨b, y⟩) (𝓝 ((Φ b).φ ζ)) (𝓝 (D'.Θ ⟨b, (Φ b).φ ζ⟩)) :=
      let ⟨_, h, _⟩ := D'.hol b _ (D'.disc_dom hζ' hA' (mem_endDiscs.2 ⟨hφ'.1, (congrArg norm hφ'.2.1).trans_lt (by rw [norm_zero]; exact one_pos)⟩)); h.continuousAt
    filter_upwards [t2.eventually c8, t1.eventually (h3.and (c3.and (c4.and hg)))] with y a1 ⟨a2, a3, a4, a5⟩
    rw [(Φ b).φ.apply_symm_apply] at a2 a5
    rw [a1]
    change u / c * h₂.1 (Ξ.symm.φ.φ (D'.Θ ⟨b, y⟩)) = D'.φ ⟨b, (Φ b).φ ζ⟩ y
    have a6 : Ξ.symm.φ.φ (D'.Θ ⟨b, y⟩) = D.Θ ⟨b, (Φ b).φ.symm y⟩ := by rw [a2]; exact Ξ.φ.symm_φ_apply _
    have a4 : h₀.1 ((Φ b).φ.symm y) = c * D.φ ⟨b, ζ⟩ ((Φ b).φ.symm y) := a4
    have a5 : D'.φ ⟨b, (Φ b).φ ζ⟩ y = u * D.φ ⟨b, ζ⟩ ((Φ b).φ.symm y) := a5
    rw [a6, c6, a3, a4, a5]
    field_simp

end SurfaceIso

end Decomposition

end SFT

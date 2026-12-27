import SFT.Perturbation.DecompositionContinuousMaps

/-!
# The isomorphisms over a change of charts are continuous on the glued surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12.3 and 13; blueprint for the consistent perturbations, D1.4, D1.7.

Let `X`, `X'` be charts, `f` the change of the parameters near the centre of `X`, and `Ψ_p : Ψ(p) ≅ Ψ'(f(p))` the isomorphisms over `f`. The points `p` are members near the centre, so necks may be glued in `p`.

* `Change.eventually_localLift`: near every point `[x']` of the member `f(p₀)` which is not nodal, the inverses `Ψ_p⁻¹` are given by a map which depends continuously on `p` and on the point; also on the necks.
* **`Change.eventually_surfCont`**: if `T'_q : Z → Ψ'(q)` is continuous at `(f(p₀), y)`, then `Ψ_p⁻¹ ∘ T'_{f(p)}` is continuous at `(p₀, y)`.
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

namespace Change

variable {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀)

attribute [local instance] marksFintype

/-- **Lifts near a point of a member near the centre.** -/
theorem eventually_localLift : ∀ᶠ b₁ in 𝓝 C.b₀, ∀ (c : X.I) (q₀ : (X'.Y (C.D.e c)).S), q₀ ∈ (X'.𝓕.S.G (C.D.e c)).𝒟.dom ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (tauB C.D X'.K b₁ c))) → q₀ ∉ nodalPts (X'.Y (C.D.e c)) →
    ∃ Φ : C.Par × (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S, ContinuousAt Φ (b₁, ⟨C.D.e c, q₀⟩) ∧ ∀ᶠ z in 𝓝 (b₁, (⟨C.D.e c, q₀⟩ : (NodedSurface.sigma X'.Y).S)), LiftAt C.D X'.K z.1 z.2 (Φ z) := by
  refine eventually_all.2 fun c => ?_
  filter_upwards [(tendsto_wB (D := C.D) X'.K X'.pts_subset (hO X) c).eventually (C.D.g c).smoothIsoAt] with b₁ hb q₀ hq hn
  obtain ⟨F, a1, a2, a3⟩ := hb.lifts' q₀ hq hn
  have t1 : Tendsto (fun z : C.Par × (NodedSurface.sigma X'.Y).S => (wB C.D X'.K z.1 c, pieceRetr X'.Y (C.D.e c) z.2)) (𝓝 (b₁, ⟨C.D.e c, q₀⟩)) (𝓝 (wB C.D X'.K b₁ c, q₀)) := by
    refine (((contDiff_wB c).continuous.tendsto b₁).comp (continuous_fst.tendsto _)).prodMk_nhds ?_
    have h1 := ((contMDiff_pieceRetr (Y' := X'.Y) (C.D.e c)).continuous.comp continuous_snd).tendsto ((b₁, ⟨C.D.e c, q₀⟩) : C.Par × (NodedSurface.sigma X'.Y).S)
    have h2 : pieceRetr X'.Y (C.D.e c) ⟨C.D.e c, q₀⟩ = q₀ := pieceRetr_mk _ _
    exact Eq.mp (congrArg (fun w => Tendsto _ _ (𝓝 w)) h2) h1
  have h2 : (wB C.D X'.K b₁ c, pieceRetr X'.Y (C.D.e c) (⟨C.D.e c, q₀⟩ : (NodedSurface.sigma X'.Y).S)) = (wB C.D X'.K b₁ c, q₀) := Prod.ext rfl (pieceRetr_mk _ _)
  refine ⟨fun z => ⟨c, F (wB C.D X'.K z.1 c, pieceRetr X'.Y (C.D.e c) z.2)⟩, ?_, ?_⟩
  · have h3 : ContinuousAt F (wB C.D X'.K b₁ c, q₀) := a1.self_of_nhds.continuousAt
    have h4 : Tendsto (fun z : C.Par × (NodedSurface.sigma X'.Y).S => F (wB C.D X'.K z.1 c, pieceRetr X'.Y (C.D.e c) z.2)) (𝓝 (b₁, ⟨C.D.e c, q₀⟩)) (𝓝 (F (wB C.D X'.K b₁ c, pieceRetr X'.Y (C.D.e c) (⟨C.D.e c, q₀⟩ : (NodedSurface.sigma X'.Y).S)))) := by
      have h5 := h3.tendsto.comp t1
      exact Eq.mp (congrArg (fun w => Tendsto _ _ (𝓝 (F w))) h2.symm) h5
    exact ((isOpenEmbedding_pieceMk (Y := X.Y) c).continuous.tendsto _).comp h4
  · have t2 : ∀ᶠ z : C.Par × (NodedSurface.sigma X'.Y).S in 𝓝 (b₁, ⟨C.D.e c, q₀⟩), z.2 ∈ range (pieceMk (Y := X'.Y) (C.D.e c)) :=
      (continuous_snd.tendsto ((b₁, ⟨C.D.e c, q₀⟩) : C.Par × (NodedSurface.sigma X'.Y).S)).eventually ((isOpenEmbedding_pieceMk (Y := X'.Y) (C.D.e c)).isOpen_range.mem_nhds ⟨q₀, rfl⟩)
    filter_upwards [t1.eventually a3, t2] with z b2 ⟨q, b3⟩
    obtain ⟨b, x⟩ := z
    obtain rfl : (⟨C.D.e c, q⟩ : (NodedSurface.sigma X'.Y).S) = x := b3
    refine LiftAt.iff.2 ⟨_, rfl, b2.1, b2.2.trans ?_⟩
    exact congrArg (fun q => (C.D.g c).inv (tauB C.D X'.K b c) ((X'.𝓕.S.G (C.D.e c)).𝒟.proj ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (tauB C.D X'.K b c))) q)) (pieceRetr_mk (Y' := X'.Y) (C.D.e c) q)

/-- The parameters of the members are continuous near the centre. -/
theorem continuousAt_parAt {p : X.Sp 0} (hp : p ∈ X.O) (hU : p ∈ C.M.U) : ContinuousAt C.parAt p := by
  have h1 : Tendsto X.𝓕.famPar (𝓝 p) (𝓝 (X.𝓕.famPar p)) := tendsto_pi_nhds.2 fun c => (X.𝓕.continuousAt_famPar (p := p) (mem_glueDom hp).1 c)
  exact h1.prodMk_nhds (((C.M.contDiffOn 0).continuousOn p hU).continuousAt (C.M.isOpen_U.mem_nhds hU)).tendsto

/-- The map `f` is continuous on `O`, near the centre. -/
theorem continuousWithinAt_f {p : X.Sp 0} (hp : p ∈ X.O) (hO : p ∈ C.O) : ContinuousWithinAt C.f X.O p := by
  have h5 := continuousOn_of_isScSmooth C.tr.smooth p ⟨hO, r_nonneg hp⟩
  have h6 : ContinuousWithinAt C.f {p | ∀ m, 0 ≤ p.1.1 m} p := (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (C.tr.isOpen.mem_nhds hO))).1 (by rwa [inter_comm] at h5)
  exact h6.mono fun p hp => r_nonneg hp

/-- **An isomorphism `Ψ(p) → Ψ'(f(p))` over the map of the parameters**, as in `Change.eventually_iso`. -/
def Over {p : X.Sp 0} (hp : p ∈ X.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (X.glued p hp) (X'.glued (C.f p) hq)) : Prop := ∀ c y q,
    Ψ.φ.φ (X.pr p ⟨c, y⟩) = X'.pr (C.f p) ⟨C.D.e c, q⟩ ↔ (C.D.g c).inv (C.D.tau X'.K (p, C.M.x p) c) (C.M.tgtPr p c q) = (X.𝓕.S.G c).𝒟.proj (X.𝓕.T.plumb (X.𝓕.parO p) c) y

variable {C}

/-- A point which represents `Ψ_p⁻¹[x']`. -/
theorem Over.of_lift {p : X.Sp 0} {hp : p ∈ X.O} {hq : C.f p ∈ X'.O} {Ψ : Building.Iso (X.glued p hp) (X'.glued (C.f p) hq)} (h : C.Over hp hq Ψ) {x' : (NodedSurface.sigma X'.Y).S} {s : (NodedSurface.sigma X.Y).S} (hl : LiftAt C.D X'.K (C.parAt p) x' s) :
    s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ Ψ.φ.φ (X.pr p s) = X'.pr (C.f p) x' := by
  obtain ⟨c, q, y, rfl, rfl, h1, h2⟩ := hl
  exact ⟨(mem_dom_iff_member (.of_mem (mem_glueDom hp)) (goodAt hp).param).2 h1, (h c y q).2 h2.symm⟩

variable (C)

/-- **The isomorphisms over a change of charts are continuous on the surfaces.** Let `T'_q : Z → Ψ'(q)` be a family of maps into the members of `X'`, which is continuous at `(f(p₀), y)`, and let `T_p : Z → Ψ(p)` be such that `Ψ_p ∘ T_p = T'_{f(p)}` near `(p₀, y)`. Then `T` is continuous at `(p₀, y)`. This holds for all `p₀` near the centre. -/
theorem eventually_surfCont : ∀ᶠ p₀ : X.Sp 0 in 𝓝 X.center, p₀ ∈ X.O → ∀ {Z : Type} [TopologicalSpace Z] (T' : ∀ q : X'.Sp 0, Z → (surf X' q).S) (T : ∀ p : X.Sp 0, Z → (surf X p).S) (y : Z),
    SurfCont X' id T' (C.f p₀) y →
    (∀ᶠ w : X.Sp 0 × Z in 𝓝 (p₀, y), ∀ hp : w.1 ∈ X.O, ∃ (hq : C.f w.1 ∈ X'.O) (Ψ : Building.Iso (X.glued w.1 hp) (X'.glued (C.f w.1) hq)), C.Over hp hq Ψ ∧ Ψ.φ.φ (T w.1 w.2) = T' (C.f w.1) w.2) →
    SurfCont X id T p₀ y := by
  filter_upwards [C.tendsto_parAt.eventually C.eventually_localLift, C.eventually_iso, C.M.isOpen_U.mem_nhds C.M.mem_U] with p₀ a1 a2 a4 hO Z _ T' T y hT' hT s hs hn e W hW
  obtain ⟨a3, -, -⟩ := a2 hO
  obtain ⟨hq, Ψ, hΨ, h1⟩ := hT.self_of_nhds hO
  -- the point in `X'`
  obtain ⟨s', hs', e'⟩ : ∃ s' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (C.f p₀).1), X'.pr (C.f p₀) s' = T' (C.f p₀) y := X'.exists_pr _ _
  have h2 : Ψ.φ.φ (X.pr p₀ s) = X'.pr (C.f p₀) s' := (congrArg Ψ.φ.φ e.symm).trans (h1.trans e'.symm)
  have hn' : s' ∉ X'.B.punct ∪ (NodedSurface.sigma X'.Y).nodalPts := by
    rintro (h3 | h3)
    · have h4 : X'.pr (C.f p₀) s' ∈ (X'.glued (C.f p₀) hq).data.punct := (glueBuilding_mem_punct (mem_glueDom hq) hs').2 h3
      rw [← h2] at h4
      exact hn (Or.inl ((glueBuilding_mem_punct (mem_glueDom hO) hs).1 ((Ψ.mem_punct _).1 h4)))
    · have h4 : X'.pr (C.f p₀) s' ∈ (X'.glued (C.f p₀) hq).dom.nodalPts := (MultiDisks.mem_nodalPts_glued _).2 ⟨s', h3, (MultiDisks.nodal_mem_dom_iff h3).1 hs', rfl⟩
      rw [← h2] at h4
      obtain ⟨z, a, b, c⟩ := (MultiDisks.mem_nodalPts_glued _).1 ((Ψ.nodal_iff _).1 h4)
      obtain ⟨c₁, z₁⟩ := z
      have h5 := MultiDisks.nodal_mem_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p₀.1) (x := ⟨z₁, mem_nodalPts_sigma.1 a⟩) (((gluePar p₀.1).at_mk ⟨z₁, mem_nodalPts_sigma.1 a⟩).symm.trans b)
      exact hn (Or.inr (MultiDisks.eq_of_proj_eq _ h5 hs c ▸ a))
  obtain ⟨c, q, rfl⟩ := exists_pre C.D.e s'
  have hdom : q ∈ (X'.𝓕.S.G (C.D.e c)).𝒟.dom ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (tauB C.D X'.K (C.parAt p₀) c))) := by
    have h3 := mem_dom' hq hs'
    have h4 : X'.𝓕.parO (C.f p₀) (C.D.e c) = (C.D.g c).μ (C.D.tau X'.K (p₀, C.M.x p₀) c) := (congrFun (C.tr.par_eq _ a3 (r_nonneg hO)) _).trans (C.M.par_apply _ c)
    exact Eq.mp (congrArg (fun o => q ∈ (X'.𝓕.S.G (C.D.e c)).𝒟.dom ((X'.𝓕.T.F (C.D.e c)).c .exponential o)) h4) h3
  obtain ⟨Φ, b1, b3⟩ := a1 c q hdom fun h => hn' (Or.inr (mem_nodalPts_sigma.2 h))
  obtain ⟨t1, t2⟩ := hΨ.of_lift b3.self_of_nhds
  have h3 : X.pr p₀ (Φ (C.parAt p₀, ⟨C.D.e c, q⟩)) = X.pr p₀ s := Ψ.φ.injective (t2.trans h2.symm)
  -- the nearby points
  have h4 := surfCont_pr_of_dom hO t1 s hs hn h3 W hW
  have b1' : Tendsto Φ (𝓝 (C.parAt p₀, ⟨C.D.e c, q⟩)) (𝓝 (Φ (C.parAt p₀, ⟨C.D.e c, q⟩))) := b1
  obtain ⟨U₁, u1, V₁, v1, h5⟩ := mem_nhds_prod_iff.1 h4
  obtain ⟨U₂, u2, V₂, v2, h6⟩ := mem_nhds_prod_iff.1 ((b1'.eventually v1).and b3)
  have hc : Tendsto (fun w : X.Sp 0 × Z => w.1) (𝓝 (p₀, y)) (𝓝 p₀) := continuous_fst.tendsto (p₀, y)
  have t3 : Tendsto (fun w : X.Sp 0 × Z => (C.f w.1, w.2)) (𝓝[{w | w.1 ∈ X.O}] (p₀, y)) (𝓝 (C.f p₀, y)) :=
    Tendsto.prodMk_nhds ((C.continuousWithinAt_f hO a3).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩)) ((continuous_snd.tendsto (p₀, y)).mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_nhdsWithin_iff.1 (t3.eventually (hT' _ hs' hn' e'.symm V₂ v2)), hc.eventually u1, hc.eventually ((C.continuousAt_parAt hO a4).tendsto.eventually u2), hT] with w c1 c2 c3 c4 hw
  obtain ⟨hq', Ψ', d1, d2⟩ := c4 hw
  obtain ⟨s₁, d3, d4⟩ := c1 hw hq'
  obtain ⟨d5, d6⟩ := h6 (mk_mem_prod c3 d3)
  obtain ⟨s₂, d9, d10⟩ := h5 (mk_mem_prod c2 d5) hw
  obtain ⟨-, d11⟩ := d1.of_lift d6
  exact ⟨s₂, d9, Eq.trans (Ψ'.φ.injective (d2.trans (d4.trans d11.symm))) d10⟩

end Change

end SFT.Perturbation

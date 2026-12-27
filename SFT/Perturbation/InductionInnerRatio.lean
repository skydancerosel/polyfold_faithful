import SFT.Perturbation.InductionNearGood
import SFT.Perturbation.DecompositionRatioChange
import SFT.Perturbation.SameShapeData

/-!
# The coordinates of the inner and of the outer decomposition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, D1.7.

Let `y` be a member of a chart `X`, decomposed into pieces `β_b`, and let `X₁` be a chart at a nearby building of the family. At a free puncture of `y` which comes from a free puncture of `β_b` there are two coordinates of the same class: the one of the decomposition, carried by `Θ`, normalized in the chart `X_b`, and the one normalized in the chart `X₁`.
Their quotient is a constant `κ`, and `|κ|` lies between two bounds which do not depend on the point near the centre of `X₁`. This uses that `Θ` depends continuously on the point of the chart, on a circle around the puncture.

* `DecAt`: an exact decomposition of a building isomorphic to the member `x`, with given paired ends `𝒜` and given maps `T_x` on the discs at the other ends.
* `DecAt.endPt_dom`: the discs of the charts at the ends which are not paired lie in the domain of `Θ`.
* **`DecAt.exists_ratio`**: the ratio of the discs of the charts `X₁` and `X_b`.
* **`DecAt.exists_const`**: the constant `κ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]
  {p : Building H 3 (δ.δ 0).δ} [p.Partition]

theorem IsLocalHolIso.comp {X Y Z : NodedSurface} {Θ : X.S → Y.S} {Θ' : Y.S → Z.S} {x : X.S} (h' : IsLocalHolIso Y Z Θ' (Θ x)) (h : IsLocalHolIso X Y Θ x) : IsLocalHolIso X Z (fun x => Θ' (Θ x)) x := by
  have hc := h.mdifferentiableAt.continuousAt
  obtain ⟨V, hV, hi⟩ := h.inj
  obtain ⟨V', hV', hi'⟩ := h'.inj
  refine ⟨?_, V ∩ Θ ⁻¹' V', inter_mem hV (hc hV'), fun a ha b hb hab => hi ha.1 hb.1 (hi' ha.2 hb.2 hab)⟩
  filter_upwards [h.hol, hc.eventually h'.hol] with q ⟨A, a1, a2⟩ ⟨B, b1, b2⟩
  exact ⟨B.comp A, b1.comp q a1, fun v => by
    change B (A _) = _
    rw [a2, b2]; rfl⟩

/-- **An exact decomposition of a building isomorphic to the member `x` of `X`**, whose paired ends are those of `𝒜`, and with `Θ = T_x` on the discs of the charts at the other ends. -/
structure DecAt (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (db : p.floorPieces → DiscFam δ) (σ L : ℝ) (𝒜 : Set (Σ b, (NodedSurface.sigma (Xb b).Y).S)) (T : ∀ (x : X.Sp 0) (b), (NodedSurface.sigma (Xb b).Y).S → (surf X x).S) (x : X.Sp 0) (hx : x ∈ X.O) where
  α : Building H 3 (δ.δ 0).δ
  Ψ₀ : Building.Iso α (X.glued x hx)
  q : ∀ b, (Xb b).Sp 0
  hq : ∀ b, q b ∈ (Xb b).O
  β : p.floorPieces → Building H 3 (δ.δ 0).δ
  Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))
  D : Decomposition stdRho L db β α
  exact : D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b)))
  ratio : ∀ b z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz (q b)
  mem_iff : ∀ e : chartEnds Xb, endAt Ψ e ∈ D.𝔓.A ↔ e.1 ∈ 𝒜
  Θ_eq : ∀ e : chartEnds Xb, e.1 ∉ 𝒜 → ∀ ζ : ℂ, ‖ζ‖ < 1 → Ψ₀.φ.φ (D.Θ (endPt Ψ e ζ)) = T x e.1.1 (((Xb e.1.1).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).symm ζ)

variable {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {db : p.floorPieces → DiscFam δ} {σ L : ℝ} {𝒜 : Set (Σ b, (NodedSurface.sigma (Xb b).Y).S)} {T : ∀ (x : X.Sp 0) (b), (NodedSurface.sigma (Xb b).Y).S → (surf X x).S}

/-- The discs of the charts at different ends are disjoint. -/
theorem endPt_disjoint {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) {e e' : chartEnds Xb} {ζ ζ' : ℂ} (h1 : ‖ζ‖ < 1) (h2 : ‖ζ'‖ < 1) (h : endPt Ψ e ζ = endPt Ψ e' ζ') : e = e' := by
  obtain ⟨⟨b, z⟩, hz⟩ := e
  obtain ⟨⟨b', z'⟩, hz'⟩ := e'
  obtain rfl : b = b' := congrArg Sigma.fst h
  have h3 := (Ψ b).φ.symm.φ.injective (eq_of_heq (Sigma.mk.inj h).2)
  have h4 := MultiDisks.injOn_core _ (free_symm_dom (X := Xb b) (hz := hz) h1.le (q b)) (free_symm_dom (X := Xb b) (hz := hz') h2.le (q b)) h3
  by_contra hne
  refine disjoint_left.1 ((Xb b).𝓕.𝔅.free_disjoint z hz z' hz' fun h => hne ?_) ⟨ζ, mem_closedBall_zero_iff.2 h1.le, rfl⟩ ⟨ζ', mem_closedBall_zero_iff.2 h2.le, h4.symm⟩
  subst h; rfl

namespace DecAt

variable {x : X.Sp 0} {hx : x ∈ X.O} (G : DecAt X Xb db σ L 𝒜 T x hx)

theorem endPt_dom (e : chartEnds Xb) (he : e.1 ∉ 𝒜) {ζ : ℂ} (hζ : ‖ζ‖ < 1) : endPt G.Ψ e ζ ∈ G.D.𝔓.dom (endDiscs G.D.φ) G.D.r univ := by
  refine ⟨mem_univ _, fun e' he' _ hp => absurd he' ?_⟩
  obtain ⟨e₁, rfl⟩ := exists_endAt G.Ψ (G.D.ends he')
  obtain ⟨y, h1, h2, h3⟩ := exists_of_mem_endDiscs hp
  obtain ⟨ζ₁, h4, h5, -⟩ := Decomposition.exists_ratio_end G.exact G.ratio e₁ h3
  rw [(G.D.φ _).left_inv h2] at h5
  obtain rfl := endPt_disjoint G.Ψ hζ h4 (h1.trans h5)
  exact fun h => he ((G.mem_iff e).1 h)

theorem injOn (e : chartEnds Xb) (he : e.1 ∉ 𝒜) {ζ ζ' : ℂ} (h1 : ‖ζ‖ < 1) (h2 : ‖ζ'‖ < 1) (h : G.D.Θ (endPt G.Ψ e ζ) = G.D.Θ (endPt G.Ψ e ζ')) : ζ = ζ' := by
  rcases (G.D.gluing.eq_iff _ (G.endPt_dom e he h1) _ (G.endPt_dom e he h2)).1 h with h | ⟨e', he', -, ⟨h3, -⟩, -⟩
  · exact injOn_endPt G.Ψ e (mem_ball_zero_iff.2 h1) (mem_ball_zero_iff.2 h2) h
  · exfalso
    obtain ⟨e₁, rfl⟩ := exists_endAt G.Ψ (G.D.ends he')
    obtain ⟨y, k1, k2, k3⟩ := exists_of_mem_endDiscs h3
    obtain ⟨ζ₁, h4, h5, -⟩ := Decomposition.exists_ratio_end G.exact G.ratio e₁ k3
    rw [(G.D.φ _).left_inv k2] at h5
    obtain rfl := endPt_disjoint G.Ψ h1 h4 (k1.trans h5)
    exact he ((G.mem_iff e).1 he')

/-- The end `e` goes to a free puncture, if the member has one floor and no trivial cylinders. -/
theorem mem_free (hpl : (X.glued x hx).IsPlain) (e : chartEnds Xb) (he : e.1 ∉ 𝒜) : G.Ψ₀.φ.φ (G.D.Θ (endAt G.Ψ e)) ∈ (X.glued x hx).data.neg ∪ (X.glued x hx).data.pos := by
  refine (G.Ψ₀.mem_free _).2 ?_
  obtain ⟨x', h1, h2⟩ := G.exact.free _ _ (endAt_mem G.Ψ e) fun h => he ((G.mem_iff e).1 h)
  rwa [(hpl.iso G.Ψ₀.symm).cylJoined_eq h2]

variable {X₁ : ChartData δ} {Φ₀ : Building.Iso (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem) (X.glued x hx)}

/-- The point of the member `r` of `X₁`, for a point of the piece `b`. -/
def map (e : chartEnds Xb) {y : NodedSurface} (F : y.Iso (X.glued x hx).dom) (u : ((Xb e.1.1).glued (G.q e.1.1) (G.hq e.1.1)).dom.S) : y.S := F.symm.φ (G.Ψ₀.φ.φ (G.D.Θ ⟨e.1.1, (G.Ψ e.1.1).φ.symm.φ u⟩))

theorem map_symm (e : chartEnds Xb) {y : NodedSurface} (F : y.Iso (X.glued x hx).dom) (w : ℂ) : G.map e F ((bigDisc (G.q e.1.1) (chartEnds_mem e)).symm w) = F.symm.φ (G.Ψ₀.φ.φ (G.D.Θ (endPt G.Ψ e w))) :=
  congrArg (fun u => F.symm.φ (G.Ψ₀.φ.φ (G.D.Θ ⟨e.1.1, (G.Ψ e.1.1).φ.symm.φ u⟩))) (bigDisc_symm (chartEnds_mem e) w)

theorem map_isLocalHolIso (e : chartEnds Xb) (he : e.1 ∉ 𝒜) {y : NodedSurface} (F : y.Iso (X.glued x hx).dom) {w : ℂ} (hw : ‖w‖ < 1) : IsLocalHolIso ((Xb e.1.1).glued (G.q e.1.1) (G.hq e.1.1)).dom y (G.map e F) ((bigDisc (G.q e.1.1) (chartEnds_mem e)).symm w) := by
  have h1 := G.D.isLocalHolIso_dom (G.endPt_dom e he hw)
  have e1 : (G.Ψ e.1.1).φ.symm.φ ((bigDisc (G.q e.1.1) (chartEnds_mem e)).symm w) = (endPt G.Ψ e w).2 := by rw [bigDisc_symm]; rfl
  have h2 := IsLocalHolIso.comp (Θ := (G.Ψ e.1.1).φ.symm.φ) (Θ' := fun y => G.D.Θ ⟨e.1.1, y⟩) (x := (bigDisc (G.q e.1.1) (chartEnds_mem e)).symm w) (by rw [e1]; exact h1) (isLocalHolIso_iso (G.Ψ e.1.1).φ.symm _)
  exact (isLocalHolIso_iso F.symm _).comp ((isLocalHolIso_iso G.Ψ₀.φ _).comp h2)

end DecAt

/-! ## 2. Continuity, in the charts `X₁` -/

section Circle

variable {x₀ : X.Sp 0} {hx₀ : x₀ ∈ X.O} {X₁ : ChartData δ} {Φ₀ : Building.Iso (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem) (X.glued x₀ hx₀)}

/-- **Images of a point under a continuous family**, in the chart `X₁`. -/
theorem SurfCont.eventually_mem {Z : Type} [TopologicalSpace Z] {T : ∀ x : X.Sp 0, Z → (surf X x).S} {y₀ : Z} (hT : SurfCont X id T x₀ y₀) (C : FamChange X₁.toFam X hx₀ Φ₀) {W : Set (NodedSurface.sigma X₁.Y).S} (hW : IsOpen W)
    (hs : ∀ s ∈ W, s ∉ X₁.B.punct ∪ (NodedSurface.sigma X₁.Y).nodalPts) {s₁ : (NodedSurface.sigma X₁.Y).S} (h₁ : s₁ ∈ W) (h : Φ₀.φ.φ (X₁.pr X₁.center s₁) = T x₀ y₀) :
    ∀ᶠ w : X₁.Sp 0 × Z in 𝓝 (X₁.center, y₀), ∀ (hp : w.1 ∈ X₁.toFam.O) (hq : C.f w.1 ∈ X.O) (F : Building.Iso (X₁.toFam.glued w.1 hp) (X.glued (C.f w.1) hq)), C.Over hp hq F → ∃ y₁ ∈ W, F.φ.symm.φ (T (C.f w.1) w.2) = X₁.pr w.1 y₁ := by
  -- the point `s₀` of the chart `X`
  obtain ⟨s₀, hs₀, e0⟩ : ∃ s₀ ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1), X.pr x₀ s₀ = T x₀ y₀ := X.exists_pr _ _
  have hs' : s₀ ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := by
    rintro (h2 | h2)
    · refine hs _ h₁ (Or.inl ?_)
      have h3 : X.pr x₀ s₀ ∈ (X.glued x₀ hx₀).data.punct := (glueBuilding_mem_punct (mem_glueDom hx₀) hs₀).2 h2
      rw [e0, ← h] at h3
      exact (glueBuilding_mem_punct X₁.toFam.center_dom (CenterFam.mem_dom_center (A := X₁.toFam) s₁)).1 ((Φ₀.mem_punct _).1 h3)
    · refine hs _ h₁ (Or.inr ?_)
      have h3 : X.pr x₀ s₀ ∈ (X.glued x₀ hx₀).dom.nodalPts := (MultiDisks.mem_nodalPts_glued _).2 ⟨s₀, h2, (MultiDisks.nodal_mem_dom_iff h2).1 hs₀, rfl⟩
      rw [e0, ← h] at h3
      obtain ⟨z, a, -, b⟩ := (MultiDisks.mem_nodalPts_glued _).1 ((Φ₀.nodal_iff _).1 h3)
      exact CenterFam.pr_center_injective (A := X₁.toFam) b ▸ a
  -- the points of `X₁` over the points near `s₀`
  obtain ⟨Φc, hc⟩ := X₁.exists_isoCenter
  have hcont : ContinuousAt (fun t => Φc.φ.symm.φ (Φ₀.φ.symm.φ (X.pr x₀ t))) s₀ :=
    ContinuousAt.comp (g := fun t => Φc.φ.symm.φ (Φ₀.φ.symm.φ t)) (f := X.pr x₀) (Φc.φ.symm.φ.continuous.comp Φ₀.φ.symm.φ.continuous).continuousAt (MultiDisks.continuousAt_proj _ hs₀)
  have hval : ∀ t y₁, Φ₀.φ.φ (X₁.pr X₁.center y₁) = X.pr x₀ t → Φc.φ.symm.φ (Φ₀.φ.symm.φ (X.pr x₀ t)) = y₁ := fun t y₁ h2 => by
    rw [← h2, show Φ₀.φ.symm.φ (Φ₀.φ.φ (X₁.pr X₁.center y₁)) = X₁.pr X₁.center y₁ from Φ₀.φ.symm_φ_apply _, ← hc]; exact Φc.φ.symm_φ_apply _
  have hn : ∀ᶠ t in 𝓝 s₀, t ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1) ∧ t ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts ∧ Φc.φ.symm.φ (Φ₀.φ.symm.φ (X.pr x₀ t)) ∈ W := by
    have hG : IsOpen (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := (X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl
    obtain ⟨V, v1, v2, -, v3, -⟩ := exists_nbhd_proj X.𝓕.𝔅.𝒟 hs₀ fun h => hs' (Or.inr h)
    refine Filter.Eventually.and (mem_of_superset (v1.mem_nhds v2) (v3.self_of_nhds _ rfl)) (Filter.Eventually.and (hG.mem_nhds hs') (hcont.eventually (hW.mem_nhds ?_)))
    change Φc.φ.symm.φ (Φ₀.φ.symm.φ (X.pr x₀ s₀)) ∈ W
    rw [hval s₀ s₁ (h.trans e0.symm)]; exact h₁
  obtain ⟨C', ⟨c1, c2⟩, c3⟩ := (compact_basis_nhds s₀).mem_iff.1 hn
  obtain ⟨C₁, -, c4, c5⟩ := C.exists_near (C' := C') ⟨c2, fun y hy => (c3 hy).2.1⟩ (fun y hy => (c3 hy).1) hW fun y hy y₁ h2 => by
    have h3 := (c3 hy).2.2
    rwa [hval y y₁ h2] at h3
  have t1 : Tendsto (fun w : X₁.Sp 0 × Z => (C.f w.1, w.2)) (𝓝[{w | w.1 ∈ X₁.toFam.O}] (X₁.center, y₀)) (𝓝 (x₀, y₀)) := by
    refine Tendsto.prodMk_nhds (C.tendsto_f.comp (tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩)) ((continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_nhdsWithin_iff.1 (t1.eventually (hT s₀ hs₀ hs' e0.symm C' c1)), (continuous_fst.tendsto (X₁.center, y₀)).eventually c5] with w d1 d2 hp hq F hF
  obtain ⟨s', d3, d4⟩ := d1 hp hq
  obtain ⟨y₁, d5, d6⟩ := d2 hp hq F hF s' d3
  exact ⟨y₁, c4 d5, (congrArg F.φ.symm.φ d4).trans d6⟩

/-- **The ratio of the discs of the charts.** The bounds `a`, `m` do not depend on the point `r` near the centre of `X₁`. -/
theorem DecAt.exists_ratio (G₀ : DecAt X Xb db σ L 𝒜 T x₀ hx₀) (hpl : (X.glued x₀ hx₀).IsPlain) (C : FamChange X₁.toFam X hx₀ Φ₀) (e : chartEnds Xb) (he : e.1 ∉ 𝒜)
    (hT : ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ≠ 0 → SurfCont X id (fun x => T x e.1.1) x₀ (((Xb e.1.1).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).symm ζ)) :
    ∃ (z₁ : (NodedSurface.sigma X₁.Y).S) (hz₁ : z₁ ∈ X₁.B.neg ∪ X₁.B.pos) (a m : ℝ), 0 < a ∧ ∀ᶠ r in 𝓝 X₁.center, ∀ (hp : r ∈ X₁.toFam.O) (hq : C.f r ∈ X.O) (F : Building.Iso (X₁.toFam.glued r hp) (X.glued (C.f r) hq)), r ∈ X₁.O → C.Over hp hq F → (X.glued (C.f r) hq).IsPlain →
      ∀ G : DecAt X Xb db σ L 𝒜 T (C.f r) hq, G.map e F.φ ((Xb e.1.1).pr (G.q e.1.1) e.1.2) = X₁.pr r z₁ ∧
        ∃ A, a ≤ A ∧ A ≤ m ∧ Tendsto (fun u => ‖bigDisc r hz₁ (G.map e F.φ u)‖ / ‖bigDisc (G.q e.1.1) (chartEnds_mem e) u‖) (𝓝[≠] (Xb e.1.1).pr (G.q e.1.1) e.1.2) (𝓝 A) := by
  set hz := chartEnds_mem e
  set b := e.1.1 with hb
  set z := e.1.2 with hzd
  let θ₀ := G₀.map e Φ₀.φ
  let u₀ : (surf (Xb b) (G₀.q b)).S := (Xb b).pr (G₀.q b) z
  -- the puncture `z₁`
  have h1 : θ₀ u₀ ∈ (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem).data.neg ∪ (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem).data.pos := by
    refine (Φ₀.mem_free _).1 ?_
    rw [show Φ₀.φ.φ (θ₀ u₀) = G₀.Ψ₀.φ.φ (G₀.D.Θ (endAt G₀.Ψ e)) from Φ₀.φ.φ_symm_apply _]
    exact G₀.mem_free hpl e he
  rw [CenterFam.free_glued] at h1
  obtain ⟨z₁, hz₁, h2⟩ := h1
  have h2 : X₁.pr X₁.center z₁ = θ₀ u₀ := h2
  -- the coordinate change at the centre
  set χ₀ : OpenPartialHomeomorph (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem).dom.S ℂ := bigDisc X₁.center hz₁ with hχ₀
  have k1 : (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem).dom.IsHolChart χ₀ (θ₀ u₀) := h2 ▸ bigDisc_hol (p := X₁.center) hz₁
  have sym0 : ∀ q : (Xb b).Sp 0, (bigDisc q hz).symm 0 = (Xb b).pr q z := fun q => by rw [← (bigDisc_hol (p := q) hz).2.1]; exact (bigDisc q hz).left_inv (bigDisc_hol (p := q) hz).1
  have k2 : IsLocalHolIso ((Xb b).glued (G₀.q b) (G₀.hq b)).dom (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem).dom θ₀ u₀ := by
    have := G₀.map_isLocalHolIso e he Φ₀.φ (w := 0) (by rw [norm_zero]; exact one_pos)
    rwa [sym0] at this
  obtain ⟨φ', p1, -, p3⟩ := k2.exists_push_local (bigDisc_hol (p := G₀.q b) hz)
  have d1 := deriv_chart_ne k1 p1
  have t1 : (0 : ℂ) ∈ φ'.target := p1.2.1 ▸ φ'.map_source p1.1
  have t2 : φ'.symm 0 = θ₀ u₀ := by rw [← p1.2.1]; exact φ'.left_inv p1.1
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
  -- the point over the point `w`
  have key : ∀ w : ℂ, ‖w‖ < r → ‖w‖ < 1 → ∃ y₀, Φ₀.φ.φ (X₁.pr X₁.center y₀) = T x₀ b (((Xb b).𝓕.𝔅.free z hz).symm w) ∧ y₀ ∈ (X₁.𝓕.𝔅.free z₁ hz₁).source ∧ X₁.𝓕.𝔅.free z₁ hz₁ y₀ = F w := fun w hw hw1 => by
    have e2 := d5 w (mem_ball_zero_iff.2 hw)
    obtain ⟨y, e3, e4, e5⟩ := exists_of_mem_bigDisc hz₁ e2
    refine ⟨y, ?_, e3, ?_⟩
    · rw [← G₀.Θ_eq e he w hw1]
      have e6 : X₁.pr X₁.center y = Φ₀.φ.symm.φ (G₀.Ψ₀.φ.φ (G₀.D.Θ (endPt G₀.Ψ e w))) := e5.trans ((p3 w).trans (G₀.map_symm e Φ₀.φ w))
      rw [e6]; exact Φ₀.φ.φ_symm_apply _
    · rw [hF]; change _ = χ₀ (φ'.symm w); rw [← e5]
      exact (bigDisc_pr hz₁ e3 e4).1.symm
  have hsp : ∀ c d : ℝ, 0 ≤ c → d ≤ 1 → ∀ s ∈ {y : (NodedSurface.sigma X₁.Y).S | y ∈ (X₁.𝓕.𝔅.free z₁ hz₁).source ∧ c < ‖X₁.𝓕.𝔅.free z₁ hz₁ y‖ ∧ ‖X₁.𝓕.𝔅.free z₁ hz₁ y‖ < d}, s ∉ X₁.B.punct ∪ (NodedSurface.sigma X₁.Y).nodalPts := by
    rintro c d hc hd s ⟨g1, g2, g3⟩ (g4 | g4)
    · have g5 := eq_of_punct_free hz₁ g1 (g3.trans_le hd) g4
      rw [g5, (X₁.𝓕.𝔅.free_hol z₁ hz₁).2.1, norm_zero] at g2
      exact absurd g2 (not_lt.2 hc)
    · exact notMem_nodal_free hz₁ g1 (g3.trans_le hd) g4
  have hcs : ∀ w : ℂ, ‖w‖ < 1 → ContinuousAt ((Xb b).𝓕.𝔅.free z hz).symm w := fun w hw => ((Xb b).𝓕.𝔅.free z hz).continuousAt_symm ((Xb b).𝓕.𝔅.free_target z hz (mem_closedBall_zero_iff.2 hw.le))
  have hloc : ∀ c d : ℝ, 0 ≤ c → d ≤ 1 → ∀ w₀ : ℂ, ‖w₀‖ < r → ‖w₀‖ < 1 → w₀ ≠ 0 → c < ‖F w₀‖ → ‖F w₀‖ < d → ∀ᶠ v : X₁.Sp 0 × ℂ in 𝓝 (X₁.center, w₀),
      ∀ (hp : v.1 ∈ X₁.toFam.O) (hq : C.f v.1 ∈ X.O) (F : Building.Iso (X₁.toFam.glued v.1 hp) (X.glued (C.f v.1) hq)), C.Over hp hq F → ∃ y₁ ∈ {y : (NodedSurface.sigma X₁.Y).S | y ∈ (X₁.𝓕.𝔅.free z₁ hz₁).source ∧ c < ‖X₁.𝓕.𝔅.free z₁ hz₁ y‖ ∧ ‖X₁.𝓕.𝔅.free z₁ hz₁ y‖ < d},
        F.φ.symm.φ (T (C.f v.1) b (((Xb b).𝓕.𝔅.free z hz).symm v.2)) = X₁.pr v.1 y₁ := fun c d hc hd w₀ h3 h4 h5 h6 h7 => by
    obtain ⟨y₀, g1, g2, g3⟩ := key w₀ h3 h4
    have g4 := SFT.SurfCont.eventually_mem (hT w₀ h4 h5) C (isOpen_annulus_free hz₁ c d) (hsp c d hc hd) (s₁ := y₀) ⟨g2, by rw [g3]; exact h6, by rw [g3]; exact h7⟩ g1
    exact (((continuous_fst.tendsto (X₁.center, w₀)).prodMk_nhds ((hcs w₀ h4).tendsto.comp (continuous_snd.tendsto (X₁.center, w₀)))).eventually g4)
  have nρ : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg r7.le]
  have c1 := (isCompact_sphere (0 : ℂ) (ρ / 16)).eventually_forall_of_forall_eventually (P := fun (r : X₁.Sp 0) w => ∀ (hp : r ∈ X₁.toFam.O) (hq : C.f r ∈ X.O) (F : Building.Iso (X₁.toFam.glued r hp) (X.glued (C.f r) hq)), C.Over hp hq F →
      ∃ y₁ ∈ {y : (NodedSurface.sigma X₁.Y).S | y ∈ (X₁.𝓕.𝔅.free z₁ hz₁).source ∧ a < ‖X₁.𝓕.𝔅.free z₁ hz₁ y‖ ∧ ‖X₁.𝓕.𝔅.free z₁ hz₁ y‖ < m}, F.φ.symm.φ (T (C.f r) b (((Xb b).𝓕.𝔅.free z hz).symm w)) = X₁.pr r y₁) (x₀ := X₁.center) fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    obtain ⟨g1, g2⟩ := r3 w (by linarith) hw.le
    exact hloc a m ha0.le r2.le w (by linarith) (by linarith) (fun h => by rw [h, norm_zero] at hw; linarith) g1 g2
  obtain ⟨g1, g2⟩ := r4 (ρ : ℂ) (by rw [nρ]; linarith) (by rw [nρ])
  have c2 := (((continuous_id.prodMk continuous_const).tendsto X₁.center).eventually (hloc m 1 r1.le le_rfl (ρ : ℂ) (by rw [nρ]; exact r5) (by rw [nρ]; exact r6) (fun h => by rw [h, norm_zero] at nρ; linarith) g1 g2) : ∀ᶠ r : X₁.Sp 0 in 𝓝 X₁.center, _)
  refine ⟨z₁, hz₁, a / (ρ / 16), m / (ρ / 16), by positivity, ?_⟩
  filter_upwards [c1, c2] with s f1 f2 hp hq Fs hpO hF' hpl' G
  have ht : closedBall (0 : ℂ) ρ ⊆ (bigDisc (G.q b) hz).target := by rw [bigDisc_target]; exact closedBall_subset_ball r6
  have hr' : ball (0 : ℂ) 1 ⊆ (bigDisc s hz₁).target := (bigDisc_target hz₁).ge
  have hin : ∀ w ∈ closedBall (0 : ℂ) ρ, ‖w‖ < 1 := fun w hw => (mem_closedBall_zero_iff.1 hw).trans_lt r6
  have hΘ : ∀ w ∈ closedBall (0 : ℂ) ρ, IsLocalHolIso ((Xb b).glued (G.q b) (G.hq b)).dom (X₁.toFam.glued s hp).dom (G.map e Fs.φ) ((bigDisc (G.q b) hz).symm w) := fun w hw => G.map_isLocalHolIso e he Fs.φ (hin w hw)
  have hval : ∀ w : ℂ, ‖w‖ < 1 → G.map e Fs.φ ((bigDisc (G.q b) hz).symm w) = Fs.φ.symm.φ (T (C.f s) b (((Xb b).𝓕.𝔅.free z hz).symm w)) := fun w hw => (G.map_symm e Fs.φ w).trans (congrArg Fs.φ.symm.φ (G.Θ_eq e he w hw))
  have hinj : InjOn (fun w => G.map e Fs.φ ((bigDisc (G.q b) hz).symm w)) (closedBall 0 ρ) := fun w hw w' hw' h => by
    have h3 : G.map e Fs.φ ((bigDisc (G.q b) hz).symm w) = G.map e Fs.φ ((bigDisc (G.q b) hz).symm w') := h
    rw [G.map_symm, G.map_symm] at h3
    exact G.injOn e he (hin w hw) (hin w' hw') (G.Ψ₀.φ.φ.injective (Fs.φ.symm.φ.injective h3))
  have hci : ∀ w : ℂ, ‖w‖ = ρ / 16 → G.map e Fs.φ ((bigDisc (G.q b) hz).symm w) ∈ (bigDisc s hz₁).source ∧ a ≤ ‖bigDisc s hz₁ (G.map e Fs.φ ((bigDisc (G.q b) hz).symm w))‖ ∧ ‖bigDisc s hz₁ (G.map e Fs.φ ((bigDisc (G.q b) hz).symm w))‖ < m := fun w hw => by
    obtain ⟨y₁, ⟨g3, g4, g5⟩, g6⟩ := f1 w (mem_sphere_zero_iff_norm.2 hw) hp hq Fs hF'
    obtain ⟨g7, g8⟩ := bigDisc_pr (p := s) hz₁ g3 (g5.trans r2)
    have g9 : G.map e Fs.φ ((bigDisc (G.q b) hz).symm w) = X₁.pr s y₁ := (hval w (by linarith)).trans g6
    have g10 : ‖bigDisc s hz₁ (G.map e Fs.φ ((bigDisc (G.q b) hz).symm w))‖ = ‖X₁.𝓕.𝔅.free z₁ hz₁ y₁‖ := (congrArg (fun u => ‖bigDisc s hz₁ u‖) g9).trans (congrArg norm g7)
    exact ⟨g9.symm ▸ g8, g4.le.trans_eq g10.symm, g10.trans_lt g5⟩
  have hout : ∃ t : ℂ, ρ / 16 < ‖t‖ ∧ ‖t‖ ≤ ρ ∧ G.map e Fs.φ ((bigDisc (G.q b) hz).symm t) ∈ (bigDisc s hz₁).source ∧ m < ‖bigDisc s hz₁ (G.map e Fs.φ ((bigDisc (G.q b) hz).symm t))‖ ∧ ‖bigDisc s hz₁ (G.map e Fs.φ ((bigDisc (G.q b) hz).symm t))‖ < 1 := by
    obtain ⟨y₁, ⟨g3, g4, g5⟩, g6⟩ := f2 hp hq Fs hF'
    have g6 : Fs.φ.symm.φ (T (C.f s) b (((Xb b).𝓕.𝔅.free z hz).symm (ρ : ℂ))) = X₁.pr s y₁ := g6
    obtain ⟨g7, g8⟩ := bigDisc_pr (p := s) hz₁ g3 g5
    refine ⟨ρ, by rw [nρ]; linarith, nρ.le, ?_⟩
    have g9 : G.map e Fs.φ ((bigDisc (G.q b) hz).symm (ρ : ℂ)) = X₁.pr s y₁ := (hval _ (by rw [nρ]; exact r6)).trans g6
    have g10 : ‖bigDisc s hz₁ (G.map e Fs.φ ((bigDisc (G.q b) hz).symm (ρ : ℂ)))‖ = ‖X₁.𝓕.𝔅.free z₁ hz₁ y₁‖ := (congrArg (fun u => ‖bigDisc s hz₁ u‖) g9).trans (congrArg norm g7)
    exact ⟨g9.symm ▸ g8, g4.trans_eq g10.symm, g10.trans_lt g5⟩
  have hρ' : 0 < ρ / 16 := by positivity
  have hd := image_disc (Y := ((Xb b).glued (G.q b) (G.hq b)).dom) (X := (X₁.toFam.glued s hp).dom) (h := bigDisc s hz₁) (φ := bigDisc (G.q b) hz) hr' hρ' (by linarith) r1 r2 ht hΘ hinj (fun w hw => ⟨(hci w hw).1, (hci w hw).2.2⟩) hout 0 (mem_closedBall_self hρ'.le)
  have hd1 : G.map e Fs.φ ((Xb b).pr (G.q b) z) ∈ (bigDisc s hz₁).source := (congrArg (G.map e Fs.φ) (sym0 (G.q b))) ▸ hd.1
  have e2 : G.map e Fs.φ ((Xb b).pr (G.q b) z) = X₁.pr s z₁ := by
    refine eq_of_punct_bigDisc hz₁ hpO hd1 ?_
    refine (Fs.mem_punct _).1 ?_
    have g1 := G.mem_free hpl' e he
    rw [show Fs.φ.φ (G.map e Fs.φ ((Xb b).pr (G.q b) z)) = G.Ψ₀.φ.φ (G.D.Θ (endAt G.Ψ e)) from Fs.φ.φ_symm_apply _]
    exact g1.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  refine ⟨e2, ?_⟩
  exact exists_ratio_circle (Y := ((Xb b).glued (G.q b) (G.hq b)).dom) (X := (X₁.toFam.glued s hp).dom) (Θ := G.map e Fs.φ) (bigDisc_hol (p := G.q b) hz) (by rw [e2]; exact bigDisc_hol (p := s) hz₁) hr' hρ' (by linarith) ha0 r1 r2 ht hΘ hinj hci hout

end Circle

/-! ## 3. The constants -/

/-- The normalization, read in the disc of the member. -/
theorem Perturbation.tendsto_norm_bigDisc {Y : ChartData δ} {d : DiscFam δ} {σ : ℝ} {r : Y.Sp 0} {hr : r ∈ Y.O} {z : (NodedSurface.sigma Y.Y).S} (hz : z ∈ Y.B.neg ∪ Y.B.pos) {x : (Y.glued r hr).dom.S} (hx : x = Y.pr r z) {h : CoordAt (Y.glued r hr).dom x} (hh : h ∈ normDiscs Y d σ r hr x) :
    Tendsto (fun v => ‖h.1 v‖ / ‖bigDisc r hz v‖) (𝓝[≠] x) (𝓝 (Real.exp σ)) := by
  have hχ : (Y.glued r hr).dom.IsHolChart (bigDisc r hz) x := hx ▸ bigDisc_hol (p := r) hz
  have h1 := Y.𝓕.𝔅.free_hol z hz
  have t0 : Tendsto (bigDisc r hz) (𝓝 x) (𝓝 0) := tendsto_chart hχ
  have a1 : ∀ᶠ v in 𝓝 x, Y.𝓕.𝔅.free z hz ((Y.𝓕.𝔅.free z hz).symm (bigDisc r hz v)) = bigDisc r hz v := t0.eventually (eventually_right_inv hz)
  have a2 : ∀ᶠ v in 𝓝 x, Y.pr r ((Y.𝓕.𝔅.free z hz).symm (bigDisc r hz v)) = v := (eventually_left_inv hχ).mono fun v hv => by rw [← bigDisc_symm hz]; exact hv
  have t1 : Tendsto (fun v => (Y.𝓕.𝔅.free z hz).symm (bigDisc r hz v)) (𝓝[≠] x) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((tendsto_chart_symm h1).comp t0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds a2, self_mem_nhdsWithin] with v h2 h3 h4
    refine h3 (h2.symm.trans ?_)
    rw [show (Y.𝓕.𝔅.free z hz).symm (bigDisc r hz v) = z from h4]; exact hx.symm
  refine ((hh.2 z hz hx.symm).comp t1).congr' ?_
  filter_upwards [nhdsWithin_le_nhds a1, nhdsWithin_le_nhds a2] with v h2 h3
  change ‖h.1 (Y.pr r _)‖ / ‖Y.𝓕.𝔅.free z hz _‖ = _
  rw [h2, h3]

section Const

variable {x₀ : X.Sp 0} {hx₀ : x₀ ∈ X.O} {X₁ : ChartData δ} {Φ₀ : Building.Iso (X₁.toFam.glued X₁.toFam.center X₁.toFam.center_mem) (X.glued x₀ hx₀)}

/-- **The constant between the coordinates of the outer and of the inner decomposition** at an end which is not paired: the coordinate normalized with the scale `σ'` in the chart `X₁` is `κ` times the coordinate of the piece, and `a e^{σ' - σ} ≤ |κ| ≤ m e^{σ' - σ}`. The numbers `a`, `m` do not depend on `σ'` and on the point near the centre of `X₁`. -/
theorem DecAt.exists_const (G₀ : DecAt X Xb db σ L 𝒜 T x₀ hx₀) (hpl : (X.glued x₀ hx₀).IsPlain) (C : FamChange X₁.toFam X hx₀ Φ₀) (e : chartEnds Xb) (he : e.1 ∉ 𝒜)
    (hT : ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ≠ 0 → SurfCont X id (fun x => T x e.1.1) x₀ (((Xb e.1.1).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).symm ζ)) {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : Natural V d) :
    ∃ a m : ℝ, 0 < a ∧ ∀ᶠ r in 𝓝 X₁.center, ∀ (hp : r ∈ X₁.toFam.O) (hq : C.f r ∈ X.O) (F : Building.Iso (X₁.toFam.glued r hp) (X.glued (C.f r) hq)) (hpO : r ∈ X₁.O), C.Over hp hq F → (X.glued (C.f r) hq).IsPlain → X₁.glued r hpO ∈ V →
      ∀ G : DecAt X Xb db σ L 𝒜 T (C.f r) hq, G.D.CarriesDiscs d → ∀ (σ' : ℝ) (x : (X₁.glued r hpO).dom.S), x = F.φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ (endAt G.Ψ e))) → ∀ h' ∈ normDiscs X₁ d σ' r hpO x,
        ∃ κ : ℂ, a * Real.exp (σ' - σ) ≤ ‖κ‖ ∧ ‖κ‖ ≤ m * Real.exp (σ' - σ) ∧ ∀ᶠ y in 𝓝 (endAt G.Ψ e).2, h'.1 (F.φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ ⟨e.1.1, y⟩))) = κ * G.D.φ (endAt G.Ψ e) y := by
  obtain ⟨z₁, hz₁, a, m, ha, h1⟩ := G₀.exists_ratio hpl C e he hT
  refine ⟨a, m, ha, ?_⟩
  filter_upwards [h1] with r h1 hp hq F hpO hF hpl' hV G hG σ' x hx h' hh'
  obtain ⟨h2, A, h3, h4, h5⟩ := h1 hp hq F hpO hF hpl' G
  have hend := endAt_mem G.Ψ e
  have hnA : endAt G.Ψ e ∉ G.D.𝔓.A := fun h => he ((G.mem_iff e).1 h)
  have hf : G.D.Θ (endAt G.Ψ e) ∈ G.α.data.neg ∪ G.α.data.pos := (G.Ψ₀.mem_free _).1 (G.mem_free hpl' e he)
  obtain ⟨g, g', b1, b2, b3⟩ := hG _ _ hend hnA hf
  obtain ⟨hφ, b4⟩ := G.D.isDisc _ hend
  obtain ⟨c, hc, b5⟩ := DiscAt.mk_eq.1 (b1.symm.trans b4)
  -- the class `d` on `X₁`
  let W : Building.Iso (X₁.glued r hpO) G.α := F.trans G.Ψ₀.symm
  have hWx : G.D.Θ (endAt G.Ψ e) = W.φ.φ x := by
    rw [hx]; change _ = G.Ψ₀.φ.symm.φ (F.φ.φ (F.φ.symm.φ _))
    rw [show F.φ.φ (F.φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ (endAt G.Ψ e)))) = _ from F.φ.φ_symm_apply _]; exact (G.Ψ₀.φ.symm_φ_apply _).symm
  have key : ∀ x₀, ∀ h' : CoordAt G.α.dom x₀, d G.α x₀ = Perturbation.DiscAt.mk h' → x₀ = W.φ.φ x → ∃ h'' : CoordAt G.α.dom (W.φ.φ x), d G.α (W.φ.φ x) = Perturbation.DiscAt.mk h'' ∧ h''.1 = h'.1 := by
    rintro _ h' h5 rfl; exact ⟨h', h5, rfl⟩
  obtain ⟨g₂, b6, b7⟩ := key _ g' b2 hWx
  have b8 : d (X₁.glued r hpO) x = Perturbation.DiscAt.mk (CoordAt.pull W.φ g₂) := by
    rw [← DiscAt.pull_mk, ← b6]; exact (hd _ _ W hV _ ((W.mem_free x).1 (hWx ▸ hf))).symm
  obtain ⟨c', hc', b9⟩ := DiscAt.mk_eq.1 (hh'.1.symm.trans b8)
  -- the germ
  let Θ₁ : (G.β e.1.1).dom.S → (X₁.glued r hpO).dom.S := fun y => F.φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ ⟨e.1.1, y⟩))
  have hdom := G.endPt_dom e he (ζ := 0) (by rw [norm_zero]; exact one_pos)
  rw [endPt_zero] at hdom
  have hcΘ : ContinuousAt Θ₁ (endAt G.Ψ e).2 := (F.φ.symm.φ.continuous.comp G.Ψ₀.φ.φ.continuous).continuousAt.comp (G.D.isLocalHolIso_dom hdom).mdifferentiableAt.continuousAt
  have hWΘ : ∀ y, W.φ.φ (Θ₁ y) = G.D.Θ ⟨e.1.1, y⟩ := fun y => by
    change G.Ψ₀.φ.symm.φ (F.φ.φ (F.φ.symm.φ _)) = _
    rw [show F.φ.φ (F.φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ ⟨e.1.1, y⟩))) = _ from F.φ.φ_symm_apply _]; exact G.Ψ₀.φ.symm_φ_apply _
  have germ : ∀ᶠ y in 𝓝 (endAt G.Ψ e).2, h'.1 (Θ₁ y) = c' * c * G.D.φ (endAt G.Ψ e) y := by
    have t1 : Tendsto Θ₁ (𝓝 (endAt G.Ψ e).2) (𝓝 x) := by rw [hx]; exact hcΘ
    filter_upwards [t1.eventually b9, b3, b5] with y f1 f2 f3
    have f1 : h'.1 (Θ₁ y) = c' * g₂.1 (W.φ.φ (Θ₁ y)) := f1
    have f2 : g'.1 (G.D.Θ ⟨e.1.1, y⟩) = g.1 y := f2
    have f3 : g.1 y = c * G.D.φ (endAt G.Ψ e) y := f3
    rw [f1, b7, hWΘ, f2, f3, mul_assoc]
  -- the absolute value
  have hnorm : ‖c' * c‖ * Real.exp σ = A * Real.exp σ' := by
    set u₀ : ((Xb e.1.1).glued (G.q e.1.1) (G.hq e.1.1)).dom.S := (Xb e.1.1).pr (G.q e.1.1) e.1.2 with hu₀
    have e1 : (G.Ψ e.1.1).φ.φ (endAt G.Ψ e).2 = u₀ := apply_pieceAt G.Ψ _ _
    have e2 : G.map e F.φ u₀ = x := hx.symm
    have hx1 : x = X₁.pr r z₁ := e2.symm.trans h2
    obtain ⟨k0, h₂, k1, k2⟩ := G.exact.coord _ hend
    have l1 := tendsto_norm_bigDisc hz₁ hx1 hh'
    have l3 := tendsto_norm_bigDisc (chartEnds_mem e) e1 k1
    obtain ⟨k, hk⟩ : ∃ k : ((Xb e.1.1).glued (G.q e.1.1) (G.hq e.1.1)).dom.S → ℂ, k = h₂.1 := ⟨_, rfl⟩
    rw [← hk, e1] at l3
    have t1 : Tendsto (G.map e F.φ) (𝓝[≠] u₀) (𝓝[≠] x) := by
      have m1 := G.map_isLocalHolIso e he F.φ (w := 0) (by rw [norm_zero]; exact one_pos)
      rw [bigDisc_symm, free_symm_zero] at m1
      obtain ⟨V', hV', hi⟩ := m1.inj
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := m1.mdifferentiableAt.continuousAt.tendsto
        rw [show G.map e F.φ ((Xb e.1.1).pr (G.q e.1.1) e.1.2) = x from e2] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds hV', self_mem_nhdsWithin] with u n1 n2 n3
        exact n2 (hi n1 (mem_of_mem_nhds hV') (n3.trans e2.symm))
    have t2 : Tendsto (G.Ψ e.1.1).φ.symm.φ (𝓝 u₀) (𝓝 (endAt G.Ψ e).2) := (G.Ψ e.1.1).φ.symm.φ.continuous.tendsto u₀
    have l4 := (l1.comp t1).mul h5
    have l5 := l3.const_mul ‖c' * c‖
    have : NeBot (𝓝[≠] u₀) := neBot_nhdsNE_surface (X := ((Xb e.1.1).glued (G.q e.1.1) (G.hq e.1.1)).dom) u₀
    have hχ : (X₁.glued r hpO).dom.IsHolChart (bigDisc r hz₁) x := hx1 ▸ bigDisc_hol (p := r) hz₁
    refine (tendsto_nhds_unique (l5.congr' ?_) l4).trans (mul_comm _ _)
    filter_upwards [nhdsWithin_le_nhds (t2.eventually germ), nhdsWithin_le_nhds (t2.eventually k2), t1.eventually self_mem_nhdsWithin, t1.eventually (nhdsWithin_le_nhds (hχ.1 |> (bigDisc r hz₁).open_source.mem_nhds))] with u n1 n2 n3 n4
    have n5 : bigDisc r hz₁ (G.map e F.φ u) ≠ 0 := fun h => n3 ((bigDisc r hz₁).injOn n4 hχ.1 (h.trans hχ.2.1.symm))
    have n1 : h'.1 (G.map e F.φ u) = c' * c * G.D.φ (endAt G.Ψ e) ((G.Ψ e.1.1).φ.symm.φ u) := n1
    have n2 : G.D.φ (endAt G.Ψ e) ((G.Ψ e.1.1).φ.symm.φ u) = k u := n2.trans ((congrArg h₂.1 ((G.Ψ e.1.1).φ.φ_symm_apply u)).trans (congrFun hk.symm u))
    change _ = ‖h'.1 (G.map e F.φ u)‖ / ‖bigDisc r hz₁ (G.map e F.φ u)‖ * (‖bigDisc r hz₁ (G.map e F.φ u)‖ / _)
    rw [n1, n2, norm_mul (c' * c)]
    have n6 := norm_ne_zero_iff.2 n5
    field_simp
  have hκ : ‖c' * c‖ = A * Real.exp (σ' - σ) := by rw [Real.exp_sub, ← mul_div_assoc, ← hnorm, mul_div_assoc, div_self (Real.exp_pos σ).ne', mul_one]
  refine ⟨c' * c, ?_, ?_, germ⟩
  · rw [hκ]; exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  · rw [hκ]; exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

end Const

end SFT

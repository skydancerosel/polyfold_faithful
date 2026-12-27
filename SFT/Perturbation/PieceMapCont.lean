import SFT.Perturbation.PieceMapOne
import SFT.Perturbation.DecompositionContinuous
import SFT.Building.StraightenPieceOps

/-!
# The maps from the pieces depend continuously on the point of the chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 and D1.7.

* **`surfCont_of_continuousAt`**: if the points `s(q, y)` before gluing are continuous at `(q₀, y₀)`, then the family `T_q(y) = [s(q, y)]` is continuous in the sense of `SurfCont`, for every other representative of `T_{q₀}(y₀)`, also in a neck.
* **`exists_surfCont_theta`**: this holds for the maps `θ` of `exists_pieceTheta_off`, at all `(z₀, y)`, `z₀ = (τ, p)` in one neighbourhood of the centre and `y` in the interior of the compact set `K₁`. Here `K₁` may contain a free puncture of the piece which is a free puncture of the building, with its whole disc.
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

/-- The gluing constants are continuous. -/
theorem continuousAt_gluePar_at (X : ChartData δ) {P : Type} [TopologicalSpace P] {x : P → X.Sp 0} {q₀ : P} (hx : ContinuousAt x q₀) (hr : GlueReg (x q₀).1) (c : X.I) (y : nodalPts (X.Y c)) :
    ContinuousAt (fun q => (gluePar (x q).1 c).at' y) q₀ := by
  have h1 : ∀ᶠ q in 𝓝 q₀, (gluePar (x q).1 c).at' y = gluingConst (glPar (x q).1 (Sym2.map (Sigma.mk c) (nodeOf y).1)) := by
    filter_upwards [(continuous_fst.continuousAt.comp hx).tendsto.eventually hr.eventually] with q h
    exact if_pos ((h.lt _).trans (by norm_num))
  refine ContinuousAt.congr_of_eventuallyEq ?_ h1
  exact continuous_gluingConst.continuousAt.comp (ContinuousAt.comp (g := fun u : (GSp δ X.hB X.N) 0 => glPar u (Sym2.map (Sigma.mk c) (nodeOf y).1)) (contDiffAt_glPar X.hB 0 (x := (x q₀).1) hr.mem _).continuousAt (continuous_fst.continuousAt.comp hx))

/-- **Points before gluing which are continuous give continuous maps into the members of a chart.** -/
theorem surfCont_of_continuousAt (X : ChartData δ) {P : Type} [TopologicalSpace P] {x : P → X.Sp 0} {q₀ : P} (hx : ContinuousAt x q₀) (hr : GlueReg (x q₀).1) {Z : Type} [TopologicalSpace Z] {s : P × Z → (NodedSurface.sigma X.Y).S} {y₀ : Z}
    (hs : ContinuousAt s (q₀, y₀)) (hd : s (q₀, y₀) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (x q₀).1)) : SurfCont X x (fun q y => X.pr (x q) (s (q, y))) q₀ y₀ := fun s₀ hs₀ _ h W hW => by
  rcases (MultiDisks.proj_eq_iff _ hd hs₀).1 h with h1 | ⟨c, y, p', q', h1, rfl, h2, h3, h4, h5⟩
  · filter_upwards [hs.eventually (by rw [h1]; exact hW : W ∈ 𝓝 (s (q₀, y₀)))] with w hw _ using ⟨_, hw, rfl⟩
  · -- the other point of the neck
    have hw0 : (X.𝓕.𝔅.𝒟 c).chart y p' ≠ 0 := fun h0 => h2 (by rw [← h5, h0, zero_mul])
    let r : (NodedSurface.sigma X.Y).S → (X.Y c).S := onPiece c p'
    have hrs : ContinuousAt (fun w => r (s w)) (q₀, y₀) := by
      refine ContinuousAt.comp (g := r) ?_ hs
      rw [h1]; exact (contMDiffAt_onPiece (Y := X.Y) c p' p').continuousAt
    have hr0 : r (s (q₀, y₀)) = p' := by rw [h1]; exact onPiece_mk (Y := X.Y) c p' p'
    have hch : ContinuousAt (fun w => (X.𝓕.𝔅.𝒟 c).chart y (r (s w))) (q₀, y₀) := ContinuousAt.comp (g := (X.𝓕.𝔅.𝒟 c).chart y) (by rw [hr0]; exact ((X.𝓕.𝔅.𝒟 c).chart y).continuousAt h3.1) hrs
    have ha : ContinuousAt (fun w : P × Z => (gluePar (x w.1).1 c).at' y) (q₀, y₀) := ContinuousAt.comp (g := fun q => (gluePar (x q).1 c).at' y) (continuousAt_gluePar_at X hx hr c y) continuousAt_fst
    have hdiv : ContinuousAt (fun w : P × Z => (gluePar (x w.1).1 c).at' y / (X.𝓕.𝔅.𝒟 c).chart y (r (s w))) (q₀, y₀) := ha.div hch (by rw [hr0]; exact hw0)
    have hv : (gluePar (x q₀).1 c).at' y / (X.𝓕.𝔅.𝒟 c).chart y (r (s (q₀, y₀))) = (X.𝓕.𝔅.𝒟 c).chart (partner y) q' := by rw [hr0, ← h5, mul_div_cancel_left₀ _ hw0]
    have hpt : ContinuousAt (fun w : P × Z => (⟨c, (X.𝓕.𝔅.𝒟 c).pt (partner y) ((gluePar (x w.1).1 c).at' y / (X.𝓕.𝔅.𝒟 c).chart y (r (s w)))⟩ : (NodedSurface.sigma X.Y).S)) (q₀, y₀) := by
      refine (isOpenEmbedding_pieceMk (Y := X.Y) c).continuous.continuousAt.comp (ContinuousAt.comp (g := ((X.𝓕.𝔅.𝒟 c).chart (partner y)).symm) ?_ hdiv)
      rw [hv]; exact ((X.𝓕.𝔅.𝒟 c).chart (partner y)).symm.continuousAt (((X.𝓕.𝔅.𝒟 c).chart (partner y)).map_source h4.1)
    have hv' : (⟨c, (X.𝓕.𝔅.𝒟 c).pt (partner y) ((gluePar (x q₀).1 c).at' y / (X.𝓕.𝔅.𝒟 c).chart y (r (s (q₀, y₀))))⟩ : (NodedSurface.sigma X.Y).S) = ⟨c, q'⟩ := by
      rw [hv]; exact congrArg _ (((X.𝓕.𝔅.𝒟 c).chart (partner y)).left_inv h4.1)
    have hsc : ∀ᶠ w in 𝓝 (q₀, y₀), s w = ⟨c, r (s w)⟩ := by
      have h6 : ∀ᶠ u in 𝓝 (⟨c, p'⟩ : (NodedSurface.sigma X.Y).S), u = ⟨c, r u⟩ := by
        filter_upwards [(isOpenEmbedding_pieceMk (Y := X.Y) c).isOpen_range.mem_nhds ⟨p', rfl⟩]
        rintro _ ⟨v, rfl⟩
        exact congrArg (Sigma.mk c) (onPiece_mk (Y := X.Y) c p' v).symm
      exact hs.eventually (by rw [h1]; exact h6)
    have ht : ((X.𝓕.𝔅.𝒟 c).chart (partner y)) q' ∈ ((X.𝓕.𝔅.𝒟 c).chart (partner y)).target ∩ ball 0 1 := ⟨((X.𝓕.𝔅.𝒟 c).chart (partner y)).map_source h4.1, mem_ball_zero_iff.2 h4.2⟩
    filter_upwards [hsc, hpt.eventually (by beta_reduce; rw [hv']; exact hW), hdiv.eventually (by beta_reduce; rw [hv]; exact (((X.𝓕.𝔅.𝒟 c).chart (partner y)).open_target.inter isOpen_ball).mem_nhds ht), hrs.eventually (by beta_reduce; rw [hr0]; exact (isOpen_disk (𝒟 := X.𝓕.𝔅.𝒟 c) y 1).mem_nhds h3),
      hch.eventually_ne (by rw [hr0]; exact hw0), ha.eventually_ne h2] with w a1 a2 a3 a4 a5 a6 _
    refine ⟨_, a2, MultiDisks.Rel.proj_eq _ ⟨c, y, r (s w), _, a1, rfl, a6, a4, ⟨((X.𝓕.𝔅.𝒟 c).chart (partner y)).map_target a3.1, ?_⟩, ?_⟩⟩
    · change ‖(X.𝓕.𝔅.𝒟 c).chart (partner y) (((X.𝓕.𝔅.𝒟 c).chart (partner y)).symm _)‖ < 1
      rw [((X.𝓕.𝔅.𝒟 c).chart (partner y)).right_inv a3.1]; exact mem_ball_zero_iff.1 a3.2
    · change _ * (X.𝓕.𝔅.𝒟 c).chart (partner y) (((X.𝓕.𝔅.𝒟 c).chart (partner y)).symm _) = _
      rw [((X.𝓕.𝔅.𝒟 c).chart (partner y)).right_inv a3.1]; exact mul_div_cancel₀ _ a5

variable (X : ChartData δ) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C' : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma X.Y).S}
  (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀) {A : ∀ c, Set (X.Y c).nodes}

/-- **The maps `ϑ ∘ e` of a piece into the members of the chart depend continuously on `(τ, p)`.** `K₁` is a compact set of the piece with `e(K₁)` off the nodal points. There are one neighbourhood `O` of the centre and a family `T` with `T_{(τ,p)}(y) = [ϑ_{(τ,p)}(e(y))]` for `y ∈ K₁`,
which is continuous at `(z₀, y)` for all `z₀ ∈ O` and all `y` in the interior of `K₁`. -/
theorem exists_surfCont_theta (hR : C'.IsRestr X.B e) (hA : ∀ c, ∀ x : nodalPts (X.Y c), nodeOf x ∈ A c → ∀ w ∈ OΛ c, ∀ z, ((D c).Γ x).G (w, z) = z) {K₁ : Set (NodedSurface.sigma Y').S} (hK : IsCompact K₁) (hKn : ∀ y ∈ K₁, e y ∉ (NodedSurface.sigma X.Y).nodalPts) :
    ∃ (T : ∀ z : Λ × X.Sp 0, (NodedSurface.sigma Y').S → (surf X z.2).S) (O : Set (Λ × X.Sp 0)), IsOpen O ∧ (τ₀, X.center) ∈ O ∧
      (∀ z ∈ O, ∀ y ∈ K₁, ∃ q ∈ (X.𝓕.T.F (e y).1).𝒟.dom ((X.𝓕.T.F (e y).1).c .exponential ((S (e y).1).o (splitPar X.𝓕 (e y).1 z))), T z y = X.pr z.2 ⟨(e y).1, q⟩ ∧
        (X.𝓕.T.F (e y).1).𝒟.proj ((X.𝓕.T.F (e y).1).c .exponential ((S (e y).1).o (splitPar X.𝓕 (e y).1 z))) q = (S (e y).1).map (splitPar X.𝓕 (e y).1 z) (e y).2) ∧
      ∀ z ∈ O, ∀ y ∈ interior K₁, SurfCont X Prod.snd T z y := by
  obtain ⟨θ, V, K₀, hV, hV₀, -, -, hθ, -, hval⟩ := exists_pieceTheta_off (L := X.L) (β := X.β) (A := A) S hR hA X.hβ X.v₀ hK (NodedSurface.sigma X.Y).finite_nodalPts Subset.rfl hKn
  obtain ⟨O₁, o1, o2, -, o4⟩ := exists_continuousAt_theta X.v₀ hV hV₀ fun b hb y hy => (hθ b hb y hy).1
  have t2 : Tendsto (fun z : Λ × X.Sp 0 => z.2) (𝓝 (τ₀, X.center)) (𝓝 X.center) := continuous_snd.tendsto _
  have hreg : GlueReg X.center.1 := center_glueReg (𝓕 := X.𝓕) (hB := X.hB) X.v₀
  have hreg' : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), GlueReg z.2.1 := (((continuous_fst.tendsto X.center).comp t2)).eventually hreg.eventually
  have hfm := t2.eventually (X.𝓕.eventually_famPar_mem_of_mem hreg.mem (center_famPar (𝓕 := X.𝓕) (hB := X.hB) X.v₀))
  have ho : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ c, (S c).o (splitPar X.𝓕 c z) = X.𝓕.parO z.2 c := by
    refine eventually_all.2 fun c => (eventually_splitVal (L := X.L) (β := X.β) (S c) X.hβ hreg (center_famPar (𝓕 := X.𝓕) (hB := X.hB) X.v₀) (X.𝓕.famPar_zero X.v₀ c)).mono fun z h => h.2.2.1
  obtain ⟨O₂, p1, p2, p3⟩ := _root_.mem_nhds_iff.1 (((hval.and hreg').and hfm).and ho)
  refine ⟨fun z y => X.pr z.2 (θ (X.𝓕.famPar z.2, z.1) y), O₁ ∩ O₂, o1.inter p2, ⟨o2, p3⟩, fun z hz y hy => ?_, fun z hz y hy => ?_⟩
  · obtain ⟨-, -, q, hq, h1, h2⟩ := (p1 hz.2).1.1.1 y hy
    exact ⟨q, hq, congrArg _ h1, h2⟩
  · obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := p1 hz.2
    refine surfCont_of_continuousAt X continuousAt_snd a2 (s := fun w : (Λ × X.Sp 0) × (NodedSurface.sigma Y').S => θ (X.𝓕.famPar w.1.2, w.1.1) w.2) (o4 z hz.1 y (interior_subset hy)) ?_
    obtain ⟨-, -, q, hq, h1, -⟩ := a1 y (interior_subset hy)
    change θ (X.𝓕.famPar z.2, z.1) y ∈ _
    rw [h1, X.𝓕.gluePar_eq a2 a3]
    rw [a4] at hq
    change q ∈ (X.𝓕.𝔅.𝒟 (e y).1).dom _
    rw [X.𝓕.discs]
    exact hq

end SFT.Perturbation

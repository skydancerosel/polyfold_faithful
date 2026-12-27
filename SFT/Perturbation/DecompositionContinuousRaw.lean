import SFT.Building.VaryGluingLifts
import SFT.Perturbation.DecompositionContinuousMaps
import SFT.Perturbation.DecompositionNear

/-!
# The maps onto the surfaces of a chart depend continuously on the parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 and D1.7.

The surface of the member `p` of a chart is the image of the surface `S` of the centre under a map `Θ_z`, `z = (τ, p)`, given by the maps `ϑ` of the components (`RawTo`, `IsRaw`).

* **`eventually_rawLift`**: for all `z₀` near `(τ₀, centre)` the maps `Θ_z` have continuous lifts to `S` near `(z₀, y₀)`, for all points `y₀` of the part which is used, also in the necks, except the nodal points.
* **`surfCont_of_rawLift`**: if `T_q(y) = Θ_{z(q)}(m(q, y))` with a continuous function `m`, then the family `T` is continuous in the sense of `SurfCont`.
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
  {X : ChartData δ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

/-- **`Θ` has a continuous lift near `(z₀, y₀)`**: `Θ_z(y) = [θ(z, y)]`, with a function `θ` which is continuous at `(z₀, y₀)`. -/
def RawLift (z₀ : Λ × X.Sp 0) (y₀ : (NodedSurface.sigma X.Y).S) : Prop :=
  ∃ θ : (Λ × X.Sp 0) × (NodedSurface.sigma X.Y).S → (NodedSurface.sigma X.Y).S, ContinuousAt θ (z₀, y₀) ∧ ∀ᶠ w in 𝓝 (z₀, y₀), θ w ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar w.1.2.1) ∧ RawTo S w.1 w.2 (θ w)

/-- The points which are used lie in the domains of the components. -/
theorem mem_dom_of_rawDom (Γf : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) {R : ℝ} (hR : ∀ c, R ≤ (S c).r) {z : Λ × X.Sp 0} {c : X.I} {q : (X.Y c).S}
    (hq : (⟨c, q⟩ : (NodedSurface.sigma X.Y).S) ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ) : q ∈ (D c).dom (X.𝓕.T.F c).𝒟 (S c).r ((S c).b (splitPar X.𝓕 c z)) ((splitPar X.𝓕 c z).1, (S c).v (splitPar X.𝓕 c z)) := fun x hx hxd => by
  have h1 := hq.2 (.inl ⟨c, x⟩) ⟨_, rfl⟩ ((S c).cst_ne.2 hx) ((mem_rawDiscs (hB := X.hB) (D := D) (w := rawPar S z) Γf).2 ⟨rfl, hxd⟩)
  refine h1.trans_le ((mul_le_mul_of_nonneg_right (hR c) (norm_nonneg _)).trans_eq ?_)
  exact congrArg (fun u => (S c).r * ‖u‖) (rawDiscs_h (hB := X.hB) Γf)

/-- **The lifts exist** for all `z₀` near `(τ₀, centre)`, at all points which are used and not nodal. -/
theorem eventually_rawLift (Γf : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (hO : ∀ c, IsOpen (OΛ c)) {R : ℝ} (hR : ∀ c, R ≤ (S c).r) : ∀ᶠ z₀ : Λ × X.Sp 0 in 𝓝 (τ₀, X.center),
    ∀ y₀ ∈ (rawPairs X.B (rawConst S z₀)).dom (rawDiscs S Γf z₀) R univ, y₀ ∉ (NodedSurface.sigma X.Y).nodalPts → RawLift S z₀ y₀ := by
  classical
  filter_upwards [eventually_all.2 fun c => (tendsto_splitPar (𝓕 := X.𝓕) (τ₀ := τ₀) X.v₀ c).eventually ((S c).eventually_liftsAt (hO c)),
    (eventually_all.2 fun c => eventually_splitVal (L := X.L) (β := X.β) (S c) X.hβ (center_glueReg (𝓕 := X.𝓕) X.v₀) (center_famPar (𝓕 := X.𝓕) (hB := X.hB) X.v₀) (X.𝓕.famPar_zero X.v₀ c)).eventually_nhds] with z₀ a1 a2 y₀ hy₀ hn
  obtain ⟨c, y₀⟩ := y₀
  obtain ⟨θ, h1, h2⟩ := a1 c y₀ (mem_dom_of_rawDom S Γf hR hy₀) fun h => hn (mem_nodalPts_sigma.2 h)
  have hc : ContinuousAt (splitPar (Λ := Λ) X.𝓕 c) z₀ := continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := z₀.1) (p₀ := z₀.2) (a2.self_of_nhds c).1.mem
  have t1 : Tendsto (fun w : (Λ × X.Sp 0) × (X.Y c).S => (splitPar X.𝓕 c w.1, w.2)) (𝓝 (z₀, y₀)) (𝓝 (splitPar X.𝓕 c z₀, y₀)) := (hc.tendsto.comp (continuous_fst.tendsto (z₀, y₀))).prodMk_nhds (continuous_snd.tendsto (z₀, y₀))
  refine ⟨fun w => ⟨w.2.1, if h : w.2.1 = c then h ▸ θ (splitPar X.𝓕 c w.1, h ▸ w.2.2) else w.2.2⟩, ?_, ?_⟩
  · refine fun W hW => nhds_piece (p := fun w : (Λ × X.Sp 0) × (NodedSurface.sigma X.Y).S => (⟨w.2.1, if h : w.2.1 = c then h ▸ θ (splitPar X.𝓕 c w.1, h ▸ w.2.2) else w.2.2⟩ : (NodedSurface.sigma X.Y).S) ∈ W) ?_
    simp only [↓reduceDIte] at hW ⊢
    exact (((isOpenEmbedding_pieceMk (Y := X.Y) c).continuous.tendsto _).comp (h1.tendsto.comp t1)).eventually hW
  · refine nhds_piece (p := fun w : (Λ × X.Sp 0) × (NodedSurface.sigma X.Y).S => (⟨w.2.1, if h : w.2.1 = c then h ▸ θ (splitPar X.𝓕 c w.1, h ▸ w.2.2) else w.2.2⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar w.1.2.1) ∧
      RawTo S w.1 w.2 ⟨w.2.1, if h : w.2.1 = c then h ▸ θ (splitPar X.𝓕 c w.1, h ▸ w.2.2) else w.2.2⟩) ?_
    simp only [↓reduceDIte]
    filter_upwards [t1.eventually h2, (continuous_fst.tendsto (z₀, y₀)).eventually a2] with w b1 b2
    obtain ⟨g1, g2, g3, -⟩ := b2 c
    refine ⟨?_, c, w.2, _, rfl, rfl, b1.2⟩
    have e1 : (X.𝓕.𝔅.𝒟 c).dom (gluePar w.1.2.1 c) = (X.𝓕.T.F c).𝒟.dom ((X.𝓕.T.F c).c .exponential ((S c).o (splitPar X.𝓕 c w.1))) := by
      rw [gluePar_eq g1 g2, X.𝓕.discs c, g3]; rfl
    change θ (splitPar X.𝓕 c w.1, w.2) ∈ (X.𝓕.𝔅.𝒟 c).dom (gluePar w.1.2.1 c)
    rw [e1]; exact b1.1

variable {S}

/-- **Maps which are given by `Θ` are continuous**: `T_q(y) = Θ_{z(q)}(m(q, y))`, with a function `m` which is continuous at `(q₀, y₀)`. -/
theorem surfCont_of_rawLift {P : Type} [TopologicalSpace P] {Z : Type} [TopologicalSpace Z] {z : P → Λ × X.Sp 0} {T : ∀ q : P, Z → (surf X (z q).2).S} {m : P × Z → (NodedSurface.sigma X.Y).S} {q₀ : P} {y₀ : Z} (hz : ContinuousAt z q₀) (hO : (z q₀).2 ∈ X.O)
    (hm : ContinuousAt m (q₀, y₀)) (hT : ∀ᶠ w : P × Z in 𝓝 (q₀, y₀), (z w.1).2 ∈ X.O → ∀ s, RawTo S (z w.1) (m w) s → T w.1 w.2 = X.pr (z w.1).2 s) (h : RawLift S (z q₀) (m (q₀, y₀))) : SurfCont X (fun q => (z q).2) T q₀ y₀ := by
  obtain ⟨θ, h1, h2⟩ := h
  intro s hs hsn e W hW
  have t1 : Tendsto (fun w : P × Z => (z w.1, m w)) (𝓝 (q₀, y₀)) (𝓝 (z q₀, m (q₀, y₀))) := (hz.tendsto.comp (continuous_fst.tendsto (q₀, y₀))).prodMk_nhds hm
  have h3 := h2.self_of_nhds
  have e1 : X.pr (z q₀).2 (θ (z q₀, m (q₀, y₀))) = X.pr (z q₀).2 s := (hT.self_of_nhds hO _ h3.2).symm.trans e
  have t2 : Tendsto (fun w : P × Z => ((z w.1).2, θ (z w.1, m w))) (𝓝 (q₀, y₀)) (𝓝 ((z q₀).2, θ (z q₀, m (q₀, y₀)))) := ((continuous_snd.tendsto _).comp (hz.tendsto.comp (continuous_fst.tendsto (q₀, y₀)))).prodMk_nhds (h1.tendsto.comp t1)
  filter_upwards [t2.eventually (surfCont_pr_of_dom hO h3.1 s hs hsn e1 W hW), t1.eventually h2, hT] with w a1 a2 a3 hw
  obtain ⟨s', b1, b2⟩ := a1 hw
  exact ⟨s', b1, (a3 hw _ a2.2).trans b2⟩

/-- **`Θ` itself is continuous**, for all `z₀` near `(τ₀, centre)`. -/
theorem eventually_surfCont_raw (Γf : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (hO : ∀ c, IsOpen (OΛ c)) {R : ℝ} (hR : ∀ c, R ≤ (S c).r) {T : ∀ z : Λ × X.Sp 0, (NodedSurface.sigma X.Y).S → (surf X z.2).S}
    (hT : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), z.2 ∈ X.O → ∀ y s, RawTo S z y s → T z y = X.pr z.2 s) : ∀ᶠ z₀ : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), z₀.2 ∈ X.O →
    ∀ y₀ ∈ (rawPairs X.B (rawConst S z₀)).dom (rawDiscs S Γf z₀) R univ, y₀ ∉ (NodedSurface.sigma X.Y).nodalPts → SurfCont X Prod.snd T z₀ y₀ := by
  filter_upwards [eventually_rawLift S Γf hO hR, hT.eventually_nhds] with z₀ a1 a2 hz₀ y₀ hy₀ hn
  exact surfCont_of_rawLift (z := id) (m := Prod.snd) continuousAt_id hz₀ continuousAt_snd (((continuous_fst.tendsto (z₀, y₀)).eventually a2).mono fun w h hw s hs => h hw _ s hs) (a1 y₀ hy₀ hn)

end SFT.Perturbation

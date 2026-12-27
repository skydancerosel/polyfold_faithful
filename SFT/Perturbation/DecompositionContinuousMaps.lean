import SFT.Perturbation.DecompositionContinuous
import SFT.Perturbation.DecompositionCoherent

/-!
# The gluing maps of the pieces depend continuously on the member

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 and D1.7.

`PieceMaps` gives for every member `Ψ(p)` near the centre of a chart a decomposition into the members `Q_{L, b}(τ, p)`. Its gluing map `Θ` is near the inclusions of the pieces, but nothing is said about the dependence of `Θ` on `(τ, p)`.

* `PieceMaps.HasCont`, **`HasPieceCont`**, a statement: the ends which are paired are the same for all `(τ, p)`, and off these ends and the nodal points `Θ` is given by maps which depend continuously on `(τ, p)`.
* `FamChange.exists_lift`: the isomorphisms over a transition of charts on compact sets which may contain free punctures.
* `NearDecompositionContAt`: the statement `NearDecompositionCont` for one chart at `p`; **`nearDecompositionContAt_of_hasPieceCont`**: it follows from `HasPieceCont` at this chart.
* **`nearDecompositionCont_of_hasPieceCont`**: so the decompositions near a building can be chosen such that they depend continuously on the point of the chart (`NearDecompositionCont`).
* `hasPieceCont_refl`: one piece without free punctures.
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

/-! ## 1. The statement -/

/-- **The compact sets on which the gluing maps are controlled**: they contain no nodal points, and no punctures except free punctures which are not in `𝒜`. -/
def CenterFam.OffPairs (A : CenterFam δ) (𝒜 K₁ : Set (NodedSurface.sigma A.Y).S) : Prop :=
  IsCompact K₁ ∧ ∀ y ∈ K₁, y ∉ (NodedSurface.sigma A.Y).nodalPts ∧ (y ∈ A.B.punct → y ∈ A.B.neg ∪ A.B.pos ∧ y ∉ 𝒜)

/-- **The gluing maps depend continuously on `(τ, p)`**, a statement on the pieces `M`. There are sets `𝒜_b` of free punctures of the pieces, such that for every test, all compact sets `K_b` as in `CenterFam.OffPairs` and all large `L` there are maps `T_q : K_b → Ψ(p)`, `q = (τ, p)`, with the following properties.
For `q` near `(τ₀, centre)` there is a decomposition as in `PieceMaps.decomposition`, whose paired ends are the punctures `[z]`, `z ∈ 𝒜_b`, and `Θ([y]) = T_q(y)` on `K_b`. For `q₀` near `(τ₀, centre)` the family `T` is continuous at `(q₀, y)`, if `y ∈ K_b` is not a puncture.

If the end `z ∈ K_b` is joined to a free puncture of `Ψ(p)` through trivial cylinders, then `T_q(y)` lies on these cylinders for `y` near `z`, as long as the necks are glued. -/
def PieceMaps.HasCont {ρ : EndStraightening H} {X : ChartData δ} {K : Type} {A : K → CenterFam δ} {R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop}
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {G : ∀ b, (NodedSurface.sigma (A b).Y).S → Λ × ℂ → ℂ} {τ₀ : Λ} (M : PieceMaps ρ X A R G τ₀) : Prop :=
  ∃ 𝒜 : ∀ b, Set (NodedSurface.sigma (A b).Y).S,
    ∀ (𝒩 : NearTest (fun b => NodedSurface.sigma (A b).Y) (NodedSurface.sigma X.Y) (fun b => (A b).B.punct ∪ (NodedSurface.sigma (A b).Y).nodalPts) R) (K₁ : ∀ b, Set (NodedSurface.sigma (A b).Y).S), (∀ b, (A b).OffPairs (𝒜 b) (K₁ b)) → ∀ᶠ L in atTop,
      ∃ T : ∀ (q : Λ × X.Sp 0) (b), (NodedSurface.sigma (A b).Y).S → (surf X q.2).S,
        (∀ᶠ q : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ hp : q.2 ∈ X.O, ∃ hq : ∀ b, M.Q L b q ∈ (A b).O, ∀ d : K → DiscFam δ,
          (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, ∀ h ∈ (A b).readDiscs (G b) q.1 (M.Q L b q) ((A b).pr (M.Q L b q) z), d b ((A b).glued (M.Q L b q) (hq b)) ((A b).pr (M.Q L b q) z) = DiscAt.mk h) →
          ∃ D : Decomposition ρ L d (fun b => (A b).glued (M.Q L b q) (hq b)) (X.glued q.2 hp), D.IsExact (fun b => (A b).readDiscs (G b) q.1 (M.Q L b q)) ∧
            (∀ b i, ∀ y ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, D.Θ ⟨b, (A b).pr (M.Q L b q) y⟩ = X.pr q.2 s) ∧
            (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, (⟨b, (A b).pr (M.Q L b q) z⟩ : Σ b, ((A b).surf (M.Q L b q)).S) ∈ D.𝔓.A ↔ z ∈ 𝒜 b) ∧
            ∀ b, ∀ y ∈ K₁ b, D.Θ ⟨b, (A b).pr (M.Q L b q) y⟩ = T q b y) ∧
        ∀ᶠ q₀ : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), q₀.2 ∈ X.O → ∀ b, ∀ y ∈ K₁ b, y ∉ (A b).B.punct → SurfCont X Prod.snd (fun q => T q b) q₀ y

/-- **The pieces exist for all coordinates, with gluing maps which depend continuously on the member**: `HasPieceMaps` with `PieceMaps.HasCont`. -/
def HasPieceCont (ρ : EndStraightening H) (X : ChartData δ) {K : Type} (A : K → CenterFam δ) (R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop) : Prop :=
  ∀ (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (G : ∀ b, (NodedSurface.sigma (A b).Y).S → Λ × ℂ → ℂ) (τ₀ : Λ),
    (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, IsHolFam (G b z) τ₀) → ∀ᶠ σ : ℝ in atTop, ∃ M : PieceMaps ρ X A R (fun b z q => G b z q + σ) τ₀, M.HasCont

theorem HasPieceCont.hasPieceMaps {ρ : EndStraightening H} {X : ChartData δ} {K : Type} {A : K → CenterFam δ} {R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop} (h : HasPieceCont ρ X A R) : HasPieceMaps ρ X A R :=
  fun Λ _ _ _ G τ₀ hG => (h Λ G τ₀ hG).mono fun _ ⟨M, _⟩ => ⟨M⟩

attribute [local instance] marksFintype CenterFam.freeFintype

/-- The parameters of the plumbing are continuous. -/
theorem tendsto_gluePar_at {X : ChartData δ} {x₀ : X.Sp 0} (hx : x₀ ∈ X.O) (c : X.I) (e : nodalPts (X.Y c)) : Tendsto (fun x : X.Sp 0 => (gluePar x.1 c).at' e) (𝓝 x₀) (𝓝 ((gluePar x₀.1 c).at' e)) := by
  have hg := X.glueReg hx
  have h3 : ContinuousAt (fun z : X.Sp 0 => glPar z.1 s((⟨c, e.1⟩ : (NodedSurface.sigma X.Y).S), ⟨c, (partner e).1⟩)) x₀ :=
    ContinuousAt.comp (g := fun x : (GSp δ X.hB X.N) 0 => glPar x s((⟨c, e.1⟩ : (NodedSurface.sigma X.Y).S), ⟨c, (partner e).1⟩)) (contDiffAt_glPar X.hB 0 (x := x₀.1) hg.mem _).continuousAt continuous_fst.continuousAt
  refine ((contDiff_gluingConst.continuous.continuousAt.comp h3).congr ?_).tendsto
  filter_upwards [(continuous_fst.tendsto x₀).eventually hg.eventually] with z a using (a.at_eq c e).symm

/-- **The family of the identities is continuous** at all points `y` of the domain which are not nodal points: if `[y] = [s]`, then `s` is `y`, or the other point of a neck which is identified with `y`. -/
theorem surfCont_pr_of_dom {X : ChartData δ} {x₀ : X.Sp 0} (hx : x₀ ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1)) : SurfCont X id (fun x => X.pr x) x₀ y := by
  intro s hs _ e W hW
  rcases (MultiDisks.proj_eq_iff _ hy hs).1 e with rfl | ⟨c, z, y', s', rfl, rfl, hr⟩
  · filter_upwards [(continuous_snd.tendsto (x₀, y)).eventually hW] with w hw _ using ⟨w.2, hw, rfl⟩
  · -- the other point of the neck
    have h0 : (X.𝓕.𝔅.𝒟 c).chart z y' ≠ 0 := left_ne_zero_of_mul (hr.2.2.2 ▸ hr.1)
    have hs' : (X.𝓕.𝔅.𝒟 c).trans (gluePar x₀.1 c) z y' = s' := by
      change ((X.𝓕.𝔅.𝒟 c).chart (partner z)).symm _ = s'
      rw [← hr.2.2.2, mul_div_cancel_left₀ _ h0]; exact ((X.𝓕.𝔅.𝒟 c).chart (partner z)).left_inv hr.2.2.1.1
    have hlt : ‖(gluePar x₀.1 c).at' z‖ < ‖(X.𝓕.𝔅.𝒟 c).chart z y'‖ := by
      rw [← hr.2.2.2, norm_mul]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 h0) hr.2.2.1.2
    have hch : ContinuousAt ((X.𝓕.𝔅.𝒟 c).chart z) y' := ((X.𝓕.𝔅.𝒟 c).chart z).continuousAt hr.2.1.1
    have ta : Tendsto (fun w : X.Sp 0 × (X.Y c).S => (gluePar w.1.1 c).at' z) (𝓝 (x₀, y')) (𝓝 ((gluePar x₀.1 c).at' z)) := (tendsto_gluePar_at hx c z).comp (continuous_fst.tendsto (x₀, y'))
    have tc : Tendsto (fun w : X.Sp 0 × (X.Y c).S => (X.𝓕.𝔅.𝒟 c).chart z w.2) (𝓝 (x₀, y')) (𝓝 ((X.𝓕.𝔅.𝒟 c).chart z y')) := hch.tendsto.comp (continuous_snd.tendsto (x₀, y'))
    have tq := ta.div tc h0
    have hq : (gluePar x₀.1 c).at' z / (X.𝓕.𝔅.𝒟 c).chart z y' = (X.𝓕.𝔅.𝒟 c).chart (partner z) s' := by rw [← hr.2.2.2, mul_div_cancel_left₀ _ h0]
    have tt : Tendsto (fun w : X.Sp 0 × (X.Y c).S => (X.𝓕.𝔅.𝒟 c).trans (gluePar w.1.1 c) z w.2) (𝓝 (x₀, y')) (𝓝 s') := by
      have h1 : ContinuousAt ((X.𝓕.𝔅.𝒟 c).chart (partner z)).symm ((gluePar x₀.1 c).at' z / (X.𝓕.𝔅.𝒟 c).chart z y') := ((X.𝓕.𝔅.𝒟 c).chart (partner z)).continuousAt_symm (hq ▸ ((X.𝓕.𝔅.𝒟 c).chart (partner z)).map_source hr.2.2.1.1)
      have h2 := h1.tendsto.comp tq
      rw [show ((X.𝓕.𝔅.𝒟 c).chart (partner z)).symm ((gluePar x₀.1 c).at' z / (X.𝓕.𝔅.𝒟 c).chart z y') = s' from hs'] at h2
      exact h2
    refine nhds_piece (p := fun w : X.Sp 0 × (NodedSurface.sigma X.Y).S => id w.1 ∈ X.O → ∃ s' ∈ W, X.pr w.1 w.2 = X.pr (id w.1) s') ?_
    have tW : Tendsto (fun w : X.Sp 0 × (X.Y c).S => (⟨c, (X.𝓕.𝔅.𝒟 c).trans (gluePar w.1.1 c) z w.2⟩ : (NodedSurface.sigma X.Y).S)) (𝓝 (x₀, y')) (𝓝 ⟨c, s'⟩) := ((isOpenEmbedding_pieceMk (Y := X.Y) c).continuous.tendsto s').comp tt
    filter_upwards [tW.eventually hW, ta.eventually_ne hr.1, tc.norm.eventually_lt_const hr.2.1.2, ta.norm.eventually_lt tc.norm hlt, (continuous_snd.tendsto (x₀, y')).eventually (((X.𝓕.𝔅.𝒟 c).chart z).open_source.mem_nhds hr.2.1.1)] with w a1 a2 a3 a4 a5 _
    exact ⟨_, a1, congrArg (Sigma.mk c) (SmallDiskStructure.RelAt.proj_eq (SmallDiskStructure.relAt_trans a2 ⟨a5, a3⟩ a4))⟩

/-- **Example**: one piece without free punctures; `T` is the identity. -/
theorem hasPieceCont_refl (ρ : EndStraightening H) (X : ChartData δ) (h0 : X.B.neg ∪ X.B.pos = ∅) : HasPieceCont ρ X (K := Unit) (fun _ => X.toFam) fun _ y s => y = s := fun Λ _ _ _ G τ₀ _ =>
  Eventually.of_forall fun σ => ⟨.refl ρ X h0 (fun b z q => G b z q + σ) τ₀, fun _ => ∅, fun 𝒩 K₁ hK₁ => by
    filter_upwards [(PieceMaps.refl ρ X h0 (fun b z q => G b z q + σ) τ₀).decomposition 𝒩] with L _
    have hcore : ∀ᶠ q : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ y ∈ K₁ (), y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.2.1) := by
      have h1 : X.toFam.Core (K₁ ()) := ⟨(hK₁ ()).1, fun y hy h => h.elim (fun h => by
        have h2 : y ∈ X.B.neg ∪ X.B.pos := (((hK₁ ()).2 y hy).2 h).1
        rw [h0] at h2; exact h2) ((hK₁ ()).2 y hy).1⟩
      exact ((continuous_snd.tendsto (τ₀, X.center)).eventually (CenterFam.visible_center h1)).mono fun q h y hy => (h y hy).1
    refine ⟨fun q _ y => X.pr q.2 y, Eventually.of_forall fun q hp => ?_, ?_⟩
    · have h1 : (X.glued q.2 hp).data.neg ∪ (X.glued q.2 hp).data.pos = ∅ := by rw [free_glued, h0, image_empty]; rfl
      refine ⟨fun _ => (mem_toFam hp).choose, fun d _ => ⟨Decomposition.single ρ L (d ()) (X.glued q.2 hp) h1, Decomposition.single_isExact ρ L (d ()) _ h1 _, fun b i y hy => ⟨y, 𝒩.mem b i y hy y rfl, rfl⟩, fun b z hz => ?_, fun _ _ _ => rfl⟩⟩
      have hz : z ∈ X.B.neg ∪ X.B.pos := hz
      rw [h0] at hz; exact hz.elim
    · filter_upwards [hcore] with q₀ h hO b y hy _ s hs hn e W hW
      have h1 : Tendsto (fun w : (Λ × X.Sp 0) × (NodedSurface.sigma X.Y).S => (w.1.2, w.2)) (𝓝 (q₀, y)) (𝓝 (q₀.2, y)) := ((continuous_snd.comp continuous_fst).prodMk continuous_snd).tendsto (q₀, y)
      exact h1.eventually (surfCont_pr_of_dom hO (h y hy) s hs hn e W hW)⟩

/-! ## 2. The isomorphisms over a transition -/

section Lift

variable {A : CenterFam δ} {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')}

/-- The free punctures of the second chart correspond to those of the centre. -/
theorem CenterFam.exists_punct_symm (Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')) {z' : (NodedSurface.sigma X'.Y).S} (hz' : z' ∈ X'.B.neg ∪ X'.B.pos) :
    ∃ z ∈ A.B.neg ∪ A.B.pos, Φ₀.φ.φ (A.pr A.center z) = X'.pr p₀' z' := by
  have h1 : X'.pr p₀' z' ∈ (X'.glued p₀' hp').data.neg ∪ (X'.glued p₀' hp').data.pos := by rw [SFT.Perturbation.free_glued]; exact mem_image_of_mem _ hz'
  have h2 := image_free Φ₀.symm h1
  rw [CenterFam.free_glued] at h2
  obtain ⟨z, a, b⟩ := h2
  exact ⟨z, a, (congrArg Φ₀.φ.φ b).trans (Φ₀.φ.φ_symm_apply _)⟩

/-- **The isomorphisms map `[z]` to `[z']`**, if the free punctures `z`, `z'` correspond to each other at the centre. -/
theorem FamChange.eventually_punct (C : FamChange A X' hp' Φ₀) {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) {z' : (NodedSurface.sigma X'.Y).S} (hz' : z' ∈ X'.B.neg ∪ X'.B.pos) (h0 : Φ₀.φ.φ (A.pr A.center z) = X'.pr p₀' z') :
    ∀ᶠ p in 𝓝 A.center, ∀ (hp : p ∈ A.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.Over hp hq Ψ → Ψ.φ.φ (A.pr p z) = X'.pr (C.f p) z' := by
  obtain ⟨c, κ, -, -, -, h⟩ := C.exists_read hz hz' h0
  filter_upwards [h] with p h hp hq Ψ hΨ
  obtain ⟨h1, h2⟩ := h hp
  have h3 := (h2 hq Ψ hΨ).self_of_nhds
  rw [show κ (C.M.theta p c, 0) = 0 from h1.2.1, CenterFam.free_symm_zero hz, free_symm_zero hz'] at h3
  exact h3

/-- **The isomorphisms over the transition on a compact set off the nodal points**, which may contain punctures: `Ψ_p⁻¹([y]) = [θ_b(y)]` for the parameters `b` of `p`, and `θ` is continuous. -/
theorem FamChange.exists_lift (C : FamChange A X' hp' Φ₀) {C' : Set (NodedSurface.sigma X'.Y).S} (hC' : IsCompact C') (hn : ∀ y ∈ C', y ∉ (NodedSurface.sigma X'.Y).nodalPts) (hd : ∀ y ∈ C', y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) :
    ∃ θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma A.Y).S, (∀ y ∈ C', θ C.b₀ y ∉ (NodedSurface.sigma A.Y).nodalPts ∧ (y ∈ X'.B.punct ↔ θ C.b₀ y ∈ A.B.punct) ∧ Φ₀.φ.φ (A.pr A.center (θ C.b₀ y)) = X'.pr p₀' y) ∧
      ∀ᶠ b in 𝓝 C.b₀, ∀ y ∈ C', ContinuousAt (fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (b, y) ∧
        ∀ (p : A.Sp 0) (hp : p ∈ A.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.parAt p = b → C.Over hp hq Ψ → Ψ.φ.symm.φ (X'.pr (C.f p) y) = A.pr p (θ b y) := by
  obtain ⟨θ, h1, h2⟩ := exists_liftMap (D := C.D) (K' := X'.K) X'.pts_subset (A.center_param) (CenterFam.plumb_center A) hC' fun x hx => ⟨Change.mem_dom' hp' (hd x hx), fun h => hn x hx (mem_nodalPts_sigma.2 h)⟩
  change ∀ x ∈ C', θ C.b₀ x ∉ _ at h1
  change ∀ᶠ b in 𝓝 C.b₀, _ at h2
  have h0 := h2.self_of_nhds
  refine ⟨θ, fun y hy => ⟨h1 y hy, (C.lift_center (hd y hy) (h0 y hy).2).1, ?_⟩, ?_⟩
  · obtain ⟨c, q, x, rfl, e2, h1, h2⟩ := (h0 y hy).2
    rw [e2]
    have hq := Change.mem_dom' hp' (hd _ hy)
    obtain ⟨⟨c₁, ζ⟩, hζ⟩ := C.S.ψ.φ.surjective (X'.𝓕.T.pr (X'.𝓕.parO p₀') (C.D.e c) q)
    obtain ⟨y₁, hy₁, rfl⟩ := GluingRel.exists_rep (G := (A.𝓕.S.G c₁).𝒟.plumb _) ζ
    obtain rfl : c₁ = c := C.D.e.injective (congrArg Sigma.fst ((C.D.eq c₁ _).symm.trans hζ))
    have h3 := C.D.start_apply (K' := X'.K) X'.pts_subset (A.center_param) c₁ (y := y₁) (q := q) hq hζ
    have h4 : (C.D.g c₁).inv (tauB C.D X'.K C.b₀ c₁) ((X'.𝓕.S.G (C.D.e c₁)).𝒟.proj ((X'.𝓕.T.F (C.D.e c₁)).c .exponential ((C.D.g c₁).μ (tauB C.D X'.K C.b₀ c₁))) q) = (A.𝓕.S.G c₁).𝒟.proj _ y₁ := by
      have h5 := (PtGerm.inv_apply (C.D.g c₁) (C.M.germ A.center C.M.mem_U _ (C.M.mem_V _ C.M.mem_U) c₁)).1
      rw [C.M.start] at h5
      exact (congrArg _ h3).symm.trans (h5 _)
    have hz : ∀ x, (GluingProfile.exponential.par (tauB C.D X'.K C.b₀ c₁).1).at' x = 0 := fun x => CenterFam.plumb_center A c₁ x
    obtain rfl : x = y₁ := (proj_inj_zero hz).1 (h2.trans h4)
    exact (C.start c₁ x (C.D.e c₁) q).2 hζ
  · filter_upwards [h2] with b h y hy
    refine ⟨(h y hy).1.continuousAt, ?_⟩
    rintro p hp hq Ψ rfl hΨ
    obtain ⟨c, q, x, rfl, e2, -, h3⟩ := (h y hy).2
    rw [e2, ← (hΨ c x q).2 h3.symm]
    exact Ψ.φ.symm_φ_apply _

end Lift

/-! ## 3. The decompositions near a building -/

/-- The closed disc `|h_z| ≤ 1` at a free puncture contains no nodal point, and no puncture except `z`. -/
theorem closedDisc_special {X : ChartData δ} {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ (X.𝓕.𝔅.free z hz).symm '' closedBall 0 1) : y ∉ (NodedSurface.sigma X.Y).nodalPts ∧ (y ∈ X.B.punct → y = z) := by
  have hn : y ∉ (NodedSurface.sigma X.Y).nodalPts := fun h => by
    refine disjoint_left.1 (X.𝓕.𝔅.free_nodal z hz y.1 ⟨y.2, mem_nodalPts_sigma.1 h⟩) hy ⟨y.2, ?_, rfl⟩
    have h4 := SmallDiskStructure.isHolChart (𝒟 := X.𝓕.𝔅.𝒟 y.1) ⟨y.2, mem_nodalPts_sigma.1 h⟩
    exact ⟨h4.1, by rw [h4.2.1, norm_zero]; exact zero_le_one⟩
  refine ⟨hn, fun hp => ?_⟩
  rcases free_or_nodal (Or.inl hp : y ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) with h3 | h3
  · by_contra h4
    have h5 := X.𝓕.𝔅.free_hol y h3
    refine disjoint_left.1 (X.𝓕.𝔅.free_disjoint z hz y h3 (Ne.symm h4)) hy ⟨0, mem_closedBall_self zero_le_one, ?_⟩
    rw [← h5.2.1]; exact (X.𝓕.𝔅.free y h3).left_inv h5.1
  · exact absurd (mem_nodalPts_sigma.2 h3) hn

/-- **The statement `NearDecompositionCont` for one chart `X` at `p`** and one isomorphism `Φ`. -/
def NearDecompositionContAt [CompactSpace Q] (ρ : EndStraightening H) {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (db : p.floorPieces → DiscFam δ) : Prop :=
  ∀ (Xb : p.floorPieces → ChartData δ) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop,
      ∃ (𝒜 : Set (Σ b, (NodedSurface.sigma (Xb b).Y).S)) (T : ∀ (x : X.Sp 0) (b), (NodedSurface.sigma (Xb b).Y).S → (surf X x).S),
        (∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
          ∃ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), (∀ b, q b ∈ U b) ∧
            ∃ D : Decomposition ρ L db β α, D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ ∧
              ∀ b z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), ((⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) z)⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.A ↔ (⟨b, z⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∈ 𝒜) ∧
                ((⟨b, z⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∉ 𝒜 → ∀ y ∈ ((Xb b).𝓕.𝔅.free z hz).source, ‖(Xb b).𝓕.𝔅.free z hz y‖ < 1 → Ψ₀.φ.φ (D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)⟩) = T x b y)) ∧
        ∀ᶠ x₀ in 𝓝 X.center, x₀ ∈ X.O → ∀ b z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), (⟨b, z⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∉ 𝒜 →
          ∀ y ∈ ((Xb b).𝓕.𝔅.free z hz).source, ‖(Xb b).𝓕.𝔅.free z hz y‖ < 1 → y ≠ z → SurfCont X id (fun x => T x b) x₀ y

set_option maxHeartbeats 3200000 in
/-- **The decompositions near `p` depend continuously on the point of the chart**, for one chart `X` at `p` and one isomorphism `Φ`, if there are families `A_b` at the pieces which give the decompositions for discs with free parameters, with gluing maps which depend continuously on the member (`HasPieceCont`).
The parameters of the discs `d_b` are functions `τ(x)` of the point `x`, and the charts of the pieces are reached by the transitions; both are continuous. -/
theorem nearDecompositionContAt_of_hasPieceCont [CompactSpace Q] (ρ : EndStraightening H) {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {d : p.floorPieces → DiscFam δ}
    (hd : ∀ b, IsDiscField (V b) (d b)) (hV : ∀ b, p.piece b ∈ V b)
    (hM : ∃ (A : p.floorPieces → CenterFam δ) (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem)), HasPieceCont ρ X A (famRel Φ ΦA)) :
    NearDecompositionContAt ρ Φ d := by
  classical
  intro Xb Φb hXb
  obtain ⟨A, ΦA, hM⟩ := hM
  let Φ' : ∀ b, Building.Iso ((A b).glued (A b).center (A b).center_mem) ((Xb b).glued (Xb b).center (Xb b).center_mem) := fun b => (ΦA b).symm.trans (Φb b)
  have hR : ∀ b y₀ y s, (Φ' b).φ.φ ((A b).pr (A b).center y₀) = (Xb b).pr (Xb b).center y → famRel Φ ΦA b y₀ s → pieceRel Φ Φb b y s := fun b y₀ y s h hs => by
    have h1 : (Φb b).φ.symm.φ ((Xb b).pr (Xb b).center y) = (ΦA b).φ.symm.φ ((A b).pr (A b).center y₀) := by rw [← h]; exact (Φb b).φ.symm_φ_apply _
    change X.pr X.center s = Φ.φ.φ (p.pieceIncl b _)
    rw [h1]; exact hs
  have hV' : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  let C : ∀ b, FamChange (A b) (Xb b) (Xb b).center_mem (Φ' b) := fun b => (FamChange.nonempty _ (Φ' b)).some
  choose m K₁ 𝒰 l G a1 a2 a3 a4 a5 using fun b => (C b).exists_normForm (d := d b) fun z' hz' => (hd b).form (Xb b) (hV' b) z' hz'
  let τ₀ : ∀ b, ∀ i, Fin (m b i) → ℝ := fun b => l b ((A b).𝓕.famPar (A b).center) ((A b).uOf (A b).center)
  let G' : ∀ b, (NodedSurface.sigma (A b).Y).S → (∀ b, ∀ i, Fin (m b i) → ℝ) × ℂ → ℂ := fun b z q => G b z (q.1 b, q.2)
  have hG' : ∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, IsHolFam (G' b z) τ₀ := fun b z hz =>
    (a4 b z hz).comp_par (π := fun w : ∀ b, ∀ i, Fin (m b i) → ℝ => w b) rfl (Eventually.of_forall fun w => ((contDiff_pi.1 contDiff_id) b).contDiffAt)
  -- the corresponding punctures
  choose cz hcz hcz' using fun b (z' : ((Xb b).B.neg ∪ (Xb b).B.pos : Set (NodedSurface.sigma (Xb b).Y).S)) => CenterFam.exists_punct_symm (Φ' b) z'.2
  filter_upwards [hM _ G' τ₀ hG'] with σ hσ U hU 𝒩
  obtain ⟨M, 𝒜, hcont⟩ := hσ
  obtain ⟨K', 𝒱, lam, Cτ, b1, b2, b3, b4, -, b5⟩ := M.exists_solution a1 a2 a3 fun _ => rfl
  let q : X.Sp 0 → (∀ b, ∀ i, Fin (m b i) → ℝ) × X.Sp 0 := fun p => (lam (X.𝓕.famPar p) (uOf p), p)
  have hqc : ∀ x₀ ∈ X.O, (X.𝓕.famPar x₀, uOf x₀) ∈ 𝒱 → Tendsto q (𝓝 x₀) (𝓝 (q x₀)) := fun x₀ h1 h2 =>
    ((b2.contDiffAt le_rfl (Change.isFam_uOf X b1 h1) h2).continuousAt.tendsto).prodMk_nhds tendsto_id
  have hq₀ : Tendsto q (𝓝 X.center) (𝓝 (τ₀, X.center)) := by
    have := hqc _ X.center_mem b3
    rwa [show q X.center = (τ₀, X.center) from Prod.ext b4 rfl] at this
  have b3' := X.toFam.eventually_mem b1 b2.dom b3
  -- the transitions at the pieces
  have t1 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, ∀ hx : x ∈ (A b).O, ∃ (hq : (C b).f x ∈ (Xb b).O) (Ψ : Building.Iso ((A b).glued x hx) ((Xb b).glued ((C b).f x) hq)), (C b).Over hx hq Ψ := fun b =>
    (C b).eventually_iso.mono fun x h hx => (h hx).2.2
  have t2 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, x ∈ (A b).O → ∀ hq : (C b).f x ∈ (Xb b).O, (Xb b).glued ((C b).f x) hq ∈ V b := fun b =>
    eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually ((hd b).near (Xb b) (hV' b)))
  have t3 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, x ∈ (A b).O → (C b).f x ∈ U b := fun b => eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually (hU b))
  have t5 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, ∀ (z' : ((Xb b).B.neg ∪ (Xb b).B.pos : Set (NodedSurface.sigma (Xb b).Y).S)) (hp : x ∈ (A b).O) (hq : (C b).f x ∈ (Xb b).O) (Ψ : Building.Iso ((A b).glued x hp) ((Xb b).glued ((C b).f x) hq)), (C b).Over hp hq Ψ →
      Ψ.φ.φ ((A b).pr x (cz b z')) = (Xb b).pr ((C b).f x) z'.1 := fun b => by
    have : Finite ((Xb b).B.neg ∪ (Xb b).B.pos : Set (NodedSurface.sigma (Xb b).Y).S) := ((Xb b).hB.finite_neg.union (Xb b).hB.finite_pos).to_subtype
    exact eventually_all.2 fun z' => (C b).eventually_punct (hcz b z') z'.2 (hcz' b z')
  -- the discs at the ends which are not paired
  let Cd : ∀ b, Set (NodedSurface.sigma (Xb b).Y).S := fun b => ⋃ z' : ((Xb b).B.neg ∪ (Xb b).B.pos : Set (NodedSurface.sigma (Xb b).Y).S), ⋃ _ : cz b z' ∉ 𝒜 b, ((Xb b).𝓕.𝔅.free z'.1 z'.2).symm '' closedBall 0 1
  have hCd : ∀ b, IsCompact (Cd b) := fun b => by
    have : Finite ((Xb b).B.neg ∪ (Xb b).B.pos : Set (NodedSurface.sigma (Xb b).Y).S) := ((Xb b).hB.finite_neg.union (Xb b).hB.finite_pos).to_subtype
    exact isCompact_iUnion fun z' => isCompact_iUnion fun _ => (isCompact_closedBall 0 1).image_of_continuousOn (((Xb b).𝓕.𝔅.free z'.1 z'.2).continuousOn_symm.mono ((Xb b).𝓕.𝔅.free_target z'.1 z'.2))
  have hCd' : ∀ b, ∀ y ∈ Cd b, ∃ z' : ((Xb b).B.neg ∪ (Xb b).B.pos : Set (NodedSurface.sigma (Xb b).Y).S), cz b z' ∉ 𝒜 b ∧ y ∈ ((Xb b).𝓕.𝔅.free z'.1 z'.2).symm '' closedBall 0 1 := fun b y hy => by
    obtain ⟨z', h1, h2⟩ := mem_iUnion₂.1 hy; exact ⟨z', h1, h2⟩
  have hCdn : ∀ b, ∀ y ∈ Cd b, y ∉ (NodedSurface.sigma (Xb b).Y).nodalPts := fun b y hy => by
    obtain ⟨z', -, h2⟩ := hCd' b y hy; exact (closedDisc_special z'.2 h2).1
  choose θ e1 e2 using fun b => (C b).exists_lift (hCd b) (hCdn b) fun y _ => (show y ∈ MultiDisks.dom (Xb b).toFam.𝓕.𝔅.𝒟 (gluePar (Xb b).toFam.center.1) from by
    rw [(Xb b).toFam.gluePar_center_zero]; exact fun x hx => absurd rfl hx)
  -- the compact sets on the families `A_b`
  let Bad : ∀ b, Set (NodedSurface.sigma (A b).Y).S := fun b => (NodedSurface.sigma (A b).Y).nodalPts ∪ ((A b).B.punct \ (((A b).B.neg ∪ (A b).B.pos) \ 𝒜 b))
  have hBad : ∀ b, IsOpen (Bad b)ᶜ := fun b => ((NodedSurface.sigma (A b).Y).finite_nodalPts.isClosed.union ((A b).hB.finite_punct.subset sdiff_subset).isClosed).isOpen_compl
  have hθc : ∀ b, ∀ y ∈ Cd b, Tendsto (fun z : (C b).Par × (NodedSurface.sigma (Xb b).Y).S => θ b z.1 z.2) (𝓝 ((C b).b₀, y)) (𝓝 (θ b (C b).b₀ y)) := fun b y hy => ((e2 b).self_of_nhds y hy).1.tendsto
  have hθB : ∀ b, ∀ y ∈ Cd b, θ b (C b).b₀ y ∉ Bad b := fun b y hy h => by
    obtain ⟨f1, f2, f3⟩ := e1 b y hy
    rcases h with h | ⟨h, h'⟩
    · exact f1 h
    · obtain ⟨z', g1, g2⟩ := hCd' b y hy
      obtain rfl := (closedDisc_special z'.2 g2).2 (f2.2 h)
      have g3 : θ b (C b).b₀ z'.1 = cz b z' := CenterFam.pr_center_injective ((Φ' b).φ.φ.injective (f3.trans (hcz' b z').symm))
      rw [g3] at h'
      exact h' ⟨hcz b z', g1⟩
  choose K₂ k1 k2 k3 using fun b => exists_compact_between (K := θ b (C b).b₀ '' Cd b) (U := (Bad b)ᶜ)
    ((hCd b).image_of_continuousOn fun y hy => ContinuousAt.continuousWithinAt (show ContinuousAt (θ b (C b).b₀) y from (hθc b y hy).comp ((Continuous.prodMk_right (C b).b₀).tendsto y))) (hBad b) (by rintro _ ⟨y, hy, rfl⟩; exact hθB b y hy)
  have hK₂ : ∀ b, (A b).OffPairs (𝒜 b) (K₂ b) := fun b => ⟨k1 b, fun y hy => ⟨fun h => k3 b hy (Or.inl h), fun h => by
    by_contra h'; exact k3 b hy (Or.inr ⟨h, h'⟩)⟩⟩
  have hθK : ∀ b, ∀ᶠ w in 𝓝 (C b).b₀, ∀ y ∈ Cd b, θ b w y ∈ K₂ b := fun b =>
    (hCd b).eventually_forall_of_forall_eventually (P := fun w y => θ b w y ∈ K₂ b) fun y hy => (hθc b y hy).eventually (mem_interior_iff_mem_nhds.1 (k2 b ⟨y, hy, rfl⟩))
  -- the test for the families `A_b`
  obtain ⟨𝒩', t4⟩ := FamChange.exists_pullTest C (isOpen_famRel Φ ΦA) hR 𝒩
  have t6 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, ContinuousAt (C b).parAt x := fun b => by
    filter_upwards [(C b).M.isOpen_U.mem_nhds (C b).M.mem_U, ((isOpen_glueOpen (A b).hB).preimage continuous_fst).mem_nhds (A b).center_dom.1] with x h1 h2
    exact (continuousAt_pi.2 fun c => (A b).𝓕.continuousAt_famPar (p := x) h2 c).prodMk ((((C b).M.contDiffOn 0).continuousOn x h1).continuousAt ((C b).M.isOpen_U.mem_nhds h1))
  filter_upwards [b5, M.smooth, hcont 𝒩' K₂ hK₂, eventually_all.2 fun b => M.near b _ ((t1 b).and ((t2 b).and ((t3 b).and ((a5 b).and ((t5 b).and ((t6 b).and ((((C b).tendsto_parAt.eventually ((e2 b).and (hθK b)))).and (t4 b))))))))] with L c1 c2 c3 c4
  obtain ⟨W, w1, w2, w3⟩ := c2
  obtain ⟨T, c3, c5⟩ := c3
  refine ⟨{e | ∃ h : e.2 ∈ (Xb e.1).B.neg ∪ (Xb e.1).B.pos, cz e.1 ⟨e.2, h⟩ ∈ 𝒜 e.1}, fun x b y => T (q x) b (θ b ((C b).parAt (M.Q L b (q x))) y), ?_, ?_⟩
  · filter_upwards [c1, hq₀.eventually c3, hq₀.eventually (eventually_all.2 c4)] with x d1 d2 d3 hx
    obtain ⟨d1, -⟩ := d1 hx
    obtain ⟨hQ, d2⟩ := d2 hx
    choose hq Ψ hΨ using fun b => (d3 b).1 (hQ b)
    have hsub : ∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, (A b).readDiscs (fun z q => G' b z q + σ) (q x).1 (M.Q L b (q x)) ((A b).pr (M.Q L b (q x)) z) ⊆ pullDiscs (Ψ b) (normDiscs (Xb b) (d b) σ _ (hq b)) ((A b).pr (M.Q L b (q x)) z) :=
      fun b z hz => by
        have := (d3 b).2.2.2.1 (hQ b) (hq b) (Ψ b) (hΨ b) σ z hz
        rw [d1 b] at this; exact this
    have hin : ∀ b, (A b).glued (M.Q L b (q x)) (hQ b) ∈ V b := fun b => (hd b).invariant _ _ ⟨(Ψ b).symm⟩ ((d3 b).2.1 (hQ b) (hq b))
    obtain ⟨D, hD, hD', hDA, hDT⟩ := d2 d fun b z hz h hh => mk_of_pullDiscs (hd b).natural (hin b) (Ψ b) (by rw [CenterFam.free_glued]; exact mem_image_of_mem _ hz) (fun h' hh' => hh'.1) (hsub b z hz hh)
    refine ⟨_, .refl _, _, hq, _, Ψ, fun b => (d3 b).2.2.1 (hQ b), D, hD.mono fun b y hy => ?_, fun b i y hy => ?_, fun b z hz => ⟨?_, fun hz' y hy hy1 => ?_⟩⟩
    · rw [CenterFam.free_glued] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact hsub b z hz
    · obtain ⟨j, y₁, f1, f2, f5⟩ := (d3 b).2.2.2.2.2.2.2 (hQ b) (hq b) (Ψ b) (hΨ b) i y hy
      obtain ⟨s, f3, f4⟩ := hD' b j y₁ f1
      exact ⟨s, f5 f3, (congrArg (fun z => D.Θ ⟨b, z⟩) f2).trans f4⟩
    · have g1 : (Ψ b).φ.symm.φ ((Xb b).pr ((C b).f (M.Q L b (q x))) z) = (A b).pr (M.Q L b (q x)) (cz b ⟨z, hz⟩) := by
        rw [← (d3 b).2.2.2.2.1 ⟨z, hz⟩ (hQ b) (hq b) (Ψ b) (hΨ b)]; exact (Ψ b).φ.symm_φ_apply _
      have g2 := hDA b _ (hcz b ⟨z, hz⟩)
      exact ⟨fun h => ⟨hz, g2.1 (by rw [← g1]; exact h)⟩, fun ⟨_, h⟩ => by
        have g3 := g2.2 h
        rw [← g1] at g3; exact g3⟩
    · have g0 : y ∈ Cd b := mem_iUnion₂.2 ⟨⟨z, hz⟩, fun h => hz' ⟨hz, h⟩, _, mem_closedBall_zero_iff.2 hy1.le, ((Xb b).𝓕.𝔅.free z hz).left_inv hy⟩
      obtain ⟨g1, g2⟩ := (d3 b).2.2.2.2.2.2.1
      have g3 := (g1 y g0).2 _ (hQ b) (hq b) (Ψ b) rfl (hΨ b)
      exact (congrArg (fun z => D.Θ ⟨b, z⟩) g3).trans (hDT b _ (g2 y g0))
  · filter_upwards [b3', hq₀.eventually c5, hq₀.eventually c3, hq₀.eventually (eventually_all.2 c4), hq₀.eventually (w1.mem_nhds w2)] with x₀ d1 d2 d3 d4 d5 hx b z hz hz' y hy hy1 hyz
    obtain ⟨hQ, -⟩ := d3 hx
    have g0 : y ∈ Cd b := mem_iUnion₂.2 ⟨⟨z, hz⟩, fun h => hz' ⟨hz, h⟩, _, mem_closedBall_zero_iff.2 hy1.le, ((Xb b).𝓕.𝔅.free z hz).left_inv hy⟩
    obtain ⟨g1, g2⟩ := (d4 b).2.2.2.2.2.2.1
    obtain ⟨hq, Ψ, hΨ⟩ := (d4 b).1 (hQ b)
    have g3 := (g1 y g0).2 _ (hQ b) hq Ψ rfl hΨ
    -- `θ(y)` is not a puncture
    have g4 : θ b ((C b).parAt (M.Q L b (q x₀))) y ∉ (A b).B.punct := fun h => by
      have h1 := (((hK₂ b).2 _ (g2 y g0)).2 h).1
      have h2 : (A b).pr (M.Q L b (q x₀)) (θ b ((C b).parAt (M.Q L b (q x₀))) y) ∈ ((A b).glued _ (hQ b)).data.neg ∪ ((A b).glued _ (hQ b)).data.pos := by rw [CenterFam.free_glued]; exact mem_image_of_mem _ h1
      have h3 := image_free Ψ h2
      have h3' := (congrArg Ψ.φ.φ g3).symm.trans (Ψ.φ.φ_symm_apply _)
      rw [h3', SFT.Perturbation.free_glued] at h3
      obtain ⟨z₁, h4, h5⟩ := h3
      have h6 : y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar ((C b).f (M.Q L b (q x₀))).1) := MultiDisks.core_subset_dom (by
        have := free_symm_dom hz hy1.le ((C b).f (M.Q L b (q x₀)))
        rwa [((Xb b).𝓕.𝔅.free z hz).left_inv hy] at this)
      have h7 : z₁ = y := MultiDisks.eq_of_proj_eq _ (free_mem_core h4 _) h6 h5
      exact hyz (eq_of_punct_free hz hy hy1 (h7 ▸ h4.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)))
    have g5 := d2 hx b _ (g2 y g0) g4
    intro s hs hsn e W' hW'
    -- the continuity of the parameters
    have s1 : Tendsto q (𝓝[X.O] x₀) (𝓝 (q x₀)) := (hqc x₀ hx d1).mono_left nhdsWithin_le_nhds
    have s2 : Tendsto (fun x => M.Q L b (q x)) (𝓝[X.O] x₀) (𝓝 (M.Q L b (q x₀))) := by
      have h1 := continuousOn_of_isScSmooth (w3 b).1 (q x₀) ⟨d5, r_nonneg hx⟩
      refine Tendsto.comp (show Tendsto (M.Q L b) (𝓝[W ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}] (q x₀)) _ from h1) (tendsto_nhdsWithin_iff.2 ⟨s1, ?_⟩)
      filter_upwards [s1.eventually (w1.mem_nhds d5), self_mem_nhdsWithin] with x h2 h3 using ⟨h2, r_nonneg h3⟩
    have s3 : Tendsto (fun x => (C b).parAt (M.Q L b (q x))) (𝓝[X.O] x₀) (𝓝 ((C b).parAt (M.Q L b (q x₀)))) := (d4 b).2.2.2.2.2.1.tendsto.comp s2
    have s4 : Tendsto (fun w : X.Sp 0 × (NodedSurface.sigma (Xb b).Y).S => (q w.1, θ b ((C b).parAt (M.Q L b (q w.1))) w.2)) (𝓝[X.O] x₀ ×ˢ 𝓝 y) (𝓝 (q x₀, θ b ((C b).parAt (M.Q L b (q x₀))) y)) :=
      (s1.comp tendsto_fst).prodMk_nhds ((g1 y g0).1.tendsto.comp ((s3.comp tendsto_fst).prodMk_nhds tendsto_snd))
    obtain ⟨P₁, hP₁, P₂, hP₂, s5⟩ := eventually_prod_iff.1 (s4.eventually (g5 s hs hsn e W' hW'))
    rw [nhds_prod_eq]
    exact eventually_prod_iff.2 ⟨_, eventually_nhdsWithin_iff.1 hP₁, P₂, hP₂, fun h1 _ h2 hw => s5 (h1 hw) h2 hw⟩

/-- **The decompositions near `p` depend continuously on the point of the chart**, if for all full charts `X` at `p`, with given isomorphisms `Φ`, there are families `A_b` at the pieces with `HasPieceCont`. One chart is sufficient, see `nearDecompositionCont_of_chart`. -/
theorem nearDecompositionCont_of_hasPieceCont [CompactSpace Q] (ρ : EndStraightening H) {p : Building H 3 (δ.δ 0).δ} [p.Partition] {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {d : p.floorPieces → DiscFam δ}
    (hd : ∀ b, IsDiscField (V b) (d b)) (hV : ∀ b, p.piece b ∈ V b)
    (hM : ∀ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull → ∃ (A : p.floorPieces → CenterFam δ) (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem)), HasPieceCont ρ X A (famRel Φ ΦA)) :
    NearDecompositionCont ρ p d :=
  fun X Xb Φ Φb hX hXb => nearDecompositionContAt_of_hasPieceCont ρ Φ hd hV (hM X Φ hX) Xb Φb hXb

end SFT.Perturbation

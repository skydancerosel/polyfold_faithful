import SFT.Invariance.SpherePairMap

/-!
# The marked sphere of the glued buildings

Let `X` be data for a chart which is adapted to the marked sphere `C`. The sphere has three marked points and no nodal points, so that its complex structure is the same for all parameters.

* **`centres_glued`**: the centres of the sphere of the glued building are the classes of the anchors.
* **`exists_iso_glued_rep`**: the building of `X_{q'}` at `ρ_{q₁}(p)` is the building of `X_q` at `p` with the constant map `q₁` on the marked sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff fstSc sndSc)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q]

omit [T2Space Q] in
/-- The mean value of a function over the image of a finite set. -/
theorem mean_image {S : Type} {α : Building H 3 (δ.δ 0).δ} [T2Space Q] {h : α.IsMarked} {s : Finset S} {f : S → α.dom.S} [DecidableEq α.dom.S] (hf : Set.InjOn f s) (hs : s.Nonempty) (h1 : α.sphereCentres h = s.image f) {b : S → ℝ} {t : ℝ}
    (h2 : ∀ y ∈ s, α.data.a (f y) = b y + t) : α.sphereLevel h = (s.card : ℝ)⁻¹ * ∑ y ∈ s, b y + t := by
  have h4 : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hs).ne'
  rw [Building.sphereLevel, h1, Finset.card_image_of_injOn hf, Finset.sum_image hf, Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ h4]

namespace ChartData

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i)

omit hX in
/-- **The charts with the centres of the sphere as anchors** (`Building.exists_full_chartData_sphere`, `exists_triv_sphere_at`) are adapted to the marked sphere. -/
theorem isSphereChart_of {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (hN : ∃ ρ, X.𝓕.IsNat ρ) (e : Building.Iso (bld X.hB) α) (ha : e.φ.φ '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = α.sphereCentres h) (hd : Disjoint (e.φ.φ '' X.P) α.sphereSet) : X.IsSphereChart i := by
  have hm : (bld X.hB).IsMarked := h.iso e.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt
  refine ⟨hm, ?_, fun z hz hzC => disjoint_left.1 hd ⟨z, hz, rfl⟩ ((mem_sphereSet_iso e).2 hzC), hN.choose_spec.split⟩
  exact e.φ.injective.image_injective (ha.trans (sphereCentres_iso hm h e).symm)

namespace IsSphereChart

include hX

/-- The piece of the sphere is simply connected and has three special points. -/
theorem piece_spec {c : X.I} (hc : X.sph = {x | x.1 = c}) : SimplyConnectedSpace (X.Y c).S ∧ (markedPieces X.B X.P c).Z.ncard = 3 := by
  obtain ⟨x, hx⟩ := hX.marked.nonempty_mark
  have hr : range (fun z : (X.Y c).S => (⟨c, z⟩ : (NodedSurface.sigma X.Y).S)) = X.sph := by
    rw [hc]; ext y; constructor
    · rintro ⟨z, rfl⟩; rfl
    · rintro h; obtain ⟨c', z⟩ := y; obtain rfl : c' = c := h; exact ⟨z, rfl⟩
  constructor
  · have h1 : SimplyConnectedSpace (connectedComponent x) := (hX.marked.component hx).1
    have h2 : range (fun z : (X.Y c).S => (⟨c, z⟩ : (NodedSurface.sigma X.Y).S)) = connectedComponent x := hr.trans (hX.marked.sphereSet_eq hx)
    have e : (X.Y c).S ≃ₜ connectedComponent x := (Topology.IsOpenEmbedding.sigmaMk (σ := fun c => (X.Y c).S) (i := c)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h2)
    exact e.toHomotopyEquiv.simplyConnectedSpace
  · have h3 : (fun z : (X.Y c).S => (⟨c, z⟩ : (NodedSurface.sigma X.Y).S)) '' (markedPieces X.B X.P c).Z = X.B.sphereMark := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzC : (⟨c, z⟩ : (NodedSurface.sigma X.Y).S) ∈ X.sph := hr ▸ mem_range_self z
        rcases hz with hz | hz
        · rcases mem_marks_markedPieces.1 hz with ((h | h) | h) | h
          · exact absurd (Or.inr (Or.inl h)) (hX.marked.notMem_punct hzC)
          · exact hX.marked.special_inter.subset ⟨Or.inl (Or.inl (Or.inr h)), hzC⟩
          · exact absurd (Or.inl (Or.inl h)) (hX.marked.notMem_punct hzC)
          · exact absurd hzC (hX.disj _ h)
        · exact absurd (nodal_piece.2 hz) (hX.marked.notMem_nodalPts hzC)
      · intro hy
        have hyC : y ∈ range (fun z : (X.Y c).S => (⟨c, z⟩ : (NodedSurface.sigma X.Y).S)) := hr ▸ mark_subset_sphereSet (α := bld X.hB) hy
        obtain ⟨z, rfl⟩ := hyC
        exact ⟨z, Or.inl (mem_marks_markedPieces.2 (Or.inl (Or.inl (Or.inr hy.1)))), rfl⟩
    have h4 : Injective (fun z : (X.Y c).S => (⟨c, z⟩ : (NodedSurface.sigma X.Y).S)) := sigma_mk_injective (β := fun c => (X.Y c).S) (i := c)
    refine (ncard_image_of_injective (markedPieces X.B X.P c).Z h4).symm.trans ?_
    exact (congrArg ncard h3).trans hX.marked.marks

/-- **The complex structure on the sphere does not depend on the parameters.** -/
theorem j_eq (o : X.𝓕.T.Par) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.sph) : (X.𝓕.S.G y.1).𝔡.j (o y.1).1.2 = (X.Y y.1).j := by
  obtain ⟨c, hc⟩ := hX.exists_piece
  obtain ⟨c', y⟩ := y
  obtain rfl : c' = c := by rw [hc] at hy; exact hy
  obtain ⟨hs, hZ⟩ := hX.piece_spec hc
  have hc1 : ConnectedSpace (NodedSurface.ofNodal (X.Y c')).S := inferInstanceAs (ConnectedSpace (X.Y c').S)
  have h1 : Subsingleton (markedPieces X.B X.P c').H1 := subsingleton_H1_of_sphere (X := NodedSurface.ofNodal (X.Y c')) hs hZ
  obtain ⟨e, -⟩ := (X.𝓕.S.G c').𝔡.natural
  have h2 : (o c').1.2 = 0 := e.injective (Subsingleton.elim _ _)
  change (X.𝓕.S.G c').𝔡.j (o c').1.2 = _
  rw [h2]; exact (X.𝓕.S.G c').𝔡.j_zero

theorem mem_core (p : X.Sp 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.sph) : y ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := fun x _ _ => by
  obtain ⟨c, hc⟩ := hX.exists_piece
  refine hX.levelPart.free.nodal (⟨y.1, x⟩ : (NodedSurface.sigma X.Y).S) (by rw [hc] at hy ⊢; exact hy) (nodal_piece.2 x.2)

theorem mem_dom (p : X.Sp 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.sph) : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := MultiDisks.core_subset_dom (hX.mem_core p hy)

/-- The image of the sphere is a component of the glued surface. -/
theorem image_sph (p : X.Sp 0) {x : (NodedSurface.sigma X.Y).S} (hx : x ∈ X.sph) : pr p '' X.sph = connectedComponent (pr p x) := by
  have : LocallyConnectedSpace (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S := ChartedSpace.locallyConnectedSpace E2 _
  refine Subset.antisymm ?_ ?_
  · exact (hX.preconnected.image _ fun y hy => (MultiDisks.continuousAt_proj (X.𝓕.agrees_parO p) (hX.mem_dom p hy)).continuousWithinAt).subset_connectedComponent ⟨x, hx, rfl⟩
  · obtain ⟨c, hc⟩ := hX.exists_piece
    have h1 : pr p '' X.sph = {ζ | ζ.1 = c} := by
      ext ζ; constructor
      · rintro ⟨y, hy, rfl⟩; rw [hc] at hy; exact hy
      · intro hζ
        obtain ⟨y, -, rfl⟩ := exists_pr p ζ
        exact ⟨y, by rw [hc]; exact hζ, rfl⟩
    rw [h1]
    refine (NodedSurface.isClopen_fst c).connectedComponent_subset ?_
    rw [hc] at hx; exact hx

/-- **The parametrization of the sphere of the glued surface.** -/
theorem par_glued (p : X.Sp 0) (hp : p ∈ X.O) [Nonempty (NodedSurface.sigma X.Y).S] [Nonempty (glued p hp).dom.S] {x : (NodedSurface.sigma X.Y).S} (hx : x ∈ X.sph) {g : S2 → (NodedSurface.sigma X.Y).S}
    (hg : P1soPar (NodedSurface.sigma X.Y).conn x g) (hr : range g = X.sph) : P1soPar (glued p hp).dom.conn (pr p x) fun s => pr p (g s) := by
  have hC : ∀ s, g s ∈ X.sph := fun s => hr ▸ mem_range_self s
  have hd : ∀ s v, p1soDg (glued p hp).dom.conn (fun s => pr p (g s)) s v = MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) (g s) (p1soDg (NodedSurface.sigma X.Y).conn g s v) := fun s v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (mfderiv_comp s (MultiDisks.mdifferentiableAt_proj (X.𝓕.agrees_parO p) (hX.mem_dom p (hC s))) ((hg.smooth s).mdifferentiableAt (by simp)))
  refine ⟨fun s => ?_, fun s t h => ?_, ?_, fun s v w h => ?_, fun s v => ?_⟩
  · exact (MultiDisks.contMDiffAt_proj (X.𝓕.agrees_parO p) (hX.mem_dom p (hC s))).comp s (hg.smooth s)
  · exact hg.inj (MultiDisks.injOn_core (X.𝓕.agrees_parO p) (hX.mem_core p (hC s)) (hX.mem_core p (hC t)) h)
  · refine Eq.trans ?_ (hX.image_sph p hx)
    rw [← hr, ← range_comp]; rfl
  · rw [hd, hd] at h
    exact hg.dinj s ((MultiDisks.D_bijective (X.𝓕.agrees_parO p) (hX.mem_dom p (hC s))).1 h)
  · rw [hd, hd, hg.holo]
    refine Eq.trans ?_ (MultiDisks.D_J (X.𝓕.agrees_parO p) (hX.mem_dom p (hC s)) _)
    refine congrArg _ ?_
    have h1 := hX.j_eq (X.𝓕.parO p) (hC s)
    exact (congrArg (fun j : AlmostComplexStructure E2 (X.Y (g s).1).S => j.J (g s).2 (p1soDg (NodedSurface.sigma X.Y).conn g s v)) h1).symm

/-- If the parts of the glued building have the areas of the parts at the centre, then its marked sphere is the image of the marked sphere. -/
theorem sphereSet_glued [CompactSpace Q] {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) : (glued p hp).sphereSet = pr p '' X.sph := by
  have h0 := sphereMark_glued hp ha
  ext ζ; constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨x, hx, rfl⟩ := h0.subset hz
    rw [hX.image_sph p (mark_subset_sphereSet (α := bld X.hB) hx)]; exact h
  · intro h
    obtain ⟨x, hx⟩ := hX.marked.nonempty_mark
    rw [hX.image_sph p (mark_subset_sphereSet (α := bld X.hB) hx)] at h
    exact ⟨pr p x, h0.superset ⟨x, hx, rfl⟩, h⟩

omit hX in
/-- At the centre the marked sphere of the glued building is the image of the marked sphere. -/
theorem sphereSet_center {p : X.Sp 0} (hp : p ∈ X.O) (h : p = X.center) : (glued p hp).sphereSet = pr p '' X.sph := by
  subst h
  obtain ⟨Φ, hΦ⟩ := X.exists_isoCenter
  ext ζ; constructor
  · intro h
    obtain ⟨y, rfl⟩ := Φ.φ.surjective ζ
    exact ⟨y, (mem_sphereSet_iso Φ).1 h, (hΦ y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← hΦ y]; exact (mem_sphereSet_iso Φ).2 hy

/-- If the marked sphere of the glued building is the image of the marked sphere, then its marked points are the images of the marked points of the sphere. -/
theorem sphereMark_of_set {p : X.Sp 0} (hp : p ∈ X.O) (hs : (glued p hp).sphereSet = pr p '' X.sph) : (glued p hp).data.sphereMark = pr p '' X.B.sphereMark := by
  have hm : (glued p hp).data.mark = pr p '' X.B.mark := rfl
  ext ζ; constructor
  · intro hζ
    obtain ⟨x, hx, rfl⟩ := hm.subset hζ.1
    obtain ⟨y, hy, hxy⟩ := hs.subset (mark_subset_sphereSet hζ)
    have h1 : y = x := MultiDisks.injOn_core (X.𝓕.agrees_parO p) (hX.mem_core p hy) (X.𝓕.𝔅.free_subset_core (gluePar p.1) (Or.inl (Or.inr hx))) hxy
    subst h1
    exact ⟨y, hX.marked.special_inter.subset ⟨Or.inl (Or.inl (Or.inr hx)), hy⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hm.superset ⟨x, hx.1, rfl⟩, ?_⟩
    obtain ⟨y, hy, h1⟩ := hs.superset ⟨x, mark_subset_sphereSet (α := bld X.hB) hx, rfl⟩
    rw [← connectedComponent_eq h1]; exact hy.2

/-- **The centres of the sphere of the glued building** are the classes of the anchors. -/
theorem centres_glued {p : X.Sp 0} (hp : p ∈ X.O) (hs : (glued p hp).sphereSet = pr p '' X.sph) : (glued p hp).dom.centres (glued p hp).data.sphereMark = pr p '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) := by
  obtain ⟨hne, x, g, hx, hg, hM, hr⟩ := hX.marked.exists_centrePar
  have hne' : Nonempty (glued p hp).dom.S := ⟨pr p x⟩
  have h1 := hX.par_glued p hp (mark_subset_sphereSet (α := bld X.hB) hx) hg hr
  have h2 : (fun s => pr p (g s)) '' rootPts = (glued p hp).data.sphereMark := by
    refine Eq.trans ?_ ((congrArg (pr p '' ·) hM).trans (hX.sphereMark_of_set hp hs).symm)
    rw [← image_comp]; rfl
  have h3 : (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = {g zeroS, g inftyS} := by
    rw [hX.anchors, coe_sphereCentres]; exact NodedSurface.centres_eq hg hM
  rw [NodedSurface.centres_eq h1 h2, h3]
  exact (image_pair _ _ _).symm

/-- The marked sphere of the building with the value `q`. -/
theorem sph_chart [CompactSpace Q] {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q) : (hX.chart q hq).sph = X.sph := sphereSet_setSphere (α := bld X.hB) (q := q) hX.marked

/-- **The chart with the value `q` is adapted to the marked sphere.** -/
theorem chart_isSphereChart [CompactSpace Q] {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q) : (hX.chart q hq).IsSphereChart i where
  marked := hX.marked.setSphere q
  anchors := by
    have h1 := sphereCentres_setSphere (q := q) hX.marked (hX.marked.setSphere q)
    exact hX.anchors.trans (congrArg (fun s : Finset (NodedSurface.sigma X.Y).S => (s : Set (NodedSurface.sigma X.Y).S)) h1).symm
  disj z hz h := hX.disj z hz ((hX.sph_chart hq).subset h)
  split := hX.split

/-! ## The glued buildings -/

/-- **The level of the sphere of the glued building.** -/
theorem sphereLevel_glued {p : X.Sp 0} (hp : p ∈ X.O) (hs : (glued p hp).sphereSet = pr p '' X.sph) (h : (glued p hp).IsMarked) : (glued p hp).sphereLevel h = X.level p i + gluedShift p.1.1 i := by
  classical
  have h0 : Set.InjOn (pr p) (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) := fun y hy z hz => MultiDisks.injOn_core (X.𝓕.agrees_parO p) (hX.mem_core p (hX.levelPart.anchor y hy)) (hX.mem_core p (hX.levelPart.anchor z hz))
  have h1 : (glued p hp).sphereCentres h = (X.A.Υ i).image (pr p) := Finset.coe_injective ((coe_sphereCentres h).trans ((hX.centres_glued hp hs).trans (Finset.coe_image (f := pr p) (s := X.A.Υ i)).symm))
  have h2 : ∀ y ∈ X.A.Υ i, (glued p hp).data.a (pr p y) = (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y).1 + gluedShift p.1.1 i := fun y hy => by
    have hyC := hX.levelPart.anchor y hy
    have h3 := congrArg Prod.fst ((glueMap_core X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) X.hβ p.1 (hX.mem_core p hyC)).trans (shiftedMap_apply X.𝓕.𝔅 X.L p.1 (hX.marked.notMem_punct hyC)))
    rw [hX.levelPart.floor y hyC] at h3
    exact h3
  exact mean_image h0 (X.A.nonempty i) h1 h2

variable [CompactSpace Q] {q q' : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q) (hq' : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q')

end IsSphereChart

end ChartData

/-! ## The maps of the glued buildings -/

section Glue

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {C : Set (NodedSurface.sigma Y).S} {hB : B.IsBuilding 3 (δ.δ 0).δ} {A : Anchors B} {i : Fin (B.top + 1)}
  (hC : IsLevelPart hB A C i) {𝔅 : BuildingDisks B} {L : BaseLoops B N} {β : ℝ → ℝ} (hβ : IsCutoff β) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
  {a₁ a₂ : (NodedSurface.sigma Y).S → ℝ} {u₁ u₂ : (NodedSurface.sigma Y).S → Q} (hB₁ : (B.withMaps a₁ u₁).IsBuilding 3 (δ.δ 0).δ) (hB₂ : (B.withMaps a₂ u₂).IsBuilding 3 (δ.δ 0).δ)

/-- The glued map does not change on the pieces which do not meet the part. -/
theorem glueMap_replL (q : Q) (x : (GSp δ hB N) 0) (ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S) (h : ∀ y : (NodedSurface.sigma Y).S, y.1 = ζ.1 → y ∉ C) :
    glueMap β 𝔅 L hk ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0) ζ = glueMap β 𝔅 L hk x ζ := by
  refine congrArg (fun f => vecGlue (𝔅.𝒟 ζ.1) (gluePar x ζ.1) β f ζ.2) (funext fun p => ?_)
  unfold shiftedMap
  rw [zShift_replL hC]
  exact mapOf_replL_notMem hC 𝔅 L _ _ (h ⟨ζ.1, p⟩ rfl)

/-- The glued data at the replaced map are the glued data with other maps. -/
theorem glueBuilding_replL (q : Q) (x : (GSp δ hB N) 0) : glueBuilding (hB := hB₂) β (𝔅.withMaps a₂ u₂) (L.withMaps a₂ u₂) hk ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0) =
    (glueBuilding (hB := hB₁) β (𝔅.withMaps a₁ u₁) (L.withMaps a₁ u₁) hk x).withMaps (glueBuilding (hB := hB₂) β (𝔅.withMaps a₂ u₂) (L.withMaps a₂ u₂) hk ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0)).a
      (glueBuilding (hB := hB₂) β (𝔅.withMaps a₂ u₂) (L.withMaps a₂ u₂) hk ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0)).u := rfl

set_option maxHeartbeats 1000000 in
include hβ in
/-- **The glued building at the replaced map** is the glued building with the constant map on the marked sphere. -/
theorem exists_iso_replL {c : I} (hc : C = {x | x.1 = c}) (hu : ∀ y ∉ C, u₂ y = u₁ y) {q : Q} {x : (GSp δ hB N) 0} (h₁ : (glueBuilding (hB := hB₁) β (𝔅.withMaps a₁ u₁) (L.withMaps a₁ u₁) hk x).IsBuilding 3 (δ.δ 0).δ)
    (h₂ : (glueBuilding (hB := hB₂) β (𝔅.withMaps a₂ u₂) (L.withMaps a₂ u₂) hk ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0)).IsBuilding 3 (δ.δ 0).δ) (h : (⟨_, _, h₁⟩ : Building H 3 (δ.δ 0).δ).IsMarked)
    (hs : (⟨_, _, h₁⟩ : Building H 3 (δ.δ 0).δ).sphereSet = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' C) (hl : (⟨_, _, h₁⟩ : Building H 3 (δ.δ 0).δ).sphereLevel h = anchorLevel 𝔅 L hB A x.2.2 i + gluedShift x.1 i) :
    ∃ f : Building.Iso (Building.setSphere ⟨_, _, h₁⟩ h q) (⟨_, _, h₂⟩ : Building H 3 (δ.δ 0).δ), ∀ ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S, f.φ.φ ζ = ζ := by
  have hZ : ∀ ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S, ζ ∈ (⟨_, _, h₁⟩ : Building H 3 (δ.δ 0).δ).sphereSet ↔ ζ.1 = c := fun ζ => by
    rw [hs]; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hc] at hy; exact hy
    · intro hζ
      obtain ⟨y, -, rfl⟩ := MultiDisks.exists_rep hk ζ
      exact ⟨y, by rw [hc]; exact hζ, rfl⟩
  have hmem : ∀ y : (NodedSurface.sigma Y).S, y ∈ C ↔ y.1 = c := fun y => by rw [hc]; rfl
  have hcore : ∀ y ∈ C, y ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) := fun y hy z _ _ => hC.free.nodal (⟨y.1, z⟩ : (NodedSurface.sigma Y).S) (by rw [hc] at hy ⊢; exact hy) (nodal_piece.2 z.2)
  -- the values on the sphere
  have key1 : ∀ ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S, ζ.1 = c → glueQ (hB := hB₂) β (𝔅.withMaps a₂ u₂) (L.withMaps a₂ u₂) hk ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0) ζ = q ∧
      (glueMap (hB := hB₂) β (𝔅.withMaps a₂ u₂) (L.withMaps a₂ u₂) hk ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0) ζ).1 = anchorLevel 𝔅 L hB A x.2.2 i + gluedShift x.1 i := fun ζ hζ => by
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ C, MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y = ζ := by
      obtain ⟨y, -, rfl⟩ := MultiDisks.exists_rep hk ζ
      exact ⟨y, by rw [hc]; exact hζ, rfl⟩
    have h3 := mapOf_replL_mem hC 𝔅 L q x.2.2 hy
    have h4 := glueQ_core (hB := hB₂) (𝔅 := 𝔅.withMaps a₂ u₂) (L := L.withMaps a₂ u₂) hk hβ (x := ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0)) (hcore y hy) (hC.free.punct y hy) (congrArg Prod.snd h3)
    refine ⟨h4.1, h4.2.trans ?_⟩
    exact congrArg₂ (· + ·) (congrArg Prod.fst h3) (congrArg (gluedShift x.1) (hC.floor y hy))
  -- the values off the sphere
  have key2 : ∀ ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S, ζ.1 ≠ c → glueMap (hB := hB₂) β (𝔅.withMaps a₂ u₂) (L.withMaps a₂ u₂) hk ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0) ζ = glueMap β 𝔅 L hk x ζ ∧
      glueMap (hB := hB₁) β (𝔅.withMaps a₁ u₁) (L.withMaps a₁ u₁) hk x ζ = glueMap β 𝔅 L hk x ζ := fun ζ hζ =>
    ⟨(congrFun (glueMap_withMaps a₂ u₂ hB hB₂ 𝔅 L hk (β := β) ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0)) ζ).trans (glueMap_replL hC hk q x ζ fun y hy h => hζ (by rw [hc] at h; exact hy.symm.trans h)),
      congrFun (glueMap_withMaps a₁ u₁ hB hB₁ 𝔅 L hk (β := β) x) ζ⟩
  have key3 : ∀ ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S, ζ.1 ≠ c → glueQ (hB := hB₂) β (𝔅.withMaps a₂ u₂) (L.withMaps a₂ u₂) hk ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0) ζ = glueQ (hB := hB₁) β (𝔅.withMaps a₁ u₁) (L.withMaps a₁ u₁) hk x ζ := fun ζ hζ => by
    obtain ⟨h3, h4⟩ := key2 ζ hζ
    by_cases h5 : (glueMap β 𝔅 L hk x ζ).2 ∈ range L.emb
    · obtain ⟨q₀, hq⟩ := h5
      exact (glueQ_eq (hB := hB₂) (𝔅 := 𝔅.withMaps a₂ u₂) (L := L.withMaps a₂ u₂) hk ((congrArg Prod.snd h3).trans hq.symm)).trans (glueQ_eq (hB := hB₁) (𝔅 := 𝔅.withMaps a₁ u₁) (L := L.withMaps a₁ u₁) hk ((congrArg Prod.snd h4).trans hq.symm)).symm
    · have e1 := glueQ_of_notMem (hB := hB₂) (𝔅 := 𝔅.withMaps a₂ u₂) (L := L.withMaps a₂ u₂) (β := β) hk (x := ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0)) (ζ := ζ) (by rw [h3]; exact h5)
      have e2 := glueQ_of_notMem (hB := hB₁) (𝔅 := 𝔅.withMaps a₁ u₁) (L := L.withMaps a₁ u₁) (β := β) hk (x := x) (ζ := ζ) (by rw [h4]; exact h5)
      have e3 : (BuildingData.rep hk ζ).1 = ζ.1 := congrArg Sigma.fst (BuildingData.proj_rep hk ζ)
      exact e1.trans ((hu _ fun h6 => hζ (e3.symm.trans ((hmem _).1 h6))).trans e2.symm)
  refine exists_iso_withMaps (D := glueBuilding (hB := hB₁) β (𝔅.withMaps a₁ u₁) (L.withMaps a₁ u₁) hk x) (Building.setSphere ⟨_, _, h₁⟩ h q).isBuilding h₂ (fun ζ _ => ?_) fun ζ _ => ?_
  · by_cases hζ : ζ.1 = c
    · exact ((key1 ζ hζ).2.trans hl.symm).trans (setSphere_a_mem (q := q) h ((hZ ζ).2 hζ)).symm
    · obtain ⟨h3, h4⟩ := key2 ζ hζ
      exact (congrArg Prod.fst (h3.trans h4.symm)).trans (setSphere_a_notMem (q := q) h fun h5 => hζ ((hZ ζ).1 h5)).symm
  · by_cases hζ : ζ.1 = c
    · exact (key1 ζ hζ).1.trans (setSphere_u_mem (q := q) h ((hZ ζ).2 hζ)).symm
    · exact (key3 ζ hζ).trans (setSphere_u_notMem (q := q) h fun h5 => hζ ((hZ ζ).1 h5)).symm

end Glue

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) [CompactSpace Q] {q q' : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q) (hq' : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q')

/-- The glued data of the chart with the value `q`. -/
theorem isBuilding_chart {p : X.Sp 0} (hp : p ∈ (hX.chart q hq).O) : (glueBuilding (hB := hX.hBS q) X.β (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (X.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ :=
  isBuilding (X := hX.chart q hq) hp

theorem glued_chart {p : X.Sp 0} (hp : p ∈ (hX.chart q hq).O) : glued (X := hX.chart q hq) p hp = ⟨_, _, hX.isBuilding_chart hq hp⟩ := rfl

theorem sphereLevel_chart {p : X.Sp 0} (hp : p ∈ (hX.chart q hq).O) (hs : (glued (X := hX.chart q hq) p hp).sphereSet = pr (X := hX.chart q hq) p '' (hX.chart q hq).sph) (h : (⟨_, _, hX.isBuilding_chart hq hp⟩ : Building H 3 (δ.δ 0).δ).IsMarked) : (⟨_, _, hX.isBuilding_chart hq hp⟩ : Building H 3 (δ.δ 0).δ).sphereLevel h = anchorLevel X.𝓕.𝔅 X.L X.hB X.A p.1.2.2 i + gluedShift p.1.1 i :=
  (hX.chart_isSphereChart hq).sphereLevel_glued hp hs h

set_option maxHeartbeats 1000000 in
/-- **The building of `X_{q'}` at `ρ_{q₁}(p)`** is the building of `X_q` at `p` with the constant map `q₁` on the marked sphere; the isomorphism is the identity on the common surface. The value `q₁` does not have to be the value `q'` of the chart. -/
theorem exists_iso_glued_rep (q₁ : Q) {p : X.Sp 0} (hp : p ∈ (hX.chart q hq).O) (hp' : hX.rep q₁ p ∈ (hX.chart q' hq').O) (hs : (glued (X := hX.chart q hq) p hp).sphereSet = pr (X := hX.chart q hq) p '' (hX.chart q hq).sph) (h : (glued (X := hX.chart q hq) p hp).IsMarked) :
    ∃ f : Building.Iso ((glued (X := hX.chart q hq) p hp).setSphere h q₁) (glued (X := hX.chart q' hq') (hX.rep q₁ p) hp'), ∀ ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S, f.φ.φ ζ = ζ := by
  have h2 : (glueBuilding (hB := hX.hBS q') X.β (X.𝓕.𝔅.withMaps (hX.aS q') (hX.uS q')) (X.L.withMaps (hX.aS q') (hX.uS q')) (X.𝓕.agrees_parO p) ((p.1.1, p.1.2.1, replL hX.levelPart X.𝓕.𝔅 X.L q₁ p.1.2.2) : (GSp δ X.hB X.N) 0)).IsBuilding 3 (δ.δ 0).δ := hX.isBuilding_chart hq' hp'
  have hu : ∀ y ∉ X.sph, hX.uS q' y = hX.uS q y := fun y hy => (hX.uS_notMem hy).trans (hX.uS_notMem hy).symm
  have h3 := hs.trans (congrArg (pr (X := hX.chart q hq) p '' ·) (hX.sph_chart hq))
  have h4 := hX.sphereLevel_chart hq hp hs h
  have h5 := exists_iso_replL (q := q₁) (x := p.1) hX.levelPart X.hβ (X.𝓕.agrees_parO p) (hX.hBS q) (hX.hBS q') hX.exists_piece.choose_spec hu (hX.isBuilding_chart hq hp) h2 h h3 h4
  exact h5

/-- The points of `X_q` go to points of `X_{q'}` under the map with any value `q₁`, if they lie in the neighbourhood of the centre of `X_{q'}`. -/
theorem rep_mem_val {q₁ : Q} {p : X.Sp 0} (hp : p ∈ (hX.chart q hq).O) (h : hX.rep q₁ p ∈ (hX.chart q' hq').U) : hX.rep q₁ p ∈ (hX.chart q' hq').O := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hX.of_mem_chart hq hp
  refine hX.mem_chart hq' h h2 (Constraints.mem_dom_replL' hX.levelPart (hK := hX.pts_notMem) q₁ h3) ?_ ?_ ?_
  · rw [hX.tgt_rep, h4]; rfl
  · exact (Constraints.kap_replL' hX.levelPart (hK := hX.pts_notMem) q₁ h3).trans (congrArg _ h5)
  · exact (anchorLevel_replL hX.levelPart X.𝓕.𝔅 X.L q₁ p.1.2.2).trans h6

end ChartData.IsSphereChart

end SFT

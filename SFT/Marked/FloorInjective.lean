import SFT.Invariance.FaceMatching
import SFT.Perturbation.EndBlindDeep

/-!
# A building with two floors is determined by its floors, near a given one

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6, 1.7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 13, 14.

A building with two floors is joined from its floors along a matching with angles, and trivial cylinders continue the ends which are not matched. For given floors there are several matchings; near a given building there is only one.

* **`Building.eq_self_of_floors`**: an automorphism of a building with two floors which is the identity off the trivial cylinders is the identity, if no connected part consists of trivial cylinders;
* `FaceSetup.Joined.unique`: two points of a chart with the same points of the charts at the parts have the same matching: the matched pairs are those of the centre, and the angles are given by the phases at the ends of the parts;
* **`FaceSetup.Near.eq_of_parts`**: two points of a chart with `r = 0` whose trivial cylinders are holomorphic and which have the same floors are equal;
* `SeparatesFloors`, **`FaceSetup.separatesFloors_germ`**: the same for a germ of variations;
* `noCylPart_of_isConn`: a connected building has no connected part of trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building StrongBundle MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Automorphisms which are the identity off the trivial cylinders -/

namespace Building

/-- **A connected building has no connected part which consists of trivial cylinders.** -/
theorem noCylPart_of_isConn {α : Building H 3 (δ.δ 0).δ} (hc : α.cls.IsConn) : NoCylPart α := fun W hW hn ⟨x, hx⟩ => by
  classical
  obtain ⟨ζ, -, hζ⟩ := α.isBuilding.nontrivial 0 (Nat.zero_le _)
  have h1 : Continuous fun y => if y ∈ W then 1 else 0 := (IsLocallyConstant.iff_continuous _).1 ((IsLocallyConstant.iff_exists_open _).2 fun y => by
    by_cases hy : y ∈ W
    · exact ⟨W, hW.isOpen, hy, fun z hz => by simp [hy, hz]⟩
    · exact ⟨Wᶜ, hW.compl.isOpen, hy, fun z hz => by simp [hy, show z ∉ W from hz]⟩)
  have h2 := NodedSurface.eq_of_pieceOf h1 (fun y z hyz => by
    have : y ∈ W ↔ z ∈ W := ⟨hn y z hyz, hn z y (Sym2.eq_swap ▸ hyz)⟩
    simp only [this]) (pieceOf_eq_of_isConn hc x ζ)
  refine ⟨ζ, ?_, hζ⟩
  by_contra h
  simp [hx, h] at h2

section Join

variable {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u}

/-- An automorphism of a joined building which is the identity on both parts is the identity: the added cylinders cannot be rotated, since the angles at the interface are preserved. -/
theorem eq_self_of_join (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (F : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    (h1 : ∀ y, F.φ.φ (joinLow hv hu M y) = joinLow hv hu M y) (h2 : ∀ y, F.φ.φ (joinUpp hv hu M y) = joinUpp hv hu M y) (x) : F.φ.φ x = x := by
  let N := coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  let F₀ : Iso (stack le_rfl (δ.δ 0).pos N) (stack le_rfl (δ.δ 0).pos N) := F
  obtain ⟨k1, k2⟩ := isMap_refl (δ.δ 0).lt nv nu (isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (isMap_parts rfl F₀)
    (fun y => N.low_injective ((low_lowerOf rfl F₀ _).trans (h1 y))) fun y => N.upp_injective ((upp_upperOf rfl F₀ _).trans (h2 y))
  rcases N.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact (low_lowerOf rfl F₀ y).symm.trans (congrArg N.low (k1 y))
  · exact (upp_upperOf rfl F₀ y).symm.trans (congrArg N.upp (k2 y))

end Join

/-- **An automorphism of a building with two floors which is the identity off the trivial cylinders is the identity.** -/
theorem eq_self_of_floors [CompactSpace Q] {α : Building H 3 (δ.δ 0).δ} (ht : α.data.top = 1) (hs : StdCyl α) (hc : NoCylPart α) (f : Iso α α) (hf : ∀ x, ¬ α.data.IsTrivialCyl x → f.φ.φ x = x) (x) : f.φ.φ x = x := by
  have nv : ∀ s (hs : s ≤ α.data.top), ∀ z, ¬ (α.floorBlock hs).data.IsTrivialCyl z := fun s hs => not_isTrivialCyl_floorBlock hs
  obtain ⟨M, ⟨Φ⟩⟩ := exists_join_iso_floorBlock (α := α) (top_floorBlock (Nat.zero_le _)) (top_floorBlock ht.ge) ht hs hc.connInv_ne (Building.Iso.refl _) (Building.Iso.refl _)
  have k1 : ∀ y, ¬ α.data.IsTrivialCyl (inLow Φ y) := fun y => ((range_inLow (nv _ _) Φ).subset ⟨y, rfl⟩).2
  have k2 : ∀ y, ¬ α.data.IsTrivialCyl (inUpp Φ y) := fun y => ((range_inUpp (nv _ _) Φ).subset ⟨y, rfl⟩).2
  obtain ⟨x, rfl⟩ := Φ.φ.φ.surjective x
  have h1 := eq_self_of_join (nv _ _) (nv _ _) ((Φ.trans f).trans Φ.symm) (fun y => (congrArg Φ.φ.φ.symm (hf _ (k1 y))).trans (Φ.φ.φ.symm_apply_apply _))
    (fun y => (congrArg Φ.φ.φ.symm (hf _ (k2 y))).trans (Φ.φ.φ.symm_apply_apply _)) x
  exact (Φ.φ.φ.apply_symm_apply _).symm.trans (congrArg Φ.φ.φ h1)

end Building

/-- **An automorphism of the centre of a chart which fixes the points off the discs fixes all points**, on every component. -/
theorem ChartData.eq_self_of_offDiscs {X : ChartData δ} (f : X.Aut) (hf : ∀ y ∈ X.offDiscs, ¬ X.B.IsTrivialCyl y → f.φ.φ y = y) (y : X.Srf.S) (hy : ¬ X.B.IsTrivialCyl y) : f.φ.φ y = y := by
  obtain ⟨c, y⟩ := y
  let 𝒟 := (X.𝓕.S.G c).𝒟
  have hcl : ∀ z ∈ connectedComponent y, ¬ X.B.IsTrivialCyl ⟨c, z⟩ := fun z hz h => by
    have h1 : (⟨c, z⟩ : X.Srf.S) ∈ connectedComponent (⟨c, y⟩ : X.Srf.S) :=
      (isPreconnected_connectedComponent.image (Sigma.mk c) continuous_sigmaMk.continuousOn).subset_connectedComponent (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hz)
    exact hy ((BuildingData.isTrivialCyl_congr (connectedComponent_eq h1)).2 h)
  -- a point off the discs on the component of `y`
  obtain ⟨p₀, h0, h0'⟩ : ∃ p₀ ∈ connectedComponent y, p₀ ∉ 𝒟.union := by
    by_cases hu : y ∈ 𝒟.union
    · obtain ⟨x, hx⟩ := SmallDiskStructure.mem_union.1 hu
      have h1 : (𝒟.pt x 1) ∈ connectedComponent y := by
        have h2 := (isPreconnected_cdisk (𝒟 := 𝒟) x).subset_connectedComponent hx (pt_mem_cdisk norm_one.le norm_one.le)
        exact h2
      obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 (pt_one_mem_closure 𝒟 x) _ isOpen_connectedComponent h1
      exact ⟨p, hp, hp'⟩
    · exact ⟨y, mem_connectedComponent, hu⟩
  let G := isoMulti f (X.hP f)
  have h1 : G.perm c = c := G.perm_eq (hf ⟨c, p₀⟩ h0' (hcl p₀ h0))
  have h2 : ∀ p, f.φ.φ ⟨c, p⟩ = ⟨c, (G.pieceTo h1).φ p⟩ := fun p => G.app_eq_pieceTo h1 p
  have h3 := holSelfMap_eqOn (isHolSelfMap_iso (G.pieceTo h1).1) isHolSelfMap_id h0 (by
    filter_upwards [(isClosed_union (𝒟 := 𝒟)).isOpen_compl.mem_nhds h0', isOpen_connectedComponent.mem_nhds h0] with p hp hp'
    exact sigma_mk_injective (β := fun c => (X.Y c).S) ((h2 p).symm.trans (hf ⟨c, p⟩ hp (hcl p hp')))) y mem_connectedComponent
  exact (h2 y).trans (congrArg (Sigma.mk c) h3)

/-! ## 2. The points of a chart -/

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Finite 𝒥] {F : FaceSetup a x 𝒥} {p p' : F.X.O} {q : ∀ b, (F.Xb b).O} (N : F.Near p q) (N' : F.Near p' q) {bv bu : 𝒥}

include N N' in
/-- **The matching is determined by the floors**: the pairs are those of the centre, and the angles are given by the turns at the ends of the floors. -/
theorem Joined.unique {M M' : PMatching ((F.Xb bv).glued (q bv).1 (q bv).2) ((F.Xb bu).glued (q bu).1 (q bu).2)} (hM : F.Joined p q bv bu M) (hM' : F.Joined p' q bv bu M') : M = M' := by
  have hj : ∀ z y, M.Joins z y → M'.Joins z y := by
    rintro _ _ ⟨z, rfl, rfl⟩
    obtain ⟨s, hs, hz⟩ : ∃ s ∈ (F.𝔓.C bv).pos, ChartData.pr (X := F.Xb bv) (q bv).1 s = z.1.1 := z.1.2
    obtain ⟨t, ht, hz'⟩ : ∃ t ∈ (F.𝔓.C bu).neg, ChartData.pr (X := F.Xb bu) (q bu).1 t = (M.e z).1 := (M.e z).2
    rw [← hz, ← hz']
    exact (N'.joins_iff hM' (Or.inr hs) (Or.inl ht)).2 ((N.joins_iff hM (Or.inr hs) (Or.inl ht)).1 ⟨z, hz.symm, hz'.symm⟩)
  have hj' : ∀ z y, M'.Joins z y → M.Joins z y := by
    rintro _ _ ⟨z, rfl, rfl⟩
    obtain ⟨s, hs, hz⟩ : ∃ s ∈ (F.𝔓.C bv).pos, ChartData.pr (X := F.Xb bv) (q bv).1 s = z.1.1 := z.1.2
    obtain ⟨t, ht, hz'⟩ : ∃ t ∈ (F.𝔓.C bu).neg, ChartData.pr (X := F.Xb bu) (q bu).1 t = (M'.e z).1 := (M'.e z).2
    rw [← hz, ← hz']
    exact (N.joins_iff hM (Or.inr hs) (Or.inl ht)).2 ((N'.joins_iff hM' (Or.inr hs) (Or.inl ht)).1 ⟨z, hz.symm, hz'.symm⟩)
  have he : ∀ z h h', M.e ⟨z, h⟩ = M'.e ⟨z, h'⟩ := fun z h h' => by
    obtain ⟨w, h1, h2⟩ := hj z.1 (M.e ⟨z, h⟩).1 ⟨⟨z, h⟩, rfl, rfl⟩
    obtain rfl : w = ⟨z, h'⟩ := Subtype.ext (Subtype.ext h1)
    exact Subtype.ext h2.symm
  refine PMatching.ext' (fun z => ⟨fun h => ?_, fun h => ?_⟩) he fun z h h' => ?_
  · obtain ⟨w, h1, -⟩ := hj z.1 (M.e ⟨z, h⟩).1 ⟨⟨z, h⟩, rfl, rfl⟩
    exact (Subtype.ext h1 : w.1 = z) ▸ w.2
  · obtain ⟨w, h1, -⟩ := hj' z.1 (M'.e ⟨z, h⟩).1 ⟨⟨z, h⟩, rfl, rfl⟩
    exact (Subtype.ext h1 : w.1 = z) ▸ w.2
  · obtain ⟨s, hs, hz⟩ : ∃ s ∈ (F.𝔓.C bv).pos, ChartData.pr (X := F.Xb bv) (q bv).1 s = z.1 := z.2
    obtain ⟨t, ht, hz'⟩ : ∃ t ∈ (F.𝔓.C bu).neg, ChartData.pr (X := F.Xb bu) (q bu).1 t = (M.e ⟨z, h⟩).1 := (M.e ⟨z, h⟩).2
    have hst := (N.joins_iff hM (Or.inr hs) (Or.inl ht)).1 ⟨⟨z, h⟩, hz.symm, hz'.symm⟩
    have hz2 : ChartData.pr (X := F.Xb bu) (q bu).1 t = (M'.e ⟨z, h'⟩).1 := hz'.trans (congrArg Subtype.val (he z h h'))
    have h3 := (N.turn_add (Or.inr hs) (Or.inl ht) hst).symm.trans (N'.turn_add (Or.inr hs) (Or.inl ht) hst)
    have h4 : ((ZSp.par p.1.1.2.2).1 ⟨(_, _), hst⟩).2.2.2 = ((ZSp.par p'.1.1.2.2).1 ⟨(_, _), hst⟩).2.2.2 := by linarith
    ext ⟨w₁, w₂⟩
    obtain ⟨w₁, rfl⟩ := (MultiDisks.D_bijective ((F.Xb bv).𝓕.agrees_parO (q bv).1) (free_dom bv (q bv) (Or.inr hs))).2 w₁
    obtain ⟨w₂, rfl⟩ := (MultiDisks.D_bijective ((F.Xb bu).𝓕.agrees_parO (q bu).1) (free_dom bu (q bu) (Or.inl ht))).2 w₂
    refine (N.mem_angle_iff hM ⟨z, h⟩ (Or.inr hs) (Or.inl ht) hz.symm hz'.symm hst w₁ w₂).trans (Iff.trans ?_ (N'.mem_angle_iff hM' ⟨z, h'⟩ (Or.inr hs) (Or.inl ht) hz.symm hz2.symm hst w₁ w₂).symm)
    rw [h4]

include N N' in
/-- **Two points of a chart with two floors, with the same floors, are equal**, if their trivial cylinders are holomorphic. -/
theorem Near.eq_of_parts (hi : Injective F.𝔓.i) (iv : (F.𝔓.i bv).1 = 0) (iu : (F.𝔓.i bu).1 = 1) (h1 : F.B.top = 1) (hc : NoCylPart (_root_.SFT.bld F.hB)) (hs : StdCyl (_root_.SFT.bld F.hB)) (hh : (F.X.glued p.1 p.2).CylHolomorphic)
    (hh' : (F.X.glued p'.1 p'.2).CylHolomorphic) : p = p' := by
  obtain ⟨M, hM⟩ := N.exists_joined' hi iv iu h1 hc hh
  obtain ⟨M', hM'⟩ := N'.exists_joined' hi iv iu h1 hc hh'
  obtain rfl := Joined.unique N N' hM hM'
  obtain ⟨Φ, a1, a2⟩ := hM
  obtain ⟨Φ', b1, b2⟩ := hM'
  obtain ⟨f, hf, hΨ⟩ := F.full p.1 p'.1 p.2 p'.2 (Φ.symm.trans Φ')
  -- `f` is the identity on the parts, off the discs
  have key : ∀ b, b = bv ∨ b = bu := fun b => by
    have h2 := (F.𝔓.i b).2
    rcases (by omega : (F.𝔓.i b).1 = 0 ∨ (F.𝔓.i b).1 = 1) with h3 | h3
    · exact Or.inl (hi (Fin.ext (h3.trans iv.symm)))
    · exact Or.inr (hi (Fin.ext (h3.trans iu.symm)))
  have hfix : ∀ y ∈ F.X.offDiscs, ¬ F.B.IsTrivialCyl y → f.φ.φ y = y := fun y hy hn => by
    obtain ⟨b, y, rfl⟩ := F.𝔓.cover y hn
    have hy1 := ChartData.mem_dom_of_offDiscs p.2 hy
    have hyb := (N.mem_dom_iff b y).1 hy1
    have h2 : Φ'.φ.φ (Φ.φ.φ.symm (ChartData.pr (X := F.X) p.1 (F.𝔓.e b y))) = ChartData.pr (X := F.X) p'.1 (F.𝔓.e b y) := by
      rcases key b with rfl | rfl
      · rw [← a1 y hyb]
        exact (congrArg Φ'.φ.φ (Φ.φ.φ.symm_apply_apply _)).trans (b1 y hyb)
      · rw [← a2 y hyb]
        exact (congrArg Φ'.φ.φ (Φ.φ.φ.symm_apply_apply _)).trans (b2 y hyb)
    have h3 : ChartData.pr (X := F.X) p'.1 (F.𝔓.e b y) = ChartData.pr (X := F.X) p'.1 (f.φ.φ (F.𝔓.e b y)) := h2.symm.trans (hΨ _ hy1)
    have h4 : f.φ.φ (F.𝔓.e b y) ∈ F.X.offDiscs := by
      have h5 : f.symm.φ.φ (f.φ.φ (F.𝔓.e b y)) = F.𝔓.e b y := f.φ.φ.symm_apply_apply _
      exact ChartData.notMem_union_aut f.symm h5 hy
    exact (ChartData.pr_inj_offDiscs p'.2 hy (ChartData.mem_dom_of_offDiscs p'.2 h4) h3).symm
  have hid := Building.eq_self_of_floors (α := _root_.SFT.bld F.hB) h1 hs hc f (ChartData.eq_self_of_offDiscs f hfix)
  obtain rfl : f = Building.Iso.refl _ := Building.Iso.ext (NodedSurface.Iso.ext hid)
  exact Subtype.ext (hf.trans (ChartData.act_refl _)).symm

end FaceSetup

/-! ## 3. The germs -/

/-- **The germ separates the objects of the face by their floors**: let `x` lie over a building with two floors without a connected part of trivial cylinders. If the trivial cylinders of the buildings over the objects `y_u`, `y_{u'}` of the germ are holomorphic and `y_u`, `y_{u'}` have the same parts, then `y_u = y_{u'}`. -/
def SeparatesFloors {x : a.S.A.X.PObj.Level 1} (T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)) {B Y : Type} {xb : B → a.S.A.X.PObj.Level 1} {G : Y → ScBanach} (𝔤 : VarGerm a.S.A x xb G) : Prop :=
  (T.bld (a.S.A.X.PObj.levelVal 1 x)).data.top = 1 → NoCylPart (T.bld (a.S.A.X.PObj.levelVal 1 x)) → (T.bld (a.S.A.X.PObj.levelVal 1 x)).CylHolomorphic →
    ∀ w ∈ 𝔤.U, ∀ w' ∈ 𝔤.U, (T.bld (𝔤.pt w)).CylHolomorphic → (T.bld (𝔤.pt w')).CylHolomorphic → (∀ b, 𝔤.ptb b w = 𝔤.ptb b w') → 𝔤.pt w = 𝔤.pt w'

/-- **The germ of a system of compatible charts with one part for each floor separates the objects by their floors.** -/
theorem FaceSetup.separatesFloors_germ {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Finite 𝒥] (F : FaceSetup a x 𝒥) (hi : Bijective F.𝔓.i) {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι]
    (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) : SeparatesFloors F.T (F.germ G Λ) := by
  intro ht hc hh w hw w' hw' h1 h2 hb
  obtain ⟨Φ, -⟩ := F.X.exists_isoCenter
  obtain ⟨e⟩ : Nonempty (Building.Iso (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) (_root_.SFT.bld F.hB)) := by
    have h3 : ∀ p : F.X.O, p = ⟨F.X.center, F.X.center_mem⟩ → Nonempty (Building.Iso (F.X.glued p.1 p.2) (_root_.SFT.bld F.hB)) := fun p hp => by subst hp; exact ⟨Φ.symm⟩
    exact h3 _ F.pt_center
  have ht' : F.B.top = 1 := e.top.trans ht
  obtain ⟨bv, iv⟩ := hi.2 ⟨0, by omega⟩
  obtain ⟨bu, iu⟩ := hi.2 ⟨1, by omega⟩
  have N := F.near_germ G Λ hw
  have N' := F.near_germ G Λ hw'
  have hq : (fun b => (F.Tb b).pt ((F.germ G Λ).ptb b w)) = fun b => (F.Tb b).pt ((F.germ G Λ).ptb b w') := funext fun b => congrArg (F.Tb b).pt (hb b)
  rw [← hq] at N'
  have h4 : F.T.pt ((F.germ G Λ).pt w) = F.T.pt ((F.germ G Λ).pt w') := by
    refine FaceSetup.Near.eq_of_parts (bv := bv) (bu := bu) N N' hi.1 (congrArg Fin.val iv) (congrArg Fin.val iu) ht' (hc.iso e) (hh.iso e).stdCyl h1 h2
  have k1 := FaceSetup.pt_pt G Λ hw
  have k2 := FaceSetup.pt_pt G Λ hw'
  exact congrArg F.T.chart.φ.symm (k1.symm.trans ((congrArg Subtype.val h4).trans k2))

end SFT

import SFT.MarkedInvariance.UnionCutMaps
import SFT.MarkedInvariance.UnionFrameSign
import SFT.Orientation.FloorPieceIso
import SFT.Invariance.UnionRecentre
import SFT.Invariance.UnionNodeInjective
import SFT.Marked.BranchNearby

/-!
# The cut maps of a union at a nearby object

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 15; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§12.5 and 13.5.

Let `C` be the cut maps near an object `x` over a union, and let `y` be near `x`.

* `UnionCuts.isRestr_cut`: the derivatives of the cut maps are the restrictions of the tangent vectors to the parts.
* `UnionCuts.eq_zero_of_cut`: a tangent vector whose images at the parts `x₁ ⊔ c`, `x₂ ⊔ c` are `0` is `0`.
* **`UnionCuts.exists_recentre`**: there are cut maps with centre `y` which differ from those of `C` near `y` by morphisms; their derivatives at `y` differ by the derivative of one morphism for each part.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

universe u

namespace SFT

open NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **For a germ with cut maps, on which every tangent vector is the derivative of a variation, the derivatives of the cut maps are the restrictions.** -/
theorem VarGerm.IsCut.isRestr {A : SEP.{u}} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm A x xb G} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} (h : 𝔤.IsCut S)
    (hd : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), A.X.PObj.degIndex (𝔤.pt u) = A.X.PObj.degIndex (A.X.PObj.levelVal 1 x)) (hs : ∀ α : A.X.PObj.tangentFiber x, ∃ v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v) (α : A.X.PObj.tangentFiber x) :
    𝔤.IsRestr α fun b => tangentMapOnCLM (h.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (VarGerm.cut_center b) α := by
  obtain ⟨v, hα⟩ := hs α
  refine ⟨S 0 (fiberCoord 𝔤.c.isChart 𝔤.mem α), ?_, fun b => ?_⟩
  · rw [hα]; exact (h.scDeriv_g hd v).symm
  let κ : 𝔤.c.φ.model.E 0 → 𝔤.V 0 := fun p => S 0 p - S 0 (𝔤.c.φ (A.X.PObj.levelVal 1 x))
  have hκc : Continuous κ := (S 0).continuous.sub continuous_const
  have hW : IsOpen (κ ⁻¹' 𝔤.U) := 𝔤.isOpen.preimage hκc
  have hWd := (relOpen_univ hW).isScDomain
  have hκ := fun z (hz : z ∈ 𝔤.c.φ.model.E.lvlSet (κ ⁻¹' 𝔤.U) 1) => S.scDeriv_sub_const (z := z) h.smooth_S hWd hz
  have ha : 𝔤.c.φ.model.E.toBase 1 (levelLift 𝔤.c.φ 1 (A.X.PObj.levelVal 1 x)) = 𝔤.c.φ (A.X.PObj.levelVal 1 x) := A.X.PObj.toBase_levelLift 𝔤.c.isChart 𝔤.mem (levelVal_mem x)
  have hκa : κ (𝔤.c.φ (A.X.PObj.levelVal 1 x)) = 0 := sub_self _
  have haW : levelLift 𝔤.c.φ 1 (A.X.PObj.levelVal 1 x) ∈ 𝔤.c.φ.model.E.lvlSet (κ ⁻¹' 𝔤.U) 1 := by
    rw [ScBanach.mem_lvlSet, ha, mem_preimage, hκa]; exact 𝔤.zero_mem
  have hh : IsScSmooth (κ ⁻¹' 𝔤.U) (𝔤.gb b ∘ κ) := IsScSmooth.comp hWd (relOpen_univ 𝔤.isOpen).isScDomain (𝔤.smooth_gb b) (hκ _ haW).1 fun _ hp => hp
  have h1 := fiberCoord_tangentMapOnCLM_of_eqOn (h.isScSmoothOn_cut b) 𝔤.c.isChart (𝔤.cb b).isChart (𝔤.mem_cutDom S) (VarGerm.cut_center b) 𝔤.mem (𝔤.memb b) hW hh.isSc1
    (fun z hz _ => ⟨hz.1.2, (𝔤.cb b).φ.toPartialEquiv.right_inv ((𝔤.cb b).φ.target_eq.symm.subset (𝔤.maps_gb b hz.1.2))⟩) α
  have h2 : levelMap κ 1 (levelLift 𝔤.c.φ 1 (A.X.PObj.levelVal 1 x)) = 0 := levelMap_eq_of_toBase_eq (by rw [ha, map_zero]; exact hκa.symm)
  rw [scDeriv_comp hWd (relOpen_univ 𝔤.isOpen).isScDomain (hκ _ haW).1.isSc1 (𝔤.smooth_gb b).isSc1 (fun _ hp => hp) haW, h2, (hκ _ haW).2] at h1
  exact h1

/-- The object over the part `k` of a system of compatible charts lies over the part `W` of the building, if the building of the charts is mapped to it. -/
theorem UnionSetup.class_xb {x : R.S.A.X.PObj.Level 1} {𝒦 : Type} (F : UnionSetup R x 𝒦) {U : Set (F.X.Var 0)} (G : F.GermDom U) {α : Building H 3 (δ.δ 0).δ} (g : Building.Iso (bld F.hB) α) (k : 𝒦) {W : Set α.dom.S} (hg : g.φ.φ '' range (F.e k) = W) (hp : α.data.IsPart W 0 0) :
    R.g (R.S.A.X.PObj.levelVal 1 (F.xb k)) = buildingClass δ (Building.part hp) := by
  obtain ⟨c, hc⟩ := F.X.exists_isoCenter_of_eq (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).2 (congrArg Subtype.val F.pt_center)
  have h1 := F.partSet_centre k (c := c) hc
  obtain ⟨-, h2⟩ := F.isCut G
  obtain ⟨-, h3, h4⟩ := h2.self_of_nhds
  obtain ⟨hP, h5⟩ := F.exists_iso_part G k h3 h4
  obtain ⟨hq, h6⟩ := Building.buildingClass_part_iso (g.symm.trans c) hP
  rw [VarGerm.cut_center] at h5
  have h7 : (g.symm.trans c).φ.φ ⁻¹' F.partSet k (R.S.A.X.PObj.levelVal 1 x) = W := by
    rw [← h1, ← hg]
    ext z
    constructor
    · rintro ⟨ζ, hζ, h8⟩
      have h9 : ζ = g.symm.φ.φ z := c.φ.φ.injective h8
      exact ⟨ζ, hζ, h9 ▸ g.φ.φ.apply_symm_apply z⟩
    · rintro ⟨ζ, hζ, rfl⟩
      exact ⟨ζ, hζ, congrArg c.φ.φ (g.φ.φ.symm_apply_apply ζ).symm⟩
  rw [h5, ← h6]
  subst h7; rfl

namespace UnionCuts

variable {α : Building H 3 (δ.δ 0).δ} {h : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit h W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x)

/-- The germ of the variations. -/
abbrev germ : VarGerm R.S.A x C.F.xb fun _ : Empty => ScBanach.const ℝ := C.F.germ C.G

/-- The maps to the three parts; `cut 2` is the map to the common part. -/
def cut (k : Fin 3) (y : R.S.A.Obj) : R.S.A.Obj := C.germ.cut (C.F.cutOp C.G) k y

theorem smooth_cut (k : Fin 3) : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj (C.cut k) C.O := (C.F.isCut C.G).1.isScSmoothOn_cut k

theorem cut_x (k : Fin 3) : C.cut k (R.S.A.X.PObj.levelVal 1 x) = R.S.A.X.PObj.levelVal 1 (C.F.xb k) := VarGerm.cut_center _

/-- The derivatives of the cut maps. -/
def D (k : Fin 3) {y yk : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ C.O) (hk : C.cut k (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yk) : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yk :=
  (tangentMapOnCLM (C.smooth_cut k) hy hk : R.S.A.X.PObj.tangentFiber y →L[ℝ] R.S.A.X.PObj.tangentFiber yk)

theorem isCommonGerm : IsCommonGerm hW.left hW.right (hW.isPart_inter C.top) C.F.T C.F.Tb C.germ := by
  have key : ∀ (k : Fin 3) {β : Building H 3 (δ.δ 0).δ}, R.g (R.S.A.X.PObj.levelVal 1 (C.F.xb k)) = buildingClass δ β → Nonempty (Building.Iso β ((C.F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (C.F.xb k)))) := fun k _ hi =>
    buildingClass_eq.1 (hi.symm.trans (buildingClass_bld (C.F.Tb k) (C.F.Tb k).mem).symm)
  refine ⟨inferInstance, C.F.nonempty_isoCenter.map fun Φ => C.g.symm.trans Φ, key 0 C.left, key 1 C.right, key 2 C.common, ?_⟩
  filter_upwards [C.G.isOpen.mem_nhds C.G.zero_mem] with w hw
  refine ⟨_, _, C.F.partSet_union C.range_union _, UnionSetup.restrictsToPart_germ C.G 0 hw, UnionSetup.restrictsToPart_germ C.G 1 hw, ?_⟩
  rw [C.F.partSet_inter C.range_inter]
  exact UnionSetup.restrictsToPart_germ C.G 2 hw

section Tangent

variable (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : IsSection R.S.A.P R.F) (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)

include hR hF hx in
theorem exists_var (β : R.S.A.X.PObj.tangentFiber x) : ∃ v, fiberCoord C.germ.c.isChart C.germ.mem β = scDeriv C.germ.U C.germ.g 0 v := by
  obtain ⟨v, hv⟩ := UnionSetup.dg_surjective_union C.G hR hF (hys := hx) ⟨_, chartVec_mem_T ((UnionSetup.partGerm C.G hR hF).point hx) (congrArg _ β.2)⟩
  exact ⟨v, (congrArg Subtype.val hv).symm⟩

theorem eventually_degIndex : ∀ᶠ u in 𝓝 (0 : C.germ.V 0), R.S.A.X.PObj.degIndex (C.germ.pt u) = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) := by
  filter_upwards [C.G.isOpen.mem_nhds C.G.zero_mem] with u hu
  rw [degIndex_eq_top (buildingClass_bld C.F.T (UnionSetup.pt_mem C.G hu)).symm, degIndex_eq_top (buildingClass_bld C.F.T C.F.T.mem).symm, C.F.bld_top, C.F.bld_top]

include hR hF hx in
/-- **The derivatives of the cut maps are the restrictions of the tangent vectors to the parts.** -/
theorem isRestr_cut (β : R.S.A.X.PObj.tangentFiber x) : C.germ.IsRestr β fun k => C.D k C.mem (C.cut_x k) β :=
  VarGerm.IsCut.isRestr (C.F.isCut C.G).1 C.eventually_degIndex (C.exists_var hR hF hx) β

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
include hR hF hx in
/-- **A tangent vector whose images at the two parts are `0` is `0`.** -/
theorem eq_zero_of_cut (hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (C.F.xb k) ∈ R.S.A.X.PObj.smoothSet) (hne : (range (C.F.e 0) ∩ range (C.F.e 1)).Nonempty) {β : R.S.A.X.PObj.tangentFiber x} (h0 : C.D 0 C.mem (C.cut_x 0) β = 0) (h1 : C.D 1 C.mem (C.cut_x 1) β = 0) : β = 0 := by
  obtain ⟨w, h2, h3⟩ := C.isRestr_cut hR hF hx β
  have h4 : ∀ k, C.D k C.mem (C.cut_x k) β = 0 → (UnionSetup.partGerm C.G hR hF).dgb hyb k w = 0 := fun k hk => Subtype.ext ((h3 k).symm.trans ((congrArg (fiberCoord (C.germ.cb k).isChart (C.germ.memb k)) hk).trans (map_zero _)))
  have h5 := UnionSetup.dg_eq_zero_of_restr hx hyb (ha := hR) (hF := hF) (G := C.G) C.range_union hne (h4 0 h0) (h4 1 h1)
  exact MPolyfold.fiberCoord_injective C.germ.c.isChart C.germ.mem (h2.trans ((congrArg Subtype.val h5).trans (map_zero _).symm))

end Tangent

/-- **Cut maps with a nearby centre `y`**: the building over `y` with its parts `partSet 0 y`, `partSet 1 y`. Near `y` they differ from the given cut maps by morphisms. -/
theorem exists_recentre {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hcyl : ∀ z, ¬ (C.F.T.bld (R.S.A.X.PObj.levelVal 1 y)).data.IsTrivialCyl z) {h' : (C.F.T.bld (R.S.A.X.PObj.levelVal 1 y)).IsMarked}
    (hV : (C.F.T.bld (R.S.A.X.PObj.levelVal 1 y)).IsSplit h' (C.F.partSet 0 (R.S.A.X.PObj.levelVal 1 y)) (C.F.partSet 1 (R.S.A.X.PObj.levelVal 1 y)))
    (hn : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 y), a ∈ C.F.T.V ∧ a ∈ C.O ∧ C.germ.pt (C.germ.coord (C.F.cutOp C.G) a) = a) :
    ∃ C' : UnionCuts R hV y, ∀ k, ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 y), ∃ ψ : R.S.A.Mor, R.S.A.X.src ψ = C'.cut k a ∧ R.S.A.X.tgt ψ = C.cut k a := by
  have ht := C.F.bld_top (R.S.A.X.PObj.levelVal 1 y)
  have hyV := hn.self_of_nhds.1
  have hi := C.F.partSet_inter C.range_inter (R.S.A.X.PObj.levelVal 1 y)
  have hp : ∀ k, (C.F.T.bld (R.S.A.X.PObj.levelVal 1 y)).data.IsPart (C.F.partSet k (R.S.A.X.PObj.levelVal 1 y)) 0 0 := fun k => by
    fin_cases k
    exacts [hV.left, hV.right, hi ▸ hV.isPart_inter ht]
  obtain ⟨F', g, h1, h2⟩ := C.F.exists_recentre hy hyV hcyl hp
  obtain ⟨U, G, -⟩ := F'.exists_germDom univ_mem
  have h1' : ∀ k, g.φ.φ '' range (F'.e k) = commonParts (C.F.partSet 0 (R.S.A.X.PObj.levelVal 1 y)) (C.F.partSet 1 (R.S.A.X.PObj.levelVal 1 y)) k := fun k => by
    rw [h1 k]
    fin_cases k
    exacts [rfl, rfl, hi.symm]
  let C' : UnionCuts R hV y := ⟨F', U, G, g, h1', ht, F'.class_xb G g 0 (h1' 0) _, F'.class_xb G g 1 (h1' 1) _, F'.class_xb G g 2 (h1' 2) _⟩
  refine ⟨C', fun k => ?_⟩
  filter_upwards [hn, (F'.isCut G).2, F'.eventually_image_partSet C.F F'.T.mem hyV (h2 k)] with a ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h3
  obtain ⟨hP, c1⟩ := C.F.exists_iso_part C.G k a2 a3
  obtain ⟨hP', c2⟩ := F'.exists_iso_part G k b2 b3
  obtain ⟨hq, c3⟩ := Building.buildingClass_part_iso (ChartTriv.unitIso F'.T C.F.T b1 a1) hP
  have c4 : (ChartTriv.unitIso F'.T C.F.T b1 a1).φ.φ ⁻¹' C.F.partSet k a = F'.partSet k a := by rw [← h3 b1 a1]; exact preimage_image_eq _ (ChartTriv.unitIso F'.T C.F.T b1 a1).φ.φ.injective
  have c5 : buildingClass δ (Building.part hq) = buildingClass δ (Building.part hP') := by
    have : ∀ {W : Set (F'.T.bld a).dom.S} (hw : W = F'.partSet k a) (hq : (F'.T.bld a).data.IsPart W 0 0), buildingClass δ (Building.part hq) = buildingClass δ (Building.part hP') := fun hw hq => by subst hw; rfl
    exact this c4 hq
  have c6 : R.g (C'.cut k a) = R.g (C.cut k a) := c2.trans (c5.symm.trans (c3.trans c1.symm))
  exact R.S.A.X.π_eq_π_iff.1 ((g_eq_iff R).1 c6)

/-- **The derivatives at `y` of the two systems of cut maps differ by one morphism for each part.** -/
theorem exists_mor_D (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : IsSection R.S.A.P R.F) {y : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) {α' : Building H 3 (δ.δ 0).δ} {h' : α'.IsMarked} {V₁ V₂ : Set α'.dom.S} {hV : α'.IsSplit h' V₁ V₂} (C' : UnionCuts R hV y) {k : Fin 3}
    (hψ : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 y), ∃ ψ : R.S.A.Mor, R.S.A.X.src ψ = C'.cut k a ∧ R.S.A.X.tgt ψ = C.cut k a) (hy : R.S.A.X.PObj.levelVal 1 y ∈ C.O) {yk : R.S.A.X.PObj.Level 1} (hk : C.cut k (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yk) :
    ∃ (σ : R.S.A.Mor) (hσ : σ ∈ R.S.A.X.PMor.levelSet 1) (h1 : R.S.A.X.PObj.levelVal 1 (C'.F.xb k) = R.S.A.X.src σ) (h2 : R.S.A.X.PObj.levelVal 1 yk = R.S.A.X.tgt σ), ∀ β, C.D k hy hk β = R.S.A.X.tangentMorCLE hσ h1 h2 (C'.D k C'.mem (C'.cut_x k) β) := by
  have hpt := C'.germ.continuousAt_pt.tendsto
  rw [C'.germ.pt_zero] at hpt
  obtain ⟨σ, hσ, h1, h2, -, h3⟩ := R.S.A.X.exists_mor_tangentMap_eq (C.smooth_cut k) (C'.smooth_cut k) hy C'.mem hk (C'.cut_x k) C'.germ.c.isChart C'.germ.mem C'.germ.isOpen C'.germ.zero_mem C'.germ.smooth_g C'.germ.maps_g C'.germ.g_zero (C := fun _ _ => True)
    ((hpt.eventually hψ).mono fun u ⟨ψ, a, b⟩ => ⟨ψ, a, b, trivial⟩)
  exact ⟨σ, hσ, h1, h2, fun β => (C'.exists_var hR hF hys β).elim fun v hv => h3 β v hv⟩

end UnionCuts

end SFT

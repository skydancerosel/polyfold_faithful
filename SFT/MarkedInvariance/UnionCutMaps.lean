import SFT.MarkedInvariance.UnionBranchesAt
import SFT.Marked.CutTangent
import SFT.Invariance.UnionPieces

/-!
# The cut maps `x ↦ x₁ ⊔ c`, `x ↦ x₂ ⊔ c` near a union

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 15; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§12.5 and 13.5.

Let `x` lie over a solution `α = W₁ ∪ W₂` with one floor and `W₁ ∩ W₂ = c`. In compatible charts the parameters of a building near `x` restrict to those of its parts.

* `UnionSetup.isCut`: the germ of a system of compatible charts has cut maps, on a whole neighbourhood of `x`.
* `UnionSetup.exists_iso_part`: the cut maps lead to objects over the parts.
* **`UnionCuts`**: a system of compatible charts at `x`, `x₁ ⊔ c`, `x₂ ⊔ c`, `c`, with the maps `cutAt 0`, `cutAt 1`; **`exists_unionCuts`**: it exists.
* `UnionCuts.eventually_parts`: near `x` the building over `y` is a union whose parts lie over `cutAt 0 y`, `cutAt 1 y`, and the classes of the parts are constant.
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

namespace SFT

open NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

namespace UnionSetup

variable {x : R.S.A.X.PObj.Level 1} {𝒦 : Type} (F : UnionSetup R x 𝒦) {U : Set (F.X.Var 0)} (G : F.GermDom U)

/-- The operator which forgets the gluing parameters at the interfaces; there are none. -/
abbrev cutOp : ScOperator (F.germ G).c.φ.model.E (F.germ G).V := F.X.forget

/-- **The germ of a system of compatible charts has cut maps**, and near `x` every object is the object of its variation. -/
theorem isCut : (F.germ G).IsCut (F.cutOp G) ∧ ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), y ∈ F.T.V ∧ y ∈ (F.germ G).cutDom (F.cutOp G) ∧ (F.germ G).pt ((F.germ G).coord (F.cutOp G) y) = y := by
  have hc : (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 = F.X.center := congrArg Subtype.val F.pt_center
  have he : IsEmpty (Fin F.X.B.top) := ⟨fun m => absurd m.2 (by have := F.top; change ¬ m.1 < F.B.top; omega)⟩
  have hg : ∀ y, (F.germ G).g ((F.germ G).coord (F.cutOp G) y) = (F.germ G).c.φ y := fun y => by
    change F.X.var (F.X.forget 0 (F.T.pt y).1 - F.X.forget 0 (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1) = (F.T.pt y).1
    rw [hc]
    have h4 : F.X.center + F.X.ins 0 (F.X.forget 0 (F.T.pt y).1 - F.X.forget 0 F.X.center) = (F.T.pt y).1 := by
      refine Prod.ext (Prod.ext (funext fun m => he.elim m) ?_) ?_
      · exact add_sub_cancel _ _
      · exact add_sub_cancel _ _
    exact (congrArg F.X.retr h4).trans (F.X.retr.apply_eq_self_of_mem_retract (F.T.pt y).2)
  refine ⟨⟨?_, .of_forall fun y _ => hg y⟩, ?_⟩
  · change (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 ∈ F.X.Sp.smooth
    rw [hc]
    exact F.X.center_smooth F.smooth_center
  · filter_upwards [F.t.iso.base.isOpen_source.mem_nhds F.t.mem, ((F.germ G).isOpen_cutDom (F.cutOp G)).mem_nhds ((F.germ G).mem_cutDom (F.cutOp G))] with y h1 h2
    exact ⟨h1, h2, (congrArg (F.germ G).c.φ.symm (hg y)).trans ((F.germ G).c.φ.symm_apply_apply h2.1)⟩

/-- **The object `cut_k(y)` lies over the part `k` of the building over `y`.** -/
theorem exists_iso_part (k : 𝒦) {y : R.S.A.Obj} (hy : y ∈ (F.germ G).cutDom (F.cutOp G)) (hp : (F.germ G).pt ((F.germ G).coord (F.cutOp G) y) = y) :
    ∃ hP : (F.T.bld y).data.IsPart (F.partSet k y) 0 0, R.g ((F.germ G).cut (F.cutOp G) k y) = buildingClass δ (Building.part hP) := by
  have h1 := restrictsToPart_germ G k (u := (F.germ G).coord (F.cutOp G) y) hy.2
  rw [hp] at h1
  obtain ⟨hP, f, -⟩ := h1
  exact ⟨hP, (buildingClass_bld (F.Tb k) (ptb_mem G k hy.2)).symm.trans (buildingClass_eq.2 ⟨f.symm⟩)⟩

end UnionSetup

/-- The part of an isomorphic building which corresponds to a part. -/
theorem Building.buildingClass_part_iso {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) :
    ∃ hq : α.data.IsPart (f.φ.φ ⁻¹' W) 0 0, buildingClass δ (Building.part hq) = buildingClass δ (Building.part hp) := by
  have h1 : f.φ.φ ⁻¹' W = f.symm.φ.φ '' W := (f.φ.φ.symm.image_eq_preimage_symm W).symm
  have hq : α.data.IsPart (f.φ.φ ⁻¹' W) 0 0 := h1 ▸ isPart_image f.symm hp
  refine ⟨hq, buildingClass_eq.2 ⟨isoOfAgree (agree_part hq) (agree_part hp) f ?_⟩⟩
  change (fun y => f.φ.φ (partIncl hq y)) '' univ = range (partIncl hp)
  rw [image_univ]
  refine (range_comp f.φ.φ (partIncl hq)).trans ?_
  rw [show range (partIncl hq) = _ from α.dom.range_incl hq.clopen, show range (partIncl hp) = _ from β.dom.range_incl hp.clopen]
  exact image_preimage_eq W f.φ.φ.surjective

variable (R) in
/-- **The cut maps near an object `x` over a union** `α = W₁ ∪ W₂` with `W₁ ∩ W₂ = c`: compatible charts at `x` and at the parts `x₁ ⊔ c`, `x₂ ⊔ c`, `c`. -/
structure UnionCuts {α : Building H 3 (δ.δ 0).δ} {h : α.IsMarked} {W₁ W₂ : Set α.dom.S} (hW : α.IsSplit h W₁ W₂) (x : R.S.A.X.PObj.Level 1) where
  /-- the compatible charts -/
  F : UnionSetup R x (Fin 3)
  /-- the domain of the variations -/
  U : Set (F.X.Var 0)
  G : F.GermDom U
  /-- the building in the charts -/
  g : Building.Iso (bld F.hB) α
  range_e : ∀ k, g.φ.φ '' range (F.e k) = commonParts W₁ W₂ k
  top : α.data.top = 0
  left : R.g (R.S.A.X.PObj.levelVal 1 (F.xb 0)) = buildingClass δ (Building.part hW.left)
  right : R.g (R.S.A.X.PObj.levelVal 1 (F.xb 1)) = buildingClass δ (Building.part hW.right)
  common : R.g (R.S.A.X.PObj.levelVal 1 (F.xb 2)) = buildingClass δ (Building.part (hW.isPart_inter top))

namespace UnionCuts

variable {α : Building H 3 (δ.δ 0).δ} {h : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit h W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x)

/-- The domain of the maps. -/
def O : Set R.S.A.Obj := (C.F.germ C.G).cutDom (C.F.cutOp C.G)

/-- **The maps to the two parts** `x₁ ⊔ c`, `x₂ ⊔ c`. -/
def cutAt (i : Fin 2) (y : R.S.A.Obj) : R.S.A.Obj := (C.F.germ C.G).cut (C.F.cutOp C.G) i.castSucc y

/-- The parts of `x`. -/
def xb (i : Fin 2) : R.S.A.X.PObj.Level 1 := C.F.xb i.castSucc

/-- The object over the common part `c`. -/
def xc : R.S.A.X.PObj.Level 1 := C.F.xb 2

theorem isOpen_O : IsOpen C.O := (C.F.germ C.G).isOpen_cutDom _

theorem mem : R.S.A.X.PObj.levelVal 1 x ∈ C.O := (C.F.germ C.G).mem_cutDom _

theorem smooth (i : Fin 2) : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj (C.cutAt i) C.O := (C.F.isCut C.G).1.isScSmoothOn_cut _

theorem cutAt_x (i : Fin 2) : C.cutAt i (R.S.A.X.PObj.levelVal 1 x) = R.S.A.X.PObj.levelVal 1 (C.xb i) := VarGerm.cut_center _

theorem range_union : range (C.F.e 0) ∪ range (C.F.e 1) = univ :=
  C.g.φ.φ.injective.image_injective ((image_union _ _ _).trans ((congrArg₂ (· ∪ ·) (C.range_e 0) (C.range_e 1)).trans (hW.union.trans (image_univ_of_surjective C.g.φ.surjective).symm)))

theorem range_inter : range (C.F.e 0) ∩ range (C.F.e 1) = range (C.F.e 2) :=
  C.g.φ.φ.injective.image_injective ((image_inter C.g.φ.φ.injective).trans ((congrArg₂ (· ∩ ·) (C.range_e 0) (C.range_e 1)).trans (C.range_e 2).symm))

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- **Near `x` the building over `y` is a union** whose parts lie over `cutAt 0 y` and `cutAt 1 y`; the classes of the parts are those at `x`. -/
theorem eventually_parts_iso (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked) (hi : (Building.part (hW.isPart_inter C.top)).inv = sphereInv) :
    ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ (γ : Building H 3 (δ.δ 0).δ) (e : Building.Iso γ (C.F.T.bld y)), IsSolutionFor 𝒰 Λ γ → y ∈ C.F.T.V ∧ γ.data.top = 0 ∧
      ∃ (h' : γ.IsMarked) (hV : γ.IsSplit h' (e.φ.φ ⁻¹' C.F.partSet 0 y) (e.φ.φ ⁻¹' C.F.partSet 1 y)),
        R.g (C.cutAt 0 y) = buildingClass δ (Building.part hV.left) ∧ R.g (C.cutAt 1 y) = buildingClass δ (Building.part hV.right) ∧ (Building.part hV.left).cls = (Building.part hW.left).cls ∧ (Building.part hV.right).cls = (Building.part hW.right).cls := by
  have hcls : ∀ (k : Fin 3) {β : Building H 3 (δ.δ 0).δ}, R.g (R.S.A.X.PObj.levelVal 1 (C.F.xb k)) = buildingClass δ β → ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.g ((C.F.germ C.G).cut (C.F.cutOp C.G) k y) ∈ classSet δ β.cls := fun k β hβ => by
    have h1 := (C.F.isCut C.G).1.isScSmoothOn_cut k
    refine (h1.continuousOn.continuousAt (h1.isOpen.mem_nhds C.mem)).eventually_mem (((isClopen_classSet β.cls).2.preimage (continuous_g R)).mem_nhds ?_)
    rw [mem_preimage, VarGerm.cut_center, hβ]
    exact mem_classSet_iff.2 rfl
  filter_upwards [(C.F.isCut C.G).2, hcls 0 C.left, hcls 1 C.right, hcls 2 C.common] with y ⟨h1, h2, h3⟩ m0 m1 m2 γ e sγ
  have ht : γ.data.top = 0 := e.top.symm.trans (C.F.bld_top y)
  have key : ∀ k : Fin 3, ∃ hq : γ.data.IsPart (e.φ.φ ⁻¹' C.F.partSet k y) 0 0, R.g ((C.F.germ C.G).cut (C.F.cutOp C.G) k y) = buildingClass δ (Building.part hq) := fun k => by
    obtain ⟨hP, h4⟩ := C.F.exists_iso_part C.G k h2 h3
    obtain ⟨hq, h5⟩ := Building.buildingClass_part_iso e hP
    exact ⟨hq, h4.trans h5.symm⟩
  obtain ⟨q0, k0⟩ := key 0
  obtain ⟨q1, k1⟩ := key 1
  obtain ⟨q2, k2⟩ := key 2
  have e2 : e.φ.φ ⁻¹' C.F.partSet 0 y ∩ e.φ.φ ⁻¹' C.F.partSet 1 y = e.φ.φ ⁻¹' C.F.partSet 2 y := by rw [← preimage_inter, C.F.partSet_inter C.range_inter]
  have hc : γ.data.IsPart (e.φ.φ ⁻¹' C.F.partSet 0 y ∩ e.φ.φ ⁻¹' C.F.partSet 1 y) 0 0 := e2.symm ▸ q2
  have c2 : (Building.part hc).inv = sphereInv := by
    have h6 : ∀ {W : Set γ.dom.S} (hw : W = e.φ.φ ⁻¹' C.F.partSet 2 y) (hq : γ.data.IsPart W 0 0), (Building.part hq).cls = (Building.part (hW.isPart_inter C.top)).cls := fun hw hq => by
      subst hw; exact mem_classSet_iff.1 (k2 ▸ m2)
    rw [← Building.inv_cls, h6 e2 hc, Building.inv_cls, hi]
  refine ⟨h1, ht, hm γ sγ, Building.isSplit_of_inv (hm γ sγ) ht q0 q1 (by rw [← preimage_union, C.F.partSet_union C.range_union, preimage_univ]) hc c2, k0, k1, mem_classSet_iff.1 (k0 ▸ m0), mem_classSet_iff.1 (k1 ▸ m1)⟩

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- The same, for the building of any class over `y`. -/
theorem eventually_parts (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked) (hi : (Building.part (hW.isPart_inter C.top)).inv = sphereInv) :
    ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → IsSolutionFor 𝒰 Λ γ → γ.data.top = 0 ∧
      ∃ (e : Building.Iso γ (C.F.T.bld y)) (h' : γ.IsMarked) (hV : γ.IsSplit h' (e.φ.φ ⁻¹' C.F.partSet 0 y) (e.φ.φ ⁻¹' C.F.partSet 1 y)),
        R.g (C.cutAt 0 y) = buildingClass δ (Building.part hV.left) ∧ R.g (C.cutAt 1 y) = buildingClass δ (Building.part hV.right) ∧ (Building.part hV.left).cls = (Building.part hW.left).cls ∧ (Building.part hV.right).cls = (Building.part hW.right).cls := by
  filter_upwards [C.eventually_parts_iso hm hi, C.F.t.iso.base.isOpen_source.mem_nhds C.F.t.mem] with y h1 h2 γ hγ sγ
  obtain ⟨e⟩ := buildingClass_eq.1 (hγ.symm.trans (buildingClass_bld C.F.T h2).symm)
  obtain ⟨-, ht, h', hV, h3⟩ := h1 γ e sγ
  exact ⟨ht, e, h', hV, h3⟩

end UnionCuts

/-- **The cut maps exist** near every smooth object over a union with one floor and without trivial cylinders. -/
theorem exists_unionCuts {α : Building H 3 (δ.δ 0).δ} {h : α.IsMarked} {W₁ W₂ : Set α.dom.S} (hW : α.IsSplit h W₁ W₂) (ht : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) {x : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
    (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    ∃ f : UnionCuts R hW x, IsCommonGerm hW.left hW.right (hW.isPart_inter ht) f.F.T f.F.Tb (f.F.germ f.G) := by
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  obtain ⟨f₀⟩ := buildingClass_eq.1 (hα.symm.trans (buildingClass_bld T T.mem).symm)
  obtain ⟨F, g, h1, h2⟩ := exists_commonSetup hx T T.mem f₀ ht hcyl hW.left hW.right (hW.isPart_inter ht) hW.union
  obtain ⟨U, G, -⟩ := F.exists_germDom univ_mem
  have hg := h2 U G
  have key : ∀ (k : Fin 3) {β : Building H 3 (δ.δ 0).δ}, Nonempty (Building.Iso β ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k)))) → R.g (R.S.A.X.PObj.levelVal 1 (F.xb k)) = buildingClass δ β := fun k _ hi =>
    (buildingClass_bld (F.Tb k) (F.Tb k).mem).symm.trans (buildingClass_eq.2 (hi.map Iso.symm))
  exact ⟨⟨F, U, G, g, h1, ht, key 0 hg.iso₁, key 1 hg.iso₂, key 2 hg.isoc⟩, hg⟩

end SFT

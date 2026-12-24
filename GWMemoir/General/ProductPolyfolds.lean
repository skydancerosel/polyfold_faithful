import GWMemoir.General.RefinedMaps
import Polyfold.Chapter15.ProductEp
import Polyfold.Chapter15.CubeEp
import Polyfold.Chapter19.BasicRegularity

/-!
# The product of a manifold and a polyfold

H. Hofer, K. Wysocki, E. Zehnder, *Polyfold and Fredholm Theory*, Definitions 7.1.3, 16.1.1; *Applications of Polyfold
Theory I*, Theorem 1.8 and Theorem 1.12 (the space `Q^m × M̄_{g,m}`).

* `prodOrbitHomeomorph`: `A × |X| ≃ |A × X|` for an M-polyfold `A`, considered as a trivial ep-groupoid.
* **`isZhou_trivial_prod`**: if `X` satisfies (ZHOU), so does `A × X`.
* **`prodPolyfoldStructure P q`**: the polyfold structure on `A × W` for a compact M-polyfold `A` and a polyfold structure on
  `W`; `equiv_prodPolyfoldStructure`; **`prodClass`**: the polyfold class on `A × W`.
* **`LocalLifts.prod`**: local lifts of the map `(f, g) : Z → A × W` from an sc-smooth `f` on the objects, constant on the
  isomorphism classes, and local lifts of `g`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter
open Polyfold

noncomputable section

namespace GWMemoir.General

universe u

section Product

variable {A : Type u} [TopologicalSpace A] [T2Space A] [ParacompactSpace A] (P : MPolyfold A)

/-- **The product `A × X`** of an M-polyfold and an ep-groupoid. -/
def trivialProd (X : EP.{u}) : EP.{u} :=
  haveI := MPolyfold.paracompactSpace_prod P X.X.PObj
  haveI := MPolyfold.paracompactSpace_prod P X.X.PMor
  ⟨A × X.Obj, A × X.Mor, (EpGroupoid.trivial P).prod X.X⟩

variable (X : EP.{u})

lemma trivialProd_π_eq_iff (p q : A × X.Obj) :
    (trivialProd P X).X.π p = (trivialProd P X).X.π q ↔ p.1 = q.1 ∧ X.X.π p.2 = X.X.π q.2 := by
  haveI := MPolyfold.paracompactSpace_prod P X.X.PObj
  haveI := MPolyfold.paracompactSpace_prod P X.X.PMor
  refine (EpGroupoid.prod_π_eq_π_iff (EpGroupoid.trivial P) X.X p q).trans (and_congr_left fun _ => ?_)
  rw [GroupoidStr.π_eq_π_iff]
  exact ⟨fun ⟨φ, h1, h2⟩ => h1.symm.trans h2, fun h => ⟨p.1, rfl, h⟩⟩

/-- The map `(a, |x|) ↦ |(a, x)|`. -/
def prodOrbitMap (z : A × X.X.OrbitSpace) : (trivialProd P X).X.OrbitSpace :=
  Quotient.lift (fun x : X.Obj => (trivialProd P X).X.π (z.1, x))
    (fun _ _ h => (trivialProd_π_eq_iff P X _ _).2 ⟨rfl, Quotient.sound h⟩) z.2

lemma prodOrbitMap_π (a : A) (x : X.Obj) : prodOrbitMap P X (a, X.X.π x) = (trivialProd P X).X.π (a, x) := rfl

theorem bijective_prodOrbitMap : Bijective (prodOrbitMap P X) := by
  constructor
  · rintro ⟨a, z⟩ ⟨a', z'⟩ h
    obtain ⟨x, rfl⟩ := X.X.surjective_π z
    obtain ⟨x', rfl⟩ := X.X.surjective_π z'
    obtain ⟨h1, h2⟩ := (trivialProd_π_eq_iff P X _ _).1 h
    exact Prod.ext h1 h2
  · intro z
    obtain ⟨⟨a, x⟩, rfl⟩ := (trivialProd P X).X.surjective_π z
    exact ⟨(a, X.X.π x), rfl⟩

lemma isOpenMap_π (Y : EP.{u}) : IsOpenMap Y.X.π := Y.X.proposition_7_1_8

theorem isOpenMap_prodOrbitMap : IsOpenMap (prodOrbitMap P X) := by
  intro O hO
  have e : prodOrbitMap P X '' O = (trivialProd P X).X.π '' (Prod.map id X.X.π ⁻¹' O) := by
    ext o
    constructor
    · rintro ⟨⟨a, z⟩, hp, rfl⟩
      obtain ⟨x, rfl⟩ := X.X.surjective_π z
      exact ⟨(a, x), hp, rfl⟩
    · rintro ⟨⟨a, x⟩, hp, rfl⟩
      exact ⟨(a, X.X.π x), hp, rfl⟩
  rw [e]
  exact isOpenMap_π (trivialProd P X) _ (hO.preimage (continuous_id.prodMap X.X.continuous_π))

theorem continuous_prodOrbitMap : Continuous (prodOrbitMap P X) := by
  have h1 : IsOpenQuotientMap (Prod.map id X.X.π : A × X.Obj → A × X.X.OrbitSpace) :=
    IsOpenQuotientMap.id.prodMap ⟨X.X.surjective_π, X.X.continuous_π, isOpenMap_π X⟩
  refine h1.isQuotientMap.continuous_iff.2 ?_
  exact (trivialProd P X).X.continuous_π

/-- **`A × |X| ≃ |A × X|`.** -/
def prodOrbitHomeomorph : A × X.X.OrbitSpace ≃ₜ (trivialProd P X).X.OrbitSpace :=
  Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective _ (bijective_prodOrbitMap P X))
    (continuous_prodOrbitMap P X) (isOpenMap_prodOrbitMap P X)

/-- The functor `x ↦ (a, x)`. -/
def sliceFunctor {a : A} (ha : a ∈ P.smoothSet) : EpFunctor X.X (trivialProd P X).X where
  obj x := (a, x)
  mor φ := (a, φ)
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_comp _ _ _ := rfl
  mor_unit _ := rfl
  isScSmoothMap_obj :=
    haveI := MPolyfold.paracompactSpace_prod P X.X.PObj
    MPolyfold.IsScSmoothOn.prodMk (MPolyfold.isScSmoothMap_const_of_mem_smoothSet_poly ha) MPolyfold.isScSmoothMap_id
  isScSmoothMap_mor :=
    haveI := MPolyfold.paracompactSpace_prod P X.X.PMor
    MPolyfold.IsScSmoothOn.prodMk (MPolyfold.isScSmoothMap_const_of_mem_smoothSet_poly ha) MPolyfold.isScSmoothMap_id

/-- The projection onto `X`. -/
def sndFunctor : EpFunctor (trivialProd P X).X X.X :=
  haveI := MPolyfold.paracompactSpace_prod P X.X.PObj
  haveI := MPolyfold.paracompactSpace_prod P X.X.PMor
  EpGroupoid.prodSnd (EpGroupoid.trivial P) X.X

/-- **(ZHOU) for the product.** -/
theorem isZhou_trivial_prod (h : X.X.IsZhou) : (trivialProd P X).X.IsZhou := by
  haveI := MPolyfold.paracompactSpace_prod P X.X.PObj
  haveI := MPolyfold.paracompactSpace_prod P X.X.PMor
  intro y g hg
  let z := (trivialProd P X).X.PObj.smoothVal y
  have hy : z ∈ (trivialProd P X).X.PObj.smoothSet := (trivialProd P X).X.PObj.smoothVal_mem y
  have ha : z.1 ∈ P.smoothSet := mem_iInter.2 fun k =>
    (MPolyfold.isScSmoothMap_fst P X.X.PObj).mapsTo_levelSet k (mem_iInter.1 hy k)
  have hx : z.2 ∈ X.X.PObj.smoothSet := mem_iInter.2 fun k =>
    (MPolyfold.isScSmoothMap_snd P X.X.PObj).mapsTo_levelSet k (mem_iInter.1 hy k)
  let x' : X.X.PObj.SmoothLevel := X.X.PObj.smoothMk z.2 hx
  let g' : X.X.Isotropy z.2 := ⟨g.val.2, congrArg Prod.snd g.src_val, congrArg Prod.snd g.tgt_val⟩
  have e1 : g.val = (sliceFunctor P X ha).mor g'.val := Prod.ext (show g.val.1 = z.1 from congrArg Prod.fst g.src_val) rfl
  have h1 : g' ∈ X.X.trivialSubgroup z.2 := by
    refine h x' g' fun v hv => ?_
    have hv' : X.X.PObj.levelVal 1 (X.X.PObj.tangentProj v) = z.2 := by rw [hv]; rfl
    have hg1 : g'.val ∈ X.X.PMor.levelSet 1 :=
      (X.X.mem_levelSet_src_iff _ 1).1 (by rw [g'.src_val]; exact mem_iInter.1 hx 1)
    have h2 := hg ((sliceFunctor P X ha).tangent.obj v) (MPolyfold.level_ext (by
      refine (MPolyfold.levelVal_tangentProj_tangentMap (sliceFunctor P X ha).isScSmoothMap_obj v).trans ?_
      rw [hv']
      rfl))
    rw [e1, (sliceFunctor P X ha).tangentMor_mor hg1 (hv'.trans g'.src_val.symm)] at h2
    have h3 : ∀ w, (sndFunctor P X).tangent.obj ((sliceFunctor P X ha).tangent.obj w) = w := fun w => by
      have h4 := congrFun (MPolyfold.tangentMap_comp (sndFunctor P X).isScSmoothMap_obj
        (sliceFunctor P X ha).isScSmoothMap_obj) w
      exact h4.symm.trans (congrFun MPolyfold.tangentMap_id w)
    have h5 := congrArg (sndFunctor P X).tangent.obj h2
    rwa [h3, h3] at h5
  have h2 := X.X.mem_trivialSet_iff_eventually.1 (X.X.mem_trivialSubgroup.1 h1)
  refine (trivialProd P X).X.mem_trivialSubgroup.2 ((trivialProd P X).X.mem_trivialSet_iff_eventually.2 ?_)
  have h3 : Tendsto (Prod.snd : A × X.Mor → X.Mor) (𝓝 g.val) (𝓝 g'.val) := continuous_snd.continuousAt
  filter_upwards [h3.eventually h2] with ψ hψ
  exact Prod.ext rfl hψ

/-! ## 2. The polyfold structure on `A × W` -/

variable [CompactSpace A] {W : Type u} [TopologicalSpace W]

/-- **The polyfold structure on `A × W`** for a compact M-polyfold `A`. -/
def prodPolyfoldStructure (q : PolyfoldStructure W) : PolyfoldStructure (A × W) where
  X := trivialProd P q.X
  paracompact := by
    have : ParacompactSpace q.X.X.OrbitSpace := q.paracompact
    exact (prodOrbitHomeomorph P q.X).paracompactSpace_iff.1 inferInstance
  isZhou := isZhou_trivial_prod P q.X q.isZhou
  β := (prodOrbitHomeomorph P q.X).symm.trans ((Homeomorph.refl A).prodCongr q.β)

lemma prodPolyfoldStructure_β_π (q : PolyfoldStructure W) (a : A) (x : q.X.Obj) :
    (prodPolyfoldStructure P q).β ((trivialProd P q.X).X.π (a, x)) = (a, q.β (q.X.X.π x)) := by
  have h : (prodOrbitHomeomorph P q.X).symm ((trivialProd P q.X).X.π (a, x)) = (a, q.X.X.π x) :=
    (prodOrbitHomeomorph P q.X).symm_apply_eq.2 rfl
  change ((Homeomorph.refl A).prodCongr q.β) ((prodOrbitHomeomorph P q.X).symm ((trivialProd P q.X).X.π (a, x))) = _
  rw [h]
  rfl

section Functorial

omit [CompactSpace A]

variable {X Y : EP.{u}}

/-- The functor `id × F`. -/
def idProd (F : EpFunctor X.X Y.X) : EpFunctor (trivialProd P X).X (trivialProd P Y).X where
  obj p := (p.1, F.obj p.2)
  mor φ := (φ.1, F.mor φ.2)
  src_mor φ := Prod.ext rfl (F.src_mor φ.2)
  tgt_mor φ := Prod.ext rfl (F.tgt_mor φ.2)
  mor_comp φ ψ h := Prod.ext rfl (F.mor_comp φ.2 ψ.2 (congrArg Prod.snd h))
  mor_unit x := Prod.ext rfl (F.mor_unit x.2)
  isScSmoothMap_obj :=
    haveI := MPolyfold.paracompactSpace_prod P X.X.PObj
    haveI := MPolyfold.paracompactSpace_prod P Y.X.PObj
    MPolyfold.IsScSmoothOn.prodMk (MPolyfold.isScSmoothMap_fst P X.X.PObj)
      (F.isScSmoothMap_obj.comp (MPolyfold.isScSmoothMap_snd P X.X.PObj))
  isScSmoothMap_mor :=
    haveI := MPolyfold.paracompactSpace_prod P X.X.PMor
    haveI := MPolyfold.paracompactSpace_prod P Y.X.PMor
    MPolyfold.IsScSmoothOn.prodMk (MPolyfold.isScSmoothMap_fst P X.X.PMor)
      (F.isScSmoothMap_mor.comp (MPolyfold.isScSmoothMap_snd P X.X.PMor))

/-- `id × F` is an equivalence if `F` is one. -/
theorem isEquivalence_idProd {F : EpFunctor X.X Y.X} (hF : F.IsEquivalence) : (idProd P F).IsEquivalence := by
  haveI := MPolyfold.paracompactSpace_prod P X.X.PObj
  haveI := MPolyfold.paracompactSpace_prod P Y.X.PObj
  refine (idProd P F).lemma_10_1_2 { faithful := ?_, full := ?_, essSurj := ?_ } ?_
  · refine (GroupoidFunctor.faithful_iff _).2 fun φ φ' hs ht he => ?_
    have e1 : φ.1 = φ'.1 := congrArg (fun q : A × Y.Mor => q.1) he
    exact Prod.ext e1 ((GroupoidFunctor.faithful_iff _).1 hF.faithful _ _ (congrArg Prod.snd hs)
      (congrArg Prod.snd ht) (congrArg (fun q : A × Y.Mor => q.2) he))
  · refine (GroupoidFunctor.full_iff _).2 fun x x' ψ hs ht => ?_
    obtain ⟨φ, h1, h2, h3⟩ := (GroupoidFunctor.full_iff _).1 hF.full x.2 x'.2 ψ.2 (congrArg Prod.snd hs)
      (congrArg Prod.snd ht)
    have e1 : ψ.1 = x.1 := congrArg Prod.fst hs
    have e2 : ψ.1 = x'.1 := congrArg Prod.fst ht
    exact ⟨(ψ.1, φ), Prod.ext e1 h1, Prod.ext e2 h2, Prod.ext rfl h3⟩
  · refine (GroupoidFunctor.essSurj_iff _).2 fun y => ?_
    obtain ⟨x, hx⟩ := hF.isHomeomorph_orbitMap.surjective (Y.X.π y.2)
    obtain ⟨x, rfl⟩ := X.X.surjective_π x
    obtain ⟨ψ, h1, h2⟩ := (GroupoidStr.π_eq_π_iff _).1 hx
    exact ⟨(y.1, x), (y.1, ψ), Prod.ext rfl h1, Prod.ext rfl h2⟩
  · exact MPolyfold.IsLocalScDiffeo.prodMap (MPolyfold.isLocalScDiffeo_id (P := P)) hF.isLocalScDiffeo_obj

end Functorial

/-- Equivalent polyfold structures have equivalent products. -/
theorem equiv_prodPolyfoldStructure {q q' : PolyfoldStructure W} (h : PolyfoldStructure.Equiv q q') :
    PolyfoldStructure.Equiv (prodPolyfoldStructure P q) (prodPolyfoldStructure P q') := by
  obtain ⟨f, hf, hβ⟩ := h
  obtain ⟨d, rfl, hd⟩ := EPLocalization.EPLoc.exists_diagram_of_isGeneralizedIso hf
  let d' : EPLocalization.Diagram (trivialProd P q.X) (trivialProd P q'.X) :=
    ⟨trivialProd P d.A, idProd P d.F, isEquivalence_idProd P d.isEquivalence_F, idProd P d.Φ⟩
  refine ⟨EPLocalization.EPLoc.homMk d', (EPLocalization.EPLoc.theorem_10_3_10 d').1.2 (isEquivalence_idProd P hd),
    funext fun z => ?_⟩
  obtain ⟨w, rfl⟩ := (isEquivalence_idProd P d.isEquivalence_F).isHomeomorph_orbitMap.surjective z
  obtain ⟨⟨a, x⟩, rfl⟩ := (trivialProd P d.A).X.surjective_π w
  have h1 : d'.orbitMap (d'.F.orbitMap (d'.A.X.π (a, x))) = (trivialProd P q'.X).X.π (a, d.Φ.obj x) :=
    d'.orbitMap_orbitMap_F _
  have h2 : d.orbitMap (d.F.orbitMap (d.A.X.π x)) = q'.X.X.π (d.Φ.obj x) := d.orbitMap_orbitMap_F _
  have h3 := congrFun hβ (q.X.X.π (d.F.obj x))
  refine (prodPolyfoldStructure_β_π P q a (d.F.obj x)).trans ?_
  refine Eq.trans ?_ (congrArg (prodPolyfoldStructure P q').β h1).symm
  refine Eq.trans ?_ (prodPolyfoldStructure_β_π P q' a (d.Φ.obj x)).symm
  refine Prod.ext rfl (h3.trans ?_)
  exact congrArg q'.β h2

/-- **The polyfold class on `A × W`** for a compact M-polyfold `A` and a polyfold `W`. -/
def prodClass (d : PolyfoldClass W) : PolyfoldClass (A × W) :=
  Quotient.map (prodPolyfoldStructure P) (fun _ _ h => equiv_prodPolyfoldStructure P h) d

lemma prodClass_mk (q : PolyfoldStructure W) :
    prodClass P (⟦q⟧ : PolyfoldClass W) = (⟦prodPolyfoldStructure P q⟧ : PolyfoldClass (A × W)) := rfl

/-! ## 3. Maps into the product -/

/-- **Local lifts of `(f, g)`** from local lifts of `g` and an sc-smooth map `f`, constant on isomorphism classes. -/
def LocalLifts.prod {X Y : EP.{u}} {ι : Type u} (F : LocalLifts X Y ι) {f : X.Obj → A}
    (hf : X.X.PObj.IsScSmoothMap P f) (hinv : ∀ φ : X.Mor, f (X.X.src φ) = f (X.X.tgt φ)) :
    LocalLifts X (trivialProd P Y) ι where
  cover := F.cover
  obj i x := (f x, F.obj i x)
  smooth i :=
    haveI := MPolyfold.paracompactSpace_prod P Y.X.PObj
    MPolyfold.IsScSmoothOn.prodMk (hf.mono (F.cover.isOpen i) (subset_univ _)) (F.smooth i)
  mor q := (f (X.X.src q.1.2), F.mor q)
  src_mor q := Prod.ext rfl (F.src_mor q)
  tgt_mor q := Prod.ext (hinv _) (F.tgt_mor q)
  mor_comp q q' h := by
    have h' := (EpGroupoid.OpenCover.src_eq_tgt h).2
    refine Prod.ext ?_ (F.mor_comp q q' h)
    change f (X.X.src (F.cover.comp q q').1.2) = f (X.X.src q.1.2)
    rw [EpGroupoid.OpenCover.comp_val h', X.X.src_comp _ _ h', h', hinv]
  mor_unit p := Prod.ext (congrArg f (X.X.src_unit _)) (F.mor_unit p)
  continuous_mor i j :=
    ((continuousOn_univ.1 hf.continuousOn).comp (X.X.continuous_src.comp continuous_subtype_val)).prodMk
      (F.continuous_mor i j)

end Product

end GWMemoir.General

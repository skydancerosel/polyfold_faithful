import GWMemoir.ReductionsRegularity
import Polyfold.Chapter17.SubpolyfoldStructure

/-!
# The restriction of a polyfold construction to an open part of the orbit space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4 (the polyfolds `Z_{A,g,m} ⊂ Z`);
Hofer, Wysocki, Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 17.1.3, 17.1.6, 17.1.8, 17.1.22.

Let `C` be a groupoidal category with a metrizable topology on `|C|`, with a polyfold construction `S`, and `A` a set of
objects whose image `|A|` is open in `|C|`.  The full subcategory on `A` (`GCT.sub`) has the polyfold construction whose
uniformizers `G ⋉ O → A` are those of `S` with all values in `A`; the M-polyfolds `O` and the transition M-polyfolds
are those of `S`.

* `SubGCT.extend`, `SubGCT.corestrict`: uniformizers of the subcategory are the uniformizers of `C` with values in `A`.
* `SubGCT.trHomeo`: the transition sets of the two are the same.
* **`SubGCT.construction`**: the polyfold construction of the subcategory.
* `SubGCT.continuous_hat`; **`SubGCT.isEffective_construction`**, **`SubGCT.isZhou_construction`**: effectiveness and
  (ZHOU), from the conditions on the single uniformizers.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open Polyfold Polyfold.GCT

noncomputable section

namespace GWMemoir.General.SubGCT

universe u

variable {C : GCT.{u}} {A : Set C.Obj}

/-! ## 1. Uniformizers with values in `A` -/

/-- A uniformizer of the full subcategory on `A`, as a uniformizer of `C`. -/
def extendU (Ψ : (C.sub A).toGroupoidalCategory.Uniformizer) : C.toGroupoidalCategory.Uniformizer where
  O := Ψ.O
  P := Ψ.P
  G := Ψ.G
  smooth_smul := Ψ.smooth_smul
  functor :=
    { obj := fun q => (show A from Ψ.obj q).1
      mor := fun p => (show C.toGroupoidStr.morOn A from Ψ.mor p).1
      src_mor := fun p => congrArg Subtype.val (Ψ.src_mor p)
      tgt_mor := fun p => congrArg Subtype.val (Ψ.tgt_mor p)
      mor_comp := fun p p' h => by
        have h1 := congrArg Subtype.val (Ψ.functor.mor_comp p p' h)
        refine h1.trans (C.toGroupoidStr.fullSub_comp_coe A _ _ ?_)
        have e1 := congrArg Subtype.val (Ψ.src_mor p)
        have e2 := congrArg Subtype.val (Ψ.tgt_mor p')
        exact e1.trans ((congrArg (fun q => (show A from Ψ.obj q).1) h).trans e2.symm)
      mor_unit := fun q => congrArg Subtype.val (Ψ.functor.mor_unit q) }
  injective_obj := fun _ _ h => Ψ.injective_obj (Subtype.ext h)
  full := (GroupoidFunctor.full_iff _).2 fun x x' ψ hs ht => by
    obtain ⟨g, hg, hψ⟩ := Ψ.exists_smul_eq_mor (q := x) (q' := x')
      (φ := (⟨ψ, by rw [hs]; exact (show A from Ψ.obj x).2, by rw [ht]; exact (show A from Ψ.obj x').2⟩ :
        C.toGroupoidStr.morOn A)) (Subtype.ext hs) (Subtype.ext ht)
    exact ⟨(g, x), rfl, hg, congrArg Subtype.val hψ⟩
  faithful := (GroupoidFunctor.faithful_iff _).2 fun _ _ _ _ he => Ψ.mor_injective (Subtype.ext he)

/-- A uniformizer of `C` with values in `A`, as a uniformizer of the full subcategory. -/
def corestrictU (Ψ : C.toGroupoidalCategory.Uniformizer) (h : ∀ q, Ψ.obj q ∈ A) :
    (C.sub A).toGroupoidalCategory.Uniformizer where
  O := Ψ.O
  P := Ψ.P
  G := Ψ.G
  smooth_smul := Ψ.smooth_smul
  functor :=
    { obj := fun q => (⟨Ψ.obj q, h q⟩ : A)
      mor := fun p => (⟨Ψ.mor p, by rw [Ψ.src_mor]; exact h _, by rw [Ψ.tgt_mor]; exact h _⟩ :
        C.toGroupoidStr.morOn A)
      src_mor := fun p => Subtype.ext (Ψ.src_mor p)
      tgt_mor := fun p => Subtype.ext (Ψ.tgt_mor p)
      mor_comp := fun p p' hp => by
        refine Subtype.ext ((Ψ.functor.mor_comp p p' hp).trans
          (C.toGroupoidStr.fullSub_comp_coe A
            ⟨Ψ.mor p, by rw [Ψ.src_mor]; exact h _, by rw [Ψ.tgt_mor]; exact h _⟩
            ⟨Ψ.mor p', by rw [Ψ.src_mor]; exact h _, by rw [Ψ.tgt_mor]; exact h _⟩ ?_).symm)
        exact (Ψ.src_mor p).trans ((congrArg Ψ.obj hp).trans (Ψ.tgt_mor p').symm)
      mor_unit := fun q => Subtype.ext (Ψ.functor.mor_unit q) }
  injective_obj := fun _ _ h' => Ψ.injective_obj (congrArg Subtype.val h')
  full := (GroupoidFunctor.full_iff _).2 fun x x' ψ hs ht => by
    obtain ⟨g, hg, hψ⟩ := Ψ.exists_smul_eq_mor (q := x) (q' := x')
      (φ := (show C.toGroupoidStr.morOn A from ψ).1) (congrArg Subtype.val hs) (congrArg Subtype.val ht)
    exact ⟨(g, x), rfl, hg, Subtype.ext hψ⟩
  faithful := (GroupoidFunctor.faithful_iff _).2 fun _ _ _ _ he =>
    Ψ.mor_injective (congrArg Subtype.val he)

theorem extendU_corestrictU (Ψ : C.toGroupoidalCategory.Uniformizer) (h : ∀ q, Ψ.obj q ∈ A) :
    extendU (corestrictU Ψ h) = Ψ := rfl

theorem corestrictU_extendU (Ψ : (C.sub A).toGroupoidalCategory.Uniformizer)
    (h : ∀ q, (extendU Ψ).obj q ∈ A) : corestrictU (extendU Ψ) h = Ψ := rfl

/-- The map `|A| → |C|` is an open embedding if `|A|` is open in `|C|`. -/
theorem isOpenEmbedding_subOrbitMap (hA : IsOpen (C.toGroupoidStr.π '' A)) :
    @IsOpenEmbedding _ _ (C.sub A).top _ (C.subOrbitMap A) := by
  let _ : TopologicalSpace (C.toGroupoidStr.fullSub A).OrbitSpace := (C.sub A).top
  refine ⟨C.isEmbedding_subOrbitMap A, ?_⟩
  have h : range (C.subOrbitMap A) = C.toGroupoidStr.π '' A := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      induction w using Quotient.inductionOn with
      | h a => exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(C.toGroupoidStr.fullSub A).π ⟨a, ha⟩, rfl⟩
  rw [← h] at hA
  exact hA

theorem orbitMap_extendU (Ψ : (C.sub A).toGroupoidalCategory.Uniformizer) :
    (extendU Ψ).functor.orbitMap = C.subOrbitMap A ∘ Ψ.functor.orbitMap := by
  funext z
  induction z using Quotient.inductionOn with
  | h _ => rfl

/-- **A local uniformizer of the subcategory is a local uniformizer of `C`.** -/
def extend (hA : IsOpen (C.toGroupoidStr.π '' A)) (Ψ : (C.sub A).LocalUniformizer) : C.LocalUniformizer where
  toUniformizer := extendU Ψ.toUniformizer
  isOpenEmbedding_orbitMap := by
    rw [orbitMap_extendU]
    exact (isOpenEmbedding_subOrbitMap hA).comp Ψ.isOpenEmbedding_orbitMap

/-- **A local uniformizer of `C` with values in `A` is a local uniformizer of the subcategory.** -/
def corestrict (hA : IsOpen (C.toGroupoidStr.π '' A)) (Ψ : C.LocalUniformizer) (h : ∀ q, Ψ.obj q ∈ A) :
    (C.sub A).LocalUniformizer where
  toUniformizer := corestrictU Ψ.toUniformizer h
  isOpenEmbedding_orbitMap := by
    have h1 : IsOpenEmbedding (C.subOrbitMap A ∘ (corestrictU Ψ.toUniformizer h).functor.orbitMap) := by
      rw [← orbitMap_extendU]
      exact Ψ.isOpenEmbedding_orbitMap
    exact (IsOpenEmbedding.of_comp_iff _ (isOpenEmbedding_subOrbitMap hA)).1 h1

theorem extend_corestrict (hA : IsOpen (C.toGroupoidStr.π '' A)) (Ψ : C.LocalUniformizer)
    (h : ∀ q, Ψ.obj q ∈ A) : extend hA (corestrict hA Ψ h) = Ψ := rfl

/-! ## 2. The transition sets -/

/-- **The transitions between two uniformizers of the subcategory** are their transitions in `C`. -/
def trEquiv (Ψ Ψ' : (C.sub A).toGroupoidalCategory.Uniformizer) :
    Ψ.Trans Ψ' ≃ (extendU Ψ).Trans (extendU Ψ') where
  toFun a := ⟨a.src, (show C.toGroupoidStr.morOn A from a.mor).1, a.tgt, congrArg Subtype.val a.src_mor,
    congrArg Subtype.val a.tgt_mor⟩
  invFun b := ⟨b.src, (⟨b.mor, by rw [b.src_mor]; exact (show A from Ψ.obj b.src).2,
      by rw [b.tgt_mor]; exact (show A from Ψ'.obj b.tgt).2⟩ : C.toGroupoidStr.morOn A), b.tgt,
    Subtype.ext b.src_mor, Subtype.ext b.tgt_mor⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem trEquiv_src {Ψ Ψ' : (C.sub A).toGroupoidalCategory.Uniformizer} (a : Ψ.Trans Ψ') :
    (trEquiv Ψ Ψ' a).src = a.src := rfl

@[simp] theorem trEquiv_tgt {Ψ Ψ' : (C.sub A).toGroupoidalCategory.Uniformizer} (a : Ψ.Trans Ψ') :
    (trEquiv Ψ Ψ' a).tgt = a.tgt := rfl

theorem trEquiv_mor {Ψ Ψ' : (C.sub A).toGroupoidalCategory.Uniformizer} (a : Ψ.Trans Ψ') :
    (trEquiv Ψ Ψ' a).mor = (show C.toGroupoidStr.morOn A from a.mor).1 := rfl

/-- The composition of transitions. -/
theorem trEquiv_comp {Ψ Ψ' Ψ'' : (C.sub A).toGroupoidalCategory.Uniformizer} (a : Ψ'.Trans Ψ'')
    (b : Ψ.Trans Ψ') (h : a.src = b.tgt) :
    trEquiv Ψ Ψ'' (GroupoidStr.TransitionSet.comp a b
        (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt h)) =
      GroupoidStr.TransitionSet.comp (trEquiv Ψ' Ψ'' a) (trEquiv Ψ Ψ' b)
        (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt (a := trEquiv Ψ' Ψ'' a)
          (b := trEquiv Ψ Ψ' b) h) := by
  refine GroupoidStr.TransitionSet.ext rfl ?_ rfl
  exact C.toGroupoidStr.fullSub_comp_coe A _ _
    (congrArg Subtype.val (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt h))

variable (hA : IsOpen (C.toGroupoidStr.π '' A)) (S : C.PolyfoldConstruction)

/-- The local uniformizers of `S` at `α` with values in `A`. -/
def consF (α : (C.sub A).Obj) : Set (C.sub A).LocalUniformizer :=
  {Ψ | extend hA Ψ ∈ S.F (show A from α).1}

/-- A uniformizer of the subcategory as a uniformizer of `S`. -/
def unif (Ψ : GCT.Unif (consF hA S)) : S.Unif := ⟨extend hA Ψ.1, _, Ψ.2.choose_spec⟩

/-- The transition set with the topology and the M-polyfold structure of `S`. -/
def TrOn (Ψ Ψ' : GCT.Unif (consF hA S)) : Type u := Ψ.1.Trans Ψ'.1

/-- The transitions as transitions in `S`. -/
def trOnEquiv (Ψ Ψ' : GCT.Unif (consF hA S)) : TrOn hA S Ψ Ψ' ≃ S.Tr (unif hA S Ψ) (unif hA S Ψ') :=
  trEquiv Ψ.1.toUniformizer Ψ'.1.toUniformizer

instance (Ψ Ψ' : GCT.Unif (consF hA S)) : TopologicalSpace (TrOn hA S Ψ Ψ') :=
  TopologicalSpace.induced (trOnEquiv hA S Ψ Ψ') inferInstance

/-- **The transition sets of the subcategory and of `C` are homeomorphic.** -/
def trHomeo (Ψ Ψ' : GCT.Unif (consF hA S)) : TrOn hA S Ψ Ψ' ≃ₜ S.Tr (unif hA S Ψ) (unif hA S Ψ') :=
  Equiv.toHomeomorphOfIsInducing (trOnEquiv hA S Ψ Ψ') ⟨rfl⟩

instance (Ψ Ψ' : GCT.Unif (consF hA S)) : T2Space (TrOn hA S Ψ Ψ') :=
  (trHomeo hA S Ψ Ψ').isEmbedding.t2Space

instance (Ψ Ψ' : GCT.Unif (consF hA S)) : ParacompactSpace (TrOn hA S Ψ Ψ') :=
  (trHomeo hA S Ψ Ψ').isClosedEmbedding.paracompactSpace

/-- The M-polyfold of the transitions. -/
def trPoly (Ψ Ψ' : GCT.Unif (consF hA S)) : MPolyfold (TrOn hA S Ψ Ψ') :=
  (S.transPolyfold (unif hA S Ψ) (unif hA S Ψ')).transport (trHomeo hA S Ψ Ψ').symm

theorem isLocalScDiffeo_trHomeo (Ψ Ψ' : GCT.Unif (consF hA S)) :
    (trPoly hA S Ψ Ψ').IsLocalScDiffeo (S.transPolyfold (unif hA S Ψ) (unif hA S Ψ')) (trHomeo hA S Ψ Ψ') :=
  MPolyfold.isLocalScDiffeo_transport_symm _ (trHomeo hA S Ψ Ψ').symm

theorem isScSmoothMap_trHomeo_symm (Ψ Ψ' : GCT.Unif (consF hA S)) :
    (S.transPolyfold (unif hA S Ψ) (unif hA S Ψ')).IsScSmoothMap (trPoly hA S Ψ Ψ')
      (trHomeo hA S Ψ Ψ').symm :=
  MPolyfold.isScSmoothMap_transport _ (trHomeo hA S Ψ Ψ').symm

theorem isLocalScDiffeo_src (Ψ Ψ' : GCT.Unif (consF hA S)) :
    (trPoly hA S Ψ Ψ').IsLocalScDiffeo Ψ.1.P fun a : TrOn hA S Ψ Ψ' => a.src :=
  (S.isLocalScDiffeo_trSrc (unif hA S Ψ) (unif hA S Ψ')).comp (isLocalScDiffeo_trHomeo hA S Ψ Ψ')

theorem isLocalScDiffeo_tgt (Ψ Ψ' : GCT.Unif (consF hA S)) :
    (trPoly hA S Ψ Ψ').IsLocalScDiffeo Ψ'.1.P fun a : TrOn hA S Ψ Ψ' => a.tgt :=
  (S.isLocalScDiffeo_trTgt (unif hA S Ψ) (unif hA S Ψ')).comp (isLocalScDiffeo_trHomeo hA S Ψ Ψ')

theorem isScSmoothMap_mul (Ψ Ψ' Ψ'' : GCT.Unif (consF hA S)) :
    MPolyfold.IsScSmoothOnFibredProduct (trPoly hA S Ψ' Ψ'') (trPoly hA S Ψ Ψ') (trPoly hA S Ψ Ψ'')
      (isLocalScDiffeo_src hA S Ψ' Ψ'') (isLocalScDiffeo_tgt hA S Ψ Ψ').isScSmoothMap
      fun x => (show TrOn hA S Ψ Ψ'' from GroupoidStr.TransitionSet.mul x) := by
  let P₁ := trPoly hA S Ψ' Ψ''
  let P₂ := trPoly hA S Ψ Ψ'
  let Q₁ := S.transPolyfold (unif hA S Ψ') (unif hA S Ψ'')
  let Q₂ := S.transPolyfold (unif hA S Ψ) (unif hA S Ψ')
  let _ := MPolyfold.paracompactSpace_prod P₁ P₂
  let _ := (P₁.prod P₂).paracompactSpace_subtype
    (MPolyfold.fibredProduct (fun a : TrOn hA S Ψ' Ψ'' => a.src) (fun a : TrOn hA S Ψ Ψ' => a.tgt))
  let _ := MPolyfold.paracompactSpace_prod Q₁ Q₂
  let _ := (Q₁.prod Q₂).paracompactSpace_subtype
    (MPolyfold.fibredProduct (fun a : S.Tr (unif hA S Ψ') (unif hA S Ψ'') => a.src)
      (fun a : S.Tr (unif hA S Ψ) (unif hA S Ψ') => a.tgt))
  have hF := MPolyfold.isSubMPolyfold_fibredProduct
    (S.isLocalScDiffeo_trSrc (unif hA S Ψ') (unif hA S Ψ''))
    (S.isLocalScDiffeo_trTgt (unif hA S Ψ) (unif hA S Ψ')).isScSmoothMap
  have hF' := MPolyfold.isSubMPolyfold_fibredProduct (isLocalScDiffeo_src hA S Ψ' Ψ'')
    (isLocalScDiffeo_tgt hA S Ψ Ψ').isScSmoothMap
  have hm : (MPolyfold.subPolyfold hF).IsScSmoothMap (S.transPolyfold (unif hA S Ψ) (unif hA S Ψ''))
      fun x => S.toTr (GroupoidStr.TransitionSet.mul x) :=
    S.isScSmoothMap_trMul (unif hA S Ψ) (unif hA S Ψ') (unif hA S Ψ'')
  let e₁ := trHomeo hA S Ψ' Ψ''
  let e₂ := trHomeo hA S Ψ Ψ'
  let j : MPolyfold.fibredProduct (fun a : TrOn hA S Ψ' Ψ'' => a.src) (fun a : TrOn hA S Ψ Ψ' => a.tgt) →
      MPolyfold.fibredProduct (fun a : S.Tr (unif hA S Ψ') (unif hA S Ψ'') => a.src)
        (fun a : S.Tr (unif hA S Ψ) (unif hA S Ψ') => a.tgt) :=
    fun x => ⟨(e₁ x.1.1, e₂ x.1.2), x.2⟩
  have hi := MPolyfold.subPolyfold_inclusion_isScSmooth hF'
  have h1 : (MPolyfold.subPolyfold hF').IsScSmoothMap Q₁ fun x => e₁ x.1.1 :=
    (isLocalScDiffeo_trHomeo hA S Ψ' Ψ'').isScSmoothMap.comp ((MPolyfold.isScSmoothMap_fst P₁ P₂).comp hi)
  have h2 : (MPolyfold.subPolyfold hF').IsScSmoothMap Q₂ fun x => e₂ x.1.2 :=
    (isLocalScDiffeo_trHomeo hA S Ψ Ψ').isScSmoothMap.comp ((MPolyfold.isScSmoothMap_snd P₁ P₂).comp hi)
  have hj : (MPolyfold.subPolyfold hF').IsScSmoothMap (MPolyfold.subPolyfold hF) j :=
    MPolyfold.isScSmoothOn_subPolyfold_of_val hF (MPolyfold.IsScSmoothOn.prodMk h1 h2)
  change (MPolyfold.subPolyfold hF').IsScSmoothMap (trPoly hA S Ψ Ψ'') _
  refine ((isScSmoothMap_trHomeo_symm hA S Ψ Ψ'').comp (hm.comp hj)).congr fun x _ => ?_
  exact (trHomeo hA S Ψ Ψ'').injective (((trHomeo hA S Ψ Ψ'').apply_symm_apply _).trans
    (trEquiv_comp x.1.1 x.1.2 x.2).symm)

/-! ## 3. The polyfold construction -/

/-- **The polyfold construction of the full subcategory on `A`**: the uniformizers of `S` with values in `A`, with
the transition M-polyfolds of `S`. -/
def construction : (C.sub A).PolyfoldConstruction where
  F := consF hA S
  isAt α Ψ h := by
    obtain ⟨q, hq⟩ := S.isAt _ _ h
    exact ⟨q, Subtype.ext hq⟩
  topM Ψ Ψ' := (inferInstance : TopologicalSpace (TrOn hA S Ψ Ψ'))
  t2M Ψ Ψ' := (inferInstance : T2Space (TrOn hA S Ψ Ψ'))
  paraM Ψ Ψ' := (inferInstance : ParacompactSpace (TrOn hA S Ψ Ψ'))
  M := trPoly hA S
  isLocalScDiffeo_src := isLocalScDiffeo_src hA S
  isLocalScDiffeo_tgt := isLocalScDiffeo_tgt hA S
  isScSmoothMap_unit Ψ :=
    (isScSmoothMap_trHomeo_symm hA S Ψ Ψ).comp (S.isScSmoothMap_trUnit (unif hA S Ψ))
  isScSmoothMap_inv Ψ Ψ' :=
    (isScSmoothMap_trHomeo_symm hA S Ψ' Ψ).comp
      ((S.isScSmoothMap_trInv (unif hA S Ψ) (unif hA S Ψ')).comp
        (isLocalScDiffeo_trHomeo hA S Ψ Ψ').isScSmoothMap)
  isScSmoothMap_mul := isScSmoothMap_mul hA S

/-- The homeomorphism of the transition sets, for the construction. -/
abbrev trH (Ψ Ψ' : (construction hA S).Unif) :
    (construction hA S).Tr Ψ Ψ' ≃ₜ S.Tr (unif hA S Ψ) (unif hA S Ψ') := trHomeo hA S Ψ Ψ'

/-- The map `Ψ̂` of the restriction is continuous if that of `Ψ` is. -/
theorem continuous_hat (Ψ : (construction hA S).Unif) (h : Continuous (S.hat (unif hA S Ψ))) :
    Continuous ((construction hA S).hat Ψ) := by
  refine (trH hA S Ψ Ψ).isInducing.continuous_iff.2 ?_
  exact h

/-! ## 4. Effectiveness and (ZHOU) -/

/-- **The restriction covers the subcategory** if every object of `A` is isomorphic to a value of a uniformizer of
`S` with values in `A`. -/
theorem exists_covering (hc : ∀ a ∈ A, ∃ Ψ : S.Unif, (∀ q, Ψ.1.obj q ∈ A) ∧
      C.toGroupoidStr.π a ∈ Ψ.1.footprint) :
    Nonempty (construction hA S).CoveringFamily := by
  refine (construction hA S).toUniformizerConstruction.exists_coveringFamily_iff.2
    (eq_univ_of_forall fun z => ?_)
  induction z using Quotient.inductionOn with
  | h a =>
    obtain ⟨Ψ, hΨ, hz⟩ := hc a.1 a.2
    obtain ⟨α, hα⟩ := Ψ.2
    obtain ⟨q, hq⟩ := S.isAt α Ψ.1 hα
    have hαA : α ∈ A := hq ▸ hΨ q
    refine mem_iUnion.2 ⟨⟨corestrict hA Ψ.1 hΨ, ⟨α, hαA⟩, hα⟩, ?_⟩
    obtain ⟨p, hp⟩ := Ψ.1.mem_footprint_iff.1 hz
    refine (LocalUniformizer.mem_footprint_iff _).2 ⟨p, ?_⟩
    exact C.toGroupoidStr.injective_orbitMap_fullSubInclusion A hp

variable {hA S}

/-- **Effectiveness of the restriction.** -/
theorem isEffective_construction (c : (construction hA S).CoveringFamily)
    (hh : ∀ Ψ : S.Unif, Continuous (S.hat Ψ)) (hf : ∀ Ψ : S.Unif, IsLocallyFaithful Ψ.1.toUniformizer) :
    (construction hA S).IsEffective :=
  ⟨c, isEffective_model c.Ψ (fun i => continuous_hat hA S (c.Ψ i) (hh _))
    fun i => hf (unif hA S (c.Ψ i))⟩

open GCT.PolyfoldConstruction in
/-- **(ZHOU) for a construction whose uniformizers are tangent-faithful at the smooth points.** -/
theorem isZhou_of_tangentFaithful {C : GCT.{u}} {S : C.PolyfoldConstruction} (c : S.CoveringFamily)
    (hh : ∀ i, Continuous (S.hat (c.Ψ i)))
    (hf : ∀ i, ∀ y, IsTangentFaithfulAt (c.Ψ i).1.toUniformizer y) : S.IsZhou := by
  refine ⟨c, (EpGroupoid.isZhou_iff_forall_isZhouAt _).2 fun y => ?_⟩
  rcases hyv : (S.modelEP c.Ψ).X.PObj.smoothVal y with ⟨j, q⟩
  have hyS : (⟨j, q⟩ : S.ModelObj c.Ψ) ∈ (S.modelEP c.Ψ).X.PObj.smoothSet :=
    hyv ▸ (S.modelEP c.Ψ).X.PObj.smoothVal_mem y
  have hq : q ∈ (c.Ψ j).1.P.smoothSet :=
    ((MPolyfold.isLocalScDiffeo_sigmaMk (fun i => (c.Ψ i).1.P) j).mem_smoothSet_iff q).1 hyS
  have hX : (c.Ψ j).1.toUniformizer.ep.IsZhouAt ((c.Ψ j).1.P.smoothMk q hq) :=
    ((c.Ψ j).1.toUniformizer.isZhouAt_iff _).1 (isZhouAt_of_isTangentFaithfulAt (hf j _))
  refine (pieceFunctor c.Ψ j (hh j)).isZhouAt_of_isZhouAt (isLocalScDiffeo_pieceFunctor_obj c.Ψ j (hh j))
    (full_pieceFunctor c.Ψ j (hh j)) hq hX y (ψ := (S.modelEP c.Ψ).X.unit ⟨j, q⟩)
    ((S.modelEP c.Ψ).X.src_unit _) (((S.modelEP c.Ψ).X.tgt_unit _).trans hyv.symm)

/-- **(ZHOU) for the restriction.** -/
theorem isZhou_construction (c : (construction hA S).CoveringFamily)
    (hh : ∀ Ψ : S.Unif, Continuous (S.hat Ψ))
    (hf : ∀ (Ψ : S.Unif) (y), IsTangentFaithfulAt Ψ.1.toUniformizer y) : (construction hA S).IsZhou :=
  isZhou_of_tangentFaithful c (fun i => continuous_hat hA S (c.Ψ i) (hh _))
    fun i y => hf (unif hA S (c.Ψ i)) y

end GWMemoir.General.SubGCT

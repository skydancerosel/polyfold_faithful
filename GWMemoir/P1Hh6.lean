import GWMemoir.P1Hh5
import GWMemoir.P1Hf5

/-!
# The charts at a twisted centre on the chain of three spheres: the uniformizer

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6, 3.9 and
Proposition 3.12.  For a chart `D : P1hhDat` with `P1hhOK`:

* `p1hhPoly`: the set `O` is an sc-smooth retract, an open subset of the untwisted one
  (`p1hh_isOpen_old`), and so an M-polyfold;
* **`p1hhUnif`**: the uniformizer `(O, {1}, q ↦ p1hhObj q)` on the full subcategory of its stable
  maps; `p1hhUnif_obj`, `p1hhUnif_surjective`;
* **`p1hh_class`**: every object has genus `0` and the class `[ℙ¹]`;
* **`p1hh_iso_iff`**: the chart is injective on isomorphism classes;
* **`p1hh_isOpenEmbedding`**: in a family of uniformizers with the local transition property
  `T4gLocalTrans`, the chart is an open embedding into the set of isomorphism classes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-! ## 1. The M-polyfold -/

/-- **`O` is an sc-smooth retract.** -/
theorem p1hh_isScRetract (D : P1hhDat) :
    IsScRetract (parDom (ℂ × ℂ) (ntEuSc C)) (univ ×ˢ univ) (p1hhO C hβ D) :=
  proposition_2_3_1_one (p1cu_isScRetract C hβ D.r)
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

/-- The centre `(0, 0)` of `O`. -/
def p1hhO0 (D : P1hhDat) : p1hhO C hβ D :=
  ⟨0, (p1cuO0 C hβ D.pos).2, by
    change ‖(0 : ℂ × ℂ)‖ < D.s
    rw [norm_zero]; exact D.spos⟩

/-- `O` in the universe of the uniformizers. -/
abbrev p1hhOU (D : P1hhDat) : Type 1 := ULift.{1} (p1hhO C hβ D)

/-- **`O` as an M-polyfold**, with its single chart. -/
abbrev p1hhPoly (D : P1hhDat) : MPolyfold (p1hhOU C hβ D) :=
  saUPolyR (p1hh_isScRetract C hβ D) (p1hhO0 C hβ D)

/-- **`O` is an open subset of the set `O` of the untwisted chart.** -/
theorem p1hh_isOpen_old (D : P1hhDat) :
    Topology.IsOpenEmbedding (p1hhOld (C := C) (hβ := hβ) (D := D)) := by
  refine ⟨⟨⟨?_⟩, fun x x' h => Subtype.ext (congrArg (fun z : p1cuO C hβ D.r => z.1) h)⟩, ?_⟩
  · rw [instTopologicalSpaceSubtype, instTopologicalSpaceSubtype, induced_compose]
    rfl
  · have : range (p1hhOld (C := C) (hβ := hβ) (D := D)) = {x | ‖x.1.1‖ < D.s} := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2.2, fun hx => ⟨⟨x.1, x.2, hx⟩, rfl⟩⟩
    rw [this]
    exact isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
      continuous_const

/-! ## 2. The category of the chart -/

section Cat

variable {D : P1hhDat} (h : P1hhOK C D) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)

local notation "OO" => p1hhOU C hβ D

/-- **The object map on `ULift O`.** -/
def p1hhMap (z : OO) : StableMap omS2 3 3 (C.δ 0) := p1hhObj h z.down

/-- The stable maps of the chart. -/
def p1hhOb : Set (StableMap omS2 3 3 (C.δ 0)) := range (p1hhMap C hβ h)

/-- **Every map of the chart has only the identity as automorphism.** -/
theorem p1hh_haut : ∀ α ∈ p1hhOb C hβ h, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  rintro _ ⟨z, rfl⟩ g
  exact p1hh_aut h z.down g

include h1 hL in
lemma p1hhOb_fin : ∀ α ∈ p1hhOb C hβ h, ∀ β' ∈ p1hhOb C hβ h, Finite (StableMap.Iso α β') := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  have : Subsingleton ((p1hhMap C hβ h z).Iso (p1hhMap C hβ h z')) :=
    ⟨fun f g => p1hh_iso_eq h z.down z'.down h1 hL f g⟩
  exact Finite.of_subsingleton

/-- **The full subcategory of the stable maps of the chart.** -/
abbrev p1hhCat : GroupoidalCategory.{1} := gwSub (p1hhOb C hβ h) (p1hhOb_fin C hβ h h1 hL)

local notation "𝒞" => p1hhCat C hβ h h1 hL

/-- The object of a point. -/
def p1hhObjC (z : OO) : (𝒞).Obj := ⟨p1hhMap C hβ h z, z, rfl⟩

variable {C hβ h h1 hL}

/-- **The object map is injective** (Proposition 3.12). -/
theorem p1hhObjC_injective : Injective (p1hhObjC C hβ h h1 hL) := by
  intro z z' e
  have e1 : p1hhMap C hβ h z = p1hhMap C hβ h z' := congrArg Subtype.val e
  have f : (p1hhMap C hβ h z).Iso (p1hhMap C hβ h z') := e1 ▸ StableMap.Iso.refl _
  exact ULift.ext _ _ (p1hh_inj h z.down z'.down h1 hL f)

/-- **Every morphism of the category of the chart is a unit.** -/
theorem p1hhCat_mor_eq_unit (φ : (𝒞).Mor) :
    φ = (𝒞).toGroupoidStr.unit ((𝒞).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β', f⟩, hα, hβ'⟩ := φ
  obtain ⟨z, hz⟩ := hα
  obtain ⟨z', hz'⟩ := hβ'
  change p1hhMap C hβ h z = α at hz
  change p1hhMap C hβ h z' = β' at hz'
  subst hz
  have hb : β' = p1hhMap C hβ h z := by
    subst hz'
    have hzz : z' = z := (ULift.ext _ _ (p1hh_inj h z.down z'.down h1 hL f)).symm
    rw [hzz]
  subst hb
  have hf : f = StableMap.Iso.refl _ := p1hh_aut h z.down f
  subst hf
  rfl

theorem p1hhCat_src_eq_tgt (φ : (𝒞).Mor) :
    (𝒞).toGroupoidStr.src φ = (𝒞).toGroupoidStr.tgt φ := by
  conv_rhs => rw [p1hhCat_mor_eq_unit φ]
  exact ((𝒞).toGroupoidStr.tgt_unit _).symm

end Cat

/-! ## 3. The uniformizer -/

section Unif

variable {D : P1hhDat} (h : P1hhOK C D) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)

local notation "OO" => p1hhOU C hβ D

/-- The trivial action of `{1}` on `O`. -/
@[instance_reducible] def p1hhAct : MulAction PUnit.{2} OO where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local notation "𝒞" => p1hhCat C hβ h h1 hL

/-- The functor `{1} ⋉ O → p1hhCat`, every morphism to a unit. -/
def p1hhFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} OO _ (p1hhAct C hβ)) (𝒞).toGroupoidStr :=
  letI := p1hhAct C hβ (D := D)
  { obj := fun z => p1hhObjC C hβ h h1 hL z
    mor := fun p => (𝒞).toGroupoidStr.unit (p1hhObjC C hβ h h1 hL p.2)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y hxy => by
      have h' : x.2 = y.2 := hxy
      change (𝒞).toGroupoidStr.unit (p1hhObjC C hβ h h1 hL y.2) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit (p1hhObjC C hβ h h1 hL x.2))
          ((𝒞).toGroupoidStr.unit (p1hhObjC C hβ h h1 hL y.2))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The good uniformizing family at a twisted centre on the chain** (Definition 3.9,
Proposition 3.12): `O` with its M-polyfold structure, `G = {1}`, `((a₁, a₂), x) ↦ p1hhObj`; fully
faithful and injective on objects. -/
def p1hhUnif : (𝒞).Uniformizer where
  O := OO
  P := p1hhPoly C hβ D
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1hhAct C hβ
  smooth_smul _ := (p1hhPoly C hβ D).isScSmoothMap_id
  functor := p1hhFunctor C hβ h h1 hL
  injective_obj z z' e := p1hhObjC_injective e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := p1hhObjC_injective
      (hs.symm.trans ((p1hhCat_src_eq_tgt φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (p1hhObjC C hβ h h1 hL z) = φ
    rw [p1hhCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem p1hhUnif_obj (z : OO) : ((p1hhUnif C hβ h h1 hL).obj z).1 = p1hhObj h z.down := rfl

/-- **Every object of `p1hhCat` is in the image of `p1hhUnif`.** -/
theorem p1hhUnif_surjective (a : (𝒞).Obj) :
    ∃ z : (p1hhUnif C hβ h h1 hL).O, (p1hhUnif C hβ h h1 hL).obj z = a := by
  obtain ⟨_, z, rfl⟩ := a
  exact ⟨z, rfl⟩

instance p1hhUnif_subsingleton : Subsingleton (p1hhUnif C hβ h h1 hL).G :=
  inferInstanceAs (Subsingleton PUnit)

/-- **Every object of the chart has genus `0` and the class `[ℙ¹]`.** -/
theorem p1hh_class (z : (p1hhUnif C hβ h h1 hL).O) :
    ((p1hhUnif C hβ h h1 hL).obj z).1.dom.arithGenus = 0 ∧
      P1soClass ((p1hhUnif C hβ h h1 hL).obj z).1.dom ((p1hhUnif C hβ h h1 hL).obj z).1.u :=
  ⟨p1hhObj_genus h z.down, p1hhObj_class h z.down⟩

variable {C hβ} in
include h1 hL in
/-- **The chart is injective on isomorphism classes.** -/
theorem p1hh_iso_iff (q q' : p1hhO C hβ D) :
    Nonempty ((p1hhObj h q).Iso (p1hhObj h q')) ↔ q = q' :=
  ⟨fun ⟨f⟩ => p1hh_inj h q q' h1 hL f, fun e => e ▸ ⟨StableMap.Iso.refl _⟩⟩

end Unif

/-! ## 4. The object at the centre -/

section Centre

variable {C hβ} {D : P1hhDat} (h : P1hhOK C D)

/-- **The object of the centre `(0, 0)`** is the chain with the twisted centre
`V(y) = M_{A(y)}(u₀(y))`. -/
theorem p1hhObj_centre : (p1hhObj h (p1hhO0 C hβ D)).dom = chain3Dom D.lab ∧
    HEq (p1hhObj h (p1hhO0 C hβ D)).u (p1hhV D.A) := by
  obtain ⟨h2, h3⟩ := p1hhObj_dom_u_00 h (p1hhO0 C hβ D) rfl rfl
  refine ⟨h2, h3.trans (heq_of_eq ?_)⟩
  change D.A.act (p1hhU C 0) = _
  rw [p1hhU_zero]; rfl

end Centre

/-! ## 5. The chart in a family of charts -/

section Classes

variable {ι : Type} {d : ℝ} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (Φ : ι → (t4gCat Ob haut).Uniformizer)

/-- **Every chart is an open embedding into the set of isomorphism classes** near its centre, for a
family of charts with trivial groups and the local transition property `T4gLocalTrans`. -/
theorem p1hh_isOpenEmbedding (hG : ∀ i, Subsingleton (Φ i).G)
    (hT : ∀ i j, T4gLocalTrans Ob haut (Φ i) (Φ j)) (i : ι) :
    Topology.IsOpenEmbedding (p1hfπ Φ i) := p1hf_isOpenEmbedding Φ hG hT i

end Classes

end GWMemoir

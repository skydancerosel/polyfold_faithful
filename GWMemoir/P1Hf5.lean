import GWMemoir.P1Hf4
import GWMemoir.P1NP312Unif
import GWMemoir.Torus4GlobT1

/-!
# The charts at a twisted nodal centre: the uniformizer

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6, 3.9 and
Proposition 3.12.  For a chart `D : P1hfDat` with `P1hfOK`:

* `p1hfPoly`: the set `O = {(a, η) | |a| < a₁, |a| < s, π_a η = η, ‖η‖ < r}` is an sc-smooth
  retract, an open subset of the untwisted one, and so an M-polyfold;
* **`p1hfUnif`**: the uniformizer `(O, {1}, (a, η) ↦ p1hfObj (a, η))` on the full subcategory of its
  stable maps, `p1hfUnif_obj`, `p1hfUnif_surjective`;
* **`p1hf_class`**: every object has genus `0` and the class `[ℙ¹]`;
* **`p1hf_dom`**: the domain is nodal for `a = 0` and has no node for `a ≠ 0`;
* **`p1hf_isOpenEmbedding`**: in a family of uniformizers with the local transition property
  `T4gLocalTrans`, every chart is an open embedding into the set of isomorphism classes, with the
  topology for which a set is open if its preimage in every chart is.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-! ## 1. The M-polyfold -/

/-- **`O` is an sc-smooth retract.** -/
theorem p1hf_isScRetract (D : P1hfDat) :
    IsScRetract ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) (univ ×ˢ univ)
      (p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) :=
  proposition_2_3_1_one (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ D.r)
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

/-- The centre `(0, 0)` of `O`. -/
def p1hfO0 (D : P1hfDat) : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D :=
  ⟨(0, 0), (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ D.pos).2, by
    change ‖(0 : ℂ)‖ < D.s
    rw [norm_zero]; exact D.spos⟩

/-- `O` in the universe of the uniformizers. -/
abbrev p1hfOU (D : P1hfDat) : Type 1 := ULift.{1} (p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D)

/-- **`O` as an M-polyfold**, with its single chart. -/
abbrev p1hfPoly (D : P1hfDat) : MPolyfold (p1hfOU hA δ h0 hmono hD hG hσ hδ0 hβ D) :=
  saUPolyR (p1hf_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ D)
    (p1hfO0 hA δ h0 hmono hD hG hσ hδ0 hβ D)

/-- **`O` is an open subset of the set `O` of the untwisted chart.** -/
theorem p1hf_isOpen_old (D : P1hfDat) :
    Topology.IsOpenEmbedding (p1hfOld (hA := hA) (δ := δ) (h0 := h0) (hmono := hmono) (hD := hD)
      (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) (D := D)) := by
  refine ⟨⟨⟨?_⟩, fun x x' h => Subtype.ext (congrArg (fun z : p1NO _ _ _ _ _ _ _ _ _ _ => z.1) h)⟩,
    ?_⟩
  · rw [instTopologicalSpaceSubtype, instTopologicalSpaceSubtype, induced_compose]
    rfl
  · have : range (p1hfOld (hA := hA) (δ := δ) (h0 := h0) (hmono := hmono) (hD := hD)
        (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) (D := D)) =
        {x | ‖x.1.1‖ < D.s} := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2.2, fun hx => ⟨⟨x.1, x.2, hx⟩, rfl⟩⟩
    rw [this]
    exact isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
      continuous_const

/-! ## 2. The category of the chart -/

section Cat

variable {D : P1hfDat} (h : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)

local notation "OO" => p1hfOU hA δ h0 hmono hD hG hσ hδ0 hβ D

/-- **The object map on `ULift O`.** -/
def p1hfMap (z : OO) : StableMap omS2 3 3 (δ 0) := p1hfObj h z.down

/-- The stable maps of the chart. -/
def p1hfOb : Set (StableMap omS2 3 3 (δ 0)) := range (p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h)

/-- **Every map of the chart has only the identity as automorphism.** -/
theorem p1hf_haut : ∀ α ∈ p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h, ∀ g : StableMap.Iso α α,
    g = StableMap.Iso.refl α := by
  rintro _ ⟨z, rfl⟩ g
  exact p1hf_aut h z.down g

include h1 in
lemma p1hfOb_fin : ∀ α ∈ p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h,
    ∀ β' ∈ p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h, Finite (StableMap.Iso α β') := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  have : Subsingleton ((p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h z).Iso
      (p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h z')) :=
    ⟨fun f g => p1hf_iso_eq h z.down z'.down h1 f g⟩
  exact Finite.of_subsingleton

/-- **The full subcategory of the stable maps of the chart.** -/
abbrev p1hfCat : GroupoidalCategory.{1} :=
  gwSub (p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h) (p1hfOb_fin hA δ h0 hmono hD hG hσ hδ0 hβ h h1)

local notation "𝒞" => p1hfCat hA δ h0 hmono hD hG hσ hδ0 hβ h h1

/-- The object of a point. -/
def p1hfObjC (z : OO) : (𝒞).Obj := ⟨p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h z, z, rfl⟩

variable {hA δ h0 hmono hD hG hσ hδ0 hβ h h1}

/-- **The object map is injective** (Proposition 3.12). -/
theorem p1hfObjC_injective : Injective (p1hfObjC hA δ h0 hmono hD hG hσ hδ0 hβ h h1) := by
  intro z z' e
  have e1 : p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h z =
      p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h z' := congrArg Subtype.val e
  have f : (p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h z).Iso
      (p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h z') := e1 ▸ StableMap.Iso.refl _
  exact ULift.ext _ _ (p1hf_inj h z.down z'.down h1 f)

/-- **Every morphism of the category of the chart is a unit.** -/
theorem p1hfCat_mor_eq_unit (φ : (𝒞).Mor) :
    φ = (𝒞).toGroupoidStr.unit ((𝒞).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β', f⟩, hα, hβ'⟩ := φ
  obtain ⟨z, hz⟩ := hα
  obtain ⟨z', hz'⟩ := hβ'
  change p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h z = α at hz
  change p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h z' = β' at hz'
  subst hz
  have hb : β' = p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h z := by
    subst hz'
    have hzz : z' = z := (ULift.ext _ _ (p1hf_inj h z.down z'.down h1 f)).symm
    rw [hzz]
  subst hb
  have hf : f = StableMap.Iso.refl _ := p1hf_aut h z.down f
  subst hf
  rfl

theorem p1hfCat_src_eq_tgt (φ : (𝒞).Mor) :
    (𝒞).toGroupoidStr.src φ = (𝒞).toGroupoidStr.tgt φ := by
  conv_rhs => rw [p1hfCat_mor_eq_unit φ]
  exact ((𝒞).toGroupoidStr.tgt_unit _).symm

end Cat

/-! ## 3. The uniformizer -/

section Unif

variable {D : P1hfDat} (h : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)

local notation "OO" => p1hfOU hA δ h0 hmono hD hG hσ hδ0 hβ D

/-- The trivial action of `{1}` on `O`. -/
@[instance_reducible] def p1hfAct : MulAction PUnit.{2} OO where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local notation "𝒞" => p1hfCat hA δ h0 hmono hD hG hσ hδ0 hβ h h1

/-- The functor `{1} ⋉ O → p1hfCat`, every morphism to a unit. -/
def p1hfFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} OO _ (p1hfAct hA δ h0 hmono hD hG hσ hδ0 hβ))
    (𝒞).toGroupoidStr :=
  letI := p1hfAct hA δ h0 hmono hD hG hσ hδ0 hβ (D := D)
  { obj := fun z => p1hfObjC hA δ h0 hmono hD hG hσ hδ0 hβ h h1 z
    mor := fun p => (𝒞).toGroupoidStr.unit (p1hfObjC hA δ h0 hmono hD hG hσ hδ0 hβ h h1 p.2)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y hxy => by
      have h' : x.2 = y.2 := hxy
      change (𝒞).toGroupoidStr.unit (p1hfObjC hA δ h0 hmono hD hG hσ hδ0 hβ h h1 y.2) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit
          (p1hfObjC hA δ h0 hmono hD hG hσ hδ0 hβ h h1 x.2)) ((𝒞).toGroupoidStr.unit
            (p1hfObjC hA δ h0 hmono hD hG hσ hδ0 hβ h h1 y.2))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The good uniformizing family at a twisted nodal centre** (Definition 3.9, Proposition 3.12):
`O` with its M-polyfold structure, `G = {1}`, `(a, η) ↦ p1hfObj h (a, η)`; fully faithful and
injective on objects. -/
def p1hfUnif : (𝒞).Uniformizer where
  O := OO
  P := p1hfPoly hA δ h0 hmono hD hG hσ hδ0 hβ D
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1hfAct hA δ h0 hmono hD hG hσ hδ0 hβ
  smooth_smul _ := (p1hfPoly hA δ h0 hmono hD hG hσ hδ0 hβ D).isScSmoothMap_id
  functor := p1hfFunctor hA δ h0 hmono hD hG hσ hδ0 hβ h h1
  injective_obj z z' e := p1hfObjC_injective e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := p1hfObjC_injective
      (hs.symm.trans ((p1hfCat_src_eq_tgt φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (p1hfObjC hA δ h0 hmono hD hG hσ hδ0 hβ h h1 z) = φ
    rw [p1hfCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem p1hfUnif_obj (z : OO) :
    ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).obj z).1 = p1hfObj h z.down := rfl

/-- **Every object of `p1hfCat` is in the image of `p1hfUnif`.** -/
theorem p1hfUnif_surjective (a : (𝒞).Obj) :
    ∃ z : (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).O,
      (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).obj z = a := by
  obtain ⟨_, z, rfl⟩ := a
  exact ⟨z, rfl⟩

instance p1hfUnif_subsingleton : Subsingleton (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).G :=
  inferInstanceAs (Subsingleton PUnit)

/-- **Every object of the chart has genus `0` and the class `[ℙ¹]`.** -/
theorem p1hf_class (z : (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).O) :
    ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).obj z).1.dom.arithGenus = 0 ∧
      P1soClass ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).obj z).1.dom
        ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).obj z).1.u :=
  ⟨p1hfObj_genus h z.down, p1hfObj_class h z.down⟩

variable {hA δ h0 hmono hD hG hσ hδ0 hβ} in
/-- **The domain has one node for `a = 0` and no node for `a ≠ 0`.** -/
theorem p1hf_dom (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) :
    (x.1.1 = 0 → (p1hfObj h x).dom.nodes.ncard = 1) ∧
      (x.1.1 ≠ 0 → (p1hfObj h x).dom.nodes = ∅) := by
  refine ⟨fun ha0 => ?_, fun ha0 => ?_⟩
  · rw [p1hfObj_of_zero h x ha0]
    exact ncard_singleton _
  · rw [p1hfObj_of_ne h x ha0]
    rfl

end Unif

/-! ## 4. Charts and isomorphism classes -/

section Classes

variable {ι : Type} {d : ℝ} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (Φ : ι → (t4gCat Ob haut).Uniformizer)

/-- Isomorphism of stable maps in the union of the categories of a family of charts. -/
def p1hfSetoid : Setoid (⋃ i, Ob i) where
  r α β := Nonempty (StableMap.Iso α.1 β.1)
  iseqv := ⟨fun _ => ⟨StableMap.Iso.refl _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- **The isomorphism classes of the maps of a family of charts.** -/
def P1hfCls (_Φ : ι → (t4gCat Ob haut).Uniformizer) : Type 1 := Quotient (p1hfSetoid (Ob := Ob))

/-- **A chart on the set of isomorphism classes.** -/
def p1hfπ (i : ι) (q : (Φ i).O) : P1hfCls Φ :=
  Quotient.mk (p1hfSetoid (Ob := Ob)) ((Φ i).obj q)

lemma p1hfπ_eq {i j : ι} {q : (Φ i).O} {q' : (Φ j).O} : p1hfπ Φ i q = p1hfπ Φ j q' ↔
    Nonempty (StableMap.Iso ((Φ i).obj q).1 ((Φ j).obj q').1) := Quotient.eq

/-- The topology: a set is open if its preimage in every chart is open. -/
instance p1hfClsTop : TopologicalSpace (P1hfCls Φ) where
  IsOpen U := ∀ i, IsOpen (p1hfπ Φ i ⁻¹' U)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ h h' i := (h i).inter (h' i)
  isOpen_sUnion S H i := by
    rw [sUnion_eq_biUnion, preimage_iUnion₂]
    exact isOpen_biUnion fun U hU => H U hU i

/-- **Every chart is an open embedding into the set of isomorphism classes**, for a family of
charts with trivial groups and the local transition property. -/
theorem p1hf_isOpenEmbedding (hG' : ∀ i, Subsingleton (Φ i).G)
    (hL : ∀ i j, T4gLocalTrans Ob haut (Φ i) (Φ j)) (i : ι) :
    Topology.IsOpenEmbedding (p1hfπ Φ i) := by
  refine .of_continuous_injective_isOpenMap ⟨fun U hU => hU i⟩ (fun q q' e => ?_) ?_
  · obtain ⟨f⟩ := (p1hfπ_eq Φ).1 e
    have := hG' i
    exact t4g_eq_of_iso (Φ := Φ i) f
  · intro W hW j
    refine isOpen_iff_forall_mem_open.2 fun q' hq' => ?_
    obtain ⟨q, hq, e⟩ := hq'
    obtain ⟨f⟩ := (p1hfπ_eq Φ).1 e
    obtain ⟨V, τ, g, hV, hqV, hτ, hi, hd⟩ := hL i j (t4gTr q q' f)
    change q ∈ V at hqV
    change τ q = q' at hτ
    have hd' := hd.restrict (hV.inter hW) inter_subset_left
    refine ⟨τ '' (V ∩ W), ?_, ?_, hτ ▸ mem_image_of_mem τ ⟨hqV, hq⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx.2, (p1hfπ_eq Φ).2 (hi x hx.1)⟩
    · rw [hd'.image_eq]
      exact hd'.isOpen_target

end Classes

/-- **The chart is injective on isomorphism classes.** -/
theorem p1hf_iso_iff {D : P1hfDat} (h : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)
    (x x' : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) :
    Nonempty ((p1hfObj h x).Iso (p1hfObj h x')) ↔ x = x' :=
  ⟨fun ⟨f⟩ => p1hf_inj h x x' h1 f, fun e => e ▸ ⟨StableMap.Iso.refl _⟩⟩

end GWMemoir

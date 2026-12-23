import GWMemoir.P1Hg3

/-!
# The charts at a twisted triple point: the uniformizer

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6, 3.9 and
Proposition 3.12.  For a tree chart `C` at the triple point and `D : P1hgDat` with `P1hgOK`:

* `p1hgO C D`: the points `(λ, a, η)` with `|λ| < t`, `|a| < a₁`, `|a| < s`, `π_a η = η`, `‖η‖ < r`,
  the set `p1t1O` of the untwisted chart with the disc of the moduli and the bound `s`;
  `p1hgPoly`: an sc-smooth retract, and so an M-polyfold; `p1hgO_sub_cr`: it lies in the domain of
  the Cauchy–Riemann conclusions of the untwisted chart for small `r`, `s`.
* `p1hgParC`: the parameter `(κ₀ + λ, a, η)` of a point.
* **`p1hgUnif`**: the uniformizer `(O, {1}, (λ, a, η) ↦ p1hgObj (κ₀ + λ, a, η))` on the full
  subcategory of its stable maps, `p1hgUnif_obj`, `p1hgUnif_surjective`, `p1hgUnif_centre`.
* **`p1hg_class`**: every object has genus `0` and the class `[ℙ¹]`; **`p1hg_dom`**: the domain is
  nodal for `a = 0` and has no node for `a ≠ 0`; `p1hg_ev`: the evaluation.
* **`p1hg_iso_iff`**: the chart is injective on isomorphism classes.  In a family of uniformizers
  with the local transition property `T4gLocalTrans` every chart with trivial group is an open
  embedding into the set of isomorphism classes (`p1hf_isOpenEmbedding`, stated for all such
families). -/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The M-polyfold -/

section Set

variable (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ} (hβ : IsCutoff β) (D : P1hgDat)

/-- **The set of the chart**: `(λ, a, η)` with `κ₀ + λ` in the disc of the moduli. -/
def p1hgO : Set ((parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :=
  p1t1O C hβ (ball D.κ₀ D.t) D.κ₀ D.r D.s

/-- **`O` is an sc-smooth retract.** -/
theorem p1hg_isScRetract : IsScRetract (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C))
    (univ ×ˢ univ) (p1hgO C hβ D) :=
  p1t1_isScRetract C hβ isOpen_ball D.κ₀ D.r D.s

/-- The centre `(0, 0, 0)` of `O`. -/
def p1hgO0 : p1hgO C hβ D := p1t1O0 C hβ (mem_ball_self D.tpos) D.pos D.spos

/-- `O` in the universe of the uniformizers. -/
abbrev p1hgOU : Type 1 := ULift.{1} (p1hgO C hβ D)

/-- **`O` as an M-polyfold**, with its single chart. -/
abbrev p1hgPoly : MPolyfold (p1hgOU C hβ D) :=
  saUPolyR (p1hg_isScRetract C hβ D) (p1hgO0 C hβ D)

/-- **`O` lies in the domain of the Cauchy–Riemann conclusions** of the untwisted chart, for small
radii. -/
theorem p1hgO_sub_cr (hr : D.r ≤ ntIdxRad C ntNodeDiscs_centre2) (hs : D.s ≤ ntA0 C) :
    p1hgO C hβ D ⊆ p1trcDom (ball D.κ₀ D.t) D.κ₀ (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
      {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2}) :=
  p1t1O_sub_cr C hβ hs hr

variable {C hβ D} (hle : P1NBLe C) (hE : P1TripObjE0 C)

/-- **The parameter `(κ₀ + λ, a, η)`** of a point of `O`. -/
def p1hgParC (z : p1hgO C hβ D) : P1hgPar (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 hβ D where
  κ := D.κ₀ + z.1.1.1
  x := p1toPt C hle hβ (p1tuPt (p1t1In z)) (p1tuPt_lt (p1t1In z))
  mem := z.2.1.1
  lt := (norm_le_pi_norm z.1.1.2 p1nbJ).trans_lt z.2.2
  zero := p1to_eta_zero C hle hE _

lemma p1hgParC_a (z : p1hgO C hβ D) : (p1hgParC hle hE z).x.1.1 = z.1.1.2 p1nbJ := rfl

lemma p1hgParC_κ (z : p1hgO C hβ D) : (p1hgParC hle hE z).κ = D.κ₀ + z.1.1.1 := rfl

lemma p1hgParC_v (z : p1hgO C hβ D) : (p1hgParC hle hE z).x.1.2 = p1nbIncl C hle z.1.2 := rfl

/-- **A point of `O` is determined by its parameter.** -/
theorem p1hgParC_injective : Injective (p1hgParC (hβ := hβ) (D := D) hle hE) := fun z z' e => by
  have e1 : D.κ₀ + z.1.1.1 = D.κ₀ + z'.1.1.1 := congrArg P1hgPar.κ e
  have e2 := congrArg P1hgPar.x e
  exact p1t1In_injective (p1tu_ext e1 (p1tp_toPt_inj C hle
    (ha := p1tuPt_lt (p1t1In z)) (ha' := p1tuPt_lt (p1t1In z')) e2))

end Set

/-! ## 2. The category of the chart -/

section Cat

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (h1 : ∀ j, (ntA2 C).s0 j = 1) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

local notation "OO" => p1hgOU C hβ D

/-- **The object map on `O`.** -/
def p1hgMap (z : OO) : StableMap omS2 3 3 (C.δ 0) := p1hgObj h (p1hgParC hle hE z.down)

/-- The stable maps of the chart. -/
def p1hgOb : Set (StableMap omS2 3 3 (C.δ 0)) := range (p1hgMap C hle hE hβ h)

/-- **Every map of the chart has only the identity as automorphism.** -/
theorem p1hg_haut : ∀ α ∈ p1hgOb C hle hE hβ h, ∀ g : StableMap.Iso α α,
    g = StableMap.Iso.refl α := by
  rintro _ ⟨z, rfl⟩ g
  exact p1hg_aut h _ g

include h1 in
lemma p1hgOb_fin : ∀ α ∈ p1hgOb C hle hE hβ h, ∀ β' ∈ p1hgOb C hle hE hβ h,
    Finite (StableMap.Iso α β') := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  have : Subsingleton ((p1hgMap C hle hE hβ h z).Iso (p1hgMap C hle hE hβ h z')) :=
    ⟨fun f g => p1hg_iso_eq h _ _ h1 f g⟩
  exact Finite.of_subsingleton

/-- **The full subcategory of the stable maps of the chart.** -/
abbrev p1hgCat : GroupoidalCategory.{1} :=
  gwSub (p1hgOb C hle hE hβ h) (p1hgOb_fin C hle hE h1 hβ h)

local notation "𝒞" => p1hgCat C hle hE h1 hβ h

/-- The object of a point. -/
def p1hgObjC (z : OO) : (𝒞).Obj := ⟨p1hgMap C hle hE hβ h z, z, rfl⟩

variable {C hle hE h1 hβ h}

include h1 in
/-- **Isomorphic objects come from the same point** (Proposition 3.12). -/
theorem p1hg_eq_of_iso {z z' : OO}
    (f : (p1hgMap C hle hE hβ h z).Iso (p1hgMap C hle hE hβ h z')) : z = z' :=
  ULift.ext _ _ (p1hgParC_injective hle hE (p1hg_inj h _ _ h1 f))

theorem p1hgObjC_injective : Injective (p1hgObjC C hle hE h1 hβ h) := by
  intro z z' e
  have e1 : p1hgMap C hle hE hβ h z = p1hgMap C hle hE hβ h z' := congrArg Subtype.val e
  have f : (p1hgMap C hle hE hβ h z).Iso (p1hgMap C hle hE hβ h z') := e1 ▸ StableMap.Iso.refl _
  exact p1hg_eq_of_iso (h1 := h1) f

/-- **Every morphism of the category of the chart is a unit.** -/
theorem p1hgCat_mor_eq_unit (φ : (𝒞).Mor) :
    φ = (𝒞).toGroupoidStr.unit ((𝒞).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β', f⟩, hα, hβ'⟩ := φ
  obtain ⟨z, hz⟩ := hα
  obtain ⟨z', hz'⟩ := hβ'
  change p1hgMap C hle hE hβ h z = α at hz
  change p1hgMap C hle hE hβ h z' = β' at hz'
  subst hz
  have hb : β' = p1hgMap C hle hE hβ h z := by
    subst hz'
    have hzz : z' = z := (p1hg_eq_of_iso (h1 := h1) f).symm
    rw [hzz]
  subst hb
  have hf : f = StableMap.Iso.refl _ := p1hg_aut h _ f
  subst hf
  rfl

theorem p1hgCat_src_eq_tgt (φ : (𝒞).Mor) :
    (𝒞).toGroupoidStr.src φ = (𝒞).toGroupoidStr.tgt φ := by
  conv_rhs => rw [p1hgCat_mor_eq_unit φ]
  exact ((𝒞).toGroupoidStr.tgt_unit _).symm

end Cat

/-! ## 3. The uniformizer -/

section Unif

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (h1 : ∀ j, (ntA2 C).s0 j = 1) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

local notation "OO" => p1hgOU C hβ D

/-- The trivial action of `{1}` on `O`. -/
@[instance_reducible] def p1hgAct : MulAction PUnit.{2} OO where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local notation "𝒞" => p1hgCat C hle hE h1 hβ h

/-- The functor `{1} ⋉ O → p1hgCat`, every morphism to a unit. -/
def p1hgFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} OO _ (p1hgAct C hβ)) (𝒞).toGroupoidStr :=
  letI := p1hgAct C hβ (D := D)
  { obj := fun z => p1hgObjC C hle hE h1 hβ h z
    mor := fun p => (𝒞).toGroupoidStr.unit (p1hgObjC C hle hE h1 hβ h p.2)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y hxy => by
      have h' : x.2 = y.2 := hxy
      change (𝒞).toGroupoidStr.unit (p1hgObjC C hle hE h1 hβ h y.2) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit (p1hgObjC C hle hE h1 hβ h x.2))
          ((𝒞).toGroupoidStr.unit (p1hgObjC C hle hE h1 hβ h y.2))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The good uniformizing family at a twisted triple point** (Definition 3.9, Proposition 3.12):
`O` with its M-polyfold structure, `G = {1}`, `(λ, a, η) ↦ p1hgObj h (κ₀ + λ, a, η)`; fully faithful
and injective on objects. -/
def p1hgUnif : (𝒞).Uniformizer where
  O := OO
  P := p1hgPoly C hβ D
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1hgAct C hβ
  smooth_smul _ := (p1hgPoly C hβ D).isScSmoothMap_id
  functor := p1hgFunctor C hle hE h1 hβ h
  injective_obj z z' e := p1hgObjC_injective e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := p1hgObjC_injective
      (hs.symm.trans ((p1hgCat_src_eq_tgt φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (p1hgObjC C hle hE h1 hβ h z) = φ
    rw [p1hgCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem p1hgUnif_obj (z : OO) :
    ((p1hgUnif C hle hE h1 hβ h).obj z).1 = p1hgObj h (p1hgParC hle hE z.down) := rfl

/-- **Every object of `p1hgCat` is in the image of `p1hgUnif`.** -/
theorem p1hgUnif_surjective (a : (𝒞).Obj) :
    ∃ z : (p1hgUnif C hle hE h1 hβ h).O, (p1hgUnif C hle hE h1 hβ h).obj z = a := by
  obtain ⟨_, z, rfl⟩ := a
  exact ⟨z, rfl⟩

instance p1hgUnif_subsingleton : Subsingleton (p1hgUnif C hle hE h1 hβ h).G :=
  inferInstanceAs (Subsingleton PUnit)

/-- The parameter of the centre is `(κ₀, 0, 0)`. -/
lemma p1hgParC_zero : (p1hgParC hle hE (p1hgO0 C hβ D)).κ = D.κ₀ ∧
    (p1hgParC hle hE (p1hgO0 C hβ D)).x.1.1 = 0 ∧
    p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1hgParC hle hE (p1hgO0 C hβ D)).x.1.2 = 0 :=
  ⟨add_zero _, rfl, p1to_eta_incl_zero C hle⟩

lemma p1hg_dom0F_congr {l k k' : ℂ} (e : k = k') (hl : P1TripLam l k) (hl' : P1TripLam l k') :
    p1TripDom0F l k hl = p1TripDom0F l k' hl' := by subst e; rfl

/-- **The object over the centre `(0, 0, 0)`** is the nodal domain with the modulus `κ₀`, with the
twisted centre `V`. -/
theorem p1hgUnif_centre (hl : P1TripLam D.l D.κ₀) :
    ((p1hgUnif C hle hE h1 hβ h).obj (ULift.up (p1hgO0 C hβ D))).1.dom = p1TripDom0F D.l D.κ₀ hl ∧
      HEq ((p1hgUnif C hle hE h1 hβ h).obj (ULift.up (p1hgO0 C hβ D))).1.u (p1hfV D.A) := by
  obtain ⟨e1, e2, e3⟩ := p1hgParC_zero C hle hE hβ (D := D)
  obtain ⟨g1, g2⟩ := p1hgObj_zero_dom_u h (p1hgParC hle hE (p1hgO0 C hβ D)) e2
  refine ⟨g1.trans (p1hg_dom0F_congr e1 _ hl), g2.trans (heq_of_eq ?_)⟩
  rw [e3]
  exact congrArg D.A.act (by rw [← p1hf_map0_std, p1NMap0_zero]; exact funext fun y => p1Mob_std _)

/-- **Every object of the chart has genus `0` and the class `[ℙ¹]`.** -/
theorem p1hg_class (z : (p1hgUnif C hle hE h1 hβ h).O) :
    ((p1hgUnif C hle hE h1 hβ h).obj z).1.dom.arithGenus = 0 ∧
      P1soClass ((p1hgUnif C hle hE h1 hβ h).obj z).1.dom ((p1hgUnif C hle hE h1 hβ h).obj z).1.u :=
  ⟨p1hgObj_genus h _, p1hgObj_class h _⟩

/-- **The domain has one node for `a = 0` and no node for `a ≠ 0`.** -/
theorem p1hg_dom (z : p1hgO C hβ D) :
    (z.1.1.2 = 0 → (p1hgObj h (p1hgParC hle hE z)).dom.nodes.ncard = 1) ∧
      (z.1.1.2 ≠ 0 → (p1hgObj h (p1hgParC hle hE z)).dom.nodes = ∅) := by
  refine ⟨fun ha0 => ?_, fun ha0 => ?_⟩
  · have h2 : (p1hgParC hle hE z).x.1.1 = 0 := congrFun ha0 p1nbJ
    rw [p1hgObj_of_zero h _ h2]
    exact ncard_singleton _
  · have h2 : (p1hgParC hle hE z).x.1.1 ≠ 0 := fun e => ha0 (funext fun j => by
      rw [p1nb_fin_eq j]; exact e)
    rw [p1hgObj_of_ne h _ h2]
    rfl

/-- **The evaluation of the chart** at the three marked points; it does not depend on `a`. -/
theorem p1hg_ev (z : p1hgO C hβ D) (i : Fin 3) :
    (p1hgObj h (p1hgParC hle hE z)).u ((p1hgObj h (p1hgParC hle hE z)).dom.marked i) =
      p1hgEv D (D.κ₀ + z.1.1.1) (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
        (p1nbIncl C hle z.1.2)) i := p1hgObj_ev h _ i

include h1 in
/-- **The chart is injective on isomorphism classes.** -/
theorem p1hg_iso_iff (z z' : p1hgO C hβ D) :
    Nonempty ((p1hgObj h (p1hgParC hle hE z)).Iso (p1hgObj h (p1hgParC hle hE z'))) ↔ z = z' :=
  ⟨fun ⟨f⟩ => p1hgParC_injective hle hE (p1hg_inj h _ _ h1 f), fun e => e ▸ ⟨StableMap.Iso.refl _⟩⟩

end Unif

end GWMemoir

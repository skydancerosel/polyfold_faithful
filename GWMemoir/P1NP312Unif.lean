import GWMemoir.P1NP312Inj

/-!
# The uniformizer of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69) and
Definition 3.9 (p. 70), for Theorem 1.12 with genus `0`, three marked points and `Q = ℙ¹ = S²`,
at a centre `u_c` of a stratum `D_{ij}` (nodal domain with a ghost bubble carrying two marked
points).

The chart is the object map `p1nfObj s h` (`GWMemoir.P1NFamObj`) on the set
`O = p1NO … r = {(a, η) ∈ ℂ ⊕ E_{u₀} | |a| < a₁, π_a η = η, ‖η‖ < r}`, an sc-smooth retract with
the M-polyfold structure `p1NPoly`.  By `p1np_inj` and `p1np_iso_eq` (`GWMemoir.P1NP312Inj`)
two objects of the chart are isomorphic only if their points agree, and then by the identity
alone.  So the isotropy group is trivial, `G = {1}`, and the functor
`{1} ⋉ O → (the stable maps of the chart)` is injective on objects, full and faithful.

## Main statements

* `p1npMap`, `p1npOb`, `p1npCat`: the object map on `ULift O`, its image, and the full
  subcategory of the stable maps on the image;
* `p1npObj_injective`, `p1npCat_mor_eq_unit`: the objects are in bijection with `O`, and every
  morphism is a unit;
* **`p1npUnif`**: the uniformizer `(O, {1}, Ψ)` of `p1npCat` (Definition 17.1.3 of the 2021
  book), `p1npUnif_obj`, `p1npUnif_surjective`;
* **`p1np_exists_rad`**: witness for the hypotheses: an atlas with the standard neck charts
  starting at `s₀ = 1` for which every centre `c` has a radius `r` with `P1NFRad` and
  `P1NPSig`.

## Hypotheses

`h : P1NFRad … c r` (the object map is defined on `O`), `hS : P1NPSig … r` (the stabilization
point is determined by the map) and `h1 : ∀ j, A.s0 j = 1`; all three hold for the atlas and the
radius of `p1np_exists_rad`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The set `O` of the chart**, in the universe of the uniformizers. -/
abbrev p1npO (r : ℝ) : Type 1 := ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)

/-! ## 1. The category of the chart -/

section Cat

variable (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (hS : P1NPSig hA δ h0 hmono hD r) (h1 : ∀ j, A.s0 j = 1)

local notation "OO" => p1npO hA δ h0 hmono hD hG hσ hδ0 hβ r

/-- **The object map of the chart on `ULift O`**: `Ψ(a, η) = p1nfObj s h (a, η)`. -/
def p1npMap (z : OO) : StableMap omS2 3 3 (δ 0) := p1nfObj s h z.down

/-- The stable maps `Ψ(a, η)`, `(a, η) ∈ O`. -/
def p1npOb : Set (StableMap omS2 3 3 (δ 0)) := range (p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h)

include hS h1 in
lemma p1npOb_finite : ∀ α ∈ p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h,
    ∀ β' ∈ p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h, Finite (StableMap.Iso α β') := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  have : Subsingleton ((p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h z).Iso
      (p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h z')) :=
    ⟨fun f g => p1np_iso_eq s h hS h1 z.down z'.down f g⟩
  exact Finite.of_subsingleton

/-- **The full subcategory of the stable maps `Ψ(a, η)`**, `(a, η) ∈ O`. -/
abbrev p1npCat : GroupoidalCategory.{1} :=
  gwSub (p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h)
    (p1npOb_finite hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1)

local notation "𝒞" => p1npCat hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1

/-- The object `Ψ(a, η)`. -/
def p1npObj (z : OO) : (𝒞).Obj :=
  ⟨p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h z, z, rfl⟩

variable {hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1}

/-- **`Ψ` is injective on objects** (Proposition 3.12). -/
theorem p1npObj_injective : Injective (p1npObj hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1) := by
  intro z z' e
  have e1 : p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h z =
      p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h z' := congrArg Subtype.val e
  have f : (p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h z).Iso
      (p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h z') := e1 ▸ StableMap.Iso.refl _
  exact ULift.ext _ _ (p1np_inj s h hS h1 z.down z'.down f)

theorem exists_p1npObj (a : (𝒞).Obj) :
    ∃ z, p1npObj hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1 z = a := by
  obtain ⟨_, z, rfl⟩ := a
  exact ⟨z, rfl⟩

/-- **Every morphism of `p1npCat` is a unit.** -/
theorem p1npCat_mor_eq_unit (φ : (𝒞).Mor) :
    φ = (𝒞).toGroupoidStr.unit ((𝒞).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β', f⟩, hα, hβ'⟩ := φ
  obtain ⟨z, hz⟩ := hα
  obtain ⟨z', hz'⟩ := hβ'
  change p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h z = α at hz
  change p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h z' = β' at hz'
  subst hz
  have hb : β' = p1npMap hA δ h0 hmono hD hG hσ hδ0 hβ s h z := by
    subst hz'
    have hzz : z' = z := (ULift.ext _ _ (p1np_inj s h hS h1 z.down z'.down f)).symm
    rw [hzz]
  subst hb
  have hf : f = StableMap.Iso.refl _ := p1np_aut s h hS z.down f
  subst hf
  rfl

theorem p1npCat_src_eq_tgt (φ : (𝒞).Mor) :
    (𝒞).toGroupoidStr.src φ = (𝒞).toGroupoidStr.tgt φ := by
  conv_rhs => rw [p1npCat_mor_eq_unit φ]
  exact ((𝒞).toGroupoidStr.tgt_unit _).symm

end Cat

/-! ## 2. The uniformizer -/

section Unif

variable (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (hS : P1NPSig hA δ h0 hmono hD r) (h1 : ∀ j, A.s0 j = 1)

local notation "OO" => p1npO hA δ h0 hmono hD hG hσ hδ0 hβ r

/-- The trivial action of `{1}` on `O`. -/
@[instance_reducible] def p1npAct : MulAction PUnit.{2} OO where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local notation "𝒞" => p1npCat hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1

/-- The functor `{1} ⋉ O → p1npCat`, `(a, η) ↦ Ψ(a, η)`, every morphism to a unit. -/
def p1npFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} OO _ (p1npAct hA δ h0 hmono hD hG hσ hδ0 hβ))
    (𝒞).toGroupoidStr :=
  letI := p1npAct hA δ h0 hmono hD hG hσ hδ0 hβ (r := r)
  { obj := fun z => p1npObj hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1 z
    mor := fun p => (𝒞).toGroupoidStr.unit (p1npObj hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1 p.2)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y hxy => by
      have h' : x.2 = y.2 := hxy
      change (𝒞).toGroupoidStr.unit (p1npObj hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1 y.2) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit
          (p1npObj hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1 x.2)) ((𝒞).toGroupoidStr.unit
            (p1npObj hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1 y.2))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The uniformizer of the chart at a ghost bubble** (Proposition 3.12): `O = p1NO … r` with
its M-polyfold structure `p1NPoly`, `G = {1}`, `Ψ(a, η) = p1nfObj s h (a, η)`; fully faithful and
injective on objects. -/
def p1npUnif : (𝒞).Uniformizer where
  O := OO
  P := p1NPoly hA δ h0 hmono hD hG hσ hδ0 hβ h.pos
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1npAct hA δ h0 hmono hD hG hσ hδ0 hβ
  smooth_smul _ := (p1NPoly hA δ h0 hmono hD hG hσ hδ0 hβ h.pos).isScSmoothMap_id
  functor := p1npFunctor hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1
  injective_obj z z' e := p1npObj_injective e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := p1npObj_injective
      (hs.symm.trans ((p1npCat_src_eq_tgt φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (p1npObj hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1 z) = φ
    rw [p1npCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem p1npUnif_obj (z : OO) :
    ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1 = p1nfObj s h z.down := rfl

/-- **Every object of `p1npCat` is in the image of `p1npUnif`.** -/
theorem p1npUnif_surjective (a : (𝒞).Obj) :
    ∃ z : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).O,
      (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj z = a :=
  exists_p1npObj a

end Unif

/-! ## 3. Witness -/

/-- **Witness for the hypotheses of `p1npUnif`**: an atlas of the constant map `e₂` with the
standard neck charts starting at `s₀ = 1`, gluing charts and the stabilization point in a disc,
for which, with the weights `nodeWeights` and the density `p1n_dense`, every centre `c` has a
radius `r` with `P1NFRad` and `P1NPSig`. -/
theorem p1np_exists_rad :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧
      ∀ c : p1Conf3, ∃ r,
        P1NFRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) c r ∧
        P1NPSig hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) r := by
  obtain ⟨A, hA, hG, hσ, h1, hrad⟩ := p1nf_exists_chart
  refine ⟨A, hA, hG, hσ, h1, fun c => ?_⟩
  obtain ⟨r, hr⟩ := hrad c
  obtain ⟨r', hr', hS⟩ := p1np_exists_sigRad hA nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1)
    (fun j => by rw [h1 j]; norm_num)
  exact ⟨min r r', hr.mono (lt_min hr.pos hr') (min_le_left _ _), hS.mono (min_le_right _ _)⟩

end GWMemoir

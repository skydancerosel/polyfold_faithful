import GWMemoir.P1TripUnifO

/-!
# The uniformizer of the chart at the triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69)
and Definition 3.9 (p. 70), for Theorem 1.12 with genus `0`, three marked points and
`Q = ℙ¹ = S²`, at a centre of the stratum `D₁₂₃` (a main sphere with a node, and a ghost sphere
carrying the three marked points, whose cross-ratio `κ` moves one of them).

The chart is the object map `Ψ(λ, a, η) = p1TripObjNTF (κ₀ + λ) (a, η)` (`GWMemoir.P1TripObjNT`)
on `O_T = p1tuO C β Λ₀ κ₀ r` (`GWMemoir.P1TripUnifO`), an sc-smooth retract of
`(ℂ × ℂ^1) ⊕ E_c` in the coordinates of `GWMemoir.P1TripCR`.  By `p1tripNT_injF` and
`p1tripNT_autF` (`GWMemoir.P1TripP312NT`) two objects of the chart are isomorphic only if their
points agree, and then by the identity alone: the isotropy group is trivial and the functor
`{1} ⋉ O_T → (the stable maps of the chart)` is injective on objects, full and faithful.

## Main statements

* `p1tuMap`, `p1tuOb`, **`p1TripCat`**: the object map on `ULift O_T`, its image, and the full
  subcategory of the stable maps of class `(3, δ₀)` on the image;
* `p1tuObj_injective`, `p1tuCat_mor_eq_unit`, `p1tuCat_src_eq_tgt`, `p1tu_iso_subsingleton`:
  the objects are in bijection with `O_T`, every morphism is a unit, and there is at most one
  isomorphism between two objects;
* **`p1TripUnif`**: the uniformizer `(O_T, {1}, Ψ)` of `p1TripCat` (Definition 17.1.3 of the
  2021 book), `p1TripUnif_obj`, `p1TripUnif_surjective`, **`p1TripUnif_centre`**: the object at
  `(0, 0, 0)` is the forgetful centre `p1TripCentreF κ₀ c`;
* **`p1trip_exists_chart`**: a tree chart at `D₁₂₃` with `s₀ = 1`, `E_c ⊆ {η(inl e₀) = 0}`, and
  for every centre `c` and cut-off `β` a radius for which `p1TripUnif` is defined for every
  open `Λ₀ ⊆ Λ_l` and `κ₀ ∈ Λ₀`, with the centre object `p1TripCentreF`;
* **`p1trip_exists_chart_negOne`**: the witness at `l = 1`, `Λ₀ = {|κ + 1| < 1/2}`, `κ₀ = −1`.

## Hypotheses

`hΛ : Λ₀ ⊆ Λ_l`, `hR : P1NFRad c r`, `hS : P1NSGSig p1nsgD r`, `hE : P1TripObjE0 C`,
`h1 : s₀ = 1`; for the uniformizer also `Λ₀` open and `κ₀ ∈ Λ₀`.  All hold for the chart and
radius of `p1trip_exists_chart`, and for `p1trcLam` at `l = 1` (`p1tu_lam_sub`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Congruences of the objects -/

section Congr

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {c : p1Conf3} {r : ℝ}
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)

/-- The forgetful objects depend only on `κ` and `(a, η)`. -/
lemma p1tu_objF_congr {κ κ' : ℂ} (h : P1TripLam l κ) (h' : P1TripLam l κ') (e : κ = κ')
    {x x' : ntO C hβ r} (ex : x = x') (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C))
    (ha' : ‖x'.1.1‖ < saA1 (p1nb_glueCharts C)) :
    p1TripObjNTF C hle hβ h hR x ha = p1TripObjNTF C hle hβ h' hR x' ha' := by
  subst e ex
  rfl

omit hR in
lemma p1tu_forget_congr {d : ℝ} {s s' : StableMap omS2 5 3 d} (e : s = s')
    (hs : ∀ y, (s.dom.forgetMarked p1TripLab).IsUnstableComponent y →
      0 < s.dom.area omS2 s.u y)
    (hs' : ∀ y, (s'.dom.forgetMarked p1TripLab).IsUnstableComponent y →
      0 < s'.dom.area omS2 s'.u y) :
    s.forgetMarked p1TripLab hs = s'.forgetMarked p1TripLab hs' := by
  subst e
  rfl

/-- **The forgetful object of `(κ, 0, 0)` is the forgetful centre `p1TripCentreF κ c`.** -/
theorem p1tu_objF_centre {κ : ℂ} (h : P1TripLam l κ) (hd : C.δ 0 < 2 * Real.pi) :
    p1TripObjNTF C hle hβ h hR (ntO0 C hβ hR.pos) (p1to_centre_lt C hR.pos) =
      p1TripCentreF h c hd :=
  p1tu_forget_congr (p1TripObjNT_centre C hle h hR hd) _ _

end Congr

/-! ## 2. The category of the chart -/

/-- **The set `O_T` of the chart**, in the universe of the uniformizers. -/
abbrev p1tuOU (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ} (hβ : IsCutoff β) (Λ₀ : Set ℂ)
    (κ₀ : ℂ) (r : ℝ) : Type 1 :=
  ULift.{1} (p1tuO C hβ Λ₀ κ₀ r)

section Cat

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ) {c : p1Conf3} {r : ℝ}
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
  (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1)

local notation "OO" => p1tuOU C hβ Λ₀ κ₀ r

/-- **The object map of the chart on `ULift O_T`**:
`Ψ(λ, a, η) = p1TripObjNTF (κ₀ + λ) (a, η)`. -/
def p1tuMap (z : OO) : StableMap omS2 3 3 (C.δ 0) :=
  p1TripObjNTF C hle hβ (p1tuLam hΛ z.down) hR (p1tuPt z.down) (p1tuPt_lt z.down)

/-- The stable maps `Ψ(λ, a, η)`, `(λ, a, η) ∈ O_T`. -/
def p1tuOb : Set (StableMap omS2 3 3 (C.δ 0)) := range (p1tuMap C hle hβ hΛ κ₀ hR)

include hS hE h1 in
/-- **There is at most one isomorphism between two objects of the chart.** -/
theorem p1tu_iso_subsingleton (z z' : OO) :
    Subsingleton ((p1tuMap C hle hβ hΛ κ₀ hR z).Iso (p1tuMap C hle hβ hΛ κ₀ hR z')) :=
  ⟨fun f g => p1tripNT_iso_eqF C hle hR hS hE h1 (p1tuLam hΛ z.down) (p1tuLam hΛ z'.down)
    (p1tuPt z.down) (p1tuPt z'.down) (p1tuPt_lt z.down) (p1tuPt_lt z'.down) f g⟩

include hS hE h1 in
lemma p1tuOb_finite : ∀ α ∈ p1tuOb C hle hβ hΛ κ₀ hR,
    ∀ β' ∈ p1tuOb C hle hβ hΛ κ₀ hR, Finite (StableMap.Iso α β') := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  have := p1tu_iso_subsingleton C hle hβ hΛ κ₀ hR hS hE h1 z z'
  exact Finite.of_subsingleton

/-- **The full subcategory of the stable maps `Ψ(λ, a, η)`**, `(λ, a, η) ∈ O_T`. -/
abbrev p1TripCat : GroupoidalCategory.{1} :=
  gwSub (p1tuOb C hle hβ hΛ κ₀ hR) (p1tuOb_finite C hle hβ hΛ κ₀ hR hS hE h1)

local notation "𝒞" => p1TripCat C hle hβ hΛ κ₀ hR hS hE h1

/-- The object `Ψ(λ, a, η)`. -/
def p1tuObj (z : OO) : (𝒞).Obj :=
  ⟨p1tuMap C hle hβ hΛ κ₀ hR z, z, rfl⟩

variable {C hle hβ hΛ κ₀ hR hS hE h1}

include hS hE h1 in
/-- **Isomorphic objects of the chart come from the same point** (Proposition 3.12). -/
theorem p1tu_eq_of_iso {z z' : OO}
    (f : (p1tuMap C hle hβ hΛ κ₀ hR z).Iso (p1tuMap C hle hβ hΛ κ₀ hR z')) : z = z' := by
  obtain ⟨hk, hx⟩ := p1tripNT_injF C hle hR hS hE h1 (p1tuLam hΛ z.down) (p1tuLam hΛ z'.down)
    (p1tuPt z.down) (p1tuPt z'.down) (p1tuPt_lt z.down) (p1tuPt_lt z'.down) f
  exact ULift.ext _ _ (p1tu_ext hk hx)

/-- **`Ψ` is injective on objects** (Proposition 3.12). -/
theorem p1tuObj_injective : Injective (p1tuObj C hle hβ hΛ κ₀ hR hS hE h1) := by
  intro z z' e
  have e1 : p1tuMap C hle hβ hΛ κ₀ hR z = p1tuMap C hle hβ hΛ κ₀ hR z' :=
    congrArg Subtype.val e
  have f : (p1tuMap C hle hβ hΛ κ₀ hR z).Iso (p1tuMap C hle hβ hΛ κ₀ hR z') :=
    e1 ▸ StableMap.Iso.refl _
  exact p1tu_eq_of_iso (hS := hS) (hE := hE) (h1 := h1) f

theorem p1tu_exists_obj (a : (𝒞).Obj) :
    ∃ z, p1tuObj C hle hβ hΛ κ₀ hR hS hE h1 z = a := by
  obtain ⟨_, z, rfl⟩ := a
  exact ⟨z, rfl⟩

/-- **Every morphism of `p1TripCat` is a unit.** -/
theorem p1tuCat_mor_eq_unit (φ : (𝒞).Mor) :
    φ = (𝒞).toGroupoidStr.unit ((𝒞).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β', f⟩, hα, hβ'⟩ := φ
  obtain ⟨z, hz⟩ := hα
  obtain ⟨z', hz'⟩ := hβ'
  change p1tuMap C hle hβ hΛ κ₀ hR z = α at hz
  change p1tuMap C hle hβ hΛ κ₀ hR z' = β' at hz'
  subst hz
  have hb : β' = p1tuMap C hle hβ hΛ κ₀ hR z := by
    subst hz'
    have hzz : z' = z := (p1tu_eq_of_iso (hS := hS) (hE := hE) (h1 := h1) f).symm
    rw [hzz]
  subst hb
  have hf : f = StableMap.Iso.refl _ :=
    p1tripNT_autF C hle hR hS hE (p1tuLam hΛ z.down) (p1tuPt z.down) (p1tuPt_lt z.down) f
  subst hf
  rfl

theorem p1tuCat_src_eq_tgt (φ : (𝒞).Mor) :
    (𝒞).toGroupoidStr.src φ = (𝒞).toGroupoidStr.tgt φ := by
  conv_rhs => rw [p1tuCat_mor_eq_unit φ]
  exact ((𝒞).toGroupoidStr.tgt_unit _).symm

end Cat

/-! ## 3. The uniformizer -/

section Unif

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ) {c : p1Conf3} {r : ℝ}
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
  (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1)

local notation "OO" => p1tuOU C hβ Λ₀ κ₀ r

/-- The trivial action of `{1}` on `O_T`. -/
@[instance_reducible] def p1tuAct : MulAction PUnit.{2} OO where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local notation "𝒞" => p1TripCat C hle hβ hΛ κ₀ hR hS hE h1

/-- The functor `{1} ⋉ O_T → p1TripCat`, `(λ, a, η) ↦ Ψ(λ, a, η)`, every morphism to a unit. -/
def p1tuFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} OO _ (p1tuAct C hβ κ₀ (Λ₀ := Λ₀) (r := r)))
    (𝒞).toGroupoidStr :=
  letI := p1tuAct C hβ κ₀ (Λ₀ := Λ₀) (r := r)
  { obj := fun z => p1tuObj C hle hβ hΛ κ₀ hR hS hE h1 z
    mor := fun p => (𝒞).toGroupoidStr.unit (p1tuObj C hle hβ hΛ κ₀ hR hS hE h1 p.2)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y hxy => by
      have h' : x.2 = y.2 := hxy
      change (𝒞).toGroupoidStr.unit (p1tuObj C hle hβ hΛ κ₀ hR hS hE h1 y.2) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit
          (p1tuObj C hle hβ hΛ κ₀ hR hS hE h1 x.2)) ((𝒞).toGroupoidStr.unit
            (p1tuObj C hle hβ hΛ κ₀ hR hS hE h1 y.2))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

variable {κ₀} (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀)

/-- **The uniformizer of the chart at `D₁₂₃`** (Proposition 3.12): `O_T = p1tuO C β Λ₀ κ₀ r`
with its M-polyfold structure `p1tuPoly`, `G = {1}`,
`Ψ(λ, a, η) = p1TripObjNTF (κ₀ + λ) (a, η)`; fully faithful and injective on objects. -/
def p1TripUnif : (𝒞).Uniformizer where
  O := OO
  P := p1tuPoly C hβ hΛo hκ hR.pos
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1tuAct C hβ κ₀
  smooth_smul _ := (p1tuPoly C hβ hΛo hκ hR.pos).isScSmoothMap_id
  functor := p1tuFunctor C hle hβ hΛ κ₀ hR hS hE h1
  injective_obj _ _ e := p1tuObj_injective e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := p1tuObj_injective
      (hs.symm.trans ((p1tuCat_src_eq_tgt φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (p1tuObj C hle hβ hΛ κ₀ hR hS hE h1 z) = φ
    rw [p1tuCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem p1TripUnif_obj (z : OO) :
    ((p1TripUnif C hle hβ hΛ hR hS hE h1 hΛo hκ).obj z).1 =
      p1TripObjNTF C hle hβ (p1tuLam hΛ z.down) hR (p1tuPt z.down) (p1tuPt_lt z.down) :=
  rfl

/-- **Every object of `p1TripCat` is in the image of `p1TripUnif`.** -/
theorem p1TripUnif_surjective (a : (𝒞).Obj) :
    ∃ z : (p1TripUnif C hle hβ hΛ hR hS hE h1 hΛo hκ).O,
      (p1TripUnif C hle hβ hΛ hR hS hE h1 hΛo hκ).obj z = a :=
  p1tu_exists_obj a

/-- **The object of the centre `(0, 0, 0)` of `O_T` is the forgetful centre
`p1TripCentreF κ₀ c`.** -/
theorem p1TripUnif_centre :
    ((p1TripUnif C hle hβ hΛ hR hS hE h1 hΛo hκ).obj
        (ULift.up (p1tuO0 C hβ hκ hR.pos))).1 = p1TripCentreF (hΛ hκ) c (C.hδ 0) := by
  rw [p1TripUnif_obj]
  refine (p1tu_objF_congr C hle hβ hR _ (hΛ hκ) ?_ (p1tuPt_O0 hκ hR.pos) _
    (p1to_centre_lt C hR.pos)).trans (p1tu_objF_centre C hle hβ hR (hΛ hκ) (C.hδ 0))
  change κ₀ + (0 : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0).1.1 = κ₀
  rw [Prod.fst_zero, Prod.fst_zero, add_zero]

end Unif

/-! ## 4. Existence and witness -/

/-- **Charts at `D₁₂₃` with their uniformizers**: a tree chart `C` at `D₁₂₃` with `s₀ = 1` and
`E_c ⊆ {η(inl e₀) = 0}`; for every centre `c` and cut-off `β` a radius `r` with
`P1TripObjRad` and `P1NSGSig p1nsgD`, for which, for every `l`, every open `Λ₀ ⊆ Λ_l` and
every `κ₀ ∈ Λ₀`, the uniformizer `p1TripUnif` on `O_T = p1tuO C β Λ₀ κ₀ r` has the centre
object `p1TripCentreF κ₀ c` and meets every object of `p1TripCat`. -/
theorem p1trip_exists_chart :
    ∃ (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
      (hE : P1TripObjE0 C), ∀ (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r,
        ∃ (hR : P1TripObjRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
          (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r),
          ∀ {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (hΛo : IsOpen Λ₀) {κ₀ : ℂ}
            (hκ : κ₀ ∈ Λ₀),
            ((p1TripUnif C hle hβ hΛ hR.rad hS hE h1 hΛo hκ).obj
                (ULift.up (p1tuO0 C hβ hκ hR.pos))).1 = p1TripCentreF (hΛ hκ) c (C.hδ 0) ∧
            ∀ a : (p1TripCat C hle hβ hΛ κ₀ hR.rad hS hE h1).Obj,
              ∃ z, (p1TripUnif C hle hβ hΛ hR.rad hS hE h1 hΛo hκ).obj z = a := by
  obtain ⟨C, h1, -, -, -, -, -, hle, hiff, -⟩ := p1nb_D123
  have hE : P1TripObjE0 C := fun v hv => ((hiff v).1 hv).2
  refine ⟨C, hle, h1, hE, fun c β hβ => ?_⟩
  obtain ⟨r, hR, hS⟩ := p1trip_exists_rad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (fun j => (h1 j).ge) C.hδ0 (C.hδ 0) c
  exact ⟨r, hR, hS, fun {_ _} hΛ hΛo {_} hκ =>
    ⟨p1TripUnif_centre C hle hβ hΛ hR.rad hS hE h1 hΛo hκ,
      p1TripUnif_surjective C hle hβ hΛ hR.rad hS hE h1 hΛo hκ⟩⟩

lemma p1tu_exp_lt_half : Real.exp (-2 * Real.pi) < 1 / 2 := by
  have h2 : 2 < Real.exp (2 * Real.pi) := by
    linarith [Real.add_one_le_exp (2 * Real.pi), Real.pi_gt_three]
  rw [neg_mul, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num
  exact h2

/-- **`Λ₀ = {|κ + 1| < 1/2}` lies in `Λ_1`.** -/
lemma p1tu_lam_sub : (p1trcLam : Set ℂ) ⊆ {κ | P1TripLam 1 κ} := by
  intro κ hκ
  have hb : ‖κ + 1‖ < 1 / 2 := by
    have := mem_ball.1 hκ
    rwa [dist_eq_norm, sub_neg_eq_add] at this
  have ht : ‖(κ + 1) - κ‖ ≤ ‖κ + 1‖ + ‖κ‖ := norm_sub_le _ _
  rw [add_sub_cancel_left, norm_one] at ht
  exact p1tco_lam_one (p1trcLam_ne κ hκ).2 (by linarith [p1tu_exp_lt_half])

/-- **Witness at `l = 1`, `κ₀ = −1`**: the chart of `p1trip_exists_chart` with
`Λ₀ = {|κ + 1| < 1/2}` (`p1trcLam`, the parameter set of `GWMemoir.p1trc_main_D123`); the
object of the centre is `p1TripCentreF_negOne c`. -/
theorem p1trip_exists_chart_negOne :
    ∃ (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
      (hE : P1TripObjE0 C), ∀ (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r,
        ∃ (hR : P1TripObjRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
          (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r),
          ((p1TripUnif C hle hβ p1tu_lam_sub hR.rad hS hE h1 p1trcLam.isOpen
              p1trcLam_mem).obj (ULift.up (p1tuO0 C hβ p1trcLam_mem hR.pos))).1 =
            p1TripCentreF_negOne c (C.hδ 0) := by
  obtain ⟨C, hle, h1, hE, H⟩ := p1trip_exists_chart
  refine ⟨C, hle, h1, hE, fun c β hβ => ?_⟩
  obtain ⟨r, hR, hS, H'⟩ := H c hβ
  exact ⟨r, hR, hS, (H' p1tu_lam_sub p1trcLam.isOpen p1trcLam_mem).1⟩

end GWMemoir

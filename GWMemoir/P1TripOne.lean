import GWMemoir.P1TripUnif

/-!
# The uniformizer and the Cauchy–Riemann conclusions at `D₁₂₃` on one tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Definition 3.9 (p. 70), Propositions 4.7, 4.8, 4.23, 4.25 (pp. 102–121) and Theorem 1.12
(p. 9), for genus `0`, three marked points and `Q = ℙ¹ = S²`, at a centre of the stratum
`D₁₂₃`.

The chart of `GWMemoir.p1nb_D123` carries both sides: the uniformizer `p1TripUnif`
(`GWMemoir.p1trip_exists_chart` takes its chart from `p1nb_D123`) and `P1TripCRMain` for the
filled section on `{κ₀ + λ ∈ Λ₀} × {‖a‖ < ntA0 C} × {‖η‖ < ntIdxRad C}`.  The set
`O_T = p1tuO C β Λ₀ κ₀ r` bounds `‖a‖` by `min(a₁(ntSplicing), a₁(glue))`, which need not lie
below the radius `ntA0 C` of the node models; the radius `r` bounds `‖η‖` only.  So the chart
is cut to `O_T ∩ {‖a‖ < ρ}`, `ρ = ntA0 C`, again an sc-smooth retract, with its uniformizer
`p1t1Unif` (`G = {1}`, the same object map), and `r ≤ ntIdxRad C`.

## Main statements

* `p1t1O C β Λ₀ κ₀ r ρ = O_T ∩ {‖a‖ < ρ}`, `p1t1_isScRetract`, `p1t1O0`, `p1t1Poly`;
  `p1t1O_eq`: `p1t1O = O_T` for `ρ ≥ a₁(glue)`;
* `p1t1O_sub_cr`: `p1t1O ⊆ p1trcDom Λ₀ κ₀ (ppDom … A {‖η‖ < R})` for `ρ ≤ A`, `r ≤ R`;
* `p1t1Cat`, **`p1t1Unif`**: the uniformizer `(p1t1O, {1}, Ψ)` with
  `Ψ(λ, a, η) = p1TripObjNTF (κ₀ + λ) (a, η)`; **`p1t1Unif_centre`**, `p1t1Unif_surjective`;
* **`p1t1_exists_chart`**: one tree chart at `D₁₂₃` (`s₀ = 1`, `E_c ⊆ {η(inl e₀) = 0}`,
  `σ = (e₀, e₁)`, `dim ker D' = 2`) and, for every centre `c` and cut-off `β`, a radius
  `r ≤ ntIdxRad C` such that for every open `Λ₀ ⊆ Λ_l` and `κ₀ ∈ Λ₀` the uniformizer on
  `p1t1O C β Λ₀ κ₀ r (ntA0 C)` has the centre object `p1TripCentreF κ₀ c`, this set lies in the
  domain of `P1TripCRMain`, and `P1TripCRMain` holds with the index `6`;
* **`p1trip_one`**: the instance at `l = 1`, `Λ₀ = {|κ + 1| < 1/2}`, `κ₀ = −1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The set of the chart cut in the gluing parameter -/

section Set

variable (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The set of the chart cut to `‖a‖ < ρ`**: `O_T ∩ {‖a‖ < ρ}`. -/
def p1t1O (Λ₀ : Set ℂ) (κ₀ : ℂ) (r ρ : ℝ) :
    Set ((parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :=
  p1tuO C hβ Λ₀ κ₀ r ∩ {z | ‖z.1.2‖ < ρ}

lemma p1t1_isOpen_lt (ρ : ℝ) :
    IsOpen {z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 | ‖z.1.2‖ < ρ} :=
  isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_fst)) continuous_const

/-- **`O_T ∩ {‖a‖ < ρ}` is an sc-smooth retract**, for `Λ₀` open. -/
theorem p1t1_isScRetract {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) (κ₀ : ℂ) (r ρ : ℝ) :
    IsScRetract (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) (univ ×ˢ univ)
      (p1t1O C hβ Λ₀ κ₀ r ρ) :=
  proposition_2_3_1_one (p1tu_isScRetract C hβ hΛ κ₀ r) (p1t1_isOpen_lt C ρ)

/-- The centre `(0, 0, 0)`, for `κ₀ ∈ Λ₀`, `r > 0`, `ρ > 0`. -/
def p1t1O0 {Λ₀ : Set ℂ} {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    p1t1O C hβ Λ₀ κ₀ r ρ :=
  ⟨0, (p1tuO0 C hβ hκ hr).2, by
    change ‖(0 : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0).1.2‖ < ρ
    rw [Prod.fst_zero, Prod.snd_zero, norm_zero]; exact hρ⟩

/-- **`O_T ∩ {‖a‖ < ρ}` as an M-polyfold.** -/
abbrev p1t1Poly {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀) {r ρ : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) : MPolyfold (ULift.{1} (p1t1O C hβ Λ₀ κ₀ r ρ)) :=
  saUPolyR (p1t1_isScRetract C hβ hΛ κ₀ r ρ) (p1t1O0 C hβ hκ hr hρ)

/-- For `ρ ≥ a₁` the cut changes nothing. -/
lemma p1t1O_eq {Λ₀ : Set ℂ} {κ₀ : ℂ} {r ρ : ℝ} (hρ : saA1 (p1nb_glueCharts C) ≤ ρ) :
    p1t1O C hβ Λ₀ κ₀ r ρ = p1tuO C hβ Λ₀ κ₀ r :=
  inter_eq_left.2 fun _ hz => lt_of_lt_of_le ((p1tuO_mem_iff C hβ).1 hz).2.2 hρ

/-- **The cut set lies in the domain of the Cauchy–Riemann conclusions**:
`O_T ∩ {‖a‖ < ρ} ⊆ {κ₀ + λ ∈ Λ₀} × {‖a‖ < A} × {‖η‖ < R}` for `ρ ≤ A`, `r ≤ R`. -/
lemma p1t1O_sub_cr {Λ₀ : Set ℂ} {κ₀ : ℂ} {r ρ A R : ℝ} (hρ : ρ ≤ A) (hr : r ≤ R) :
    p1t1O C hβ Λ₀ κ₀ r ρ ⊆
      p1trcDom Λ₀ κ₀ (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) A {x | ‖x‖ < R}) := by
  rintro z ⟨hz, ha⟩
  obtain ⟨hk, hO, -⟩ := (p1tuO_mem_iff C hβ).1 hz
  refine ⟨hk, ?_, ?_⟩
  · change ‖z.1.2‖ < A
    exact lt_of_lt_of_le ha hρ
  · change ‖z.2‖ < R
    exact lt_of_lt_of_le ((ntO_mem_iff C hβ).1 hO).2.2 hr

variable {C hβ} {Λ₀ : Set ℂ} {κ₀ : ℂ} {r ρ : ℝ}

/-- The point of `O_T` of a point of the cut set. -/
def p1t1In (z : p1t1O C hβ Λ₀ κ₀ r ρ) : p1tuO C hβ Λ₀ κ₀ r :=
  ⟨z.1, z.2.1⟩

lemma p1t1In_injective : Injective (p1t1In (C := C) (hβ := hβ) (Λ₀ := Λ₀) (κ₀ := κ₀) (r := r)
    (ρ := ρ)) := fun _ _ e => by
  have e' := congrArg Subtype.val e
  exact Subtype.ext e'

end Set

/-! ## 2. The category and the uniformizer of the cut set -/

/-- **The cut set of the chart**, in the universe of the uniformizers. -/
abbrev p1t1OU (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ} (hβ : IsCutoff β) (Λ₀ : Set ℂ)
    (κ₀ : ℂ) (r ρ : ℝ) : Type 1 :=
  ULift.{1} (p1t1O C hβ Λ₀ κ₀ r ρ)

section Cat

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ) {c : p1Conf3} {r : ℝ}
  (ρ : ℝ)
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
  (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1)

local notation "OO" => p1t1OU C hβ Λ₀ κ₀ r ρ

/-- **The object map on the cut set**: `Ψ(λ, a, η) = p1TripObjNTF (κ₀ + λ) (a, η)`, the object
map of `p1TripUnif` read through `O_T ∩ {‖a‖ < ρ} ⊆ O_T`. -/
def p1t1Map (z : OO) : StableMap omS2 3 3 (C.δ 0) :=
  p1tuMap C hle hβ hΛ κ₀ hR (ULift.up (p1t1In z.down))

/-- The stable maps `Ψ(λ, a, η)`, `(λ, a, η) ∈ O_T ∩ {‖a‖ < ρ}`. -/
def p1t1Ob : Set (StableMap omS2 3 3 (C.δ 0)) := range (p1t1Map C hle hβ hΛ κ₀ ρ hR)

include hS hE h1 in
lemma p1t1Ob_finite : ∀ α ∈ p1t1Ob C hle hβ hΛ κ₀ ρ hR,
    ∀ β' ∈ p1t1Ob C hle hβ hΛ κ₀ ρ hR, Finite (StableMap.Iso α β') := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  have : Subsingleton
      ((p1t1Map C hle hβ hΛ κ₀ ρ hR z).Iso (p1t1Map C hle hβ hΛ κ₀ ρ hR z')) :=
    p1tu_iso_subsingleton C hle hβ hΛ κ₀ hR hS hE h1 (ULift.up (p1t1In z.down))
      (ULift.up (p1t1In z'.down))
  exact Finite.of_subsingleton

/-- **The full subcategory of the stable maps `Ψ(λ, a, η)`** on the cut set. -/
abbrev p1t1Cat : GroupoidalCategory.{1} :=
  gwSub (p1t1Ob C hle hβ hΛ κ₀ ρ hR) (p1t1Ob_finite C hle hβ hΛ κ₀ ρ hR hS hE h1)

local notation "𝒞" => p1t1Cat C hle hβ hΛ κ₀ ρ hR hS hE h1

/-- The object `Ψ(λ, a, η)`. -/
def p1t1Obj (z : OO) : (𝒞).Obj :=
  ⟨p1t1Map C hle hβ hΛ κ₀ ρ hR z, z, rfl⟩

variable {C hle hβ hΛ κ₀ ρ hR hS hE h1}

include hS hE h1 in
/-- **Isomorphic objects come from the same point** (Proposition 3.12). -/
theorem p1t1_eq_of_iso {z z' : OO}
    (f : (p1t1Map C hle hβ hΛ κ₀ ρ hR z).Iso (p1t1Map C hle hβ hΛ κ₀ ρ hR z')) : z = z' := by
  have e := p1tu_eq_of_iso (hS := hS) (hE := hE) (h1 := h1) f
  exact ULift.ext _ _ (p1t1In_injective (congrArg ULift.down e))

theorem p1t1Obj_injective : Injective (p1t1Obj C hle hβ hΛ κ₀ ρ hR hS hE h1) := by
  intro z z' e
  have e1 : p1t1Map C hle hβ hΛ κ₀ ρ hR z = p1t1Map C hle hβ hΛ κ₀ ρ hR z' :=
    congrArg Subtype.val e
  have f : (p1t1Map C hle hβ hΛ κ₀ ρ hR z).Iso (p1t1Map C hle hβ hΛ κ₀ ρ hR z') :=
    e1 ▸ StableMap.Iso.refl _
  exact p1t1_eq_of_iso (hS := hS) (hE := hE) (h1 := h1) f

theorem p1t1_exists_obj (a : (𝒞).Obj) :
    ∃ z, p1t1Obj C hle hβ hΛ κ₀ ρ hR hS hE h1 z = a := by
  obtain ⟨_, z, rfl⟩ := a
  exact ⟨z, rfl⟩

/-- **Every morphism of `p1t1Cat` is a unit.** -/
theorem p1t1Cat_mor_eq_unit (φ : (𝒞).Mor) :
    φ = (𝒞).toGroupoidStr.unit ((𝒞).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β', f⟩, hα, hβ'⟩ := φ
  obtain ⟨z, hz⟩ := hα
  obtain ⟨z', hz'⟩ := hβ'
  change p1t1Map C hle hβ hΛ κ₀ ρ hR z = α at hz
  change p1t1Map C hle hβ hΛ κ₀ ρ hR z' = β' at hz'
  subst hz
  have hb : β' = p1t1Map C hle hβ hΛ κ₀ ρ hR z := by
    subst hz'
    have hzz : z' = z := (p1t1_eq_of_iso (hS := hS) (hE := hE) (h1 := h1) f).symm
    rw [hzz]
  subst hb
  have hf : f = StableMap.Iso.refl _ :=
    p1tripNT_autF C hle hR hS hE (p1tuLam hΛ (p1t1In z.down)) (p1tuPt (p1t1In z.down))
      (p1tuPt_lt (p1t1In z.down)) f
  subst hf
  rfl

theorem p1t1Cat_src_eq_tgt (φ : (𝒞).Mor) :
    (𝒞).toGroupoidStr.src φ = (𝒞).toGroupoidStr.tgt φ := by
  conv_rhs => rw [p1t1Cat_mor_eq_unit φ]
  exact ((𝒞).toGroupoidStr.tgt_unit _).symm

end Cat

section Unif

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ) {c : p1Conf3} {r : ℝ}
  (ρ : ℝ)
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
  (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1)

local notation "OO" => p1t1OU C hβ Λ₀ κ₀ r ρ

/-- The trivial action of `{1}` on the cut set. -/
@[instance_reducible] def p1t1Act : MulAction PUnit.{2} OO where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local notation "𝒞" => p1t1Cat C hle hβ hΛ κ₀ ρ hR hS hE h1

/-- The functor `{1} ⋉ (O_T ∩ {‖a‖ < ρ}) → p1t1Cat`, every morphism to a unit. -/
def p1t1Functor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} OO _ (p1t1Act C hβ κ₀ ρ (Λ₀ := Λ₀) (r := r)))
    (𝒞).toGroupoidStr :=
  letI := p1t1Act C hβ κ₀ ρ (Λ₀ := Λ₀) (r := r)
  { obj := fun z => p1t1Obj C hle hβ hΛ κ₀ ρ hR hS hE h1 z
    mor := fun p => (𝒞).toGroupoidStr.unit (p1t1Obj C hle hβ hΛ κ₀ ρ hR hS hE h1 p.2)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y hxy => by
      have h' : x.2 = y.2 := hxy
      change (𝒞).toGroupoidStr.unit (p1t1Obj C hle hβ hΛ κ₀ ρ hR hS hE h1 y.2) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit
          (p1t1Obj C hle hβ hΛ κ₀ ρ hR hS hE h1 x.2)) ((𝒞).toGroupoidStr.unit
            (p1t1Obj C hle hβ hΛ κ₀ ρ hR hS hE h1 y.2))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

variable {κ₀ ρ} (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀) (hρ : 0 < ρ)

/-- **The uniformizer of the cut chart at `D₁₂₃`** (Proposition 3.12): the set
`O_T ∩ {‖a‖ < ρ}` with its M-polyfold structure `p1t1Poly`, `G = {1}`,
`Ψ(λ, a, η) = p1TripObjNTF (κ₀ + λ) (a, η)`; fully faithful and injective on objects. -/
def p1t1Unif : (𝒞).Uniformizer where
  O := OO
  P := p1t1Poly C hβ hΛo hκ hR.pos hρ
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1t1Act C hβ κ₀ ρ
  smooth_smul _ := (p1t1Poly C hβ hΛo hκ hR.pos hρ).isScSmoothMap_id
  functor := p1t1Functor C hle hβ hΛ κ₀ ρ hR hS hE h1
  injective_obj _ _ e := p1t1Obj_injective e
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := p1t1Obj_injective
      (hs.symm.trans ((p1t1Cat_src_eq_tgt φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (p1t1Obj C hle hβ hΛ κ₀ ρ hR hS hE h1 z) = φ
    rw [p1t1Cat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem p1t1Unif_obj (z : OO) :
    ((p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).obj z).1 =
      p1TripObjNTF C hle hβ (p1tuLam hΛ (p1t1In z.down)) hR (p1tuPt (p1t1In z.down))
        (p1tuPt_lt (p1t1In z.down)) :=
  rfl

/-- **Every object of `p1t1Cat` is in the image of `p1t1Unif`.** -/
theorem p1t1Unif_surjective (a : (𝒞).Obj) :
    ∃ z : (p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).O,
      (p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).obj z = a :=
  p1t1_exists_obj a

/-- **The object of the centre `(0, 0, 0)` is the forgetful centre `p1TripCentreF κ₀ c`.** -/
theorem p1t1Unif_centre :
    ((p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).obj
        (ULift.up (p1t1O0 C hβ hκ hR.pos hρ))).1 = p1TripCentreF (hΛ hκ) c (C.hδ 0) :=
  p1TripUnif_centre C hle hβ hΛ hR hS hE h1 hΛo hκ

end Unif

/-! ## 3. One chart for both sides -/

/-- **The uniformizer and the Cauchy–Riemann conclusions at `D₁₂₃` on one tree chart**: a
tree chart `C` at `D₁₂₃` with `s₀ = 1`, `E_c ⊆ {η(inl e₀) = 0}`, `σ = (e₀, e₁)`,
`dim ker D' = 2`; for every centre `c` and cut-off `β` a radius `r ≤ ntIdxRad C` with
`P1TripObjRad` and `P1NSGSig p1nsgD`, such that for every `l`, every open `Λ₀ ⊆ Λ_l` and every
`κ₀ ∈ Λ₀`: the uniformizer `p1t1Unif` on `O = O_T ∩ {‖a‖ < ntA0 C}` has the centre object
`p1TripCentreF κ₀ c` and meets every object of `p1t1Cat`; `O` lies in the domain
`{κ₀ + λ ∈ Λ₀} × {‖a‖ < ntA0 C} × {‖η‖ < ntIdxRad C}`; and at every smooth point `e` the
filled section `f_T(λ, a, η) = ntFill C e (a, η)` satisfies `NTFinMain` with the index `4` and
`P1TripCRMain` on that domain with the index `6` and kernel at the centre of dimension `6`. -/
theorem p1t1_exists_chart :
    ∃ (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
      (hE : P1TripObjE0 C),
      NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧ C.δ = nodeWeights ∧
      (∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e) ∧ finrank ℝ (ntKerSp C) = 2 ∧
      ∀ (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r, r ≤ ntIdxRad C ntNodeDiscs_centre2 ∧
        ∃ (hR : P1TripObjRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
          (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r),
          ∀ {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (hΛo : IsOpen Λ₀) {κ₀ : ℂ}
            (hκ : κ₀ ∈ Λ₀),
            ((p1t1Unif C hle hβ hΛ hR.rad hS hE h1 hΛo hκ (ntA0_pos C)).obj
                (ULift.up (p1t1O0 C hβ hκ hR.pos (ntA0_pos C)))).1 =
              p1TripCentreF (hΛ hκ) c (C.hδ 0) ∧
            (∀ a : (p1t1Cat C hle hβ hΛ κ₀ (ntA0 C) hR.rad hS hE h1).Obj,
              ∃ z, (p1t1Unif C hle hβ hΛ hR.rad hS hE h1 hΛo hκ (ntA0_pos C)).obj z = a) ∧
            p1t1O C hβ Λ₀ κ₀ r (ntA0 C) ⊆
              p1trcDom Λ₀ κ₀ (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
                {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2}) ∧
            ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
              (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
              NTFinMain C ntNodeDiscs_centre2 e 4 4 2 ∧
              P1TripCRMain Λ₀ κ₀
                (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
                  {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2})
                (ntFill C ntNodeDiscs_centre2 e)
                (p1trcDom_zero_mem_lvl hκ (ntFin_zero_mem C _)) (ntKerSp C) 6 6 := by
  obtain ⟨C, h1, hN, hL, hρ1, hδ, hσ, hle, hiff, hK, H⟩ := p1nb_D123
  have hE : P1TripObjE0 C := fun v hv => ((hiff v).1 hv).2
  refine ⟨C, hle, h1, hE, hN, hL, hρ1, hδ, hσ, hK, fun c β hβ => ?_⟩
  obtain ⟨r₀, hR₀, hS₀⟩ := p1trip_exists_rad (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) (fun j => (h1 j).ge) C.hδ0 (C.hδ 0) c
  set r := min r₀ (ntIdxRad C ntNodeDiscs_centre2) with hr
  have hrpos : 0 < r := lt_min hR₀.pos (ntIdxRad_pos C _)
  have hR := hR₀.mono hrpos (min_le_left _ _)
  have hS := p1tp_sig_mono hS₀ (min_le_left r₀ (ntIdxRad C ntNodeDiscs_centre2))
  refine ⟨r, min_le_right _ _, hR, hS, fun {_ _} hΛ hΛo {_} hκ =>
    ⟨p1t1Unif_centre C hle hβ hΛ hR.rad hS hE h1 hΛo hκ (ntA0_pos C),
      p1t1Unif_surjective C hle hβ hΛ hR.rad hS hE h1 hΛo hκ (ntA0_pos C),
      p1t1O_sub_cr C hβ le_rfl (min_le_right _ _), fun he => ⟨(H he).1, ?_⟩⟩⟩
  exact ((H he).2 ℂ _ hΛo _ hκ).congr (by rw [Complex.finrank_real_complex]; rfl)
    (by rw [Complex.finrank_real_complex])

/-- **One chart at `D₁₂₃` with `l = 1`, `Λ₀ = {|κ + 1| < 1/2}`, `κ₀ = −1`**: the tree chart of
`p1t1_exists_chart`; for every centre `c` and cut-off `β` a radius `r ≤ ntIdxRad C` such that
the uniformizer on `O = O_T ∩ {‖a‖ < ntA0 C}` has the centre object `p1TripCentreF_negOne c`,
`O` lies in the domain of the Cauchy–Riemann conclusions, and at every smooth point `e` the
filled section is sc-Fredholm of index `6` there with the conclusions `P1TripCRMain`. -/
theorem p1trip_one :
    ∃ (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
      (hE : P1TripObjE0 C),
      (∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e) ∧ finrank ℝ (ntKerSp C) = 2 ∧
      ∀ (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r, r ≤ ntIdxRad C ntNodeDiscs_centre2 ∧
        ∃ (hR : P1TripObjRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
          (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r),
          ((p1t1Unif C hle hβ p1tu_lam_sub hR.rad hS hE h1 p1trcLam.isOpen p1trcLam_mem
              (ntA0_pos C)).obj (ULift.up (p1t1O0 C hβ p1trcLam_mem hR.pos (ntA0_pos C)))).1 =
            p1TripCentreF_negOne c (C.hδ 0) ∧
          p1t1O C hβ (p1trcLam : Set ℂ) (-1) r (ntA0 C) ⊆
            p1trcDom (p1trcLam : Set ℂ) (-1) (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
              {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2}) ∧
          ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
            (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
            P1TripCRMain (p1trcLam : Set ℂ) (-1)
              (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
                {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2})
              (ntFill C ntNodeDiscs_centre2 e)
              (p1trcDom_zero_mem_lvl p1trcLam_mem (ntFin_zero_mem C _)) (ntKerSp C) 6 6 := by
  obtain ⟨C, hle, h1, hE, -, -, -, -, hσ, hK, H⟩ := p1t1_exists_chart
  refine ⟨C, hle, h1, hE, hσ, hK, fun c β hβ => ?_⟩
  obtain ⟨r, hr, hR, hS, H'⟩ := H c hβ
  obtain ⟨hc, -, hsub, hcr⟩ := H' p1tu_lam_sub p1trcLam.isOpen p1trcLam_mem
  exact ⟨r, hr, hR, hS, hc, hsub, fun he => (hcr he).2⟩

end GWMemoir

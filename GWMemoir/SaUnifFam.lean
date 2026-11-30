import GWMemoir.SaUnifInj
import GWMemoir.AreaHSecUnif
import Polyfold.Chapter4.RemarkFourThreeFamily

/-!
# The good uniformizing family on the core of `saSplicing`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.9, 3.11,
Propositions 3.10, 3.12, pp. 65–70), read against the 2021 book, Definitions 19.1.2–19.1.3, at the
constant map `u ≡ q` from two spheres joined at a node, `Q = E`, with an arbitrary symplectic form
`ω`; the parameter set is the full set `O` of the memoir (3.1): the core of the splicing
`saSplicing` of Theorem 2.49 on `H^{3,δ₀}_c`, for an atlas with the standard neck charts and all
shifts `s₀ⱼ = 1`.

For a point `p = (a, v)` of the core, `η_p` is the section of class `(3, δ₀)` represented by `v`
(`saGood_of_mem`) and `saUObj p` is the glued map `⊕_a exp_u(η_p)` on `S_a`, a stable map of
class `(3, δ₀)` (`areaHGluedSa`, `areaQGlued0`).

* `saUObj_isFam`: `saUObj p` represents `α_{(a,η_p)}` (`nodeSa_IsFam`); `saUObj_area`: its area
  vanishes.
* **`saU_proposition_3_12`** (Proposition 3.12 on the core): an isomorphism
  `saUObj p → saUObj p'` forces `p = p'`, and every automorphism of `saUObj p` is the identity.
  Over `a ≠ 0` the domains force `a = a'` (`nodeSa_iso_eq`) and the glued maps agree; then
  `η_p = η_{p'}` (`saU_eta_eq`) and `v = v'`.
* `saUCat`: the full subcategory of these stable maps; every morphism is a unit.
* `saUPoly`: the core, an sc-smooth retract of `ℂ ⊕ H^{3,δ₀}_c`, as an M-polyfold (one chart) on
  `ULift` of the core.
* **`saUUnif`**: the uniformizer `{1} ⋉ O → C`, `p ↦ saUObj p`, fully faithful and injective on
  objects; `saUU`: the uniformizer construction `F(α) = {Ψ}`; `saUU_hasClassUniformizers`
  (Proposition 3.10).
* **`saU_unif_uncond`** (witness): for every `ω`, `J`, `q`, with the weights `δ_m = π - 1/(m+2)`
  and the standard cut-off, there are such an atlas and splicing, and the uniformizer on its
  core.

## Readings

* The family is indexed by the full core `O` of the splicing, with sections of class
  `H^{3,δ₀}`; `G = {1}` and the action of Definition 3.11 is trivial, as for the slices
  (`GWMemoir.AreaHSecUnif`).
* Core-smoothness and the transition germs (Theorem 3.13) are not taken up here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

/-! ## 1. The M-polyfold of a retract on `ULift` -/

section RetractU

variable {W : ScBanach} {C O : Set (W 0)}

open scoped Classical in
/-- The single chart `ULift O → O ⊆ W` of a retract `O`. -/
def saURetractChart (hO : IsScRetract W C O) (o₀ : O) : MChart (ULift.{1} O) where
  model := ⟨W, C, O, hO⟩
  toPartialEquiv :=
    { toFun := fun x => x.down.1
      invFun := fun x => if h : x ∈ O then ULift.up ⟨x, h⟩ else ULift.up o₀
      source := univ
      target := O
      map_source' := fun x _ => x.down.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => by simp [x.down.2]
      right_inv' := fun x hx => by simp [hx] }
  isOpen_source := isOpen_univ
  target_eq := rfl
  continuousOn_toFun := (continuous_subtype_val.comp continuous_uliftDown).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : O.domRestrict (fun x => if h : x ∈ O then ULift.up.{1} (⟨x, h⟩ : O) else
        ULift.up o₀) = fun x => ULift.up x := by
      funext x
      change (if h : (x : W 0) ∈ O then ULift.up.{1} (⟨x, h⟩ : O) else ULift.up o₀) = _
      rw [dif_pos x.2]
    change Continuous (O.domRestrict (fun x => if h : x ∈ O then ULift.up.{1} (⟨x, h⟩ : O) else
      ULift.up o₀))
    rw [e]
    exact continuous_uliftUp

/-- **The M-polyfold of a retract** `O` on `ULift O` (Definition 2.3.4 of the book), with the
single chart `ULift O → O`. -/
def saUPolyR (hO : IsScRetract W C O) (o₀ : O) : MPolyfold (ULift.{1} O) where
  atlas :=
    { charts := {saURetractChart hO o₀}
      compatible := fun φ hφ ψ hψ => by
        rw [mem_singleton_iff.1 hφ, mem_singleton_iff.1 hψ]; exact MChart.compatible_self _
      cover := fun _ => ⟨saURetractChart hO o₀, mem_singleton _, mem_univ _⟩ }

end RetractU

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 2. Proposition 3.12 for the glued maps over `a ≠ 0` -/

section Iso

variable {om : SymplecticForm E E} {k : ℕ} {δ : ℝ} {q : E} {β : ℝ → ℝ}

/-- An isomorphism between stable maps representing `α_{(a,η)}` and `α_{(a',η')}`, `a, a' ≠ 0`,
forces `a = a'` and identifies the glued maps on `S_a` (`nodeSa_iso_eq`). -/
theorem saU_iso_glued {α α' : StableMap om 4 k δ} {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2} {η η' : twoSpheres.S → E}
    (hα : nodeSa_IsUnif (Equiv.refl E) q β α a ha0 ha η)
    (hα' : nodeSa_IsUnif (Equiv.refl E) q β α' a' ha0' ha' η') (f : StableMap.Iso α α') :
    a = a' ∧ nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η =
      nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η' := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  obtain ⟨d', u', c', n', r', mt', an', st'⟩ := α'
  obtain ⟨h, hu⟩ := hα
  obtain ⟨h', hu'⟩ := hα'
  dsimp only at h h' hu hu'
  subst h h'
  replace hu : ∀ z, u (nodeSa_Psi a z) = nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η z := hu
  replace hu' : ∀ z, u' (nodeSa_Psi a' z) =
    nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a' η' z := hu'
  obtain ⟨rfl, hid⟩ := nodeSa_iso_eq (ha0 := ha0) (ha := ha) (ha0' := ha0') (ha' := ha') f.φ
  have huu : ∀ x, u' x = u x := fun x => (congrArg u' (hid x)).symm.trans (f.comm x)
  exact ⟨rfl, funext fun z => (hu z).symm.trans ((huu (nodeSa_Psi a z)).symm.trans (hu' z))⟩

end Iso

/-! ## 3. The objects over the core -/

section Obj

variable (om : SymplecticForm E E) {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β}

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **The full set `O`**: the core of the splicing `saSplicing` of `H^{3,δ₀}_c`. -/
abbrev saUCore : Type := (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core

lemma saUCore_half (p : saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ) : ‖p.1.1‖ < 1 / 2 :=
  saA1_half hG p.2.1

lemma saUCore_mem (p : saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ) :
    p.1.2.1 ∈ sectionSpace A δ h0 hmono := (ScBanach.mem_levelSub _).1 p.1.2.2

lemma saUCore_saK (p : saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (ha0 : p.1.1 ≠ 0) :
    SaK A δ h0 hmono hβ p.1.1 p.1.2.1 :=
  (saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha0 p.2.1 p.1.2).1 p.2.2

/-- The section `η_p` of class `(3, δ₀)` represented by the point `p` of the core. -/
def saUEta (p : saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ) : Section E twoSpheres :=
  (saGood_of_mem A δ h0 hmono hA (saUCore_mem p)).choose

lemma saUEta_spec (p : saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ) :
    IsContSection (fun _ => q) (saUEta p) ∧ IsMatchingSection twoSpheres (saUEta p) ∧
      IsRep (saUEta p) p.1.2.1 ∧ SobInvSec 3 (δ 0) (saUEta p) :=
  (saGood_of_mem A δ h0 hmono hA (saUCore_mem p)).choose_spec

/-- **The objects of the family**: `saUObj p` is the glued map `⊕_a exp_u(η_p)` on `S_a`,
`p = (a, v)` in the core: `twoSpheres` for `a = 0`, `nodeSa_surf a` for `a ≠ 0`. -/
def saUObj (p : saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ) : StableMap om 4 3 (δ 0) :=
  if h : p.1.1 = 0 then
    areaQGlued0 3 om le_rfl q (saUEta_spec p).2.2.2 hδ0 (hδ 0).le (saU_match (saUEta_spec p).2.1)
  else areaHGluedSa 3 om hβ le_rfl p.1.1 h (saUCore_half p) q (saUEta_spec p).2.2.2

/-- **`saUObj p` represents `α_{(a,η_p)}`** (Definition 3.9, `nodeSa_IsFam`). -/
theorem saUObj_isFam (p : saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ) :
    nodeSa_IsFam (Equiv.refl E) q β (saUObj om p) p.1.1 (saUCore_half p) (saUEta p) := by
  unfold nodeSa_IsFam
  split_ifs with h0'
  · rw [saUObj, dif_pos h0']
    exact ⟨rfl, fun _ => rfl⟩
  · rw [saUObj, dif_neg h0']
    exact ⟨rfl, fun z => nodeSec_u_Psi hβ h0' (saUCore_half p) q (saUEta p) z⟩

/-- The area of the objects vanishes on every component. -/
theorem saUObj_area (p : saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ)
    (z : (saUObj om p).dom.S) : (saUObj om p).dom.area om (saUObj om p).u z = 0 := by
  by_cases h0' : p.1.1 = 0
  · have e : saUObj om p = areaQGlued0 3 om le_rfl q (saUEta_spec p).2.2.2 hδ0 (hδ 0).le
        (saU_match (saUEta_spec p).2.1) := by rw [saUObj, dif_pos h0']
    have key : ∀ α : StableMap om 4 3 (δ 0), α = areaQGlued0 3 om le_rfl q
        (saUEta_spec p).2.2.2 hδ0 (hδ 0).le (saU_match (saUEta_spec p).2.1) →
        ∀ z : α.dom.S, α.dom.area om α.u z = 0 := by
      rintro _ rfl z
      exact areaQ_glued0_area 3 om le_rfl q (saUEta_spec p).2.2.2 hδ0 (hδ 0).le z
    exact key _ e z
  · have e : saUObj om p = areaHGluedSa 3 om hβ le_rfl p.1.1 h0' (saUCore_half p) q
        (saUEta_spec p).2.2.2 := by rw [saUObj, dif_neg h0']
    have key : ∀ α : StableMap om 4 3 (δ 0), α = areaHGluedSa 3 om hβ le_rfl p.1.1 h0'
        (saUCore_half p) q (saUEta_spec p).2.2.2 →
        ∀ z : α.dom.S, α.dom.area om α.u z = 0 := by
      rintro _ rfl z
      exact (nodeSa_surf _ h0' (saUCore_half p)).area_eq_zero_of_C1 om
        (areaH_contMDiff_u hβ le_rfl h0' (saUCore_half p) q (saUEta_spec p).2.2.2) z
    exact key _ e z

/-- Two points of the core with the same parameter and the same section are equal. -/
lemma saUCore_ext {p p' : saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ} (ha : p.1.1 = p'.1.1)
    (hη : saUEta p = saUEta p') : p = p' := by
  have hv : p.1.2.1 = p'.1.2.1 :=
    saGood_isRep_unique (saUEta_spec p).2.2.1 (hη ▸ (saUEta_spec p').2.2.1)
  exact Subtype.ext (Prod.ext ha (Subtype.ext hv))

/-- **Proposition 3.12 on the core of `saSplicing`** (Memoir p. 69): for the standard neck
charts with shifts `s₀ⱼ = 1`, an isomorphism `saUObj p → saUObj p'` forces `p = p'`, and every
automorphism of `saUObj p` is the identity. -/
theorem saU_proposition_3_12 (h1 : ∀ j, A.s0 j = 1)
    {p p' : saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ} :
    (Nonempty ((saUObj om p).Iso (saUObj om p')) → p = p') ∧
      ∀ g : (saUObj om p).Iso (saUObj om p), g = StableMap.Iso.refl _ := by
  have hα := saUObj_isFam (om := om) p
  have hα' := saUObj_isFam (om := om) p'
  unfold nodeSa_IsFam at hα hα'
  by_cases h0' : p.1.1 = 0 <;> by_cases h0'' : p'.1.1 = 0
  · rw [dif_pos h0'] at hα
    rw [dif_pos h0''] at hα'
    refine ⟨fun ⟨f⟩ => ?_, nodeSa_aut_of_dom0 hα.1⟩
    obtain ⟨hη, -⟩ := nodeSa_proposition_3_12_zero hα hα' f
    exact saUCore_ext (h0'.trans h0''.symm) hη
  · rw [dif_pos h0'] at hα
    rw [dif_neg h0''] at hα'
    exact ⟨fun ⟨f⟩ => ((nodeSa_not_iso_zero hα' hα).1.false f.symm).elim,
      nodeSa_aut_of_dom0 hα.1⟩
  · rw [dif_neg h0'] at hα
    rw [dif_pos h0''] at hα'
    exact ⟨fun ⟨f⟩ => ((nodeSa_not_iso_zero hα hα').1.false f).elim, nodeSa_aut_of_dom hα.1⟩
  · rw [dif_neg h0'] at hα
    rw [dif_neg h0''] at hα'
    refine ⟨fun ⟨f⟩ => ?_, nodeSa_aut_of_dom hα.1⟩
    obtain ⟨ha, hg⟩ := saU_iso_glued hα hα' f
    have hK := saUCore_saK p h0'
    have hK' := saUCore_saK p' h0''
    rw [← ha] at hK'
    have hη := saU_eta_eq hβ hA h1 h0' (saUCore_half p) hK hK' (saUEta_spec p).2.2.2.1
      (saUEta_spec p').2.2.2.1 (saUEta_spec p).2.1 (saUEta_spec p').2.1 (saUEta_spec p).2.2.1
      (saUEta_spec p').2.2.1 hg
    exact saUCore_ext ha hη

end Obj

/-! ## 4. The category and the uniformizer -/

section Unif

variable (om : SymplecticForm E E) (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1)

local notation "OO" => saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ

/-- The objects: the glued maps of the points of the core. -/
def saUOb : Set (StableMap om 4 3 (δ 0)) := range fun p : OO => saUObj om p

variable {om J hsm G δ h0 hmono hA hδ hδ0 hG hβ}

include h1 in
lemma saU_subsingleton_iso {p p' : OO} : Subsingleton ((saUObj om p).Iso (saUObj om p')) := by
  refine ⟨fun f g => ?_⟩
  obtain rfl := (saU_proposition_3_12 om h1).1 ⟨f⟩
  exact ((saU_proposition_3_12 om h1 (p' := p)).2 f).trans
    ((saU_proposition_3_12 om h1 (p' := p)).2 g).symm

include h1 in
lemma saUOb_finite : ∀ α ∈ saUOb om J hsm G δ h0 hmono hA hδ hδ0 hG hβ,
    ∀ α' ∈ saUOb om J hsm G δ h0 hmono hA hδ hδ0 hG hβ, Finite (StableMap.Iso α α') := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have := saU_subsingleton_iso (om := om) h1 (p := x) (p' := y)
  exact Finite.of_subsingleton

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **The full subcategory of the glued maps of the core.** -/
abbrev saUCat : GroupoidalCategory.{1} :=
  gwSub (saUOb om J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (saUOb_finite h1)

/-- The object `saUObj p` of the category. -/
def saUObjC (p : OO) : (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).Obj :=
  ⟨saUObj om p, p, rfl⟩

theorem saUObjC_injective {p p' : OO} (h : saUObjC h1 (om := om) p = saUObjC h1 p') :
    p = p' := by
  have f : (saUObj om p).Iso (saUObj om p') := by
    rw [show saUObj om p = saUObj om p' from congrArg Subtype.val h]
    exact StableMap.Iso.refl _
  exact (saU_proposition_3_12 om h1).1 ⟨f⟩

theorem exists_saUObjC (α : (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).Obj) :
    ∃ p : OO, saUObjC h1 p = α := by
  obtain ⟨_, p, rfl⟩ := α
  exact ⟨p, rfl⟩

/-- **Every morphism of `saUCat` is a unit** (Proposition 3.12 with `G = {1}`). -/
theorem saUCat_mor_eq_unit (φ : (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).Mor) :
    φ = (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.unit
      ((saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, α', f⟩, hα, hα'⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hα'
  change saUObj om x = α at hx
  change saUObj om y = α' at hy
  subst hx hy
  obtain rfl := (saU_proposition_3_12 om h1).1 ⟨f⟩
  have hf := (saU_proposition_3_12 om h1 (p' := x)).2 f
  subst hf
  rfl

theorem saUCat_src_eq_tgt (φ : (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).Mor) :
    (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.src φ =
      (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.tgt φ := by
  conv_rhs => rw [saUCat_mor_eq_unit h1 φ]
  exact ((saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.tgt_unit _).symm

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- The point `(0, 0)` of the core. -/
def saUCore0 : OO :=
  ⟨0, ⟨show ‖(0 : ℂ)‖ < saA1 hG by simpa using saA1_pos hG, map_zero _⟩⟩

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **The core as an M-polyfold**: the sc-smooth retract `K^S ⊂ ℂ ⊕ H^{3,δ₀}_c` with its single
chart, on `ULift` of the core. -/
abbrev saUPoly : MPolyfold (ULift.{1} OO) :=
  saUPolyR (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).isScRetract_core
    (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ)

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- The functor `{1} ⋉ O → C`, `p ↦ saUObj p`. -/
def saUFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} OO) _ trivAct)
    (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr :=
  letI := trivAct (Q := OO)
  { obj := fun x => saUObjC h1 x.down
    mor := fun p => (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.unit
      (saUObjC h1 p.2.down)
    src_mor := fun _ =>
      (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.src_unit _
    tgt_mor := fun _ =>
      (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.unit
          (saUObjC h1 y.2.down) =
        (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.comp
          ((saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.unit
            (saUObjC h1 x.2.down))
          ((saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.unit
            (saUObjC h1 y.2.down))
      rw [h']
      exact ((saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.unit_comp_of_eq
        ((saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **The uniformizer on the full set `O`** (Definition 3.9, 2021 Definition 19.1.2): `O` the core
of `saSplicing` (an M-polyfold), `G = {1}`, `Ψ(a, v) = ⊕_a exp_u(η_v)`; fully faithful and
injective on objects (Proposition 3.12 on the core). -/
def saUUnif : (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).Uniformizer where
  O := ULift.{1} OO
  P := saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).isScSmoothMap_id
  functor := saUFunctor om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
  injective_obj x x' h := ULift.ext _ _ (saUObjC_injective h1 h)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := ULift.ext _ _ (saUObjC_injective h1
      (hs.symm.trans ((saUCat_src_eq_tgt h1 φ).trans ht)))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.unit
      (saUObjC h1 x.down) = φ
    rw [saUCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem saUUnif_obj (x : (saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).O) :
    (saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).obj x = saUObjC h1 x.down := rfl

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **The uniformizer construction** `F(α) = {Ψ}` (2021 Definition 19.1.3). -/
def saUU : (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).UniformizerConstruction where
  F _ := {saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    obtain ⟨x, rfl⟩ := exists_saUObjC h1 α
    exact ⟨ULift.up x, rfl⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **Memoir Proposition 3.10 on the core**: every class meets the uniformizer. -/
theorem saUU_hasClassUniformizers :
    (saUU om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

theorem saUUnif_surjective (α : (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).Obj) :
    ∃ x : (saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).O,
      (saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).obj x = α := by
  obtain ⟨x, rfl⟩ := exists_saUObjC h1 α
  exact ⟨ULift.up x, rfl⟩

end Unif

/-! ## 5. Witness -/

section Witness

/-- **Witness for the good uniformizing family on the full set `O`**: for every symplectic form
`ω` and almost complex structure `J` on `E` and every `q`, with the weights `δ_m = π - 1/(m+2)`
and the standard cut-off, there are an atlas with the standard neck charts and all shifts
`s₀ⱼ = 1` and gluing data such that the core of `saSplicing` (an sc-smooth retract of
`ℂ ⊕ H^{3,δ₀}_c`) carries the objects `saUObj p`, stable maps of class `(3, δ₀)` of area zero
representing `α_{(a,η_p)}` with `η_p` of class `(3, δ₀)`, Proposition 3.12 holds on it, and the
uniformizer construction `saUU` has class uniformizers. -/
theorem saU_unif_uncond (om : SymplecticForm E E) (J : AlmostComplexStructure E E) (q : E) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      (∀ p : saUCore J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff,
        nodeSa_IsFam (Equiv.refl E) q Neck.stdCutoff (saUObj om p) p.1.1 (saUCore_half p)
          (saUEta p) ∧ SobInvSec 3 (nodeWeights 0) (saUEta p) ∧
        ∀ x, (saUObj om p).dom.area om (saUObj om p).u x = 0) ∧
      (∀ p p' : saUCore J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff,
        Nonempty ((saUObj om p).Iso (saUObj om p')) → p = p') ∧
      (saUU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff
        h1).HasClassUniformizers := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := E) q
  exact ⟨A, hsm, G, hA, hG, hs, fun p => ⟨saUObj_isFam (om := om) p, (saUEta_spec p).2.2.2,
    saUObj_area (om := om) p⟩, fun p p' h => (saU_proposition_3_12 om hs).1 h,
    saUU_hasClassUniformizers om J hsm G _ _ _ hA _ _ hG _ hs⟩

end Witness

end GWMemoir

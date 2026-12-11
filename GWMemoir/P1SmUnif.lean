import GWMemoir.P1SmArea

/-!
# The global smooth chart `Ψ_sm` of `Z_{0,3}(ℙ¹)` near the Möbius maps: stable maps and the
uniformizer

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4, 3.9 and
Proposition 3.12 (pp. 4, 69–70), for Theorem 1.12 (p. 9) with genus `0`, three marked points and
`Q = ℙ¹ = S²` (`omS2`, `jStd`), on the parameter space
`O_sm = Conf₃(S²) × (H₀ ∩ B_r)` of `GWMemoir.P1Sm` (`p1SmO`, `p1SmPoly`).

* **`p1SmRad`**: a radius `> 0`, independent of `p`, such that for `‖ξ‖ < p1SmRad` the map
  `ex_id(ξ)` is differentiable with `ω(d ex v, d ex (j v)) ≥ 0` (`p1sa_exists_rad`).  Since every
  `M_p` is holomorphic, `M_p ∘ ex_id(ξ)` then has area `≥ 0` (`p1SmU_area_nonneg`).
* **`p1SmStableMap p ξ hξ d`**: `(sphere3, M_p ∘ ex_id(ξ))` as a stable map of class `(3, d)`
  for `p ∈ Conf₃(S²)`, `ξ ∈ H₀`, `‖ξ‖ < p1SmRad`: continuous and locally `H³`
  (`GWMemoir.P1SmReg`), of area `≥ 0` (`GWMemoir.P1SmArea`), on the stable domain `sphere3`
  without nodes.  `p1SmStableMap_zero`: at `ξ = 0` it is the Möbius stable map
  `p1MobStableMap p d`.
* `p1SmStableMap_of_iso`, `p1SmStableMap_iso_eq`: an isomorphism of two such maps forces equal
  parameters, and is the identity (`p1Sm_iso_eq`).
* For `0 < r ≤ p1SmRad`: **`p1SmCat`**, the full subcategory of the maps `Ψ_sm(p, ξ)`,
  `(p, ξ) ∈ O_sm`; every morphism is a unit (`p1SmCat_mor_eq_unit`).
* **`p1SmUnif`**: the uniformizer `{1} ⋉ O_sm → p1SmCat`, `(p, ξ) ↦ (sphere3, M_p ∘ ex_id(ξ))`,
  fully faithful and injective on objects (Proposition 3.12 on `O_sm`), with every object in its
  image (`p1SmUnif_surjective`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The radius and the stable maps -/

section Stable

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The radius of the smooth chart**: for `‖ξ‖ < p1SmRad`, `ex_id(ξ)` is differentiable with
`ω(d ex v, d ex (j v)) ≥ 0` everywhere (`p1sa_exists_rad`).  It does not depend on `p`. -/
def p1SmRad : ℝ := (p1sa_exists_rad hA δ h0 hmono).choose

lemma p1SmRad_pos : 0 < p1SmRad hA δ h0 hmono := (p1sa_exists_rad hA δ h0 hmono).choose_spec.1

lemma p1SmRad_spec : ∀ (η : Section E2 sphere3) (v : (blocks A δ h0 hmono) 0),
    IsContSection ncMU η → IsRep η v → ‖v‖ < p1SmRad hA δ h0 hmono → ∀ y : S2,
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) y ∧ ∀ w : E2,
        0 ≤ omS2Map (p1SmEx η y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) y w)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) y (jStdMap y w)) :=
  (p1sa_exists_rad hA δ h0 hmono).choose_spec.2

/-- **`M_p ∘ ex_id(ξ)` has area `≥ 0` on every component** for `ξ ∈ H₀`, `‖ξ‖ < p1SmRad`. -/
theorem p1SmU_area_nonneg (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0)
    (hξ : ‖ξ‖ < p1SmRad hA δ h0 hmono) (x : sphere3.S) :
    0 ≤ sphere3.area omS2 (p1SmU hA δ h0 hmono p ξ) x := by
  have hs := p1H0Sec_spec hA δ h0 hmono ξ.1
  have h := p1SmRad_spec hA δ h0 hmono _ _ hs.1 hs.2 hξ
  exact p1sa_area_nonneg_comp (contMDiff_p1Mob_left p) (p1Mob_holo p) (fun y => (h y).1)
    (fun y w => (h y).2 w) x

/-- **`(sphere3, M_p ∘ ex_id(ξ))` as a stable map of class `(3, d)`**, for `p ∈ Conf₃(S²)`,
`ξ ∈ H₀` and `‖ξ‖ < p1SmRad`. -/
def p1SmStableMap (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0)
    (hξ : ‖ξ‖ < p1SmRad hA δ h0 hmono) (d : ℝ) : StableMap omS2 3 3 d where
  dom := sphere3
  u := p1SmU hA δ h0 hmono p ξ
  continuous := p1SmU_continuous hA δ h0 hmono p ξ
  nodal q hq := absurd hq (Set.notMem_empty q)
  regular x _ := p1SmU_isHlocNear hA δ h0 hmono p ξ x
  matching _ _ h := absurd h (Set.notMem_empty _)
  area_nonneg := p1SmU_area_nonneg hA δ h0 hmono p ξ hξ
  stable y h := absurd h (sphere3_not_unstable y)

lemma p1SmStableMap_u (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0)
    (hξ : ‖ξ‖ < p1SmRad hA δ h0 hmono) (d : ℝ) :
    (p1SmStableMap hA δ h0 hmono p ξ hξ d).u = p1SmU hA δ h0 hmono p ξ := rfl

/-- **The hypotheses of `p1SmStableMap` are satisfiable**: `ξ = 0`. -/
lemma p1SmStableMap_hyp : ‖(0 : (p1H0 hA δ h0 hmono) 0)‖ < p1SmRad hA δ h0 hmono := by
  rw [norm_zero]; exact p1SmRad_pos hA δ h0 hmono

/-- **At `ξ = 0` the stable map is the Möbius stable map** `(sphere3, M_p)`. -/
theorem p1SmStableMap_zero (p : p1Conf3) (d : ℝ) :
    p1SmStableMap hA δ h0 hmono p 0 (p1SmStableMap_hyp hA δ h0 hmono) d = p1MobStableMap p d := by
  have hu : p1SmU hA δ h0 hmono p 0 = p1Mob p := p1SmU_zero hA δ h0 hmono p
  unfold p1SmStableMap p1MobStableMap
  congr 1

variable {hA δ h0 hmono}

/-- An isomorphism `Ψ_sm(p, ξ) → Ψ_sm(p', ξ')` forces `p = p'` and `ξ = ξ'`. -/
theorem p1SmStableMap_of_iso {p p' : p1Conf3} {ξ ξ' : (p1H0 hA δ h0 hmono) 0}
    {hξ : ‖ξ‖ < p1SmRad hA δ h0 hmono} {hξ' : ‖ξ'‖ < p1SmRad hA δ h0 hmono} {d : ℝ}
    (f : (p1SmStableMap hA δ h0 hmono p ξ hξ d).Iso (p1SmStableMap hA δ h0 hmono p' ξ' hξ' d)) :
    p = p' ∧ ξ = ξ' :=
  (p1Sm_iso_eq hA δ h0 hmono f.φ f.comm).2

/-- Two isomorphisms of stable maps of the smooth chart are equal (both are the identity). -/
theorem p1SmStableMap_iso_eq {p p' : p1Conf3} {ξ ξ' : (p1H0 hA δ h0 hmono) 0}
    {hξ : ‖ξ‖ < p1SmRad hA δ h0 hmono} {hξ' : ‖ξ'‖ < p1SmRad hA δ h0 hmono} {d : ℝ}
    (f g : (p1SmStableMap hA δ h0 hmono p ξ hξ d).Iso
      (p1SmStableMap hA δ h0 hmono p' ξ' hξ' d)) : f = g :=
  StableMap.Iso.ext fun z =>
    (p1sm_sphere3_iso_apply f.φ (@id S2 z)).trans (p1sm_sphere3_iso_apply g.φ (@id S2 z)).symm

end Stable

/-! ## 2. The category of the smooth chart -/

section Cat

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {r : ℝ} (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ)

include hrR in
lemma p1SmB_lt (z : p1SmB hA δ h0 hmono r) : ‖z.1‖ < p1SmRad hA δ h0 hmono :=
  lt_of_lt_of_le (mem_ball_zero_iff.1 z.2) hrR

/-- **`Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))`** on `O_sm = Conf₃(S²) × (H₀ ∩ B_r)`. -/
def p1SmMap (z : p1SmO hA δ h0 hmono r) : StableMap omS2 3 3 d :=
  p1SmStableMap hA δ h0 hmono z.1 z.2.down.1 (p1SmB_lt hA δ h0 hmono hrR z.2.down) d

/-- The stable maps `Ψ_sm(p, ξ)`, `(p, ξ) ∈ O_sm`. -/
def p1SmOb : Set (StableMap omS2 3 3 d) := range (p1SmMap hA δ h0 hmono hrR d)

lemma p1SmOb_finite : ∀ α ∈ p1SmOb hA δ h0 hmono hrR d, ∀ β ∈ p1SmOb hA δ h0 hmono hrR d,
    Finite (StableMap.Iso α β) := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  have : Subsingleton ((p1SmMap hA δ h0 hmono hrR d z).Iso (p1SmMap hA δ h0 hmono hrR d z')) :=
    ⟨p1SmStableMap_iso_eq⟩
  exact Finite.of_subsingleton

/-- **The full subcategory of the stable maps `Ψ_sm(p, ξ)`**, `(p, ξ) ∈ O_sm`. -/
abbrev p1SmCat : GroupoidalCategory.{1} :=
  gwSub (p1SmOb hA δ h0 hmono hrR d) (p1SmOb_finite hA δ h0 hmono hrR d)

/-- The object `Ψ_sm(p, ξ)`. -/
def p1SmObj (z : p1SmO hA δ h0 hmono r) : (p1SmCat hA δ h0 hmono hrR d).Obj :=
  ⟨p1SmMap hA δ h0 hmono hrR d z, z, rfl⟩

variable {hA δ h0 hmono hrR d}

theorem p1SmObj_injective : Injective (p1SmObj hA δ h0 hmono hrR d) := by
  intro z z' h
  have h1 : p1SmMap hA δ h0 hmono hrR d z = p1SmMap hA δ h0 hmono hrR d z' :=
    congrArg Subtype.val h
  have f : (p1SmMap hA δ h0 hmono hrR d z).Iso (p1SmMap hA δ h0 hmono hrR d z') :=
    h1 ▸ StableMap.Iso.refl _
  obtain ⟨hp, hξ⟩ := p1SmStableMap_of_iso f
  exact Prod.ext hp (ULift.ext _ _ (Subtype.ext hξ))

theorem exists_p1SmObj (a : (p1SmCat hA δ h0 hmono hrR d).Obj) :
    ∃ z, p1SmObj hA δ h0 hmono hrR d z = a := by
  obtain ⟨_, z, rfl⟩ := a
  exact ⟨z, rfl⟩

/-- **Every morphism of `p1SmCat` is a unit.** -/
theorem p1SmCat_mor_eq_unit (φ : (p1SmCat hA δ h0 hmono hrR d).Mor) :
    φ = (p1SmCat hA δ h0 hmono hrR d).toGroupoidStr.unit
      ((p1SmCat hA δ h0 hmono hrR d).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨z, hz⟩ := hα
  obtain ⟨z', hz'⟩ := hβ
  change p1SmMap hA δ h0 hmono hrR d z = α at hz
  change p1SmMap hA δ h0 hmono hrR d z' = β at hz'
  subst hz
  have hb : β = p1SmMap hA δ h0 hmono hrR d z := by
    subst hz'
    obtain ⟨hp, hξ⟩ := p1SmStableMap_of_iso f
    have hzz : z' = z := (Prod.ext hp (ULift.ext _ _ (Subtype.ext hξ))).symm
    rw [hzz]
  subst hb
  have hf : f = StableMap.Iso.refl _ := p1SmStableMap_iso_eq _ _
  subst hf
  rfl

theorem p1SmCat_src_eq_tgt (φ : (p1SmCat hA δ h0 hmono hrR d).Mor) :
    (p1SmCat hA δ h0 hmono hrR d).toGroupoidStr.src φ =
      (p1SmCat hA δ h0 hmono hrR d).toGroupoidStr.tgt φ := by
  conv_rhs => rw [p1SmCat_mor_eq_unit φ]
  exact ((p1SmCat hA δ h0 hmono hrR d).toGroupoidStr.tgt_unit _).symm

end Cat

/-! ## 3. The uniformizer -/

section Unif

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {r : ℝ} (hr : 0 < r) (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ)

/-- The trivial action of `{1}` on `O_sm`. -/
@[instance_reducible] def p1SmAct : MulAction PUnit.{2} (p1SmO hA δ h0 hmono r) where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local notation "𝒞" => p1SmCat hA δ h0 hmono hrR d

/-- The functor `{1} ⋉ O_sm → p1SmCat`, `(p, ξ) ↦ Ψ_sm(p, ξ)`, every morphism to a unit. -/
def p1SmFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (p1SmO hA δ h0 hmono r) _ (p1SmAct hA δ h0 hmono))
    (𝒞).toGroupoidStr :=
  letI := p1SmAct hA δ h0 hmono (r := r)
  { obj := fun z => p1SmObj hA δ h0 hmono hrR d z
    mor := fun p => (𝒞).toGroupoidStr.unit (p1SmObj hA δ h0 hmono hrR d p.2)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (𝒞).toGroupoidStr.unit (p1SmObj hA δ h0 hmono hrR d y.2) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit
          (p1SmObj hA δ h0 hmono hrR d x.2)) ((𝒞).toGroupoidStr.unit
            (p1SmObj hA δ h0 hmono hrR d y.2))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The uniformizer of the smooth chart** (Proposition 3.12 on `O_sm`): `O = Conf₃(S²) ×
(H₀ ∩ B_r)` with its M-polyfold structure `p1SmPoly`, `G = {1}`,
`Ψ(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))`; fully faithful and injective on objects. -/
def p1SmUnif : (𝒞).Uniformizer where
  O := p1SmO hA δ h0 hmono r
  paraO := p1SmO_paracompact hA δ h0 hmono hr
  P := p1SmPoly hA δ h0 hmono hr
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1SmAct hA δ h0 hmono
  smooth_smul _ := (p1SmPoly hA δ h0 hmono hr).isScSmoothMap_id
  functor := p1SmFunctor hA δ h0 hmono hrR d
  injective_obj z z' h := p1SmObj_injective h
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := p1SmObj_injective
      (hs.symm.trans ((p1SmCat_src_eq_tgt φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (p1SmObj hA δ h0 hmono hrR d z) = φ
    rw [p1SmCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem p1SmUnif_obj (z : p1SmO hA δ h0 hmono r) :
    ((p1SmUnif hA δ h0 hmono hr hrR d).obj z).1 =
      p1SmStableMap hA δ h0 hmono z.1 z.2.down.1 (p1SmB_lt hA δ h0 hmono hrR z.2.down) d := rfl

/-- **Every object of `p1SmCat` is in the image of `p1SmUnif`.** -/
theorem p1SmUnif_surjective (a : (𝒞).Obj) :
    ∃ z : (p1SmUnif hA δ h0 hmono hr hrR d).O, (p1SmUnif hA δ h0 hmono hr hrR d).obj z = a :=
  exists_p1SmObj a

/-- **The hypotheses of `p1SmUnif` are satisfiable**: `r = p1SmRad`. -/
theorem p1SmUnif_hyps : 0 < p1SmRad hA δ h0 hmono ∧ p1SmRad hA δ h0 hmono ≤ p1SmRad hA δ h0 hmono :=
  ⟨p1SmRad_pos hA δ h0 hmono, le_rfl⟩

end Unif

end GWMemoir

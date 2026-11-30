import GWMemoir.SaFredGerm
import GWMemoir.NcNodeRegMain
import GWMemoir.NcNodeDerMain

/-!
# The nonlinear Cauchy–Riemann section of `K → O`

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.6.6, 3.1.4, 3.1.11 and 3.1.16,
and HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.3
(Propositions 4.7, 4.8, 4.23), on the strong bundle `K → O` of `GWMemoir.SaFredBundle`, `Q = E`,
for the data `N` of `GWMemoir.NcNodeBase`: a smooth almost complex structure `J` on `E` with
`Γ` invertible, read through `J^χ_y(w) = J(u(y) + χ(y)(w − u(y)))`, and a smooth centre `u`
vanishing off the core `{χ = 1}` (`u = 0` is the nodal constant map).

## The section

The filled section of `GWMemoir.NcNodeFilled` is `f̃(a, η) = T_a η + Ñ(η)`, with `Ñ` the
nonlinear part of `GWMemoir.NcNodeMap`.  The neck blocks of `Ñ` vanish, so `ρ_a Ñ(η) = Ñ(η)`
(**`saFLvl_nS`**), and over `O` the filled section already lies in `K`
(**`saFLvl_fN_of_mem_saO`**): no projection is needed, and the section is
`x ↦ (x, f̃(x))` (`saNlDbar`, `saNlSec`).

## Main results

* **`saNlDbar_isScSmoothSection`**, **`saNlSec_isScSmoothSection`**: the section is sc-smooth
  (Definition 2.6.6), from `isScSmooth_fN`.
* **`saNlSec_regularizing`**: it is regularizing, from Proposition 4.7 for `f̃`
  (`memoir_proposition_4_7_ncNode`).
* **`saNl_isFilledVersion`**: `f̃` is a filled version of the section in the chart of `K → O`:
  `[1 − ρ_a] f̃ = [1 − ρ_a] T_a`, so (2) and (3) are those of `fGlue`
  (`mem_saO_of_rho_fN`, `Dr(0) = 1`, `ρ_0 = 1`).
* **`memoir_proposition_4_8_saNl`**: Proposition 4.8 for `f̃` on `U = {|a| < a₂}`, from
  `memoir_proposition_4_8_ncNode`.
* **`saNlSec_isScFredholmGerm2021_zero`**: the section is an sc-Fredholm germ at `(0, 0)`.
* **`saNlSec_index_zero`**: `Df̃(0)` is sc-Fredholm of index `dim E + 2`
  (`memoir_proposition_4_23_1_ncNode`), with `Dr(0) = 1` and `ρ(0) = 1`; at every smooth point of
  `U` the linearization of `f̃` has index `dim E + 2` (`saNl_index`).
* **`saNlSec_isScFredholmSection2021_iff`**: the section is sc-Fredholm exactly when it is an
  sc-Fredholm germ at every smooth point of `O` other than `(0, 0)`.

The hypothesis on `χ` (`χ = 0` near the closure of the polar regions of the necks and the nodal
points) is the one of `memoir_proposition_4_7_ncNode`; it holds for the data of
`nreg_exists_ncNodeData`, for every `J` and every value `u(y₀)` (`GWMemoir.SaNlWitness`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff glLength glTwist)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "JJ" => N.D.acs
local notation "SE" => secScN JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FG" => fGlue JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG
local notation "NS" => N.nS hsm G δ h0 hmono hA hδ hδ0 hG
local notation "RHO" => saFLvl JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "KK" => saK JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BB" => saBundle JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "CC" => saChart JJ hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. The filled section lies in `K` over `O` -/

/-- **`ρ_a Ñ(η) = Ñ(η)`**: the neck blocks of `Ñ` vanish, so the hat operators do not see it. -/
lemma saFLvl_nS (a : ℂ) (x : SE 0) : RHO 0 a (NS x) = NS x := by
  by_cases h : GlueSmall hG a
  · apply Subtype.ext
    rw [saFLvl_val JJ hsm G δ h0 hmono hA hδ hδ0 hG h]
    have e : (NS x).1 = N.NL G δ h0 hmono hA hδ 0 x.1 := rfl
    rw [e, N.glTheta_NL hsm G δ h0 hmono hA hδ, sub_zero]
  · exact saFLvl_not JJ hsm G δ h0 hmono hA hδ hδ0 hG h 0 _

lemma fN_apply (p : (linFamDom SE) 0) : FN p = FG p + NS p.2 := rfl

/-- `[1 − ρ_a] f̃(a, η) = [1 − ρ_a] T_a η`. -/
lemma fN_sub_saFLvl (p : (linFamDom SE) 0) :
    FN p - RHO 0 p.1 (FN p) = FG p - RHO 0 p.1 (FG p) := by
  rw [fN_apply, map_add, saFLvl_nS]
  abel

/-- **Over `O` the filled section lies in `K`**: `ρ_a f̃(x) = f̃(x)`. -/
theorem saFLvl_fN_of_mem_saO (x : (linFamDom SE) 0) (hx : x ∈ OO) :
    RHO 0 x.1 (FN x) = FN x := by
  rw [fN_apply, map_add, saFLvl_nS, saFLvl_fGlue_of_mem_saO JJ hsm G δ h0 hmono hA hδ hδ0 hG x hx]

/-- **Condition (2)**: a point of `U` at which `ρ_a` is the identity on `f̃` lies in `O`. -/
theorem mem_saO_of_rho_fN (y : (linFamDom SE) 0) (hy : y ∈ UU) (hρ : RHO 0 y.1 (FN y) = FN y) :
    y ∈ OO := by
  have e := fN_sub_saFLvl N hsm G δ h0 hmono hA hδ hδ0 hG y
  rw [hρ, sub_self] at e
  exact mem_saO_of_rho JJ hsm G δ h0 hmono hA hδ hδ0 hG y hy (sub_eq_zero.1 e.symm).symm

/-! ## 2. The section and its sc-smoothness -/

/-- The nonlinear Cauchy–Riemann section on `ℂ ⊕ H^{3,δ₀}_c`: `x ↦ (x, f̃(x))`. -/
def saNlDbar (x : (linFamDom SE) 0) : (linFamDom SE) 0 × SF 0 := (x, FN x)

theorem saNlDbar_mapsTo : MapsTo (saNlDbar N hsm G δ h0 hmono hA hδ hδ0 hG) OO KK := fun x hx =>
  mk_mem_saK JJ hsm G δ h0 hmono hA hδ hδ0 hG hx
    (saFLvl_fN_of_mem_saO N hsm G δ h0 hmono hA hδ hδ0 hG x hx)

/-- **The nonlinear section is an sc-smooth section of `K → O`** (Definition 2.6.3 of the book,
on the retracts): `f̃ ∘ r` is sc-smooth on `U` (`isScSmooth_fN`). -/
theorem saNlDbar_isScSmoothSection :
    IsScSmoothSection (E := linFamDom SE) (F := SF) univ OO KK
      (saNlDbar N hsm G δ h0 hmono hA hδ hδ0 hG) where
  fst_eq _ _ := rfl
  isScSmooth := by
    refine (isScSmoothRetractMap_iff_exists (saO_isScRetract JJ hsm G δ h0 hmono hA hδ hδ0 hG)).2
      ⟨saNlDbar_mapsTo N hsm G δ h0 hmono hA hδ hδ0 hG, saRet JJ hsm G δ h0 hmono hA hδ hδ0 hG,
        rfl, ?_⟩
    have hU : IsScDomain (linFamDom SE) UU := isScDomain_linFamU
    have hW : IsScDomain (linFamDom SE) (glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG) :=
      isScDomain_linFamU
    have hr : IsScSmooth UU (saRb JJ hsm G δ h0 hmono hA hδ hδ0 hG) :=
      (saRb_isScSmooth JJ hsm G δ h0 hmono hA hδ hδ0 hG).of_subset hU
        fun p hp => lt_of_lt_of_le hp (saA2_le_a1 hG)
    have hfg := IsScSmooth.comp hU hW (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG) hr
      fun p hp => show ‖p.1‖ < glA0 hG from lt_of_lt_of_le hp (saA2_le_a0 hG)
    exact (hr.scPair hU hfg).congr hU fun _ _ => rfl

/-- **The nonlinear Cauchy–Riemann section of `K → O`**: `x ↦ (x, f̃(x))`. -/
def saNlSec (x : OO) : KK :=
  ⟨saNlDbar N hsm G δ h0 hmono hA hδ hδ0 hG x.1,
    saNlDbar_mapsTo N hsm G δ h0 hmono hA hδ hδ0 hG x.2⟩

lemma saNlSec_val (x : OO) :
    (saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG x : (linFamDom SE) 0 × SF 0) =
      ((x : (linFamDom SE) 0), FN x) := rfl

lemma continuous_saNlSec : Continuous (saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have hf := (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG).isSc1.isSc0.continuousOn_base
  have hc : Continuous fun x : OO => FN x :=
    (hf.mono ((saO_subset_saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG).trans
      (saBU_subset_glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG))).comp_continuous
      continuous_subtype_val fun x => x.2
  exact (continuous_subtype_val.prodMk hc).subtype_mk _

/-- **The nonlinear Cauchy–Riemann section is an sc-smooth section of the strong bundle `K → O`**
(Definition 2.6.6). -/
theorem saNlSec_isScSmoothSection :
    (BB).IsScSmoothSection (saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG) := by
  classical
  refine ⟨fun x => Subtype.ext rfl, MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ
    (continuous_saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG).continuousOn fun x _ => ?_⟩
  refine ⟨saBaseChart JJ hsm G δ h0 hmono hA hδ hδ0 hG,
    (CC).toMChart (BB).continuous, univ, isChart_retractChart _ _,
    (BB).isChart_toMChart (mem_singleton _), isOpen_univ,
    mem_univ x, fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  have himg : (saBaseChart JJ hsm G δ h0 hmono hA hδ hδ0 hG) '' univ = OO := by
    ext v
    constructor
    · rintro ⟨y, -, rfl⟩; exact y.2
    · intro hv; exact ⟨⟨v, hv⟩, mem_univ _, rfl⟩
  rw [himg]
  refine (saNlDbar_isScSmoothSection N hsm G δ h0 hmono hA hδ hδ0 hG).isScSmooth.congr
    fun v hv => ?_
  have h1 : ((saBaseChart JJ hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.symm v :
      (linFamDom SE) 0) = v :=
    (saBaseChart JJ hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.right_inv hv
  change saNlDbar N hsm G δ h0 hmono hA hδ hδ0 hG v = saNlDbar N hsm G δ h0 hmono hA hδ hδ0 hG
    ((saBaseChart JJ hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.symm v : (linFamDom SE) 0)
  rw [h1]

/-! ## 3. Regularity -/

variable (hχc : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, N.chi y' = 0)

include hχc in
/-- **The nonlinear section is regularizing** (Definition 3.1.16): Proposition 4.7 for `f̃`. -/
theorem saNlSec_regularizing (m : ℕ) (x : OO)
    (hx : x ∈ (saBase JJ hsm G δ h0 hmono hA hδ hδ0 hG).levelSet m)
    (hfx : saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG x ∈ (BB).doubleLevel m (m + 1)) :
    x ∈ (saBase JJ hsm G δ h0 hmono hA hδ hδ0 hG).levelSet (m + 1) := by
  rw [(saBase JJ hsm G δ h0 hmono hA hδ hδ0 hG).mem_levelSet_iff (isChart_retractChart _ _)
    (mem_univ x)] at hx ⊢
  obtain ⟨z0, hz0⟩ := hx
  let z : (linFamDom SE) m := z0
  have hz : (linFamDom SE).toBase m z = (x : (linFamDom SE) 0) := hz0
  have h2 := (hfx (CC) (mem_singleton _) (mem_univ _)).2
  change (saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG x : (linFamDom SE) 0 × SF 0).2 ∈ _ at h2
  rw [saNlSec_val] at h2
  have hzU : z ∈ (linFamDom SE).lvlSet (glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG) m := by
    rw [ScBanach.mem_lvlSet, hz]
    exact saBU_subset_glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG
      (saO_subset_saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG x.2)
  have h3 := (N.memoir_proposition_4_7_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχc).2 m z hzU
    (by rw [hz]; exact h2)
  rw [hz] at h3
  exact h3

/-! ## 4. The filling and the germ at `(0, 0)` -/

/-- The principal part of the section in the chart is `f̃` on `O`. -/
lemma saNl_principal {x : (linFamDom SE) 0} (hx : x ∈ OO) :
    (CC).principal (saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG) x = FN x := by
  have h1 : ((saBaseChart JJ hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.symm x :
      (linFamDom SE) 0) = x :=
    (saBaseChart JJ hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.right_inv hx
  change ((saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG)
    ((saBaseChart JJ hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.symm x) :
      (linFamDom SE) 0 × SF 0).2 = _
  rw [saNlSec_val, h1]

/-- **`f̃` is a filled version of the nonlinear section in the chart of `K → O`** (Definition
3.1.4 of the book): (1) `f̃` is the principal part on `O`; (2) `mem_saO_of_rho_fN`; (3)
`[1 − ρ_a] f̃ = [1 − ρ_a] T_a` is sc-smooth, and `ker Dr(0) = 0 = ker ρ_0`. -/
theorem saNl_isFilledVersion :
    IsFilledVersion (CC).relOpen (CC).isRetraction
      (zero_mem_saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG)
      ((CC).principal (saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG)) (FN) := by
  have hD : IsScDomain (linFamDom SE) UU := isScDomain_linFamU
  refine ⟨(N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG).of_subset hD
      (saBU_subset_glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG),
    ⟨Eventually.of_forall fun x hx => saNl_principal N hsm G δ h0 hmono hA hδ hδ0 hG hx,
      Eventually.of_forall fun y hy hρ =>
        mem_saO_of_rho_fN N hsm G δ h0 hmono hA hδ hδ0 hG y hy hρ.symm,
      ?_, ?_⟩⟩
  · exact (isScSmooth_fGlue_sub_saFLvl JJ hsm G δ h0 hmono hA hδ hδ0 hG).isSc1.congr
      fun y _ => (fN_sub_saFLvl N hsm G δ h0 hmono hA hδ hδ0 hG y).symm
  · exact TrivialBundle.exists_kerEquiv_of_injective _ _ _
      (fun v hv => by
        change (scDeriv UU (r (saR JJ hsm G δ h0 hmono hA hδ hδ0 hG)) 0) v = 0 at hv
        rw [saBU_scDeriv_r JJ hsm G δ h0 hmono hA hδ hδ0 hG] at hv
        exact hv)
      fun v hv => (saFLvl_zero JJ hsm G δ h0 hmono hA hδ hδ0 hG 0 v).symm.trans hv

include hχc in
/-- **Memoir Proposition 4.8, p. 104, for `f̃` on `U = {|a| < a₂}`**. -/
theorem memoir_proposition_4_8_saNl : Prop_4_8 UU (FN) := by
  have hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0 := fun y hy => hχc y (subset_closure hy)
  obtain ⟨hs, V, hV, h0V, hconj⟩ := N.memoir_proposition_4_8_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ
  have hsub := saBU_subset_glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG
  have h0U := zero_mem_saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG
  refine ⟨hs.of_subset isScDomain_linFamU hsub, V, hV, h0V, ?_⟩
  exact hconj.of_subset (relOpen_of_isOpen (isOpen_linFamU.inter hV)) ⟨hsub h0U, h0V⟩
    (relOpen_of_isOpen (isOpen_linFamU.inter hV)) (fun x hx => ⟨hsub hx.1, hx.2⟩) ⟨h0U, h0V⟩

include hχc in
/-- **The nonlinear Cauchy–Riemann section is an sc-Fredholm germ at `(0, 0)`** (Definition 3.1.11
with the 2021 filling): `f̃` fills the section, and `f̃ − f̃(0)` is conjugated near `0` to a basic
germ. -/
theorem saNlSec_isScFredholmGerm2021_zero :
    (BB).IsScFredholmGerm2021 (saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG)
      (saO0 JJ hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have h0O : (0 : (linFamDom SE) 0) ∈ r (CC).R '' (CC).U :=
    zero_mem_saO JJ hsm G δ h0 hmono hA hδ hδ0 hG
  exact isScFredholmGerm2021_of_prop_4_8 (isChart_saChart JJ hsm G δ h0 hmono hA hδ hδ0 hG)
    (saO0_mem_smoothSet JJ hsm G δ h0 hmono hA hδ hδ0 hG) (mem_univ _) rfl
    (zero_mem_saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG)
    ((saNl_isFilledVersion N hsm G δ h0 hmono hA hδ hδ0 hG).isFilling2021 h0O)
    (memoir_proposition_4_8_saNl N hsm G δ h0 hmono hA hδ hδ0 hG hχc)

/-! ## 5. The index -/

include hχc in
/-- **The index of the filled linearization at every smooth point of `U`**: `dim E + 2`. -/
theorem saNl_index {x : (linFamDom SE) 1} (hx : x ∈ (linFamDom SE).lvlSet UU 1)
    (hs : x ∈ (linFamDom SE).smoothLvl 1) :
    ∃ hf : IsScSmooth UU (FN), IsScFredholm (derivOpAt hf hx hs) ∧
      scIndex (derivOpAt hf hx hs) = Module.finrank ℝ E + 2 := by
  have hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0 := fun y hy => hχc y (subset_closure hy)
  have hf := N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG
  have hsub := saBU_subset_glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG
  refine ⟨hf.of_subset isScDomain_linFamU hsub, ?_⟩
  rw [derivOpAt_eq_of_subset isScDomain_linFamU hsub hf]
  exact N.memoir_proposition_4_23_1_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ
    ((linFamDom SE).lvlSet_mono hsub 1 hx) hs

include hχc in
/-- **The index at `(0, 0)`**: `Df̃(0)` on `U` is sc-Fredholm of index `dim E + 2`, and
`Dr(0) = 1`, `ρ(0) = 1`, so `Df̃(0)` is the linearization `T₀O → K₀` of the section. -/
theorem saNlSec_index_zero :
    ∃ hf : IsScSmooth UU (FN),
      IsScFredholm (derivOpAt hf (zero_mem_lvlSet_saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG)
        (zero_mem_smoothLvl JJ hsm G δ h0 hmono hA hδ hδ0 hG)) ∧
      scIndex (derivOpAt hf (zero_mem_lvlSet_saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG)
        (zero_mem_smoothLvl JJ hsm G δ h0 hmono hA hδ hδ0 hG)) = Module.finrank ℝ E + 2 ∧
      scDeriv UU (r (CC).R) 0 = ContinuousLinearMap.id ℝ _ ∧
      ρCLM (CC).isRetraction (zero_mem_saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG) =
        ContinuousLinearMap.id ℝ (SF 0) := by
  obtain ⟨hf, h1, h2⟩ := saNl_index N hsm G δ h0 hmono hA hδ hδ0 hG hχc
    (zero_mem_lvlSet_saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG)
    (zero_mem_smoothLvl JJ hsm G δ h0 hmono hA hδ hδ0 hG)
  exact ⟨hf, h1, h2, saBU_scDeriv_r JJ hsm G δ h0 hmono hA hδ hδ0 hG,
    saR_ρCLM_zero JJ hsm G δ h0 hmono hA hδ hδ0 hG⟩

/-! ## 6. The sc-Fredholm property, reduced to the points other than `(0, 0)` -/

include hχc in
/-- **The sc-Fredholm property of the nonlinear section, reduced to the smooth points `x ≠ 0`**
(Definition 3.1.16): the section is sc-smooth, regularizing and an sc-Fredholm germ at `0`. -/
theorem saNlSec_isScFredholmSection2021_iff :
    (BB).IsScFredholmSection2021 (saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG) ↔
      ∀ x ∈ (saBase JJ hsm G δ h0 hmono hA hδ hδ0 hG).smoothSet,
        x ≠ saO0 JJ hsm G δ h0 hmono hA hδ hδ0 hG →
          (BB).IsScFredholmGerm2021 (saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG) x := by
  refine ⟨fun h x hx _ => h.germ x hx, fun h => ⟨saNlSec_isScSmoothSection N hsm G δ h0 hmono hA
    hδ hδ0 hG, fun m x hx hfx => saNlSec_regularizing N hsm G δ h0 hmono hA hδ hδ0 hG hχc m x hx
      hfx, fun x hx => ?_⟩⟩
  by_cases hx0 : x = saO0 JJ hsm G δ h0 hmono hA hδ hδ0 hG
  · subst hx0
    exact saNlSec_isScFredholmGerm2021_zero N hsm G δ h0 hmono hA hδ hδ0 hG hχc
  · exact h x hx hx0

end GWMemoir

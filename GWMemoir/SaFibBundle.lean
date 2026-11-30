import GWMemoir.SaFibProj
import GWMemoir.SaSpliceCore

/-!
# The strong bundle retract over `O`: fibres of class `(2, δ₀)` near the nodal constant map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorems 2.49 and
2.50, pp. 50–52) and §3.1 (the bundle `W → Z` near a nodal map, pp. 66–67), with the strong
bundle retractions of Definition 2.6.1 of the book (preprint 2.47), at the constant map `u ≡ q`
from two spheres joined at a node (`twoSpheres`).

On `U = {|a| < a₂} ⊂ ℂ ⊕ H^{3,δ₀}_c` (`saBU`, `a₂ = min(a₁, a₀)`) and the fibre `fibScN` of the
forms of class `(2+m, δ_m)`,

  `R((a, v), ξ) = ((a, π_a v), ρ_a ξ)`   (`saR`),

with `π_a` the splicing of `GWMemoir.SaSpliceCore` (Theorem 2.49 on the sections) and `ρ_a` the
splicing of `GWMemoir.SaFibProj` (Theorem 2.50 on the forms), both with the cut-off `stdCutoff`.

* `saFProj_isScSmooth_one`: `(a, ξ) ↦ ρ_a ξ` is also sc-smooth on `ℂ ⊕ F¹` (Proposition 1.2.2 of
  the book, `IsScSmooth.shift`, and `ℂ ⊕ F¹ = (ℂ ⊕ F)¹`);
* **`saR_isStrongBundleRetraction`**: `R` is a strong bundle retraction on `U ◁ fibScN`: it
  covers the retraction `r(a, v) = (a, π_a v)`, is linear on the fibres, keeps the double
  filtration, is sc-smooth on `U ⊕ F` and on `U ⊕ F¹`, and `R ∘ R = R`;
* **`saK_isStrongBundleRetract`**: `K = R(U ◁ F)` is a local strong bundle retract over the
  base `O = r(U)` (`saO`, the splicing core of Theorem 2.49 over `{|a| < a₂}`);
* `mem_saK_iff`, `mem_saK_iff_of_ne`: `((a, v), ξ) ∈ K` iff `|a| < a₂`, `π_a v = v` and
  `ρ_a ξ = ξ`; for `a ≠ 0`, iff `π_a` is the identity on the node pairs of `v` (`SaK`) and `π̂_a`
  on the node pairs of `ξ`;
* `zero_mem_saK`: over the nodal parameter `a = 0` the fibre of `K` is all of `fibScN`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist stdCutoff isCutoff_stdCutoff)

section Bundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PI" => saProj J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "RHO" => saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. `ρ` on `ℂ ⊕ F¹` -/

/-- **`(a, ξ) ↦ ρ_a ξ` is sc-smooth on `{|a| < a₀} ⊂ ℂ ⊕ F¹`**, on level `1` of the fibre. -/
theorem saFProj_isScSmooth_one :
    IsScSmooth (E := (ScBanach.const ℂ).prod (SF).shift) (F := (SF).shift)
      {p | ‖p.1‖ < glA0 hG} fun p => RHO 1 p.1 p.2 := by
  have h := (saFProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG).shift isScDomain_linFamU
  have hdom : IsScDomain (linFamDom (SF).shift) (linFamU (SF).shift (glA0 hG)) :=
    isScDomain_linFamU
  refine h.congr hdom fun p _ => ?_
  apply levelMap_eq_of_toBase_eq
  exact toBase_saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 1 p.1 p.2

/-! ## 2. The parameter disk and the base retraction -/

/-- `a₂ = min(a₁, a₀)`: both splicings are defined for `|a| < a₂`. -/
def saA2 : ℝ := min (saA1 hG) (glA0 hG)

lemma saA2_pos : 0 < saA2 hG := lt_min (saA1_pos hG) (glA0_pos hG)

lemma saA2_le_a1 : saA2 hG ≤ saA1 hG := min_le_left _ _

lemma saA2_le_a0 : saA2 hG ≤ glA0 hG := min_le_right _ _

/-- The base domain `U = {|a| < a₂} ⊂ ℂ ⊕ H^{3,δ₀}_c`. -/
abbrev saBU : Set ((linFamDom SE) 0) := linFamU SE (saA2 hG)

lemma saBU_relOpen :
    IsRelOpenInQuadrant (linFamDom SE) univ (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  ⟨isPartialQuadrant_univ _, saBU J hsm G δ h0 hmono hA hδ hδ0 hG,
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const, (inter_univ _).symm⟩

/-- The base retraction `r(a, v) = (a, π_a v)`. -/
def saRb (p : (linFamDom SE) 0) : (linFamDom SE) 0 := (p.1, PI p.1 p.2)

lemma saRb_isScSmooth :
    IsScSmooth (linFamU SE (saA1 hG)) (saRb J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have hU : IsScDomain (linFamDom SE) (linFamU SE (saA1 hG)) := isScDomain_linFamU
  exact (((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU).scPair hU
    (saProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)

/-- The forgetful sc-operator `((a, v), ξ) ↦ (a, ξ)`. -/
def saForget (X : ScBanach) : ScOperator ((linFamDom SE).prod X) (linFamDom X) where
  lvl _ := ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)
  incl_comm _ _ := rfl

/-! ## 3. The strong bundle retraction -/

/-- **The strong bundle retraction** `R((a, v), ξ) = ((a, π_a v), ρ_a ξ)` of `U ◁ fibScN`. -/
def saR (p : (linFamDom SE) 0 × SF 0) : (linFamDom SE) 0 × SF 0 :=
  (saRb J hsm G δ h0 hmono hA hδ hδ0 hG p.1, RHO 0 p.1.1 p.2)

lemma saR_apply (p : (linFamDom SE) 0 × SF 0) :
    saR J hsm G δ h0 hmono hA hδ hδ0 hG p = ((p.1.1, PI p.1.1 p.1.2), RHO 0 p.1.1 p.2) := rfl

/-- **`R` is a strong bundle retraction** on `U ◁ fibScN` (Definition 2.6.1 of the book). -/
theorem saR_isStrongBundleRetraction :
    IsStrongBundleRetraction (E := linFamDom SE) (F := SF)
      (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (saR J hsm G δ h0 hmono hA hδ hδ0 hG) where
  mapsTo p hp := ⟨hp.1, mem_univ _⟩
  fst_independent _ _ _ _ := rfl
  fiber_linear u _ := ⟨fun h h' => map_add (RHO 0 u.1) h h', fun c h => map_smul (RHO 0 u.1) c h⟩
  preserves_filtration m k _ u hu hum h hh := by
    obtain ⟨u', rfl⟩ := hum
    obtain ⟨h', rfl⟩ := hh
    have h1 : IsSc0 (linFamDom SE) (linFamDom SE) (linFamU SE (saA1 hG))
        (saRb J hsm G δ h0 hmono hA hδ hδ0 hG) := saRb_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG 0
    refine ⟨h1.mem_range m u' (lt_of_lt_of_le hu (saA2_le_a1 hG)), ?_⟩
    exact ⟨RHO k ((linFamDom SE).toBase m u').1 h',
      toBase_saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG k _ h'⟩
  isScSmooth_zero := by
    have hUF := ((saBU_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG).prod_univ SF).isScDomain
    have hV : IsScDomain (linFamDom SE) (linFamU SE (saA1 hG)) := isScDomain_linFamU
    have hW : IsScDomain (linFamDom SF) (linFamU SF (glA0 hG)) := isScDomain_linFamU
    have c1 := IsScSmooth.comp hUF hV (saRb_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
      (((linFamDom SE).prodFstOp SF).isScSmooth hUF)
      fun p hp => show ‖p.1.1‖ < saA1 hG from lt_of_lt_of_le hp.1 (saA2_le_a1 hG)
    have c2 := IsScSmooth.comp hUF hW (saFProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
      ((saForget J hsm G δ h0 hmono hA hδ hδ0 hG SF).isScSmooth hUF)
      fun p hp => show ‖p.1.1‖ < glA0 hG from lt_of_lt_of_le hp.1 (saA2_le_a0 hG)
    exact (c1.scPair hUF c2).congr hUF fun _ _ => rfl
  isScSmooth_one := by
    have hUF := ((saBU_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG).prod_univ (SF).shift).isScDomain
    have hV : IsScDomain (linFamDom SE) (linFamU SE (saA1 hG)) := isScDomain_linFamU
    have hW : IsScDomain (linFamDom (SF).shift) (linFamU (SF).shift (glA0 hG)) :=
      isScDomain_linFamU
    have c1 := IsScSmooth.comp hUF hV (saRb_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
      (((linFamDom SE).prodFstOp (SF).shift).isScSmooth hUF)
      fun p hp => show ‖p.1.1‖ < saA1 hG from lt_of_lt_of_le hp.1 (saA2_le_a1 hG)
    have c2 := IsScSmooth.comp hUF hW (saFProj_isScSmooth_one J hsm G δ h0 hmono hA hδ hδ0 hG)
      ((saForget J hsm G δ h0 hmono hA hδ hδ0 hG (SF).shift).isScSmooth hUF)
      fun p hp => show ‖p.1.1‖ < glA0 hG from lt_of_lt_of_le hp.1 (saA2_le_a0 hG)
    have c3 := c1.scPair hUF c2
    refine IsScSmooth.congr hUF ?_ c3
    intro p _
    refine Prod.ext rfl ?_
    change RHO 1 p.1.1 p.2 = Function.invFun ((SF).toBase 1) (RHO 0 p.1.1 ((SF).toBase 1 p.2))
    rw [← toBase_saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 1,
      Function.leftInverse_invFun ((SF).toBase_injective 1)]
  idem p hp := by
    have hpi := congrArg (fun L => L p.1.2)
      (saProj_idem J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
        (lt_of_lt_of_le hp.1 (saA2_le_a1 hG)))
    exact Prod.ext (Prod.ext rfl hpi) (saFLvl_idem J hsm G δ h0 hmono hA hδ hδ0 hG 0 _ _)

/-! ## 4. The strong bundle retract `K` over `O` -/

/-- **`K = R(U ◁ fibScN)`**, the strong bundle retract. -/
def saK : Set ((linFamDom SE) 0 × SF 0) :=
  saR J hsm G δ h0 hmono hA hδ hδ0 hG '' (saBU J hsm G δ h0 hmono hA hδ hδ0 hG ×ˢ univ)

/-- **`K` is a local strong bundle retract** (Definition 2.6.2 of the book) in
`(ℂ ⊕ H^{3,δ₀}_c) ◁ fibScN`. -/
theorem saK_isStrongBundleRetract :
    IsStrongBundleRetract (E := linFamDom SE) (F := SF) univ
      (saK J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  ⟨_, _, saBU_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG,
    saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG, rfl⟩

/-- The base retraction `r` of `R`, an sc-smooth retraction of `U`. -/
def saRet : ScRetraction (linFamDom SE) univ :=
  (saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG).baseRetraction
    (saBU_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- **The base `O = r(U)`**: the splicing core of Theorem 2.49 over `{|a| < a₂}`. -/
def saO : Set ((linFamDom SE) 0) := (saRet J hsm G δ h0 hmono hA hδ hδ0 hG).retract

lemma saO_isScRetract : IsScRetract (linFamDom SE) univ (saO J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  (saRet J hsm G δ h0 hmono hA hδ hδ0 hG).isScRetract

lemma mem_saO_iff (x : (linFamDom SE) 0) :
    x ∈ saO J hsm G δ h0 hmono hA hδ hδ0 hG ↔ ‖x.1‖ < saA2 hG ∧ PI x.1 x.2 = x.2 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hy, ?_⟩
    exact congrArg (fun L => L y.2)
      (saProj_idem J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
        (lt_of_lt_of_le hy (saA2_le_a1 hG)))
  · rintro ⟨h1, h2⟩
    exact ⟨x, h1, Prod.ext rfl h2⟩

/-- **The points of `K`**: `|a| < a₂`, `π_a v = v` and `ρ_a ξ = ξ`. -/
theorem mem_saK_iff (p : (linFamDom SE) 0 × SF 0) :
    p ∈ saK J hsm G δ h0 hmono hA hδ hδ0 hG ↔
      ‖p.1.1‖ < saA2 hG ∧ PI p.1.1 p.1.2 = p.1.2 ∧ RHO 0 p.1.1 p.2 = p.2 := by
  rw [saK, (saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG).mem_image_iff
    (saBU_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG)]
  change p.1 ∈ saO J hsm G δ h0 hmono hA hδ hδ0 hG ∧ _ ↔ _
  rw [mem_saO_iff, and_assoc]
  rfl

/-- **The points of `K` over `0 < |a| < a₂`**: `π_a` is the identity on every node pair of the
section (`SaK`), and `π̂_a` on every node pair of the form (`(a, P_k ξ) ∈ K^Ŝ`). -/
theorem mem_saK_iff_of_ne {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < saA2 hG) (v : SE 0) (ξ : SF 0) :
    ((a, v), ξ) ∈ saK J hsm G δ h0 hmono hA hδ hδ0 hG ↔
      SaK A δ h0 hmono isCutoff_stdCutoff a v.1 ∧
        ∀ k, (a, glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ) ∈
          Neck.spl249_hatCore δ h0 hmono isCutoff_stdCutoff := by
  rw [mem_saK_iff]
  change ‖a‖ < saA2 hG ∧ PI a v = v ∧ RHO 0 a ξ = ξ ↔ _
  rw [saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff ha
      (lt_of_lt_of_le h (saA2_le_a1 hG)),
    saFLvl_eq_self_iff_core J hsm G δ h0 hmono hA hδ hδ0 hG ⟨ha, lt_of_lt_of_le h (saA2_le_a0 hG)⟩]
  exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩

/-- **Over the nodal parameter the fibre is everything**: `((0, v), ξ) ∈ K` for every section
`v` of class `(3, δ₀)` and every form `ξ` of class `(2, δ₀)`. -/
theorem zero_mem_saK (v : SE 0) (ξ : SF 0) :
    (((0 : ℂ), v), ξ) ∈ saK J hsm G δ h0 hmono hA hδ hδ0 hG := by
  rw [mem_saK_iff]
  exact ⟨by simpa using saA2_pos hG, saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG _ v,
    saFLvl_zero J hsm G δ h0 hmono hA hδ hδ0 hG 0 ξ⟩

end Bundle

end GWMemoir

import GWMemoir.SaFibBundle
import GWMemoir.GlueThetaSmooth

/-!
# The Cauchy–Riemann section over `O` and Propositions 4.7, 4.23, 4.25 on its base

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1 (the filled section,
pp. 102–106) and §4.3 (Propositions 4.23 and 4.25, pp. 118–121), with the sections of strong
bundle retracts of Definition 2.6.3 of the book (preprint 2.49), at the constant map `u ≡ q` from
two spheres joined at a node (`twoSpheres`).

The strong bundle retract `K → O` of `GWMemoir.SaFibBundle` lies over
`U = {|a| < a₂} ⊂ ℂ ⊕ H^{3,δ₀}_c`.  The filled section `fGlue` of `GWMemoir.GlueProp423`
(`(a, η) ↦ T_a η`, the linearized Cauchy–Riemann operator at the glued map, `D` at `a = 0`) is
defined on `{|a| < a₀} ⊇ U`.

* `saDbar`: the section `x ↦ (x, ρ_a(fGlue x))` of `K → O`, the Cauchy–Riemann section read in
  the fibre `ρ_a(fibScN)` over `x = (a, v)`; it maps `O` into `K` (`saDbar_mapsTo`) for every
  `x`, and it is an **sc-smooth section of `K → O`** (`saDbar_isScSmoothSection`) given
  `GlueKScSmooth`;
* `saDbar_eq_of_rho`: on the points of `O` where `ρ_a(fGlue x) = fGlue x`, the section is
  `(x, fGlue x)`;
* restriction to smaller domains: `Prop_4_7.of_subset`, `Prop_4_23.of_subset`,
  `Prop_4_25.of_subset` (the linearizations on `U' ⊆ U` agree with those on `U`,
  `scDeriv_eqOn_of_subset`);
* **`memoir_propositions_saBU`**: Propositions 4.7, 4.25 and (with `GlueCompactZero`) 4.23 for
  `fGlue` on the base domain `U` of the strong bundle retraction, from `GlueKScSmooth`.

`GlueKScSmooth` (the sc-smoothness of the `β_a'` terms `K_a` in `(a, η)`) and `GlueCompactZero`
(bullet (3) of Proposition 4.23 at `a = 0`) are the named propositions of
`GWMemoir.GlueProp423`; they are not proved here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist stdCutoff isCutoff_stdCutoff)

/-! ## 1. The propositions on smaller domains -/

section Restrict

variable {E F : ScBanach} {U U' : Set (E 0)} {f : E 0 → F 0} {A H : Submodule ℝ (E 0)}

lemma isScOperator_toScOperator_congr {T₀ T₁ : E 0 →L[ℝ] F 0} (h₀ : IsScOperator T₀)
    (h₁ : IsScOperator T₁) (e : T₀ = T₁) : h₀.toScOperator = h₁.toScOperator := by
  subst e; rfl

/-- On `U' ⊆ U` the linearizations agree. -/
lemma scDeriv_eqOn_of_subset (hU' : IsScDomain E U') (hsub : U' ⊆ U) (hf : IsSc1 U f) :
    EqOn (scDeriv U' f) (scDeriv U f) (E.lvlSet U' 1) :=
  IsSc1.scDeriv_eqOn (hf.isSc1With_scDeriv.of_subset hsub) (hU'.uniqueDiffWithinAt 1)

open scoped Classical in
lemma levelDeriv_congr {D D' : E 1 → E 0 →L[ℝ] F 0} {m : ℕ} {x : E (m + 1)}
    (h : D (E.shift.toBase m x) = D' (E.shift.toBase m x)) :
    levelDeriv D m x = levelDeriv D' m x := by
  have key : ∀ D₁ : E 1 → E 0 →L[ℝ] F 0, levelDeriv D₁ m x =
      (fun T : E 0 →L[ℝ] F 0 => if h : ∃ T' : E m →L[ℝ] F m,
        ∀ v, F.toBase m (T' v) = T (E.toBase m v) then h.choose else 0)
        (D₁ (E.shift.toBase m x)) := fun _ => rfl
  rw [key D, key D', h]

lemma levelDeriv_eq_of_subset (hU' : IsScDomain E U') (hsub : U' ⊆ U) (hf : IsSc1 U f)
    {m : ℕ} {x : E (m + 1)} (hx : x ∈ E.lvlSet U' (m + 1)) :
    levelDeriv (scDeriv U' f) m x = levelDeriv (scDeriv U f) m x := by
  refine levelDeriv_congr (scDeriv_eqOn_of_subset hU' hsub hf ?_)
  change E.toBase 1 (E.shift.toBase m x) ∈ U'
  rw [← E.shift_toBase]; exact hx

lemma derivOpAt_eq_of_subset (hU' : IsScDomain E U') (hsub : U' ⊆ U) (hf : IsScSmooth U f)
    {x : E 1} (hx : x ∈ E.lvlSet U' 1) (hs : x ∈ E.smoothLvl 1) :
    derivOpAt (hf.of_subset hU' hsub) hx hs = derivOpAt hf (E.lvlSet_mono hsub 1 hx) hs :=
  isScOperator_toScOperator_congr _ _ (scDeriv_eqOn_of_subset hU' hsub hf.isSc1 hx)

theorem Prop_4_7.of_subset (hU' : IsScDomain E U') (hsub : U' ⊆ U) (h : Prop_4_7 U f) :
    Prop_4_7 U' f :=
  ⟨h.1.of_subset hU' hsub, fun m x hx hfx => h.2 m x (E.lvlSet_mono hsub m hx) hfx⟩

theorem Prop_4_25.of_subset (hU' : IsScDomain E U') (hsub : U' ⊆ U) (hf : IsSc1 U f)
    (h : Prop_4_25 U f A H) : Prop_4_25 U' f A H := by
  intro m lam hlam
  obtain ⟨r, hr, hb⟩ := h m lam hlam
  refine ⟨r, hr, fun a hA ha hU η hη hη' haη k hk => ?_⟩
  rw [levelDeriv_eq_of_subset hU' hsub hf hU, levelDeriv_eq_of_subset hU' hsub hf haη]
  exact hb a hA ha (E.lvlSet_mono hsub _ hU) η hη hη' (E.lvlSet_mono hsub _ haη) k hk

theorem Prop_4_23.of_subset (hU' : IsScDomain E U') (hsub : U' ⊆ U) (hf : IsScSmooth U f)
    (h : Prop_4_23 U f A H hf) : Prop_4_23 U' f A H (hf.of_subset hU' hsub) := by
  obtain ⟨⟨h1, h1'⟩, h2, h3⟩ := h
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩, fun m => ?_, ?_⟩
  · rw [derivOpAt_eq_of_subset hU' hsub hf hx hs]; exact h1 x _ hs
  · rw [derivOpAt_eq_of_subset hU' hsub hf hx hs, derivOpAt_eq_of_subset hU' hsub hf hx' hs']
    exact h1' x _ hs x' _ hs'
  · obtain ⟨r, hr, hc⟩ := h2 m
    exact ⟨r, hr, fun a hA ha => (hc a hA ha).mono fun η hη => E.lvlSet_mono hsub m hη⟩
  · intro K hK hKH hKs m p p₀ hh y z hp hp₀ hlim hH hM hD hy hz
    refine h3 K hK hKH hKs m p p₀ hh y z (fun j => ⟨(hp j).1, E.lvlSet_mono hsub _ (hp j).2⟩)
      (hsub hp₀) hlim hH hM (fun j => ?_) hy hz
    rw [← levelDeriv_eq_of_subset hU' hsub hf.isSc1 (hp j).2]
    exact hD j

end Restrict

/-! ## 2. The Cauchy–Riemann section over `O` -/

section Section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "RHO" => saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FG" => fGlue J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The Cauchy–Riemann section over `O`**: `x = (a, v) ↦ (x, ρ_a(fGlue x))`. -/
def saDbar (x : (linFamDom SE) 0) : (linFamDom SE) 0 × SF 0 := (x, RHO 0 x.1 (FG x))

/-- The section takes values in `K` over every point of `O`. -/
theorem saDbar_mapsTo :
    MapsTo (saDbar J hsm G δ h0 hmono hA hδ hδ0 hG) (saO J hsm G δ h0 hmono hA hδ hδ0 hG)
      (saK J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  intro x hx
  rw [mem_saO_iff] at hx
  rw [mem_saK_iff]
  exact ⟨hx.1, hx.2, saFLvl_idem J hsm G δ h0 hmono hA hδ hδ0 hG 0 _ _⟩

/-- Where `ρ_a` is the identity on the filled section, the section over `O` is the filled
section. -/
lemma saDbar_eq_of_rho {x : (linFamDom SE) 0} (h : RHO 0 x.1 (FG x) = FG x) :
    saDbar J hsm G δ h0 hmono hA hδ hδ0 hG x = (x, FG x) := by
  rw [saDbar, h]

/-- **The Cauchy–Riemann section is an sc-smooth section of `K → O`** (Definition 2.6.3 of the
book), given `GlueKScSmooth`. -/
theorem saDbar_isScSmoothSection (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) :
    IsScSmoothSection (E := linFamDom SE) (F := SF) univ (saO J hsm G δ h0 hmono hA hδ hδ0 hG)
      (saK J hsm G δ h0 hmono hA hδ hδ0 hG) (saDbar J hsm G δ h0 hmono hA hδ hδ0 hG) where
  fst_eq _ _ := rfl
  isScSmooth := by
    refine (isScSmoothRetractMap_iff_exists (saO_isScRetract J hsm G δ h0 hmono hA hδ hδ0 hG)).2
      ⟨saDbar_mapsTo J hsm G δ h0 hmono hA hδ hδ0 hG, saRet J hsm G δ h0 hmono hA hδ hδ0 hG, rfl,
        ?_⟩
    have hU : IsScDomain (linFamDom SE) (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) :=
      isScDomain_linFamU
    have hV : IsScDomain (linFamDom SE) (linFamU SE (saA1 hG)) := isScDomain_linFamU
    have hW : IsScDomain (linFamDom SE) (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) :=
      isScDomain_linFamU
    have hX : IsScDomain (linFamDom SF) (linFamU SF (glA0 hG)) := isScDomain_linFamU
    have hr : IsScSmooth (saBU J hsm G δ h0 hmono hA hδ hδ0 hG)
        (saRb J hsm G δ h0 hmono hA hδ hδ0 hG) :=
      (saRb_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG).of_subset hU
        fun p hp => lt_of_lt_of_le hp (saA2_le_a1 hG)
    have hfg := IsScSmooth.comp hU hW (isScSmooth_fGlue_K J hsm G δ h0 hmono hA hδ hδ0 hG hK) hr
      fun p hp => show ‖p.1‖ < glA0 hG from lt_of_lt_of_le hp (saA2_le_a0 hG)
    have hfst : IsScSmooth (saBU J hsm G δ h0 hmono hA hδ hδ0 hG)
        fun p : (linFamDom SE) 0 => p.1 := ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
    have hpair := hfst.scPair hU hfg
    have hrho := IsScSmooth.comp hU hX (saFProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) hpair
      fun p hp => show ‖p.1‖ < glA0 hG from lt_of_lt_of_le hp (saA2_le_a0 hG)
    exact (hr.scPair hU hrho).congr hU fun _ _ => rfl

/-! ## 3. Propositions 4.7, 4.23, 4.25 on the base of the strong bundle retraction -/

lemma saBU_subset_glueU :
    saBU J hsm G δ h0 hmono hA hδ hδ0 hG ⊆ glueU J hsm G δ h0 hmono hA hδ hδ0 hG :=
  fun _ hp => lt_of_lt_of_le hp (saA2_le_a0 hG)

/-- **Propositions 4.7, 4.25 and 4.23 for the filled section on the base `U` of the strong bundle
retraction `R`** (`A = ℂ × 0`, `H = 0 × H^{3,δ₀}_c`), from `GlueKScSmooth` and, for 4.23,
`GlueCompactZero`; together with the strong bundle retract `K → O` over `U` and the
sc-smooth Cauchy–Riemann section of `K → O`. -/
theorem memoir_propositions_saBU (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) :
    IsStrongBundleRetraction (E := linFamDom SE) (F := SF)
      (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (saR J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
    IsScSmoothSection (E := linFamDom SE) (F := SF) univ (saO J hsm G δ h0 hmono hA hδ hδ0 hG)
      (saK J hsm G δ h0 hmono hA hδ hδ0 hG) (saDbar J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
    ∃ hf : IsScSmooth (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (FG),
      Prop_4_7 (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (FG) ∧
      Prop_4_25 (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (FG) (linFamA SE) (linFamH SE) ∧
      (GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG →
        Prop_4_23 (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (FG) (linFamA SE) (linFamH SE) hf) := by
  have hU : IsScDomain (linFamDom SE) (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) :=
    isScDomain_linFamU
  have hsub := saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG
  have hf := isScSmooth_fGlue_K J hsm G δ h0 hmono hA hδ hδ0 hG hK
  refine ⟨saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG,
    saDbar_isScSmoothSection J hsm G δ h0 hmono hA hδ hδ0 hG hK, hf.of_subset hU hsub,
    (memoir_proposition_4_7_glue_K J hsm G δ h0 hmono hA hδ hδ0 hG hK).of_subset hU hsub,
    (memoir_proposition_4_25_glue_K J hsm G δ h0 hmono hA hδ hδ0 hG hK).of_subset hU hsub
      hf.isSc1, fun hZ => ?_⟩
  exact (memoir_proposition_4_23_glue_K J hsm G δ h0 hmono hA hδ hδ0 hG hK hZ).of_subset hU hsub hf

end Section

end GWMemoir

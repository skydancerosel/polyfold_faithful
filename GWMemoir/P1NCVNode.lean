import GWMemoir.P1NCVSig

/-!
# The operator along the nodal centre on level `0`: the solution near the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 1.12 (p. 9), for genus `0`, three marked points, `Q = ℙ¹ = S²`,
`J = jStd`, for the operator `D' = p1ncoD : E_{u₀} → F_{u₀}` along the centre `u₀ = p1NFold`
(`GWMemoir.P1NCOOp`).

Let `χ₄ = p1ncsChi4` (height transition in `[21/25, 43/50]`) and `χ₃ = p1ncsChi3`
(`[19/25, 39/50]`).  For a form `y ∈ F_{u₀}` representing `ξ`:

* `Θ⁻ y = χ₄ Γ⁻¹ ξ` lies in the fibre at the constant map `e₂`, and the operator `D` of the
  constant map is onto on level `0` (`GWMemoir.crLvN_zero_surjective`): `D e = Θ⁻ y` for a section
  `ζ` along `e₂` with blocks `e`;
* `v₂ = χ₃ Γ ζ` lies in `H^{3,δ₀}_c(u₀*TS²)`, and at the points of height `≥ 43/50` (the necks,
  the ghost sphere, and a neighbourhood of the node on the main sphere), where `χ₃ = χ₄ = 1`
  near the point, `∂̄ v₂ = Γ ∂̄ ζ` and `χ₃ Γ (χ₄ Γ⁻¹ ξ) = ξ`.

Hence `y − p1nclOp v₂` represents a form vanishing above the height `43/50`: the solution near
the node reduces ontoness of `D'` to the forms supported on the main sphere below the height
`43/50`, where `u₀` is the identity of `S²`.

## Main results

* `p1ncvForm_up_inl`: on the main sphere in the chart at `e₂`, near points where a function
  `χ` is `1`, `p1ncoForm η = χ Γ ∘ ½ (dζ + J₀ dζ j)` with `ζ = χ Γ⁻¹ η`;
* `p1ncvForm_high`: `p1ncoForm (χ₃ Γ ζ) = χ₃ Γ ∘ ½ (dζ + J₀ dζ j)` above the height `43/50`;
* **`p1ncv_node`**: for every `y ∈ F_{u₀}` on level `0` there is `v₂ ∈ H^{3,δ₀}_c(u₀*TS²)` such
  that `y − p1nclOp v₂` represents a form vanishing above the height `43/50`;
* `P1NCVMain`: every form of `F_{u₀}` on level `0` vanishing above the height `43/50` is
  `p1nclOp v` for some `v ∈ H^{3,δ₀}_c(u₀*TS²)`;
* **`p1ncv_onto_iff_main`**: `Surjective (D' 0) ↔ P1NCVMain`;
* **`p1ncv_onto_of_main`**: under `GWMemoir.P1NCRRemainders`, `P1NCVMain` gives ontoness of `D'`
  on every level and the sc-Fredholm property of index `4`;
* `p1ncv_main_witness`: for the atlas of `GWMemoir.p1ncb_exists_chart` the setting is not empty,
  and `P1NCVMain` holds for the forms `p1nclOp v` with `v` the blocks of a section of
  `E_{u₀}` (in particular `P1NCVMain` is equivalent to the ontoness of `D'` on level `0`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The form near the node -/

/-- At a point of the main sphere in the chart at `e₂` near which `χ = 1`, the form is
`χ Γ ∘ ½ (dζ + J₀ dζ j)`, `ζ = χ Γ⁻¹ η` (for every function `χ`). -/
lemma p1ncvForm_up_inl (χ : twoSpheres.S → ℝ) (η : Section E2 twoSpheres) {y : S2}
    (hsrc : y ∈ (φp).source) (hχ : ∀ᶠ y' in 𝓝 y, χ (Sum.inl y') = 1) :
    p1ncoForm η (Sum.inl y) =
      p1ncgUp χ (projF p1ncJ0 (dForm (p1ndDown χ η))) (Sum.inl y : twoSpheres.S) := by
  set ζ := p1ndDown χ η with hζ
  set ξ := p1ncMain η with hξ
  set L := fderiv ℝ (s2C (pt 2) ξ) (φp y) with hL
  have hχ1 : χ (Sum.inl y) = 1 := hχ.self_of_nhds
  have hev : (ζ ∘ Sum.inl) =ᶠ[𝓝 y] s2C (pt 2) ξ ∘ φp := by
    filter_upwards [hχ, (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hsrc]
      with y' h1 h2
    change χ (Sum.inl y') • tangentCoordChange 𝓘(ℝ, E2) y' (pt 2 : S2) y' (η (Sum.inl y')) =
      s2C (pt 2) (p1ncMain η) (φp y')
    rw [h1, one_smul]
    simp only [s2C]
    rw [(φp).left_inv h2]
    rfl
  have hM : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (Sum.inl y : twoSpheres.S) =
      L.comp (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y) := by
    erw [mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M' := S2) ζ y]
    exact p1nco_mfderiv_chart hsrc hev
  have hM' : ∀ w, dForm ζ (Sum.inl y : twoSpheres.S) w =
      L (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) := by
    intro w
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (Sum.inl y : twoSpheres.S) w = _
    rw [hM]
    rfl
  have hch := p1ncoTwS_change ξ hsrc (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y)
  ext1 w
  have h2 : p1ncoTwS ξ y y w = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
      (p1ncoTwS ξ (pt 2) y (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w)) := by
    have h := congrArg (fun S : E2 →L[ℝ] E2 =>
      S (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w)) hch
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [s2_tcc_inv (pt 2) y hsrc] at h
    exact h
  have h3 : p1ncoTwS ξ (pt 2) y (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) =
      L (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) +
        p1ncJ0 (L (p1ncJ0 (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w))) := by
    unfold p1ncoTwS
    rw [p1ncJ0_eq]
    rfl
  change ((1 / 2 : ℝ) • p1ncoTwS ξ y y) w =
    χ (Sum.inl y) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
      ((1 / 2 : ℝ) • (dForm ζ (Sum.inl y : twoSpheres.S) w +
        p1ncJ0 (dForm ζ (Sum.inl y : twoSpheres.S) (jStdMap y w))))
  rw [hχ1, one_smul, hM', hM', p1k_tcc_j hsrc, p1ncJ0_eq, smul_apply, h2, h3, map_smul]

/-- `χ Γ⁻¹ (χ Γ ζ) = ζ` at a point where `χ = 1` and `u₀` lies in the chart at `e₂`. -/
lemma p1ncv_down_up {χ : twoSpheres.S → ℝ} (ζ : Section E2 twoSpheres) {x : twoSpheres.S}
    (h1 : χ x = 1) (h2 : p1NFold x ∈ (φp).source) : p1ndDown χ (p1ndUp χ ζ) x = ζ x := by
  change χ x • tangentCoordChange 𝓘(ℝ, E2) (p1NFold x) (pt 2 : S2) (p1NFold x)
    (χ x • p1NGam x (ζ x)) = ζ x
  rw [h1, one_smul, one_smul, p1NGam,
    tangentCoordChange_comp ⟨⟨h2, mem_extChartAt_source (p1NFold x)⟩, h2⟩,
    tangentCoordChange_self h2]

/-- `χ Γ (χ' Γ⁻¹ ξ) = ξ` at a point where `χ = χ' = 1` and `u₀` lies in the chart at `e₂`. -/
lemma p1ncv_up_down {χ χ' : twoSpheres.S → ℝ} (ξ : Form E2 twoSpheres) {x : twoSpheres.S}
    (h1 : χ x = 1) (h1' : χ' x = 1) (h2 : p1NFold x ∈ (φp).source) :
    p1ncgUp χ (p1ncgDown χ' ξ) x = ξ x := by
  ext1 w
  change χ x • p1NGam x (χ' x • tangentCoordChange 𝓘(ℝ, E2) (p1NFold x) (pt 2 : S2)
    (p1NFold x) (ξ x w)) = ξ x w
  rw [h1, h1', one_smul, one_smul, p1NGam,
    tangentCoordChange_comp ⟨⟨mem_extChartAt_source (p1NFold x), h2⟩,
      mem_extChartAt_source (p1NFold x)⟩,
    tangentCoordChange_self (mem_extChartAt_source _)]

/-- `χ Γ ∘ ½ (ζ + J₀ ζ j)` at a point only depends on `ζ` at that point. -/
lemma p1ncv_up_congr (χ : twoSpheres.S → ℝ) (J₀ : E2 →L[ℝ] E2) {ζ₁ ζ₂ : Form E2 twoSpheres}
    {x : twoSpheres.S} (h : ζ₁ x = ζ₂ x) :
    p1ncgUp χ (projF J₀ ζ₁) x = p1ncgUp χ (projF J₀ ζ₂) x := by
  ext1 w
  change χ x • p1NGam x ((1 / 2 : ℝ) • (ζ₁ x w + J₀ (ζ₁ x (twoSpheres.j.J x w)))) =
    χ x • p1NGam x ((1 / 2 : ℝ) • (ζ₂ x w + J₀ (ζ₂ x (twoSpheres.j.J x w))))
  rw [h]

/-- `½ (ζ + J₀ ζ j)` at a point only depends on `ζ` at that point. -/
lemma p1ncv_projF_congr (J₀ : E2 →L[ℝ] E2) {ζ₁ ζ₂ : Form E2 twoSpheres} {x : twoSpheres.S}
    (h : ζ₁ x = ζ₂ x) : projF J₀ ζ₁ x = projF J₀ ζ₂ x := by
  ext1 w
  change (1 / 2 : ℝ) • (ζ₁ x w + J₀ (ζ₁ x (twoSpheres.j.J x w))) =
    (1 / 2 : ℝ) • (ζ₂ x w + J₀ (ζ₂ x (twoSpheres.j.J x w)))
  rw [h]

/-- `χ₃ = 1` above the height `39/50`. -/
lemma p1ncv_chi3_one {x : twoSpheres.S} (hx : 39 / 50 < p1ndHt x) : p1ncsChi3 x = 1 :=
  p1ncsCut_one (by norm_num) hx.le

/-- `χ₄ = 1` above the height `43/50`. -/
lemma p1ncv_chi4_one {x : twoSpheres.S} (hx : 43 / 50 ≤ p1ndHt x) : p1ncsChi4 x = 1 :=
  p1ncsCut_one (by norm_num) hx

lemma p1ncv_high_open : IsOpen {x : twoSpheres.S | 39 / 50 < p1ndHt x} :=
  isOpen_lt continuous_const contMDiff_p1ndHt.continuous

/-- **The form of `χ₃ Γ ζ` above the height `43/50`** is `χ₃ Γ ∘ ½ (dζ + J₀ dζ j)`. -/
theorem p1ncvForm_high (ζ : Section E2 twoSpheres) {x : twoSpheres.S}
    (hx : 43 / 50 ≤ p1ndHt x) :
    p1ncoForm (p1ndUp p1ncsChi3 ζ) x =
      p1ncgUp p1ncsChi3 (projF p1ncJ0 (dForm ζ)) x := by
  have hx' : 39 / 50 < p1ndHt x := lt_of_lt_of_le (by norm_num) hx
  -- near `x` the section `χ₃ Γ⁻¹ (χ₃ Γ ζ)` is `ζ`
  have hev : p1ndDown p1ncsChi3 (p1ndUp p1ncsChi3 ζ) =ᶠ[𝓝 x] ζ := by
    filter_upwards [p1ncv_high_open.mem_nhds hx'] with x' hx''
    exact p1ncv_down_up ζ (p1ncv_chi3_one hx'') (p1ndHt_source (by
      have : (39 / 50 : ℝ) < p1ndHt x' := hx''
      linarith))
  have hd : dForm (p1ndDown p1ncsChi3 (p1ndUp p1ncsChi3 ζ)) x = dForm ζ x := hev.mfderiv_eq
  rcases x with y | y
  · have hsrc : y ∈ (φp).source := p1ndHt_source (x := Sum.inl y) (by linarith)
    have hχ : ∀ᶠ y' in 𝓝 y, p1ncsChi3 (Sum.inl y') = 1 := by
      have h := (continuous_inl.continuousAt (x := y)).preimage_mem_nhds
        (p1ncv_high_open.mem_nhds hx')
      filter_upwards [h] with y' hy'
      exact p1ncv_chi3_one hy'
    rw [p1ncvForm_up_inl p1ncsChi3 _ hsrc hχ]
    exact p1ncv_up_congr _ _ hd
  · have hχ1 : p1ncsChi3 (Sum.inr y) = 1 := p1ncv_chi3_one hx'
    have hev' : p1ndUp p1ncsChi3 ζ =ᶠ[𝓝 (Sum.inr y : twoSpheres.S)] ζ := by
      have ho : IsOpen (range (Sum.inr : S2 → S22)) := isOpen_range_inr
      filter_upwards [ho.mem_nhds ⟨y, rfl⟩] with x hx
      obtain ⟨y', rfl⟩ := hx
      change p1ncsChi3 (Sum.inr y') • p1NGam (Sum.inr y') (ζ (Sum.inr y')) = ζ (Sum.inr y')
      rw [p1ncv_chi3_one (x := Sum.inr y') (by change (39 / 50 : ℝ) < 1; norm_num), one_smul]
      exact p1NGam_of_eq (y := (Sum.inr y' : twoSpheres.S)) rfl _
    have hd' : dForm (p1ndUp p1ncsChi3 ζ) (Sum.inr y : twoSpheres.S) =
        dForm ζ (Sum.inr y : twoSpheres.S) := hev'.mfderiv_eq
    rw [p1ncoForm_inr]
    ext1 w
    change projF p1ncJ0 (dForm (p1ndUp p1ncsChi3 ζ)) (Sum.inr y : twoSpheres.S) w =
      p1ncsChi3 (Sum.inr y) • p1NGam (Sum.inr y)
        (projF p1ncJ0 (dForm ζ) (Sum.inr y : twoSpheres.S) w)
    rw [hχ1, one_smul, p1NGam_of_eq (y := (Sum.inr y : twoSpheres.S)) rfl]
    exact congrArg (fun L : E2 →L[ℝ] E2 => L w) (p1ncv_projF_congr p1ncJ0 hd')

/-! ## 2. The solution near the node -/

section Node

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (G : GlueDataN A) (hG : GlueCharts A)
  (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono
local notation "DU" => p1ncoD N hA δ h0 hmono hD hG hδ hδ0

include G hs0 in
/-- **The solution near the node**: for every `y ∈ F_{u₀}` on level `0` there is
`v ∈ H^{3,δ₀}_c(u₀*TS²)` (the blocks of `χ₃ Γ ζ`, `D ζ = χ₄ Γ⁻¹ y` for the operator `D` of the
constant map) such that `y − p1nclOp v` represents a form vanishing above the height `43/50`. -/
theorem p1ncv_node (y : FU 0) :
    ∃ v ∈ p1NFu hA δ h0 hmono, ∃ ξ : Form E2 twoSpheres,
      IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) ξ
        (@HSub.hSub (FB 0) (FB 0) (FB 0) _ y.1 (p1nclOp N hA δ h0 hmono 0 v)) ∧
      ∀ x, 43 / 50 ≤ p1ndHt x → ξ x = 0 := by
  have hχ4 : IsP1NDCut A p1ncsChi4 := p1ncrChi4_cut hA hs0
  have hχ3 : IsP1NDCut A p1ncsChi3 := p1ncsChi3_cut hA hs0
  have eJ : jStd.J (pt 2 : S2) = p1ncJ0 := ContinuousLinearMap.ext p1ncg_j_pt
  -- the form represented by `y`
  obtain ⟨ξ, -, hξ⟩ := (p1ncgFib_mem_iff hA δ h0 hmono 0 y.1).1 y.2
  -- `Θ⁻ y = χ₄ Γ⁻¹ ξ` in the fibre at the constant map
  set w := p1ncgThDown hχ4 δ h0 hmono p1ncsChi4_smooth 0 (y.1 : FB 0) with hw
  have hwm : w ∈ fibreSpace jStd A δ h0 hmono :=
    p1ncgThDown_mem hA hχ4 δ h0 hmono p1ncsChi4_smooth y.2
  have hwr : IsFormRep (A := A) (p1ncgDown p1ncsChi4 ξ) w :=
    p1ncgDown_isFormRep hχ4 hA δ h0 hmono p1ncsChi4_smooth hξ
  -- `D e = Θ⁻ y`
  obtain ⟨e, he⟩ := crLvN_zero_surjective jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ
    hδ0 hG ⟨w, hwm⟩
  have he' : linOpN twoSpheres_chartsOnto G δ h0 hmono (jStd.J (pt 2 : S2)) e.1 = w :=
    (linOpNL_zero jStd G δ h0 hmono e.1).symm.trans (congrArg Subtype.val he)
  have hem : e.1 ∈ sectionSpace A δ h0 hmono := e.2
  obtain ⟨ζ, hc, -, hr⟩ := (sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono).le hem
  have hDr : IsFormRep (A := A) (projF p1ncJ0 (dForm ζ)) w := by
    rw [← he', ← eJ]
    exact isFormRep_linOpN twoSpheres_chartsOnto (neckSmooth_of_isStdNeck hA) G hc hr _
  -- `v = χ₃ Γ ζ`
  set v := p1ndThUp hχ3 δ h0 hmono p1ncsChi3_smooth 0 e.1 with hv
  have hvm : v ∈ p1NFu hA δ h0 hmono := p1ndThUp_mem hA hχ3 δ h0 hmono p1ncsChi3_smooth hem
  have hvr := p1ndUp_isRep hχ3 hA δ h0 hmono p1ncsChi3_smooth hr
  have hvc := p1ndUp_cont p1ncsChi3_smooth.continuous hχ3 hc
  have hO := p1ncoForm_isFormRep N hA δ h0 hmono hvc hvr
  have hU1 := p1ncgUp_isFormRep hχ3 hA δ h0 hmono p1ncsChi3_smooth hwr
  have hU2 := p1ncgUp_isFormRep hχ3 hA δ h0 hmono p1ncsChi3_smooth hDr
  refine ⟨v, hvm, (ξ - p1ncgUp p1ncsChi3 (p1ncgDown p1ncsChi4 ξ)) +
    (p1ncgUp p1ncsChi3 (projF p1ncJ0 (dForm ζ)) - p1ncoForm (p1ndUp p1ncsChi3 ζ)), ?_, ?_⟩
  · have h := (hξ.sub hU1).add (hU2.sub hO)
    convert h using 1
    exact (sub_add_sub_cancel _ _ _).symm
  · intro x hx
    have hsrc : p1NFold x ∈ (φp).source := p1ndHt_source (by linarith)
    have h3 : p1ncsChi3 x = 1 := p1ncv_chi3_one (lt_of_lt_of_le (by norm_num) hx)
    change (ξ x - p1ncgUp p1ncsChi3 (p1ncgDown p1ncsChi4 ξ) x) +
      (p1ncgUp p1ncsChi3 (projF p1ncJ0 (dForm ζ)) x - p1ncoForm (p1ndUp p1ncsChi3 ζ) x) = 0
    rw [p1ncv_up_down ξ h3 (p1ncv_chi4_one hx) hsrc, p1ncvForm_high ζ hx, sub_self, sub_self,
      add_zero]

/-- **The forms supported on the main sphere below the height `43/50`**: every element of the
fibre `F_{u₀}` on level `0` which represents a form vanishing above the height `43/50` is
`p1nclOp v` for some `v ∈ H^{3,δ₀}_c(u₀*TS²)`.  There `u₀` is the identity of `S²` and the
operator is the linearization at the identity of `S²`. -/
def P1NCVMain : Prop :=
  ∀ f : FB 0, f ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono →
    (∃ ξ : Form E2 twoSpheres,
      IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) ξ f ∧
        ∀ x, 43 / 50 ≤ p1ndHt x → ξ x = 0) →
    ∃ v ∈ p1NFu hA δ h0 hmono, p1nclOp N hA δ h0 hmono 0 v = f

include G hs0 in
/-- `P1NCVMain` gives ontoness without the condition at `σ`. -/
theorem p1ncv_free_of_main (hM : P1NCVMain N hA δ h0 hmono) :
    P1NCVFree N hA δ h0 hmono hG hδ hδ0 := by
  intro y
  obtain ⟨v₂, hv₂, ξ, hξr, hξ0⟩ := p1ncv_node N hA δ h0 hmono G hG hδ hδ0 hs0 y
  have hf : @HSub.hSub (FB 0) (FB 0) (FB 0) _ y.1 (p1nclOp N hA δ h0 hmono 0 v₂) ∈
      fibreSpace jStd (p1NAtlas A hA) δ h0 hmono :=
    Submodule.sub_mem _ y.2 (p1nclOp_mem_fibre N hA δ h0 hmono hv₂)
  obtain ⟨v₁, hv₁, h1⟩ := hM _ hf ⟨ξ, hξr, hξ0⟩
  refine ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, ?_⟩
  rw [map_add, h1]
  exact sub_add_cancel (y.1 : FB 0) _

/-- `P1NCVFree` gives `P1NCVMain`. -/
theorem p1ncv_main_of_free (hF : P1NCVFree N hA δ h0 hmono hG hδ hδ0) :
    P1NCVMain N hA δ h0 hmono := by
  intro f hf _
  have hf' : f ∈ (FB).levelSub (fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) 0 := hf
  exact hF ⟨f, hf'⟩

include G hs0 in
/-- **Ontoness on level `0` is `P1NCVMain`**: the solution near the node and the holomorphic
fields at `σ` reduce `Surjective (D' 0)` to the forms supported on the main sphere below the
height `43/50`. -/
theorem p1ncv_onto_iff_main :
    Surjective (DU 0) ↔ P1NCVMain N hA δ h0 hmono :=
  (p1ncv_onto_iff_free N hA δ h0 hmono hD hG hδ hδ0).trans
    ⟨p1ncv_main_of_free N hA δ h0 hmono hG hδ hδ0,
      p1ncv_free_of_main N hA δ h0 hmono G hG hδ hδ0 hs0⟩

/-- **All levels and the index from `P1NCVMain`**: under `P1NCRRemainders`, `P1NCVMain` gives
ontoness of `D'` on every level, and `D'` is sc-Fredholm of index `4`. -/
theorem p1ncv_onto_of_main (hR : P1NCRRemainders N hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (hM : P1NCVMain N hA δ h0 hmono) :
    (∀ m, Surjective (DU m)) ∧ IsScFredholm (DU) ∧ scIndex (DU) = 4 :=
  p1ncv_onto_of_free N hA δ h0 hmono hD hG hδ hδ0 G hs0 hR
    (p1ncv_free_of_main N hA δ h0 hmono G hG hδ hδ0 hs0 hM)

end Node

/-! ## 3. One atlas -/

local notation "δN" => nodeWeights
set_option quotPrecheck false in
local notation "h0N" => nodeWeights_spec.1.le
set_option quotPrecheck false in
local notation "hmN" => nodeWeights_spec.2.1
set_option quotPrecheck false in
local notation "hδN" => nodeWeights_spec.2.2
set_option quotPrecheck false in
local notation "hδ0N" => nodeWeights_spec.1

/-- **The setting is not empty**: for the atlas of `GWMemoir.p1ncb_exists_chart` (standard neck
charts starting at `s₀ = 1`, gluing charts, the stabilization point in a disc) with the weights
`δ_m = π − 1/(m+2)`, glue data `G` and data `N` of the operator, `D'` is onto on level `0` if
and only if `P1NCVMain` holds, and under `P1NCRRemainders` `P1NCVMain` gives ontoness on every
level and the sc-Fredholm property of index `4`. -/
theorem p1ncv_exists_chart :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hD : P1NDense hA δN h0N hmN) (G : GlueDataN A) (N : P1NCLData A)
      (hs0 : ∀ j, 1 ≤ A.s0 j), P1NSigDisc A ∧
      (Surjective (p1ncoD N hA δN h0N hmN hD hG hδN hδ0N 0) ↔ P1NCVMain N hA δN h0N hmN) ∧
      (P1NCRRemainders N hA δN h0N hmN hD G hG hδN hδ0N hs0 → P1NCVMain N hA δN h0N hmN →
        (∀ m, Surjective (p1ncoD N hA δN h0N hmN hD hG hδN hδ0N m)) ∧
          IsScFredholm (p1ncoD N hA δN h0N hmN hD hG hδN hδ0N) ∧
          scIndex (p1ncoD N hA δN h0N hmN hD hG hδN hδ0N) = 4) := by
  obtain ⟨A, hA, hG, hσ, hs1, -⟩ := p1ncb_exists_chart
  have hD : P1NDense hA δN h0N hmN := p1n_dense hA _ _ _ hG hδN hδ0N
  obtain ⟨G⟩ := nonempty_glueDataN hG twoSpheres_target
  obtain ⟨N⟩ := p1ncl_nonempty_data hA ⟨G⟩
  have hs0 : ∀ j, 1 ≤ A.s0 j := fun j => (hs1 j).ge
  exact ⟨A, hA, hG, hD, G, N, hs0, hσ, p1ncv_onto_iff_main N hA _ _ _ hD G hG _ _ hs0,
    p1ncv_onto_of_main N hA _ _ _ hD G hG _ _ hs0⟩

end GWMemoir

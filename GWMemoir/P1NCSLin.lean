import GWMemoir.P1NCSPt

/-!
# The section of a ghost-bubble chart over `a = 0`: the part near the node, and the assembly

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Definition 3.6 (3) (p. 65) and Prop 4.23 (p. 118), for genus `0`, three marked points,
`Q = ℙ¹ = S²`, `J = jStd`, at the centre `u₀ = p1NFold` of the chart of a stratum `D_{ij}`.

Let `A` be an atlas of the constant map `e₂` with the standard neck charts and `s₀ ≥ 1`, and
`χ₂ = p1ncsChi2`, `χ₃ = p1ncsChi3` the cut-offs in the height with transitions in
`[4/5, 41/50]` and `[19/25, 39/50]`: `χ₃ = 1` near the support of `χ₂`, and `χ₂ ≠ 0` only in the
disc `‖φ‖ < 1` of the chart at `e₂` and on the ghost sphere.

* `p1ncsDn`, `p1ncsUpF`, `p1ncsDnF`: the sc-operators `Θ⁻ = χ Γ⁻¹` and `Θ⁺ = χ Γ` between
  `E_{u₀}`, the sections along the constant map, and the fibres, for a cut-off `χ` at the node.
* **`p1ncsLin`**: the sc-operator `Θ⁺₂ Θ⁻₂ Θ⁺₃ D Θ⁻₃ : E_{u₀} → F_{u₀}`, `D` the linear
  Cauchy–Riemann operator of the constant map.
* **`p1ncsLin_rep`**: `p1ncsLin x` is the tuple of representatives of `χ₂² f_{u₀}(η_x)`, for
  every `x` (no smallness).
* `P1NCSDiscPart r N`: `N` is sc-smooth on the ball `‖x‖ < r` of `E_{u₀}` with values in the
  fibre, and `N x` is the tuple of representatives of `(1 − χ₂²) f_{u₀}(η_x)` there.  The form
  `(1 − χ₂²) f_{u₀}(η)` is supported in the main sphere below the height `41/50`, away from the
  node; there it is the form of the disc blocks of `GWMemoir.S2Q` for the identity of `S²` and
  the local addition `p1NLoc`.
* **`p1ncsG_coe`**, **`p1ncs_hasRep`**, **`isScSmooth_p1ncsG`**: for such an `N`,
  `g = p1ncsLin + N` is sc-smooth on the ball, `(g x).1 = p1ncF0 x`, and `P1NCHasRep x` there.
* **`isScSmooth_p1ncsFill`**, **`p1ncsFill_ext`**, **`p1ncsFill_coe`**: the filled section
  `p1ncgFillOf g e` is sc-smooth on `{|a| < a₀} × {‖x‖ < r}`, extends the section over `a = 0`
  (`P1NCExt`), and is `p1ncgFill e` in the blocks.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The two cut-offs -/

section Chi

/-- The cut-off `χ₂`: `0` below the height `4/5`, `1` above `41/50`. -/
def p1ncsChi2 : twoSpheres.S → ℝ := p1ncsCut (4 / 5) (41 / 50)

/-- The cut-off `χ₃`: `0` below the height `19/25`, `1` above `39/50`. -/
def p1ncsChi3 : twoSpheres.S → ℝ := p1ncsCut (19 / 25) (39 / 50)

lemma p1ncsChi2_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1ncsChi2 := contMDiff_p1ncsCut _ _

lemma p1ncsChi3_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1ncsChi3 := contMDiff_p1ncsCut _ _

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

lemma p1ncsChi2_cut (hA : IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j) : IsP1NDCut A p1ncsChi2 :=
  p1ncs_isCut hA hs0 (by norm_num) (by norm_num) (by norm_num)

lemma p1ncsChi3_cut (hA : IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j) : IsP1NDCut A p1ncsChi3 :=
  p1ncs_isCut hA hs0 (by norm_num) (by norm_num) (by norm_num)

/-- `χ₃ = 1` near the points where `χ₂ ≠ 0`. -/
lemma p1ncsChi3_one {y : twoSpheres.S} (h : p1ncsChi2 y ≠ 0) :
    ∀ᶠ y' in 𝓝 y, p1ncsChi3 y' = 1 := by
  have h1 : (4 / 5 : ℝ) < p1ndHt y := p1ncsCut_pos (by norm_num) h
  have ho : IsOpen {y' : S22 | (39 / 50 : ℝ) < p1ndHt y'} :=
    isOpen_lt continuous_const contMDiff_p1ndHt.continuous
  filter_upwards [ho.mem_nhds (show (39 / 50 : ℝ) < p1ndHt y by linarith)] with y' hy'
  exact p1ncsCut_one (by norm_num) (le_of_lt hy')

/-- `χ₂ ≠ 0` on the main sphere only in the disc `‖φ‖ < 1`. -/
lemma p1ncsChi2_disc (x : S2) (h : p1ncsChi2 (Sum.inl x) ≠ 0) :
    x ∈ (φp).source ∧ ‖φp x‖ < 1 := by
  have h1 : (4 / 5 : ℝ) < p1ndHt (Sum.inl x) := p1ncsCut_pos (by norm_num) h
  exact p1ncs_phi_lt (by linarith)

end Chi

/-! ## 2. The operators `Θ^±` of a cut-off, and the linear part -/

section Lin

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  {χ : twoSpheres.S → ℝ} (hχ : IsP1NDCut A χ) (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono

/-- `Θ⁻ = χ Γ⁻¹` from `E_{u₀}` to the sections along the constant map, for a cut-off `χ`. -/
def p1ncsDn : ScOperator EU SE :=
  (p1ncgDnB hχ δ h0 hmono hχs).restrict
    (p1n_isScSubspace_Eu hA δ h0 hmono hD)
    (sectionsDense_twoSpheres jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
    fun x hx => (p1ncgDnB_zero hχ δ h0 hmono hχs x).symm ▸
      p1ndThDown_mem hA hχ δ h0 hmono hχs (p1NEu_le hA δ h0 hmono hx)

/-- `Θ⁺ = χ Γ` from the fibre at the constant map to the fibre at `u₀`, for a cut-off `χ`. -/
def p1ncsUpF : ScOperator SF FU :=
  (p1ncgUpB hA hχ δ h0 hmono hχs).restrict
    (formsDense_twoSpheres jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
    (p1ncg_formsDense hA δ h0 hmono hG hδ hδ0)
    fun x hx => (p1ncgUpB_zero hA hχ δ h0 hmono hχs x).symm ▸
      p1ncgThUp_mem hA hχ δ h0 hmono hχs hx

/-- `Θ⁻ = χ Γ⁻¹` from the fibre at `u₀` to the fibre at the constant map, for a cut-off `χ`. -/
def p1ncsDnF : ScOperator FU SF :=
  (p1ncgDnFB hA hχ δ h0 hmono hχs).restrict
    (p1ncg_formsDense hA δ h0 hmono hG hδ hδ0)
    (formsDense_twoSpheres jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
    fun x hx => (p1ncgDnFB_zero hA hχ δ h0 hmono hχs x).symm ▸
      p1ncgThDown_mem hA hχ δ h0 hmono hχs hx

lemma p1ncsDn_coe (x : EU 0) :
    (p1ncsDn hA δ h0 hmono hD G hG hδ hδ0 hχ hχs 0 x).1 = p1ndThDown hχ δ h0 hmono hχs 0 x.1 :=
  p1ncgDnB_zero hχ δ h0 hmono hχs x.1

lemma p1ncsUpF_coe (y : SF 0) :
    (p1ncsUpF hA δ h0 hmono G hG hδ hδ0 hχ hχs 0 y).1 = p1ncgThUp hχ δ h0 hmono hχs 0 y.1 :=
  p1ncgUpB_zero hA hχ δ h0 hmono hχs y.1

lemma p1ncsDnF_coe (y : FU 0) :
    (p1ncsDnF hA δ h0 hmono G hG hδ hδ0 hχ hχs 0 y).1 = p1ncgThDown hχ δ h0 hmono hχs 0 y.1 :=
  p1ncgDnFB_zero hA hχ δ h0 hmono hχs y.1

variable (hs0 : ∀ j, 1 ≤ A.s0 j)

/-- **The linear part of the section**, `Θ⁺₂ Θ⁻₂ Θ⁺₃ D Θ⁻₃ : E_{u₀} → F_{u₀}`. -/
def p1ncsLin : ScOperator EU FU :=
  (p1ncsUpF hA δ h0 hmono G hG hδ hδ0 (p1ncsChi2_cut hA hs0) p1ncsChi2_smooth).comp
    ((p1ncsDnF hA δ h0 hmono G hG hδ hδ0 (p1ncsChi2_cut hA hs0) p1ncsChi2_smooth).comp
      ((p1ncsUpF hA δ h0 hmono G hG hδ hδ0 (p1ncsChi3_cut hA hs0) p1ncsChi3_smooth).comp
        ((DD).comp
          (p1ncsDn hA δ h0 hmono hD G hG hδ hδ0 (p1ncsChi3_cut hA hs0) p1ncsChi3_smooth))))

/-- **`p1ncsLin x` is the tuple of representatives of `χ₂² f_{u₀}(η_x)`.** -/
theorem p1ncsLin_rep (x : EU 0) :
    IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (fun y => p1ncsChi2 y ^ 2 • p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x) y)
      (p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x).1 := by
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  set η := p1NEta hA δ h0 hmono hD x with hη
  have h2c := p1ncsChi2_cut hA hs0
  have h3c := p1ncsChi3_cut hA hs0
  have h1 := p1ndDown_isRep h3c hA δ h0 hmono p1ncsChi3_smooth hr
  have hcont : IsContSection (fun _ : twoSpheres.S => (pt 2 : S2)) (p1ndDown p1ncsChi3 η) :=
    isContSection_of_const (q := (pt 2 : S2)) (fun _ => rfl)
      (p1ndDown_cont p1ncsChi3_smooth.continuous h3c hc)
  have h2 := isFormRep_linOpN twoSpheres_chartsOnto (neckSmooth_of_isStdNeck hA) G hcont h1
    (jStd.J (pt 2 : S2))
  have h3 := p1ncgUp_isFormRep h3c hA δ h0 hmono p1ncsChi3_smooth h2
  have h4 := p1ncgDown_isFormRep h2c hA δ h0 hmono p1ncsChi2_smooth h3
  have h5 := p1ncgUp_isFormRep h2c hA δ h0 hmono p1ncsChi2_smooth h4
  have e := p1ncs_lin_form (χ₂ := p1ncsChi2) (χ₃ := p1ncsChi3) η
    (fun y hy => p1ncsChi3_one hy) p1ncsChi2_disc
  change IsFormRep (p1ncgUp p1ncsChi2 (p1ncgDown p1ncsChi2 (p1ncsLinForm p1ncsChi3 η))) _ at h5
  rw [e] at h5
  have ev : (p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x).1 =
      p1ncgThUp h2c δ h0 hmono p1ncsChi2_smooth 0
        (p1ncgThDown h2c δ h0 hmono p1ncsChi2_smooth 0
          (p1ncgThUp h3c δ h0 hmono p1ncsChi3_smooth 0
            (linOpN twoSpheres_chartsOnto G δ h0 hmono (jStd.J (pt 2 : S2))
              (p1ndThDown h3c δ h0 hmono p1ncsChi3_smooth 0 x.1)))) := by
    change (p1ncsUpF hA δ h0 hmono G hG hδ hδ0 h2c p1ncsChi2_smooth 0 _).1 = _
    rw [p1ncsUpF_coe]
    congr 1
    change (p1ncsDnF hA δ h0 hmono G hG hδ hδ0 h2c p1ncsChi2_smooth 0 _).1 = _
    rw [p1ncsDnF_coe]
    congr 1
    change (p1ncsUpF hA δ h0 hmono G hG hδ hδ0 h3c p1ncsChi3_smooth 0 _).1 = _
    rw [p1ncsUpF_coe]
    congr 1
    change ((DD) 0 _).1 = _
    rw [crScN_lvl]
    change linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 (jStd.J (pt 2 : S2)) _ = _
    rw [linOpNL_zero]
    congr 1
    exact p1ncsDn_coe hA δ h0 hmono hD G hG hδ hδ0 h3c p1ncsChi3_smooth x
  rw [ev]
  exact h5

/-! ## 3. The part on the discs of the main sphere, and the section `g` -/

/-- **The part of the section on the discs of the main sphere below the height `41/50`**:
`N` is sc-smooth on the ball `‖x‖ < r` of `E_{u₀}` with values in the fibre at `u₀`, and `N x`
is the tuple of representatives of `(1 − χ₂²) f_{u₀}(η_x)` there. -/
structure P1NCSDiscPart (r : ℝ) (N : EU 0 → FU 0) : Prop where
  smooth : IsScSmooth {x : EU 0 | ‖x‖ < r} N
  rep : ∀ x : EU 0, ‖x‖ < r →
    IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (fun y => (1 - p1ncsChi2 y ^ 2) • p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x) y) (N x).1

/-- **The section over `a = 0`**, `g = Θ⁺₂ Θ⁻₂ Θ⁺₃ D Θ⁻₃ + N`. -/
def p1ncsG (N : EU 0 → FU 0) (x : EU 0) : FU 0 :=
  p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x + N x

/-- **`g x` is the tuple of representatives of `f_{u₀}(η_x)`** on the ball. -/
theorem p1ncsG_rep {r : ℝ} {N : EU 0 → FU 0}
    (hN : P1NCSDiscPart hA δ h0 hmono hD hG hδ hδ0 r N) {x : EU 0}
    (hx : ‖x‖ < r) :
    IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x))
      (p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 N x).1 := by
  have h := (p1ncsLin_rep hA δ h0 hmono hD G hG hδ hδ0 hs0 x).add (hN.rep x hx)
  have e : ((fun y => p1ncsChi2 y ^ 2 • p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x) y) +
      fun y => (1 - p1ncsChi2 y ^ 2) • p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x) y) =
      p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x) := by
    funext y
    change p1ncsChi2 y ^ 2 • p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x) y +
      (1 - p1ncsChi2 y ^ 2) • p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x) y = _
    rw [← add_smul, add_sub_cancel, one_smul]
  rw [e] at h
  exact h

/-- **`(g x).1 = p1ncF0 x`** on the ball. -/
theorem p1ncsG_coe {r : ℝ} {N : EU 0 → FU 0}
    (hN : P1NCSDiscPart hA δ h0 hmono hD hG hδ hδ0 r N) (x : EU 0)
    (hx : ‖x‖ < r) :
    (p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 N x).1 = p1ncF0 hA δ h0 hmono hD x :=
  (p1ncF0_eq hA δ h0 hmono hD (p1ncsG_rep hA δ h0 hmono hD G hG hδ hδ0 hs0 hN hx)).symm

include G hs0 in
/-- **The form `f_{u₀}(η_x)` has representatives** on the ball. -/
theorem p1ncs_hasRep {r : ℝ} {N : EU 0 → FU 0}
    (hN : P1NCSDiscPart hA δ h0 hmono hD hG hδ hδ0 r N) (x : EU 0)
    (hx : ‖x‖ < r) : P1NCHasRep hA δ h0 hmono hD x :=
  ⟨_, p1ncsG_rep hA δ h0 hmono hD G hG hδ hδ0 hs0 hN hx⟩

lemma p1ncs_isOpen_ball (r : ℝ) : IsOpen {x : EU 0 | ‖x‖ < r} :=
  isOpen_lt continuous_norm continuous_const

/-- **`g` is sc-smooth** on the ball. -/
theorem isScSmooth_p1ncsG {r : ℝ} {N : EU 0 → FU 0}
    (hN : P1NCSDiscPart hA δ h0 hmono hD hG hδ hδ0 r N) :
    IsScSmooth {x : EU 0 | ‖x‖ < r} (p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 N) := by
  have hU : IsScDomain EU {x : EU 0 | ‖x‖ < r} := by
    have h := (isScDomain_univ EU).inter_isOpen (p1ncs_isOpen_ball hA δ h0 hmono hD r)
    rwa [univ_inter] at h
  exact (((p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0).isScSmooth hU).add hU hN.smooth).congr hU
    fun x _ => rfl

/-! ## 4. The filled section -/

/-- **The filled section is sc-smooth** on `{|a| < a₀} × {‖x‖ < r}`, for a smooth point `e`. -/
theorem isScSmooth_p1ncsFill {r : ℝ} {N : EU 0 → FU 0}
    (hN : P1NCSDiscPart hA δ h0 hmono hD hG hδ hδ0 r N) {e : SE 0}
    (he : e ∈ (SE).smooth) :
    IsScSmooth (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < r})
      (p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0
        (p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 N) e) :=
  isScSmooth_p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0 (p1ncs_isOpen_ball hA δ h0 hmono hD r)
    (isScSmooth_p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 hN) he

/-- **The filled section extends the section over `a = 0`.** -/
theorem p1ncsFill_ext {r : ℝ} {N : EU 0 → FU 0}
    (hN : P1NCSDiscPart hA δ h0 hmono hD hG hδ hδ0 r N) (e : SE 0) :
    P1NCExt hA δ h0 hmono hD r fun p =>
      (p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0
        (p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 N) e p).1 :=
  p1ncgFillOf_ext hA δ h0 hmono hD G hG hδ hδ0
    (p1ncsG_coe hA δ h0 hmono hD G hG hδ hδ0 hs0 hN) e

/-- **In the blocks the filled section is `p1ncgFill e`** on the ball. -/
theorem p1ncsFill_coe {r : ℝ} {N : EU 0 → FU 0}
    (hN : P1NCSDiscPart hA δ h0 hmono hD hG hδ hδ0 r N) (e : SE 0) (a : ℂ)
    {x : EU 0} (hx : ‖x‖ < r) :
    (p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0
        (p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 N) e (a, x)).1 =
      p1ncgFill hA δ h0 hmono hD G hG hδ hδ0 e (a, x) :=
  p1ncgFillOf_coe hA δ h0 hmono hD G hG hδ hδ0
    (p1ncsG_coe hA δ h0 hmono hD G hG hδ hδ0 hs0 hN x hx) e a

end Lin

end GWMemoir

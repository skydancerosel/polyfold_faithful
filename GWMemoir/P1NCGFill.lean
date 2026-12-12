import GWMemoir.P1NCGDens
import GWMemoir.P1NCRProps
import GWMemoir.GlueKScSmoothMain

/-!
# The filled section of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`: the part of the gluing parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Proposition 4.11 (p. 106) and Propositions 4.7, 4.23, 4.25 (pp. 102, 118, 121), for genus `0`,
three marked points, `Q = ℙ¹ = S²`, `J = jStd`, in the chart
`(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η))` of a stratum `D_{ij}`, `(a, η) ∈ ℂ ⊕ E_{u₀}`.

Near the node the local addition `p1NLoc` is the addition of the chart `φ` of `S²` at `e₂`, the
structure `jStd` is constant in that chart, and the Cauchy–Riemann section is the linear
operator of the constant map `e₂` applied to `ζ = φ ∘ u₀ + Γ⁻¹ η` (`GWMemoir.p1nc_dbar_main`,
`GWMemoir.p1nc_dbar_ghost`).  The filled section of the chart is therefore

  `f̃(a, x) = f̃(0, x) + Θ⁺ (T_a − T_0)(e + Θ⁻ x)`,

with `f̃(0, x) = p1ncF0 x` the section over `a = 0`, `T_a` the filled family of the constant map
(`GWMemoir.glueFam`, `T_0 = D`), `Θ⁻ = χ Γ⁻¹` on the sections, `Θ⁺ = χ Γ` on the forms
(`GWMemoir.P1NCGDens`), and `e` the reading `χ · φ ∘ u₀` of the centre near the node.  The
operator `T_a − T_0` only reads its argument on the part of the necks where the gluing takes
place, where `χ = 1`.

## The operators between the sc-spaces

* `p1ncgChi hA`: the cut-off `χ` of `p1nd_exists_cut`;
* `p1ndThDown_mem`, `p1ndThUp_mem`, `p1ncgThUp_mem`, `p1ncgThDown_mem`: the multipliers map the
  section spaces and the fibres at the constant map `e₂` and at `u₀` into one another;
* **`p1ncgDn`**: `Θ⁻` as an sc-operator from `E_{u₀}` to the sections along the constant map;
* **`p1ncgUpF`**, `p1ncgDnF`: `Θ⁺`, `Θ⁻` as sc-operators between the fibre at the constant map
  and the fibre `p1ncgFib` at `u₀`.

## The part of the gluing parameter

* `p1ncg_isScSmooth_aff`, `p1ncg_isScSmooth_glue`: the sc-smoothness of `(a, x) ↦ (a, e + T x)`
  and of `(a, x) ↦ Θ (f(a, e + T x) − D (e + T x))` for sc-operators `T`, `D`, `Θ`;
* **`p1ncgGlue e (a, x) = Θ⁺ (T_a − T_0)(e + Θ⁻ x)`**, with values in the fibre at `u₀`;
  `p1ncgGlue_zero`: it vanishes at `a = 0`; `p1ncgGlue_of_ne`: for `0 < |a| < a₀` it is
  `Θ⁺ (filledOp a − D)(e + Θ⁻ x)`;
* **`isScSmooth_p1ncgGlue`**: it is sc-smooth on `{|a| < a₀} ⊂ ℂ ⊕ E_{u₀}`.

## The filled section

* **`p1ncgFill e (a, x) = p1ncF0 x + p1ncgGlue e (a, x)`**, in the fibre blocks at `u₀`;
  **`p1ncgFill_ext`**: `P1NCExt r (p1ncgFill e)` for every `r`; `p1ncgFill_zero`: it vanishes at
  the centre and at the points `(0, x)` whose map is holomorphic;
* `p1ncgFillOf g e (a, x) = g x + p1ncgGlue e (a, x)` for a map `g` into the fibre at `u₀`;
  **`isScSmooth_p1ncgFillOf`**: it is sc-smooth on `{|a| < a₀} × W` when `g` is sc-smooth on the
  open set `W`; `p1ncgFillOf_ext`: it is the section over `a = 0` when `g` represents `p1ncF0`
  on the ball; `p1ncgFillOf_witness`.

## The fibre over `a = 0`

* `p1ncgFu_mem`: `f_{u₀}(η)(y)` is anti-linear where the transport is invertible;
* **`p1ncgF0_mem_fibre`**: if `f_{u₀}(η_x)` has representatives and the transport is invertible
  off the nodes, `p1ncF0 x` lies in the fibre at `u₀`.

## What is not in this file

* `P1NCHasRep x` for `‖x‖ < r` and the sc-smoothness of `x ↦ p1ncF0 x` on the ball, as a map `g`
  into `p1ncgFib`: on the discs in `‖φ‖ ≥ 1` of the main sphere this is the analysis of
  `GWMemoir.S2BlkSc` for the local addition `p1NLoc`; near the node the form is `Θ⁺ D Θ⁻ x` up
  to the derivatives of `χ`;
* the smooth point `e = χ · φ ∘ u₀` of the sections along the constant map (of class
  `(3 + m, δ_m)` on the necks, `δ_m < 2π`), and, for `a ≠ 0`, the identification of the zeros
  of `p1ncgFill e` with the holomorphic glued maps by the hat gluing (4.18).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-off and the multipliers on the section spaces and the fibres -/

section Cut

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

/-- **The cut-off `χ` at the node** of `p1nd_exists_cut`. -/
def p1ncgChi : twoSpheres.S → ℝ := (p1nd_exists_cut hA).choose

lemma p1ncgChi_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1ncgChi hA) :=
  (p1nd_exists_cut hA).choose_spec.1

lemma p1ncgChi_cut : IsP1NDCut A (p1ncgChi hA) := (p1nd_exists_cut hA).choose_spec.2

variable {χ : twoSpheres.S → ℝ} (hχ : IsP1NDCut A χ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ)

/-- `Θ⁻` maps the sections along `u₀` to the sections along the constant map. -/
theorem p1ndThDown_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ p1NFu hA δ h0 hmono) :
    p1ndThDown hχ δ h0 hmono hχs 0 v ∈ sectionSpace A δ h0 hmono := by
  obtain ⟨η, hc, hm, hr⟩ := (mem_p1NFu_iff hA δ h0 hmono).1 hv
  rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono]
  refine ⟨p1ndDown χ η, isContSection_of_const (q := (pt 2 : S2)) (fun _ => rfl)
    (p1ndDown_cont hχs.continuous hχ hc), fun x y hxy => ?_,
    p1ndDown_isRep hχ hA δ h0 hmono hχs hr⟩
  rw [p1ndDown_nodal hχ η ⟨_, hxy, Sym2.mem_mk_left x y⟩,
    p1ndDown_nodal hχ η ⟨_, hxy, Sym2.mem_mk_right x y⟩]
  exact hm x y hxy

/-- `Θ⁺` maps the sections along the constant map to the sections along `u₀`. -/
theorem p1ndThUp_mem {w : (blocks A δ h0 hmono) 0} (hw : w ∈ sectionSpace A δ h0 hmono) :
    p1ndThUp hχ δ h0 hmono hχs 0 w ∈ p1NFu hA δ h0 hmono := by
  rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono] at hw
  obtain ⟨ζ, hc, hm, hr⟩ := hw
  refine (mem_p1NFu_iff hA δ h0 hmono).2 ⟨p1ndUp χ ζ, p1ndUp_cont hχs.continuous hχ hc,
    fun x y hxy => ?_,
    p1ndUp_isRep hχ hA δ h0 hmono hχs hr⟩
  rw [p1ndUp_nodal hχ ζ ⟨_, hxy, Sym2.mem_mk_left x y⟩,
    p1ndUp_nodal hχ ζ ⟨_, hxy, Sym2.mem_mk_right x y⟩]
  exact hm x y hxy

/-- `Θ⁺` maps the fibre at the constant map into the fibre at `u₀`. -/
theorem p1ncgThUp_mem {w : (fibreBlocks A δ h0 hmono) 0}
    (hw : w ∈ fibreSpace jStd A δ h0 hmono) :
    p1ncgThUp hχ δ h0 hmono hχs 0 w ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono := by
  rw [fibreSpace_eq_formsSub jStd A δ h0 hmono] at hw
  obtain ⟨ζ, ha, hr⟩ := hw
  rw [fibreSpace_eq_formsSub jStd (p1NAtlas A hA) δ h0 hmono]
  exact ⟨p1ncgUp χ ζ, p1ncgUp_anti hχ ha, p1ncgUp_isFormRep hχ hA δ h0 hmono hχs hr⟩

/-- `Θ⁻` maps the fibre at `u₀` into the fibre at the constant map. -/
theorem p1ncgThDown_mem {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) :
    p1ncgThDown hχ δ h0 hmono hχs 0 v ∈ fibreSpace jStd A δ h0 hmono := by
  rw [fibreSpace_eq_formsSub jStd (p1NAtlas A hA) δ h0 hmono] at hv
  obtain ⟨ξ, ha, hr⟩ := hv
  rw [fibreSpace_eq_formsSub jStd A δ h0 hmono]
  exact ⟨p1ncgDown χ ξ, p1ncgDown_anti hχ ha, p1ncgDown_isFormRep hχ hA δ h0 hmono hχs hr⟩

/-- `Θ⁻` on the blocks of the sections, as an sc-operator. -/
def p1ncgDnB : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  IsScOperator.toScOperator (T₀ := p1ndThDown hχ δ h0 hmono hχs 0)
    fun n => ⟨p1ndThDown hχ δ h0 hmono hχs n, toBase_p1ndThDown hχ δ h0 hmono hχs n⟩

/-- `Θ⁺` on the fibre blocks, as an sc-operator into the fibre blocks at `u₀`. -/
def p1ncgUpB : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks (p1NAtlas A hA) δ h0 hmono) :=
  IsScOperator.toScOperator (T₀ := p1ncgThUp hχ δ h0 hmono hχs 0)
    fun n => ⟨p1ncgThUp hχ δ h0 hmono hχs n, toBase_p1ncgThUp hχ δ h0 hmono hχs n⟩

/-- `Θ⁻` on the fibre blocks at `u₀`, as an sc-operator. -/
def p1ncgDnFB :
    ScOperator (fibreBlocks (p1NAtlas A hA) δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  IsScOperator.toScOperator (T₀ := p1ncgThDown hχ δ h0 hmono hχs 0)
    fun n => ⟨p1ncgThDown hχ δ h0 hmono hχs n, toBase_p1ncgThDown hχ δ h0 hmono hχs n⟩

lemma p1ncgDnB_zero (x : (blocks A δ h0 hmono) 0) :
    p1ncgDnB hχ δ h0 hmono hχs 0 x = p1ndThDown hχ δ h0 hmono hχs 0 x :=
  DFunLike.congr_fun (IsScOperator.toScOperator_zero _) x

lemma p1ncgUpB_zero (x : (fibreBlocks A δ h0 hmono) 0) :
    p1ncgUpB hA hχ δ h0 hmono hχs 0 x = p1ncgThUp hχ δ h0 hmono hχs 0 x :=
  DFunLike.congr_fun (IsScOperator.toScOperator_zero _) x

lemma p1ncgDnFB_zero (x : (fibreBlocks A δ h0 hmono) 0) :
    p1ncgDnFB hA hχ δ h0 hmono hχs 0 x = p1ncgThDown hχ δ h0 hmono hχs 0 x :=
  DFunLike.congr_fun (IsScOperator.toScOperator_zero _) x

end Cut

/-! ## 2. The operators between the sc-spaces -/

/-- For an sc-operator `T : E → F` and a smooth point `e` of `F`, the map
`(a, x) ↦ (a, e + T x)` from `ℂ ⊕ E` to `ℂ ⊕ F` is sc-smooth. -/
theorem p1ncg_isScSmooth_aff {E F : ScBanach} (T : ScOperator E F) {e : F 0}
    (he : e ∈ F.smooth) {U : Set ((linFamDom E) 0)} (hU : IsScDomain (linFamDom E) U) :
    IsScSmooth (E := linFamDom E) (F := linFamDom F) U fun p => (p.1, e + T 0 p.2) := by
  have h1 := ((ScOperator.id (ScBanach.const ℂ)).prodMap T).isScSmooth hU
  have hk : (((0 : ℂ), e) : (linFamDom F) 0) ∈ (linFamDom F).smooth := by
    refine (linFamDom F).mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := F.mem_smooth_iff.1 he m
    exact ⟨((0 : ℂ), y), by rw [linFamDom_toBase, hy]⟩
  have h2 := isScSmooth_const_of_mem_smooth (G := linFamDom E) (F := linFamDom F) hU hk
  refine (h1.add hU h2).congr hU fun p _ => ?_
  refine Prod.ext ?_ ?_
  · exact add_zero p.1
  · exact add_comm _ _

section Sc

/-- For `f` sc-smooth on `{|a| < r} ⊂ ℂ ⊕ S`, sc-operators `T : E → S`, `D : S → F`,
`Θ : F → F'` and a smooth point `e` of `S`, the map
`(a, x) ↦ Θ (f(a, e + T x) − D (e + T x))` is sc-smooth on `{|a| < r} ⊂ ℂ ⊕ E`. -/
theorem p1ncg_isScSmooth_glue {E S F F' : ScBanach} {r : ℝ} {f : (linFamDom S) 0 → F 0}
    (hf : IsScSmooth (linFamU S r) f) (D : ScOperator S F) (Θ : ScOperator F F')
    (T : ScOperator E S) {e : S 0} (he : e ∈ S.smooth) :
    IsScSmooth (E := linFamDom E) (F := F') (linFamU E r)
      fun p => Θ 0 (f (p.1, e + T 0 p.2) - D 0 (e + T 0 p.2)) := by
  have hU : IsScDomain (linFamDom E) (linFamU E r) := isScDomain_linFamU
  have hV : IsScDomain (linFamDom S) (linFamU S r) := isScDomain_linFamU
  have hα := p1ncg_isScSmooth_aff T he hU
  have e1 := IsScSmooth.comp hU hV hf hα (fun p hp => hp)
  have e2 := hα.snd hU
  have e3 := IsScSmooth.comp hU (isScDomain_univ _) (D.isScSmooth (isScDomain_univ _)) e2
    (mapsTo_univ _ _)
  have e4 := e1.sub hU e3
  have e5 := IsScSmooth.comp hU (isScDomain_univ _) (Θ.isScSmooth (isScDomain_univ _)) e4
    (mapsTo_univ _ _)
  exact e5.congr hU fun p _ => rfl

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono

/-- **`Θ⁻ = χ Γ⁻¹` as an sc-operator** from `E_{u₀}` to the sections along the constant map
`e₂`. -/
def p1ncgDn : ScOperator EU SE :=
  (p1ncgDnB (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA)).restrict
    (p1n_isScSubspace_Eu hA δ h0 hmono hD)
    (sectionsDense_twoSpheres jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
    fun x hx => (p1ncgDnB_zero (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA) x).symm ▸
      p1ndThDown_mem hA (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA)
        (p1NEu_le hA δ h0 hmono hx)

/-- **`Θ⁺ = χ Γ` as an sc-operator** from the fibre at the constant map `e₂` to the fibre at
`u₀`. -/
def p1ncgUpF : ScOperator SF FU :=
  (p1ncgUpB hA (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA)).restrict
    (formsDense_twoSpheres jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
    (p1ncg_formsDense hA δ h0 hmono hG hδ hδ0)
    fun x hx => (p1ncgUpB_zero hA (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA) x).symm ▸
      p1ncgThUp_mem hA (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA) hx

/-- **`Θ⁻ = χ Γ⁻¹` as an sc-operator** from the fibre at `u₀` to the fibre at the constant map
`e₂`. -/
def p1ncgDnF : ScOperator FU SF :=
  (p1ncgDnFB hA (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA)).restrict
    (p1ncg_formsDense hA δ h0 hmono hG hδ hδ0)
    (formsDense_twoSpheres jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
    fun x hx => (p1ncgDnFB_zero hA (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA) x).symm ▸
      p1ncgThDown_mem hA (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA) hx

/-- `Θ⁻ x` is the multiplier of `χ Γ⁻¹` applied to the blocks of `x`. -/
lemma p1ncgDn_coe (x : EU 0) :
    (p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 x).1 =
      p1ndThDown (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA) 0 x.1 :=
  p1ncgDnB_zero (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA) x.1

/-- `Θ⁺ y` is the multiplier of `χ Γ` applied to the blocks of `y`. -/
lemma p1ncgUpF_coe (y : SF 0) :
    (p1ncgUpF hA δ h0 hmono G hG hδ hδ0 0 y).1 =
      p1ncgThUp (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA) 0 y.1 :=
  p1ncgUpB_zero hA (p1ncgChi_cut hA) δ h0 hmono (p1ncgChi_smooth hA) y.1

/-! ## 3. The part of the gluing parameter -/

/-- **The part of the gluing parameter** of the filled section:
`(a, x) ↦ Θ⁺ (T_a − T_0)(e + Θ⁻ x)`, with values in the fibre at `u₀`. -/
def p1ncgGlue (e : SE 0) (p : (linFamDom EU) 0) : FU 0 :=
  p1ncgUpF hA δ h0 hmono G hG hδ hδ0 0
    (fGlue jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
        (p.1, e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 p.2) -
      DD 0 (e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 p.2))

/-- **The part of the gluing parameter vanishes at `a = 0`.** -/
theorem p1ncgGlue_zero (e : SE 0) (x : EU 0) :
    p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e ((0 : ℂ), x) = 0 := by
  unfold p1ncgGlue
  rw [fGlue_zero, sub_self, map_zero]

/-- For `0 < |a| < a₀` the part of the gluing parameter is `Θ⁺ (filledOp a − D)(e + Θ⁻ x)`. -/
theorem p1ncgGlue_of_ne (e : SE 0) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (x : EU 0) :
    p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e (a, x) =
      p1ncgUpF hA δ h0 hmono G hG hδ hδ0 0
        (filledOp jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0 0
            (e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 x) -
          DD 0 (e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 x)) := by
  unfold p1ncgGlue
  rw [fGlue_of_ne jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0]

/-- **The part of the gluing parameter is sc-smooth** on `{|a| < a₀} ⊂ ℂ ⊕ E_{u₀}`, for a
smooth point `e`. -/
theorem isScSmooth_p1ncgGlue {e : SE 0} (he : e ∈ (SE).smooth) :
    IsScSmooth (linFamU EU (glA0 hG)) (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e) :=
  p1ncg_isScSmooth_glue
    (isScSmooth_fGlue_std jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG) DD
    (p1ncgUpF hA δ h0 hmono G hG hδ hδ0) (p1ncgDn hA δ h0 hmono hD G hG hδ hδ0) he

/-! ## 4. The filled section -/

/-- **The filled section of the chart**, in the fibre blocks at `u₀`:
`f̃(a, x) = p1ncF0 x + Θ⁺ (T_a − T_0)(e + Θ⁻ x)`. -/
def p1ncgFill (e : SE 0) (p : (linFamDom EU) 0) : FB 0 :=
  p1ncF0 hA δ h0 hmono hD p.2 + (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e p).1

/-- **The filled section is the section over `a = 0`** on `{0} × E_{u₀}`. -/
theorem p1ncgFill_zero_left (e : SE 0) (x : EU 0) :
    p1ncgFill hA δ h0 hmono hD G hG hδ hδ0 e ((0 : ℂ), x) = p1ncF0 hA δ h0 hmono hD x := by
  unfold p1ncgFill
  rw [p1ncgGlue_zero]
  exact add_zero _

/-- **`P1NCExt r (p1ncgFill e)`**, for every `r` and every `e`. -/
theorem p1ncgFill_ext (e : SE 0) (r : ℝ) :
    P1NCExt hA δ h0 hmono hD r (p1ncgFill hA δ h0 hmono hD G hG hδ hδ0 e) :=
  fun x _ => p1ncgFill_zero_left hA δ h0 hmono hD G hG hδ hδ0 e x

/-- The filled section vanishes at the centre `(0, 0)` and at every `(0, x)` whose map
`M_c ∘ exp_{u₀}(η_x)` is holomorphic. -/
theorem p1ncgFill_zero (e : SE 0) :
    p1ncgFill hA δ h0 hmono hD G hG hδ hδ0 e ((0 : ℂ), (0 : EU 0)) = 0 ∧
      ∀ (c : p1Conf3) (x : EU 0),
        twoSpheres.dbar jStd (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x)) = 0 →
        p1ncgFill hA δ h0 hmono hD G hG hδ hδ0 e ((0 : ℂ), x) = 0 := by
  refine ⟨?_, fun c x hcr => ?_⟩
  · rw [p1ncgFill_zero_left]
    exact p1ncF0_zero hA δ h0 hmono hD
  · rw [p1ncgFill_zero_left]
    exact p1ncF0_eq_zero_of_holMap hA δ h0 hmono hD c hcr

/-- For `0 < |a| < a₀` the filled section is
`p1ncF0 x + Θ⁺ (filledOp a − D)(e + Θ⁻ x)`. -/
theorem p1ncgFill_of_ne (e : SE 0) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (x : EU 0) :
    p1ncgFill hA δ h0 hmono hD G hG hδ hδ0 e (a, x) =
      p1ncF0 hA δ h0 hmono hD x +
        (p1ncgUpF hA δ h0 hmono G hG hδ hδ0 0
          (filledOp jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0 0
              (e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 x) -
            DD 0 (e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 x))).1 := by
  unfold p1ncgFill
  rw [p1ncgGlue_of_ne hA δ h0 hmono hD G hG hδ hδ0 e ha ha0]

/-- **The filled section with a given section over `a = 0`**, with values in the fibre at
`u₀`: `(a, x) ↦ g x + Θ⁺ (T_a − T_0)(e + Θ⁻ x)`. -/
def p1ncgFillOf (g : EU 0 → FU 0) (e : SE 0) (p : (linFamDom EU) 0) : FU 0 :=
  g p.2 + p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e p

/-- The domain `{|a| < a₀} × W` of the filled section. -/
def p1ncgDom (W : Set (EU 0)) : Set ((linFamDom EU) 0) :=
  linFamU EU (glA0 hG) ∩ {p | p.2 ∈ W}

lemma isScDomain_p1ncgDom {W : Set (EU 0)} (hW : IsOpen W) :
    IsScDomain (linFamDom EU) (p1ncgDom hA δ h0 hmono hD hG W) :=
  (isScDomain_linFamU (X := EU) (r := glA0 hG)).inter_isOpen (hW.preimage continuous_snd)

/-- **The filled section is sc-smooth** on `{|a| < a₀} × W`, when the section `g` over `a = 0`
is sc-smooth on the open set `W` and `e` is a smooth point. -/
theorem isScSmooth_p1ncgFillOf {g : EU 0 → FU 0} {W : Set (EU 0)} (hW : IsOpen W)
    (hg : IsScSmooth W g) {e : SE 0} (he : e ∈ (SE).smooth) :
    IsScSmooth (p1ncgDom hA δ h0 hmono hD hG W)
      (p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0 g e) := by
  have hU := isScDomain_p1ncgDom hA δ h0 hmono hD hG hW
  have hWd : IsScDomain EU W := by
    have h := (isScDomain_univ EU).inter_isOpen hW
    rwa [univ_inter] at h
  have h1 := IsScSmooth.comp hU hWd hg
    (((ScBanach.const ℂ).prodSndOp EU).isScSmooth hU) (fun p hp => hp.2)
  have h2 := IsScSmooth.of_subset hU inter_subset_left
    (isScSmooth_p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 he)
  exact (h1.add hU h2).congr hU fun p _ => rfl

/-- `p1ncgFillOf g e` is the section over `a = 0` when `g` represents `p1ncF0` on the ball. -/
theorem p1ncgFillOf_ext {g : EU 0 → FU 0} {r : ℝ}
    (hg : ∀ x : EU 0, ‖x‖ < r → (g x).1 = p1ncF0 hA δ h0 hmono hD x) (e : SE 0) :
    P1NCExt hA δ h0 hmono hD r
      fun p => (p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0 g e p).1 := by
  intro x hx
  change (g x + p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e ((0 : ℂ), x)).1 = _
  rw [p1ncgGlue_zero, add_zero]
  exact hg x hx

/-- On the ball where `g` represents `p1ncF0`, `p1ncgFillOf g e` is `p1ncgFill e`. -/
theorem p1ncgFillOf_coe {g : EU 0 → FU 0} {x : EU 0}
    (hg : (g x).1 = p1ncF0 hA δ h0 hmono hD x) (e : SE 0) (a : ℂ) :
    (p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0 g e (a, x)).1 =
      p1ncgFill hA δ h0 hmono hD G hG hδ hδ0 e (a, x) := by
  change (g x).1 + (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e (a, x)).1 = _
  rw [hg]
  rfl

/-- **The hypotheses of `isScSmooth_p1ncgFillOf` can be met**: `g = 0`, `W` the whole space,
`e = 0`. -/
theorem p1ncgFillOf_witness :
    IsScSmooth (p1ncgDom hA δ h0 hmono hD hG univ)
      (p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0 (fun _ => 0) 0) :=
  isScSmooth_p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0 isOpen_univ
    (isScSmooth_const_of_mem_smooth (isScDomain_univ _) (Submodule.zero_mem _))
    (Submodule.zero_mem _)

end Sc

/-! ## 5. The fibre over `a = 0` -/

section Fibre

variable (L : LocalAddition E2 S2)

/-- **`f_{u₀}(η)(y)` is anti-linear for `(j, jStd(u₀(y)))`** where the transport is
invertible. -/
theorem p1ncgFu_mem (η : Section E2 twoSpheres) (y : twoSpheres.S)
    (h : IsUnit (L.transport jStd (p1NFold y) (η y))) :
    p1ncFu L η y ∈ twoSpheres.antiLinearForms jStd (p1NFold y) y := by
  obtain ⟨U, hU⟩ := h
  have hd := (NodalSurface.mem_antiLinearForms jStd twoSpheres).1
    (NodalSurface.dbar_mem_antiLinearForms jStd twoSpheres (p1NPre L η) y)
  have hc := L.transport_comp_J jStd (p1NFold y) (η y)
  rw [← hU] at hc
  have hinv : ∀ x, (↑U⁻¹ : E2 →L[ℝ] E2) ((U : E2 →L[ℝ] E2) x) = x := fun x => by
    change ((↑U⁻¹ * ↑U : E2 →L[ℝ] E2)) x = x
    rw [Units.inv_mul]; rfl
  have hinv' : ∀ x, (U : E2 →L[ℝ] E2) ((↑U⁻¹ : E2 →L[ℝ] E2) x) = x := fun x => by
    change ((↑U * ↑U⁻¹ : E2 →L[ℝ] E2)) x = x
    rw [Units.mul_inv]; rfl
  have hcomm : ∀ x, jStd.J (p1NFold y) ((↑U⁻¹ : E2 →L[ℝ] E2) x) =
      (↑U⁻¹ : E2 →L[ℝ] E2) (jStd.J (p1NPre L η y) x) := fun x => by
    have h1 : (U : E2 →L[ℝ] E2) (jStd.J (p1NFold y) ((↑U⁻¹ : E2 →L[ℝ] E2) x)) =
        jStd.J (p1NPre L η y) x := by
      have h1' := congrArg (fun T : E2 →L[ℝ] E2 => T ((↑U⁻¹ : E2 →L[ℝ] E2) x)) hc
      simp only [ContinuousLinearMap.comp_apply, hinv'] at h1'
      exact h1'
    have h2 := congrArg (↑U⁻¹ : E2 →L[ℝ] E2) h1
    rwa [hinv] at h2
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  change jStd.J (p1NFold y) (Ring.inverse (L.transport jStd (p1NFold y) (η y))
      (twoSpheres.dbar jStd (p1NPre L η) y v)) =
    -(Ring.inverse (L.transport jStd (p1NFold y) (η y))
      (twoSpheres.dbar jStd (p1NPre L η) y (twoSpheres.j.J y v)))
  rw [← hU, Ring.inverse_unit, hcomm, hd v, map_neg]

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **`p1ncF0 x` lies in the fibre at `u₀`**, when `f_{u₀}(η_x)` has representatives and the
transport `Γ(exp_{u₀}(η_x), u₀)` is invertible off the nodes. -/
theorem p1ncgF0_mem_fibre {x : (p1NEuSc hA δ h0 hmono hD) 0}
    (hrep : P1NCHasRep hA δ h0 hmono hD x)
    (hU : ∀ y, (∀ p ∈ twoSpheres.nodes, y ∉ p) →
      IsUnit (p1NLoc.transport jStd (p1NFold y) (p1NEta hA δ h0 hmono hD x y))) :
    p1ncF0 hA δ h0 hmono hD x ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono := by
  rw [fibreSpace_eq_formsSub jStd (p1NAtlas A hA) δ h0 hmono]
  exact ⟨p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x),
    fun y hy => p1ncgFu_mem p1NLoc _ y (hU y hy), p1ncF0_rep hA δ h0 hmono hD hrep⟩

/-- The centre: `p1ncF0 0 = 0` lies in the fibre. -/
theorem p1ncgF0_zero_mem :
    p1ncF0 hA δ h0 hmono hD 0 ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono := by
  rw [p1ncF0_zero]
  exact Submodule.zero_mem _

end Fibre

end GWMemoir

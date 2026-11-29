import GWMemoir.NcNodeMap
import GWMemoir.GlueNodalProps

/-!
# The filled section near a nonconstant nodal map, in the coordinates `(a, η)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.3: (4.2) (p. 102),
(4.18) (p. 116), Propositions 4.23 (p. 118) and 4.25 (p. 121), near a nodal stable map from two
spheres joined at a node, `Q = E`, for the data of `GWMemoir.NcNodeBase`: a smooth centre `u`
which vanishes off the core `{χ = 1}` of a disc away from the node, and a smooth almost complex
structure `J` with `Γ` invertible, read through `J^χ_y(w) = J(u(y) + χ(y)(w − u(y)))`.

## The filled section

With `fGlue (a, η) = T_a η` the filled section at the nodal constant map
(`GWMemoir.GlueProp423`, `T_0 = D`, `T_a = Θ̂_a (D + K_a)` for `0 < |a| < a₀`) and `Ñ` the
nonlinear part of `GWMemoir.NcNodeMap`,

  `f̃(a, η) = T_a η + Ñ(η)`   on `U = {|a| < a₀} ⊂ ℂ ⊕ H^{3,δ₀}_c`.

The nonlinear part is carried by the disc of `χ`, away from the neck: its neck blocks vanish
(`NL_snd`), so the hat operators of the gluing do not see it, and

* **`fN_zero_rep`**: at `a = 0`, `f̃(0, η)` represents `G(η) = ½ (dη + J₀ dη j) + Ñ(η)`, the
  section of `GWMemoir.NcNodeBase` (which is the memoir's section at `u` in the frame `Ψ`, on the
  core and wherever `|η| < r` when `J = J₀` on the ball of radius `r`, `NcNodeData.G_eq_secU`);
* **`fN_of_ne`**: for `0 < |a| < a₀`, `f̃(a, η) = Θ̂_a (D η + K_a η + Ñ(η))`, the shape (4.18)
  with the nonlinear term.

## Main results

* **`isScSmooth_fN`**: `f̃` is sc-smooth on `U`;
* `levelDeriv_fN`: its level derivatives are those of `fGlue` plus `DÑ(η)` on the `η` component;
* **`memoir_proposition_4_25_ncNode`**: Proposition 4.25 for `f̃`, with `A = ℂ × 0`,
  `H = 0 × H^{3,δ₀}_c`, uniformly in `a` near `0`;
* **`memoir_proposition_4_23_2_ncNode`**: bullet (2) of Proposition 4.23 for `f̃`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff glLength glTwist)

/-! ## 1. Sum rule for the chosen derivatives -/

section SumRule

variable {E F : ScBanach} {U V : Set (E 0)}

/-- On a domain with unique differentiability on level `1`, a family `L` satisfying the derivative
condition at `x` is the chosen derivative. -/
lemma ncNode_scDeriv_eq (hU : IsScDomain E U) {f : E 0 → F 0} (hf : IsSc1 U f) {x : E 1}
    (hx : x ∈ E.lvlSet U 1) {L : E 0 →L[ℝ] F 0}
    (h : HasFDerivWithinAt (f ∘ E.toBase 1) (L.comp (E.toBase 1)) (E.lvlSet U 1) x) :
    scDeriv U f x = L := by
  have h1 := (hU.uniqueDiffWithinAt 1 x hx).eq (hf.isSc1With_scDeriv.hasFDerivWithinAt x hx) h
  have hd : Dense (Submodule.span ℝ (range (E.toBase 1)) : Set (E 0)) :=
    Dense.mono Submodule.subset_span (E.denseRange_inclK 0 1)
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨y, rfl⟩
  exact congrArg (fun T : E 1 →L[ℝ] F 0 => T y) h1

/-- **The sum rule for the chosen derivatives.** -/
lemma ncNode_scDeriv_add (hU : IsScDomain E U) {f g : E 0 → F 0} (hf : IsSc1 U f)
    (hg : IsSc1 U g) (hfg : IsSc1 U fun y => f y + g y) {x : E 1} (hx : x ∈ E.lvlSet U 1) :
    scDeriv U (fun y => f y + g y) x = scDeriv U f x + scDeriv U g x := by
  refine ncNode_scDeriv_eq hU hfg hx ?_
  rw [ContinuousLinearMap.add_comp]
  exact (hf.isSc1With_scDeriv.hasFDerivWithinAt x hx).add
    (hg.isSc1With_scDeriv.hasFDerivWithinAt x hx)

/-- The chosen derivative on a smaller domain. -/
lemma ncNode_scDeriv_restrict (hU : IsScDomain E U) (hUV : U ⊆ V) {f : E 0 → F 0}
    (hfU : IsSc1 U f) (hfV : IsSc1 V f) {x : E 1} (hx : x ∈ E.lvlSet U 1) :
    scDeriv U f x = scDeriv V f x :=
  ncNode_scDeriv_eq hU hfU hx
    ((hfV.isSc1With_scDeriv.hasFDerivWithinAt x (hUV hx)).mono fun _ hy => hUV hy)

/-- **The sum rule on every level.** -/
lemma ncNode_levelDeriv_add (hU : IsScDomain E U) (hUV : U ⊆ V) {f g : E 0 → F 0}
    (hf : IsSc1 U f) (hgU : IsSc1 U g) (hgV : IsSc1 V g) (hfg : IsSc1 U fun y => f y + g y)
    {m : ℕ} {x : E (m + 1)} (hx : x ∈ E.lvlSet U (m + 1)) (v : E m) :
    levelDeriv (scDeriv U fun y => f y + g y) m x v =
      levelDeriv (scDeriv U f) m x v + levelDeriv (scDeriv V g) m x v := by
  have hx1 : E.shift.toBase m x ∈ E.lvlSet U 1 := E.mem_lvlSet_shift_toBase.2 hx
  apply F.toBase_injective m
  rw [map_add, hfg.isSc1With_scDeriv.toBase_levelDeriv hx,
    hf.isSc1With_scDeriv.toBase_levelDeriv hx,
    hgV.isSc1With_scDeriv.toBase_levelDeriv (show x ∈ E.lvlSet V (m + 1) from hUV hx),
    ncNode_scDeriv_add hU hf hgU hfg hx1, ncNode_scDeriv_restrict hU hUV hgU hgV hx1]
  rfl

end SumRule

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)

/-! ## 2. The nonlinear part is carried away from the neck -/

/-- Where `χ = 0`, `du = 0` (`u` vanishes near such a point). -/
lemma dForm_u_zero {y : twoSpheres.S} (hy : N.chi y = 0) : dForm N.u y = 0 := by
  have hev : N.u =ᶠ[𝓝 y] fun _ => (0 : E) := by
    have hlt : ∀ᶠ y' in 𝓝 y, N.chi y' < 1 :=
      N.chi.contMDiff.continuous.continuousAt.eventually (gt_mem_nhds (by rw [hy]; exact one_pos))
    filter_upwards [hlt] with y' h'
    exact N.u_zero y' h'.ne
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) N.u y = 0
  rw [hev.mfderiv_eq]
  exact mfderiv_const

lemma formNeckRep_du (J₀ : E →L[ℝ] E) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    formNeckRep A j k (projF J₀ (dForm N.u)) = 0 := by
  funext p
  by_cases hp : A.s0 j ≤ p.1
  · have h0 : projF J₀ (dForm N.u) (twoSpheres.polar (A.hol j) p) = 0 := by
      simp only [projF, twist, Pi.smul_apply, Pi.add_apply, N.dForm_u_zero (N.chi_polar j p hp),
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, smul_zero]
    simp only [formNeckRep, NodalSurface.formInPolar, h0, Pi.zero_apply]
    refine mul_eq_zero_of_right _ ?_
    erw [_root_.zero_apply, map_zero]
    exact map_zero (crd k)
  · have h : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hp])
    simp [formNeckRep, h]

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

include hsm in
/-- **The neck blocks of `Ñ` vanish.** -/
theorem NL_snd (v : (blocks A δ h0 hmono) 0) : (N.NL G δ h0 hmono hA hδ 0 v).2 = 0 := by
  have hcu : IsContSection (fun _ : twoSpheres.S => (0 : E)) N.u :=
    isContSection_of_const (fun _ => rfl) N.u_smooth.continuous
  have hru := N.isRep_Pu δ h0 hmono hA hδ
  have hD :
      (linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 N.J0 (N.Pu δ h0 hmono hA hδ 0)).2 = 0 := by
    rw [linOpNL_zero]
    funext jk
    apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    apply Lp.ext
    have h := neckRowN_rep G hsm hcu hru N.J0 jk.1 jk.2
    rw [N.formNeckRep_du] at h
    filter_upwards [h, val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)] with x h1 h2
    exact h1.trans h2.symm
  have ea : ∀ x y : (fibreBlocks A δ h0 hmono) 0, (x + y).2 = x.2 + y.2 := fun _ _ => rfl
  have es : ∀ (c : ℝ) (x : (fibreBlocks A δ h0 hmono) 0), (c • x).2 = c • x.2 := fun _ _ => rfl
  unfold NL
  rw [ea, hD, es, ea, N.mulFormL_snd, N.mulFormL_snd, add_zero, smul_zero, add_zero]

/-! ## 3. The filled section -/

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => glueU N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG

/-- `(a, η) ↦ Ñ(η)` on `ℂ ⊕ H^{3,δ₀}_c`. -/
def nP (p : (linFamDom SE) 0) : SF 0 := N.nS hsm G δ h0 hmono hA hδ hδ0 hG p.2

/-- **The filled section near the nonconstant nodal map**: `f̃(a, η) = T_a η + Ñ(η)`. -/
def fN (p : (linFamDom SE) 0) : SF 0 :=
  fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG p + N.nP hsm G δ h0 hmono hA hδ hδ0 hG p

lemma levelMap_nP (m : ℕ) (p : (linFamDom SE) m) :
    levelMap (N.nP hsm G δ h0 hmono hA hδ hδ0 hG) m p = N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m p.2 :=
  levelMap_eq_of_toBase_eq (by
    rw [linFamDom_toBase]
    exact N.toBase_nSn hsm G δ h0 hmono hA hδ hδ0 hG m p.2)

lemma mapsTo_level_nP (m : ℕ) (p : (linFamDom SE) m) :
    N.nP hsm G δ h0 hmono hA hδ hδ0 hG ((linFamDom SE).toBase m p) ∈ range ((SF).toBase m) :=
  ⟨N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m p.2, by
    rw [linFamDom_toBase]
    exact N.toBase_nSn hsm G δ h0 hmono hA hδ hδ0 hG m p.2⟩

lemma contDiff_levelMap_nP (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (N.nP hsm G δ h0 hmono hA hδ hδ0 hG) m) := by
  rw [funext (N.levelMap_nP hsm G δ h0 hmono hA hδ hδ0 hG m)]
  exact (N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).comp contDiff_snd

lemma isScSmooth_nP : IsScSmooth univ (N.nP hsm G δ h0 hmono hA hδ hδ0 hG) :=
  ncMap_isScSmooth_of (N.mapsTo_level_nP hsm G δ h0 hmono hA hδ hδ0 hG)
    (N.contDiff_levelMap_nP hsm G δ h0 hmono hA hδ hδ0 hG)

lemma levelDeriv_nP (m : ℕ) (x : (linFamDom SE) (m + 1)) (h : (linFamDom SE) m) :
    levelDeriv (scDeriv univ (N.nP hsm G δ h0 hmono hA hδ hδ0 hG)) m x h =
      fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) ((linFamDom SE).incl m x).2 h.2 := by
  rw [ncMap_levelDeriv_of (N.mapsTo_level_nP hsm G δ h0 hmono hA hδ hδ0 hG)
    (N.contDiff_levelMap_nP hsm G δ h0 hmono hA hδ hδ0 hG),
    funext (N.levelMap_nP hsm G δ h0 hmono hA hδ hδ0 hG m)]
  have hd := (((N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).differentiable (by simp))
    ((linFamDom SE).incl m x).2).hasFDerivAt
  exact congrArg (fun L => L h) (hd.comp ((linFamDom SE).incl m x) hasFDerivAt_snd).fderiv

lemma isScDomain_UU : IsScDomain (linFamDom SE) UU := isScDomain_linFamU

/-- **The filled section `f̃` is sc-smooth** on `U = {|a| < a₀}`. -/
theorem isScSmooth_fN : IsScSmooth UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG) :=
  (isScSmooth_fGlue_std N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG).add
    (N.isScDomain_UU hsm G δ h0 hmono hA hδ hδ0 hG)
    ((N.isScSmooth_nP hsm G δ h0 hmono hA hδ hδ0 hG).of_subset
      (N.isScDomain_UU hsm G δ h0 hmono hA hδ hδ0 hG) (subset_univ _))

/-- **The level derivatives of `f̃`**: those of `fGlue`, plus `DÑ(η)` on the `η` component. -/
theorem levelDeriv_fN {m : ℕ} {x : (linFamDom SE) (m + 1)}
    (hx : x ∈ (linFamDom SE).lvlSet UU (m + 1)) (h : (linFamDom SE) m) :
    levelDeriv (scDeriv UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG)) m x h =
      levelDeriv (scDeriv UU (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG)) m x h +
        fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) ((linFamDom SE).incl m x).2 h.2 := by
  rw [← N.levelDeriv_nP hsm G δ h0 hmono hA hδ hδ0 hG]
  exact ncNode_levelDeriv_add (N.isScDomain_UU hsm G δ h0 hmono hA hδ hδ0 hG) (subset_univ _)
    (isScSmooth_fGlue_std N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG).isSc1
    ((N.isScSmooth_nP hsm G δ h0 hmono hA hδ hδ0 hG).of_subset
      (N.isScDomain_UU hsm G δ h0 hmono hA hδ hδ0 hG) (subset_univ _)).isSc1
    (N.isScSmooth_nP hsm G δ h0 hmono hA hδ hδ0 hG).isSc1
    (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG).isSc1 hx h

/-! ## 4. The section at `a = 0` and for `0 < |a| < a₀` -/

/-- **At `a = 0`, `f̃(0, η)` represents `G(η) = ½ (dη + J₀ dη j) + Ñ(η)`** whenever `x`
represents a continuous section `η`. -/
theorem fN_zero_rep {η : Section E twoSpheres}
    (hc : IsContSection (fun _ : twoSpheres.S => (0 : E)) η) (x : SE 0) (hr : IsRep η x.1) :
    IsFormRep (N.G η) (N.fN hsm G δ h0 hmono hA hδ hδ0 hG ((0 : ℂ), x)).1 := by
  have h1 := isFormRep_linOpN twoSpheres_chartsOnto hsm G hc hr N.J0
  have h2 := N.nS_rep hsm G δ h0 hmono hA hδ hδ0 hG hc x hr
  have e : N.G η = projF N.J0 (dForm η) + N.Nform η := by
    rw [Nform, add_sub_cancel]
  rw [e]
  have e2 : (N.fN hsm G δ h0 hmono hA hδ hδ0 hG ((0 : ℂ), x)).1 =
      linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0 x.1 +
        (N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1 := by
    change (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ((0 : ℂ), x)).1 + _ = _
    rw [fGlue_zero, crScN_lvl]
    change linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 (N.D.acs.J 0) x.1 + _ = _
    rw [linOpNL_zero]
    rfl
  rw [e2]
  exact h1.add h2

include hsm in
lemma glTheta_NL {a : ℂ} (v : (blocks A δ h0 hmono) 0) :
    glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
      (N.NL G δ h0 hmono hA hδ 0 v) = 0 := by
  set w := N.NL G δ h0 hmono hA hδ 0 v
  have hF : ∀ jk', glFibNeck δ h0 hmono 0 jk' w = 0 := fun jk' => by
    change w.2 jk' = 0
    rw [N.NL_snd hsm G δ h0 hmono hA hδ v]
    rfl
  have hP : ∀ k, glP δ h0 hmono (glNodeX A) 0 k w = 0 := fun k => by
    rw [glP, ContinuousLinearMap.comp_apply, hF, map_zero]
  have hN : ∀ k, glN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0 k w = 0 := fun k => by
    rw [glN, _root_.neg_apply, ContinuousLinearMap.comp_apply, hF, map_zero, neg_zero]
  have hTP : ∀ k, glTP δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
      (glNodeY A) 0 k w = 0 := fun k => by
    rw [glTP, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hP, hN, map_zero, map_zero]
    exact add_zero _
  have hTN : ∀ k, glTN δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
      (glNodeY A) 0 k w = 0 := fun k => by
    rw [glTN, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hP, hN, map_zero, map_zero]
    exact add_zero _
  refine Prod.ext rfl (funext fun jk => ?_)
  change glThetaBlk δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
    0 jk w = 0
  unfold glThetaBlk
  split_ifs
  · rw [ContinuousLinearMap.comp_apply, hTP, map_zero]
  · rw [_root_.neg_apply, ContinuousLinearMap.comp_apply, hTN, map_zero, neg_zero]
  · rfl

/-- **For `0 < |a| < a₀`, `f̃(a, η) = Θ̂_a (D η + K_a η + Ñ(η))`**: the shape (4.18) of the filled
section, with the nonlinear term, which the hat operators of the gluing do not see. -/
theorem fN_of_ne {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (x : SE 0) :
    N.fN hsm G δ h0 hmono hA hδ hδ0 hG (a, x) =
      (hatScale N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator 0
        ((crScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG +
          (glueK N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator) 0 x +
            N.nS hsm G δ h0 hmono hA hδ hδ0 hG x) := by
  apply Subtype.ext
  change (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG (a, x)).1 +
    (N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1 = _
  rw [fGlue_of_ne N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0, filledOp_val]
  change _ = ((crScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG 0 x).1 +
      (fibreBlocks A δ h0 hmono).incl 0 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
        (glTwist a) (glNodeX A) (glNodeY A) 0 x.1) +
      (N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1) +
    (1 : ℝ) • glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
      (glNodeY A) 0 ((crScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG 0 x).1 +
        (fibreBlocks A δ h0 hmono).incl 0 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
          (glTwist a) (glNodeX A) (glNodeY A) 0 x.1) +
        (N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1)
  have hθ := N.glTheta_NL hsm G δ h0 hmono hA hδ (a := a) x.1
  change glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
    (N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1 = 0 at hθ
  simp only [map_add, hθ, add_zero, smul_add]
  abel

/-! ## 5. Propositions 4.25 and 4.23 (2) -/

/-- **Memoir Proposition 4.25, p. 121, near the nonconstant nodal map**, for the filled section
`f̃(a, η) = T_a η + Ñ(η)`, with `A = ℂ × 0` and `H = 0 × H^{3,δ₀}_c`: for every `λ > 0`,
`|[D₂f̃(a, 0) − D₂f̃(a, η)] h|_m ≤ λ |h|_m` for `|a|` and `|η|_m` small, uniformly in `a`. -/
theorem memoir_proposition_4_25_ncNode :
    Prop_4_25 UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG) (linFamA SE) (linFamH SE) := by
  intro m lam hlam
  obtain ⟨r1, hr1, H1⟩ := memoir_proposition_4_25_glue_std N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
    m (lam / 2) (by positivity)
  have hc : Continuous (fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m)) :=
    (N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).continuous_fderiv (by simp)
  obtain ⟨r2, hr2, H2⟩ := Metric.continuous_iff.1 hc 0 (lam / 2) (by positivity)
  refine ⟨min r1 r2, lt_min hr1 hr2, fun a ha har haU η hη hηr haηU h hh => ?_⟩
  have ha2 : ((linFamDom SE).incl m a).2 = 0 := by
    apply (SE).toBase_injective m
    have h1 : ((linFamDom SE).toBase (m + 1) a).2 = 0 :=
      (Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 ha).2
    have h2 : ((linFamDom SE).toBase (m + 1) a).2 =
        (SE).toBase m ((linFamDom SE).incl m a).2 := by
      rw [show (linFamDom SE).toBase (m + 1) a = (linFamDom SE).toBase m ((linFamDom SE).incl m a)
        from rfl, linFamDom_toBase]
    rw [map_zero, ← h2, h1]
  have hd := H2 ((linFamDom SE).incl m (a + η)).2 (by
    rw [dist_eq_norm, sub_zero, map_add, Prod.snd_add, ha2, zero_add]
    exact lt_of_le_of_lt (norm_snd_le _) (lt_of_lt_of_le hηr (min_le_right _ _)))
  have h1 := H1 a ha (lt_of_lt_of_le har (min_le_left _ _)) haU η hη
    (lt_of_lt_of_le hηr (min_le_left _ _)) haηU h hh
  rw [N.levelDeriv_fN hsm G δ h0 hmono hA hδ hδ0 hG haU,
    N.levelDeriv_fN hsm G δ h0 hmono hA hδ hδ0 hG haηU, ha2]
  rw [dist_comm, dist_eq_norm] at hd
  have h3 : ‖fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) 0 h.2 -
      fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) ((linFamDom SE).incl m (a + η)).2 h.2‖ ≤
      lam / 2 * ‖h‖ := by
    rw [← _root_.sub_apply]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    exact mul_le_mul hd.le (norm_snd_le h) (norm_nonneg _) (by positivity)
  calc _ = ‖(levelDeriv (scDeriv UU (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG)) m a h -
          levelDeriv (scDeriv UU (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG)) m (a + η) h) +
        (fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) 0 h.2 -
          fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m)
            ((linFamDom SE).incl m (a + η)).2 h.2)‖ := by congr 1; abel
    _ ≤ lam / 2 * ‖h‖ + lam / 2 * ‖h‖ := (norm_add_le _ _).trans (add_le_add h1 h3)
    _ = lam * ‖h‖ := by ring

/-- **Bullet (2) of Proposition 4.23 near the nonconstant nodal map**: for `a ∈ ℂ × 0` small,
`η ↦ f̃(a + η)` is `C¹` on every level along `H = 0 × H^{3,δ₀}_c`. -/
theorem memoir_proposition_4_23_2_ncNode : ∀ m : ℕ, ∃ r > 0, ∀ a : (linFamDom SE) m,
    (linFamDom SE).toBase m a ∈ linFamA SE → ‖(linFamDom SE).toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : (linFamDom SE).levelSub (linFamH SE) m =>
      levelMap (N.fN hsm G δ h0 hmono hA hδ hδ0 hG) m (a + η))
      {η | a + (η : (linFamDom SE) m) ∈ (linFamDom SE).lvlSet UU m} := by
  intro m
  obtain ⟨r, hr, H⟩ :=
    (memoir_proposition_4_23_glue_std N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG).2.1 m
  refine ⟨r, hr, fun a ha har => ?_⟩
  have hG' := H a ha har
  have hN : ContDiffOn ℝ 1 (fun η : (linFamDom SE).levelSub (linFamH SE) m =>
      levelMap (N.nP hsm G δ h0 hmono hA hδ hδ0 hG) m (a + η))
      {η | a + (η : (linFamDom SE) m) ∈ (linFamDom SE).lvlSet UU m} :=
    (((N.contDiff_levelMap_nP hsm G δ h0 hmono hA hδ hδ0 hG m).comp (contDiff_const.add
      ((linFamDom SE).levelSub (linFamH SE) m).subtypeL.contDiff)).of_le (by simp)).contDiffOn
  refine (hG'.add hN).congr fun η hη => ?_
  have hs0 := (isScSmooth_fGlue_std N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG).isSc1.isSc0
  refine levelMap_eq_of_toBase_eq ?_
  rw [map_add, hs0.toBase_levelMap hη,
    toBase_levelMap (N.mapsTo_level_nP hsm G δ h0 hmono hA hδ hδ0 hG m _)]
  rfl

end NcNodeData

end GWMemoir

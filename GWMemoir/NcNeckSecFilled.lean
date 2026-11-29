import GWMemoir.NcNeckSecBase
import GWMemoir.NcNeckSecFam
import GWMemoir.NcNodeFilled

/-!
# The filled section near a nodal map nonconstant near the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.3: (4.2) (p. 102),
(4.18) (p. 116), Propositions 4.23 (p. 118) and 4.25 (p. 121), for the data of
`GWMemoir.NcNeckSecBase`: the centre `u = u_c + u_n`, with `u_c` on the core and `u_n`
nonconstant near the node.

## The filled section

By `NcNeckSecData.Gs_eq`, with `c = Γ(u_n, 0)⁻¹ − 1`, `C = 1 + c`, `Z = −Z_c` (`Z_c` as in
`GWMemoir.NcNeckLin`) and `Ñ_c` the nonlinear part of `GWMemoir.NcNodeMap` for the core data,

  `G(η) = D(Cη) + K_Z η + Ñ_c(η) + G_n`,   `G_n = D(C u_n) + K_Z u_n`

(at a differentiable `η`).  With the family `S_a = Θ̂_a ((D + K_a) ∘ C + K_Z)` of
`GWMemoir.NcNeckSecFam`, the filled section is

  `f̃(a, η) = S_a η + Ñ_c(η) + G_n`   on `U = {|a| < a₀} ⊂ ℂ ⊕ H^{3,δ₀}_c`   (`fS`).

`Ñ_c` has neck blocks `0`, so `Θ̂_a` does not see it, and for `0 < |a| < a₀`

  `f̃(a, η) = Θ̂_a ((D + K_a)(Cη) + K_Z η + Ñ_c(η)) + G_n`   (`fS_of_small`):

the shape (4.18), the section read in the frame `C` near the node, with `G_n` the value at
`η = 0` of the part coming from `u_n`.

## Main results

* **`isScSmooth_fS`**: `f̃` is sc-smooth on `U`;
* **`fS_zero_rep`**: at `a = 0`, `f̃(0, η)` represents the section `G(η)` of
  `GWMemoir.NcNeckSecBase` at every continuous `η` with a representative which is differentiable
  at every point (in particular every smooth `η`);
* **`memoir_proposition_4_25_ncNeckSec`**: Proposition 4.25 for `f̃`;
* **`memoir_proposition_4_23_2_ncNeckSec`**: bullet (2) of Proposition 4.23 for `f̃`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNeckSecData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (S : NcNeckSecData E A)

/-! ## 1. The coefficients -/

section Coef

variable (hsm : NeckSmooth A) (hA : IsStdNeck A)

include hsm hA in
/-- `Z = −Z_c` has decay on the necks. -/
lemma hZ : NcNeckZ A (-NcNodeData.ncDerZC (S.N.D.acs.J 0) S.c) :=
  ncNeckZ_neg (ncNeck_ZC_ncNeckZ hA hsm (S.N.D.acs.J 0) S.c_mat.1)

/-- `Z = −Z_c` is anti-linear for `J₀`. -/
lemma hZa : NcFrAntiZ (S.N.D.acs.J 0) (-NcNodeData.ncDerZC (S.N.D.acs.J 0) S.c) :=
  ncNeckAnti_neg (ncNeck_ZC_anti _ (S.N.D.acs.sq 0))

end Coef

/-! ## 2. The value at `η = 0` coming from `u_n` -/

section Value

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => glueU S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The family** `S_a = Θ̂_a ((D + K_a) ∘ C + K_Z)` with the coefficients of `u_n`. -/
abbrev fam (a : ℂ) : ScOperator SE SF :=
  ncSecFam S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG S.c_mat S.c'_mat (ncNeckFrame_inv S.N.D)
    (ncNeckFrame_inv' S.N.D) (S.hZ hsm hA) S.hZa a

/-- The blocks of `u_n` on level `n`. -/
abbrev pB (n : ℕ) : (blocks A δ h0 hmono) n := smoothBlocks2L δ h0 hmono S.un_smooth hA n (hδ n)

lemma toBase_pB (n : ℕ) :
    (blocks A δ h0 hmono).toBase n (S.pB δ h0 hmono hA hδ n) = S.pB δ h0 hmono hA hδ 0 :=
  (toBase_smoothBlocks2L δ h0 hmono S.un_smooth hA n (hδ n) (hδ 0)).trans
    (toBase_smoothBlocks2L δ h0 hmono S.un_smooth hA 0 (hδ 0) (hδ 0)).symm

lemma isRep_pB : IsRep S.un (S.pB δ h0 hmono hA hδ 0) := by
  have h := isRep_smoothBlocks2 δ h0 hmono S.un_smooth hA (hδ 0)
  rwa [← toBase_smoothBlocks2L δ h0 hmono S.un_smooth hA 0 (hδ 0) (hδ 0)] at h

lemma isContSection_un : IsContSection (fun _ : twoSpheres.S => (0 : E)) S.un :=
  isContSection_of_const (fun _ => rfl) S.un_smooth.continuous

lemma pB_mem : S.pB δ h0 hmono hA hδ 0 ∈ sectionSpace A δ h0 hmono := by
  refine Submodule.le_topologicalClosure _ ⟨S.un, S.isContSection_un, fun x y hxy => ?_,
    S.isRep_pB δ h0 hmono hA hδ⟩
  rw [S.un_nodal x ⟨_, hxy, Sym2.mem_mk_left x y⟩, S.un_nodal y ⟨_, hxy, Sym2.mem_mk_right x y⟩]

lemma pB_mem_level (n : ℕ) :
    S.pB δ h0 hmono hA hδ n ∈ (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, S.toBase_pB]
  exact S.pB_mem δ h0 hmono hA hδ

/-- `u_n` as a point of level `n` of `H^{3,δ₀}_c`. -/
def pS (n : ℕ) : SE n := ⟨S.pB δ h0 hmono hA hδ n, S.pB_mem_level δ h0 hmono hA hδ n⟩

lemma toBase_pS (n : ℕ) : (SE).toBase n (S.pS hsm G δ h0 hmono hA hδ hδ0 hG n) =
    S.pS hsm G δ h0 hmono hA hδ hδ0 hG 0 := by
  apply Subtype.ext
  rw [S.N.secScN_coe_toBase hsm G δ h0 hmono hA hδ hδ0 hG]
  exact S.toBase_pB δ h0 hmono hA hδ n

/-- **`G_n = D(C u_n) + K_Z u_n`** on level `n`. -/
def gN (n : ℕ) : SF n :=
  S.fam hsm G δ h0 hmono hA hδ hδ0 hG 0 n (S.pS hsm G δ h0 hmono hA hδ hδ0 hG n)

lemma toBase_gN (n : ℕ) : (SF).toBase n (S.gN hsm G δ h0 hmono hA hδ hδ0 hG n) =
    S.gN hsm G δ h0 hmono hA hδ hδ0 hG 0 := by
  rw [gN, ScOperator.toBase_comm, S.toBase_pS]
  rfl

/-- **`G_n` represents `½ (C du_n + J₀ C du_n j)`.** -/
theorem gN_rep : IsFormRep (projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp
    (dForm S.un y))) (S.gN hsm G δ h0 hmono hA hδ hδ0 hG 0).1 := by
  rw [gN, fam, ncSecFam_zero_val]
  exact ncNeck_isFormRep_lin S.N.D.acs hsm G δ h0 hmono hA hδ S.c_mat S.isContSection_un
    (fun y => (S.un_smooth y).mdifferentiableAt (by simp)) (S.isRep_pB δ h0 hmono hA hδ)

end Value

/-! ## 3. The nonlinear part with the value from `u_n` -/

section Map

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => glueU S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG

/-- `η ↦ Ñ_c(η) + G_n` on level `n`. -/
def nSn (n : ℕ) (x : SE n) : SF n :=
  S.N.nSn hsm G δ h0 hmono hA hδ hδ0 hG n x + S.gN hsm G δ h0 hmono hA hδ hδ0 hG n

/-- `η ↦ Ñ_c(η) + G_n`. -/
def nS (x : SE 0) : SF 0 := S.nSn hsm G δ h0 hmono hA hδ hδ0 hG 0 x

lemma toBase_nSn (n : ℕ) (x : SE n) :
    (SF).toBase n (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG n x) =
      S.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase n x) := by
  rw [nSn, map_add, S.N.toBase_nSn, S.toBase_gN]
  rfl

lemma levelMap_eq_nS (n : ℕ) (x : SE n) :
    levelMap (S.nS hsm G δ h0 hmono hA hδ hδ0 hG) n x = S.nSn hsm G δ h0 hmono hA hδ hδ0 hG n x :=
  levelMap_eq_of_toBase_eq (S.toBase_nSn hsm G δ h0 hmono hA hδ hδ0 hG n x)

lemma mapsTo_level_nS (m : ℕ) (x : SE m) :
    S.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase m x) ∈ range ((SF).toBase m) :=
  ⟨S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m x, S.toBase_nSn hsm G δ h0 hmono hA hδ hδ0 hG m x⟩

theorem contDiff_nSn (n : ℕ) : ContDiff ℝ ∞ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG n) :=
  (S.N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG n).add contDiff_const

theorem contDiff_levelMap_nS (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (S.nS hsm G δ h0 hmono hA hδ hδ0 hG) m) := by
  rw [funext (S.levelMap_eq_nS hsm G δ h0 hmono hA hδ hδ0 hG m)]
  exact S.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m

/-- `(a, η) ↦ Ñ_c(η) + G_n` on `ℂ ⊕ H^{3,δ₀}_c`. -/
def nP (p : (linFamDom SE) 0) : SF 0 := S.nS hsm G δ h0 hmono hA hδ hδ0 hG p.2

lemma levelMap_nP (m : ℕ) (p : (linFamDom SE) m) :
    levelMap (S.nP hsm G δ h0 hmono hA hδ hδ0 hG) m p =
      S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m p.2 :=
  levelMap_eq_of_toBase_eq (by
    rw [linFamDom_toBase]
    exact S.toBase_nSn hsm G δ h0 hmono hA hδ hδ0 hG m p.2)

lemma mapsTo_level_nP (m : ℕ) (p : (linFamDom SE) m) :
    S.nP hsm G δ h0 hmono hA hδ hδ0 hG ((linFamDom SE).toBase m p) ∈ range ((SF).toBase m) :=
  ⟨S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m p.2, by
    rw [linFamDom_toBase]
    exact S.toBase_nSn hsm G δ h0 hmono hA hδ hδ0 hG m p.2⟩

lemma contDiff_levelMap_nP (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (S.nP hsm G δ h0 hmono hA hδ hδ0 hG) m) := by
  rw [funext (S.levelMap_nP hsm G δ h0 hmono hA hδ hδ0 hG m)]
  exact (S.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).comp contDiff_snd

lemma isScSmooth_nP : IsScSmooth univ (S.nP hsm G δ h0 hmono hA hδ hδ0 hG) :=
  ncMap_isScSmooth_of (S.mapsTo_level_nP hsm G δ h0 hmono hA hδ hδ0 hG)
    (S.contDiff_levelMap_nP hsm G δ h0 hmono hA hδ hδ0 hG)

lemma levelDeriv_nP (m : ℕ) (x : (linFamDom SE) (m + 1)) (h : (linFamDom SE) m) :
    levelDeriv (scDeriv univ (S.nP hsm G δ h0 hmono hA hδ hδ0 hG)) m x h =
      fderiv ℝ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) ((linFamDom SE).incl m x).2 h.2 := by
  rw [ncMap_levelDeriv_of (S.mapsTo_level_nP hsm G δ h0 hmono hA hδ hδ0 hG)
    (S.contDiff_levelMap_nP hsm G δ h0 hmono hA hδ hδ0 hG),
    funext (S.levelMap_nP hsm G δ h0 hmono hA hδ hδ0 hG m)]
  have hd := (((S.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).differentiable (by simp))
    ((linFamDom SE).incl m x).2).hasFDerivAt
  exact congrArg (fun L => L h) (hd.comp ((linFamDom SE).incl m x) hasFDerivAt_snd).fderiv

/-! ## 4. The filled section -/

/-- **The filled section near the map nonconstant near the node**:
`f̃(a, η) = S_a η + Ñ_c(η) + G_n`. -/
def fS (p : (linFamDom SE) 0) : SF 0 :=
  linFamMap (S.fam hsm G δ h0 hmono hA hδ hδ0 hG) p + S.nP hsm G δ h0 hmono hA hδ hδ0 hG p

lemma isScSmooth_fam :
    IsScSmooth UU (linFamMap (S.fam hsm G δ h0 hmono hA hδ hδ0 hG)) :=
  isScSmooth_ncSecFam S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG S.c_mat S.c'_mat
    (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D) (S.hZ hsm hA) S.hZa

/-- **The filled section is sc-smooth** on `U = {|a| < a₀}`. -/
theorem isScSmooth_fS : IsScSmooth UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG) :=
  (S.isScSmooth_fam hsm G δ h0 hmono hA hδ hδ0 hG).add isScDomain_linFamU
    ((S.isScSmooth_nP hsm G δ h0 hmono hA hδ hδ0 hG).of_subset isScDomain_linFamU (subset_univ _))

/-- **The level derivatives of `f̃`**: those of the family, plus `DÑ_c(η)` on the `η` component. -/
theorem levelDeriv_fS {m : ℕ} {x : (linFamDom SE) (m + 1)}
    (hx : x ∈ (linFamDom SE).lvlSet UU (m + 1)) (h : (linFamDom SE) m) :
    levelDeriv (scDeriv UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG)) m x h =
      levelDeriv (scDeriv UU (linFamMap (S.fam hsm G δ h0 hmono hA hδ hδ0 hG))) m x h +
        fderiv ℝ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) ((linFamDom SE).incl m x).2 h.2 := by
  rw [← S.levelDeriv_nP hsm G δ h0 hmono hA hδ hδ0 hG]
  exact ncNode_levelDeriv_add isScDomain_linFamU (subset_univ _)
    (S.isScSmooth_fam hsm G δ h0 hmono hA hδ hδ0 hG).isSc1
    ((S.isScSmooth_nP hsm G δ h0 hmono hA hδ hδ0 hG).of_subset isScDomain_linFamU
      (subset_univ _)).isSc1
    (S.isScSmooth_nP hsm G δ h0 hmono hA hδ hδ0 hG).isSc1
    (S.isScSmooth_fS hsm G δ h0 hmono hA hδ hδ0 hG).isSc1 hx h

/-! ## 5. The section at `a = 0` and for `0 < |a| < a₀` -/

lemma projF_frame_add (J₀ : E →L[ℝ] E) (L L' : Form E twoSpheres) :
    projF J₀ (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp (L y + L' y)) =
      projF J₀ (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp (L y)) +
        projF J₀ (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp (L' y)) := by
  funext y
  ext v : 1
  simp only [projF, twist, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    smul_apply, add_apply, map_add]
  module

/-- **At `a = 0`, `f̃(0, η)` represents the section `G(η)`** of `GWMemoir.NcNeckSecBase`, for
`x` the representative of a continuous section `η` differentiable at every point. -/
theorem fS_zero_rep {η : Section E twoSpheres}
    (hc : IsContSection (fun _ : twoSpheres.S => (0 : E)) η)
    (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y) (x : SE 0) (hr : IsRep η x.1) :
    IsFormRep (S.Gs η) (S.fS hsm G δ h0 hmono hA hδ hδ0 hG ((0 : ℂ), x)).1 := by
  have h1 : IsFormRep (projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp
      (dForm η y))) (S.fam hsm G δ h0 hmono hA hδ hδ0 hG 0 0 x).1 := by
    rw [fam, ncSecFam_zero_val]
    exact ncNeck_isFormRep_lin S.N.D.acs hsm G δ h0 hmono hA hδ S.c_mat hc hd hr
  have h2 := S.N.nS_rep hsm G δ h0 hmono hA hδ hδ0 hG hc x hr
  have h3 := S.gN_rep hsm G δ h0 hmono hA hδ hδ0 hG
  have hdf : dForm (η + S.un) = fun y => dForm η y + dForm S.un y := funext fun y =>
    mfderiv_add (hd y) ((S.un_smooth y).mdifferentiableAt (by simp))
  have e : S.Gs η = projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp
      (dForm η y)) + (S.N.Nform η + projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E +
        S.c y).comp (dForm S.un y))) := by
    rw [S.Gs_eq, hdf, S.projF_frame_add, NcNodeData.Nform]
    abel
  rw [e]
  exact h1.add (h2.add h3)

include hsm in
lemma hatScale_nS {a : ℂ} (h : GlueSmall hG a) (x : SE 0) :
    hatScale S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 0
      (S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x) = S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x := by
  apply Subtype.ext
  change (S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1 + (1 : ℝ) • glTheta δ h0 hmono
    Neck.isCutoff_stdCutoff (Neck.glLength a) (Neck.glTwist a) (glNodeX A) (glNodeY A) 0
      (S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1 = _
  have hθ := S.N.glTheta_NL hsm G δ h0 hmono hA hδ (a := a) x.1
  change glTheta δ h0 hmono Neck.isCutoff_stdCutoff (Neck.glLength a) (Neck.glTwist a)
    (glNodeX A) (glNodeY A) 0 (S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1 = 0 at hθ
  rw [hθ, smul_zero, add_zero]

/-- **For `0 < |a| < a₀`, `f̃(a, η) = Θ̂_a ((D + K_a)(Cη) + K_Z η + Ñ_c(η)) + G_n`**: the shape
(4.18) in the frame `C`, with the nonlinear part of the core, which `Θ̂_a` does not see. -/
theorem fS_of_small {a : ℂ} (h : GlueSmall hG a) (x : SE 0) :
    S.fS hsm G δ h0 hmono hA hδ hδ0 hG (a, x) =
      hatScale S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 0
        (ncSecS S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG S.c_mat S.c'_mat
          (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D) (S.hZ hsm hA) S.hZa a 0 x +
          S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x) + S.gN hsm G δ h0 hmono hA hδ hδ0 hG 0 := by
  rw [map_add, S.hatScale_nS hsm G δ h0 hmono hA hδ hδ0 hG h]
  change ncSecFam S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG S.c_mat S.c'_mat
    (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D) (S.hZ hsm hA) S.hZa a 0 x +
      (S.N.nSn hsm G δ h0 hmono hA hδ hδ0 hG 0 x + S.gN hsm G δ h0 hmono hA hδ hδ0 hG 0) = _
  rw [ncSecFam, dif_pos h, ScOperator.comp_apply, ScIso.toScOperator_apply, add_assoc]
  rfl

/-! ## 6. Propositions 4.25 and 4.23 (2) -/

/-- **Memoir Proposition 4.25, p. 121, near the map nonconstant near the node**, for the filled
section `f̃(a, η) = S_a η + Ñ_c(η) + G_n`, with `A = ℂ × 0` and `H = 0 × H^{3,δ₀}_c`: for every
`λ > 0`, `|[D₂f̃(a, 0) − D₂f̃(a, η)] h|_m ≤ λ |h|_m` for `|a|` and `|η|_m` small. -/
theorem memoir_proposition_4_25_ncNeckSec :
    Prop_4_25 UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG) (linFamA SE) (linFamH SE) := by
  intro m lam hlam
  obtain ⟨r1, hr1, H1⟩ := memoir_proposition_4_25_ncSecLin S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
    S.c_mat S.c'_mat (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D) (S.hZ hsm hA) S.hZa
    m (lam / 2) (by positivity)
  have hc : Continuous (fderiv ℝ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m)) :=
    (S.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).continuous_fderiv (by simp)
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
  rw [S.levelDeriv_fS hsm G δ h0 hmono hA hδ hδ0 hG haU,
    S.levelDeriv_fS hsm G δ h0 hmono hA hδ hδ0 hG haηU, ha2]
  rw [dist_comm, dist_eq_norm] at hd
  have h3 : ‖fderiv ℝ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) 0 h.2 -
      fderiv ℝ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) ((linFamDom SE).incl m (a + η)).2 h.2‖ ≤
      lam / 2 * ‖h‖ := by
    rw [← _root_.sub_apply]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    exact mul_le_mul hd.le (norm_snd_le h) (norm_nonneg _) (by positivity)
  calc _ = ‖(levelDeriv (scDeriv UU (linFamMap (S.fam hsm G δ h0 hmono hA hδ hδ0 hG))) m a h -
          levelDeriv (scDeriv UU (linFamMap (S.fam hsm G δ h0 hmono hA hδ hδ0 hG))) m (a + η) h) +
        (fderiv ℝ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) 0 h.2 -
          fderiv ℝ (S.nSn hsm G δ h0 hmono hA hδ hδ0 hG m)
            ((linFamDom SE).incl m (a + η)).2 h.2)‖ := by congr 1; abel
    _ ≤ lam / 2 * ‖h‖ + lam / 2 * ‖h‖ := (norm_add_le _ _).trans (add_le_add h1 h3)
    _ = lam * ‖h‖ := by ring

/-- **Bullet (2) of Proposition 4.23 near the map nonconstant near the node**: for `a ∈ ℂ × 0`
small, `η ↦ f̃(a + η)` is `C¹` on every level along `H = 0 × H^{3,δ₀}_c`. -/
theorem memoir_proposition_4_23_2_ncNeckSec : ∀ m : ℕ, ∃ r > 0, ∀ a : (linFamDom SE) m,
    (linFamDom SE).toBase m a ∈ linFamA SE → ‖(linFamDom SE).toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : (linFamDom SE).levelSub (linFamH SE) m =>
      levelMap (S.fS hsm G δ h0 hmono hA hδ hδ0 hG) m (a + η))
      {η | a + (η : (linFamDom SE) m) ∈ (linFamDom SE).lvlSet UU m} := by
  intro m
  obtain ⟨r, hr, H⟩ := (memoir_proposition_4_23_ncSecLin S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
    S.c_mat S.c'_mat (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D) (S.hZ hsm hA) S.hZa).2.1 m
  refine ⟨r, hr, fun a ha har => ?_⟩
  have hG' := H a ha har
  have hN : ContDiffOn ℝ 1 (fun η : (linFamDom SE).levelSub (linFamH SE) m =>
      levelMap (S.nP hsm G δ h0 hmono hA hδ hδ0 hG) m (a + η))
      {η | a + (η : (linFamDom SE) m) ∈ (linFamDom SE).lvlSet UU m} :=
    (((S.contDiff_levelMap_nP hsm G δ h0 hmono hA hδ hδ0 hG m).comp (contDiff_const.add
      ((linFamDom SE).levelSub (linFamH SE) m).subtypeL.contDiff)).of_le (by simp)).contDiffOn
  refine (hG'.add hN).congr fun η hη => ?_
  have hs0 := (S.isScSmooth_fam hsm G δ h0 hmono hA hδ hδ0 hG).isSc1.isSc0
  refine levelMap_eq_of_toBase_eq ?_
  rw [map_add, hs0.toBase_levelMap hη,
    toBase_levelMap (S.mapsTo_level_nP hsm G δ h0 hmono hA hδ hδ0 hG m _)]
  rfl

end Map

end NcNeckSecData

end GWMemoir

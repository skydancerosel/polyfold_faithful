import GWMemoir.G2A1
import GWMemoir.G1XC1
import GWMemoir.NTFillGCore
import GWMemoir.GwIsoFormThm
import GWMemoir.SaFredNeOnto

/-!
# The gluing family at the self-node in the parameter of the uniformizer

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6) (pp. 103–104),
(4.18) (p. 116), Proposition 4.15 (p. 107), §2.4 (pp. 49–52), at the constant map `u ≡ q ∈ E` from
the sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`).

The splicing core `gwIsoLS_splicing` and the projections `Π_a = gwIsoFI_proj` of the forms are at the
length `φ(|a|) + 2 = φ(|ρ(a)|)`, `ρ = gwIsoLen_rho`, with the twist of `a`.  The gluing family
`ntSmGlueFam` at a parameter `b` is at the length `φ(|b|)` and the twist of `b`, with the cut-off
`stdCutoff`.  So the family that belongs to the core over `a` is `T_a = ntSmGlueFam (ρ(a))`.

* `g2aNode`: the data `NTSmNode` with the necks `(j, πj)` and the far bound `gwIsoKI_sig` of the
  splicing; **`g2aNode_a0`**: its radius `ntSmA0` is the radius `gwIsoKP_a1` of the splicing.
* `g2aGlobal`: the inputs `G1xGlobal` for `g2aNode`.
* `g2a_pairE_eq`, `g2a_pairF_eq`: the node pairs of sections and forms are those of the splicings.
* **`g2a_core_iff`**: `π_a v = v` iff the anti-gluing part of `Φ_{ρ(a)}` vanishes on the node pairs;
  **`g2a_proj_eq_self_iff`**: `Π_a ξ = ξ` iff `⊖̂_{ρ(a)} ξ = 0`.
* `g2aFam a = ntSmGlueFam (ρ(a))`; **`g2aPFam`**: it is a `PFam ℂ` on `{|a| < a₁}`: sc-smooth,
  sc-Fredholm, compact; **`g2aFam_isScFredholm`**: index `0`.
* **`g2a_mem_L`**: `Π_a T_a v = T_a v` on the core; **`g2a_core_of_mem_L`**: the converse.
* **`g2a_onto`**: `(1 - Π_a) T_a` maps `ker π_a` onto `ker Π_a`; **`g2a_inj`**: injectively.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff shH reflH mulHL trH glLength glTwist stdCutoff isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) sphereNode (fun _ => q)} (S : gwIso_Sym A) (j : Fin A.nn)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A)

/-! ## 1. The data at the node pair `(j, πj)` -/

/-- **The data at the node pair `(j, πj)`** with the far bound `gwIsoKI_sig` of the splicing. -/
def g2aNode : NTSmNode J A δ h0 hmono where
  jx := j
  jy := S.πn j
  hxy := (gwIsoKI_πn_ne S j).symm
  hX := g1xb_chartsOnto
  hsm := g1xb_neckSmooth ((g1xbStd_iff A).2 hS)
  G := G
  hdS := hD
  hdF := gwIsoFD_formsDense J hF hS δ h0 hmono
  σ := gwIsoKI_sig A hF
  hσ := gwIsoFI_s0_le hF
  far := fun _ hy => gwIsoFI_mem_of_far hF J hS hy
  hδ0 := hδ0
  hδ := hδ

local notation "NN" => g2aNode J S j δ h0 hmono hD hS hF hδ0 hδ G

/-- **The radius of the gluing family is the radius `a₁` of the splicing.** -/
theorem g2aNode_a0 : ntSmA0 (NN) = gwIsoKP_a1 A hF := by
  have h : ∑ i, |A.s0 i| = 0 := Finset.sum_eq_zero fun i _ => by rw [(hS i).2, abs_zero]
  change glSmall (2 * (gwIsoKI_sig A hF + ∑ i, |A.s0 i| + 3)) = glSmall (2 * gwIsoKI_sig A hF + 6)
  rw [h]
  congr 1
  ring

/-- **The inputs on `D` with a cokernel** for the node pair `(j, πj)`. -/
def g2aGlobal : G1xGlobal J δ h0 hmono (NN) E where
  W := g1xbW h0 hmono ((g1xbStd_iff A).2 hS) hδ J G
  W_incl := g1xbW_incl ((g1xbStd_iff A).2 hS) hδ J G
  W_neck_x e k := by
    filter_upwards [g1xbW_neck (h0 := h0) (hmono := hmono) ((g1xbStd_iff A).2 hS) hδ J G
      ((g1xbFar_iff A).2 hF) e j k] with p hp h
    refine hp ?_
    have h' : A.s0 j + 2 ≤ p.1 := h
    rw [(hS _).2] at h'
    linarith
  W_neck_y e k := by
    filter_upwards [g1xbW_neck (h0 := h0) (hmono := hmono) ((g1xbStd_iff A).2 hS) hδ J G
      ((g1xbFar_iff A).2 hF) e (S.πn j) k] with p hp h
    refine hp ?_
    have h' : A.s0 (S.πn j) + 2 ≤ p.1 := h
    rw [(hS _).2] at h'
    linarith
  onto := g1xb_onto ((g1xbStd_iff A).2 hS) hδ J G ((g1xbFar_iff A).2 hF) hδ0
  ker := g1xb_ker ((g1xbStd_iff A).2 hS) hδ J G

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "SF" => fibreSc J A δ h0 hmono (gwIsoFD_formsDense J hF hS δ h0 hmono)
local notation "PI" => gwIsoLS_proj S j isCutoff_stdCutoff hF hD
local notation "PIH" => gwIsoFI_proj J S j isCutoff_stdCutoff hF hS
  (gwIsoFD_formsDense J hF hS δ h0 hmono)
local notation "a1" => gwIsoKP_a1 A hF

/-! ## 2. The node pairs -/

/-- The necks `(j, πj)`. -/
def g2aPair : NTSmPair A := ⟨j, S.πn j, (gwIsoKI_πn_ne S j).symm⟩

/-- The node pair of a section is that of the splicing. -/
lemma g2a_pairE_eq (n : ℕ) (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntSmNodePairE (g2aPair S j) δ h0 hmono n k v = gwIsoK_pair S j δ h0 hmono n k v := rfl

include hS in
/-- The node pair of a form is that of the splicing of the forms (`s₀ = 0`). -/
lemma g2a_pairF_eq (n : ℕ) (k : Fin (Module.finrank ℝ E)) (v : (fibreBlocks A δ h0 hmono) n) :
    ntSmNodePairF (g2aPair S j) δ h0 hmono n k v = gwIsoFI_pair S j δ h0 hmono n k v := by
  refine Prod.ext ?_ ?_
  · change Neck.qPo 2 δ h0 hmono n (shH (-A.s0 j) 0 (ntFibNeck δ h0 hmono n (j, k) v)) =
      Neck.qPo 2 δ h0 hmono n (ntFibNeck δ h0 hmono n (j, k) v)
    rw [(hS j).2, neg_zero, Neck.shH_zero_zero]
  · change Neck.qNo 2 δ h0 hmono n (-reflH (A.s0 (S.πn j)) 0
        (ntFibNeck δ h0 hmono n (S.πn j, k) v)) =
      Neck.qNo 2 δ h0 hmono n (-reflH 0 0 (ntFibNeck δ h0 hmono n (S.πn j, k) v))
    rw [(hS (S.πn j)).2]

/-- **The core over `a`**, `0 < |a| < a₁`: `π_a v = v` iff the anti-gluing part of `Φ_{ρ(a)}`
vanishes on every node pair of `v`. -/
theorem g2a_core_iff {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < a1) (v : SE 0) :
    PI a v = v ↔ ∀ k, (Neck.Phi δ h0 hmono isCutoff_stdCutoff
      (Neck.two_le_glLength (gwIsoLen_rho_ne ha) (gwIsoKP_a1_half hF (gwIsoLS_rho_lt hF h)))
      (glTwist (gwIsoLen_rho a)) 0 (gwIsoK_pair S j δ h0 hmono 0 k v.1)).2 = 0 := by
  rw [← gwIsoKP_proj_eq_self_iff S j isCutoff_stdCutoff hF (gwIsoLen_rho_ne ha)
    (gwIsoLS_rho_lt hF h) v.1, ← gwIsoLS_proj_val S j isCutoff_stdCutoff hF hD]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- **The fibre over `a`**, `0 < |a| < a₁`: `Π_a ξ = ξ` iff the hat anti-gluing `⊖̂_{ρ(a)} ξ`
vanishes in every coordinate. -/
theorem g2a_proj_eq_self_iff {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < a1) (ξ : SF 0) :
    PIH a 0 ξ = ξ ↔ ∀ k, ntAnti δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
      (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k ξ.1 = 0 := by
  have hb := gwIsoLen_rho_ne ha
  have hb2 := gwIsoKP_a1_half hF (gwIsoLS_rho_lt hF h)
  have e : ∀ k, (Neck.PhiHat 2 δ h0 hmono isCutoff_stdCutoff (Neck.two_le_glLength hb hb2)
      (glTwist (gwIsoLen_rho a)) 0 (gwIsoFI_pair S j δ h0 hmono 0 k ξ.1)).2 =
      ntAnti δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
        (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k ξ.1 := fun k => by
    rw [← g2a_pairF_eq S j δ h0 hmono hS, ntSmPhiHat_nodePairF]
    rfl
  constructor
  · intro hξ k
    have hv : gwIsoFI_projB S j δ h0 hmono isCutoff_stdCutoff hF 0 (gwIsoLen_rho a) ξ.1 = ξ.1 :=
      congrArg Subtype.val hξ
    rw [← e k, ← hv]
    exact gwIsoFI_anti_projB S j isCutoff_stdCutoff hF hb hb2 (gwIsoFI_len_rho hF ha h) ξ.1 k
  · intro hξ
    exact Subtype.ext (gwIsoFI_projB_of_anti S j isCutoff_stdCutoff hF hb hb2 ξ.1 fun k =>
      (e k).trans (hξ k))

/-! ## 3. The family -/

/-- **The gluing family over the core**: `T_a = ntSmGlueFam (ρ(a))`, at the length `φ(|a|) + 2`. -/
def g2aFam (a : ℂ) : ScOperator SE SF := ntSmGlueFam J δ h0 hmono (NN) (gwIsoLen_rho a)

local notation "TT" => g2aFam J S j δ h0 hmono hD hS hF hδ0 hδ G

lemma g2a_small {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < a1) : ntSmSmall (NN) (gwIsoLen_rho a) :=
  ⟨gwIsoLen_rho_ne ha, by rw [g2aNode_a0]; exact gwIsoLS_rho_lt hF h⟩

lemma g2aFam_of_ne {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < a1) :
    TT a = ntSmFilledOp J δ h0 hmono (NN) (g2a_small J S j δ h0 hmono hD hS hF hδ0 hδ G ha h).1
      (g2a_small J S j δ h0 hmono hD hS hF hδ0 hδ G ha h).2 :=
  ntSmGlueFam_of J δ h0 hmono (NN) (g2a_small J S j δ h0 hmono hD hS hF hδ0 hδ G ha h)

/-- **At `a = 0` the family is `D`.** -/
theorem g2aFam_zero : TT 0 = ntCrSc J (NTSmNode.hX (NN)) (NTSmNode.hsm (NN)) G δ h0 hmono hD
    (gwIsoFD_formsDense J hF hS δ h0 hmono) :=
  ntSmGlueFam_of_not J δ h0 hmono (NN) fun h => h.1 gwIsoLen_rho_zero

theorem g2aFam_isScFredholm (a : ℂ) : IsScFredholm (TT a) ∧ scIndex (TT a) = 0 := by
  have h := g1xaGlueFam_isScFredholm J δ h0 hmono (NN)
    (g2aGlobal J S j δ h0 hmono hD hS hF hδ0 hδ G) (gwIsoLen_rho a)
  exact ⟨h.1, h.2.trans (sub_self _)⟩

/-- **`(a, η) ↦ T_a η` is sc-smooth** on `{|a| < a₁}`. -/
theorem g2aFam_isScSmooth : IsScSmooth (linFamU SE a1) (linFamMap (TT)) := by
  have hU : IsScDomain (linFamDom SE) (linFamU SE a1) := isScDomain_linFamU
  have h := g1xaFGlue_isScSmooth J δ h0 hmono (NN)
  have hM : MapsTo (fun p : (linFamDom SE) 0 => ((gwIsoLen_rho p.1, p.2) : (linFamDom SE) 0))
      (linFamU SE a1) (linFamU SE (ntSmA0 (NN))) := fun p hp => by
    change ‖gwIsoLen_rho p.1‖ < ntSmA0 (NN)
    rw [g2aNode_a0]
    exact gwIsoLS_rho_lt hF hp
  exact h.comp hU isScDomain_linFamU (gwIsoLS_rhoMap_isScSmooth hF hD) hM

/-- **The family is compact** along convergent parameters. -/
theorem g2aFam_compact : LinFamCompact (TT) a1 := by
  intro a₀ ha₀ m a h y z ha hat hh hT hy hz
  have hr : ∀ b : ℂ, ‖b‖ < a1 → ‖gwIsoLen_rho b‖ < ntSmA0 (NN) := fun b hb => by
    rw [g2aNode_a0]; exact gwIsoLS_rho_lt hF hb
  exact g1xaGlueCompact J δ h0 hmono (NN) (g2aGlobal J S j δ h0 hmono hD hS hF hδ0 hδ G)
    (gwIsoLen_rho a₀) (hr _ ha₀) m (fun i => gwIsoLen_rho (a i)) h y z (fun i => hr _ (ha i))
    ((gwIsoLen_rho_contDiff.continuous.tendsto a₀).comp hat) hh hT hy hz

/-- **The gluing family over the core as a `PFam`** on `{|a| < a₁}`. -/
def g2aPFam : PFam ℂ SE SF a1 where
  T := TT
  hT a _ := (g2aFam_isScFredholm J S j δ h0 hmono hD hS hF hδ0 hδ G a).1
  hTs := g2aFam_isScSmooth J S j δ h0 hmono hD hS hF hδ0 hδ G
  hTc := g2aFam_compact J S j δ h0 hmono hD hS hF hδ0 hδ G

/-! ## 4. `T_a v` and the fibre over `a` -/

lemma g2a_four_le {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < a1) : 4 ≤ glLength (gwIsoLen_rho a) := by
  have := gwIsoFI_len_rho hF ha h
  have := gwIsoKI_sig_one hF
  linarith

/-- **`T_a v` lies in the fibre over `a`** for `v` in the core over `a`: `Π_a T_a v = T_a v`.  For
`a ≠ 0`, `⊖̂(T_a v) = ∂̄₀ ⊖(v)` on all of `ℝ × S¹` ((4.18)), and `⊖(v) = 0`. -/
theorem g2a_mem_L {a : ℂ} (h : ‖a‖ < a1) {v : SE 0} (hv : PI a v = v) :
    PIH a 0 (TT a 0 v) = TT a 0 v := by
  by_cases ha : a = 0
  · subst ha
    exact gwIsoFI_proj_zero J S j isCutoff_stdCutoff hF hS _ 0 _
  rw [g2a_proj_eq_self_iff J S j δ h0 hmono hS hF ha h]
  intro k
  rw [g2aFam_of_ne J S j δ h0 hmono hD hS hF hδ0 hδ G ha h]
  refine (ntSmGlKE_antiGlue_univ J δ h0 hmono (NN) _ _
    (g2a_four_le hF ha h) v k).trans ?_
  exact ntSmGlDbarAnti_eq_zero_of_phi δ h0 hmono isCutoff_stdCutoff
    (Neck.two_le_glLength (gwIsoLen_rho_ne ha) (gwIsoKP_a1_half hF (gwIsoLS_rho_lt hF h)))
    (glTwist (gwIsoLen_rho a)) j (S.πn j) v.1
    ((g2a_core_iff S j δ h0 hmono hD hF ha h v).1 hv) _ k

/-- **The converse**: if `Π_a T_a v = T_a v`, then `v` lies in the core over `a`.  By (4.18) the
anti-glued part `(c', ⊖(v)(· + R/2))` is in the kernel of the isomorphism `∂̄₀` of the cylinder
(Proposition 4.15). -/
theorem g2a_core_of_mem_L {a : ℂ} (h : ‖a‖ < a1) {v : SE 0}
    (hv : PIH a 0 (TT a 0 v) = TT a 0 v) : PI a v = v := by
  by_cases ha : a = 0
  · subst ha
    exact gwIsoLS_proj_zero S j isCutoff_stdCutoff hF hD v
  have hsm := g2a_small J S j δ h0 hmono hD hS hF hδ0 hδ G ha h
  have h4 := g2a_four_le hF ha h
  have hR2 := Neck.two_le_glLength (gwIsoLen_rho_ne ha)
    (gwIsoKP_a1_half hF (gwIsoLS_rho_lt hF h))
  have hJ : IsCxMat (Jm (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simp only [one_mul] at this
    exact this
  have hanti := (g2a_proj_eq_self_iff J S j δ h0 hmono hS hF ha h _).1 hv
  rw [g2aFam_of_ne J S j δ h0 hmono hD hS hF hδ0 hδ G ha h] at hanti
  have hX : ntSmGlKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
      (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 v.1 = 0 := by
    refine (cyl_dbar_iso_C (hδ := Neck.δ_nonneg δ h0 hmono 0) (n := Module.finrank ℝ E) hJ
      isCutoff_stdCutoff hδ0 (hδ 0) (2 + 0)).1.1 ?_
    rw [ntSmGlKE_dbarCL_anti, map_zero]
    funext k
    have e := (ntSmGlKE_antiGlue_univ J δ h0 hmono (NN) hsm.1 hsm.2 h4 v k).symm.trans (hanti k)
    exact (congrArg (shH _ 0) e).trans (map_zero _)
  rw [g2a_core_iff S j δ h0 hmono hD hF ha h]
  intro k
  refine Prod.ext ?_ ?_
  · refine (ntWC_eq_phi δ h0 hmono isCutoff_stdCutoff hR2 (glTwist (gwIsoLen_rho a)) j (S.πn j) k
      v.1).symm.trans ?_
    exact congrFun (congrArg Prod.fst hX) k
  · refine (ntSmGlAntiW_eq_phi δ h0 hmono isCutoff_stdCutoff hR2 (glTwist (gwIsoLen_rho a)) j
      (S.πn j) k v.1).symm.trans ?_
    have e : ntSmGlKECast δ h0 hmono 0 (shH (-(glLength (gwIsoLen_rho a) / 2)) 0
        (ntSmGlAntiW δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
          (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k v.1)) = 0 := congrFun (congrArg Prod.snd hX) k
    have e' : shH (-(glLength (gwIsoLen_rho a) / 2)) 0
        (ntSmGlAntiW δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
          (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k v.1) = 0 := by
      apply valCLM_injective
      rw [map_zero]
      exact (congrArg (valCLM _ _) e).trans (map_zero _)
    rw [← shH_self_neg (glLength (gwIsoLen_rho a) / 2) (ntSmGlAntiW δ h0 hmono isCutoff_stdCutoff
      (glLength (gwIsoLen_rho a)) (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k v.1), e', map_zero]
    rfl

/-- **`(1 - Π_a) T_a` is injective on `ker π_a`.** -/
theorem g2a_inj {a : ℂ} (h : ‖a‖ < a1) (w : SE 0) (hw : PI a w = 0)
    (hT : TT a 0 w - PIH a 0 (TT a 0 w) = 0) : w = 0 := by
  rw [← g2a_core_of_mem_L J S j δ h0 hmono hD hS hF hδ0 hδ G h (sub_eq_zero.1 hT).symm, hw]

/-- **`(1 - Π_a) T_a` maps `ker π_a` onto `ker Π_a`**, `|a| < a₁` (the onto half of
Proposition 4.15 on the anti-glued parts, through Theorem 2.49 and (4.18)). -/
theorem g2a_onto {a : ℂ} (h : ‖a‖ < a1) (ζ : SF 0) (hζ : PIH a 0 ζ = 0) :
    ∃ w : SE 0, PI a w = 0 ∧ TT a 0 w - PIH a 0 (TT a 0 w) = ζ := by
  by_cases ha : a = 0
  · subst ha
    have hζ0 : ζ = 0 := (gwIsoFI_proj_zero J S j isCutoff_stdCutoff hF hS _ 0 ζ).symm.trans hζ
    refine ⟨0, map_zero _, ?_⟩
    rw [map_zero, map_zero, sub_zero, hζ0]
  have hsm := g2a_small J S j δ h0 hmono hD hS hF hδ0 hδ G ha h
  have h4 := g2a_four_le hF ha h
  have hb := gwIsoLen_rho_ne ha
  have hb1 := gwIsoLS_rho_lt hF h
  have hhalf := gwIsoKP_a1_half hF hb1
  have hRσ := gwIsoKP_a1_len hF hb hb1
  have hR2 := Neck.two_le_glLength hb hhalf
  have hJ : IsCxMat (Jm (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simp only [one_mul] at this
    exact this
  -- the anti-glued part of `ζ`, translated by `R/2`, is `∂̄₀ X`
  obtain ⟨X, hX⟩ := (cyl_dbar_iso_C (hδ := Neck.δ_nonneg δ h0 hmono 0)
    (n := Module.finrank ℝ E) hJ isCutoff_stdCutoff hδ0 (hδ 0) (2 + 0)).1.2
    (fun k => shH (-(glLength (gwIsoLen_rho a) / 2)) 0 (ntAnti δ h0 hmono isCutoff_stdCutoff
      (glLength (gwIsoLen_rho a)) (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k ζ.1))
  let back : H (2 + 0 + 1) (Neck.δ_nonneg δ h0 hmono 0) →L[ℝ]
      H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) := inclH _ _ (by omega) le_rfl
  let y : Fin (Module.finrank ℝ E) → ℝ × (Neck.scCyl δ h0 hmono) 0 :=
    fun k => (X.1 k, shH (glLength (gwIsoLen_rho a) / 2) 0 (back (X.2 k)))
  let x : Fin (Module.finrank ℝ E) → (Neck.scPair δ h0 hmono) 0 :=
    fun k => Neck.Psi δ h0 hmono isCutoff_stdCutoff hR2 (glTwist (gwIsoLen_rho a)) 0
      ((0, y k) : (Neck.scG δ h0 hmono (glLength (gwIsoLen_rho a))) 0)
  let AL : (Neck.scPair δ h0 hmono) 0 →L[ℝ] ℝ × (Neck.scCyl δ h0 hmono) 0 :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      (Neck.Phi δ h0 hmono isCutoff_stdCutoff hR2 (glTwist (gwIsoLen_rho a)) 0)
  have hx : ∀ k, AL (x k) = y k := fun k =>
    congrArg Prod.snd (Neck.phi_psi (δ := δ) (h0 := h0) (hmono := hmono) isCutoff_stdCutoff hR2
      (glTwist (gwIsoLen_rho a)) 0
      ((0, y k) : (Neck.scG δ h0 hmono (glLength (gwIsoLen_rho a))) 0))
  let PKv : Fin (Module.finrank ℝ E) → SE 0 →L[ℝ] (Neck.scPair δ h0 hmono) 0 :=
    fun k => (gwIsoKS_pairOp S j hD k) 0
  let LKv : Fin (Module.finrank ℝ E) → (Neck.scPair δ h0 hmono) 0 →L[ℝ] SE 0 :=
    fun k => (gwIsoKS_insOp S j hF hD k) 0
  -- the reinsertion
  set v : SE 0 := ∑ k, LKv k (x k) with hvdef
  have hv : ∀ k, AL (PKv k v) = y k := by
    intro k
    rw [hvdef, map_sum, map_sum]
    have e2 : ∀ k', AL (PKv k (LKv k' (x k'))) = if k' = k then y k else 0 := by
      intro k'
      by_cases hk : k' = k
      · subst hk
        rw [if_pos rfl, ← hx k']
        exact gwIsoKI_anti_ins S j isCutoff_stdCutoff hR2 _ (gwIsoKI_sig_nonneg hF) k' hRσ _
      · rw [if_neg hk]
        exact gwIsoKI_anti_ins_other S j isCutoff_stdCutoff hR2 _ (gwIsoKI_sig_nonneg hF) k'
          (Ne.symm hk) _
    simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- the projection to `ker π_a`
  set w : SE 0 := v - PI a v with hwdef
  have hPP : PI a (PI a v) = PI a v := by
    rw [← ContinuousLinearMap.comp_apply, gwIsoLS_proj_idem S j isCutoff_stdCutoff hF hD h]
  have hπ : PI a w = 0 := by rw [hwdef, map_sub, hPP, sub_self]
  have hw : ∀ k, AL (PKv k w) = y k := fun k => by
    have e : AL (PKv k (PI a v)) = 0 :=
      (g2a_core_iff S j δ h0 hmono hD hF ha h (PI a v)).1 hPP k
    rw [hwdef, map_sub, map_sub, e, sub_zero, hv k]
  -- the translated anti-gluing of `w` is `X`
  have hXw : ntSmGlKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
      (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 w.1 = X := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · exact (ntWC_eq_phi δ h0 hmono isCutoff_stdCutoff hR2 _ j (S.πn j) k w.1).trans
        (congrArg Prod.fst (hw k))
    · change ntSmGlKECast δ h0 hmono 0 (shH (-(glLength (gwIsoLen_rho a) / 2)) 0
        (ntSmGlAntiW δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
          (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k w.1)) = X.2 k
      have e : ntSmGlAntiW δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
          (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k w.1 =
          shH (glLength (gwIsoLen_rho a) / 2) 0 (back (X.2 k)) :=
        (ntSmGlAntiW_eq_phi δ h0 hmono isCutoff_stdCutoff hR2 _ j (S.πn j) k w.1).trans
          (congrArg Prod.snd (hw k))
      rw [e, shH_neg_self]
      exact valCLM_injective rfl
  -- (4.18): the hat anti-gluings of `T_a w` and `ζ` agree
  have hanti : ∀ k, ntAnti δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
      (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k (TT a 0 w).1 =
      ntAnti δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
        (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k ζ.1 := by
    intro k
    rw [g2aFam_of_ne J S j δ h0 hmono hD hS hF hδ0 hδ G ha h]
    have e := congrFun ((ntSmGlKE_dbarCL_anti δ h0 hmono isCutoff_stdCutoff
      (glLength (gwIsoLen_rho a)) (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 (J.J q)
      w.1).symm.trans (hXw ▸ hX)) k
    have e' := congrArg (shH (glLength (gwIsoLen_rho a) / 2) 0) e
    rw [shH_self_neg, shH_self_neg] at e'
    exact (ntSmGlKE_antiGlue_univ J δ h0 hmono (NN) hsm.1 hsm.2 h4 w k).trans e'
  -- `d = (1 - Π_a) T_a w - ζ` vanishes
  have hid : ∀ ξ : SF 0, PIH a 0 (PIH a 0 ξ) = PIH a 0 ξ := fun ξ =>
    gwIsoFI_proj_idem J S j isCutoff_stdCutoff hF hS _ h ξ
  have hρρ := (g2a_proj_eq_self_iff J S j δ h0 hmono hS hF ha h _).1 (hid (TT a 0 w))
  set d : SF 0 := TT a 0 w - PIH a 0 (TT a 0 w) - ζ with hd
  have hdanti : ∀ k, ntAnti δ h0 hmono isCutoff_stdCutoff (glLength (gwIsoLen_rho a))
      (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k d.1 = 0 := fun k => by
    have e : d.1 = (TT a 0 w).1 - (PIH a 0 (TT a 0 w)).1 - ζ.1 := rfl
    rw [e, map_sub, map_sub, hanti k, hρρ k, sub_zero, sub_self]
  have hdρ : PIH a 0 d = d := (g2a_proj_eq_self_iff J S j δ h0 hmono hS hF ha h d).2 hdanti
  have hdρ0 : PIH a 0 d = 0 := by
    rw [hd, map_sub, map_sub, hid, hζ, sub_self, sub_zero]
  exact ⟨w, hπ, sub_eq_zero.1 (hdρ.symm.trans hdρ0)⟩

end GWMemoir

import GWMemoir.G2A7
import GWMemoir.G1YD2

/-!
# The section is the Cauchy–Riemann operator of the glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 8), (4.18) (p. 116),
Proposition 4.7, at the self-node of `sphereNode` along `u ≡ 0` into `E`, for a constant `J`.

For `(a, v)` in the core of the node chart, `Ψ(a, v)` is the stable map `⊕_a η_v` on the torus
`S_a` (`a ≠ 0`) and `η_v` on `sphereNode` (`a = 0`); the section `g2aCR` has the value `T_a v`.

* **`g2a_toSa_eq_dbar`**: for `0 < |a| < a₁`, the hat gluing `⊕̂_a` of the form represented by
  `T_a v` is `∂̄(⊕_a η_v)`.
* **`g2aCR_onSa`**: `T_a v ∈ L(a)`, and the identification `gwIsoCmpS_equiv` of `L(a)` with the
  forms on `S_a` carries it to `∂̄ Ψ(a, v)`.
* **`g2aCR_onS2`**: for `a = 0`, `T_0 v` represents `∂̄η_v`.
* **`g2aFam_act`**, **`g2aCR_smul`**: the section is `ℤ/2`-equivariant.
* **`g2aCR_zero_iff`**: the section vanishes at `(a, v)` if and only if `∂̄ Ψ(a, v) = 0` off the
  nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff stdCutoff)
open BasicConstruction StrongBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A) (j : Fin A.nn)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A)
  (hJc : ∀ x, J.J x = J.J 0)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "a1" => gwIsoKP_a1 A hF
local notation "TT" => g2aFam J S j δ h0 hmono hD hS hF hδ0 hδ G

/-! ## 1. The hat gluing on `S²` -/

/-- **The identity on the cylinder**: for a form `ξ` with continuous reading representing `T_a v`,
`⊕̂_a(ξ(∂_s)) = ½ (∂_s + J(0) ∂_t)(⊕_a η_v)` for `-1 < s < R + 1`. -/
theorem g2a_hat_identity {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < a1) (v : SE 0)
    {ξ : Form E sphereNode} (hξ : Continuous (gwIsoCmp_Fp (gwIsoCmp_read ξ)))
    (hr : IsFormRep ξ ((TT) a 0 v).1)
    (x : ℝ × ℝ) (h1 : -1 < x.1) (h2 : x.1 < (gwIsoG_lam a).re + 1) :
    g2aGm stdCutoff a (gwIsoCmp_Fp (gwIsoCmp_read ξ)) x =
      g2aDb J (g2aGm stdCutoff a (gwIsoCmp_Fp (gwIsoU_eta hD v))) x := by
  have hβ := isCutoff_stdCutoff
  have ha : ‖a‖ < 1 / 2 := gwIsoKP_a1_half hF h
  have hη : GwIsoGSec (gwIsoU_eta hD v) := gwIsoG_sec_eta hD hS v
  set η : S2 → E := gwIsoU_eta hD v with hηd
  set R := (gwIsoG_lam a).re with hRd
  have hR : R = glLength a + 2 := gwIsoG_lam_re ha0 ha
  set d : S2 → E := gwIsoCmp_read (ξ - projF (X := sphereNode) (J.J 0)
      (dForm (X := sphereNode) (gwIsoU_eta hD v))) with hd
  have hb : gwIsoIS_b stdCutoff (glLength a) x.1 = Neck.βa stdCutoff R x.1 := by
    rw [hR]
    change stdCutoff _ = stdCutoff _
    congr 1; ring
  have hb' : deriv stdCutoff (x.1 - 1 - glLength a / 2) = Neck.dβa stdCutoff R x.1 := by
    have e : gwIsoIS_b stdCutoff (glLength a) = Neck.βa stdCutoff R := by
      funext s
      rw [hR]
      change stdCutoff _ = stdCutoff _
      congr 1; ring
    rw [← (g2a_b_hasDerivAt hβ (glLength a) x.1).deriv, e]
    rfl
  have key := g2a_hat_identity_neck J S j δ h0 hmono hD hS hF hδ0 hδ G ha0 h v hξ hr hηd hd
  -- the identity in the coordinates at `e₂`
  have key2 : Neck.βa stdCutoff R x.1 • gwIsoCmp_Fp d x +
        (1 - Neck.βa stdCutoff R x.1) • gwIsoCmp_Fp d (g2aTr a x) =
      ((1 / 2 : ℝ) * Neck.dβa stdCutoff R x.1) •
        (gwIsoCmp_Fp η x - gwIsoCmp_Fp η (g2aTr a x)) := by
    rcases gwIsoIR_node j with hn | hn
    · have := key x h1 h2
      rwa [hn, gwIsoCmp_Gn_pt2, g2aGs_pt2] at this
    · have := key (R - x.1, (gwIsoG_lam a).im - x.2) (by simp only; linarith)
        (by simp only; linarith)
      have e1 : -((R - x.1, (gwIsoG_lam a).im - x.2) : ℝ × ℝ) = g2aTr a x := by
        ext <;> simp [g2aTr, hRd]
      have e2 : -(g2aTr a (R - x.1, (gwIsoG_lam a).im - x.2)) = x := by
        ext <;> simp [g2aTr, hRd]
      rw [hn, gwIsoCmp_Gn_neg2, g2aGs_neg2, gwIsoCmp_Fp_act, gwIsoCmp_Fp_act, e1, e2] at this
      simp only at this
      rw [g2a_β_symm hβ, g2a_dβ_symm hβ] at this
      have e3 : ∀ z, gwIsoCmp_Fp (fun y => η (gwIso_R y)) z = gwIsoCmp_Fp η (-z) := fun z => by
        simp only [gwIsoCmp_Fp, gwIsoCmp_R_P]
      rw [e3, e3, e1, e2] at this
      rw [← neg_inj]
      refine Eq.trans ?_ (this.trans ?_)
      · module
      · module
  have hsplit : ∀ z, gwIsoCmp_Fp d z = gwIsoCmp_Fp (gwIsoCmp_read ξ) z -
      g2aDb J (gwIsoCmp_Fp η) z := fun z => by
    rw [← g2a_Fp_read_dbar J hη z, hd, g2a_read_sub]
    rfl
  rw [hsplit, hsplit] at key2
  rw [g2aDb_glue J hβ ((g2a_Fp_contDiff hη).differentiable one_ne_zero), hb', ← key2]
  simp only [g2aGm, hb]
  module

/-! ## 2. The form on `S_a` -/

include hJc in
/-- **`⊕̂_a` of the form represented by `T_a v` is `∂̄(⊕_a η_v)`**, `0 < |a| < a₁`. -/
theorem g2a_toSa_eq_dbar {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < a1) (v : SE 0)
    {ξ : Form E sphereNode} (hA : ξ ∈ gwIsoCmp_regA J A δ h0 hmono stdCutoff a)
    (hr : IsFormRep ξ ((TT) a 0 v).1) :
    (gwIsoCmp_toSa J A δ h0 hmono isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF h) ⟨ξ, hA⟩ :
        Form E (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h))) =
      (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h)).dbar J
        (gwIsoG_u stdCutoff a (gwIsoU_eta hD v)) := by
  have hη : GwIsoGSec (gwIsoU_eta hD v) := gwIsoG_sec_eta hD hS v
  funext y
  obtain ⟨x, h1, h2, h3, h4⟩ := g2a_dbar_u J isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF h) hJc hη y
  have e0 : (gwIsoCmp_toSa J A δ h0 hmono isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF h) ⟨ξ, hA⟩ :
      Form E (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h))) y gwIsoFHS_e0 =
      (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h)).dbar J
        (gwIsoG_u stdCutoff a (gwIsoU_eta hD v)) y gwIsoFHS_e0 := by
    rw [h4, gwIsoCmp_toSa_apply]
    refine (gwIsoFH_equiv_e0 J isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF h) 2 _ y).trans ?_
    refine (h3 _).trans ?_
    exact g2a_hat_identity J S j δ h0 hmono hD hS hF hδ0 hδ G ha0 h v
      (gwIsoCmp_continuous_Fp hA.1.2.1) hr x h1 (by linarith)
  have m1 := gwIsoFHS_anti_e1 J ha0 (gwIsoKP_a1_half hF h) (gwIsoFHS_anti_of_mem
    (gwIsoCmp_toSa J A δ h0 hmono isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF h) ⟨ξ, hA⟩).2 y)
  have m2 : (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h)).dbar J
      (gwIsoG_u stdCutoff a (gwIsoU_eta hD v)) y ∈
      (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h)).antiLinearForms J (0 : E) y := by
    have := NodalSurface.dbar_mem_antiLinearForms J
      (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h)) (gwIsoG_u stdCutoff a (gwIsoU_eta hD v)) y
    rw [NodalSurface.mem_antiLinearForms] at this ⊢
    rwa [hJc] at this
  have m3 := gwIsoFHS_anti_e1 J ha0 (gwIsoKP_a1_half hF h) m2
  refine ContinuousLinearMap.ext fun w => ?_
  rw [gwIsoFHS_clm_apply _ w, m1, e0, ← m3]
  exact (gwIsoFHS_clm_apply _ w).symm

/-! ## 3. The regular representative of `T_a v` -/

local notation "PI" => gwIsoLS_proj S j isCutoff_stdCutoff hF hD

/-- For `(a, v)` in the core, `a ≠ 0`, `T_a v` is represented by a regular form in `ker ⊖̂_a`. -/
theorem g2a_exists_rep {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < a1) {v : SE 0} (hv : PI a v = v) :
    ∃ ξ ∈ gwIsoCmp_regA J A δ h0 hmono stdCutoff a, IsFormRep ξ ((TT) a 0 v).1 := by
  obtain ⟨ξ, hξ, hr⟩ := gwIsoCmpA_exists_reg J hS hF
    ((ScBanach.mem_levelSub _).1 ((TT) a 0 v).2)
  have hv' : IsFormRep ξ ((TT) a 0 v).1 := hr
  refine ⟨ξ, (gwIsoCmp_proj_iff S j hS hF isCutoff_stdCutoff ha0 h hξ hv').1 ?_, hv'⟩
  exact congrArg Subtype.val (g2a_mem_L J S j δ h0 hmono hD hS hF hδ0 hδ G h hv)

include hJc in
/-- `projF J(0) (dη) = ∂̄η` for a constant `J`. -/
lemma g2a_projF_eq (η : S2 → E) :
    projF (X := sphereNode) (J.J 0) (dForm (X := sphereNode) η) = sphereNode.dbar J η := by
  funext y
  change (1 / 2 : ℝ) • (sphereNode.Tu η y + (J.J 0).comp ((sphereNode.Tu η y).comp
    (sphereNode.j.J y))) = (1 / 2 : ℝ) • (sphereNode.Tu η y + (J.J (η y)).comp
      ((sphereNode.Tu η y).comp (sphereNode.j.J y)))
  rw [hJc (η y)]

include hJc in
/-- **For `a = 0`, `T_0 v` represents `∂̄η_v`.** -/
theorem g2a_isFormRep_dbar (v : SE 0) :
    IsFormRep (sphereNode.dbar J (gwIsoU_eta hD v)) ((TT) 0 0 v).1 := by
  have h := g2a_isFormRep_zero J S j δ h0 hmono hD hS hF hδ0 hδ G v
  have e := g2a_projF_eq J hJc (gwIsoU_eta hD v)
  exact Eq.subst (motive := fun ξ : Form E sphereNode => IsFormRep ξ ((TT) 0 0 v).1) e h

/-! ## 4. Equivariance -/

local notation "HFD" => gwIsoFD_formsDense J hF hS δ h0 hmono

include hJc in
/-- **The family is `ℤ/2`-equivariant on the core**: `T_a (g v) = g T_a v`. -/
theorem g2aFam_act {a : ℂ} (h : ‖a‖ < a1) {v : SE 0} (hv : PI a v = v)
    (g : Multiplicative (ZMod 2)) :
    (TT) a 0 (gwIso_actG A S δ h0 hmono g 0 v) =
      gwIsoFA_actG J A S δ h0 hmono (HFD) g 0 ((TT) a 0 v) := by
  rcases gwIsoU_toAdd g with hg | hg
  · have hg1 : g = 1 := Multiplicative.toAdd.injective hg
    subst hg1
    have e1 : gwIso_actG A S δ h0 hmono 1 0 v = v := gwIso_actG_one A S δ h0 hmono 0 v
    have e2 : gwIsoFA_actG J A S δ h0 hmono (HFD) 1 0 ((TT) a 0 v) = (TT) a 0 v :=
      gwIsoFA_actG_one J A S δ h0 hmono (HFD) 0 _
    rw [e1, e2]
  have hg0 : Multiplicative.toAdd g ≠ 0 := by rw [hg]; exact gwIso_one_ne_zero
  refine Subtype.ext ?_
  have hval := gwIsoFA_actG_val J A S δ h0 hmono (HFD) g 0 ((TT) a 0 v)
  rw [if_neg hg0] at hval
  refine Eq.trans ?_ hval.symm
  have hηg : gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 v) =
      fun y => gwIsoU_eta hD v (gwIso_R y) := by
    rw [gwIsoU_eta_act S hD]
    funext y
    exact congrArg (gwIsoU_eta hD v) (if_neg hg0)
  by_cases ha0 : a = 0
  · subst ha0
    have r1 := g2a_isFormRep_dbar J S j δ h0 hmono hD hS hF hδ0 hδ G hJc
      (gwIso_actG A S δ h0 hmono g 0 v)
    have r2 := gwIsoFA_isFormRep_pull (S := S)
      (g2a_isFormRep_dbar J S j δ h0 hmono hD hS hF hδ0 hδ G hJc v)
    have e : gwIsoFA_pull (sphereNode.dbar J (gwIsoU_eta hD v)) =
        sphereNode.dbar J (gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 v)) := by
      rw [gwIsoFA_pull_eq, NodalSurface.Iso.pullbackForm_dbar, hηg]
      rfl
    rw [e] at r2
    exact r1.unique r2
  · have hvg : PI a (gwIso_actG A S δ h0 hmono g 0 v) = gwIso_actG A S δ h0 hmono g 0 v :=
      ((gwIsoLG_core_act S j hD hF hδ0 isCutoff_stdCutoff g
        (show ((a, v) : ℂ × (SE) 0) ∈ (gwIsoLS_splicing S j isCutoff_stdCutoff hF hD hδ0).core
          from ⟨h, hv⟩)).2)
    obtain ⟨ξ, hξ, hr⟩ := g2a_exists_rep J S j δ h0 hmono hD hS hF hδ0 hδ G ha0 h hv
    obtain ⟨ζ, hζ, hr'⟩ := g2a_exists_rep J S j δ h0 hmono hD hS hF hδ0 hδ G ha0 h hvg
    have hp := gwIsoCmpS_pull_mem_regA J A δ h0 hmono isCutoff_stdCutoff ha0
      (gwIsoKP_a1_half hF h) hS ⟨ξ, hξ⟩
    have e1 := g2a_toSa_eq_dbar J S j δ h0 hmono hD hS hF hδ0 hδ G hJc ha0 h v hξ hr
    have e2 := g2a_toSa_eq_dbar J S j δ h0 hmono hD hS hF hδ0 hδ G hJc ha0 h _ hζ hr'
    have e3 := gwIsoCmp_toSa_pull J isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF h) ⟨ξ, hξ⟩
    have e4 : (fun y => gwIsoG_u stdCutoff a
        (gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 v)) y) =
        (fun y => gwIsoG_u stdCutoff a (gwIsoU_eta hD v) y) ∘
          (gwIsoT_Rn ha0 (gwIsoKP_a1_half hF h)).φ := by
      funext y
      refine (gwIsoG_obj_act S hD isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF h) g v y).trans ?_
      rw [gwIsoT_dIso, if_neg hg0]
      rfl
    have e5 : (⟨ζ, hζ⟩ : gwIsoCmp_regA J A δ h0 hmono stdCutoff a) = ⟨gwIsoFA_pull ξ, hp⟩ := by
      apply gwIsoCmp_toSa_injective J isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF h)
      refine Subtype.ext (e2.trans (Eq.trans ?_ e3.symm))
      rw [e1]
      exact (congrArg ((gwIsoT_surf ha0 (gwIsoKP_a1_half hF h)).dbar J) e4).trans
        ((gwIsoT_Rn ha0 (gwIsoKP_a1_half hF h)).pullbackForm_dbar J _).symm
    have e6 : ζ = gwIsoFA_pull ξ := congrArg Subtype.val e5
    rw [e6] at hr'
    exact hr'.unique (gwIsoFA_isFormRep_pull hr)

/-! ## 5. The zeros -/

include hJc in
/-- **`T_a v = 0` for `0 < |a| < a₁` exactly when `⊕_a η_v` is `J`-holomorphic.** -/
theorem g2aFam_eq_zero_iff {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < a1) {v : SE 0} (hv : PI a v = v) :
    (TT) a 0 v = 0 ↔ ∀ y, (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h)).dbar J
      (gwIsoG_u stdCutoff a (gwIsoU_eta hD v)) y = 0 := by
  obtain ⟨ξ, hξ, hr⟩ := g2a_exists_rep J S j δ h0 hmono hD hS hF hδ0 hδ G ha0 h hv
  have e1 := g2a_toSa_eq_dbar J S j δ h0 hmono hD hS hF hδ0 hδ G hJc ha0 h v hξ hr
  constructor
  · intro hz y
    have h0' : IsFormRep ξ (0 : (fibreBlocks A δ h0 hmono) 0) := by
      have := hr
      rwa [hz] at this
    have h1 : (⟨ξ, hξ⟩ : gwIsoCmp_regA J A δ h0 hmono stdCutoff a) = 0 :=
      Subtype.ext (gwIsoCmpB_eq_zero_of_rep J hS hξ.1 h0')
    rw [← e1, h1, map_zero]
    rfl
  · intro hz
    have h1 : (⟨ξ, hξ⟩ : gwIsoCmp_regA J A δ h0 hmono stdCutoff a) = 0 := by
      apply gwIsoCmp_toSa_injective J isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF h)
      rw [map_zero]
      exact Subtype.ext (e1.trans (funext hz))
    have h2 : ξ = 0 := congrArg Subtype.val h1
    rw [h2] at hr
    exact Subtype.ext (hr.unique isFormRep_zero)

include hJc in
/-- **`T_0 v = 0` exactly when `η_v` is `J`-holomorphic** on `S²`; `η_v` is then constant. -/
theorem g2aFam_zero_eq_zero_iff (v : SE 0) :
    ((TT) 0 0 v = 0 ↔ ∀ y, sphereNode.dbar J (gwIsoU_eta hD v) y = 0) ∧
      ((TT) 0 0 v = 0 → ∃ c : E, gwIsoU_eta hD v = fun _ => c) := by
  have hconst : (TT) 0 0 v = 0 → ∃ c : E, gwIsoU_eta hD v = fun _ => c := fun hz => by
    have hr := g2a_isFormRep_zero J S j δ h0 hmono hD hS hF hδ0 hδ G v
    have hr0 : IsFormRep (projF (X := sphereNode) (J.J 0)
        (dForm (X := sphereNode) (gwIsoU_eta hD v))) (0 : (fibreBlocks A δ h0 hmono) 0) := by
      have := hr
      rwa [hz] at this
    have hsp := gwIsoU_eta_spec hD v
    have hc : Continuous (gwIsoU_eta hD v) := continuous_of_isContSection (fun _ => rfl) hsp.1
    have H := fun y hy => holo_off_of_isFormRep_zero J g1xb_chartsOnto
      (g1xb_neckSmooth ((g1xbStd_iff A).2 hS)) hsp.1 hsp.2.2 hr0 y hy
    refine ⟨gwIsoU_eta hD v (pt 2), funext fun y => ?_⟩
    exact ntEq_of_holo_off_signPts hc (J.J 0) (J.J_J 0)
      (fun y h1 h2 => (H y (g1xb_offNode h1 h2)).1)
      (fun y h1 h2 => (H y (g1xb_offNode h1 h2)).2) y
  refine ⟨⟨fun hz y => ?_, fun hz => ?_⟩, hconst⟩
  · obtain ⟨c, hc⟩ := hconst hz
    rw [hc]
    exact NodalSurface.dbar_const J sphereNode c y
  · have hr := g2a_isFormRep_dbar J S j δ h0 hmono hD hS hF hδ0 hδ G hJc v
    have e : sphereNode.dbar J (gwIsoU_eta hD v) = (0 : Form E sphereNode) := funext hz
    rw [e] at hr
    exact Subtype.ext (hr.unique isFormRep_zero)

include hJc in
/-- **The family is invariant under the constants**: `T_a (v + c) = T_a v` for `|a| < a₁`. -/
theorem g2aFam_add_cst {a : ℂ} (h : ‖a‖ < a1) (v : SE 0) (c : E) :
    (TT) a 0 (v + g1yd_cst hD c) = (TT) a 0 v := by
  suffices hz : (TT) a 0 (g1yd_cst hD c) = 0 by rw [map_add, hz, add_zero]
  by_cases ha0 : a = 0
  · subst ha0
    refine (g2aFam_zero_eq_zero_iff J S j δ h0 hmono hD hS hF hδ0 hδ G hJc _).1.2 fun y => ?_
    rw [g1yd_eta_cst]
    exact NodalSurface.dbar_const J sphereNode c y
  · refine (g2aFam_eq_zero_iff J S j δ h0 hmono hD hS hF hδ0 hδ G hJc ha0 h
      (g1yd_proj_cst S j hD hF hδ0 isCutoff_stdCutoff h c)).2 fun y => ?_
    have e : (fun y : (gwIsoT_surf ha0 (gwIsoKP_a1_half hF h)).S =>
        gwIsoG_u stdCutoff a (gwIsoU_eta hD (g1yd_cst hD c)) y) = fun _ => c :=
      (congrArg (gwIsoG_u stdCutoff a) (g1yd_eta_cst hD c)).trans (gwIsoG_u_const stdCutoff a c)
    exact (congrFun (congrArg ((gwIsoT_surf ha0 (gwIsoKP_a1_half hF h)).dbar J) e) y).trans
      (NodalSurface.dbar_const J _ c y)

end GWMemoir

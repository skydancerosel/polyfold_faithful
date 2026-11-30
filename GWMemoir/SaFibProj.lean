import GWMemoir.GlueThetaReduction
import GWMemoir.Splicing249Hat

/-!
# Theorem 2.50 on the fibre: the splicing `ρ_a` of the forms of class `(2, δ₀)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 51–52) and §3.1 (the fibre `H^{2,δ₀}(S, Λ^{0,1} ⊗ u*TQ)`, p. 66), at the constant map
`u ≡ q` from two spheres joined at a node (`twoSpheres`).

The memoir applies `π̂_a` to the pair `(ξ⁺, ξ⁻)` of a form on the two half-cylinders at the node
and keeps the form on the core.  On the fibre `fibScN` this is

  `ρ_a ξ = ξ - (1 - π̂_a) ξ`   (`saFLvl`),

with `1 - π̂_a` the idempotent `glTheta` of `GWMemoir.GlueFilledOps` on the node pair (carried by
the far part of the necks, so it acts on every level of the fibre); `ρ_a = id` unless
`0 < |a| < a₀`.  So:

* `saFLvl_idem`: `ρ_a ∘ ρ_a = ρ_a` on every level (`glTheta_idem`);
* `saFLvl_incl`: `ρ_a` commutes with the inclusions, an sc-operator `saFOp a`;
* `saFLvl_eq_sum`: `ρ_a ξ = ξ - ∑_k L_k (P_k ξ - π̂_a(P_k ξ))`, with the node pair `P_k` and the
  reinsertion `L_k` of `GWMemoir.GlueThetaReduction`;
* `saFLvl_eq_self_iff`: for `0 < |a| < a₀`, `ρ_a ξ = ξ` exactly when `π̂_a` is the identity on
  every node pair of `ξ`, i.e. `(a, P_k ξ)` lies in the core `K^Ŝ` of Theorem 2.50;
* `saFProj_isScSmooth`: `(a, ξ) ↦ ρ_a ξ` is sc-smooth on `{|a| < a₀} ⊂ ℂ ⊕ fibScN`, from
  `memoir_theorem_2_50_two` (`glueTheta_of_memoirTheorem250Two`);
* **`memoir_theorem_2_50_fib`**: `Ŝ_F = (ρ, fibScN, {|a| < a₀})` is an sc-smooth splicing, its core
  is an sc-smooth retract, `ρ_0 = id`, and its points over `0 < |a| < a₀` are the `ξ` on whose
  node pairs `π̂_a` is the identity.

The cut-off is `stdCutoff` throughout, as for `filledOp`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist stdCutoff isCutoff_stdCutoff)

section Proj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "TH" a => glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
  (glNodeX A) (glNodeY A)

/-! ## 1. `ρ_a` on the levels -/

/-- **`ρ_a = 1 - (1 - π̂_a)`** on level `m` of the fibre (`id` unless `0 < |a| < a₀`). -/
def saFLvl (m : ℕ) (a : ℂ) : SF m →L[ℝ] SF m :=
  ContinuousLinearMap.id ℝ _ - glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a

lemma glueThetaLvl_val {a : ℂ} (h : GlueSmall hG a) (m : ℕ) (x : SF m) :
    (glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a x).1 = (TH a) m x.1 := by
  simp only [glueThetaLvl, dif_pos h]
  change (x.1 + (1 : ℝ) • (TH a) m x.1) - x.1 = _
  rw [one_smul, add_sub_cancel_left]

lemma glueThetaLvl_not {a : ℂ} (h : ¬ GlueSmall hG a) (m : ℕ) :
    glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a = 0 := by
  simp only [glueThetaLvl, dif_neg h]

lemma saFLvl_apply (m : ℕ) (a : ℂ) (x : SF m) :
    saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a x =
      x - glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a x := rfl

lemma saFLvl_val {a : ℂ} (h : GlueSmall hG a) (m : ℕ) (x : SF m) :
    (saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a x).1 = x.1 - (TH a) m x.1 := by
  rw [saFLvl_apply, ← glueThetaLvl_val J hsm G δ h0 hmono hA hδ hδ0 hG h m x]; rfl

lemma saFLvl_not {a : ℂ} (h : ¬ GlueSmall hG a) (m : ℕ) (x : SF m) :
    saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a x = x := by
  rw [saFLvl_apply, glueThetaLvl_not J hsm G δ h0 hmono hA hδ hδ0 hG h, zero_apply, sub_zero]

/-- `ρ_0 = id`. -/
lemma saFLvl_zero (m : ℕ) (x : SF m) : saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG m 0 x = x :=
  saFLvl_not J hsm G δ h0 hmono hA hδ hδ0 hG (fun h => h.1 rfl) m x

/-- **`ρ_a ∘ ρ_a = ρ_a`** on every level. -/
theorem saFLvl_idem (m : ℕ) (a : ℂ) (x : SF m) :
    saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a (saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a x) =
      saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a x := by
  by_cases h : GlueSmall hG a
  · apply Subtype.ext
    rw [saFLvl_val J hsm G δ h0 hmono hA hδ hδ0 hG h, saFLvl_val J hsm G δ h0 hmono hA hδ hδ0 hG h,
      map_sub, glTheta_idem (glNodeX_ne_glNodeY A), sub_self, sub_zero]
  · rw [saFLvl_not J hsm G δ h0 hmono hA hδ hδ0 hG h, saFLvl_not J hsm G δ h0 hmono hA hδ hδ0 hG h]

/-- `ρ_a` commutes with the inclusions of the fibre. -/
theorem saFLvl_incl (m : ℕ) (a : ℂ) (x : SF (m + 1)) :
    (SF).incl m (saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG (m + 1) a x) =
      saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a ((SF).incl m x) := by
  by_cases h : GlueSmall hG a
  · have e := (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2).incl_comm m x
    simp only [saFLvl_apply, glueThetaLvl, dif_pos h, sub_apply, ContinuousLinearMap.id_apply,
      map_sub]
    erw [e]
    rfl
  · rw [saFLvl_not J hsm G δ h0 hmono hA hδ hδ0 hG h, saFLvl_not J hsm G δ h0 hmono hA hδ hδ0 hG h]

/-- `ρ_a` as an sc-operator of the fibre. -/
def saFOp (a : ℂ) : ScOperator SF SF where
  lvl m := saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a
  incl_comm m x := saFLvl_incl J hsm G δ h0 hmono hA hδ hδ0 hG m a x

lemma toBase_saFLvl (m : ℕ) (a : ℂ) (x : SF m) :
    (SF).toBase m (saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a x) =
      saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a ((SF).toBase m x) :=
  (saFOp J hsm G δ h0 hmono hA hδ hδ0 hG a).toBase_comm m x

/-! ## 2. `ρ_a` through the node pair -/

/-- **`ρ_a ξ = ξ - ∑_k L_k (P_k ξ - π̂_a(P_k ξ))`** for `|a| < a₀`. -/
theorem saFLvl_eq_sum {a : ℂ} (ha : ‖a‖ < glA0 hG) (ξ : SF 0) :
    saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a ξ =
      ξ - ∑ k, glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0
        (glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ -
          Neck.piHatSc 2 δ h0 hmono isCutoff_stdCutoff
            (a, glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ)) := by
  rw [← glueThetaMap_eq_sum J hsm G δ h0 hmono hA hδ hδ0 hG (a, ξ) ha, saFLvl_apply,
    ← levelMap_zero (glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG),
    levelMap_glueThetaMap]

/-- The node pair of `(1 - π̂_a) ξ` is `(1 - π̂_a)` of the node pair of `ξ`. -/
lemma nodePairF_theta {a : ℂ} (ha : a ≠ 0) (ha2 : ‖a‖ < 1 / 2)
    (y : (fibreBlocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    nodePairF δ h0 hmono 0 k ((TH a) 0 y) =
      nodePairF δ h0 hmono 0 k y -
        Neck.piHatSc 2 δ h0 hmono isCutoff_stdCutoff (a, nodePairF δ h0 hmono 0 k y) := by
  rw [piHatSc_of_ne δ h0 hmono _ ha ha2]
  exact nodePairF_glTheta δ h0 hmono isCutoff_stdCutoff (Neck.two_le_glLength ha ha2) _ 0 k y

/-- **The points of the core over `0 < |a| < a₀`**: `ρ_a ξ = ξ` exactly when `π̂_a` is the
identity on every node pair of `ξ`. -/
theorem saFLvl_eq_self_iff {a : ℂ} (h : GlueSmall hG a) (ξ : SF 0) :
    saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a ξ = ξ ↔
      ∀ k, Neck.piHatSc 2 δ h0 hmono isCutoff_stdCutoff
        (a, glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ) =
          glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ := by
  have ha2 : ‖a‖ < 1 / 2 := lt_of_lt_of_le h.2 (glA0_le_half hG)
  have key : saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a ξ = ξ ↔ (TH a) 0 ξ.1 = 0 := by
    constructor
    · intro hx
      have e := congrArg Subtype.val hx
      rw [saFLvl_val J hsm G δ h0 hmono hA hδ hδ0 hG h] at e
      exact sub_eq_self.1 e
    · intro hx
      apply Subtype.ext
      rw [saFLvl_val J hsm G δ h0 hmono hA hδ hδ0 hG h, hx, sub_zero]
  rw [key]
  constructor
  · intro hx k
    have e := nodePairF_theta δ h0 hmono h.1 ha2 ξ.1 k
    rw [hx, map_zero] at e
    exact (sub_eq_zero.1 e.symm).symm
  · intro hk
    have hP : ∀ k, nodePairF δ h0 hmono 0 k ((TH a) 0 ξ.1) = 0 := fun k => by
      rw [nodePairF_theta δ h0 hmono h.1 ha2 ξ.1 k]
      exact sub_eq_zero.2 (hk k).symm
    have hs := sum_glReins_nodePairF δ h0 hmono (glSigma_spec hG).1 ((TH a) 0 ξ.1)
      (isFar_glTheta (glNodeX_ne_glNodeY A)
        (fun j => by linarith [glA0_spec_three hG h.1 h.2 j]) _)
      fun j k hx hy => glTheta_other hx hy _ _
    rw [← hs]
    simp only [hP, map_zero, Finset.sum_const_zero]

/-- In terms of the core `K^Ŝ` of Theorem 2.50 (`spl249_hatCore`). -/
theorem saFLvl_eq_self_iff_core {a : ℂ} (h : GlueSmall hG a) (ξ : SF 0) :
    saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a ξ = ξ ↔
      ∀ k, (a, glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ) ∈
        Neck.spl249_hatCore δ h0 hmono isCutoff_stdCutoff := by
  rw [saFLvl_eq_self_iff J hsm G δ h0 hmono hA hδ hδ0 hG h]
  have ha2 : ‖a‖ < 1 / 2 := lt_of_lt_of_le h.2 (glA0_le_half hG)
  exact forall_congr' fun k => ⟨fun hk => ⟨ha2, hk⟩, fun hk => hk.2⟩

/-- **`ρ_a` changes a form only on the far part of the necks**: `ξ - ρ_a ξ` is carried by
`s ≥ σ` in the polar coordinates (no disc blocks). -/
theorem saFLvl_sub_isFar (a : ℂ) (ξ : SF 0) :
    IsFar (glSigma hG) (ξ.1 - (saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a ξ).1) := by
  by_cases h : GlueSmall hG a
  · rw [saFLvl_val J hsm G δ h0 hmono hA hδ hδ0 hG h, sub_sub_cancel]
    exact isFar_glTheta (glNodeX_ne_glNodeY A) (glA0_spec hG h.1 h.2) _
  · rw [saFLvl_not J hsm G δ h0 hmono hA hδ hδ0 hG h, sub_self]
    refine ⟨rfl, fun jk => ?_⟩
    change Neck.Van _ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) 0)
    rw [map_zero]; exact Neck.van_zero _

/-! ## 3. The sc-smooth splicing of the fibre -/

/-- `(a, ξ) ↦ ρ_a ξ` on `ℂ ⊕ fibScN`. -/
def saFMap (p : (linFamDom SF) 0) : SF 0 := saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 p.1 p.2

lemma saFMap_eq (p : (linFamDom SF) 0) :
    saFMap J hsm G δ h0 hmono hA hδ hδ0 hG p =
      p.2 - glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG p := by
  rw [saFMap, saFLvl_apply, ← levelMap_zero (glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG),
    levelMap_glueThetaMap]

/-- **`(a, ξ) ↦ ρ_a ξ` is sc-smooth** on `{|a| < a₀} ⊂ ℂ ⊕ fibScN` (Theorem 2.50(2),
`memoir_theorem_2_50_two`, through `glueTheta_of_memoirTheorem250Two`). -/
theorem saFProj_isScSmooth :
    IsScSmooth (linFamU SF (glA0 hG)) (saFMap J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have hU : IsScDomain (linFamDom SF) (linFamU SF (glA0 hG)) := isScDomain_linFamU
  have hΘ := glueTheta_of_memoirTheorem250Two J hsm G δ h0 hmono hA hδ hδ0 hG
    (Neck.memoir_theorem_2_50_two δ h0 hmono isCutoff_stdCutoff)
  have hid : IsScSmooth (linFamU SF (glA0 hG)) fun p : (linFamDom SF) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SF).isScSmooth hU
  exact (hid.sub hU hΘ).congr hU fun p _ => (saFMap_eq J hsm G δ h0 hmono hA hδ hδ0 hG p).symm

/-- The parameter disk `{|a| < a₀}`. -/
def saFBall : Set ((ScBanach.const ℂ) 0) := {a | ‖a‖ < glA0 hG}

lemma saFBall_relOpen : IsRelOpenInQuadrant (ScBanach.const ℂ) univ (saFBall hG) :=
  ⟨isPartialQuadrant_univ _, saFBall hG, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩

/-- **Theorem 2.50 on the fibre**: the splicing `Ŝ_F = (ρ, fibScN, {|a| < a₀})`. -/
def saFSplicing : ScSplicing (ScBanach.const ℂ) SF univ where
  V := saFBall hG
  proj := saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0
  relOpen := saFBall_relOpen hG
  idem a _ := ContinuousLinearMap.ext fun ξ => saFLvl_idem J hsm G δ h0 hmono hA hδ hδ0 hG 0 a ξ
  isScSmooth := by
    have e : (saFBall hG) ×ˢ (univ : Set (SF 0)) = linFamU SF (glA0 hG) := by
      ext p; simp [saFBall, linFamU]
    rw [e]
    exact saFProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **Theorem 2.50 for the forms of class `(2, δ₀)` near the nodal constant map** (Memoir
pp. 51–52, with the splicing of p. 31 and the fibre of p. 66):
(1) `Ŝ_F = (ρ, fibScN, {|a| < a₀})` is an sc-smooth splicing, `ρ_a = ξ ↦ ξ - (1 - π̂_a) ξ` on the
    node pair, `ρ_0 = id`, and every `ρ_a` is an sc-operator;
(2) its splicing core is an sc-smooth retract of `ℂ ⊕ fibScN`;
(3) for `0 < |a| < a₀`, `(a, ξ)` lies in the core exactly when `(a, P_k ξ) ∈ K^Ŝ` for every
    coordinate `k`;
(4) `ξ - ρ_a ξ` is carried by the far part of the necks. -/
theorem memoir_theorem_2_50_fib :
    0 < glA0 hG ∧
    (∃ S : ScSplicing (ScBanach.const ℂ) SF univ, S.V = {a | ‖a‖ < glA0 hG} ∧
      (∀ a, S.proj a = saFOp J hsm G δ h0 hmono hA hδ hδ0 hG a 0) ∧
      IsScRetract ((ScBanach.const ℂ).prod SF) (univ ×ˢ univ) S.core ∧
      ∀ a ξ, a ≠ 0 → ‖a‖ < glA0 hG → ((a, ξ) ∈ S.core ↔
        ∀ k, (a, glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ) ∈
          Neck.spl249_hatCore δ h0 hmono isCutoff_stdCutoff)) ∧
    (∀ ξ, saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 0 ξ = ξ) ∧
    ∀ a ξ, IsFar (glSigma hG) (ξ.1 - (saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a ξ).1) := by
  refine ⟨glA0_pos hG, ⟨saFSplicing J hsm G δ h0 hmono hA hδ hδ0 hG, rfl, fun _ => rfl,
    (saFSplicing J hsm G δ h0 hmono hA hδ hδ0 hG).isScRetract_core, fun a ξ ha h => ?_⟩,
    saFLvl_zero J hsm G δ h0 hmono hA hδ hδ0 hG 0, saFLvl_sub_isFar J hsm G δ h0 hmono hA hδ hδ0 hG⟩
  change (‖a‖ < glA0 hG ∧ saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a ξ = ξ) ↔ _
  rw [and_iff_right h]
  exact saFLvl_eq_self_iff_core J hsm G δ h0 hmono hA hδ hδ0 hG ⟨ha, h⟩ ξ

end Proj

end GWMemoir

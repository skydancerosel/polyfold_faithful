import GWMemoir.SaFredAllIndex

/-!
# The filling isomorphism over `a ≠ 0`: `(1 - ρ_a) T_a : ker π_a → ker ρ_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8 (p. 104),
Proposition 4.15 (p. 107) and (4.18) (p. 116), with Theorems 2.49 and 2.50 (pp. 50–52), on the
strong bundle `K → O` of `GWMemoir.SaFredBundle`.  For `0 < |a| < a₂`, `R = φ(|a|)`:

* **`saFredNe_inj`**: `(1 - ρ_a) T_a` is injective on `ker π_a`: if `ρ_a T_a w = T_a w`, then
  `(a, w) ∈ O` (`mem_saO_of_rho`), i.e. `π_a w = w`.
* **`saFredNe_onto`**: `(1 - ρ_a) T_a` maps `ker π_a` onto `ker ρ_a`.  For `ζ ∈ ker ρ_a`:
  - Proposition 4.15 (`cyl_dbar_iso_C`): `∂̄₀ X = ⊖̂_a(ζ)(· + R/2)` for some `X = (c', W)`;
  - Theorem 2.49 (`Neck.phi_psi`): the pair `x_k = Ψ_a(0, (c'_k, W_k(· - R/2)))` has
    anti-gluing part `(c'_k, W_k(· - R/2))`;
  - the reinsertion `v = ∑_k L_k x_k` has these anti-gluing parts (`saAnti_saIns`), and so has
    `w = v - π_a v ∈ ker π_a` (`saAnti_saProj`);
  - by (4.18) on the whole cylinder (`glKE_antiGlue_univ`), `⊖̂_a(T_a w) = ∂̄₀ ⊖_a(w) = ⊖̂_a(ζ)`;
  - `d = (1 - ρ_a) T_a w - ζ` has `ρ_a d = 0` and `⊖̂_a(d) = 0`, so `ρ_a d = d`
    (`saFLvl_eq_self_iff_anti`), and `d = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (shH glLength glTwist isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FG" => fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "RHO" => saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PI" => saProj J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "UU" => saBU J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PK" => saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "LK" => saInsOp J hsm G δ h0 hmono hA hδ hδ0 hG

lemma shH_neg_self {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (c : ℝ) (u : H k hd) :
    shH (-c) 0 (shH c 0 u) = u := by
  rw [Neck.shH_comp_shH, neg_add_cancel, add_zero, Neck.shH_zero_zero]

lemma shH_self_neg {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (c : ℝ) (u : H k hd) :
    shH c 0 (shH (-c) 0 u) = u := by
  rw [Neck.shH_comp_shH, add_neg_cancel, add_zero, Neck.shH_zero_zero]

/-- **Injectivity on `ker π_a`**: if `π_a w = 0` and `(1 - ρ_a) T_a w = 0`, then `w = 0`. -/
theorem saFredNe_inj {a : ℂ} (h2 : ‖a‖ < saA2 hG) (w : SE 0) (hw : PI a w = 0)
    (h : FG (a, w) - RHO 0 a (FG (a, w)) = 0) : w = 0 := by
  have hO := mem_saO_of_rho J hsm G δ h0 hmono hA hδ hδ0 hG (a, w) h2 (sub_eq_zero.1 h).symm
  have hP := ((mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG _).1 hO).2
  change PI a w = w at hP
  rw [← hP, hw]

/-- **`(1 - ρ_a) T_a` maps `ker π_a` onto `ker ρ_a`** for `0 < |a| < a₂` (the onto half of
Proposition 4.15 on the anti-glued parts, through Theorem 2.49 and (4.18)). -/
theorem saFredNe_onto {a : ℂ} (ha : a ≠ 0) (h2 : ‖a‖ < saA2 hG) (ζ : SF 0)
    (hζ : RHO 0 a ζ = 0) : ∃ w : SE 0, PI a w = 0 ∧ FG (a, w) - RHO 0 a (FG (a, w)) = ζ := by
  have h1 : ‖a‖ < saA1 hG := h2.trans_le (saA2_le_a1 hG)
  have h0' : ‖a‖ < glA0 hG := h2.trans_le (saA2_le_a0 hG)
  have hhalf : ‖a‖ < 1 / 2 := saA1_half hG h1
  have hRσ : saSig hG + 3 ≤ glLength a / 2 := saA1_len hG ha h1
  have hR : 4 ≤ glLength a := by have := saSig_one hG; linarith
  have hR2 : 2 ≤ glLength a := Neck.two_le_glLength ha hhalf
  have hJ : IsCxMat (Jm (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simp only [one_mul] at this
    exact this
  -- the anti-glued part of `ζ`, translated by `R/2`, is `∂̄₀ X`
  obtain ⟨X, hX⟩ := (cyl_dbar_iso_C (hδ := Neck.δ_nonneg δ h0 hmono 0)
    (n := Module.finrank ℝ E) hJ isCutoff_stdCutoff hδ0 (hδ 0) (2 + 0)).1.2
    (fun k => shH (-(glLength a / 2)) 0 (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a)
      (glTwist a) (glNodeX A) (glNodeY A) 0 k ζ.1))
  -- the pairs with anti-gluing part `(c'_k, W_k(· - R/2))`
  let back : H (2 + 0 + 1) (Neck.δ_nonneg δ h0 hmono 0) →L[ℝ]
      H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) := inclH _ _ (by omega) le_rfl
  let y : Fin (Module.finrank ℝ E) → ℝ × (Neck.scCyl δ h0 hmono) 0 :=
    fun k => (X.1 k, shH (glLength a / 2) 0 (back (X.2 k)))
  let x : Fin (Module.finrank ℝ E) → (Neck.scPair δ h0 hmono) 0 :=
    fun k => Neck.Psi δ h0 hmono isCutoff_stdCutoff hR2 (glTwist a) 0
      ((0, y k) : (Neck.scG δ h0 hmono (glLength a)) 0)
  have hx : ∀ k, saAntiL δ h0 hmono isCutoff_stdCutoff ha hhalf (x k) = y k := fun k =>
    congrArg Prod.snd (Neck.phi_psi (δ := δ) (h0 := h0) (hmono := hmono) isCutoff_stdCutoff hR2
      (glTwist a) 0 ((0, y k) : (Neck.scG δ h0 hmono (glLength a)) 0))
  -- the reinsertion
  set v : SE 0 := ∑ k, LK k 0 (x k) with hvdef
  have hv : ∀ k, saAntiL δ h0 hmono isCutoff_stdCutoff ha hhalf (PK k 0 v) = y k := by
    intro k
    rw [hvdef, map_sum, map_sum]
    have e2 : ∀ k', saAntiL δ h0 hmono isCutoff_stdCutoff ha hhalf (PK k 0 (LK k' 0 (x k'))) =
        if k' = k then y k else 0 := by
      intro k'
      by_cases hk : k' = k
      · subst hk
        rw [if_pos rfl, ← hx k']
        exact saAnti_saIns δ h0 hmono isCutoff_stdCutoff _ _ (saSig_nonneg hG) k' hRσ _
      · rw [if_neg hk]
        exact saAnti_saIns_other δ h0 hmono isCutoff_stdCutoff _ _ (saSig_nonneg hG) k'
          (Ne.symm hk) _
    simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- the projection to `ker π_a`
  set w : SE 0 := v - PI a v with hwdef
  have hπ : PI a w = 0 := by
    rw [hwdef, map_sub, ← ContinuousLinearMap.comp_apply,
      saProj_idem J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1, sub_self]
  have hw : ∀ k, saAntiL δ h0 hmono isCutoff_stdCutoff ha hhalf (PK k 0 w) = y k := fun k => by
    rw [hwdef, map_sub, map_sub,
      saAnti_saProj J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff ha h1 v k, sub_zero, hv k]
  -- the translated anti-gluing of `w` is `X`
  have hXw : glKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
      (glNodeY A) 0 w.1 = X := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · change glC δ h0 hmono (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k w.1 = X.1 k
      rw [glC_eq_phi δ h0 hmono isCutoff_stdCutoff hR2]
      exact congrArg Prod.fst (hw k)
    · change glKECast δ h0 hmono 0 (shH (-(glLength a / 2)) 0 (glAntiW δ h0 hmono
        isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k w.1)) = X.2 k
      rw [glAntiW_eq_phi δ h0 hmono isCutoff_stdCutoff hR2]
      have e := congrArg Prod.snd (hw k)
      change (Neck.Phi δ h0 hmono isCutoff_stdCutoff hR2 (glTwist a) 0
        (nodePairE δ h0 hmono 0 k w.1)).2.2 = shH (glLength a / 2) 0 (back (X.2 k)) at e
      rw [e, shH_neg_self]
      exact valCLM_injective rfl
  -- (4.18): `⊖̂_a(T_a w) = ⊖̂_a(ζ)`
  set Tw : SF 0 := filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha h0' 0 w with hTw
  have hanti : ∀ k, glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
      (glNodeY A) 0 k Tw.1 = glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (glNodeX A) (glNodeY A) 0 k ζ.1 := by
    intro k
    have e := congrFun ((glKE_dbarCL_anti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
      (glNodeX A) (glNodeY A) 0 (J.J q) w.1).symm.trans (hXw ▸ hX)) k
    rw [← glKE_antiGlue_univ J hsm G δ h0 hmono hA hδ hδ0 hG ha h0' hR w k] at e
    have e' := congrArg (shH (glLength a / 2) 0) e
    rwa [shH_self_neg, shH_self_neg] at e'
  -- `d = (1 - ρ_a) T_a w - ζ` vanishes
  have hsm' : GlueSmall hG a := ⟨ha, h0'⟩
  have hρρ : ∀ k, glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
      (glNodeY A) 0 k (RHO 0 a Tw).1 = 0 :=
    (saFLvl_eq_self_iff_anti J hsm G δ h0 hmono hA hδ hδ0 hG hsm' _).1
      (saFLvl_idem J hsm G δ h0 hmono hA hδ hδ0 hG 0 a Tw)
  set d : SF 0 := Tw - RHO 0 a Tw - ζ with hd
  have hdanti : ∀ k, glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
      (glNodeY A) 0 k d.1 = 0 := fun k => by
    have e : d.1 = Tw.1 - (RHO 0 a Tw).1 - ζ.1 := rfl
    rw [e, map_sub, map_sub, hanti k, hρρ k, sub_zero, sub_self]
  have hdρ : RHO 0 a d = d :=
    (saFLvl_eq_self_iff_anti J hsm G δ h0 hmono hA hδ hδ0 hG hsm' d).2 hdanti
  have hdρ0 : RHO 0 a d = 0 := by
    rw [hd, map_sub, map_sub, saFLvl_idem, hζ, sub_self, sub_zero]
  refine ⟨w, hπ, ?_⟩
  rw [fGlue_of_ne J hsm G δ h0 hmono hA hδ hδ0 hG ha h0' w]
  exact sub_eq_zero.1 (hdρ.symm.trans hdρ0)

end GWMemoir

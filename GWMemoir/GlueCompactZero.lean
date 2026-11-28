import GWMemoir.GlueCompactZeroAbs
import GWMemoir.GlueProp423

/-!
# Bullet (3) of Proposition 4.23 at the nodal parameter `a₀ = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
bullet (3), at `a₀ = 0`, for the filled operators `T_a = hatScale a ∘ (D + K_a)` at the nodal
constant map (`GWMemoir.GlueProp423`, `GlueCompactZero`); the memoir's route is Proposition 5.5
(pp. 152–160) with `J` constant.

## The estimate

`GlueKEstimate`: for every level `m` there are `C` and `r > 0` with
`‖K_a h‖_{F_m} ≤ C ‖D h + K_a h‖_{F_m}` for `0 < |a| < r` and `h ∈ E_m`.

`K_a h = ½ ⊡̂_a⁻¹(β_a'(r⁺ - τr⁻), β_a'(r⁺ + τr⁻ - 2c'))` is carried by the centre
`|s - R/2| ≤ 2` of the glued neck, and `D h + K_a h = hatScale a⁻¹ (T_a h)` carries the
right-hand sides of the equations (5.36) (`memoir_equation_4_18_glue`,
`memoir_equation_4_18_antiGlue`; `hatScale a` only doubles the hat anti-gluing part).  So the
estimate says that the solutions of (5.36) are controlled at the centre of the neck by the
right-hand side, uniformly in `a`; both sides are unchanged by adding a constant to `h`.  In the memoir this is the
part of the proof of Proposition 5.5 that uses Propositions 4.13–4.16: the glued part through
Proposition 4.16, the anti-glued part through Proposition 4.15, with the total gluing estimates
4.13, 4.14.

## Statements

* `gluePOp a = D + K_a` for all `a` (`K_a = 0` unless `0 < |a| < a₀`); `glueFam_eq_hatScale`:
  `T_a = hatScale a ∘ (D + K_a)`.
* `glueCstL n`, `glueEllL n`: the constant sections on level `n`, and the constant at the node
  `glNodeX`, with `glueEllL n ∘ glueCstL n = id`.
* `glueD_estimate`: `‖h‖ ≤ C (‖D h‖ + |c(h)|)` on every level (the classical case: `D` is onto
  with kernel the constants, `crScN_isFredholm_lvl`, `crLvN_ker`).
* `gluePOp_estimate`: from `GlueKEstimate`, `‖h‖ ≤ C (‖D h + K_a h‖ + |c(h)|)` uniformly in `a`.
* **`glueCompactZero_of_kEstimate`**: `GlueThetaScSmooth` and `GlueKEstimate` give
  `GlueCompactZero`, through `exists_subseq_of_uniform_estimate` (the decomposition at the end of
  the proof of Proposition 5.5).
* `memoir_proposition_4_23_glue_of_kEstimate`, `memoir_proposition_4_8_glue_of_kEstimate`.

The converse, `GlueCompactZero → GlueKEstimate`, is `GWMemoir.GlueCompactZeroConv`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold

/-- The zero sc⁺-operator. -/
def scPlusZero (E F : ScBanach) : ScPlus E F where
  lvl _ := 0
  incl_comm _ _ := by simp

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. `D + K_a` for every `a` -/

open scoped Classical in
/-- `K_a` for `0 < |a| < a₀`, and `0` otherwise. -/
def glueKPlus (a : ℂ) : ScPlus SE SF :=
  if h : GlueSmall hG a then glueK J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 else scPlusZero _ _

/-- `D + K_a`. -/
def gluePOp (a : ℂ) : ScOperator SE SF :=
  DD + (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator

lemma glueKPlus_of {a : ℂ} (h : GlueSmall hG a) :
    glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a = glueK J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 :=
  dif_pos h

lemma glueKPlus_of_not {a : ℂ} (h : ¬ GlueSmall hG a) (m : ℕ) (x : SE m) :
    (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator m x = 0 := by
  rw [glueKPlus, dif_neg h, ScPlus.toScOperator_apply]
  change (SF).incl m 0 = 0
  exact map_zero _

/-- **`T_a = hatScale a ∘ (D + K_a)`** for `0 < |a| < a₀`. -/
lemma glueFam_eq_hatScale {a : ℂ} (h : GlueSmall hG a) (m : ℕ) (x : SE m) :
    glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a m x =
      hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 m (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a m x) := by
  rw [glueFam_of J hsm G δ h0 hmono hA hδ hδ0 hG h, gluePOp, glueKPlus_of J hsm G δ h0 hmono hA hδ hδ0 hG h]
  rfl

/-- `T_a = D = D + K_a` otherwise. -/
lemma glueFam_eq_of_not {a : ℂ} (h : ¬ GlueSmall hG a) (m : ℕ) (x : SE m) :
    glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a m x = gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a m x := by
  rw [glueFam_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h, gluePOp, ScOperator.add_apply,
    glueKPlus_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h, add_zero]

/-- **Every `D + K_a` is Fredholm of index `dim E` on every level** (Proposition 1.1.11 of the
book). -/
lemma gluePOp_isFredholm (a : ℂ) (n : ℕ) :
    (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a n).IsFredholm ∧
      fredholmIndex (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a n) = Module.finrank ℝ E := by
  obtain ⟨h1, h2⟩ := proposition_1_1_11_index_lvl (crScN_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG)
    (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a) n
  exact ⟨h1, h2.trans (scIndex_crScN J hsm G δ h0 hmono hA hδ hδ0 hG)⟩

/-! ## 2. The constants and the constant at the node -/

/-- **The constant sections on level `n`.** -/
def glueCstL (n : ℕ) : E →L[ℝ] SE n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => cstLvN δ h0 hmono hA hδ n e
      map_add' := fun e e' => Subtype.ext ((blocks A δ h0 hmono).toBase_injective n (by
        change (blocks A δ h0 hmono).toBase n (cstLvN δ h0 hmono hA hδ n (e + e')).1 =
          (blocks A δ h0 hmono).toBase n ((cstLvN δ h0 hmono hA hδ n e).1 + (cstLvN δ h0 hmono hA hδ n e').1)
        rw [map_add, toBase_cstLvN, toBase_cstLvN, toBase_cstLvN]
        exact (constBlocksN A δ h0 hmono).map_add e e'))
      map_smul' := fun c e => Subtype.ext ((blocks A δ h0 hmono).toBase_injective n (by
        change (blocks A δ h0 hmono).toBase n (cstLvN δ h0 hmono hA hδ n (c • e)).1 =
          (blocks A δ h0 hmono).toBase n (c • (cstLvN δ h0 hmono hA hδ n e).1)
        rw [map_smul, toBase_cstLvN, toBase_cstLvN]
        exact (constBlocksN A δ h0 hmono).map_smul c e)) }

lemma glueCstL_apply (n : ℕ) (e : E) :
    glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG n e = cstLvN δ h0 hmono hA hδ n e := rfl

lemma incl_glueCstL (n : ℕ) (e : E) :
    (SE).incl n (glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG (n + 1) e) =
      glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG n e :=
  incl_cstLvN δ h0 hmono hA hδ n e

lemma toBase_glueCstL (n : ℕ) (e : E) :
    (SE).toBase n (glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG n e) = cstScN J hsm G δ h0 hmono hA hδ hδ0 hG e := by
  apply Subtype.ext
  rw [show ((SE).toBase n (glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG n e)).1 =
    (blocks A δ h0 hmono).toBase n (cstLvN δ h0 hmono hA hδ n e).1 from
      ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_sectionSpace A δ h0 hmono) _ _, toBase_cstLvN]
  rfl

/-- The constant at the node `glNodeX`, on level `0`, as a vector of `E`. -/
def glueEll0 : SE 0 →L[ℝ] E :=
  (((Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv :
      (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E) : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).comp
    ((ContinuousLinearMap.pi fun k => neckCL δ h0 hmono 0 (glNodeX A, k)).comp
      ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL)

/-- **The constant at the node** on level `n`. -/
def glueEllL (n : ℕ) : SE n →L[ℝ] E :=
  (glueEll0 J hsm G δ h0 hmono hA hδ hδ0 hG).comp ((SE).toBase n)

lemma glueEll0_cst (e : E) : glueEll0 J hsm G δ h0 hmono hA hδ hδ0 hG (cstScN J hsm G δ h0 hmono hA hδ hδ0 hG e) = e := by
  have h : (fun k => neckCL δ h0 hmono 0 (glNodeX A, k) (constBlocks A δ h0 hmono e)) =
      (Module.finBasis ℝ E).equivFun e := by
    funext k
    rfl
  change (Module.finBasis ℝ E).equivFun.symm
    (fun k => neckCL δ h0 hmono 0 (glNodeX A, k) (constBlocks A δ h0 hmono e)) = e
  rw [h, LinearEquiv.symm_apply_apply]

lemma glueEllL_cst (n : ℕ) (e : E) :
    glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG n (glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG n e) = e := by
  rw [glueEllL, ContinuousLinearMap.comp_apply, toBase_glueCstL, glueEll0_cst]

lemma glueEllL_succ (n : ℕ) (x : SE (n + 1)) :
    glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG (n + 1) x =
      glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG n ((SE).incl n x) := rfl

/-- `D` vanishes on the constants. -/
lemma crScN_glueCst (n : ℕ) (e : E) : DD n (glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG n e) = 0 :=
  crLvN_cstLvN J hsm G δ h0 hmono hA hδ n e

/-- `K_a` vanishes on the constants. -/
lemma glueKPlus_glueCst (a : ℂ) (n : ℕ) (e : E) :
    (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator n
      (glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG n e) = 0 := by
  by_cases h : GlueSmall hG a
  · apply (SF).toBase_injective n
    rw [ScOperator.toBase_comm, toBase_glueCstL, map_zero, glueKPlus_of J hsm G δ h0 hmono hA hδ hδ0 hG h]
    exact glueK_const J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 e
  · exact glueKPlus_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h n _

lemma gluePOp_glueCst (a : ℂ) (n : ℕ) (e : E) :
    gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a n (glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG n e) = 0 := by
  rw [gluePOp, ScOperator.add_apply, crScN_glueCst, glueKPlus_glueCst, add_zero]

/-! ## 3. The estimates -/

/-- **The estimate for `D` modulo the constants**, on every level: `D` is onto with kernel the
constants (the classical case, `crScN_isFredholm_lvl`, `crLvN_ker`). -/
theorem glueD_estimate (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x : SE n,
    ‖x‖ ≤ C * (‖DD n x‖ + ‖glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG n x‖) :=
  exists_estimate_of_surjective (crScN_isFredholm_lvl J hsm G δ h0 hmono hA hδ hδ0 hG n).2.1
    (crScN_glueCst J hsm G δ h0 hmono hA hδ hδ0 hG n) (glueEllL_cst J hsm G δ h0 hmono hA hδ hδ0 hG n)
    fun x hx => crLvN_ker J hsm G δ h0 hmono hA hδ n x hx

/-- **The estimate on the centre of the neck** (the missing input of Proposition 5.5): on every
level `m`, `‖K_a h‖_{F_m} ≤ C ‖D h + K_a h‖_{F_m}` for `0 < |a| < r` and `h ∈ E_m`, with `C`
and `r > 0` independent of `a`.  `K_a h` is carried by `|s - R/2| ≤ 2` on the glued neck, and
`D h + K_a h = hatScale a⁻¹ (T_a h)` carries the right-hand sides of (5.36).  Given
`GlueKScSmooth` and `GlueThetaScSmooth` it is equivalent to `GlueCompactZero`
(`glueKEstimate_iff_compactZero`). -/
def GlueKEstimate : Prop :=
  ∀ m : ℕ, ∃ C r : ℝ, 0 < r ∧ ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG), ‖a‖ < r → ∀ x : SE m,
    ‖(glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator m x‖ ≤
      C * ‖(DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator) m x‖

/-- `GlueKEstimate` for `glueKPlus`, every `|a| < r`. -/
lemma glueKPlus_estimate (hKE : GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG) (m : ℕ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ a : ℂ, ‖a‖ < r → ∀ x : SE m,
      ‖(glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator m x‖ ≤
        C * ‖gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a m x‖ := by
  obtain ⟨C, r, hr, hC⟩ := hKE m
  refine ⟨max C 0, r, le_max_right _ _, hr, fun a ha x => ?_⟩
  by_cases h : GlueSmall hG a
  · have := hC a h.1 h.2 ha x
    rw [gluePOp, glueKPlus_of J hsm G δ h0 hmono hA hδ hδ0 hG h]
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [glueKPlus_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h, norm_zero]
    exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

/-- **The uniform estimate for `D + K_a` modulo the constants**: `GlueKEstimate` and
`glueD_estimate` give `‖h‖ ≤ C (‖D h + K_a h‖ + |c(h)|)` for `|a| < r`. -/
theorem gluePOp_estimate (hKE : GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG) (m : ℕ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ a : ℂ, ‖a‖ < r → ∀ x : SE m,
      ‖x‖ ≤ C * (‖gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a m x‖ +
        ‖glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG m x‖) := by
  obtain ⟨CK, r, hCK, hr, hK⟩ := glueKPlus_estimate J hsm G δ h0 hmono hA hδ hδ0 hG hKE m
  obtain ⟨CD, hCD, hD⟩ := glueD_estimate J hsm G δ h0 hmono hA hδ hδ0 hG m
  refine ⟨CD * (1 + CK), r, by positivity, hr, fun a ha x => ?_⟩
  set P := gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a m x
  set K := (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator m x
  have hDx : DD m x = P - K := by
    simp only [P, K, gluePOp, ScOperator.add_apply, add_sub_cancel_right]
  have h1 : ‖DD m x‖ ≤ (1 + CK) * ‖P‖ := by
    rw [hDx]
    have := hK a ha x
    calc ‖P - K‖ ≤ ‖P‖ + ‖K‖ := norm_sub_le _ _
      _ ≤ ‖P‖ + CK * ‖P‖ := by gcongr
      _ = (1 + CK) * ‖P‖ := by ring
  calc ‖x‖ ≤ CD * (‖DD m x‖ + ‖glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG m x‖) := hD x
    _ ≤ CD * ((1 + CK) * ‖P‖ + (1 + CK) * ‖glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG m x‖) := by
        gcongr
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    _ = CD * (1 + CK) * (‖P‖ + ‖glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG m x‖) := by ring

/-! ## 4. `hatScale a⁻¹`, uniformly near `0` -/

open scoped Classical in
/-- `hatScale a⁻¹` on level `n` for `0 < |a| < a₀`, the identity otherwise. -/
def glueSInv (n : ℕ) (a : ℂ) : SF n →L[ℝ] SF n :=
  if h : GlueSmall hG a then
    (((hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2) n).symm : SF n →L[ℝ] SF n)
  else ContinuousLinearMap.id ℝ _

lemma glueSInv_glueFam (n : ℕ) (a : ℂ) (x : SE n) :
    glueSInv J hsm G δ h0 hmono hA hδ hδ0 hG n a (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a n x) =
      gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a n x := by
  by_cases h : GlueSmall hG a
  · rw [glueSInv, dif_pos h, glueFam_eq_hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  · rw [glueSInv, dif_neg h, glueFam_eq_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h]
    rfl

lemma glueSInv_incl (m : ℕ) (a : ℂ) (z : SF (m + 1)) :
    glueSInv J hsm G δ h0 hmono hA hδ hδ0 hG m a ((SF).incl m z) =
      (SF).incl m (glueSInv J hsm G δ h0 hmono hA hδ hδ0 hG (m + 1) a z) := by
  by_cases h : GlueSmall hG a
  · rw [glueSInv, glueSInv, dif_pos h, dif_pos h]
    exact ((hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2).symm.incl_comm m z).symm
  · rw [glueSInv, glueSInv, dif_neg h, dif_neg h]
    rfl

lemma norm_glueSInv_le (n : ℕ) (a : ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ‖glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG n a‖ ≤ C) :
    ‖glueSInv J hsm G δ h0 hmono hA hδ hδ0 hG n a‖ ≤ 2 + C := by
  by_cases h : GlueSmall hG a
  · rw [glueSInv, dif_pos h]
    exact norm_hatScale_symm_le J hsm G δ h0 hmono hA hδ hδ0 hG h n hC0 hC
  · rw [glueSInv, dif_neg h]
    exact (ContinuousLinearMap.norm_id_le).trans (by linarith)

/-! ## 5. Bullet (3) at `a₀ = 0` -/

/-- **Bullet (3) of Proposition 4.23 at the nodal parameter `a₀ = 0`**, from the uniform bound on
`hatScale a⁻¹` (`GlueThetaScSmooth`) and the estimate on the centre of the neck
(`GlueKEstimate`).  Along `a_j → 0`, `(D + K_{a_j}) h_j = hatScale a_j⁻¹ (y_j + z_j)`, and
`exists_subseq_of_uniform_estimate` applies to `D + K_{a_j}` with the uniform estimate
`gluePOp_estimate` on the levels `m` and `m + 1`. -/
theorem glueCompactZero_of_kEstimate (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hKE : GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG) :
    GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG := by
  intro m a h y z har hat hhb hT hy hz
  have h00 : ‖(0 : ℂ)‖ < glA0 hG := by rw [norm_zero]; exact glA0_pos hG
  obtain ⟨C1, hC1, hev1⟩ := glueThetaLvl_bound J hsm G δ h0 hmono hA hδ hδ0 hG hΘ m h00
  obtain ⟨C2, hC2, hev2⟩ := glueThetaLvl_bound J hsm G δ h0 hmono hA hδ hδ0 hG hΘ (m + 1) h00
  obtain ⟨Cm, rm, hCm, hrm, hEm⟩ := gluePOp_estimate J hsm G δ h0 hmono hA hδ hδ0 hG hKE m
  obtain ⟨Cm1, rm1, hCm1, hrm1, hEm1⟩ := gluePOp_estimate J hsm G δ h0 hmono hA hδ hδ0 hG hKE (m + 1)
  have hr : ∀ᶠ b : ℂ in 𝓝 0, ‖b‖ < min rm rm1 := by
    have := (continuous_norm.tendsto (0 : ℂ)).eventually (gt_mem_nhds (a := min rm rm1)
      (b := ‖(0 : ℂ)‖) (by rw [norm_zero]; exact lt_min hrm hrm1))
    exact this
  have hall := (hat.eventually hev1).and ((hat.eventually hev2).and (hat.eventually hr))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  apply exists_subseq_of_shift N
  set b : ℕ → ℂ := fun j => a (j + N)
  obtain ⟨Mz, hMz⟩ := hz
  refine exists_subseq_of_uniform_estimate (V := E)
    (fun j => gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG (b j))
    (glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG m) (glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG (m + 1))
    (incl_glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG m) (glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG m)
    (glueEllL_cst J hsm G δ h0 hmono hA hδ hδ0 hG m)
    (fun j e => gluePOp_glueCst J hsm G δ h0 hmono hA hδ hδ0 hG (b j) m e)
    (fun j => gluePOp_isFredholm J hsm G δ h0 hmono hA hδ hδ0 hG (b j) m)
    (fun j => gluePOp_isFredholm J hsm G δ h0 hmono hA hδ hδ0 hG (b j) (m + 1))
    (C := max Cm Cm1) (fun j x => ?_) (fun j x => ?_) (h := fun j => h (j + N))
    (y := fun j => glueSInv J hsm G δ h0 hmono hA hδ hδ0 hG m (b j) (y (j + N)))
    (z := fun j => glueSInv J hsm G δ h0 hmono hA hδ hδ0 hG (m + 1) (b j) (z (j + N)))
    ?_ (fun j => ?_) ?_ ⟨(2 + C2) * Mz, fun j => ?_⟩
  · have hj := (hN (j + N) (by omega)).2.2
    refine (hEm (b j) (hj.trans_le (min_le_left _ _)) x).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hj := (hN (j + N) (by omega)).2.2
    refine (hEm1 (b j) (hj.trans_le (min_le_right _ _)) x).trans ?_
    rw [glueEllL_succ]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · obtain ⟨M, hM⟩ := hhb; exact ⟨M, fun j => hM _⟩
  · rw [← glueSInv_glueFam J hsm G δ h0 hmono hA hδ hδ0 hG, hT (j + N), map_add,
      glueSInv_incl J hsm G δ h0 hmono hA hδ hδ0 hG]
  · refine squeeze_zero_norm (a := fun j => (2 + C1) * ‖y (j + N)‖) (fun j => ?_)
      (((tendsto_add_atTop_iff_nat N).2 hy).norm.const_mul (2 + C1) |>.trans (by simp))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_glueSInv_le J hsm G δ h0 hmono hA hδ hδ0 hG m (b j) hC1 (hN (j + N) (by omega)).1)
      (norm_nonneg _))
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (norm_glueSInv_le J hsm G δ h0 hmono hA hδ hδ0 hG (m + 1) (b j) hC2
      (hN (j + N) (by omega)).2.1) (hMz _) (norm_nonneg _) (by linarith)

/-- The compactness of the family on the whole disc, from `GlueKEstimate`. -/
theorem glueCompact_of_kEstimate (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hKE : GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG) :
    LinFamCompact (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG) (glA0 hG) :=
  glueCompact J hsm G δ h0 hmono hA hδ hδ0 hG hK hΘ (glueCompactZero_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG hΘ hKE)

/-- **Memoir Proposition 4.23, p. 118, near the nodal constant map**, with bullet (3) at `a₀ = 0`
from `GlueKEstimate`. -/
theorem memoir_proposition_4_23_glue_of_kEstimate
    (hf : IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG))
    (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hKE : GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_23 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
      (linFamA SE) (linFamH SE) hf :=
  memoir_proposition_4_23_glue J hsm G δ h0 hmono hA hδ hδ0 hG hf hK hΘ
    (glueCompactZero_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG hΘ hKE)

/-- **Memoir Proposition 4.8, p. 104, in the coordinates `(a, η)` near the nodal constant map**,
from `GlueKScSmooth`, `GlueThetaScSmooth` and `GlueKEstimate`. -/
theorem memoir_proposition_4_8_glue_of_kEstimate (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hKE : GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_8 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_8_glue J hsm G δ h0 hmono hA hδ hδ0 hG hK hΘ
    (glueCompactZero_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG hΘ hKE)

end Glue

end GWMemoir

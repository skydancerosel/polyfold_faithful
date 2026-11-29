import GWMemoir.GlueKScSmoothModel

/-!
# `(a, η) ↦ K_a η` as the sum of the families `gkFam k`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116).

* `gkSide_eq_nodePair`: for `0 < |a| < 1/2`, the two sides of the twelve families at `a` give the
  node pair of `K_a η`, coordinate `k`.
* `glueKBase_eq_sum`: on `{|a| < a₀}`, `K_a η = ∑_k gkFam k a η`, from `∑_k L_k ∘ P_k = id` on
  the tuples carried by the far part of the necks at the node pair (`sum_glReins_nodePairF`).
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff ENNReal Manifold

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 IsCutoff shH reflH mulHL trH kq stdCutoff isCutoff_stdCutoff Zs stK lA lB lC lD
  gkMul gkRk1 gkRk2 dsZ shLp fam0K omgA cc gkInclSc qPo qNo glLength glTwist)

section NodePair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ)
  (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0)

local notation "hd0" => Neck.δ_nonneg δ h0 hmono 0
local notation "KL" => glKL δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 v

/-- The first component of the node pair of `K_a v`. -/
lemma nodePairF_glKL_fst (X : H (2 + 0) hd0)
    (hX : valCLM _ _ X = valCLM _ _ (glKP δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v)) :
    (nodePairF δ h0 hmono 0 k ((fibreBlocks A δ h0 hmono).toBase 1 KL)).1 = qPo 2 δ h0 hmono 0 X := by
  rw [nodePairF_fst]
  congr 1
  apply valCLM_injective
  rw [hX]
  have e : ((fibreBlocks A δ h0 hmono).toBase 1 KL).2 (glNodeX A, k) =
      (Neck.scCylOff 2 δ h0 hmono).incl 0 (KL.2 (glNodeX A, k)) := rfl
  rw [e, glKL_x]
  exact Neck.shLp_neg_shLp _ _

/-- The second component of the node pair of `K_a v`. -/
lemma nodePairF_glKL_snd (X : H (2 + 0) hd0)
    (hX : valCLM _ _ X = valCLM _ _ (shH (-R) (-ϑ)
      (glKN δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v))) :
    (nodePairF δ h0 hmono 0 k ((fibreBlocks A δ h0 hmono).toBase 1 KL)).2 = qNo 2 δ h0 hmono 0 X := by
  rw [nodePairF_snd]
  congr 1
  apply valCLM_injective
  rw [hX]
  have e : ((fibreBlocks A δ h0 hmono).toBase 1 KL).2 (glNodeY A, k) =
      (Neck.scCylOff 2 δ h0 hmono).incl 0 (KL.2 (glNodeY A, k)) := rfl
  rw [e, glKL_y (glNodeX_ne_glNodeY A)]
  have e2 := Neck.reflH_reflH_eq_shH (A.s0 (glNodeY A)) (R + A.s0 (glNodeY A)) 0 ϑ
    (glCast δ h0 hmono 0 (glKN δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v))
  rw [show A.s0 (glNodeY A) - (R + A.s0 (glNodeY A)) = -R by ring, zero_sub] at e2
  have e3 := congrArg (valCLM _ _) e2
  change -Neck.rfLp _ _ (-Neck.rfLp _ _ _) = _
  rw [map_neg, neg_neg]
  exact e3

end NodePair

section Sides

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (k : Fin (Module.finrank ℝ E))

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "hd0" => Neck.δ_nonneg δ h0 hmono 0
local notation "hβs" => isCutoff_stdCutoff

/-- The `+` side: `([W⁺], 0)`. -/
abbrev gkWP (c : ℝ × ℝ) (η : SE 0) : H (2 + 0) hd0 :=
  inclH hd0 hd0 (by omega) le_rfl (stK (gkMul hβs Neck.contDiff_kG1) lA lB (3 + 0) hd0 c (neckWL δ h0 hmono 0 (glNodeX A, k) η.1)) +
  inclH hd0 hd0 (by omega) le_rfl (stK (gkMul hβs Neck.contDiff_kG2) lA lC (3 + 0) hd0 c (reflH 0 0 (neckWL δ h0 hmono 0 (glNodeY A, k) η.1))) +
  (1 / 2 : ℝ) • stK (gkRk1 hβs Neck.contDiff_F4) lA lB (2 + 0) hd0 c (dsZ δ h0 hmono 2 0 (neckWL δ h0 hmono 0 (glNodeX A, k) η.1)) +
  (1 / 2 : ℝ) • inclH hd0 hd0 (by omega) le_rfl (stK (gkRk2 hβs Neck.contDiff_F4) lA lB (3 + 0) hd0 c (neckWL δ h0 hmono 0 (glNodeX A, k) η.1)) +
  (1 / 2 : ℝ) • stK (gkRk1 hβs Neck.contDiff_F4) lA lC (2 + 0) hd0 c (dsZ δ h0 hmono 2 0 (reflH 0 0 (neckWL δ h0 hmono 0 (glNodeY A, k) η.1))) +
  (1 / 2 : ℝ) • inclH hd0 hd0 (by omega) le_rfl (stK (gkRk2 hβs Neck.contDiff_F4) lA lC (3 + 0) hd0 c (reflH 0 0 (neckWL δ h0 hmono 0 (glNodeY A, k) η.1)))

/-- The `-` side: `(0, [W⁻])`. -/
abbrev gkWN (c : ℝ × ℝ) (η : SE 0) : H (2 + 0) hd0 :=
  inclH hd0 hd0 (by omega) le_rfl (stK (gkMul hβs Neck.contDiff_kG4) lD lB (3 + 0) hd0 c (neckWL δ h0 hmono 0 (glNodeX A, k) η.1)) +
  inclH hd0 hd0 (by omega) le_rfl (stK (gkMul hβs Neck.contDiff_kG1) lD lC (3 + 0) hd0 c (reflH 0 0 (neckWL δ h0 hmono 0 (glNodeY A, k) η.1))) +
  (1 / 2 : ℝ) • stK (gkRk1 hβs Neck.contDiff_kG6) lD lB (2 + 0) hd0 c (dsZ δ h0 hmono 2 0 (neckWL δ h0 hmono 0 (glNodeX A, k) η.1)) +
  (1 / 2 : ℝ) • inclH hd0 hd0 (by omega) le_rfl (stK (gkRk2 hβs Neck.contDiff_kG6) lD lB (3 + 0) hd0 c (neckWL δ h0 hmono 0 (glNodeX A, k) η.1)) +
  (1 / 2 : ℝ) • stK (gkRk1 hβs Neck.contDiff_kG6) lD lC (2 + 0) hd0 c (dsZ δ h0 hmono 2 0 (reflH 0 0 (neckWL δ h0 hmono 0 (glNodeY A, k) η.1))) +
  (1 / 2 : ℝ) • inclH hd0 hd0 (by omega) le_rfl (stK (gkRk2 hβs Neck.contDiff_kG6) lD lC (3 + 0) hd0 c (reflH 0 0 (neckWL δ h0 hmono 0 (glNodeY A, k) η.1)))

lemma gkSide0_eq {a : ℂ} (ha : a ∈ omgA) (η : SE 0) :
    gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k 0 a 0 η =
      (qPo 2 δ h0 hmono 0 (gkWP J hsm G δ h0 hmono hA hδ hδ0 hG k (cc a) η), 0) := by
  simp only [gkSide, ScOperator.add_apply, Neck.fam0K_of_mem _ ha, gkTerm, Neck.mkT0]
  refine Prod.ext ?_ ?_
  · simp only [gkWP, map_add, map_smul, Prod.fst_add, Prod.smul_fst]
    rfl
  · simp only [Prod.snd_add, Prod.smul_snd]
    change (0 : Neck.scHalfNegOff 2 δ h0 hmono 0) + 0 + (1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • 0 +
      (1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • 0 = 0
    simp

lemma gkSide1_eq {a : ℂ} (ha : a ∈ omgA) (η : SE 0) :
    gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k 1 a 0 η =
      (0, qNo 2 δ h0 hmono 0 (gkWN J hsm G δ h0 hmono hA hδ hδ0 hG k (cc a) η)) := by
  simp only [gkSide, ScOperator.add_apply, Neck.fam0K_of_mem _ ha, gkTerm, Neck.mkT0]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]
    change (0 : Neck.scHalfPosOff 2 δ h0 hmono 0) + 0 + (1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • 0 +
      (1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • 0 = 0
    simp
  · simp only [gkWN, map_add, map_smul, Prod.snd_add, Prod.smul_snd]
    rfl

lemma mem_omgA_of_glueSmall {a : ℂ} (h : GlueSmall hG a) : a ∈ omgA :=
  ⟨h.1, lt_of_lt_of_le h.2 (glA0_le_half hG)⟩

lemma not_mem_omgA_zero : (0 : ℂ) ∉ omgA := fun h => h.1 rfl

/-- **The node pair of `K_a η`** from the twelve families of coordinate `k`. -/
theorem gkPair_eq {a : ℂ} (ha : a ∈ omgA) (η : SE 0) :
    (gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k 0 a + gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k 1 a) 0 η =
      nodePairF δ h0 hmono 0 k ((fibreBlocks A δ h0 hmono).toBase 1
        (glKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
          η.1)) := by
  rw [ScOperator.add_apply, gkSide0_eq J hsm G δ h0 hmono hA hδ hδ0 hG k ha,
    gkSide1_eq J hsm G δ h0 hmono hA hδ hδ0 hG k ha]
  refine Prod.ext ?_ ?_
  · change (qPo 2 δ h0 hmono 0 _ + 0 : Neck.scHalfPosOff 2 δ h0 hmono 0) = _
    rw [add_zero]
    refine (nodePairF_glKL_fst δ h0 hmono isCutoff_stdCutoff _ _ k η.1 _ ?_).symm
    rw [gk_val_fst]
    simp only [map_add, map_smul]
    rfl
  · change (0 + qNo 2 δ h0 hmono 0 _ : Neck.scHalfNegOff 2 δ h0 hmono 0) = _
    rw [zero_add]
    refine (nodePairF_glKL_snd δ h0 hmono isCutoff_stdCutoff _ _ k η.1 _ ?_).symm
    rw [gk_val_snd]
    simp only [map_add, map_smul]
    rfl

/-- **`K_a η = ∑_k gkFam k a η`** on `{|a| < a₀}`. -/
theorem glueKBase_eq_sum (p : (linFamDom SE) 0) (hp : p ∈ glueU J hsm G δ h0 hmono hA hδ hδ0 hG) :
    glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG p =
      ∑ k, Neck.famMap (gkFam J hsm G δ h0 hmono hA hδ hδ0 hG k) p := by
  obtain ⟨a, η⟩ := p
  change ‖a‖ < glA0 hG at hp
  let ι : fibScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0).subtypeL
  apply (show Function.Injective ι from Subtype.val_injective)
  rw [map_sum]
  by_cases h : GlueSmall hG a
  · have ha := mem_omgA_of_glueSmall hG h
    set z := (fibreBlocks A δ h0 hmono).toBase 1
      (glKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 η.1)
    have e : ∀ k, ι (Neck.famMap (gkFam J hsm G δ h0 hmono hA hδ hδ0 hG k) (a, η)) =
        glReins δ h0 hmono (glSigma_spec hG).1 0 k (nodePairF δ h0 hmono 0 k z) := fun k => by
      change glReins δ h0 hmono (glSigma_spec hG).1 0 k
        ((gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k 0 a +
          gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k 1 a) 0 η) = _
      rw [gkPair_eq J hsm G δ h0 hmono hA hδ hδ0 hG k ha]
    simp only [e]
    have hl : ι (glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG (a, η)) = z := by
      simp only [glueKBase, glueKMap, dif_pos h]
      rfl
    rw [hl, sum_glReins_nodePairF δ h0 hmono (glSigma_spec hG).1 z
      (isFar_glKL (glNodeX_ne_glNodeY A) (fun j => by linarith [glA0_spec_three hG h.1 h.2 j]) _)
      fun j k hx hy => ?_]
    change (Neck.scCylOff 2 δ h0 hmono).incl 0 ((glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
      (glTwist a) (glNodeX A) (glNodeY A) 0 η.1).2 (j, k)) = 0
    rw [glKL_other hx hy]
    exact map_zero _
  · have ha : a = 0 := by
      by_contra ha; exact h ⟨ha, hp⟩
    subst ha
    have e : ∀ k, ι (Neck.famMap (gkFam J hsm G δ h0 hmono hA hδ hδ0 hG k) (0, η)) = 0 :=
      fun k => by
        change ι (glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0
          ((gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k 0 0 +
            gkSide J hsm G δ h0 hmono hA hδ hδ0 hG k 1 0) 0 η)) = 0
        simp only [gkSide, ScOperator.add_apply, Neck.fam0K_of_not _ not_mem_omgA_zero, add_zero,
          map_zero]
    simp only [e, Finset.sum_const_zero]
    simp only [glueKBase, glueKMap, dif_neg h, map_zero]

end Sides

end GWMemoir

import GWMemoir.P1BunR7

/-!
# The part away from the second node for a corner chart: the forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §4 (pp. 101–121) and Theorem 1.12.

At `a₁ ≠ 0` and at height `≤ H < 1` on the sphere `A ∪ B` of a corner chart the glued map and the
glued forms for the parameters `(a₁, a₂)` are the ones for `(a₁, c)`, `c` small and fixed. Here `ξ` is
a section with `ex(z, ξ z)` the map glued at both nodes for `(a₁, c)`, and `χ` a diffeomorphism with
`Θ ∘ χ = M_{c₁}`.

* `p1brc8_ex`: `ex(χ y, ξ(χ y))` is the map on `A ∪ B` where the cut-off of `c` is `1`;
* `p1brc8_dn`: the same for the forms, from the fibre to the forms along `ξ`;
* `p1brc8_up`: from the forms along `ξ` to the fibre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The splitting of a form at a node -/

section B

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {a : ℂ}

lemma p1brc8_B_inl (T : P1Bu1Tr E a) {g : Form E sphere3} {z : S2} (h : g z = 0) :
    T.B g (Sum.inl z) = 0 := by
  by_cases hc : T.χ z = 1
  · rw [T.B_inl_of_eq hc, h, ContinuousLinearMap.comp_zero, smul_zero,
      ContinuousLinearMap.comp_zero]
  · rw [T.B_inl_of_ne hc, h, ContinuousLinearMap.comp_zero]

lemma p1brc8_B_inr (T : P1Bu1Tr E a) {g : Form E sphere3} {w : S2}
    (h : g (t4kI a w) = 0 ∨ zyB a (t4kI a w) = 1) : T.B g (Sum.inr w) = 0 := by
  rw [T.B_inr, p1bu1Cut_inr]
  have e : zwM (fun z => Neck.F4 (zyB a z)) (p1bu1Mz T.Ki g) (t4kI a w) = 0 := by
    change Neck.F4 (zyB a (t4kI a w)) • (T.Ki (t4kI a w)).comp (g (t4kI a w)) = 0
    rcases h with h | h
    · rw [h, ContinuousLinearMap.comp_zero, smul_zero]
    · rw [h, P1Bu1Tr.F4_one, zero_smul]
  refine (congrArg (fun L => ContinuousLinearMap.comp L
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w : E2 →L[ℝ] E2)) e).trans ?_
  exact ContinuousLinearMap.zero_comp _

end B

/-! ## 2. The corner chart -/

section C

variable {η : Section E2 chain3.X} {a₁ c : ℂ} {Θ χ : S2D} {N : HolAutS2} {ξ : Section E2 sphere3}

/-- The form on the sphere `A ∪ B` is the gluing at `A ∼ B`. -/
lemma p1brc8_Gf_inl (hη : ∀ y, IsUnit (p1byLg η y)) (ha₁ : a₁ ∈ t4kΛ) (F : Form E2 chain3.X)
    (z : S2) : p1bucGf a₁ (p1byU η) (p1bucL η F) (Sum.inl z) = p1byY11 hη ha₁ F (Sum.inl z) := by
  change zwPull (p1byS2 a₁) (p1bucPf a₁ (p1cgW1 (p1byU η)) (p1byPull0 (p1bucL η F))) z =
    zwPull (p1byS2 a₁) ((p1byT0 hη ha₁).H (p1byPull0 F)) z
  rw [p1buc8_H0]

/-- **The hat gluing at `B ∼ C` is not seen where the cut-off of `c` is `1`.** -/
lemma p1brc8_H_dn (ha₁ : a₁ ∈ t4kΛ) (hU : ∀ z, IsUnit (p1bu1M (p1bvcEta c η) z))
    (F : Form E2 chain3.X) {y : S2} (hy : zyB c y = 1) :
    (p1bu1TrN ha₁ (p1bvcEta c η) hU).H (p1bvcDn c F) (p1byS2 a₁ y) =
      p1bucPf a₁ (p1cgW1 (p1byU η)) (p1byPull0 (p1bucL η F)) (p1byS2 a₁ y) := by
  have h := p1buc6_WP ha₁.2 (p1bvcEta c η) (p1bvcDn c F)
  rw [p1bxWP, dif_pos ha₁] at h
  refine (congrFun h (p1byS2 a₁ y)).trans ?_
  have hW : p1bxPre (p1bvcEta c η) (Sum.inr (gwIso_R y)) = p1cgCmp (p1byU η) 1 (gwIso_R y) := by
    refine (p1bvc_pre_inr η c (gwIso_R y)).trans ?_
    rw [p1cgGl01_inr, gwIso_R_R]
    have h1 : p1NGl stdCutoff c (p1cgW2 (p1byU η)) y = p1cgW2 (p1byU η) (Sum.inl y) := by
      by_cases hn : y = -pt 2
      · exact if_pos (Or.inl hn)
      · exact if_pos (Or.inr (by rw [← hy]; exact (t4kG_of hn).symm))
    refine h1.trans ?_
    change p1cgCmp (p1byU η) 1 (rotS ntFlip y) = _
    rw [p1cg_R_eq_flip]
  refine p1buc6_congr ha₁.2 (p1bvc_pre_inl η c _) ?_ fun _ _ => ?_
  · change (p1bu1M (p1bvcEta c η) (p1byS2 a₁ y)).comp (p1byCmp 0 F (p1byS2 a₁ y)) = _
    rw [p1bvc_M]; rfl
  · rw [p1by_I_S ha₁]
    refine ⟨hW, ?_⟩
    change (p1bxKM (p1bvcEta c η) (gwIso_R y)).comp
      (p1byRot (p1bu1Glu c (p1byPull1 F)) (gwIso_R y)) =
      (p1byLg η (NTSph.comp chain3.k 1 (gwIso_R y))).comp (p1byCmp 1 F (gwIso_R y))
    have e1 : p1byRot (p1bu1Glu c (p1byPull1 F)) (gwIso_R y) = p1byCmp 1 F (gwIso_R y) := by
      have e2 : p1bu1Glu c (p1byPull1 F) (gwIso_R (gwIso_R y)) =
          p1byRot (p1byCmp 1 F) (gwIso_R (gwIso_R y)) := by
        rw [gwIso_R_R]; exact P1Bu1Tr.glu_of_b hy
      refine (congrArg (fun L : E2 →L[ℝ] E2 => L.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (gwIso_R y) : E2 →L[ℝ] E2)) e2).trans ?_
      exact congrFun (p1byRot_rot (p1byCmp 1 F)) (gwIso_R y)
    rw [e1, p1by_Lg_ghost η (by decide)]
    refine congrArg (fun L : E2 →L[ℝ] E2 => L.comp (p1byCmp 1 F (gwIso_R y))) ?_
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bxPre (p1bvcEta c η) (Sum.inr (gwIso_R y)))
      (p1bxPre (p1bvcEta c η) (Sum.inr (gwIso_R y))) = _
    rw [hW]

variable (ha₁ : a₁ ∈ t4kΛ) (hc : c ∈ t4kΛ) (H : P1BvtBase a₁ Θ (p1bvcEta c η) N ξ)
  (hχ : ∀ y, Θ (χ y) = p1byS2 a₁ y) (hφ : N.φ = id) (hψ : N.ψ = id)

include H ha₁ hc hχ hφ in
/-- **The map.** -/
lemma p1brc8_ex {y : S2} (hy : zyB c y = 1) : ncM_localAddition.ex ⟨ncMU (χ y), ξ (χ y)⟩ =
    p1bucG a₁ (p1byU η) (Sum.inl y) := by
  rw [← H.hex, hφ, hχ, id, p1bvc_gl η ha₁ hc]
  have h1 := p1buc6_mfar (b := c) (W := p1bucG a₁ (p1byU η)) (z := y) (Or.inr hy)
  rw [p1buc6_Pm1 hc.1] at h1
  exact h1

include hφ in
lemma p1brc8_d (z : S2) : N.d z = ContinuousLinearMap.id ℝ E2 := by
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.φ z = _
  rw [hφ]; exact mfderiv_id

include hψ in
lemma p1brc8_di (z : S2) : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ z = ContinuousLinearMap.id ℝ E2 := by
  rw [hψ]; exact mfderiv_id

include hχ hφ in
/-- `Γ(ξ) χ^*(NA μ) = M_{c₁}^*(H μ)`. -/
lemma p1brc8_NA (μ : Form E2 twoSpheres) (y : S2) :
    (ncM_localAddition.transport jStd (ncMU (χ y)) (ξ (χ y))).comp (zwPull χ (p1bvtNA H μ) y) =
      zwPull (p1byS2 a₁) ((p1bu1TrN H.ha (p1bvcEta c η) H.hU).H μ) y := by
  set ζ := (p1bu1TrN H.ha (p1bvcEta c η) H.hU).H μ
  have e : χ.trans Θ = p1byS2 a₁ := Diffeomorph.ext hχ
  have e1 : zwPull χ (zwPull Θ ζ) = zwPull (p1byS2 a₁) ζ := by rw [← e]; exact (zwPull_trans _ _ ζ).symm
  have e2 : (ncM_localAddition.transport jStd (ncMU (χ y)) (ξ (χ y))).comp
      (p1bvtNL a₁ Θ (p1bvcEta c η) N ξ (χ y)) = ContinuousLinearMap.id ℝ E2 := by
    rw [p1bvtNL, p1brc8_d hφ, ContinuousLinearMap.comp_id]
    exact Ring.mul_inverse_cancel _ (H.hS (χ y))
  rw [← e1]
  have e3 : ∀ A L B M : E2 →L[ℝ] E2, A.comp L = ContinuousLinearMap.id ℝ E2 →
      A.comp ((L.comp B).comp M) = B.comp M := fun A L B M h => by
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, h,
      ContinuousLinearMap.id_comp]
  exact e3 _ _ (zwPull Θ ζ (χ y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ y) e2

include ha₁ hχ hφ in
/-- **From the fibre to the forms along `ξ`.** -/
lemma p1brc8_dn (F : Form E2 chain3.X) {y : S2} (hy : zyB c y = 1) :
    (ncM_localAddition.transport jStd (ncMU (χ y)) (ξ (χ y))).comp
        (zwPull χ (p1bvtNA H (p1bvcDn c F)) y) =
      p1bucGf a₁ (p1byU η) (p1bucL η F) (Sum.inl y) := by
  rw [p1brc8_NA H hχ hφ]
  exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 a₁) y : E2 →L[ℝ] E2)) (p1brc8_H_dn ha₁ H.hU F hy)

include ha₁ hc hχ hψ in
/-- **From the forms along `ξ` to the fibre.** -/
theorem p1brc8_up (hη : ∀ y, IsUnit (p1byLg η y)) (ϖ : Form E2 sphere3) {Ht : ℝ}
    (hb : ∀ y, p1nsHt y ≤ Ht → zyB c y = 1) (hz : ∀ y : S2, Ht < p1nsHt y → ϖ (χ y) = 0) :
    (∀ y : S2, p1nsHt y ≤ Ht →
      p1bucGf a₁ (p1byU η) (p1bucL η (p1bvcUp c (p1bvtNB H ϖ))) (Sum.inl y) =
        (ncM_localAddition.transport jStd (ncMU (χ y)) (ξ (χ y))).comp (zwPull χ ϖ y)) ∧
      (∀ y : S2, Ht < p1nsHt y →
        p1bucGf a₁ (p1byU η) (p1bucL η (p1bvcUp c (p1bvtNB H ϖ))) (Sum.inl y) = 0) ∧
      ∀ w : S2, p1bucGf a₁ (p1byU η) (p1bucL η (p1bvcUp c (p1bvtNB H ϖ))) (Sum.inr w) = 0 := by
  set L := p1bvtNLi a₁ Θ (p1bvcEta c η) N ξ with hL
  set h : Form E2 sphere3 := zwPull (p1byS2 a₁) (zwPull Θ.symm (p1bu1Mz L ϖ)) with hh
  have e : (p1byS2 a₁).trans Θ.symm = χ := Diffeomorph.ext fun y => by
    change Θ.symm (p1byS2 a₁ y) = χ y
    rw [← hχ, Θ.symm_apply_apply]
  have hv : ∀ y : S2, h y = (ncM_localAddition.transport jStd (ncMU (χ y)) (ξ (χ y))).comp
      (zwPull χ ϖ y) := fun y => by
    have e1 : h = zwPull χ (p1bu1Mz L ϖ) := by rw [hh, ← e]; exact (zwPull_trans _ _ _).symm
    rw [e1]
    have e2 : L (χ y) = ncM_localAddition.transport jStd (ncMU (χ y)) (ξ (χ y)) := by
      rw [hL, p1bvtNLi, p1brc8_di hψ]
      exact ContinuousLinearMap.id_comp _
    change ((L (χ y)).comp (ϖ (χ y))).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ y : E2 →L[ℝ] E2) = _
    rw [e2]; rfl
  have hF : p1bvcF a₁ c Θ η N ξ h = ϖ := by
    have e1 : zwPull (p1byS2 a₁).symm h = zwPull Θ.symm (p1bu1Mz L ϖ) := p1bu1_pull_symm_pull _ _
    have e2 : zwPull Θ (zwPull Θ.symm (p1bu1Mz L ϖ)) = p1bu1Mz L ϖ := p1bu1_pull_pull_symm Θ _
    rw [p1bvcF, e1, e2]
    refine funext fun y : S2 => ?_
    change (p1bvtNL a₁ Θ (p1bvcEta c η) N ξ y).comp ((L y).comp (ϖ y)) = _
    rw [← ContinuousLinearMap.comp_assoc, p1bvtNL_Li H, ContinuousLinearMap.id_comp]
  have hB : p1bvcUp c (p1bvtNB H ϖ) = p1byB11 hη ha₁ hc h := by
    rw [← p1bvc_up_NB hη ha₁ hc H, hF]
  have h0 : ∀ y : S2, Ht < p1nsHt y → h y = 0 := fun y hy => by
    have e1 : zwPull χ ϖ y = 0 := by
      refine (congrArg (fun T : E2 →L[ℝ] E2 => T.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ y : E2 →L[ℝ] E2)) (hz y hy)).trans ?_
      exact ContinuousLinearMap.zero_comp _
    rw [hv y, e1]; exact ContinuousLinearMap.comp_zero _
  rw [hB]
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun w => ?_⟩
  · rw [← hv y, ← congrFun (p1by_HB11 hη ha₁ hc h) y, p1buc8_H11]
    exact (p1buc6_far (Or.inr (hb y hy))).symm
  · rw [p1brc8_Gf_inl hη ha₁, p1byB11, p1by_Y_Z]
    exact p1brc8_B_inl _ (h0 y hy)
  · change (p1byLg η (NTSph.comp chain3.k 2 w)).comp
      ((p1byT2 ha₁ hc η).B h (Sum.inr w)) = 0
    have e1 : (p1byT2 ha₁ hc η).B h (Sum.inr w) = 0 := by
      refine p1brc8_B_inr _ ?_
      by_cases h' : p1nsHt (t4kI c w) ≤ Ht
      · exact Or.inr (hb _ h')
      · exact Or.inl (h0 _ (not_le.1 h'))
    rw [e1]; exact ContinuousLinearMap.comp_zero _

end C

end GWMemoir

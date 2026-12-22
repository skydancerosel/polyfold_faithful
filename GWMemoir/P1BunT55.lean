import GWMemoir.P1BunT44
import GWMemoir.P1BunT54

/-!
# The ambient fibre maps of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Lemma 3.17
(pp. 72–74) and §4 (pp. 101–121): over the overlap of a corner chart `C_{s,j}` with the smooth chart
both gluing parameters are `≠ 0`, and the fibre map is `NA ∘ Dn_{a₂}` for `Θ_C(a₁, a₂)`.

* `p1bvcF`: the section of the overlap, `ϖ(h) = L · Θ^*(M_{c₁}^{-1})^* h` for a form `h` along the
  glued map of type `11`; `p1bvc_up_NB`, `p1bvc_NA_dn`, `p1bvcF_anti`;
* `P1BvKC`, `P1BvKCi`: an operator represents `NA ∘ Dn`, its inverse `Up ∘ NB`; `p1bvKC_unique`;
* **`p1bv_exists_HC`**: ambient fibre maps `P1Bt5Amb` for `C_{s,j}` which represent them;
* **`p1bv_HC_sec`**: they carry the section to the section, for `rC s j ≤ p1bw12Rad D`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The fibre maps on forms -/

section Alg

variable {η : Section E2 chain3.X} {a₁ a₂ : ℂ} {Θ : S2D} {N : HolAutS2} {ξ : Section E2 sphere3}
  (hη : ∀ y, IsUnit (p1byLg η y)) (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)
  (H : P1BvtBase a₁ Θ (p1bvcEta a₂ η) N ξ)

/-- `h ↦ L · Θ^*((M_{c₁}⁻¹)^* h)`: from the forms along the glued map of type `11` to the forms
along the identity. -/
def p1bvcF (a₁ a₂ : ℂ) (Θ : S2D) (η : Section E2 chain3.X) (N : HolAutS2) (ξ : Section E2 sphere3)
    (h : Form E2 sphere3) : Form E2 sphere3 :=
  p1bu1Mz (p1bvtNL a₁ Θ (p1bvcEta a₂ η) N ξ) (zwPull Θ (zwPull (p1byS2 a₁).symm h))

include H in
lemma p1bvc_NB_F (h : Form E2 sphere3) : p1bvtNB H (p1bvcF a₁ a₂ Θ η N ξ h) =
    (p1bu1TrN H.ha (p1bvcEta a₂ η) H.hU).B (zwPull (p1byS2 a₁).symm h) := by
  have e : p1bu1Mz (p1bvtNLi a₁ Θ (p1bvcEta a₂ η) N ξ) (p1bvcF a₁ a₂ Θ η N ξ h) =
      zwPull Θ (zwPull (p1byS2 a₁).symm h) := by
    refine funext fun y : S2 => ?_
    change (p1bvtNLi a₁ Θ (p1bvcEta a₂ η) N ξ y).comp ((p1bvtNL a₁ Θ (p1bvcEta a₂ η) N ξ y).comp
      (zwPull Θ (zwPull (p1byS2 a₁).symm h) y)) = _
    rw [← ContinuousLinearMap.comp_assoc, p1bvtNLi_L H, ContinuousLinearMap.id_comp]
  rw [p1bvtNB, e]
  exact congrArg _ (p1bu1_pull_symm_pull Θ _)

/-- **`Up (NB (ϖ h)) = B₁₁ h`.** -/
theorem p1bvc_up_NB (h : Form E2 sphere3) :
    p1bvcUp a₂ (p1bvtNB H (p1bvcF a₁ a₂ Θ η N ξ h)) = p1byB11 hη ha₁ ha₂ h := by
  rw [p1bvc_NB_F H, p1bvc_B11 hη ha₁ ha₂ H.hU]

/-- `Dn (B₁₁ h)`. -/
lemma p1bvc_dn_B11 (h : Form E2 sphere3) : p1bvcDn a₂ (p1byB11 hη ha₁ ha₂ h) =
    (p1bu1TrN H.ha (p1bvcEta a₂ η) H.hU).B (zwPull (p1byS2 a₁).symm h) := by
  rw [p1bvc_B11 hη ha₁ ha₂ H.hU, p1bvc_Dn_Up ha₂]

/-- **`NA (Dn (B₁₁ h)) = ϖ h`.** -/
theorem p1bvc_NA_dn (h : Form E2 sphere3) :
    p1bvtNA H (p1bvcDn a₂ (p1byB11 hη ha₁ ha₂ h)) = p1bvcF a₁ a₂ Θ η N ξ h := by
  rw [p1bvc_dn_B11 hη ha₁ ha₂ H, ← p1bvc_NB_F H, p1bvt_NAB]

include H in
/-- Every form along the identity is `ϖ h`. -/
lemma p1bvc_ex_F (ϖ : Form E2 sphere3) : ∃ h, p1bvcF a₁ a₂ Θ η N ξ h = ϖ := by
  refine ⟨zwPull (p1byS2 a₁) (zwPull Θ.symm (p1bu1Mz (p1bvtNLi a₁ Θ (p1bvcEta a₂ η) N ξ) ϖ)), ?_⟩
  have e1 : zwPull (p1byS2 a₁).symm (zwPull (p1byS2 a₁) (zwPull Θ.symm
      (p1bu1Mz (p1bvtNLi a₁ Θ (p1bvcEta a₂ η) N ξ) ϖ))) =
      zwPull Θ.symm (p1bu1Mz (p1bvtNLi a₁ Θ (p1bvcEta a₂ η) N ξ) ϖ) := p1bu1_pull_symm_pull _ _
  have e2 : zwPull Θ (zwPull Θ.symm (p1bu1Mz (p1bvtNLi a₁ Θ (p1bvcEta a₂ η) N ξ) ϖ)) =
      p1bu1Mz (p1bvtNLi a₁ Θ (p1bvcEta a₂ η) N ξ) ϖ := p1bu1_pull_pull_symm Θ _
  rw [p1bvcF, e1, e2]
  refine funext fun y : S2 => ?_
  change (p1bvtNL a₁ Θ (p1bvcEta a₂ η) N ξ y).comp
    ((p1bvtNLi a₁ Θ (p1bvcEta a₂ η) N ξ y).comp (ϖ y)) = _
  rw [← ContinuousLinearMap.comp_assoc, p1bvtNL_Li H, ContinuousLinearMap.id_comp]

include ha₁ ha₂ H in
/-- **`ϖ h` is anti-linear along the identity** for `h` anti-linear along the glued map. -/
theorem p1bvcF_anti {h : Form E2 sphere3} (hh : ∀ y : S2,
    (jStd.J (p1cgGl11 (p1byU η) stdCutoff a₁ a₂ y)).comp (h y) = -((h y).comp (sphere3.j.J y))) :
    IsAntiOff jStd sphere3 ncMU (p1bvcF a₁ a₂ Θ η N ξ h) := by
  intro y _
  change S2 at y
  set M : S2D := Θ.trans (p1byS2 a₁).symm with hM
  have hhol := p1bv_holo_trans H.hol (zr_holo_symm (X := sphere3) (N := p1byS2 a₁)
    (sdlJ_scale_holo _)) y
  have e0 : zwPull Θ (zwPull (p1byS2 a₁).symm h) = zwPull M h := (zwPull_trans _ _ h).symm
  set w : S2 := M y with hw
  have hSw : p1byS2 a₁ w = Θ y := (p1byS2 a₁).apply_symm_apply _
  have hG : p1cgGl11 (p1byU η) stdCutoff a₁ a₂ w = p1bu1G a₁ (p1bvcEta a₂ η) (Θ y) := by
    rw [← p1bvc_gl η ha₁ ha₂ w, hSw]
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y v
  have h1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y : E2 →L[ℝ] E2) (jStdMap y v) = jStdMap w v' :=
    congrArg (fun T : E2 →L[ℝ] E2 => T v) hhol
  have h2 : jStd.J (p1bu1G a₁ (p1bvcEta a₂ η) (Θ y)) (h w v') = -(h w (jStdMap w v')) := by
    rw [← hG]
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v') (hh w)
  have h3 := congrArg (fun T : E2 →L[ℝ] E2 => T (h w v')) (p1bvtNL_J H y)
  rw [p1bvcF, e0]
  change jStd.J y (p1bvtNL a₁ Θ (p1bvcEta a₂ η) N ξ y (h w v')) =
    -(p1bvtNL a₁ Θ (p1bvcEta a₂ η) N ξ y (h w
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y : E2 →L[ℝ] E2) (jStdMap y v))))
  rw [h1]
  refine h3.symm.trans ?_
  change p1bvtNL a₁ Θ (p1bvcEta a₂ η) N ξ y
    (jStd.J (p1bu1G a₁ (p1bvcEta a₂ η) (Θ y)) (h w v')) = _
  rw [h2, map_neg]

include H in
/-- `B₁₁ h` is anti-linear when `ϖ h` is. -/
theorem p1bvc_B11_anti {h : Form E2 sphere3}
    (hh : IsAntiOff jStd sphere3 ncMU (p1bvcF a₁ a₂ Θ η N ξ h)) :
    IsAntiOff jStd chain3.X ntCentre3.fold (p1byB11 hη ha₁ ha₂ h) := by
  rw [← p1bvc_up_NB hη ha₁ ha₂ H]
  exact p1bvcUp_anti ha₂
    (p1bvtNB_anti (π := (⟨fun _ => a₁, fun _ => Θ, fun _ => N⟩ : P1BvtPar 0)) (l := 0) H hh)

/-- `H₁₁ F` is anti-linear along the glued map for `F` anti-linear along `ntCentre3.fold`. -/
theorem p1bvc_H11_anti {F : Form E2 chain3.X} (hF : p1byJv ntCentre3.fold F = -p1byDj F) (y : S2) :
    (jStd.J (p1cgGl11 (p1byU η) stdCutoff a₁ a₂ y)).comp (p1byH11 hη ha₁ ha₂ F y) =
      -((p1byH11 hη ha₁ ha₂ F y).comp (sphere3.j.J y)) := by
  have h := p1by_H11_J hη ha₁ ha₂ F
  rw [hF, p1by_H11_neg, p1by_H11_j] at h
  exact (congrFun h y).symm

include H in
/-- **The section**: `NA (Dn (B₁₁ (∂̄ G₁₁)))` is the section of the smooth chart. -/
theorem p1bvc_NA_sec
    (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a₁ (p1bvcEta a₂ η)) z) :
    p1bvtNA H (p1bvcDn a₂ (p1byB11 hη ha₁ ha₂
      (sphere3.dbar jStd (p1cgGl11 (p1byU η) stdCutoff a₁ a₂)))) = s2Fu jStd ncMU ξ := by
  have e : p1bvcDn a₂ (p1byB11 hη ha₁ ha₂
      (sphere3.dbar jStd (p1cgGl11 (p1byU η) stdCutoff a₁ a₂))) =
      p1bvF H.ha (p1bvcEta a₂ η) H.hU := by
    have e1 : p1cgGl11 (p1byU η) stdCutoff a₁ a₂ = p1bu1G a₁ (p1bvcEta a₂ η) ∘ p1byS2 a₁ :=
      funext fun z => (p1bvc_gl η ha₁ ha₂ z).symm
    have e2 : zwPull (p1byS2 a₁).symm (zwPull (p1byS2 a₁)
        (sphere3.dbar jStd (p1bu1G a₁ (p1bvcEta a₂ η)))) =
        sphere3.dbar jStd (p1bu1G a₁ (p1bvcEta a₂ η)) := p1bu1_pull_symm_pull _ _
    have e3 : sphere3.dbar jStd (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) =
        zwPull (p1byS2 a₁) (sphere3.dbar jStd (p1bu1G a₁ (p1bvcEta a₂ η))) :=
      (congrArg (fun w : S2 → S2 => sphere3.dbar jStd w) e1).trans
        (p1by_dbar_pull (p1byS2 a₁) (sdlJ_scale_holo _) _)
    rw [p1bvc_dn_B11 hη ha₁ ha₂ H, e3, e2]
    rfl
  rw [e]
  exact p1bvtNA_sec H hG (p1bvF_sec H.ha (p1bvcEta a₂ η) H.hU hG)

/-- The glued map of `p1bvcEta a₂ η` is differentiable when that of type `11` is. -/
lemma p1bvc_mdiff (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)
    (h : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cgGl11 (p1byU η) stdCutoff a₁ a₂)) (z : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a₁ (p1bvcEta a₂ η)) z := by
  have e : p1bu1G a₁ (p1bvcEta a₂ η) =
      p1cgGl11 (p1byU η) stdCutoff a₁ a₂ ∘ (p1byS2 a₁).symm := funext fun z => by
    rw [comp_apply, ← p1bvc_gl η ha₁ ha₂, (p1byS2 a₁).apply_symm_apply]
  rw [e]
  exact (h _).comp z (((p1byS2 a₁).symm.contMDiff z).mdifferentiableAt (by simp))

end Alg

end GWMemoir

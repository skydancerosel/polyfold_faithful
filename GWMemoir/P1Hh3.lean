import GWMemoir.P1Hh2

/-!
# The charts at a twisted centre on the chain of three spheres: the areas of the glued centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.  Let
`V(y) = M_{A(y)}(u₀(y))` be the twisted centre on the chain (`p1hhV`), with area `∫ ω` on the main
sphere and `0` on the middle and the end sphere.  The glued centres over `a ≠ 0` are of class `C¹`
and have the areas `∫ ω` on the sphere which contains the main sphere and `0` on the other one.

* `p1hh_V10_C1`, `p1hh_V01_C1`, `p1hh_V11_C1`: class `C¹`;
* **`p1hh_area10`**, **`p1hh_area01`**, **`p1hh_area11`**: the areas.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝕊" => p1jcSph jStd

/-! ## 1. The centre -/

section Centre

/-- **The twisted centre** `y ↦ M_{A(y)}(u₀(y))`. -/
def p1hhV (A : P1hdTw chain3.X) : chain3.X.S → S2 := A.act ntCentre3.fold

variable (A : P1hdTw chain3.X)

lemma p1hh_fold0 (y : S2) : ntCentre3.fold (NTSph.comp chain3.k 0 y) = y := p1c7_fold_main y

lemma p1hh_fold_gh {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (y : S2) :
    ntCentre3.fold (NTSph.comp chain3.k v y) = pt 2 :=
  ntCentre3.fold_ghost (p1cls_notMem_main hv) y

lemma p1hh_fold1 (y : S2) : ntCentre3.fold (NTSph.comp chain3.k 1 y) = pt 2 :=
  p1hh_fold_gh (v := 1) (by decide) y

lemma p1hh_fold2 (y : S2) : ntCentre3.fold (NTSph.comp chain3.k 2 y) = pt 2 :=
  p1hh_fold_gh (v := 2) (by decide) y

lemma p1hh_ev_inl {P : S22 → Prop} {y : S2} (h : ∀ᶠ z in 𝓝 y, P (Sum.inl z)) :
    ∀ᶠ z in 𝓝 (Sum.inl y : S22), P z := by
  rw [← Topology.IsOpenEmbedding.inl.map_nhds_eq]; exact h

lemma p1hh_ev_inr {P : S22 → Prop} {y : S2} (h : ∀ᶠ z in 𝓝 y, P (Sum.inr z)) :
    ∀ᶠ z in 𝓝 (Sum.inr y : S22), P z := by
  rw [← Topology.IsOpenEmbedding.inr.map_nhds_eq]; exact h

lemma p1hhV_main (y : S2) :
    p1hhV A (NTSph.comp chain3.k 0 y) = p1Mob (p1hhCmp A 0 y) y := by
  change p1Mob _ (ntCentre3.fold _) = _
  rw [p1hh_fold0]; rfl

lemma p1hhV_ghost {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (y : S2) :
    p1hhV A (NTSph.comp chain3.k v y) = p1Mob (p1hhCmp A v y) (pt 2) := by
  change p1Mob _ (ntCentre3.fold _) = _
  rw [p1hh_fold_gh hv]; rfl

lemma p1hh_fold_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ntCentre3.fold := fun x => by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
  refine (NTSph.contMDiffAt_comp_iff chain3.k v ntCentre3.fold z).2 ?_
  by_cases hv : v = 0
  · subst hv
    exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun y => p1hh_fold0 y)
  · exact (contMDiffAt_const (c := (pt 2 : S2))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => p1hh_fold_gh hv y)

lemma p1hhV_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1hhV A) := A.act_smooth p1hh_fold_smooth

lemma p1hh_W1_fold : p1cgW1 ntCentre3.fold = p1NFold := by
  funext x
  rcases x with y | y
  · exact p1hh_fold0 y
  · exact p1hh_fold1 y

lemma p1hh_W2_fold : p1cgW2 ntCentre3.fold = fun _ => pt 2 := by
  funext x
  rcases x with y | y
  · exact p1hh_fold1 (rotS ntFlip y)
  · exact p1hh_fold2 y

/-- **The conditions on the areas of the centre**: `∫ ω` on the main sphere, `0` on the middle and
the end sphere. -/
structure P1hhCls : Prop where
  main : chain3.X.area omS2 (p1hhV A) (NTSph.comp chain3.k 0 (pt 0)) = p1soA
  mid : chain3.X.area omS2 (p1hhV A) (NTSph.comp chain3.k 1 (pt 0)) = 0
  last : chain3.X.area omS2 (p1hhV A) (NTSph.comp chain3.k 2 (pt 0)) = 0

variable {A}

lemma p1hh_comp_congr (v : Fin (chain3.k + 1)) (y y' : S2) :
    connectedComponent (NTSph.comp chain3.k v y : chain3.X.S) =
      connectedComponent (NTSph.comp chain3.k v y') :=
  (ntoc_connectedComponent_eq (T := chain3) v y).trans
    (ntoc_connectedComponent_eq (T := chain3) v y').symm

/-- The area of the restriction of the centre to a component. -/
lemma p1hh_area_Vv (v : Fin (chain3.k + 1)) (y : S2) :
    (𝕊).area omS2 (fun z => p1hhV A (NTSph.comp chain3.k v z)) y =
      chain3.X.area omS2 (p1hhV A) (NTSph.comp chain3.k v (pt 0)) := by
  rw [← p1hh_area_v (fun z => (p1hhV_smooth A z).of_le (by simp)) v y]
  exact p1so_area_congr_comp (p1hh_comp_congr v y (pt 0))

lemma P1hhCls.val (h : P1hhCls A) (y : S2) :
    (𝕊).area omS2 (fun z => p1hhV A (NTSph.comp chain3.k 0 z)) y = p1soA ∧
    (𝕊).area omS2 (fun z => p1hhV A (NTSph.comp chain3.k 1 z)) y = 0 ∧
    (𝕊).area omS2 (fun z => p1hhV A (NTSph.comp chain3.k 2 z)) y = 0 :=
  ⟨(p1hh_area_Vv 0 y).trans h.main, (p1hh_area_Vv 1 y).trans h.mid,
    (p1hh_area_Vv 2 y).trans h.last⟩

end Centre

/-! ## 2. The glued centres -/

section Glued

variable {A : P1hdTw chain3.X} {β : ℝ → ℝ} {a₁ a₂ : ℂ} {ρ : ℝ} (hA : P1hhFlat A ρ)
  (hβ : IsCutoff β)

lemma p1hh_smooth_const (T : P1hdTw twoSpheres) (y : twoSpheres.S) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (T.act fun _ => pt 2) y :=
  (T.act_smooth contMDiff_const y).of_le (by simp)

lemma p1hhV10_inl (y : S2) : p1hhMap10 A β a₁ ntCentre3.fold (Sum.inl y) =
    p1hfGl (p1hhT1 A) β a₁ p1NFold (p1cgSc a₁ y) := by
  change p1Mob _ (p1NGl β a₁ (p1cgW1 ntCentre3.fold) (p1cgSc a₁ y)) = _
  rw [p1hh_W1_fold]; rfl

lemma p1hhV10_inr (y : S2) : p1hhMap10 A β a₁ ntCentre3.fold (Sum.inr y) =
    p1hhV A (NTSph.comp chain3.k 2 y) := rfl

lemma p1hhV01_inl (y : S2) : p1hhMap01 A β a₂ ntCentre3.fold (Sum.inl y) =
    p1hhV A (NTSph.comp chain3.k 0 y) := rfl

lemma p1hhV01_inr (y : S2) : p1hhMap01 A β a₂ ntCentre3.fold (Sum.inr y) =
    p1hfGl (p1hhT2 A) β a₂ (fun _ => pt 2) (gwIso_R y) := by
  change p1Mob _ (p1NGl β a₂ (p1cgW2 ntCentre3.fold) (gwIso_R y)) = _
  rw [p1hh_W2_fold]; rfl

include hA hβ

/-- The glued centre over `a₁ ≠ 0 = a₂` is of class `C¹`. -/
theorem p1hh_V10_C1 (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) {d : ℝ}
    (hr : P1NReg0 d (p1hhMap10 A β a₁ ntCentre3.fold)) (y : twoSpheres.S) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1hhMap10 A β a₁ ntCentre3.fold) y := by
  have hC := p1hh_smooth_const (p1hhT10 hA hρ₁)
  by_cases hy : y ∈ twoSpheres.nodalPts
  · refine (hC y).congr_of_eventuallyEq ?_
    rcases p1hf_nodal hy with rfl | rfl
    · have hU : (pt 2 : S2) ∈ {y : S2 | y ≠ -pt 2 ∧ ‖nodeU_chart y‖ < 1 / ρ} :=
        ⟨pt_ne_neg 2, by
          rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, norm_zero]
          exact div_pos one_pos hA.pos⟩
      have h1 : ∀ᶠ z in 𝓝 (pt 2 : S2), p1hhMap10 A β a₁ ntCentre3.fold (Sum.inl z) =
          (p1hhT10 hA hρ₁).act (fun _ => pt 2) (Sum.inl z) := by
        filter_upwards [(p1hf_isOpen_disc _).mem_nhds hU] with z hz
        rw [p1hhV10_inl]
        change p1Mob _ (p1NGl β a₁ p1NFold (p1cgSc a₁ z)) = p1Mob _ (pt 2)
        rw [p1hf_fold_ghost hβ hρ₁ (p1cgSc_ne a₁ hz.1)]
        · rfl
        · rw [p1hh_norm_Sc a₁ hz.1, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hz.2.le (norm_nonneg _)
      exact p1hh_ev_inl h1
    · have h2 : ∀ᶠ z in 𝓝 (pt 2 : S2), p1hhMap10 A β a₁ ntCentre3.fold (Sum.inr z) =
          (p1hhT10 hA hρ₁).act (fun _ => pt 2) (Sum.inr z) :=
        Eventually.of_forall fun z => by
          rw [p1hhV10_inr, p1hhV_ghost A (by decide)]; rfl
      exact p1hh_ev_inr h2
  · exact p1hc_reg_C1 le_rfl (p1hf_reg0_jcReg hr) y hy

/-- **The areas of the glued centre over `a₁ ≠ 0 = a₂`.** -/
theorem p1hh_area10 (hc : P1hhCls A) (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) {d : ℝ}
    (hr : P1NReg0 d (p1hhMap10 A β a₁ ntCentre3.fold)) (y : S2) :
    twoSpheres.area omS2 (p1hhMap10 A β a₁ ntCentre3.fold) (Sum.inl y) = p1soA ∧
      twoSpheres.area omS2 (p1hhMap10 A β a₁ ntCentre3.fold) (Sum.inr y) = 0 := by
  have hC1 := p1hh_V10_C1 hA hβ hρ₁ hr
  obtain ⟨h0, h1, h2⟩ := hc.val y
  constructor
  · rw [p1hf_area_inl hC1]
    set f := p1hfGl (p1hhT1 A) β a₁ p1NFold with hf
    have e1 : (fun z => p1hhMap10 A β a₁ ntCentre3.fold (Sum.inl z)) =
        fun z => f ((p1c8ScAut a₁).φ z) := funext fun z => p1hhV10_inl z
    have hl : ∀ z : S2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1
        (fun z => f ((p1c8ScAut a₁).φ z)) z := fun z => by
      rw [← e1]; exact contMDiffAt_inl_iff.1 (hC1 (Sum.inl z))
    have hfs : ∀ z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f z := fun z => by
      have h3 := ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z (hl ((p1c8ScAut a₁).ψ z))
        (((p1c8ScAut a₁).smooth_ψ z).of_le (by simp))
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change f w = f ((p1c8ScAut a₁).φ ((p1c8ScAut a₁).ψ w))
      rw [HolAutS2.right]
    rw [e1, p1hh_area_aut (p1c8ScAut a₁) hfs y y, hf, p1hf_area_centre hβ hA.fst hρ₁
      (p1hf_adm (X := 𝕊) hfs) (continuous_iff_continuousAt.2 fun z => (hfs z).continuousAt) y]
    have hT : ∀ z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 ((p1hhT1 A).act p1NFold) z := fun z =>
      ((p1hhT1 A).act_smooth contMDiff_p1NFold z).of_le (by simp)
    rw [p1hf_area_inl hT, p1hf_area_inr hT]
    have e2 : (fun z => (p1hhT1 A).act p1NFold (Sum.inl z)) =
        fun z => p1hhV A (NTSph.comp chain3.k 0 z) := funext fun z => (p1hhV_main A z).symm
    have e3 : (fun z => (p1hhT1 A).act p1NFold (Sum.inr z)) =
        fun z => p1hhV A (NTSph.comp chain3.k 1 z) :=
      funext fun z => (p1hhV_ghost A (by decide) z).symm
    rw [e2, e3, h0, h1, add_zero]
  · rw [p1hf_area_inr hC1]
    exact h2

/-- The glued centre over `a₁ = 0 ≠ a₂` is of class `C¹`. -/
theorem p1hh_V01_C1 (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) (y : twoSpheres.S) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1hhMap01 A β a₂ ntCentre3.fold) y := by
  rcases y with y | y
  · refine contMDiffAt_inl_iff.2 ?_
    exact ((NTSph.contMDiffAt_comp_iff chain3.k 0 (p1hhV A) y).1 (p1hhV_smooth A _)).of_le (by simp)
  · refine contMDiffAt_inr_iff.2 ?_
    have h := p1hh_cut_C1 (W := fun _ => pt 2) hβ hA.snd hρ₂ (fun _ _ _ => rfl) (fun _ => rfl)
      (p1hh_smooth_const _)
    have h2 := ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) y (h (gwIso_R y))
      ((gwIso_R.contMDiff y).of_le (by simp))
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun z => p1hhV01_inr z)

/-- **The areas of the glued centre over `a₁ = 0 ≠ a₂`.** -/
theorem p1hh_area01 (hc : P1hhCls A) (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) (y : S2) :
    twoSpheres.area omS2 (p1hhMap01 A β a₂ ntCentre3.fold) (Sum.inl y) = p1soA ∧
      twoSpheres.area omS2 (p1hhMap01 A β a₂ ntCentre3.fold) (Sum.inr y) = 0 := by
  have hC1 := p1hh_V01_C1 hA hβ hρ₂
  obtain ⟨h0, h1, h2⟩ := hc.val y
  constructor
  · rw [p1hf_area_inl hC1]; exact h0
  · rw [p1hf_area_inr hC1]
    have hT := p1hh_smooth_const (p1hhT2 A)
    have e1 : (fun z => p1hhMap01 A β a₂ ntCentre3.fold (Sum.inr z)) = fun z =>
        p1hfGl (p1hhT2 A) β a₂ (fun _ => pt 2) (p1pqRAut.φ z) := funext fun z => p1hhV01_inr z
    rw [e1, p1hh_area_aut p1pqRAut (p1hh_cut_C1 (W := fun _ => pt 2) hβ hA.snd hρ₂
        (fun _ _ _ => rfl) (fun _ => rfl) hT) y y,
      p1hh_area_cut (W := fun _ => pt 2) hβ hA.snd hρ₂ (fun _ _ _ => rfl) (fun _ => rfl) hT y,
      p1hf_area_inl hT, p1hf_area_inr hT]
    have e2 : (fun z => (p1hhT2 A).act (fun _ => pt 2) (Sum.inl z)) =
        fun z => (fun z => p1hhV A (NTSph.comp chain3.k 1 z)) (p1pqRAut.φ z) := funext fun z => by
      change _ = p1hhV A (NTSph.comp chain3.k 1 (gwIso_R z))
      rw [p1hhV_ghost A (by decide), p1cg_R_eq_flip]; rfl
    have e3 : (fun z => (p1hhT2 A).act (fun _ => pt 2) (Sum.inr z)) =
        fun z => p1hhV A (NTSph.comp chain3.k 2 z) :=
      funext fun z => (p1hhV_ghost A (by decide) z).symm
    rw [e2, e3, p1hh_area_aut p1pqRAut (f := fun z => p1hhV A (NTSph.comp chain3.k 1 z))
      (fun z => ((NTSph.contMDiffAt_comp_iff chain3.k 1 (p1hhV A) z).1
        (p1hhV_smooth A _)).of_le (by simp)) y y, h1, h2, add_zero]

/-- On the disc `|χ| ≤ ρ ≤ 1` the glued centre over `a₁ ≠ 0` is `e₂` before the twist. -/
lemma p1hh_gl10_disc (hρ1 : ρ ≤ 1) (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) {y : S2}
    (hy : y ≠ -pt 2) (h : ‖nodeU_chart y‖ ≤ ρ) :
    p1cgGl10 ntCentre3.fold β a₁ (Sum.inl y) = pt 2 := by
  have e : p1cgCmp ntCentre3.fold 1 (rotS ntFlip y) = pt 2 := p1hh_fold1 _
  rw [p1cg10_inner _ hβ ha0₁ ha₁ hy (h.trans hρ1) (by rw [e]; exact pt_ne_neg 2), e]

/-- The glued centre over `a₁, a₂ ≠ 0` is of class `C¹`. -/
theorem p1hh_V11_C1 (hρ1 : ρ ≤ 1) (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
    (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ)
    {d : ℝ} (hr : P1NReg0 d (p1hhMap10 A β a₁ ntCentre3.fold)) (y : S2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1hhMap11 A β a₁ a₂ ntCentre3.fold) y := by
  rw [p1hhMap11_gl hA hρ₁]
  exact p1hh_cut_C1 hβ (p1hh_flat10 hA hρ₁ (p1hf_norm_c_lt_one ha0₁ ha₁).le) hρ₂
    (fun y hy h => p1hh_gl10_disc hA hβ hρ1 ha0₁ ha₁ hy h) (fun z => p1hh_fold2 z)
    (p1hh_V10_C1 hA hβ hρ₁ hr) y

/-- **The area of the glued centre over `a₁, a₂ ≠ 0`.** -/
theorem p1hh_area11 (hc : P1hhCls A) (hρ1 : ρ ≤ 1) (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
    (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ)
    {d : ℝ} (hr : P1NReg0 d (p1hhMap10 A β a₁ ntCentre3.fold)) (y : S2) :
    (𝕊).area omS2 (p1hhMap11 A β a₁ a₂ ntCentre3.fold) y = p1soA := by
  obtain ⟨h1, h2⟩ := p1hh_area10 hA hβ hc hρ₁ hr y
  rw [p1hhMap10_act hA hρ₁] at h1 h2
  rw [p1hhMap11_gl hA hρ₁, p1hh_area_cut hβ
    (p1hh_flat10 hA hρ₁ (p1hf_norm_c_lt_one ha0₁ ha₁).le) hρ₂
    (fun y hy h => p1hh_gl10_disc hA hβ hρ1 ha0₁ ha₁ hy h) (fun z => p1hh_fold2 z)
    (p1hh_V10_C1 hA hβ hρ₁ hr) y]
  rw [h1, h2, add_zero]

end Glued

end GWMemoir

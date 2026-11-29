import GWMemoir.S2EtaRep

/-!
# Proposition 4.23 (1) at the smooth points of a ball: index `6`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) for `f_u` (`GWMemoir.s2F`, (4.2), p. 102), `u = id` on `sphere3`, `J = jStd`, on the
ball of radius `s2EtaRad`.  At a smooth point `η₀` of the ball, `D f_u(η₀) = D_Z ∘ C + S` with
`C` the sc-isomorphism `ξ ↦ Γ⁻¹ D ex(η₀) ξ` and `S` an sc⁺-operator; `D_Z` is sc-Fredholm of
index `6`, hence so is `D f_u(η₀)` (the book's Proposition 1.1.11 and composition with an
sc-isomorphism).

* `s2_isCont_Cg`: `C η` is continuous for `η` continuous;
* **`s2DFv_eq_add`**: `D f_u(η₀) v = D_Z (C v) + S v` on level `0`;
* `s2EtaSc`: `S` as an sc⁺-operator;
* `isScSmooth_s2F_eta`: `f_u` is sc-smooth on the ball;
* **`s2_derivOpAt_eta`**: at every smooth point of the ball the linearization is sc-Fredholm of
  index `6`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀) (hZa : IsAntiZ (jC2.J 0) Z₀)
  {η₀ : Section E2 sphere3} (hη : ∀ z : S2, ContDiff ℝ ∞ (s2C z η₀))
  (hs : S2EtaSmall jStd (A := A) η₀)

include hη hs in
/-- `C η` is continuous for `η` continuous. -/
lemma s2_isCont_Cg {η : Section E2 sphere3} (hc : IsContSection ncMU η) :
    IsContSection ncMU fun y => s2Cg jStd η₀ y (η y) := by
  have h1 : Continuous fun y : sphere3.S => s2Psi y (η y) :=
    continuous_of_isContSection (X := sphere3) (fun _ => rfl) (s2_isCont_T hc)
  have h2 : Continuous fun y : sphere3.S => s2KM η₀ y (s2Psi y (η y)) :=
    (isSmoothMat_s2KM hη hs).continuous.clm_apply h1
  have h3 := s2_isCont_S (ncJ_isContSection h2)
  have e : (fun y : sphere3.S => s2PsiInv y (s2KM η₀ y (s2Psi y (η y)))) =
      fun y => s2Cg jStd η₀ y (η y) := funext fun y => s2PsiInv_s2KM y (η y)
  rwa [e] at h3

include hZa in
/-- **`D f_u(η₀) v = D_Z (C v) + S v`** on level `0`, for `η₀` smooth and small, continuous and
represented by `x₀`. -/
theorem s2DFv_eq_add {x₀ : (s2SecSc hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad jStd A))
    (hc₀ : IsContSection ncMU η₀) (hr₀ : IsRep η₀ x₀.1) (v : (s2SecSc hA δ h0 hmono) 0) :
    (s2DFv jStd hA G δ h0 hmono hb v).1 =
      (s2CR hA G δ h0 hmono hZ hZa 0 (s2MIso hA δ h0 hmono hη hs 0 v)).1 +
        s2EtaB hA G δ h0 hmono hZ hη hs v.1 := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono v
  have hr' := s2MIso_isRep hA δ h0 hmono hη hs hr
  have h := isFormRep_unique δ h0 hmono
    (s2_isFormRep_DFv_sub hA G δ h0 hmono hZ hη hs hb hc₀ hr₀ hc hr)
    (s2CR_isFormRep hA G δ h0 hmono hZ hZa (s2_isCont_Cg hη hs hc) hr')
  rw [← h, sub_add_cancel]

include hZa in
lemma s2EtaB_mem {x₀ : (s2SecSc hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad jStd A))
    (hc₀ : IsContSection ncMU η₀) (hr₀ : IsRep η₀ x₀.1) (w : (s2SecSc hA δ h0 hmono) 0) :
    s2EtaB hA G δ h0 hmono hZ hη hs w.1 ∈ fibreSpace jStd A δ h0 hmono := by
  have h := s2DFv_eq_add hA G δ h0 hmono hZ hZa hη hs hb hc₀ hr₀ w
  have e : s2EtaB hA G δ h0 hmono hZ hη hs w.1 = (s2DFv jStd hA G δ h0 hmono hb w).1 -
      (s2CR hA G δ h0 hmono hZ hZa 0 (s2MIso hA δ h0 hmono hη hs 0 w)).1 := by
    rw [h]; abel
  rw [e]
  exact sub_mem (s2DFv jStd hA G δ h0 hmono hb w).2
    (s2CR hA G δ h0 hmono hZ hZa 0 (s2MIso hA δ h0 hmono hη hs 0 w)).2

variable {x₀ : (s2SecSc hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad jStd A))
  (hc₀ : IsContSection ncMU η₀) (hr₀ : IsRep η₀ x₀.1)

include hZa hb hc₀ hr₀ in
/-- `S` on level `m`, into level `m + 1` of the fibre. -/
def s2EtaLvl (m : ℕ) : (s2SecSc hA δ h0 hmono) m →L[ℝ] (s2FibSc jStd hA δ h0 hmono) (m + 1) :=
  ((s2MulL hA G δ h0 hmono (contDiff_s2EtaCoef hZ hη hs) tsupport_s2EtaCoef m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) (m + 1))
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2MulL hA G δ h0 hmono (contDiff_s2EtaCoef hZ hη hs) tsupport_s2EtaCoef m x.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [toBase_s2MulL, ← s2Sec_coe_toBase hA δ h0 hmono m x]
      exact s2EtaB_mem hA G δ h0 hmono hZ hZa hη hs hb hc₀ hr₀ _

lemma toBase_s2EtaLvl (m : ℕ) (x : (s2SecSc hA δ h0 hmono) m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2EtaLvl hA G δ h0 hmono hZ hZa hη hs hb hc₀ hr₀ m x).1 =
      s2EtaB hA G δ h0 hmono hZ hη hs ((blocks A δ h0 hmono).toBase m x.1) :=
  toBase_s2MulL hA G δ h0 hmono _ _ m x.1

/-- **`S` is an sc⁺-operator.** -/
def s2EtaSc : ScPlus (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) where
  lvl m := s2EtaLvl hA G δ h0 hmono hZ hZa hη hs hb hc₀ hr₀ m
  incl_comm m x := (s2FibSc jStd hA δ h0 hmono).toBase_injective (m + 1) (Subtype.ext (by
    rw [s2Fib_coe_toBase, s2Fib_coe_toBase]
    change (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
        (s2EtaLvl hA G δ h0 hmono hZ hZa hη hs hb hc₀ hr₀ (m + 1) x).1 =
      (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2EtaLvl hA G δ h0 hmono hZ hZa hη hs hb hc₀ hr₀ m ((s2SecSc hA δ h0 hmono).incl m x)).1
    rw [toBase_s2EtaLvl, toBase_s2EtaLvl]
    rfl))

lemma s2EtaSc_zero_val (v : (s2SecSc hA δ h0 hmono) 0) :
    ((s2EtaSc hA G δ h0 hmono hZ hZa hη hs hb hc₀ hr₀).toScOperator 0 v).1 =
      s2EtaB hA G δ h0 hmono hZ hη hs v.1 := rfl

/-- **`D f_u(η₀) = D_Z ∘ C + S`** on level `0`. -/
theorem s2DFv_eq_add' (v : (s2SecSc hA δ h0 hmono) 0) :
    s2DFv jStd hA G δ h0 hmono hb v =
      ((s2CR hA G δ h0 hmono hZ hZa).comp (s2MIso hA δ h0 hmono hη hs).toScOperator +
        (s2EtaSc hA G δ h0 hmono hZ hZa hη hs hb hc₀ hr₀).toScOperator) 0 v :=
  Subtype.ext (s2DFv_eq_add hA G δ h0 hmono hZ hZa hη hs hb hc₀ hr₀ v)

/-! ## The ball -/

/-- `f_u` is sc-smooth on the ball of radius `s2EtaRad`. -/
theorem isScSmooth_s2F_eta :
    IsScSmooth (ball 0 (s2EtaRad jStd A)) (s2F jStd hA G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_s2F jStd hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hA G δ h0 hmono) isOpen_ball

omit hZ hZa in
/-- **Proposition 4.23 (1) on the ball**: at every smooth point of the ball of radius
`s2EtaRad`, the linearization of `f_u` is sc-Fredholm of index `6`. -/
theorem s2_derivOpAt_eta (hδ : 0 < δ 0) {x : (s2SecSc hA δ h0 hmono) 1}
    (hx : x ∈ (s2SecSc hA δ h0 hmono).lvlSet (ball 0 (s2EtaRad jStd A)) 1)
    (hsm : x ∈ (s2SecSc hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_s2F_eta hA G δ h0 hmono) hx hsm) ∧
      scIndex (derivOpAt (isScSmooth_s2F_eta hA G δ h0 hmono) hx hsm) = 6 := by
  have hZ := iok_isDiscSmooth_Z jC2 (isHoloProj_projK 2)
  have hZa := iok_isAntiZ_Z jC2 (isHoloProj_projK 2)
  set x₀ := (s2SecSc hA δ h0 hmono).toBase 1 x
  have hx₀ : x₀ ∈ ball 0 (s2EtaRad jStd A) := hx
  have hb : x₀ ∈ ball 0 (s2Rad jStd A) := ball_subset_ball (s2EtaRad_le jStd A) hx₀
  have hsm0 : x₀ ∈ (s2SecSc hA δ h0 hmono).smooth := hsm
  obtain ⟨ζ, hζ, hrep⟩ := s2_smooth_rep hA δ h0 hmono x₀ hsm0
  have hη := contDiff_s2C_psi hζ
  have hc₀ := isContSection_psi hζ
  have hv : ‖x₀.1‖ < s2EtaRad jStd A := by
    rw [mem_ball_zero_iff] at hx₀; exact hx₀
  have hs := s2_small_of_etaRad jStd (A := A) hc₀ hrep hv
  have hx' : x ∈ (s2SecSc hA δ h0 hmono).lvlSet univ 1 := mem_univ _
  have e1 := ncLoc_derivOpAt (mapsTo_level_s2F jStd hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_eta hA G δ h0 hmono) (isScSmooth_s2F jStd hA G δ h0 hmono) hx hx' hsm
  have e2 := derivOpAt_s2F_at jStd hA G δ h0 hmono hx' hsm hb
  have e : derivOpAt (isScSmooth_s2F_eta hA G δ h0 hmono) hx hsm =
      (s2CR hA G δ h0 hmono hZ hZa).comp (s2MIso hA δ h0 hmono hη hs).toScOperator +
        (s2EtaSc hA G δ h0 hmono hZ hZa hη hs hb hc₀ hrep).toScOperator := by
    refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
    rw [e1, e2]
    exact s2DFv_eq_add' hA G δ h0 hmono hZ hZa hη hs hb hc₀ hrep v
  obtain ⟨h1, h2⟩ := s2CR_index hA G δ h0 hmono hZ hZa hδ
  obtain ⟨h3, h4⟩ := isScFredholm_comp_scIso h1 (s2MIso hA δ h0 hmono hη hs)
  rw [e]
  exact ⟨proposition_1_1_11_preprint h3 _,
    (proposition_1_1_11_index h3 _).trans (h4.trans h2)⟩

end GWMemoir

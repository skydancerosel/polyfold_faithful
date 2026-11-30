import GWMemoir.S2DegEtaRep
import GWMemoir.S2EtaIdx

/-!
# Proposition 4.23 (1) at the smooth points of a ball, at a smooth centre `u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) for `f_u` (`GWMemoir.S2DegLin.s2F`, (4.2), p. 102) at a smooth `u : S² → S²` with
`P_k = P₂ ∘ u`, `J = jStd`, on the ball of radius `s2EtaRad`.  At a smooth point `η₀` of the
ball, `D f_u(η₀) = D_Z ∘ C + S` with `C` the sc-isomorphism `ξ ↦ Γ⁻¹ D ex(η₀) ξ` and `S` an
sc⁺-operator; `D_Z` (`GWMemoir.S2Deg.degCR`) is sc-Fredholm of index `2 + 2k`, hence so is
`D f_u(η₀)` (the book's Proposition 1.1.11 and composition with an sc-isomorphism).

* `s2_isCont_Cg`: `C η` is continuous for `η` continuous;
* **`s2DFv_eq_add`**: `D f_u(η₀) v = D_Z (C v) + S v` on level `0`;
* `s2EtaSc`: `S` as an sc⁺-operator;
* `isScSmooth_s2F_eta`: `f_u` is sc-smooth on the ball;
* **`s2_derivOpAt_eta`**: at every smooth point of the ball the linearization is sc-Fredholm of
  index `2 + 2k`;
* **`s2_derivOpAt_eta_powS`**: at `u_d` the index is `2 + 4d`, with a witness.

At `u = id` this is `GWMemoir.S2EtaIdx`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

section Eta

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀) (hZa : IsAntiZ (jC2.J 0) Z₀)
  {η₀ : Section E2 sphere3} (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η₀) (s2UDom u z))
  (hs : S2EtaSmall jStd hu hA η₀)

include hu hη hs in
/-- `C η` is continuous for `η` continuous. -/
lemma s2_isCont_Cg {η : Section E2 sphere3} (hc : IsContSection u η) :
    IsContSection u fun y => s2Cg jStd u η₀ y (η y) := by
  have h1 : Continuous fun y : sphere3.S => s2Psi (u y) (η y) :=
    continuous_of_isContSection (X := sphere3) (fun _ => rfl) (S2Deg.isCont_T hu hc)
  have h2 : Continuous fun y : sphere3.S => s2KM u η₀ y (s2Psi (u y) (η y)) :=
    (isSmoothMat_s2KM hu hA hη hs).continuous.clm_apply h1
  have h3 := S2Deg.isCont_S hu (ncJ_isContSection h2)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KM u η₀ y (s2Psi (u y) (η y)))) =
      fun y => s2Cg jStd u η₀ y (η y) := funext fun y => s2PsiInv_s2KM y (η y)
  rwa [e] at h3

include hk hZa in
/-- **`D f_u(η₀) v = D_Z (C v) + S v`** on level `0`, for `η₀` smooth and small, continuous and
represented by `x₀`. -/
theorem s2DFv_eq_add {x₀ : (s2SecSc hu hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad hu hA jStd))
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1) (v : (s2SecSc hu hA δ h0 hmono) 0) :
    (s2DFv jStd hu hA G δ h0 hmono hb v).1 =
      (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 (s2MIso hu hA δ h0 hmono hη hs 0 v)).1 +
        s2EtaB hu hA G δ h0 hmono hZ hη hs v.1 := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hu hA δ h0 hmono v
  have hr' := s2MIso_isRep hu hA δ h0 hmono hη hs hr
  have h := isFormRep_unique δ h0 hmono
    (s2_isFormRep_DFv_sub hu hA G δ h0 hmono hZ hη hs hb hc₀ hr₀ hc hr)
    (s2CR_isFormRep hu hA G δ h0 hmono hk hZ hZa (s2_isCont_Cg hu hA hη hs hc) hr')
  rw [← h, sub_add_cancel]

include hk hZa in
lemma s2EtaB_mem {x₀ : (s2SecSc hu hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad hu hA jStd))
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1) (w : (s2SecSc hu hA δ h0 hmono) 0) :
    s2EtaB hu hA G δ h0 hmono hZ hη hs w.1 ∈ fibreSpace jStd A δ h0 hmono := by
  have h := s2DFv_eq_add hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ w
  have e : s2EtaB hu hA G δ h0 hmono hZ hη hs w.1 = (s2DFv jStd hu hA G δ h0 hmono hb w).1 -
      (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 (s2MIso hu hA δ h0 hmono hη hs 0 w)).1 := by
    rw [h]; abel
  rw [e]
  exact sub_mem (s2DFv jStd hu hA G δ h0 hmono hb w).2
    (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 (s2MIso hu hA δ h0 hmono hη hs 0 w)).2

variable {x₀ : (s2SecSc hu hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad hu hA jStd))
  (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1)

include hk hZa hb hc₀ hr₀ in
/-- `S` on level `m`, into level `m + 1` of the fibre. -/
def s2EtaLvl (m : ℕ) : (s2SecSc hu hA δ h0 hmono) m →L[ℝ] (s2FibSc jStd hu hA δ h0 hmono) (m + 1) :=
  ((s2MulL hu hA G δ h0 hmono (contDiff_s2EtaCoef hu hA hZ hη hs) (tsupport_s2EtaCoef hu hA) m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) (m + 1))
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2MulL hu hA G δ h0 hmono (contDiff_s2EtaCoef hu hA hZ hη hs)
          (tsupport_s2EtaCoef hu hA) m x.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [toBase_s2MulL, ← s2Sec_coe_toBase hu hA δ h0 hmono m x]
      exact s2EtaB_mem hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ _

lemma toBase_s2EtaLvl (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2EtaLvl hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ m x).1 =
      s2EtaB hu hA G δ h0 hmono hZ hη hs ((blocks A δ h0 hmono).toBase m x.1) :=
  toBase_s2MulL hu hA G δ h0 hmono _ _ m x.1

/-- **`S` is an sc⁺-operator.** -/
def s2EtaSc : ScPlus (s2SecSc hu hA δ h0 hmono) (s2FibSc jStd hu hA δ h0 hmono) where
  lvl m := s2EtaLvl hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ m
  incl_comm m x := (s2FibSc jStd hu hA δ h0 hmono).toBase_injective (m + 1) (Subtype.ext (by
    rw [s2Fib_coe_toBase, s2Fib_coe_toBase]
    change (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
        (s2EtaLvl hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ (m + 1) x).1 =
      (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2EtaLvl hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ m
          ((s2SecSc hu hA δ h0 hmono).incl m x)).1
    rw [toBase_s2EtaLvl, toBase_s2EtaLvl]
    rfl))

lemma s2EtaSc_zero_val (v : (s2SecSc hu hA δ h0 hmono) 0) :
    ((s2EtaSc hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀).toScOperator 0 v).1 =
      s2EtaB hu hA G δ h0 hmono hZ hη hs v.1 := rfl

/-- **`D f_u(η₀) = D_Z ∘ C + S`** on level `0`. -/
theorem s2DFv_eq_add' (v : (s2SecSc hu hA δ h0 hmono) 0) :
    s2DFv jStd hu hA G δ h0 hmono hb v =
      ((S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa).comp
          (s2MIso hu hA δ h0 hmono hη hs).toScOperator +
        (s2EtaSc hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀).toScOperator) 0 v :=
  Subtype.ext (s2DFv_eq_add hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ v)

/-! ## The ball -/

/-- `f_u` is sc-smooth on the ball of radius `s2EtaRad`. -/
theorem isScSmooth_s2F_eta :
    IsScSmooth (ball 0 (s2EtaRad jStd hu hA)) (s2F jStd hu hA G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball

omit hZ hZa in
include hk in
/-- **Proposition 4.23 (1) on the ball**: at every smooth point of the ball of radius
`s2EtaRad`, the linearization of `f_u` is sc-Fredholm of index `2 + 2k` (`P_k = P₂ ∘ u`). -/
theorem s2_derivOpAt_eta (hδ : 0 < δ 0) {x : (s2SecSc hu hA δ h0 hmono) 1}
    (hx : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet (ball 0 (s2EtaRad jStd hu hA)) 1)
    (hsm : x ∈ (s2SecSc hu hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_s2F_eta hu hA G δ h0 hmono) hx hsm) ∧
      scIndex (derivOpAt (isScSmooth_s2F_eta hu hA G δ h0 hmono) hx hsm) = 2 + 2 * k := by
  have hZ := iok_isDiscSmooth_Z jC2 (isHoloProj_projK k)
  have hZa := iok_isAntiZ_Z jC2 (isHoloProj_projK k)
  set x₀ := (s2SecSc hu hA δ h0 hmono).toBase 1 x
  have hx₀ : x₀ ∈ ball 0 (s2EtaRad jStd hu hA) := hx
  have hb : x₀ ∈ ball 0 (s2Rad hu hA jStd) := ball_subset_ball (s2EtaRad_le jStd hu hA) hx₀
  have hsm0 : x₀ ∈ (s2SecSc hu hA δ h0 hmono).smooth := hsm
  obtain ⟨ζ, hζ, hrep⟩ := s2_smooth_rep hu hA δ h0 hmono x₀ hsm0
  have hη := contDiffOn_s2C_psi hu hζ
  have hc₀ := isContSection_psi hu hζ
  have hv : ‖x₀.1‖ < s2EtaRad jStd hu hA := by
    rw [mem_ball_zero_iff] at hx₀; exact hx₀
  have hs := s2_small_of_etaRad jStd hu hA hc₀ hrep hv
  have hx' : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet univ 1 := mem_univ _
  have e1 := ncLoc_derivOpAt (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_eta hu hA G δ h0 hmono) (isScSmooth_s2F jStd hu hA G δ h0 hmono) hx hx' hsm
  have e2 := derivOpAt_s2F_at jStd hu hA G δ h0 hmono hx' hsm hb
  have e : derivOpAt (isScSmooth_s2F_eta hu hA G δ h0 hmono) hx hsm =
      (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa).comp (s2MIso hu hA δ h0 hmono hη hs).toScOperator +
        (s2EtaSc hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hrep).toScOperator := by
    refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
    rw [e1, e2]
    exact s2DFv_eq_add' hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hrep v
  obtain ⟨h1, h2⟩ := S2Deg.degCR_index hu hA G δ h0 hmono hk hZ hZa hδ
  obtain ⟨h3, h4⟩ := isScFredholm_comp_scIso h1 (s2MIso hu hA δ h0 hmono hη hs)
  rw [e]
  exact ⟨proposition_1_1_11_preprint h3 _,
    (proposition_1_1_11_index h3 _).trans (h4.trans h2)⟩


end Eta

section Pow

variable {d : ℕ} (hd : d ≠ 0) {A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d)}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Proposition 4.23 (1) on the ball at `u_d`**: at every smooth point of the ball of radius
`s2EtaRad`, the linearization of `f_{u_d}` is sc-Fredholm of index `2 + 4d`
(Theorem 4.6: `n = 1`, `g = 0`, `c₁(u_d*TS²) = 2d`). -/
theorem s2_derivOpAt_eta_powS (hδ : 0 < δ 0)
    {x : (s2SecSc (S2Deg.contMDiff_powS d hd) hA δ h0 hmono) 1}
    (hx : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA δ h0 hmono).lvlSet
      (ball 0 (s2EtaRad jStd (S2Deg.contMDiff_powS d hd) hA)) 1)
    (hsm : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_s2F_eta (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono)
        hx hsm) ∧
      scIndex (derivOpAt (isScSmooth_s2F_eta (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono)
        hx hsm) = 2 + 4 * d := by
  obtain ⟨h1, h2⟩ := s2_derivOpAt_eta (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono
    (S2Deg.projK_powS d hd) hδ hx hsm
  refine ⟨h1, h2.trans ?_⟩
  push_cast
  ring

end Pow

end S2DegLin

end GWMemoir

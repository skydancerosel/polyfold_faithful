import GWMemoir.S2JFredRep
import GWMemoir.GlueFilledFibre

/-!
# Proposition 4.23 (1) at the smooth points of a ball, at a smooth centre, for a general `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 4.6 (p. 101) for `f_u` (`GWMemoir.S2DegLin.s2F`, (4.2), p. 102) at a smooth
`u : S² → S²` with `P_k = P₂ ∘ u`, `Q = S²` with a smooth almost complex structure `J` for which
`Θ = ½ (1 − j J)` is invertible at every point (`S2ThUnit J`), on the ball of radius `s2EtaRad`.
At a smooth point `η₀` of the ball

  `D f_u(η₀) = K ∘ D_Z ∘ M + S`,

with `M` the sc-isomorphism `ξ ↦ Θ C ξ` of the section space (`s2MIsoB`), `D_Z` the real
Cauchy–Riemann operator on `O(k)` (`GWMemoir.S2Deg.degCR`, for `j`), `K` the sc-isomorphism
`ζ ↦ Θ⁻¹ ∘ ζ` from the fibre for `j` to the fibre for `J` (`s2ThFib`) and `S` an sc⁺-operator
(`s2EtaScJ`).  So `D f_u(η₀)` is sc-Fredholm of index `2 + 2k`, the index for `j`.

* **`s2DFvJ_eq_add`**, `s2EtaBJ_mem`, `s2EtaScJ`, `s2DFvJ_eq_add'`;
* `isScSmooth_s2F_etaJ`, **`s2_derivOpAt_etaJ`**: index `2 + 2k`;
* `s2_fderiv_isFredholm_etaJ`, **`prop_4_23_s2F_etaJ`**, `prop_4_25_s2F_etaJ`,
  **`prop_4_8_s2F_etaJ`**: Propositions 4.23, 4.25 and 4.8 on the ball.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

section Eta

variable {J : AlmostComplexStructure E2 S2} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀) (hZa : IsAntiZ (jC2.J 0) Z₀)
  {η₀ : Section E2 sphere3} (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η₀) (s2UDom u z))
  (hΘ : S2ThUnit J) (hs : S2EtaSmall J hu hA η₀)

include hk hZa in
/-- **`D f_u(η₀) v = K (D_Z (M v)) + S v`** on level `0`, for `η₀` smooth and small, continuous
and represented by `x₀`. -/
theorem s2DFvJ_eq_add {x₀ : (s2SecSc hu hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad hu hA J))
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1) (v : (s2SecSc hu hA δ h0 hmono) 0) :
    (s2DFv J hu hA G δ h0 hmono hb v).1 =
      (s2ThFib hu hA δ h0 hmono hΘ 0 (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0
        (s2MIsoB hu hA δ h0 hmono hη hΘ hs 0 v))).1 +
        s2EtaBJ hu hA G δ h0 hmono hZ hη hΘ hs v.1 := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hu hA δ h0 hmono v
  have hr' := s2MIsoB_isRep hu hA δ h0 hmono hη hΘ hs hr
  have h1 := s2CR_isFormRep hu hA G δ h0 hmono hk hZ hZa (s2_isCont_Bg hu hA hη hs hc) hr'
  have h2 := s2ThFib_isFormRep hu hA δ h0 hmono hΘ h1
  have h := isFormRep_unique δ h0 hmono
    (s2_isFormRep_DFvJ_sub hu hA G δ h0 hmono hZ hη hΘ hs hb hc₀ hr₀ hc hr) h2
  rw [← h, sub_add_cancel]

include hk hZa in
lemma s2EtaBJ_mem {x₀ : (s2SecSc hu hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad hu hA J))
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1) (w : (s2SecSc hu hA δ h0 hmono) 0) :
    s2EtaBJ hu hA G δ h0 hmono hZ hη hΘ hs w.1 ∈ fibreSpace J A δ h0 hmono := by
  have h := s2DFvJ_eq_add hu hA G δ h0 hmono hk hZ hZa hη hΘ hs hb hc₀ hr₀ w
  have e : s2EtaBJ hu hA G δ h0 hmono hZ hη hΘ hs w.1 = (s2DFv J hu hA G δ h0 hmono hb w).1 -
      (s2ThFib hu hA δ h0 hmono hΘ 0 (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0
        (s2MIsoB hu hA δ h0 hmono hη hΘ hs 0 w))).1 := by
    rw [h]; abel
  rw [e]
  exact sub_mem (s2DFv J hu hA G δ h0 hmono hb w).2
    (s2ThFib hu hA δ h0 hmono hΘ 0 (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0
      (s2MIsoB hu hA δ h0 hmono hη hΘ hs 0 w))).2

variable {x₀ : (s2SecSc hu hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad hu hA J))
  (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1)

include hk hZa hb hc₀ hr₀ in
/-- `S` on level `m`, into level `m + 1` of the fibre for `J`. -/
def s2EtaLvlJ (m : ℕ) :
    (s2SecSc hu hA δ h0 hmono) m →L[ℝ] (s2FibSc J hu hA δ h0 hmono) (m + 1) :=
  ((s2MulL hu hA G δ h0 hmono (contDiff_s2EtaCoefJ hu hA hZ hη hΘ hs)
      (tsupport_s2EtaCoefJ J hu hA) m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) (m + 1))
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2MulL hu hA G δ h0 hmono (contDiff_s2EtaCoefJ hu hA hZ hη hΘ hs)
          (tsupport_s2EtaCoefJ J hu hA) m x.1) ∈
        fibreSpace J A δ h0 hmono
      rw [toBase_s2MulL, ← s2Sec_coe_toBase hu hA δ h0 hmono m x]
      exact s2EtaBJ_mem hu hA G δ h0 hmono hk hZ hZa hη hΘ hs hb hc₀ hr₀ _

lemma toBase_s2EtaLvlJ (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2EtaLvlJ hu hA G δ h0 hmono hk hZ hZa hη hΘ hs hb hc₀ hr₀ m x).1 =
      s2EtaBJ hu hA G δ h0 hmono hZ hη hΘ hs ((blocks A δ h0 hmono).toBase m x.1) :=
  toBase_s2MulL hu hA G δ h0 hmono _ _ m x.1

/-- **`S` is an sc⁺-operator.** -/
def s2EtaScJ : ScPlus (s2SecSc hu hA δ h0 hmono) (s2FibSc J hu hA δ h0 hmono) where
  lvl m := s2EtaLvlJ hu hA G δ h0 hmono hk hZ hZa hη hΘ hs hb hc₀ hr₀ m
  incl_comm m x := (s2FibSc J hu hA δ h0 hmono).toBase_injective (m + 1) (Subtype.ext (by
    rw [s2Fib_coe_toBase, s2Fib_coe_toBase]
    change (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
        (s2EtaLvlJ hu hA G δ h0 hmono hk hZ hZa hη hΘ hs hb hc₀ hr₀ (m + 1) x).1 =
      (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2EtaLvlJ hu hA G δ h0 hmono hk hZ hZa hη hΘ hs hb hc₀ hr₀ m
          ((s2SecSc hu hA δ h0 hmono).incl m x)).1
    rw [toBase_s2EtaLvlJ, toBase_s2EtaLvlJ]
    rfl))

/-- **`D f_u(η₀) = K ∘ D_Z ∘ M + S`** on level `0`. -/
theorem s2DFvJ_eq_add' (v : (s2SecSc hu hA δ h0 hmono) 0) :
    s2DFv J hu hA G δ h0 hmono hb v =
      (((s2ThFib hu hA δ h0 hmono hΘ).toScOperator.comp
          (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa)).comp
          (s2MIsoB hu hA δ h0 hmono hη hΘ hs).toScOperator +
        (s2EtaScJ hu hA G δ h0 hmono hk hZ hZa hη hΘ hs hb hc₀ hr₀).toScOperator) 0 v :=
  Subtype.ext (s2DFvJ_eq_add hu hA G δ h0 hmono hk hZ hZa hη hΘ hs hb hc₀ hr₀ v)

end Eta

/-! ## The ball -/

section Ball

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y)) (hΘ : S2ThUnit J)

/-- `f_u` is sc-smooth on the ball of radius `s2EtaRad`. -/
theorem isScSmooth_s2F_etaJ :
    IsScSmooth (ball 0 (s2EtaRad J hu hA)) (s2F J hu hA G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono) isOpen_ball

include hk hΘ in
/-- **Proposition 4.23 (1) on the ball, for `J`**: at every smooth point of the ball of radius
`s2EtaRad`, the linearization of `f_u` is sc-Fredholm of index `2 + 2k` (`P_k = P₂ ∘ u`,
`Θ` invertible). -/
theorem s2_derivOpAt_etaJ (hδ : 0 < δ 0) {x : (s2SecSc hu hA δ h0 hmono) 1}
    (hx : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet (ball 0 (s2EtaRad J hu hA)) 1)
    (hsm : x ∈ (s2SecSc hu hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) hx hsm) ∧
      scIndex (derivOpAt (isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) hx hsm) = 2 + 2 * k := by
  have hZ := iok_isDiscSmooth_Z jC2 (isHoloProj_projK k)
  have hZa := iok_isAntiZ_Z jC2 (isHoloProj_projK k)
  set x₀ := (s2SecSc hu hA δ h0 hmono).toBase 1 x
  have hx₀ : x₀ ∈ ball 0 (s2EtaRad J hu hA) := hx
  have hb : x₀ ∈ ball 0 (s2Rad hu hA J) := ball_subset_ball (s2EtaRad_le J hu hA) hx₀
  have hsm0 : x₀ ∈ (s2SecSc hu hA δ h0 hmono).smooth := hsm
  obtain ⟨ζ, hζ, hrep⟩ := s2_smooth_rep hu hA δ h0 hmono x₀ hsm0
  have hη := contDiffOn_s2C_psi hu hζ
  have hc₀ := isContSection_psi hu hζ
  have hv : ‖x₀.1‖ < s2EtaRad J hu hA := by
    rw [mem_ball_zero_iff] at hx₀; exact hx₀
  have hs := s2_small_of_etaRad J hu hA hc₀ hrep hv
  have hx' : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet univ 1 := mem_univ _
  have e1 := ncLoc_derivOpAt (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) (isScSmooth_s2F J hu hA G δ h0 hmono) hx hx' hsm
  have e2 := derivOpAt_s2F_at J hu hA G δ h0 hmono hx' hsm hb
  have e : derivOpAt (isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) hx hsm =
      ((s2ThFib hu hA δ h0 hmono hΘ).toScOperator.comp
          (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa)).comp
          (s2MIsoB hu hA δ h0 hmono hη hΘ hs).toScOperator +
        (s2EtaScJ hu hA G δ h0 hmono hk hZ hZa hη hΘ hs hb hc₀ hrep).toScOperator := by
    refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
    rw [e1, e2]
    exact s2DFvJ_eq_add' hu hA G δ h0 hmono hk hZ hZa hη hΘ hs hb hc₀ hrep v
  obtain ⟨h1, h2⟩ := S2Deg.degCR_index hu hA G δ h0 hmono hk hZ hZa hδ
  obtain ⟨h3, h4⟩ := isScFredholm_scIso_comp h1 (s2ThFib hu hA δ h0 hmono hΘ)
  obtain ⟨h5, h6⟩ := isScFredholm_comp_scIso h3 (s2MIsoB hu hA δ h0 hmono hη hΘ hs)
  rw [e]
  exact ⟨proposition_1_1_11_preprint h5 _,
    (proposition_1_1_11_index h5 _).trans (h6.trans (h4.trans h2))⟩

include hk hΘ in
/-- The level derivatives of `f_u` are Fredholm at the smooth points of the ball. -/
theorem s2_fderiv_isFredholm_etaJ (hδ : 0 < δ 0) (m : ℕ) (p₀ : (s2SecSc hu hA δ h0 hmono) m)
    (hp : (s2SecSc hu hA δ h0 hmono).toBase m p₀ ∈ ball 0 (s2EtaRad J hu hA))
    (hsm : (s2SecSc hu hA δ h0 hmono).toBase m p₀ ∈ (s2SecSc hu hA δ h0 hmono).smooth) :
    (fderiv ℝ (levelMap (s2F J hu hA G δ h0 hmono) m) p₀).IsFredholm := by
  obtain ⟨x, hx1⟩ := ((s2SecSc hu hA δ h0 hmono).mem_smooth_iff.1 hsm) 1
  have hx : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet (ball 0 (s2EtaRad J hu hA)) 1 := by
    rw [ScBanach.mem_lvlSet, hx1]; exact hp
  have hs : x ∈ (s2SecSc hu hA δ h0 hmono).smoothLvl 1 := by
    change (s2SecSc hu hA δ h0 hmono).toBase 1 x ∈
      ((s2SecSc hu hA δ h0 hmono).smooth : Set ((s2SecSc hu hA δ h0 hmono) 0))
    rw [hx1]; exact hsm
  rw [ncLoc_fderiv_levelMap (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) hx hs m hx1.symm]
  obtain ⟨s⟩ := (s2_derivOpAt_etaJ J hu hA G δ h0 hmono hk hΘ hδ hx hs).1
  exact s.isFredholm m

include hk hΘ in
/-- **Memoir Proposition 4.23, p. 118, on the ball, for `J`** (`A = 0`, `H` the section space);
the index in bullet (1) is `2 + 2k`. -/
theorem prop_4_23_s2F_etaJ (hδ : 0 < δ 0) :
    Prop_4_23 (ball 0 (s2EtaRad J hu hA)) (s2F J hu hA G δ h0 hmono) ⊥ ⊤
      (isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => (s2_derivOpAt_etaJ J hu hA G δ h0 hmono hk hΘ hδ hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (contDiff_levelMap_s2F J hu hA G δ h0 hmono),
    ncLoc_prop_4_23_3_of (mapsTo_level_s2F J hu hA G δ h0 hmono)
      (contDiff_levelMap_s2F J hu hA G δ h0 hmono) isOpen_ball
      (s2_fderiv_isFredholm_etaJ J hu hA G δ h0 hmono hk hΘ hδ)⟩
  rw [(s2_derivOpAt_etaJ J hu hA G δ h0 hmono hk hΘ hδ hx hs).2,
    (s2_derivOpAt_etaJ J hu hA G δ h0 hmono hk hΘ hδ hx' hs').2]

/-- **Memoir Proposition 4.25, p. 121, on the ball, for `J`.** -/
theorem prop_4_25_s2F_etaJ :
    Prop_4_25 (ball 0 (s2EtaRad J hu hA)) (s2F J hu hA G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono) isOpen_ball
    (prop_4_25_s2F J hu hA G δ h0 hmono)

include hk hΘ in
/-- **Memoir Proposition 4.8, p. 104, on the ball, for `J`**, through memoir
Proposition 4.26. -/
theorem prop_4_8_s2F_etaJ (hδ : 0 < δ 0) :
    Prop_4_8 (ball 0 (s2EtaRad J hu hA)) (s2F J hu hA G δ h0 hmono) :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self (s2EtaRad_pos J hu hA))
    (isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) (prop_4_23_s2F_etaJ J hu hA G δ h0 hmono hk hΘ hδ)
    (prop_4_25_s2F_etaJ J hu hA G δ h0 hmono)

end Ball

end S2J

end S2DegLin

end GWMemoir

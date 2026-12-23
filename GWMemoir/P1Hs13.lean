import GWMemoir.P1Hs12
import GWMemoir.GlueFilledFibre

/-!
# The Fredholm property of `∂̄` at every smooth centre of the class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118) and
Theorem 4.6 (p. 101), for `f_u` (`GWMemoir.S2DegLin.s2F`) at an arbitrary smooth map
`u : S² → S²` of the class `[ℙ¹]`, `J = j`.

With the isomorphism `g : TS² ≅ u*TS²` of `p1hs_exists_gg`, the linearization at a smooth point
`η₀` of the ball is `K ∘ D_Z ∘ I ∘ C + S`, `D_Z` the operator of Cauchy–Riemann type on `TS²`
(index `6`), `K`, `I`, `C` sc-isomorphisms and `S` an sc⁺-operator.

* **`p1hs_derivOpAt`**: the linearization is sc-Fredholm of index `6` at every smooth point of the
  ball of radius `s2EtaRad`;
* **`p1hs_prop_4_23`**: Proposition 4.23 on every open set in this ball.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable (C : P1ggCentre) (G : GlueData C.A)

local notation "Z₁" => iokZ (jC2.J (0 : C2)) (projK 2)

local notation "hZ₁" => iok_isDiscSmooth_Z jC2 (isHoloProj_projK 2)

local notation "hZa₁" => iok_isAntiZ_Z jC2 (isHoloProj_projK 2)

/-- **The linearization at a smooth point of the ball is sc-Fredholm of index `6`.** -/
theorem p1hs_derivOpAt_all (Γ : P1olbGg C) (hδ : 0 < C.δ 0) {x : C.W 1}
    (hx : x ∈ C.W.lvlSet univ 1) (hsm : x ∈ C.W.smoothLvl 1) (hn : ‖C.W.toBase 1 x‖ < p1olbRad C) :
    IsScFredholm (derivOpAt (S2DegLin.isScSmooth_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) hx hsm) ∧
      scIndex (derivOpAt (S2DegLin.isScSmooth_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) hx hsm) =
        6 := by
  have hx0 : C.W.toBase 1 x ∈ C.W.smooth := hsm
  have hb := p1olb_mem_ball C (x₀ := C.W.toBase 1 x) hn
  have e2 := S2DegLin.derivOpAt_s2F_at jStd C.hu C.hA G C.δ C.h0 C.hmono hx hsm hb
  obtain ⟨h1, h2⟩ := s2CR_index (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hZ₁ hZa₁ hδ
  obtain ⟨h3, h4⟩ := S2DegLin.S2J.isScFredholm_comp_scIso' h1 Γ.I
  obtain ⟨h5, h6⟩ := isScFredholm_comp_scIso h3 (p1olbCz C hx0 hn)
  obtain ⟨h7, h8⟩ := isScFredholm_scIso_comp h5 Γ.K
  have e : derivOpAt (S2DegLin.isScSmooth_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) hx hsm =
      Γ.K.toScOperator.comp (((s2CR (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hZ₁ hZa₁).comp
        Γ.I.toScOperator).comp (p1olbCz C hx0 hn).toScOperator) +
        (p1olbBs C G hx0 hn Γ).toScOperator := by
    refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
    rw [e2]
    refine Subtype.ext ?_
    have h := p1olb_CR_eq C G hx0 hn Γ v
    exact (sub_eq_iff_eq_add.1 h.symm)
  rw [e]
  exact ⟨proposition_1_1_11_preprint h7 _, (proposition_1_1_11_index h7 _).trans
    (h8.trans (h6.trans (h4.trans h2)))⟩

variable (hcl : P1soClass sphere3 C.u) (hδ : 0 < C.δ 0) {U : Set (C.W 0)} (hU : IsOpen U)
  (hUr : U ⊆ ball 0 (p1olbRad C))

include hU in
/-- The section is sc-smooth on every open set. -/
theorem p1hs_smooth_on :
    IsScSmooth (E := C.W) (F := p1olbFb C) U (S2DegLin.s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) :=
  ncLoc_isScSmooth (S2DegLin.mapsTo_level_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono)
    (S2DegLin.contDiff_levelMap_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) hU

include hcl hδ hUr in
/-- **Proposition 4.23 (1) at every smooth centre of the class `[ℙ¹]`**: index `6`. -/
theorem p1hs_derivOpAt {x : C.W 1} (hx : x ∈ C.W.lvlSet U 1) (hsm : x ∈ C.W.smoothLvl 1) :
    IsScFredholm (derivOpAt (p1hs_smooth_on C G hU) hx hsm) ∧
      scIndex (derivOpAt (p1hs_smooth_on C G hU) hx hsm) = 6 := by
  obtain ⟨Γ⟩ := p1hs_exists_gg C hcl
  have hx' : x ∈ C.W.lvlSet univ 1 := mem_univ _
  have hn : ‖C.W.toBase 1 x‖ < p1olbRad C := mem_ball_zero_iff.1 (hUr hx)
  rw [ncLoc_derivOpAt (S2DegLin.mapsTo_level_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono)
    (S2DegLin.contDiff_levelMap_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) hU
    (p1hs_smooth_on C G hU)
    (S2DegLin.isScSmooth_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) hx hx' hsm]
  exact p1hs_derivOpAt_all C G Γ hδ hx' hsm hn

include hcl hδ hU hUr in
/-- The level derivatives at the smooth points of `U` are Fredholm. -/
theorem p1hs_fderiv_isFredholm (m : ℕ) (p₀ : C.W m) (hp : C.W.toBase m p₀ ∈ U)
    (hsm : C.W.toBase m p₀ ∈ C.W.smooth) :
    (fderiv ℝ (levelMap (S2DegLin.s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) m) p₀).IsFredholm := by
  obtain ⟨x, hx1⟩ := (C.W.mem_smooth_iff.1 hsm) 1
  have hx : x ∈ C.W.lvlSet U 1 := by
    rw [ScBanach.mem_lvlSet, hx1]; exact hp
  have hs : x ∈ C.W.smoothLvl 1 := by
    change C.W.toBase 1 x ∈ (C.W.smooth : Set (C.W 0))
    rw [hx1]; exact hsm
  rw [ncLoc_fderiv_levelMap (S2DegLin.mapsTo_level_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono)
    (S2DegLin.contDiff_levelMap_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) hU
    (p1hs_smooth_on C G hU) hx hs m hx1.symm]
  obtain ⟨s⟩ := (p1hs_derivOpAt C G hcl hδ hU hUr hx hs).1
  exact s.isFredholm m

include hcl hδ hUr in
/-- **Memoir Proposition 4.23, p. 118, at every smooth centre of the class `[ℙ¹]`**, on every open
set of points of norm less than `s2EtaRad`. -/
theorem p1hs_prop_4_23 :
    Prop_4_23 U (S2DegLin.s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) ⊥ ⊤ (p1hs_smooth_on C G hU) := by
  refine ⟨⟨fun x hx hs => (p1hs_derivOpAt C G hcl hδ hU hUr hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (S2DegLin.contDiff_levelMap_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono),
    ncLoc_prop_4_23_3_of (S2DegLin.mapsTo_level_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono)
      (S2DegLin.contDiff_levelMap_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) hU
      (p1hs_fderiv_isFredholm C G hcl hδ hU hUr)⟩
  rw [(p1hs_derivOpAt C G hcl hδ hU hUr hx hs).2, (p1hs_derivOpAt C G hcl hδ hU hUr hx' hs').2]

end GWMemoir

import GWMemoir.P1NCXRep
import GWMemoir.P1NCTFill
import GWMemoir.S2QIdxSplit

/-!
# Proposition 4.23 (1) on the regularity ball for a general local addition of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for `f_u` (`GWMemoir.S2Q.qF`) with `Q = S²`, `J = jStd`, an arbitrary local addition
`L`, at a smooth centre `u` on `sphere3`.

* **`p1ncx_derivOpAt_reg`**: at every smooth point of the ball of radius `qRegRad`, the
  linearization of `f_u` is sc-Fredholm of index `2 + 2k` when `P_k = P₂ ∘ u`.  At such a point
  `η₀` is small in the sense of `P1NCXSmall` (`p1ncx_small_of_regRad`), and
  `D f_u(η₀) = D_Z ∘ C + S` with `D_Z` (`GWMemoir.S2Deg.degCR`) sc-Fredholm of index `2 + 2k`,
  `C` an sc-isomorphism and `S` sc⁺ (`p1ncx_DFv_eq_add'`).
* **`p1ncx_qFred`**: the hypothesis `GWMemoir.P1NCTQFred` for the first model of the nodal
  sphere, where `u = ncMU`, `k = 2` and `L = p1NLoc`, for `0 < δ 0`; the index there is `6`
  (`p1ncx_qFred_index`).

For the radial local addition the first statement is `GWMemoir.S2DegLin.s2_derivOpAt_eta`, on
the smaller ball of radius `s2EtaRad`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

section Reg

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))

include hk in
/-- **Proposition 4.23 (1) on the regularity ball**: at every smooth point of the ball of
radius `qRegRad`, the linearization of `f_u` is sc-Fredholm of index `2 + 2k`
(`P_k = P₂ ∘ u`). -/
theorem p1ncx_derivOpAt_reg (hδ : 0 < δ 0) {x : (qSecSc hu hA δ h0 hmono) 1}
    (hx : x ∈ (qSecSc hu hA δ h0 hmono).lvlSet (ball 0 (qRegRad jStd L hu hA)) 1)
    (hsm : x ∈ (qSecSc hu hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_qF_reg jStd L hu hA G δ h0 hmono) hx hsm) ∧
      scIndex (derivOpAt (isScSmooth_qF_reg jStd L hu hA G δ h0 hmono) hx hsm) = 2 + 2 * k := by
  have hZ := iok_isDiscSmooth_Z jC2 (isHoloProj_projK k)
  have hZa := iok_isAntiZ_Z jC2 (isHoloProj_projK k)
  set x₀ := (qSecSc hu hA δ h0 hmono).toBase 1 x
  have hx₀ : x₀ ∈ ball 0 (qRegRad jStd L hu hA) := hx
  have hb : x₀ ∈ ball 0 (qRad hu hA jStd L) :=
    ball_subset_ball (qRegRad_le_rad jStd L hu hA) hx₀
  have hsm0 : x₀ ∈ (qSecSc hu hA δ h0 hmono).smooth := hsm
  obtain ⟨ζ, hζ, hrep⟩ := S2DegLin.s2_smooth_rep hu hA δ h0 hmono x₀ hsm0
  have hη : ∀ z : S2, ContDiffOn ℝ ∞ (qC u z fun y => s2PsiInv (u y) (ζ y))
      (qUDom (E := E2) u z) := fun z => S2DegLin.contDiffOn_s2C_psi hu hζ z
  have hc₀ := S2DegLin.isContSection_psi hu hζ
  have hv : ‖x₀.1‖ < qRegRad jStd L hu hA := by
    rw [mem_ball_zero_iff] at hx₀; exact hx₀
  have hs := p1ncx_small_of_regRad L hu hA hc₀ hrep hv
  have hx' : x ∈ (qSecSc hu hA δ h0 hmono).lvlSet univ 1 := mem_univ _
  have e1 := ncLoc_derivOpAt (mapsTo_level_qF jStd L hu hA G δ h0 hmono)
    (contDiff_levelMap_qF jStd L hu hA G δ h0 hmono) isOpen_ball
    (isScSmooth_qF_reg jStd L hu hA G δ h0 hmono) (isScSmooth_qF jStd L hu hA G δ h0 hmono)
    hx hx' hsm
  have e2 := p1ncx_derivOpAt_qF jStd L hu hA G δ h0 hmono hx' hsm hb
  have e : derivOpAt (isScSmooth_qF_reg jStd L hu hA G δ h0 hmono) hx hsm =
      (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa).comp
          (p1ncxMIso L hu hA δ h0 hmono hη hs).toScOperator +
        (p1ncxEtaSc L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hrep).toScOperator := by
    refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
    rw [e1, e2]
    exact p1ncx_DFv_eq_add' L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hrep v
  obtain ⟨h1, h2⟩ := S2Deg.degCR_index hu hA G δ h0 hmono hk hZ hZa hδ
  obtain ⟨h3, h4⟩ := isScFredholm_comp_scIso h1 (p1ncxMIso L hu hA δ h0 hmono hη hs)
  rw [e]
  exact ⟨proposition_1_1_11_preprint h3 _,
    (proposition_1_1_11_index h3 _).trans (h4.trans h2)⟩

end Reg

/-! ## The first model of the nodal sphere -/

section Model

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hs0 : ∀ j, 1 ≤ A.s0 j)

/-- **`P1NCTQFred`**: at every smooth point of the ball of radius `qRegRad`, the linearization
of the section `qF` of the first model is sc-Fredholm, for `0 < δ 0`. -/
theorem p1ncx_qFred (hδ0 : 0 < δ 0) : P1NCTQFred hA δ h0 hmono hs0 := fun _ hx hs =>
  (p1ncx_derivOpAt_reg p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0)
    δ h0 hmono (k := 2) projK_two_id hδ0 hx hs).1

/-- The index of the linearization in `P1NCTQFred` is `6`. -/
theorem p1ncx_qFred_index (hδ0 : 0 < δ 0)
    {x : (S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono) 1}
    (hx : x ∈ (S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono).lvlSet
      (ball 0 (S2Q.qRegRad jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0))) 1)
    (hs : x ∈ (S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono).smoothLvl 1) :
    scIndex (derivOpAt ((p1nct_lacLvl_qF hA δ h0 hmono hs0).isScSmooth isOpen_ball) hx hs) =
      6 :=
  (p1ncx_derivOpAt_reg p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0)
    δ h0 hmono (k := 2) projK_two_id hδ0 hx hs).2

end Model

end GWMemoir

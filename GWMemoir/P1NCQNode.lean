import GWMemoir.P1NCQMain

/-!
# The remainder of the model at the node raises the level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for the operator `D' = p1ncoD` along the centre `u₀` of a ghost-bubble chart and the
model `T₂ = D` (the linear Cauchy–Riemann operator of the constant map `e₂`) at the node
(`GWMemoir.P1NCRgOp`), `R₂ = Q₂ = χ₄ Γ⁻¹`.

For `η` along `u₀` the form `Δ = ½ (d + J₀ d j)(χ₄ Γ⁻¹ η) − χ₄ Γ⁻¹ p1ncoForm η` (`p1ncqDel`)
vanishes on the ghost sphere and near the points where `χ₄ = 1`, in particular on the necks.  On
the main sphere, read in the chart `ψ_z` of a disc with `g = χ₄ ∘ ψ_z⁻¹` and `T = Γ_{z → e₂}`,

  `Δ(T⁻¹-frame e_d) = ½ (Dg(e_d) c + Dg(J̃ e_d) J₀ c)`,  `c = χ₃ Γ⁻¹ η`

(`p1ncq_del_disc`): an operator of order zero in the blocks of `χ₃ Γ⁻¹ η`, with smooth
coefficients supported in `KP`.

## Main results

* `p1ncq_del_pt2`, `p1ncq_del_inr`, `p1ncq_del_far`, `p1ncq_del_one`: the form `Δ` in the chart
  at `e₂`, on the ghost sphere, away from the support of `χ₄`, and where `χ₄ = 1`;
* **`p1ncq_del_disc`**: the pointwise identity on a disc of the main sphere;
* **`p1ncq_raise2`**: the remainder `T₂ R₂ − Q₂ D'` raises the level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The cut-offs and the changes of frame -/

/-- On the support of `χ₄` the height is at least `21/25`. -/
lemma p1ncq_chi4_ht {y : twoSpheres.S} (hy : y ∈ tsupport p1ncsChi4) : 21 / 25 ≤ p1ndHt y :=
  closure_minimal (s := Function.support p1ncsChi4) (t := {x | 21 / 25 ≤ p1ndHt x})
    (fun x hx => (p1ncsCut_pos (by norm_num) hx).le)
    (isClosed_le continuous_const contMDiff_p1ndHt.continuous) hy

/-- `χ₃ = 1` on the support of `χ₄`. -/
lemma p1ncq_chi3_one {y : twoSpheres.S} (hy : y ∈ tsupport p1ncsChi4) : p1ncsChi3 y = 1 :=
  p1ncsCut_one (by norm_num) (by have := p1ncq_chi4_ht hy; linarith)

/-- The support of `χ₄` on the main sphere lies in the chart at `e₂`. -/
lemma p1ncq_chi4_src {y : S2} (hy : (Sum.inl y : twoSpheres.S) ∈ tsupport p1ncsChi4) :
    y ∈ (φp).source :=
  (p1ncs_phi_lt (by have := p1ncq_chi4_ht hy; linarith)).1

/-- `χ₄ = 1` near the points of height `> 43/50`. -/
lemma p1ncq_chi4_one {y : twoSpheres.S} (hy : 43 / 50 < p1ndHt y) :
    ∀ᶠ y' in 𝓝 y, p1ncsChi4 y' = 1 := by
  have ho : IsOpen {y' : S22 | (43 / 50 : ℝ) < p1ndHt y'} :=
    isOpen_lt continuous_const contMDiff_p1ndHt.continuous
  filter_upwards [ho.mem_nhds hy] with y' hy'
  exact p1ncsCut_one (by norm_num) (le_of_lt hy')

lemma p1ncq_chi4_inr (y : S2) : p1ncsChi4 (Sum.inr y : twoSpheres.S) = 1 :=
  p1ncsCut_inr (by norm_num) (by norm_num) y

/-- `χ₄` on the main sphere. -/
def p1ncqG : S2 → ℝ := fun q => p1ncsChi4 (Sum.inl q)

lemma p1ncqG_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1ncqG := p1ncsChi4_smooth.comp ContMDiff.inl

/-- `χ₄ ξ` for a section `ξ` of the main sphere. -/
def p1ncqSec (ξ : Section E2 sphere3) : Section E2 sphere3 := fun q => p1ncqG q • ξ q

lemma p1ncq_tcc_comp {z y : S2} (hz : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (hp : y ∈ (φp).source)
    (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (tangentCoordChange 𝓘(ℝ, E2) z y y w) =
      tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) y w :=
  tangentCoordChange_comp ⟨⟨hz, mem_extChartAt_source y⟩, hp⟩

lemma p1ncq_tcc_comp' {z y : S2} (hz : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hp : y ∈ (φp).source) (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) y (tangentCoordChange 𝓘(ℝ, E2) y z y w) =
      tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w :=
  tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hz⟩, hp⟩

/-- `Γ_{z → e₂}` carries `J̃` read in the chart at `z` to `J₀`. -/
lemma p1ncq_tcc_J {z y : S2} (hz : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (hp : y ∈ (φp).source)
    (u : E2) :
    tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) y (s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) u) =
      p1ncJ0 (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) y u) := by
  have h1 := p1k_tcc_j hz (tangentCoordChange 𝓘(ℝ, E2) z y y u)
  rw [s2_tcc_inv' z y hz] at h1
  rw [← h1, p1ncq_tcc_comp' hz hp, p1k_tcc_j hp, p1ncJ0_eq, p1ncq_tcc_comp hz hp]

/-! ## 2. The form `Δ` -/

/-- `½ (d + J₀ d j)` of a section `ζ` along `e₂`, at a point of the main sphere in the chart at
`e₂` near which `ζ` is the reading of `ξ'`, is `½ p1ncoTwS ξ'` read at `e₂`. -/
lemma p1ncq_projF_chart {ζ : Section E2 twoSpheres} {ξ' : Section E2 sphere3} {y : S2}
    (hsrc : y ∈ (φp).source) (hev : (ζ ∘ Sum.inl) =ᶠ[𝓝 y] s2C (pt 2) ξ' ∘ φp) (w : E2) :
    projF p1ncJ0 (dForm ζ) (Sum.inl y) w =
      ((1 / 2 : ℝ) • p1ncoTwS ξ' (pt 2) y) (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) := by
  set L := fderiv ℝ (s2C (pt 2) ξ') (φp y) with hL
  have hM : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (Sum.inl y : twoSpheres.S) =
      L.comp (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y) := by
    erw [mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M' := S2) ζ y]
    exact p1nco_mfderiv_chart hsrc hev
  have hM' : ∀ w, dForm ζ (Sum.inl y : twoSpheres.S) w =
      L (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) := by
    intro w
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (Sum.inl y : twoSpheres.S) w = _
    rw [hM]
    rfl
  change (1 / 2 : ℝ) • (dForm ζ (Sum.inl y : twoSpheres.S) w +
    p1ncJ0 (dForm ζ (Sum.inl y : twoSpheres.S) (jStdMap y w))) = _
  rw [hM', hM', p1k_tcc_j hsrc, p1ncJ0_eq]
  unfold p1ncoTwS
  rw [p1ncJ0_eq]
  rfl

/-- **The form `Δ = ½ (d + J₀ d j)(χ₄ Γ⁻¹ η) − χ₄ Γ⁻¹ p1ncoForm η`** along the constant map `e₂`. -/
def p1ncqDel (η : Section E2 twoSpheres) : Form E2 twoSpheres :=
  projF p1ncJ0 (dForm (p1ndDown p1ncsChi4 η)) - p1ncgDown p1ncsChi4 (p1ncoForm η)

lemma p1ncqDel_apply (η : Section E2 twoSpheres) (y : twoSpheres.S) (w : E2) :
    p1ncqDel η y w = projF p1ncJ0 (dForm (p1ndDown p1ncsChi4 η)) y w -
      p1ncsChi4 y • tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2) (p1NFold y)
        (p1ncoForm η y w) := rfl

/-- **`Δ` in the chart at `e₂`**: `Δ = ½ (p1ncoTwS (g ξ) − g p1ncoTwS ξ)` read at `e₂`,
`g = χ₄`, `ξ = η` on the main sphere. -/
theorem p1ncq_del_pt2 (η : Section E2 twoSpheres) {y : S2} (hp : y ∈ (φp).source) (w : E2) :
    p1ncqDel η (Sum.inl y : twoSpheres.S) w =
      ((1 / 2 : ℝ) • (p1ncoTwS (p1ncqSec (p1ncMain η)) (pt 2) y -
        p1ncqG y • p1ncoTwS (p1ncMain η) (pt 2) y))
        (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) := by
  have hev : (p1ndDown p1ncsChi4 η ∘ Sum.inl) =ᶠ[𝓝 y]
      s2C (pt 2) (p1ncqSec (p1ncMain η)) ∘ φp := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hp]
      with y' h2
    change p1ncsChi4 (Sum.inl y') • tangentCoordChange 𝓘(ℝ, E2) y' (pt 2 : S2) y'
      (η (Sum.inl y')) = s2C (pt 2) (p1ncqSec (p1ncMain η)) (φp y')
    simp only [s2C]
    rw [(φp).left_inv h2]
    exact ((tangentCoordChange 𝓘(ℝ, E2) y' (pt 2 : S2) y').map_smul (p1ncqG y')
      (η (Sum.inl y'))).symm
  have hch := p1ncoTwS_change (p1ncMain η) (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y) hp
  have h2 : tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (p1ncoTwS (p1ncMain η) y y w) =
      p1ncoTwS (p1ncMain η) (pt 2) y (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) :=
    (congrArg (fun S : E2 →L[ℝ] E2 => S w) hch).symm
  refine (p1ncqDel_apply η _ w).trans ?_
  rw [p1ncq_projF_chart hp hev, p1ncoForm_inl]
  change _ - p1ncqG y • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y
    (((1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) y y) w) = _
  simp only [smul_apply, map_smul, sub_apply, h2, smul_sub]
  rw [smul_comm (p1ncqG y)]

/-- **`Δ` vanishes on the ghost sphere.** -/
lemma p1ncq_projF_congr {ξ₁ ξ₂ : Form E2 twoSpheres} {y : twoSpheres.S} (h : ξ₁ y = ξ₂ y)
    (J₀ : E2 →L[ℝ] E2) : projF J₀ ξ₁ y = projF J₀ ξ₂ y := by
  ext1 w
  rw [p1nco_projF_apply, p1nco_projF_apply, h]

theorem p1ncq_del_inr (η : Section E2 twoSpheres) (y : S2) :
    p1ncqDel η (Sum.inr y : twoSpheres.S) = 0 := by
  have hev : p1ndDown p1ncsChi4 η =ᶠ[𝓝 (Sum.inr y : twoSpheres.S)] η := by
    have ho : IsOpen (range (Sum.inr : S2 → S22)) := isOpen_range_inr
    filter_upwards [ho.mem_nhds ⟨y, rfl⟩] with x hx
    obtain ⟨y', rfl⟩ := hx
    change p1ncsChi4 (Sum.inr y' : twoSpheres.S) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
      (pt 2) (pt 2) (η (Sum.inr y')) = η (Sum.inr y')
    rw [p1ncq_chi4_inr, one_smul]
    exact tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source (pt 2 : S2))
  have hd : dForm (p1ndDown p1ncsChi4 η) (Sum.inr y : twoSpheres.S) =
      dForm η (Sum.inr y : twoSpheres.S) := hev.mfderiv_eq
  ext1 w
  refine (p1ncqDel_apply η _ w).trans ?_
  change projF p1ncJ0 (dForm (p1ndDown p1ncsChi4 η)) (Sum.inr y : twoSpheres.S) w -
    p1ncsChi4 (Sum.inr y : twoSpheres.S) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2)
      (projF p1ncJ0 (dForm η) (Sum.inr y : twoSpheres.S) w) = 0
  rw [p1ncq_chi4_inr, one_smul, tangentCoordChange_self (mem_extChartAt_source _)]
  exact sub_eq_zero.2 (congrArg (fun S : E2 →L[ℝ] E2 => S w) (p1ncq_projF_congr hd p1ncJ0))

/-- Eventual statements near `y` read near `ψ_z(y)` in the chart. -/
lemma p1ncq_read_ev {z y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) {P : S2 → Prop}
    (h : ∀ᶠ y' in 𝓝 y, P y') :
    ∀ᶠ x in 𝓝 (extChartAt 𝓘(ℝ, E2) z y), P ((extChartAt 𝓘(ℝ, E2) z).symm x) := by
  have hc := (contMDiff_extChartAt_symm sphere3_chartsOnto z).continuous.continuousAt
    (x := extChartAt 𝓘(ℝ, E2) z y)
  have e : 𝓝 ((extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z y)) = 𝓝 y :=
    congrArg 𝓝 ((extChartAt 𝓘(ℝ, E2) z).left_inv hy)
  exact (hc.tendsto.mono_right (le_of_eq e)).eventually h

/-- **`Δ` vanishes away from the support of `χ₄`.** -/
theorem p1ncq_del_far (η : Section E2 twoSpheres) {y : twoSpheres.S}
    (hy : y ∉ tsupport p1ncsChi4) : p1ncqDel η y = 0 := by
  have h0 : p1ncsChi4 =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
  have hev : p1ndDown p1ncsChi4 η =ᶠ[𝓝 y] fun _ => (0 : E2) := by
    filter_upwards [h0] with y' h
    change p1ncsChi4 y' • _ = 0
    rw [h, Pi.zero_apply, zero_smul]
  have hd : dForm (p1ndDown p1ncsChi4 η) y = (0 : Form E2 twoSpheres) y := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ndDown p1ncsChi4 η) y = 0
    rw [hev.mfderiv_eq, mfderiv_const]
    rfl
  ext1 w
  refine (p1ncqDel_apply η y w).trans ?_
  rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, sub_zero,
    congrArg (fun S : E2 →L[ℝ] E2 => S w) (p1ncq_projF_congr hd p1ncJ0), p1nco_projF_apply]
  simp

/-- **`Δ` vanishes near the points where `χ₄ = 1`.** -/
theorem p1ncq_del_one (η : Section E2 twoSpheres) {y : twoSpheres.S}
    (h : ∀ᶠ y' in 𝓝 y, p1ncsChi4 y' = 1) : p1ncqDel η y = 0 := by
  rcases y with y | y
  · have hs : (Sum.inl y : twoSpheres.S) ∈ tsupport p1ncsChi4 :=
      subset_tsupport _ (Function.mem_support.2 fun h0 => one_ne_zero (h.self_of_nhds.symm.trans h0))
    have hp := p1ncq_chi4_src hs
    have hg : ∀ᶠ y' in 𝓝 y, p1ncqG y' = 1 :=
      (continuous_inl.continuousAt (x := y)).eventually h
    have hev : s2C (pt 2) (p1ncqSec (p1ncMain η)) =ᶠ[𝓝 (φp y)] s2C (pt 2) (p1ncMain η) := by
      filter_upwards [p1ncq_read_ev hp hg] with x hx
      have e := congrFun (p1ncq_s2C_smul p1ncqG (p1ncMain η) (pt 2)) x
      refine e.trans ?_
      rw [Function.comp_apply, hx, one_smul]
    have hT : p1ncoTwS (p1ncqSec (p1ncMain η)) (pt 2) y = p1ncoTwS (p1ncMain η) (pt 2) y := by
      unfold p1ncoTwS
      rw [hev.fderiv_eq]
    ext1 w
    refine (p1ncq_del_pt2 η hp w).trans ?_
    rw [hT, show p1ncqG y = 1 from hg.self_of_nhds, one_smul, sub_self, smul_zero]
    rfl
  · exact p1ncq_del_inr η y

/-- **`Δ` on a disc of the main sphere**: read in the chart `ψ_z` at `x = ψ_z(y) = P p`, where
the reading of `η` is differentiable, `Δ(Γ_{z → y} e_d) = ½ (Dg(e_d) c + Dg(J̃ e_d) J₀ c)`,
`g = χ₄ ∘ ψ_z⁻¹`, `c = χ₃ Γ⁻¹ η`. -/
theorem p1ncq_del_disc (η : Section E2 twoSpheres) {z y : S2}
    (hz : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (P : ℝ × ℝ → E2) (p : ℝ × ℝ)
    (hx : extChartAt 𝓘(ℝ, E2) z y = P p)
    (hdiff : DifferentiableAt ℝ (s2C z (p1ncMain η)) (P p)) (d : Fin 2) :
    p1ncqDel η (Sum.inl y : twoSpheres.S)
        (tangentCoordChange 𝓘(ℝ, E2) z y y (EuclideanSpace.single d 1)) =
      p1ncqM (p1ncqG ∘ (extChartAt 𝓘(ℝ, E2) z).symm) P (s2J jStd z) (fun _ => p1ncJ0) d p
        (p1ndDown p1ncsChi3 η (Sum.inl y : twoSpheres.S)) := by
  rw [p1ncqM_apply, ← hx]
  rw [← hx] at hdiff
  by_cases hs : (Sum.inl y : twoSpheres.S) ∈ tsupport p1ncsChi4
  · have hp := p1ncq_chi4_src hs
    have h3 := p1ncq_chi3_one hs
    set T := tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) y with hT
    set e := EuclideanSpace.single d (1 : ℝ) with he
    have c1 := congrArg (fun S : E2 →L[ℝ] E2 => S e)
      (p1ncoTwS_change (p1ncqSec (p1ncMain η)) hz hp)
    have c2 := congrArg (fun S : E2 →L[ℝ] E2 => S e) (p1ncoTwS_change (p1ncMain η) hz hp)
    simp only [ContinuousLinearMap.comp_apply] at c1 c2
    have L' : p1ncoTwS (p1ncqSec (p1ncMain η)) z y = _ :=
      p1ncq_twS_smul p1ncqG_smooth (p1ncMain η) hz hdiff
    have hc : p1ndDown p1ncsChi3 η (Sum.inl y : twoSpheres.S) =
        T (s2C z (p1ncMain η) (extChartAt 𝓘(ℝ, E2) z y)) := by
      change p1ncsChi3 (Sum.inl y : twoSpheres.S) • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y
        (η (Sum.inl y)) = _
      rw [h3, one_smul]
      simp only [s2C]
      rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hz, hT, p1ncq_tcc_comp' hz hp]
      rfl
    refine (p1ncq_del_pt2 η hp _).trans ?_
    rw [p1ncq_tcc_comp hz hp, ← hT]
    simp only [smul_apply, sub_apply]
    rw [c1, c2, L', hc]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, map_add, map_smul, p1ncq_tcc_J hz hp]
    module
  · have hg : ∀ᶠ y' in 𝓝 y, p1ncqG y' = 0 := by
      have h0 : p1ncsChi4 =ᶠ[𝓝 (Sum.inl y : twoSpheres.S)] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 hs
      exact (continuous_inl.continuousAt (x := y)).eventually h0
    have hD : fderiv ℝ (p1ncqG ∘ (extChartAt 𝓘(ℝ, E2) z).symm) (extChartAt 𝓘(ℝ, E2) z y) = 0 := by
      have hev : (p1ncqG ∘ (extChartAt 𝓘(ℝ, E2) z).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) z y)]
          fun _ => (0 : ℝ) := p1ncq_read_ev hz hg
      rw [hev.fderiv_eq]
      simp
    rw [p1ncq_del_far η hs, hD]
    simp

/-! ## 3. The blocks -/

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {X : NodalSurface mX} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- `p1ncq_fibre_raise` with neck blocks vanishing almost everywhere. -/
lemma p1ncq_fibre_raise' (m : ℕ) (w : (fibreBlocks A δ h0 hmono) 0)
    (hn : ∀ jk, (H.val (w.2 jk) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0)
    (hd : ∀ o, ∃ y : H (2 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (w.1 o)) :
    w ∈ range ((fibreBlocks A δ h0 hmono).toBase (m + 1)) :=
  p1ncq_fibre_raise m w (funext fun jk => valCLM_injective (m := 2)
    (hδ := Neck.δ_nonneg δ h0 hmono 0) (Lp.ext ((hn jk).trans
      (val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)).symm))) hd

lemma p1ncq_formDiscRep_sub (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E))
    (ξ₁ ξ₂ : Form E X) (p : ℝ × ℝ) :
    formDiscRep A i d k (ξ₁ - ξ₂) p = formDiscRep A i d k ξ₁ p - formDiscRep A i d k ξ₂ p := by
  simp only [formDiscRep, formAt, Pi.sub_apply, ContinuousLinearMap.comp_apply, sub_apply,
    map_sub, mul_sub]

lemma p1ncq_formNeckRep_sub (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (ξ₁ ξ₂ : Form E X)
    (p : ℝ × ℝ) :
    formNeckRep A j k (ξ₁ - ξ₂) p = formNeckRep A j k ξ₁ p - formNeckRep A j k ξ₂ p := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ ξ₂, formNeckRep_add, formNeckRep_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A form vanishing on a disc has the disc representatives `0`. -/
lemma p1ncq_formDiscRep_zero (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E))
    {ξ : Form E X} (h : ∀ p, ξ (X.discPt (A.center i) (A.ε i) p) = 0) :
    formDiscRep A i d k ξ = 0 := by
  funext p
  simp [formDiscRep, formAt, h p]

/-- A form vanishing on the neck `j` has the neck representatives `0`. -/
lemma p1ncq_formNeckRep_zero (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) {ξ : Form E X}
    (h : ∀ p : ℝ × ℝ, A.s0 j < p.1 → ξ (X.polar (A.hol j) p) = 0) :
    formNeckRep A j k ξ = 0 := by
  funext p
  by_cases hp : 0 < p.1 - A.s0 j
  · change Real.smoothTransition (p.1 - A.s0 j) * crd k (X.formInPolar u ξ (A.hol j) (A.node j) p) = 0
    unfold NodalSurface.formInPolar
    have hz : ξ (X.polar (A.hol j) p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) p (1, 0)) =
        0 := by
      rw [h p (by linarith)]; rfl
    rw [hz, map_zero, map_zero, mul_zero]
  · change Real.smoothTransition (p.1 - A.s0 j) * _ = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- **A difference `T − S` equal a.e. to `∑_l a_l w_l` raises the level.** -/
lemma p1ncq_sub_lift2 {ι : Type} [Fintype ι] (m : ℕ) (a : ι → ℝ × ℝ → ℝ)
    (ha : ∀ l, ContDiff ℝ ∞ (a l)) (hs : ∀ l, tsupport (a l) ⊆ KP)
    (w : ι → H (3 + m) (Neck.δ_nonneg δ h0 hmono m)) (T S : H 2 (Neck.δ_nonneg δ h0 hmono 0))
    (fT fS : ℝ × ℝ → ℝ) (g : ι → ℝ × ℝ → ℝ)
    (hT : (H.val T : ℝ × ℝ → ℝ) =ᵐ[cyl] fT) (hS : (H.val S : ℝ × ℝ → ℝ) =ᵐ[cyl] fS)
    (hw : ∀ l, (H.val (w l) : ℝ × ℝ → ℝ) =ᵐ[cyl] g l)
    (hpt : ∀ᵐ p ∂cyl, fT p - fS p = ∑ l, a l p * g l p) :
    ∃ y : H (2 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (T - S) := by
  refine p1ncq_block_lift (h0 := h0) (hmono := hmono) m a ha hs w (T - S) ?_
  filter_upwards [val_sub_ae T S, hT, hS, ae_all_iff.2 hw, hpt] with p h1 h2 h3 h4 h5
  rw [h1, h2, h3, h5]
  exact Finset.sum_congr rfl fun l _ => by rw [h4 l]

/-- **A difference `T − S` equal to `0` a.e. raises the level.** -/
lemma p1ncq_sub_zero2 (m : ℕ) (T S : H 2 (Neck.δ_nonneg δ h0 hmono 0)) (fT fS : ℝ × ℝ → ℝ)
    (hT : (H.val T : ℝ × ℝ → ℝ) =ᵐ[cyl] fT) (hS : (H.val S : ℝ × ℝ → ℝ) =ᵐ[cyl] fS)
    (hpt : ∀ᵐ p ∂cyl, fT p - fS p = 0) :
    ∃ y : H (2 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (T - S) := by
  refine p1ncq_block_zero (h0 := h0) (hmono := hmono) m (T - S) ?_
  filter_upwards [val_sub_ae T S, hT, hS, hpt] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4]; rfl

/-- `T − S` vanishes a.e. when its two representatives agree. -/
lemma p1ncq_ae_zero {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (T S : H k hd) (fT fS : ℝ × ℝ → ℝ)
    (hT : (H.val T : ℝ × ℝ → ℝ) =ᵐ[cyl] fT) (hS : (H.val S : ℝ × ℝ → ℝ) =ᵐ[cyl] fS)
    (hpt : ∀ p, fT p - fS p = 0) : (H.val (T - S) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 := by
  filter_upwards [val_sub_ae T S, hT, hS] with p h1 h2 h3
  rw [h1, h2, h3, hpt]; rfl

end Gen

/-- The coefficients of the remainder at the node on a disc of the main sphere are smooth with
support in `KP`. -/
lemma p1ncq_coef_node (z : S2) (ε : ℝ) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    (∀ l, ContDiff ℝ ∞ (p1ncqCoef (p1ncqG ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
      (sphere3.place z ε) (s2J jStd z) (fun _ => p1ncJ0) d k l)) ∧
    ∀ l, tsupport (p1ncqCoef (p1ncqG ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
      (sphere3.place z ε) (s2J jStd z) (fun _ => p1ncJ0) d k l) ⊆ KP :=
  ⟨fun l => contDiff_p1ncqCoef (p1ncq_contDiff_read p1ncqG_smooth z)
    (contDiff_place (X := sphere3) z ε) (contDiff_s2J jStd z) contDiff_const d k l,
   fun l => tsupport_p1ncqCoef d k l⟩

/-- `formAt` along the constant map `e₂` on the main sphere. -/
lemma p1ncq_formAt_inl (ξ : Form E2 twoSpheres) (z y : S2) (w : E2) :
    formAt (fun _ => (pt 2 : S2)) (Sum.inl z : twoSpheres.S) ξ (Sum.inl y) w =
      ξ (Sum.inl y) (tangentCoordChange 𝓘(ℝ, E2) z y y w) := by
  have e1 : tangentCoordChange 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y) (Sum.inl y) =
      tangentCoordChange 𝓘(ℝ, E2) z y y :=
    tangentCoordChange_inl (I := 𝓘(ℝ, E2)) (M' := S2) z y y
  change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
    (ξ (Sum.inl y) (tangentCoordChange 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y) (Sum.inl y) w)) = _
  rw [e1, tangentCoordChange_self (mem_extChartAt_source _)]

/-- **The pointwise identity at the node, in the blocks**, on a disc of `A` with centre `z` on
the main sphere. -/
theorem p1ncq_node_blk (η : Section E2 twoSpheres) {z : S2} {c : twoSpheres.S}
    (hc : c = Sum.inl z) (ε : ℝ) (p : ℝ × ℝ)
    (hdiff : DifferentiableAt ℝ (p1nckC c η) (twoSpheres.place c ε p)) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    discCut p * crd k (formAt (fun _ => (pt 2 : S2)) c (p1ncqDel η) (twoSpheres.discPt c ε p)
        (EuclideanSpace.single d 1)) =
      ∑ l, p1ncqCoef (p1ncqG ∘ (extChartAt 𝓘(ℝ, E2) z).symm) (sphere3.place z ε)
          (s2J jStd z) (fun _ => p1ncJ0) d k l p *
        (discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
          (p1ndDown p1ncsChi3 η (twoSpheres.discPt c ε p)))) := by
  subst hc
  rw [p1nckC_inl, p1nck_place_inl] at hdiff
  have hys := discPt_mem_source sphere3_chartsOnto z ε p
  have key := p1ncq_del_disc η hys (sphere3.place z ε) p
    (extChartAt_discPt sphere3_chartsOnto z ε p) hdiff d
  have hF : formAt (fun _ => (pt 2 : S2)) (Sum.inl z) (p1ncqDel η)
      (twoSpheres.discPt (Sum.inl z) ε p) (EuclideanSpace.single d 1) =
      p1ncqM (p1ncqG ∘ (extChartAt 𝓘(ℝ, E2) z).symm) (sphere3.place z ε) (s2J jStd z)
        (fun _ => p1ncJ0) d p (p1ndDown p1ncsChi3 η (twoSpheres.discPt (Sum.inl z) ε p)) := by
    rw [discPt_inl_two]
    exact (p1ncq_formAt_inl (p1ncqDel η) z _ _).trans key
  have hT : tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
      (p1ndDown p1ncsChi3 η (twoSpheres.discPt (Sum.inl z) ε p)) =
      p1ndDown p1ncsChi3 η (twoSpheres.discPt (Sum.inl z) ε p) :=
    tangentCoordChange_self (mem_extChartAt_source _)
  rw [hF, hT, p1ncq_coef_sum]

/-! ## 4. The remainder at the node -/

section Raise

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (G : GlueDataN A) (hG : GlueCharts A)
  (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DU" => p1ncoD N hA δ h0 hmono hD hG hδ hδ0

lemma p1ncqDel_eq (η : Section E2 twoSpheres) :
    p1ncqDel η = projF (jStd.J (pt 2 : S2)) (dForm (p1ndDown p1ncsChi4 η)) -
      p1ncgDown p1ncsChi4 (p1ncoForm η) := by
  unfold p1ncqDel
  rw [p1ncs_J0]

/-- The pointwise identity of the remainder at the node on a disc of `A` centred on the main
sphere. -/
lemma p1ncq_node_ae {x : (EU) 0} {η : Section E2 twoSpheres} (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x.1) (i : Fin A.nd)
    {z : S2} (hci : A.center i = Sum.inl z) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    ∀ᵐ p ∂cyl, formDiscRep A i d k (projF (jStd.J (pt 2 : S2)) (dForm (p1ndDown p1ncsChi4 η))) p -
        formDiscRep A i d k (p1ncgDown p1ncsChi4 (p1ncoForm η)) p =
      ∑ l, p1ncqCoef (p1ncqG ∘ (extChartAt 𝓘(ℝ, E2) z).symm) (sphere3.place z (A.ε i))
          (s2J jStd z) (fun _ => p1ncJ0) d k l p * discRep A i l (p1ndDown p1ncsChi3 η) p := by
  filter_upwards [ae_disc_or_ext] with p hp
  rw [← p1ncq_formDiscRep_sub, ← p1ncqDel_eq]
  rcases hp.2 with hpD | hpE
  · have hdiff := (p1nckC_hasFDerivAt hA i η fun k =>
      p1nck_differentiableAt_cU hA δ h0 hmono hc hr i k hpD).1
    exact p1ncq_node_blk η hci (A.ε i) p hdiff d k
  · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
    simp [formDiscRep, discRep, h0']

include hδ0 in
/-- **The remainder of the model at the node raises the level**:
`D(χ₄ Γ⁻¹ η) − χ₄ Γ⁻¹ D' η` maps level `m` to level `m + 1`. -/
theorem p1ncq_raise2 :
    P1NCRRaise (p1ncrSub ((DD).comp (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0))
      ((p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0).comp (DU))) := by
  rintro m _ ⟨x', rfl⟩
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD ((EU).toBase m x')
  set x := (EU).toBase m x' with hx
  set η := p1NEta hA δ h0 hmono hD x with hη
  have h4c := p1ncrChi4_cut hA hs0
  have h3c := p1ncsChi3_cut hA hs0
  have hR4 := p1ndDown_isRep h4c hA δ h0 hmono p1ncsChi4_smooth hr
  have hcont : IsContSection (fun _ : twoSpheres.S => (pt 2 : S2)) (p1ndDown p1ncsChi4 η) :=
    isContSection_of_const (q := (pt 2 : S2)) (fun _ => rfl)
      (p1ndDown_cont p1ncsChi4_smooth.continuous h4c hc)
  have hV1 := isFormRep_linOpN twoSpheres_chartsOnto (neckSmooth_of_isStdNeck hA) G hcont hR4
    (jStd.J (pt 2 : S2))
  have hV2 := p1ncgDown_isFormRep h4c hA δ h0 hmono p1ncsChi4_smooth
    (p1ncoForm_isFormRep N hA δ h0 hmono hc hr)
  have e1 : ((DD) 0 (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x)).1 =
      linOpN twoSpheres_chartsOnto G δ h0 hmono (jStd.J (pt 2 : S2))
        (p1ndThDown h4c δ h0 hmono p1ncsChi4_smooth 0 x.1) := by
    rw [crScN_lvl]
    change linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 (jStd.J (pt 2 : S2)) _ = _
    rw [linOpNL_zero]
    congr 1
    exact p1ncsDn_coe hA δ h0 hmono hD G hG hδ hδ0 h4c p1ncsChi4_smooth x
  have e2 : ((p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0) 0 ((DU) 0 x)).1 =
      p1ncgThDown h4c δ h0 hmono p1ncsChi4_smooth 0 (p1nclOp N hA δ h0 hmono 0 x.1) :=
    p1ncsDnF_coe hA δ h0 hmono G hG hδ hδ0 h4c p1ncsChi4_smooth ((DU) 0 x)
  refine (mem_range_toBase_ofSubspace (fibreBlocks A δ h0 hmono)
    (formsDense_twoSpheres jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
    (m + 1) _).2 ?_
  have ev : (p1ncrSub ((DD).comp (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0))
      ((p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0).comp (DU)) 0 x).1 =
      linOpN twoSpheres_chartsOnto G δ h0 hmono (jStd.J (pt 2 : S2))
        (p1ndThDown h4c δ h0 hmono p1ncsChi4_smooth 0 x.1) -
      p1ncgThDown h4c δ h0 hmono p1ncsChi4_smooth 0 (p1nclOp N hA δ h0 hmono 0 x.1) := by
    change ((DD) 0 (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x)).1 -
      ((p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0) 0 ((DU) 0 x)).1 = _
    rw [e1, e2]
  rw [ev]
  set V1 := linOpN twoSpheres_chartsOnto G δ h0 hmono (jStd.J (pt 2 : S2))
    (p1ndThDown h4c δ h0 hmono p1ncsChi4_smooth 0 x.1) with hV1def
  set V2 := p1ncgThDown h4c δ h0 hmono p1ncsChi4_smooth 0 (p1nclOp N hA δ h0 hmono 0 x.1)
    with hV2def
  refine p1ncq_fibre_raise' m _ (fun jk => ?_) fun o => ?_
  · obtain ⟨j, k⟩ := jk
    have hz : formNeckRep A j k (p1ncqDel η) = 0 :=
      p1ncq_formNeckRep_zero j k fun p hp => p1ncq_del_one η (p1ncq_chi4_one (by
        have := p1ncs_neck_ht hA hs0 j p hp.le; linarith))
    change (H.val (V1.2 (j, k) - V2.2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0
    have hpt : ∀ p, formNeckRep A j k (projF (jStd.J (pt 2 : S2))
        (dForm (p1ndDown p1ncsChi4 η))) p -
        formNeckRep A j k (p1ncgDown p1ncsChi4 (p1ncoForm η)) p = 0 := fun p => by
      refine (p1ncq_formNeckRep_sub j k _ _ p).symm.trans ?_
      rw [← p1ncqDel_eq, hz]
      rfl
    set_option maxRecDepth 8000 in
    exact p1ncq_ae_zero _ _ _ _ (hV1.2 j k) (hV2.2 j k) hpt
  · obtain ⟨i, d, k⟩ := o
    change ∃ y : H (2 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (V1.1 (i, d, k) - V2.1 (i, d, k))
    have hcase : (∃ z, A.center i = Sum.inl z) ∨ ∃ z, A.center i = Sum.inr z := by
      rcases A.center i with z | z
      exacts [Or.inl ⟨z, rfl⟩, Or.inr ⟨z, rfl⟩]
    rcases hcase with ⟨z, hci⟩ | ⟨z, hci⟩
    · have hw : ∀ l, (H.val ((p1ndThDown h3c δ h0 hmono p1ncsChi3_smooth m x'.1).1 (i, l)) :
          ℝ × ℝ → ℝ) =ᵐ[cyl] discRep A i l (p1ndDown p1ncsChi3 η) := fun l => by
        have e : H.val ((p1ndThDown h3c δ h0 hmono p1ncsChi3_smooth m x'.1).1 (i, l)) =
            H.val ((p1ndThDown h3c δ h0 hmono p1ncsChi3_smooth 0 x.1).1 (i, l)) := by
          rw [← val_blocks_toBase, toBase_p1ndThDown, hx, ScBanach.ofSubspace_toBase_coe]
        rw [e]
        exact (p1ndDown_isRep h3c hA δ h0 hmono p1ncsChi3_smooth hr).1 i l
      have hC := p1ncq_coef_node z (A.ε i) d k
      have hP := p1ncq_node_ae hA δ h0 hmono hD hc hr i hci d k
      set_option maxRecDepth 8000 in
      exact p1ncq_sub_lift2 (h0 := h0) (hmono := hmono) m _ hC.1 hC.2 _ _ _ _ _ _ (hV1.1 i d k) (hV2.1 i d k) hw hP
    · have hP : ∀ᵐ p ∂cyl,
          formDiscRep A i d k (projF (jStd.J (pt 2 : S2)) (dForm (p1ndDown p1ncsChi4 η))) p -
            formDiscRep A i d k (p1ncgDown p1ncsChi4 (p1ncoForm η)) p = 0 := by
        refine Eventually.of_forall fun p => ?_
        rw [← p1ncq_formDiscRep_sub, ← p1ncqDel_eq, p1ncq_formDiscRep_zero i d k fun p => by
          rw [hci, discPt_inr_two]; exact p1ncq_del_inr η _]
        rfl
      set_option maxRecDepth 8000 in
      exact p1ncq_sub_zero2 (h0 := h0) (hmono := hmono) m _ _ _ _ (hV1.1 i d k) (hV2.1 i d k) hP

end Raise

end GWMemoir

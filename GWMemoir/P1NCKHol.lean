import GWMemoir.P1KerHol
import GWMemoir.P1NCRKer

/-!
# Vector fields of `S²`: complex differentiability in a holomorphic chart, at a point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) for
genus `0`, three marked points, `Q = S²`, `J = jStd`.

A vector field `ξ` of `S²` is read in the holomorphic chart `σ_s` (`s = ±1`) as
`F_s = p1kF s ξ`, and in the chart `ψ_z = extChartAt z` as `c̃_z = s2C z ξ`.
`GWMemoir.p1k_differentiableAt_F` shows that `F_s` is complex differentiable when `ξ` is
locally holomorphic on all of `S²`.  This file gives the statement at one point, in both
directions.

## Main result

* **`p1nck_F_iff`**: for `y₀ = σ_s⁻¹(w₀)` in the domain of `ψ_z`, `F_s` is complex
  differentiable at `w₀` if and only if `c̃_z` is differentiable at `x = ψ_z(y₀)` with
  `D c̃_z(x) J̃ = J̃ D c̃_z(x)`, `J̃ = s2J jStd z x`.

With `χ = ψ_z ∘ σ_s⁻¹`, `ι : ℝ² → ℂ` complex linear for `J̃` and `m = (ι ∘ χ)'`, the two
readings are related by `ι(c̃_z(χ w)) = m(w) F_s(w)` near `w₀`, with `m` holomorphic without
zeros.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-- A left inverse of `ι_b` (`b² = 1`). -/
def p1nckRho (b : ℝ) : ℂ →L[ℝ] E2 :=
  Complex.reCLM.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (b • Complex.imCLM).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

lemma p1nckRho_iota {b : ℝ} (hb : b ^ 2 = 1) (v : E2) : p1nckRho b (p1kIota b v) = v := by
  have h1 : b * (b * v 1) = v 1 := by rw [← mul_assoc, ← sq, hb, one_mul]
  ext j
  fin_cases j
  · simp [p1nckRho, p1kIota_apply]
  · simp [p1nckRho, p1kIota_apply, h1]

/-- **The field in `σ_s` is complex differentiable at `w₀` if and only if its reading in a chart
of `S²` at `y₀ = σ_s⁻¹(w₀)` is differentiable there with a derivative commuting with the
reading of `jStd`.** -/
theorem p1nck_F_iff (η : Section E2 sphere3) (s : ℝ) (hs : s ^ 2 = 1) (w₀ : ℂ) (z : S2)
    (hy₀ : (holChart s hs).symm w₀ ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    DifferentiableAt ℂ (p1kF s hs η) w₀ ↔
      (DifferentiableAt ℝ (s2C z η) (extChartAt 𝓘(ℝ, E2) z ((holChart s hs).symm w₀)) ∧
        fderiv ℝ (s2C z η) (extChartAt 𝓘(ℝ, E2) z ((holChart s hs).symm w₀)) ∘L
            s2J jStd z (extChartAt 𝓘(ℝ, E2) z ((holChart s hs).symm w₀)) =
          s2J jStd z (extChartAt 𝓘(ℝ, E2) z ((holChart s hs).symm w₀)) ∘L
            fderiv ℝ (s2C z η) (extChartAt 𝓘(ℝ, E2) z ((holChart s hs).symm w₀))) := by
  set σ := holChart s hs
  set y₀ := σ.symm w₀
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set c := s2C z η
  obtain ⟨b, hb, hJ⟩ := S2DegLin.s2J_rot_const z
  set ι := p1kIota b
  set χ : ℂ → E2 := fun w => ψ (σ.symm w)
  have hσc : Continuous σ.symm := by
    have := σ.continuousOn_symm
    rw [show σ.target = univ from rfl] at this
    exact continuousOn_univ.1 this
  set N : Set ℂ := σ.symm ⁻¹' ψ.source
  have hNo : IsOpen N := (isOpen_extChartAt_source z).preimage hσc
  have hw₀ : w₀ ∈ N := hy₀
  -- the derivative of `χ`
  have hχ : ∀ w ∈ N, HasFDerivAt χ ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w)).comp
      (DtauS s hs w)) w := by
    intro w hw
    have h1 := s2_mdifferentiableAt_chart z (σ.symm w) hw
    have h2 := mdifferentiable_holChart_symm s hs w
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) χ w := h1.comp w h2
    have h4 := mfderiv_comp w h1 h2
    rw [s2_mfderiv_chart z _ hw] at h4
    have h5 := (mdifferentiableAt_iff_differentiableAt.1 h3).hasFDerivAt
    rw [← mfderiv_eq_fderiv] at h5
    change HasFDerivAt χ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (ψ ∘ σ.symm) w) w at h5
    rw [h4] at h5
    exact h5
  -- `Dχ` intertwines `i` and `J̃ = b R`
  have hχI : ∀ w ∈ N, ∀ v, ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w)).comp
      (DtauS s hs w)) (Complex.I * v) = (b • s2Rot) (((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z
        (σ.symm w)).comp (DtauS s hs w)) v) := by
    intro w hw v
    rw [ContinuousLinearMap.comp_apply, DtauS_I, p1k_tcc_j hw, hJ]
    rfl
  -- `ι ∘ χ` is holomorphic on `N`
  have hg1 : ∀ w ∈ N, DifferentiableAt ℂ (ι ∘ χ) w ∧
      ∀ v, fderiv ℝ (ι ∘ χ) w v = deriv (ι ∘ χ) w * v := by
    intro w hw
    have hd : HasFDerivAt (ι ∘ χ) (ι.comp ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z
        (σ.symm w)).comp (DtauS s hs w))) w := ι.hasFDerivAt.comp w (hχ w hw)
    refine p1k_cdiff_of_comm hd.differentiableAt fun v => ?_
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hχI w hw, p1kIota_rot hb]
    rfl
  -- `m = (ι ∘ χ)'` is holomorphic on `N` and does not vanish
  set m := deriv (ι ∘ χ)
  have hm : DifferentiableOn ℂ m N :=
    DifferentiableOn.deriv (fun w hw => (hg1 w hw).1.differentiableWithinAt) hNo
  have hm0 : ∀ w ∈ N, m w ≠ 0 := by
    intro w hw h0
    have e := (hg1 w hw).2 1
    rw [mul_one] at e
    have hd : HasFDerivAt (ι ∘ χ) (ι.comp ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z
        (σ.symm w)).comp (DtauS s hs w))) w := ι.hasFDerivAt.comp w (hχ w hw)
    rw [hd.fderiv] at e
    change ι (tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w) (DtauS s hs w 1)) = m w at e
    rw [h0, ← map_zero ι] at e
    have e2 := p1kIota_injective hb e
    have e3 := congrArg (tangentCoordChange 𝓘(ℝ, E2) z (σ.symm w) (σ.symm w)) e2
    rw [s2_tcc_inv z _ hw, map_zero] at e3
    have e4 := congrArg (DsigS s hs (σ.symm w)) e3
    rw [DsigS_DtauS, map_zero] at e4
    exact one_ne_zero e4
  -- `m F = ι (c ∘ χ)` on `N`
  have hF : ∀ w ∈ N, m w * p1kF s hs η w = (ι ∘ c ∘ χ) w := by
    intro w hw
    have e := (hg1 w hw).2 (p1kF s hs η w)
    have hd : HasFDerivAt (ι ∘ χ) (ι.comp ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z
        (σ.symm w)).comp (DtauS s hs w))) w := ι.hasFDerivAt.comp w (hχ w hw)
    rw [hd.fderiv] at e
    rw [← e]
    simp only [ContinuousLinearMap.comp_apply, p1kF, Function.comp_apply]
    rw [DtauS_DsigS]
    congr 1
    simp only [c, χ, s2C]
    rw [ψ.left_inv hw]
  have hmd : DifferentiableAt ℂ m w₀ := (hm w₀ hw₀).differentiableAt (hNo.mem_nhds hw₀)
  constructor
  · intro hFd
    have hev : (ι ∘ c ∘ χ) =ᶠ[𝓝 w₀] fun w => m w * p1kF s hs η w := by
      filter_upwards [hNo.mem_nhds hw₀] with w hw using (hF w hw).symm
    have hg2 : DifferentiableAt ℂ (ι ∘ c ∘ χ) w₀ := (hmd.mul hFd).congr_of_eventuallyEq hev
    -- `c ∘ χ` is differentiable at `w₀`
    have hcχ : DifferentiableAt ℝ (c ∘ χ) w₀ := by
      have e : c ∘ χ = p1nckRho b ∘ (ι ∘ c ∘ χ) := by
        funext w
        exact (p1nckRho_iota hb _).symm
      rw [e]
      exact (p1nckRho b).differentiableAt.comp w₀ (hg2.restrictScalars ℝ)
    -- `c = (c ∘ χ) ∘ σ ∘ ψ⁻¹` near `x`
    set κ : E2 → ℂ := fun x' => σ (ψ.symm x')
    have hy₀σ : y₀ ∈ σ.source := σ.map_target (mem_univ w₀)
    have hsx : ψ.symm (ψ y₀) = y₀ := ψ.left_inv hy₀
    have hκx : κ (ψ y₀) = w₀ := by
      change σ (ψ.symm (ψ y₀)) = w₀
      rw [hsx]
      exact σ.right_inv (mem_univ w₀)
    have hsymm := s2_mdifferentiableAt_symm z (ψ y₀)
    have hκ : DifferentiableAt ℝ κ (ψ y₀) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) σ (ψ.symm (ψ y₀)) := by
        rw [hsx]
        exact (contMDiffAt_holChart s hs hy₀σ).mdifferentiableAt (by simp)
      exact mdifferentiableAt_iff_differentiableAt.1 (h1.comp (ψ y₀) hsymm)
    have hevc : c =ᶠ[𝓝 (ψ y₀)] (c ∘ χ) ∘ κ := by
      have hpre : ψ.symm ⁻¹' σ.source ∈ 𝓝 (ψ y₀) :=
        hsymm.continuousAt.preimage_mem_nhds (σ.open_source.mem_nhds (by rw [hsx]; exact hy₀σ))
      filter_upwards [hpre] with x' hx'
      change c x' = c (ψ (σ.symm (σ (ψ.symm x'))))
      rw [σ.left_inv hx', ψ.right_inv (s2_mem_target z x')]
    have hdc : DifferentiableAt ℝ c (ψ y₀) :=
      ((hκx ▸ hcχ : DifferentiableAt ℝ (c ∘ χ) (κ (ψ y₀))).comp (ψ y₀) hκ).congr_of_eventuallyEq
        hevc
    refine ⟨hdc, ?_⟩
    -- the derivative commutes with `J̃`
    have hch : HasFDerivAt (ι ∘ c ∘ χ) (ι.comp ((fderiv ℝ c (ψ y₀)).comp
        ((tangentCoordChange 𝓘(ℝ, E2) y₀ z y₀).comp (DtauS s hs w₀)))) w₀ :=
      ι.hasFDerivAt.comp w₀ (hdc.hasFDerivAt.comp w₀ (hχ w₀ hw₀))
    have hI : ∀ v, fderiv ℝ (ι ∘ c ∘ χ) w₀ (Complex.I * v) =
        Complex.I * fderiv ℝ (ι ∘ c ∘ χ) w₀ v := by
      intro v
      rw [hg2.fderiv_restrictScalars ℝ]
      change fderiv ℂ (ι ∘ c ∘ χ) w₀ (Complex.I • v) = Complex.I • fderiv ℂ (ι ∘ c ∘ χ) w₀ v
      rw [map_smul]
    rw [hJ]
    ext1 u
    obtain ⟨v, rfl⟩ : ∃ v, ((tangentCoordChange 𝓘(ℝ, E2) y₀ z y₀).comp (DtauS s hs w₀)) v = u := by
      refine ⟨DsigS s hs y₀ (tangentCoordChange 𝓘(ℝ, E2) z y₀ y₀ u), ?_⟩
      rw [ContinuousLinearMap.comp_apply, DtauS_DsigS,
        tangentCoordChange_comp ⟨⟨hy₀, mem_extChartAt_source _⟩, hy₀⟩,
        tangentCoordChange_self hy₀]
    have h1 := hI v
    rw [hch.fderiv] at h1
    simp only [ContinuousLinearMap.comp_apply] at h1
    have h2 := hχI w₀ hw₀ v
    simp only [ContinuousLinearMap.comp_apply] at h2
    rw [h2, ← p1kIota_rot hb] at h1
    exact p1kIota_injective hb h1
  · rintro ⟨hd, hcomm⟩
    have hcχ : HasFDerivAt (c ∘ χ) ((fderiv ℝ c (χ w₀)).comp
        ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w₀) z (σ.symm w₀)).comp (DtauS s hs w₀))) w₀ :=
      hd.hasFDerivAt.comp w₀ (hχ w₀ hw₀)
    have hg2 : DifferentiableAt ℂ (ι ∘ c ∘ χ) w₀ := by
      have hd' : HasFDerivAt (ι ∘ c ∘ χ) (ι.comp ((fderiv ℝ c (χ w₀)).comp
          ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w₀) z (σ.symm w₀)).comp (DtauS s hs w₀)))) w₀ :=
        ι.hasFDerivAt.comp w₀ hcχ
      refine (p1k_cdiff_of_comm hd'.differentiableAt fun v => ?_).1
      simp only [hJ] at hcomm
      set u := ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w₀) z (σ.symm w₀)).comp (DtauS s hs w₀)) v
      have e : fderiv ℝ c (χ w₀) ((b • s2Rot) u) = (b • s2Rot) (fderiv ℝ c (χ w₀) u) :=
        congrArg (fun T => T u) hcomm
      rw [hd'.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hχI w₀ hw₀, e, p1kIota_rot hb]
      rfl
    have hev' : p1kF s hs η =ᶠ[𝓝 w₀] fun w => (ι ∘ c ∘ χ) w / m w := by
      filter_upwards [hNo.mem_nhds hw₀] with w hw
      rw [eq_div_iff (hm0 w hw), mul_comm]
      exact hF w hw
    exact (hg2.div hmd (hm0 w₀ hw₀)).congr_of_eventuallyEq hev'

end GWMemoir

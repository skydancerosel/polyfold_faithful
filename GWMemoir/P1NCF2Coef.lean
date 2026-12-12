import GWMemoir.S2QRegConf
import GWMemoir.P1KerCoef

/-!
# The derivative at `η = 0` of the section of the identity of `S²` for a local addition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (1) (p. 118) at `η = 0`, for `sphere3`, `Q = S²`, `J = jStd`, at the centre
`u = id` (`ncMU`), for an arbitrary local addition `L` of `S²`.

In the chart `ψ_z` of `S²` the section `f_u(η)` at `ψ_z⁻¹ x` is
`P(x, c̃ x) + Q(x, c̃ x)(Dc̃ x)` (`GWMemoir.S2Q.q_form_decomp`), `c̃` the reading of `η`.

* `p1ncf2_hasFDerivAt_qD1`: `∂_c D₁ qE (x, c) = 0` at `c = 0`, from `D₂ qE (x', 0) = 1` and the
  symmetry of the second derivative (any target `Q`);
* `p1ncf2_qD1_zero`: `D₁ qE (x, 0) = 1`;
* **`p1ncf2_hasFDerivAt_qPm`**, `p1ncf2_qPm_zero`: `∂_c P(x, 0) = 0` and `P(x, 0) = 0`;
* **`p1ncf2_hasDerivAt_qFu`**: if the reading `c̃` of `ξ` is differentiable at `x`, then
  `t ↦ f_u(t ξ)(ψ_z⁻¹ x)`, read in the chart `ψ_z`, has the derivative `½ (Dc̃ + J̃ Dc̃ J̃)(x)` at
  `t = 0`.

For the radial local addition the first three are `GWMemoir.p1k_hasFDerivAt_D1`,
`GWMemoir.p1k_hasFDerivAt_s2Pm`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

/-! ## 1. The base derivative of a local addition in a chart, along the zero section -/

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (L : LocalAddition E Q)

/-- **`D₁ qE (x, 0) = 1`.** -/
theorem p1ncf2_qD1_zero (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    qD1 L w (x, 0) = ContinuousLinearMap.id ℝ E := by
  have h1 : HasFDerivAt (qE L w ∘ fun x' : E => ((x', 0) : E × E)) (qD1 L w (x, 0)) x :=
    (differentiableAt_qE L w (zero_mem_qDom L w hx)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : E))
  have hev : (fun x' : E => x') =ᶠ[𝓝 x] fun x' : E => qE L w (x', 0) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) w).mem_nhds hx] with x' hx'
    exact (qE_zero L w hx').symm
  exact (h1.congr_of_eventuallyEq hev).unique (hasFDerivAt_id x)

/-- **`∂_c D₁ qE (x, c) = 0` at `c = 0`**: the base derivative of a local addition read in a
chart has vanishing fibre derivative along the zero section. -/
theorem p1ncf2_hasFDerivAt_qD1 (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    HasFDerivAt (fun c : E => qD1 L w (x, c)) (0 : E →L[ℝ] E →L[ℝ] E) 0 := by
  set f := qE L w
  have hcd : ContDiffAt ℝ ∞ f (x, 0) :=
    (contDiffOn_qE L w).contDiffAt ((S2Q.isOpen_qDom L w).mem_nhds (zero_mem_qDom L w hx))
  have hsym : IsSymmSndFDerivAt ℝ f (x, 0) := hcd.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) (x, 0) :=
    (hcd.fderiv_right (m := 1) (by
      change (((1 : ℕ∞) : ℕ∞ω) + 1) ≤ ((⊤ : ℕ∞) : ℕ∞ω); exact_mod_cast le_top)).differentiableAt
      one_ne_zero
  set D2 := fderiv ℝ (fderiv ℝ f) (x, 0)
  have hmix : ∀ h k : E, D2 (ContinuousLinearMap.inl ℝ E E k)
      (ContinuousLinearMap.inr ℝ E E h) = 0 := by
    intro h k
    have hΦ : HasFDerivAt (fun x' : E => fderiv ℝ f (x', 0))
        (D2.comp (ContinuousLinearMap.inl ℝ E E)) x :=
      hd2.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : E))
    have hψ := (ContinuousLinearMap.apply ℝ E (ContinuousLinearMap.inr ℝ E E h)).hasFDerivAt.comp
      x hΦ
    have hconst : (fun _ : E => h) =ᶠ[𝓝 x] (ContinuousLinearMap.apply ℝ E
        (ContinuousLinearMap.inr ℝ E E h)) ∘ fun x' : E => fderiv ℝ f (x', 0) := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) w).mem_nhds hx] with x' hx'
      change h = qD2 L w (x', 0) h
      rw [qD2_zero L w hx']; rfl
    have e := congrArg (fun T => T k)
      ((hψ.congr_of_eventuallyEq hconst).unique (hasFDerivAt_const h x))
    simpa using e
  have hD : HasFDerivAt (fun c : E => fderiv ℝ f (x, c))
      (D2.comp (ContinuousLinearMap.inr ℝ E E)) 0 :=
    hd2.hasFDerivAt.comp (0 : E) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (0 : E))
  have h1 := ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
    (ContinuousLinearMap.inl ℝ E E)).hasFDerivAt.comp (0 : E) hD
  have e : ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
      (ContinuousLinearMap.inl ℝ E E)).comp (D2.comp (ContinuousLinearMap.inr ℝ E E)) = 0 := by
    ext h k : 2
    change D2 (ContinuousLinearMap.inr ℝ E E h) (ContinuousLinearMap.inl ℝ E E k) = 0
    rw [hsym.eq]
    exact hmix h k
  rw [e] at h1
  exact h1

end Gen

/-! ## 2. The zeroth-order part at the identity of `S²` -/

section Id

variable (L : LocalAddition E2 S2)

lemma p1ncf2_qU (z : S2) : qU (E := E2) ncMU z = fun x => x := by
  funext x
  exact (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z x)

lemma p1ncf2_qDU (z : S2) (x : E2) : qDU (E := E2) ncMU z x = ContinuousLinearMap.id ℝ E2 := by
  unfold qDU
  rw [p1ncf2_qU]
  exact fderiv_fun_id

lemma p1ncf2_mem_qUDom (z : S2) (x : E2) : x ∈ qUDom (E := E2) ncMU z :=
  s2_symm_mem_source z x

lemma p1ncf2_mem_qGoodU (z : S2) (x : E2) : (x, (0 : E2)) ∈ qGoodU jStd L ncMU z := by
  refine ⟨⟨p1ncf2_mem_qUDom z x, mem_univ _⟩, ?_⟩
  change (qU (E := E2) ncMU z x, (0 : E2)) ∈ qGood jStd L z
  rw [p1ncf2_qU]
  refine ⟨zero_mem_qDom L z (s2_mem_target z x), ?_⟩
  rw [mem_preimage, qGam_zero jStd L z (s2_mem_target z x)]
  exact isUnit_one

/-- The part `P` at the identity: `Γ̃⁻¹ ½ (D₁ + J̃ D₁ J̃)` with `J̃ = J̃(x)`. -/
lemma p1ncf2_qPm_eq (z : S2) (x c : E2) :
    qPm jStd L ncMU z (x, c) = Ring.inverse (qGam jStd L z (x, c)) ∘L ((1 / 2 : ℝ) •
      (qD1 L z (x, c) + s2J jStd z x ∘L qD1 L z (x, c) ∘L s2J jStd z x)) := by
  have hY : qY (E := E2) ncMU z (x, c) = (x, c) := by
    change (qU (E := E2) ncMU z x, c) = (x, c)
    rw [p1ncf2_qU]
  have hJ : qJ jStd (ncMU z) (qE L (ncMU z) (x, c)) = s2J jStd z x :=
    p1k_s2J_const z _ x
  unfold qPm
  rw [hY]
  dsimp only
  rw [p1ncf2_qDU, hJ]
  rfl

/-- **`P(x, 0) = 0` for `J = jStd` at the identity.** -/
theorem p1ncf2_qPm_zero (z : S2) (x : E2) : qPm jStd L ncMU z (x, 0) = 0 := by
  rw [p1ncf2_qPm_eq, p1ncf2_qD1_zero L z (s2_mem_target z x)]
  simp only [ContinuousLinearMap.id_comp]
  rw [s2J_sq, add_neg_cancel, smul_zero, ContinuousLinearMap.comp_zero]

/-- **`∂_c P(x, 0) = 0` for `J = jStd` at the identity**, for every local addition. -/
theorem p1ncf2_hasFDerivAt_qPm (z : S2) (x : E2) :
    HasFDerivAt (fun c : E2 => qPm jStd L ncMU z (x, c)) (0 : E2 →L[ℝ] E2 →L[ℝ] E2) 0 := by
  have hx := s2_mem_target z x
  set R := s2J jStd z x
  set M : E2 → E2 →L[ℝ] E2 := fun c => (1 / 2 : ℝ) • (qD1 L z (x, c) + R ∘L qD1 L z (x, c) ∘L R)
  have hfun : (fun c : E2 => qPm jStd L ncMU z (x, c)) =
      fun c => Ring.inverse (qGam jStd L z (x, c)) ∘L M c :=
    funext fun c => p1ncf2_qPm_eq L z x c
  set T : (E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E2) := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.compL ℝ E2 E2 E2 R).comp ((ContinuousLinearMap.compL ℝ E2 E2 E2).flip R))
  have hM : HasFDerivAt M (0 : E2 →L[ℝ] E2 →L[ℝ] E2) 0 := by
    have h := T.hasFDerivAt.comp (0 : E2) (p1ncf2_hasFDerivAt_qD1 L z hx)
    rw [ContinuousLinearMap.comp_zero] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_)
    simp only [Function.comp_apply, T, M, _root_.smul_apply,
      _root_.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  have hM0 : M 0 = 0 := by
    simp only [M, p1ncf2_qD1_zero L z hx, ContinuousLinearMap.id_comp]
    rw [s2J_sq, add_neg_cancel, smul_zero]
  have hgood : (x, (0 : E2)) ∈ qGood jStd L z :=
    ⟨zero_mem_qDom L z hx, by rw [mem_preimage, qGam_zero jStd L z hx]; exact isUnit_one⟩
  have hInv : DifferentiableAt ℝ (fun c : E2 => Ring.inverse (qGam jStd L z (x, c))) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun xc => Ring.inverse (qGam jStd L z xc)) (x, 0) :=
      (contDiffOn_qGamInv jStd L z).contDiffAt ((isOpen_qGood jStd L z).mem_nhds hgood)
    exact (h1.differentiableAt (by simp)).comp (0 : E2)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (0 : E2)).differentiableAt
  have h := hInv.hasFDerivAt.clm_comp hM
  rw [hM0] at h
  simp only [ContinuousLinearMap.comp_zero, map_zero, ContinuousLinearMap.zero_comp,
    add_zero] at h
  rw [hfun]
  exact h

/-! ## 3. The derivative of the section at `η = 0` -/

lemma p1ncf2_qC_smul (z : S2) (t : ℝ) (ξ : Section E2 sphere3) :
    qC ncMU z (t • ξ) = t • qC ncMU z ξ := by
  funext x
  exact (tangentCoordChange 𝓘(ℝ, E2) (ncMU ((extChartAt 𝓘(ℝ, E2) z).symm x)) (ncMU z)
    (ncMU ((extChartAt 𝓘(ℝ, E2) z).symm x))).map_smul t (ξ ((extChartAt 𝓘(ℝ, E2) z).symm x))

lemma p1ncf2_differentiableAt_qU (z : S2) (x : E2) :
    DifferentiableAt ℝ (qU (E := E2) ncMU z) x := by
  rw [p1ncf2_qU]; exact differentiableAt_fun_id

/-- The form in the chart `ψ_z` is `P(x, c̃ x) + Q(x, c̃ x)(Dc̃ x)`. -/
lemma p1ncf2_formAt_decomp (z : S2) (η : Section E2 sphere3) {x : E2}
    (hd : DifferentiableAt ℝ (qC ncMU z η) x)
    (hdom : (qU (E := E2) ncMU z x, qC ncMU z η x) ∈ S2Q.qDom L (ncMU z)) :
    formAt ncMU z (qFu jStd L ncMU η) ((extChartAt 𝓘(ℝ, E2) z).symm x) =
      qPm jStd L ncMU z (x, qC ncMU z η x) +
        qQm jStd L ncMU z (x, qC ncMU z η x) (fderiv ℝ (qC ncMU z η) x) := by
  have hWx : qW L ncMU z η x = qE L (ncMU z) (qU (E := E2) ncMU z x, qC ncMU z η x) := by
    unfold qW; rfl
  have hDU : fderiv ℝ (qU (E := E2) ncMU z) x = qDU (E := E2) ncMU z x := by
    unfold qDU; rfl
  rw [q_formAt_eq jStd L ncMU contMDiff_ncMU.continuous z η (p1ncf2_mem_qUDom z x) hdom
    (p1ncf2_differentiableAt_qU z x) hd,
    (fderiv_qW L η hdom (p1ncf2_differentiableAt_qU z x) hd).2, hWx, hDU]
  exact q_form_decomp jStd L ncMU z x (qC ncMU z η x) (fderiv ℝ (qC ncMU z η) x)

lemma p1ncf2_qDom_of_goodU {z : S2} {x c : E2} (h : (x, c) ∈ qGoodU jStd L ncMU z) :
    (qU (E := E2) ncMU z x, c) ∈ S2Q.qDom L (ncMU z) := by
  have h1 : qY (E := E2) ncMU z (x, c) ∈ qGood jStd L (ncMU z) := qGoodU_Y h
  have h2 : qY (E := E2) ncMU z (x, c) = (qU (E := E2) ncMU z x, c) := by unfold qY; rfl
  rw [h2] at h1
  exact qGood_sub jStd L (ncMU z) h1

/-- The derivative at `t = 0` of `t ↦ P(x, t c) + t Q(x, t c)(T)` is `½ (T + J̃ T J̃)`. -/
lemma p1ncf2_hasDerivAt_PQ (z : S2) (x c : E2) (T : E2 →L[ℝ] E2) :
    HasDerivAt (fun t : ℝ => qPm jStd L ncMU z (x, t • c) + t • qQm jStd L ncMU z (x, t • c) T)
      ((1 / 2 : ℝ) • (T + s2J jStd z x ∘L T ∘L s2J jStd z x)) 0 := by
  have hU := p1ncf2_mem_qUDom z x
  have h1 : HasDerivAt (fun t : ℝ => t • c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
  have hγ : HasDerivAt (fun t : ℝ => ((x, t • c) : E2 × E2)) ((0 : E2), c) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk h1
  have hγ0 : ((x, (0 : ℝ) • c) : E2 × E2) = (x, 0) := by rw [zero_smul]
  have hP : HasDerivAt (fun t : ℝ => qPm jStd L ncMU z (x, t • c)) 0 0 := by
    have h2 : HasFDerivAt (fun c' : E2 => qPm jStd L ncMU z (x, c'))
        (0 : E2 →L[ℝ] E2 →L[ℝ] E2) ((0 : ℝ) • c) := by
      rw [zero_smul]; exact p1ncf2_hasFDerivAt_qPm L z x
    have h3 : HasDerivAt ((fun c' : E2 => qPm jStd L ncMU z (x, c')) ∘ fun t : ℝ => t • c)
        ((0 : E2 →L[ℝ] E2 →L[ℝ] E2) c) 0 := h2.comp_hasDerivAt (0 : ℝ) h1
    simp only [Function.comp_def] at h3
    exact h3.congr_deriv (zero_apply c)
  have hg : DifferentiableAt ℝ (fun t : ℝ => qQm jStd L ncMU z (x, t • c) T) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun xc => qQm jStd L ncMU z xc T) (x, (0 : ℝ) • c) :=
      (contDiffOn_qQm jStd L ncMU z contMDiff_ncMU T).contDiffAt
        ((isOpen_qGoodU contMDiff_ncMU).mem_nhds (by rw [hγ0]; exact p1ncf2_mem_qGoodU L z x))
    have h2 : DifferentiableAt ℝ (fun xc => qQm jStd L ncMU z xc T) (x, (0 : ℝ) • c) :=
      h1.differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ ((fun xc => qQm jStd L ncMU z xc T) ∘
        fun t : ℝ => ((x, t • c) : E2 × E2)) 0 := h2.comp (0 : ℝ) hγ.differentiableAt
    simp only [Function.comp_def] at h3
    exact h3
  have hQ : HasDerivAt (fun t : ℝ => t • qQm jStd L ncMU z (x, t • c) T)
      (qQm jStd L ncMU z (x, 0) T) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul hg.hasDerivAt
    have e0 : qQm jStd L ncMU z (x, (0 : ℝ) • c) T = qQm jStd L ncMU z (x, 0) T := by
      rw [zero_smul]
    exact h.congr_deriv ((congrArg₂ (· + ·) (zero_smul ℝ _) (one_smul ℝ _)).trans
      ((zero_add _).trans e0))
  have hsum := hP.add hQ
  rw [zero_add, qQm_zero jStd L ncMU z hU T] at hsum
  have e : qJ jStd (ncMU z) (qU (E := E2) ncMU z x) = s2J jStd z x := by
    rw [p1ncf2_qU]; rfl
  rw [e] at hsum
  exact hsum

/-- **The derivative at `t = 0` of `t ↦ f_u(t ξ)` at a point**, for `u` the identity of `S²`,
`J = jStd` and a local addition `L`: where the reading `c̃` of `ξ` in the chart `ψ_z` is
differentiable at `x`, the form `f_u(t ξ)(ψ_z⁻¹ x)` read in the chart `ψ_z` has the derivative
`½ (Dc̃ + J̃ Dc̃ J̃)(x)`. -/
theorem p1ncf2_hasDerivAt_qFu (z : S2) (ξ : Section E2 sphere3) {x : E2}
    (hd : DifferentiableAt ℝ (qC ncMU z ξ) x) :
    HasDerivAt (fun t : ℝ => formAt ncMU z (qFu jStd L ncMU (t • ξ))
        ((extChartAt 𝓘(ℝ, E2) z).symm x))
      ((1 / 2 : ℝ) • (fderiv ℝ (qC ncMU z ξ) x +
        s2J jStd z x ∘L fderiv ℝ (qC ncMU z ξ) x ∘L s2J jStd z x)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • qC ncMU z ξ x) (qC ncMU z ξ x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (qC ncMU z ξ x)
  have hγ : HasDerivAt (fun t : ℝ => ((x, t • qC ncMU z ξ x) : E2 × E2))
      ((0 : E2), qC ncMU z ξ x) 0 := (hasDerivAt_const (0 : ℝ) x).prodMk h1
  have hgood : ∀ᶠ t : ℝ in 𝓝 0,
      ((x, t • qC ncMU z ξ x) : E2 × E2) ∈ qGoodU jStd L ncMU z :=
    hγ.continuousAt.preimage_mem_nhds
      ((isOpen_qGoodU contMDiff_ncMU).mem_nhds (by
        rw [zero_smul]; exact p1ncf2_mem_qGoodU L z x))
  refine (p1ncf2_hasDerivAt_PQ L z x (qC ncMU z ξ x)
    (fderiv ℝ (qC ncMU z ξ) x)).congr_of_eventuallyEq ?_
  filter_upwards [hgood] with t ht
  have hct : qC ncMU z (t • ξ) x = t • qC ncMU z ξ x := by rw [p1ncf2_qC_smul]; rfl
  have hdt : DifferentiableAt ℝ (qC ncMU z (t • ξ)) x := by
    rw [p1ncf2_qC_smul]; exact hd.const_smul t
  have hDt : fderiv ℝ (qC ncMU z (t • ξ)) x = t • fderiv ℝ (qC ncMU z ξ) x := by
    rw [p1ncf2_qC_smul]; exact fderiv_const_smul hd t
  have hdom : (qU (E := E2) ncMU z x, qC ncMU z (t • ξ) x) ∈ S2Q.qDom L (ncMU z) := by
    rw [hct]; exact p1ncf2_qDom_of_goodU L ht
  rw [p1ncf2_formAt_decomp L z (t • ξ) hdt hdom, hDt, hct, qQm_smul]

end Id

end GWMemoir

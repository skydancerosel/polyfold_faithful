import GWMemoir.P1NCF2Coef
import GWMemoir.NTFormChart

/-!
# The derivative at `η = 0` of the section of a holomorphic map of `S²`, at a point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (1) (p. 118) at `η = 0`, for `sphere3`, `Q = S²`, `J = jStd`, at a smooth
centre `u : S² → S²` with `du ∘ j = J ∘ du`, for an arbitrary local addition `L` of `S²`; the
generalization of `GWMemoir.P1NCF2Coef` §§2–3 from `u = id` to holomorphic `u` (Möbius maps and
constant maps).

In the chart `ψ_z` of `S²` and the chart at `u z` the section `f_u(η)` at `ψ_z⁻¹ x` is
`P(x, c̃ x) + Q(x, c̃ x)(Dc̃ x)` (`GWMemoir.S2Q.q_form_decomp`).  Write `R = s2J jStd z x` and
`R' = s2J jStd (u z) 0` for the (constant) readings of `jStd`, and `U = ψ_{u z} ∘ u ∘ ψ_z⁻¹`.

* `ntdq_DU_hol`: `DU ∘ R = R' ∘ DU`;
* `ntdq_qPm_zero`, **`ntdq_hasFDerivAt_qPm`**: `P(x, 0) = 0` and `∂_c P(x, 0) = 0`;
* **`ntdq_hasDerivAt_qFu`**: if the reading `c̃` of `ξ` is differentiable at `x`, then
  `t ↦ f_u(t ξ)(ψ_z⁻¹ x)`, read in the charts, has the derivative `½ (Dc̃ + R' Dc̃ R)(x)` at
  `t = 0`;
* **`ntdq_hasDerivAt_qFu_pt`**: at the point `z` itself, `t ↦ f_u(t ξ)(z)` has the derivative
  `½ (Dc̃ + R' Dc̃ J(z))`, `Dc̃` at `ψ_z z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open S2Q

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hhol : ∀ y w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (jStdMap y w) =
    jStdMap (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y w))

/-! ## 1. The centre read in charts is holomorphic -/

include hu hhol in
/-- **`DU ∘ R = R' ∘ DU`**: a holomorphic `u` read in the charts at `z` and `u z`. -/
theorem ntdq_DU_hol (z : S2) {x : E2} (hx : x ∈ qUDom (E := E2) u z) :
    qDU (E := E2) u z x ∘L s2J jStd z x = s2J jStd (u z) 0 ∘L qDU (E := E2) u z x := by
  set y : S2 := (extChartAt 𝓘(ℝ, E2) z).symm x
  have hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x
  have hyx : extChartAt 𝓘(ℝ, E2) z y = x := (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z x)
  refine ContinuousLinearMap.ext fun v => ?_
  have h := nt_hol_chart (X := sphere3) sphere3_chartsOnto hu hhol (q := u z) (z := z) (y := y)
    hy hx v
  erw [hyx] at h
  exact h

/-! ## 2. The zeroth-order part -/

/-- The part `P` at `u`: `Γ̃⁻¹ ½ (D₁ DU + R' D₁ DU R)`. -/
lemma ntdq_qPm_eq (z : S2) (x c : E2) :
    qPm jStd L u z (x, c) = Ring.inverse (qGam jStd L (u z) (qU (E := E2) u z x, c)) ∘L
      ((1 / 2 : ℝ) • (qD1 L (u z) (qU (E := E2) u z x, c) ∘L qDU (E := E2) u z x +
        s2J jStd (u z) 0 ∘L (qD1 L (u z) (qU (E := E2) u z x, c) ∘L qDU (E := E2) u z x) ∘L
          s2J jStd z x)) := by
  have hJ : qJ jStd (u z) (qE L (u z) (qU (E := E2) u z x, c)) = s2J jStd (u z) 0 :=
    p1k_s2J_const (u z) _ 0
  unfold qPm
  dsimp only [qY]
  rw [hJ]

include hu hhol in
/-- `½ (DU + R' DU R) = 0`. -/
lemma ntdq_M_zero (z : S2) {x : E2} (hx : x ∈ qUDom (E := E2) u z) :
    (1 / 2 : ℝ) • (qDU (E := E2) u z x + s2J jStd (u z) 0 ∘L qDU (E := E2) u z x ∘L
      s2J jStd z x) = 0 := by
  have h := ntdq_DU_hol hu hhol z hx
  have hsq := s2J_sq (J := jStd) (u z) 0
  have e : s2J jStd (u z) 0 ∘L qDU (E := E2) u z x ∘L s2J jStd z x =
      -qDU (E := E2) u z x := by
    rw [h, ← ContinuousLinearMap.comp_assoc, hsq]
    simp
  rw [e, add_neg_cancel, smul_zero]

include hu hhol in
/-- **`P(x, 0) = 0`** for a holomorphic `u`. -/
theorem ntdq_qPm_zero (z : S2) {x : E2} (hx : x ∈ qUDom (E := E2) u z) :
    qPm jStd L u z (x, 0) = 0 := by
  rw [ntdq_qPm_eq, p1ncf2_qD1_zero L (u z) (qU_mem_target hx)]
  simp only [ContinuousLinearMap.id_comp]
  rw [ntdq_M_zero hu hhol z hx, ContinuousLinearMap.comp_zero]

include hu hhol in
/-- **`∂_c P(x, 0) = 0`** for a holomorphic `u`, for every local addition. -/
theorem ntdq_hasFDerivAt_qPm (z : S2) {x : E2} (hx : x ∈ qUDom (E := E2) u z) :
    HasFDerivAt (fun c : E2 => qPm jStd L u z (x, c)) (0 : E2 →L[ℝ] E2 →L[ℝ] E2) 0 := by
  have ht := qU_mem_target (E := E2) hx
  set U := qU (E := E2) u z x
  set DU := qDU (E := E2) u z x
  set R := s2J jStd z x
  set R' := s2J jStd (u z) 0
  set M : E2 → E2 →L[ℝ] E2 := fun c =>
    (1 / 2 : ℝ) • (qD1 L (u z) (U, c) ∘L DU + R' ∘L (qD1 L (u z) (U, c) ∘L DU) ∘L R)
  have hfun : (fun c : E2 => qPm jStd L u z (x, c)) =
      fun c => Ring.inverse (qGam jStd L (u z) (U, c)) ∘L M c :=
    funext fun c => ntdq_qPm_eq L z x c
  set T₀ : (E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E2) := (ContinuousLinearMap.compL ℝ E2 E2 E2).flip DU
  set T₁ : (E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E2) :=
    (ContinuousLinearMap.compL ℝ E2 E2 E2 R').comp ((ContinuousLinearMap.compL ℝ E2 E2 E2).flip R)
  set TT : (E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E2) := (1 / 2 : ℝ) • (T₀ + T₁.comp T₀)
  have hM : HasFDerivAt M (0 : E2 →L[ℝ] E2 →L[ℝ] E2) 0 := by
    have h := TT.hasFDerivAt.comp (0 : E2) (p1ncf2_hasFDerivAt_qD1 L (u z) ht)
    rw [ContinuousLinearMap.comp_zero] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun c => rfl)
  have hM0 : M 0 = 0 := by
    simp only [M, p1ncf2_qD1_zero L (u z) ht, ContinuousLinearMap.id_comp]
    exact ntdq_M_zero hu hhol z hx
  have hgood : (U, (0 : E2)) ∈ qGood jStd L (u z) :=
    ⟨zero_mem_qDom L (u z) ht, by rw [mem_preimage, qGam_zero jStd L (u z) ht]; exact isUnit_one⟩
  have hInv : DifferentiableAt ℝ (fun c : E2 => Ring.inverse (qGam jStd L (u z) (U, c))) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun xc => Ring.inverse (qGam jStd L (u z) xc)) (U, 0) :=
      (contDiffOn_qGamInv jStd L (u z)).contDiffAt ((isOpen_qGood jStd L (u z)).mem_nhds hgood)
    exact (h1.differentiableAt (by simp)).comp (0 : E2)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) U (0 : E2)).differentiableAt
  have h := hInv.hasFDerivAt.clm_comp hM
  rw [hM0] at h
  simp only [ContinuousLinearMap.comp_zero, map_zero, ContinuousLinearMap.zero_comp,
    add_zero] at h
  rw [hfun]
  exact h

/-! ## 3. The derivative of the section at `η = 0` -/

lemma ntdq_qC_smul (z : S2) (t : ℝ) (ξ : Section E2 sphere3) :
    qC u z (t • ξ) = t • qC u z ξ := by
  funext x
  exact (tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
    (u ((extChartAt 𝓘(ℝ, E2) z).symm x))).map_smul t (ξ ((extChartAt 𝓘(ℝ, E2) z).symm x))

lemma ntdq_mem_qGoodU (z : S2) {x : E2} (hx : x ∈ qUDom (E := E2) u z) :
    (x, (0 : E2)) ∈ qGoodU jStd L u z := by
  have ht := qU_mem_target (E := E2) hx
  refine ⟨⟨hx, mem_univ _⟩, ?_⟩
  change (qU (E := E2) u z x, (0 : E2)) ∈ qGood jStd L (u z)
  exact ⟨zero_mem_qDom L (u z) ht,
    by rw [mem_preimage, qGam_zero jStd L (u z) ht]; exact isUnit_one⟩

lemma ntdq_qDom_of_goodU {z : S2} {x c : E2} (h : (x, c) ∈ qGoodU jStd L u z) :
    (qU (E := E2) u z x, c) ∈ S2Q.qDom L (u z) := by
  have h1 : qY (E := E2) u z (x, c) ∈ qGood jStd L (u z) := qGoodU_Y h
  have h2 : qY (E := E2) u z (x, c) = (qU (E := E2) u z x, c) := rfl
  rw [h2] at h1
  exact qGood_sub jStd L (u z) h1

include hu in
/-- The form in the two charts is `P(x, c̃ x) + Q(x, c̃ x)(Dc̃ x)`. -/
lemma ntdq_formAt_decomp (z : S2) (η : Section E2 sphere3) {x : E2}
    (hx : x ∈ qUDom (E := E2) u z) (hd : DifferentiableAt ℝ (qC u z η) x)
    (hdom : (qU (E := E2) u z x, qC u z η x) ∈ S2Q.qDom L (u z)) :
    formAt u z (qFu jStd L u η) ((extChartAt 𝓘(ℝ, E2) z).symm x) =
      qPm jStd L u z (x, qC u z η x) +
        qQm jStd L u z (x, qC u z η x) (fderiv ℝ (qC u z η) x) := by
  have hdU := differentiableAt_qU hu hx
  have hWx : qW L u z η x = qE L (u z) (qU (E := E2) u z x, qC u z η x) := rfl
  rw [q_formAt_eq jStd L u hu.continuous z η hx hdom hdU hd, (fderiv_qW L η hdom hdU hd).2, hWx]
  exact q_form_decomp jStd L u z x (qC u z η x) (fderiv ℝ (qC u z η) x)

include hu hhol in
/-- The derivative at `t = 0` of `t ↦ P(x, t c) + t Q(x, t c)(T)` is `½ (T + R' T R)`. -/
lemma ntdq_hasDerivAt_PQ (z : S2) {x : E2} (hx : x ∈ qUDom (E := E2) u z) (c : E2)
    (T : E2 →L[ℝ] E2) :
    HasDerivAt (fun t : ℝ => qPm jStd L u z (x, t • c) + t • qQm jStd L u z (x, t • c) T)
      ((1 / 2 : ℝ) • (T + s2J jStd (u z) 0 ∘L T ∘L s2J jStd z x)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
  have hγ : HasDerivAt (fun t : ℝ => ((x, t • c) : E2 × E2)) ((0 : E2), c) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk h1
  have hγ0 : ((x, (0 : ℝ) • c) : E2 × E2) = (x, 0) := by rw [zero_smul]
  have hP : HasDerivAt (fun t : ℝ => qPm jStd L u z (x, t • c)) 0 0 := by
    have h2 : HasFDerivAt (fun c' : E2 => qPm jStd L u z (x, c'))
        (0 : E2 →L[ℝ] E2 →L[ℝ] E2) ((0 : ℝ) • c) := by
      rw [zero_smul]; exact ntdq_hasFDerivAt_qPm L hu hhol z hx
    have h3 : HasDerivAt ((fun c' : E2 => qPm jStd L u z (x, c')) ∘ fun t : ℝ => t • c)
        ((0 : E2 →L[ℝ] E2 →L[ℝ] E2) c) 0 := h2.comp_hasDerivAt (0 : ℝ) h1
    simp only [Function.comp_def] at h3
    exact h3.congr_deriv (zero_apply c)
  have hg : DifferentiableAt ℝ (fun t : ℝ => qQm jStd L u z (x, t • c) T) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun xc => qQm jStd L u z xc T) (x, (0 : ℝ) • c) :=
      (contDiffOn_qQm jStd L u z hu T).contDiffAt
        ((isOpen_qGoodU hu).mem_nhds (by rw [hγ0]; exact ntdq_mem_qGoodU L z hx))
    have h2 : DifferentiableAt ℝ (fun xc => qQm jStd L u z xc T) (x, (0 : ℝ) • c) :=
      h1.differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ ((fun xc => qQm jStd L u z xc T) ∘
        fun t : ℝ => ((x, t • c) : E2 × E2)) 0 := h2.comp (0 : ℝ) hγ.differentiableAt
    simp only [Function.comp_def] at h3
    exact h3
  have hQ : HasDerivAt (fun t : ℝ => t • qQm jStd L u z (x, t • c) T)
      (qQm jStd L u z (x, 0) T) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul hg.hasDerivAt
    have e0 : qQm jStd L u z (x, (0 : ℝ) • c) T = qQm jStd L u z (x, 0) T := by
      rw [zero_smul]
    exact h.congr_deriv ((congrArg₂ (· + ·) (zero_smul ℝ _) (one_smul ℝ _)).trans
      ((zero_add _).trans e0))
  have hsum := hP.add hQ
  rw [zero_add, qQm_zero jStd L u z hx T] at hsum
  have e : qJ jStd (u z) (qU (E := E2) u z x) = s2J jStd (u z) 0 :=
    p1k_s2J_const (u z) _ 0
  rw [e] at hsum
  exact hsum

include hu hhol in
/-- **The derivative at `t = 0` of `t ↦ f_u(t ξ)` at a point**, for a holomorphic `u`,
`J = jStd` and a local addition `L`: where the reading `c̃` of `ξ` in the charts at `z` and `u z`
is differentiable at `x`, the form `f_u(t ξ)(ψ_z⁻¹ x)` read in the charts has the derivative
`½ (Dc̃ + R' Dc̃ R)(x)`. -/
theorem ntdq_hasDerivAt_qFu (z : S2) (ξ : Section E2 sphere3) {x : E2}
    (hx : x ∈ qUDom (E := E2) u z) (hd : DifferentiableAt ℝ (qC u z ξ) x) :
    HasDerivAt (fun t : ℝ => formAt u z (qFu jStd L u (t • ξ))
        ((extChartAt 𝓘(ℝ, E2) z).symm x))
      ((1 / 2 : ℝ) • (fderiv ℝ (qC u z ξ) x +
        s2J jStd (u z) 0 ∘L fderiv ℝ (qC u z ξ) x ∘L s2J jStd z x)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • qC u z ξ x) (qC u z ξ x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (qC u z ξ x)
  have hγ : HasDerivAt (fun t : ℝ => ((x, t • qC u z ξ x) : E2 × E2))
      ((0 : E2), qC u z ξ x) 0 := (hasDerivAt_const (0 : ℝ) x).prodMk h1
  have hgood : ∀ᶠ t : ℝ in 𝓝 0, ((x, t • qC u z ξ x) : E2 × E2) ∈ qGoodU jStd L u z :=
    hγ.continuousAt.preimage_mem_nhds
      ((isOpen_qGoodU hu).mem_nhds (by rw [zero_smul]; exact ntdq_mem_qGoodU L z hx))
  refine (ntdq_hasDerivAt_PQ L hu hhol z hx (qC u z ξ x)
    (fderiv ℝ (qC u z ξ) x)).congr_of_eventuallyEq ?_
  filter_upwards [hgood] with t ht
  have hct : qC u z (t • ξ) x = t • qC u z ξ x := by rw [ntdq_qC_smul]; rfl
  have hdt : DifferentiableAt ℝ (qC u z (t • ξ)) x := by
    rw [ntdq_qC_smul]; exact hd.const_smul t
  have hDt : fderiv ℝ (qC u z (t • ξ)) x = t • fderiv ℝ (qC u z ξ) x := by
    rw [ntdq_qC_smul]; exact fderiv_const_smul hd t
  have hdom : (qU (E := E2) u z x, qC u z (t • ξ) x) ∈ S2Q.qDom L (u z) := by
    rw [hct]; exact ntdq_qDom_of_goodU L ht
  rw [ntdq_formAt_decomp L hu z (t • ξ) hx hdt hdom, hDt, hct, qQm_smul]

/-- The chart point `ψ_z z` lies in the domain of `U`. -/
lemma ntdq_mem_qUDom_self (z : S2) :
    extChartAt 𝓘(ℝ, E2) z z ∈ qUDom (E := E2) u z := by
  change u ((extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z)) ∈
    (extChartAt 𝓘(ℝ, E2) (u z)).source
  rw [(extChartAt 𝓘(ℝ, E2) z).left_inv (mem_extChartAt_source z)]
  exact mem_extChartAt_source (u z)

/-- `jStd` read in the chart at `z`, at `ψ_z z`, is `J(z)`. -/
lemma ntdq_s2J_self (z : S2) : s2J jStd z (extChartAt 𝓘(ℝ, E2) z z) = jStdMap z := by
  change qJMat jStd z ((extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z)) = _
  rw [(extChartAt 𝓘(ℝ, E2) z).left_inv (mem_extChartAt_source z)]
  unfold qJMat
  ext1 w
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_self (mem_extChartAt_source z),
    tangentCoordChange_self (mem_extChartAt_source z)]
  rfl

include hu hhol in
/-- **The derivative at `t = 0` of `t ↦ f_u(t ξ)(z)`**, for a holomorphic `u`: where the reading
`c̃` of `ξ` in the charts at `z` and `u z` is differentiable at `ψ_z z`, the derivative is
`½ (Dc̃ + R' Dc̃ J(z))`. -/
theorem ntdq_hasDerivAt_qFu_pt (z : S2) (ξ : Section E2 sphere3)
    (hd : DifferentiableAt ℝ (qC u z ξ) (extChartAt 𝓘(ℝ, E2) z z)) :
    HasDerivAt (fun t : ℝ => qFu jStd L u (t • ξ) z)
      ((1 / 2 : ℝ) • (fderiv ℝ (qC u z ξ) (extChartAt 𝓘(ℝ, E2) z z) +
        s2J jStd (u z) 0 ∘L fderiv ℝ (qC u z ξ) (extChartAt 𝓘(ℝ, E2) z z) ∘L jStdMap z)) 0 := by
  have h := ntdq_hasDerivAt_qFu L hu hhol z ξ (ntdq_mem_qUDom_self z) hd
  rw [ntdq_s2J_self] at h
  have hz : (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z) = z :=
    (extChartAt 𝓘(ℝ, E2) z).left_inv (mem_extChartAt_source z)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change qFu jStd L u (t • ξ) z = (tangentCoordChange 𝓘(ℝ, E2) (u _) (u z) (u _)).comp
    ((qFu jStd L u (t • ξ) _).comp (tangentCoordChange 𝓘(ℝ, E2) z _ _))
  rw [hz]
  ext1 w
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_self (mem_extChartAt_source z),
    tangentCoordChange_self (mem_extChartAt_source (u z))]

end GWMemoir

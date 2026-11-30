import GWMemoir.NodeQHComp
import GWMemoir.AreaPGlued
import GWMemoir.AreaPoinc

/-!
# Stokes with punctures for maps into `Q` read in one chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4):
the area `∫_C u*ω` of a map `u : S → Q` into a symplectic manifold.  For `u = φ_q⁻¹ ∘ V` with
`V : S → E` taking its values in a ball `B(c, R)` inside the target of the chart `φ_q`, and `V`
continuous, `C¹` off a finite set `P` and of power decay at the points of `P` (the class
`AreaPAdm` of `GWMemoir.AreaPStokes`, which contains the maps of class `(3, δ₀)` at the nodal
points), the area vanishes on every component.

* `nodeQH_poinc_d`: the Poincaré lemma of `GWMemoir.AreaPoinc` on a ball: for a `C¹`
  antisymmetric field `Ω` on `E`, closed on `B(0, r)`, the radial primitive satisfies
  `dλ = Ω` on `B(0, r)`.
* `nodeQH_prim`: the chart expression `ω_q = inChart ω q` of `ω`, cut off outside a ball around
  `c`, has a radial primitive centred at `c`; this gives an `AreaPrim` whose form is `ω_q` on a
  smaller ball (`nodeQH_prim_om`).
* `nodeQH_mfderiv_symm`: the derivative of `φ_q⁻¹` is the tangent coordinate change, so
  `u*ω = V*ω_q` pointwise (`nodeQH_pull_eq`).
* **`nodeQH_area_eq_zero`**: `∫_C (φ_q⁻¹ ∘ V)*ω = 0` on every component, for every symplectic
  form `ω` on `Q`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. The Poincaré lemma on a ball -/

section Poinc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- **`dλ = Ω` on a ball** for a `C¹` antisymmetric field `Ω` closed on the ball `B(0, r)`. -/
theorem nodeQH_poinc_d (hΩ : ContDiff ℝ 1 Ω) (hanti : ∀ p a b, Ω p a b = -Ω p b a) {r : ℝ}
    (hclosed : ∀ y, ‖y‖ < r → ∀ a b c,
      fderiv ℝ Ω y a b c + fderiv ℝ Ω y b c a + fderiv ℝ Ω y c a b = 0)
    {p : E} (hp : ‖p‖ < r) (a b : E) :
    areaPoincLam' Ω p a b - areaPoincLam' Ω p b a = Ω p a b := by
  have hDt : Continuous fun t => areaPoincD Ω p t :=
    (continuous_areaPoincD hΩ).comp (continuous_const.prodMk continuous_id)
  have happ : ∀ c d : E, areaPoincLam' Ω p c d = ∫ t in (0 : ℝ)..1, areaPoincD Ω p t c d := by
    intro c d
    rw [areaPoincLam', ContinuousLinearMap.intervalIntegral_apply (hDt.intervalIntegrable 0 1),
      ContinuousLinearMap.intervalIntegral_apply
        ((hDt.clm_apply continuous_const).intervalIntegrable 0 1)]
  have hc : ∀ c d : E, Continuous fun t => areaPoincD Ω p t c d := fun c d =>
    (hDt.clm_apply continuous_const).clm_apply continuous_const
  rw [happ, happ, ← intervalIntegral.integral_sub ((hc a b).intervalIntegrable 0 1)
    ((hc b a).intervalIntegrable 0 1)]
  set g : ℝ → ℝ := fun t => t ^ 2 * Ω (t • p) a b with hg
  set g' : ℝ → ℝ := fun t => 2 * t * Ω (t • p) a b + t ^ 2 * fderiv ℝ Ω (t • p) p a b with hg'
  have hgd : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have hs : HasDerivAt (fun t : ℝ => t • p) p t := by
      have h := (hasDerivAt_id t).smul_const p
      simp only [id, one_smul] at h
      exact h
    have hΩd := ((hΩ.differentiable one_ne_zero (t • p)).hasFDerivAt).comp_hasDerivAt t hs
    have hab : HasDerivAt (fun t => Ω (t • p) a b) (fderiv ℝ Ω (t • p) p a b) t := by
      have := (hΩd.clm_apply (hasDerivAt_const t a)).clm_apply (hasDerivAt_const t b)
      simpa using this
    have := (hasDerivAt_pow 2 t).mul hab
    refine this.congr_deriv ?_
    rw [hg']
    push_cast
    ring
  have hg'c : Continuous g' := by
    have hs : Continuous fun t : ℝ => t • p := continuous_id.smul continuous_const
    have h1 : Continuous fun t : ℝ => Ω (t • p) a b :=
      ((hΩ.continuous.comp hs).clm_apply continuous_const).clm_apply continuous_const
    have h2 : Continuous fun t : ℝ => fderiv ℝ Ω (t • p) p a b :=
      ((((hΩ.continuous_fderiv one_ne_zero).comp hs).clm_apply continuous_const).clm_apply
        continuous_const).clm_apply continuous_const
    exact ((continuous_const.mul continuous_id).mul h1).add ((continuous_id.pow 2).mul h2)
  have hpt : EqOn (fun t => areaPoincD Ω p t a b - areaPoincD Ω p t b a) g' (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have htp : ‖t • p‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖p‖ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ < r := by rw [one_mul]; exact hp
    simp only
    rw [areaPoincD_apply, areaPoincD_apply]
    have hc1 := hclosed (t • p) htp a p b
    have ha1 := areaPoinc_fderiv_antisymm hΩ hanti (t • p) b p a
    have ha2 := areaPoinc_fderiv_antisymm hΩ hanti (t • p) p b a
    have ha3 := hanti (t • p) b a
    simp only [hg']
    linear_combination t ^ 2 * hc1 - t ^ 2 * ha1 - t ^ 2 * ha2 - t * ha3
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hgd t) (hg'c.intervalIntegrable 0 1)]
  simp [hg]

end Poinc

/-! ## 2. A primitive of the chart expression of `ω` near a ball -/

/-- `χ h` is smooth when `χ` is smooth and vanishes off a closed set `K`, and `h` is smooth at
every point of an open set `O ⊇ K` (values in a normed space). -/
theorem nodeQH_contDiff_smul {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {χ : F → ℝ} {h : F → G}
    {K O : Set F} (hK : IsClosed K) (hKO : K ⊆ O) (hχ : ContDiff ℝ ∞ χ)
    (hχK : ∀ p ∉ K, χ p = 0) (hh : ∀ p ∈ O, ContDiffAt ℝ ∞ h p) :
    ContDiff ℝ ∞ fun p => χ p • h p := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ O
  · exact hχ.contDiffAt.smul (hh p hp)
  · have hpK : p ∉ K := fun h => hp (hKO h)
    refine contDiffAt_const (c := (0 : G)).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hpK] with y hy
    rw [hχK y hy, zero_smul]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The bump `χ(w) = β((R₂² - ‖w‖²)/(R₂² - R₁²))`: `1` on `‖w‖ ≤ R₁`, `0` on `‖w‖ ≥ R₂`. -/
def nodeQH_bump (R₁ R₂ : ℝ) (w : E) : ℝ :=
  Real.smoothTransition ((R₂ ^ 2 - ‖w‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))

lemma nodeQH_contDiff_bump (R₁ R₂ : ℝ) : ContDiff ℝ ∞ (nodeQH_bump (E := E) R₁ R₂) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

lemma nodeQH_bump_one {R₁ R₂ : ℝ} (h : R₁ < R₂) (h0 : 0 ≤ R₁) {w : E} (hw : ‖w‖ ≤ R₁) :
    nodeQH_bump R₁ R₂ w = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hd : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  rw [le_div_iff₀ hd]
  have : ‖w‖ ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  linarith

lemma nodeQH_bump_zero {R₁ R₂ : ℝ} (h : R₁ < R₂) (h0 : 0 ≤ R₁) {w : E} (hw : R₂ ≤ ‖w‖) :
    nodeQH_bump R₁ R₂ w = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hd : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  refine div_nonpos_of_nonpos_of_nonneg ?_ hd.le
  have : R₂ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by linarith) hw 2
  linarith

/-- The cut-off chart form `Ω̂(z) = χ(z) ω_q(c + z)`, `ω_q = inChart ω q`. -/
def nodeQH_Om (om : SymplecticForm E Q) (q : Q) (c : E) (R₁ R₂ : ℝ) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  nodeQH_bump R₁ R₂ z • inChart om.form q (c + z)

section Prim

variable (om : SymplecticForm E Q) (q : Q) {c : E} {R R₁ R₂ : ℝ}
  (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) (h0 : 0 ≤ R₁) (h12 : R₁ < R₂) (h2 : R₂ < R)

include hR h0 h12 h2 in
lemma nodeQH_contDiff_Om : ContDiff ℝ ∞ (nodeQH_Om om q c R₁ R₂) := by
  refine nodeQH_contDiff_smul (K := closedBall 0 R₂) (O := ball 0 R) isClosed_closedBall
    (closedBall_subset_ball h2) (nodeQH_contDiff_bump R₁ R₂) (fun z hz => ?_) (fun z hz => ?_)
  · rw [mem_closedBall_zero_iff, not_le] at hz
    exact nodeQH_bump_zero h12 h0 hz.le
  · have hz' : c + z ∈ ball c R := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hz
    have hs := (om.smooth q).contDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (hR hz'))
    exact hs.comp z (contDiff_const.add contDiff_id).contDiffAt

lemma nodeQH_Om_anti (z a b : E) :
    nodeQH_Om om q c R₁ R₂ z a b = -nodeQH_Om om q c R₁ R₂ z b a := by
  simp only [nodeQH_Om, FunLike.coe_smul, Pi.smul_apply, inChart,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  rw [om.antisymm _ (tangentCoordChange _ _ _ _ a)]
  ring

include hR h0 h12 h2 in
lemma nodeQH_Om_eq {z : E} (hz : ‖z‖ < R₁) :
    nodeQH_Om om q c R₁ R₂ =ᶠ[𝓝 z] fun z => inChart om.form q (c + z) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
  simp only [nodeQH_Om]
  rw [nodeQH_bump_one h12 h0 (le_of_lt hw), one_smul]

include hR h0 h12 h2 in
lemma nodeQH_Om_closed (z : E) (hz : ‖z‖ < R₁) (a b d : E) :
    fderiv ℝ (nodeQH_Om om q c R₁ R₂) z a b d + fderiv ℝ (nodeQH_Om om q c R₁ R₂) z b d a +
      fderiv ℝ (nodeQH_Om om q c R₁ R₂) z d a b = 0 := by
  rw [(nodeQH_Om_eq om q hR h0 h12 h2 hz).fderiv_eq,
    fderiv_comp_add_left (f := inChart om.form q) c]
  have hz' : c + z ∈ ball c R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  exact om.closed q (c + z) (hR hz') a b d

include hR h0 h12 h2 in
lemma nodeQH_contDiff_one_Om : ContDiff ℝ 1 (nodeQH_Om om q c R₁ R₂) :=
  (nodeQH_contDiff_Om om q hR h0 h12 h2).of_le (by simp)

/-- **The primitive**: `λ(y) = λ̂(y - c)`, `λ̂` the radial primitive of `Ω̂`, with
`ω^A(y) = Dλ(y) - Dλ(y)ᵀ`. -/
def nodeQH_prim : AreaPrim E where
  om := fun y => areaPoincLam' (nodeQH_Om om q c R₁ R₂) (y - c) -
    (areaPoincLam' (nodeQH_Om om q c R₁ R₂) (y - c)).flip
  lam := fun y => areaPoincLam (nodeQH_Om om q c R₁ R₂) (y - c)
  lam' := fun y => areaPoincLam' (nodeQH_Om om q c R₁ R₂) (y - c)
  hasDeriv := fun y => by
    have h := (areaPoinc_hasFDerivAt (nodeQH_contDiff_one_Om om q hR h0 h12 h2) (y - c)).comp y
      (hasFDerivAt_sub_const (𝕜 := ℝ) c)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  cont_lam' := (continuous_areaPoincLam' (nodeQH_contDiff_one_Om om q hR h0 h12 h2)).comp
    (continuous_id.sub continuous_const)
  cont_om := by
    have h := (continuous_areaPoincLam' (nodeQH_contDiff_one_Om om q hR h0 h12 h2)).comp
      (continuous_id.sub (continuous_const : Continuous fun _ : E => c))
    exact h.sub ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp h)
  d_lam := fun y a b => by simp

include hR h0 h12 h2 in
/-- **On `B(c, R₁)` the form of the primitive is the chart expression `ω_q`.** -/
lemma nodeQH_prim_om {y : E} (hy : ‖y - c‖ < R₁) :
    (nodeQH_prim om q hR h0 h12 h2).om y = inChart om.form q y := by
  ext a b
  change areaPoincLam' (nodeQH_Om om q c R₁ R₂) (y - c) a b -
    areaPoincLam' (nodeQH_Om om q c R₁ R₂) (y - c) b a = _
  rw [nodeQH_poinc_d (nodeQH_contDiff_one_Om om q hR h0 h12 h2) (nodeQH_Om_anti om q)
    (fun z hz a b d => nodeQH_Om_closed om q hR h0 h12 h2 z hz a b d) hy]
  rw [(nodeQH_Om_eq om q hR h0 h12 h2 hy).self_of_nhds]
  change inChart om.form q (c + (y - c)) a b = _
  rw [add_sub_cancel]

end Prim

/-! ## 3. The pull-back read in the chart -/

section Area

/-- The derivative of `φ_q⁻¹` at a point of the target is the tangent coordinate change. -/
lemma nodeQH_mfderiv_symm (q : Q) {w : E} (hw : w ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm w =
      tangentCoordChange 𝓘(ℝ, E) q ((extChartAt 𝓘(ℝ, E) q).symm w)
        ((extChartAt 𝓘(ℝ, E) q).symm w) := by
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm w :=
    ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hw)).mdifferentiableAt (by simp)
  rw [hd.mfderiv, tangentCoordChange_def, (extChartAt 𝓘(ℝ, E) q).right_inv hw]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq]
  rfl

variable {m : ℕ} (X : NodalSurface m)

/-- **The pull-back in the chart**: for `V` with values in the target of `φ_q`,
`(φ_q⁻¹ ∘ V)*ω = V*ω_q` pointwise, `ω_q = inChart ω q`. -/
lemma nodeQH_pull_eq (om : SymplecticForm E Q) (q : Q) {V : X.S → E} (hV : Continuous V)
    (hVt : ∀ y, V y ∈ (extChartAt 𝓘(ℝ, E) q).target) (y : X.S) :
    (om.form ((extChartAt 𝓘(ℝ, E) q).symm (V y))).bilinearComp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y)) y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y)) y) =
      (inChart om.form q (V y)).bilinearComp (X.areaMD V y) (X.areaMD V y) := by
  have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (V y) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (hVt y))).mdifferentiableAt (by simp)
  by_cases hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V y
  · have hc : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y)) y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (V y)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V y) :=
      mfderiv_comp (I' := 𝓘(ℝ, E)) y hs hd
    rw [hc, nodeQH_mfderiv_symm q (hVt y)]
    ext a b
    rfl
  · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E)
        (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y)) y := by
      intro h
      apply hd
      have he : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q)
          ((extChartAt 𝓘(ℝ, E) q).symm (V y)) :=
        mdifferentiableAt_extChartAt
          ((extChartAt_source 𝓘(ℝ, E) q) ▸ (extChartAt 𝓘(ℝ, E) q).map_target (hVt y))
      refine (he.comp y h).congr_of_eventuallyEq ?_
      filter_upwards [hV.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_target q).mem_nhds (hVt y))] with z hz
      exact ((extChartAt 𝓘(ℝ, E) q).right_inv hz).symm
    simp only [NodalSurface.areaMD]
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd']
    ext a b
    change (om.form _) ((0 : E2 →L[ℝ] E) a) ((0 : E2 →L[ℝ] E) b) =
      (inChart om.form q (V y)) ((0 : E2 →L[ℝ] E) a) ((0 : E2 →L[ℝ] E) b)
    simp

/-- **The area of `φ_q⁻¹ ∘ V` vanishes on every component** for `V` of class `AreaPAdm` with
values in a ball `B(c, R)` inside the target of `φ_q`, and every symplectic form `ω` on `Q`. -/
theorem nodeQH_area_eq_zero (om : SymplecticForm E Q) (q : Q) {c : E} {R : ℝ}
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) {P : Finset X.S} {V : X.S → E}
    (hV : X.AreaPAdm P V) (hVb : ∀ y, V y ∈ ball c R) (x : X.S) :
    X.area om (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y)) x = 0 := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hVc : Continuous V := hV.1
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
    ((continuous_norm.comp (hVc.sub continuous_const)).continuousOn (s := univ)
      (f := fun y => ‖V y - c‖))
  set R₀ := ‖V y₀ - c‖ with hR₀
  have hR₀R : R₀ < R := by rw [hR₀, ← dist_eq_norm]; exact hVb y₀
  have hle : ∀ y, ‖V y - c‖ ≤ R₀ := fun y => hy₀ (mem_univ y)
  have h0 : 0 ≤ R₀ + (R - R₀) / 3 := by positivity
  have h12 : R₀ + (R - R₀) / 3 < R₀ + 2 * (R - R₀) / 3 := by linarith
  have h2 : R₀ + 2 * (R - R₀) / 3 < R := by linarith
  set A := nodeQH_prim om q hR h0 h12 h2
  have hA : ∀ y, A.om (V y) = inChart om.form q (V y) := fun y =>
    nodeQH_prim_om om q hR h0 h12 h2 (by linarith [hle y])
  have hVt : ∀ y, V y ∈ (extChartAt 𝓘(ℝ, E) q).target := fun y => hR (hVb y)
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hCc : IsClosed C := isClosed_connectedComponent
  have hVC_C : ∀ y ∈ C, C.indicator V =ᶠ[𝓝 y] V := fun y hy => by
    filter_upwards [hCo.mem_nhds hy] with z hz
    simp [indicator_of_mem hz]
  have hVC_N : ∀ y ∉ C, C.indicator V =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hCc.isOpen_compl.mem_nhds hy] with z hz
    simp [indicator_of_notMem hz]
  have key := NodalSurface.surfaceIntegral_hpull_eq_zero_of_punct A (hV.indicator hCo hCc)
  unfold NodalSurface.area
  convert key using 2
  funext y
  by_cases hy : y ∈ C
  · rw [indicator_of_mem hy]
    simp only [NodalSurface.areaHPull, NodalSurface.areaMD]
    rw [(hVC_C y hy).mfderiv_eq, indicator_of_mem hy, hA y]
    exact nodeQH_pull_eq X om q hVc hVt y
  · rw [indicator_of_notMem hy]
    simp only [NodalSurface.areaHPull, NodalSurface.areaMD]
    rw [(hVC_N y hy).mfderiv_eq, mfderiv_const]
    ext a b
    change (0 : ℝ) = A.om (C.indicator V y) ((0 : E2 →L[ℝ] E) a) ((0 : E2 →L[ℝ] E) b)
    simp

end Area

end GWMemoir

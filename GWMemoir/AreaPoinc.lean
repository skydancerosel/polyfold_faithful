import GWMemoir.AreaHStokes

/-!
# The Poincaré lemma for closed `2`-forms on a model space, and the area

A closed field of antisymmetric bilinear forms `ω` of class `C¹` on a finite dimensional space
`E` is exact: the radial homotopy formula
`λ_p(b) = ∫₀¹ t ω(tp)(p, b) dt`
gives a `C¹` primitive, `Dλ(p) a b - Dλ(p) b a = ω(p) a b`.  The integrand of the difference is
`d/dt (t² ω(tp)(a, b))` by `dω = 0`.

* `areaPoinc_hasFDerivAt`: `λ` is differentiable with `Dλ(p) = ∫₀¹ D_p(t ω(tp) p) dt`.
* `areaPoinc_d`: `Dλ(p) a b - Dλ(p) b a = ω(p) a b`.
* `areaPoincPrim`: the primitive, as an `AreaPrim`.
* `inChart_model_space`: on the model space the chart expression of a form is the form.
* **`NodalSurface.area_eq_zero_of_C1`**: for **every** symplectic form `ω` on `E` (the target
  `Q = E` of the memoir with an arbitrary closed `ω`), the area `∫_C u*ω` of a `C¹` map
  `u : S → E` vanishes on every component.
* `StableMap.not_isUnstableComponent_of_C1`: so a stable map into `(E, ω)` with a `C¹` map has no
  unstable domain component.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology Interval
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- The integrand of the radial primitive: `t ω(tp) p`. -/
def areaPoincF (Ω : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E) (t : ℝ) : E →L[ℝ] ℝ := t • Ω (t • p) p

/-- Its derivative in `p`: `a ↦ t (ω(tp) a + t Dω(tp)(a) p)`. -/
def areaPoincD (Ω : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E) (t : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  t • (Ω (t • p) + t • (fderiv ℝ Ω (t • p)).flip p)

/-- The radial primitive `λ_p = ∫₀¹ t ω(tp) p dt`. -/
def areaPoincLam (Ω : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E) : E →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, areaPoincF Ω p t

/-- The derivative of the radial primitive. -/
def areaPoincLam' (Ω : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, areaPoincD Ω p t

lemma areaPoincD_apply (p : E) (t : ℝ) (a b : E) :
    areaPoincD Ω p t a b = t * (Ω (t • p) a b + t * fderiv ℝ Ω (t • p) a p b) := by
  simp [areaPoincD]
  ring

section Poinc

variable (hΩ : ContDiff ℝ 1 Ω)
include hΩ

lemma areaPoinc_hasFDerivAt_F (t : ℝ) (p : E) :
    HasFDerivAt (fun p => areaPoincF Ω p t) (areaPoincD Ω p t) p := by
  have h1 : HasFDerivAt (fun p : E => t • p) (t • ContinuousLinearMap.id ℝ E) p :=
    (hasFDerivAt_id p).const_smul t
  have h2 : HasFDerivAt (fun p => Ω (t • p)) ((fderiv ℝ Ω (t • p)).comp
      (t • ContinuousLinearMap.id ℝ E)) p :=
    ((hΩ.differentiable one_ne_zero (t • p)).hasFDerivAt).comp p h1
  have h3 := (h2.clm_apply (hasFDerivAt_id p)).const_smul t
  refine h3.congr_fderiv ?_
  ext a b
  simp [areaPoincD]

lemma continuous_areaPoincD : Continuous fun q : E × ℝ => areaPoincD Ω q.1 q.2 := by
  have hs : Continuous fun q : E × ℝ => q.2 • q.1 := continuous_snd.smul continuous_fst
  have hD : Continuous fun q : E × ℝ => fderiv ℝ Ω (q.2 • q.1) :=
    (hΩ.continuous_fderiv one_ne_zero).comp hs
  have hfl : Continuous fun q : E × ℝ => (fderiv ℝ Ω (q.2 • q.1)).flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).continuous.comp hD
  exact continuous_snd.smul ((hΩ.continuous.comp hs).add
    (continuous_snd.smul (hfl.clm_apply continuous_fst)))

lemma continuous_areaPoincF : Continuous fun q : E × ℝ => areaPoincF Ω q.1 q.2 := by
  have hs : Continuous fun q : E × ℝ => q.2 • q.1 := continuous_snd.smul continuous_fst
  exact continuous_snd.smul ((hΩ.continuous.comp hs).clm_apply continuous_fst)

/-- **`λ` is differentiable**, with `Dλ(p) = ∫₀¹ D_p(t ω(tp) p) dt`. -/
theorem areaPoinc_hasFDerivAt (p₀ : E) :
    HasFDerivAt (areaPoincLam Ω) (areaPoincLam' Ω p₀) p₀ := by
  have hK : IsCompact (Metric.closedBall p₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall p₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_areaPoincD hΩ).continuousOn
  have hFt : ∀ p, Continuous fun t => areaPoincF Ω p t := fun p =>
    (continuous_areaPoincF hΩ).comp (continuous_const.prodMk continuous_id)
  have hDt : ∀ p, Continuous fun t => areaPoincD Ω p t := fun p =>
    (continuous_areaPoincD hΩ).comp (continuous_const.prodMk continuous_id)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (Metric.ball_mem_nhds p₀ one_pos) (Eventually.of_forall fun p => (hFt p).aestronglyMeasurable)
    ((hFt p₀).intervalIntegrable 0 1) (hDt p₀).aestronglyMeasurable ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun t ht p hp => hC (p, t) ⟨Metric.ball_subset_closedBall hp, ?_⟩
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · exact Eventually.of_forall fun t _ p _ => areaPoinc_hasFDerivAt_F hΩ t p

lemma continuous_areaPoincLam' : Continuous (areaPoincLam' Ω) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p t => areaPoincD Ω p t) (continuous_areaPoincD hΩ) 0 1

/-- The derivative of `ω` is antisymmetric in its last two arguments. -/
lemma areaPoinc_fderiv_antisymm (hanti : ∀ p a b, Ω p a b = -Ω p b a) (p c a b : E) :
    fderiv ℝ Ω p c a b = -fderiv ℝ Ω p c b a := by
  have hd : HasFDerivAt Ω (fderiv ℝ Ω p) p := (hΩ.differentiable one_ne_zero p).hasFDerivAt
  have h1 : HasFDerivAt (fun q => Ω q a b) (((fderiv ℝ Ω p).flip a).flip b) p := by
    have := (hd.clm_apply (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const b p)
    exact this.congr_fderiv (by ext; simp)
  have h2 : HasFDerivAt (fun q => -Ω q b a) (-((fderiv ℝ Ω p).flip b).flip a) p := by
    have := ((hd.clm_apply (hasFDerivAt_const b p)).clm_apply (hasFDerivAt_const a p)).neg
    exact this.congr_fderiv (by ext; simp)
  have e : (fun q => Ω q a b) = fun q => -Ω q b a := funext fun q => hanti q a b
  rw [e] at h1
  have := congrArg (fun L : E →L[ℝ] ℝ => L c) (h1.unique h2)
  simpa using this

/-- **`dλ = ω`** for `ω` closed and antisymmetric. -/
theorem areaPoinc_d (hanti : ∀ p a b, Ω p a b = -Ω p b a)
    (hclosed : ∀ y a b c, fderiv ℝ Ω y a b c + fderiv ℝ Ω y b c a + fderiv ℝ Ω y c a b = 0)
    (p a b : E) : areaPoincLam' Ω p a b - areaPoincLam' Ω p b a = Ω p a b := by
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
  -- the integrand is `d/dt (t² Ω(tp) a b)`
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
  have hpt : (fun t => areaPoincD Ω p t a b - areaPoincD Ω p t b a) = g' := by
    funext t
    rw [areaPoincD_apply, areaPoincD_apply]
    have hc1 := hclosed (t • p) a p b
    have ha1 := areaPoinc_fderiv_antisymm hΩ hanti (t • p) b p a
    have ha2 := areaPoinc_fderiv_antisymm hΩ hanti (t • p) p b a
    have ha3 := hanti (t • p) b a
    simp only [hg']
    linear_combination t ^ 2 * hc1 - t ^ 2 * ha1 - t ^ 2 * ha2 - t * ha3
  rw [hpt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgd t)
    (hg'c.intervalIntegrable 0 1)]
  simp [hg]

omit hΩ in
/-- **The radial primitive of a closed `C¹` form** as an `AreaPrim`. -/
def areaPoincPrim (hΩ : ContDiff ℝ 1 Ω) (hanti : ∀ p a b, Ω p a b = -Ω p b a)
    (hclosed : ∀ y a b c, fderiv ℝ Ω y a b c + fderiv ℝ Ω y b c a + fderiv ℝ Ω y c a b = 0) :
    AreaPrim E where
  om := Ω
  lam := areaPoincLam Ω
  lam' := areaPoincLam' Ω
  hasDeriv := areaPoinc_hasFDerivAt hΩ
  cont_lam' := continuous_areaPoincLam' hΩ
  cont_om := hΩ.continuous
  d_lam := areaPoinc_d hΩ hanti hclosed

end Poinc

/-! ## Every symplectic form on the model space -/

section Area

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On the model space the chart expression of a field of forms is the field itself. -/
theorem inChart_model_space (σ : F → F →L[ℝ] F →L[ℝ] ℝ) (x₀ : F) : inChart σ x₀ = σ := by
  funext y
  simp only [inChart, tangentCoordChange, tangentBundleCore_coordChange_model_space]
  ext v w
  simp [chartAt_self_eq]

lemma SymplecticForm.contDiff_model (om : SymplecticForm F F) : ContDiff ℝ ∞ om.form := by
  have h := om.smooth 0
  rw [inChart_model_space] at h
  simp only [extChartAt_target, chartAt_self_eq, PartialHomeomorph.refl_partialEquiv,
    PartialEquiv.refl_target, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id_eq,
    id_eq] at h
  exact contDiffOn_univ.1 (by simpa using h)

lemma SymplecticForm.closed_model (om : SymplecticForm F F) (y a b c : F) :
    fderiv ℝ om.form y a b c + fderiv ℝ om.form y b c a + fderiv ℝ om.form y c a b = 0 := by
  have h := om.closed 0 y (by simp [chartAt_self_eq]) a b c
  rwa [inChart_model_space] at h

/-- **The radial primitive of a symplectic form on the model space.** -/
def SymplecticForm.areaPrim (om : SymplecticForm F F) : AreaPrim F :=
  areaPoincPrim (om.contDiff_model.of_le (by simp)) om.antisymm om.closed_model

/-- **The area of a `C¹` map into `(E, ω)` vanishes on every component**, for every symplectic
form `ω` on the model space `E` (closed, with arbitrary coefficients): `∫_C u*ω = 0`. -/
theorem NodalSurface.area_eq_zero_of_C1 {m : ℕ} (X : NodalSurface m) (om : SymplecticForm F F)
    {u : X.S → F} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 u) (x : X.S) : X.area om u x = 0 :=
  X.area_eq_zero_of_prim om.areaPrim rfl hu x

/-- **A stable map into `(E, ω)` with a `C¹` map has no unstable domain component**: the area of
every component vanishes, so the condition `∫_C u*ω > 0` of Definition 1.4 on the unstable
components can only hold when there are none. -/
theorem StableMap.not_isUnstableComponent_of_C1 {om : SymplecticForm F F} {m k : ℕ} {δ : ℝ}
    (α : StableMap om m k δ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 α.u) (x : α.dom.S) :
    ¬ α.dom.IsUnstableComponent x := fun h => by
  have := α.stable x h
  rw [α.dom.area_eq_zero_of_C1 om hu] at this
  exact lt_irrefl _ this

end Area

end GWMemoir

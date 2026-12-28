import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Two families of weighted sheets with the same weighted oriented tangents have the same integrals

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.4 and 9.5: the integral of a form over a weighted branched
suborbifold is locally `Σ σᵢ ∫_{Mᵢ} η`, and it does not depend on the choice of the sheets `Mᵢ`. Here this comparison is written in one
normed space `E`, for sheets which are given by parametrizations. In this form it compares the sheets of a face with the products of the
sheets of the floors (Fish–Hofer, arXiv 1808.07147, for the faces): a sheet of the face need not lie in one product.

* `Sheet m E`: a parametrized oriented sheet of dimension `m` in `E`: an injective map `φ` on a measurable set of `ℝᵐ`, differentiable
  within this set, with an inverse which is differentiable within the sheet, and a sign. All dimensions `m ≥ 0` are allowed; for `m = 0` a
  sheet is a point with a sign. Graph charts give such sheets, with a linear inverse, also for sheets with boundary and corners.
* `Sheet.integ S η K = ∫_{S ∩ K} η`, `Sheet.posFrames S y`: the positively oriented frames of the tangent space of `S` at `y`.
* `Sheet.ae_posFrames`: at almost every point which two sheets have in common they have the same tangent space.
* **`Sheet.sum_integ_eq`**: two finite families of weighted sheets with the same weighted oriented tangents outside a null set have the
  same integrals.
* `Sheet.integrableOn_of_isCompact`: the integrability for continuous forms and compact parts of the sheets.
* `Sheet.ofGraph`: graphs over measurable sets; `Sheet.integ_cut`: the comparison for a sheet which is cut into two parts.
-/

open MeasureTheory Set Topology

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ℝᵐ`, the space of the parameters. -/
abbrev Par (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The standard basis of `ℝᵐ`. -/
noncomputable def parBasis (m : ℕ) : Module.Basis (Fin m) ℝ (Par m) := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis

variable (E) in
/-- **A parametrized oriented sheet** of dimension `m` in `E`. The orientation is the one of the parametrization, multiplied by the sign
`sgn`, which may depend on the point. -/
structure Sheet (m : ℕ) where
  /-- The domain of the parameters. -/
  dom : Set (Par m)
  /-- The parametrization. -/
  φ : Par m → E
  /-- Its derivative. -/
  dφ : Par m → Par m →L[ℝ] E
  /-- The inverse of the parametrization. -/
  inv : E → Par m
  /-- The sign of the parametrization with respect to the orientation. -/
  sgn : Par m → ℝ
  measurableSet_dom : MeasurableSet dom
  hasFDerivWithinAt : ∀ u ∈ dom, HasFDerivWithinAt φ (dφ u) dom u
  inv_φ : ∀ u ∈ dom, inv (φ u) = u
  differentiable_inv : ∀ u ∈ dom, DifferentiableWithinAt ℝ inv (φ '' dom) (φ u)
  sgn_eq : ∀ u ∈ dom, sgn u = 1 ∨ sgn u = -1

namespace Sheet

variable {m : ℕ}

/-- The points of the sheet. -/
def carrier (S : Sheet E m) : Set E := S.φ '' S.dom

/-- The parameters of the points of `K`. -/
def par (S : Sheet E m) (K : Set E) : Set (Par m) := S.dom ∩ S.φ ⁻¹' K

/-- The frame of the tangent space given by the parametrization. -/
noncomputable def frame (S : Sheet E m) (u : Par m) : Fin m → E := fun i => S.dφ u (parBasis m i)

/-- The density of `η` in the parameters. -/
noncomputable def dens (S : Sheet E m) (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) (u : Par m) : ℝ := S.sgn u * η (S.φ u) (S.frame u)

/-- **The integral `∫_{S ∩ K} η`.** -/
noncomputable def integ (S : Sheet E m) (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) (K : Set E) : ℝ := ∫ u in S.par K, S.dens η u

/-- **The positively oriented frames** of the tangent space of `S` at the point `y`. For `m = 0` there is only the empty frame, which is
positive if the sign of the point is `1`. -/
def posFrames (S : Sheet E m) (y : E) : Set (Fin m → E) :=
  {v | ∃ u ∈ S.dom, S.φ u = y ∧ ∃ L : Par m →L[ℝ] Par m, 0 < S.sgn u * L.det ∧ v = fun i => S.dφ u (L (parBasis m i))}

/-- A set which meets the sheet in a set of measure zero. -/
def IsNull (S : Sheet E m) (Z : Set E) : Prop := volume (S.par Z) = 0

variable (S S' : Sheet E m)

theorem continuousOn_φ : ContinuousOn S.φ S.dom := fun u hu => (S.hasFDerivWithinAt u hu).continuousWithinAt

theorem injOn_φ : InjOn S.φ S.dom := fun u hu v hv h => by rw [← S.inv_φ u hu, h, S.inv_φ v hv]

variable [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_carrier : MeasurableSet S.carrier := S.measurableSet_dom.image_of_continuousOn_injOn S.continuousOn_φ S.injOn_φ

theorem measurableSet_par {K : Set E} (hK : MeasurableSet K) : MeasurableSet (S.par K) := by
  have h : S.par K = Subtype.val '' ((fun u : S.dom => S.φ u) ⁻¹' K) := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨u, h1⟩, h2, rfl⟩
    · rintro ⟨⟨u, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩
  rw [h]
  exact S.measurableSet_dom.subtype_image ((continuousOn_iff_continuous_domRestrict.1 S.continuousOn_φ).measurable hK)

end Sheet

/-! ## 1. A derivative of the zero function -/

/-- A derivative within a measurable set of a function which vanishes on this set is zero at almost every point of the set, although
derivatives within a set need not be unique. -/
theorem ae_eq_zero_of_hasFDerivWithinAt {m : ℕ} {s : Set (Par m)} (hs : MeasurableSet s) {D : Par m → Par m →L[ℝ] E}
    (h : ∀ u ∈ s, HasFDerivWithinAt (fun _ => (0 : E)) (D u) s u) : ∀ᵐ u ∂volume.restrict s, D u = 0 := by
  have h0 : ∀ u, ∃ f : Par m →L[ℝ] Par m, (u ∈ s → HasFDerivWithinAt (fun _ => (0 : Par m)) f s u) ∧ (f = 0 → D u = 0) := by
    intro u
    by_cases hD : D u = 0
    · exact ⟨0, fun _ => hasFDerivWithinAt_const _ _ _, fun _ => hD⟩
    · obtain ⟨e, he⟩ : ∃ e, D u e ≠ 0 := by
        by_contra hc; push Not at hc; exact hD (ContinuousLinearMap.ext hc)
      obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) he
      refine ⟨(l.comp (D u)).smulRight e, fun hu => ?_, fun hf => ?_⟩
      · have h1 := (((l.comp (D u)).smulRight e).hasFDerivAt (x := u)).hasFDerivWithinAt (s := s)
        have h2 := (((ContinuousLinearMap.smulRight l e).hasFDerivAt (x := (0 : E))).comp_hasFDerivWithinAt u (h u hu))
        refine (h2.congr_fderiv ?_).congr (fun _ _ => by simp) (by simp)
        ext; simp
      · have h1 := congrArg (fun f : Par m →L[ℝ] Par m => f e) hf
        have h2 : l (D u e) • e = 0 := by simpa using h1
        rcases smul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hl
        · exact absurd (by rw [h3, map_zero]) he
  choose f hf hf0 using h0
  have ha : ApproximatesLinearOn (fun _ : Par m => (0 : Par m)) (0 : Par m →L[ℝ] Par m) s 0 := fun x _ y _ => by simp
  filter_upwards [ha.norm_fderiv_sub_le volume hs f fun u hu => hf u hu] with u hu
  refine hf0 u ?_
  simpa using hu

namespace Sheet

/-! ## 2. The common points of two sheets -/

variable {m : ℕ} (S S' : Sheet E m)

/-- The parameters in `S'` of the points of `S`. -/
def trans (u : Par m) : Par m := S'.inv (S.φ u)

/-- The derivative of the change of parameters. -/
noncomputable def dtrans (u : Par m) : Par m →L[ℝ] Par m := (fderivWithin ℝ S'.inv S'.carrier (S.φ u)).comp (S.dφ u)

variable {S S'}

theorem trans_mem {u : Par m} (hu : S.φ u ∈ S'.carrier) : S.trans S' u ∈ S'.dom ∧ S'.φ (S.trans S' u) = S.φ u := by
  obtain ⟨v, hv, h⟩ := hu
  have h1 : S.trans S' u = v := by rw [trans, ← h, S'.inv_φ v hv]
  rw [h1]; exact ⟨hv, h⟩

theorem hasFDerivWithinAt_trans {u : Par m} {s : Set (Par m)} (hs : s ⊆ S.par S'.carrier) (hu : u ∈ s) :
    HasFDerivWithinAt (S.trans S') (S.dtrans S' u) s u := by
  have h1 : DifferentiableWithinAt ℝ S'.inv S'.carrier (S.φ u) := by
    obtain ⟨v, hv, h⟩ := (hs hu).2
    rw [← h]; exact S'.differentiable_inv v hv
  exact h1.hasFDerivWithinAt.comp u ((S.hasFDerivWithinAt u (hs hu).1).mono fun v hv => (hs hv).1) fun v hv => (hs hv).2

theorem injOn_trans : InjOn (S.trans S') (S.par S'.carrier) := fun u hu v hv h =>
  S.injOn_φ hu.1 hv.1 (by rw [← (trans_mem hu.2).2, h, (trans_mem hv.2).2])

variable [MeasurableSpace E] [BorelSpace E]

/-- The derivative of the inverse is a left inverse of the derivative at almost every point. -/
theorem ae_left_inverse (S S' : Sheet E m) : ∀ᵐ u ∂volume.restrict (S.par S'.carrier),
    (fderivWithin ℝ S.inv S.carrier (S.φ u)).comp (S.dφ u) = ContinuousLinearMap.id ℝ (Par m) := by
  have h2 : ∀ᵐ u ∂volume.restrict (S.par S'.carrier), (fderivWithin ℝ S.inv S.carrier (S.φ u)).comp (S.dφ u) - ContinuousLinearMap.id ℝ (Par m) = 0 := by
    refine ae_eq_zero_of_hasFDerivWithinAt (S.measurableSet_par S'.measurableSet_carrier) fun u hu => ?_
    have h3 := (S.differentiable_inv u hu.1).hasFDerivWithinAt.comp u ((S.hasFDerivWithinAt u hu.1).mono (fun v hv => hv.1 : S.par S'.carrier ⊆ S.dom))
      fun v hv => mem_image_of_mem _ hv.1
    refine (h3.sub (hasFDerivWithinAt_id u _)).congr (fun v hv => ?_) ?_
    · simp [S.inv_φ v hv.1]
    · simp [S.inv_φ u hu.1]
  filter_upwards [h2] with u hu using sub_eq_zero.1 hu

/-- **At almost every common point two sheets have the same tangent space**: the derivative of the one parametrization is the derivative
of the other one composed with the derivative of the change of parameters, which is invertible. -/
theorem ae_dtrans (S S' : Sheet E m) : ∀ᵐ u ∂volume.restrict (S.par S'.carrier),
    S.dφ u = (S'.dφ (S.trans S' u)).comp (S.dtrans S' u) ∧ (S.dtrans S' u).det ≠ 0 := by
  have hA := S.measurableSet_par S'.measurableSet_carrier
  have h1 : ∀ᵐ u ∂volume.restrict (S.par S'.carrier), S.dφ u - (S'.dφ (S.trans S' u)).comp (S.dtrans S' u) = 0 := by
    refine ae_eq_zero_of_hasFDerivWithinAt hA fun u hu => ?_
    have h2 := (S.hasFDerivWithinAt u hu.1).mono (fun v hv => hv.1 : S.par S'.carrier ⊆ S.dom)
    have h3 := (S'.hasFDerivWithinAt _ (trans_mem hu.2).1).comp u (hasFDerivWithinAt_trans subset_rfl hu) fun v hv => (trans_mem hv.2).1
    refine (h2.sub h3).congr (fun v hv => ?_) ?_
    · simp [(trans_mem hv.2).2]
    · simp [(trans_mem hu.2).2]
  filter_upwards [h1, ae_left_inverse S S'] with u h1 h2
  have h1 := sub_eq_zero.1 h1
  refine ⟨h1, fun h0 => ?_⟩
  have h3 : (fderivWithin ℝ S.inv S.carrier (S.φ u) ∘L S'.dφ (S.trans S' u)) ∘L S.dtrans S' u = ContinuousLinearMap.id ℝ (Par m) := by
    rw [ContinuousLinearMap.comp_assoc, ← h1]; exact h2
  have h4 := congrArg (fun L : Par m →L[ℝ] Par m => LinearMap.det (L : Par m →ₗ[ℝ] Par m)) h3
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h4
  rw [show LinearMap.det (S.dtrans S' u : Par m →ₗ[ℝ] Par m) = 0 from h0, mul_zero] at h4
  exact zero_ne_one (h4.trans LinearMap.det_id)

/-- The derivative of the parametrization is injective at almost every point. -/
theorem ae_injective (S : Sheet E m) : ∀ᵐ u ∂volume.restrict (S.par S.carrier), Function.Injective (S.dφ u) := by
  filter_upwards [ae_left_inverse S S] with u hu
  exact Function.LeftInverse.injective (g := fderivWithin ℝ S.inv S.carrier (S.φ u)) fun x => congrArg (fun L : Par m →L[ℝ] Par m => L x) hu

/-! ## 3. The densities and the positive frames at the common points -/

/-- The sign `±1` of the orientation of `S'` with respect to the parametrization of `S`, at a common point. -/
noncomputable def rel (S S' : Sheet E m) (u : Par m) : ℝ := S'.sgn (S.trans S' u) * SignType.sign (S.dtrans S' u).det

/-- The frames of the tangent space of `S` at `φ u` which are positive up to the sign `ε`. -/
def signedFrames (S : Sheet E m) (u : Par m) (ε : ℝ) : Set (Fin m → E) :=
  {v | ∃ L : Par m →L[ℝ] Par m, 0 < ε * L.det ∧ v = fun i => S.dφ u (L (parBasis m i))}

omit [MeasurableSpace E] [BorelSpace E] in
theorem rel_eq {u : Par m} (hu : S.φ u ∈ S'.carrier) (hd : (S.dtrans S' u).det ≠ 0) : S.rel S' u = 1 ∨ S.rel S' u = -1 := by
  unfold rel
  rcases S'.sgn_eq _ (trans_mem hu).1 with h | h <;> rcases lt_or_gt_of_ne hd with h' | h' <;> simp [h, h']

omit [MeasurableSpace E] [BorelSpace E] in
/-- The change of variables for the density. -/
theorem dens_trans (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {u : Par m} (hu : S.φ u ∈ S'.carrier) (h : S.dφ u = (S'.dφ (S.trans S' u)).comp (S.dtrans S' u)) :
    |(S.dtrans S' u).det| * S'.dens η (S.trans S' u) = S.rel S' u * η (S.φ u) (S.frame u) := by
  set g : Par m [⋀^Fin m]→ₗ[ℝ] ℝ := (η (S.φ u)).compLinearMap (S'.dφ (S.trans S' u) : Par m →ₗ[ℝ] E)
  have h1 : η (S.φ u) (S.frame u) = (S.dtrans S' u).det * g (parBasis m) := by
    have h2 : η (S.φ u) (S.frame u) = g ((S.dtrans S' u : Par m →ₗ[ℝ] Par m) ∘ parBasis m) := by
      unfold frame; rw [h]; rfl
    rw [h2, g.eq_smul_basis_det (parBasis m), AlternatingMap.smul_apply, AlternatingMap.smul_apply, Module.Basis.det_comp, Module.Basis.det_self, smul_eq_mul, smul_eq_mul]
    change _ * (LinearMap.det _ * 1) = LinearMap.det _ * _
    ring
  have h3 : S'.dens η (S.trans S' u) = S'.sgn (S.trans S' u) * g (parBasis m) := by
    unfold dens; rw [(trans_mem hu).2]; rfl
  rw [h1, h3, rel, ← sign_mul_self (S.dtrans S' u).det]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem posFrames_eq {u : Par m} (hu : S.φ u ∈ S'.carrier) (h : S.dφ u = (S'.dφ (S.trans S' u)).comp (S.dtrans S' u)) (hd : (S.dtrans S' u).det ≠ 0) :
    S'.posFrames (S.φ u) = S.signedFrames u (S.rel S' u) := by
  have hs : ∀ d : ℝ, d ≠ 0 → 0 < (SignType.sign d : ℝ) * d := fun d hd => by rw [sign_mul_self]; exact abs_pos.2 hd
  have hs2 : ((SignType.sign (S.dtrans S' u).det : ℝ)) * (S.dtrans S' u).det⁻¹ > 0 := by
    have h1 := hs _ hd
    have h2 : (SignType.sign (S.dtrans S' u).det : ℝ) * (S.dtrans S' u).det⁻¹ = (SignType.sign (S.dtrans S' u).det : ℝ) * (S.dtrans S' u).det * ((S.dtrans S' u).det⁻¹) ^ 2 := by
      field_simp
    rw [h2]; positivity
  ext v
  constructor
  · rintro ⟨w, hw, hw1, L, hL, rfl⟩
    obtain rfl : w = S.trans S' u := by rw [trans, ← hw1, S'.inv_φ w hw]
    let T := (S.dtrans S' u).toContinuousLinearEquivOfDetNeZero hd
    have hT : ∀ x, S.dtrans S' u (T.symm x) = x := fun x => T.apply_symm_apply x
    refine ⟨(T.symm : Par m →L[ℝ] Par m).comp L, ?_, ?_⟩
    · have h1 : ((T.symm : Par m →L[ℝ] Par m).comp L).det = (S.dtrans S' u).det⁻¹ * L.det := by
        have h2 : (S.dtrans S' u).comp ((T.symm : Par m →L[ℝ] Par m).comp L) = L := by ext1 x; exact hT _
        have h3 : (S.dtrans S' u).det * ((T.symm : Par m →L[ℝ] Par m).comp L).det = L.det := by
          conv_rhs => rw [← h2]
          exact (LinearMap.det_comp _ _).symm
        rw [← h3]; field_simp
      rw [h1, rel]
      have h4 := mul_pos hs2 hL
      linarith [h4, show (SignType.sign (S.dtrans S' u).det : ℝ) * (S.dtrans S' u).det⁻¹ * (S'.sgn (S.trans S' u) * L.det) =
        S'.sgn (S.trans S' u) * SignType.sign (S.dtrans S' u).det * ((S.dtrans S' u).det⁻¹ * L.det) by ring]
    · funext i
      rw [h]
      exact (congrArg (S'.dφ (S.trans S' u)) (hT _)).symm
  · rintro ⟨L, hL, rfl⟩
    refine ⟨S.trans S' u, (trans_mem hu).1, (trans_mem hu).2, (S.dtrans S' u).comp L, ?_, by rw [h]; rfl⟩
    have h1 : ((S.dtrans S' u).comp L).det = (S.dtrans S' u).det * L.det := LinearMap.det_comp _ _
    rw [h1]
    rw [rel] at hL
    have h2 : S'.sgn (S.trans S' u) * ((S.dtrans S' u).det * L.det) = |(S.dtrans S' u).det| * (S'.sgn (S.trans S' u) * SignType.sign (S.dtrans S' u).det * L.det) := by
      conv_lhs => rw [← sign_mul_abs (S.dtrans S' u).det]
      ring
    rw [h2]
    exact mul_pos (abs_pos.2 hd) hL

omit [MeasurableSpace E] [BorelSpace E] in
/-- The two orientations of a tangent space have different sets of positive frames, also in dimension `0`. -/
theorem signedFrames_ne {u : Par m} (hu : Function.Injective (S.dφ u)) : S.signedFrames u 1 ≠ S.signedFrames u (-1) := by
  intro h
  have h1 : S.frame u ∈ S.signedFrames u 1 := ⟨ContinuousLinearMap.id ℝ _, by simp [ContinuousLinearMap.det], rfl⟩
  rw [h] at h1
  obtain ⟨L, hL, h2⟩ := h1
  have h3 : (L : Par m →ₗ[ℝ] Par m) = LinearMap.id := (parBasis m).ext fun i => (hu (congrFun h2 i)).symm
  have h4 : L.det = 1 := by unfold ContinuousLinearMap.det; rw [h3, LinearMap.det_id]
  rw [h4] at hL; linarith

/-- **At almost every common point** the positive frames of `S'` are those of `S` up to the sign `rel`. -/
theorem ae_posFrames (S S' : Sheet E m) : ∀ᵐ u ∂volume.restrict (S.par S'.carrier),
    S'.posFrames (S.φ u) = S.signedFrames u (S.rel S' u) ∧ (S.rel S' u = 1 ∨ S.rel S' u = -1) := by
  filter_upwards [ae_dtrans S S', ae_restrict_mem (S.measurableSet_par S'.measurableSet_carrier)] with u h hu
  exact ⟨posFrames_eq hu.2 h.1 h.2, rel_eq hu.2 h.2⟩

/-! ## 4. Integrals over common parts -/

omit [MeasurableSpace E] [BorelSpace E] in
theorem trans_image {B : Set E} (h : B ⊆ S.carrier) (h' : B ⊆ S'.carrier) : S.trans S' '' S.par B = S'.par B := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 := trans_mem (h' hu.2)
    exact ⟨h1.1, by change S'.φ _ ∈ B; rw [h1.2]; exact hu.2⟩
  · rintro ⟨hv, hB⟩
    obtain ⟨u, hu, h1⟩ := h hB
    exact ⟨u, ⟨hu, by change S.φ u ∈ B; rw [h1]; exact hB⟩, by rw [trans, h1, S'.inv_φ v hv]⟩

/-- **The integral over a common part of two sheets**, read in the parameters of the first one. -/
theorem integ_eq_rel (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {B : Set E} (hB : MeasurableSet B) (h : B ⊆ S.carrier) (h' : B ⊆ S'.carrier) :
    S'.integ η B = ∫ u in S.par B, S.rel S' u * η (S.φ u) (S.frame u) := by
  have hs : S.par B ⊆ S.par S'.carrier := fun u hu => ⟨hu.1, h' hu.2⟩
  unfold integ
  rw [← trans_image h h', integral_image_eq_integral_abs_det_fderiv_smul volume (S.measurableSet_par hB) (fun u hu => hasFDerivWithinAt_trans hs hu) (injOn_trans.mono hs)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (ae_dtrans S S'), ae_restrict_mem (S.measurableSet_par hB)] with u h1 hu
  exact dens_trans η (h' hu.2) h1.1

theorem integrableOn_rel (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {B : Set E} (hB : MeasurableSet B) (h : B ⊆ S.carrier) (h' : B ⊆ S'.carrier)
    (hi : IntegrableOn (S'.dens η) (S'.par B)) : IntegrableOn (fun u => S.rel S' u * η (S.φ u) (S.frame u)) (S.par B) := by
  have hs : S.par B ⊆ S.par S'.carrier := fun u hu => ⟨hu.1, h' hu.2⟩
  rw [← trans_image h h', integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (S.measurableSet_par hB) (fun u hu => hasFDerivWithinAt_trans hs hu) (injOn_trans.mono hs)] at hi
  refine hi.congr ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (ae_dtrans S S'), ae_restrict_mem (S.measurableSet_par hB)] with u h1 hu
  exact dens_trans η (h' hu.2) h1.1

omit [BorelSpace E] [MeasurableSpace E] in
theorem integ_eq_zero_of_disjoint (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {B : Set E} (h : Disjoint B S.carrier) : S.integ η B = 0 := by
  have h1 : S.par B = ∅ := eq_empty_of_forall_notMem fun u hu => disjoint_left.1 h hu.2 (mem_image_of_mem _ hu.1)
  rw [integ, h1, Measure.restrict_empty, integral_zero_measure]

/-! ## 5. The comparison -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Classical in
/-- **The weighted oriented tangents** of the family at the point `y`: the function which assigns to an oriented `m`-plane, given by the set
of its positive frames, the sum of the weights of the sheets through `y` with this oriented tangent space. -/
noncomputable def tangentWeight (M : ι → Sheet E m) (σ : ι → ℝ) (y : E) (T : Set (Fin m → E)) : ℝ :=
  ∑ i, if y ∈ (M i).carrier ∧ (M i).posFrames y = T then σ i else 0

/-- The points which lie exactly in the sheets with number in `s`. -/
def stratum (M : ι → Sheet E m) (s : Finset ι) : Set E := {y | ∀ i, y ∈ (M i).carrier ↔ i ∈ s}

theorem measurableSet_stratum (M : ι → Sheet E m) (s : Finset ι) : MeasurableSet (stratum M s) := by
  have h : stratum M s = ⋂ i, {y | y ∈ (M i).carrier ↔ i ∈ s} := by ext y; simp [stratum]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ s
  · simpa [hi] using (M i).measurableSet_carrier
  · have h1 : {y | y ∈ (M i).carrier ↔ i ∈ s} = (M i).carrierᶜ := by ext y; simp [hi]
    rw [h1]; exact (M i).measurableSet_carrier.compl

theorem integ_eq_sum_stratum (M : ι → Sheet E m) (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {K : Set E} (hK : MeasurableSet K) (i : ι)
    (hi : IntegrableOn ((M i).dens η) ((M i).par K)) : (M i).integ η K = ∑ s : Finset ι, (M i).integ η (K ∩ stratum M s) := by
  classical
  have h : (M i).par K = ⋃ s : Finset ι, (M i).par (K ∩ stratum M s) := by
    ext u
    simp only [par, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Finset.univ.filter fun j => (M i).φ u ∈ (M j).carrier, h1, h2, fun j => by simp⟩
    · rintro ⟨s, h1, h2, -⟩; exact ⟨h1, h2⟩
  unfold integ
  rw [h, integral_iUnion_fintype (fun s => (M i).measurableSet_par (hK.inter (measurableSet_stratum M s))) ?_ ?_]
  · intro s t hst
    refine disjoint_left.2 fun u hu hu' => hst (Finset.ext fun j => ?_)
    exact (hu.2.2 j).symm.trans (hu'.2.2 j)
  · exact fun s => hi.mono_set fun u hu => ⟨hu.1, hu.2.1⟩

/-- **A family of weighted sheets whose weighted oriented tangents vanish outside a null set has the integral zero.** -/
theorem sum_integ_eq_zero (M : ι → Sheet E m) (σ : ι → ℝ) {Z : Set E} (hZ : ∀ i, (M i).IsNull Z)
    (h : ∀ y ∉ Z, ∀ T, tangentWeight M σ y T = 0) (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {K : Set E} (hK : MeasurableSet K)
    (hi : ∀ i, IntegrableOn ((M i).dens η) ((M i).par K)) : ∑ i, σ i * (M i).integ η K = 0 := by
  classical
  simp only [fun i => integ_eq_sum_stratum M η hK i (hi i), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hB := hK.inter (measurableSet_stratum M s)
  have h0 : ∀ i ∉ s, (M i).integ η (K ∩ stratum M s) = 0 := fun i hs => integ_eq_zero_of_disjoint η (disjoint_left.2 fun y hy hy' => hs ((hy.2 i).1 hy'))
  have hc : ∀ i ∈ s, K ∩ stratum M s ⊆ (M i).carrier := fun i hs y hy => (hy.2 i).2 hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · exact Finset.sum_eq_zero fun i _ => by rw [h0 i (Finset.notMem_empty i), mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hs => by rw [h0 i hs, mul_zero]]
  have h1 : ∀ i ∈ s, σ i * (M i).integ η (K ∩ stratum M s) = ∫ u in (M k).par (K ∩ stratum M s), σ i * ((M k).rel (M i) u * η ((M k).φ u) ((M k).frame u)) := fun i hs => by
    rw [integ_eq_rel η hB (hc k hk) (hc i hs), integral_const_mul]
  rw [Finset.sum_congr rfl h1, ← integral_finsetSum]
  swap
  · exact fun i hs => (integrableOn_rel η hB (hc k hk) (hc i hs) ((hi i).mono_set fun u hu => ⟨hu.1, hu.2.1⟩)).const_mul _
  refine integral_eq_zero_of_ae ?_
  have h2 : ∀ i ∈ s, ∀ᵐ u ∂volume.restrict ((M k).par (K ∩ stratum M s)),
      (M i).posFrames ((M k).φ u) = (M k).signedFrames u ((M k).rel (M i) u) ∧ ((M k).rel (M i) u = 1 ∨ (M k).rel (M i) u = -1) := fun i hs =>
    ae_restrict_of_ae_restrict_of_subset (fun u hu => ⟨hu.1, hc i hs hu.2⟩ : (M k).par (K ∩ stratum M s) ⊆ (M k).par (M i).carrier) (ae_posFrames (M k) (M i))
  have h3 : ∀ᵐ u ∂volume.restrict ((M k).par (K ∩ stratum M s)), Function.Injective ((M k).dφ u) :=
    ae_restrict_of_ae_restrict_of_subset (fun u hu => ⟨hu.1, hc k hk hu.2⟩ : (M k).par (K ∩ stratum M s) ⊆ (M k).par (M k).carrier) (ae_injective (M k))
  have h4 : ∀ᵐ u ∂volume.restrict ((M k).par (K ∩ stratum M s)), (M k).φ u ∉ Z := by
    rw [ae_restrict_iff' ((M k).measurableSet_par hB)]
    have h5 : ∀ᵐ u : Par m, u ∉ (M k).par Z := measure_eq_zero_iff_ae_notMem.1 (hZ k)
    filter_upwards [h5] with u hu hu' hz using hu ⟨hu'.1, hz⟩
  filter_upwards [(Finset.eventually_all s).2 h2, h3, h4, ae_restrict_mem ((M k).measurableSet_par hB)] with u h2 h3 h4 hu
  have hne := signedFrames_ne (S := M k) h3
  have hw : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∑ i ∈ s, (if (M k).rel (M i) u = ε then σ i else 0) = 0 := by
    intro ε hε
    refine Eq.trans ?_ (h _ h4 ((M k).signedFrames u ε))
    rw [tangentWeight, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hs => if_neg fun hc => hs ((hu.2.2 i).1 hc.1)]
    refine Finset.sum_congr rfl fun i hs => if_congr ?_ rfl rfl
    rw [(h2 i hs).1]
    constructor
    · intro he; exact ⟨hc i hs hu.2, by rw [he]⟩
    · rintro ⟨-, he⟩
      rcases (h2 i hs).2 with h6 | h6 <;> rcases hε with rfl | rfl <;> rw [h6] at he ⊢
      · exact absurd he hne
      · exact absurd he.symm hne
  have h7 : ∑ i ∈ s, σ i * (M k).rel (M i) u = 0 := by
    have h8 : ∀ i ∈ s, σ i * (M k).rel (M i) u = (if (M k).rel (M i) u = 1 then σ i else 0) - if (M k).rel (M i) u = -1 then σ i else 0 := fun i hs => by
      rcases (h2 i hs).2 with h6 | h6 <;> rw [h6] <;> norm_num
    rw [Finset.sum_congr rfl h8, Finset.sum_sub_distrib, hw 1 (Or.inl rfl), hw (-1) (Or.inr rfl), sub_zero]
  simp only [← mul_assoc, ← Finset.sum_mul, h7, zero_mul, Pi.zero_apply]

/-- **Two families of weighted sheets with the same weighted oriented tangents have the same integrals** (2021, §9.5: the local integral of
a form does not depend on the branching structure). The tangents need to agree only outside a set `Z` which meets each of the sheets in a
null set, and `η` needs to be integrable over the part `K` of each sheet. -/
theorem sum_integ_eq (M : ι → Sheet E m) (σ : ι → ℝ) (N : κ → Sheet E m) (τ : κ → ℝ) {Z : Set E} (hZ : ∀ i, (M i).IsNull Z) (hZ' : ∀ j, (N j).IsNull Z)
    (h : ∀ y ∉ Z, tangentWeight M σ y = tangentWeight N τ y) (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {K : Set E} (hK : MeasurableSet K)
    (hi : ∀ i, IntegrableOn ((M i).dens η) ((M i).par K)) (hj : ∀ j, IntegrableOn ((N j).dens η) ((N j).par K)) :
    ∑ i, σ i * (M i).integ η K = ∑ j, τ j * (N j).integ η K := by
  have h1 := sum_integ_eq_zero (Sum.elim M N) (Sum.elim σ fun j => -τ j) (Z := Z) (Sum.rec hZ hZ') (fun y hy T => by
    have h2 : tangentWeight (Sum.elim M N) (Sum.elim σ fun j => -τ j) y T = tangentWeight M σ y T - tangentWeight N τ y T := by
      unfold tangentWeight
      rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      by_cases hc : y ∈ (N j).carrier ∧ (N j).posFrames y = T
      · exact (if_pos hc).trans (congrArg Neg.neg (if_pos hc).symm)
      · exact (if_neg hc).trans (neg_zero.symm.trans (congrArg Neg.neg (if_neg hc).symm))
    rw [h2, h y hy, sub_self]) η hK (Sum.rec hi hj)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at h1
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- A continuous form is integrable over a part of a sheet which lies in a compact part of it, if the derivative of the parametrization is
continuous. -/
theorem integrableOn_of_isCompact (S : Sheet E m) (hd : ContinuousOn S.dφ S.dom) (hs : ContinuousOn S.sgn S.dom) {η : E → E [⋀^Fin m]→L[ℝ] ℝ} (hη : Continuous η)
    {K : Set E} {C : Set (Par m)} (hC : IsCompact C) (hCd : C ⊆ S.dom) (hK : S.par K ⊆ C) :
    IntegrableOn (S.dens fun y => (η y).toAlternatingMap) (S.par K) := by
  refine (ContinuousOn.integrableOn_compact hC ?_).mono_set hK
  have h1 : ContinuousOn (fun u => S.frame u) C := continuousOn_pi.2 fun i => (hd.mono hCd).clm_apply continuousOn_const
  have h2 : ContinuousOn (fun u => η (S.φ u) (S.frame u)) C := ContinuousOn.eval (hη.comp_continuousOn (S.continuousOn_φ.mono hCd)) h1
  exact (hs.mono hCd).mul h2

/-! ## 6. Graphs, and a sheet which is cut into two parts -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A graph** `u ↦ φ u` over a measurable set, that is, a differentiable map with a linear left inverse `p`; the graph charts of a
submanifold with boundary and corners are of this form. -/
def ofGraph {dom : Set (Par m)} (hd : MeasurableSet dom) (φ : Par m → E) (dφ : Par m → Par m →L[ℝ] E) (h : ∀ u ∈ dom, HasFDerivWithinAt φ (dφ u) dom u)
    (p : E →L[ℝ] Par m) (hp : ∀ u ∈ dom, p (φ u) = u) (sgn : Par m → ℝ) (hs : ∀ u ∈ dom, sgn u = 1 ∨ sgn u = -1) : Sheet E m where
  dom := dom
  φ := φ
  dφ := dφ
  inv := p
  sgn := sgn
  measurableSet_dom := hd
  hasFDerivWithinAt := h
  inv_φ := hp
  differentiable_inv _ _ := p.differentiableAt.differentiableWithinAt
  sgn_eq := hs

/-- The part of the sheet `S` with parameters in `A`. -/
def cut (S : Sheet E m) {A : Set (Par m)} (hA : MeasurableSet A) : Sheet E m where
  dom := S.dom ∩ A
  φ := S.φ
  dφ := S.dφ
  inv := S.inv
  sgn := S.sgn
  measurableSet_dom := S.measurableSet_dom.inter hA
  hasFDerivWithinAt u hu := (S.hasFDerivWithinAt u hu.1).mono inter_subset_left
  inv_φ u hu := S.inv_φ u hu.1
  differentiable_inv u hu := (S.differentiable_inv u hu.1).mono (image_mono inter_subset_left)
  sgn_eq u hu := S.sgn_eq u hu.1

omit [MeasurableSpace E] [BorelSpace E] in
/-- A sheet and the two parts into which it is cut have the same weighted oriented tangents, although no part is the whole sheet. -/
theorem tangentWeight_cut (S : Sheet E m) {A : Set (Par m)} (hA : MeasurableSet A) (y : E) :
    tangentWeight (fun _ : Unit => S) (fun _ => 1) y = tangentWeight (fun b : Bool => bif b then S.cut hA else S.cut hA.compl) (fun _ => 1) y := by
  classical
  have h : ∀ {B : Set (Par m)} (hB : MeasurableSet B) {u : Par m}, u ∈ S.dom → S.φ u = y →
      ((y ∈ (S.cut hB).carrier ↔ u ∈ B) ∧ (u ∈ B → (S.cut hB).posFrames y = S.posFrames y)) := by
    intro B hB u hu hy
    have h1 : ∀ v ∈ S.dom, S.φ v = y → v = u := fun v hv hv' => S.injOn_φ hv hu (hv'.trans hy.symm)
    refine ⟨⟨?_, fun hB => ⟨u, ⟨hu, hB⟩, hy⟩⟩, fun hB => ?_⟩
    · rintro ⟨v, hv, hv'⟩; exact h1 v hv.1 hv' ▸ hv.2
    · ext w
      constructor
      · rintro ⟨v, hv, hv', L, hL⟩; exact ⟨v, hv.1, hv', L, hL⟩
      · rintro ⟨v, hv, hv', L, hL⟩; exact ⟨v, ⟨hv, h1 v hv hv' ▸ hB⟩, hv', L, hL⟩
  funext T
  simp only [tangentWeight, Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton]
  by_cases hy : y ∈ S.carrier
  · obtain ⟨u, hu, hy'⟩ := hy
    have hy : y ∈ S.carrier := ⟨u, hu, hy'⟩
    by_cases hu' : u ∈ A
    · have h1 : y ∈ (S.cut hA).carrier := (h hA hu hy').1.2 hu'
      have h2 : y ∉ (S.cut hA.compl).carrier := fun hc => (h hA.compl hu hy').1.1 hc hu'
      simp [hy, h1, h2, (h hA hu hy').2 hu']
    · have h1 : y ∉ (S.cut hA).carrier := fun hc => hu' ((h hA hu hy').1.1 hc)
      have h2 : y ∈ (S.cut hA.compl).carrier := (h hA.compl hu hy').1.2 hu'
      simp [hy, h1, h2, (h hA.compl hu hy').2 hu']
  · have h1 : ∀ {B : Set (Par m)} (hB : MeasurableSet B), y ∉ (S.cut hB).carrier := fun hB => fun ⟨v, hv, hv'⟩ => hy ⟨v, hv.1, hv'⟩
    simp [hy, h1]

/-- The comparison for a sheet which is cut into two parts. -/
theorem integ_cut (S : Sheet E m) {A : Set (Par m)} (hA : MeasurableSet A) (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {K : Set E} (hK : MeasurableSet K)
    (hi : IntegrableOn (S.dens η) (S.par K)) : S.integ η K = (S.cut hA).integ η K + (S.cut hA.compl).integ η K := by
  have h0 : ∀ S : Sheet E m, S.IsNull ∅ := fun S => by simp [IsNull, par]
  have h := sum_integ_eq (fun _ : Unit => S) (fun _ => 1) (fun b : Bool => bif b then S.cut hA else S.cut hA.compl) (fun _ => 1) (fun _ => h0 _) (fun _ => h0 _)
    (fun y _ => tangentWeight_cut S hA y) η hK (fun _ => hi) (fun b => by cases b <;> exact hi.mono_set fun u hu => ⟨hu.1.1, hu.2⟩)
  simpa using h

end Sheet

end SFT

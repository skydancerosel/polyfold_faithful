import GWMemoir.EvaluationForms
import Polyfold.Chapter4.ManifoldOrientation
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The integral of a top form over a closed oriented manifold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (the integrals over `Q`).

Let `M` be a compact manifold without boundary modelled on `E`, `dim E = n ≥ 1`, with an orientation `o` of its tangent spaces, and `η` an `n`-form on
`M`.  The integral `∫_M η` is defined with charts: `M` is cut into finitely many Borel pieces `P_j`, each inside a compact subset of the domain of a
chart `e_j`, and

  `∫_M η = ∑_j ∫_{e_j(P_j)} ± η(∂₁, …, ∂ₙ) du`,

where the sign is `+` if the coordinate frame `∂₁, …, ∂ₙ` is positive for `o` and `-` otherwise.  By the change of variables formula the value does
not depend on the pieces, the charts and the coordinates.

* `frameSign o v`: `+1` for a basis `v` which is positive for `o`, `-1` otherwise; `frameSign_mul_apply`;
* `chartMass b o η e S`: the integral over `S` in the coordinates of the chart `e` and the basis `b` of `E`;
* **`chartMass_image_eq`**: the integral over the image of a parametrization `G : ℝⁿ ⊇ A → M`;
* `OrientedByForm o Ω`: `o` is the orientation for which the nowhere vanishing smooth `n`-form `Ω` is positive;
* `ChartPieces M`, `nonempty_chartPieces`; **`orientedIntegral b o η`**; `massOn`, **`massOn_eq_chartMass`**, **`orientedIntegral_eq`**: independence of the choices;
* `orientedIntegral_pos`: the integral of a form which is positive for `o` is positive.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. The sign of a frame -/

section Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

open Classical in
/-- **The sign of a tuple `v` for an orientation**: `+1` if `v` is a positive basis, `-1` otherwise. -/
def frameSign (o : Orientation ℝ E (Fin n)) (v : Fin n → E) : ℝ :=
  if ∃ b : Basis (Fin n) ℝ E, ⇑b = v ∧ b.orientation = o then 1 else -1

lemma frameSign_eq_or (o : Orientation ℝ E (Fin n)) (v : Fin n → E) : frameSign o v = 1 ∨ frameSign o v = -1 := by
  unfold frameSign; split_ifs <;> simp

lemma frameSign_basis (b : Basis (Fin n) ℝ E) : frameSign b.orientation b = 1 := if_pos ⟨b, rfl, rfl⟩

/-- A basis positive for `o`. -/
lemma exists_basis_orientation (hn : 0 < n) (b : Basis (Fin n) ℝ E) (o : Orientation ℝ E (Fin n)) :
    ∃ b' : Basis (Fin n) ℝ E, b'.orientation = o := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨b.adjustToOrientation o, b.orientation_adjustToOrientation o⟩

/-- **The sign for `o` is the sign of the determinant against a positive basis.** -/
theorem frameSign_of_det_pos (hn : 0 < n) (b : Basis (Fin n) ℝ E) {v : Fin n → E} (h : 0 < b.det v) : frameSign b.orientation v = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2⟩ := (Basis.is_basis_iff_det b (v := v)).2 (isUnit_iff_ne_zero.2 h.ne')
  refine if_pos ⟨Basis.mk h1 h2.ge, Basis.coe_mk h1 h2.ge, ?_⟩
  exact ((b.orientation_eq_iff_det_pos (Basis.mk h1 h2.ge)).2 (by rwa [Basis.coe_mk])).symm

theorem frameSign_of_det_nonpos (hn : 0 < n) (b : Basis (Fin n) ℝ E) {v : Fin n → E} (h : b.det v ≤ 0) : frameSign b.orientation v = -1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine if_neg ?_
  rintro ⟨b', rfl, h'⟩
  exact h.not_gt ((b.orientation_eq_iff_det_pos b').1 h'.symm)

/-- **The value of a top form with the sign of the frame**: `± φ(v) = |det v| φ(b)` for a positive basis `b`. -/
theorem frameSign_mul_apply (hn : 0 < n) (b : Basis (Fin n) ℝ E) (φ : E [⋀^Fin n]→L[ℝ] ℝ) (v : Fin n → E) :
    frameSign b.orientation v * φ v = |b.det v| * φ b := by
  have h : φ v = b.det v * φ b := by
    have := congrArg (fun f : E [⋀^Fin n]→ₗ[ℝ] ℝ => f v) (AlternatingMap.eq_smul_basis_det b φ.toAlternatingMap)
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at this
    rw [mul_comm]; exact this
  rw [h]
  rcases lt_or_ge 0 (b.det v) with hd | hd
  · rw [frameSign_of_det_pos hn b hd, abs_of_pos hd, one_mul]
  · rw [frameSign_of_det_nonpos hn b hd, abs_of_nonpos hd]; ring

end Sign

/-! ## 2. The integral in a chart -/

section Chart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The linear coordinates `ℝⁿ ≃ F` of a basis. -/
def basisCoords (b : Basis (Fin n) ℝ F) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] F :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv b (Equiv.refl _)).toContinuousLinearEquiv

/-- The unit vectors of `ℝⁿ`. -/
abbrev unitVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i

lemma basisCoords_unitVec (b : Basis (Fin n) ℝ F) (i : Fin n) : basisCoords b (unitVec n i) = b i := by
  change (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv b (Equiv.refl _) _ = _
  rw [Basis.equiv_apply]; rfl

/-- The point of `M` with coordinates `u`. -/
def coordPt (I : ModelWithCorners ℝ F H) (b : Basis (Fin n) ℝ F) (e : OpenPartialHomeomorph M H) (u : EuclideanSpace ℝ (Fin n)) : M :=
  (e.extend I).symm (basisCoords b u)

/-- The coordinates of a point of `M`. -/
def ptCoord (I : ModelWithCorners ℝ F H) (b : Basis (Fin n) ℝ F) (e : OpenPartialHomeomorph M H) (x : M) : EuclideanSpace ℝ (Fin n) :=
  (basisCoords b).symm (e.extend I x)

/-- The coordinate frame `∂₁, …, ∂ₙ` at `x`, read in `T_xM = F`. -/
def coordFrame (I : ModelWithCorners ℝ F H) (b : Basis (Fin n) ℝ F) (e : OpenPartialHomeomorph M H) (x : M) (i : Fin n) : F :=
  chartChangeDeriv I e (chartAt H x) x (b i)

lemma coordPt_ptCoord (b : Basis (Fin n) ℝ F) {e : OpenPartialHomeomorph M H} {x : M} (hx : x ∈ e.source) :
    coordPt I b e (ptCoord I b e x) = x := by
  unfold coordPt ptCoord
  rw [ContinuousLinearEquiv.apply_symm_apply, e.extend_left_inv hx]

lemma ptCoord_injOn (b : Basis (Fin n) ℝ F) (e : OpenPartialHomeomorph M H) : InjOn (ptCoord I b e) e.source := fun x hx y hy h => by
  rw [← coordPt_ptCoord (I := I) b hx, h, coordPt_ptCoord b hy]

/-- The form on `F` which `η` gives at `x`, for `T_xM = F` read in the chart at `x`. -/
def valueAt (η : ManifoldForm I M n) (x : M) : F [⋀^Fin n]→L[ℝ] ℝ := η x

lemma disjoint_ptCoord_image (b : Basis (Fin n) ℝ F) {e : OpenPartialHomeomorph M H} {S T : Set M} (hS : S ⊆ e.source) (hT : T ⊆ e.source) :
    Disjoint (ptCoord I b e '' S) (ptCoord I b e '' T) ↔ Disjoint S T := by
  refine ⟨fun h => disjoint_left.2 fun x hx hx' => disjoint_left.1 h ⟨x, hx, rfl⟩ ⟨x, hx', rfl⟩, fun h => disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact disjoint_left.1 h hx (ptCoord_injOn (I := I) b e (hT hy) (hS hx) hxy ▸ hy)

/-- The value `± η(∂₁, …, ∂ₙ)` at `x`. -/
def signedValue (o : TangentOrientation I M n) (η : ManifoldForm I M n) (x : M) (v : Fin n → F) : ℝ :=
  frameSign (tangentOrToModel (o x)) v * (valueAt η x) v

/-- **The integral of `η` over `S` in the chart `e`** with the coordinates of the basis `b` of `F`. -/
def chartMass (b : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n) (e : OpenPartialHomeomorph M H) (S : Set M) : ℝ :=
  ∫ u in ptCoord I b e '' S, signedValue o η (coordPt I b e u) (coordFrame I b e (coordPt I b e u))

lemma signedValue_eq (hn : 0 < n) (o : TangentOrientation I M n) (η : ManifoldForm I M n) (x : M) {b' : Basis (Fin n) ℝ F}
    (hb : b'.orientation = tangentOrToModel (o x)) (v : Fin n → F) :
    signedValue o η x v = |b'.det v| * (valueAt η x) b' := by
  unfold signedValue
  rw [← hb]; exact frameSign_mul_apply hn b' _ v

/-- **The signed value scales by `|det|`**: for `Λ : ℝⁿ → F` and `D : ℝⁿ → ℝⁿ`. -/
theorem signedValue_comp (hn : 0 < n) (b : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n) (x : M)
    (Λ : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    signedValue o η x (fun i => Λ (D (unitVec n i))) = |D.det| * signedValue o η x (fun i => Λ (unitVec n i)) := by
  obtain ⟨b', hb'⟩ := exists_basis_orientation hn b (tangentOrToModel (o x))
  rw [signedValue_eq hn o η x hb', signedValue_eq hn o η x hb']
  set e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have key : b'.det (fun i => Λ (D (unitVec n i))) = D.det * b'.det (fun i => Λ (unitVec n i)) := by
    have h := AlternatingMap.eq_smul_basis_det e₀ (b'.det.compLinearMap (Λ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F))
    have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→ₗ[ℝ] ℝ => f (fun i => D (e₀ i))) h
    simp only [AlternatingMap.smul_apply, smul_eq_mul, AlternatingMap.compLinearMap_apply] at h1
    have h2 : e₀.det (fun i => D (e₀ i)) = D.det := by
      have := Basis.det_comp e₀ (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) e₀
      rw [Basis.det_self, mul_one] at this
      exact this
    rw [h2, mul_comm] at h1
    exact h1
  rw [key, abs_mul, mul_assoc]

/-- The integrand of `chartMass`. -/
def chartDensity (b : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n) (e : OpenPartialHomeomorph M H)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ := signedValue o η (coordPt I b e u) (coordFrame I b e (coordPt I b e u))

lemma chartMass_def (b : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n) (e : OpenPartialHomeomorph M H) (S : Set M) :
    chartMass b o η e S = ∫ u in ptCoord I b e '' S, chartDensity b o η e u := rfl

/-- The coordinates of the domain of `e`. -/
def coordDom (I : ModelWithCorners ℝ F H) (b : Basis (Fin n) ℝ F) (e : OpenPartialHomeomorph M H) : Set (EuclideanSpace ℝ (Fin n)) :=
  basisCoords b ⁻¹' (e.extend I).target

lemma isOpen_coordDom (b : Basis (Fin n) ℝ F) (e : OpenPartialHomeomorph M H) : IsOpen (coordDom I b e) :=
  (e.isOpen_extend_target (I := I)).preimage (basisCoords b).continuous

lemma continuousOn_coordPt (b : Basis (Fin n) ℝ F) (e : OpenPartialHomeomorph M H) : ContinuousOn (coordPt I b e) (coordDom I b e) :=
  (e.continuousOn_extend_symm (I := I)).comp (basisCoords b).continuous.continuousOn fun _ hu => hu

lemma continuousOn_ptCoord (b : Basis (Fin n) ℝ F) (e : OpenPartialHomeomorph M H) : ContinuousOn (ptCoord I b e) e.source :=
  (basisCoords b).symm.continuous.comp_continuousOn (e.extend_source (I := I) ▸ e.continuousOn_extend (I := I))

lemma ptCoord_mem {b : Basis (Fin n) ℝ F} {e : OpenPartialHomeomorph M H} {x : M} (hx : x ∈ e.source) : ptCoord I b e x ∈ coordDom I b e := by
  unfold coordDom ptCoord
  rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
  exact (e.extend I).map_source (by rwa [e.extend_source])

lemma coordPt_mem {b : Basis (Fin n) ℝ F} {e : OpenPartialHomeomorph M H} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ coordDom I b e) :
    coordPt I b e u ∈ e.source := by
  rw [← e.extend_source (I := I)]; exact (e.extend I).map_target hu

lemma ptCoord_coordPt {b : Basis (Fin n) ℝ F} {e : OpenPartialHomeomorph M H} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ coordDom I b e) :
    ptCoord I b e (coordPt I b e u) = u := by
  unfold coordPt ptCoord
  rw [(e.extend I).right_inv hu, ContinuousLinearEquiv.symm_apply_apply]

/-- The coordinate image of `S` is the part of the coordinate domain which lies over `S`. -/
lemma ptCoord_image_eq (b : Basis (Fin n) ℝ F) {e : OpenPartialHomeomorph M H} {S : Set M} (hS : S ⊆ e.source) :
    ptCoord I b e '' S = coordDom I b e ∩ coordPt I b e ⁻¹' S := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨ptCoord_mem (hS hx), by rw [mem_preimage, coordPt_ptCoord b (hS hx)]; exact hx⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, ptCoord_coordPt h1⟩

/-- **The coordinate image of a Borel set is measurable.** -/
lemma measurableSet_ptCoord_image (b : Basis (Fin n) ℝ F) {e : OpenPartialHomeomorph M H} {S : Set M} (hS : S ⊆ e.source)
    (hSm : MeasurableSet[borel M] S) : MeasurableSet (ptCoord I b e '' S) := by
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [ptCoord_image_eq b hS]
  have h := (continuousOn_iff_continuous_domRestrict.1 (continuousOn_coordPt (I := I) b e)).measurable hSm
  have h1 := (isOpen_coordDom (I := I) b e).measurableSet.subtype_image h
  convert h1 using 1
  ext u
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨u, h1⟩, h2, rfl⟩
  · rintro ⟨⟨v, hv⟩, h2, rfl⟩; exact ⟨hv, h2⟩

variable [IsManifold I ∞ M]

/-! ### Change of variables -/

section Param

variable (b : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n) {e : OpenPartialHomeomorph M H}
  {A : Set (EuclideanSpace ℝ (Fin n))} {G : EuclideanSpace ℝ (Fin n) → M} {W : EuclideanSpace ℝ (Fin n) → Fin n → F}
  {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}

include b in
lemma abs_det_mul_chartDensity (hn : 0 < n) (hG : ∀ u ∈ A, G u ∈ e.source)
    (hW : ∀ u ∈ A, ∀ i, W u i = chartChangeDeriv I e (chartAt H (G u)) (G u) (basisCoords b (D u (unitVec n i)))) {u} (hu : u ∈ A) :
    |(D u).det| • chartDensity b o η e ((ptCoord I b e ∘ G) u) = signedValue o η (G u) (W u) := by
  have h1 : coordPt I b e ((ptCoord I b e ∘ G) u) = G u := coordPt_ptCoord b (hG u hu)
  unfold chartDensity
  rw [h1, smul_eq_mul, funext (hW u hu)]
  have := signedValue_comp hn b o η (G u) ((chartChangeDeriv I e (chartAt H (G u)) (G u)).comp (basisCoords b : EuclideanSpace ℝ (Fin n) →L[ℝ] F)) (D u)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at this
  rw [this]
  congr 2
  funext i
  rw [basisCoords_unitVec]; rfl

/-- **The integral over the image of a parametrization** `G : ℝⁿ ⊇ A → M`: if `G` is injective on `A` with values in the domain of `e`, and
`W u` is the image `(TG(e₁), …, TG(eₙ))` of the unit vectors, then `∫_{G(A)} η = ∫_A ± η(TG(e₁), …, TG(eₙ)) du`. -/
theorem chartMass_image_eq (hn : 0 < n) (hA : MeasurableSet A) (hG : ∀ u ∈ A, G u ∈ e.source) (hinj : InjOn G A)
    (hD : ∀ u ∈ A, HasFDerivWithinAt (ptCoord I b e ∘ G) (D u) A u)
    (hW : ∀ u ∈ A, ∀ i, W u i = chartChangeDeriv I e (chartAt H (G u)) (G u) (basisCoords b (D u (unitVec n i)))) :
    chartMass b o η e (G '' A) = ∫ u in A, signedValue o η (G u) (W u) := by
  have hinj' : InjOn (ptCoord I b e ∘ G) A := (ptCoord_injOn (I := I) b e).comp hinj hG
  rw [chartMass_def, ← image_comp, integral_image_eq_integral_abs_det_fderiv_smul volume hA hD hinj']
  exact setIntegral_congr_fun hA fun u hu => abs_det_mul_chartDensity b o η hn hG hW hu

theorem integrableOn_image_iff (hn : 0 < n) (hA : MeasurableSet A) (hG : ∀ u ∈ A, G u ∈ e.source) (hinj : InjOn G A)
    (hD : ∀ u ∈ A, HasFDerivWithinAt (ptCoord I b e ∘ G) (D u) A u)
    (hW : ∀ u ∈ A, ∀ i, W u i = chartChangeDeriv I e (chartAt H (G u)) (G u) (basisCoords b (D u (unitVec n i)))) :
    IntegrableOn (chartDensity b o η e) (ptCoord I b e '' (G '' A)) ↔ IntegrableOn (fun u => signedValue o η (G u) (W u)) A := by
  have hinj' : InjOn (ptCoord I b e ∘ G) A := (ptCoord_injOn (I := I) b e).comp hinj hG
  rw [← image_comp, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hA hD hinj']
  exact integrableOn_congr_fun (fun u hu => abs_det_mul_chartDensity b o η hn hG hW hu) hA

end Param

section Change

variable (b b' : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n) {e e' : OpenPartialHomeomorph M H}

private lemma change_aux (he : e ∈ IsManifold.maximalAtlas I ∞ M) (he' : e' ∈ IsManifold.maximalAtlas I ∞ M) {S : Set M}
    (h : S ⊆ e.source) (h' : S ⊆ e'.source) :
    (∀ u ∈ ptCoord I b' e' '' S, coordPt I b' e' u ∈ e.source) ∧ InjOn (coordPt I b' e') (ptCoord I b' e' '' S) ∧
    coordPt I b' e' '' (ptCoord I b' e' '' S) = S ∧
    (∀ u ∈ ptCoord I b' e' '' S, HasFDerivWithinAt (ptCoord I b e ∘ coordPt I b' e')
      (((basisCoords b).symm : F →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        ((chartChangeDeriv I e' e (coordPt I b' e' u)).comp (basisCoords b' : EuclideanSpace ℝ (Fin n) →L[ℝ] F))) (ptCoord I b' e' '' S) u) ∧
    ∀ u ∈ ptCoord I b' e' '' S, ∀ i, coordFrame I b' e' (coordPt I b' e' u) i =
      chartChangeDeriv I e (chartAt H (coordPt I b' e' u)) (coordPt I b' e' u) (basisCoords b
        (((basisCoords b).symm : F →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
          ((chartChangeDeriv I e' e (coordPt I b' e' u)).comp (basisCoords b' : EuclideanSpace ℝ (Fin n) →L[ℝ] F)) (unitVec n i))) := by
  have h0 : ∀ u ∈ ptCoord I b' e' '' S, coordPt I b' e' u ∈ S := by
    rintro _ ⟨x, hx, rfl⟩; rw [coordPt_ptCoord b' (h' hx)]; exact hx
  refine ⟨fun u hu => h (h0 u hu), ?_, ?_, fun u hu => ?_, fun u hu i => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [coordPt_ptCoord b' (h' hx), coordPt_ptCoord b' (h' hy)] at hxy
    rw [hxy]
  · rw [image_image]
    exact (image_congr fun x hx => coordPt_ptCoord b' (h' hx)).trans (image_id _)
  · obtain ⟨x, hx, rfl⟩ := hu
    rw [coordPt_ptCoord b' (h' hx)]
    have h1 := hasFDerivWithinAt_chartChangeDeriv (I := I) (by simp) he' he (h' hx) (h hx)
    rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h1
    have h2 : basisCoords b' (ptCoord I b' e' x) = e'.extend I x := ContinuousLinearEquiv.apply_symm_apply _ _
    rw [← h2] at h1
    exact ((basisCoords b).symm.hasFDerivAt.comp _ (h1.comp _ (basisCoords b').hasFDerivAt)).hasFDerivWithinAt
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, basisCoords_unitVec]
    exact (chartChangeDeriv_comp_apply (by simp) he' he (IsManifold.chart_mem_maximalAtlas _) (h' (h0 u hu)) (h (h0 u hu)) (mem_chart_source H _) _).symm

/-- **Independence of the chart and of the coordinates.** -/
theorem chartMass_eq (hn : 0 < n) (he : e ∈ IsManifold.maximalAtlas I ∞ M) (he' : e' ∈ IsManifold.maximalAtlas I ∞ M) {S : Set M}
    (hS : MeasurableSet[borel M] S) (h : S ⊆ e.source) (h' : S ⊆ e'.source) : chartMass b o η e S = chartMass b' o η e' S := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := change_aux b b' he he' h h'
  have := chartMass_image_eq b o η hn (measurableSet_ptCoord_image b' h' hS) h1 h2 h4 h5
  rw [h3] at this
  exact this

theorem integrableOn_chartDensity_iff (hn : 0 < n) (he : e ∈ IsManifold.maximalAtlas I ∞ M) (he' : e' ∈ IsManifold.maximalAtlas I ∞ M) {S : Set M}
    (hS : MeasurableSet[borel M] S) (h : S ⊆ e.source) (h' : S ⊆ e'.source) :
    IntegrableOn (chartDensity b o η e) (ptCoord I b e '' S) ↔ IntegrableOn (chartDensity b' o η e') (ptCoord I b' e' '' S) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := change_aux b b' he he' h h'
  have := integrableOn_image_iff b o η hn (measurableSet_ptCoord_image b' h' hS) h1 h2 h4 h5
  rw [h3] at this
  exact this

end Change

/-! ## 3. Orientations given by a volume form, and integrability -/

/-- **The orientation `o` is given by the smooth `n`-form `Ω`**: `Ω` is positive on the positive bases of all tangent spaces. -/
structure OrientedByForm (o : TangentOrientation I M n) (Ω : ManifoldForm I M n) : Prop where
  smooth : ManifoldForm.ContMDiffForm I ∞ Ω
  pos : ∀ x (b : Basis (Fin n) ℝ F), b.orientation = tangentOrToModel (o x) → 0 < (valueAt Ω x) b

section Integrable

variable (b : Basis (Fin n) ℝ F) {o : TangentOrientation I M n} {Ω : ManifoldForm I M n} (hΩ : OrientedByForm o Ω)

lemma det_ne_zero_of_frame {b' : Basis (Fin n) ℝ F} {L : F →L[ℝ] F} (hL : L.det ≠ 0) : b'.det (fun i => L (b i)) ≠ 0 := by
  have h := Basis.det_comp b' (L : F →ₗ[ℝ] F) b
  have h1 : (⇑(L : F →ₗ[ℝ] F) ∘ b) = fun i => L (b i) := rfl
  rw [h1] at h
  rw [h]
  exact mul_ne_zero hL (Basis.isUnit_det b' b).ne_zero

include hΩ in
/-- The signed value of `η` on a basis `v` is `η(v) Ω(v)/|Ω(v)|`. -/
lemma OrientedByForm.signedValue_eq_div (hn : 0 < n) (η : ManifoldForm I M n) (x : M) {L : F →L[ℝ] F} (hL : L.det ≠ 0) :
    (valueAt Ω x) (fun i => L (b i)) ≠ 0 ∧
    signedValue o η x (fun i => L (b i)) = (valueAt Ω x) (fun i => L (b i)) / |(valueAt Ω x) (fun i => L (b i))| *
      (valueAt η x) (fun i => L (b i)) := by
  obtain ⟨b', hb'⟩ := exists_basis_orientation hn b (tangentOrToModel (o x))
  have h1 := frameSign_mul_apply hn b' (valueAt Ω x) (fun i => L (b i))
  have h2 := hΩ.pos x b' hb'
  have h3 : 0 < |b'.det fun i => L (b i)| * (valueAt Ω x) b' := mul_pos (abs_pos.2 (det_ne_zero_of_frame b hL)) h2
  rw [← h1] at h3
  unfold signedValue
  rw [← hb']
  rcases frameSign_eq_or b'.orientation (fun i => L (b i)) with h | h <;> rw [h] at h3 ⊢
  · rw [one_mul] at h3
    exact ⟨h3.ne', by rw [abs_of_pos h3, div_self h3.ne']⟩
  · have h4 : (valueAt Ω x) (fun i => L (b i)) < 0 := by linarith
    exact ⟨h4.ne, by rw [abs_of_neg h4, div_neg, div_self h4.ne]⟩

include hΩ in
/-- **The integrand is continuous** in the coordinates of the charts of the atlas. -/
theorem OrientedByForm.continuousOn_chartDensity (hn : 0 < n) {η : ManifoldForm I M n} (hη : ManifoldForm.ContMDiffForm I ∞ η) (x₀ : M) :
    ContinuousOn (chartDensity b o η (chartAt H x₀)) (coordDom I b (chartAt H x₀)) := by
  have key : ∀ {τ : ManifoldForm I M n}, ManifoldForm.ContMDiffForm I ∞ τ →
      ContinuousOn (fun u => valueAt τ (coordPt I b (chartAt H x₀) u)
        (coordFrame I b (chartAt H x₀) (coordPt I b (chartAt H x₀) u))) (coordDom I b (chartAt H x₀)) := by
    intro τ hτ
    have h1 : ContinuousOn (fun u => ManifoldForm.chartForm I (chartAt H x₀) τ (basisCoords b u)) (coordDom I b (chartAt H x₀)) :=
      (hτ x₀).continuousOn.comp (basisCoords b).continuous.continuousOn fun u hu => hu
    exact (ContinuousAlternatingMap.apply ℝ F ℝ b).continuous.comp_continuousOn h1
  have hdet : ∀ u ∈ coordDom I b (chartAt H x₀), (chartChangeDeriv I (chartAt H x₀) (chartAt H (coordPt I b (chartAt H x₀) u))
      (coordPt I b (chartAt H x₀) u)).det ≠ 0 := fun u hu =>
    det_chartChangeDeriv_ne_zero (n := ∞) (by simp) (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) (coordPt_mem hu)
      (mem_chart_source H _)
  refine ContinuousOn.congr (((key hΩ.smooth).div (key hΩ.smooth).abs fun u hu => ?_).mul (key hη)) fun u hu => ?_
  · exact abs_ne_zero.2 (hΩ.signedValue_eq_div b hn η _ (hdet u hu)).1
  · exact (hΩ.signedValue_eq_div b hn η _ (hdet u hu)).2

include hΩ in
/-- **Integrability** over a set inside a compact subset of the domain of a chart of the atlas. -/
theorem OrientedByForm.integrableOn_chartDensity (hn : 0 < n) {η : ManifoldForm I M n} (hη : ManifoldForm.ContMDiffForm I ∞ η) {x₀ : M} {K S : Set M}
    (hK : IsCompact K) (hKe : K ⊆ (chartAt H x₀).source) (hS : S ⊆ K) :
    IntegrableOn (chartDensity b o η (chartAt H x₀)) (ptCoord I b (chartAt H x₀) '' S) := by
  have h1 : IsCompact (ptCoord I b (chartAt H x₀) '' K) := hK.image_of_continuousOn ((continuousOn_ptCoord b _).mono hKe)
  have h2 : ptCoord I b (chartAt H x₀) '' K ⊆ coordDom I b (chartAt H x₀) := by
    rintro _ ⟨x, hx, rfl⟩; exact ptCoord_mem (hKe hx)
  exact (((hΩ.continuousOn_chartDensity b hn hη x₀).mono h2).integrableOn_compact h1).mono_set (image_mono hS)

end Integrable

/-! ## 4. The integral -/

variable (H M) in
/-- **A finite Borel decomposition of `M`** into pieces which lie in compact subsets of the domains of charts of the atlas. -/
structure ChartPieces where
  /-- The number of pieces. -/
  N : ℕ
  /-- The centres of the charts. -/
  ctr : Fin N → M
  /-- The pieces. -/
  P : Fin N → Set M
  meas : ∀ j, MeasurableSet[borel M] (P j)
  disj : Pairwise (Disjoint on P)
  cover : ⋃ j, P j = univ
  cpt : ∀ j, ∃ K, IsCompact K ∧ P j ⊆ K ∧ K ⊆ (chartAt H (ctr j)).source

omit [IsManifold I ∞ M] [FiniteDimensional ℝ F] [I.Boundaryless] in
/-- Around every point there is an open set inside a compact subset of the domain of the chart. -/
lemma exists_open_subset_compact [CompactSpace M] [T2Space M] (x : M) :
    ∃ O K : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ K ∧ IsCompact K ∧ K ⊆ (chartAt H x).source := by
  obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_subset (chartAt H x).open_source (mem_chart_source H x)
  exact ⟨interior K, K, isOpen_interior, hxK, interior_subset, hK, hKs⟩

theorem nonempty_chartPieces [CompactSpace M] [T2Space M] : Nonempty (ChartPieces H M) := by
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  choose O K hO hx hOK hK hKs using fun x : M => exists_open_subset_compact (H := H) x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  let c : Fin t.card → M := fun j => (t.equivFin.symm j).1
  refine ⟨⟨t.card, c, disjointed fun j => O (c j), fun j => ?_, disjoint_disjointed _, ?_, fun j => ⟨K (c j), hK _, ?_, hKs _⟩⟩⟩
  · rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hO _).measurableSet.diff (Finset.measurableSet_biUnion _ fun i _ => (hO _).measurableSet)
  · rw [iUnion_disjointed, eq_univ_iff_forall]
    intro x
    obtain ⟨y, hy⟩ := mem_iUnion.1 (ht (mem_univ x))
    obtain ⟨hyt, hxy⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨t.equivFin ⟨y, hyt⟩, ?_⟩
    simp only [c, Equiv.symm_apply_apply]
    exact hxy
  · exact (disjointed_subset _ j).trans (hOK _)

section Integral

variable [CompactSpace M] [T2Space M]

variable (H M) in
/-- A chosen decomposition. -/
def chosenPieces : ChartPieces H M := nonempty_chartPieces.some

/-- **The integral of `η` over a Borel set `S ⊆ M`**. -/
def massOn (b : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n) (S : Set M) : ℝ :=
  ∑ j, chartMass b o η (chartAt H ((chosenPieces H M).ctr j)) (S ∩ (chosenPieces H M).P j)

/-- **The integral `∫_M η`** of an `n`-form over the compact manifold `M` with the orientation `o`: the sum over the pieces `P_j` of a decomposition of
`M` of the integrals `∫ ± η(∂₁, …, ∂ₙ) du` over the coordinate images of `P_j`; the sign is `+` where `∂₁, …, ∂ₙ` is positive for `o`. -/
def orientedIntegral (b : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n) : ℝ :=
  ∑ j, chartMass b o η (chartAt H ((chosenPieces H M).ctr j)) ((chosenPieces H M).P j)

lemma massOn_univ (b : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n) : massOn b o η univ = orientedIntegral b o η := by
  simp only [massOn, orientedIntegral, univ_inter]

lemma massOn_empty (b : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n) : massOn b o η ∅ = 0 := by
  simp [massOn, chartMass]

variable (b : Basis (Fin n) ℝ F) {o : TangentOrientation I M n} {Ω : ManifoldForm I M n} (hΩ : OrientedByForm o Ω) (hn : 0 < n)
  {η : ManifoldForm I M n} (hη : ManifoldForm.ContMDiffForm I ∞ η)
include hΩ hn hη

/-- Additivity of the integral in a chart over a finite family of disjoint pieces. -/
lemma chartMass_iUnion {ι : Type*} [Fintype ι] {e : OpenPartialHomeomorph M H} {S : ι → Set M} (hS : ∀ j, S j ⊆ e.source)
    (hm : ∀ j, MeasurableSet[borel M] (S j)) (hd : Pairwise (Disjoint on S))
    (hi : ∀ j, IntegrableOn (chartDensity b o η e) (ptCoord I b e '' S j)) : chartMass b o η e (⋃ j, S j) = ∑ j, chartMass b o η e (S j) := by
  rw [chartMass_def, image_iUnion]
  exact integral_iUnion_fintype (fun j => measurableSet_ptCoord_image b (hS j) (hm j))
    (fun i j hij => (disjoint_ptCoord_image b (hS i) (hS j)).2 (hd hij)) hi

/-- **Additivity.** -/
theorem massOn_union {S T : Set M} (hS : MeasurableSet[borel M] S) (hT : MeasurableSet[borel M] T) (hd : Disjoint S T) :
    massOn b o η (S ∪ T) = massOn b o η S + massOn b o η T := by
  unfold massOn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨K, hK, hPK, hKs⟩ := (chosenPieces H M).cpt j
  have hm := (chosenPieces H M).meas j
  have h1 : ∀ R : Set M, R ∩ (chosenPieces H M).P j ⊆ (chartAt H ((chosenPieces H M).ctr j)).source := fun R => inter_subset_right.trans (hPK.trans hKs)
  have h2 : ∀ R : Set M, IntegrableOn (chartDensity b o η (chartAt H ((chosenPieces H M).ctr j)))
      (ptCoord I b (chartAt H ((chosenPieces H M).ctr j)) '' (R ∩ (chosenPieces H M).P j)) := fun R =>
    hΩ.integrableOn_chartDensity b hn hη hK hKs (inter_subset_right.trans hPK)
  rw [chartMass_def, chartMass_def, chartMass_def, union_inter_distrib_right, image_union]
  exact setIntegral_union ((disjoint_ptCoord_image b (h1 S) (h1 T)).2 (hd.mono inter_subset_left inter_subset_left))
    (measurableSet_ptCoord_image b (h1 T) (@MeasurableSet.inter _ (borel M) _ _ hT hm)) (h2 S) (h2 T)

lemma integrableOn_piece {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M) (D : ChartPieces H M) (j : Fin D.N) {S : Set M}
    (hS : MeasurableSet[borel M] S) (h : S ⊆ e.source) (hSj : S ⊆ D.P j) : IntegrableOn (chartDensity b o η e) (ptCoord I b e '' S) := by
  obtain ⟨K, hK, hPK, hKs⟩ := D.cpt j
  exact (integrableOn_chartDensity_iff b b o η hn he (IsManifold.chart_mem_maximalAtlas (D.ctr j)) hS h (hSj.trans (hPK.trans hKs))).2
    (hΩ.integrableOn_chartDensity b hn hη hK hKs (hSj.trans hPK))

/-- **Over a Borel set in the domain of a chart `e` of the maximal atlas, `∫_S η` is the integral in the chart `e`**, for every basis `b'`. -/
theorem massOn_eq_chartMass (b' : Basis (Fin n) ℝ F) {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M) {S : Set M}
    (hS : MeasurableSet[borel M] S) (h : S ⊆ e.source) : massOn b o η S = chartMass b' o η e S := by
  set D := chosenPieces H M
  have hm : ∀ j, MeasurableSet[borel M] (S ∩ D.P j) := fun j => @MeasurableSet.inter _ (borel M) _ _ hS (D.meas j)
  have h1 : S = ⋃ j, S ∩ D.P j := by rw [← inter_iUnion, D.cover, inter_univ]
  conv_rhs => rw [h1]
  rw [chartMass_iUnion b' hΩ hn hη (fun j => inter_subset_left.trans h) hm (fun i j hij => (D.disj hij).mono inter_subset_right inter_subset_right)
    fun j => integrableOn_piece b' hΩ hn hη he D j (hm j) (inter_subset_left.trans h) inter_subset_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨K, hK, hPK, hKs⟩ := D.cpt j
  exact chartMass_eq b b' o η hn (IsManifold.chart_mem_maximalAtlas _) he (hm j) (inter_subset_right.trans (hPK.trans hKs)) (inter_subset_left.trans h)

/-- **Finite additivity.** -/
theorem massOn_iUnion : ∀ {N : ℕ} {S : Fin N → Set M} (_ : ∀ j, MeasurableSet[borel M] (S j)) (_ : Pairwise (Disjoint on S)),
    massOn b o η (⋃ j, S j) = ∑ j, massOn b o η (S j)
  | 0, S, _, _ => by simp [massOn_empty]
  | N + 1, S, hS, hd => by
    have h1 : ⋃ j, S j = S 0 ∪ ⋃ j : Fin N, S j.succ := by
      ext x; simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]
    have hm : MeasurableSet[borel M] (⋃ j : Fin N, S j.succ) := @MeasurableSet.iUnion _ _ (borel M) _ _ fun j => hS _
    rw [h1, massOn_union b hΩ hn hη (hS 0) hm (disjoint_iUnion_right.2 fun j => hd (Fin.succ_ne_zero j).symm),
      massOn_iUnion (S := fun j : Fin N => S j.succ) (fun j => hS _) fun i j hij => hd fun h => hij (Fin.succ_injective _ h), Fin.sum_univ_succ]

/-- **Independence of the choices**: for every decomposition `D` of `M` and every basis `b'` of `F`, `∫_M η = ∑_j ∫_{P_j} η` in the charts of `D`. -/
theorem orientedIntegral_eq (b' : Basis (Fin n) ℝ F) (D : ChartPieces H M) :
    orientedIntegral b o η = ∑ j, chartMass b' o η (chartAt H (D.ctr j)) (D.P j) := by
  rw [← massOn_univ, ← D.cover, massOn_iUnion b hΩ hn hη D.meas D.disj]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨K, hK, hPK, hKs⟩ := D.cpt j
  exact massOn_eq_chartMass b hΩ hn hη b' (IsManifold.chart_mem_maximalAtlas _) (D.meas j) (hPK.trans hKs)

/-- **The integral does not depend on the basis of the model space.** -/
theorem orientedIntegral_basis (b' : Basis (Fin n) ℝ F) : orientedIntegral b o η = orientedIntegral b' o η :=
  orientedIntegral_eq b hΩ hn hη b' (chosenPieces H M)

/-- **The integral of a form which is positive for `o` is positive.** -/
theorem orientedIntegral_pos [Nonempty M] (hpos : OrientedByForm o η) : 0 < orientedIntegral b o η := by
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hfr : ∀ {e : OpenPartialHomeomorph M H} (_ : e ∈ IsManifold.maximalAtlas I ∞ M) {u} (_ : u ∈ coordDom I b e), 0 < chartDensity b o η e u := by
    intro e he u hu
    have hdet := det_chartChangeDeriv_ne_zero (I := I) (n := ∞) (by simp) he (IsManifold.chart_mem_maximalAtlas (coordPt I b e u)) (coordPt_mem hu)
      (mem_chart_source H _)
    obtain ⟨h1, h2⟩ := hpos.signedValue_eq_div b hn η (coordPt I b e u) hdet
    change 0 < signedValue o η _ (fun i => chartChangeDeriv I e _ _ (b i))
    rw [h2, div_mul_eq_mul_div, ← sq]
    exact div_pos (by positivity) (abs_pos.2 h1)
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨O, K, hO, hx, hOK, hK, hKs⟩ := exists_open_subset_compact (H := H) x₀
  have hOs := hOK.trans hKs
  have hOo : IsOpen (ptCoord I b (chartAt H x₀) '' O) := by
    rw [ptCoord_image_eq b hOs]; exact (continuousOn_coordPt b _).isOpen_inter_preimage (isOpen_coordDom b _) hO
  rw [← massOn_univ, ← union_compl_self O, massOn_union b hΩ hn hη hO.measurableSet hO.measurableSet.compl disjoint_compl_right,
    massOn_eq_chartMass b hΩ hn hη b (IsManifold.chart_mem_maximalAtlas x₀) hO.measurableSet hOs]
  refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun j _ => ?_)
  · rw [chartMass_def]
    have hsub : ∀ u ∈ ptCoord I b (chartAt H x₀) '' O, u ∈ coordDom I b (chartAt H x₀) := by
      rintro _ ⟨x, hx, rfl⟩; exact ptCoord_mem (hOs hx)
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hOo.measurableSet fun u hu =>
      (hfr (IsManifold.chart_mem_maximalAtlas x₀) (hsub u hu)).le) (hΩ.integrableOn_chartDensity b hn hη hK hKs hOK)]
    refine lt_of_lt_of_le (hOo.measure_pos volume ⟨_, x₀, hx, rfl⟩) (measure_mono fun u hu => ⟨?_, hu⟩)
    exact (hfr (IsManifold.chart_mem_maximalAtlas x₀) (hsub u hu)).ne'
  · obtain ⟨K', hK', hPK, hKs'⟩ := (chosenPieces H M).cpt j
    have hs : Oᶜ ∩ (chosenPieces H M).P j ⊆ (chartAt H ((chosenPieces H M).ctr j)).source := inter_subset_right.trans (hPK.trans hKs')
    refine setIntegral_nonneg (measurableSet_ptCoord_image b hs (hO.measurableSet.compl.inter ((chosenPieces H M).meas j))) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hfr (IsManifold.chart_mem_maximalAtlas _) (ptCoord_mem (hs hx))).le

end Integral

end Chart

end GWMemoir.General

import GWMemoir.General.ConstantIntegralSymplectic
import GWMemoir.P1Frm5
import GWMemoir.P1Frm6

/-!
# The integral over `(S²)³` of `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for `Q = S²` with the area form `ω` and three marked
points: the integrand is `ev^*(pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃)`, and the value depends on the cohomology classes of the `αᵢ` only.

## Main results

* `piChart_mem_maximalAtlas`, `chartChangeDeriv_piChart`: products of charts of `M` are charts of `M^m`;
* `orientedIntegral_eq_chartMass_of_null`: `∫_M η` is the integral in one chart if the complement of its domain is a null set;
* `sphereProductForm α = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`; `sphereProductOrientation`: the product of the orientations of the factors by `ω`;
  **`isPositiveBasis_sphereProductOrientation_iff`**: it is the complex orientation for `J × J × J`, for every compatible `J`;
* **`symplecticIntegral_sphere`**: `∫_{S²} α` is the integral in the stereographic chart (`p1fmInt`);
* **`orientedIntegral_sphereProductForm`**: `∫_{(S²)³} pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃ = ∫_{S²} α₁ · ∫_{S²} α₂ · ∫_{S²} α₃`;
* **`exists_representative_supported`**: every class in `H²(S²; ℝ)` has representatives with support in a given nonempty open set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. Products of charts -/

section PiChart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}

/-- The model of `M^m`. -/
local notation "I^" => ModelWithCorners.pi fun _ : Fin m => I

/-- The product of charts of `M`, a chart of `M^m`. -/
def piChart (e : Fin m → OpenPartialHomeomorph M H) : OpenPartialHomeomorph (Fin m → M) (ModelPi fun _ : Fin m => H) := OpenPartialHomeomorph.pi e

lemma mem_piChart_source {e : Fin m → OpenPartialHomeomorph M H} {w : Fin m → M} : w ∈ (piChart e).source ↔ ∀ i, w i ∈ (e i).source :=
  ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩

private lemma contDiffOn_piChange {e e' : Fin m → OpenPartialHomeomorph M H} (he : ∀ i, e i ∈ IsManifold.maximalAtlas I ∞ M)
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ ((I^) ∘ ((piChart e).symm ≫ₕ piChart e') ∘ (I^).symm) ((I^).symm ⁻¹' ((piChart e).symm ≫ₕ piChart e').source ∩ range (I^)) := by
  refine contDiffOn_pi' fun i => ?_
  have hc := (IsManifold.compatible_of_mem_maximalAtlas (he i) (he' i)).1
  refine (hc.comp (contDiff_apply ℝ F i).contDiffOn ?_).congr fun y _ => rfl
  rintro y ⟨hy, -⟩
  refine ⟨⟨hy.1 i (mem_univ i), hy.2 i (mem_univ i)⟩, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ]
  exact mem_univ _

/-- **Products of charts of `M` are charts of `M^m`.** -/
theorem piChart_mem_maximalAtlas {e : Fin m → OpenPartialHomeomorph M H} (he : ∀ i, e i ∈ IsManifold.maximalAtlas I ∞ M) :
    piChart e ∈ IsManifold.maximalAtlas (I^) ∞ (Fin m → M) := by
  refine mem_maximalAtlas_iff.2 ?_
  rintro _ ⟨e', he', rfl⟩
  have h' : ∀ i, e' i ∈ IsManifold.maximalAtlas I ∞ M := fun i => IsManifold.subset_maximalAtlas (he' i (mem_univ i))
  exact ⟨⟨contDiffOn_piChange he h', contDiffOn_piChange h' he⟩, ⟨contDiffOn_piChange h' he, contDiffOn_piChange he h'⟩⟩

/-- The derivative of a chart change of `M^m` has the derivatives of the chart changes of `M` as components. -/
theorem chartChangeDeriv_piChart {e : Fin m → OpenPartialHomeomorph M H} (he : ∀ i, e i ∈ IsManifold.maximalAtlas I ∞ M) {w : Fin m → M}
    (hw : ∀ i, w i ∈ (e i).source) (v : Fin m → F) (i : Fin m) :
    chartChangeDeriv (I^) (piChart e) (chartAt (ModelPi fun _ : Fin m => H) w) w v i = chartChangeDeriv I (e i) (chartAt H (w i)) (w i) (v i) := by
  have h1 := hasFDerivWithinAt_chartChangeDeriv (I := I^) (n := ∞) (by simp) (piChart_mem_maximalAtlas he)
    (IsManifold.chart_mem_maximalAtlas w) (mem_piChart_source.2 hw) (mem_chart_source _ w)
  have h2 := hasFDerivWithinAt_chartChangeDeriv (I := I) (n := ∞) (by simp) (he i)
    (IsManifold.chart_mem_maximalAtlas (w i)) (hw i) (mem_chart_source _ (w i))
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h1 h2
  have h3 := (hasFDerivAt_pi'.1 h1) i
  have h4 := HasFDerivAt.comp (g := I.extendCoordChange (e i) (chartAt H (w i))) ((piChart e).extend (I^) w) h2
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i).hasFDerivAt
  exact congrArg (fun A : (Fin m → F) →L[ℝ] F => A v) (h3.unique h4)

end PiChart

/-! ## 2. The integral in one chart -/

section OneChart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] {n : ℕ}

/-- **`∫_M η` is the integral in one chart `e`** if the complement of the domain of `e` is a null set in the charts of the atlas. -/
theorem orientedIntegral_eq_chartMass_of_null (b : Basis (Fin n) ℝ F) {o : TangentOrientation I M n} {τ η : ManifoldForm I M n}
    (hτ : OrientedByForm o τ) (hn : 0 < n) (hη : ManifoldForm.ContMDiffForm I ∞ η) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    (h0 : ∀ x : M, volume (ptCoord I b (chartAt H x) '' ((e.source)ᶜ ∩ (chartAt H x).source)) = 0) :
    orientedIntegral b o η = ∫ u in coordDom I b e, chartDensity b o η e u := by
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hE : MeasurableSet e.source := e.open_source.measurableSet
  have hz : massOn b o η (e.source)ᶜ = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨K, hK, hPK, hKs⟩ := (chosenPieces H M).cpt j
    refine setIntegral_measure_zero _ (measure_mono_null (image_mono ?_) (h0 ((chosenPieces H M).ctr j)))
    exact inter_subset_inter_right _ (hPK.trans hKs)
  rw [← massOn_univ, ← union_compl_self e.source, massOn_union b hτ hn hη hE hE.compl disjoint_compl_right, hz, add_zero,
    massOn_eq_chartMass b hτ hn hη b he hE Subset.rfl, chartMass_def]
  congr 2
  rw [ptCoord_image_eq b Subset.rfl]
  exact inter_eq_left.2 fun u hu => coordPt_mem hu

/-- If the coordinate frame is positive, the density is the value of the form on it. -/
lemma chartDensity_of_pos (b : Basis (Fin n) ℝ F) {o : TangentOrientation I M n} (η : ManifoldForm I M n)
    {e : OpenPartialHomeomorph M H} {u : EuclideanSpace ℝ (Fin n)}
    (h : IsPositiveBasis (tangentOrToModel (o (coordPt I b e u))) (coordFrame I b e (coordPt I b e u))) :
    chartDensity b o η e u = valueAt η (coordPt I b e u) (coordFrame I b e (coordPt I b e u)) := by
  obtain ⟨b', hb', ho⟩ := h
  unfold chartDensity signedValue
  rw [← hb', ← ho, frameSign_basis, one_mul]

/-- A family of `dim V` vectors on which a top form does not vanish is a basis. -/
lemma exists_basis_of_apply_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (hn : n = finrank ℝ V)
    (f : V [⋀^Fin n]→ₗ[ℝ] ℝ) {v : Fin n → V} (h : f v ≠ 0) : ∃ b : Basis (Fin n) ℝ V, ⇑b = v :=
  have hli : LinearIndependent ℝ v := by_contra fun h' => h (f.map_linearDependent v h')
  ⟨basisOfLinearIndependentOfCardEqFinrank' v hli (by rw [Fintype.card_fin]; exact hn), coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _⟩

end OneChart

/-! ## 3. The sphere -/

/-- `2 = dim S²`. -/
lemma two_mul_one_eq_finrank : 2 * 1 = finrank ℝ E2 := by simp [E2]

/-- A basis is positive for the orientation of `S²` by `ω` if `ω` is positive on it. -/
lemma orientation_eq_of_omS2_pos (w : S2) (b : Basis (Fin 2) ℝ E2) (h : 0 < omS2Map w (b 0) (b 1)) :
    b.orientation = tangentOrToModel (symplecticOrientation omS2 (d := 1) two_mul_one_eq_finrank w) := by
  refine (orientation_eq_symplecticOrientation_iff (om := omS2) (d := 1) two_mul_one_eq_finrank w b).2 ?_
  rw [valueAt_symplecticPower]
  refine twoPower_pos (d := 1) ⟨fun i j hij => absurd ?_ hij, fun i j hi hj => ?_⟩
  · have := i.2; have := j.2; omega
  · obtain rfl : i = 0 := Fin.ext (by have := i.2; have := j.2; change i.1 = 0; omega)
    obtain rfl : j = 1 := Fin.ext hj
    rw [valueAt_symplecticTwoForm]; exact h

private lemma null_of_subsingleton {S : Set S2} (hS : S.Subsingleton) (x : S2) (b : Basis (Fin 2) ℝ E2) :
    volume (ptCoord 𝓘(ℝ, E2) b (chartAt E2 x) '' S) = 0 := (hS.image _).measure_zero _

private lemma basisCoords_p1Basis2 (u : E2) : basisCoords p1Basis2 u = u := by
  have h : (basisCoords p1Basis2 : E2 →L[ℝ] E2).toLinearMap = LinearMap.id :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => basisCoords_unitVec p1Basis2 i
  exact DFunLike.congr_fun h u

private lemma t4fChi_compl_subsingleton : ((t4fChi.source)ᶜ).Subsingleton := p1fmCh_compl_subsingleton (-1) (by norm_num)

/-- **`∫_{S²} α`, with the orientation by `ω`, is the integral in the stereographic chart.** -/
theorem symplecticIntegral_sphere (α : smoothForms 𝓘(ℝ, E2) S2 2) : symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank α = p1fmInt α.1 := by
  rw [symplecticIntegral_eq omS2 (d := 1) two_mul_one_eq_finrank one_pos α p1Basis2,
    orientedIntegral_eq_chartMass_of_null p1Basis2 (orientedByForm_symplecticPower omS2 (d := 1) two_mul_one_eq_finrank) (by norm_num) α.2 t4fChi_mem
      fun x => null_of_subsingleton (t4fChi_compl_subsingleton.anti inter_subset_left) x p1Basis2]
  have hd : coordDom 𝓘(ℝ, E2) p1Basis2 t4fChi = univ := eq_univ_of_forall fun u => by
    change basisCoords p1Basis2 u ∈ (t4fChi.extend 𝓘(ℝ, E2)).target
    simp [t4fChi_target]
  rw [hd, Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hp : coordPt 𝓘(ℝ, E2) p1Basis2 t4fChi u = t4fChi.symm u := by
    change t4fChi.symm (basisCoords p1Basis2 u) = _
    rw [basisCoords_p1Basis2]
  have hs : t4fChi.symm u ∈ t4fChi.source := t4fChi.map_target (by rw [t4fChi_target]; trivial)
  have hfr : ∀ w ∈ t4fChi.source, IsPositiveBasis (tangentOrToModel (symplecticOrientation omS2 (d := 1) two_mul_one_eq_finrank w))
      (coordFrame 𝓘(ℝ, E2) p1Basis2 t4fChi w) := fun w hw => by
    have h0 : 0 < omS2Map w (coordFrame 𝓘(ℝ, E2) p1Basis2 t4fChi w 0) (coordFrame 𝓘(ℝ, E2) p1Basis2 t4fChi w 1) :=
      p1fmCh_pos (-1) (by norm_num) w hw
    obtain ⟨b, hb⟩ := exists_basis_of_apply_ne_zero (n := 2) two_mul_one_eq_finrank (valueAt p1fmOm w).toAlternatingMap
      (v := coordFrame 𝓘(ℝ, E2) p1Basis2 t4fChi w) (ne_of_gt (h0.trans_eq (p1fmOm_apply w _).symm))
    exact ⟨b, hb, orientation_eq_of_omS2_pos w b (by rw [hb]; exact h0)⟩
  refine (chartDensity_of_pos (n := 2) p1Basis2 α.1 (hfr _ (by rw [hp]; exact hs))).trans ?_
  rw [hp]; rfl

/-! ## 4. The product of three spheres -/

/-- **`pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`**, a `6`-form on `(S²)³`. -/
def sphereProductForm (α : Fin 3 → smoothForms 𝓘(ℝ, E2) S2 2) : smoothForms (powModel E2 3) (Fin 3 → S2) 6 :=
  smoothWedge (smoothWedge (projectionForm 0 (α 0)) (projectionForm 1 (α 1))) (projectionForm 2 (α 2))

private lemma valueAt_smoothWedge {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {k l : ℕ} (τ : smoothForms I M k) (σ : smoothForms I M l) (x : M) :
    valueAt (smoothWedge τ σ).1 x = altWedgeAt (valueAt τ.1 x) (valueAt σ.1 x) := rfl

private lemma altWedgeAt_altWedgeAt_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l r : ℕ} (a : V [⋀^Fin k]→L[ℝ] ℝ)
    (b : V [⋀^Fin l]→L[ℝ] ℝ) (c : V [⋀^Fin r]→L[ℝ] ℝ) (v : Fin (k + l + r) → V) :
    altWedgeAt (altWedgeAt a b) c v = altWedge (altWedge a.toAlternatingMap b.toAlternatingMap) c.toAlternatingMap v := by
  rw [altWedgeAt_apply]; rfl

/-- The form is the form `p1fmForm`, with the value `∏ᵢ αᵢ(uᵢ₀, uᵢ₁)` on block frames (`p1fm_form_block`). -/
theorem sphereProductForm_eq (α : Fin 3 → smoothForms 𝓘(ℝ, E2) S2 2) : (sphereProductForm α).1 = p1fmForm fun i => (α i).1 := by
  have hpr : ∀ (i : Fin 3) (w : Fin 3 → S2), (valueAt (projectionForm i (α i)).1 w).toAlternatingMap = p1fmPr i (α i).1 w := fun i w =>
    AlternatingMap.ext fun v => rfl
  have key : ∀ (w : Fin 3 → S2) (v : Fin (2 + 2 + 2) → Fin 3 → E2), altWedgeAt (altWedgeAt (valueAt (projectionForm 0 (α 0)).1 w)
      (valueAt (projectionForm 1 (α 1)).1 w)) (valueAt (projectionForm 2 (α 2)).1 w) v = valueAt (p1fmForm fun i => (α i).1) w v := fun w v => by
    rw [altWedgeAt_altWedgeAt_apply, hpr, hpr, hpr]
    have h := p1fm_form_eq_wedge (fun i => (α i).1) w
    rw [← h]; rfl
  have hv : ∀ w, valueAt (sphereProductForm α).1 w = altWedgeAt (altWedgeAt (valueAt (projectionForm 0 (α 0)).1 w)
      (valueAt (projectionForm 1 (α 1)).1 w)) (valueAt (projectionForm 2 (α 2)).1 w) := fun w => by
    rw [← valueAt_smoothWedge, ← valueAt_smoothWedge, sphereProductForm]
  exact funext fun w => (hv w).trans (ContinuousAlternatingMap.ext (key w))

/-- The form vanishes at `w` if one of the `αᵢ` vanishes at `wᵢ`. -/
theorem sphereProductForm_eq_zero (α : Fin 3 → smoothForms 𝓘(ℝ, E2) S2 2) {w : Fin 3 → S2} (i : Fin 3) (h : valueAt (α i).1 (w i) = 0) :
    valueAt (sphereProductForm α).1 w = 0 := by
  rw [sphereProductForm_eq]
  have h1 : p1fmCo (α i).1 (w i) = 0 := congrArg (fun f : E2 [⋀^Fin 2]→L[ℝ] ℝ => f p1Basis2) h
  change (∏ i, p1fmCo (α i).1 (w i)) • p1Det p1Basis = 0
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h1, zero_smul]

/-- **The product orientation of `(S²)³`**: a basis is positive iff `pr₁^*ω ∧ pr₂^*ω ∧ pr₃^*ω` is positive on it. -/
def sphereProductOrientation : TangentOrientation (powModel E2 3) (Fin 3 → S2) 6 := fun w => (p1CxOr3 w : Orientation ℝ (Fin 3 → E2) (Fin 6))

/-- The product orientation belongs to the form `pr₁^*ω ∧ pr₂^*ω ∧ pr₃^*ω`. -/
theorem orientedByForm_sphereProduct : OrientedByForm sphereProductOrientation (p1fmForm fun _ => p1fmOm) where
  smooth := p1fm_form_contMDiff fun _ => p1fmOm_contMDiff
  pos w b hb := by
    refine ((p1CxOr3_iff w b).1 hb).trans_eq ?_
    have h : ∀ i, p1fmCo p1fmOm (w i) = omS2Map (w i) (p1Basis2 0) (p1Basis2 1) := fun i => p1fmOm_apply (w i) _
    change (∏ i, omS2Map (w i) (p1Basis2 0) (p1Basis2 1)) * _ = (∏ i, p1fmCo p1fmOm (w i)) * _
    simp only [h]; rfl

lemma six_eq_finrank : 6 = finrank ℝ (Fin 3 → E2) := by
  rw [Module.finrank_pi_fintype]; simp [E2]

/-- A family of six vectors is a positive basis iff the form of the orientation is positive on it. -/
theorem isPositiveBasis_sphereProductOrientation_iff_pos (w : Fin 3 → S2) (v : Fin 6 → Fin 3 → E2) :
    IsPositiveBasis (tangentOrToModel (sphereProductOrientation w)) v ↔ 0 < p1CxDet3 w v := by
  constructor
  · rintro ⟨b, rfl, hb⟩; exact (p1CxOr3_iff w b).1 hb
  · intro h
    obtain ⟨b, hb⟩ := exists_basis_of_apply_ne_zero six_eq_finrank _ h.ne'
    exact ⟨b, hb, (p1CxOr3_iff w b).2 (by rw [hb]; exact h)⟩

section Complex

variable {J : AlmostComplexStructure E2 S2}

/-- The complex structure `J × J × J` on `T_w(S²)³`. -/
def sphereProductComplex (J : AlmostComplexStructure E2 S2) (w : Fin 3 → S2) : Module.End ℝ (Fin 3 → E2) :=
  LinearMap.pi fun i => (J.J (w i) : E2 →L[ℝ] E2).toLinearMap ∘ₗ LinearMap.proj i

lemma sphereProductComplex_apply (w : Fin 3 → S2) (v : Fin 3 → E2) (i : Fin 3) : sphereProductComplex J w v i = J.J (w i) (v i) := rfl

lemma sphereProductComplex_sq (w : Fin 3 → S2) : sphereProductComplex J w * sphereProductComplex J w = -1 :=
  LinearMap.ext fun v => funext fun i => DFunLike.congr_fun (J.sq (w i)) (v i)

/-- **The product orientation is the complex orientation of `(T_w(S²)³, J × J × J)`**, for every compatible `J`: a family of tangent vectors is a
positive basis iff it is linearly independent and its wedge lies in the ray of `c₁ ∧ Jc₁ ∧ c₂ ∧ Jc₂ ∧ c₃ ∧ Jc₃` for complex bases `c`. -/
theorem isPositiveBasis_sphereProductOrientation_iff (hJ : IsCompatible omS2 J) (w : Fin 3 → S2)
    (hsq : sphereProductComplex J w * sphereProductComplex J w = -1) (hd : 6 = finrank ℝ (Fin 3 → E2)) (v : Fin 6 → Fin 3 → E2) :
    IsPositiveBasis (tangentOrToModel (sphereProductOrientation w)) v ↔
      ∃ hv : LinearIndependent ℝ v, rayOfNeZero ℝ (wedge v hd) ((wedge_ne_zero_iff hd).2 hv) = p1orcRay (sphereProductComplex J w) hsq := by
  rw [isPositiveBasis_sphereProductOrientation_iff_pos]
  let c : Fin 3 → Fin 3 → E2 := fun i => Pi.single i (p1Basis2 0)
  let x : Fin 3 → Fin 2 → E2 := fun i => ![p1Basis2 0, J.J (w i) (p1Basis2 0)]
  have hfam : realFamily (d := 3) (sphereProductComplex J w) c = fun j => Pi.single (p1Idx.symm j).1 (x (p1Idx.symm j).1 (p1Idx.symm j).2) := by
    have h1 : ∀ i, sphereProductComplex J w (Pi.single i (p1Basis2 0)) = Pi.single i (J.J (w i) (p1Basis2 0)) := fun i => by
      funext k
      rw [sphereProductComplex_apply]
      by_cases hk : k = i
      · subst hk; simp
      · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, map_zero]
    funext j
    fin_cases j
    · rfl
    · exact h1 0
    · rfl
    · exact h1 1
    · rfl
    · exact h1 2
  have hpos : 0 < p1CxDet3 w (realFamily (d := 3) (sphereProductComplex J w) c) := by
    rw [hfam, p1CxDet3_block]
    exact Finset.prod_pos fun i _ => hJ.2 (w i) (p1Basis2 0) (p1Basis2.ne_zero 0)
  obtain ⟨u, hu⟩ := exists_basis_of_apply_ne_zero hd _ hpos.ne'
  have hc : P1orcBasis (sphereProductComplex J w) c :=
    ⟨(linearIndependent_p1orcRe_iff c).2 (by rw [← hu]; exact u.linearIndependent), by rw [← hd]⟩
  have hray : p1orcRay (sphereProductComplex J w) hsq = rayOfNeZero ℝ (wedge u hd) ((wedge_ne_zero_iff hd).2 u.linearIndependent) := by
    rw [p1orcRay_eq hsq hc, ray_eq_iff, wedge_p1orcRe (d := 3) c hc.2 hd, hu]
  have hval : p1CxDet3 w v = u.det v * p1CxDet3 w u := by
    have := congrArg (fun g : (Fin 3 → E2) [⋀^Fin 6]→ₗ[ℝ] ℝ => g v) (AlternatingMap.eq_smul_basis_det u (p1CxDet3 w))
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at this
    exact this.trans (mul_comm _ _)
  rw [← hu] at hpos
  have hR : ∀ hv : LinearIndependent ℝ v, (rayOfNeZero ℝ (wedge v hd) ((wedge_ne_zero_iff hd).2 hv) = p1orcRay (sphereProductComplex J w) hsq ↔
      0 < u.det v) := by
    intro hv
    have hne := (wedge_ne_zero_iff hd).2 u.linearIndependent
    have hv0 := (wedge_ne_zero_iff hd).2 hv
    have e := wedge_eq_det_smul' u v hd
    have hdet : u.det v ≠ 0 := fun h => hv0 (by rw [e, h, zero_smul])
    rw [hray, ray_eq_iff, e, SameRay.sameRay_comm]
    exact sameRay_smul_right_iff_of_ne hne hdet
  rw [hval, mul_pos_iff_of_pos_right hpos]
  constructor
  · intro h
    have hv : LinearIndependent ℝ v := by_contra fun h' => h.ne' (u.det.map_linearDependent v h')
    exact ⟨hv, (hR hv).2 h⟩
  · rintro ⟨hv, h⟩; exact (hR hv).1 h

end Complex

/-! ### The integral -/

/-- `χ̂ × χ̂ × χ̂`. -/
private def chi3 : OpenPartialHomeomorph (Fin 3 → S2) (ModelPi fun _ : Fin 3 => E2) := piChart fun _ => t4fChi

private lemma basisCoords_p1Basis (u : EuclideanSpace ℝ (Fin 6)) : basisCoords p1Basis u = p1Coord.symm u := by
  have h : (basisCoords p1Basis : EuclideanSpace ℝ (Fin 6) →L[ℝ] (Fin 3 → E2)).toLinearMap = p1Coord.symm.toLinearEquiv.toLinearMap :=
    (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis.ext fun i => by
      refine (basisCoords_unitVec p1Basis i).trans ?_
      rw [← p1Coord_symm_single, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; rfl
  exact DFunLike.congr_fun h u

private lemma measurePreserving_p1Coord_symm : MeasurePreserving (p1Coord.symm : EuclideanSpace ℝ (Fin 6) → Fin 3 → E2) volume volume :=
  MeasurePreserving.symm p1Coord.toHomeomorph.toMeasurableEquiv measurePreserving_p1Coord

private lemma chi3_null (x : Fin 3 → S2) :
    volume (ptCoord (powModel E2 3) p1Basis (chartAt (ModelPi fun _ : Fin 3 => E2) x) ''
      ((chi3.source)ᶜ ∩ (chartAt (ModelPi fun _ : Fin 3 => E2) x).source)) = 0 := by
  have h1 : ∀ i, volume ((fun y : Fin 3 → E2 => y i) ⁻¹' (chartAt E2 (x i) '' (t4fChi.source)ᶜ)) = 0 := fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume : Measure E2)) i).preimage_null
      ((t4fChi_compl_subsingleton.image _).measure_zero _)
  have h2 := measurePreserving_p1Coord_symm.quasiMeasurePreserving.preimage_null (measure_iUnion_null h1)
  refine measure_mono_null ?_ h2
  rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
  have : ∃ i, w i ∉ t4fChi.source := by
    by_contra h; push Not at h; exact hw (mem_piChart_source.2 h)
  obtain ⟨i, hi⟩ := this
  refine mem_iUnion.2 ⟨i, w i, hi, ?_⟩
  rw [← basisCoords_p1Basis]
  unfold ptCoord
  rw [ContinuousLinearEquiv.apply_symm_apply]; rfl

/-- The product of the three integrals, for the basis `p1Basis` of the model space. -/
private lemma orientedIntegral_sphereProductForm_aux (α : Fin 3 → smoothForms 𝓘(ℝ, E2) S2 2) :
    orientedIntegral p1Basis sphereProductOrientation (sphereProductForm α).1 = ∏ i, p1fmInt (α i).1 := by
  have hχ : chi3 ∈ IsManifold.maximalAtlas (powModel E2 3) ∞ (Fin 3 → S2) := piChart_mem_maximalAtlas fun _ => t4fChi_mem
  rw [orientedIntegral_eq_chartMass_of_null p1Basis orientedByForm_sphereProduct (by norm_num) (sphereProductForm α).2 hχ chi3_null]
  have hd : coordDom (powModel E2 3) p1Basis chi3 = univ := eq_univ_of_forall fun u => by
    refine ⟨by rw [ModelWithCorners.target_eq, ModelWithCorners.range_eq_univ]; trivial, fun i _ => ?_⟩
    change _ ∈ t4fChi.target
    rw [t4fChi_target]; trivial
  rw [hd, Measure.restrict_univ]
  have key : ∀ u, chartDensity p1Basis sphereProductOrientation (sphereProductForm α).1 chi3 u =
      ∏ i, p1fmCf t4fChi (α i).1 (p1Coord.symm u i) := fun u => by
    set w : Fin 3 → S2 := fun i => t4fChi.symm (p1Coord.symm u i) with hw
    have hp : coordPt (powModel E2 3) p1Basis chi3 u = w := by
      change (fun i => t4fChi.symm (basisCoords p1Basis u i)) = _
      rw [basisCoords_p1Basis]
    have hs : ∀ i, w i ∈ t4fChi.source := fun i => t4fChi.map_target (by rw [t4fChi_target]; trivial)
    have hf : coordFrame (powModel E2 3) p1Basis chi3 w = fun j => ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (w i)) (p1Basis j) :=
      funext fun j => funext fun i => chartChangeDeriv_piChart (fun _ => t4fChi_mem) hs (p1Basis j) i
    have hpos : IsPositiveBasis (tangentOrToModel (sphereProductOrientation w)) (coordFrame (powModel E2 3) p1Basis chi3 w) := by
      rw [isPositiveBasis_sphereProductOrientation_iff_pos, hf]; exact p1_chi3_frame_pos hs
    refine (chartDensity_of_pos p1Basis (sphereProductForm α).1 (by rw [hp]; exact hpos)).trans ?_
    rw [hp, hf, sphereProductForm_eq, funext fun j => p1os_chi3_frame_eq w j]
    exact p1fm_form_block (fun i => (α i).1) w fun i a => P1DiscData.dchiInv (w i) (p1Basis2 a)
  rw [integral_congr_ae (Eventually.of_forall key),
    measurePreserving_p1Coord_symm.integral_comp p1Coord.symm.toHomeomorph.measurableEmbedding
      (fun y : Fin 3 → E2 => ∏ i, p1fmCf t4fChi (α i).1 (y i))]
  exact integral_fintype_prod_volume_eq_prod fun i => p1fmCf t4fChi (α i).1

/-- **`∫_{(S²)³} pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃ = ∫_{S²} α₁ · ∫_{S²} α₂ · ∫_{S²} α₃`**, for the product orientation and every basis of the model space. -/
theorem orientedIntegral_sphereProductForm (b : Basis (Fin 6) ℝ (Fin 3 → E2)) (α : Fin 3 → smoothForms 𝓘(ℝ, E2) S2 2) :
    orientedIntegral b sphereProductOrientation (sphereProductForm α).1 =
      ∏ i, symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank (α i) := by
  rw [orientedIntegral_basis b orientedByForm_sphereProduct (by norm_num) (sphereProductForm α).2 p1Basis, orientedIntegral_sphereProductForm_aux]
  exact Finset.prod_congr rfl fun i _ => (symplecticIntegral_sphere (α i)).symm

/-! ## 5. Representatives with small support -/

/-- There is a smooth `2`-form of integral `1` with support in a given nonempty open set. -/
theorem exists_form_supported {U : Set S2} (hU : IsOpen U) (hne : U.Nonempty) : ∃ (γ : smoothForms 𝓘(ℝ, E2) S2 2) (K : Set S2), IsClosed K ∧ K ⊆ U ∧
    (∀ x ∉ K, valueAt γ.1 x = 0) ∧ p1fmInt γ.1 = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) x).mem_iff.1 (hU.mem_nhds hx)
  have hfs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f := f.contMDiff
  have hσ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (ManifoldForm.smulFun f p1fmOm) := p1fmOm_contMDiff.smulFun le_rfl hfs
  have hcf : ∀ y, p1fmCf t4fChi (ManifoldForm.smulFun f p1fmOm) y = f (t4fChi.symm y) * p1fmDens y := fun y => p1fmCf_smulFun _ _ _ y
  have hc : Continuous fun y => f (t4fChi.symm y) := hfs.continuous.comp (by
    have := t4fChi.continuousOn_symm; rwa [t4fChi_target, continuousOn_univ] at this)
  have hpos : 0 < p1fmInt (ManifoldForm.smulFun f p1fmOm) := by
    refine (integral_pos_iff_support_of_nonneg (fun y => ?_) (p1fmCf_integrable (-1) (by norm_num) hσ)).2 ?_
    · exact (mul_nonneg f.nonneg (p1fmDens_pos y).le).trans_eq (hcf y).symm
    have hsupp : support (p1fmCf t4fChi (ManifoldForm.smulFun f p1fmOm)) = {y | f (t4fChi.symm y) ≠ 0} := by
      ext y; rw [mem_support, hcf]; exact ⟨left_ne_zero_of_mul, fun h => mul_ne_zero h (p1fmDens_pos y).ne'⟩
    refine lt_of_lt_of_eq ?_ (congrArg volume hsupp).symm
    refine (isOpen_ne_fun hc continuous_const).measure_pos volume ?_
    -- the open set `f ≠ 0` contains a point of the domain of the chart
    have ho : IsOpen {z : S2 | f z ≠ 0} := isOpen_ne_fun hfs.continuous continuous_const
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hsub : {z : S2 | f z ≠ 0} ⊆ (t4fChi.source)ᶜ := fun z hz hzs =>
      (h ▸ (show t4fChi z ∈ {y | f (t4fChi.symm y) ≠ 0} by change f _ ≠ 0; rw [t4fChi.left_inv hzs]; exact hz) : t4fChi z ∈ (∅ : Set E2))
    have hx1 : f x ≠ 0 := by rw [f.eq_one]; exact one_ne_zero
    have hsS : ({z : S2 | f z ≠ 0} ∩ (chartAt E2 x).source).Subsingleton := (t4fChi_compl_subsingleton.anti hsub).anti inter_subset_left
    have h2 := (chartAt E2 x).isOpen_image_of_subset_source (ho.inter (chartAt E2 x).open_source) inter_subset_right
    exact (h2.measure_pos volume ⟨_, x, ⟨hx1, mem_chart_source E2 x⟩, rfl⟩).ne' ((hsS.image _).measure_zero _)
  refine ⟨(p1fmInt (ManifoldForm.smulFun f p1fmOm))⁻¹ • ⟨_, hσ⟩, tsupport f, isClosed_tsupport _, hf, fun z hz => ?_, ?_⟩
  · have h0 : f z = 0 := image_eq_zero_of_notMem_tsupport hz
    refine ContinuousAlternatingMap.ext fun v => ?_
    change _ * (f z * _) = (0 : ℝ)
    rw [h0, zero_mul, mul_zero]
  · exact (p1fmInt_smul _ _).trans (inv_mul_cancel₀ hpos.ne')

/-- **Every class in `H²(S²; ℝ)` has a representative with support in a given nonempty open set `U`**, with the same integral. -/
theorem exists_representative_supported {U : Set S2} (hU : IsOpen U) (hne : U.Nonempty) (α : closedForms 𝓘(ℝ, E2) S2 2) :
    ∃ (β : closedForms 𝓘(ℝ, E2) S2 2) (K : Set S2), IsClosed K ∧ K ⊆ U ∧ (∀ x ∉ K, valueAt β.1.1 x = 0) ∧
      totalDeRhamClass 𝓘(ℝ, E2) S2 2 β = totalDeRhamClass 𝓘(ℝ, E2) S2 2 α ∧
      symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank β.1 = symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank α.1 := by
  obtain ⟨γ, K, hK, hKU, h0, h1⟩ := exists_form_supported hU hne
  have hint : p1fmInt (p1fmInt α.1.1 • γ).1 = p1fmInt α.1.1 := (p1fmInt_smul _ _).trans (by rw [h1, mul_one])
  obtain ⟨η, hη, e⟩ := (p1fmInt_eq_iff (p1fmInt α.1.1 • γ).2 α.1.2).1 hint
  refine ⟨⟨p1fmInt α.1.1 • γ, mem_closedForms_of_top two_mul_one_eq_finrank _⟩, K, hK, hKU, fun x hx => ?_, ?_, ?_⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    change _ * valueAt γ.1 x v = (0 : ℝ)
    rw [h0 x hx]; exact mul_zero _
  · refine congrArg (DirectSum.lof ℝ ℕ (fun k => DeRhamCohomology 𝓘(ℝ, E2) S2 k) 2) (deRhamClassOf_eq_iff.2 ⟨⟨η, hη⟩, Subtype.ext ?_⟩)
    change ManifoldForm.extDeriv η = (p1fmInt α.1.1 • γ).1 - α.1.1
    rw [e, add_sub_cancel_left]
  · rw [symplecticIntegral_sphere, symplecticIntegral_sphere]; exact hint

end GWMemoir.General

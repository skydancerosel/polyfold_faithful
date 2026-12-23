import GWMemoir.P1Hs1

/-!
# The area is invariant under isomorphisms of noded surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.3–1.5
(pp. 3–5): the numbers `∫_C u*ω` over the components of the domain, and hence the class of a map,
depend only on the isomorphism class of the stable map.

* `p1hsPull φ σ`: the pull-back of a field of bilinear forms under a diffeomorphism;
* `p1hs_chartIntegral_iso`: the change of variables for the chart integrals of two surfaces;
* **`p1hs_area_iso`**: `∫_C (u ∘ φ)*ω = ∫_{φ(C)} u*ω` for a biholomorphic `φ` and `u` of class
  `C¹` on `φ(C)`;
* **`p1hs_class_iso`**: `u ∘ φ` has the class `[ℙ¹]` iff `u` has it, for `u` of class `C¹`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

section Chart

variable {m n : ℕ} {X : NodalSurface m} {Y : NodalSurface n}
  (φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞)

/-- The differential of `φ`. -/
def p1hsD (x : X.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x

/-- The differential of `φ⁻¹`. -/
def p1hsDi (y : Y.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm y

lemma p1hs_Di_D (x : X.S) (v : E2) : p1hsDi φ (φ x) (p1hsD φ x v) = v := by
  have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ.symm ∘ φ) x =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm (φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x) :=
    mfderiv_comp x ((φ.symm.contMDiff _).mdifferentiableAt (by simp))
      ((φ.contMDiff x).mdifferentiableAt (by simp))
  have h2 : (φ.symm ∘ φ : X.S → X.S) = id := funext φ.symm_apply_apply
  rw [h2, mfderiv_id] at h1
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).symm

/-- `φ` is biholomorphic. -/
def P1hsHolo : Prop := ∀ x, (p1hsD φ x).comp (X.j.J x) = (Y.j.J (φ x)).comp (p1hsD φ x)

/-- The pull-back `φ*σ` of a field of bilinear forms. -/
def p1hsPull (σ : Y.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (x : X.S) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (σ (φ x)).bilinearComp (p1hsD φ x) (p1hsD φ x)

variable {φ}

/-- `φ` read in the charts at `i` and `j`. -/
def p1hsF (φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞) (i : X.S) (j : Y.S) (y : E2) : E2 :=
  extChartAt 𝓘(ℝ, E2) j (φ (X.areaPt i y))

/-- The differential of `p1hsF`. -/
def p1hsA (φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞) (i : X.S) (j : Y.S) (y : E2) :
    E2 →L[ℝ] E2 :=
  (X.areaMD (fun x => extChartAt 𝓘(ℝ, E2) j (φ x)) (X.areaPt i y)).comp (X.areaT i y)

section Pt

variable {i : X.S} {j : Y.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
  (hj : φ (X.areaPt i y) ∈ (extChartAt 𝓘(ℝ, E2) j).source)

include hj in
lemma p1hs_g_mdiff : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
    (fun x => extChartAt 𝓘(ℝ, E2) j (φ x)) (X.areaPt i y) :=
  (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E2)) (by rwa [← extChartAt_source 𝓘(ℝ, E2)])).comp _
    ((φ.contMDiff _).mdifferentiableAt (by simp))

include hy hj in
lemma p1hsF_hasFDerivAt : HasFDerivAt (p1hsF φ i j) (p1hsA φ i j y) y :=
  NodalSurface.hasFDerivAt_comp_areaPt hy (p1hs_g_mdiff hj)

include hj in
/-- `T_j ∘ D(ψ_j ∘ φ) = Dφ`. -/
lemma p1hs_areaT_g (v : E2) : Y.areaT j (p1hsF φ i j y)
    (X.areaMD (fun x => extChartAt 𝓘(ℝ, E2) j (φ x)) (X.areaPt i y) v) =
      p1hsD φ (X.areaPt i y) v := by
  set p := X.areaPt i y
  have ht : p1hsF φ i j y ∈ (extChartAt 𝓘(ℝ, E2) j).target :=
    (extChartAt 𝓘(ℝ, E2) j).map_source hj
  obtain ⟨hd, he⟩ := NodalSurface.mfderiv_areaPt (X := Y) ht
  have hloc : (φ : X.S → Y.S) =ᶠ[𝓝 p]
      (extChartAt 𝓘(ℝ, E2) j).symm ∘ fun x => extChartAt 𝓘(ℝ, E2) j (φ x) := by
    filter_upwards [φ.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source j).mem_nhds hj)] with z hz
    exact ((extChartAt 𝓘(ℝ, E2) j).left_inv hz).symm
  have h1 := mfderiv_comp p hd (p1hs_g_mdiff hj)
  have h2 := hloc.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2))
  unfold p1hsD
  rw [← he]
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) (h2.trans h1)).symm

include hj in
lemma p1hs_areaT_A (w : E2) : Y.areaT j (p1hsF φ i j y) (p1hsA φ i j y w) =
    p1hsD φ (X.areaPt i y) (X.areaT i y w) := p1hs_areaT_g hj _

include hy hj in
/-- **The orientation signs** of a biholomorphic map read in charts. -/
lemma p1hs_areaSgn (hφ : P1hsHolo φ) : X.areaSgn i y =
    SignType.sign (p1hsA φ i j y).det * Y.areaSgn j (p1hsF φ i j y) := by
  set p := X.areaPt i y with hp
  have hi : p ∈ (extChartAt 𝓘(ℝ, E2) i).source := NodalSurface.areaPt_mem hy
  have hpp := mem_extChartAt_source (I := 𝓘(ℝ, E2)) p
  have hqq := mem_extChartAt_source (I := 𝓘(ℝ, E2)) (φ p)
  have ht : p1hsF φ i j y ∈ (extChartAt 𝓘(ℝ, E2) j).target :=
    (extChartAt 𝓘(ℝ, E2) j).map_source hj
  have hq : Y.areaPt j (p1hsF φ i j y) = φ p := NodalSurface.areaPt_extChartAt hj
  set B : E2 →L[ℝ] E2 := (tangentCoordChange 𝓘(ℝ, E2) p i p).comp
    ((p1hsDi φ (φ p)).comp (Y.areaT j (p1hsF φ i j y))) with hB
  have hTT : ∀ w, tangentCoordChange 𝓘(ℝ, E2) p i p (X.areaT i y w) = w := fun w => by
    unfold NodalSurface.areaT
    rw [tangentCoordChange_comp ⟨⟨hi, hpp⟩, hi⟩, tangentCoordChange_self hi]
  have hBA : ∀ w, B (p1hsA φ i j y w) = w := fun w => by
    simp only [hB, ContinuousLinearMap.comp_apply]
    rw [p1hs_areaT_A hj, p1hs_Di_D, hTT]
  have hJ : ∀ w, X.areaJ i y w = B (Y.areaJ j (p1hsF φ i j y) (p1hsA φ i j y w)) := fun w => by
    simp only [hB, NodalSurface.areaJ, ContinuousLinearMap.comp_apply]
    rw [p1hs_areaT_A hj]
    have e : ∀ v, Y.areaT j (p1hsF φ i j y) (tangentCoordChange 𝓘(ℝ, E2)
        (Y.areaPt j (p1hsF φ i j y)) j (Y.areaPt j (p1hsF φ i j y)) v) = v := fun v => by
      unfold NodalSurface.areaT
      rw [hq, tangentCoordChange_comp ⟨⟨hqq, hj⟩, hqq⟩, tangentCoordChange_self hqq]
    rw [e, hq]
    have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T (X.areaT i y w)) (hφ p)
    simp only [ContinuousLinearMap.comp_apply] at h2
    rw [← h2, p1hs_Di_D]
  unfold NodalSurface.areaSgn
  rw [hJ]
  exact area_sign_conj _ _ _ (NodalSurface.areaJ_sq ht) hBA

end Pt

/-- **The change of variables for the chart integrals of two surfaces**: for a biholomorphic `φ`
and an alternating field `σ` on `Y` vanishing outside a set `K` in the source of the chart at `j`
whose preimage lies in the source of the chart at `i`. -/
theorem p1hs_chartIntegral_iso (hφ : P1hsHolo φ) {i : X.S} {j : Y.S}
    {σ : Y.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (halt : ∀ x a, σ x a a = 0) {K : Set Y.S}
    (hKj : K ⊆ (extChartAt 𝓘(ℝ, E2) j).source)
    (hKi : ∀ x, φ x ∈ K → x ∈ (extChartAt 𝓘(ℝ, E2) i).source) (h0 : ∀ x ∉ K, σ x = 0) :
    X.chartIntegral i (p1hsPull φ σ) = Y.chartIntegral j σ := by
  set ei := extChartAt 𝓘(ℝ, E2) i with hei
  set ej := extChartAt 𝓘(ℝ, E2) j with hej
  set s := ei.target ∩ ei.symm ⁻¹' (φ ⁻¹' ej.source) with hs
  have hso : IsOpen s := (continuousOn_extChartAt_symm i).isOpen_inter_preimage
    (isOpen_extChartAt_target i) ((isOpen_extChartAt_source j).preimage φ.continuous)
  have hderiv : ∀ y ∈ s, HasFDerivWithinAt (p1hsF φ i j) (p1hsA φ i j y) s y := fun y hy =>
    (p1hsF_hasFDerivAt hy.1 hy.2).hasFDerivWithinAt
  have hinj : InjOn (p1hsF φ i j) s := by
    intro y₁ h₁ y₂ h₂ he
    exact ei.symm.injOn h₁.1 h₂.1 (φ.injective (ej.injOn h₁.2 h₂.2 he))
  have himg : p1hsF φ i j '' s ⊆ ej.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact ej.map_source hy.2
  have hzj : ∀ y ∈ ej.target \ p1hsF φ i j '' s, Y.areaDens j σ y = 0 := by
    intro y hy
    have hK' : Y.areaPt j y ∉ K := by
      intro hk
      apply hy.2
      have h1 : φ (φ.symm (Y.areaPt j y)) = Y.areaPt j y := φ.apply_symm_apply _
      have h2 := hKi (φ.symm (Y.areaPt j y)) (by rw [h1]; exact hk)
      have h3 : X.areaPt i (ei (φ.symm (Y.areaPt j y))) = φ.symm (Y.areaPt j y) :=
        NodalSurface.areaPt_extChartAt h2
      refine ⟨ei (φ.symm (Y.areaPt j y)), ⟨ei.map_source h2, ?_⟩, ?_⟩
      · change φ (X.areaPt i (ei (φ.symm (Y.areaPt j y)))) ∈ ej.source
        rw [h3, h1]; exact hKj hk
      · unfold p1hsF
        rw [h3, h1]; exact NodalSurface.extChartAt_areaPt hy.1
    simp [NodalSurface.areaDens, h0 _ hK']
  have hzi : ∀ y ∈ ei.target \ s, X.areaDens i (p1hsPull φ σ) y = 0 := by
    intro y hy
    have hK' : φ (X.areaPt i y) ∉ K := fun hk => hy.2 ⟨hy.1, hKj hk⟩
    simp [NodalSurface.areaDens, p1hsPull, h0 _ hK']
  rw [NodalSurface.chartIntegral_eq_areaDens, NodalSurface.chartIntegral_eq_areaDens,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_extChartAt_target j).measurableSet
      himg hzj,
    integral_image_eq_integral_abs_det_fderiv_smul volume hso.measurableSet hderiv hinj,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_extChartAt_target i).measurableSet
      inter_subset_left hzi]
  refine setIntegral_congr_fun hso.measurableSet fun y hy => ?_
  have hj : φ (X.areaPt i y) ∈ ej.source := hy.2
  simp only [smul_eq_mul]
  set A := p1hsA φ i j y with hA
  have hB := area_bilin_comp ((σ (φ (X.areaPt i y))).bilinearComp (Y.areaT j (p1hsF φ i j y))
    (Y.areaT j (p1hsF φ i j y))) (fun a => halt _ _) A
  simp only [ContinuousLinearMap.bilinearComp_apply] at hB
  rw [p1hs_areaT_A hj, p1hs_areaT_A hj] at hB
  unfold NodalSurface.areaDens p1hsPull
  simp only [ContinuousLinearMap.bilinearComp_apply]
  rw [show Y.areaPt j (p1hsF φ i j y) = φ (X.areaPt i y) from NodalSurface.areaPt_extChartAt hj,
    hB, p1hs_areaSgn hy.1 hj hφ, ← sign_mul_self A.det]
  ring

end Chart

/-! ## 2. The area -/

section Area

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m n : ℕ} {X : NodalSurface m} {Y : NodalSurface n}
  {φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞}

lemma p1hs_mem_component (φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞) {x z : X.S} :
    φ z ∈ connectedComponent (φ x) ↔ z ∈ connectedComponent x := by
  constructor
  · intro h
    have h1 := φ.symm.continuous.image_connectedComponent_subset (φ x) (mem_image_of_mem _ h)
    rwa [φ.symm_apply_apply, φ.symm_apply_apply] at h1
  · intro h
    exact φ.continuous.image_connectedComponent_subset x (mem_image_of_mem _ h)

/-- **The area under an isomorphism**: `∫_C (u ∘ φ)*ω = ∫_{φ(C)} u*ω`. -/
theorem p1hs_area_iso (om : SymplecticForm E Q) (hφ : P1hsHolo φ) {u : Y.S → Q} (x : X.S)
    (hu : ∀ y ∈ connectedComponent (φ x), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) :
    X.area om (u ∘ φ) x = Y.area om u (φ x) := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have : LocallyConnectedSpace Y.S := ChartedSpace.locallyConnectedSpace E2 Y.S
  rw [p1na_area_eq, p1na_area_eq]
  set C := connectedComponent x
  set C' := connectedComponent (φ x)
  have hu' : ∀ y ∈ C, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (u ∘ φ) y := fun y hy =>
    (hu _ ((p1hs_mem_component φ).2 hy)).comp y ((φ.contMDiff y).of_le (by simp))
  set F := C.indicator (p1naPull X om (u ∘ φ)) with hF
  set G := C'.indicator (p1naPull Y om u) with hG
  have hFG : ∀ z, F z = p1hsPull φ G z := fun z => by
    by_cases hz : z ∈ C
    · have hz' := (p1hs_mem_component φ).2 hz
      have h1 := mfderiv_comp z ((hu _ hz').mdifferentiableAt one_ne_zero)
        ((φ.contMDiff z).mdifferentiableAt (by simp))
      have e1 : F z = p1naPull X om (u ∘ φ) z := indicator_of_mem hz _
      have e2 : G (φ z) = p1naPull Y om u (φ z) := indicator_of_mem hz' _
      unfold p1hsPull
      rw [e1, e2]
      unfold p1naPull
      rw [h1]
      rfl
    · have hz' : φ z ∉ C' := fun h => hz ((p1hs_mem_component φ).1 h)
      have e1 : F z = 0 := indicator_of_notMem hz _
      have e2 : G (φ z) = 0 := indicator_of_notMem hz' _
      unfold p1hsPull
      rw [e1, e2]
      rfl
  have hGalt : ∀ z a, G z a a = 0 := fun z a => by
    by_cases hz : z ∈ C'
    · have e2 : G z = p1naPull Y om u z := indicator_of_mem hz _
      rw [e2]
      have h := om.antisymm (u z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z a)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z a)
      change om.form (u z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z a)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z a) = 0
      linarith
    · have e2 : G z = 0 := indicator_of_notMem hz _
      rw [e2]; rfl
  obtain ⟨ρ, s, hρ, hρ1, hX⟩ := p1na_surfaceIntegral_eq_sum X
  obtain ⟨θ, t, hθ, hθ1, hY⟩ := p1na_surfaceIntegral_eq_sum Y
  rw [hX, hY]
  have h1 : ∀ i ∈ s, X.chartIntegral i (fun z => ρ i z • F z) =
      ∑ j ∈ t, X.chartIntegral i fun z => (ρ i z * θ j (φ z)) • F z := fun i _ => by
    rw [← NodalSurface.chartIntegral_finsetSum t i fun j z => (ρ i z * θ j (φ z)) • F z]
    · congr 1
      funext z
      rw [← Finset.sum_smul, ← Finset.mul_sum, hθ1, mul_one]
    · intro j _
      exact p1na_integrableOn_dens X om isOpen_connectedComponent isClosed_connectedComponent hu' i
        ((ρ i).contMDiff.continuous.mul ((θ j).contMDiff.continuous.comp φ.continuous))
        ((tsupport_mul_subset_left (f := ρ i) (g := fun z => θ j (φ z))).trans (hρ i))
  have h2 : ∀ j ∈ t, Y.chartIntegral j (fun z => θ j z • G z) =
      ∑ i ∈ s, Y.chartIntegral j fun z => (θ j z * ρ i (φ.symm z)) • G z := fun j _ => by
    rw [← NodalSurface.chartIntegral_finsetSum s j fun i z => (θ j z * ρ i (φ.symm z)) • G z]
    · congr 1
      funext z
      rw [← Finset.sum_smul, ← Finset.mul_sum, hρ1, mul_one]
    · intro i _
      exact p1na_integrableOn_dens Y om isOpen_connectedComponent isClosed_connectedComponent hu j
        ((θ j).contMDiff.continuous.mul ((ρ i).contMDiff.continuous.comp φ.symm.continuous))
        ((tsupport_mul_subset_left (f := θ j) (g := fun z => ρ i (φ.symm z))).trans (hθ j))
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h3 := p1hs_chartIntegral_iso hφ (i := i) (j := j)
    (σ := fun z => (θ j z * ρ i (φ.symm z)) • G z)
    (fun z a => by
      change (θ j z * ρ i (φ.symm z)) • G z a a = 0
      rw [hGalt, smul_zero])
    (K := {z | θ j z * ρ i (φ.symm z) ≠ 0})
    (fun z hz => hθ j (subset_tsupport _ (left_ne_zero_of_mul hz)))
    (fun z hz => hρ i (subset_tsupport _ (by
      have := right_ne_zero_of_mul hz
      rwa [φ.symm_apply_apply] at this)))
    (fun z hz => by
      have : θ j z * ρ i (φ.symm z) = 0 := not_not.1 hz
      rw [this, zero_smul])
  rw [← h3]
  congr 1
  funext z
  rw [hFG, mul_comm]
  ext a b
  simp [p1hsPull]

/-- **The class `[ℙ¹]` under an isomorphism.** -/
theorem p1hs_class_iso (hφ : P1hsHolo φ) {u : Y.S → S2}
    (hu : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u y) :
    P1soClass X (u ∘ φ) ↔ P1soClass Y u := by
  let e : ConnectedComponents X.S ≃ ConnectedComponents Y.S :=
    { toFun := φ.continuous.connectedComponentsMap
      invFun := φ.symm.continuous.connectedComponentsMap
      left_inv := fun D => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe D
        change ConnectedComponents.mk (φ.symm (φ x)) = _
        rw [φ.symm_apply_apply]
      right_inv := fun D => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe D
        change ConnectedComponents.mk (φ (φ.symm x)) = _
        rw [φ.apply_symm_apply] }
  have key : ∑ᶠ D : ConnectedComponents X.S, X.area omS2 (u ∘ φ) D.out =
      ∑ᶠ D : ConnectedComponents Y.S, Y.area omS2 u D.out := by
    rw [← finsum_comp_equiv e]
    refine finsum_congr fun D => ?_
    rw [p1hs_area_iso omS2 hφ _ fun y _ => hu y]
    refine p1so_area_congr_comp (p1soK_eq'.1 ?_)
    rw [p1soK_out]
    change ConnectedComponents.mk (φ D.out) = _
    exact congrArg e (p1soK_out D)
  unfold P1soClass
  rw [key]

end Area

end GWMemoir

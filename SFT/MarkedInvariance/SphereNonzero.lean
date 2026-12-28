import SFT.MarkedInvariance.ValueSwap
import SFT.MarkedInvariance.SphereDensity

/-!
# Where the local integrals are zero and where they are not

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.4 and 9.5.

* **`PerturbationOver.exists_localInteg_ne_zero`**: if `η q ≠ 0`, then at the constant sphere with the value `q` there are in each neighbourhood of `q` sets of values with a local integral `≠ 0`.
* **`PerturbationOver.localInteg_eq_zero`**: the local integral over a set of objects with values in the set `{η = 0}` is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

universe u

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}



/-- The integral of a function which is continuous and not `0` at a point is not `0` over the small open sets which contain the point. -/
theorem exists_setIntegral_ne_zero {f : Par k → ℝ} {t₀ : Par k} (hf : ContinuousAt f t₀) (h0 : f t₀ ≠ 0) : ∃ B ∈ 𝓝 t₀, ∀ T ⊆ B, IsOpen T → t₀ ∈ T → IntegrableOn f T → ∫ t in T, f t ≠ 0 := by
  have h1 : 0 < f t₀ * f t₀ := mul_self_pos.2 h0
  have h2 : ∀ᶠ t in 𝓝 t₀, f t₀ * f t₀ / 2 < f t₀ * f t := (continuousAt_const.mul hf).eventually (lt_mem_nhds (show f t₀ * f t₀ / 2 < f t₀ * f t₀ by linarith))
  refine ⟨_, inter_mem h2 (Metric.ball_mem_nhds t₀ one_pos), fun T hT hTo hT₀ hi h3 => ?_⟩
  have hfin : volume T ≠ ⊤ := ((measure_mono (hT.trans inter_subset_right)).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  have hpos : 0 < volume.real T := ENNReal.toReal_pos (hTo.measure_pos volume ⟨t₀, hT₀⟩).ne' hfin
  have h4 := setIntegral_ge_of_const_le_real (f := fun t => f t₀ * f t) hTo.measurableSet hfin (fun t ht => (hT ht).1.le) (hi.const_mul _)
  rw [integral_const_mul, h3, mul_zero] at h4
  have h5 : 0 < f t₀ * f t₀ / 2 * volume.real T := mul_pos (by linarith) hpos
  linarith

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) {e : E ≃L[ℝ] Par k}
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)
  {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy}

include h hn hR hs hz

/-- The form `τ ∧ Ω_w` in the coordinates, near the object. -/
theorem PerturbationOver.eventually_form_coords {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀) (w : List τ) : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x₀), ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a → IsOneSol R 𝒰 Λ a → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support,
      ∀ v : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber y, (∀ i, L (v i) = 0) → sphereBlockForm R hρ Θ β η w y v = extProd rfl (valueRep e q₁ η) (K.restRep hρ Θ β w) (K.F a) fun i => K.T (v i).1 := by
  filter_upwards [K.isOpen_V.mem_nhds K.mem_V] with a ha y hya hsol L hL v hv
  subst hya
  exact sphereBlockForm_coords h hn hR hs hz K ha hsol hL hρ Θ β η w v hv

set_option maxHeartbeats 1600000 in
-- the types of the operators and of the forms are large
/-- **The local integrals at a constant sphere are not all `0`**, if `η q ≠ 0`. -/
theorem PerturbationOver.exists_localInteg_ne_zero (hz₀ : ZeroOnSpheres (H := H) 𝒰 Λ) (hco : HasSphereCoords R 𝒰 Λ e) {γ : Building H 3 (δ.δ 0).δ} (hγ : γ.cls = blockSphereCls) (hγt : γ.data.top = 0) (hγs : IsSolutionFor 𝒰 Λ γ) {q : Q} (hγq : γ.HasMarkValue q) (h0 : η q ≠ 0)
    {x₂ : R.S.A.X.PObj.Level 1} (hx₂s : R.S.A.X.PObj.levelVal 1 x₂ ∈ R.S.A.X.PObj.smoothSet) (hx₂ : R.g (R.S.A.X.PObj.levelVal 1 x₂) = buildingClass δ γ)
    (C : R.S.A.X.OrientedTameStructure (k + wordDeg d []) ((indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + wordDeg d [] : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₂))
    (hC : C.Represents (extT (indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + wordDeg d [] : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o)))
    (hCm : 0 < k + wordDeg d [] → ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + wordDeg d [])).msheets) :
    ∃ Y₀ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x₂), ∀ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x₂), Y ⊆ Y₀ → ∀ A ∈ 𝓝 q, ∃ V ⊆ A, @MeasurableSet Q (borel Q) V ∧ localInteg C ⟨sphereBlockForm R hρ Θ β η [], sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη []⟩ {a ∈ Y | R.g a ∈ valueSet δ V} ≠ 0 := by
  obtain ⟨K⟩ := hco γ hγs hγt q q q hγq (mem_chart_source E q) x₂ hx₂s hx₂
  have hx' : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₂) := ⟨γ, hx₂, hγt, hγs⟩
  have hγ3 : γ.data.mark.ncard = 3 := by rw [← cls_marks γ, hγ]; rfl
  have hkE : k = Module.finrank ℝ E := by rw [e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hk : 0 < k := by have := H.dim; omega
  obtain ⟨s, hs1, Y₀, hY₀, hxY₀, hYK, hYs, hYr, -, 𝒜, h𝒜, k2⟩ := h.exists_sphere_factor_rest hz₀ hn hR hs hz K hx' (by rw [hx₂]; exact mem_classSet_iff.2 hγ) ⟨γ, q, hx₂, mem_markedSet.1 (hs hγs.1), hγq, rfl⟩ C hC hCm
    (α := ⟨sphereBlockForm R hρ Θ β η [], sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη []⟩) (h.eventually_form_coords hn hR hs hz hρ Θ β η K []) (K.restRep_nil hs hz hρ Θ β K.mem_V hx' hx₂ hγ3)
  refine ⟨Y₀, hY₀.mem_nhds hxY₀, fun Y hY hYY A hA => ?_⟩
  obtain ⟨W, hW, W₁, hW₁, hsh⟩ := K.shift Y hY
  have ht₀ : (K.F (R.S.A.X.PObj.levelVal 1 x₂)).1 = valueChart e q q := (K.value _ K.mem_source K.mem_O γ hx₂ hγt hγs q hγq).2
  obtain ⟨B, hB, hint⟩ := exists_setIntegral_ne_zero (continuousAt_valueRep e q η hη (mem_chart_source E q) (parBasis k)) (valueRep_ne_zero e q η h0)
  have hB' : B ∩ W₁ ∈ 𝓝 (valueChart e q q) := inter_mem hB (ht₀ ▸ hW₁)
  let V : Set Q := ((chartAt E q).source ∩ valueChart e q ⁻¹' interior (B ∩ W₁)) ∩ interior (A ∩ 𝒜)
  have hVo : IsOpen V := ((continuousOn_valueChart e q).isOpen_inter_preimage (chartAt E q).open_source isOpen_interior).inter isOpen_interior
  have hqV : q ∈ V := ⟨⟨mem_chart_source E q, mem_interior_iff_mem_nhds.2 hB'⟩, mem_interior_iff_mem_nhds.2 (inter_mem hA h𝒜)⟩
  have hVA : V ⊆ A ∩ 𝒜 := inter_subset_right.trans interior_subset
  have hVs : V ⊆ (chartAt E q).source := fun p hp => hp.1.1
  have hVB : valueChart e q '' V ⊆ B ∩ W₁ := image_subset_iff.2 fun p hp => interior_subset (s := B ∩ W₁) hp.1.2
  have mV : @MeasurableSet Q (borel Q) V := MeasurableSpace.measurableSet_generateFrom hVo
  have hTo : IsOpen (valueChart e q '' V) := by
    have h1 : valueChart e q '' V = e '' (chartAt E q '' V) := by rw [image_image]; rfl
    rw [h1]
    exact e.toHomeomorph.isOpenMap _ ((chartAt E q).isOpen_image_of_subset_source hVo hVs)
  obtain ⟨i1, e1⟩ := k2 V (hVA.trans inter_subset_right) mV
  refine ⟨V, hVA.trans inter_subset_left, mV, ?_⟩
  have h5 : localInteg C ⟨sphereBlockForm R hρ Θ β η [], sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη []⟩ {a ∈ Y | R.g a ∈ valueSet δ V} = localInteg C ⟨sphereBlockForm R hρ Θ β η [], sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη []⟩ {a ∈ Y₀ | R.g a ∈ valueSet δ V} := by
    unfold localInteg
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    refine partInteg_congr (A := R.S.A.baseEP) (show k + 0 ≠ 0 from hk.ne') _ _ _ _ fun a ha => ⟨fun h6 => ⟨hYY h6.1, h6.2⟩, fun h6 => ⟨?_, h6.2⟩⟩
    have hsa := hYs i a ha h6.1
    have haK := (hYK h6.1).2
    have h7 := (K.mem_valueSet_iff hs hz haK hsa hVs).1 h6.2
    obtain ⟨y', hy', k3, k4, k5, k6⟩ := hsh _ (mem_of_mem_nhds hW) hx' _ (hVB h7).2
    have h8 : a = y' := K.inj a haK.1 haK.2 y' k3 k4 hsa k5 ((Prod.ext rfl (hYr a h6.1 hsa) : K.F a = ((K.F a).1, (K.F (R.S.A.X.PObj.levelVal 1 x₂)).2)).trans k6.symm)
    exact h8 ▸ hy'
  rw [h5]
  refine fun h6 => ?_
  have h7 : (s : ℝ) * (Sheet.full k).integ (valueRep e q η) (valueChart e q '' V) = 0 := e1.symm.trans h6
  have hs0 : (s : ℝ) ≠ 0 := by rcases hs1 with h8 | h8 <;> rw [h8] <;> norm_num
  have hpar : (Sheet.full k).par (valueChart e q '' V) = valueChart e q '' V := ext fun t => ⟨fun ht => ht.2, fun ht => ⟨mem_univ _, ht⟩⟩
  have hd : (Sheet.full k).dens (valueRep e q η) = fun t => valueRep e q η t (parBasis k) := funext fun t => one_mul _
  have h9 := (mul_eq_zero.1 h7).resolve_left hs0
  unfold Sheet.integ at h9
  rw [hpar, hd] at h9 i1
  exact hint _ (hVB.trans inter_subset_left) hTo ⟨q, hqV, rfl⟩ i1 h9

set_option maxHeartbeats 1600000 in
-- the types of the operators and of the forms are large
/-- **The local integral over objects with values in `{η = 0}` is `0`.** -/
theorem PerturbationOver.localInteg_eq_zero (hco : HasSphereCoords R 𝒰 Λ e) {α : Building H 3 (δ.δ 0).δ} (hα : α.data.top = 0) (hαs : IsSolutionFor 𝒰 Λ α) {x₀ : R.S.A.X.PObj.Level 1} (hx₀s : R.S.A.X.PObj.levelVal 1 x₀ ∈ R.S.A.X.PObj.smoothSet) (hx₀ : R.g (R.S.A.X.PObj.levelVal 1 x₀) = buildingClass δ α)
    (w : List τ) {a : BClass H} (C : R.S.A.X.OrientedTameStructure (k + wordDeg d w) ((indexClassPart R 𝒰 a (k + wordDeg d w : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀))
    (hC : C.Represents (extT (indexClassPart R 𝒰 a (k + wordDeg d w : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o)))
    (hCm : 0 < k + wordDeg d w → ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + wordDeg d w)).msheets) :
    ∃ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x₀), ∀ Z : Set Q, (∀ q ∈ Z, η q = 0) → ∀ D ⊆ Y, MeasurableSet[borel R.S.A.Obj] D → R.g '' D ⊆ valueSet δ Z → localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ D = 0 := by
  have hx : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₀) := ⟨α, hx₀, hα, hαs⟩
  obtain ⟨γ, -, q, hγ, hγs, hγt, hγq, -⟩ := hx.exists_value hs hz
  obtain ⟨K⟩ := hco γ hγs hγt q q q hγq (mem_chart_source E q) x₀ hx₀s hγ
  have hkE : k = Module.finrank ℝ E := by rw [e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hk : 0 < k + wordDeg d w := by have := H.dim; omega
  obtain ⟨V, hV, c, hc, hbV, hVU, hVK, hVs, -, main⟩ := h.exists_sphere_sheets hn hR K hx (p := k + wordDeg d w) hk C hC (hCm hk) (U := _) (h.eventually_form_coords hn hR hs hz hρ Θ β η K w)
  refine ⟨V, hV.mem_nhds hbV, fun Z hZ D hD mD hDZ => ?_⟩
  obtain ⟨-, m2⟩ := main ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ (extProd rfl (valueRep e q η) (K.restRep hρ Θ β w)) fun y hyV hsy L hL v hv => hVU hyV y rfl hsy L hL v hv
  unfold localInteg
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  rw [m2 i D (K.F '' {a ∈ D | IsOneSol R 𝒰 Λ a}) mD hD (fun a ha => ⟨fun h4 => ⟨a, ⟨h4, hVs i a ha⟩, rfl⟩, fun ⟨a', h4, h5⟩ => by
    have h6 : a' = a := K.inj a' (hVK (hD h4.1)).2.1 (hVK (hD h4.1)).2.2 a (hVK ha.2).2.1 (hVK ha.2).2.2 h4.2 (hVs i a ha) h5
    exact h6 ▸ h4.1⟩) x₀]
  unfold Sheet.integ
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  obtain ⟨a', ⟨h4, h5⟩, h6⟩ := hu.2
  have haK := (hVK (hD h4)).2
  obtain ⟨γ₁, q', h7, -, h8, h9⟩ := hDZ ⟨a', h4, rfl⟩
  obtain ⟨γ₂, k1, k2, k3⟩ := h5
  obtain ⟨f⟩ := buildingClass_eq.1 (h7.symm.trans k1)
  obtain ⟨k4, k5⟩ := K.value a' haK.1 haK.2 γ₂ k1 k2 k3 q' (h8.iso f)
  have k6 : valueRep e q η (K.F a').1 = 0 := by
    rw [show (K.F a').1 = valueChart e q q' from k5]; exact valueRep_eq_zero e q η k4 (hZ q' h9)
  unfold Sheet.dens
  rw [← h6]
  refine mul_eq_zero_of_right _ ?_
  have k7 : extProd rfl (valueRep e q η) (K.restRep hρ Θ β w) (K.F a') = 0 := by
    unfold extProd
    rw [k6, AlternatingMap.zero_compLinearMap]
    have k8 := altWedge_smul_left (0 : ℝ) (0 : (Par k × K.G) [⋀^Fin k]→ₗ[ℝ] ℝ) ((K.restRep hρ Θ β w (K.F a').2).compLinearMap (LinearMap.snd ℝ (Par k) K.G))
    rw [zero_smul, zero_smul] at k8
    rw [k8]; rfl
  rw [k7]; rfl

end SFT

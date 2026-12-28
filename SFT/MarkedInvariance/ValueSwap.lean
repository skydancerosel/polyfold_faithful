import SFT.MarkedInvariance.SphereFactor

/-!
# The exchange of the value of the sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3 and 9.5.

* `PerturbationOver.exists_value_exchange`: near an object over a solution with one floor, for a form which is `ϑ ∧ A` in the coordinates (value of the sphere, rest): the local integrals over the solutions with value in `V`, `V'` and the same condition on the rest are in the proportion of `∫_V ϑ`, `∫_V' ϑ`.
* **`PerturbationOver.valueSwap`**: the formula `ValueSwap`, with the constant sphere as the second factor.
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


variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) {e : E ≃L[ℝ] Par k}

section Exchange

variable {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀)
include h hn hR hs hz

set_option maxHeartbeats 3200000 in
-- the types of the operators and of the image sheets are large
/-- **The local integrals over two sets of values of the sphere** are in the proportion of the integrals of `ϑ`. -/
theorem PerturbationOver.exists_value_exchange (hx₀ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₀)) {q : Q} (hq : R.g (R.S.A.X.PObj.levelVal 1 x₀) ∈ valueSet δ {q}) {a : BClass H} {p : ℕ}
    (C : R.S.A.X.OrientedTameStructure (k + p) ((indexClassPart R 𝒰 a (k + p : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀))
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} (hC : C.Represents (extT (indexClassPart R 𝒰 a (k + p : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o)))
    (hCm : 0 < k + p → ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + p)).msheets)
    {α : R.S.A.baseEP.X.epForms (k + p)} {ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ} {β : K.G → K.G [⋀^Fin p]→ₗ[ℝ] ℝ}
    (hα : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x₀), ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a → IsOneSol R 𝒰 Λ a → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ v : Fin (k + p) → R.S.A.X.PObj.tangentFiber y, (∀ i, L (v i) = 0) → α.1 y v = extProd rfl ϑ β (K.F a) fun i => K.T (v i).1) :
    ∃ Y, IsOpen Y ∧ R.S.A.X.PObj.levelVal 1 x₀ ∈ Y ∧ ∃ 𝒜 ∈ 𝓝 q, ∀ V ⊆ 𝒜, ∀ V' ⊆ 𝒜, ∀ S, @MeasurableSet Q (borel Q) V → @MeasurableSet Q (borel Q) V' → @MeasurableSet _ (borel (BldSpace δ)) S →
      IntegrableOn ((Sheet.full k).dens ϑ) ((Sheet.full k).par (valueChart e q₁ '' V)) → IntegrableOn ((Sheet.full k).dens ϑ) ((Sheet.full k).par (valueChart e q₁ '' V')) →
        localInteg C α {a ∈ Y | R.g a ∈ valueSet δ V ∧ R.g a ∈ normalSet q₀ S} * (Sheet.full k).integ ϑ (valueChart e q₁ '' V') = localInteg C α {a ∈ Y | R.g a ∈ valueSet δ V' ∧ R.g a ∈ normalSet q₀ S} * (Sheet.full k).integ ϑ (valueChart e q₁ '' V) := by
  classical
  let P := R.S.A.X.PObj
  let b := P.levelVal 1 x₀
  have hkE : k = Module.finrank ℝ E := by rw [e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hk : 0 < k + p := by have := H.dim; omega
  obtain ⟨V, hV, c, hc, hbV, hVU, hVK, hVs, hVr, main⟩ := h.exists_sphere_sheets hn hR K hx₀ (p := k + p) hk C hC (hCm hk) (U := _) hα
  let S := fun i => (hc i).imageSheet ((C.orient i).restrict hV).tangent
  have hSc : ∀ i, (S i).carrier = K.F '' (C.M i ∩ V) := fun i => (hc i).carrier_imageSheet _
  obtain ⟨W₁, hW₁, W₂, hW₂, hsh⟩ := h.hasShiftInvariance hn hR e q₁ q₀ x₀ K _ _ hx₀ C V hV hbV hVK c hc
  let _ : MeasurableSpace (Par k × K.G) := borel _
  have : BorelSpace (Par k × K.G) := ⟨rfl⟩
  have : Finite C.ι := Finite.of_fintype _
  have h0 := fun i => Sheet.exists_integ_shift (S i) (t₀ := (K.F b).1) (g₀ := (K.F b).2) hW₁ hW₂ (fun t ht t' ht' g hg => hsh i t ht t' ht' g hg) (fun u hu => (hc i).injective_dφ_of_mem _ hu) ((hSc i).superset ⟨b, ⟨C.mem_M i, hbV⟩, rfl⟩)
    (.of_forall fun z hzS => by obtain ⟨y, hy, rfl⟩ := (hSc i).subset hzS; exact hVr i y hy)
  choose A hA B hB hint using h0
  obtain ⟨Y, hY, hbY, hYV, -, 𝒜, h𝒜, hbox⟩ := K.exists_box hs hz hx₀ hq hV hbV (hVK.trans inter_subset_right) (iInter_mem.2 hA) (iInter_mem.2 hB)
  refine ⟨Y, hY, hbY, 𝒜, h𝒜, fun V₁ hV₁ V₂ hV₂ T mV₁ mV₂ mT i₁ i₂ => ?_⟩
  obtain ⟨S', b4, b5, -, b0⟩ := hbox T mT
  obtain ⟨m1, m2⟩ := main α (extProd rfl ϑ β) fun y hyV hsy L hL v hv => hVU hyV y rfl hsy L hL v hv
  have h5 : ∀ V' ⊆ 𝒜, @MeasurableSet Q (borel Q) V' → ∀ i, partInteg (A := R.S.A.baseEP) (C.M i) (C.orient i) α x₀ {a ∈ Y | R.g a ∈ valueSet δ V' ∧ R.g a ∈ normalSet q₀ T} = (S i).integ (extProd rfl ϑ β) ((valueChart e q₁ '' V') ×ˢ S') := fun V' hV' mV' i => by
    obtain ⟨-, -, D, b7, b8, b9, b10⟩ := b0 V' hV' mV'
    refine Eq.trans ?_ (m2 i D _ b7 b8 (fun a ha => b9 a ha.2) x₀)
    exact partInteg_congr (A := R.S.A.baseEP) hk.ne' _ _ _ _ fun a ha => (b10 a fun haV => hVs i a ⟨ha, haV⟩).symm
  unfold localInteg
  rw [Finset.sum_congr rfl fun i _ => congrArg _ (h5 V₁ hV₁ mV₁ i), Finset.sum_congr rfl fun i _ => congrArg _ (h5 V₂ hV₂ mV₂ i), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨b1, b2, -⟩ := b0 V₁ hV₁ mV₁
  obtain ⟨b1', b2', -⟩ := b0 V₂ hV₂ mV₂
  rw [mul_assoc, mul_assoc, hint i (b1.trans (iInter_subset _ i)) (b1'.trans (iInter_subset _ i)) (b4.trans (iInter_subset _ i)) b2 b2' b5 (m1 i _) (m1 i _) i₁ i₂]

end Exchange

variable (hz₀ : ZeroOnSpheres (H := H) 𝒰 Λ) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

include h hs hz hz₀ in
set_option maxHeartbeats 3200000 in
-- the types of the operators and of the forms are large
/-- **The exchange of the value.** -/
theorem PerturbationOver.valueSwap (hco : HasSphereCoords R 𝒰 Λ e) (hfs : HasFormSplit R 𝒰 Λ hρ Θ β η e) (q₀ : Q) : ValueSwap (Λ := Λ) 𝒪 hρ Θ β hΘ hβ η hη q₀ := by
  intro α hα hαs q hαq x₀ hx₀s hx₀ w C hC hCm γ hγ hγt hγs hγq x₂ hx₂s hx₂ C₂ hC₂ hC₂m
  obtain ⟨K⟩ := hco α hαs hα q q q₀ hαq (mem_chart_source E q) x₀ hx₀s hx₀
  obtain ⟨K₂⟩ := hco γ hγs hγt q q q₀ hγq (mem_chart_source E q) x₂ hx₂s hx₂
  obtain ⟨ϑ, A, h1, h2, -⟩ := hfs q q₀
  have hx : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₀) := ⟨α, hx₀, hα, hαs⟩
  have hx' : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₂) := ⟨γ, hx₂, hγt, hγs⟩
  have hγ3 : γ.data.mark.ncard = 3 := by rw [← cls_marks γ, hγ]; rfl
  obtain ⟨s, -, Y₂, hY₂, hxY₂, -, -, 𝒜₂, h𝒜₂, k2⟩ := h.exists_sphere_factor hz₀ hn hR hs hz K₂ hx' (by rw [hx₂]; exact mem_classSet_iff.2 hγ) ⟨γ, q, hx₂, mem_markedSet.1 (hs hγs.1), hγq, rfl⟩ C₂ hC₂ hC₂m
    (α := ⟨sphereBlockForm R hρ Θ β η [], sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη []⟩) (h1 x₂ K₂ []) (h2 x₂ K₂ _ K₂.mem_V hx' γ hx₂ hγ3)
  obtain ⟨Y, hY, hxY, 𝒜, h𝒜, k1⟩ := h.exists_value_exchange hn hR hs hz K hx ⟨α, q, hx₀, mem_markedSet.1 (hs hαs.1), hαq, rfl⟩ C hC hCm
    (α := ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩) (h1 x₀ K w)
  refine ⟨Y, hY.mem_nhds hxY, Y₂, hY₂.mem_nhds hxY₂, hY, hY₂, 𝒜 ∩ 𝒜₂, inter_mem h𝒜 h𝒜₂, univ, univ_mem, fun V hV V' hV' S _ mV mV' mS => ?_⟩
  obtain ⟨i1, e1⟩ := k2 V (hV.trans inter_subset_right) mV
  obtain ⟨i2, e2⟩ := k2 V' (hV'.trans inter_subset_right) mV'
  have h3 := k1 V (hV.trans inter_subset_left) V' (hV'.trans inter_subset_left) S mV mV' mS i1 i2
  refine (congrArg (· * _) e2).trans (Eq.trans ?_ (congrArg (· * _) e1).symm)
  linear_combination (s : ℝ) * h3

end SFT

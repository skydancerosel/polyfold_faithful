import SFT.MarkedInvariance.GlobalProportional
import SFT.MarkedInvariance.PairMap
import SFT.MarkedInvariance.SphereNonzero
import SFT.Marked.FaceProduct

/-!
# The measures of the blocks and the zeros of the form at the sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

Let `η` be the form at the marked sphere, of the degree `dim Q`, and `κ(V)` the integral of `τ` over the constant spheres with values in `V`.

* `blockMeasure_zero_set`: the measure of a set of solutions whose values are zeros of `η` is `0`.
* `exists_kappaSet_ne_zero`: if `κ ≠ 0` and `η q ≠ 0`, then `κ(V) ≠ 0` for some arbitrarily small Borel sets `V` near `q`.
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

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

variable (h : PerturbationOver R 𝒰 Λ) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hP : UnionPerturbation 𝒰 Λ) (e : E ≃L[ℝ] Par k) (hk : 0 < k)
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hN : H.IsNondegenerate) {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

include h hs hz e hk in
/-- **The measure lives on the solutions whose value is not a zero of `η`.** -/
theorem blockMeasure_zero_set (hco : HasSphereCoords R 𝒰 Λ e) (a : BClass H) (w : List τ) {K : Set (BldSpace δ)} (hK : MeasurableSet[borel (BldSpace δ)] K) (hKz : K ⊆ fixSet δ {q | η q = 0}) :
    blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w K = 0 := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  have : BorelSpace (BldSpace δ) := ⟨rfl⟩
  by_cases hok : a.EndsOK 𝔉.orbPar
  swap
  · exact blockMeasure_of_not h 𝒪 hρ Θ β hΘ hβ η hη hok w K
  have hF := (isTameFredholm_rep hn hR).1
  -- near each solution
  have key : ∀ z ∈ interiorSet 𝒰 Λ a, ∃ F ∈ @nhds (BldSpace δ) _ z, ∀ D ⊆ F, MeasurableSet D → D ⊆ K → blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w D = 0 := by
    rintro _ ⟨α, rfl, ht, rfl, hα⟩
    obtain ⟨x, hx⟩ := h.exists_level_obj hn hR hα
    have hxs := (h.exists_level hR hF hα hx).choose_spec.2.1
    by_cases hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)
    · obtain ⟨C, c1, c2, c3⟩ := h.exists_blockMeasure_eq_localInteg 𝒪 hρ Θ β hΘ hβ η hη w (by omega) hα hok hx hxi
      obtain ⟨Y, hY, hY0⟩ := h.localInteg_eq_zero hn hR hs hz hρ Θ β hΘ hβ η hη hco ht hα hxs hx w C c1 fun _ => c2
      obtain ⟨F, hF', h1⟩ := c3 (interior Y) (interior_mem_nhds.2 hY)
      refine ⟨F, hF', fun D hD hDm hDK => ?_⟩
      rw [h1 D hD hDm, hY0 {q | η q = 0} (fun _ hq => hq) _ (fun y hy => interior_subset hy.1) ?_ ?_, mul_zero]
      · let _ : MeasurableSpace R.S.A.Obj := borel _
        have : BorelSpace R.S.A.Obj := ⟨rfl⟩
        exact isOpen_interior.measurableSet.inter ((continuous_g R).measurable hDm)
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨hm, q, hq, hq'⟩ := hKz (hDK hy.2)
        obtain ⟨γ, hγ⟩ := exists_buildingClass (R.g y : BldSpace δ)
        have hγm : γ.IsMarked := mem_markedSet.1 (hγ ▸ hm)
        refine ⟨γ.setSphere hγm q, q, ?_, hγm.setSphere q, setSphere_hasMarkValue hγm, hq⟩
        rw [← setSphereClass_buildingClass hγm q, hγ]
        exact hq'.symm
    · obtain ⟨F, hF', h1⟩ := h.exists_blockMeasure_eq_zero 𝒪 hρ Θ β hΘ hβ η hη w hα hx hxi
      exact ⟨F, hF', fun D hD _ _ => h1 D hD⟩
  -- a countable cover
  obtain ⟨f, I, -, -, -, h4⟩ := exists_blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w
  choose! F hF' hF0 using key
  have : SecondCountableTopology (BldSpace δ) := secondCountable_bldSpace
  obtain ⟨T, hT, hTc, hcov⟩ := (HereditarilyLindelofSpace.isLindelof (interiorSet 𝒰 Λ a)).elim_nhds_subcover (fun z => interior (F z)) fun z hz' => interior_mem_nhds.2 (hF' z hz')
  have := hT.to_subtype
  have e1 : f.restrict K = 0 := by
    refine signedMeasure_eq_of_cover (E := fun z : T => interior (F z.1)) (fun _ => isOpen_interior.measurableSet) (fun z D hD hDs => ?_) fun D hD hdis => ?_
    · rw [VectorMeasure.restrict_apply _ hK hD, h4 _ (hD.inter hK), hF0 z.1 (hTc z.1 z.2) _ (inter_subset_left.trans (hDs.trans interior_subset)) (hD.inter hK) inter_subset_right]; rfl
    · rw [VectorMeasure.restrict_apply _ hK hD, h4 _ (hD.inter hK), blockMeasure_eq_zero h 𝒪 hρ Θ β hΘ hβ η hη a w (hD.inter hK) fun z hzI hzD => ?_]
      · rfl
      · obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 (hcov hzI)
        exact disjoint_left.1 hdis hzD.1 (mem_iUnion.2 ⟨⟨t, ht⟩, hzt⟩)
  have e2 := congrArg (fun σ : SignedMeasure (BldSpace δ) => σ univ) e1
  rw [← h4 K hK]
  simpa [VectorMeasure.restrict_apply _ hK MeasurableSet.univ] using e2

include h hs hz hP e hk in
/-- **`κ(V) ≠ 0` for small sets `V` near a point which is not a zero of `η`**, if `κ ≠ 0`. -/
theorem exists_kappaSet_ne_zero (hz₀ : ZeroOnSpheres (H := H) 𝒰 Λ) (hco : HasSphereCoords R 𝒰 Λ e) (hκ : blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ ≠ 0) (q : Q) (hq : η q ≠ 0) (N : Set Q) (hN' : N ∈ 𝓝 q) :
    ∃ V ⊆ N, MeasurableSet[borel Q] V ∧ kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V ≠ 0 := by
  -- a constant sphere with the value `q`
  obtain ⟨z, hzI⟩ : (interiorSet 𝒰 Λ (blockSphereCls (H := H))).Nonempty := by
    by_contra h1
    exact hκ (blockMeasure_eq_zero h 𝒪 hρ Θ β hΘ hβ η hη _ _ (@MeasurableSet.univ _ (borel _)) fun z hz' => absurd ⟨z, hz'⟩ h1)
  obtain ⟨γ₀, rfl, ht₀, hc₀, hγ₀⟩ := hzI
  have hm₀ := mem_markedSet.1 (hs hγ₀.1)
  have hγ := (hP.free hm₀ hγ₀ q).1
  have hc : (γ₀.setSphere hm₀ q).cls = blockSphereCls := (cls_setSphere hm₀ q).trans hc₀
  have hi : (γ₀.setSphere hm₀ q).inv = sphereInv := by
    rw [← inv_cls, hc]
    simp [BClass.inv, blockSphereCls, sphereInv]
  have hγq := setSphere_hasMarkValue (q := q) hm₀
  obtain ⟨x, hx⟩ := h.exists_level_obj hn hR hγ
  have hxs := (h.exists_level hR (isTameFredholm_rep hn hR).1 hγ hx).choose_spec.2.1
  obtain ⟨C, c1, c2, c3⟩ := exists_sphere_eq_localInteg h hs hz hP e hk 𝒪 hρ Θ β hΘ hβ η hη q hγ hi hc hγq hx
  obtain ⟨Y₀, hY₀, h1⟩ := h.exists_localInteg_ne_zero hn hR hs hz hρ Θ β hΘ hβ η hη hz₀ hco hc ht₀ hγ hγq hq hxs hx C c1 fun _ => c2
  obtain ⟨A, hA, h2⟩ := c3 Y₀ hY₀
  obtain ⟨V, hV, hVm, hV0⟩ := h1 Y₀ hY₀ subset_rfl (A ∩ N) (inter_mem hA hN')
  refine ⟨V, hV.trans inter_subset_right, hVm, ?_⟩
  rw [h2 V (hV.trans inter_subset_left) hVm]
  exact mul_ne_zero (by exact_mod_cast (wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt _).ne') hV0

end SFT

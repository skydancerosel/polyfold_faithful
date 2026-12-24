import GWMemoir.General.CompactnessFamilySections
import GWMemoir.General.CompactnessStatement
import GWMemoir.General.BubbleTreeEnergyBound
import GWMemoir.General.TopologyCountable
import GWMemoir.General.TopologyPolyfold

/-!
# Compactness of the solution set

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 9, Proposition 4.9 and Remark 4.10.

* **`FamilyConvergence.tendsto_orbitTop`**: convergence in the coordinates of a good family is convergence of the classes in
  the natural topology of `Z`; `FamilyConvergence.tendsto_orbitTop_of_estimates` from the estimates on the necks only.
* `RefinesInFamilies`: a geometrically convergent sequence of `J`-holomorphic stable maps has a subsequence which converges in
  the coordinates of a good family; `GeometricConvergence.exists_tendsto_orbitTop`.
* **`isCompact_holomorphicClasses`**: with Gromov compactness, the classes of the `J`-holomorphic stable maps of arithmetic
  genus `g` and class `A` form a compact subset of `Z`.

The limit has the genus `g` and the class `A`, since `Z_{g,m,A}` is closed in `Z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [CompactSpace Q] [T2Space Q]
  {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ} {δ : ℕ → ℝ}

/-- The class of a stable map in `Z`. -/
def stableClass (γ : StableMap om m 3 (δ 0)) : (stableMaps om m δ).OrbitSpace := (stableMaps om m δ).π (γ, none)

lemma stableClass_eq {γ γ' : StableMap om m 3 (δ 0)} (h : Nonempty (StableMap.Iso γ γ')) (n : StableMapName om m δ) :
    stableClass (δ := δ) γ = (stableMaps om m δ).π (γ', n) := (namedCategory_π_eq_iff le_rfl _ _).2 h

/-- **Convergence in the coordinates of a good family is convergence in the natural topology of `Z`.** -/
theorem FamilyConvergence.tendsto_orbitTop_of_estimates {α : StableMap om m 3 (δ 0)} {D : GoodData α} {αs : ℕ → StableMap om m 3 (δ 0)}
    (C : FamilyConvergence J D αs) (hR : D.IsWithinExpRadius) (he : C.Estimates)
    {CS : CSPred (goodUniformizers om m δ)} (hB : (goodUniformizers om m δ).HasClassUniformizers)
    (H : Thm313 (goodUniformizers om m δ) CS) :
    Tendsto (fun n => stableClass (αs n)) atTop (@nhds _ (orbitTop H hB) (stableClass α)) := by
  let _inst := orbitTop H hB
  obtain ⟨o⟩ : Nonempty (NodeOrder α.dom) := inferInstance
  obtain ⟨β, hβ⟩ : ∃ β, IsCutoff β := ⟨_, Neck.isCutoff_stdCutoff⟩
  have hT := SmallDiskStructure.torusConstituents α.dom
  obtain ⟨V⟩ := GoodData.nonempty_uniformizingDomain (D := D) (o := o) (hβ := hβ) hT
  obtain ⟨q, h1, h2⟩ := C.exists_params he o hβ hT
  let Ψ : (goodUniformizers om m δ).Unif := ⟨GoodData.uniformizer V, _,
    GoodData.uniformizer_isAt (GoodData.centrePt V), α, D, hR, o, β, hβ, hT, V, rfl⟩
  classical
  let x : ℕ → V.Space := fun n => if h : (q n).1 ∈ V.W then ULift.up ⟨(q n).1, (q n).2, h⟩ else GoodData.centrePt V
  have h3 : ∀ᶠ n in atTop, (q n).1 ∈ V.W := h2.eventually (V.isOpen.mem_nhds V.zero_mem)
  have h4 : Tendsto x atTop (𝓝 (GoodData.centrePt V)) := by
    have h5 : Tendsto (fun n => (x n).down.1) atTop (𝓝 (0 : D.ParSp 0)) := h2.congr' (h3.mono fun n h => by
      simp only [x, dif_pos h])
    have h6 : Topology.IsInducing (fun y : V.Space => y.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    exact h6.tendsto_nhds_iff.2 h5
  have h5 := ((continuous_orbitTop H hB Ψ).tendsto (GoodData.centrePt V)).comp h4
  have e1 : stableClass α = (stableMaps om m δ).π (Ψ.1.obj (GoodData.centrePt V)) :=
    stableClass_eq ⟨GoodData.isoZero hT⟩ _
  rw [e1]
  refine h5.congr' ?_
  filter_upwards [h1, h3] with n ⟨F⟩ h
  refine (stableClass_eq ⟨?_⟩ _).symm
  have e2 : GoodData.UniformizingDomain.par (x n) = q n := by simp only [x, dif_pos h]; rfl
  rw [e2]; exact F.symm

/-- The same for `J`-holomorphic stable maps. -/
theorem FamilyConvergence.tendsto_orbitTop {α : StableMap om m 3 (δ 0)} {D : GoodData α} {αs : ℕ → StableMap om m 3 (δ 0)}
    (C : FamilyConvergence J D αs) (hR : D.IsWithinExpRadius) (hJ : IsCompatible om J) {K : ℝ≥0∞} (hU : IsHolSeq om J (fun n => (αs n).u) K)
    {CS : CSPred (goodUniformizers om m δ)} (hB : (goodUniformizers om m δ).HasClassUniformizers)
    (H : Thm313 (goodUniformizers om m δ) CS) :
    Tendsto (fun n => stableClass (αs n)) atTop (@nhds _ (orbitTop H hB) (stableClass α)) :=
  C.tendsto_orbitTop_of_estimates hR (C.estimates hJ hU) hB H

/-- **From geometric convergence to convergence in a good family**: a geometrically convergent sequence of `J`-holomorphic
stable maps of a fixed class has a subsequence which converges in the coordinates of a good family at the limit. -/
def RefinesInFamilies (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (m : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ (αs : ℕ → StableMap om m 3 (δ 0)) (α : StableMap om m 3 (δ 0)) (K : ℝ≥0∞), IsHolSeq om J (fun n => (αs n).u) K →
    IsJHolMap J α.dom α.u → GeometricConvergence J αs α →
      ∃ (φ : ℕ → ℕ) (D : GoodData α), StrictMono φ ∧ D.IsWithinExpRadius ∧ Nonempty (FamilyConvergence J D fun n => αs (φ n))

/-- **A geometrically convergent sequence has a subsequence whose classes converge in `Z`.** -/
theorem GeometricConvergence.exists_tendsto_orbitTop {αs : ℕ → StableMap om m 3 (δ 0)} {α : StableMap om m 3 (δ 0)}
    (G : GeometricConvergence J αs α) (hF : RefinesInFamilies om J m δ) (hJ : IsCompatible om J) {K : ℝ≥0∞}
    (hU : IsHolSeq om J (fun n => (αs n).u) K) (hα : IsJHolMap J α.dom α.u) {CS : CSPred (goodUniformizers om m δ)}
    (hB : (goodUniformizers om m δ).HasClassUniformizers) (H : Thm313 (goodUniformizers om m δ) CS) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => stableClass (αs (φ n))) atTop (@nhds _ (orbitTop H hB) (stableClass α)) := by
  obtain ⟨φ, D, h1, hR, ⟨C⟩⟩ := hF αs α K hU hα G
  exact ⟨φ, h1, C.tendsto_orbitTop hR hJ (hU.comp φ) hB H⟩

/-- **The solution set in `Z_{g,m,A}` is compact** (p. 9): with Gromov compactness, the classes of the `J`-holomorphic stable
maps of arithmetic genus `g` and class `A` form a compact set in the natural topology of `Z`. -/
theorem isCompact_holomorphicClasses (hJ : IsCompatible om J) {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi}
    (hG : GromovCompactness om J m h0 h1) (hF : RefinesInFamilies om J m δ) {CS : CSPred (goodUniformizers om m δ)}
    (D : PolyfoldData (goodUniformizers om m δ) CS) (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    @IsCompact _ (orbitTop D.compatible D.cover) ((stableMaps om m δ).π ''
      {a | HasInvariants h0 h1 g A a.1 ∧ IsJHolMap J a.1.dom a.1.u}) := by
  let _inst := orbitTop D.compatible D.cover
  have hm : TopologicalSpace.MetrizableSpace (stableMaps om m δ).OrbitSpace := D.metrizable
  let _ := TopologicalSpace.metrizableSpaceMetric (stableMaps om m δ).OrbitSpace
  refine isCompact_iff_isSeqCompact.2 fun z hz => ?_
  choose a ha haz using hz
  obtain ⟨φ, hφ, α, hα, ⟨G⟩⟩ := hG g A (fun n => (a n).1) (fun n => (ha n).2) fun n => (ha n).1
  have hU := isHolSeq_of_represents hJ.isTame le_rfl h0 h1.le (fun n => (ha n).2) (A := A) fun n => (ha n).1.2
  obtain ⟨ψ, hψ, h2⟩ := G.exists_tendsto_orbitTop hF hJ (hU.comp φ) hα D.cover D.compatible
  have e : ∀ n, stableClass (a (φ (ψ n))).1 = z (φ (ψ n)) := fun n => by
    rw [← haz]; exact stableClass_eq ⟨StableMap.Iso.refl _⟩ _
  simp only [e] at h2
  refine ⟨stableClass α, ⟨(α, none), ⟨?_, hα⟩, rfl⟩, φ ∘ ψ, hφ.comp hψ, h2⟩
  have hcl := (isClopen_typeClasses_family D.cover D.compatible h0 h1 g A).1
  have h3 : stableClass α ∈ typeClasses m om h0 h1 g A := hcl.mem_of_tendsto h2 (Eventually.of_forall fun n => by
    rw [← haz]; exact mem_typeClasses.2 (ha _).1)
  exact mem_typeClasses.1 h3

end GWMemoir.General

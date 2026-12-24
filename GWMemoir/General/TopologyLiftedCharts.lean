import GWMemoir.General.TopologyAssembly
import GWMemoir.General.FredholmCRSection
import GWMemoir.General.GoodDataWithinRadius

/-!
# Lifted families meet every isomorphism class; the bundle `W → Z` over the polyfold `Z`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.8, Proposition 3.10, §3.6, Theorems 1.10,
4.6.

The lifted families of §3.6 are defined for good data whose sections are so short that the maps `Γ` of (3.9) are
invertible along them.  Theorem 3.8 holds with such good data: the map `u'` may be chosen so close to `u` that
the section `η` with `u = exp_{u'}(η)` is short (`exists_goodData_near_isShort`); the sections are also within the radius of the exponential map, as
needed for the regularity in Proposition 4.7.  Hence the lifted families meet every class, and countably many
of them suffice since `Z` is second countable.

* **`exists_liftedChart`**: Proposition 3.10 for the lifted families.
* **`PolyfoldData.exists_countable_liftedCharts`**: countably many lifted families meet every class.
* `PolyfoldData.lifted_isZhou_isEffective`: the conditions on `Z` in Theorem 1.10.
* **`PolyfoldData.lifted_theorem_1_10`**, **`PolyfoldData.lifted_theorem_4_6`**: Theorems 1.10 and 4.6 over the polyfold
  `Z`, from the smoothness of the transitions and the estimates of Chapter 4 for the lifted families.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ}

/-! ## 1. The lifted families meet every class -/

/-- **Proposition 3.10 for the lifted families**: every stable map is isomorphic to a member of a lifted family
whose sections are within the radius of the exponential map. -/
theorem exists_liftedChart [CompactSpace Q] [T2Space Q] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (J : AlmostComplexStructure E Q)
    (γ : StableMap om m 3 (δ 0)) : ∃ (B : LiftedChart om m δ J) (x : B.V.Space), B.D.IsWithinExpRadius ∧
      Nonempty (StableMap.Iso γ (GoodData.fam B.hT (GoodData.UniformizingDomain.par x))) := by
  have hT := SmallDiskStructure.torusConstituents γ.dom
  obtain ⟨A, hA⟩ := exists_isStabilization le_rfl γ
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  by_cases hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u
  · obtain ⟨D, hD, hR⟩ := exists_goodData_isShort_isWithinExpRadius (prop_2_7 Unit) h213 γ hs h0 hmono hlt J
    obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := isCutoff_stdCutoff) (hT := hT)
    exact ⟨⟨γ, D, hD, hR, o, _, isCutoff_stdCutoff, hT, V⟩, GoodData.centrePt V, hR, ⟨GoodData.isoZero hT⟩⟩
  · obtain ⟨v, h, D, t, hD, hR, htU, he, hinv, htan, haut⟩ := exists_goodData_near_isShort h213 J γ h0 hmono hlt hA
    obtain ⟨w, rfl⟩ := D.exists_sec_eq htan
    have he' : expMap D.L v (D.sec w) = γ.u := he
    have hinv' : ∀ g : StableMap.Iso (replaceMap γ v h) (replaceMap γ v h),
        pushSec g.φ (D.sec w) = D.sec w := fun g =>
      (D.centre.push_eq_iff D.centre g.φ g.comm _ _).1 (hinv g)
    obtain ⟨V, hV⟩ := D.exists_uniformizingDomain_sectionPar o isCutoff_stdCutoff hT htU hinv'
      (fun F hF => (haut F).2 fun p => by
        have h1 := hF p
        change expMap D.L v (D.sec w) (F.φ p) = expMap D.L v (D.sec w) p at h1
        rwa [he'] at h1)
      (by change ¬ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap D.L v (D.sec w)); rwa [he'])
    have e1 : ∀ p, expMap D.L (replaceMap γ v h).u (D.sec w) p = γ.u p := fun p => congrFun he' p
    have e2 : γ.dom = (replaceMap γ v h).dom := rfl
    have F := GoodData.sectionStableIso (D := D) (w := w) o isCutoff_stdCutoff hT htU γ e2 e1
    exact ⟨⟨replaceMap γ v h, D, hD, hR, o, _, isCutoff_stdCutoff, hT, V⟩,
      ULift.up ⟨_, (D.sectionPar o isCutoff_stdCutoff w htU).2, hV⟩, hR, ⟨F⟩⟩

/-! ## 2. The bundle over the polyfold `Z` -/

namespace PolyfoldData

variable [T2Space Q] {J : AlmostComplexStructure E Q} {CS : CSPred (goodUniformizers om m δ)}
  (D : PolyfoldData (goodUniformizers om m δ) CS)

/-- The natural topology given by the transition data is second countable. -/
theorem theorem_1_6_sc : Theorem_1_6_sc (goodUniformizers om m δ) D.T D.cover := D.secondCountable

include D in
/-- **Countably many lifted families**, with sections within the radius of the exponential map, **meet every isomorphism
class.** -/
theorem exists_countable_liftedCharts [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (J : AlmostComplexStructure E Q) :
    ∃ (κ : Type) (_ : Countable κ) (B : κ → LiftedChart om m δ J), (∀ i, (B i).D.IsWithinExpRadius) ∧
      ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space),
        Nonempty (StableMap.Iso γ (GoodData.fam (B i).hT (GoodData.UniformizingDomain.par x))) := by
  choose B x hR hx using exists_liftedChart (om := om) (m := m) h213 h0 hmono hlt J
  have hm := D.metrizable_natTop
  have hsc' : SecondCountableTopology (liftedGCT hm).toGroupoidStr.OrbitSpace := D.theorem_1_6_sc
  let foot : StableMap om m 3 (δ 0) → Set (liftedGCT hm).toGroupoidStr.OrbitSpace := fun γ =>
    (liftedLU hm (fun _ : Unit => B γ) ()).footprint
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable foot fun γ =>
    (liftedLU hm (fun _ : Unit => B γ) ()).isOpen_footprint
  have : Countable T := hT
  obtain ⟨f, hf⟩ := exists_injective_nat T
  refine ⟨range f, inferInstance, fun n => B n.2.choose.1, fun n => hR _, fun γ => ?_⟩
  have h1 : (stableMaps om m δ).π (γ, none) ∈ ⋃ γ, foot γ := mem_iUnion.2 ⟨γ,
    (liftedLU hm (fun _ : Unit => B γ) ()).mem_footprint_iff.2
      ⟨x γ, ((namedCategory_π_eq_iff le_rfl _ _).2 (hx γ)).symm⟩⟩
  rw [← hTU] at h1
  obtain ⟨γ₀, h2⟩ := mem_iUnion.1 h1
  obtain ⟨hγ₀, h3⟩ := mem_iUnion.1 h2
  obtain ⟨y, hy⟩ := (liftedLU hm (fun _ : Unit => B γ₀) ()).mem_footprint_iff.1 h3
  obtain ⟨g⟩ := (namedCategory_π_eq_iff le_rfl _ _).1 hy
  have key : ∀ t : T, t = ⟨γ₀, hγ₀⟩ → ∃ y : (B t.1).V.Space,
      Nonempty (StableMap.Iso γ (GoodData.fam (B t.1).hT (GoodData.UniformizingDomain.par y))) := by
    rintro _ rfl; exact ⟨y, ⟨g.symm⟩⟩
  exact ⟨⟨f ⟨γ₀, hγ₀⟩, _, rfl⟩, key _ (hf (Exists.choose_spec (⟨_, rfl⟩ : ∃ t, f t = f ⟨γ₀, hγ₀⟩)))⟩

/-- **The conditions on `Z`** in Theorems 1.10 and 4.6. -/
theorem lifted_isZhou_isEffective :
    (liftedConstruction (TD := D.T) (hB := D.cover) D.metrizable_natTop).IsZhou ∧
      (liftedConstruction (TD := D.T) (hB := D.cover) D.metrizable_natTop).IsEffective :=
  ⟨D.isZhou_isEffective.2.1, D.isZhou_isEffective.2.2.1⟩

variable {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (GoodData.fam (A i).hT (GoodData.UniformizingDomain.par x))))
  (hs : LiftedTransitionsSmooth D.T A)

/-- **Theorem 1.10 over the polyfold `Z`**: `W → Z` is a strong polyfold bundle over the polyfold class of the good
uniformizing families, which does not depend on the covering family of strong bundle uniformizers. -/
theorem lifted_theorem_1_10 :
    let hm := D.metrizable_natTop
    ∃ P : StrongPolyfoldBundle (liftedBundle hm A hcov hs).proj.orbitMap,
      P.polyfold = (liftedConstruction hm).polyfoldClass D.lifted_isZhou_isEffective.1 ∧
      ∀ c : (ofProposition_3_39 (liftedBundleUniformizers hm A hcov hs)
          (lifted_proposition_3_39 hm A hcov hs)).BundleCoveringFamily,
        P = bundleOf D.lifted_isZhou_isEffective.1 D.lifted_isZhou_isEffective.2
          (ofProposition_3_39 (liftedBundleUniformizers hm A hcov hs)
            (lifted_proposition_3_39 hm A hcov hs)) c :=
  GWMemoir.General.lifted_theorem_1_10 D.metrizable_natTop A hcov hs D.lifted_isZhou_isEffective.1
    D.lifted_isZhou_isEffective.2

/-- **Theorem 4.6 over the polyfold `Z`**: `∂̄_J` is an sc-Fredholm section of `W → Z` with tame germs, and its
solution set consists of the classes of the stable maps with `∂̄_J w = 0` off the nodal points. -/
theorem lifted_theorem_4_6 (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) :
    let hm := D.metrizable_natTop
    let hZ := D.lifted_isZhou_isEffective.1
    let hE := D.lifted_isZhou_isEffective.2
    ((ofProposition_3_39 (liftedBundleUniformizers hm A hcov hs)
        (lifted_proposition_3_39 hm A hcov hs)).modelSEP
          (liftedCover hm A hcov hs).Ψ).B.IsScFredholmSectionTame
        (g2cDbar (liftedBundleUniformizers hm A hcov hs) (lifted_proposition_3_39 hm A hcov hs)
          (liftedRep hm A hcov hs) (liftedRep_dbarInDom hm A hcov hs) (liftedCover hm A hcov hs)) ∧
      (liftedCRSection hm A hcov hs hest hZ hE).1.solutionSet =
        (fun x => (g2cStructure hZ hE (liftedBundleUniformizers hm A hcov hs)
          (lifted_proposition_3_39 hm A hcov hs) (liftedCover hm A hcov hs)).γ
            ((g2cStructure hZ hE (liftedBundleUniformizers hm A hcov hs)
              (lifted_proposition_3_39 hm A hcov hs) (liftedCover hm A hcov hs)).A.X.π x)) ''
          {x | stableCR J ((stableMapsLabel om m δ).obj (((liftedConstruction hm).modelFunctor
            ((ofProposition_3_39 (liftedBundleUniformizers hm A hcov hs)
              (lifted_proposition_3_39 hm A hcov hs)).modelBase
                (liftedCover hm A hcov hs).Ψ)).obj x)) = 0} :=
  GWMemoir.General.lifted_theorem_4_6 D.metrizable_natTop A hcov hs hest D.lifted_isZhou_isEffective.1
    D.lifted_isZhou_isEffective.2

end PolyfoldData

end GWMemoir.General

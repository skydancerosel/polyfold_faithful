import SFT.Building.FredholmTheorem
import SFT.Perturbation.QuadDominated
import Polyfold.Chapter16.OrientationClassIndependence
import Polyfold.Chapter16.ReflexivePush
import Polyfold.Chapter18.ReflexivePieces

/-!
# The Cauchy–Riemann section over the space of stable buildings: tame germs, bump functions, reflexive fibres

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.6.3, 3.6.4 (tame sc-Fredholm germs), 16.1.5 (sc-smooth bump functions), 16.3.5 (tameness), 16.3.12, 16.3.13 and Theorem 16.3.15 (reflexive `1`-fibres, reflexive auxiliary
norms), 16.6.1 (sc-Fredholm sections); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3.

These are the hypotheses of the perturbation theory (Theorem 15.3.9 of the book) for the section `∂̄_J̃` of the strong polyfold bundle `|ℰ_J| → |𝒮|`.

* `ScSection.IsTameFredholm`: every representative is an sc-Fredholm section functor with tame germ data; `isTameFredholm_of_exists`: it suffices to know it for one. This is a stronger property than `IsFredholm` (Definition 16.6.1),
  which requires the data of Definition 3.1.11 only.
* `isTame_bundleClass`, `admitsBumpFunctions_bundleClass`, `hasReflexiveFibers_bundleClass`, `isTameFredholm_naturalSection`: the properties pass from the charts to the bundle.
* `isTame_crBundle`, `admitsBumpFunctions_crBundle`, `hasReflexiveFibers_crBundle`, `exists_isReflexiveAuxNorm_crBundle`: the bundle over the space of stable buildings has them.
* **`isTameFredholm_dbarJ`**: for a closed manifold of dimension `2 n - 1`, `n ≥ 2`, all representatives of `∂̄_J̃` have tame germ data.
* `perturbation_hypotheses_ellipsoid`: all the properties hold for the ellipsoid `S³` with an irrational parameter, where the solution set is not empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

/-! ## 1. Sc-Fredholm sections with tame germ data -/

namespace Polyfold.StrongPolyfoldBundle.ScSection

open SBLocalization

universe u

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p}

/-- **An sc-Fredholm section with tame germ data** (Definitions 16.6.1 and 3.6.4): every representative is an sc-Fredholm section functor with tame germ data. -/
def IsTameFredholm (s : ScSection c) : Prop :=
  ∀ a : SectionRep c, ⟦a⟧ = s → a.F ∈ a.S.A.E.fredholmSectionFunctors ∧ a.S.A.B.IsScFredholmSectionTame a.F

/-- Tame germ data in one representative give tame germ data in all. -/
theorem isTameFredholm_of_exists {s : ScSection c} (h : ∃ a : SectionRep c, ⟦a⟧ = s ∧ a.F ∈ a.S.A.E.fredholmSectionFunctors ∧ a.S.A.B.IsScFredholmSectionTame a.F) : s.IsTameFredholm := by
  obtain ⟨a, ha, hfr, hft⟩ := h
  intro b hb
  obtain ⟨-, 𝔄, h𝔄, -, hpush⟩ := (Quotient.exact (ha.trans hb.symm) : SectionRep.Rel a b)
  rw [← hpush]
  exact ⟨(GenSBMap.theorem_10_5_4_fred h𝔄).1 hfr, GenSBMap.isScFredholmSectionTame_pushforward h𝔄 hfr hft⟩

theorem IsTameFredholm.isFredholm {s : ScSection c} (h : s.IsTameFredholm) : s.IsFredholm := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep s
  exact ⟨a, rfl, (h a rfl).1⟩

end Polyfold.StrongPolyfoldBundle.ScSection

namespace SFT

/-! ## 2. From the charts to the bundle -/

section Natural

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle
open GWMemoir BundleChartOver StrongPolyfoldBundleConstruction

variable {C : GCT.{1}} {μ : BanachFunctor C.toGroupoidalCategory} {S : C.PolyfoldConstruction} {κ : Type*} {Ψ : κ → S.Unif} {D : ∀ i, BundleChartOver μ (Ψ i).1}
  (hB : IsBundleTrans D) (hcov : IsCovering Ψ) (hZ : S.IsZhou) (hE : S.IsEffective) (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q))

/-- A property of the M-polyfolds of the uniformizers which holds in the charts of the family holds for a covering family of the bundle construction. -/
theorem forall_bundlePre {ι : Type 1} (Ψb : ι → (bundlePre D hB hcov).Unif) {p : (bundleGCT D hB hcov).StrongBundleUniformizer → Prop} (h : ∀ i, p (bundleUnif D hB hcov i)) (j : ι) : p (Ψb j).1 := by
  obtain ⟨Φ, α, i, rfl, hi⟩ := Ψb j
  exact h i

/-- **The bundle has reflexive `1`-fibres** (Definition 16.3.12) if the bundles over the charts have. -/
theorem hasReflexiveFibers_bundleClass (h : ∀ i, (D i).B.HasReflexiveFibers) : (bundleClass D hB hcov hZ hE hF).HasReflexiveFibers := by
  let c := (exists_bundleCoveringFamily (bundlePre D hB hcov) (hasBundleUniformizersOnClasses hB hcov hF)).some
  refine ⟨g2cStructure hZ hE (bundleConstruction D hB hcov) (proposition_3_39 hB hcov) c, rfl, ?_⟩
  exact hasReflexiveFibers_sigma_iff.2 (forall_bundlePre hB hcov c.Ψ (p := fun Φ => Φ.B.HasReflexiveFibers) h)

/-- **The polyfold of the bundle admits sc-smooth bump functions** (Definition 16.1.5) if the M-polyfolds of the charts have charts whose norms are dominated by Hilbert norms. -/
theorem admitsBumpFunctions_bundleClass (h : ∀ i, ∀ x, ∃ φ : MChart (Ψ i).1.O, (Ψ i).1.P.IsChart φ ∧ x ∈ φ.source ∧ QuadDominated (φ.model.E 0)) :
    (bundleClass D hB hcov hZ hE hF).polyfold.AdmitsBumpFunctions := by
  let c := (exists_bundleCoveringFamily (bundlePre D hB hcov) (hasBundleUniformizersOnClasses hB hcov hF)).some
  rw [polyfold_bundleClass]
  refine ⟨_, GCT.PolyfoldConstruction.polyfoldClass_eq _ hZ c.base, MPolyfold.admitsBumpFunctions_of_quadDominated fun x => ?_⟩
  obtain ⟨k, z⟩ := x
  obtain ⟨φ, hφ, hz, hq⟩ := forall_bundlePre hB hcov c.Ψ (p := fun Φ => ∀ x, ∃ φ : MChart Φ.base.O, Φ.base.P.IsChart φ ∧ x ∈ φ.source ∧ QuadDominated (φ.model.E 0)) h k z
  exact ⟨MPolyfold.sigmaChart k φ, MPolyfold.isChart_sigmaChart_iff.2 hφ, ⟨z, hz, rfl⟩, hq⟩

/-- **The bundle is tame** (Definition 16.3.5) if the uniformizers are. -/
theorem isTame_bundleClass (h : S.IsTame) : (bundleClass D hB hcov hZ hE hF).IsTame := by
  let c := (exists_bundleCoveringFamily (bundlePre D hB hcov) (hasBundleUniformizersOnClasses hB hcov hF)).some
  change (bundleClass D hB hcov hZ hE hF).polyfold.IsTame
  rw [polyfold_bundleClass]
  exact ⟨_, GCT.PolyfoldConstruction.polyfoldClass_eq _ hZ c.base, S.isTame_modelEpGroupoid _ h⟩

variable {σ : ∀ α : C.Obj, μ.V α} (hσ : ∀ φ : C.Mor, μ.map φ (σ (C.toGroupoidStr.src φ)) = σ (C.toGroupoidStr.tgt φ))
  {s : ∀ i, (Ψ i).1.O → (D i).K} (hs : ∀ i, (D i).B.IsScSmoothSection (s i)) (hsσ : ∀ i q, (D i).obj (s i q) = μ.objMk _ (σ ((Ψ i).1.obj q)))

/-- **The section `[α] ↦ [(α, σ(α))]` is sc-Fredholm with tame germ data in every representative**, if it is given by tame sc-Fredholm sections in the charts. -/
theorem isTameFredholm_naturalSection (hfr : ∀ i, (D i).B.IsScFredholmSectionTame (s i)) : (naturalSection D hB hcov hZ hE hF hσ hs hsσ).IsTameFredholm := by
  let c := (exists_bundleCoveringFamily (bundlePre D hB hcov) (hasBundleUniformizersOnClasses hB hcov hF)).some
  have hF' := modelSection_mem_sectionFunctors (bundlePre D hB hcov) c.Ψ (σ := σ) hσ (isScSmoothSection_modelSection hB hcov hs hsσ c.Ψ)
  let a : StrongPolyfoldBundle.SectionRep (bundleClass D hB hcov hZ hE hF) := sectionRepOfFunctor (g2cStructure hZ hE (bundleConstruction D hB hcov) (proposition_3_39 hB hcov) c) rfl _ hF'
  have e : Quotient.mk _ a = naturalSection D hB hcov hZ hE hF hσ hs hsσ := by
    refine StrongPolyfoldBundle.ScSection.ext_toFun (funext fun z => ?_)
    obtain ⟨x, rfl⟩ := a.S.surjective_γπ z
    refine (a.comm x).trans ?_
    refine Eq.trans ?_ (naturalSection_apply hB hcov hZ hE hF hσ hs hsσ _).symm
    exact congrArg μ.groupoid.π (bundleModelObj_modelSection (bundlePre D hB hcov) c.Ψ σ x)
  have h1 := isScFredholmSectionTame_modelSection hB hcov hsσ hfr c.Ψ
  exact StrongPolyfoldBundle.ScSection.isTameFredholm_of_exists ⟨a, e, ⟨hF', h1.toIsScFredholmSection⟩, h1⟩

end Natural

/-! ## 3. The bundle over the space of stable buildings -/

section Buildings

open Polyfold ChartData GWMemoir GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q]
  (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)) [CompactSpace Q] (h𝒞 : HoldsForSmall 𝒞) (H₃ : FibreTransitions δ 𝒞)

/-- **The strong bundle `ℰ_J → 𝒮` is tame** (Definition 16.3.5). -/
theorem isTame_crBundle : (crBundle 𝒬 h𝒞 H₃).IsTame := isTame_bundleClass _ _ _ _ _ (buildings_tame 𝒬).1

/-- **The space of stable buildings admits sc-smooth bump functions** (Definition 16.1.5). -/
theorem admitsBumpFunctions_crBundle : (crBundle 𝒬 h𝒞 H₃).polyfold.AdmitsBumpFunctions :=
  admitsBumpFunctions_bundleClass _ _ _ _ _ fun i _ => ⟨saURetractChart i.X.isScRetract ⟨_, i.X.center_mem⟩, i.X.polyfold.isChart_of_mem (mem_singleton _), mem_univ _, i.X.quadDominated_Sp 0⟩

/-- **The strong bundle `ℰ_J → 𝒮` has reflexive `1`-fibres** (Definition 16.3.12). -/
theorem hasReflexiveFibers_crBundle : (crBundle 𝒬 h𝒞 H₃).HasReflexiveFibers := hasReflexiveFibers_bundleClass _ _ _ _ _ fun i => i.D.hasReflexiveFibers

/-- **There is a reflexive auxiliary norm** (Definition 16.3.13, Theorem 16.3.15 (1)). -/
theorem exists_isReflexiveAuxNorm_crBundle : ∃ N, (crBundle 𝒬 h𝒞 H₃).IsReflexiveAuxNorm N := StrongPolyfoldBundle.theorem_16_3_15_one (hasReflexiveFibers_crBundle 𝒬 h𝒞 H₃)

/-- `∂̄_J̃` is sc-Fredholm with tame germ data under the three hypotheses of `isFredholm_dbarJ`. -/
theorem isTameFredholm_dbarJ_of (hreg : IsRegularizingInCharts δ 𝒞) (hsm : SmoothPointsAreSmooth δ 𝒞) (hgerm : ∀ α : Building H 3 (δ.δ 0).δ, (∀ m, α.IsLevel δ m) → HasCentredGerm δ 𝒞 α) :
    (dbarJ 𝒬 h𝒞 H₃).IsTameFredholm :=
  isTameFredholm_naturalSection (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) _ _ _ _ _ _ _ _ fun i => i.isScFredholmSectionTame 𝒬 H₃ hreg hsm hgerm

end Buildings

section Closed

open Polyfold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The Fredholm theorem with tame germ data.** Over a closed manifold `Q` of dimension `2 n - 1`, `n ≥ 2`, with a stable Hamiltonian structure, every representative of the Cauchy–Riemann section over the space of stable buildings is an
sc-Fredholm section functor with tame germ data (Definitions 16.6.1 and 3.6.4). -/
theorem isTameFredholm_dbarJ [CompactSpace Q] (hn : 2 ≤ n) (δ : WeightSequence J) : (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).IsTameFredholm :=
  isTameFredholm_dbarJ_of _ _ _ (isRegularizingInCharts_of_ends (buildingsData δ) holdsForSmall_true (hasOrbitRegularity hn J) (hasNodeRegularity J)) smoothPointsAreSmooth
    (Filler.hasCentredGerm_of_hasBasicGerms hn Filler.hasBasicGerms)

open Ellipsoid in
/-- **The hypotheses can be met**: for the ellipsoid `S³` with an irrational parameter there is a weight sequence, the bundle over the space of stable buildings is tame with sc-smooth bump functions, reflexive `1`-fibres and a reflexive
auxiliary norm, and the Cauchy–Riemann section is sc-Fredholm with tame germ data and has a zero. -/
theorem perturbation_hypotheses_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ δ : WeightSequence (ellCJ hb), let c := crBundle (buildingsData δ) holdsForSmall_true fibreTransitions
      c.IsTame ∧ c.polyfold.AdmitsBumpFunctions ∧ c.HasReflexiveFibers ∧ (∃ N, c.IsReflexiveAuxNorm N) ∧ (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).IsTameFredholm ∧
        (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet.Nonempty := by
  obtain ⟨δ, -, h⟩ := fredholm_theorem_ellipsoid hb hirr
  exact ⟨δ, isTame_crBundle _ _ _, admitsBumpFunctions_crBundle _ _ _, hasReflexiveFibers_crBundle _ _ _, exists_isReflexiveAuxNorm_crBundle _ _ _, isTameFredholm_dbarJ le_rfl δ, h⟩

end Closed

end SFT

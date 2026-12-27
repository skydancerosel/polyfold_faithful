import SFT.Lift.ChoiceClass
import SFT.Lift.DecoratedClass
import SFT.Lift.PullbackFredholm
import SFT.Perturbation.TameFredholm

/-!
# The Cauchy–Riemann section over the space of decorated buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorems 11.2, 11.3 and Lectures 15 and 17; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 16.3.4, 16.6.1, 17.7.4.
The strong bundle `ℰ_J → 𝒮` and the section `∂̄_J̃` are pulled back by the forgetful map `|S̃| → |𝒮|`, `[α, d] ↦ [α]`, where `d` is a numbering of the free punctures together with markers modulo the deck groups.

* **`decoBundle`**: the strong polyfold bundle over `|S̃|`; its fibre at `(α, d)` is that at `α`. **`polyfold_decoBundle`**: it lies over the polyfold structure `decoratedPolyfold` of the decorated buildings.
* **`decoDbar`**: the section `[α, d] ↦ [α, d, ∂̄_J̃ α]`. `mem_solutionSet_decoDbar`: its zeros are the classes `[α, d]` for which `α` is holomorphic; `solutionSet_decoDbar`: the zero set is the preimage of that of `∂̄_J̃`.
* **`isTameFredholm_decoDbar`**: over a closed manifold it is an sc-Fredholm section with tame germ data.
* `isTame_decoBundle`, `admitsBumpFunctions_decoBundle`, `hasReflexiveFibers_decoBundle`, `exists_isReflexiveAuxNorm_decoBundle`: the hypotheses of the perturbation theorems.
* **`isCompact_decoDbar`**: the zeros over a part `K` of `|𝒮|` form a compact set, if the zeros of `∂̄_J̃` in `K` do.
* **`indexIs_decoDbar`**: the index at `(α, d)` is the index at `α`, in the form `IndexIs`: the index (Definition 6.2.1) of the section in all charts of the bundle, at all points over the class. A formula for the index at `α` in terms of the
  Conley–Zehnder indices is not part of this file.
* `decorated_dbar_ellipsoid`: an example in which all hypotheses hold and the zero set is not empty.

The strong bundle is given in the charts of `CRChart`, and not every uniformizer of the buildings has such a chart; so the pairs `(Ψ, d)` for the uniformizers of `S̃` are chosen among these charts whenever this is possible (`decoChoice`). By
`LocalSystem.Choice.polyfoldClass_eq` this does not change the polyfold class.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor

noncomputable section

namespace SFT

open BuildingDisks NodedSurface LocalSystem

section General

variable {C : GCT.{1}} {S : C.PolyfoldConstruction} {μ : BanachFunctor C.toGroupoidalCategory} {κ : Type*} {Ψ : κ → S.Unif} {D : ∀ i, BundleChartOver μ (Ψ i).1} {σ : ∀ α : C.Obj, μ.V α} {s : ∀ i, (Ψ i).1.O → (D i).K}

/-- If a family `σ` is given in the charts by sc-smooth sections, then the sections `secOf σ` are sc-smooth. -/
theorem isScSmoothSection_secOf_of (hs : ∀ i, (D i).B.IsScSmoothSection (s i)) (hsσ : ∀ i q, (D i).obj (s i q) = μ.objMk _ (σ ((Ψ i).1.obj q))) (i : κ) : (D i).B.IsScSmoothSection ((D i).secOf σ) :=
  (D i).eq_secOf (hsσ i) ▸ hs i

theorem isScFredholmSectionTame_secOf_of (hs : ∀ i, (D i).B.IsScFredholmSectionTame (s i)) (hsσ : ∀ i q, (D i).obj (s i q) = μ.objMk _ (σ ((Ψ i).1.obj q))) (i : κ) : (D i).B.IsScFredholmSectionTame ((D i).secOf σ) :=
  (D i).eq_secOf (hsσ i) ▸ hs i

end General

section Decorated

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q] (bp : orbits H → Q)
  {𝒞 : ChartData δ → Prop} (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞))

/-! ## 1. The bundle -/

/-- **The choice of the pairs `(Ψ, d)`**: `Ψ` is a chart of the bundle whenever this is possible. -/
def decoChoice : (decoSystem bp 𝒬).Choice (buildings_hcov 𝒬) := (exists_choice_prefers (decoSystem bp 𝒬) (buildings_hcov 𝒬) fun i : CRChart δ 𝒞 => i.pUnif 𝒬).choose

theorem prefers_decoChoice : (decoChoice bp 𝒬).Prefers fun i : CRChart δ 𝒞 => i.pUnif 𝒬 := (exists_choice_prefers (decoSystem bp 𝒬) (buildings_hcov 𝒬) fun i : CRChart δ 𝒞 => i.pUnif 𝒬).choose_spec

/-- **The polyfold class of the decorated buildings is given by this choice too.** -/
theorem decoChoice_polyfoldClass : (decoChoice bp 𝒬).polyfold.polyfoldClass ((decoChoice bp 𝒬).isZhou 𝒬.isZhou_isEffective.2.1) = (decoratedPolyfold bp 𝒬).polyfoldClass (decoratedPolyfold_isZhou bp 𝒬) :=
  (decoChoice bp 𝒬).polyfoldClass_eq_total 𝒬.isZhou_isEffective.2.1 𝒬.isZhou_isEffective.2.2.1

variable (h𝒞 : HoldsForSmall 𝒞) (H₃ : FibreTransitions δ 𝒞)

/-- The category of the triples `(α, d, e)`, `e` in the fibre of the bundle at `α`. -/
abbrev decoBundleGCT : (decorated bp 𝒬).VectorBundle :=
  pullGCT (C := 𝒬.gct) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (CRChart.hasBundleTransitions 𝒬 H₃) (prefers_decoChoice bp 𝒬) (CRChart.isCovering 𝒬 h𝒞)

/-- **The strong bundle over the space of the decorated buildings**, `[α, d, e] ↦ [α, d]`. -/
def decoBundle : StrongPolyfoldBundle (decoBundleGCT bp 𝒬 h𝒞 H₃).proj.orbitMap :=
  pullBundle (C := 𝒬.gct) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (CRChart.hasBundleTransitions 𝒬 H₃) (prefers_decoChoice bp 𝒬) (CRChart.isCovering 𝒬 h𝒞) 𝒬.isZhou_isEffective.2.1 𝒬.isZhou_isEffective.2.2.1 (CRChart.mem_F 𝒬)

/-- **It lies over the polyfold of the decorated buildings.** -/
theorem polyfold_decoBundle : (decoBundle bp 𝒬 h𝒞 H₃).polyfold = (decoratedPolyfold bp 𝒬).polyfoldClass (decoratedPolyfold_isZhou bp 𝒬) :=
  (polyfold_pullBundle (C := 𝒬.gct) _ _ _ _ _ _ _).trans (decoChoice_polyfoldClass bp 𝒬)

/-- **The bundle is tame** (Definition 16.3.5). -/
theorem isTame_decoBundle : (decoBundle bp 𝒬 h𝒞 H₃).IsTame := isTame_pullBundle (C := 𝒬.gct) _ _ _ _ _ _ _ (buildings_isTame 𝒬)

/-- **It has reflexive `1`-fibres** (Definition 16.3.12). -/
theorem hasReflexiveFibers_decoBundle : (decoBundle bp 𝒬 h𝒞 H₃).HasReflexiveFibers := hasReflexiveFibers_pullBundle (C := 𝒬.gct) _ _ _ _ _ _ _ fun i => i.D.hasReflexiveFibers

/-- **There is a reflexive auxiliary norm** (Theorem 16.3.15 (1)). -/
theorem exists_isReflexiveAuxNorm_decoBundle : ∃ N, (decoBundle bp 𝒬 h𝒞 H₃).IsReflexiveAuxNorm N := StrongPolyfoldBundle.theorem_16_3_15_one (hasReflexiveFibers_decoBundle bp 𝒬 h𝒞 H₃)

theorem admitsBumpFunctions_uniformizer {X : ChartData δ} {hX : X.IsFull} : ∀ U : (buildings δ).Uniformizer, U = X.uniformizer hX → U.P.AdmitsBumpFunctions
  | _, rfl => MPolyfold.admitsBumpFunctions_of_quadDominated fun _ => ⟨saURetractChart X.isScRetract ⟨_, X.center_mem⟩, X.polyfold.isChart_of_mem (mem_singleton _), mem_univ _, X.quadDominated_Sp 0⟩

/-- The polyfold structure of the buildings admits sc-smooth bump functions (Definition 18.4.1). -/
theorem admitsModelBumpFunctions_buildings : 𝒬.construction.AdmitsModelBumpFunctions :=
  admitsModelBumpFunctions_of_unif (buildings_hcov 𝒬) fun Ψ => admitsBumpFunctions_uniformizer Ψ.1.toUniformizer (chartOf_spec 𝒬 Ψ)

/-- **The space of the decorated buildings admits sc-smooth bump functions** (Definition 16.1.5). -/
theorem admitsBumpFunctions_decoBundle : (decoBundle bp 𝒬 h𝒞 H₃).polyfold.AdmitsBumpFunctions :=
  admitsBumpFunctions_pullBundle (C := 𝒬.gct) _ _ _ _ _ _ _ (admitsModelBumpFunctions_buildings 𝒬)

/-! ## 2. The section -/

/-- **The section `∂̄_J̃` over the decorated buildings**, `[α, d] ↦ [α, d, ½ (T ũ + J̃ T ũ j)]`. -/
def decoDbar : StrongPolyfoldBundle.ScSection (decoBundle bp 𝒬 h𝒞 H₃) :=
  pullSection (C := 𝒬.gct) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (CRChart.hasBundleTransitions 𝒬 H₃) (prefers_decoChoice bp 𝒬) (CRChart.isCovering 𝒬 h𝒞) 𝒬.isZhou_isEffective.2.1 𝒬.isZhou_isEffective.2.2.1 (CRChart.mem_F 𝒬)
    (σ := crFamily δ) crFamily_natural (isScSmoothSection_secOf_of (C := 𝒬.gct) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (s := fun i => i.D.sec) (fun i => i.D.isScSmoothSection_sec) fun i x => i.obj_sec 𝒬 x)

/-- **The zeros are the classes `[α, d]` with `α` holomorphic.** -/
theorem mem_solutionSet_decoDbar (e : (decoFunctor δ bp).EObj) : (decoFunctor δ bp).groupoid.π e ∈ (decoDbar bp 𝒬 h𝒞 H₃).solutionSet ↔ e.1.1.IsHolomorphic :=
  (mem_solutionSet_pullSection (C := 𝒬.gct) _ _ _ _ _ _ _ _ _ e).trans ((crFamily_eq_zero_iff e.1).trans Building.crSection_eq_zero_iff)

/-- **The zero set is the preimage of the zero set of `∂̄_J̃` over the buildings.** -/
theorem solutionSet_decoDbar : (decoDbar bp 𝒬 h𝒞 H₃).solutionSet = ((decoSystem bp 𝒬).totalProj (buildings_hcov 𝒬)).orbitMap ⁻¹' (dbarJ 𝒬 h𝒞 H₃).solutionSet := by
  ext z
  induction z using Quotient.inductionOn with | h e => ?_
  exact (mem_solutionSet_decoDbar bp 𝒬 h𝒞 H₃ e).trans (mem_solutionSet_dbarJ 𝒬 h𝒞 H₃ e.1).symm

/-- **Compactness**: if the zeros of `∂̄_J̃` in a part `K` of the space of buildings form a compact set, so do the zeros over the preimage of `K`. The number of the decorations of a building is finite. -/
theorem isCompact_decoDbar {K : Set 𝒬.gct.toGroupoidStr.OrbitSpace} (hK : IsCompact ((dbarJ 𝒬 h𝒞 H₃).solutionSet ∩ K)) :
    IsCompact ((decoDbar bp 𝒬 h𝒞 H₃).solutionSet ∩ ((decoSystem bp 𝒬).totalProj (buildings_hcov 𝒬)).orbitMap ⁻¹' K) := by
  rw [solutionSet_decoDbar]
  exact (decoSystem bp 𝒬).isCompact_preimage_totalProj (buildings_hcov 𝒬) hK

/-- **The index at `(α, d)` is the index at `α`.** -/
theorem indexIs_decoDbar {e : (decoFunctor δ bp).EObj} {k : ℤ} (h : IndexIs (C := 𝒬.gct) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (crFamily δ) e.1 k) :
    IndexIs (S := (decoChoice bp 𝒬).polyfold) ((decoChoice bp 𝒬).pullCharts fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (fun e => crFamily δ e.1) e k :=
  indexIs_pull (C := 𝒬.gct) _ h

/-- `∂̄_J̃` over the decorated buildings is sc-Fredholm with tame germ data, under the three hypotheses of `isTameFredholm_dbarJ_of`. -/
theorem isTameFredholm_decoDbar_of (hreg : IsRegularizingInCharts δ 𝒞) (hsm : SmoothPointsAreSmooth δ 𝒞) (hgerm : ∀ α : Building H 3 (δ.δ 0).δ, (∀ m, α.IsLevel δ m) → HasCentredGerm δ 𝒞 α) :
    (decoDbar bp 𝒬 h𝒞 H₃).IsTameFredholm :=
  isTameFredholm_pullSection (C := 𝒬.gct) _ _ _ _ _ _ _ _ _ 
    (isScFredholmSectionTame_secOf_of (C := 𝒬.gct) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (s := fun i => i.D.sec) (fun i => i.isScFredholmSectionTame 𝒬 H₃ hreg hsm hgerm) fun i x => i.obj_sec 𝒬 x)

end Decorated

/-! ## 3. Closed manifolds -/

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [CompactSpace Q] (bp : orbits H → Q)

/-- **The Fredholm theorem over the decorated buildings.** Over a closed manifold `Q` of dimension `2 n - 1`, `n ≥ 2`, with a stable Hamiltonian structure, the section `∂̄_J̃` of the strong bundle over the space of the decorated stable buildings is
sc-Fredholm, with tame germ data in every representative (Definitions 16.6.1 and 3.6.4). -/
theorem isTameFredholm_decoDbar (hn : 2 ≤ n) (δ : WeightSequence J) : (decoDbar bp (buildingsData δ) holdsForSmall_true fibreTransitions).IsTameFredholm :=
  isTameFredholm_decoDbar_of bp _ _ _ (isRegularizingInCharts_of_ends (buildingsData δ) holdsForSmall_true (hasOrbitRegularity hn J) (hasNodeRegularity J)) smoothPointsAreSmooth
    (Filler.hasCentredGerm_of_hasBasicGerms hn Filler.hasBasicGerms)

open Ellipsoid in
/-- **Example**: for the ellipsoid `S³` with an irrational parameter there are a weight sequence and base points on the orbits for which the bundle over the decorated buildings is tame with sc-smooth bump functions and a reflexive auxiliary norm, and
`∂̄_J̃` is sc-Fredholm with tame germ data and has a zero. -/
theorem decorated_dbar_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (δ : WeightSequence (ellCJ hb)) (bp : orbits (ellSH hb) → S3), IsBase (ellSH hb) bp ∧
    let c := decoBundle bp (buildingsData δ) holdsForSmall_true fibreTransitions
    c.IsTame ∧ c.polyfold.AdmitsBumpFunctions ∧ (∃ N, c.IsReflexiveAuxNorm N) ∧ (decoDbar bp (buildingsData δ) holdsForSmall_true fibreTransitions).IsTameFredholm ∧
      (decoDbar bp (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet.Nonempty := by
  obtain ⟨δ, -, -, -, -, -, z, hz⟩ := perturbation_hypotheses_ellipsoid hb hirr
  obtain ⟨bp, hbp⟩ := exists_isBase (ellSH hb)
  refine ⟨δ, bp, hbp, isTame_decoBundle _ _ _ _, admitsBumpFunctions_decoBundle _ _ _ _, exists_isReflexiveAuxNorm_decoBundle _ _ _ _, isTameFredholm_decoDbar bp le_rfl δ, ?_⟩
  induction z using Quotient.inductionOn with | h a => ?_
  have h1 := (mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions a).1 hz
  obtain ⟨d⟩ := Building.nonempty_numDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt hbp a.1
  exact ⟨_, (mem_solutionSet_decoDbar bp (buildingsData δ) holdsForSmall_true fibreTransitions ((decoFunctor δ bp).objMk a ⟨d.cls⟩)).2 h1⟩

end Closed

end SFT

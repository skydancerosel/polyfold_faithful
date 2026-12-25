import SFT.Building.BuildingInvariants
import SFT.Building.BuildingClosure
import SFT.Building.BuildingCountable
import SFT.Building.CoreSmoothUnique
import GWMemoir.General.TopologyPolyfold
import Polyfold.Chapter17.ModelEpGroupoid

/-!
# The polyfold of stable buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorems 3.2, 3.4; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§3.3–3.5; blueprint for the
stable buildings, 13.4–13.6. `Q` is a closed manifold.

* `topology_unique`: a topology of the orbit space for which all maps `p ↦ [Ψ(p)]` are continuous, open, and have the orbits of `G` as fibres, is the natural topology.
* **`buildings_polyfold`** (13.4): the orbit space of the stable buildings has exactly one topology for which all `p ↦ [Ψ(p)]` are homeomorphisms from `G\O` onto open sets; it is second countable and
  metrizable, and the uniformizers define a polyfold structure.
* **`buildings_tame`** (13.5): the polyfold structure is tame, and its degeneracy index at `[α]` is `height(α) - 1`.
* **`isLocallyConstant_buildingType`** (13.6): the arithmetic genera of the pieces, the number of marked points, and the orbits at the free punctures are locally constant.
* `countable_of_charts`: the countable cover, from countably many full charts.
* `HoldsForSmall`: a condition `𝒞` on the charts which holds for all small parameter sets; **`orbitTop_eq`**: the topology does not depend on `𝒞`.

**Intermediate step.** The three theorems are stated for `D : PolyfoldData (buildingUniformizers δ 𝒞) CS`. `polyfoldData_buildings` gives `D` for the full charts with a condition `𝒞` which
holds for all small parameter sets, for example for all full charts (`polyfoldData_full`), and the class CS of core-smooth families (`buildingCS`), from two hypotheses on the transition maps between charts, which are not proved here:
* `HasTransition` (12.1): through every isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')` there is a core-smooth family of isomorphisms `Ψ(p) → Ψ'(f(p))` with an sc-smooth map `f`;
* `ChartData.HasNearbyUnglued`: the images of the charts contain the unglued buildings near each of their unglued members (for the countable cover, 13.3).
The other conditions, among them the closure properties of the class CS, the uniqueness of the germs and the closedness of the images of the charts, are proved.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

/-! ## 1. The topology of the orbit space is unique -/

/-- **Uniqueness of the topology**: if all `p ↦ [Ψ(p)]` are orbit charts for a topology `𝒯` of the orbit space, then `𝒯` is the natural topology. -/
theorem topology_unique {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U} (H : Thm313 U CS) (hB : U.HasClassUniformizers) {𝒯 : TopologicalSpace C.OrbitSpace}
    (h : ∀ Ψ : U.Unif, @Chapter19.IsOrbitChart Ψ.1.G _ Ψ.1.O _ _ C.OrbitSpace 𝒯 fun q => C.π (Ψ.1.obj q)) : 𝒯 = orbitTop H hB := by
  have pre : ∀ 𝒯₁ : TopologicalSpace C.OrbitSpace, (∀ Ψ : U.Unif, @Chapter19.IsOrbitChart Ψ.1.G _ Ψ.1.O _ _ C.OrbitSpace 𝒯₁ fun q => C.π (Ψ.1.obj q)) →
      ∀ W, IsOpen[𝒯₁] W → ∀ Ψ : U.Unif, IsOpen ((fun q : Ψ.1.O => C.π (Ψ.1.obj q)) ⁻¹' W) := fun _ h1 W hW Ψ => (h1 Ψ).continuous.isOpen_preimage W hW
  have key : ∀ 𝒯₁ 𝒯₂ : TopologicalSpace C.OrbitSpace, (∀ Ψ : U.Unif, @Chapter19.IsOrbitChart Ψ.1.G _ Ψ.1.O _ _ C.OrbitSpace 𝒯₁ fun q => C.π (Ψ.1.obj q)) →
      (∀ Ψ : U.Unif, @Chapter19.IsOrbitChart Ψ.1.G _ Ψ.1.O _ _ C.OrbitSpace 𝒯₂ fun q => C.π (Ψ.1.obj q)) → ∀ W, IsOpen[𝒯₁] W → IsOpen[𝒯₂] W := by
    intro 𝒯₁ 𝒯₂ h1 h2 W hW
    have e : W = ⋃ Ψ : U.Unif, (fun q => C.π (Ψ.1.obj q)) '' ((fun q => C.π (Ψ.1.obj q)) ⁻¹' W) := by
      ext z
      constructor
      · intro hz
        obtain ⟨Ψ, q, rfl⟩ := exists_unif_eq hB z
        exact mem_iUnion.2 ⟨Ψ, q, hz, rfl⟩
      · intro hz
        obtain ⟨Ψ, q, hq, rfl⟩ := mem_iUnion.1 hz
        exact hq
    rw [e]
    exact isOpen_iUnion fun Ψ => (h2 Ψ).isOpenMap _ (pre _ h1 W hW Ψ)
  exact TopologicalSpace.ext_iff.2 fun W => ⟨key _ _ h (isOrbitChart_orbitTop H hB) W, key _ _ (isOrbitChart_orbitTop H hB) h W⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

/-! ## 2. The conditions -/

/-- **The countable cover** from countably many full charts which contain every building, up to isomorphisms. -/
theorem countable_of_charts {𝒮 : Set (ChartData δ)} (h0 : 𝒮.Countable) (h1 : ∀ X ∈ 𝒮, X.IsFull) (h2 : ∀ X ∈ 𝒮, 𝒞 X) (h3 : ∀ X ∈ 𝒮, SecondCountableTopology (X.Sp 0))
    (h4 : ∀ α : Building H 3 (δ.δ 0).δ, ∃ X ∈ 𝒮, ∃ (p : X.Sp 0) (hp : p ∈ X.O), Nonempty (Building.Iso (X.glued p hp) α)) :
    ∃ 𝒰 : Set (buildingUniformizers δ 𝒞).Unif, 𝒰.Countable ∧ (∀ Ψ ∈ 𝒰, SecondCountableTopology Ψ.1.O) ∧
      ∀ z : (buildings δ).OrbitSpace, ∃ Ψ ∈ 𝒰, ∃ q : Ψ.1.O, (buildings δ).π (Ψ.1.obj q) = z := by
  have := h0.to_subtype
  let F : 𝒮 → (buildingUniformizers δ 𝒞).Unif := fun X => ⟨X.1.uniformizer (h1 _ X.2), _, ChartData.uniformizer_isAt (h1 _ X.2) X.1.centerPt, X.1, h1 _ X.2, h2 _ X.2, rfl⟩
  refine ⟨range F, countable_range F, ?_, fun z => ?_⟩
  · rintro _ ⟨X, rfl⟩
    have := h3 _ X.2
    exact (Homeomorph.ulift (X := X.1.O)).secondCountableTopology
  · obtain ⟨a, rfl⟩ := (buildings δ).toGroupoidStr.surjective_π z
    obtain ⟨X, hX, p, hp, h5⟩ := h4 a.1
    exact ⟨F ⟨X, hX⟩, mem_range_self _, (ULift.up ⟨p, hp⟩ : X.Space), (namedBuildings_π_eq_iff _ _ _ _ _).2 h5⟩

variable (𝒞) in
/-- **The condition `𝒞` holds for all sufficiently small parameter sets `U`** of every chart. -/
def HoldsForSmall : Prop := ∀ X : ChartData δ, ∃ W ∈ 𝓝 X.center, ∀ (U : Set (X.Sp 0)) (h1 : IsOpen U) (h2 : X.center ∈ U) (h3 : X.𝓕.IsInvariant X.h₀ X.hP U) (h4 : U ⊆ X.U),
  U ⊆ W → 𝒞 (X.withU U h1 h2 h3 h4)

theorem holdsForSmall_true : HoldsForSmall fun _ : ChartData δ => True := fun _ => ⟨univ, univ_mem, fun _ _ _ _ _ _ => trivial⟩

theorem HoldsForSmall.and {𝒞' : ChartData δ → Prop} (h : HoldsForSmall 𝒞) (h' : HoldsForSmall 𝒞') : HoldsForSmall fun X => 𝒞 X ∧ 𝒞' X := fun X => by
  obtain ⟨W, hW, h1⟩ := h X
  obtain ⟨W', hW', h2⟩ := h' X
  exact ⟨W ∩ W', inter_mem hW hW', fun U a1 a2 a3 a4 hU => ⟨h1 U a1 a2 a3 a4 (hU.trans inter_subset_left), h2 U a1 a2 a3 a4 (hU.trans inter_subset_right)⟩⟩

/-- Every building is isomorphic to the centre of a full chart with `𝒞`. -/
theorem HoldsForSmall.exists_chart [CompactSpace Q] (h𝒞 : HoldsForSmall 𝒞) (α : Building H 3 (δ.δ 0).δ) :
    ∃ X : ChartData δ, (X.IsFull ∧ 𝒞 X) ∧ X.β = Neck.stdCutoff ∧ Nonempty (Building.Iso (bld X.hB) α) := by
  obtain ⟨X, hβ, ⟨e⟩, -⟩ := Building.exists_chartData δ α Neck.isCutoff_stdCutoff
  obtain ⟨W, hW, h1⟩ := h𝒞 X
  obtain ⟨U, a1, a2, a3, a4, h2, -, h3⟩ := X.exists_isFull hW
  exact ⟨X.withU U a1 a2 a3 a4, ⟨h3, h1 U a1 a2 a3 a4 h2⟩, hβ, ⟨e⟩⟩

/-- **The conditions of `PolyfoldData`** for the full charts with a condition `𝒞` which holds for all small parameter sets, over a closed manifold, from the existence of the transition maps (12.1) and
the condition on unglued buildings used for the countable cover. -/
theorem polyfoldData_buildings [CompactSpace Q] (h𝒞 : HoldsForSmall 𝒞)
    (H₁ : ∀ (X X' : ChartData δ), X.IsFull → X'.IsFull → 𝒞 X → 𝒞 X' → ∀ (p₀ : X.Sp 0) (p₀' : X'.Sp 0) (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (X.glued p₀ hp) (X'.glued p₀' hp')),
      ChartData.HasTransition hp hp' Φ₀)
    (H₂ : ∀ X : ChartData δ, X.IsFull → 𝒞 X → X.HasNearbyUnglued) : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞) where
  cover := hasClassUniformizers h𝒞
  compatible := thm313_buildings H₁
  germs := csClosed_buildings
  imageClosed := imageClosed_buildingUniformizers
  countable := by
    obtain ⟨𝒮, h0, h1, h2⟩ := exists_countable_charts Neck.isCutoff_stdCutoff h𝒞.exists_chart fun X hX => H₂ X hX.1 hX.2
    exact countable_of_charts h0 (fun X hX => (h1 X hX).1) (fun X hX => (h1 X hX).2) (fun X _ => X.secondCountable) h2
  faithful := isTangentFaithfulAt_buildingUniformizers

/-- The case of all full charts. -/
theorem polyfoldData_full [CompactSpace Q]
    (H₁ : ∀ (X X' : ChartData δ), X.IsFull → X'.IsFull → ∀ (p₀ : X.Sp 0) (p₀' : X'.Sp 0) (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (X.glued p₀ hp) (X'.glued p₀' hp')),
      ChartData.HasTransition hp hp' Φ₀)
    (H₂ : ∀ X : ChartData δ, X.IsFull → X.HasNearbyUnglued) : PolyfoldData (buildingUniformizers δ fun _ => True) (buildingCS δ fun _ => True) :=
  polyfoldData_buildings holdsForSmall_true (fun X X' h h' _ _ => H₁ X X' h h') fun X h _ => H₂ X h

/-- **The topology does not depend on the class of charts**: if `𝒞` implies `𝒞'`, then the full charts with `𝒞` and those with `𝒞'` define the same topology on the orbit space. -/
theorem orbitTop_eq {𝒞' : ChartData δ → Prop} (h : ∀ X, 𝒞 X → 𝒞' X) {CS : CSPred (buildingUniformizers δ 𝒞)} {CS' : CSPred (buildingUniformizers δ 𝒞')} (D : PolyfoldData (buildingUniformizers δ 𝒞) CS)
    (D' : PolyfoldData (buildingUniformizers δ 𝒞') CS') : orbitTop D.compatible D.cover = orbitTop D'.compatible D'.cover := by
  refine (topology_unique D.compatible D.cover fun Ψ => ?_).symm
  obtain ⟨Ψ, a, ha, X, hX, h1, e⟩ := Ψ
  exact isOrbitChart_orbitTop D'.compatible D'.cover ⟨Ψ, a, ha, X, hX, h X h1, e⟩

/-! ## 3. The polyfold structure -/

variable {CS : CSPred (buildingUniformizers δ 𝒞)} (D : PolyfoldData (buildingUniformizers δ 𝒞) CS)

/-- **The polyfold of stable buildings** (13.4). There is exactly one topology on the set of isomorphism classes of stable buildings for which all maps `p ↦ [Ψ(p)]` are continuous and open with the
orbits of `G` as fibres. It is metrizable and second countable; the uniformizers define a polyfold structure for it, which is effective, and the isotropy groups are the automorphism groups of the
buildings. -/
theorem buildings_polyfold :
    (∃! 𝒯 : TopologicalSpace (buildings δ).OrbitSpace, ∀ Ψ : (buildingUniformizers δ 𝒞).Unif, @Chapter19.IsOrbitChart Ψ.1.G _ Ψ.1.O _ _ _ 𝒯 fun q => (buildings δ).π (Ψ.1.obj q)) ∧
    @TopologicalSpace.MetrizableSpace (buildings δ).OrbitSpace (orbitTop D.compatible D.cover) ∧
    @SecondCountableTopology (buildings δ).OrbitSpace (orbitTop D.compatible D.cover) ∧
    D.construction.IsZhou ∧ D.construction.IsEffective ∧ Nonempty (PolyfoldClass D.gct.toGroupoidStr.OrbitSpace) ∧
    (∀ (ι : Type 1) (Ψ : ι → D.construction.Unif) (x : D.construction.ModelObj Ψ),
      Nonempty ((D.construction.modelEpGroupoid Ψ).Isotropy x ≃* (buildings δ).toGroupoidStr.Isotropy (show (buildings δ).Obj from (Ψ x.1).1.obj x.2))) ∧
    ∀ a : (buildings δ).Obj, ∃ (Ψ : (buildingUniformizers δ 𝒞).Unif) (q : Ψ.1.O), (buildings δ).π (Ψ.1.obj q) = (buildings δ).π a ∧
      Nonempty (MulAction.stabilizer Ψ.1.G q ≃* (buildings δ).toGroupoidStr.Isotropy a) :=
  ⟨⟨orbitTop D.compatible D.cover, isOrbitChart_orbitTop D.compatible D.cover, fun _ h => topology_unique D.compatible D.cover h⟩, D.polyfold⟩

/-- **The polyfold structure is tame, and its degeneracy index is the height minus one** (13.5), for the uniformizers and for all models given by families of uniformizers. -/
theorem buildings_tame : D.construction.IsTame ∧
    (∀ (Ψ : (buildingUniformizers δ 𝒞).Unif) (q : Ψ.1.O), Ψ.1.P.degIndex q = (Ψ.1.obj q).1.data.top) ∧
    ∀ (ι : Type 1) (Ψ : ι → D.construction.Unif) (x : D.construction.ModelObj Ψ),
      (D.construction.modelEpGroupoid Ψ).IsTame ∧ (D.construction.modelEpGroupoid Ψ).PObj.degIndex x = (show (buildings δ).Obj from (Ψ x.1).1.obj x.2).1.data.top := by
  have h1 : D.construction.IsTame := fun a Ψ hΨ => isTame_buildingUniformizers (δ := δ) (𝒞 := 𝒞) ⟨Ψ.toUniformizer, a, hΨ⟩
  refine ⟨h1, degIndex_buildingUniformizers, fun ι Ψ x => ⟨D.construction.isTame_modelEpGroupoid Ψ h1, ?_⟩⟩
  obtain ⟨i, q⟩ := x
  exact (MPolyfold.degIndex_sigma (P := fun i => (Ψ i).1.P) q).trans (degIndex_buildingUniformizers (δ := δ) (𝒞 := 𝒞) (BasicConstruction.toUnif D.metrizable_natTop (Ψ i)) q)

/-- **The type is locally constant** (13.6): the arithmetic genera of the pieces of the domain, the number of the marked points, and the orbits at the free punctures. So the sets of classes with a given
type are open and closed. -/
theorem isLocallyConstant_buildingType : @IsLocallyConstant _ _ (orbitTop D.compatible D.cover) (buildingType δ) := by
  let := orbitTop D.compatible D.cover
  refine (IsLocallyConstant.iff_exists_open _).2 fun z => ?_
  obtain ⟨Ψ, q, rfl⟩ := exists_unif_eq D.cover z
  refine ⟨_, isOpen_image_orbitTop D.compatible D.cover Ψ isOpen_univ, ⟨q, mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨q', -, rfl⟩
  exact buildingType_eq Ψ q' q

/-- The classes of the buildings with a given type are open and closed. -/
theorem isClopen_buildingType (τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) : @IsClopen _ (orbitTop D.compatible D.cover) (buildingType δ ⁻¹' {τ}) := by
  let := orbitTop D.compatible D.cover
  exact (isLocallyConstant_buildingType D).isClopen_fiber τ

end SFT

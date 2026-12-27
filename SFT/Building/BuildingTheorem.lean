import SFT.Building.TransitionMember
import SFT.Building.NearbyUnglued
import SFT.Building.CRSection
import SFT.Building.BundleTransitionFibres
import SFT.Building.SphereSurface

/-!
# The theorem on the space of stable buildings over a closed manifold

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorems 3.2, 3.4, 11.2, 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§3.3–3.6;
blueprint for the stable buildings, 13.4–13.6, 14.5, 15.2.

`Q` is a closed manifold with a stable Hamiltonian structure, `J` a compatible almost complex structure, `δ` a sequence of weights. The category is `buildings δ`, the uniformizers are those of all full
charts (`ChartData.IsFull`).

* `buildingsData δ`: the polyfold data for the uniformizers of all full charts, from `buildings_polyfoldData`; there are no hypotheses on the transitions.
* **`buildings_theorem`**: the orbit space of the stable buildings has exactly one topology for which all `p ↦ [Ψ(p)]` are homeomorphisms from `G\O` onto open sets; it is metrizable and second countable;
  the uniformizers define a polyfold structure, which is tame, with degeneracy index `height - 1`; the type of a building is locally constant.
* **`buildings_theorem_ellipsoid`**: an example, the ellipsoid `S³` with an irrational parameter: one chart contains buildings of height two and of height one, so the space is not empty and its
  degeneracy index is not constant.
* **`dbar_theorem`**: the strong bundle `ℰ_J → 𝒮` and its section `∂̄_J̃`, with the holomorphic buildings as zeros. There are no hypotheses on the transitions of the bundle: they are proved in
  `BundleTransitionFibres.lean` (`ChartData.FormData.hasFibreMaps`).
* `isBuilding_const`, **`solutionSet_dbarJ_nonempty`**: constant spheres with three marked points are stable holomorphic buildings, so the zero set of `∂̄_J̃` is not empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The polyfold of stable buildings -/

variable (δ) in
/-- **The polyfold data of the space of stable buildings** over a closed manifold, for the uniformizers of all full charts. -/
theorem buildingsData [CompactSpace Q] : PolyfoldData (buildingUniformizers δ fun _ => True) (buildingCS δ fun _ => True) := buildings_polyfoldData holdsForSmall_true

variable (δ) in
/-- **The space of stable buildings over a closed manifold is a polyfold** (Theorems 3.2 and 3.4 of the Lectures).

1. The orbit space has exactly one topology for which `p ↦ [Ψ(p)]` is, for every uniformizer `Ψ : G ⋉ O → 𝒮`, continuous, open, and has the orbits of `G` as fibres (`IsOrbitChart`).
2. This topology, `orbitTop`, is metrizable and second countable.
3. The construction of the uniformizers is that of a polyfold: `IsZhou` and `IsEffective`, and it gives a polyfold structure of the orbit space. The isotropy groups of the ep-groupoids of the structure are
   the automorphism groups of the buildings, and every building lies in a chart whose isotropy group there is its automorphism group.
4. The polyfold structure is tame, and its degeneracy index at `[α]` is the height of `α` minus one, for the uniformizers and for the ep-groupoids of all families of uniformizers.
5. The type (arithmetic genera, number of marked points, orbits at the free punctures) is locally constant on the orbit space. -/
theorem buildings_theorem [CompactSpace Q] :
    let D := buildingsData δ
    let 𝒯₀ := orbitTop D.compatible D.cover
    (∃! 𝒯 : TopologicalSpace (buildings δ).OrbitSpace, ∀ Ψ : (buildingUniformizers δ fun _ => True).Unif,
      @Chapter19.IsOrbitChart Ψ.1.G _ Ψ.1.O _ _ _ 𝒯 fun q => (buildings δ).π (Ψ.1.obj q)) ∧
    (∀ Ψ : (buildingUniformizers δ fun _ => True).Unif, @Chapter19.IsOrbitChart Ψ.1.G _ Ψ.1.O _ _ _ 𝒯₀ fun q => (buildings δ).π (Ψ.1.obj q)) ∧
    @TopologicalSpace.MetrizableSpace (buildings δ).OrbitSpace 𝒯₀ ∧ @SecondCountableTopology (buildings δ).OrbitSpace 𝒯₀ ∧
    (D.construction.IsZhou ∧ D.construction.IsEffective ∧ Nonempty (PolyfoldClass D.gct.toGroupoidStr.OrbitSpace) ∧
      (∀ (ι : Type 1) (Ψ : ι → D.construction.Unif) (x : D.construction.ModelObj Ψ),
        Nonempty ((D.construction.modelEpGroupoid Ψ).Isotropy x ≃* (buildings δ).toGroupoidStr.Isotropy (show (buildings δ).Obj from (Ψ x.1).1.obj x.2))) ∧
      ∀ a : (buildings δ).Obj, ∃ (Ψ : (buildingUniformizers δ fun _ => True).Unif) (q : Ψ.1.O), (buildings δ).π (Ψ.1.obj q) = (buildings δ).π a ∧
        Nonempty (MulAction.stabilizer Ψ.1.G q ≃* (buildings δ).toGroupoidStr.Isotropy a)) ∧
    (D.construction.IsTame ∧
      (∀ (Ψ : (buildingUniformizers δ fun _ => True).Unif) (q : Ψ.1.O), Ψ.1.P.degIndex q = (Ψ.1.obj q).1.data.top) ∧
      ∀ (ι : Type 1) (Ψ : ι → D.construction.Unif) (x : D.construction.ModelObj Ψ),
        (D.construction.modelEpGroupoid Ψ).IsTame ∧ (D.construction.modelEpGroupoid Ψ).PObj.degIndex x = (show (buildings δ).Obj from (Ψ x.1).1.obj x.2).1.data.top) ∧
    @IsLocallyConstant _ _ 𝒯₀ (buildingType δ) := by
  intro D 𝒯₀
  obtain ⟨h1, h2, h3, h4⟩ := buildings_polyfold D
  exact ⟨h1, isOrbitChart_orbitTop D.compatible D.cover, h2, h3, h4, buildings_tame D, isLocallyConstant_buildingType D⟩

/-! ## 2. An example -/

open Ellipsoid in
/-- **The theorem applies to the ellipsoid `S³`** with an irrational parameter, and the space is not empty: there are a uniformizer of the theorem and two points `q, q'` of it, such that `Ψ(q)` has height
two and `Ψ(q')` has height one. So the degeneracy index takes the values `1` and `0`. -/
theorem buildings_theorem_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (_ : PolyfoldData (buildingUniformizers δ fun _ => True) (buildingCS δ fun _ => True)) (Ψ : (buildingUniformizers δ fun _ => True).Unif) (q q' : Ψ.1.O),
      (Ψ.1.obj q).1.data.top = 1 ∧ Ψ.1.P.degIndex q = 1 ∧ (Ψ.1.obj q').1.data.top = 0 ∧ Ψ.1.P.degIndex q' = 0 := by
  obtain ⟨δ, X, hX, -, h1, x, h2, h3⟩ := exists_uniformizer_ellipsoid hb hirr
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  exact ⟨δ, buildingsData δ, Ψ, X.centerPt, x, (degIndex_buildingUniformizers Ψ X.centerPt).symm.trans h1, h1, h3, h2⟩

/-! ## 3. The strong bundle and the Cauchy–Riemann section -/

/-- The transitions of the bundle are sc-smooth on the fibres, for all charts. -/
theorem fibreTransitions {𝒞 : ChartData δ → Prop} : FibreTransitions δ 𝒞 := fibreTransitions_of fun _ _ D D' _ _ => D.hasFibreMaps D'

variable (δ) in
/-- **The strong bundle and the Cauchy–Riemann section over the space of stable buildings over a closed manifold** (Theorems 11.2 and 11.3 of the Lectures, without the Fredholm property). The space `|ℰ_J|` of
the classes of pairs `(α, e)` is metrizable, `ℰ = crBundle` is a strong polyfold bundle over the polyfold of `buildings_theorem`, there is exactly one sc-smooth section `f` of it with
`f([α]) = [α, ½ (T ũ + J̃ T ũ j)]` for all stable buildings `α`, and its zeros are the classes of the `J̃`-holomorphic buildings. -/
theorem dbar_theorem [CompactSpace Q] :
    let 𝒬 := buildingsData δ
    let ℰ := crBundle 𝒬 holdsForSmall_true fibreTransitions
    @TopologicalSpace.MetrizableSpace _ (bundleTop 𝒬) ∧ ℰ.polyfold = 𝒬.construction.polyfoldClass 𝒬.isZhou_isEffective.2.1 ∧
      ∃ f : StrongPolyfoldBundle.ScSection ℰ,
        (∀ a : (buildings δ).Obj, f.toFun (𝒬.gct.toGroupoidStr.π a) = (formsFunctor δ).groupoid.π ((formsFunctor δ).objMk a (crFamily δ a))) ∧
        (∀ g : StrongPolyfoldBundle.ScSection ℰ,
          (∀ a : (buildings δ).Obj, g.toFun (𝒬.gct.toGroupoidStr.π a) = (formsFunctor δ).groupoid.π ((formsFunctor δ).objMk a (crFamily δ a))) → g = f) ∧
        ∀ a : (buildings δ).Obj, 𝒬.gct.toGroupoidStr.π a ∈ f.solutionSet ↔ a.1.IsHolomorphic :=
  ⟨metrizable_bundleTop _ holdsForSmall_true fibreTransitions, polyfold_crBundle _ _ _, dbarJ _ _ _, dbarJ_apply _ _ _,
    fun _ hg => (existsUnique_dbarJ _ _ _).unique hg (dbarJ_apply _ _ _), mem_solutionSet_dbarJ _ _ _⟩

/-! ## 4. A zero of the section -/

/-- The data of a constant map `S² → ℝ × Q` with the marked points `P`, without punctures. -/
def constData (H : StableHamiltonian E Q n) (q₀ : Q) (P : Set S2) : BuildingData H (spheres Unit) where
  neg := ∅
  mark := sp () '' P
  pos := ∅
  top := 0
  floor _ := 0
  orbit _ := none
  a _ := 0
  u _ := q₀
  angle _ _ := ∅

section Const

variable (q₀ : Q) {P : Set S2}

theorem constData_iface (z z' : (spheres Unit).S) : ¬ (constData H q₀ P).IsIface z z' := fun h => absurd h.2 (by simp [constData])

theorem constData_posAll : (constData H q₀ P).posAll = ∅ := eq_empty_of_forall_notMem fun z h => h.elim id fun ⟨z', h⟩ => constData_iface q₀ z z' h

theorem constData_negAll : (constData H q₀ P).negAll = ∅ := eq_empty_of_forall_notMem fun z h => h.elim id fun ⟨z', h⟩ => constData_iface q₀ z' z h

theorem constData_area (x : (spheres Unit).S) : (constData H q₀ P).area x = 0 := by
  have h : (connectedComponent x).indicator (pullOm H.om (constData H q₀ P).u) = fun _ => 0 := by
    funext y
    have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (constData H q₀ P).u y = 0 := mfderiv_const
    have h2 : pullOm H.om (constData H q₀ P).u y = 0 := by
      unfold pullOm
      rw [h1]
      ext v w
      change twoL E (H.om ((constData H q₀ P).u y)) 0 0 = 0
      rw [map_zero]
    by_cases hy : y ∈ connectedComponent x
    · rw [indicator_of_mem hy, h2]
    · rw [indicator_of_notMem hy]
  unfold BuildingData.area
  rw [h]
  have : Nonempty (spheres Unit).S := ⟨x⟩
  exact surfaceIntegral_zero (X := (spheres Unit).conn)

/-- **A constant sphere with three marked points is a stable building** of height one. -/
theorem isBuilding_const (hP : P.ncard = 3) {δ : OrbitsStar H → ℝ} : (constData H q₀ P).IsBuilding 3 δ := by
  have hfin : P.Finite := finite_of_ncard_ne_zero (by omega)
  have hpos := constData_posAll (H := H) q₀ (P := P)
  have hneg := constData_negAll (H := H) q₀ (P := P)
  have hst : ∀ x, ¬ (constData H q₀ P).IsUnstable x := by
    intro x
    obtain ⟨⟨⟩, p, rfl⟩ := sp_surj x
    have h1 : (constData H q₀ P).special ∩ connectedComponent (sp () p) = sp () '' P := by
      rw [component_sp]
      simp only [BuildingData.special, constData, nodalPts_spheres, union_empty, empty_union]
      exact inter_eq_left.2 (image_subset_range _ _)
    have h2 : (sp () '' P : Set (spheres Unit).S).ncard = 3 := (ncard_image_of_injective _ (isOpenEmbedding_sp ()).injective).trans hP
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · rw [h1, h2] at h; omega
    · rw [h1] at h; rw [h, ncard_empty] at h2; omega
  constructor
  case finite_neg => exact finite_empty
  case finite_mark => exact hfin.image _
  case finite_pos => exact finite_empty
  case neg_mark => exact empty_disjoint _
  case neg_pos => exact empty_disjoint _
  case mark_pos => exact disjoint_empty _
  case free_nodal => rw [nodalPts_spheres]; exact disjoint_empty _
  case floor_const => exact IsLocallyConstant.const 0
  case floor_le => exact fun _ => le_rfl
  case floor_node => exact fun _ _ _ => Or.inl rfl
  case floor_neg => exact fun _ _ => rfl
  case floor_pos => exact fun _ _ => rfl
  case orbit_none =>
    intro x
    rw [BuildingData.punct, hpos, hneg, union_empty]
    exact ⟨fun _ => notMem_empty x, fun _ => rfl⟩
  case orbit_iface => exact fun _ _ _ => rfl
  case continuousOn_a => exact continuousOn_const
  case continuousOn_u => exact continuousOn_const
  case regular =>
    exact fun x _ _ => ⟨isHlocNear_of_contMDiffAt le_rfl (Eventually.of_forall fun _ => contMDiffAt_const), isHlocNear_of_contMDiffAt le_rfl (Eventually.of_forall fun _ => contMDiffAt_const)⟩
  case nodal =>
    intro x y h
    have h1 := h.1; rw [nodes_spheres] at h1; exact absurd h1 (notMem_empty _)
  case end_pos => intro z hz; rw [hpos] at hz; exact absurd hz (notMem_empty _)
  case end_neg => intro z hz; rw [hneg] at hz; exact absurd hz (notMem_empty _)
  case angle_iface => exact fun z z' h => absurd h (constData_iface q₀ z z')
  case angle_empty => exact fun _ _ _ => rfl
  case angle_match => exact fun _ _ v hv => absurd hv (notMem_empty v)
  case area_nonneg => exact fun x => (constData_area q₀ x).ge
  case stable => exact fun x _ h => absurd h (hst x)
  case nontrivial =>
    refine fun i hi => ⟨sp () zeroS, (Nat.le_zero.1 hi).symm, fun ⟨_, z, hz, _⟩ => ?_⟩
    rw [hpos] at hz; exact notMem_empty _ hz

end Const

variable (δ) in
/-- **The section `∂̄_J̃` has zeros**: the constant spheres with three marked points are stable and `J̃`-holomorphic, for every closed `Q ≠ ∅`. -/
theorem solutionSet_dbarJ_nonempty [CompactSpace Q] [Nonempty Q] : (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet.Nonempty := by
  have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    simpa only [zetaS_symm_apply] using congrArg zetaS h
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq S2 3
  let q₀ : Q := Classical.arbitrary Q
  let α : Building H 3 (δ.δ 0).δ := ⟨spheres Unit, constData H q₀ P, isBuilding_const q₀ (by rw [ncard_coe_finset, hP])⟩
  refine ⟨_, (mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions (α, none)).2 fun x _ _ v => ?_⟩
  have h1 : (α.dom.tmap α.data.a α.data.u x : E2 →L[ℝ] ℝ × E) = 0 := by
    have h2 : α.dom.d α.data.a x = 0 := mfderiv_const
    have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.data.u x = 0 := mfderiv_const
    exact (congrArg₂ (fun (A : E2 →L[ℝ] ℝ) (B : E2 →L[ℝ] E) => A.prod B) h2 h3).trans rfl
  change (α.dom.tmap α.data.a α.data.u x : E2 →L[ℝ] ℝ × E) _ = J.Jtilde q₀ ((α.dom.tmap α.data.a α.data.u x : E2 →L[ℝ] ℝ × E) v)
  rw [h1]
  change (0 : ℝ × E) = J.Jtilde q₀ 0
  rw [map_zero]

end SFT

import GWMemoir.General.GluedFibres
import GWMemoir.General.SplicingSymmetry
import GWMemoir.General.FiniteAutStableMap

/-!
# Data of the gluing which are invariant under a finite group

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.3, p. 13, and
Definition 3.6 (1), (2), p. 65: the discs `D_x` at the nodal points are invariant under the
automorphism group `G`, and the charts `ψ` of `Q` depend on the values of the map only.

Let `u : S → Q` be a continuous map with equal values at the nodal pairs, and `G` a finite group of
automorphisms `g` of the noded surface with `u ∘ g = u`.  Then there are a small disk structure which is
invariant under `G` and an atlas along `u`, with which the gluing at all the nodes is defined, such that
every `g ∈ G` maps the neck at `x` onto the neck at `g(x)` as a rotation and the charts of `Q` at `x`
and `g(x)` agree.  So the projections `π_a`, `ρ_a` and the gluings are equivariant.

## Main results

* **`exists_isGluingData_invariant`**: for a finite group of automorphisms.
* **`exists_isGluingData_stableMap`**: for the automorphism group of a stable map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- **Invariant data of the gluing at all the nodes**, for a finite group `G` of automorphisms of the
noded surface which preserve the map `u`: the discs lie in given neighbourhoods of the nodal points and
are invariant, the parts `s ≥ σ` of the necks do not meet a given closed set `T` without nodal
points, and every `g ∈ G` respects the neck coordinates and the charts of `Q`. -/
theorem exists_isGluingData_invariant [T2Space Q] (hu : Continuous u)
    (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (G : Set (X.Iso X)) (hfin : G.Finite)
    (h1 : NodalSurface.Iso.refl X ∈ G) (hmul : ∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G)
    (hinv : ∀ g ∈ G, g.symm ∈ G) (hG : ∀ g ∈ G, ∀ z, u (g.φ z) = u z)
    {N : nodalPts X → Set X.S} (hN : ∀ x, N x ∈ 𝓝 x.1) {T : Set X.S} (hT : IsClosed T)
    (hTn : Disjoint T (nodalPts X)) :
    ∃ (𝒟 : SmallDiskStructure X) (A : HolAtlas (E := E) X u) (σ : ℝ), 𝒟.IsGluingData A ∧
      A.IsSeparated ∧ A.DeepNecks σ T ∧ (∀ x, (𝒟.chart x).source ⊆ N x) ∧ 𝒟.IsInvariant G ∧
        ∀ g ∈ G, NeckMap g A A (rot g 𝒟 𝒟) := by
  obtain ⟨ψ, hψ, -⟩ := exists_disjoint_centred_charts (E := E) (Q := Q) (W := ∅) finite_empty
  obtain ⟨W, hW, hd⟩ := (finite_nodalPts X).t2_separation
  obtain ⟨𝒟, h𝒟, hI⟩ := exists_smallDiskStructure_invariant X G hfin h1 hmul hinv
    (N := fun x => N x ∩ (W x.1 ∩ u ⁻¹' (ψ (u x.1)).source)) fun x =>
      inter_mem (hN x) (inter_mem ((hW x.1).2.mem_nhds (hW x.1).1)
        (hu.continuousAt.preimage_mem_nhds ((ψ (u x.1)).open_source.mem_nhds (hψ _).2.1)))
  obtain ⟨A, h2, hQ, h3⟩ := 𝒟.exists_isGluingData_of_charts hu (fun x => ψ (u x.1))
    (fun x => (ψ (u x.1)).mem_maximalAtlas_of_contMDiffOn (hψ _).1.smooth
      (hψ _).1.smooth_symm) (fun x => (hψ _).2.2.2)
    (fun x p hp => (h𝒟 x hp).2.2) (fun x => by rw [hun _ _ (pair_mem x)])
    fun x x' h => by
      by_contra hne
      exact (hd x.2 x'.2 fun e => hne (Subtype.ext e).symm).le_bot ⟨(h𝒟 x h).2.1, (hW _).1⟩
  obtain ⟨σ, hσ⟩ := HolAtlas.exists_deepNecks_of_isSeparated h3 hT hTn
  refine ⟨𝒟, A, σ, h2, h3, hσ, fun x => (h𝒟 x).trans inter_subset_left, hI, fun g hg => ?_⟩
  exact NeckMap.of_mapsDisks (hI g hg) (hG g hg) h2.neck h2.neck fun x => by
    rw [hQ]; change ψ (u (nodalMap g x).1) = ψ (u x.1)
    rw [nodalMap_coe, hG g hg]

/-- **Invariant data of the gluing for a stable map**, with its automorphism group. -/
theorem exists_isGluingData_stableMap [T2Space Q] {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}
    (α : StableMap om m k δ) [Finite (StableMap.Iso α α)] {N : nodalPts α.dom → Set α.dom.S}
    (hN : ∀ x, N x ∈ 𝓝 x.1) {T : Set α.dom.S} (hT : IsClosed T) (hTn : Disjoint T (nodalPts α.dom)) :
    ∃ (𝒟 : SmallDiskStructure α.dom) (A : HolAtlas (E := E) α.dom α.u) (σ : ℝ), 𝒟.IsGluingData A ∧
      A.IsSeparated ∧ A.DeepNecks σ T ∧ (∀ x, (𝒟.chart x).source ⊆ N x) ∧
        ∀ g : StableMap.Iso α α, MapsDisks g.φ 𝒟 𝒟 ∧ NeckMap g.φ A A (rot g.φ 𝒟 𝒟) := by
  obtain ⟨𝒟, A, σ, h1, h2, h3, h4, h5, h6⟩ := exists_isGluingData_invariant (E := E) α.continuous
    α.matching (range fun g : StableMap.Iso α α => g.φ) (finite_range _) ⟨.refl α, rfl⟩
    (by rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩; exact ⟨g.trans h, rfl⟩)
    (by rintro _ ⟨g, rfl⟩; exact ⟨g.symm, rfl⟩) (by rintro _ ⟨g, rfl⟩; exact g.comm) hN hT hTn
  exact ⟨𝒟, A, σ, h1, h2, h3, h4, fun g => ⟨h5 _ ⟨g, rfl⟩, h6 _ ⟨g, rfl⟩⟩⟩

end GWMemoir.General

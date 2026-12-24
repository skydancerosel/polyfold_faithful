import GWMemoir.General.DiskStructureExists
import GWMemoir.General.HolAtlasExists

/-!
# Small disk structures and holomorphic atlases along a map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.3 (p. 13) and
p. 66.

The coordinates of a small disk structure serve as the neck charts of a holomorphic atlas along a
map `u : S → Q`, once they are defined on sufficiently small sets.

* **`exists_diskStructure_holAtlas`**: for a continuous `u` with equal values at nodal pairs, a
  finite group `G` of automorphisms and neighbourhoods `N x` of the nodal points there are a small
  disk structure `𝒟`, invariant under `G`, and an atlas `A` along `u` with `A.neck = 𝒟.chart`.
* **`exists_diskStructure_holAtlas_stableMap`**: this for a stable map and its automorphisms.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ}

/-- **A small disk structure, invariant under a finite group, whose coordinates are the neck charts
of a holomorphic atlas along `u`.** -/
theorem exists_diskStructure_holAtlas {X : NodalSurface m} {u : X.S → Q} (hu : Continuous u)
    (hn : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (G : Set (X.Iso X)) (hfin : G.Finite)
    (h1 : NodalSurface.Iso.refl X ∈ G) (hmul : ∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G)
    (hinv : ∀ g ∈ G, g.symm ∈ G) {N : nodalPts X → Set X.S} (hN : ∀ x, N x ∈ 𝓝 x.1) :
    ∃ (𝒟 : SmallDiskStructure X) (A : HolAtlas (E := E) X u),
      (∀ x, (𝒟.chart x).source ⊆ N x) ∧ 𝒟.IsInvariant G ∧ A.neck = 𝒟.chart := by
  obtain ⟨𝒟, h, h'⟩ := exists_smallDiskStructure_invariant X G hfin h1 hmul hinv
    (N := fun x => N x ∩ u ⁻¹' (chartAt E (u x.1)).source) fun x =>
      inter_mem (hN x) (hu.continuousAt.preimage_mem_nhds
        ((chartAt E (u x.1)).open_source.mem_nhds (mem_chart_source E _)))
  obtain ⟨A, hA, -, -⟩ := HolAtlas.exists_extending (E := E) hu 𝒟.chart 𝒟.hol 𝒟.mem 𝒟.zero 𝒟.target
    (fun x => chartAt E (u x.1)) (fun x => IsManifold.chart_mem_maximalAtlas _)
    (fun x y hy => (h x hy).2) (fun x y hxy => by rw [hn _ _ hxy])
    (fun y => chartAt E (u y))
    (fun y _ => ⟨IsManifold.chart_mem_maximalAtlas _, mem_chart_source E _⟩)
    (fun _ => univ) (fun _ _ => univ_mem)
  exact ⟨𝒟, A, fun x => (h x).trans inter_subset_left, h', hA⟩

/-- **The same for a stable map** `α` and a finite group of automorphisms of its domain, for example
the automorphisms of `α`. -/
theorem exists_diskStructure_holAtlas_stableMap {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}
    (α : StableMap om m k δ) (G : Set (α.dom.Iso α.dom)) (hfin : G.Finite)
    (h1 : NodalSurface.Iso.refl α.dom ∈ G) (hmul : ∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G)
    (hinv : ∀ g ∈ G, g.symm ∈ G) {N : nodalPts α.dom → Set α.dom.S} (hN : ∀ x, N x ∈ 𝓝 x.1) :
    ∃ (𝒟 : SmallDiskStructure α.dom) (A : HolAtlas (E := E) α.dom α.u),
      (∀ x, (𝒟.chart x).source ⊆ N x) ∧ 𝒟.IsInvariant G ∧ A.neck = 𝒟.chart :=
  exists_diskStructure_holAtlas α.continuous α.matching G hfin h1 hmul hinv hN

end GWMemoir.General

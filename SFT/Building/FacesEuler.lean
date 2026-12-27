import SFT.Building.ComponentSurface
import SFT.Building.MultiGlue
import GWMemoir.General.GenusInvariance
import GWMemoir.General.GenusOneAbelian
import GWMemoir.General.IndexVectorFields

/-!
# The Euler characteristic of a union of components

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3, Definition 3.1 and Theorem 3.12; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1.

* `halfEuler W = ∑_{C ⊆ W} (1 - g(C))`, for an open and closed set `W` of a closed surface, the sum over the components `C` in `W`; the genus is `GWMemoir.NodalSurface.genusOf`.
  `halfEuler_eq`: invariant under homeomorphisms `W ≃ W'`; `halfEuler_add_compl`, `halfEuler_sigma`: additive.
* **`NodedSurface.nodalEuler W = 2 halfEuler W - #(nodal points in W)`**: the Euler characteristic of `W` with the nodal points removed, so that of the surface which arises from `W` by gluing at the nodes in `W`, with
  punctures at the other nodal points.
* **`NodedSurface.nodalEuler_glued`**: it does not change under gluing: if every glued nodal pair lies in `W` or in the complement, then the part `W'` of the glued surface has the same Euler characteristic as `W`.
  For `W = S` this is the invariance of the arithmetic genera (`SmallDiskStructure.arithGenus_gluedC`).
* **`NodedSurface.one_le_of_not_isUnstableFor`**: `1 ≤ 2g - 2 + #(P ∩ C)` for a component `C` which is stable with the points of `P`; `compWeight_of_simplyConnected`: this number is `0` for a sphere with two points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. Sums over the components of an open and closed set -/

section Top

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S']

/-- An open and closed set contains the components of its points. -/
theorem component_subset {W : Set S} (hW : IsClopen W) {x : S} (hx : x ∈ W) : connectedComponent x ⊆ W := hW.connectedComponent_subset hx

/-- **A homeomorphism between open and closed sets maps components to components.** -/
def componentHomeo (e : OpenPartialHomeomorph S S') (h : IsClosed e.source) (h' : IsClosed e.target) {x : S} (hx : x ∈ e.source) :
    connectedComponent x ≃ₜ connectedComponent (e x) :=
  have h1 : connectedComponent x ⊆ e.source := component_subset ⟨h, e.open_source⟩ hx
  have h2 : connectedComponent (e x) ⊆ e.target := component_subset ⟨h', e.open_target⟩ (e.map_source hx)
  have h3 : MapsTo e (connectedComponent x) (connectedComponent (e x)) := fun y hy =>
    (isPreconnected_connectedComponent.image e (e.continuousOn.mono h1)).subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩ ⟨y, hy, rfl⟩
  have h4 : MapsTo e.symm (connectedComponent (e x)) (connectedComponent x) := fun y hy =>
    (isPreconnected_connectedComponent.image e.symm (e.continuousOn_symm.mono h2)).subset_connectedComponent ⟨e x, mem_connectedComponent, e.left_inv hx⟩ ⟨y, hy, rfl⟩
  { toFun := fun y => ⟨e y.1, h3 y.2⟩
    invFun := fun y => ⟨e.symm y.1, h4 y.2⟩
    left_inv := fun y => Subtype.ext (e.left_inv (h1 y.2))
    right_inv := fun y => Subtype.ext (e.right_inv (h2 y.2))
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 (e.continuousOn.mono h1)).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 (e.continuousOn_symm.mono h2)).subtype_mk _ }

/-- `1 - g(C)` for the component `C` of `x`. -/
def compWeight (x : S) : ℤ := 1 - (NodalSurface.genusOf (connectedComponent x) ⟨x, mem_connectedComponent⟩ : ℤ)

/-- **`∑ (1 - g(C))`** over the components `C` with `C ⊆ W`; `W` is meant to be open and closed. -/
def halfEuler (W : Set S) : ℤ := ∑ᶠ C ∈ {C : ConnectedComponents S | (C.out : S) ∈ W}, compWeight (C.out : S)

theorem out_mem_component (x : S) : ((ConnectedComponents.mk x).out : S) ∈ connectedComponent x := by
  rw [← ConnectedComponents.coe_eq_coe']
  exact Quotient.out_eq (ConnectedComponents.mk x)

theorem mk_out (C : ConnectedComponents S) : ConnectedComponents.mk (C.out : S) = C := Quotient.out_eq C

variable [LocallyPathConnectedSpace S] [LocallyPathConnectedSpace S']

theorem pathConnectedSpace_component' (x : S) : PathConnectedSpace (connectedComponent x) :=
  isPathConnected_iff_pathConnectedSpace.1 ((isOpen_connectedComponent (x := x)).isConnected_iff_isPathConnected.1 isConnected_connectedComponent)

theorem compWeight_eq {x : S} {x' : S'} (e : connectedComponent x ≃ₜ connectedComponent x') : compWeight x = compWeight x' := by
  have := pathConnectedSpace_component' x'
  rw [compWeight, compWeight, genusOf_homeomorph e _ ⟨x', mem_connectedComponent⟩]

theorem compWeight_of_mem {x y : S} (h : y ∈ connectedComponent x) : compWeight y = compWeight x :=
  compWeight_eq (Homeomorph.setCongr (connectedComponent_eq h).symm)

/-- **`halfEuler` is invariant under homeomorphisms** of open and closed sets. -/
theorem halfEuler_eq (e : OpenPartialHomeomorph S S') (h : IsClosed e.source) (h' : IsClosed e.target) : halfEuler e.source = halfEuler e.target := by
  have hW : IsClopen e.source := ⟨h, e.open_source⟩
  have hW' : IsClopen e.target := ⟨h', e.open_target⟩
  have key : ∀ x ∈ e.source, ∀ y ∈ e.source, e x ∈ connectedComponent (e y) → x ∈ connectedComponent y := fun x hx y hy hxy => by
    have h2 := ((componentHomeo e h h' hy).symm ⟨e x, hxy⟩).2
    rwa [show ((componentHomeo e h h' hy).symm ⟨e x, hxy⟩).1 = x from e.left_inv hx] at h2
  refine finsum_mem_eq_of_bijOn (fun C => ConnectedComponents.mk (e C.out)) ⟨fun C hC => ?_, fun C hC C' hC' hCC => ?_, fun C hC => ?_⟩ fun C hC => ?_
  · exact component_subset hW' (e.map_source hC) (out_mem_component _)
  · rw [← mk_out C, ← mk_out C']
    exact ConnectedComponents.coe_eq_coe'.2 (key _ hC _ hC' (ConnectedComponents.coe_eq_coe'.1 hCC))
  · have h1 : e.symm (C.out : S') ∈ e.source := e.map_target hC
    refine ⟨ConnectedComponents.mk (e.symm C.out), component_subset hW h1 (out_mem_component _), ?_⟩
    conv_rhs => rw [← mk_out C]
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have h2 : e ((ConnectedComponents.mk (e.symm (C.out : S'))).out : S) ∈ connectedComponent (e (e.symm (C.out : S'))) :=
      (componentHomeo e h h' h1 ⟨_, out_mem_component _⟩).2
    rwa [e.right_inv hC] at h2
  · exact (compWeight_eq (componentHomeo e h h' hC)).trans (compWeight_of_mem (out_mem_component _)).symm

variable [CompactSpace S]

theorem finite_components : Finite (ConnectedComponents S) := inferInstance

/-- **Additivity** for a finite partition into sets. -/
theorem halfEuler_iUnion {ι : Type*} [Fintype ι] {W : ι → Set S} (hd : ∀ x, ∃! i, x ∈ W i) : halfEuler (univ : Set S) = ∑ i, halfEuler (W i) := by
  classical
  have : Finite (ConnectedComponents S) := finite_components
  let _ := Fintype.ofFinite (ConnectedComponents S)
  have h1 : ∀ V : Set S, halfEuler V = ∑ C : ConnectedComponents S, if (C.out : S) ∈ V then compWeight (C.out : S) else 0 := fun V => by
    rw [halfEuler, finsum_mem_def, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun C _ => rfl
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  obtain ⟨i, hi, hu⟩ := hd C.out
  rw [if_pos (mem_univ _), Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (hu j h)) fun h => absurd (Finset.mem_univ _) h, if_pos hi]

/-- Additivity for two disjoint sets. -/
theorem halfEuler_union {V W : Set S} (h : Disjoint V W) : halfEuler (V ∪ W) = halfEuler V + halfEuler W := by
  have : Finite (ConnectedComponents S) := finite_components
  exact finsum_mem_union (s := {C : ConnectedComponents S | (C.out : S) ∈ V}) (t := {C : ConnectedComponents S | (C.out : S) ∈ W})
    (disjoint_left.2 fun C h1 h2 => disjoint_left.1 h h1 h2) (toFinite _) (toFinite _)

theorem halfEuler_add_compl (W : Set S) : halfEuler W + halfEuler Wᶜ = halfEuler (univ : Set S) := by
  rw [← halfEuler_union disjoint_compl_right, union_compl_self]

end Top

/-- **`halfEuler` of a disjoint union.** -/
theorem halfEuler_sigma {I : Type} [Fintype I] {M : I → Type} [∀ i, TopologicalSpace (M i)] [∀ i, LocallyPathConnectedSpace (M i)] [∀ i, Nonempty (M i)]
    [LocallyPathConnectedSpace (Σ i, M i)] [CompactSpace (Σ i, M i)] : halfEuler (univ : Set (Σ i, M i)) = ∑ i, halfEuler (univ : Set (M i)) := by
  rw [halfEuler_iUnion (W := fun i => range (Sigma.mk i)) fun x => ⟨x.1, ⟨x.2, rfl⟩, by rintro i ⟨y, rfl⟩; rfl⟩]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e := (IsOpenEmbedding.sigmaMk (σ := M) (i := i)).toOpenPartialHomeomorph _
  have h1 : e.source = univ := rfl
  have h2 : e.target = range (Sigma.mk i) := by simp [e]
  rw [← h1, ← h2]
  exact (halfEuler_eq e (h1 ▸ isClosed_univ) (h2 ▸ isClopen_range_sigmaMk.1)).symm

/-- The number of points of a disjoint union of finite sets. -/
theorem ncard_sigma {I : Type} [Fintype I] {M : I → Type} {A : ∀ c, Set (M c)} (hA : ∀ c, (A c).Finite) : {z : Σ c, M c | z.2 ∈ A z.1}.ncard = ∑ c, (A c).ncard := by
  classical
  have e : {z : Σ c, M c | z.2 ∈ A z.1} = ((Finset.univ.sigma fun c => (hA c).toFinset : Finset (Σ c, M c)) : Set (Σ c, M c)) := by
    ext z
    rw [Finset.mem_coe, Finset.mem_sigma]
    exact ⟨fun h => ⟨Finset.mem_univ _, (hA z.1).mem_toFinset.2 h⟩, fun h => (hA z.1).mem_toFinset.1 h.2⟩
  rw [e, ncard_coe_finset, Finset.card_sigma]
  exact Finset.sum_congr rfl fun c _ => (ncard_eq_toFinset_card _ (hA c)).symm

namespace NodedSurface

instance (X : NodedSurface) : LocallyPathConnectedSpace X.S := ChartedSpace.locallyPathConnectedSpace E2 X.S

/-! ## 2. The Euler characteristic with the nodal points removed -/

/-- `2 ∑ (1 - g(C)) - #(nodal points in W)`, the sum over the components in `W`: **the Euler characteristic of `W` with the nodal points removed**. -/
def nodalEuler (X : NodedSurface) (W : Set X.S) : ℤ := 2 * halfEuler W - (X.nodalPts ∩ W).ncard

theorem nodalEuler_union (X : NodedSurface) {V W : Set X.S} (h : Disjoint V W) : X.nodalEuler (V ∪ W) = X.nodalEuler V + X.nodalEuler W := by
  have h1 : (X.nodalPts ∩ (V ∪ W)).ncard = (X.nodalPts ∩ V).ncard + (X.nodalPts ∩ W).ncard := by
    rw [inter_union_distrib_left]
    exact ncard_union_eq (h.mono inter_subset_right inter_subset_right) (X.finite_nodalPts.subset inter_subset_left) (X.finite_nodalPts.subset inter_subset_left)
  rw [nodalEuler, nodalEuler, nodalEuler, halfEuler_union h, h1]
  push_cast; ring

theorem nodalEuler_add_compl (X : NodedSurface) (W : Set X.S) : X.nodalEuler W + X.nodalEuler Wᶜ = X.nodalEuler univ := by
  rw [← X.nodalEuler_union disjoint_compl_right, union_compl_self]

/-- A homeomorphism between open and closed sets which preserves the nodal points preserves the Euler characteristic. -/
theorem nodalEuler_eq {X X' : NodedSurface} (e : OpenPartialHomeomorph X.S X'.S) (h : IsClosed e.source) (h' : IsClosed e.target)
    (hn : ∀ x ∈ e.source, x ∈ X.nodalPts ↔ e x ∈ X'.nodalPts) : X.nodalEuler e.source = X'.nodalEuler e.target := by
  have h1 : X'.nodalPts ∩ e.target = e '' (X.nodalPts ∩ e.source) := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨e.symm y, ⟨(hn _ (e.map_target h2)).2 (by rwa [e.right_inv h2]), e.map_target h2⟩, e.right_inv h2⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨(hn x h2).1 h1, e.map_source h2⟩
  rw [nodalEuler, nodalEuler, halfEuler_eq e h h', h1, (e.injOn.mono inter_subset_right).ncard_image]

/-- **Invariance under isomorphisms.** -/
theorem nodalEuler_iso {X X' : NodedSurface} (g : X.Iso X') {W : Set X'.S} (hW : IsClopen W) : X.nodalEuler (g.φ ⁻¹' W) = X'.nodalEuler W := by
  let e := g.φ.toHomeomorph.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.ofSet W hW.2)
  have h1 : e.source = g.φ ⁻¹' W := by simp only [e, OpenPartialHomeomorph.trans_source]; exact univ_inter _
  have h2 : e.target = W := by simp only [e, OpenPartialHomeomorph.trans_target]; exact inter_univ _
  have h3 := nodalEuler_eq (X := X) (X' := X') e (h1 ▸ hW.1.preimage g.φ.continuous) (h2 ▸ hW.1) fun x _ => by
    rw [← g.preimage_nodalPts]; rfl
  rwa [h1, h2] at h3

/-- `∑ (1 - g(C)) = 1 + #D - g_a` for a connected noded surface. -/
theorem halfEuler_nodal (Y : NodalSurface 0) : halfEuler (univ : Set Y.S) = 1 + Y.nodes.ncard - Y.arithGenus := by
  have : LocallyPathConnectedSpace Y.S := ChartedSpace.locallyPathConnectedSpace E2 Y.S
  have : Finite (ConnectedComponents Y.S) := finite_components
  have h1 : halfEuler (univ : Set Y.S) = ∑ᶠ C : ConnectedComponents Y.S, - ((NodalSurface.genusOf (connectedComponent (C.out : Y.S)) ⟨C.out, mem_connectedComponent⟩ : ℤ) - 1) := by
    rw [halfEuler, show {C : ConnectedComponents Y.S | (C.out : Y.S) ∈ univ} = univ from eq_univ_of_forall fun _ => mem_univ _, finsum_mem_univ]
    exact finsum_congr fun C => by rw [compWeight]; ring
  rw [h1, finsum_neg_distrib, NodalSurface.arithGenus]
  ring

section Glue

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0}

/-- **The Euler characteristic of the whole surface** is `∑_c (2 - 2 g_a(S_c))`. -/
theorem nodalEuler_sigma : (NodedSurface.sigma Y).nodalEuler univ = ∑ c, (2 - 2 * (Y c).arithGenus) := by
  classical
  have h0 : ∀ c, LocallyPathConnectedSpace (Y c).S := fun c => ChartedSpace.locallyPathConnectedSpace E2 (Y c).S
  have h0' : LocallyPathConnectedSpace (Σ c, (Y c).S) := inferInstanceAs (LocallyPathConnectedSpace (NodedSurface.sigma Y).S)
  have h0'' : CompactSpace (Σ c, (Y c).S) := inferInstanceAs (CompactSpace (NodedSurface.sigma Y).S)
  have hne : ∀ c, Nonempty (Y c).S := fun c => (Y c).connected.toNonempty.elim fun q => ⟨(Quot.exists_rep q).choose⟩
  have h1 : halfEuler (univ : Set (NodedSurface.sigma Y).S) = ∑ c, (1 + ((Y c).nodes.ncard : ℤ) - (Y c).arithGenus) :=
    (halfEuler_sigma (M := fun c => (Y c).S)).trans (Finset.sum_congr rfl fun c _ => halfEuler_nodal (Y c))
  have h2 : (NodedSurface.sigma Y).nodalPts.ncard = ∑ c, (General.nodalPts (Y c)).ncard := by
    have hf : ∀ c, (General.nodalPts (Y c)).Finite := fun c => by
      refine ((NodedSurface.sigma Y).finite_nodalPts.preimage (f := Sigma.mk c) sigma_mk_injective.injOn).subset fun x hx => ?_
      exact nodal_piece.2 hx
    exact (congrArg Set.ncard (Set.ext fun z => nodal_piece)).trans (ncard_sigma hf)
  rw [nodalEuler, inter_univ, h1, h2, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ncard_nodalPts]
  push_cast; ring

variable {𝒟 : MultiDisks Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

/-- The Euler characteristic of the whole surface does not change under gluing. -/
theorem nodalEuler_glued_univ (a : MultiPar Y) : (𝒟.glued a hk).nodalEuler univ = (NodedSurface.sigma Y).nodalEuler univ := by
  refine (nodalEuler_sigma (Y := fun c => (𝒟 c).glueC (a c) (k c) (hk c))).trans (Eq.trans ?_ nodalEuler_sigma.symm)
  exact Finset.sum_congr rfl fun c _ => by rw [SmallDiskStructure.arithGenus_gluedC]

variable {a b : MultiPar Y} {W : Set (NodedSurface.sigma Y).S}

/-- The disc at a nodal point lies in an open and closed set with one of its points. -/
theorem nodal_mem_of_disc (hW : IsClopen W) {c : I} {x : General.nodalPts (Y c)} {p : (Y c).S} (hp : p ∈ (𝒟 c).cdisk x 1) (h : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ W) :
    (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ W :=
  (MultiDisks.isPreconnected_disc c x).subset_isClopen hW ⟨_, ⟨p, hp, rfl⟩, h⟩ ⟨x.1, SmallDiskStructure.self_mem_cdisk x zero_le_one, rfl⟩

theorem dom_iff_of_agree (hW : IsClopen W) (hab : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∈ W → a.at' z = b.at' z) {p : (NodedSurface.sigma Y).S} (hp : p ∈ W)
    (h : p ∈ 𝒟.dom a) : p ∈ 𝒟.dom b := by
  obtain ⟨c, p⟩ := p
  intro x hx hpx
  have h1 : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ W := nodal_mem_of_disc hW (SmallDiskStructure.cdisk_mono ((b c).norm_lt x).le hpx) hp
  have h2 := hab _ (nodal_piece.2 x.2) h1
  rw [MultiPar.at_mk, MultiPar.at_mk] at h2
  exact h x (h2 ▸ hx) (h2 ▸ hpx)

theorem rel_of_agree (hW : IsClopen W) (hab : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∈ W → a.at' z = b.at' z) {p q : (NodedSurface.sigma Y).S} (hp : p ∈ W)
    (h : 𝒟.Rel a p q) : 𝒟.Rel b p q := by
  obtain ⟨c, x, p', q', rfl, rfl, h0, h1, h2, h3⟩ := h
  have h4 := hab _ (nodal_piece.2 x.2) (nodal_mem_of_disc hW (SmallDiskStructure.disk_subset_cdisk _ _ h1) hp)
  rw [MultiPar.at_mk, MultiPar.at_mk] at h4
  exact ⟨c, x, p', q', rfl, rfl, h4 ▸ h0, h1, h2, h4 ▸ h3⟩

variable {Wa : Set (𝒟.glued a hk).S} {Wb : Set (𝒟.glued b hk).S}

/-- The map between the parts of two glued surfaces with the same parameters at the nodal points of `W`. -/
theorem exists_agreeMap (hW : IsClopen W) (ha : ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ Wa ↔ p ∈ W)
    (hab : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∈ W → a.at' z = b.at' z) :
    ∃ F : (𝒟.glued a hk).S → (𝒟.glued b hk).S, (∀ p ∈ 𝒟.dom a, p ∈ W → F (𝒟.proj a hk p) = 𝒟.proj b hk p) ∧ ContinuousOn F Wa := by
  choose r hr hr' using MultiDisks.exists_rep (𝒟 := 𝒟) (a := a) hk
  have key : ∀ p ∈ 𝒟.dom a, p ∈ W → 𝒟.proj b hk (r (𝒟.proj a hk p)) = 𝒟.proj b hk p := fun p hp hpW => by
    rcases (MultiDisks.proj_eq_iff hk hp (hr _)).1 (hr' (𝒟.proj a hk p)).symm with h | h
    · rw [← h]
    · exact (rel_of_agree hW hab hpW h).proj_eq hk |>.symm
  refine ⟨fun ζ => 𝒟.proj b hk (r ζ), key, fun ζ hζ => ?_⟩
  obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
  have hpW := (ha p hp).1 hζ
  refine ((MultiDisks.continuousAt_iff_comp_proj hk hp).2 ?_).continuousWithinAt
  refine (MultiDisks.continuousAt_proj hk (dom_iff_of_agree hW hab hpW hp)).congr ?_
  filter_upwards [MultiDisks.isOpen_dom.mem_nhds hp, hW.2.mem_nhds hpW] with q h1 h2 using (key q h1 h2).symm

/-- **The Euler characteristic of a part depends only on the parameters at its nodal points.** -/
theorem nodalEuler_of_agree (hW : IsClopen W) (hWa : IsClopen Wa) (hWb : IsClopen Wb) (ha : ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ Wa ↔ p ∈ W)
    (hb : ∀ p ∈ 𝒟.dom b, 𝒟.proj b hk p ∈ Wb ↔ p ∈ W) (hab : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∈ W → a.at' z = b.at' z) :
    (𝒟.glued a hk).nodalEuler Wa = (𝒟.glued b hk).nodalEuler Wb := by
  have hba : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∈ W → b.at' z = a.at' z := fun z h1 h2 => (hab z h1 h2).symm
  obtain ⟨F, hF, hFc⟩ := exists_agreeMap hk hW ha hab
  obtain ⟨G, hG, hGc⟩ := exists_agreeMap hk hW hb hba
  have rA : ∀ ζ ∈ Wa, ∃ p ∈ 𝒟.dom a, p ∈ W ∧ p ∈ 𝒟.dom b ∧ 𝒟.proj a hk p = ζ := fun ζ hζ => by
    obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    have h := (ha p hp).1 hζ
    exact ⟨p, hp, h, dom_iff_of_agree hW hab h hp, rfl⟩
  have rB : ∀ ζ ∈ Wb, ∃ p ∈ 𝒟.dom b, p ∈ W ∧ p ∈ 𝒟.dom a ∧ 𝒟.proj b hk p = ζ := fun ζ hζ => by
    obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    have h := (hb p hp).1 hζ
    exact ⟨p, hp, h, dom_iff_of_agree hW hba h hp, rfl⟩
  let e : OpenPartialHomeomorph (𝒟.glued a hk).S (𝒟.glued b hk).S :=
    { toFun := F
      invFun := G
      source := Wa
      target := Wb
      map_source' := fun ζ hζ => by
        obtain ⟨p, h1, h2, h3, rfl⟩ := rA ζ hζ
        rw [hF p h1 h2]; exact (hb p h3).2 h2
      map_target' := fun ζ hζ => by
        obtain ⟨p, h1, h2, h3, rfl⟩ := rB ζ hζ
        rw [hG p h1 h2]; exact (ha p h3).2 h2
      left_inv' := fun ζ hζ => by
        obtain ⟨p, h1, h2, h3, rfl⟩ := rA ζ hζ
        rw [hF p h1 h2, hG p h3 h2]
      right_inv' := fun ζ hζ => by
        obtain ⟨p, h1, h2, h3, rfl⟩ := rB ζ hζ
        rw [hG p h1 h2, hF p h3 h2]
      open_source := hWa.2
      open_target := hWb.2
      continuousOn_toFun := hFc
      continuousOn_invFun := hGc }
  refine nodalEuler_eq e hWa.1 hWb.1 fun ζ hζ => ?_
  constructor
  · intro h
    obtain ⟨z, h1, h2, rfl⟩ := (MultiDisks.mem_nodalPts_glued hk).1 h
    have h3 := (MultiDisks.nodal_mem_dom_iff (𝒟 := 𝒟) h1).2 h2
    have h4 := (ha z h3).1 hζ
    change F _ ∈ _
    rw [hF z h3 h4]
    exact (MultiDisks.mem_nodalPts_glued hk).2 ⟨z, h1, (hab z h1 h4).symm.trans h2, rfl⟩
  · intro h
    obtain ⟨p, h1, h2, h3, rfl⟩ := rA ζ hζ
    change F _ ∈ _ at h
    rw [hF p h1 h2] at h
    obtain ⟨z, h4, h5, h6⟩ := (MultiDisks.mem_nodalPts_glued hk).1 h
    have h7 : z = p := MultiDisks.eq_of_proj_eq hk (MultiDisks.mem_core_of_at h4 h5) h3 h6
    subst h7
    exact (MultiDisks.mem_nodalPts_glued hk).2 ⟨z, h4, (hab z h4 h2).trans h5, rfl⟩

/-- **The Euler characteristic of a part does not change under gluing.** Let `W ⊆ S` be open and closed, such that the two points of every glued nodal pair lie both in `W` or both in the complement, and let `W'` be the part of
the glued surface which belongs to `W`. Then the Euler characteristics of `W` and `W'` with the nodal points removed agree. -/
theorem nodalEuler_glued (hW : IsClopen W) (hWa : IsClopen Wa) (ha : ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ Wa ↔ p ∈ W)
    (hn : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → a.at' z ≠ 0 → (z ∈ W ↔ z' ∈ W)) : (𝒟.glued a hk).nodalEuler Wa = (NodedSurface.sigma Y).nodalEuler W := by
  classical
  -- the parameters at the nodal points of `W`
  obtain ⟨b, hb⟩ : ∃ b : MultiPar Y, ∀ z ∈ (NodedSurface.sigma Y).nodalPts, b.at' z = if z ∈ W then a.at' z else 0 := by
    refine MultiPar.exists_of_fun _ (fun z => ?_) fun z z' h => ?_
    · split_ifs with h
      · obtain ⟨c, z⟩ := z
        by_cases h1 : z ∈ General.nodalPts (Y c)
        · rw [show a.at' ⟨c, z⟩ = (a c).at' ⟨z, h1⟩ from a.at_mk ⟨z, h1⟩]; exact (a c).norm_lt _
        · rw [show a.at' ⟨c, z⟩ = 0 from dif_neg h1, norm_zero]; exact one_pos
      · rw [norm_zero]; exact one_pos
    · have h1 := a.at_eq_of_mem_nodes h
      by_cases h2 : a.at' z = 0
      · rw [← h1, h2]; simp
      · rw [← h1, if_congr (hn z z' h h2) rfl rfl]
  -- the parts of the surface glued with `b`
  have hloc : IsLocallyConstant fun p : (NodedSurface.sigma Y).S => p ∈ W := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_
    by_cases hp : p ∈ W
    · filter_upwards [hW.2.mem_nhds hp] with q hq using propext ⟨fun _ => hp, fun _ => hq⟩
    · filter_upwards [hW.compl.2.mem_nhds hp] with q hq using propext ⟨fun h => absurd h hq, fun h => absurd h hp⟩
  have hdesc : ∀ c : MultiPar Y, (∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → c.at' z ≠ 0 → (z ∈ W ↔ z' ∈ W)) →
      ∃ V : Set (𝒟.glued c hk).S, IsClopen V ∧ ∀ p ∈ 𝒟.dom c, 𝒟.proj c hk p ∈ V ↔ p ∈ W := fun c hc => by
    obtain ⟨g, h1, h2⟩ := MultiDisks.exists_descend (𝒟 := 𝒟) (a := c) hk hloc fun z z' h h0 => propext (hc z z' h h0)
    exact ⟨{ζ | g ζ}, h1.isClopen_fiber True |> (by simpa only [preimage, mem_singleton_iff, eq_iff_iff, iff_true] using ·), fun p hp => iff_of_eq (h2 p hp)⟩
  have hbn : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → b.at' z ≠ 0 → (z ∈ W ↔ z' ∈ W) := fun z z' h h0 => by
    rw [hb z ⟨_, h, Sym2.mem_mk_left _ _⟩] at h0
    have h1 : z ∈ W := by by_contra h1; exact h0 (if_neg h1)
    rw [if_pos h1] at h0
    exact hn z z' h h0
  have h0 : ∀ z : (NodedSurface.sigma Y).S, (0 : MultiPar Y).at' z = 0 := fun z => by
    unfold MultiPar.at'; split_ifs <;> rfl
  obtain ⟨Wb, b1, b2⟩ := hdesc b hbn
  obtain ⟨W0, c1, c2⟩ := hdesc 0 fun z z' _ h => absurd (h0 z) h
  have e1 : (𝒟.glued a hk).nodalEuler Wa = (𝒟.glued b hk).nodalEuler Wb := nodalEuler_of_agree hk hW hWa b1 ha b2 fun z h1 h2 => by rw [hb z h1, if_pos h2]
  have e2 : (𝒟.glued b hk).nodalEuler Wbᶜ = (𝒟.glued 0 hk).nodalEuler W0ᶜ := nodalEuler_of_agree hk hW.compl b1.compl c1.compl
    (fun p hp => not_congr (b2 p hp)) (fun p hp => not_congr (c2 p hp)) fun z h1 h2 => by rw [hb z h1, if_neg h2, h0]
  have e3 : ∀ V : Set (𝒟.glued 0 hk).S, IsClopen V → (NodedSurface.sigma Y).nodalEuler ((𝒟.proj 0 hk) ⁻¹' V) = (𝒟.glued 0 hk).nodalEuler V := fun V hV =>
    nodalEuler_iso (𝒟.gluedZeroIso hk) hV
  have hd : ∀ p : (NodedSurface.sigma Y).S, p ∈ 𝒟.dom 0 := fun p x hx => absurd rfl hx
  have e4 : (𝒟.proj 0 hk) ⁻¹' W0ᶜ = Wᶜ := by ext p; exact not_congr (c2 p (hd p))
  have e5 := e3 _ c1.compl
  rw [e4] at e5
  have e6 := nodalEuler_add_compl (𝒟.glued b hk) Wb
  rw [nodalEuler_glued_univ hk b, ← nodalEuler_add_compl _ W] at e6
  rw [e1]
  omega

end Glue

/-! ## 3. Stable components -/

/-- The component of `p` as a closed connected surface. -/
theorem compWeight_comp (X : NodedSurface) (p : X.S) : ∃ y : (X.comp p).S, (∀ z, z ∈ connectedComponent y) ∧ Nonempty (connectedComponent y ≃ₜ connectedComponent p) := by
  have hc : ConnectedSpace (X.compSet p) := isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := p))
  let y : X.compSet p := ⟨p, mem_connectedComponent⟩
  have hu : connectedComponent y = univ := PreconnectedSpace.connectedComponent_eq_univ _
  exact ⟨y, fun z => by change (show X.compSet p from z) ∈ connectedComponent y; rw [hu]; exact mem_univ _,
    ⟨(Homeomorph.setCongr hu).trans (Homeomorph.Set.univ (X.compSet p))⟩⟩

/-- **A component which is stable with the points of `P` has `1 ≤ 2g - 2 + #(P ∩ C)`.** -/
theorem one_le_of_not_isUnstableFor {X : NodedSurface} {P : Set X.S} (hP : P.Finite) {p : X.S} (h : ¬ X.IsUnstableFor P p) :
    1 ≤ - 2 * compWeight p + (P ∩ connectedComponent p).ncard := by
  obtain ⟨y, hy, ⟨e⟩⟩ := compWeight_comp X p
  have hl : LocallyPathConnectedSpace (X.comp p).S := ChartedSpace.locallyPathConnectedSpace E2 (X.comp p).S
  have h1 : compWeight y = compWeight p := compWeight_eq e
  have h2 : compWeight y = 1 - (NodalSurface.genusOf (connectedComponent y) (compBase (X.comp p) y) : ℤ) := rfl
  have hs : (X.comp p).special = ∅ := by
    ext z
    simp only [mem_empty_iff_false, iff_false]
    rintro (⟨i, -⟩ | ⟨_, h, -⟩)
    exacts [i.elim0, h]
  by_cases h0 : NodalSurface.genusOf (connectedComponent y) (compBase (X.comp p) y) = 0
  · have h3 : SimplyConnectedSpace (connectedComponent y) := simplyConnected_of_genusOf_eq_zero (X := X.comp p) h0
    have h4 : SimplyConnectedSpace (connectedComponent p) := e.symm.toHomotopyEquiv.simplyConnectedSpace
    have h5 : ¬ (P ∩ connectedComponent p).ncard ≤ 2 := fun h5 => h (Or.inl ⟨h4, h5⟩)
    rw [← h1, h2, h0]; push_cast; omega
  · rcases (P ∩ connectedComponent p).eq_empty_or_nonempty with he | hne
    · have h3 : ¬ (X.comp p).IsUnstableComponent y := by
        rintro (⟨h3, -⟩ | ⟨h3, -⟩)
        · exact h (Or.inl ⟨e.symm.toHomotopyEquiv.simplyConnectedSpace, by rw [he, ncard_empty]; omega⟩)
        · exact h (Or.inr ⟨loops_comm e h3, he⟩)
      have h4 := one_le_stabilityNumber (X := X.comp p) h3
      rw [stabilityNumber, hs, empty_inter, ncard_empty] at h4
      rw [he, ncard_empty, ← h1, h2]; push_cast at h4 ⊢; omega
    · have h3 := (ncard_pos (hP.subset inter_subset_left)).2 hne
      rw [← h1, h2]; omega

/-- For a sphere with two points, `2g - 2 + 2 = 0`. -/
theorem compWeight_of_simplyConnected {X : NodedSurface} {p : X.S} (h : SimplyConnectedSpace (connectedComponent p)) : compWeight p = 1 := by
  have h1 : Subsingleton (FundamentalGroup (connectedComponent p) ⟨p, mem_connectedComponent⟩) := inferInstance
  have h2 : Subsingleton (Additive (Abelianization (FundamentalGroup (connectedComponent p) ⟨p, mem_connectedComponent⟩))) :=
    (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup (connectedComponent p) ⟨p, mem_connectedComponent⟩))).subsingleton
  rw [compWeight, NodalSurface.genusOf, Module.finrank_zero_of_subsingleton]
  norm_num

end NodedSurface

end SFT

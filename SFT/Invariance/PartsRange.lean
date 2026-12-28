import SFT.Invariance.PartsVisiblyNear
import SFT.Invariance.MarkedPartKeys
import SFT.Perturbation.DecompositionForms
import SFT.Perturbation.PieceLimitsTrivial

/-!
# The parts of the buildings near `p` are the points over parts of `p`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3.

`partsVisiblyNear` says for finitely many given points `s` of the surface at the centre whether `[s]` lies in the part `S` of `Ψ(x)`. One point on every component determines `S`.

* `exists_finite_meets`: a finite set off a given finite set, which meets every component.
* **`partsVisiblyNear_range`**: every part `S` with one floor of `Ψ(x)`, `x` near the centre, is the set of the points `[y]`, `y` over a part `P` of the cover, and it is visibly near this `P`.
* `isMarked_y_of_range`: if `Ψ(x)` has one floor and a marked sphere and `S` contains the marked points of the sphere, then `P.y` has a marked sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure SFT.Perturbation

/-- **A finite set off a finite set `Z` which meets every component.** -/
theorem exists_finite_meets (X : NodedSurface) {Z : Set X.S} (hZ : Z.Finite) : ∃ F : Set X.S, F.Finite ∧ (∀ s ∈ F, s ∉ Z) ∧ ∀ y, ∃ s ∈ F, s ∈ connectedComponent y := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have h1 : ∀ c : ConnectedComponents X.S, ∃ s, s ∉ Z ∧ ConnectedComponents.mk s = c := fun c => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    have := neBot_nhdsNE_surface (X := X) y
    have h2 : (connectedComponent y).Infinite := infinite_of_mem_nhds y (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
    obtain ⟨s, h3, h4⟩ := h2.exists_notMem_finite hZ
    exact ⟨s, h4, ConnectedComponents.coe_eq_coe'.2 h3⟩
  choose s h2 h3 using h1
  refine ⟨range s, finite_range s, by rintro _ ⟨c, rfl⟩; exact h2 c, fun y => ⟨s (ConnectedComponents.mk y), ⟨_, rfl⟩, ConnectedComponents.coe_eq_coe'.1 (h3 _)⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q] {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ}

/-- **All parts of the buildings near `p` are the points over parts of `p`**, and visibly near them. As `partsVisiblyNear`; the part `S` is the set of all `[y]` for `y` in the domain over `P`. -/
theorem partsVisiblyNear_range {Φ : Building.Iso p (X.glued X.center X.center_mem)} (hcyl : p.CylHolomorphic) {a : BClass H} (𝒞 : PartCover Φ a) (ℓ : ℝ) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ∀ (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m),
      ∃ i, ((X.glued x hx).data.sphereMark ⊆ S → p.data.sphereMark ⊆ (𝒞.P i).W) ∧ (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x y ∈ S ↔ y ∈ partSet Φ (𝒞.P i)) ∧ S = X.pr x '' (partSet Φ (𝒞.P i) ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) ∧ (𝒞.partChart i).VisiblyNear hx hS ℓ ∧
        ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).data.partInv univ = (𝒞.P i).y.data.partInv univ := by
  have hZ : (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts).Finite := X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  obtain ⟨F, hF, hF', hF2⟩ := exists_finite_meets (NodedSurface.sigma X.Y) hZ
  have hdom : ∀ s ∈ F, ∀ᶠ x in 𝓝 X.center, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) := fun s hs => by
    obtain ⟨V, -, -, h1, h2⟩ := eventually_link (hF' s hs) univ_mem
    exact h2.mono fun x h => h.1 h1
  filter_upwards [partsVisiblyNear hcyl 𝒞 ℓ hF hF', (eventually_all_finite hF).2 hdom] with x h1 h3 hx S m hS
  obtain ⟨i, a1, a2, a3, a4⟩ := h1 hx S m hS
  obtain ⟨A, hA, hA'⟩ := exists_clopen_lift (X.𝓕.agrees_parO x) hS.clopen
  have h4 : A = partSet Φ (𝒞.P i) := by
    ext y
    obtain ⟨s, hs, hsy⟩ := hF2 y
    have b1 : ∀ {B : Set (NodedSurface.sigma X.Y).S}, IsClopen B → (y ∈ B ↔ s ∈ B) := fun hB => ⟨fun h => hB.connectedComponent_subset h hsy, fun h => hB.connectedComponent_subset h (connectedComponent_eq hsy ▸ mem_connectedComponent)⟩
    exact (b1 hA).trans (((hA' s (h3 s hs)).symm.trans (a2 s hs)).trans (b1 (isRange_partSet Φ (𝒞.P i)).clopen).symm)
  refine ⟨i, a1, fun y hy => h4 ▸ hA' y hy, ?_, a3, a4⟩
  rw [← h4]
  ext ζ
  constructor
  · intro hζ
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep (X.𝓕.agrees_parO x) ζ
    exact ⟨y, ⟨(hA' y hy).1 hζ, hy⟩, rfl⟩
  · rintro ⟨y, ⟨b1, b2⟩, rfl⟩
    exact (hA' y b2).2 b1

/-- **A part of `p` which contains the marked points of the sphere and lies under a part of a building with a marked sphere and one floor has a marked sphere.** Let `Ψ(x)` have one floor, a marked sphere, and components with the areas of the components at the centre. If the points over `P` are an open and closed subset `S` of `Ψ(x)`, then `P.y` has a marked sphere: a connected piece of `P.y` of trivial cylinders only would give a trivial cylinder in `Ψ(x)`. -/
theorem isMarked_y_of_range {Φ : Building.Iso p (X.glued X.center X.center_mem)} (hp : p.IsMarked) {x : X.Sp 0} (hx : x ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO x) H X.B.u (X.glued x hx).data.u) (h : (X.glued x hx).IsMarked) (ht : (X.glued x hx).data.top = 0)
    (P : PartData p) (hP : p.data.sphereMark ⊆ P.W) {S : Set (X.glued x hx).dom.S} (hS : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x y ∈ S ↔ y ∈ partSet Φ P) : P.y.IsMarked := by
  have hk := X.𝓕.agrees_parO x
  refine P.isMarked_y hp hP fun A hA hAc hAne hAn => ?_
  by_contra hn
  push Not at hn
  have hAc' : IsClopen ((readIso Φ).φ.φ ⁻¹' A) := hAc.preimage (readIso Φ).φ.φ.continuous
  have hnode : ∀ z z', s(z, z') ∈ (NodedSurface.sigma X.Y).nodes → (gluePar x.1).at' z ≠ 0 → z ∈ (readIso Φ).φ.φ ⁻¹' A → z' ∈ (readIso Φ).φ.φ ⁻¹' A := fun z z' hz h0 h1 =>
    hAn _ _ (((readIso Φ).φ.mem_nodes_iff _ _).2 hz) h1 ((mem_iff_of_glued_node hk (isRange_partSet Φ P).clopen hS hz h0).1 (hA h1))
  obtain ⟨V, hV, hVA⟩ := exists_clopen_image hk hAc' hnode
  have hVt := (trivial_iff_glued hk (X.glued x hx).isBuilding ha hAc' hV hVA).2 fun y hy => (Building.isTrivialCyl_iso (readIso Φ) y).1 (hn _ hy)
  obtain ⟨z, hz⟩ := hAne
  obtain ⟨y, rfl⟩ : ∃ y', (readIso Φ).φ.φ y' = z := (readIso Φ).φ.φ.surjective _
  obtain ⟨q, hq, hqV⟩ := exists_mem_dom (𝒟 := X.𝓕.𝔅.𝒟) (gluePar x.1) y
  exact h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht _ (hVt _ ((hVA q hq).2 ((hqV _ hAc').2 hz)))

end SFT

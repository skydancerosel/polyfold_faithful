import SFT.Building.CanonicalIso
import SFT.Building.TransitionFloors

/-!
# The transition between two charts: the isomorphisms of the glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; blueprint for the stable buildings, 12.1.

* **`exists_iso_of_rel`**: an isomorphism of the domains of two glued buildings, over two different buildings, is an isomorphism of the glued buildings if it preserves the floors and the free
  punctures and marked points, if the values correspond up to a constant on each floor, and if the angles at the unglued interfaces correspond.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Glued

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ}
  {𝔅 : BuildingDisks B} {𝔅' : BuildingDisks B'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c))

/-- **An isomorphism of the glued surfaces is an isomorphism of the glued buildings**, for two buildings `B`, `B'` with their discs, loops and embeddings: it maps the free punctures and marked points
to those of the other building, it preserves the floors, the values correspond by the change `Θ` of the embeddings and a shift on each floor, and at every unglued interface the angles correspond. -/
theorem exists_iso_of_rel {x : (GSp δ hB N) 0} {x' : (GSp δ hB' N') 0} (hx : x ∈ glueDom hB) (hx' : x' ∈ glueDom hB')
    (φ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).Iso (MultiDisks.glued 𝔅'.𝒟 (gluePar x') hk'))
    (hneg : φ.φ '' (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' B.neg) = MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' '' B'.neg)
    (hmark : φ.φ '' (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' B.mark) = MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' '' B'.mark)
    (hpos : φ.φ '' (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' B.pos) = MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' '' B'.pos)
    (hfloor : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), ∀ y' ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y' →
      floorIndex x'.1 (B'.floor y') = floorIndex x.1 (B.floor y))
    (hΘ : ∀ q, Θ (L.emb q) = L'.emb q) (s : ℕ → ℝ)
    (hval : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), ∀ y' ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y' → y ∉ B.punct → y' ∉ B'.punct →
      glueMap β' 𝔅' L' hk' x' (MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y') =
        ((glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).1 + s (floorIndex x.1 (B.floor y)), Θ (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2))
    (hv : ∀ ζ ∉ (glueBuilding β 𝔅 L hk x).punct, (glueMap β 𝔅 L hk x ζ).2 ∈ range L.emb)
    (hang : ∀ y₁ y₂, B'.IsIface y₁ y₂ → (gluePar x').at' y₁ = 0 → ∃ z₁ z₂, B.IsIface z₁ z₂ ∧ (gluePar x).at' z₁ = 0 ∧
      φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk z₁) = MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y₁ ∧ φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk z₂) = MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y₂ ∧
      ∀ u u' w w' : E2, φ.D (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk z₁) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk z₁ u) = MultiDisks.D 𝔅'.𝒟 (gluePar x') hk' y₁ w →
        φ.D (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk z₂) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk z₂ u') = MultiDisks.D 𝔅'.𝒟 (gluePar x') hk' y₂ w' →
        ((u, u') ∈ angleOf δ 𝔅 hB x.2.2 z₁ z₂ ↔ (w, w') ∈ angleOf δ 𝔅' hB' x'.2.2 y₁ y₂))
    (hb : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ) (hb' : (glueBuilding β' 𝔅' L' hk' x').IsBuilding 3 (δ.δ 0).δ) :
    ∃ Ψ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb'⟩, Ψ.φ = φ := by
  have hfl : ∀ ζ, (glueBuilding β' 𝔅' L' hk' x').floor (φ.φ ζ) = (glueBuilding β 𝔅 L hk x).floor ζ := fun ζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
    obtain ⟨y', hy', h⟩ := MultiDisks.exists_rep hk' (φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y))
    rw [← h, glueBuilding_floor hk' hx' hy', glueBuilding_floor hk hx hy]
    exact hfloor y hy y' hy' h.symm
  have hif : ∀ ζ ζ', (glueBuilding β' 𝔅' L' hk' x').IsIface (φ.φ ζ) (φ.φ ζ') ↔ (glueBuilding β 𝔅 L hk x).IsIface ζ ζ' := fun ζ ζ' => by
    refine and_congr ⟨fun h => ?_, fun h => φ.nodes ▸ ⟨_, h, rfl⟩⟩ (by rw [hfl, hfl])
    rw [← φ.nodes] at h
    obtain ⟨e, he, h1⟩ := h
    rwa [← Sym2.map.injective φ.φ.injective (h1.trans (Sym2.map_mk _ _ _).symm)]
  have hpu : ∀ ζ, φ.φ ζ ∈ (glueBuilding β' 𝔅' L' hk' x').punct → ζ ∈ (glueBuilding β 𝔅 L hk x).punct := fun ζ h => by
    have k1 : ∀ A A', φ.φ '' A = A' → φ.φ ζ ∈ A' → ζ ∈ A := fun A A' h1 h2 => by
      obtain ⟨z, hz, h3⟩ := h1.symm.subset h2
      exact φ.φ.injective h3 ▸ hz
    rcases h with (h | ⟨ζ', h⟩) | (h | ⟨ζ', h⟩)
    · exact .inl (.inl (k1 _ _ hpos h))
    · obtain ⟨ζ', rfl⟩ := φ.φ.surjective ζ'
      exact .inl (.inr ⟨ζ', (hif _ _).1 h⟩)
    · exact .inr (.inl (k1 _ _ hneg h))
    · obtain ⟨ζ', rfl⟩ := φ.φ.surjective ζ'
      exact .inr (.inr ⟨ζ', (hif _ _).1 h⟩)
  have hvals : ∀ ζ ∉ (glueBuilding β 𝔅 L hk x).punct, glueMap β' 𝔅' L' hk' x' (φ.φ ζ) = ((glueMap β 𝔅 L hk x ζ).1 + s ((glueBuilding β 𝔅 L hk x).floor ζ), Θ (glueMap β 𝔅 L hk x ζ).2) := fun ζ hζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
    obtain ⟨y', hy', h⟩ := MultiDisks.exists_rep hk' (φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y))
    rw [← h, glueBuilding_floor hk hx hy]
    exact hval y hy y' hy' h.symm (fun hp => hζ ((glueBuilding_mem_punct hx hy).2 hp)) fun hp => hζ (hpu _ (h ▸ (glueBuilding_mem_punct hx' hy').2 hp))
  have surj : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), ∀ y' ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), ∀ w : E2, ∃ u : E2,
      φ.D (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y u) = MultiDisks.D 𝔅'.𝒟 (gluePar x') hk' y' w := fun y hy y' hy' w => by
    obtain ⟨u, hu⟩ := (MultiDisks.D_bijective hk hy).2 (φ.symm.D (φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)) (MultiDisks.D 𝔅'.𝒟 (gluePar x') hk' y' w))
    exact ⟨u, by rw [hu]; exact φ.D_apply_symm _ _⟩
  have surj' : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), ∀ y' ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), ∀ u : E2, ∃ w : E2,
      φ.D (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y u) = MultiDisks.D 𝔅'.𝒟 (gluePar x') hk' y' w := fun y hy y' hy' u => by
    obtain ⟨w, hw⟩ := (MultiDisks.D_bijective hk' hy').2 (φ.D (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y u))
    exact ⟨w, hw.symm⟩
  refine ⟨⟨φ, hneg, hmark, hpos, hfl, fun ζ ζ' => ?_, fun ζ hζ => ?_, s, fun ζ hζ => congrArg Prod.fst (hvals ζ hζ)⟩, rfl⟩
  · ext w
    constructor
    · rintro ⟨y₁, y₂, h1, h2, h3, h4, ⟨w₀, h5, rfl⟩⟩
      obtain ⟨m, m'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅'.𝒟) h1.1 h2
      obtain ⟨z₁, z₂, a1, a2, a3, a4, a5⟩ := hang y₁ y₂ h1 h2
      obtain ⟨l, l'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅.𝒟) a1.1 a2
      obtain rfl : MultiDisks.proj 𝔅.𝒟 (gluePar x) hk z₁ = ζ := φ.φ.injective (a3.trans h3)
      obtain rfl : MultiDisks.proj 𝔅.𝒟 (gluePar x) hk z₂ = ζ' := φ.φ.injective (a4.trans h4)
      obtain ⟨u, hu⟩ := surj z₁ (MultiDisks.core_subset_dom l) y₁ (MultiDisks.core_subset_dom m) w₀.1
      obtain ⟨u', hu'⟩ := surj z₂ (MultiDisks.core_subset_dom l') y₂ (MultiDisks.core_subset_dom m') w₀.2
      exact ⟨_, ⟨z₁, z₂, a1, a2, rfl, rfl, ⟨(u, u'), (a5 u u' w₀.1 w₀.2 hu hu').2 h5, rfl⟩⟩, Prod.ext hu hu'⟩
    · rintro ⟨_, ⟨z₁, z₂, h1, h2, rfl, rfl, ⟨w₀, h5, rfl⟩⟩, rfl⟩
      obtain ⟨l, l'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅.𝒟) h1.1 h2
      have h6 : (glueBuilding β 𝔅 L hk x).IsIface (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk z₁) (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk z₂) :=
        ((isShape_withAngles 𝔅 x.2.2).glue_isIface hk (admissible_withAngles hx)).2 ⟨z₁, z₂, h1, h2, rfl, rfl⟩
      have h7 : (glueBuilding β' 𝔅' L' hk' x').IsIface (φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk z₁)) (φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk z₂)) :=
        ⟨φ.nodes ▸ ⟨_, h6.1, rfl⟩, by rw [hfl, hfl]; exact h6.2⟩
      obtain ⟨y₁, y₂, b1, b2, b3, b4⟩ := ((isShape_withAngles 𝔅' x'.2.2).glue_isIface hk' (admissible_withAngles hx')).1 h7
      obtain ⟨m, m'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅'.𝒟) b1.1 b2
      obtain ⟨z₁', z₂', a1, a2, a3, a4, a5⟩ := hang y₁ y₂ b1 b2
      obtain ⟨l₁, l₁'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅.𝒟) a1.1 a2
      obtain rfl : z₁' = z₁ := MultiDisks.eq_of_proj_eq hk l₁ (MultiDisks.core_subset_dom l) (φ.φ.injective (a3.trans b3))
      obtain rfl : z₂' = z₂ := MultiDisks.eq_of_proj_eq hk l₁' (MultiDisks.core_subset_dom l') (φ.φ.injective (a4.trans b4))
      obtain ⟨w, hw⟩ := surj' z₁' (MultiDisks.core_subset_dom l) y₁ (MultiDisks.core_subset_dom m) w₀.1
      obtain ⟨w', hw'⟩ := surj' z₂' (MultiDisks.core_subset_dom l') y₂ (MultiDisks.core_subset_dom m') w₀.2
      exact ⟨y₁, y₂, b1, b2, b3, b4, ⟨(w, w'), (a5 _ _ _ _ hw hw').1 h5, Prod.ext hw.symm hw'.symm⟩⟩
  · refine glueQ_eq hk' ((congrArg Prod.snd (hvals ζ hζ)).trans ?_)
    rw [← hΘ]
    exact congrArg Θ (emb_glueQ hk (hv ζ hζ)).symm

end Glued

end SFT

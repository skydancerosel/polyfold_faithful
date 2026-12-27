import SFT.Perturbation.VisibleLimitsExtend
import SFT.Building.FiltrationSlab
import SFT.Building.DropCylinderCentre
import SFT.Building.StraightenSplitPieces

/-!
# Visible limits, 5: the limit is a bijection

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

The embedding of the domain of `B` into the domain of `B'` need not be surjective without a condition: energy could be lost in the ends of `B`. If the numbers of `B` and `B'` are the same, then nothing is lost: the part of `B'` which is not in the image has area `0` and
`-χ + #(marked points) = 0`, hence consists of trivial cylinders. Since every floor of `B'` contains another component, the floors of `B` and `B'` correspond. Then there are no trivial cylinders outside of the image, by induction over the floors: the number of the negative punctures on a
floor is the number of the positive punctures on the floor below.

* `isEmb_of_pieces`: an embedding of disjoint unions from embeddings of the pieces.
* `RegEmb`: embeddings which respect the maps off the nodes and punctures; `RegEmb.punct_iff`, `RegEmb.sign`, `RegEmb.values`.
* **`RegEmb.surjective`**: if the numbers are the same, then the embedding is surjective and the floors correspond.
* **`VisSeq.exists_regEmb`**: the limit of the maps of a `VisSeq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

open NodedSurface

/-- **Embeddings of the pieces with images in different pieces give an embedding** of the disjoint unions. -/
theorem isEmb_of_pieces {I I' J : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0} (p : J ≃ I) (p' : J ≃ I') {e : ∀ j, (X (p j)).S → (X' (p' j)).S} (he : ∀ j, IsHolEmb (X (p j)) (X' (p' j)) (e j)) :
    ∃ F : (NodedSurface.sigma X).S → (NodedSurface.sigma X').S, NodedSurface.IsEmb (X := NodedSurface.sigma X') (Y := NodedSurface.sigma X) F ∧ ∀ j q, F (inc X (p j) q) = inc X' (p' j) (e j q) := by
  classical
  have hs : ∀ z : (NodedSurface.sigma X).S, ∃ j, ∃ q : (X (p j)).S, z = inc X (p j) q := fun z => by
    obtain ⟨c, q⟩ := z
    obtain ⟨j, rfl⟩ := p.surjective c
    exact ⟨j, q, rfl⟩
  have hex : ∀ z : (NodedSurface.sigma X).S, ∃ z' : (NodedSurface.sigma X').S, ∀ j q, z = inc X (p j) q → z' = inc X' (p' j) (e j q) := fun z => by
    obtain ⟨j, q, rfl⟩ := hs z
    refine ⟨inc X' (p' j) (e j q), fun j' q' h => ?_⟩
    obtain rfl : j = j' := p.injective (congrArg Sigma.fst h)
    rw [inc_injective X _ h]
  choose F hF using hex
  have hF' : ∀ j q, F (inc X (p j) q) = inc X' (p' j) (e j q) := fun j q => hF _ j q rfl
  have hK : ∀ j, NodedSurface.IsEmb (X := NodedSurface.sigma X') (Y := ofNodal (X (p j))) fun q => inc X' (p' j) (e j q) := fun j => (isEmb_sigmaMk (Z := X') (p' j)).comp (isEmb_of_isHolEmb (he j))
  have hI : ∀ j, NodedSurface.IsEmb (X := NodedSurface.sigma X) (Y := ofNodal (X (p j))) (inc X (p j)) := fun j => isEmb_sigmaMk (Z := X) (p j)
  have hinj : Injective F := fun z z' h => by
    obtain ⟨j, q, rfl⟩ := hs z
    obtain ⟨j', q', rfl⟩ := hs z'
    rw [hF', hF'] at h
    obtain rfl : j = j' := p'.injective (congrArg Sigma.fst h)
    rw [(hK j).injective h]
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ F := fun z => by
    obtain ⟨j, q, rfl⟩ := hs z
    refine (contMDiffAt_sigma_iff (M := fun c => (X c).S) (i := p j)).2 ?_
    exact ((hK j).smooth q).congr_of_eventuallyEq (Eventually.of_forall fun q => hF' j q)
  have hop : IsOpenMap F := isOpenMap_iff_nhds_le.2 fun z => by
    obtain ⟨j, q, rfl⟩ := hs z
    have h1 := (hK j).emb.map_nhds_eq q
    have h2 := (hI j).emb.map_nhds_eq q
    rw [hF']
    refine h1.symm.le.trans ?_
    refine le_trans ?_ (map_mono h2.le)
    exact ((Filter.map_congr (Eventually.of_forall fun q => (hF' j q).symm)).trans Filter.map_map.symm).le
  refine ⟨F, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hsm.continuous hinj hop, hsm, fun z => ?_, fun z v => ?_⟩, hF'⟩
  · have : Nonempty (NodedSurface.sigma X).S := ⟨z⟩
    refine ⟨invFun F, leftInverse_invFun hinj, ?_⟩
    obtain ⟨j, q, rfl⟩ := hs z
    obtain ⟨g, hg, hg'⟩ := (hK j).inv q
    rw [hF']
    have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => inc X (p j) (g x)) (inc X' (p' j) (e j q)) := ContMDiffAt.comp (g := inc X (p j)) _ ((hI j).smooth _) hg'
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(hK j).emb.isOpen_range.mem_nhds ⟨q, rfl⟩] with x hx
    obtain ⟨x, rfl⟩ := hx
    exact ((congrArg (invFun F) (hF' j x).symm).trans (leftInverse_invFun hinj _)).trans (congrArg (inc X (p j)) (hg x).symm)
  · obtain ⟨j, q, rfl⟩ := hs z
    obtain ⟨w, rfl⟩ := (hI j).tm_surjective q v
    have h1 : ∀ w, tm (ofNodal (X (p j))) (NodedSurface.sigma X') (fun q => inc X' (p' j) (e j q)) q w = tm (NodedSurface.sigma X) (NodedSurface.sigma X') F (inc X (p j) q) (tm (ofNodal (X (p j))) (NodedSurface.sigma X) (inc X (p j)) q w) := fun w => by
      have := mfderiv_comp q (hsm.mdifferentiable (by simp) (inc X (p j) q)) ((hI j).mdiff q)
      rw [show F ∘ inc X (p j) = fun q => inc X' (p' j) (e j q) from funext fun q => hF' j q] at this
      exact congrArg (fun L : E2 →L[ℝ] E2 => L w) this
    refine (congrArg (tm (NodedSurface.sigma X) (NodedSurface.sigma X') F (inc X (p j) q)) ((hI j).holo q w).symm).trans ((h1 _).symm.trans (((hK j).holo q w).trans ?_))
    rw [hF']; exact congrArg _ (h1 w)

/-! ## 2. Embeddings which respect the maps -/

open BuildingData

variable {X X' : NodedSurface} {B : BuildingData H X} {B' : BuildingData H X'} {κ : ℕ} {δ : OrbitsStar H → ℝ}

/-- **An embedding `F` of the domain of `B` into the domain of `B'`** which maps the points which are neither nodes nor punctures to such points and the other points to other points, such that `F` respects the maps at these points: the floor `e` is mapped into the floor `ν(e)`, with the shift
`d(e)`. -/
structure RegEmb (B : BuildingData H X) (B' : BuildingData H X') (F : X.S → X'.S) (ν : ℕ → ℕ) (d : ℕ → ℝ) : Prop where
  emb : NodedSurface.IsEmb (X := X') (Y := X) F
  reg : ∀ z, (F z ∉ X'.nodalPts ∧ F z ∉ B'.punct) ↔ (z ∉ X.nodalPts ∧ z ∉ B.punct)
  le : ∀ e ≤ B.top, ν e ≤ B'.top
  mono : ∀ e f, e < f → f ≤ B.top → ν e < ν f
  floor' : ∀ z, z ∉ X.nodalPts → z ∉ B.punct → B'.floor (F z) = ν (B.floor z)
  a' : ∀ z, z ∉ X.nodalPts → z ∉ B.punct → B'.a (F z) = B.a z + d (B.floor z)
  u' : ∀ z, z ∉ X.nodalPts → z ∉ B.punct → B'.u (F z) = B.u z
  mark' : ∀ z, z ∉ X.nodalPts → z ∉ B.punct → (F z ∈ B'.mark ↔ z ∈ B.mark)

/-- The identity. -/
theorem RegEmb.refl (B : BuildingData H X) : RegEmb B B id id 0 :=
  ⟨NodedSurface.isEmb_iso (NodedSurface.Iso.refl X), fun _ => Iff.rfl, fun _ h => h, fun _ _ h _ => h, fun _ _ _ => rfl, fun _ _ _ => (add_zero _).symm, fun _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩

namespace RegEmb

variable {F : X.S → X'.S} {ν : ℕ → ℕ} {d : ℕ → ℝ} (h : RegEmb B B' F ν d) (hB : B.IsBuilding κ δ) (hB' : B'.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o)
include h hB hB'

theorem punctured (z : X.S) : Tendsto F (𝓝[≠] z) (𝓝[≠] (F z)) :=
  h.emb.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun _ hy h' => hy (h.emb.injective h')

omit h hB hB' in
theorem _root_.SFT.NodedSurface.neBot_ne (X : NodedSurface) (z : X.S) : (𝓝[≠] z).NeBot := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart z
  by_contra hne
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (U := ∅) (by rw [not_neBot.1 hne]; exact mem_bot)
  exact (hs (s, 0) le_rfl).2

theorem floor (z : X.S) : B'.floor (F z) = ν (B.floor z) := by
  have := X.neBot_ne z
  obtain ⟨y, h1, h2⟩ := (Filter.Eventually.and (hB.eventually_punct z) ((h.punctured hB hB' z).eventually (hB'.eventually_punct (F z)))).exists
  rw [← h2.2.2, h.floor' y h1.2.1 h1.1, h1.2.2]

variable [T2Space Q]
include hκ hδ

theorem punct_iff (z : X.S) : F z ∈ B'.punct ↔ z ∈ B.punct := by
  have := X.neBot_ne z
  constructor
  · intro h1
    by_contra h2
    obtain ⟨ε, hε⟩ := B'.exists_isSign h1
    have h3 := (hB'.tendsto_sign hκ hδ hε).comp (h.punctured hB hB' z)
    refine not_tendsto_atTop_of_tendsto_nhds ((((hB.continuousAt h2).1.tendsto.mono_left nhdsWithin_le_nhds).add_const (d (B.floor z))).const_mul ε) (h3.congr' ?_)
    filter_upwards [hB.eventually_punct z] with y hy
    simp only [comp_apply]
    rw [h.a' y hy.2.1 hy.1, hy.2.2]
  · intro h1
    by_contra h2
    obtain ⟨ε, hε⟩ := B.exists_isSign h1
    have h3 := (hB.tendsto_sign hκ hδ hε).atTop_add (tendsto_const_nhds (x := ε * d (B.floor z)))
    refine not_tendsto_atTop_of_tendsto_nhds (((hB'.continuousAt h2).1.tendsto.comp ((h.punctured hB hB' z).mono_right nhdsWithin_le_nhds)).const_mul ε) (h3.congr' ?_)
    filter_upwards [hB.eventually_punct z] with y hy
    simp only [comp_apply]
    rw [h.a' y hy.2.1 hy.1, hy.2.2]; ring

theorem sign {z : X.S} {ε : ℝ} (hz : B.IsSign z ε) : B'.IsSign (F z) ε := by
  have := X.neBot_ne z
  obtain ⟨ε', hε'⟩ := B'.exists_isSign ((h.punct_iff hB hB' hκ hδ z).2 hz.mem)
  have h1 := (hB.tendsto_sign hκ hδ hz).atTop_add (tendsto_const_nhds (x := ε * d (B.floor z)))
  have h2 := ((hB'.tendsto_sign hκ hδ hε').comp (h.punctured hB hB' z)).congr' (f₂ := fun y => ε' * (B.a y + d (B.floor z))) (by
    filter_upwards [hB.eventually_punct z] with y hy
    simp only [comp_apply]
    rw [h.a' y hy.2.1 hy.1, hy.2.2])
  have h3 : ε = ε' := by
    have hε := hz; have hε'' := hε'
    rcases hz with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hε' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · exact (not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds (x := (0 : ℝ))) ((h1.atTop_add_atTop h2).congr fun y => by ring)).elim
    · exact (not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds (x := (0 : ℝ))) ((h1.atTop_add_atTop h2).congr fun y => by ring)).elim
    · rfl
  exact h3 ▸ hε'

theorem posAll_iff (z : X.S) : F z ∈ B'.posAll ↔ z ∈ B.posAll := by
  constructor
  · intro h1
    rcases (h.punct_iff hB hB' hκ hδ z).1 (Or.inl h1) with h2 | h2
    · exact h2
    · rcases h.sign hB hB' hκ hδ (Or.inr ⟨h2, rfl⟩) with ⟨-, h3⟩ | ⟨h3, -⟩
      · norm_num at h3
      · exact absurd h3 (disjoint_left.1 hB'.disjoint_punct h1)
  · intro h1
    rcases h.sign hB hB' hκ hδ (Or.inl ⟨h1, rfl⟩) with ⟨h3, -⟩ | ⟨-, h3⟩
    · exact h3
    · norm_num at h3

theorem negAll_iff (z : X.S) : F z ∈ B'.negAll ↔ z ∈ B.negAll := by
  constructor
  · intro h1
    rcases (h.punct_iff hB hB' hκ hδ z).1 (Or.inr h1) with h2 | h2
    · exact absurd h1 (disjoint_left.1 hB'.disjoint_punct ((h.posAll_iff hB hB' hκ hδ z).2 h2))
    · exact h2
  · intro h1
    rcases h.sign hB hB' hκ hδ (Or.inr ⟨h1, rfl⟩) with ⟨-, h3⟩ | ⟨h3, -⟩
    · norm_num at h3
    · exact h3

/-- **The values at the nodes.** -/
theorem values {z : X.S} (hz : z ∉ B.punct) : B'.u (F z) = B.u z ∧ B'.a (F z) = B.a z + d (B.floor z) := by
  have := X.neBot_ne z
  have h1 := hB'.continuousAt (mt (h.punct_iff hB hB' hκ hδ z).1 hz)
  have h2 := hB.continuousAt hz
  have h3 := (h.punctured hB hB' z).mono_right nhdsWithin_le_nhds
  constructor
  · refine tendsto_nhds_unique (h1.2.tendsto.comp h3) ((h2.2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hB.eventually_punct z] with y hy using (h.u' y hy.2.1 hy.1).symm
  · refine tendsto_nhds_unique (h1.1.tendsto.comp h3) (((h2.1.tendsto.mono_left nhdsWithin_le_nhds).add_const _).congr' ?_)
    filter_upwards [hB.eventually_punct z] with y hy
    simp only [comp_apply]
    rw [h.a' y hy.2.1 hy.1, hy.2.2]

omit hκ hδ [T2Space Q] in
theorem mark_iff (z : X.S) : F z ∈ B'.mark ↔ z ∈ B.mark := by
  by_cases hz : z ∉ X.nodalPts ∧ z ∉ B.punct
  · exact h.mark' z hz.1 hz.2
  · refine iff_of_false (fun h1 => ?_) fun h1 => hz ⟨fun h2 => disjoint_left.1 hB.free_nodal (Or.inl (Or.inr h1)) h2, disjoint_left.1 hB.disjoint_mark_punct h1⟩
    exact hz ((h.reg z).1 ⟨fun h2 => disjoint_left.1 hB'.free_nodal (Or.inl (Or.inr h1)) h2, disjoint_left.1 hB'.disjoint_mark_punct h1⟩)

/-! ## 3. Nothing is lost -/

section Count

variable [CompactSpace Q]

/-- The numbers of the image are those of `B`. -/
theorem partInv_range : B'.partInv (range F) = B.partInv univ := by
  have hW : IsClopen (range F) := h.emb.isClopen_range
  have hpre : F ⁻¹' range F = univ := preimage_range F
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · -- the area
    have h1 : BuildingData.IsBuilding { B with a := B.a, u := fun z => B'.u (F z) } κ δ := hB.congr_punct (fun o => (hδ o).le) 0 (fun z _ => (add_zero _).symm) fun z hz => (h.values hB hB' hκ hδ hz).1
    have h2 := h.emb.surfaceIntegral_eq (hB'.integrable hκ hδ) (h1.integrable hκ hδ) hW le_rfl
    refine h2.symm.trans (surfaceIntegral_congr hB.finite_punct fun z hz => ?_)
    rw [hpre, indicator_univ, indicator_univ]
    refine pullOm_congr ?_
    filter_upwards [hB.finite_punct.isClosed.isOpen_compl.mem_nhds hz] with y hy using (h.values hB hB' hκ hδ hy).1
  · -- the Euler number
    change B'.partEuler (range F) = B.partEuler univ
    have h1 : halfEuler (univ : Set X.S) = halfEuler (range F) := by
      rcases isEmpty_or_nonempty X.S with he | he
      · rw [range_eq_empty, univ_eq_empty_iff.2 he, halfEuler, halfEuler]; simp
      · let e := h.emb.emb.toOpenPartialHomeomorph
        have e1 : e.source = univ := h.emb.emb.toOpenPartialHomeomorph_source
        have e2 : e.target = range F := h.emb.emb.toOpenPartialHomeomorph_target
        have := SFT.halfEuler_eq e (e1 ▸ isClosed_univ) (e2 ▸ hW.1)
        rwa [e1, e2] at this
    have h2 : ∀ {Y : NodedSurface} {C : BuildingData H Y}, C.IsBuilding κ δ → ∀ y, y ∈ C.special \ C.mark ↔ ¬ (y ∉ Y.nodalPts ∧ y ∉ C.punct) := fun {Y C} hC y => by
      constructor
      · rintro ⟨((h1 | h1) | h1) | h1, h2⟩ ⟨h3, h4⟩
        exacts [h4 (Or.inr (Or.inl h1)), h2 h1, h4 (Or.inl (Or.inl h1)), h3 h1]
      · intro h1
        by_cases h3 : y ∈ Y.nodalPts
        · exact ⟨Or.inr h3, fun h4 => disjoint_left.1 hC.free_nodal (Or.inl (Or.inr h4)) h3⟩
        · have h4 : y ∈ C.punct := by by_contra h4; exact h1 ⟨h3, h4⟩
          exact ⟨punct_subset_special h4, fun h5 => disjoint_left.1 hC.disjoint_mark_punct h5 h4⟩
    have h3 : F '' (B.special \ B.mark) = (B'.special \ B'.mark) ∩ range F := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨(h2 hB' _).2 fun h4 => (h2 hB _).1 hz ((h.reg z).1 h4), z, rfl⟩
      · rintro ⟨hy, z, rfl⟩; exact ⟨z, (h2 hB _).2 fun h4 => (h2 hB' _).1 hy ((h.reg z).2 h4), rfl⟩
    rw [hB.partEuler_eq, hB'.partEuler_eq, h1, inter_univ, ← h3, ncard_image_of_injective _ h.emb.injective]
  · change (B'.mark ∩ range F).ncard = (B.mark ∩ univ).ncard
    have h3 : F '' B.mark = B'.mark ∩ range F := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨(h.mark_iff hB hB' z).2 hz, z, rfl⟩
      · rintro ⟨hy, z, rfl⟩; exact ⟨z, (h.mark_iff hB hB' z).1 hy, rfl⟩
    rw [inter_univ, ← h3, ncard_image_of_injective _ h.emb.injective]

variable (hinv : B'.partInv univ = B.partInv univ)
include hinv

/-- **The components which are not in the image are trivial cylinders.** -/
theorem isTrivialCyl_of_notMem {x : X'.S} (hx : x ∉ range F) : B'.IsTrivialCyl x := by
  have hW : IsClopen (range F) := h.emb.isClopen_range
  have h1 := h.partInv_range hB hB' hκ hδ
  have h2 : B'.partInv (range F ∪ (range F)ᶜ) = B'.partInv (range F) + B'.partInv (range F)ᶜ := hB'.partInv_union hκ hδ hW hW.compl disjoint_compl_right
  rw [union_compl_self, hinv, h1] at h2
  have h3 : B'.partInv (range F)ᶜ = 0 := by
    have := h2.symm; rwa [add_eq_left] at this
  by_contra ht
  have h4 := hB'.one_le_of_partArea_eq_zero hκ hδ hW.compl (congrArg Prod.fst h3) hx ht
  have h5 : B'.partEuler (range F)ᶜ = 0 := congrArg (fun t => t.2.1) h3
  have h6 : B'.partMarks (range F)ᶜ = 0 := congrArg (fun t => t.2.2) h3
  rw [h5, h6] at h4
  norm_num at h4

/-- **The floors correspond.** -/
theorem top_eq : B'.top = B.top ∧ ∀ e ≤ B.top, ν e = e := by
  have h1 : ∀ e' ≤ B'.top, ∃ e ≤ B.top, ν e = e' := fun e' he => by
    obtain ⟨x, hx, ht⟩ := hB'.nontrivial e' he
    by_cases hr : x ∈ range F
    · obtain ⟨z, rfl⟩ := hr
      exact ⟨_, hB.floor_le z, (h.floor hB hB' z).symm.trans hx⟩
    · exact absurd (h.isTrivialCyl_of_notMem hB hB' hκ hδ hinv hr) ht
  have h2 : ∀ e ≤ B.top, ν e = e := fun e => by
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro he
      have h3 := (strictMono_bounds h.le h.mono he).1
      by_contra hne
      obtain ⟨f, hf, hfe⟩ := h1 e (h3.trans (h.le e he))
      rcases lt_trichotomy f e with h4 | h4 | h4
      · rw [ih f h4 hf] at hfe; omega
      · rw [h4] at hfe; exact hne hfe
      · have := h.mono e f h4 hf; omega
  refine ⟨?_, h2⟩
  obtain ⟨e, he, h3⟩ := h1 _ le_rfl
  have h4 := h.le _ le_rfl
  rw [h2 _ he] at h3; rw [h2 _ le_rfl] at h4
  omega

/-- **Nothing is lost**: if the numbers are the same, then the embedding is surjective. -/
theorem surjective (hneg : B'.neg.ncard = B.neg.ncard) : Surjective F := by
  have hW : IsClopen (range F) := h.emb.isClopen_range
  obtain ⟨htop, hν⟩ := h.top_eq hB hB' hκ hδ hinv
  have hfl : ∀ z, B'.floor (F z) = B.floor z := fun z => (h.floor hB hB' z).trans (hν _ (hB.floor_le z))
  have hF := h.emb.injective
  -- if all negative punctures on the floor `e` are in the image, then the floor `e` is in the image
  have key1 : ∀ e, B'.negAll ∩ {x | B'.floor x = e} ⊆ range F → ∀ x, B'.floor x = e → x ∈ range F := fun e he x hx => by
    by_contra hr
    obtain ⟨-, z, -, z', hz', -, hsp, -⟩ := h.isTrivialCyl_of_notMem hB hB' hκ hδ hinv hr
    have h1 : z' ∈ connectedComponent x := (hsp.symm.subset (Or.inr rfl)).2
    have h2 : z' ∈ (range F)ᶜ := hW.compl.connectedComponent_subset hr h1
    exact h2 (he ⟨hz', (hB'.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent h1 mem_connectedComponent).trans hx⟩)
  -- a set with the same number of points as its part in the image
  have key2 : ∀ (A : Set X.S) (A' : Set X'.S), A'.Finite → (∀ z, F z ∈ A' ↔ z ∈ A) → A'.ncard = A.ncard → A' ⊆ range F := fun A A' hA' hAA hc => by
    have h1 : F '' A ⊆ A' := by rintro _ ⟨z, hz, rfl⟩; exact (hAA z).2 hz
    have h2 : F '' A = A' := Set.eq_of_subset_of_ncard_le h1 (by rw [ncard_image_of_injective _ hF, hc]) hA'
    rw [← h2]; exact image_subset_range _ _
  have hfin' : ∀ e, (B'.negAll ∩ {x | B'.floor x = e}).Finite := fun e => (hB'.finite_punct.subset subset_union_right).subset inter_subset_left
  have hnegF : ∀ e z, F z ∈ B'.negAll ∩ {x | B'.floor x = e} ↔ z ∈ B.negAll ∩ {x | B.floor x = e} := fun e z =>
    and_congr (h.negAll_iff hB hB' hκ hδ z) (by rw [mem_ofPred_eq, mem_ofPred_eq, hfl])
  have key3 : ∀ e, e ≤ B'.top → ∀ x, B'.floor x = e → x ∈ range F := fun e => by
    induction e with
    | zero =>
      intro _
      refine key1 0 (key2 _ _ (hfin' 0) (hnegF 0) ?_)
      have h1 : ∀ {Y : NodedSurface} {C : BuildingData H Y}, C.IsBuilding κ δ → C.negAll ∩ {x | C.floor x = 0} = C.neg := fun hC => Set.ext fun x => (hC.mem_neg_iff).symm
      rw [h1 hB, h1 hB', hneg]
    | succ e ih =>
      intro he
      refine key1 (e + 1) (key2 _ _ (hfin' _) (hnegF _) ?_)
      have h1 : ∀ {Y : NodedSurface} {C : BuildingData H Y}, C.IsBuilding κ δ → e < C.top → (C.negAll ∩ {x | C.floor x = e + 1}).ncard = (C.posAll ∩ {x | C.floor x = e}).ncard := fun {Y C} hC hlt => by
        have h2 := congrArg Multiset.card (hC.slab_match (V := univ) (fun _ _ _ => iff_of_true (mem_univ _) (mem_univ _)) hlt)
        rw [inter_univ, inter_univ, card_labels ((hC.finite_punct.subset subset_union_left).subset inter_subset_left), card_labels ((hC.finite_punct.subset subset_union_right).subset inter_subset_left)] at h2
        exact h2.symm
      rw [h1 hB' he, h1 hB (htop ▸ he)]
      have h2 : F '' (B.posAll ∩ {x | B.floor x = e}) = B'.posAll ∩ {x | B'.floor x = e} := by
        ext y
        constructor
        · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
          exact ⟨(h.posAll_iff hB hB' hκ hδ z).2 hz, (hfl z).trans hz'⟩
        · rintro ⟨hy, hy'⟩
          obtain ⟨z, rfl⟩ := ih (by omega) y hy'
          exact ⟨z, ⟨(h.posAll_iff hB hB' hκ hδ z).1 hy, (hfl z).symm.trans hy'⟩, rfl⟩
      rw [← h2, ncard_image_of_injective _ hF]
  exact fun x => key3 _ (hB'.floor_le x) x rfl

end Count

end RegEmb

end SFT

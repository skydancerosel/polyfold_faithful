import SFT.Perturbation.ColumnGluing

/-!
# Isomorphisms of surfaces from their parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4. Two closed surfaces with nodal pairs which are put together from the same surfaces are isomorphic.

* **`NodedSurface.IsEmb.exists_iso_of_parts`**: let `Φ_j : Z_j → X` and `Ψ_j : Z_j → X'` be holomorphic open embeddings, each family with disjoint images which cover, such that a nodal pair of `X` or of `X'` lies in one image and the nodal
  pairs inside the images correspond. Then there is an isomorphism `e : X → X'` with `e ∘ Φ_j = Ψ_j` for all `j`.
* `NodedSurface.IsEmb.exists_iso_of_two`: the same for two families of parts, where the second one has no nodal points.
* `BuildingData.IsRange.mem_of_nodes`, `BuildingData.IsRange.mem_iff_of_proj_eq`: a part of a building which contains all floors contains with a point its partner, and the glued surface is the disjoint union of the parts over such parts.
* `glued_parts`: the consequences for maps onto these parts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

namespace NodedSurface

variable {X X' : NodedSurface} {J : Type} {Z : J → NodedSurface} {Φ : ∀ j, (Z j).S → X.S} {Ψ : ∀ j, (Z j).S → X'.S}

/-- A map which is `Ψ_j ∘ Φ_j⁻¹` on the image of every `Φ_j` is an embedding, if it is injective. -/
theorem IsEmb.of_parts (hΦ : ∀ j, NodedSurface.IsEmb (X := X) (Y := Z j) (Φ j)) (hΨ : ∀ j, NodedSurface.IsEmb (X := X') (Y := Z j) (Ψ j)) (hc : ∀ x, ∃ j z, Φ j z = x) {e : X.S → X'.S} (he : ∀ j z, e (Φ j z) = Ψ j z) (hi : Injective e) :
    NodedSurface.IsEmb (X := X') (Y := X) e := by
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e := fun x => by
    obtain ⟨j, z, rfl⟩ := hc x
    obtain ⟨g, h1, h2⟩ := (hΦ j).inv z
    have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => Ψ j (g x)) (Φ j z) := ContMDiffAt.comp (g := Ψ j) _ ((hΨ j).smooth _) h2
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(hΦ j).emb.isOpen_range.mem_nhds ⟨z, rfl⟩] with x hx
    obtain ⟨w, rfl⟩ := hx
    rw [he, h1]
  have ho : IsOpenMap e := isOpenMap_iff_nhds_le.2 fun x => by
    obtain ⟨j, z, rfl⟩ := hc x
    rw [← (hΦ j).emb.map_nhds_eq z, Filter.map_map, show e ∘ Φ j = Ψ j from funext (he j), he, (hΨ j).emb.map_nhds_eq]
  refine ⟨.of_continuous_injective_isOpenMap hs.continuous hi ho, hs, fun x => ?_, fun x v => ?_⟩
  · obtain ⟨j, z, rfl⟩ := hc x
    obtain ⟨g, h1, h2⟩ := (hΨ j).inv z
    classical
    refine ⟨fun y => if h : ∃ x, e x = y then h.choose else Φ j z, fun x => ?_, ?_⟩
    · have h : ∃ x', e x' = e x := ⟨x, rfl⟩
      exact (dif_pos h).trans (hi h.choose_spec)
    · rw [he]
      refine (ContMDiffAt.comp (g := Φ j) _ ((hΦ j).smooth _) h2).congr_of_eventuallyEq ?_
      filter_upwards [(hΨ j).emb.isOpen_range.mem_nhds ⟨z, rfl⟩] with y hy
      obtain ⟨w, rfl⟩ := hy
      have h : ∃ x', e x' = Ψ j w := ⟨Φ j w, he j w⟩
      exact (dif_pos h).trans ((hi (h.choose_spec.trans (he j w).symm)).trans (congrArg (Φ j) (h1 w)).symm)
  · obtain ⟨j, z, rfl⟩ := hc x
    have h5 : ∀ v, tm (Z j) X' (Ψ j) z v = tm X X' e (Φ j z) (tm (Z j) X (Φ j) z v) := fun v => by
      have := mfderiv_comp z ((hs (Φ j z)).mdifferentiableAt (by simp)) ((hΦ j).mdiff z)
      rw [show e ∘ Φ j = Ψ j from funext (he j)] at this
      exact congrArg (fun L : E2 →L[ℝ] E2 => L v) this
    obtain ⟨w, rfl⟩ := (hΦ j).tm_surjective z v
    rw [← (hΦ j).holo, ← h5, ← h5, (hΨ j).holo, he]

/-- **Two surfaces which are put together from the same parts are isomorphic.** -/
theorem IsEmb.exists_iso_of_parts (hΦ : ∀ j, NodedSurface.IsEmb (X := X) (Y := Z j) (Φ j)) (hΨ : ∀ j, NodedSurface.IsEmb (X := X') (Y := Z j) (Ψ j)) (hc : ∀ x, ∃ j z, Φ j z = x) (hc' : ∀ x, ∃ j z, Ψ j z = x)
    (hd : ∀ j j' z z', Φ j z = Φ j' z' → j = j') (hd' : ∀ j j' z z', Ψ j z = Ψ j' z' → j = j')
    (hn : ∀ x x', s(x, x') ∈ X.nodes → ∃ j z z', Φ j z = x ∧ Φ j z' = x') (hn' : ∀ x x', s(x, x') ∈ X'.nodes → ∃ j z z', Ψ j z = x ∧ Ψ j z' = x')
    (h : ∀ j z z', s(Φ j z, Φ j z') ∈ X.nodes ↔ s(Ψ j z, Ψ j z') ∈ X'.nodes) : ∃ e : X.Iso X', ∀ j z, e.φ (Φ j z) = Ψ j z := by
  choose jx zx hx using hc
  let e : X.S → X'.S := fun x => Ψ (jx x) (zx x)
  have he : ∀ j z, e (Φ j z) = Ψ j z := fun j z => by
    have h1 : Φ (jx (Φ j z)) (zx (Φ j z)) = Φ j z := hx _
    have key : ∀ j' z', Φ j' z' = Φ j z → Ψ j' z' = Ψ j z := fun j' z' h2 => by
      obtain rfl := hd _ _ _ _ h2
      rw [(hΦ j').injective h2]
    exact key _ _ h1
  have hi : Injective e := fun x x' h1 => by
    have key : ∀ j z j' z', Ψ j z = Ψ j' z' → Φ j z = Φ j' z' := fun j z j' z' h2 => by
      obtain rfl := hd' _ _ _ _ h2
      rw [(hΨ j).injective h2]
    rw [← hx x, ← hx x']; exact key _ _ _ _ h1
  have hE := IsEmb.of_parts hΦ hΨ (fun x => ⟨_, _, hx x⟩) he hi
  refine ⟨hE.iso (fun y => ?_) fun x x' => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun j z => (hE.iso_φ _ _ _).trans (he j z)⟩
  · obtain ⟨j, z, rfl⟩ := hc' y
    exact ⟨Φ j z, he j z⟩
  · obtain ⟨j, z, z', h2, h3⟩ := hn' _ _ h1
    obtain rfl : Φ j z = x := hi ((he j z).trans h2)
    obtain rfl : Φ j z' = x' := hi ((he j z').trans h3)
    rw [he, he] at h1
    exact (h j z z').2 h1
  · obtain ⟨j, z, z', rfl, rfl⟩ := hn _ _ h1
    rw [he, he]; exact (h j z z').1 h1

/-- **The same with two families of parts**, the second one without nodal points. -/
theorem IsEmb.exists_iso_of_two {K S : Type} {Z : K → NodedSurface} {T : NodedSurface} {Φ : ∀ c, (Z c).S → X.S} {Φ' : ∀ c, (Z c).S → X'.S} {Ψ : S → T.S → X.S} {Ψ' : S → T.S → X'.S} (hΦ : ∀ c, NodedSurface.IsEmb (X := X) (Y := Z c) (Φ c))
    (hΦ' : ∀ c, NodedSurface.IsEmb (X := X') (Y := Z c) (Φ' c)) (hΨ : ∀ s, NodedSurface.IsEmb (X := X) (Y := T) (Ψ s)) (hΨ' : ∀ s, NodedSurface.IsEmb (X := X') (Y := T) (Ψ' s))
    (hc : ∀ x, (∃ c z, Φ c z = x) ∨ ∃ s z, Ψ s z = x) (hc' : ∀ x, (∃ c z, Φ' c z = x) ∨ ∃ s z, Ψ' s z = x) (h1 : ∀ c c' z z', Φ c z = Φ c' z' → c = c') (h2 : ∀ s s' z z', Ψ s z = Ψ s' z' → s = s') (h3 : ∀ c s z z', Φ c z ≠ Ψ s z')
    (h1' : ∀ c c' z z', Φ' c z = Φ' c' z' → c = c') (h2' : ∀ s s' z z', Ψ' s z = Ψ' s' z' → s = s') (h3' : ∀ c s z z', Φ' c z ≠ Ψ' s z') (hn : ∀ x x', s(x, x') ∈ X.nodes → ∃ c z z', Φ c z = x ∧ Φ c z' = x')
    (hn' : ∀ x x', s(x, x') ∈ X'.nodes → ∃ c z z', Φ' c z = x ∧ Φ' c z' = x') (h : ∀ c z z', s(Φ c z, Φ c z') ∈ X.nodes ↔ s(Φ' c z, Φ' c z') ∈ X'.nodes) : ∃ e : X.Iso X', (∀ c z, e.φ (Φ c z) = Φ' c z) ∧ ∀ s z, e.φ (Ψ s z) = Ψ' s z := by
  let W : K ⊕ S → NodedSurface := Sum.elim Z fun _ => T
  let P : ∀ j, (W j).S → X.S := fun j => match j with | .inl c => Φ c | .inr s => Ψ s
  let P' : ∀ j, (W j).S → X'.S := fun j => match j with | .inl c => Φ' c | .inr s => Ψ' s
  refine (IsEmb.exists_iso_of_parts (X := X) (X' := X') (Z := W) (Φ := P) (Ψ := P') (fun j => ?_) (fun j => ?_) (fun x => ?_) (fun x => ?_) (fun j j' z z' h => ?_) (fun j j' z z' h => ?_) (fun x x' h => ?_) (fun x x' h => ?_) fun j z z' => ?_).elim fun e he => ⟨e, fun c => he (.inl c), fun s => he (.inr s)⟩
  · rcases j with c | s
    exacts [hΦ c, hΨ s]
  · rcases j with c | s
    exacts [hΦ' c, hΨ' s]
  · rcases hc x with ⟨c, z, h⟩ | ⟨s, z, h⟩
    exacts [⟨.inl c, z, h⟩, ⟨.inr s, z, h⟩]
  · rcases hc' x with ⟨c, z, h⟩ | ⟨s, z, h⟩
    exacts [⟨.inl c, z, h⟩, ⟨.inr s, z, h⟩]
  · rcases j with c | s <;> rcases j' with c' | s'
    exacts [congrArg _ (h1 _ _ _ _ h), (h3 _ _ _ _ h).elim, (h3 _ _ _ _ h.symm).elim, congrArg _ (h2 _ _ _ _ h)]
  · rcases j with c | s <;> rcases j' with c' | s'
    exacts [congrArg _ (h1' _ _ _ _ h), (h3' _ _ _ _ h).elim, (h3' _ _ _ _ h.symm).elim, congrArg _ (h2' _ _ _ _ h)]
  · obtain ⟨c, z, z', h⟩ := hn x x' h
    exact ⟨.inl c, z, z', h⟩
  · obtain ⟨c, z, z', h⟩ := hn' x x' h
    exact ⟨.inl c, z, z', h⟩
  · rcases j with c | s
    · exact h c z z'
    · refine iff_of_false (fun h => ?_) fun h => ?_
      · obtain ⟨c, w, w', h4, -⟩ := hn _ _ h
        exact h3 _ _ _ _ h4
      · obtain ⟨c, w, w', h4, -⟩ := hn' _ _ h
        exact h3' _ _ _ _ h4

end NodedSurface

/-! ## 2. The parts of a glued surface -/

section Parts

open BuildingDisks NodedSurface BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {κ : ℕ} {δ : OrbitsStar H → ℝ}

/-- A part which contains all floors contains the partner of each of its nodal points. -/
theorem BuildingData.IsRange.mem_of_nodes (hB : B.IsBuilding κ δ) {W : Set (NodedSurface.sigma Y).S} (hW : B.IsRange W 0 B.top) {z z' : (NodedSurface.sigma Y).S} (h : s(z, z') ∈ (NodedSurface.sigma Y).nodes) (hz : z ∈ W) : z' ∈ W := by
  rcases hB.floor_node z z' h with h1 | h2 | h2
  · exact hW.node z z' ⟨h, h1⟩ hz
  · by_contra hz'
    have h3 := hW.pos z hz (Or.inr ⟨_, h2⟩) fun w hw hwW => hz' (h2.eq_right hw ▸ hwW)
    have h4 := hB.floor_le z'
    have h5 := h2.2
    omega
  · by_contra hz'
    have h3 := hW.neg z hz (Or.inr ⟨_, h2⟩) fun w hw hwW => hz' (h2.eq_left hw ▸ hwW)
    have h5 := h2.2
    omega

/-- **Points of such a part are glued only to points of the part.** -/
theorem BuildingData.IsRange.mem_iff_of_proj_eq (hB : B.IsBuilding κ δ) {W : Set (NodedSurface.sigma Y).S} (hW : B.IsRange W 0 B.top) {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)}
    {y y' : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝔅.𝒟 a) (hy' : y' ∈ MultiDisks.dom 𝔅.𝒟 a) (h : MultiDisks.proj 𝔅.𝒟 a hk y = MultiDisks.proj 𝔅.𝒟 a hk y') : y ∈ W ↔ y' ∈ W := by
  rcases (MultiDisks.proj_eq_iff hk hy hy').1 h with rfl | h
  · rfl
  obtain ⟨z, z', hz, -, w, w', h1, h2, -, rfl, rfl⟩ := (rel_iff_disc hB).1 h
  have key : ∀ {z : (NodedSurface.sigma Y).S} {w : ℂ}, z ∈ (NodedSurface.sigma Y).nodalPts → ‖w‖ < 1 → ((𝔅.chart z).symm w ∈ W ↔ z ∈ W) := fun {z w} hz hw => by
    have h3 := chart_symm_mem (𝔅 := 𝔅) (Or.inr hz) hw.le
    refine ⟨fun h4 => hW.clopen.connectedComponent_subset h4 ?_, fun h4 => hW.clopen.connectedComponent_subset h4 h3⟩
    rw [← connectedComponent_eq h3]; exact mem_connectedComponent
  have hz' : s(z', z) ∈ (NodedSurface.sigma Y).nodes := by rw [Sym2.eq_swap]; exact hz
  rw [key ⟨_, hz, Sym2.mem_mk_left _ _⟩ h1, key ⟨_, hz, Sym2.mem_mk_right _ _⟩ h2]
  exact ⟨hW.mem_of_nodes hB hz, hW.mem_of_nodes hB hz'⟩

/-- The parts of the glued surface over disjoint parts of the building are disjoint. -/
theorem BuildingData.IsRange.notMem_image_proj (hB : B.IsBuilding κ δ) {W W' : Set (NodedSurface.sigma Y).S} (hW : B.IsRange W 0 B.top) (hd : Disjoint W W') {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S}
    {hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)} {ζ : (MultiDisks.glued 𝔅.𝒟 a hk).S} (h : ζ ∈ MultiDisks.proj 𝔅.𝒟 a hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 a)) : ζ ∉ MultiDisks.proj 𝔅.𝒟 a hk '' (W' ∩ MultiDisks.dom 𝔅.𝒟 a) := by
  rintro ⟨x', ⟨hx', hxd'⟩, e2⟩
  obtain ⟨x, ⟨hx, hxd⟩, e1⟩ := h
  exact disjoint_left.1 hd ((hW.mem_iff_of_proj_eq hB hxd hxd' (e1.trans e2.symm)).1 hx) hx'

/-- **The parts of a glued surface.** Let the building be the disjoint union of parts `W_c` and `U_s` which contain all floors, let `Φ_c` and `Ψ_s` be maps onto the parts of the glued surface over them, and let there be no nodal points in the images of the `Ψ_s`.
Then the images cover, they are disjoint, and every nodal pair lies in the image of one `Φ_c`. -/
theorem glued_parts (hB : B.IsBuilding κ δ) {K S : Type} {W : K → Set (NodedSurface.sigma Y).S} {U : S → Set (NodedSurface.sigma Y).S} (hW : ∀ c, B.IsRange (W c) 0 B.top) (hU : ∀ s, B.IsRange (U s) 0 B.top)
    (hWW : ∀ c c', c ≠ c' → Disjoint (W c) (W c')) (hUU : ∀ s s', s ≠ s' → Disjoint (U s) (U s')) (hUW : ∀ s c, Disjoint (U s) (W c)) (hc : ∀ x, (∃ c, x ∈ W c) ∨ ∃ s, x ∈ U s)
    {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)} {Z : K → Type} {T : Type} {Φ : ∀ c, Z c → (MultiDisks.glued 𝔅.𝒟 a hk).S} {Ψ : S → T → (MultiDisks.glued 𝔅.𝒟 a hk).S}
    (p2 : ∀ c, range (Φ c) = MultiDisks.proj 𝔅.𝒟 a hk '' (W c ∩ MultiDisks.dom 𝔅.𝒟 a)) (q2 : ∀ s, range (Ψ s) = MultiDisks.proj 𝔅.𝒟 a hk '' (U s ∩ MultiDisks.dom 𝔅.𝒟 a)) (q5 : ∀ s z, Ψ s z ∉ (MultiDisks.glued 𝔅.𝒟 a hk).nodalPts) :
    (∀ x, (∃ c z, Φ c z = x) ∨ ∃ s z, Ψ s z = x) ∧ (∀ c c' z z', Φ c z = Φ c' z' → c = c') ∧ (∀ s s' z z', Ψ s z = Ψ s' z' → s = s') ∧ (∀ c s z z', Φ c z ≠ Ψ s z') ∧
      ∀ x x', s(x, x') ∈ (MultiDisks.glued 𝔅.𝒟 a hk).nodes → ∃ c z z', Φ c z = x ∧ Φ c z' = x' := by
  refine ⟨fun ζ => ?_, fun c c' z z' h => ?_, fun s s' z z' h => ?_, fun c s z z' h => ?_, fun x x' h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := MultiDisks.exists_rep hk ζ
    rcases hc x with ⟨c, h⟩ | ⟨s, h⟩
    · obtain ⟨z, hz⟩ := (p2 c).superset ⟨x, ⟨h, hx⟩, rfl⟩; exact .inl ⟨c, z, hz⟩
    · obtain ⟨z, hz⟩ := (q2 s).superset ⟨x, ⟨h, hx⟩, rfl⟩; exact .inr ⟨s, z, hz⟩
  · by_contra hne
    exact (hW c).notMem_image_proj hB (hWW c c' hne) ((p2 c).subset ⟨z, rfl⟩) ((p2 c').subset ⟨z', h.symm⟩)
  · by_contra hne
    exact (hU s).notMem_image_proj hB (hUU s s' hne) ((q2 s).subset ⟨z, rfl⟩) ((q2 s').subset ⟨z', h.symm⟩)
  · exact (hW c).notMem_image_proj hB (hUW s c).symm ((p2 c).subset ⟨z, rfl⟩) ((q2 s).subset ⟨z', h.symm⟩)
  · have hx : x ∈ (MultiDisks.glued 𝔅.𝒟 a hk).nodalPts := ⟨_, h, Sym2.mem_mk_left _ _⟩
    obtain ⟨z, z', hz, hz0, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued hk).1 h
    have hd := (MultiDisks.nodal_mem_dom_iff (𝒟 := 𝔅.𝒟) (a := a) ⟨_, hz, Sym2.mem_mk_left _ _⟩).2 hz0
    have hd' := (MultiDisks.nodal_mem_dom_iff (𝒟 := 𝔅.𝒟) (a := a) ⟨_, hz, Sym2.mem_mk_right _ _⟩).2 ((a.at_eq_of_mem_nodes hz).symm.trans hz0)
    rcases hc z with ⟨c, h⟩ | ⟨s, h⟩
    · obtain ⟨w, hw⟩ := (p2 c).superset ⟨z, ⟨h, hd⟩, rfl⟩
      obtain ⟨w', hw'⟩ := (p2 c).superset ⟨z', ⟨(hW c).mem_of_nodes hB hz h, hd'⟩, rfl⟩
      exact ⟨c, w, w', hw, hw'⟩
    · obtain ⟨w, hw⟩ := (q2 s).superset ⟨z, ⟨h, hd⟩, rfl⟩
      exact (q5 s w (hw ▸ hx)).elim

end Parts

end SFT

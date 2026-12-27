import SFT.Perturbation.PieceLimitsDrop

/-!
# The glued surface of a building without its trivial floors: the isomorphism

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3 and Section 17.

The hypotheses of `CylCoords.exists_emb` are proved for the cylinders on the removed floors of a range `W` of floors of a building. The cylinders on the floors below the lowest and above the highest kept floor are removed one by one, beginning at the ends which are free or cut; the others lie between two kept floors.

* **`DropGluing.exists_emb`**: the surface glued from the domain of `C` is the part over `W` of the surface glued from the domain of `B`; off the necks the embedding is the inclusion `ε`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface BuildingDisks BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}
  {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')}
  {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {𝔅' : BuildingDisks C} {a' : MultiPar Y'}
  {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ}
  {κ κ' : ℕ} {δ δ' : OrbitsStar H → ℝ} {W : Set (NodedSurface.sigma Y).S} {l₀ h₀ : ℕ}

namespace DropGluing

/-- The removed cylinders with their coordinates and the two lists: `K₁`, the cylinders below `lo` or above `hi`, `K₂`, the cylinders between. -/
structure Lists (B : BuildingData H (NodedSurface.sigma Y)) (W : Set (NodedSurface.sigma Y).S) (l₀ h₀ lo hi : ℕ) (𝒞 : CylCoords B (RCyl B W)) (K₁ K₂ : List (RCyl B W)) : Prop where
  range : B.IsRange W l₀ h₀
  kept_lo : B.Kept W lo
  kept_hi : B.Kept W hi
  le : ∀ i, B.Kept W i → lo ≤ i ∧ i ≤ hi
  low : ∀ i, B.floor i.1.1 < lo → 𝒞.z₁ i = pos i ∧ 𝒞.z₂ i = neg i
  high : ∀ i, ¬ B.floor i.1.1 < lo → 𝒞.z₁ i = neg i ∧ 𝒞.z₂ i = pos i
  nodup₁ : K₁.Nodup
  nodup₂ : K₂.Nodup
  mem₁ : ∀ i, i ∈ K₁ ↔ B.floor i.1.1 < lo ∨ hi < B.floor i.1.1
  mem₂ : ∀ i, i ∈ K₂ ↔ lo ≤ B.floor i.1.1 ∧ B.floor i.1.1 ≤ hi
  order : ∀ L i M, K₁ = L ++ i :: M → ∀ j ∈ K₁, (if B.floor j.1.1 < lo then B.floor j.1.1 else h₀ - B.floor j.1.1) < (if B.floor i.1.1 < lo then B.floor i.1.1 else h₀ - B.floor i.1.1) → j ∈ L

section Punct

variable (hB : B.IsBuilding κ δ)
include hB

omit hB in
theorem exists_iface_up (hW : B.IsRange W l₀ h₀) {x : (NodedSurface.sigma Y).S} (hxW : x ∈ W) (hx : x ∈ B.posAll) (h : B.floor x < h₀) : ∃ y ∈ W, B.IsIface x y := by
  by_contra hcon
  push Not at hcon
  exact h.ne (hW.pos x hxW hx fun w hw hwW => hcon w hwW hw)

omit hB in
theorem exists_iface_down (hW : B.IsRange W l₀ h₀) {x : (NodedSurface.sigma Y).S} (hxW : x ∈ W) (hx : x ∈ B.negAll) (h : l₀ < B.floor x) : ∃ y ∈ W, B.IsIface y x := by
  by_contra hcon
  push Not at hcon
  exact h.ne' (hW.neg x hxW hx fun w hw hwW => hcon w hwW hw)

omit hB in
theorem neg_mem (i : RCyl B W) : i.1.1 ∈ W := i.2.2.1

omit hB in
theorem pos_mem (hW : IsClopen W) (i : RCyl B W) : i.1.2 ∈ W := hW.connectedComponent_subset i.2.2.1 i.2.1.2.2.1

theorem floor_rcyl (i : RCyl B W) : B.floor i.1.2 = B.floor i.1.1 := i.2.1.floor_eq hB

end Punct

namespace Lists

variable {lo hi : ℕ} {𝒞 : CylCoords B (RCyl B W)} {K₁ K₂ : List (RCyl B W)} (L : Lists B W l₀ h₀ lo hi 𝒞 K₁ K₂) (hB : B.IsBuilding κ δ)
include L hB

omit hB in
theorem mem_or (i : RCyl B W) : i ∈ K₁ ∨ i ∈ K₂ := by
  rw [L.mem₁, L.mem₂]; omega

omit hB in
theorem hi_le : hi ≤ h₀ := by
  obtain ⟨x, hx, h, -⟩ := L.kept_hi
  exact h ▸ L.range.floor_le x hx

omit hB in
theorem le_lo : l₀ ≤ lo := by
  obtain ⟨x, hx, h, -⟩ := L.kept_lo
  exact h ▸ L.range.floor_ge x hx

/-- A removed floor is not `lo` and not `hi`. -/
theorem ne (i : RCyl B W) : B.floor i.1.1 ≠ lo ∧ B.floor i.1.1 ≠ hi := ⟨fun h => i.2.2.2 (h ▸ L.kept_lo), fun h => i.2.2.2 (h ▸ L.kept_hi)⟩

theorem lo_le_hi : lo ≤ hi := (L.le hi L.kept_hi).1

/-- The first end is a point of an interface pair; the other point of the pair lies on the next floor above for the cylinders below `lo`, and on the next floor below for the other cylinders. -/
theorem partner₁ (i : RCyl B W) : (B.floor i.1.1 < lo ∧ 𝒞.z₁ i = pos i ∧ 𝒞.z₂ i = neg i ∧ ∃ y, (B.IsIface i.1.2 y ∧ y ∈ W) ∧ B.floor y = B.floor i.1.1 + 1) ∨
    (lo < B.floor i.1.1 ∧ 𝒞.z₁ i = neg i ∧ 𝒞.z₂ i = pos i ∧ ∃ y, (B.IsIface y i.1.1 ∧ y ∈ W) ∧ B.floor y + 1 = B.floor i.1.1) := by
  have h1 := floor_rcyl hB i
  have h2 := L.hi_le
  have h3 := L.lo_le_hi hB
  have h4 := L.le_lo
  rcases lt_trichotomy (B.floor i.1.1) lo with h | h | h
  · obtain ⟨y, hyW, hy⟩ := exists_iface_up L.range (pos_mem L.range.clopen i) i.2.1.2.1 (by omega)
    exact Or.inl ⟨h, (L.low i h).1, (L.low i h).2, y, ⟨hy, hyW⟩, by rw [hy.2, h1]⟩
  · exact absurd h (L.ne hB i).1
  · obtain ⟨y, hyW, hy⟩ := exists_iface_down L.range (neg_mem i) i.2.1.1 (by omega)
    exact Or.inr ⟨h, (L.high i (by omega)).1, (L.high i (by omega)).2, y, ⟨hy, hyW⟩, hy.2.symm⟩

variable {a : MultiPar Y} (hG : GluePart a W) (ha : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∈ W → B.IsDropped W (B.floor z) → a.at' z ≠ 0)

theorem fam_C (i : RCyl B W) : 𝒞.fam.C i = connectedComponent i.1.1 := by
  change connectedComponent (𝒞.z₁ i).1 = _
  rcases L.partner₁ hB i with ⟨-, h, -⟩ | ⟨-, h, -⟩
  · rw [h]; exact (connectedComponent_eq i.2.1.2.2.1).symm
  · rw [h]; rfl

include hG ha in
theorem z₁_mem (i : RCyl B W) : 𝒞.z₁ i ∈ (endPairs B a W).A := by
  rcases L.partner₁ hB i with ⟨-, h, -, y, ⟨hy, hyW⟩, -⟩ | ⟨-, h, -, y, ⟨hy, hyW⟩, -⟩ <;> rw [h]
  · have hp := pos_mem L.range.clopen i
    exact ⟨hy.mem_nodalPts.1, ha _ y hy.1 hp hyW (by change B.IsDropped W (B.floor i.1.2); rw [floor_rcyl hB]; exact i.2.2.2), hp⟩
  · exact ⟨hy.mem_nodalPts.2, ha _ y (by rw [Sym2.eq_swap]; exact hy.1) i.2.2.1 hyW i.2.2.2, i.2.2.1⟩

/-- The ends of the pairs in the discs of a cylinder are its two ends. -/
theorem off (i : RCyl B W) (e : Ends B) (he : e ∈ (endPairs B a W).A) (h1 : e ≠ 𝒞.z₁ i) (h2 : e ≠ 𝒞.z₂ i) (𝔅 : BuildingDisks B) : Disjoint (𝔅.ends.D e) (𝒞.fam.C i) := by
  rw [L.fam_C hB]
  refine disjoint_left.2 fun y hy hy' => ?_
  have h3 := rcyl_special hB i (center_mem e hy hy') (Or.inr he.1)
  rcases L.partner₁ hB i with ⟨-, a1, a2, -⟩ | ⟨-, a1, a2, -⟩ <;> rcases h3 with h3 | h3
  · exact h2 (a2 ▸ Subtype.ext h3)
  · exact h1 (a1 ▸ Subtype.ext h3)
  · exact h1 (a1 ▸ Subtype.ext h3)
  · exact h2 (a2 ▸ Subtype.ext h3)

theorem fam_disj {i j : RCyl B W} (h : i ≠ j) : Disjoint (𝒞.fam.C i) (𝒞.fam.C j) := by rw [L.fam_C hB, L.fam_C hB]; exact rcyl_disjoint hB h

/-- The partner of the first end. -/
theorem σ_z₁ (i : RCyl B W) : (B.floor i.1.1 < lo ∧ ((endPairs B a W).σ (𝒞.z₁ i)).1 ∈ B.negAll ∧ B.floor ((endPairs B a W).σ (𝒞.z₁ i)).1 = B.floor i.1.1 + 1) ∨
    (lo < B.floor i.1.1 ∧ ((endPairs B a W).σ (𝒞.z₁ i)).1 ∈ B.posAll ∧ B.floor ((endPairs B a W).σ (𝒞.z₁ i)).1 + 1 = B.floor i.1.1) := by
  rcases L.partner₁ hB i with ⟨h0, h, -, y, ⟨hy, -⟩, h1⟩ | ⟨h0, h, -, y, ⟨hy, -⟩, h1⟩ <;> rw [h]
  · have h2 : (endPairs B a W).σ (pos i) = ⟨y, Or.inr hy.mem_nodalPts.2⟩ := endPairs_σ_eq hy.1
    rw [h2]; exact Or.inl ⟨h0, Or.inr ⟨_, hy⟩, h1⟩
  · have h2 : (endPairs B a W).σ (neg i) = ⟨y, Or.inr hy.mem_nodalPts.1⟩ := endPairs_σ_eq (by rw [Sym2.eq_swap]; exact hy.1)
    rw [h2]; exact Or.inr ⟨h0, Or.inr ⟨_, hy⟩, h1⟩

include hG ha in
/-- **The cylinders below `lo` and above `hi`.** -/
theorem freeCylHyp (𝔅 : BuildingDisks B) (hc : ∀ i, 𝒞.IsCyl 𝔅 k i) : FreeCylHyp W 𝔅.ends (endPairs B a W) 𝒞.fam K₁ where
  nodup := L.nodup₁
  cyl i _ := (hc i).isCyl
  mem₁ i _ := L.z₁_mem hB hG ha i
  c_ne i _ := (L.z₁_mem hB hG ha i).2.1
  order L' i M e he := by
    have hi' : i ∈ K₁ := e ▸ List.mem_append_right _ List.mem_cons_self
    have h2 := L.hi_le
    have h3 := L.lo_le_hi hB
    have h4 := floor_rcyl hB i
    have h5 := L.range.floor_le _ (neg_mem i)
    have hPm := (isPairing_endPairs (a := a) hB hG).mem _ he
    rcases L.partner₁ hB i with ⟨h0, -, h, -⟩ | ⟨h0, -, h, -⟩
    · -- below `lo`
      have he' : neg i ∈ (endPairs B a W).A := h ▸ he
      have h6 := iface_of_node' hB (x := ((endPairs B a W).σ (neg i)).1) (y := i.1.1) (by rw [Sym2.eq_swap]; exact endPairs_mem_nodes he') i.2.1.1
      set y := ((endPairs B a W).σ (neg i)).1 with hy
      have h7 := h6.2
      have hyW : y ∈ W := by rw [show 𝒞.fam.e₂ i = neg i from h] at hPm; exact hPm.2.2
      have hd : B.IsDropped W (B.floor y) := fun hk => by have := (L.le _ hk).1; omega
      obtain ⟨j, hj⟩ := exists_rcyl hB L.range.clopen hyW hd
      have hf : B.floor j.1.1 = B.floor y := (hB.floor_component hj).symm
      have hj2 : y = j.1.2 := (rcyl_special hB j hj (Or.inr h6.mem_nodalPts.1)).resolve_left fun h => disjoint_left.1 hB.disjoint_punct (Or.inr ⟨_, h6⟩ : y ∈ B.posAll) (h ▸ j.2.1.1)
      have hjlo : B.floor j.1.1 < lo := by omega
      refine ⟨j, L.order L' i M e j ((L.mem₁ j).2 (Or.inl hjlo)) (by rw [if_pos hjlo, if_pos h0]; omega), ?_⟩
      change 𝒞.z₂ i = (endPairs B a W).σ (𝒞.z₁ j)
      rw [h, (L.low j hjlo).1]
      refine (endPairs_σ_eq ?_).symm
      change s(j.1.2, i.1.1) ∈ _
      rw [← hj2]; exact h6.1
    · -- above `hi`
      have hhi : hi < B.floor i.1.1 := ((L.mem₁ i).1 hi').resolve_left (by omega)
      have he' : pos i ∈ (endPairs B a W).A := h ▸ he
      have h6 := iface_of_node hB (x := i.1.2) (y := ((endPairs B a W).σ (pos i)).1) (endPairs_mem_nodes he') i.2.1.2.1
      set y := ((endPairs B a W).σ (pos i)).1 with hy
      have h7 := h6.2
      have hyW : y ∈ W := by rw [show 𝒞.fam.e₂ i = pos i from h] at hPm; exact hPm.2.2
      have h8 := L.range.floor_le y hyW
      have hd : B.IsDropped W (B.floor y) := fun hk => by have := (L.le _ hk).2; omega
      obtain ⟨j, hj⟩ := exists_rcyl hB L.range.clopen hyW hd
      have hf : B.floor j.1.1 = B.floor y := (hB.floor_component hj).symm
      have hj2 : y = j.1.1 := (rcyl_special hB j hj (Or.inr h6.mem_nodalPts.2)).resolve_right fun h => disjoint_left.1 hB.disjoint_punct (h ▸ j.2.1.2.1) (Or.inr ⟨_, h6⟩ : y ∈ B.negAll)
      have hjlo : ¬ B.floor j.1.1 < lo := by omega
      refine ⟨j, L.order L' i M e j ((L.mem₁ j).2 (Or.inr (by omega))) (by rw [if_neg hjlo, if_neg (by omega)]; omega), ?_⟩
      change 𝒞.z₂ i = (endPairs B a W).σ (𝒞.z₁ j)
      rw [h, (L.high j hjlo).1]
      refine (endPairs_σ_eq ?_).symm
      change s(j.1.1, i.1.2) ∈ _
      rw [← hj2, Sym2.eq_swap]; exact h6.1
  opp i hi' j hj' h := by
    change 𝒞.z₁ i = (endPairs B a W).σ (𝒞.z₁ j) at h
    have h1 := (L.mem₁ i).1 hi'
    have h2 := (L.mem₁ j).1 hj'
    have h3 := L.lo_le_hi hB
    have h4 := floor_rcyl hB i
    have hd := disjoint_left.1 hB.disjoint_punct
    rcases L.σ_z₁ hB (a := a) j with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> rcases L.partner₁ hB i with ⟨c1, c2, -⟩ | ⟨c1, c2, -⟩ <;> rw [← h, c2] at b2 b3
    · exact hd i.2.1.2.1 b2
    · change B.floor i.1.1 = _ at b3; omega
    · change B.floor i.1.2 + 1 = _ at b3; omega
    · exact hd b2 i.2.1.1
  sub i _ := by rw [L.fam_C hB]; exact L.range.clopen.connectedComponent_subset (neg_mem i)
  disj i _ j _ h := L.fam_disj hB h
  off i _ e he h1 h2 := L.off hB i e he h1 h2 𝔅

/-- The ends of the pairs which remain after the first list, on the floors between `lo` and `hi`. -/
theorem mem_first (i : RCyl B W) (hi' : lo ≤ B.floor i.1.1 ∧ B.floor i.1.1 ≤ hi) (e : Ends B) (he : e ∈ (endPairs B a W).A) (h : e = neg i ∨ e = pos i) : e ∈ ((endPairs B a W).dropFreeAll 𝒞.fam K₁).A := by
  refine (EndPairs.mem_dropFreeAll _ _).2 ⟨he, fun j hj => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · have hj' := (L.mem₁ j).1 hj
    have h2 : e.1 ∈ connectedComponent j.1.1 := by
      rw [h1, ← L.fam_C hB j]; exact mem_connectedComponent
    have h3 : e.1 ∈ connectedComponent i.1.1 := by
      rcases h with rfl | rfl
      · exact mem_connectedComponent
      · exact i.2.1.2.2.1
    have h4 : i ≠ j := by rintro rfl; omega
    exact disjoint_left.1 (rcyl_disjoint hB h4) h3 h2
  · change e = (endPairs B a W).σ (𝒞.z₁ j) at h1
    have hj' := (L.mem₁ j).1 hj
    have h4 := floor_rcyl hB i
    have h5 := L.ne hB i
    have hf : B.floor e.1 = B.floor i.1.1 := by rcases h with rfl | rfl; exacts [rfl, h4]
    rcases L.σ_z₁ hB (a := a) j with ⟨b1, -, b3⟩ | ⟨b1, -, b3⟩ <;> rw [← h1, hf] at b3 <;> omega

include hG ha in
theorem z₂_mem (i : RCyl B W) (hi' : lo ≤ B.floor i.1.1 ∧ B.floor i.1.1 ≤ hi) : pos i ∈ (endPairs B a W).A := by
  have h1 := floor_rcyl hB i
  have h2 := L.hi_le
  have h3 := L.ne hB i
  have hp := pos_mem L.range.clopen i
  obtain ⟨y, hyW, hy⟩ := exists_iface_up L.range hp i.2.1.2.1 (by omega)
  exact ⟨hy.mem_nodalPts.1, ha _ y hy.1 hp hyW (by change B.IsDropped W (B.floor i.1.2); rw [h1]; exact i.2.2.2), hp⟩

/-- The two ends of a cylinder between `lo` and `hi`. -/
theorem ends_mid (i : RCyl B W) (hi' : lo ≤ B.floor i.1.1 ∧ B.floor i.1.1 ≤ hi) : 𝒞.z₁ i = neg i ∧ 𝒞.z₂ i = pos i := L.high i (by omega)

include hG ha in
/-- **The cylinders between `lo` and `hi`.** -/
theorem exists_cylHyp (𝔅 : BuildingDisks B) (hc : ∀ i, 𝒞.IsCyl 𝔅 k i) : ∃ up ℓ, CylHyp (W \ ⋃ i ∈ K₁, 𝒞.fam.C i) 𝔅.ends ((endPairs B a W).dropFreeAll 𝒞.fam K₁) 𝒞.fam up ℓ K₂ := by
  classical
  have hfin : Finite (Ends B) := (hB.finite_punct.union (NodedSurface.sigma Y).finite_nodalPts).to_subtype
  obtain ⟨g, hg⟩ := exists_injective_nat (Ends B)
  have hd := disjoint_left.1 hB.disjoint_punct
  have hA : ∀ e ∈ ((endPairs B a W).dropFreeAll 𝒞.fam K₁).A, e ∈ (endPairs B a W).A := fun e he => ((EndPairs.mem_dropFreeAll _ _).1 he).1
  have hσ : ((endPairs B a W).dropFreeAll 𝒞.fam K₁).σ = (endPairs B a W).σ := (EndPairs.dropFreeAll_eq _ _ _).1
  have hP := isPairing_endPairs (a := a) hB hG
  -- the partner of a puncture
  have k1 : ∀ e ∈ (endPairs B a W).A, e.1 ∈ B.posAll → ((endPairs B a W).σ e).1 ∈ B.negAll ∧ B.floor ((endPairs B a W).σ e).1 = B.floor e.1 + 1 := fun e he h =>
    have h1 := iface_of_node hB (endPairs_mem_nodes he) h
    ⟨Or.inr ⟨_, h1⟩, h1.2⟩
  have k2 : ∀ e ∈ (endPairs B a W).A, e.1 ∈ B.negAll → ((endPairs B a W).σ e).1 ∈ B.posAll := fun e he h =>
    Or.inr ⟨_, iface_of_node' hB (by rw [Sym2.eq_swap]; exact endPairs_mem_nodes he) h⟩
  have k3 : ∀ e ∈ (endPairs B a W).A, e.1 ∉ B.punct → ((endPairs B a W).σ e).1 ∉ B.punct := fun e he h h' => h (by
    have h1 := hP.mem e he
    have h2 := hP.invol e he
    rcases h' with h' | h'
    · have := (k1 _ h1 h').1; rw [h2] at this; exact Or.inr this
    · have := k2 _ h1 h'; rw [h2] at this; exact Or.inl this)
  refine ⟨fun e => e.1 ∈ B.posAll ∨ (e.1 ∉ B.punct ∧ g e < g ((endPairs B a W).σ e)), fun e => if e.1 ∈ B.punct then (B.floor e.1 : ℤ) else if g e < g ((endPairs B a W).σ e) then 0 else 1,
    ⟨fun e he => ?_, fun e he h => ?_⟩, L.nodup₂, fun i _ => (hc i).isCyl, fun i hi' => ?_, fun i hi' => ?_, fun i hi' => ?_, fun i hi' => ?_, fun i hi' => ?_, fun i hi' p hp => ⟨L.range.clopen.connectedComponent_subset (neg_mem i) (L.fam_C hB i ▸ hp), ?_⟩, fun i _ j _ h => L.fam_disj hB h,
    fun i _ e he h1 h2 => L.off hB i e (hA e he) h1 h2 𝔅⟩
  · have he' := hA e he
    rw [hσ, hP.invol e he']
    by_cases h1 : e.1 ∈ B.posAll
    · have h2 := (k1 e he' h1).1
      exact iff_of_false (fun h => h.elim (fun h => hd h h2) fun h => h.1 (Or.inr h2)) (not_not.2 (Or.inl h1))
    by_cases h2 : e.1 ∈ B.negAll
    · exact iff_of_true (Or.inl (k2 e he' h2)) fun h => h.elim h1 fun h => h.1 (Or.inr h2)
    have h3 : e.1 ∉ B.punct := fun h => h.elim h1 h2
    have h4 := k3 e he' h3
    have h5 : g ((endPairs B a W).σ e) ≠ g e := fun h => hP.ne e he' (hg h)
    constructor
    · rintro (h | h)
      · exact absurd (Or.inl h) h4
      · rintro (h' | h')
        · exact h1 h'
        · exact absurd h.2 (not_lt.2 h'.2.le)
    · exact fun h => Or.inr ⟨h4, lt_of_le_of_ne (not_lt.1 fun h' => h (Or.inr ⟨h3, h'⟩)) h5⟩
  · have he' := hA e he
    rw [hσ]
    rcases h with h | ⟨h, h'⟩
    · obtain ⟨h1, h2⟩ := k1 e he' h
      have p1 : e.1 ∈ B.punct := Or.inl h
      have p2 : ((endPairs B a W).σ e).1 ∈ B.punct := Or.inr h1
      rw [if_pos p1, if_pos p2, h2]
      push_cast; omega
    · rw [if_neg h, if_pos h', if_neg (k3 e he' h), hP.invol e he', if_neg (not_lt.2 h'.le)]
      exact zero_lt_one
  · have h1 := (L.mem₂ i).1 hi'
    exact L.mem_first hB i h1 _ (L.z₁_mem hB hG ha i) (Or.inl (L.ends_mid hB i h1).1)
  · have h1 := (L.mem₂ i).1 hi'
    change 𝒞.z₂ i ∈ _
    rw [(L.ends_mid hB i h1).2]
    exact L.mem_first hB i h1 _ (L.z₂_mem hB hG ha i h1) (Or.inr rfl)
  · change ¬ ((𝒞.z₁ i).1 ∈ B.posAll ∨ ((𝒞.z₁ i).1 ∉ B.punct ∧ _))
    rw [(L.ends_mid hB i ((L.mem₂ i).1 hi')).1]
    exact fun h => h.elim (fun h => hd h i.2.1.1) fun h => h.1 (Or.inr i.2.1.1)
  · change (𝒞.z₂ i).1 ∈ B.posAll ∨ _
    rw [(L.ends_mid hB i ((L.mem₂ i).1 hi')).2]
    exact Or.inl i.2.1.2.1
  · obtain ⟨h1, h2⟩ := L.ends_mid hB i ((L.mem₂ i).1 hi')
    have h3 : (𝒞.fam.e₁ i).1 = i.1.1 := congrArg Subtype.val h1
    have h4 : (𝒞.fam.e₂ i).1 = i.1.2 := congrArg Subtype.val h2
    have p1 : i.1.1 ∈ B.punct := Or.inr i.2.1.1
    have p2 : i.1.2 ∈ B.punct := Or.inl i.2.1.2.1
    rw [h3, h4, if_pos p1, if_pos p2, floor_rcyl hB]
  · simp only [mem_iUnion, not_exists]
    intro j hj hpj
    have h1 := (L.mem₂ i).1 hi'
    have h2 := (L.mem₁ j).1 hj
    exact disjoint_left.1 (L.fam_disj hB (i := i) (j := j) (by rintro rfl; omega)) hp hpj

/-- **The part which remains consists of the kept floors.** -/
theorem part_eq : 𝒞.part W K₁ K₂ = {x | x ∈ W ∧ B.Kept W (B.floor x)} := by
  have h1 : ∀ (K : List (RCyl B W)) x, x ∈ ⋃ i ∈ K, 𝒞.fam.C i → ¬ B.Kept W (B.floor x) := fun K x hx => by
    simp only [mem_iUnion] at hx
    obtain ⟨i, -, hx⟩ := hx
    rw [L.fam_C hB] at hx
    rw [hB.floor_component hx]; exact i.2.2.2
  ext x
  refine ⟨fun h => ⟨h.1.1, ?_⟩, fun h => ⟨⟨h.1, fun h' => h1 _ x h' h.2⟩, fun h' => h1 _ x h' h.2⟩⟩
  by_contra hk
  obtain ⟨i, hx⟩ := exists_rcyl hB L.range.clopen h.1.1 hk
  rw [← L.fam_C hB] at hx
  by_cases h2 : i ∈ K₁
  · exact h.1.2 (mem_biUnion h2 hx)
  · exact h.2 (mem_biUnion (s := {i | i ∈ K₂}) ((L.mem_or i).resolve_left h2) hx)

include hG ha in
/-- The ends which remain lie on kept floors. -/
theorem kept_of_rest (𝔅 : BuildingDisks B) (hc : ∀ i, 𝒞.IsCyl 𝔅 k i) {e : Ends B} (he : e ∈ (𝒞.rest a W K₁ K₂).A) : e ∈ (endPairs B a W).A ∧ B.Kept W (B.floor e.1) ∧ ∀ j ∈ K₁, e ≠ (endPairs B a W).σ (𝒞.z₁ j) := by
  obtain ⟨h1, h2⟩ := (EndPairs.mem_dropAll K₂).1 he
  obtain ⟨h3, h4⟩ := (EndPairs.mem_dropFreeAll _ _).1 h1
  refine ⟨h3, ?_, fun j hj => (h4 j hj).2⟩
  by_contra hk
  obtain ⟨i, hx⟩ := exists_rcyl hB L.range.clopen h3.2.2 hk
  have h5 := rcyl_special hB i hx (Or.inr h3.1)
  have h6 : e = 𝒞.z₁ i ∨ e = 𝒞.z₂ i := by
    rcases L.partner₁ hB i with ⟨-, a1, a2, -⟩ | ⟨-, a1, a2, -⟩ <;> rw [a1, a2] <;> rcases h5 with h5 | h5
    · exact Or.inr (Subtype.ext h5)
    · exact Or.inl (Subtype.ext h5)
    · exact Or.inl (Subtype.ext h5)
    · exact Or.inr (Subtype.ext h5)
  by_cases hi' : i ∈ K₁
  · rcases h6 with h6 | h6
    · exact (h4 i hi').1 h6
    · obtain ⟨L', M, hK⟩ := List.append_of_mem hi'
      obtain ⟨j, hj, h7⟩ := (L.freeCylHyp hB hG ha 𝔅 hc).order L' i M hK (show 𝒞.z₂ i ∈ _ from h6 ▸ h3)
      exact (h4 j (hK ▸ List.mem_append_left _ hj)).2 (h6.trans h7)
  · have h7 : i ∈ K₂ := (L.mem_or i).resolve_left hi'
    exact h6.elim (h2 i h7).1 (h2 i h7).2

end Lists

/-! ## The chains -/

section Chain

variable {lo hi : ℕ} {𝒞 : CylCoords B (RCyl B W)} {K₁ K₂ : List (RCyl B W)}

theorem nodal_of_at_ne {z : (NodedSurface.sigma Y).S} (h : a.at' z ≠ 0) : z ∈ (NodedSurface.sigma Y).nodalPts :=
  nodal_piece.2 (by by_contra hn; exact h (dif_neg hn))

theorem endPairs_c (e : Ends B) : (endPairs B a W).c e = a.at' e.1 := rfl

theorem _root_.SFT.EndChain.mem_left {S E ι : Type} {𝔓 : EndPairs E} {𝒵 : CylFamily S E ι} {e e' : E} {c : ℂ} {l : List ι} (h : EndChain 𝔓 𝒵 e e' c l) : e ∈ 𝔓.A := by
  induction h with
  | base he => exact he
  | up _ _ ih => exact ih
  | down _ _ ih => exact ih

/-- A chain which begins at a nodal pair inside a floor is this pair. -/
theorem chain_node (L : Lists B W l₀ h₀ lo hi 𝒞 K₁ K₂) (hB : B.IsBuilding κ δ) {e e' : Ends B} {c : ℂ} {l : List (RCyl B W)} (h : EndChain (endPairs B a W) 𝒞.fam e e' c l) (he : e.1 ∉ B.punct) : e' = (endPairs B a W).σ e ∧ c = a.at' e.1 := by
  have h3 := endPairs_mem_nodes h.mem_left
  have hp : ∀ i : RCyl B W, ∀ z : Ends B, z = neg i ∨ z = pos i → z ≠ (endPairs B a W).σ e := by
    rintro i z hz h1
    rw [← h1] at h3
    rcases hz with rfl | rfl
    · exact he (Or.inl (Or.inr ⟨_, iface_of_node' hB h3 i.2.1.1⟩))
    · exact he (Or.inr (Or.inr ⟨_, iface_of_node hB (by rw [Sym2.eq_swap]; exact h3) i.2.1.2.1⟩))
  have hz : ∀ i : RCyl B W, (𝒞.fam.e₁ i = neg i ∨ 𝒞.fam.e₁ i = pos i) ∧ (𝒞.fam.e₂ i = neg i ∨ 𝒞.fam.e₂ i = pos i) := fun i => by
    change (𝒞.z₁ i = _ ∨ 𝒞.z₁ i = _) ∧ (𝒞.z₂ i = _ ∨ 𝒞.z₂ i = _)
    rcases L.partner₁ hB i with ⟨-, a1, a2, -⟩ | ⟨-, a1, a2, -⟩ <;> rw [a1, a2] <;> simp
  induction h with
  | base he => exact ⟨rfl, rfl⟩
  | up i h ih => exact absurd ih.1 (hp i _ (hz i).1)
  | down i h ih => exact absurd ih.1 (hp i _ (hz i).2)

/-- **A chain which begins at a positive puncture on a kept floor goes up**, and its constant is the product of the constants. -/
theorem chain_iface (L : Lists B W l₀ h₀ lo hi 𝒞 K₁ K₂) (hB : B.IsBuilding κ δ) (hG : GluePart a W) (hs : ∀ i, 𝒞.s i ^ 2 = Λ i.1.1 i.1.2) {e e' : Ends B} {c : ℂ} {l : List (RCyl B W)} (h : EndChain (endPairs B a W) 𝒞.fam e e' c l) (he : e.1 ∈ B.posAll) (hk : B.Kept W (B.floor e.1)) (hc : c ≠ 0) :
    ChainConst B W a Λ e.1 e'.1 c := by
  have hd := disjoint_left.1 hB.disjoint_punct
  induction h with
  | base he' => exact .base he'.2.2 hk (iface_of_node hB (endPairs_mem_nodes he') he) ((isPairing_endPairs hB hG).mem _ he').2.2
  | @up c l i h ih =>
    have h1 := (div_ne_zero_iff.1 hc).1
    have h2 := ih (left_ne_zero_of_mul h1)
    have h3 : (endPairs B a W).c (𝒞.fam.e₂ i) ≠ 0 := right_ne_zero_of_mul h1
    obtain ⟨R, hR⟩ := h2.chain
    rcases L.partner₁ hB i with ⟨-, a1, a2, -⟩ | ⟨-, a1, a2, -⟩
    · exact absurd hR.mem_right.2 (hd (show (𝒞.fam.e₁ i).1 ∈ B.posAll from (congrArg Subtype.val a1 : (𝒞.z₁ i).1 = _) ▸ i.2.1.2.1))
    · have e1 : 𝒞.fam.e₁ i = neg i := a1
      have e2 : 𝒞.fam.e₂ i = pos i := a2
      rw [e1] at h2
      rw [e2] at h3 ⊢
      have h4 : pos i ∈ (endPairs B a W).A := ⟨nodal_of_at_ne h3, h3, pos_mem L.range.clopen i⟩
      have e3 : 𝒞.fam.s i ^ 2 = Λ i.1.1 i.1.2 := hs i
      rw [e3]
      exact .step h2 i.2.2.2 i.2.1 (iface_of_node hB (endPairs_mem_nodes h4) i.2.1.2.1) ((isPairing_endPairs hB hG).mem _ h4).2.2
  | @down c l i h ih =>
    exfalso
    have h1 := (div_ne_zero_iff.1 hc).1
    have h2 := ih (left_ne_zero_of_mul h1)
    obtain ⟨R, hR⟩ := h2.chain
    rcases L.partner₁ hB i with ⟨h0, a1, a2, -⟩ | ⟨-, a1, a2, -⟩
    · have e2 : 𝒞.fam.e₂ i = neg i := a2
      rw [e2] at hR
      have h3 := (hR.floors hB).1
      have h4 := (L.le _ hk).1
      change _ < B.floor i.1.1 at h3
      omega
    · have e2 : 𝒞.fam.e₂ i = pos i := a2
      rw [e2] at hR
      exact hd i.2.1.2.1 hR.mem_right.2

end Chain

/-! ## The isomorphism -/

section Main

variable (D : DropGluing B W l₀ h₀ 𝔅 a k C 𝔅' a' k' ε Λ) (hB : B.IsBuilding κ δ) (hC : C.IsBuilding κ' δ')
include D hB

omit hB in
theorem gluePart : GluePart a W := ⟨D.isRange.clopen, fun z z' h h1 h2 => by
  by_contra h3
  exact h1 (D.cut z z' h h2 h3)⟩

omit hB in
theorem mem_range_iff {x : (NodedSurface.sigma Y).S} : x ∈ range ε ↔ x ∈ W ∧ B.Kept W (B.floor x) := by
  rw [D.drop.range]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, D.isRange.floor_le x h.1, h.2⟩⟩

omit hB in
theorem Λ_ne (q p : (NodedSurface.sigma Y).S) (hq : q ∈ W) (h : B.IsDropped W (B.floor q)) (hp : B.IsCylPair q p) : Λ q p ≠ 0 := by
  obtain ⟨-, -, d₁, d₂, -, h1, h2, h3, -⟩ := D.cyl q p hq h hp
  rw [← h3]; exact mul_ne_zero h1 h2

theorem chainConst_eq_zero {z q : (NodedSurface.sigma Y).S} {c : ℂ} (h : ChainConst B W a Λ z q c) (hc : c = 0) : B.IsIface z q ∧ a.at' z = 0 := h.eq_zero D.glued D.isRange.clopen (fun _ _ h => h.floor_eq hB) D.Λ_ne hc

/-- An interface pair of `C` with its chain. -/
theorem iface_chain {x y : (NodedSurface.sigma Y').S} (h : C.IsIface x y) : ChainConst B W a Λ (ε x) (ε y) (a'.at' x) := by
  obtain ⟨R, hR⟩ := (D.drop.iface x y).1 h
  obtain ⟨c, hc⟩ := exists_chainConst hR a Λ
  rwa [D.iface x y h c hc]

/-- The ends of the next kept floor. -/
theorem exists_iface_of_chain {z q : (NodedSurface.sigma Y).S} {R : Set (E2 × E2)} (h : Chain B W z q R) (hq : B.Kept W (B.floor q)) : ∃ x y, ε x = z ∧ ε y = q ∧ C.IsIface x y := by
  obtain ⟨x, rfl⟩ := D.mem_range_iff.2 ⟨h.mem_left.1, h.mem_left.2.1⟩
  obtain ⟨y, rfl⟩ := D.mem_range_iff.2 ⟨h.mem_right.1, hq⟩
  exact ⟨x, y, rfl, rfl, (D.drop.iface x y).2 ⟨R, h⟩⟩

variable {lo hi : ℕ} {𝒞 : CylCoords B (RCyl B W)} {K₁ K₂ : List (RCyl B W)} (L : Lists B W l₀ h₀ lo hi 𝒞 K₁ K₂) (hc : ∀ i, 𝒞.IsCyl 𝔅 k i) (hs : ∀ i, 𝒞.s i ^ 2 = Λ i.1.1 i.1.2)
include hC L hc

/-- **The ends which remain are the nodal points of `C` which are glued.** -/
theorem mem_rest_iff (e : Ends B) : e ∈ (𝒞.rest a W K₁ K₂).A ↔ ∃ z ∈ (NodedSurface.sigma Y').nodalPts, a'.at' z ≠ 0 ∧ ε z = e.1 := by
  have hd := disjoint_left.1 hB.disjoint_punct
  have inj := D.emb.injective
  constructor
  · intro he
    obtain ⟨h1, h2, h3⟩ := L.kept_of_rest hB D.gluePart D.glued 𝔅 hc he
    have hn := endPairs_mem_nodes h1
    have hyW := ((isPairing_endPairs hB D.gluePart).mem _ h1).2.2
    set y := ((endPairs B a W).σ e).1 with hy
    rcases hB.floor_node _ _ hn with h4 | h4 | h4
    · obtain ⟨z, hz⟩ := D.mem_range_iff.2 ⟨h1.2.2, h2⟩
      obtain ⟨z', hz'⟩ := (D.mem_range_iff (x := y)).2 ⟨hyW, h4 ▸ h2⟩
      have h5 : C.IsNode z z' := (D.drop.node z z').2 (by rw [hz, hz']; exact ⟨hn, h4⟩)
      exact ⟨z, ⟨_, h5.1, Sym2.mem_mk_left _ _⟩, by rw [D.node z z' h5, hz]; exact h1.2.1, hz⟩
    · -- the pair goes up
      classical
      by_cases hex : ∃ i, B.floor e.1 < i ∧ B.Kept W i
      · obtain ⟨h5, h6⟩ := Nat.find_spec hex
        obtain ⟨q, R, hR, hf⟩ := D.isRange.exists_chain_up hB h1.2.2 (Or.inr ⟨_, h4⟩) h2 h5 (by obtain ⟨x, hxW, hx, -⟩ := h6; exact hx ▸ D.isRange.floor_le x hxW) fun j j1 j2 j3 => Nat.find_min hex j2 ⟨j1, j3⟩
        obtain ⟨z, z', hz, rfl, h7⟩ := D.exists_iface_of_chain hB hR (hf ▸ h6)
        exact ⟨z, h7.mem_nodalPts.1, fun h0 => h1.2.1 (hz ▸ (D.chainConst_eq_zero hB (D.iface_chain hB h7) h0).2), hz⟩
      · exfalso
        have h5 := h4.2
        have h6 : B.IsDropped W (B.floor y) := fun hk => hex ⟨_, by omega, hk⟩
        have h7 : ¬ B.floor e.1 < hi := fun h => hex ⟨_, h, L.kept_hi⟩
        have h8 := L.lo_le_hi hB
        obtain ⟨j, hj⟩ := exists_rcyl hB L.range.clopen hyW h6
        have hf := hB.floor_component hj
        have hj2 : y = j.1.1 := (rcyl_special hB j hj (Or.inr h4.mem_nodalPts.2)).resolve_right fun h => hd (h ▸ j.2.1.2.1) (Or.inr ⟨_, h4⟩ : y ∈ B.negAll)
        refine h3 j ((L.mem₁ j).2 (Or.inr (by omega))) ?_
        rw [(L.high j (by omega)).1]
        refine (endPairs_σ_eq ?_).symm
        change s(j.1.1, e.1) ∈ _
        rw [← hj2, Sym2.eq_swap]; exact h4.1
    · -- the pair goes down
      classical
      by_cases hex : ∃ i, i < B.floor e.1 ∧ B.Kept W i
      · obtain ⟨i₀, h5, h6⟩ := hex
        let m := Nat.findGreatest (fun i => i < B.floor e.1 ∧ B.Kept W i) (B.floor e.1)
        have hm : m < B.floor e.1 ∧ B.Kept W m := Nat.findGreatest_spec (P := fun i => i < B.floor e.1 ∧ B.Kept W i) h5.le ⟨h5, h6⟩
        obtain ⟨p, R, hR, hf⟩ := D.isRange.exists_chain_down hB h1.2.2 (Or.inr ⟨_, h4⟩) hm.2 hm.1 fun j j1 j2 j3 => absurd (Nat.le_findGreatest (P := fun i => i < B.floor e.1 ∧ B.Kept W i) j2.le ⟨j2, j3⟩) (not_le.2 j1)
        obtain ⟨z, z', rfl, hz, h7⟩ := D.exists_iface_of_chain hB hR h2
        refine ⟨z', h7.mem_nodalPts.2, fun h0 => h1.2.1 ?_, hz⟩
        rw [← a'.at_eq_of_mem_nodes h7.1] at h0
        obtain ⟨h8, h9⟩ := D.chainConst_eq_zero hB (D.iface_chain hB h7) h0
        rw [← hz, ← a.at_eq_of_mem_nodes h8.1]; exact h9
      · exfalso
        have h5 := h4.2
        have h6 : B.IsDropped W (B.floor y) := fun hk => hex ⟨_, by omega, hk⟩
        have h7 : ¬ lo < B.floor e.1 := fun h => hex ⟨_, h, L.kept_lo⟩
        obtain ⟨j, hj⟩ := exists_rcyl hB L.range.clopen hyW h6
        have hf := hB.floor_component hj
        have hj2 : y = j.1.2 := (rcyl_special hB j hj (Or.inr h4.mem_nodalPts.1)).resolve_left fun h => hd (Or.inr ⟨_, h4⟩ : y ∈ B.posAll) (h ▸ j.2.1.1)
        refine h3 j ((L.mem₁ j).2 (Or.inl (by omega))) ?_
        rw [(L.low j (by omega)).1]
        refine (endPairs_σ_eq ?_).symm
        change s(j.1.2, e.1) ∈ _
        rw [← hj2]; exact h4.1
  · rintro ⟨z, ⟨e₀, hz, hz0⟩, h0, h1⟩
    obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.1 hz0
    obtain ⟨heW, hk⟩ : e.1 ∈ W ∧ B.Kept W (B.floor e.1) := by rw [← h1]; exact D.mem_range_iff.1 (mem_range_self z)
    have hcomp : ∀ i : RCyl B W, e.1 ∉ connectedComponent i.1.1 := fun i hi' => i.2.2.2 (by rw [← hB.floor_component hi']; exact hk)
    have hne : ∀ i, e ≠ 𝒞.z₁ i ∧ e ≠ 𝒞.z₂ i := fun i => by
      have b1 : e ≠ neg i := fun h => hcomp i (by rw [h]; exact mem_connectedComponent)
      have b2 : e ≠ pos i := fun h => hcomp i (by rw [h]; exact i.2.1.2.2.1)
      rcases L.partner₁ hB i with ⟨-, a1, a2, -⟩ | ⟨-, a1, a2, -⟩ <;> rw [a1, a2]
      exacts [⟨b2, b1⟩, ⟨b1, b2⟩]
    have key : a.at' e.1 ≠ 0 ∧ ∀ j ∈ K₁, e ≠ (endPairs B a W).σ (𝒞.z₁ j) := by
      rcases hC.floor_node _ _ hz with h4 | h4 | h4
      · have h5 : C.IsNode z z' := ⟨hz, h4⟩
        have h6 := (D.drop.node z z').1 h5
        rw [D.node z z' h5] at h0
        have h7 : e.1 ∉ B.punct := by
          rw [← h1]
          rintro (h | h)
          · have := (iface_of_node hB h6.1 h).2; have := h6.2; omega
          · have := (iface_of_node' hB (by rw [Sym2.eq_swap]; exact h6.1) h).2; have := h6.2; omega
        refine ⟨h1 ▸ h0, fun j _ h => ?_⟩
        rw [h] at h7
        rcases L.σ_z₁ hB (a := a) j with ⟨-, b, -⟩ | ⟨-, b, -⟩
        exacts [h7 (Or.inr b), h7 (Or.inl b)]
      · have h5 := D.iface_chain hB h4
        obtain ⟨R, hR⟩ := h5.chain
        have h6 := (hR.floors hB).1
        have h7 := (L.le _ (D.mem_range_iff.1 (mem_range_self z')).2).2
        rw [h1] at h5 h6 hR
        refine ⟨(h5.at_ne h0).1, fun j hj h => ?_⟩
        have h8 := (L.mem₁ j).1 hj
        rcases L.σ_z₁ hB (a := a) j with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> rw [← h] at b2 b3
        · exact hd hR.mem_left.2.2 b2
        · omega
      · have h5 := D.iface_chain hB h4
        obtain ⟨R, hR⟩ := h5.chain
        have h6 := (hR.floors hB).1
        have h7 := (L.le _ (D.mem_range_iff.1 (mem_range_self z')).2).1
        rw [a'.at_eq_of_mem_nodes hz] at h0
        rw [h1] at h5 h6 hR
        refine ⟨(h5.at_ne h0).2, fun j hj h => ?_⟩
        have h8 := (L.mem₁ j).1 hj
        rcases L.σ_z₁ hB (a := a) j with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> rw [← h] at b2 b3
        · omega
        · exact hd b2 hR.mem_right.2
    exact (EndPairs.mem_dropAll K₂).2 ⟨(EndPairs.mem_dropFreeAll _ _).2 ⟨⟨nodal_of_at_ne key.1, key.1, heW⟩, fun j hj => ⟨(hne j).1, key.2 j hj⟩⟩, fun i _ => hne i⟩

include hs in
/-- **The hypotheses of `CylCoords.exists_emb`.** -/
theorem isRemoval : CylCoords.IsRemoval 𝒞 𝔅 a k W 𝔅' a' k' K₁ K₂ ε where
  emb := D.emb
  range := by rw [L.part_eq hB]; ext x; exact D.mem_range_iff
  mem z hz := by
    rcases hz with (hz | hz) | ⟨e, he, hz⟩
    · exact Or.inl (Or.inl ((D.drop.posAll z).2 hz))
    · exact Or.inl (Or.inr ((D.drop.negAll z).2 hz))
    · obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.1 hz
      rcases hC.floor_node _ _ he with h4 | h4 | h4
      · exact Or.inr ⟨_, ((D.drop.node z z').1 ⟨he, h4⟩).1, Sym2.mem_mk_left _ _⟩
      · exact Or.inl (Or.inl ((D.drop.posAll z).2 (Or.inr ⟨_, h4⟩)))
      · exact Or.inl (Or.inr ((D.drop.negAll z).2 (Or.inr ⟨_, h4⟩)))
  disc := D.disc
  zero_mem z z' hz h0 h1 h2 := by
    rw [L.part_eq hB]
    refine ⟨h1, ?_⟩
    by_contra hk
    exact D.glued z z' hz h1 h2 hk h0
  zero x y := by
    constructor
    · rintro ⟨h1, h2⟩
      rcases hC.floor_node _ _ h1 with h4 | h4 | h4
      · exact ⟨((D.drop.node x y).1 ⟨h1, h4⟩).1, by rw [← D.node x y ⟨h1, h4⟩]; exact h2⟩
      · obtain ⟨h5, h6⟩ := D.chainConst_eq_zero hB (D.iface_chain hB h4) h2
        exact ⟨h5.1, h6⟩
      · rw [a'.at_eq_of_mem_nodes h1] at h2
        obtain ⟨h5, h6⟩ := D.chainConst_eq_zero hB (D.iface_chain hB h4) h2
        exact ⟨by rw [Sym2.eq_swap]; exact h5.1, by rw [← a.at_eq_of_mem_nodes h5.1]; exact h6⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨wx, kx⟩ := D.mem_range_iff.1 (mem_range_self x)
      obtain ⟨wy, ky⟩ := D.mem_range_iff.1 (mem_range_self y)
      rcases hB.floor_node _ _ h1 with h4 | h4 | h4
      · have h5 := (D.drop.node x y).2 ⟨h1, h4⟩
        exact ⟨h5.1, by rw [D.node x y h5]; exact h2⟩
      · have h5 := (D.drop.iface x y).2 ⟨_, .base wx kx h4 wy⟩
        exact ⟨h5.1, by rw [D.iface x y h5 _ (.base wx kx h4 wy)]; exact h2⟩
      · have h5 := (D.drop.iface y x).2 ⟨_, .base wy ky h4 wx⟩
        exact ⟨by rw [Sym2.eq_swap]; exact h5.1, by rw [← a'.at_eq_of_mem_nodes h5.1, D.iface y x h5 _ (.base wy ky h4 wx), a.at_eq_of_mem_nodes h4.1]; exact h2⟩
  ends := D.mem_rest_iff hB hC L hc
  chain z z' h h0 := by
    have key : ∀ x x', C.IsIface x x' → a'.at' x ≠ 0 → ∀ (e e' : Ends B) (c : ℂ) (l : List (RCyl B W)), e.1 = ε x → e' ∈ (𝒞.rest a W K₁ K₂).A → c ≠ 0 → EndChain (endPairs B a W) 𝒞.fam e e' c l → e'.1 = ε x' ∧ c = a'.at' x := by
      intro x x' h1 _ e e' c l h2 h3 h4 h5
      have h6 := chain_iface L hB D.gluePart hs h5 (by rw [h2]; exact (D.drop.posAll x).2 (Or.inr ⟨_, h1⟩)) (by rw [h2]; exact (D.mem_range_iff.1 (mem_range_self x)).2) h4
      obtain ⟨h9, h7, -⟩ := L.kept_of_rest hB D.gluePart D.glued 𝔅 hc h3
      obtain ⟨y, hy⟩ := D.mem_range_iff.2 ⟨h9.2.2, h7⟩
      rw [h2, ← hy] at h6
      obtain ⟨R, hR⟩ := h6.chain
      have h8 : C.IsIface x y := (D.drop.iface x y).2 ⟨R, hR⟩
      obtain rfl := h8.eq_right h1
      exact ⟨hy.symm, (D.iface _ _ h8 _ h6).symm⟩
    rcases hC.floor_node _ _ h with h4 | h4 | h4
    · refine ⟨z, z', rfl, fun e e' c l h2 _ _ h5 => ?_⟩
      have h6 := (D.drop.node z z').1 ⟨h, h4⟩
      have h7 : e.1 ∉ B.punct := by
        rw [h2]
        rintro (h | h)
        · have := (iface_of_node hB h6.1 h).2; have := h6.2; omega
        · have := (iface_of_node' hB (by rw [Sym2.eq_swap]; exact h6.1) h).2; have := h6.2; omega
      obtain ⟨h8, h9⟩ := chain_node L hB h5 h7
      refine ⟨?_, by rw [h9, h2, D.node z z' ⟨h, h4⟩]⟩
      have h10 := endPairs_mem_nodes h5.mem_left
      rw [← h8, h2] at h10
      exact eq_of_nodes h10 h6.1
    · exact ⟨z, z', rfl, key z z' h4 h0⟩
    · exact ⟨z', z, Sym2.eq_swap, key z' z h4 (by rw [← a'.at_eq_of_mem_nodes h]; exact h0)⟩

omit L hc in
/-- **The trivial floors may be removed before or after the gluing.** Let `W` be a range of floors of `B` such that no glued pair has only one point in `W` and the pairs inside `W` next to the removed floors are glued. The surface glued from the domain of `C`, that is, from `W` without the trivial floors, is the part
over `W` of the surface glued from the domain of `B`; the nodal pairs inside this part correspond. Off the necks the embedding is the inclusion, and a puncture at which nothing is glued in `C` goes to the far end of the row of removed cylinders. -/
theorem exists_emb (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c)) :
    ∃ Φ : (MultiDisks.glued 𝔅'.𝒟 a' hk').S → (MultiDisks.glued 𝔅.𝒟 a hk).S, NodedSurface.IsEmb (X := MultiDisks.glued 𝔅.𝒟 a hk) (Y := MultiDisks.glued 𝔅'.𝒟 a' hk') Φ ∧
      range Φ = MultiDisks.proj 𝔅.𝒟 a hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 a) ∧ (∀ ζ ζ', s(Φ ζ, Φ ζ') ∈ (MultiDisks.glued 𝔅.𝒟 a hk).nodes ↔ s(ζ, ζ') ∈ (MultiDisks.glued 𝔅'.𝒟 a' hk').nodes) ∧
      (∀ p ∈ MultiDisks.dom 𝔅'.𝒟 a', ε p ∈ MultiDisks.dom 𝔅.𝒟 a → Φ (MultiDisks.proj 𝔅'.𝒟 a' hk' p) = MultiDisks.proj 𝔅.𝒟 a hk (ε p)) ∧
      ∀ x ∈ MultiDisks.dom 𝔅'.𝒟 a', x ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts → ∃ p ∈ MultiDisks.dom 𝔅.𝒟 a, FarEnd B W (ε x) p ∧ Φ (MultiDisks.proj 𝔅'.𝒟 a' hk' x) = MultiDisks.proj 𝔅.𝒟 a hk p := by
  classical
  obtain ⟨lo, hi, h1, h2, h3⟩ := exists_lo_hi D.isRange D.drop
  obtain ⟨𝒞, hc, c1, c2, hs⟩ := D.exists_coords lo
  obtain ⟨K₁, m1, m2, m3⟩ := exists_list (W := W) hB (fun f => f < lo ∨ hi < f) fun f => if f < lo then f else h₀ - f
  obtain ⟨K₂, n1, n2, -⟩ := exists_list (W := W) hB (fun f => lo ≤ f ∧ f ≤ hi) fun f => f
  have L : Lists B W l₀ h₀ lo hi 𝒞 K₁ K₂ := ⟨D.isRange, h1, h2, h3, c1, c2, m1, n1, m2, n2, m3⟩
  obtain ⟨up, ℓ, h4⟩ := L.exists_cylHyp hB D.gluePart D.glued 𝔅 hc
  exact CylCoords.exists_emb hB hk D.gluePart hC hk' (D.isRemoval hB hC L hc hs) (fun i _ => hc i) (fun i _ => hc i) (L.freeCylHyp hB D.gluePart D.glued 𝔅 hc) h4 .refl fun i _ p hp => by
    rcases L.partner₁ hB i with ⟨-, a1, a2, y, ⟨hy, -⟩, -⟩ | ⟨-, a1, a2, y, ⟨hy, -⟩, -⟩ <;> rw [a2] at hp <;> rw [a1]
    · have h5 : (endPairs B a W).σ (pos i) = ⟨y, Or.inr hy.mem_nodalPts.2⟩ := endPairs_σ_eq hy.1
      rw [h5]; exact .down hy i.2.1 i.2.2.1 i.2.2.2 hp
    · have h5 : (endPairs B a W).σ (neg i) = ⟨y, Or.inr hy.mem_nodalPts.1⟩ := endPairs_σ_eq (by rw [Sym2.eq_swap]; exact hy.1)
      rw [h5]; exact .up hy i.2.1 i.2.2.1 i.2.2.2 hp

end Main

end DropGluing

end SFT

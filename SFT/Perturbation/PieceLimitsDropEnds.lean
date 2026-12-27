import SFT.Perturbation.PieceLimitsDropIso

/-!
# The glued surface of a building without its trivial floors: the punctures

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3 and Section 17.

Let `C` arise from a range `W` of floors of `B` by removing the floors of trivial cylinders. A puncture `x` of `C` at which nothing is glued may be glued in `B` to a row of removed cylinders which ends at a puncture `p` of `B` at which nothing is glued. Then `p` has the sign and the orbit of `x`, and every such `p`
over `W` arises from exactly one `x`.

* `FarEnd.pos`, `FarEnd.neg`: sign, orbit and floors of the far end.
* **`DropGluing.exists_emb_ends`**: the isomorphism of the surface glued from `C` with the part over `W` of the surface glued from `B` maps the punctures to the punctures, with their signs and orbits.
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

section Far

variable (hB : B.IsBuilding κ δ)
include hB

theorem not_pos_neg {z : (NodedSurface.sigma Y).S} (h : z ∈ B.posAll) (h' : z ∈ B.negAll) : False := disjoint_left.1 hB.disjoint_punct h h'

/-- The far end of a positive puncture. -/
theorem FarEnd.pos (hW : IsClopen W) {z p : (NodedSurface.sigma Y).S} (h : FarEnd B W z p) (hz : z ∈ B.posAll) (hzW : z ∈ W) :
    p ∈ B.posAll ∧ p ∈ W ∧ B.orbit p = B.orbit z ∧ B.floor z ≤ B.floor p ∧ (∀ j, B.floor z < j → j ≤ B.floor p → B.IsDropped W j) ∧ (p = z ∨ B.IsDropped W (B.floor p)) := by
  induction h with
  | refl z => exact ⟨hz, hzW, rfl, le_rfl, fun j h1 h2 => absurd h1 (not_lt.2 h2), Or.inl rfl⟩
  | @up z q p p₁ h hc hq hd hp ih =>
    have h1 := hc.floor_eq hB
    have h2 := h.2
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih hc.2.1 (hW.connectedComponent_subset hq hc.2.2.1)
    refine ⟨a1, a2, a3.trans ((hc.orbit_eq hB).trans (hB.orbit_iface _ _ h).symm), by omega, fun j h3 h4 => ?_, Or.inr ?_⟩
    · by_cases h5 : j = B.floor q
      · rw [h5]; exact hd
      · exact a5 j (by omega) h4
    · rcases a6 with rfl | a6
      · rw [h1]; exact hd
      · exact a6
  | @down z q p p₁ h hc hq hd hp ih => exact (not_pos_neg hB hz (Or.inr ⟨_, h⟩)).elim

/-- The far end of a negative puncture. -/
theorem FarEnd.neg (_hW : IsClopen W) {z p : (NodedSurface.sigma Y).S} (h : FarEnd B W z p) (hz : z ∈ B.negAll) (hzW : z ∈ W) :
    p ∈ B.negAll ∧ p ∈ W ∧ B.orbit p = B.orbit z ∧ B.floor p ≤ B.floor z ∧ (∀ j, B.floor p ≤ j → j < B.floor z → B.IsDropped W j) ∧ (p = z ∨ B.IsDropped W (B.floor p)) := by
  induction h with
  | refl z => exact ⟨hz, hzW, rfl, le_rfl, fun j h1 h2 => absurd h1 (not_le.2 h2), Or.inl rfl⟩
  | @up z q p p₁ h hc hq hd hp ih => exact (not_pos_neg hB (Or.inr ⟨_, h⟩) hz).elim
  | @down z q p p₁ h hc hq hd hp ih =>
    have h1 := hc.floor_eq hB
    have h2 := h.2
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih hc.1 hq
    refine ⟨a1, a2, a3.trans ((hc.orbit_eq hB).symm.trans (hB.orbit_iface _ _ h)), by omega, fun j h3 h4 => ?_, Or.inr ?_⟩
    · by_cases h5 : j = B.floor q
      · rw [h5]; exact hd
      · exact a5 j h3 (by omega)
    · rcases a6 with rfl | a6
      · exact hd
      · exact a6

/-- **The far end at which nothing is glued is unique.** -/
theorem FarEnd.unique (hW : IsClopen W) (glued : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∈ W → B.IsDropped W (B.floor z) → a.at' z ≠ 0) {z p p' : (NodedSurface.sigma Y).S}
    (h : FarEnd B W z p) (h' : FarEnd B W z p') (hzW : z ∈ W) (h0 : a.at' p = 0) (h0' : a.at' p' = 0) : p = p' := by
  have key : ∀ {z q}, s(q, z) ∈ (NodedSurface.sigma Y).nodes → z ∈ W → q ∈ W → B.IsDropped W (B.floor q) → a.at' z = 0 → False := fun h h1 h2 h3 h4 =>
    glued _ _ h h2 h1 h3 ((a.at_eq_of_mem_nodes h).trans h4)
  induction h with
  | refl z =>
    cases h' with
    | refl => rfl
    | up h hc hq hd _ => exact (key (by rw [Sym2.eq_swap]; exact h.1) hzW hq hd h0).elim
    | down h hc hq hd _ => exact (key h.1 hzW (hW.connectedComponent_subset hq hc.2.2.1) (by rw [IsDropped, hc.floor_eq hB]; exact hd) h0).elim
  | @up z q p p₁ h hc hq hd hp ih =>
    cases h' with
    | refl => exact (key (by rw [Sym2.eq_swap]; exact h.1) hzW hq hd h0').elim
    | up h2 hc2 hq2 hd2 hp2 =>
      obtain rfl := h.eq_right h2
      obtain rfl := hc.unique_right hB hc2
      exact ih hp2 (hW.connectedComponent_subset hq hc.2.2.1) h0
    | down h2 _ _ _ _ => exact (not_pos_neg hB (Or.inr ⟨_, h⟩) (Or.inr ⟨_, h2⟩)).elim
  | @down z q p p₁ h hc hq hd hp ih =>
    cases h' with
    | refl => exact (key h.1 hzW (hW.connectedComponent_subset hq hc.2.2.1) (by rw [IsDropped, hc.floor_eq hB]; exact hd) h0').elim
    | up h2 _ _ _ _ => exact (not_pos_neg hB (Or.inr ⟨_, h2⟩) (Or.inr ⟨_, h⟩)).elim
    | down h2 hc2 hq2 hd2 hp2 =>
      obtain rfl := h.eq_left h2
      obtain rfl := hc.unique_left hB hc2
      exact ih hp2 hq h0

/-- The row of removed cylinders which ends at a positive puncture begins at a kept floor. -/
theorem exists_far_pos (hW : B.IsRange W l₀ h₀) {i : ℕ} (hi : B.Kept W i) {p₁ : (NodedSurface.sigma Y).S} (m : ℕ) : ∀ p ∈ W, p ∈ B.posAll → B.floor p = m → i ≤ m → FarEnd B W p p₁ →
    ∃ z ∈ W, z ∈ B.posAll ∧ B.Kept W (B.floor z) ∧ FarEnd B W z p₁ := by
  induction m with
  | zero => exact fun p hp hpp h0 h1 h => ⟨p, hp, hpp, by rw [show B.floor p = i by omega]; exact hi, h⟩
  | succ m ih =>
    intro p hp hpp h0 h1 h
    by_cases hk : B.Kept W (B.floor p)
    · exact ⟨p, hp, hpp, hk, h⟩
    obtain ⟨q, hc⟩ := exists_cylPair_left hB hpp (isTrivialCyl_of_dropped hp hk)
    have hf := hc.floor_eq hB
    have hq : q ∈ W := hW.clopen.connectedComponent_subset hp (connectedComponent_eq hc.2.2.1 ▸ mem_connectedComponent)
    have h2 : i ≠ m + 1 := fun h => hk (by rw [h0, ← h]; exact hi)
    obtain ⟨x, hx, h3, -⟩ := id hi
    have h4 := hW.floor_ge x hx
    obtain ⟨z, hz, hzq⟩ := exists_iface_down hW hq hc.1 (by omega)
    have h5 := hzq.2
    exact ih z hz (Or.inr ⟨_, hzq⟩) (by omega) (by omega) (.up hzq hc hq (by rw [IsDropped, ← hf]; exact hk) h)

/-- The row of removed cylinders which ends at a negative puncture begins at a kept floor. -/
theorem exists_far_neg (hW : B.IsRange W l₀ h₀) {i : ℕ} (hi : B.Kept W i) {p₁ : (NodedSurface.sigma Y).S} (m : ℕ) : ∀ p ∈ W, p ∈ B.negAll → B.floor p + m = i → FarEnd B W p p₁ →
    ∃ z ∈ W, z ∈ B.negAll ∧ B.Kept W (B.floor z) ∧ FarEnd B W z p₁ := by
  induction m with
  | zero => exact fun p hp hpp h0 h => ⟨p, hp, hpp, by rw [show B.floor p = i by omega]; exact hi, h⟩
  | succ m ih =>
    intro q hq hqq h0 h
    by_cases hk : B.Kept W (B.floor q)
    · exact ⟨q, hq, hqq, hk, h⟩
    obtain ⟨p, hc⟩ := exists_cylPair_right hB hqq (isTrivialCyl_of_dropped hq hk)
    have hf := hc.floor_eq hB
    have hp : p ∈ W := hW.clopen.connectedComponent_subset hq hc.2.2.1
    obtain ⟨x, hx, h3, -⟩ := id hi
    have h4 := hW.floor_le x hx
    obtain ⟨z, hz, hzq⟩ := exists_iface_up hW hp hc.2.1 (by omega)
    have h5 := hzq.2
    exact ih z hz (Or.inr ⟨_, hzq⟩) (by omega) (.down hzq hc hq hk h)

end Far

section Main

variable (hB : B.IsBuilding κ δ)
include hB

/-- A special point in the domain of the gluing map is not glued. -/
theorem at_eq_zero_of_dom {x : (NodedSurface.sigma Y).S} (hx : x ∈ MultiDisks.dom 𝔅.𝒟 a) : a.at' x = 0 := by
  by_cases h : x ∈ (NodedSurface.sigma Y).nodalPts
  · exact (MultiDisks.nodal_mem_dom_iff h).1 hx
  · by_contra h1; exact h (nodal_of_at_ne h1)

/-- A special point at which nothing is glued lies in the domain of the gluing map. -/
theorem mem_dom_of_at {𝔅 : BuildingDisks B} {x : (NodedSurface.sigma Y).S} (hx : x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (h0 : a.at' x = 0) : x ∈ MultiDisks.dom 𝔅.𝒟 a := by
  by_cases h : x ∈ (NodedSurface.sigma Y).nodalPts
  · exact (MultiDisks.nodal_mem_dom_iff h).2 h0
  · rcases hx with (h1 | h1) | h1
    · rcases h1 with h1 | ⟨y, h1⟩
      · exact MultiDisks.core_subset_dom (𝔅.free_subset_core _ (Or.inr h1))
      · exact absurd ⟨_, h1.1, Sym2.mem_mk_left _ _⟩ h
    · rcases h1 with h1 | ⟨y, h1⟩
      · exact MultiDisks.core_subset_dom (𝔅.free_subset_core _ (Or.inl (Or.inl h1)))
      · exact absurd ⟨_, h1.1, Sym2.mem_mk_right _ _⟩ h
    · exact absurd h1 h

variable (D : DropGluing B W l₀ h₀ 𝔅 a k C 𝔅' a' k' ε Λ) (hC : C.IsBuilding κ' δ')
include D hC

/-- Every positive puncture over `W` at which nothing is glued is a far end. -/
theorem exists_far_pos' {p : (NodedSurface.sigma Y).S} (hp : p ∈ B.posAll) (hpW : p ∈ W) (h0 : a.at' p = 0) : ∃ x ∈ C.posAll, a'.at' x = 0 ∧ FarEnd B W (ε x) p := by
  obtain ⟨lo, hi, h1, h2, h3⟩ := exists_lo_hi D.isRange D.drop
  have hW := D.isRange
  obtain ⟨x₁, hx₁, hx₁', -⟩ := id h1
  have hle : lo ≤ B.floor p := by
    by_contra h4
    have h5 := hW.floor_le x₁ hx₁
    obtain ⟨y, hy, hpy⟩ := exists_iface_up hW hpW hp (by omega)
    exact D.glued p y hpy.1 hpW hy (fun hk => h4 (h3 _ hk).1) h0
  obtain ⟨z, a1, a2, a3, a4⟩ := exists_far_pos hB hW h1 (p₁ := p) _ p hpW hp rfl hle (.refl p)
  obtain ⟨x, rfl⟩ := D.mem_range_iff.2 ⟨a1, a3⟩
  have hx : x ∈ C.posAll := (D.drop.posAll x).1 a2
  refine ⟨x, hx, ?_, a4⟩
  by_contra h4
  obtain ⟨-, -, -, b1, b2, b3⟩ := FarEnd.pos hB hW.clopen a4 a2 a1
  obtain ⟨e, he, hxe⟩ := nodal_of_at_ne h4
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxe
  have hy : C.IsIface x y := iface_of_node hC he hx
  have h6 := D.iface_chain hB hy
  obtain ⟨R, hR⟩ := h6.chain
  have h7 := (hR.floors hB).1
  have h8 := (D.mem_range_iff.1 ⟨y, rfl⟩ : ε y ∈ W ∧ B.Kept W (B.floor (ε y)))
  have h9 := hW.floor_le _ h8.1
  rcases b3 with rfl | b3
  · exact (h6.at_ne h4).1 h0
  · by_cases h10 : B.floor p < h₀
    · obtain ⟨y', hy', hpy⟩ := exists_iface_up hW hpW hp h10
      exact D.glued p y' hpy.1 hpW hy' b3 h0
    · exact b2 _ h7 (by omega) h8.2

/-- Every negative puncture over `W` at which nothing is glued is a far end. -/
theorem exists_far_neg' {p : (NodedSurface.sigma Y).S} (hp : p ∈ B.negAll) (hpW : p ∈ W) (h0 : a.at' p = 0) : ∃ x ∈ C.negAll, a'.at' x = 0 ∧ FarEnd B W (ε x) p := by
  obtain ⟨lo, hi, h1, h2, h3⟩ := exists_lo_hi D.isRange D.drop
  have hW := D.isRange
  obtain ⟨x₁, hx₁, hx₁', -⟩ := id h2
  have hle : B.floor p ≤ hi := by
    by_contra h4
    have h5 := hW.floor_ge x₁ hx₁
    obtain ⟨y, hy, hpy⟩ := exists_iface_down hW hpW hp (by omega)
    exact D.glued p y (by rw [Sym2.eq_swap]; exact hpy.1) hpW hy (fun hk => h4 (h3 _ hk).2) h0
  obtain ⟨z, a1, a2, a3, a4⟩ := exists_far_neg hB hW h2 (p₁ := p) (hi - B.floor p) p hpW hp (by omega) (.refl p)
  obtain ⟨x, rfl⟩ := D.mem_range_iff.2 ⟨a1, a3⟩
  have hx : x ∈ C.negAll := (D.drop.negAll x).1 a2
  refine ⟨x, hx, ?_, a4⟩
  by_contra h4
  obtain ⟨-, -, -, b1, b2, b3⟩ := FarEnd.neg hB hW.clopen a4 a2 a1
  obtain ⟨e, he, hxe⟩ := nodal_of_at_ne h4
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxe
  have hy : C.IsIface y x := iface_of_node' hC (by rw [Sym2.eq_swap]; exact he) hx
  have h6 := D.iface_chain hB hy
  have h4' : a'.at' y ≠ 0 := by rwa [← a'.at_eq_of_mem_nodes he]
  obtain ⟨R, hR⟩ := h6.chain
  have h7 := (hR.floors hB).1
  have h8 := (D.mem_range_iff.1 ⟨y, rfl⟩ : ε y ∈ W ∧ B.Kept W (B.floor (ε y)))
  have h9 := hW.floor_ge _ h8.1
  rcases b3 with rfl | b3
  · exact (h6.at_ne h4').2 h0
  · by_cases h10 : l₀ < B.floor p
    · obtain ⟨y', hy', hpy⟩ := exists_iface_down hW hpW hp h10
      exact D.glued p y' (by rw [Sym2.eq_swap]; exact hpy.1) hpW hy' b3 h0
    · exact b2 _ (by omega) h7 h8.2

/-- **The isomorphism of the glued surfaces preserves the punctures**, with their signs and orbits. `Φ` is the embedding of `DropGluing.exists_emb`. -/
theorem exists_emb_ends (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c)) :
    ∃ Φ : (MultiDisks.glued 𝔅'.𝒟 a' hk').S → (MultiDisks.glued 𝔅.𝒟 a hk).S, NodedSurface.IsEmb (X := MultiDisks.glued 𝔅.𝒟 a hk) (Y := MultiDisks.glued 𝔅'.𝒟 a' hk') Φ ∧
      range Φ = MultiDisks.proj 𝔅.𝒟 a hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 a) ∧ (∀ ζ ζ', s(Φ ζ, Φ ζ') ∈ (MultiDisks.glued 𝔅.𝒟 a hk).nodes ↔ s(ζ, ζ') ∈ (MultiDisks.glued 𝔅'.𝒟 a' hk').nodes) ∧
      (∀ p ∈ MultiDisks.dom 𝔅'.𝒟 a', ε p ∈ MultiDisks.dom 𝔅.𝒟 a → Φ (MultiDisks.proj 𝔅'.𝒟 a' hk' p) = MultiDisks.proj 𝔅.𝒟 a hk (ε p)) ∧
      (∀ ζ, Φ ζ ∈ MultiDisks.proj 𝔅.𝒟 a hk '' (B.posAll ∩ MultiDisks.dom 𝔅.𝒟 a) ↔ ζ ∈ MultiDisks.proj 𝔅'.𝒟 a' hk' '' (C.posAll ∩ MultiDisks.dom 𝔅'.𝒟 a')) ∧
      (∀ ζ, Φ ζ ∈ MultiDisks.proj 𝔅.𝒟 a hk '' (B.negAll ∩ MultiDisks.dom 𝔅.𝒟 a) ↔ ζ ∈ MultiDisks.proj 𝔅'.𝒟 a' hk' '' (C.negAll ∩ MultiDisks.dom 𝔅'.𝒟 a')) ∧
      ∀ x ∈ C.punct, x ∈ MultiDisks.dom 𝔅'.𝒟 a' → ∃ p ∈ MultiDisks.dom 𝔅.𝒟 a, p ∈ B.punct ∧ p ∈ W ∧ B.orbit p = C.orbit x ∧ Φ (MultiDisks.proj 𝔅'.𝒟 a' hk' x) = MultiDisks.proj 𝔅.𝒟 a hk p := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := D.exists_emb hB hC hk hk'
  have hW := D.isRange.clopen
  have hr : ∀ x, ε x ∈ W := fun x => (D.mem_range_iff.1 ⟨x, rfl⟩).1
  have horb := D.drop.orbit
  -- a point over `W`
  have hin : ∀ ζ p, p ∈ MultiDisks.dom 𝔅.𝒟 a → MultiDisks.proj 𝔅.𝒟 a hk p = Φ ζ → p ∈ W := fun ζ p hp h => by
    obtain ⟨w, ⟨hw, hw'⟩, h6⟩ : Φ ζ ∈ MultiDisks.proj 𝔅.𝒟 a hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 a) := h2 ▸ mem_range_self ζ
    exact mem_of_proj_eq hB hk D.gluePart hw' hp (h6.trans h.symm) hw
  have back : ∀ ζ p x, x ∈ C.punct → p ∈ MultiDisks.dom 𝔅.𝒟 a → MultiDisks.proj 𝔅.𝒟 a hk p = Φ ζ → a'.at' x = 0 → FarEnd B W (ε x) p → x ∈ MultiDisks.dom 𝔅'.𝒟 a' ∧ MultiDisks.proj 𝔅'.𝒟 a' hk' x = ζ := fun ζ p x hx hp h h0 hf => by
    have hxd : x ∈ MultiDisks.dom 𝔅'.𝒟 a' := mem_dom_of_at hC (Or.inl hx) h0
    obtain ⟨p', b1, b2, b3⟩ := h5 x hxd (Or.inl hx)
    obtain rfl := hf.unique hB hW D.glued b2 (hr x) (at_eq_zero_of_dom hB hp) (at_eq_zero_of_dom hB b1)
    exact ⟨hxd, h1.emb.injective (b3.trans h)⟩
  refine ⟨Φ, h1, h2, h3, h4, fun ζ => ⟨?_, ?_⟩, fun ζ => ⟨?_, ?_⟩, fun x hx hxd => ?_⟩
  · rintro ⟨p, ⟨hp, hpd⟩, h⟩
    obtain ⟨x, c1, c2, c3⟩ := exists_far_pos' hB D hC hp (hin ζ p hpd h) (at_eq_zero_of_dom hB hpd)
    obtain ⟨c4, c5⟩ := back ζ p x (Or.inl c1) hpd h c2 c3
    exact ⟨x, ⟨c1, c4⟩, c5⟩
  · rintro ⟨x, ⟨hx, hxd⟩, rfl⟩
    obtain ⟨p, b1, b2, b3⟩ := h5 x hxd (Or.inl (Or.inl hx))
    exact ⟨p, ⟨(b2.pos hB hW ((D.drop.posAll x).2 hx) (hr x)).1, b1⟩, b3.symm⟩
  · rintro ⟨p, ⟨hp, hpd⟩, h⟩
    obtain ⟨x, c1, c2, c3⟩ := exists_far_neg' hB D hC hp (hin ζ p hpd h) (at_eq_zero_of_dom hB hpd)
    obtain ⟨c4, c5⟩ := back ζ p x (Or.inr c1) hpd h c2 c3
    exact ⟨x, ⟨c1, c4⟩, c5⟩
  · rintro ⟨x, ⟨hx, hxd⟩, rfl⟩
    obtain ⟨p, b1, b2, b3⟩ := h5 x hxd (Or.inl (Or.inr hx))
    exact ⟨p, ⟨(b2.neg hB hW ((D.drop.negAll x).2 hx) (hr x)).1, b1⟩, b3.symm⟩
  · obtain ⟨p, b1, b2, b3⟩ := h5 x hxd (Or.inl hx)
    rcases hx with hx | hx
    · obtain ⟨c1, c2, c3, -⟩ := b2.pos hB hW ((D.drop.posAll x).2 hx) (hr x)
      exact ⟨p, b1, Or.inl c1, c2, c3.trans (horb x).symm, b3⟩
    · obtain ⟨c1, c2, c3, -⟩ := b2.neg hB hW ((D.drop.negAll x).2 hx) (hr x)
      exact ⟨p, b1, Or.inr c1, c2, c3.trans (horb x).symm, b3⟩

end Main

end DropGluing

end SFT

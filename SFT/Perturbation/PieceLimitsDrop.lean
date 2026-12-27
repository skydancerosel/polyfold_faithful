import SFT.Perturbation.PieceLimitsSurface

/-!
# The glued surface of a building without its trivial floors

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3 and Section 17.

`B` is a building, `W` a range of floors of it (`IsRange`), `C` is the building which arises from `W` if the floors of `W` are removed which consist of trivial cylinders (`IsDrop`), `ε` is the inclusion of the domains. The pairs with one point in `W` are not glued. If all interfaces inside `W` next to the removed
floors are glued, then the part over `W` of the surface glued from the domain of `B` is the surface glued from the domain of `C`, with the products of the gluing constants along the chains of cylinders. Chains which end at a free puncture are included.

* `ChainConst`: a chain of trivial cylinders on removed floors, with the product of the constants divided by the factors `Λ` of the discs.
* `DropGluing`: the hypotheses: the discs of `C` are those of `B`, the discs at the ends of the removed cylinders are linear in a global coordinate, and the constants of `C` are the products.
* **`DropGluing.exists_emb`** (`PieceLimitsDropIso.lean`): the embedding of the glued surfaces; it is the inclusion off the necks.

For `W = univ` nothing is removed, since every floor of a building has a component which is not a trivial cylinder (`IsBuilding.nontrivial`). For a part of the building this is different.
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

/-- The floor is removed: all its components in `W` are trivial cylinders. -/
def BuildingData.IsDropped {X : NodedSurface} (B : BuildingData H X) (W : Set X.S) (i : ℕ) : Prop := ¬ B.Kept W i

/-- **The constant of a chain of cylinders** on removed floors: the product of the constants `a`, divided by the factors `Λ(q, p)` of the discs at the two ends of the cylinders. -/
inductive ChainConst (B : BuildingData H (NodedSurface.sigma Y)) (W : Set (NodedSurface.sigma Y).S) (a : MultiPar Y) (Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ) : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ → Prop
  | base {z q : (NodedSurface.sigma Y).S} (hz : z ∈ W) (hk : B.Kept W (B.floor z)) (h : B.IsIface z q) (hq : q ∈ W) : ChainConst B W a Λ z q (a.at' z)
  | step {z q p q' : (NodedSurface.sigma Y).S} {c : ℂ} (hc : ChainConst B W a Λ z q c) (hk : B.IsDropped W (B.floor q)) (hp : B.IsCylPair q p) (h : B.IsIface p q') (hq : q' ∈ W) : ChainConst B W a Λ z q' (c * a.at' p / Λ q p)

section Chains

variable {W : Set (NodedSurface.sigma Y).S} {a : MultiPar Y} {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ} {z q : (NodedSurface.sigma Y).S} {c : ℂ}

theorem ChainConst.chain (h : ChainConst B W a Λ z q c) : ∃ R, Chain B W z q R := by
  induction h with
  | base hz hk h hq => exact ⟨_, .base hz hk h hq⟩
  | step _ hk hp h hq ih => obtain ⟨R, hR⟩ := ih; exact ⟨_, .step hR hk hp h hq⟩

theorem ChainConst.mem (h : ChainConst B W a Λ z q c) : z ∈ W ∧ q ∈ W := by
  obtain ⟨R, hR⟩ := h.chain
  exact ⟨hR.mem_left.1, hR.mem_right.1⟩

theorem exists_chainConst {R : Set (E2 × E2)} (h : Chain B W z q R) (a : MultiPar Y) (Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ) : ∃ c, ChainConst B W a Λ z q c := by
  induction h with
  | base hz hk h hq => exact ⟨_, .base hz hk h hq⟩
  | step _ hk hp h hq ih => obtain ⟨c, hc⟩ := ih; exact ⟨_, .step hc hk hp h hq⟩

/-- The constant is `0` only if the two points are a pair with the constant `0`. -/
theorem ChainConst.eq_zero (h0 : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∈ W → B.IsDropped W (B.floor z) → a.at' z ≠ 0) (hW : IsClopen W) (hB : ∀ q p, B.IsCylPair q p → B.floor p = B.floor q) (hΛ : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → Λ q p ≠ 0)
    (h : ChainConst B W a Λ z q c) (hc : c = 0) : B.IsIface z q ∧ a.at' z = 0 := by
  induction h with
  | base _ _ h _ => exact ⟨h, hc⟩
  | @step q p q' c h1 hk hp h hq' ih =>
    exfalso
    rcases div_eq_zero_iff.1 hc with h2 | h2
    · rcases mul_eq_zero.1 h2 with h2 | h2
      · obtain ⟨h3, h4⟩ := ih h2
        rw [a.at_eq_of_mem_nodes h3.1] at h4
        exact h0 q z (by rw [Sym2.eq_swap]; exact h3.1) h1.mem.2 h1.mem.1 hk h4
      · exact h0 p q' h.1 (hW.connectedComponent_subset h1.mem.2 hp.2.2.1) hq' (by rw [hB _ _ hp]; exact hk) h2
    · exact hΛ q p h1.mem.2 hk hp h2

theorem ChainConst.at_ne (h : ChainConst B W a Λ z q c) (hc : c ≠ 0) : a.at' z ≠ 0 ∧ a.at' q ≠ 0 := by
  induction h with
  | base _ _ h _ => exact ⟨hc, by rw [← a.at_eq_of_mem_nodes h.1]; exact hc⟩
  | step h1 hk hp h _ ih =>
    have h2 := (div_ne_zero_iff.1 hc).1
    exact ⟨(ih (left_ne_zero_of_mul h2)).1, by rw [← a.at_eq_of_mem_nodes h.1]; exact right_ne_zero_of_mul h2⟩

end Chains

/-! ## The hypotheses -/

variable {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')}

/-- **The data for the comparison of the two glued surfaces.** `W` is a range of floors of `B`, from the floor `l` to the floor `h`; no glued pair has only one point in `W`. `ε` is the inclusion of the domains, `Λ(q, p)` the factor of the discs at the two ends `q`, `p` of a removed cylinder. -/
structure DropGluing (B : BuildingData H (NodedSurface.sigma Y)) (W : Set (NodedSurface.sigma Y).S) (l h : ℕ) (𝔅 : BuildingDisks B) (a : MultiPar Y) (k : ∀ c, AlmostComplexStructure E2 (Y c).S) (C : BuildingData H (NodedSurface.sigma Y')) (𝔅' : BuildingDisks C) (a' : MultiPar Y')
    (k' : ∀ c, AlmostComplexStructure E2 (Y' c).S) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ) : Prop where
  isRange : B.IsRange W l h
  drop : IsDrop B W h C ε
  emb : NodedSurface.IsEmb (X := MultiDisks.withK k) (Y := MultiDisks.withK k') ε
  disc : ∀ z ∈ (NodedSurface.sigma Y').nodalPts, ∀ w : ℂ, ‖w‖ < 1 → ε ((𝔅'.chart z).symm w) = (𝔅.chart (ε z)).symm w
  cyl : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (MultiDisks.withK k).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧
    (∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart p).symm w = φ'.symm (w / d₂)
  cut : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∉ W → a.at' z = 0
  glued : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∈ W → B.IsDropped W (B.floor z) → a.at' z ≠ 0
  node : ∀ x y, C.IsNode x y → a'.at' x = a.at' (ε x)
  iface : ∀ x y, C.IsIface x y → ∀ c, ChainConst B W a Λ (ε x) (ε y) c → a'.at' x = c

/-! ## The removed cylinders -/

namespace DropGluing

variable {W : Set (NodedSurface.sigma Y).S} {l h : ℕ}

variable (B W) in
/-- The trivial cylinders in `W` on the removed floors, given by the negative and the positive puncture. -/
abbrev RCyl : Type := {x : (NodedSurface.sigma Y).S × (NodedSurface.sigma Y).S // B.IsCylPair x.1 x.2 ∧ x.1 ∈ W ∧ B.IsDropped W (B.floor x.1)}

section Pairs

variable {κ : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ)
include hB

theorem finite_rcyl : Finite (RCyl B W) := by
  have h : ({x : (NodedSurface.sigma Y).S × (NodedSurface.sigma Y).S | B.IsCylPair x.1 x.2 ∧ x.1 ∈ W ∧ B.IsDropped W (B.floor x.1)}).Finite :=
    (hB.finite_punct.prod hB.finite_punct).subset fun x hx => ⟨Or.inr hx.1.1, Or.inl hx.1.2.1⟩
  exact h.to_subtype

omit hB in
/-- On a removed floor every component is a trivial cylinder. -/
theorem isTrivialCyl_of_dropped {x : (NodedSurface.sigma Y).S} (hx : x ∈ W) (h : B.IsDropped W (B.floor x)) : B.IsTrivialCyl x := not_kept hx h

theorem exists_rcyl (hW : IsClopen W) {x : (NodedSurface.sigma Y).S} (hx : x ∈ W) (h : B.IsDropped W (B.floor x)) : ∃ i : RCyl B W, x ∈ connectedComponent i.1.1 := by
  obtain ⟨z, h1, z', h2, h3, h4, -⟩ := IsTrivialCyl.exists_punct hB (isTrivialCyl_of_dropped hx h)
  have e := connectedComponent_eq h4
  refine ⟨⟨(z', z), ⟨h2, h1, e ▸ h3, (isTrivialCyl_congr e).1 (isTrivialCyl_of_dropped hx h)⟩, hW.connectedComponent_subset hx h4, by rwa [hB.floor_component h4]⟩, ?_⟩
  change x ∈ connectedComponent z'
  rw [← e]; exact mem_connectedComponent

/-- The special points of a removed cylinder are its two ends. -/
theorem rcyl_special (i : RCyl B W) {x : (NodedSurface.sigma Y).S} (hx : x ∈ connectedComponent i.1.1) (h : x ∈ B.special) : x = i.1.1 ∨ x = i.1.2 := by
  obtain ⟨-, z, hz, z', hz', -, hs, -⟩ := i.2.1.2.2.2
  have h1 : ∀ w ∈ B.special, w ∈ connectedComponent i.1.1 → w = z ∨ w = z' := fun w hw hw' => hs.subset ⟨hw, hw'⟩
  have hn : i.1.2 ≠ i.1.1 := i.2.1.ne hB
  have a1 := h1 _ (punct_subset_special (Or.inr i.2.1.1)) mem_connectedComponent
  have a2 := h1 _ (punct_subset_special (Or.inl i.2.1.2.1)) i.2.1.2.2.1
  have a3 := h1 x h hx
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;> simp_all

/-- Different cylinders are disjoint. -/
theorem rcyl_disjoint {i j : RCyl B W} (h : i ≠ j) : Disjoint (connectedComponent i.1.1) (connectedComponent j.1.1) := by
  refine disjoint_left.2 fun x h1 h2 => h ?_
  have e : connectedComponent i.1.1 = connectedComponent j.1.1 := (connectedComponent_eq h1).trans (connectedComponent_eq h2).symm
  have b1 := rcyl_special hB j (x := i.1.1) (e ▸ mem_connectedComponent) (punct_subset_special (Or.inr i.2.1.1))
  have b2 := rcyl_special hB j (x := i.1.2) (e ▸ i.2.1.2.2.1) (punct_subset_special (Or.inl i.2.1.2.1))
  have hd := disjoint_left.1 hB.disjoint_punct
  have c1 : i.1.1 = j.1.1 := b1.resolve_right fun h => hd (h ▸ j.2.1.2.1) i.2.1.1
  have c2 : i.1.2 = j.1.2 := b2.resolve_left fun h => hd i.2.1.2.1 (h ▸ j.2.1.1)
  exact Subtype.ext (Prod.ext c1 c2)

omit hB in
/-- The disc at an end which meets a component contains its centre. -/
theorem center_mem {𝔅 : BuildingDisks B} (e : Ends B) {x y : (NodedSurface.sigma Y).S} (h : y ∈ 𝔅.ends.D e) (hy : y ∈ connectedComponent x) : e.1 ∈ connectedComponent x := by
  have h1 : IsPreconnected ((𝔅.chart e.1).symm '' closedBall 0 1) := (convex_closedBall _ _).isPreconnected.image _ ((𝔅.chart e.1).continuousOn_symm.mono (𝔅.isHolChart e.2).2)
  obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 h
  rw [connectedComponent_eq hy]
  exact h1.subset_connectedComponent ⟨w, mem_closedBall_zero_iff.2 hw.le, rfl⟩ (𝔅.mem_disc e.2)

/-- A nodal pair at a puncture is an interface pair. -/
theorem iface_of_node {x y : (NodedSurface.sigma Y).S} (h : s(x, y) ∈ (NodedSurface.sigma Y).nodes) (hx : x ∈ B.posAll) : B.IsIface x y := by
  have hn : x ∉ B.pos := fun h' => disjoint_left.1 hB.free_nodal (Or.inr h') ⟨_, h, Sym2.mem_mk_left _ _⟩
  obtain ⟨y', h1⟩ := hx.resolve_left hn
  rwa [eq_of_nodes h h1.1]

theorem iface_of_node' {x y : (NodedSurface.sigma Y).S} (h : s(x, y) ∈ (NodedSurface.sigma Y).nodes) (hy : y ∈ B.negAll) : B.IsIface x y := by
  have hn : y ∉ B.neg := fun h' => disjoint_left.1 hB.free_nodal (Or.inl (Or.inl h')) ⟨_, h, Sym2.mem_mk_right _ _⟩
  obtain ⟨y', h1⟩ := hy.resolve_left hn
  obtain rfl : x = y' := eq_of_nodes (x := y) (by rw [Sym2.eq_swap]; exact h) (by rw [Sym2.eq_swap]; exact h1.1)
  exact h1

end Pairs

section Far

variable (B W) in
/-- **The far end of a row of removed cylinders**: `z ↦ p` if `p = z`, or if `z` belongs to an interface pair with an end of a removed cylinder, and `p` is the far end for the other end of this cylinder. -/
inductive FarEnd : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Prop
  | refl (z : (NodedSurface.sigma Y).S) : FarEnd z z
  | up {z q p p₁ : (NodedSurface.sigma Y).S} (h : B.IsIface z q) (hc : B.IsCylPair q p) (hq : q ∈ W) (hd : B.IsDropped W (B.floor q)) (hp : FarEnd p p₁) : FarEnd z p₁
  | down {z q p p₁ : (NodedSurface.sigma Y).S} (h : B.IsIface p z) (hc : B.IsCylPair q p) (hq : q ∈ W) (hd : B.IsDropped W (B.floor q)) (hp : FarEnd q p₁) : FarEnd z p₁

end Far

section Lists

variable {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {𝔅' : BuildingDisks C} {a' : MultiPar Y'}
  {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ}
  {κ : ℕ} {δ : OrbitsStar H → ℝ}

/-- The lowest and the highest floor which are kept. -/
theorem exists_lo_hi (hW : B.IsRange W l h) (D : IsDrop B W h C ε) : ∃ lo hi, B.Kept W lo ∧ B.Kept W hi ∧ ∀ i, B.Kept W i → lo ≤ i ∧ i ≤ hi := by
  classical
  have h1 : ∃ i, B.Kept W i := by
    by_contra hcon
    push Not at hcon
    have h2 : B.rank W (h + 1) = 0 := by rw [rank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun i _ => hcon i
    have := D.top
    omega
  have hle : ∀ i, B.Kept W i → i ≤ h := fun i ⟨x, hxW, hx, _⟩ => hx ▸ hW.floor_le x hxW
  exact ⟨Nat.find h1, Nat.findGreatest (B.Kept W) h, Nat.find_spec h1, Nat.findGreatest_spec (hle _ (Nat.find_spec h1)) (Nat.find_spec h1), fun i hi => ⟨Nat.find_min' h1 hi, Nat.le_findGreatest (hle i hi) hi⟩⟩

/-- The two ends of a removed cylinder. -/
def neg (i : RCyl B W) : Ends B := ⟨i.1.1, Or.inl (Or.inr i.2.1.1)⟩

/-- The two ends of a removed cylinder. -/
def pos (i : RCyl B W) : Ends B := ⟨i.1.2, Or.inl (Or.inl i.2.1.2.1)⟩

/-- **The coordinates of the removed cylinders.** Below the floor `lo` the first end is the positive puncture, on the other floors it is the negative puncture. -/
theorem exists_coords (D : DropGluing B W l h 𝔅 a k C 𝔅' a' k' ε Λ) (lo : ℕ) : ∃ 𝒞 : CylCoords B (RCyl B W), (∀ i, 𝒞.IsCyl 𝔅 k i) ∧ (∀ i, B.floor i.1.1 < lo → 𝒞.z₁ i = pos i ∧ 𝒞.z₂ i = neg i) ∧
    (∀ i, ¬ B.floor i.1.1 < lo → 𝒞.z₁ i = neg i ∧ 𝒞.z₂ i = pos i) ∧ ∀ i, 𝒞.s i ^ 2 = Λ i.1.1 i.1.2 := by
  classical
  have h1 : ∀ i : RCyl B W, ∃ 𝒞 : CylCoords B Unit, 𝒞.IsCyl 𝔅 k () ∧ (B.floor i.1.1 < lo → 𝒞.z₁ () = pos i ∧ 𝒞.z₂ () = neg i) ∧ (¬ B.floor i.1.1 < lo → 𝒞.z₁ () = neg i ∧ 𝒞.z₂ () = pos i) ∧ 𝒞.s () ^ 2 = Λ i.1.1 i.1.2 := fun i => by
    obtain ⟨φ, φ', d₁, d₂, h1, h2, h3, h4, h5, h6⟩ := D.cyl i.1.1 i.1.2 i.2.2.1 i.2.2.2 i.2.1
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (d₁ * d₂) (n := 2) two_pos
    by_cases h : B.floor i.1.1 < lo
    · exact ⟨⟨fun _ => pos i, fun _ => neg i, fun _ => φ', fun _ => φ, fun _ => d₂, fun _ => d₁, fun _ => s⟩, ⟨h1.symm, h3, h2, by rw [hs, mul_comm], h6, h5⟩, fun _ => ⟨rfl, rfl⟩, fun h' => absurd h h', hs.trans h4⟩
    · exact ⟨⟨fun _ => neg i, fun _ => pos i, fun _ => φ, fun _ => φ', fun _ => d₁, fun _ => d₂, fun _ => s⟩, ⟨h1, h2, h3, hs, h5, h6⟩, fun h' => absurd h' h, fun _ => ⟨rfl, rfl⟩, hs.trans h4⟩
  choose 𝒞 h1 h2 h3 h4 using h1
  exact ⟨⟨fun i => (𝒞 i).z₁ (), fun i => (𝒞 i).z₂ (), fun i => (𝒞 i).φ (), fun i => (𝒞 i).φ' (), fun i => (𝒞 i).d₁ (), fun i => (𝒞 i).d₂ (), fun i => (𝒞 i).s ()⟩,
    fun i => ⟨(h1 i).coord, (h1 i).d₁_ne, (h1 i).d₂_ne, (h1 i).s_sq, (h1 i).disc₁, (h1 i).disc₂⟩, h2, h3, h4⟩

/-- The list of the removed cylinders on the floors with a property, ordered by a function. -/
theorem exists_list (hB : B.IsBuilding κ δ) (p : ℕ → Prop) (w : ℕ → ℕ) : ∃ K : List (RCyl B W), K.Nodup ∧ (∀ i, i ∈ K ↔ p (B.floor i.1.1)) ∧ ∀ L i M, K = L ++ i :: M → ∀ j ∈ K, w (B.floor j.1.1) < w (B.floor i.1.1) → j ∈ L := by
  classical
  have := finite_rcyl (W := W) hB
  have := Fintype.ofFinite (RCyl B W)
  let r : RCyl B W → RCyl B W → Prop := fun i j => w (B.floor i.1.1) ≤ w (B.floor j.1.1)
  have : Std.Total r := ⟨fun i j => le_total _ _⟩
  have : IsTrans (RCyl B W) r := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  let K₀ : List (RCyl B W) := (Finset.univ.filter fun i : RCyl B W => p (B.floor i.1.1)).toList
  have hperm := List.perm_insertionSort r K₀
  refine ⟨K₀.insertionSort r, hperm.nodup_iff.2 (Finset.nodup_toList _), fun i => ?_, fun L i M e j hj hlt => ?_⟩
  · rw [hperm.mem_iff, Finset.mem_toList, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ i)
  · have hs : (K₀.insertionSort r).Pairwise r := List.pairwise_insertionSort r K₀
    rw [e] at hs hj
    rcases List.mem_append.1 hj with h | h
    · exact h
    · have h2 := (List.pairwise_append.1 hs).2.1
      rcases List.mem_cons.1 h with rfl | h
      · exact absurd hlt (lt_irrefl _)
      · exact absurd hlt (not_lt.2 ((List.pairwise_cons.1 h2).1 j h))

end Lists

end DropGluing

end SFT

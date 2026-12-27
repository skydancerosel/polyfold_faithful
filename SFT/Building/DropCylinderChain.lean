import SFT.Building.DropCylinderAngle

/-!
# Removing trivial cylinders, 7: chains of orbit cylinders between two floors

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

Let `W` be a union of components of a building which is closed under the nodes inside the floors and under the interface pairs between its lowest floor `l` and its highest floor `h`. A floor is *kept* if it has in `W` a component which is not a trivial cylinder.
On the other floors `W` consists of trivial cylinders, and these floors are dropped. A chain begins at a positive puncture `z` on a kept floor, passes the interface pairs and the trivial cylinders on dropped floors, and ends at a negative puncture.

* `BuildingData.IsRange`, `Kept`, `IsCylPair`, **`Chain B W z q R`**: `R` is the composed angle.
* `Chain.orbit`, **`Chain.isAngle`**, **`Chain.angle_match`**: the orbits at both ends are equal, `R` is an angle, and the limits of `u` agree along `R`, if the trivial cylinders on dropped floors are orbit cylinders.
* `Chain.unique_left`, `Chain.unique_right`, **`exists_chain_up`**, **`exists_chain_down`**: chains are determined by one end and the floor of the other end, and they exist as long as only dropped floors are passed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.NodedSurface

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {X : NodedSurface}

namespace BuildingData

/-- **A range of floors**: like `IsPart`, but there may be floors on which `W` consists of trivial cylinders. -/
structure IsRange (B : BuildingData H X) (W : Set X.S) (l h : ℕ) : Prop where
  clopen : IsClopen W
  node : ∀ x y, B.IsNode x y → x ∈ W → y ∈ W
  floor_ge : ∀ x ∈ W, l ≤ B.floor x
  floor_le : ∀ x ∈ W, B.floor x ≤ h
  neg : ∀ z ∈ W, z ∈ B.negAll → (∀ w, B.IsIface w z → w ∉ W) → B.floor z = l
  pos : ∀ z ∈ W, z ∈ B.posAll → (∀ w, B.IsIface z w → w ∉ W) → B.floor z = h

variable {B : BuildingData H X} {W : Set X.S} {l h : ℕ} {k : ℕ} {δ : OrbitsStar H → ℝ}

theorem IsPart.isRange (hp : B.IsPart W l h) : B.IsRange W l h := ⟨hp.clopen, hp.node, hp.floor_ge, hp.floor_le, hp.neg, hp.pos⟩

/-- The whole building is a range of floors. -/
theorem IsBuilding.isRange_univ (hB : B.IsBuilding k δ) : B.IsRange univ 0 B.top where
  clopen := isClopen_univ
  node _ _ _ _ := trivial
  floor_ge _ _ := Nat.zero_le _
  floor_le x _ := hB.floor_le x
  neg z _ h hw := h.elim (hB.floor_neg z) fun ⟨w, hzw⟩ => absurd trivial (hw w hzw)
  pos z _ h hw := h.elim (hB.floor_pos z) fun ⟨w, hzw⟩ => absurd trivial (hw w hzw)

/-- The floor `i` is kept: it has in `W` a component which is not a trivial cylinder. -/
def Kept (B : BuildingData H X) (W : Set X.S) (i : ℕ) : Prop := ∃ x ∈ W, B.floor x = i ∧ ¬ B.IsTrivialCyl x

/-- `q` and `p` are the negative and the positive puncture of one trivial cylinder. -/
def IsCylPair (B : BuildingData H X) (q p : X.S) : Prop := q ∈ B.negAll ∧ p ∈ B.posAll ∧ p ∈ connectedComponent q ∧ B.IsTrivialCyl q

theorem isTrivialCyl_congr {x y : X.S} (h : connectedComponent x = connectedComponent y) : B.IsTrivialCyl x ↔ B.IsTrivialCyl y := by
  unfold IsTrivialCyl; rw [h]

/-- **A chain** `z = z₀, z₁, …, z_{2j+1} = q` with its composed angle `R`: `(z_{2i}, z_{2i+1})` are interface pairs, and `z_{2i+1}, z_{2i+2}` are the punctures of one trivial cylinder on a floor which is dropped. -/
inductive Chain (B : BuildingData H X) (W : Set X.S) : X.S → X.S → Set (E2 × E2) → Prop
  | base {z q : X.S} (hz : z ∈ W) (hk : B.Kept W (B.floor z)) (h : B.IsIface z q) (hq : q ∈ W) : Chain B W z q (B.angle z q)
  | step {z q p q' : X.S} {R : Set (E2 × E2)} (hc : Chain B W z q R) (hk : ¬ B.Kept W (B.floor q)) (hp : B.IsCylPair q p) (h : B.IsIface p q') (hq : q' ∈ W) :
      Chain B W z q' (compAngle R (X.cylAngle q p) (B.angle p q'))

section Pair

variable (hB : B.IsBuilding k δ)
include hB

theorem IsBuilding.floor_component {x y : X.S} (h : y ∈ connectedComponent x) : B.floor y = B.floor x :=
  (isPreconnected_connectedComponent.image _ hB.floor_const.continuous.continuousOn).subsingleton ⟨_, h, rfl⟩ ⟨_, mem_connectedComponent, rfl⟩

/-- The two punctures of a trivial cylinder. -/
theorem IsTrivialCyl.exists_punct {x : X.S} (hx : B.IsTrivialCyl x) : ∃ z ∈ B.posAll, ∃ z' ∈ B.negAll, z ∈ connectedComponent x ∧ z' ∈ connectedComponent x ∧ z ≠ z' ∧ B.orbit z = B.orbit z' ∧
    (∀ w ∈ B.posAll, w ∈ connectedComponent x → w = z) ∧ ∀ w ∈ B.negAll, w ∈ connectedComponent x → w = z' := by
  obtain ⟨-, z, hz, z', hz', hne, hs, ho, -⟩ := hx
  have h1 : ∀ w ∈ B.punct, w ∈ connectedComponent x → w = z ∨ w = z' := fun w hw hw' => hs.subset ⟨punct_subset_special hw, hw'⟩
  refine ⟨z, hz, z', hz', (hs.superset (Or.inl rfl)).2, (hs.superset (Or.inr rfl)).2, hne, ho, fun w hw hw' => (h1 w (Or.inl hw) hw').resolve_right ?_, fun w hw hw' => (h1 w (Or.inr hw) hw').resolve_left ?_⟩
  · rintro rfl; exact disjoint_left.1 hB.disjoint_punct hw hz'
  · rintro rfl; exact disjoint_left.1 hB.disjoint_punct hz hw

theorem IsCylPair.floor_eq {q p : X.S} (h : B.IsCylPair q p) : B.floor p = B.floor q := hB.floor_component h.2.2.1

theorem IsCylPair.orbit_eq {q p : X.S} (h : B.IsCylPair q p) : B.orbit p = B.orbit q := by
  obtain ⟨z, -, z', -, -, -, -, ho, h1, h2⟩ := IsTrivialCyl.exists_punct hB h.2.2.2
  rw [h1 p h.2.1 h.2.2.1, h2 q h.1 mem_connectedComponent, ho]

theorem IsCylPair.ne {q p : X.S} (h : B.IsCylPair q p) : p ≠ q := by
  rintro rfl; exact disjoint_left.1 hB.disjoint_punct h.2.1 h.1

theorem IsCylPair.unique_right {q p p' : X.S} (h : B.IsCylPair q p) (h' : B.IsCylPair q p') : p = p' := by
  obtain ⟨z, -, z', -, -, -, -, -, h1, -⟩ := IsTrivialCyl.exists_punct hB h.2.2.2
  rw [h1 p h.2.1 h.2.2.1, h1 p' h'.2.1 h'.2.2.1]

theorem IsCylPair.unique_left {q q' p : X.S} (h : B.IsCylPair q p) (h' : B.IsCylPair q' p) : q = q' := by
  obtain ⟨z, -, z', -, -, -, -, -, -, h1⟩ := IsTrivialCyl.exists_punct hB h.2.2.2
  have e : connectedComponent q' = connectedComponent q := (connectedComponent_eq h'.2.2.1).trans (connectedComponent_eq h.2.2.1).symm
  rw [h1 q h.1 mem_connectedComponent, h1 q' h'.1 (e ▸ mem_connectedComponent)]

theorem exists_cylPair_right {q : X.S} (hq : q ∈ B.negAll) (ht : B.IsTrivialCyl q) : ∃ p, B.IsCylPair q p := by
  obtain ⟨z, hz, -, -, h1, -⟩ := IsTrivialCyl.exists_punct hB ht
  exact ⟨z, hq, hz, h1, ht⟩

theorem exists_cylPair_left {p : X.S} (hp : p ∈ B.posAll) (ht : B.IsTrivialCyl p) : ∃ q, B.IsCylPair q p := by
  obtain ⟨-, -, z', hz', -, h1, -⟩ := IsTrivialCyl.exists_punct hB ht
  exact ⟨z', hz', hp, by rw [← connectedComponent_eq h1]; exact mem_connectedComponent, (isTrivialCyl_congr (connectedComponent_eq h1)).1 ht⟩

/-- The coordinates on the cylinder of a pair. -/
theorem IsCylPair.exists_cylCoord {q p : X.S} (h : B.IsCylPair q p) : ∃ φ φ', X.IsCylCoord p q φ φ' := by
  have e := connectedComponent_eq h.2.2.1
  exact NodedSurface.exists_cylCoord (e ▸ h.2.2.2.1) (e ▸ mem_connectedComponent) (h.ne hB)

end Pair

theorem not_kept {x : X.S} (hx : x ∈ W) (h : ¬ B.Kept W (B.floor x)) : B.IsTrivialCyl x := by
  by_contra h1; exact h ⟨x, hx, rfl, h1⟩

theorem IsIface.eq_right {z q q' : X.S} (h : B.IsIface z q) (h' : B.IsIface z q') : q = q' := eq_of_nodes h.1 h'.1

theorem IsIface.eq_left {z z' q : X.S} (h : B.IsIface z q) (h' : B.IsIface z' q) : z = z' :=
  eq_of_nodes (x := q) (by rw [Sym2.eq_swap]; exact h.1) (by rw [Sym2.eq_swap]; exact h'.1)

namespace Chain

variable {z q : X.S} {R : Set (E2 × E2)}

theorem mem_left (h : Chain B W z q R) : z ∈ W ∧ B.Kept W (B.floor z) ∧ z ∈ B.posAll := by
  induction h with
  | base hz hk h hq => exact ⟨hz, hk, Or.inr ⟨_, h⟩⟩
  | step _ _ _ _ _ ih => exact ih

theorem mem_right (h : Chain B W z q R) : q ∈ W ∧ q ∈ B.negAll := by
  cases h with
  | base hz hk h hq => exact ⟨hq, Or.inr ⟨_, h⟩⟩
  | step _ _ _ h hq => exact ⟨hq, Or.inr ⟨_, h⟩⟩

variable (hB : B.IsBuilding k δ)
include hB

/-- Only dropped floors are passed. -/
theorem floors (h : Chain B W z q R) : B.floor z < B.floor q ∧ ∀ i, B.floor z < i → i < B.floor q → ¬ B.Kept W i := by
  induction h with
  | base hz hk h hq => exact ⟨by rw [h.2]; omega, fun i h1 h2 => by rw [h.2] at h2; omega⟩
  | @step q p q' R hc hk hp h hq ih =>
    have h1 := h.2
    rw [hp.floor_eq hB] at h1
    refine ⟨by omega, fun i h2 h3 => ?_⟩
    rcases Nat.lt_or_ge i (B.floor q) with h4 | h4
    · exact ih.2 i h2 h4
    · rwa [show i = B.floor q by omega]

theorem orbit (h : Chain B W z q R) : B.orbit z = B.orbit q := by
  induction h with
  | base hz hk h hq => exact hB.orbit_iface _ _ h
  | step hc hk hp h hq ih => rw [ih, ← hp.orbit_eq hB, hB.orbit_iface _ _ h]

/-- **The composed angle is an angle.** -/
theorem isAngle (h : Chain B W z q R) : X.IsAngle z q R := by
  induction h with
  | base hz hk h hq => exact hB.angle_iface _ _ h
  | step hc hk hp h hq ih =>
    obtain ⟨φ, φ', h1⟩ := hp.exists_cylCoord hB
    exact ih.comp h1 (hB.angle_iface _ _ h)

/-- **The limits of `u` agree along the composed angle**, if the trivial cylinders on the dropped floors are orbit cylinders. -/
theorem angle_match [T2Space Q] (hO : ∀ q p, q ∈ W → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → B.IsOrbitCyl p q) (h : Chain B W z q R) :
    ∀ v ∈ R, ∃ b, X.IsDirLimit B.u z v.1 b ∧ X.IsDirLimit B.u q v.2 b := by
  induction h with
  | base hz hk h hq => exact hB.angle_match _ _
  | step hc hk hp h hq ih =>
    rintro v ⟨w, u, h1, h2, h3⟩
    obtain ⟨b, h4, h5⟩ := ih _ h1
    obtain ⟨b', h6, h7⟩ := hB.angle_match _ _ _ h3
    obtain ⟨b₀, h8⟩ := (hO _ _ hc.mem_right.1 hk hp).isDirLimit_iff h2
    exact ⟨b, h4, by rw [(h8 b).1.1 h5, ← (h8 b').2.1 h6]; exact h7⟩

/-- **The upper end determines the chain.** -/
theorem unique_left {z' : X.S} {R' : Set (E2 × E2)} (h : Chain B W z q R) (h' : Chain B W z' q R') : z = z' ∧ R = R' := by
  induction h generalizing z' R' with
  | @base q hz hk h hq =>
    cases h' with
    | base _ _ h2 _ => obtain rfl := h.eq_left h2; exact ⟨rfl, rfl⟩
    | step _ hk' hp' h2 _ => obtain rfl := h.eq_left h2; exact absurd (hp'.floor_eq hB ▸ hk) hk'
  | @step q p q' R hc hk hp h hq ih =>
    cases h' with
    | base _ hk' h2 _ => obtain rfl := h.eq_left h2; exact absurd (hp.floor_eq hB ▸ hk') hk
    | step hc' _ hp' h2 _ =>
      obtain rfl := h.eq_left h2
      obtain rfl := hp.unique_left hB hp'
      obtain ⟨rfl, rfl⟩ := ih hc'
      exact ⟨rfl, rfl⟩

/-- **The lower end and the floor of the upper end determine the chain.** -/
theorem unique_right {q₁ : X.S} {R₁ : Set (E2 × E2)} (h : Chain B W z q R) (h' : Chain B W z q₁ R₁) (hf : B.floor q₁ = B.floor q) : q₁ = q := by
  induction h generalizing q₁ R₁ with
  | @base q hz hk h hq =>
    cases h' with
    | base _ _ h2 _ => exact h2.eq_right h
    | step hc' _ hp' h2 _ =>
      have h3 := (hc'.floors hB).1
      have h4 := h.2
      have h5 := h2.2
      rw [hp'.floor_eq hB] at h5
      omega
  | @step q p q' R hc hk hp h hq ih =>
    have h1 := h.2
    rw [hp.floor_eq hB] at h1
    cases h' with
    | base _ hk' h2 _ => have := (hc.floors hB).1; have := h2.2; omega
    | step hc' _ hp' h2 _ =>
      have h3 := h2.2
      rw [hp'.floor_eq hB] at h3
      obtain rfl := ih hc' (by omega)
      obtain rfl := hp.unique_right hB hp'
      exact h2.eq_right h

end Chain

section Exists

variable (hB : B.IsBuilding k δ) (hW : B.IsRange W l h)
include hB hW

theorem IsRange.mem_component {x y : X.S} (hx : x ∈ W) (h : y ∈ connectedComponent x) : y ∈ W := hW.clopen.connectedComponent_subset hx h

/-- **A chain goes up** from a positive puncture on a kept floor, as long as only dropped floors are passed. -/
theorem IsRange.exists_chain_up {z : X.S} (hz : z ∈ W) (hzp : z ∈ B.posAll) (hk : B.Kept W (B.floor z)) {i : ℕ} (hi : B.floor z < i) (hih : i ≤ h) (hd : ∀ j, B.floor z < j → j < i → ¬ B.Kept W j) :
    ∃ q R, Chain B W z q R ∧ B.floor q = i := by
  have key : ∀ p ∈ W, p ∈ B.posAll → B.floor p < h → ∃ q ∈ W, B.IsIface p q := fun p hp hpp hlt => by
    by_contra hcon
    push Not at hcon
    exact hlt.ne (hW.pos p hp hpp fun w hw hwW => hcon w hwW hw)
  induction i, hi using Nat.le_induction with
  | base =>
    obtain ⟨q, hq, h1⟩ := key z hz hzp (by omega)
    exact ⟨q, _, .base hz hk h1 hq, h1.2⟩
  | succ i hi ih =>
    obtain ⟨q, R, hc, hf⟩ := ih (by omega) fun j h1 h2 => hd j h1 (by omega)
    have hkq : ¬ B.Kept W (B.floor q) := by rw [hf]; exact hd i hi (by omega)
    obtain ⟨p, hp⟩ := exists_cylPair_right hB hc.mem_right.2 (not_kept hc.mem_right.1 hkq)
    obtain ⟨q', hq', h1⟩ := key p (hW.mem_component hB hc.mem_right.1 hp.2.2.1) hp.2.1 (by rw [hp.floor_eq hB]; omega)
    exact ⟨q', _, .step hc hkq hp h1 hq', by rw [h1.2, hp.floor_eq hB, hf]⟩

/-- **A chain goes down** from a negative puncture to the next kept floor below. -/
theorem IsRange.exists_chain_down {q : X.S} (hq : q ∈ W) (hqn : q ∈ B.negAll) {i : ℕ} (hk : B.Kept W i) (hi : i < B.floor q) (hd : ∀ j, i < j → j < B.floor q → ¬ B.Kept W j) :
    ∃ z R, Chain B W z q R ∧ B.floor z = i := by
  obtain ⟨m, hm⟩ : ∃ m, B.floor q = i + 1 + m := ⟨B.floor q - (i + 1), by omega⟩
  induction m generalizing q with
  | zero | succ m ih =>
    obtain ⟨p, hp, h1⟩ : ∃ p ∈ W, B.IsIface p q := by
      by_contra hcon
      push Not at hcon
      have h2 := hW.neg q hq hqn fun w hw hwW => hcon w hwW hw
      obtain ⟨x, hx, h3, -⟩ := hk
      have := hW.floor_ge x hx
      omega
    have h2 := h1.2
    first
    | exact ⟨p, _, .base hp (by rwa [show B.floor p = i by omega]) h1 hq, by omega⟩
    | have hkp : ¬ B.Kept W (B.floor p) := hd _ (by omega) (by omega)
      obtain ⟨q₀, hq₀⟩ := exists_cylPair_left hB (Or.inr ⟨_, h1⟩) (not_kept hp hkp)
      have hf := hq₀.floor_eq hB
      have hq₀W : q₀ ∈ W := hW.mem_component hB hp (by rw [← connectedComponent_eq hq₀.2.2.1]; exact mem_connectedComponent)
      obtain ⟨z, R, hc, hz⟩ := ih hq₀W hq₀.1 (by omega) (fun j h3 h4 => hd j h3 (by omega)) (by omega)
      exact ⟨z, _, .step hc (by rw [← hf]; exact hkp) hq₀ h1 hq, hz⟩

end Exists

end BuildingData

end SFT

import SFT.Perturbation.Decomposition

/-!
# Chains of trivial cylinders have two ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

The interface pairs of a building are a partial matching of its punctures, and so are the pairs of punctures of trivial cylinders. A chain of such pairs which starts at a puncture off the trivial cylinders is therefore determined by this puncture.

* `eq_of_joined`: two partial matchings `r`, `s` of a set: a point without partner for `s` is joined to at most one other such point.
* **`Perturbation.CylJoined.eq`**: a puncture off the trivial cylinders is joined to at most one other such puncture.
* **`Perturbation.CylJoined.neg_of_pos`**, `.pos_of_neg`: a positive one is joined to a negative one, and conversely; `.orbit_eq`: the orbits are equal.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Relation
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Two matchings -/

section Matching

variable {S : Type} {r s : S → S → Prop}

/-- The points which are reached in `m` steps, alternately with `r` and `s`. -/
def JoinWalk (r s : S → S → Prop) (x : S) : ℕ → S → Prop
  | 0, y => y = x
  | m + 1, y => ∃ w, JoinWalk r s x m w ∧ (if Even m then r w y else s w y)

variable (hr : ∀ x y z, r x y → r x z → y = z) (hs : ∀ x y z, s x y → s x z → y = z)
include hr hs

theorem JoinWalk.unique {x : S} : ∀ {m : ℕ} {y y' : S}, JoinWalk r s x m y → JoinWalk r s x m y' → y = y'
  | 0, _, _, h, h' => h.trans h'.symm
  | m + 1, _, _, ⟨w, h1, h2⟩, ⟨w', h1', h2'⟩ => by
    obtain rfl := JoinWalk.unique h1 h1'
    by_cases hm : Even m
    · rw [if_pos hm] at h2 h2'; exact hr _ _ _ h2 h2'
    · rw [if_neg hm] at h2 h2'; exact hs _ _ _ h2 h2'

variable (hr' : ∀ x y, r x y → r y x) (hs' : ∀ x y, s x y → s y x)
include hr' hs'

theorem exists_joinWalk {x : S} (hx : ∀ y, ¬ s x y) {y : S} (h : ReflTransGen (fun a b => r a b ∨ s a b) x y) : ∃ m, JoinWalk r s x m y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail w y _ h ih =>
    obtain ⟨m, hm⟩ := ih
    -- a step back
    have back : ∀ t : S → S → Prop, (∀ a b c, t a b → t a c → b = c) → (∀ a b, t a b → t b a) → t w y → ∀ k, m = k + 1 → (if Even k then r else s) = t → ∃ m, JoinWalk r s x m y := by
      rintro t ht ht' hwy k rfl hk
      obtain ⟨w', h1, h2⟩ := hm
      have h3 : t w' w := by
        rw [← hk]
        by_cases he : Even k
        · rw [if_pos he] at h2 ⊢; exact h2
        · rw [if_neg he] at h2 ⊢; exact h2
      exact ⟨k, ht _ _ _ (ht' _ _ h3) hwy ▸ h1⟩
    by_cases hm' : Even m
    · rcases h with h | h
      · exact ⟨m + 1, w, hm, by rw [if_pos hm']; exact h⟩
      · rcases m with - | k
        · obtain rfl : w = x := hm
          exact absurd h (hx _)
        · exact back s hs hs' h k rfl (if_neg fun hk => Nat.not_even_iff_odd.2 hk.add_one hm')
    · rcases h with h | h
      · rcases m with - | k
        · exact absurd (Even.zero : Even 0) hm'
        · exact back r hr hr' h k rfl (if_pos (by by_contra hk; exact hm' (Nat.not_even_iff_odd.1 hk).add_one))
      · exact ⟨m + 1, w, hm, by rw [if_neg hm']; exact h⟩

/-- The number of steps to a point without partner for `s` is odd, and the walk ends there. -/
theorem JoinWalk.last {x : S} {m : ℕ} {y : S} (h : JoinWalk r s x m y) (hy : ∀ z, ¬ s y z) (hne : y ≠ x) : Odd m ∧ ∀ m', m < m' → ∀ z, ¬ JoinWalk r s x m' z := by
  have h1 : Odd m := by
    rcases m with - | k
    · exact absurd h hne
    · obtain ⟨w, -, h2⟩ := h
      by_cases hk : Even k
      · exact hk.add_one
      · rw [if_neg hk] at h2; exact absurd (hs' _ _ h2) (hy _)
  have h2 : ∀ z, ¬ JoinWalk r s x (m + 1) z := by
    rintro z ⟨w, h2, h3⟩
    rw [if_neg (Nat.not_even_iff_odd.2 h1)] at h3
    obtain rfl := JoinWalk.unique hr hs h2 h
    exact hy _ h3
  refine ⟨h1, fun m' hm => ?_⟩
  induction hm with
  | refl => exact h2
  | step _ ih => rintro z ⟨w, h3, -⟩; exact ih _ h3

/-- **A point without partner for `s` is joined to at most one other such point.** -/
theorem eq_of_joined {x y z : S} (hx : ∀ y, ¬ s x y) (hy : ∀ w, ¬ s y w) (hz : ∀ w, ¬ s z w) (hxy : ReflTransGen (fun a b => r a b ∨ s a b) x y) (hxz : ReflTransGen (fun a b => r a b ∨ s a b) x z)
    (h1 : y ≠ x) (h2 : z ≠ x) : y = z := by
  obtain ⟨m, hm⟩ := exists_joinWalk hr hs hr' hs' hx hxy
  obtain ⟨m', hm'⟩ := exists_joinWalk hr hs hr' hs' hx hxz
  rcases lt_trichotomy m m' with h | rfl | h
  · exact absurd hm' ((hm.last hr hs hr' hs' hy h1).2 _ h _)
  · exact hm.unique hr hs hm'
  · exact absurd hm ((hm'.last hr hs hr' hs' hz h2).2 _ h _)

/-- **The signs alternate**: if `r` and `s` exchange `P` and `N` in the way in which it is needed at the odd and the even steps, a joined point without partner has the other sign. -/
theorem sign_of_joined {P N : S → Prop} (hrs : ∀ a b, P a → r a b → N b) (hss : ∀ a b, N a → s a b → P b) {x y : S} (hx : ∀ y, ¬ s x y) (hy : ∀ w, ¬ s y w)
    (hxy : ReflTransGen (fun a b => r a b ∨ s a b) x y) (h1 : y ≠ x) (hP : P x) : N y := by
  obtain ⟨m, hm⟩ := exists_joinWalk hr hs hr' hs' hx hxy
  have key : ∀ (m : ℕ) (y : S), JoinWalk r s x m y → (Even m → P y) ∧ (¬ Even m → N y) := fun m => by
    induction m with
    | zero => intro y h; obtain rfl : y = x := h; exact ⟨fun _ => hP, fun h => absurd Even.zero h⟩
    | succ m ih =>
      rintro y ⟨w, h1, h2⟩
      have h3 := ih w h1
      by_cases he : Even m
      · rw [if_pos he] at h2
        exact ⟨fun h => absurd h (Nat.not_even_iff_odd.2 he.add_one), fun _ => hrs _ _ (h3.1 he) h2⟩
      · rw [if_neg he] at h2
        exact ⟨fun _ => hss _ _ (h3.2 he) h2, fun h => absurd (Nat.not_even_iff_odd.1 he).add_one h⟩
  exact (key m y hm).2 (Nat.not_even_iff_odd.2 (hm.last hr hs hr' hs' hy h1).1)

end Matching

/-! ## 2. The punctures of a building -/

section Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ)
include hB

/-- The interface pairs are a matching. -/
theorem BuildingData.IsBuilding.iface_unique {x y z : X.S} (h : B.IsIface x y ∨ B.IsIface y x) (h' : B.IsIface x z ∨ B.IsIface z x) : y = z := by
  have key : ∀ {y}, B.IsIface x y ∨ B.IsIface y x → s(x, y) ∈ X.nodes := fun h => h.elim (fun h => h.1) fun h => Sym2.eq_swap ▸ h.1
  exact Sym2.congr_right.1 (X.disjoint _ (key h) _ (key h') x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))

/-- The pairs of punctures of trivial cylinders are a matching. -/
theorem BuildingData.IsBuilding.cylPair_unique {x y z : X.S} (h : B.IsCylPair x y ∨ B.IsCylPair y x) (h' : B.IsCylPair x z ∨ B.IsCylPair z x) : y = z := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact h.unique_right hB h'
  · exact absurd h.1 (disjoint_left.1 hB.disjoint_punct h'.2.1)
  · exact absurd h'.1 (disjoint_left.1 hB.disjoint_punct h.2.1)
  · exact h.unique_left hB h'

omit hB in
theorem not_cylPair_of {x : X.S} (hx : ¬ B.IsTrivialCyl x) (y : X.S) : ¬ (B.IsCylPair x y ∨ B.IsCylPair y x) := by
  rintro (h | h)
  · exact hx h.2.2.2
  · exact hx ((BuildingData.isTrivialCyl_congr (connectedComponent_eq h.2.2.1)).1 h.2.2.2)

namespace Perturbation.CylJoined

variable {x y z : X.S}

/-- A point which is joined to another point is a puncture. -/
theorem mem_punct_of (h : CylJoined B x y) (hne : y ≠ x) : y ∈ B.posAll ∨ y ∈ B.negAll := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨w, -, h⟩
  · exact absurd h hne
  · rcases h with (h | h) | h | h
    · exact Or.inr (Or.inr ⟨_, h⟩)
    · exact Or.inl (Or.inr ⟨_, h⟩)
    · exact Or.inl h.2.1
    · exact Or.inr h.1

/-- **A puncture off the trivial cylinders is joined to at most one other such puncture.** -/
theorem eq (hx : ¬ B.IsTrivialCyl x) (hy : ¬ B.IsTrivialCyl y) (hz : ¬ B.IsTrivialCyl z) (hxy : CylJoined B x y) (hxz : CylJoined B x z) (h1 : y ≠ x) (h2 : z ≠ x) : y = z :=
  eq_of_joined (r := fun x y => B.IsIface x y ∨ B.IsIface y x) (s := fun x y => B.IsCylPair x y ∨ B.IsCylPair y x) (fun _ _ _ => hB.iface_unique) (fun _ _ _ => hB.cylPair_unique) (fun _ _ => Or.symm) (fun _ _ => Or.symm)
    (not_cylPair_of hx) (not_cylPair_of hy) (not_cylPair_of hz) hxy hxz h1 h2

/-- The orbits at the ends of a chain are equal. -/
theorem orbit_eq (h : CylJoined B x y) : B.orbit y = B.orbit x := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    rw [← ih]
    rcases h with (h | h) | h | h
    · exact (hB.orbit_iface _ _ h).symm
    · exact hB.orbit_iface _ _ h
    · exact h.orbit_eq hB
    · exact (h.orbit_eq hB).symm

/-- **A positive puncture is joined to a negative one**, if both do not lie on trivial cylinders. -/
theorem neg_of_pos (hx : ¬ B.IsTrivialCyl x) (hy : ¬ B.IsTrivialCyl y) (h : CylJoined B x y) (hne : y ≠ x) (hp : x ∈ B.posAll) : y ∈ B.negAll := by
  have hd := disjoint_left.1 hB.disjoint_punct
  refine sign_of_joined (r := fun x y => B.IsIface x y ∨ B.IsIface y x) (s := fun x y => B.IsCylPair x y ∨ B.IsCylPair y x) (P := (· ∈ B.posAll)) (N := (· ∈ B.negAll)) (fun _ _ _ => hB.iface_unique) (fun _ _ _ => hB.cylPair_unique)
    (fun _ _ => Or.symm) (fun _ _ => Or.symm) ?_ ?_ (not_cylPair_of hx) (not_cylPair_of hy) h hne hp
  · rintro a b ha (h | h)
    · exact Or.inr ⟨a, h⟩
    · exact absurd (Or.inr ⟨b, h⟩) (hd ha)
  · rintro a b ha (h | h)
    · exact h.2.1
    · exact absurd ha (hd h.2.1)

/-- **A negative puncture is joined to a positive one**, if both do not lie on trivial cylinders. -/
theorem pos_of_neg (hx : ¬ B.IsTrivialCyl x) (hy : ¬ B.IsTrivialCyl y) (h : CylJoined B x y) (hne : y ≠ x) (hp : x ∈ B.negAll) : y ∈ B.posAll := by
  have hd := disjoint_left.1 hB.disjoint_punct
  refine sign_of_joined (r := fun x y => B.IsIface x y ∨ B.IsIface y x) (s := fun x y => B.IsCylPair x y ∨ B.IsCylPair y x) (P := (· ∈ B.negAll)) (N := (· ∈ B.posAll)) (fun _ _ _ => hB.iface_unique) (fun _ _ _ => hB.cylPair_unique)
    (fun _ _ => Or.symm) (fun _ _ => Or.symm) ?_ ?_ (not_cylPair_of hx) (not_cylPair_of hy) h hne hp
  · rintro a b ha (h | h)
    · exact absurd ha (hd (Or.inr ⟨b, h⟩))
    · exact Or.inr ⟨a, h⟩
  · rintro a b ha (h | h)
    · exact absurd h.1 (hd ha)
    · exact h.1

end Perturbation.CylJoined

end Building

end SFT

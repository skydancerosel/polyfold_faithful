import SFT.Perturbation.DecompositionForms
import SFT.Perturbation.SameShapeWalk

/-!
# The union of decompositions of the pieces, 1: the ends of the chains

Blueprint for the consistent perturbations, D1.11. Fish–Hofer, arXiv 1808.07147, §18.3.

The punctures of a building `α` are joined by interface pairs and by the pairs of punctures of trivial cylinders. A class of this relation is a chain. The ends of the chain are the punctures off the trivial cylinders and the free punctures.

* `exists_other_end`: for two matchings `r`, `s` on a finite class, a point without partner for `s` is not the only end of its class: otherwise the class would have an even and an odd number of points.
* `BuildingData.IsBuilding.exists_end_of_not_trivial`: a puncture off the trivial cylinders is joined to another such puncture or to a free puncture.
* `BuildingData.IsBuilding.exists_end_of_free`: a free puncture of a trivial cylinder is joined to another free puncture or to a puncture off the trivial cylinders.
* `BuildingData.IsBuilding.joined_free`: a chain which ends at a free puncture does not contain two punctures off the trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric Relation
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. Two matchings -/

/-- **The other end of a chain.** `r` and `s` are matchings without fixed points, and the class of `x` is finite. If `x` has no partner for `s`, then the class contains another point without partner for `s`, or a point without partner for `r`. -/
theorem exists_other_end {S : Type} {r s : S → S → Prop} (hr : ∀ x y z, r x y → r x z → y = z) (hs : ∀ x y z, s x y → s x z → y = z) (hr' : ∀ x y, r x y → r y x) (hs' : ∀ x y, s x y → s y x) (hri : ∀ x, ¬ r x x) (hsi : ∀ x, ¬ s x x)
    {x : S} (hx : ∀ y, ¬ s x y) (hf : {y | ReflTransGen (fun a b => r a b ∨ s a b) x y}.Finite) :
    (∃ y, y ≠ x ∧ ReflTransGen (fun a b => r a b ∨ s a b) x y ∧ ∀ z, ¬ s y z) ∨ ∃ y, ReflTransGen (fun a b => r a b ∨ s a b) x y ∧ ∀ z, ¬ r y z := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  have h1 : ∀ y, y ≠ x → ReflTransGen (fun a b => r a b ∨ s a b) x y → ∃ z, s y z := fun y h2 h3 => by
    by_contra h4
    exact hcon.1 ⟨y, h2, h3, fun z hz => h4 ⟨z, hz⟩⟩
  have h2 : ∀ y, ReflTransGen (fun a b => r a b ∨ s a b) x y → ∃ z, r y z := fun y h3 => by
    by_contra h4
    exact hcon.2 ⟨y, h3, fun z hz => h4 ⟨z, hz⟩⟩
  choose! f hF using h1
  choose! g hG using h2
  have hm : ∀ y, y ∈ hf.toFinset ↔ ReflTransGen (fun a b => r a b ∨ s a b) x y := fun y => hf.mem_toFinset
  have hgm : ∀ y, ReflTransGen (fun a b => r a b ∨ s a b) x y → ReflTransGen (fun a b => r a b ∨ s a b) x (g y) := fun y hy => hy.tail (Or.inl (hG y hy))
  have hfm : ∀ y, y ≠ x → ReflTransGen (fun a b => r a b ∨ s a b) x y → ReflTransGen (fun a b => r a b ∨ s a b) x (f y) := fun y h hy => hy.tail (Or.inr (hF y h hy))
  have hfx : ∀ y, y ≠ x → ReflTransGen (fun a b => r a b ∨ s a b) x y → f y ≠ x := fun y h hy he => hx y (hs' _ _ (he ▸ hF y h hy))
  have a1 : ∑ _y ∈ hf.toFinset, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun y _ => g y) (fun _ _ => by decide) (fun y hy _ h => ?_) (fun y hy => (hm _).2 (hgm y ((hm y).1 hy))) fun y hy => ?_
    · have h3 := hG y ((hm y).1 hy)
      rw [h] at h3
      exact hri y h3
    · have h3 := (hm y).1 hy
      exact hr _ _ _ (hG _ (hgm y h3)) (hr' _ _ (hG y h3))
  have a2 : ∑ _y ∈ hf.toFinset.erase x, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun y _ => f y) (fun _ _ => by decide) (fun y hy _ h => ?_) (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hy
      have h5 := hF y h3 ((hm y).1 h4)
      rw [h] at h5
      exact hsi y h5
    · obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hy
      exact Finset.mem_erase.2 ⟨hfx y h3 ((hm y).1 h4), (hm _).2 (hfm y h3 ((hm y).1 h4))⟩
    · obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hy
      have h5 := (hm y).1 h4
      exact hs _ _ _ (hF _ (hfx y h3 h5) (hfm y h3 h5)) (hs' _ _ (hF y h3 h5))
  rw [← Finset.add_sum_erase hf.toFinset (fun _ => (1 : ZMod 2)) ((hm x).2 .refl), a2, add_zero] at a1
  exact absurd a1 (by decide)

/-! ## 2. The punctures of a building -/

namespace BuildingData.IsBuilding

open SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q]
  {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀)
include hB

theorem finite_joined (x : X.S) : {y | CylJoined B x y}.Finite := by
  refine (hB.finite_punct.insert x).subset fun y hy => ?_
  by_cases h : y = x
  · exact Or.inl h
  · exact Or.inr (CylJoined.mem_punct_of hB hy h)

/-- A puncture of a trivial cylinder has a partner on the cylinder. -/
theorem exists_cylPair {x : X.S} (hx : x ∈ B.punct) (ht : B.IsTrivialCyl x) : ∃ y, B.IsCylPair x y ∨ B.IsCylPair y x := by
  obtain ⟨z, hz, z', hz', m1, m2, -⟩ := BuildingData.IsTrivialCyl.exists_punct hB ht
  have h1 : connectedComponent x = connectedComponent z' := connectedComponent_eq m2
  rcases hx with hx | hx
  · exact ⟨z', Or.inr ⟨hz', hx, h1 ▸ mem_connectedComponent, (BuildingData.isTrivialCyl_congr h1).1 ht⟩⟩
  · exact ⟨z, Or.inl ⟨hx, hz, m1, ht⟩⟩

omit hB in
/-- A puncture without partner for the interfaces is free. -/
theorem _root_.SFT.BuildingData.mem_free_of {x : X.S} (hx : x ∈ B.punct) (h : ∀ y, ¬ (B.IsIface x y ∨ B.IsIface y x)) : x ∈ B.neg ∪ B.pos := by
  rcases hx with (hx | ⟨y, hx⟩) | (hx | ⟨y, hx⟩)
  · exact Or.inr hx
  · exact absurd (Or.inl hx) (h y)
  · exact Or.inl hx
  · exact absurd (Or.inr hx) (h y)

/-- A free puncture has no partner for the interfaces. -/
theorem not_iface_of_free {x : X.S} (hx : x ∈ B.neg ∪ B.pos) (y : X.S) : ¬ (B.IsIface x y ∨ B.IsIface y x) := fun h => by
  have h1 : x ∉ X.nodalPts := fun h => disjoint_left.1 hB.free_nodal (hx.elim (fun h => Or.inl (Or.inl h)) Or.inr) h
  rcases h with h | h
  · exact h1 ⟨_, h.1, Sym2.mem_mk_left _ _⟩
  · exact h1 ⟨_, h.1, Sym2.mem_mk_right _ _⟩

omit hB in
theorem not_iface_self (x : X.S) : ¬ (B.IsIface x x ∨ B.IsIface x x) := fun h => by
  have h1 := (or_self_iff.1 h).2
  omega

theorem not_cylPair_self (x : X.S) : ¬ (B.IsCylPair x x ∨ B.IsCylPair x x) := fun h =>
  let h1 := or_self_iff.1 h
  disjoint_left.1 hB.disjoint_punct h1.2.1 h1.1

/-- **A puncture off the trivial cylinders** is joined to another one, or to a free puncture. -/
theorem exists_end_of_not_trivial {x : X.S} (hx : x ∈ B.punct) (ht : ¬ B.IsTrivialCyl x) : (∃ y ∈ B.punct, ¬ B.IsTrivialCyl y ∧ y ≠ x ∧ CylJoined B x y) ∨ ∃ y ∈ B.neg ∪ B.pos, CylJoined B x y := by
  rcases exists_other_end (r := fun a b => B.IsIface a b ∨ B.IsIface b a) (s := fun a b => B.IsCylPair a b ∨ B.IsCylPair b a) (fun _ _ _ => hB.iface_unique) (fun _ _ _ => hB.cylPair_unique) (fun _ _ => Or.symm) (fun _ _ => Or.symm)
    not_iface_self hB.not_cylPair_self (not_cylPair_of ht) (hB.finite_joined x) with ⟨y, h1, h2, h3⟩ | ⟨y, h2, h3⟩
  · have h4 : y ∈ B.punct := CylJoined.mem_punct_of hB h2 h1
    refine Or.inl ⟨y, h4, fun h => ?_, h1, h2⟩
    obtain ⟨z, hz⟩ := hB.exists_cylPair h4 h
    exact h3 z hz
  · have h4 : y ∈ B.punct := by
      by_cases h : y = x
      · exact h ▸ hx
      · exact CylJoined.mem_punct_of hB h2 h
    exact Or.inr ⟨y, BuildingData.mem_free_of h4 h3, h2⟩

/-- **A free puncture** is joined to another one, or to a puncture off the trivial cylinders. -/
theorem exists_end_of_free {x : X.S} (hx : x ∈ B.neg ∪ B.pos) : (∃ y ∈ B.neg ∪ B.pos, y ≠ x ∧ CylJoined B x y) ∨ ∃ y ∈ B.punct, ¬ B.IsTrivialCyl y ∧ CylJoined B x y := by
  have hx' : x ∈ B.punct := hx.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  have key : ∀ {y}, ReflTransGen (fun a b => (B.IsCylPair a b ∨ B.IsCylPair b a) ∨ (B.IsIface a b ∨ B.IsIface b a)) x y → CylJoined B x y := fun h => ReflTransGen.mono (fun _ _ => Or.symm) _ _ h
  rcases exists_other_end (r := fun a b => B.IsCylPair a b ∨ B.IsCylPair b a) (s := fun a b => B.IsIface a b ∨ B.IsIface b a) (fun _ _ _ => hB.cylPair_unique) (fun _ _ _ => hB.iface_unique) (fun _ _ => Or.symm) (fun _ _ => Or.symm)
    hB.not_cylPair_self not_iface_self (hB.not_iface_of_free hx) ((hB.finite_joined x).subset fun _ h => key h) with ⟨y, h1, h2, h3⟩ | ⟨y, h2, h3⟩
  · exact Or.inl ⟨y, BuildingData.mem_free_of (CylJoined.mem_punct_of hB (key h2) h1) h3, h1, key h2⟩
  · have h4 : y ∈ B.punct := by
      by_cases h : y = x
      · exact h ▸ hx'
      · exact CylJoined.mem_punct_of hB (key h2) h
    refine Or.inr ⟨y, h4, fun h => ?_, key h2⟩
    obtain ⟨z, hz⟩ := hB.exists_cylPair h4 h
    exact h3 z hz

/-- **A chain which ends at a free puncture** does not contain two punctures off the trivial cylinders. -/
theorem joined_free {z z' w : X.S} (hz : ¬ B.IsTrivialCyl z) (h1 : z' ∈ B.neg ∪ B.pos) (hw : ¬ B.IsTrivialCyl w) (h : CylJoined B z z') (h' : CylJoined B z w) : w = z :=
  not_joined_ends (r := fun a b => B.IsIface a b ∨ B.IsIface b a) (s := fun a b => B.IsCylPair a b ∨ B.IsCylPair b a) (fun _ _ _ => hB.iface_unique) (fun _ _ _ => hB.cylPair_unique) (fun _ _ => Or.symm) (fun _ _ => Or.symm)
    (not_cylPair_of hz) (hB.not_iface_of_free h1) (not_cylPair_of hw) h h'

end BuildingData.IsBuilding

end SFT

import SFT.Perturbation.SameShapeNecks
import SFT.Perturbation.UniqueSurfacesPairs

/-!
# Chains of pairs, and sets of a glued surface which come from classes of ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

* `eq_of_joined_ends`, `not_joined_ends`: two matchings `r`, `s` divide a set into chains, and a chain has at most two ends. If one end has no partner for `s`, then at most one other point has no partner for `r`, and in this case there is no further point without partner for `s`.
* **`IsEndGluing.subset_class`**: let `C` be an open set in the surface before the gluing, whose boundary lies in a closed set `F`, and which contains with an end also the partner of this end. Then a connected set which does not meet the image of `F` lies in the image of `C`, if it meets it at a point which does not lie deep in a neck.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric Relation

noncomputable section

namespace SFT

/-! ## 1. The ends of a chain -/

section Matching

variable {S : Type} {r s : S → S → Prop} (hr : ∀ x y z, r x y → r x z → y = z) (hs : ∀ x y z, s x y → s x z → y = z) (hr' : ∀ x y, r x y → r y x) (hs' : ∀ x y, s x y → s y x)
include hr hs hr' hs'

/-- The number of steps to a point without partner for `r` is even, and the walk ends there. -/
theorem JoinWalk.last_r {x : S} {m : ℕ} {y : S} (h : JoinWalk r s x m y) (hy : ∀ z, ¬ r y z) : Even m ∧ ∀ m', m < m' → ∀ z, ¬ JoinWalk r s x m' z := by
  have h1 : Even m := by
    rcases m with - | k
    · exact Even.zero
    · obtain ⟨w, -, h2⟩ := h
      by_cases hk : Even k
      · rw [if_pos hk] at h2; exact absurd (hr' _ _ h2) (hy _)
      · exact (Nat.not_even_iff_odd.1 hk).add_one
  have h2 : ∀ z, ¬ JoinWalk r s x (m + 1) z := by
    rintro z ⟨w, h2, h3⟩
    rw [if_pos h1] at h3
    obtain rfl := JoinWalk.unique hr hs h2 h
    exact hy _ h3
  refine ⟨h1, fun m' hm => ?_⟩
  induction hm with
  | refl => exact h2
  | step _ ih => rintro z ⟨w, h3, -⟩; exact ih _ h3

/-- **At most one point without partner for `r`** is joined to a point without partner for `s`. -/
theorem eq_of_joined_ends {x y z : S} (hx : ∀ y, ¬ s x y) (hy : ∀ w, ¬ r y w) (hz : ∀ w, ¬ r z w) (hxy : ReflTransGen (fun a b => r a b ∨ s a b) x y) (hxz : ReflTransGen (fun a b => r a b ∨ s a b) x z) : y = z := by
  obtain ⟨m, hm⟩ := exists_joinWalk hr hs hr' hs' hx hxy
  obtain ⟨m', hm'⟩ := exists_joinWalk hr hs hr' hs' hx hxz
  rcases lt_trichotomy m m' with h | rfl | h
  · exact absurd hm' ((hm.last_r hr hs hr' hs' hy).2 _ h _)
  · exact hm.unique hr hs hm'
  · exact absurd hm ((hm'.last_r hr hs hr' hs' hz).2 _ h _)

/-- **A chain between two points without partner for `s`** contains no point without partner for `r`. -/
theorem not_joined_ends {x y z : S} (hx : ∀ y, ¬ s x y) (hy : ∀ w, ¬ r y w) (hz : ∀ w, ¬ s z w) (hxy : ReflTransGen (fun a b => r a b ∨ s a b) x y) (hxz : ReflTransGen (fun a b => r a b ∨ s a b) x z) : z = x := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_joinWalk hr hs hr' hs' hx hxy
  obtain ⟨m', hm'⟩ := exists_joinWalk hr hs hr' hs' hx hxz
  have h1 := hm.last_r hr hs hr' hs' hy
  have h2 := hm'.last hr hs hr' hs' hz hne
  rcases lt_trichotomy m m' with h | rfl | h
  · exact h1.2 _ h _ hm'
  · exact Nat.not_even_iff_odd.2 h2.1 h1.1
  · exact h2.2 _ h _ hm

end Matching

/-! ## 2. Sets of the glued surface -/

section Class

variable {S T E : Type} [TopologicalSpace S] [TopologicalSpace T] {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {π : S → T}

/-- The points which do not lie deep in a neck: in the disc of a glued end `e` the coordinate satisfies `|c_e| < ε₀ |h_e|`. -/
def shallowDom (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (ε₀ : ℝ) : Set S := {p | p ∈ 𝔓.dom 𝔇 1 univ ∧ ∀ e ∈ 𝔓.A, 𝔓.c e ≠ 0 → p ∈ 𝔇.D e → ‖𝔓.c e‖ < ε₀ * ‖𝔇.h e p‖}

/-- **A set of points which belongs to a class of ends**, with boundary in `F`: `κ e` says that the end `e` belongs to the class. -/
structure IsClassSet (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (ε₀ : ℝ) (C F : Set S) (κ : E → Prop) : Prop where
  isOpen : IsOpen C
  isClosed : IsClosed (C ∪ F)
  /-- a point of `C` in the disc of a glued end belongs to the class of this end -/
  of_mem : ∀ e ∈ 𝔓.A, 𝔓.c e ≠ 0 → ∀ p ∈ 𝔇.D e, p ∈ C → κ e
  partner : ∀ e ∈ 𝔓.A, 𝔓.c e ≠ 0 → κ e → κ (𝔓.σ e)
  mem : ∀ e ∈ 𝔓.A, 𝔓.c e ≠ 0 → κ e → ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < ε₀ → p ∈ C

variable [Finite E] {ε₀ : ℝ} (hG : IsEndGluing 1 univ 𝔇 𝔓 π univ) (hε : 0 < ε₀) (hDcl : ∀ e ∈ 𝔓.A, IsClosed {p | p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ * ε₀ ≤ ‖𝔓.c e‖})
  (hdom : IsOpen (𝔓.dom 𝔇 1 univ)) (hπ : ∀ U ⊆ 𝔓.dom 𝔇 1 univ, IsOpen U → IsOpen (π '' U)) (hc : ∀ e ∈ 𝔓.A, ‖𝔓.c e‖ < ε₀ ^ 2)

include hdom hDcl in
theorem isOpen_shallowDom : IsOpen (shallowDom 𝔇 𝔓 ε₀) := by
  have h1 : shallowDom 𝔇 𝔓 ε₀ = 𝔓.dom 𝔇 1 univ ∩ ⋂ e ∈ {e | e ∈ 𝔓.A ∧ 𝔓.c e ≠ 0}, {p | p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ * ε₀ ≤ ‖𝔓.c e‖}ᶜ := by
    ext p
    refine and_congr_right fun _ => ?_
    rw [mem_iInter₂]
    refine ⟨fun h e he h1 => absurd (h e he.1 he.2 h1.1) (not_lt.2 (by rw [mul_comm]; exact h1.2)), fun h e he h0 hp => ?_⟩
    by_contra h2
    exact h e ⟨he, h0⟩ ⟨hp, by rw [mul_comm]; exact not_lt.1 h2⟩
  rw [h1]
  exact hdom.inter ((toFinite _).isOpen_biInter fun e he => (hDcl e he.1).isOpen_compl)

include hG hε hc

/-- Every point of the glued surface has a representative which does not lie deep in a neck. -/
theorem exists_shallow (t : T) : ∃ p ∈ shallowDom 𝔇 𝔓 ε₀, π p = t := by
  obtain ⟨p, hp, rfl⟩ := (hG.onto t).1 (mem_univ t)
  by_cases h : p ∈ shallowDom 𝔇 𝔓 ε₀
  · exact ⟨p, h, rfl⟩
  have h1 : ∃ e ∈ 𝔓.A, 𝔓.c e ≠ 0 ∧ p ∈ 𝔇.D e ∧ ε₀ * ‖𝔇.h e p‖ ≤ ‖𝔓.c e‖ := by
    by_contra h1
    push Not at h1
    exact h ⟨hp, fun e he h0 hpe => h1 e he h0 hpe⟩
  obtain ⟨e, he, h0, hpe, h1⟩ := h1
  obtain ⟨q, hqe, h2, h3⟩ := hG.exists_partner le_rfl he (hp.2 e he h0 hpe)
  have hq : q ∈ 𝔓.dom 𝔇 1 univ := ⟨mem_univ q, fun e' he' _ hqe' => by
    obtain rfl := hG.discs.disj _ he' _ (hG.pairs.mem _ he) q hqe' hqe
    have h4 : ‖𝔇.h e p‖ * ‖𝔇.h (𝔓.σ e) q‖ = ‖𝔓.c e‖ := by rw [← norm_mul, h2]
    have h5 : 0 < ‖𝔇.h (𝔓.σ e) q‖ := by
      by_contra h8
      have h9 : ‖𝔇.h (𝔓.σ e) q‖ = 0 := le_antisymm (not_lt.1 h8) (norm_nonneg _)
      rw [h9, mul_zero] at h4
      exact h0 (norm_eq_zero.1 h4.symm)
    rw [hG.pairs.c_σ e he, ← h4]
    exact mul_lt_mul_of_pos_right (hG.discs.lt e he p hpe) h5⟩
  refine ⟨q, ⟨hq, fun e' he' h0' hqe' => ?_⟩, ((hG.eq_iff p hp q hq).2 (Or.inr ⟨e, he, h0, ⟨hpe, hG.discs.lt e he p hpe⟩, ⟨hqe, h3⟩, h2⟩)).symm⟩
  obtain rfl := hG.discs.disj _ he' _ (hG.pairs.mem _ he) q hqe' hqe
  have h4 : ‖𝔇.h e p‖ * ‖𝔇.h (𝔓.σ e) q‖ = ‖𝔓.c e‖ := by rw [← norm_mul, h2]
  have h5 := norm_pos_iff.2 h0
  rw [hG.pairs.c_σ e he]
  have h6 : ‖𝔇.h e p‖ < ε₀ := by
    have := hc e he
    by_contra h7
    nlinarith
  have h7 : 0 < ‖𝔇.h (𝔓.σ e) q‖ := by
    by_contra h8
    have : ‖𝔇.h (𝔓.σ e) q‖ = 0 := le_antisymm (not_lt.1 h8) (norm_nonneg _)
    rw [this, mul_zero] at h4; linarith
  rw [← h4]
  exact mul_lt_mul_of_pos_right h6 h7

variable {C F : Set S} {κ : E → Prop} (hC : IsClassSet 𝔇 𝔓 ε₀ C F κ)
include hC

omit hε hc in
/-- For points which do not lie deep in a neck it does not matter by which point they are represented. -/
theorem mem_class_of_eq {p q : S} (hp : p ∈ shallowDom 𝔇 𝔓 ε₀) (hq : q ∈ 𝔓.dom 𝔇 1 univ) (h : π p = π q) (hpC : p ∈ C) : q ∈ C := by
  rcases (hG.eq_iff p hp.1 q hq).1 h with rfl | ⟨e, he, h0, h1, h2, h3⟩
  · exact hpC
  · have h4 := hC.partner e he h0 (hC.of_mem e he h0 p h1.1 hpC)
    have h5 := hp.2 e he h0 h1.1
    have h6 : ‖𝔇.h e p‖ * ‖𝔇.h (𝔓.σ e) q‖ = ‖𝔓.c e‖ := by rw [← norm_mul, h3]
    refine hC.mem _ (hG.pairs.mem e he) (by rw [hG.pairs.c_σ e he]; exact h0) h4 q h2.1 ?_
    have h7 : 0 < ‖𝔇.h e p‖ := by
      by_contra h8
      have : ‖𝔇.h e p‖ = 0 := le_antisymm (not_lt.1 h8) (norm_nonneg _)
      rw [this, zero_mul] at h6
      exact h0 (norm_eq_zero.1 h6.symm)
    rw [← h6, mul_comm ε₀] at h5
    exact lt_of_mul_lt_mul_left h5 h7.le

include hDcl hdom hπ in
/-- **A connected set which does not meet the image of `F`** lies in the image of `C`, if it meets the image of `C` at a point which does not lie deep in a neck. -/
theorem IsEndGluing.subset_class {M : Set T} (hM : IsPreconnected M) (hF : ∀ p ∈ 𝔓.dom 𝔇 1 univ, p ∈ F → π p ∉ M) (h : ∃ p ∈ shallowDom 𝔇 𝔓 ε₀, p ∈ C ∧ π p ∈ M) : ∀ q ∈ shallowDom 𝔇 𝔓 ε₀, π q ∈ M → q ∈ C := by
  have ho := isOpen_shallowDom hDcl hdom
  have h1 : M ⊆ π '' (shallowDom 𝔇 𝔓 ε₀ ∩ C) := by
    refine hM.subset_left_of_subset_union (v := π '' (shallowDom 𝔇 𝔓 ε₀ ∩ (C ∪ F)ᶜ)) (hπ _ (fun p hp => hp.1.1) (ho.inter hC.isOpen)) (hπ _ (fun p hp => hp.1.1) (ho.inter hC.isClosed.isOpen_compl)) ?_ (fun t ht => ?_) ?_
    · rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h2⟩
      exact hq.2 (Or.inl (mem_class_of_eq hG hC hp.1 hq.1.1 h2.symm hp.2))
    · obtain ⟨p, hp, rfl⟩ := exists_shallow hG hε hc t
      by_cases h2 : p ∈ C
      · exact Or.inl ⟨p, ⟨hp, h2⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp, fun h3 => h3.elim h2 fun h3 => hF p hp.1 h3 ht⟩, rfl⟩
    · obtain ⟨p, h2, h3, h4⟩ := h
      exact ⟨_, h4, p, ⟨h2, h3⟩, rfl⟩
  intro q hq h2
  obtain ⟨p, hp, h3⟩ := h1 h2
  exact mem_class_of_eq hG hC hp.1 hq.1 h3 hp.2

end Class

end SFT

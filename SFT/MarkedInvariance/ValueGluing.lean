import Mathlib

/-!
# Two measures on a compact space which are proportional near each point

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Section 2.3.

Let `κ` and `ν` be finitely additive functions on the Borel sets of a compact space `Q`. Near each point let `κ(V') ν(V) = κ(V) ν(V')` hold for all Borel sets `V`, `V'`. Let `U` be open and preconnected, let `κ` and `ν` vanish on the Borel sets which are disjoint from `U`, and let `κ` be non-zero on some Borel set in each neighbourhood of each point of `U`.

* **`exists_const_of_local_proportional`**: there is one constant `c` with `ν(V) = c κ(V)` for all Borel sets `V`.

It is used with `U = {q | η q ≠ 0}`, where `κ(V)` is the integral over the constant spheres with value in `V`, and `ν(V)` is the integral over the solutions near a given one in the normal form, with the value of the marked sphere in `V`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Filter Topology

namespace SFT

variable {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]

/-- A finitely additive function which vanishes on the Borel sets in a neighbourhood of each point of a compact space is `0`. -/
theorem eq_zero_of_local_zero [CompactSpace Q] {σ : Set Q → ℝ} (hσ : ∀ V W, MeasurableSet V → MeasurableSet W → Disjoint V W → σ (V ∪ W) = σ V + σ W) (h : ∀ q, ∃ A ∈ 𝓝 q, ∀ V ⊆ A, MeasurableSet V → σ V = 0) {V : Set Q} (hV : MeasurableSet V) : σ V = 0 := by
  have h0 : σ ∅ = 0 := by have := hσ ∅ ∅ .empty .empty (disjoint_empty _); simp only [union_empty] at this; linarith
  have key : ∃ O : Set Q, IsOpen O ∧ univ ⊆ O ∧ ∀ V ⊆ O, MeasurableSet V → σ V = 0 := by
    refine isCompact_univ.induction_on (p := fun s => ∃ O : Set Q, IsOpen O ∧ s ⊆ O ∧ ∀ V ⊆ O, MeasurableSet V → σ V = 0) ⟨∅, isOpen_empty, subset_rfl, fun V hV _ => by rw [subset_empty_iff.1 hV, h0]⟩ (fun s t hst ⟨O, h1, h2, h3⟩ => ⟨O, h1, hst.trans h2, h3⟩) ?_ ?_
    · rintro s t ⟨O, h1, h2, h3⟩ ⟨O', h1', h2', h3'⟩
      refine ⟨O ∪ O', h1.union h1', union_subset_union h2 h2', fun V hV hm => ?_⟩
      have e := hσ (V ∩ O) (V \ O) (hm.inter h1.measurableSet) (hm.diff h1.measurableSet) (disjoint_sdiff_right.mono_left inter_subset_right)
      rw [inter_union_sdiff, h3 _ inter_subset_right (hm.inter h1.measurableSet), h3' _ (fun x hx => (hV hx.1).resolve_left hx.2) (hm.diff h1.measurableSet), add_zero] at e
      exact e
    · intro q _
      obtain ⟨A, hA, h1⟩ := h q
      obtain ⟨O, h2, h3, h4⟩ := mem_nhds_iff.1 hA
      exact ⟨O, nhdsWithin_le_nhds (h3.mem_nhds h4), O, h3, subset_rfl, fun V hV => h1 V (hV.trans h2)⟩
  obtain ⟨O, -, h1, h2⟩ := key
  exact h2 V ((subset_univ V).trans h1) hV

/-- **Two measures on a compact space which are proportional near each point are proportional**, if the set outside of which they vanish is connected. -/
theorem exists_const_of_local_proportional [CompactSpace Q] {κ ν : Set Q → ℝ} (hκ : ∀ V W, MeasurableSet V → MeasurableSet W → Disjoint V W → κ (V ∪ W) = κ V + κ W) (hν : ∀ V W, MeasurableSet V → MeasurableSet W → Disjoint V W → ν (V ∪ W) = ν V + ν W)
    {U : Set Q} (hU : IsPreconnected U) (h0 : ∀ V, MeasurableSet V → Disjoint V U → κ V = 0) (h0' : ∀ V, MeasurableSet V → Disjoint V U → ν V = 0)
    (hne : ∀ q ∈ U, ∀ N ∈ 𝓝 q, ∃ V ⊆ N, MeasurableSet V ∧ κ V ≠ 0) (h : ∀ q, ∃ A ∈ 𝓝 q, ∀ V ⊆ A, ∀ V' ⊆ A, MeasurableSet V → MeasurableSet V' → κ V' * ν V = κ V * ν V') :
    ∃ c : ℝ, ∀ V, MeasurableSet V → ν V = c * κ V := by
  classical
  choose A hA hAp using h
  -- the constant near a point of `U`
  have h1 : ∀ q : U, ∃ c : ℝ, ∀ V ⊆ interior (A q), MeasurableSet V → ν V = c * κ V := fun q => by
    obtain ⟨V', h2, h3, h4⟩ := hne q q.2 _ (interior_mem_nhds.2 (hA q))
    refine ⟨ν V' / κ V', fun V hV hm => ?_⟩
    have := hAp q V (hV.trans interior_subset) V' (h2.trans interior_subset) hm h3
    field_simp
    linarith
  choose c hc using h1
  have huniq : ∀ q q' : U, (q' : Q) ∈ interior (A q) → c q' = c q := fun q q' hq => by
    obtain ⟨V, h2, h3, h4⟩ := hne q' q'.2 _ (inter_mem (isOpen_interior.mem_nhds hq) (interior_mem_nhds.2 (hA q')))
    exact mul_right_cancel₀ h4 ((hc q' V (h2.trans inter_subset_right) h3).symm.trans (hc q V (h2.trans inter_subset_left) h3))
  have hloc : IsLocallyConstant c := IsLocallyConstant.iff_eventually_eq _ |>.2 fun q => by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 (hA q))] with q' hq' using huniq q q' hq'
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ∀ q, c q = c₀ := by
    rcases isEmpty_or_nonempty U with hE | ⟨⟨q₀⟩⟩
    · exact ⟨0, fun q => (hE.false q).elim⟩
    · exact ⟨c q₀, fun q => hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)⟩
  refine ⟨c₀, fun V hV => sub_eq_zero.1 (eq_zero_of_local_zero (σ := fun V => ν V - c₀ * κ V) (fun V W h2 h3 h4 => by simp only [hκ V W h2 h3 h4, hν V W h2 h3 h4]; ring) (fun q => ?_) hV)⟩
  refine ⟨interior (A q), interior_mem_nhds.2 (hA q), fun V hV hm => ?_⟩
  by_cases hq : Disjoint (interior (A q)) U
  · simp only [h0 V hm (hq.mono_left hV), h0' V hm (hq.mono_left hV), mul_zero, sub_zero]
  · obtain ⟨q', h2, h3⟩ := not_disjoint_iff.1 hq
    obtain ⟨V', h4, h5, h6⟩ := hne q' h3 _ (inter_mem (isOpen_interior.mem_nhds h2) (interior_mem_nhds.2 (hA q')))
    have e1 := hc ⟨q', h3⟩ V' (h4.trans inter_subset_right) h5
    have e2 := hAp q V (hV.trans interior_subset) V' ((h4.trans inter_subset_left).trans interior_subset) hm h5
    rw [e1, hc₀] at e2
    exact sub_eq_zero.2 (mul_left_cancel₀ h6 (by linarith))

end SFT

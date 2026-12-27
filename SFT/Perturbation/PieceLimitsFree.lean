import SFT.Building.StraightenSplitChain

/-!
# Decomposition of glued surfaces: a cylinder with one free end is removed

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7 (trivial cylinders).

`Θ` is a gluing (`IsEndGluing`), and `C` is a component which is a sphere with two ends `e₁`, `e₂`, the coordinates `s w`, `s / w` there, where only `e₁` belongs to a pair; `e₂` is a free puncture. If the constant of the pair of `e₁` is not `0`, the same
surface is glued without `C`, and `σ e₁` becomes a free end. This completes `StraightenSplitDrop.lean`, where both ends belong to pairs. A chain of cylinders which ends at a free puncture is removed one by one, beginning at the free puncture.

* `EndPairs.dropFree`, `freeRep`: the pairs without the pair of `e₁`; the representative of a point near `σ e₁`.
* **`FreeDropHyp.isEndGluing`**: `Θ ∘ freeRep` is the gluing at the remaining pairs, with the same image.
* **`FreeDropHyp.through`**: near `σ e₁` the new map is `p ↦ Θ(g₂(s h(p) / c_{e₁}))`; **`FreeDropHyp.local`**: so local properties of `Θ` which are preserved by the coordinates hold for the new map.
* `FreeCylHyp`, **`FreeCylHyp.exists_dropFreeAll`**: a list of cylinders in which every cylinder has a free end when its turn comes; all are removed, and the result is the same.
* **`IsEndGluing.exists_equiv`**: two gluings of the same discs at the same pairs have the same result.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function

noncomputable section

namespace SFT

variable {S T T' E ι : Type}

/-! ## 1. Two gluings with the same data -/

/-- **The result of a gluing is determined by the discs and the pairs with their constants.** -/
theorem IsEndGluing.exists_equiv {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {Θ' : S → T'} (H : IsEndGluing r U 𝔇 𝔓 Θ univ) (H' : IsEndGluing r U 𝔇 𝔓 Θ' univ) :
    ∃ e : T ≃ T', ∀ p ∈ 𝔓.dom 𝔇 r U, e (Θ p) = Θ' p := by
  choose f hf hf' using fun t : T => (H.onto t).1 (mem_univ t)
  choose g hg hg' using fun t : T' => (H'.onto t).1 (mem_univ t)
  have key : ∀ p ∈ 𝔓.dom 𝔇 r U, ∀ q ∈ 𝔓.dom 𝔇 r U, (Θ p = Θ q ↔ Θ' p = Θ' q) := fun p hp q hq => by rw [H.eq_iff p hp q hq, H'.eq_iff p hp q hq]
  exact ⟨⟨fun t => Θ' (f t), fun t => Θ (g t), fun t => ((key _ (hg _) _ (hf t)).2 (hg' _)).trans (hf' t), fun t => ((key _ (hf _) _ (hg t)).1 (hf' _)).trans (hg' t)⟩,
    fun p hp => (key _ (hf _) p hp).1 (hf' _)⟩

/-- The same if the result of the second gluing is a part `R` of the space. -/
theorem IsEndGluing.exists_injective {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {Θ' : S → T'} {R : Set T'} (H : IsEndGluing r U 𝔇 𝔓 Θ univ) (H' : IsEndGluing r U 𝔇 𝔓 Θ' R) :
    ∃ e : T → T', Injective e ∧ range e = R ∧ ∀ p ∈ 𝔓.dom 𝔇 r U, e (Θ p) = Θ' p := by
  choose f hf hf' using fun t : T => (H.onto t).1 (mem_univ t)
  have key : ∀ p ∈ 𝔓.dom 𝔇 r U, ∀ q ∈ 𝔓.dom 𝔇 r U, (Θ p = Θ q ↔ Θ' p = Θ' q) := fun p hp q hq => by rw [H.eq_iff p hp q hq, H'.eq_iff p hp q hq]
  have hv : ∀ p ∈ 𝔓.dom 𝔇 r U, Θ' (f (Θ p)) = Θ' p := fun p hp => (key _ (hf _) p hp).1 (hf' _)
  refine ⟨fun t => Θ' (f t), fun t t' h => (hf' t).symm.trans (((key _ (hf t) _ (hf t')).2 h).trans (hf' t')), ?_, hv⟩
  ext t
  refine ⟨?_, fun ht => ?_⟩
  · rintro ⟨u, rfl⟩; exact (H'.onto _).2 ⟨_, hf u, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := (H'.onto t).1 ht
    exact ⟨Θ p, hv p hp⟩

/-! ## 2. The removal of a cylinder with a free end -/

/-- The pairs without the pair of `e₁`. -/
def EndPairs.dropFree (𝔓 : EndPairs E) (e₁ : E) : EndPairs E := 𝔓.without {e₁, 𝔓.σ e₁}

open Classical in
/-- **The representative in the domain of the first gluing.** -/
def freeRep (𝔓 : EndPairs E) (𝔇 : EndDiscs S E) (r : ℝ) (e₁ : E) (g₂ : ℂ → S) (s : ℂ) (p : S) : S :=
  if 𝔓.IsDeep 𝔇 r e₁ p then g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) else p

/-- The hypotheses for the removal of the cylinder `C`, whose end `e₂` is free. -/
structure FreeDropHyp (r : ℝ) (U : Set S) (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (Θ : S → T) (R : Set T) (C : Set S) (e₁ e₂ : E) (g₁ g₂ : ℂ → S) (s : ℂ) : Prop where
  glue : IsEndGluing r U 𝔇 𝔓 Θ R
  r_pos : 0 < r
  r_le : r ≤ 1
  cyl : 𝔇.IsCyl C e₁ e₂ g₁ g₂ s
  mem₁ : e₁ ∈ 𝔓.A
  c_ne : 𝔓.c e₁ ≠ 0
  sub : C ⊆ U
  off : ∀ e ∈ 𝔓.A, e ≠ e₁ → Disjoint (𝔇.D e) C

namespace FreeDropHyp

variable {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T} {C : Set S} {e₁ e₂ : E} {g₁ g₂ : ℂ → S} {s : ℂ}
  (H : FreeDropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s)
include H

theorem s_ne : s ≠ 0 := norm_pos_iff.1 (one_pos.trans_le H.cyl.one_le)

theorem σ_ne : 𝔓.σ e₁ ≠ e₁ := H.glue.pairs.ne _ H.mem₁

theorem σ_mem : 𝔓.σ e₁ ∈ 𝔓.A := H.glue.pairs.mem _ H.mem₁

theorem notMem_C {p : S} (hp : p ∈ 𝔇.D (𝔓.σ e₁)) : p ∉ C := fun h => disjoint_left.1 (H.off _ H.σ_mem H.σ_ne) hp h

/-- The coordinate at `e₁` of the point `g₂ x`. -/
theorem h_g₂ {x : ℂ} (hx : x ≠ 0) : (g₂ x ∈ 𝔇.D e₁ ↔ ‖s / x‖ < 1) ∧ (‖s / x‖ < 1 → 𝔇.h e₁ (g₂ x) = s / x) := by
  have e : g₁ x⁻¹ = g₂ x := (H.cyl.eq_iff _ _).2 (inv_mul_cancel₀ hx)
  rw [← e, div_eq_mul_inv]
  exact ⟨H.cyl.disc₁ _, H.cyl.val₁ _⟩

/-- The point `g₂ 0` does not lie in the disc of `e₁`. -/
theorem zero_notMem : g₂ 0 ∉ 𝔇.D e₁ := fun h => by
  have hs := H.s_ne
  have h4 := H.glue.discs.lt _ H.mem₁ _ h
  have h5 : s * (𝔇.h e₁ (g₂ 0) / s) = 𝔇.h e₁ (g₂ 0) := by field_simp
  rw [← h5] at h4
  have h6 := H.glue.discs.inj _ H.mem₁ h ((H.cyl.disc₁ _).2 h4) (by rw [H.cyl.val₁ _ h4, h5])
  have := (H.cyl.eq_iff _ _).1 h6.symm
  simp at this

/-- The point `g₂ x` belongs to the domain. -/
theorem g₂_mem {x : ℂ} (hx : x ≠ 0 → ‖s / x‖ < 1 → ‖𝔓.c e₁‖ < r * ‖s / x‖) : g₂ x ∈ 𝔓.dom 𝔇 r U := by
  refine ⟨H.sub (H.cyl.mem₂ x), fun e he _ hp => ?_⟩
  by_cases h1 : e = e₁
  · subst h1
    rcases eq_or_ne x 0 with rfl | h0
    · exact absurd hp H.zero_notMem
    · obtain ⟨a1, a2⟩ := H.h_g₂ h0
      have h2 := a1.1 hp
      rw [a2 h2]; exact hx h0 h2
  · exact absurd (H.cyl.mem₂ x) (disjoint_left.1 (H.off e he h1) hp)

theorem rep_deep {p : S} (h : 𝔓.IsDeep 𝔇 r e₁ p) : freeRep 𝔓 𝔇 r e₁ g₂ s p = g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) := if_pos h

omit H in
theorem rep_not {p : S} (h : ¬ 𝔓.IsDeep 𝔇 r e₁ p) : freeRep 𝔓 𝔇 r e₁ g₂ s p = p := if_neg h

/-- The representatives of the points near `σ e₁` lie in the domain. -/
theorem thr_mem {p : S} (_hp : p ∈ 𝔇.D (𝔓.σ e₁)) (h : ‖𝔇.h (𝔓.σ e₁) p‖ < r) : g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) ∈ 𝔓.dom 𝔇 r U := by
  refine H.g₂_mem fun h0 _ => ?_
  have hc := H.c_ne
  have hs := H.s_ne
  have h1 : 𝔇.h (𝔓.σ e₁) p ≠ 0 := fun h => h0 (by rw [h, mul_zero, zero_div])
  rw [show s / (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) = 𝔓.c e₁ / 𝔇.h (𝔓.σ e₁) p by field_simp, norm_div, mul_div_assoc', lt_div_iff₀ (norm_pos_iff.2 h1), mul_comm r]
  exact mul_lt_mul_of_pos_left h (norm_pos_iff.2 hc)

/-- The value of the new map near `σ e₁` in both cases. -/
theorem thr_eq {p : S} (hp : p ∈ 𝔇.D (𝔓.σ e₁)) (h : ‖𝔇.h (𝔓.σ e₁) p‖ < r) (hd : p ∈ 𝔓.dom 𝔇 r U) : Θ (g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁)) = Θ p := by
  have hc := H.c_ne
  have hs := H.s_ne
  have h0 := hd.2 _ H.σ_mem (by rwa [H.glue.pairs.c_σ _ H.mem₁]) hp
  rw [H.glue.pairs.c_σ _ H.mem₁] at h0
  have h1 : 𝔇.h (𝔓.σ e₁) p ≠ 0 := fun h => by rw [h, norm_zero, mul_zero] at h0; exact absurd h0 (not_lt.2 (norm_nonneg _))
  have h2 : s / (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) = 𝔓.c e₁ / 𝔇.h (𝔓.σ e₁) p := by field_simp
  have h3 : ‖𝔓.c e₁ / 𝔇.h (𝔓.σ e₁) p‖ < r := by rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 h1)]; exact h0
  obtain ⟨a1, a2⟩ := H.h_g₂ (x := s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) (div_ne_zero (mul_ne_zero hs h1) hc)
  rw [h2] at a1 a2
  have h4 := h3.trans_le H.r_le
  refine (H.glue.eq_iff _ (H.thr_mem hp h) _ hd).2 (Or.inr ⟨e₁, H.mem₁, hc, ⟨a1.2 h4, by rw [a2 h4]; exact h3⟩, ⟨hp, h⟩, ?_⟩)
  rw [a2 h4, div_mul_cancel₀ _ h1]

theorem deep_lt {p : S} (h : 𝔓.IsDeep 𝔇 r e₁ p) : ‖𝔇.h (𝔓.σ e₁) p‖ < r := by
  have h1 := H.glue.pairs.c_lt _ H.mem₁
  have h2 := h.2.2
  have h3 := H.r_pos
  nlinarith

/-- **Near `σ e₁`** the new map is `p ↦ Θ(g₂(s h(p) / c))`. -/
theorem through {p : S} (hp : p ∈ 𝔇.D (𝔓.σ e₁)) (h : ‖𝔇.h (𝔓.σ e₁) p‖ < r) (hU : p ∈ U) : Θ (freeRep 𝔓 𝔇 r e₁ g₂ s p) = Θ (g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁)) := by
  by_cases hd : 𝔓.IsDeep 𝔇 r e₁ p
  · rw [H.rep_deep hd]
  · rw [rep_not hd]
    refine (H.thr_eq hp h ⟨hU, fun e he _ hpe => ?_⟩).symm
    obtain rfl := H.glue.discs.disj _ H.σ_mem _ he p hp hpe
    rw [H.glue.pairs.c_σ _ H.mem₁]
    by_contra h1
    exact hd ⟨hp, H.c_ne, not_lt.1 h1⟩

theorem mem_dropFree {e : E} : e ∈ (𝔓.dropFree e₁).A ↔ e ∈ 𝔓.A ∧ e ≠ e₁ ∧ e ≠ 𝔓.σ e₁ := by
  simp only [EndPairs.dropFree, EndPairs.without, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]

/-- A point of the new domain which is not deep belongs to the old domain. -/
theorem mem_of_not {p : S} (hp : p ∈ (𝔓.dropFree e₁).dom 𝔇 r (U \ C)) (h : ¬ 𝔓.IsDeep 𝔇 r e₁ p) : p ∈ 𝔓.dom 𝔇 r U := by
  refine ⟨hp.1.1, fun e he hc hpe => ?_⟩
  by_cases h1 : e = e₁
  · subst h1; exact absurd (H.cyl.sub₁ hpe) hp.1.2
  by_cases h2 : e = 𝔓.σ e₁
  · subst h2
    rw [H.glue.pairs.c_σ _ H.mem₁]
    by_contra h3
    exact h ⟨hpe, H.c_ne, not_lt.1 h3⟩
  · exact hp.2 e (H.mem_dropFree.2 ⟨he, h1, h2⟩) hc hpe

/-- The points of the old domain off `C` belong to the new domain, and the new map is the old one there. -/
theorem mem_drop {p : S} (hp : p ∈ 𝔓.dom 𝔇 r U) (hC : p ∉ C) : p ∈ (𝔓.dropFree e₁).dom 𝔇 r (U \ C) ∧ ¬ 𝔓.IsDeep 𝔇 r e₁ p :=
  ⟨⟨⟨hp.1, hC⟩, fun e he => hp.2 e (H.mem_dropFree.1 he).1⟩, fun h => by
    have h1 := hp.2 _ H.σ_mem (by rw [H.glue.pairs.c_σ _ H.mem₁]; exact H.c_ne) h.1
    rw [H.glue.pairs.c_σ _ H.mem₁] at h1
    exact absurd h.2.2 (not_le.2 h1)⟩

theorem rep_mem {p : S} (hp : p ∈ (𝔓.dropFree e₁).dom 𝔇 r (U \ C)) : freeRep 𝔓 𝔇 r e₁ g₂ s p ∈ 𝔓.dom 𝔇 r U := by
  by_cases hd : 𝔓.IsDeep 𝔇 r e₁ p
  · rw [H.rep_deep hd]; exact H.thr_mem hd.1 (H.deep_lt hd)
  · rw [rep_not hd]; exact H.mem_of_not hp hd

/-- Two points, one of them deep. -/
theorem eq_of_deep {p q : S} (hd : 𝔓.IsDeep 𝔇 r e₁ p) (hq : q ∈ (𝔓.dropFree e₁).dom 𝔇 r (U \ C)) (h : Θ (freeRep 𝔓 𝔇 r e₁ g₂ s p) = Θ (freeRep 𝔓 𝔇 r e₁ g₂ s q)) : p = q := by
  have hc := H.c_ne
  have hs := H.s_ne
  have hp1 := H.thr_mem hd.1 (H.deep_lt hd)
  rw [H.rep_deep hd] at h
  have hinj : 𝔇.h (𝔓.σ e₁) p = 𝔇.h (𝔓.σ e₁) q → q ∈ 𝔇.D (𝔓.σ e₁) → p = q := fun h1 h2 => H.glue.discs.inj _ H.σ_mem hd.1 h2 h1
  rcases (H.glue.eq_iff _ hp1 _ (H.rep_mem hq)).1 h with h1 | ⟨e, he, h1, ⟨h2, h2'⟩, ⟨h3, h3'⟩, h4⟩
  · by_cases hq' : 𝔓.IsDeep 𝔇 r e₁ q
    · rw [H.rep_deep hq'] at h1
      have h5 := H.cyl.inj₂ h1
      refine hinj ?_ hq'.1
      field_simp at h5
      exact h5
    · rw [rep_not hq'] at h1
      exact absurd (h1 ▸ H.cyl.mem₂ _) hq.1.2
  · obtain rfl : e = e₁ := by
      by_contra hne
      exact disjoint_left.1 (H.off e he hne) h2 (H.cyl.mem₂ _)
    have hq' : ¬ 𝔓.IsDeep 𝔇 r e q := fun hq' => by
      rw [H.rep_deep hq'] at h3
      exact H.notMem_C h3 (H.cyl.mem₂ _)
    rw [rep_not hq'] at h3 h4
    refine hinj ?_ h3
    have h0 : s * 𝔇.h (𝔓.σ e) p / 𝔓.c e ≠ 0 := fun h0 => H.zero_notMem (h0 ▸ h2)
    obtain ⟨a1, a2⟩ := H.h_g₂ h0
    rw [a2 (a1.1 h2)] at h4
    have h5 : 𝔇.h (𝔓.σ e) p ≠ 0 := fun h => h0 (by rw [h, mul_zero, zero_div])
    field_simp at h4
    exact h4.symm

/-- **The surface is glued without the cylinder.** -/
theorem isEndGluing : IsEndGluing r (U \ C) 𝔇 (𝔓.dropFree e₁) (fun p => Θ (freeRep 𝔓 𝔇 r e₁ g₂ s p)) R := by
  have hc := H.c_ne
  have hs := H.s_ne
  have hP := H.glue.pairs
  refine ⟨⟨fun e he p hp => ?_, fun e he => H.glue.discs.lt e (H.mem_dropFree.1 he).1, fun e he => H.glue.discs.onto e (H.mem_dropFree.1 he).1, fun e he => H.glue.discs.inj e (H.mem_dropFree.1 he).1,
    fun e he e' he' => H.glue.discs.disj e (H.mem_dropFree.1 he).1 e' (H.mem_dropFree.1 he').1⟩, ⟨fun e he => ?_, fun e he => hP.invol e (H.mem_dropFree.1 he).1, fun e he => hP.ne e (H.mem_dropFree.1 he).1,
    fun e he => hP.c_σ e (H.mem_dropFree.1 he).1, fun e he => hP.c_lt e (H.mem_dropFree.1 he).1⟩, fun t => ⟨fun ht => ?_, ?_⟩, fun p hp q hq => ?_⟩
  · obtain ⟨h1, h2, -⟩ := H.mem_dropFree.1 he
    exact ⟨H.glue.discs.sub e h1 hp, disjoint_left.1 (H.off e h1 h2) hp⟩
  · obtain ⟨h1, h2, h3⟩ := H.mem_dropFree.1 he
    refine H.mem_dropFree.2 ⟨hP.mem e h1, fun h => h3 ?_, fun h => h2 ?_⟩
    · rw [← hP.invol e h1]; exact congrArg 𝔓.σ h
    · rw [← hP.invol e h1, ← hP.invol e₁ H.mem₁]; exact congrArg 𝔓.σ h
  · obtain ⟨p, hp, rfl⟩ := (H.glue.onto t).1 ht
    by_cases hC : p ∈ C
    · -- a point of the cylinder
      have h1 : ∃ x, p = g₂ x ∧ (x ≠ 0 → ‖s / x‖ < 1 → ‖𝔓.c e₁‖ < r * ‖s / x‖) := by
        rcases H.cyl.cover₂ p hC with rfl | ⟨x, rfl⟩
        · have h2 := hp.2 e₁ H.mem₁ hc ((H.cyl.disc₁ 0).2 (by simp))
          rw [H.cyl.val₁ 0 (by simp), mul_zero, norm_zero, mul_zero] at h2
          exact absurd h2 (not_lt.2 (norm_nonneg _))
        · refine ⟨x, rfl, fun h0 h2 => ?_⟩
          obtain ⟨a1, a2⟩ := H.h_g₂ h0
          have := hp.2 e₁ H.mem₁ hc (a1.2 h2)
          rwa [a2 h2] at this
      obtain ⟨x, rfl, hx⟩ := h1
      have h2 : ‖𝔓.c e₁ * x / s‖ < r := by
        have h3 := hP.c_lt e₁ H.mem₁
        have hr := H.r_pos
        have hr1 := H.r_le
        have hs' := H.cyl.one_le
        rcases eq_or_ne x 0 with rfl | h0
        · simpa using hr
        by_cases h4 : ‖s / x‖ < 1
        · have h5 := hx h0 h4
          rw [show 𝔓.c e₁ * x / s = 𝔓.c e₁ / (s / x) by field_simp, norm_div, div_lt_iff₀ (norm_pos_iff.2 (div_ne_zero hs h0))]
          exact h5
        · have h5 : ‖x / s‖ ≤ 1 := by
            rw [not_lt, norm_div, one_le_div (norm_pos_iff.2 h0)] at h4
            rw [norm_div, div_le_one (norm_pos_iff.2 hs)]; exact h4
          rw [mul_div_assoc, norm_mul]
          have := mul_le_mul_of_nonneg_left h5 (norm_nonneg (𝔓.c e₁))
          nlinarith
      obtain ⟨q, hq, h3⟩ := H.glue.discs.onto _ H.σ_mem _ (h2.trans_le H.r_le)
      have hqU := H.glue.discs.sub _ H.σ_mem hq
      refine ⟨q, ⟨⟨hqU, H.notMem_C hq⟩, fun e he _ hqe => ?_⟩, ?_⟩
      · exact absurd (H.glue.discs.disj _ H.σ_mem _ (H.mem_dropFree.1 he).1 q hq hqe).symm (H.mem_dropFree.1 he).2.2
      · rw [H.through hq (by rw [h3]; exact h2) hqU, h3]
        congr 2
        field_simp
    · obtain ⟨h1, h2⟩ := H.mem_drop hp hC
      exact ⟨p, h1, by rw [rep_not h2]⟩
  · rintro ⟨p, hp, rfl⟩
    exact (H.glue.onto _).2 ⟨_, H.rep_mem hp, rfl⟩
  · by_cases hd : 𝔓.IsDeep 𝔇 r e₁ p
    · refine ⟨fun h => Or.inl (H.eq_of_deep hd hq h), ?_⟩
      rintro (h | ⟨e, he, -, ⟨h2, -⟩, -⟩)
      · rw [h]
      · exact absurd (H.glue.discs.disj _ H.σ_mem _ (H.mem_dropFree.1 he).1 p hd.1 h2).symm (H.mem_dropFree.1 he).2.2
    by_cases hd' : 𝔓.IsDeep 𝔇 r e₁ q
    · refine ⟨fun h => Or.inl (H.eq_of_deep hd' hp h.symm).symm, ?_⟩
      rintro (h | ⟨e, he, -, -, ⟨h2, -⟩, -⟩)
      · rw [h]
      · obtain ⟨b1, b2, b3⟩ := H.mem_dropFree.1 he
        have h3 := H.glue.discs.disj _ H.σ_mem _ (hP.mem e b1) q hd'.1 h2
        exact absurd (by rw [← hP.invol e b1, ← hP.invol e₁ H.mem₁, h3]) b2
    rw [rep_not hd, rep_not hd', H.glue.eq_iff _ (H.mem_of_not hp hd) _ (H.mem_of_not hq hd')]
    refine or_congr_right ⟨?_, fun ⟨e, he, h⟩ => ⟨e, (H.mem_dropFree.1 he).1, h⟩⟩
    rintro ⟨e, he, h1, h2, h3, h4⟩
    refine ⟨e, H.mem_dropFree.2 ⟨he, ?_, ?_⟩, h1, h2, h3, h4⟩
    · rintro rfl; exact hp.1.2 (H.cyl.sub₁ h2.1)
    · rintro rfl
      have := h3.1
      rw [hP.invol _ H.mem₁] at this
      exact hq.1.2 (H.cyl.sub₁ this)

/-- **A local property of `Θ` holds for the new map**, if it is preserved by the coordinate changes `p ↦ g₂(λ h_e(p))`. -/
theorem «local» [TopologicalSpace S] (hU : IsOpen U) (ht : 𝔇.IsTop 𝔓.A) (P : (S → T) → S → Prop) (hcongr : ∀ Θ Θ' : S → T, ∀ p, Θ' =ᶠ[𝓝 p] Θ → P Θ p → P Θ' p)
    (h₂ : ∀ Θ : S → T, ∀ e ∈ 𝔓.A, e = 𝔓.σ e₁ → ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (g₂ (a * 𝔇.h e p)) → P (fun q => Θ (g₂ (a * 𝔇.h e q))) p)
    (hP : ∀ p ∈ 𝔓.dom 𝔇 r U, P Θ p) : ∀ p ∈ (𝔓.dropFree e₁).dom 𝔇 r (U \ C), P (fun p => Θ (freeRep 𝔓 𝔇 r e₁ g₂ s p)) p := by
  intro p hp
  have hc := H.c_ne
  by_cases hd : 𝔓.IsDeep 𝔇 r e₁ p
  · have h1 := H.deep_lt hd
    have e : ∀ q, s * 𝔇.h (𝔓.σ e₁) q / 𝔓.c e₁ = s / 𝔓.c e₁ * 𝔇.h (𝔓.σ e₁) q := fun q => by ring
    have h3 := h₂ Θ _ H.σ_mem rfl (s / 𝔓.c e₁) p hd.1 h1 (by rw [← e]; exact hP _ (H.thr_mem hd.1 h1))
    refine hcongr _ _ p ?_ h3
    have h4 : ∀ᶠ q in 𝓝 p, ‖𝔇.h (𝔓.σ e₁) q‖ < r := ((ht.cont _ H.σ_mem).continuousAt ((ht.isOpen _ H.σ_mem).mem_nhds hd.1)).norm.eventually (gt_mem_nhds h1)
    filter_upwards [h4, (ht.isOpen _ H.σ_mem).mem_nhds hd.1, hU.mem_nhds hp.1.1] with q h5 h6 h7
    rw [H.through h6 h5 h7, e]
  · refine hcongr Θ _ p ?_ (hP p (H.mem_of_not hp hd))
    have h1 : IsClosed {q | 𝔓.IsDeep 𝔇 r e₁ q} := by
      have e : {q | 𝔓.IsDeep 𝔇 r e₁ q} = {q | q ∈ 𝔇.D (𝔓.σ e₁) ∧ ‖𝔇.h (𝔓.σ e₁) q‖ ≤ ‖𝔓.c e₁‖ / r} := by
        ext q
        simp only [EndPairs.IsDeep, mem_ofPred_eq, le_div_iff₀' H.r_pos]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc, h.2⟩⟩
      rw [e]
      refine ht.isClosed _ H.σ_mem _ ?_
      rw [div_lt_one H.r_pos]
      have := H.glue.pairs.c_lt _ H.mem₁
      have h2 := H.r_pos
      have h3 := H.r_le
      nlinarith
    filter_upwards [h1.isOpen_compl.mem_nhds hd] with q hq
    rw [rep_not hq]

end FreeDropHyp

/-! ## 3. Lists of cylinders -/

/-- The pairs after the removal of the cylinders of the list, each with a free end. -/
def EndPairs.dropFreeAll (𝔓 : EndPairs E) (𝒵 : CylFamily S E ι) : List ι → EndPairs E
  | [] => 𝔓
  | i :: l => (𝔓.dropFree (𝒵.e₁ i)).dropFreeAll 𝒵 l

/-- The partners and the constants do not change. -/
theorem EndPairs.dropFreeAll_eq (𝒵 : CylFamily S E ι) (K : List ι) : ∀ 𝔓 : EndPairs E, (𝔓.dropFreeAll 𝒵 K).σ = 𝔓.σ ∧ (𝔓.dropFreeAll 𝒵 K).c = 𝔓.c := by
  induction K with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | cons i K ih => exact fun 𝔓 => ih _

theorem EndPairs.mem_dropFreeAll (𝒵 : CylFamily S E ι) (K : List ι) : ∀ {𝔓 : EndPairs E} {e : E}, e ∈ (𝔓.dropFreeAll 𝒵 K).A ↔ e ∈ 𝔓.A ∧ ∀ i ∈ K, e ≠ 𝒵.e₁ i ∧ e ≠ 𝔓.σ (𝒵.e₁ i) := by
  induction K with
  | nil => exact fun {𝔓 e} => ⟨fun h => ⟨h, fun i hi => absurd hi List.not_mem_nil⟩, fun h => h.1⟩
  | cons i K ih =>
    intro 𝔓 e
    refine (ih (𝔓 := 𝔓.dropFree (𝒵.e₁ i))).trans ?_
    rw [List.forall_mem_cons, ← and_assoc]
    refine and_congr_left fun _ => ?_
    change e ∈ 𝔓.A \ {𝒵.e₁ i, 𝔓.σ (𝒵.e₁ i)} ↔ _
    rw [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]

/-- **The cylinders of the list `K` can be removed one by one**: the end `e₂` of a cylinder is free, or it is paired with the end `e₁` of a cylinder which stands before it in the list. -/
structure FreeCylHyp (U : Set S) (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (𝒵 : CylFamily S E ι) (K : List ι) : Prop where
  nodup : K.Nodup
  cyl : ∀ i ∈ K, 𝔇.IsCyl (𝒵.C i) (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i)
  mem₁ : ∀ i ∈ K, 𝒵.e₁ i ∈ 𝔓.A
  c_ne : ∀ i ∈ K, 𝔓.c (𝒵.e₁ i) ≠ 0
  order : ∀ L i M, K = L ++ i :: M → 𝒵.e₂ i ∈ 𝔓.A → ∃ j ∈ L, 𝒵.e₂ i = 𝔓.σ (𝒵.e₁ j)
  opp : ∀ i ∈ K, ∀ j ∈ K, 𝒵.e₁ i ≠ 𝔓.σ (𝒵.e₁ j)
  sub : ∀ i ∈ K, 𝒵.C i ⊆ U
  disj : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (𝒵.C i) (𝒵.C j)
  off : ∀ i ∈ K, ∀ e ∈ 𝔓.A, e ≠ 𝒵.e₁ i → e ≠ 𝒵.e₂ i → Disjoint (𝔇.D e) (𝒵.C i)

namespace FreeCylHyp

variable {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {𝒵 : CylFamily S E ι} {K : List ι} {r : ℝ} {Θ : S → T} {R : Set T} {i : ι}

/-- The end `e₂` of the first cylinder is free. -/
theorem head_free (H : FreeCylHyp U 𝔇 𝔓 𝒵 (i :: K)) : 𝒵.e₂ i ∉ 𝔓.A := fun h => by
  obtain ⟨j, hj, -⟩ := H.order [] i K rfl h
  exact List.not_mem_nil hj

theorem freeDropHyp (H : FreeCylHyp U 𝔇 𝔓 𝒵 (i :: K)) (h : IsEndGluing r U 𝔇 𝔓 Θ R) (hr : 0 < r) (hr1 : r ≤ 1) :
    FreeDropHyp r U 𝔇 𝔓 Θ R (𝒵.C i) (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i) := by
  have hi : i ∈ i :: K := List.mem_cons_self
  exact ⟨h, hr, hr1, H.cyl i hi, H.mem₁ i hi, H.c_ne i hi, H.sub i hi, fun e he h1 => H.off i hi e he h1 fun h2 => H.head_free (h2 ▸ he)⟩

/-- One cylinder is removed; the hypotheses hold for the others. -/
theorem tail (H : FreeCylHyp U 𝔇 𝔓 𝒵 (i :: K)) (h : IsEndGluing r U 𝔇 𝔓 Θ R) (hr : 0 < r) (hr1 : r ≤ 1) : FreeCylHyp (U \ 𝒵.C i) 𝔇 (𝔓.dropFree (𝒵.e₁ i)) 𝒵 K := by
  have D := H.freeDropHyp h hr hr1
  have hi : i ∈ i :: K := List.mem_cons_self
  have hK : ∀ j ∈ K, j ∈ i :: K := fun j hj => List.mem_cons_of_mem _ hj
  have hij : ∀ j ∈ K, i ≠ j := fun j hj h => (List.nodup_cons.1 H.nodup).1 (h ▸ hj)
  have hne : ∀ j ∈ K, 𝒵.e₁ j ≠ 𝒵.e₁ i := fun j hj h' => by
    obtain ⟨p, hp, -⟩ := h.discs.onto _ (H.mem₁ i hi) 0 (by rw [norm_zero]; exact one_pos)
    exact disjoint_left.1 (H.disj i hi j (hK j hj) (hij j hj)) ((H.cyl i hi).sub₁ hp) ((H.cyl j (hK j hj)).sub₁ (h' ▸ hp))
  refine ⟨(List.nodup_cons.1 H.nodup).2, fun j hj => H.cyl j (hK j hj), fun j hj => D.mem_dropFree.2 ⟨H.mem₁ j (hK j hj), hne j hj, H.opp j (hK j hj) i hi⟩, fun j hj => H.c_ne j (hK j hj), fun L j M e he => ?_,
    fun j hj j' hj' => H.opp j (hK j hj) j' (hK j' hj'), fun j hj p hp => ⟨H.sub j (hK j hj) hp, fun hp' => disjoint_left.1 (H.disj i hi j (hK j hj) (hij j hj)) hp' hp⟩,
    fun j hj j' hj' => H.disj j (hK j hj) j' (hK j' hj'), fun j hj e he => H.off j (hK j hj) e (D.mem_dropFree.1 he).1⟩
  obtain ⟨h1, -, h3⟩ := D.mem_dropFree.1 he
  obtain ⟨j', hj', h4⟩ := H.order (i :: L) j M (by rw [e, List.cons_append]) h1
  rcases List.mem_cons.1 hj' with rfl | hj'
  · exact absurd h4 h3
  · exact ⟨j', hj', h4⟩

/-- **All cylinders of the list are removed.** The result does not change. -/
theorem exists_dropFreeAll [TopologicalSpace S] (hr : 0 < r) (hr1 : r ≤ 1) (P : (S → T) → S → Prop) (hcongr : ∀ Θ Θ' : S → T, ∀ p, Θ' =ᶠ[𝓝 p] Θ → P Θ p → P Θ' p) (K : List ι) :
    ∀ {U : Set S} {𝔓 : EndPairs E} {Θ : S → T}, IsEndGluing r U 𝔇 𝔓 Θ R → FreeCylHyp U 𝔇 𝔓 𝒵 K → IsOpen U → (∀ i ∈ K, IsClosed (𝒵.C i)) → 𝔇.IsTop 𝔓.A →
    (∀ i ∈ K, ∀ Θ : S → T, ∀ e ∈ 𝔓.A, e = 𝔓.σ (𝒵.e₁ i) → ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (𝒵.g₂ i (a * 𝔇.h e p)) → P (fun q => Θ (𝒵.g₂ i (a * 𝔇.h e q))) p) →
    (∀ p ∈ 𝔓.dom 𝔇 r U, P Θ p) →
    ∃ Θ' : S → T, IsEndGluing r (U \ ⋃ i ∈ K, 𝒵.C i) 𝔇 (𝔓.dropFreeAll 𝒵 K) Θ' R ∧
      (∀ p ∈ 𝔓.dom 𝔇 r U, p ∉ ⋃ i ∈ K, 𝒵.C i → p ∈ (𝔓.dropFreeAll 𝒵 K).dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i) ∧ Θ' p = Θ p) ∧
      ∀ p ∈ (𝔓.dropFreeAll 𝒵 K).dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i), P Θ' p := by
  induction K with
  | nil =>
    intro U 𝔓 Θ H _ _ _ _ _ hP
    have e : U \ ⋃ i ∈ ([] : List ι), 𝒵.C i = U := by simp
    rw [e]
    exact ⟨Θ, H, fun p hp _ => ⟨hp, rfl⟩, hP⟩
  | cons i K ih =>
    intro U 𝔓 Θ H hK hU hC ht h₂ hP
    have D := hK.freeDropHyp H hr hr1
    have hi : i ∈ i :: K := List.mem_cons_self
    have hKi : ∀ j ∈ K, j ∈ i :: K := fun j hj => List.mem_cons_of_mem _ hj
    have hA : ∀ e ∈ (𝔓.dropFree (𝒵.e₁ i)).A, e ∈ 𝔓.A := fun e he => he.1
    obtain ⟨Θ', a1, a5, a6⟩ := ih D.isEndGluing (hK.tail H hr hr1) (hU.sdiff (hC i hi)) (fun j hj => hC j (hKi j hj))
      ⟨fun e he => ht.isOpen e (hA e he), fun e he => ht.isClosed e (hA e he), fun e he => ht.cont e (hA e he)⟩ (fun j hj Θ e he => h₂ j (hKi j hj) Θ e (hA e he))
      (D.local hU ht P hcongr (h₂ i hi) hP)
    have eU : U \ ⋃ j ∈ i :: K, 𝒵.C j = (U \ 𝒵.C i) \ ⋃ j ∈ K, 𝒵.C j := by
      ext p; simp only [List.mem_cons, iUnion_iUnion_eq_or_left, Set.mem_sdiff, mem_union, not_or, and_assoc]
    rw [eU]
    refine ⟨Θ', a1, fun p hp hpC => ?_, a6⟩
    obtain ⟨b1, b2⟩ : p ∉ 𝒵.C i ∧ p ∉ ⋃ j ∈ K, 𝒵.C j := by simpa only [List.mem_cons, iUnion_iUnion_eq_or_left, mem_union, not_or] using hpC
    obtain ⟨b3, b4⟩ := D.mem_drop hp b1
    obtain ⟨b5, b6⟩ := a5 p b3 b2
    exact ⟨b5, b6.trans (congrArg Θ (FreeDropHyp.rep_not b4))⟩

end FreeCylHyp

/-- The constants which remain after the removal of cylinders with both ends at pairs are not `0`, if no constant is `0`. -/
theorem CylHyp.dropAll_c_ne {𝔇 : EndDiscs S E} {𝒵 : CylFamily S E ι} {up : E → Prop} {ℓ : E → ℤ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (K : List ι) : ∀ {U : Set S} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T},
    IsEndGluing r U 𝔇 𝔓 Θ R → CylHyp U 𝔇 𝔓 𝒵 up ℓ K → (∀ e ∈ 𝔓.A, 𝔓.c e ≠ 0) → ∀ e ∈ (𝔓.dropAll 𝒵 K).A, (𝔓.dropAll 𝒵 K).c e ≠ 0 := by
  induction K with
  | nil => exact fun _ _ h => h
  | cons i K ih =>
    intro U 𝔓 Θ R H hK h
    have D := hK.dropHyp H hr hr1
    have hi : i ∈ i :: K := List.mem_cons_self
    refine ih D.isEndGluing (hK.tail H hr hr1) fun e he => ?_
    have hs : 𝔓.c (𝒵.e₁ i) * 𝔓.c (𝒵.e₂ i) / 𝒵.s i ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero (h _ (hK.mem₁ i hi)) (h _ (hK.mem₂ i hi))) (pow_ne_zero 2 D.s_ne)
    by_cases h1 : e = 𝔓.σ (𝒵.e₁ i)
    · subst h1; rw [D.c_a]; exact hs
    by_cases h2 : e = 𝔓.σ (𝒵.e₂ i)
    · subst h2; rw [D.c_b]; exact hs
    rw [DropHyp.c_of_ne h1 h2]; exact h e he.1

end SFT

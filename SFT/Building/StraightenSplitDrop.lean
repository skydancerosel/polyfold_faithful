import SFT.Building.StraightenSplitEnds

/-!
# Decomposition of glued surfaces, 2: a cylinder between two pairs of ends is removed

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7
(trivial cylinders).

`Θ` is a gluing (`IsEndGluing`), and `C` is a component of the set `S` which is a sphere with two ends `e₁`, `e₂` and the coordinates `s w`, `s / w` there, `|s| ≥ 1`. The same surface is glued
without `C`: the ends `σ e₁` and `σ e₂` become a pair with the constant `c_{e₁} c_{e₂} / s²`.

* `EndDiscs.IsCyl`: the sphere with two ends.
* `EndPairs.drop`: the pairs without the cylinder; `dropRep`: a point near `σ e₁` which does not belong to the domain of the first gluing is replaced by the point of `C` with which it is identified.
* **`DropHyp.isEndGluing`**: `Θ ∘ dropRep` is the gluing at the new pairs, onto `R`, or onto `R ∖ Θ(C)` if both constants are `0`.
* **`DropHyp.drop_through`**: near `σ e₁` the new map is `p ↦ Θ(g₂(s h(p) / c_{e₁}))`, `g₂` the parametrization of `C` by `1 / w`; so it is as smooth and as holomorphic as `Θ` and the coordinates.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function

noncomputable section

namespace SFT

variable {S T E : Type}

/-- **A sphere with two ends**: `C` is parametrized by `w` (map `g₁`) and by `1 / w` (map `g₂`), and the coordinates at the ends are `s w` and `s / w`. -/
structure EndDiscs.IsCyl (𝔇 : EndDiscs S E) (C : Set S) (e₁ e₂ : E) (g₁ g₂ : ℂ → S) (s : ℂ) : Prop where
  one_le : 1 ≤ ‖s‖
  sub₁ : 𝔇.D e₁ ⊆ C
  sub₂ : 𝔇.D e₂ ⊆ C
  mem₁ : ∀ t, g₁ t ∈ C
  mem₂ : ∀ t, g₂ t ∈ C
  inj₁ : Injective g₁
  inj₂ : Injective g₂
  eq_iff : ∀ t u, g₁ t = g₂ u ↔ t * u = 1
  cover₁ : ∀ p ∈ C, p = g₂ 0 ∨ ∃ t, p = g₁ t
  cover₂ : ∀ p ∈ C, p = g₁ 0 ∨ ∃ t, p = g₂ t
  disc₁ : ∀ t, g₁ t ∈ 𝔇.D e₁ ↔ ‖s * t‖ < 1
  disc₂ : ∀ t, g₂ t ∈ 𝔇.D e₂ ↔ ‖s * t‖ < 1
  val₁ : ∀ t, ‖s * t‖ < 1 → 𝔇.h e₁ (g₁ t) = s * t
  val₂ : ∀ t, ‖s * t‖ < 1 → 𝔇.h e₂ (g₂ t) = s * t

theorem EndDiscs.IsCyl.symm {𝔇 : EndDiscs S E} {C : Set S} {e₁ e₂ : E} {g₁ g₂ : ℂ → S} {s : ℂ} (h : 𝔇.IsCyl C e₁ e₂ g₁ g₂ s) : 𝔇.IsCyl C e₂ e₁ g₂ g₁ s :=
  ⟨h.one_le, h.sub₂, h.sub₁, h.mem₂, h.mem₁, h.inj₂, h.inj₁, fun t u => by rw [eq_comm, h.eq_iff, mul_comm], h.cover₂, h.cover₁, h.disc₂, h.disc₁, h.val₂, h.val₁⟩

open Classical in
/-- **The pairs after the removal of the cylinder** with the ends `e₁`, `e₂`. -/
def EndPairs.drop (𝔓 : EndPairs E) (e₁ e₂ : E) (s : ℂ) : EndPairs E where
  A := 𝔓.A \ {e₁, e₂}
  σ e := if e = 𝔓.σ e₁ then 𝔓.σ e₂ else if e = 𝔓.σ e₂ then 𝔓.σ e₁ else 𝔓.σ e
  c e := if e = 𝔓.σ e₁ ∨ e = 𝔓.σ e₂ then 𝔓.c e₁ * 𝔓.c e₂ / s ^ 2 else 𝔓.c e

/-- The points near `σ e₁` which do not belong to the domain of the first gluing. -/
def EndPairs.IsDeep (𝔓 : EndPairs E) (𝔇 : EndDiscs S E) (r : ℝ) (e : E) (p : S) : Prop := p ∈ 𝔇.D (𝔓.σ e) ∧ 𝔓.c e ≠ 0 ∧ r * ‖𝔇.h (𝔓.σ e) p‖ ≤ ‖𝔓.c e‖

open Classical in
/-- **The representative in the domain of the first gluing.** -/
def dropRep (𝔓 : EndPairs E) (𝔇 : EndDiscs S E) (r : ℝ) (e₁ e₂ : E) (g₁ g₂ : ℂ → S) (s : ℂ) (p : S) : S :=
  if 𝔓.IsDeep 𝔇 r e₁ p then g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) else if 𝔓.IsDeep 𝔇 r e₂ p then g₁ (s * 𝔇.h (𝔓.σ e₂) p / 𝔓.c e₂) else p

/-- The hypotheses for the removal of the cylinder `C`. -/
structure DropHyp (r : ℝ) (U : Set S) (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (Θ : S → T) (R : Set T) (C : Set S) (e₁ e₂ : E) (g₁ g₂ : ℂ → S) (s : ℂ) : Prop where
  glue : IsEndGluing r U 𝔇 𝔓 Θ R
  r_pos : 0 < r
  r_le : r ≤ 1
  cyl : 𝔇.IsCyl C e₁ e₂ g₁ g₂ s
  mem₁ : e₁ ∈ 𝔓.A
  mem₂ : e₂ ∈ 𝔓.A
  ne : e₁ ≠ e₂
  σ_ne : 𝔓.σ e₁ ≠ e₂
  sub : C ⊆ U
  off : ∀ e ∈ 𝔓.A, e ≠ e₁ → e ≠ e₂ → Disjoint (𝔇.D e) C

namespace DropHyp

variable {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T} {C : Set S} {e₁ e₂ : E} {g₁ g₂ : ℂ → S} {s : ℂ}

theorem symm (H : DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s) : DropHyp r U 𝔇 𝔓 Θ R C e₂ e₁ g₂ g₁ s :=
  ⟨H.glue, H.r_pos, H.r_le, H.cyl.symm, H.mem₂, H.mem₁, H.ne.symm, fun h => H.σ_ne (by rw [← h, H.glue.pairs.invol _ H.mem₂]), H.sub, fun e he h1 h2 => H.off e he h2 h1⟩

variable (H : DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s)
include H

theorem s_ne : s ≠ 0 := norm_pos_iff.1 (one_pos.trans_le H.cyl.one_le)

theorem a_mem : 𝔓.σ e₁ ∈ 𝔓.A \ {e₁, e₂} := ⟨H.glue.pairs.mem _ H.mem₁, by
  rintro (h | h)
  · exact H.glue.pairs.ne _ H.mem₁ h
  · exact H.σ_ne h⟩

theorem a_ne_b : 𝔓.σ e₁ ≠ 𝔓.σ e₂ := fun h => H.ne (by rw [← H.glue.pairs.invol _ H.mem₁, h, H.glue.pairs.invol _ H.mem₂])

theorem drop_symm : 𝔓.drop e₂ e₁ s = 𝔓.drop e₁ e₂ s := by
  classical
  have h := H.a_ne_b
  unfold EndPairs.drop
  congr 1
  · rw [pair_comm]
  · funext e
    by_cases h1 : e = 𝔓.σ e₁
    · rw [if_pos h1, if_neg (h1 ▸ h), if_pos h1]
    · rw [if_neg h1, if_neg h1]
  · funext e
    rw [mul_comm (𝔓.c e₂)]
    exact if_congr or_comm rfl rfl

theorem σ_a : (𝔓.drop e₁ e₂ s).σ (𝔓.σ e₁) = 𝔓.σ e₂ := if_pos rfl

theorem c_a : (𝔓.drop e₁ e₂ s).c (𝔓.σ e₁) = 𝔓.c e₁ * 𝔓.c e₂ / s ^ 2 := if_pos (Or.inl rfl)

theorem σ_b : (𝔓.drop e₁ e₂ s).σ (𝔓.σ e₂) = 𝔓.σ e₁ := by rw [← H.drop_symm]; exact H.symm.σ_a

theorem c_b : (𝔓.drop e₁ e₂ s).c (𝔓.σ e₂) = 𝔓.c e₁ * 𝔓.c e₂ / s ^ 2 := if_pos (Or.inr rfl)

omit H in
theorem σ_of_ne {e : E} (h1 : e ≠ 𝔓.σ e₁) (h2 : e ≠ 𝔓.σ e₂) : (𝔓.drop e₁ e₂ s).σ e = 𝔓.σ e := (if_neg h1).trans (if_neg h2)

omit H in
theorem c_of_ne {e : E} (h1 : e ≠ 𝔓.σ e₁) (h2 : e ≠ 𝔓.σ e₂) : (𝔓.drop e₁ e₂ s).c e = 𝔓.c e := if_neg fun h => h.elim h1 h2

theorem σ_mem_of_ne {e : E} (he : e ∈ 𝔓.A \ {e₁, e₂}) (h1 : e ≠ 𝔓.σ e₁) (h2 : e ≠ 𝔓.σ e₂) : 𝔓.σ e ∈ 𝔓.A \ {e₁, e₂} ∧ 𝔓.σ e ≠ 𝔓.σ e₁ ∧ 𝔓.σ e ≠ 𝔓.σ e₂ := by
  have hi : ∀ e' ∈ 𝔓.A, 𝔓.σ e = 𝔓.σ e' → e = e' := fun e' he' h => by rw [← H.glue.pairs.invol _ he.1, h, H.glue.pairs.invol _ he']
  refine ⟨⟨H.glue.pairs.mem _ he.1, ?_⟩, fun h => he.2 (Or.inl (hi _ H.mem₁ h)), fun h => he.2 (Or.inr (hi _ H.mem₂ h))⟩
  rintro (h | h)
  · exact h1 (by rw [← h, H.glue.pairs.invol _ he.1])
  · exact h2 (by rw [← (show 𝔓.σ e = e₂ from h), H.glue.pairs.invol _ he.1])

theorem c_lt₁ : ‖𝔓.c e₁‖ < r ^ 2 := H.glue.pairs.c_lt _ H.mem₁

theorem c_lt₁' : ‖𝔓.c e₁‖ < 1 := H.c_lt₁.trans_le (pow_le_one₀ H.r_pos.le H.r_le)

theorem norm_c_le : ‖𝔓.c e₁ * 𝔓.c e₂ / s ^ 2‖ ≤ ‖𝔓.c e₁‖ * ‖𝔓.c e₂‖ := by
  rw [norm_div, norm_mul, norm_pow]
  exact div_le_self (by positivity) (one_le_pow₀ H.cyl.one_le)

theorem isPairing : (𝔓.drop e₁ e₂ s).IsPairing r := by
  have ha := H.a_mem
  have hb : 𝔓.σ e₂ ∈ 𝔓.A \ {e₁, e₂} := by have := H.symm.a_mem; rwa [pair_comm] at this
  have hlt : ‖𝔓.c e₁ * 𝔓.c e₂ / s ^ 2‖ < r ^ 2 := by
    refine H.norm_c_le.trans_lt ?_
    have h1 := H.c_lt₁
    have h2 := H.symm.c_lt₁'
    nlinarith [norm_nonneg (𝔓.c e₁), norm_nonneg (𝔓.c e₂)]
  have key : ∀ e, e = 𝔓.σ e₁ ∨ e = 𝔓.σ e₂ ∨ (e ≠ 𝔓.σ e₁ ∧ e ≠ 𝔓.σ e₂) := fun e => by tauto
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩ <;> rcases key e with rfl | rfl | ⟨h1, h2⟩
  · rw [H.σ_a]; exact hb
  · rw [H.σ_b]; exact ha
  · rw [σ_of_ne h1 h2]; exact (H.σ_mem_of_ne he h1 h2).1
  · rw [H.σ_a, H.σ_b]
  · rw [H.σ_b, H.σ_a]
  · rw [σ_of_ne h1 h2, σ_of_ne (H.σ_mem_of_ne he h1 h2).2.1 (H.σ_mem_of_ne he h1 h2).2.2]; exact H.glue.pairs.invol e he.1
  · rw [H.σ_a]; exact H.a_ne_b.symm
  · rw [H.σ_b]; exact H.a_ne_b
  · rw [σ_of_ne h1 h2]; exact H.glue.pairs.ne e he.1
  · rw [H.σ_a, H.c_a, H.c_b]
  · rw [H.σ_b, H.c_a, H.c_b]
  · rw [σ_of_ne h1 h2, c_of_ne (H.σ_mem_of_ne he h1 h2).2.1 (H.σ_mem_of_ne he h1 h2).2.2, c_of_ne h1 h2]; exact H.glue.pairs.c_σ e he.1
  · rw [H.c_a]; exact hlt
  · rw [H.c_b]; exact hlt
  · rw [c_of_ne h1 h2]; exact H.glue.pairs.c_lt e he.1

omit H in
theorem not_mem_C {p : S} (hp : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) : p ∉ C := hp.1.2

/-- The condition of the new domain near `σ e₁`. -/
theorem lt_a {p : S} (hp : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (hpa : p ∈ 𝔇.D (𝔓.σ e₁)) (h1 : 𝔓.c e₁ ≠ 0) (h2 : 𝔓.c e₂ ≠ 0) :
    ‖𝔓.c e₁‖ * ‖𝔓.c e₂‖ < r * ‖𝔇.h (𝔓.σ e₁) p‖ * ‖s‖ ^ 2 := by
  have h := hp.2 _ H.a_mem (by rw [H.c_a]; exact div_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero 2 H.s_ne)) hpa
  rwa [H.c_a, norm_div, norm_mul, norm_pow, div_lt_iff₀ (pow_pos (norm_pos_iff.2 H.s_ne) 2)] at h

theorem deep_lt {p : S} (h : 𝔓.IsDeep 𝔇 r e₁ p) : ‖𝔇.h (𝔓.σ e₁) p‖ < r := by
  have h1 := h.2.2.trans_lt H.c_lt₁
  rw [pow_two] at h1
  exact lt_of_mul_lt_mul_left h1 H.r_pos.le

theorem mem_C {p : S} (hp : p ∈ C) {e : E} (he : e ∈ 𝔓.A) (h : p ∈ 𝔇.D e) : e = e₁ ∨ e = e₂ := by
  by_contra hcon
  rw [not_or] at hcon
  exact disjoint_left.1 (H.off e he hcon.1 hcon.2) h hp

/-- A point of the disc at `e₁` is `g₁(t)`, `|s t| < 1`. -/
theorem exists_disc₁ {p : S} (hp : p ∈ 𝔇.D e₁) : ∃ t, p = g₁ t ∧ ‖s * t‖ < 1 := by
  have h1 := H.glue.discs.lt _ H.mem₁ p hp
  have h2 : s * (𝔇.h e₁ p / s) = 𝔇.h e₁ p := mul_div_cancel₀ _ H.s_ne
  have h3 : ‖s * (𝔇.h e₁ p / s)‖ < 1 := by rwa [h2]
  exact ⟨_, H.glue.discs.inj _ H.mem₁ hp ((H.cyl.disc₁ _).2 h3) (by rw [H.cyl.val₁ _ h3, h2]), h3⟩

/-- The value of the coordinate at `e₁` at the points `g₂(t)`. -/
theorem val_g₂ {t : ℂ} (h : g₂ t ∈ 𝔇.D e₁) : t ≠ 0 ∧ 𝔇.h e₁ (g₂ t) = s / t := by
  obtain ⟨u, h1, h2⟩ := H.exists_disc₁ h
  have h3 := (H.cyl.eq_iff u t).1 h1.symm
  have ht : t ≠ 0 := right_ne_zero_of_mul_eq_one h3
  exact ⟨ht, by rw [h1, H.cyl.val₁ _ h2, eq_div_iff ht, mul_assoc, h3, mul_one]⟩

theorem g₂_mem_disc₁ {t : ℂ} (ht : t ≠ 0) (h : ‖s / t‖ < 1) : g₂ t ∈ 𝔇.D e₁ := by
  rw [← (H.cyl.eq_iff t⁻¹ t).2 (inv_mul_cancel₀ ht)]
  exact (H.cyl.disc₁ _).2 (by rwa [← div_eq_mul_inv])

/-- The point of `C` lies in the domain of the first gluing. -/
theorem through_mem {p : S} (hp : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (hpa : p ∈ 𝔇.D (𝔓.σ e₁)) (h1 : 𝔓.c e₁ ≠ 0) (hlt : ‖𝔇.h (𝔓.σ e₁) p‖ < r) :
    g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) ∈ 𝔓.dom 𝔇 r U := by
  have hc1 : 0 < ‖𝔓.c e₁‖ := norm_pos_iff.2 h1
  refine ⟨H.sub (H.cyl.mem₂ _), fun e he hce hpe => ?_⟩
  rcases H.mem_C (H.cyl.mem₂ _) he hpe with h | h
  · subst h
    obtain ⟨h2, h3⟩ := H.val_g₂ hpe
    have hz : 𝔇.h (𝔓.σ e) p ≠ 0 := fun h => h2 (by rw [h, mul_zero, zero_div])
    have hz' := norm_pos_iff.2 hz
    have h4 : s / (s * 𝔇.h (𝔓.σ e) p / 𝔓.c e) = 𝔓.c e / 𝔇.h (𝔓.σ e) p := by have := H.s_ne; field_simp
    rw [h3, h4, norm_div, ← mul_div_assoc, lt_div_iff₀ hz', mul_comm]
    exact mul_lt_mul_of_pos_right hlt hc1
  · subst h
    rw [H.cyl.val₂ _ ((H.cyl.disc₂ _).1 hpe)]
    have h3 := H.lt_a hp hpa h1 hce
    rw [norm_mul, norm_div, norm_mul, ← mul_div_assoc, ← mul_div_assoc, lt_div_iff₀ hc1]
    nlinarith

/-- **The identification of `p` near `σ e₁` with the point of `C`.** -/
theorem rel_through {p : S} (hpa : p ∈ 𝔇.D (𝔓.σ e₁)) (h1 : 𝔓.c e₁ ≠ 0) (hlt : ‖𝔇.h (𝔓.σ e₁) p‖ < r) (h2 : ‖𝔓.c e₁‖ < r * ‖𝔇.h (𝔓.σ e₁) p‖) :
    𝔓.Rel 𝔇 r e₁ (g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁)) p := by
  have hz : 𝔇.h (𝔓.σ e₁) p ≠ 0 := fun h => by rw [h, norm_zero, mul_zero] at h2; exact absurd h2 (not_lt.2 (norm_nonneg _))
  have hs := H.s_ne
  have h4 : s / (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) = 𝔓.c e₁ / 𝔇.h (𝔓.σ e₁) p := by field_simp
  have h5 : ‖𝔓.c e₁ / 𝔇.h (𝔓.σ e₁) p‖ < r := by rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hz)]; exact h2
  have h6 := H.g₂_mem_disc₁ (t := s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) (div_ne_zero (mul_ne_zero hs hz) h1) (by rw [h4]; exact h5.trans_le H.r_le)
  refine ⟨h1, ⟨h6, ?_⟩, ⟨hpa, hlt⟩, ?_⟩
  · rw [(H.val_g₂ h6).2, h4]; exact h5
  · rw [(H.val_g₂ h6).2, h4, div_mul_cancel₀ _ hz]

/-! ### The representatives -/

theorem not_deep_both {p : S} (h : 𝔓.IsDeep 𝔇 r e₁ p) : ¬ 𝔓.IsDeep 𝔇 r e₂ p := fun h' =>
  H.a_ne_b (H.glue.discs.disj _ (H.glue.pairs.mem _ H.mem₁) _ (H.glue.pairs.mem _ H.mem₂) p h.1 h'.1)

omit H in
theorem rep_deep₁ {p : S} (h : 𝔓.IsDeep 𝔇 r e₁ p) : dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p = g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) := if_pos h

theorem rep_symm (p : S) : dropRep 𝔓 𝔇 r e₂ e₁ g₂ g₁ s p = dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p := by
  classical
  unfold dropRep
  by_cases h : 𝔓.IsDeep 𝔇 r e₁ p
  · rw [if_neg (H.not_deep_both h), if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem rep_deep₂ {p : S} (h : 𝔓.IsDeep 𝔇 r e₂ p) : dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p = g₁ (s * 𝔇.h (𝔓.σ e₂) p / 𝔓.c e₂) := by
  rw [← H.rep_symm]; exact rep_deep₁ h

omit H in
theorem rep_not {p : S} (h1 : ¬ 𝔓.IsDeep 𝔇 r e₁ p) (h2 : ¬ 𝔓.IsDeep 𝔇 r e₂ p) : dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p = p := (if_neg h1).trans (if_neg h2)

theorem mem_of_not {p : S} (hp : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (h1 : ¬ 𝔓.IsDeep 𝔇 r e₁ p) (h2 : ¬ 𝔓.IsDeep 𝔇 r e₂ p) : p ∈ 𝔓.dom 𝔇 r U := by
  refine ⟨hp.1.1, fun e he hc hpe => ?_⟩
  by_cases a1 : e = 𝔓.σ e₁
  · subst a1
    rw [H.glue.pairs.c_σ _ H.mem₁] at hc ⊢
    exact not_le.1 fun h => h1 ⟨hpe, hc, h⟩
  by_cases a2 : e = 𝔓.σ e₂
  · subst a2
    rw [H.glue.pairs.c_σ _ H.mem₂] at hc ⊢
    exact not_le.1 fun h => h2 ⟨hpe, hc, h⟩
  have h3 := hp.2 e ⟨he, fun h => hp.1.2 (h.elim (fun h => H.cyl.sub₁ (h ▸ hpe)) fun h => H.cyl.sub₂ ((show e = e₂ from h) ▸ hpe))⟩
  rw [c_of_ne a1 a2] at h3
  exact h3 hc hpe

/-- The points of the first domain which are not on `C`. -/
theorem mem_drop {p : S} (hp : p ∈ 𝔓.dom 𝔇 r U) (hC : p ∉ C) : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C) ∧ ¬ 𝔓.IsDeep 𝔇 r e₁ p ∧ ¬ 𝔓.IsDeep 𝔇 r e₂ p := by
  have d1 : ¬ 𝔓.IsDeep 𝔇 r e₁ p := fun h => by
    have := hp.2 _ (H.glue.pairs.mem _ H.mem₁) (by rw [H.glue.pairs.c_σ _ H.mem₁]; exact h.2.1) h.1
    rw [H.glue.pairs.c_σ _ H.mem₁] at this
    exact absurd h.2.2 (not_le.2 this)
  have d2 : ¬ 𝔓.IsDeep 𝔇 r e₂ p := fun h => by
    have := hp.2 _ (H.glue.pairs.mem _ H.mem₂) (by rw [H.glue.pairs.c_σ _ H.mem₂]; exact h.2.1) h.1
    rw [H.glue.pairs.c_σ _ H.mem₂] at this
    exact absurd h.2.2 (not_le.2 this)
  refine ⟨⟨⟨hp.1, hC⟩, fun e he hc hpe => ?_⟩, d1, d2⟩
  have n1 := norm_nonneg (𝔓.c e₁)
  have n2 := norm_nonneg (𝔓.c e₂)
  have l1 := H.c_lt₁'
  have l2 := H.symm.c_lt₁'
  have l3 := H.norm_c_le
  by_cases a1 : e = 𝔓.σ e₁
  · subst a1
    rw [H.c_a] at hc ⊢
    have h1 : 𝔓.c e₁ ≠ 0 := fun h => hc (by rw [h, zero_mul, zero_div])
    have h2 : ‖𝔓.c e₁‖ < r * ‖𝔇.h (𝔓.σ e₁) p‖ := not_le.1 fun h => d1 ⟨hpe, h1, h⟩
    nlinarith
  by_cases a2 : e = 𝔓.σ e₂
  · subst a2
    rw [H.c_b] at hc ⊢
    have h1 : 𝔓.c e₂ ≠ 0 := fun h => hc (by rw [h, mul_zero, zero_div])
    have h2 : ‖𝔓.c e₂‖ < r * ‖𝔇.h (𝔓.σ e₂) p‖ := not_le.1 fun h => d2 ⟨hpe, h1, h⟩
    nlinarith
  rw [c_of_ne a1 a2] at hc ⊢
  exact hp.2 e he.1 hc hpe

theorem rep_mem {p : S} (hp : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) : dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p ∈ 𝔓.dom 𝔇 r U := by
  by_cases h1 : 𝔓.IsDeep 𝔇 r e₁ p
  · rw [rep_deep₁ h1]; exact H.through_mem hp h1.1 h1.2.1 (H.deep_lt h1)
  by_cases h2 : 𝔓.IsDeep 𝔇 r e₂ p
  · rw [H.rep_deep₂ h2]
    refine H.symm.through_mem ?_ h2.1 h2.2.1 (H.symm.deep_lt h2)
    rwa [H.drop_symm]
  · rw [rep_not h1 h2]; exact H.mem_of_not hp h1 h2

/-! ### The points which are identified -/

theorem eq_deep_not {p q : S} (hp : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (hq : q ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (h1 : 𝔓.IsDeep 𝔇 r e₁ p)
    (h2 : ¬ 𝔓.IsDeep 𝔇 r e₁ q) (h3 : ¬ 𝔓.IsDeep 𝔇 r e₂ q) : Θ (g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁)) = Θ q ↔ (𝔓.drop e₁ e₂ s).Rel 𝔇 r (𝔓.σ e₁) p q := by
  have hs := H.s_ne
  have hlt := H.deep_lt h1
  have hc1 := h1.2.1
  rw [H.glue.eq_iff _ (H.through_mem hp h1.1 hc1 hlt) q (H.mem_of_not hq h2 h3)]
  constructor
  · rintro (h | ⟨e, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩)
    · exact absurd (h ▸ H.cyl.mem₂ _) hq.1.2
    rcases H.mem_C (H.cyl.mem₂ _) he a2 with h | h
    · subst h
      obtain ⟨b1, b2⟩ := H.val_g₂ a2
      have hz : 𝔇.h (𝔓.σ e) p ≠ 0 := fun h => b1 (by rw [h, mul_zero, zero_div])
      have b3 : 𝔇.h (𝔓.σ e) q = 𝔇.h (𝔓.σ e) p := by
        rw [b2] at a6; field_simp at a6; exact a6
      exact absurd ⟨a4, a1, by rw [b3]; exact h1.2.2⟩ h2
    · subst h
      rw [H.cyl.val₂ _ ((H.cyl.disc₂ _).1 a2)] at a6
      refine ⟨by rw [H.c_a]; exact div_ne_zero (mul_ne_zero hc1 a1) (pow_ne_zero 2 hs), ⟨h1.1, hlt⟩, by rw [H.σ_a]; exact ⟨a4, a5⟩, ?_⟩
      rw [H.σ_a, H.c_a, ← a6]; field_simp
  · rintro ⟨a1, -, a4, a6⟩
    rw [H.σ_a] at a4 a6
    rw [H.c_a] at a1 a6
    have hc2 : 𝔓.c e₂ ≠ 0 := fun h => a1 (by rw [h, mul_zero, zero_div])
    have hw : ‖𝔓.c e₂‖ < r * ‖𝔇.h (𝔓.σ e₂) q‖ := not_le.1 fun h => h3 ⟨a4.1, hc2, h⟩
    have hq0 : 𝔇.h (𝔓.σ e₂) q ≠ 0 := fun h => by rw [h, norm_zero, mul_zero] at hw; exact absurd hw (not_lt.2 (norm_nonneg _))
    have b1 : s * (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁) = 𝔓.c e₂ / 𝔇.h (𝔓.σ e₂) q := by field_simp at a6 ⊢; linear_combination a6
    have b2 : ‖s * (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁)‖ < r := by rw [b1, norm_div, div_lt_iff₀ (norm_pos_iff.2 hq0)]; exact hw
    have b3 := b2.trans_le H.r_le
    refine Or.inr ⟨e₂, H.mem₂, hc2, ⟨(H.cyl.disc₂ _).2 b3, by rw [H.cyl.val₂ _ b3]; exact b2⟩, a4, ?_⟩
    rw [H.cyl.val₂ _ b3, b1, div_mul_cancel₀ _ hq0]

/-- Two points of `C` are identified only if they are equal. -/
theorem eq_iff_C {p q : S} (hp : p ∈ 𝔓.dom 𝔇 r U) (hq : q ∈ 𝔓.dom 𝔇 r U) (hpC : p ∈ C) (hqC : q ∈ C) : Θ p = Θ q ↔ p = q := by
  rw [H.glue.eq_iff p hp q hq]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨e, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩)
  · exact h
  · have h1 := H.mem_C hqC (H.glue.pairs.mem _ he) a4
    rcases H.mem_C hpC he a2 with h | h
    · subst h; exact absurd h1 (not_or.2 ⟨H.glue.pairs.ne _ he, H.σ_ne⟩)
    · subst h; exact absurd h1 (not_or.2 ⟨H.symm.σ_ne, H.glue.pairs.ne _ he⟩)

theorem eq_deep_deep {p q : S} (hp : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (hq : q ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (h1 : 𝔓.IsDeep 𝔇 r e₁ p)
    (h2 : 𝔓.IsDeep 𝔇 r e₁ q) : Θ (g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁)) = Θ (g₂ (s * 𝔇.h (𝔓.σ e₁) q / 𝔓.c e₁)) ↔ p = q := by
  have hs := H.s_ne
  have hc1 := h1.2.1
  rw [H.eq_iff_C (H.through_mem hp h1.1 hc1 (H.deep_lt h1)) (H.through_mem hq h2.1 hc1 (H.deep_lt h2)) (H.cyl.mem₂ _) (H.cyl.mem₂ _), H.cyl.inj₂.eq_iff, div_left_inj' hc1, mul_right_inj' hs]
  exact ⟨fun h => H.glue.discs.inj _ (H.glue.pairs.mem _ H.mem₁) h1.1 h2.1 h, fun h => h ▸ rfl⟩

theorem eq_deep_deep' {p q : S} (hp : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (hq : q ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (h1 : 𝔓.IsDeep 𝔇 r e₁ p)
    (h2 : 𝔓.IsDeep 𝔇 r e₂ q) : Θ (g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁)) = Θ (g₁ (s * 𝔇.h (𝔓.σ e₂) q / 𝔓.c e₂)) ↔ (𝔓.drop e₁ e₂ s).Rel 𝔇 r (𝔓.σ e₁) p q := by
  have hs := H.s_ne
  have hc1 := h1.2.1
  have hc2 := h2.2.1
  rw [H.eq_iff_C (H.through_mem hp h1.1 hc1 (H.deep_lt h1)) (H.symm.through_mem (by rwa [H.drop_symm]) h2.1 hc2 (H.symm.deep_lt h2)) (H.cyl.mem₂ _) (H.cyl.mem₁ _), eq_comm, H.cyl.eq_iff]
  unfold EndPairs.Rel
  rw [H.σ_a, H.c_a]
  refine ⟨fun h => ⟨div_ne_zero (mul_ne_zero hc1 hc2) (pow_ne_zero 2 hs), ⟨h1.1, H.deep_lt h1⟩, ⟨h2.1, H.symm.deep_lt h2⟩, ?_⟩, fun h => ?_⟩
  · field_simp at h ⊢; linear_combination h
  · have := h.2.2.2
    field_simp at this ⊢; linear_combination this

/-- For points which are not deep the new relation is the old one. -/
theorem eq_not_not {p q : S} (hp : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (hq : q ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (h1 : ¬ 𝔓.IsDeep 𝔇 r e₁ p) (h2 : ¬ 𝔓.IsDeep 𝔇 r e₂ p)
    (h3 : ¬ 𝔓.IsDeep 𝔇 r e₁ q) (h4 : ¬ 𝔓.IsDeep 𝔇 r e₂ q) : Θ p = Θ q ↔ p = q ∨ ∃ e ∈ (𝔓.drop e₁ e₂ s).A, (𝔓.drop e₁ e₂ s).Rel 𝔇 r e p q := by
  rw [H.glue.eq_iff p (H.mem_of_not hp h1 h2) q (H.mem_of_not hq h3 h4)]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨e, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
    have b1 : e ≠ 𝔓.σ e₁ := fun h => hq.1.2 (H.cyl.sub₁ (by rwa [h, H.glue.pairs.invol _ H.mem₁] at a4))
    have b2 : e ≠ 𝔓.σ e₂ := fun h => hq.1.2 (H.cyl.sub₂ (by rwa [h, H.glue.pairs.invol _ H.mem₂] at a4))
    refine ⟨e, ⟨he, fun h => hp.1.2 (h.elim (fun h => H.cyl.sub₁ (h ▸ a2)) fun h => H.cyl.sub₂ ((show e = e₂ from h) ▸ a2))⟩, ?_⟩
    unfold EndPairs.Rel
    rw [σ_of_ne b1 b2, c_of_ne b1 b2]
    exact ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
  · -- a pair of points which are not deep is not identified at the new pair
    have key : ∀ {e₁ e₂ : E} {g₁ g₂ : ℂ → S}, DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s → ∀ {p q : S}, ¬ 𝔓.IsDeep 𝔇 r e₁ p → ¬ 𝔓.IsDeep 𝔇 r e₂ q → ¬ (𝔓.drop e₁ e₂ s).Rel 𝔇 r (𝔓.σ e₁) p q := by
      intro e₁ e₂ g₁ g₂ H p q h1 h4 h
      obtain ⟨a1, ⟨a2, a3⟩, a4, a6⟩ := h
      rw [H.σ_a] at a4 a6
      rw [H.c_a] at a1 a6
      have hc1 : 𝔓.c e₁ ≠ 0 := fun h => a1 (by rw [h, zero_mul, zero_div])
      have hc2 : 𝔓.c e₂ ≠ 0 := fun h => a1 (by rw [h, mul_zero, zero_div])
      have b1 : ‖𝔓.c e₁‖ < r * ‖𝔇.h (𝔓.σ e₁) p‖ := not_le.1 fun h => h1 ⟨a2, hc1, h⟩
      have b2 : ‖𝔓.c e₂‖ < r * ‖𝔇.h (𝔓.σ e₂) q‖ := not_le.1 fun h => h4 ⟨a4.1, hc2, h⟩
      have b3 := H.norm_c_le
      rw [← a6, norm_mul] at b3
      have b4 : ‖𝔓.c e₁‖ < ‖𝔇.h (𝔓.σ e₁) p‖ := b1.trans_le (mul_le_of_le_one_left (norm_nonneg _) H.r_le)
      have b5 : ‖𝔓.c e₂‖ < ‖𝔇.h (𝔓.σ e₂) q‖ := b2.trans_le (mul_le_of_le_one_left (norm_nonneg _) H.r_le)
      exact absurd b3 (not_le.2 (mul_lt_mul'' b4 b5 (norm_nonneg _) (norm_nonneg _)))
    rintro ⟨e, he, h⟩
    by_cases b1 : e = 𝔓.σ e₁
    · subst b1; exact absurd h (key H h1 h4)
    by_cases b2 : e = 𝔓.σ e₂
    · subst b2; rw [← H.drop_symm] at h; exact absurd h (key H.symm h2 h3)
    unfold EndPairs.Rel at h
    rw [σ_of_ne b1 b2, c_of_ne b1 b2] at h
    exact ⟨e, he.1, h⟩

/-- **The cylinder is removed.** The surface is glued from `U ∖ C` at the new pairs; if both constants at the ends of `C` are `0`, then `Θ(C)` is not in the image. -/
theorem isEndGluing : IsEndGluing r (U \ C) 𝔇 (𝔓.drop e₁ e₂ s) (fun p => Θ (dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p)) {t | t ∈ R ∧ (𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → t ∉ Θ '' (C ∩ 𝔓.dom 𝔇 r U))} := by
  have hD := H.glue.discs
  refine ⟨⟨fun e he p hp => ⟨hD.sub e he.1 hp, disjoint_left.1 (H.off e he.1 (fun h => he.2 (Or.inl h)) fun h => he.2 (Or.inr h)) hp⟩, fun e he => hD.lt e he.1, fun e he => hD.onto e he.1,
    fun e he => hD.inj e he.1, fun e he e' he' => hD.disj e he.1 e' he'.1⟩, H.isPairing, fun t => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨ht, h0⟩
    obtain ⟨p, hp, rfl⟩ := (H.glue.onto t).1 ht
    by_cases hC : p ∈ C
    · -- a point of the cylinder is read from the end `σ e₁` or from the end `σ e₂`
      have key : ∀ {e₁ e₂ : E} {g₁ g₂ : ℂ → S}, DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s → 𝔓.c e₁ ≠ 0 →
          ∃ q ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C), Θ (dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s q) = Θ p := by
        intro e₁ e₂ g₁ g₂ H h1
        have hs := H.s_ne
        have hs' := norm_pos_iff.2 hs
        have hc1 : 0 < ‖𝔓.c e₁‖ := norm_pos_iff.2 h1
        have hr := H.r_pos
        obtain ⟨t, rfl⟩ : ∃ t, p = g₂ t := by
          refine (H.cyl.cover₂ p hC).resolve_left ?_
          rintro rfl
          have h2 : ‖s * 0‖ < 1 := by rw [mul_zero, norm_zero]; exact one_pos
          have h3 := hp.2 _ H.mem₁ h1 ((H.cyl.disc₁ 0).2 h2)
          rw [H.cyl.val₁ _ h2, mul_zero, norm_zero, mul_zero] at h3
          exact absurd h3 (not_lt.2 (norm_nonneg _))
        have hlt : ‖𝔓.c e₁ * t / s‖ < r := by
          rw [norm_div, norm_mul, div_lt_iff₀ hs']
          rcases eq_or_ne t 0 with rfl | ht
          · rw [norm_zero, mul_zero]; positivity
          have ht' := norm_pos_iff.2 ht
          by_cases h2 : ‖s / t‖ < 1
          · have h3 := H.g₂_mem_disc₁ ht h2
            have h4 := hp.2 _ H.mem₁ h1 h3
            rwa [(H.val_g₂ h3).2, norm_div, ← mul_div_assoc, lt_div_iff₀ ht'] at h4
          · rw [norm_div, not_lt, one_le_div ht'] at h2
            have h3 := H.c_lt₁
            have h4 : ‖𝔓.c e₁‖ < r := h3.trans_le (by have := H.r_le; nlinarith)
            exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right h4 hs')
        have ha := H.a_mem
        obtain ⟨q, hq, hv⟩ := H.glue.discs.onto _ ha.1 (𝔓.c e₁ * t / s) (hlt.trans_le H.r_le)
        have hqC : q ∉ C := disjoint_left.1 (H.off _ ha.1 (fun h => ha.2 (Or.inl h)) fun h => ha.2 (Or.inr h)) hq
        have hq' : q ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C) := by
          refine ⟨⟨H.glue.discs.sub _ ha.1 hq, hqC⟩, fun e he hc hqe => ?_⟩
          obtain rfl := H.glue.discs.disj _ ha.1 _ he.1 q hq hqe
          rw [H.c_a] at hc ⊢
          have hc2 : 𝔓.c e₂ ≠ 0 := fun h => hc (by rw [h, mul_zero, zero_div])
          have h5 : ‖𝔓.c e₂‖ < r * ‖s * t‖ := by
            by_cases h2 : ‖s * t‖ < 1
            · have h4 := hp.2 _ H.mem₂ hc2 ((H.cyl.disc₂ t).2 h2)
              rwa [H.cyl.val₂ _ h2] at h4
            · have h3 := H.symm.c_lt₁
              have := H.r_le
              nlinarith
          rw [hv, norm_div, norm_div, norm_mul, norm_mul, norm_pow, div_lt_iff₀ (pow_pos hs' 2)]
          rw [norm_mul] at h5
          have h6 : r * (‖𝔓.c e₁‖ * ‖t‖ / ‖s‖) * ‖s‖ ^ 2 = ‖𝔓.c e₁‖ * (r * (‖s‖ * ‖t‖)) := by field_simp
          rw [h6]
          exact mul_lt_mul_of_pos_left h5 hc1
        have hv' : s * 𝔇.h (𝔓.σ e₁) q / 𝔓.c e₁ = t := by rw [hv]; field_simp
        refine ⟨q, hq', ?_⟩
        by_cases hd : 𝔓.IsDeep 𝔇 r e₁ q
        · rw [rep_deep₁ hd, hv']
        · have hd2 : ¬ 𝔓.IsDeep 𝔇 r e₂ q := fun h => H.a_ne_b (H.glue.discs.disj _ ha.1 _ (H.glue.pairs.mem _ H.mem₂) q hq h.1)
          rw [rep_not hd hd2]
          have h7 := H.rel_through hq h1 (by rwa [hv]) (not_le.1 fun h => hd ⟨hq, h1, h⟩)
          rw [hv'] at h7
          exact ((H.glue.eq_iff _ hp q (H.mem_of_not hq' hd hd2)).2 (Or.inr ⟨e₁, H.mem₁, h7⟩)).symm
      by_cases h1 : 𝔓.c e₁ = 0
      · by_cases h2 : 𝔓.c e₂ = 0
        · exact absurd ⟨p, ⟨hC, hp⟩, rfl⟩ (h0 h1 h2)
        · obtain ⟨q, hq, h3⟩ := key H.symm h2
          rw [H.drop_symm] at hq
          rw [H.rep_symm] at h3
          exact ⟨q, hq, h3⟩
      · exact key H h1
    · obtain ⟨h1, h2, h3⟩ := H.mem_drop hp hC
      exact ⟨p, h1, congrArg Θ (rep_not h2 h3)⟩
  · rintro ⟨p, hp, rfl⟩
    have hm := H.rep_mem hp
    refine ⟨(H.glue.onto _).2 ⟨_, hm, rfl⟩, fun h1 h2 => ?_⟩
    have e : dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p = p := rep_not (fun h => h.2.1 h1) fun h => h.2.1 h2
    rintro ⟨q, ⟨hqC, hq⟩, h⟩
    beta_reduce at h
    rw [e] at h hm
    rcases (H.glue.eq_iff q hq p hm).1 h with h | ⟨e, he, a1, ⟨a2, -⟩, -⟩
    · exact hp.1.2 (h ▸ hqC)
    · rcases H.mem_C hqC he a2 with h | h
      · exact a1 (h ▸ h1)
      · exact a1 (h ▸ h2)
  · -- one point near `σ e₁`
    have key : ∀ {e₁ e₂ : E} {g₁ g₂ : ℂ → S}, DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s → ∀ p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C), ∀ q ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C), 𝔓.IsDeep 𝔇 r e₁ p →
        (Θ (dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p) = Θ (dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s q) ↔ p = q ∨ ∃ e ∈ (𝔓.drop e₁ e₂ s).A, (𝔓.drop e₁ e₂ s).Rel 𝔇 r e p q) := by
      intro e₁ e₂ g₁ g₂ H p hp q hq h1
      have hD := H.glue.discs
      have ha := H.a_mem
      have hr : (∃ e ∈ (𝔓.drop e₁ e₂ s).A, (𝔓.drop e₁ e₂ s).Rel 𝔇 r e p q) ↔ (𝔓.drop e₁ e₂ s).Rel 𝔇 r (𝔓.σ e₁) p q := by
        refine ⟨?_, fun h => ⟨_, ha, h⟩⟩
        rintro ⟨e, he, h⟩
        rwa [hD.disj _ ha.1 _ he.1 p h1.1 h.2.1.1]
      rw [hr, rep_deep₁ h1]
      by_cases h2 : 𝔓.IsDeep 𝔇 r e₁ q
      · rw [rep_deep₁ h2, H.eq_deep_deep hp hq h1 h2]
        refine ⟨Or.inl, fun h => h.resolve_right fun h => ?_⟩
        have h3 := h.2.2.1.1
        rw [H.σ_a] at h3
        exact H.a_ne_b (hD.disj _ ha.1 _ (H.glue.pairs.mem _ H.mem₂) q h2.1 h3)
      have hpq : p ≠ q := fun h => h2 (h ▸ h1)
      by_cases h3 : 𝔓.IsDeep 𝔇 r e₂ q
      · rw [H.rep_deep₂ h3, H.eq_deep_deep' hp hq h1 h3]
        exact (or_iff_right hpq).symm
      · rw [rep_not h2 h3, H.eq_deep_not hp hq h1 h2 h3]
        exact (or_iff_right hpq).symm
    have key' : ∀ p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C), ∀ q ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C), (𝔓.IsDeep 𝔇 r e₁ p ∨ 𝔓.IsDeep 𝔇 r e₂ p) →
        (Θ (dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p) = Θ (dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s q) ↔ p = q ∨ ∃ e ∈ (𝔓.drop e₁ e₂ s).A, (𝔓.drop e₁ e₂ s).Rel 𝔇 r e p q) := by
      rintro p hp q hq (h | h)
      · exact key H p hp q hq h
      · have := key H.symm p (by rwa [H.drop_symm]) q (by rwa [H.drop_symm]) h
        rwa [H.rep_symm, H.rep_symm, H.drop_symm] at this
    have hsym : ∀ p q, (∃ e ∈ (𝔓.drop e₁ e₂ s).A, (𝔓.drop e₁ e₂ s).Rel 𝔇 r e p q) → ∃ e ∈ (𝔓.drop e₁ e₂ s).A, (𝔓.drop e₁ e₂ s).Rel 𝔇 r e q p := fun p q ⟨e, he, h⟩ =>
      ⟨_, H.isPairing.mem e he, h.symm H.isPairing he⟩
    intro p hp q hq
    by_cases h1 : 𝔓.IsDeep 𝔇 r e₁ p ∨ 𝔓.IsDeep 𝔇 r e₂ p
    · exact key' p hp q hq h1
    by_cases h2 : 𝔓.IsDeep 𝔇 r e₁ q ∨ 𝔓.IsDeep 𝔇 r e₂ q
    · exact eq_comm.trans ((key' q hq p hp h2).trans (or_congr eq_comm ⟨hsym q p, hsym p q⟩))
    rw [not_or] at h1 h2
    beta_reduce
    rw [rep_not h1.1 h1.2, rep_not h2.1 h2.2]
    exact H.eq_not_not hp hq h1.1 h1.2 h2.1 h2.2

/-- **The new map near `σ e₁`**, for `|h| < r`: it is `Θ` at the point of `C` with `s / w = s² h / c_{e₁}`. -/
theorem drop_through {p : S} (hp : p ∈ (𝔓.drop e₁ e₂ s).dom 𝔇 r (U \ C)) (hpa : p ∈ 𝔇.D (𝔓.σ e₁)) (h1 : 𝔓.c e₁ ≠ 0) (hlt : ‖𝔇.h (𝔓.σ e₁) p‖ < r) :
    Θ (dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p) = Θ (g₂ (s * 𝔇.h (𝔓.σ e₁) p / 𝔓.c e₁)) := by
  by_cases h2 : 𝔓.IsDeep 𝔇 r e₁ p
  · rw [rep_deep₁ h2]
  · have h3 : ¬ 𝔓.IsDeep 𝔇 r e₂ p := fun h => H.a_ne_b (H.glue.discs.disj _ (H.glue.pairs.mem _ H.mem₁) _ (H.glue.pairs.mem _ H.mem₂) p hpa h.1)
    rw [rep_not h2 h3]
    exact ((H.glue.eq_iff _ (H.through_mem hp hpa h1 hlt) p (H.mem_of_not hp h2 h3)).2 (Or.inr ⟨e₁, H.mem₁, H.rel_through hpa h1 hlt (not_le.1 fun h => h2 ⟨hpa, h1, h⟩)⟩)).symm

/-- The new map is the old one at the points of the first domain. -/
theorem drop_eq {p : S} (hp : p ∈ 𝔓.dom 𝔇 r U) (hC : p ∉ C) : Θ (dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s p) = Θ p := by
  obtain ⟨-, h1, h2⟩ := H.mem_drop hp hC
  rw [rep_not h1 h2]

end DropHyp

end SFT

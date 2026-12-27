import Mathlib

/-!
# Decomposition of glued surfaces, 1: gluing at pairs of ends

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7
(cutting the domain of a curve near a building into the domains of its pieces).

A set `S` (a disjoint union of surfaces) with coordinate discs `h_e : D_e → {|z| < 1}` at ends `e ∈ A`, a pairing `σ` of the ends and constants `c_e`. The points `p ∈ D_e`,
`q ∈ D_{σ e}` with `h_e(p) h_{σ e}(q) = c_e ≠ 0` are identified. A map `Θ : S → T` *is a gluing* if it is onto and identifies exactly these points. The statements of this file are on sets only.

* `EndDiscs`, `EndPairs`, `EndPairs.dom`, `EndPairs.Rel`: the discs, the pairs with the constants, the part of `S` which is used, the identification; all with a radius `r`.
* **`IsEndGluing`**: `Θ` is onto `R` and identifies exactly the points of `Rel`.
* `IsEndGluing.shrink`: the radius `r` may be made smaller.
* **`IsEndGluing.exists_quot`**: if some of the pairs are glued first, the rest is a gluing of the result at the remaining pairs.
-/

set_option autoImplicit false

open Set Function

noncomputable section

namespace SFT

/-- **Coordinate discs at the ends**: `h_e : D_e → ℂ`. -/
structure EndDiscs (S E : Type) where
  D : E → Set S
  h : E → S → ℂ

/-- **Pairs of ends with constants**: the ends in `A` are paired by `σ`. -/
structure EndPairs (E : Type) where
  A : Set E
  σ : E → E
  c : E → ℂ

variable {S S' T E : Type}

/-- The coordinates are bijections of the discs onto `{|z| < 1}`, the discs are disjoint and lie in `U`. -/
structure EndDiscs.IsDiscs (𝔇 : EndDiscs S E) (U : Set S) (A : Set E) : Prop where
  sub : ∀ e ∈ A, 𝔇.D e ⊆ U
  lt : ∀ e ∈ A, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < 1
  onto : ∀ e ∈ A, ∀ z : ℂ, ‖z‖ < 1 → ∃ p ∈ 𝔇.D e, 𝔇.h e p = z
  inj : ∀ e ∈ A, InjOn (𝔇.h e) (𝔇.D e)
  disj : ∀ e ∈ A, ∀ e' ∈ A, ∀ p, p ∈ 𝔇.D e → p ∈ 𝔇.D e' → e = e'

theorem EndDiscs.IsDiscs.mono {𝔇 : EndDiscs S E} {U : Set S} {A B : Set E} (h : 𝔇.IsDiscs U A) (hB : B ⊆ A) : 𝔇.IsDiscs U B :=
  ⟨fun e he => h.sub e (hB he), fun e he => h.lt e (hB he), fun e he => h.onto e (hB he), fun e he => h.inj e (hB he), fun e he e' he' => h.disj e (hB he) e' (hB he')⟩

namespace EndPairs

/-- The pairing is an involution without fixed points, and the constants are small. -/
structure IsPairing (𝔓 : EndPairs E) (r : ℝ) : Prop where
  mem : ∀ e ∈ 𝔓.A, 𝔓.σ e ∈ 𝔓.A
  invol : ∀ e ∈ 𝔓.A, 𝔓.σ (𝔓.σ e) = e
  ne : ∀ e ∈ 𝔓.A, 𝔓.σ e ≠ e
  c_σ : ∀ e ∈ 𝔓.A, 𝔓.c (𝔓.σ e) = 𝔓.c e
  c_lt : ∀ e ∈ 𝔓.A, ‖𝔓.c e‖ < r ^ 2

/-- **The part of `S` which is used**: the discs `|h_e| ≤ |c_e| / r` are removed. -/
def dom (𝔓 : EndPairs E) (𝔇 : EndDiscs S E) (r : ℝ) (U : Set S) : Set S := {p | p ∈ U ∧ ∀ e ∈ 𝔓.A, 𝔓.c e ≠ 0 → p ∈ 𝔇.D e → ‖𝔓.c e‖ < r * ‖𝔇.h e p‖}

/-- **The identification at the end `e`**: `|h_e(p)|, |h_{σ e}(q)| < r`, `h_e(p) h_{σ e}(q) = c_e ≠ 0`. -/
def Rel (𝔓 : EndPairs E) (𝔇 : EndDiscs S E) (r : ℝ) (e : E) (p q : S) : Prop :=
  𝔓.c e ≠ 0 ∧ (p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ < r) ∧ (q ∈ 𝔇.D (𝔓.σ e) ∧ ‖𝔇.h (𝔓.σ e) q‖ < r) ∧ 𝔇.h e p * 𝔇.h (𝔓.σ e) q = 𝔓.c e

theorem Rel.symm {𝔓 : EndPairs E} {𝔇 : EndDiscs S E} {r : ℝ} (hP : 𝔓.IsPairing r) {e : E} (he : e ∈ 𝔓.A) {p q : S} (h : 𝔓.Rel 𝔇 r e p q) : 𝔓.Rel 𝔇 r (𝔓.σ e) q p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rwa [hP.c_σ e he], h3, by rwa [hP.invol e he], by rw [hP.invol e he, hP.c_σ e he, mul_comm]; exact h4⟩

/-- The pairs which are not in `B`. -/
def without (𝔓 : EndPairs E) (B : Set E) : EndPairs E := ⟨𝔓.A \ B, 𝔓.σ, 𝔓.c⟩

/-- The pairs in `B`. -/
def only (𝔓 : EndPairs E) (B : Set E) : EndPairs E := ⟨B, 𝔓.σ, 𝔓.c⟩

end EndPairs

/-- **`Θ` is the gluing of `U` at the pairs `𝔓`** with the discs `𝔇`, onto `R`. -/
structure IsEndGluing (r : ℝ) (U : Set S) (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (Θ : S → T) (R : Set T) : Prop where
  discs : 𝔇.IsDiscs U 𝔓.A
  pairs : 𝔓.IsPairing r
  onto : ∀ t, t ∈ R ↔ ∃ p ∈ 𝔓.dom 𝔇 r U, Θ p = t
  eq_iff : ∀ p ∈ 𝔓.dom 𝔇 r U, ∀ q ∈ 𝔓.dom 𝔇 r U, (Θ p = Θ q ↔ p = q ∨ ∃ e ∈ 𝔓.A, 𝔓.Rel 𝔇 r e p q)

namespace IsEndGluing

variable {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T}

/-- The point `q` with `h_{σ e}(q) = c_e / h_e(p)`. -/
theorem exists_partner (H : IsEndGluing r U 𝔇 𝔓 Θ R) (hr1 : r ≤ 1) {e : E} (he : e ∈ 𝔓.A) {p : S} (h : ‖𝔓.c e‖ < r * ‖𝔇.h e p‖) :
    ∃ q ∈ 𝔇.D (𝔓.σ e), 𝔇.h e p * 𝔇.h (𝔓.σ e) q = 𝔓.c e ∧ ‖𝔇.h (𝔓.σ e) q‖ < r := by
  have hn : 0 < ‖𝔇.h e p‖ := by
    rcases (norm_nonneg (𝔇.h e p)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h; exact absurd h (not_lt.2 (norm_nonneg _))
    · exact h0
  have h1 : ‖𝔓.c e / 𝔇.h e p‖ < r := by rw [norm_div, div_lt_iff₀ hn]; exact h
  obtain ⟨q, hq, h2⟩ := H.discs.onto _ (H.pairs.mem e he) (𝔓.c e / 𝔇.h e p) (h1.trans_le hr1)
  exact ⟨q, hq, by rw [h2, mul_div_cancel₀ _ (norm_pos_iff.1 hn)], by rw [h2]; exact h1⟩

/-- **The radius may be made smaller**, as long as the constants are smaller than the square of the new radius. -/
theorem shrink (H : IsEndGluing r U 𝔇 𝔓 Θ R) (hr1 : r ≤ 1) {r' : ℝ} (h0 : 0 < r') (h1 : r' ≤ r) (hc : ∀ e ∈ 𝔓.A, ‖𝔓.c e‖ < r' ^ 2) : IsEndGluing r' U 𝔇 𝔓 Θ R := by
  have hdom : 𝔓.dom 𝔇 r' U ⊆ 𝔓.dom 𝔇 r U := fun p hp => ⟨hp.1, fun e he hce hpe => (hp.2 e he hce hpe).trans_le (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))⟩
  refine ⟨H.discs, ⟨H.pairs.mem, H.pairs.invol, H.pairs.ne, H.pairs.c_σ, hc⟩, fun t => ⟨fun ht => ?_, fun ⟨p, hp, h⟩ => (H.onto t).2 ⟨p, hdom hp, h⟩⟩, fun p hp q hq => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (H.onto t).1 ht
    by_cases hp' : p ∈ 𝔓.dom 𝔇 r' U
    · exact ⟨p, hp', rfl⟩
    obtain ⟨e, he, hce, hpe, h2⟩ : ∃ e ∈ 𝔓.A, 𝔓.c e ≠ 0 ∧ p ∈ 𝔇.D e ∧ r' * ‖𝔇.h e p‖ ≤ ‖𝔓.c e‖ := by
      by_contra hcon
      push Not at hcon
      exact hp' ⟨hp.1, hcon⟩
    obtain ⟨q, hq, h3, h4⟩ := H.exists_partner hr1 he (hp.2 e he hce hpe)
    have hσ := H.pairs.mem e he
    have h5 : r' ≤ ‖𝔇.h (𝔓.σ e) q‖ := by
      have h6 : 0 < ‖𝔇.h e p‖ := norm_pos_iff.2 fun h => hce (by rw [← h3, h, zero_mul])
      rw [← h3, norm_mul] at h2
      nlinarith
    have h6 : ‖𝔇.h e p‖ < r := by
      have h7 := hc e he
      have : r' * ‖𝔇.h e p‖ < r' * r' := by nlinarith
      exact (lt_of_mul_lt_mul_left this h0.le).trans_le h1
    have hq' : q ∈ 𝔓.dom 𝔇 r' U := ⟨H.discs.sub _ hσ hq, fun e' he' _ hq' => by
      obtain rfl := H.discs.disj _ hσ _ he' q hq hq'
      rw [H.pairs.c_σ e he]
      have := hc e he
      nlinarith⟩
    exact ⟨q, hq', ((H.eq_iff p hp q (hdom hq')).2 (Or.inr ⟨e, he, hce, ⟨hpe, h6⟩, ⟨hq, h4⟩, h3⟩)).symm⟩
  · rw [H.eq_iff p (hdom hp) q (hdom hq)]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨e, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
      have key : ∀ {x y : ℂ}, x * y = 𝔓.c e → ‖𝔓.c e‖ < r' * ‖x‖ → ‖y‖ < r' := fun {x y} hxy h => by
        rw [← hxy, norm_mul, mul_comm] at h
        exact lt_of_mul_lt_mul_right h (norm_nonneg _)
      refine ⟨e, he, a1, ⟨a2, key ((mul_comm _ _).trans a6) ?_⟩, ⟨a4, key a6 (hp.2 e he a1 a2)⟩, a6⟩
      have := hq.2 (𝔓.σ e) (H.pairs.mem e he) (by rwa [H.pairs.c_σ e he]) a4
      rwa [H.pairs.c_σ e he] at this
    · rintro ⟨e, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
      exact ⟨e, he, a1, ⟨a2, a3.trans_le h1⟩, ⟨a4, a5.trans_le h1⟩, a6⟩

/-- **Gluing in two steps.** `Θ` is the gluing at all pairs, `π` the gluing at the pairs in `B`. Then `Θ = Θ' ∘ π`, where `Θ'` is the gluing of the result of `π` at the remaining pairs, with the discs
`π(D_e)` and the coordinates `h_e`. -/
theorem exists_quot [Nonempty S] (H : IsEndGluing r U 𝔇 𝔓 Θ R) {B : Set E} (hB : B ⊆ 𝔓.A) {π : S → S'} {U' : Set S'} (K : IsEndGluing r U 𝔇 (𝔓.only B) π U') :
    ∃ (𝔇' : EndDiscs S' E) (Θ' : S' → T), IsEndGluing r U' 𝔇' (𝔓.without B) Θ' R ∧ (∀ e, 𝔇'.D e = π '' 𝔇.D e) ∧
      (∀ e ∈ 𝔓.A \ B, ∀ p ∈ 𝔇.D e, 𝔇'.h e (π p) = 𝔇.h e p) ∧ (∀ p ∈ 𝔓.dom 𝔇 r U, Θ' (π p) = Θ p) ∧
      ∀ p ∈ (𝔓.only B).dom 𝔇 r U, (π p ∈ (𝔓.without B).dom 𝔇' r U' ↔ p ∈ 𝔓.dom 𝔇 r U) := by
  classical
  have hσB : ∀ e ∈ 𝔓.A \ B, 𝔓.σ e ∈ 𝔓.A \ B := fun e he => ⟨H.pairs.mem e he.1, fun h => he.2 (H.pairs.invol e he.1 ▸ K.pairs.mem _ h)⟩
  have hdB : 𝔓.dom 𝔇 r U ⊆ (𝔓.only B).dom 𝔇 r U := fun p hp => ⟨hp.1, fun e he => hp.2 e (hB he)⟩
  -- the points of the remaining discs are not identified by `π`
  have hD : ∀ e ∈ 𝔓.A \ B, 𝔇.D e ⊆ (𝔓.only B).dom 𝔇 r U := fun e he p hp =>
    ⟨H.discs.sub e he.1 hp, fun e' he' _ hp' => absurd (H.discs.disj e he.1 e' (hB he') p hp hp' ▸ he') he.2⟩
  have huniq : ∀ e ∈ 𝔓.A \ B, ∀ p ∈ 𝔇.D e, ∀ q ∈ (𝔓.only B).dom 𝔇 r U, π p = π q → p = q := fun e he p hp q hq h => by
    rcases (K.eq_iff p (hD e he hp) q hq).1 h with h | ⟨e', he', -, ⟨h1, -⟩, -⟩
    · exact h
    · exact absurd (H.discs.disj e he.1 e' (hB he') p hp h1 ▸ he') he.2
  -- representatives
  let rep : S' → S := fun ζ => if h : ∃ p ∈ (𝔓.only B).dom 𝔇 r U, π p = ζ then h.choose else Classical.arbitrary S
  have hrep : ∀ p ∈ (𝔓.only B).dom 𝔇 r U, rep (π p) ∈ (𝔓.only B).dom 𝔇 r U ∧ π (rep (π p)) = π p := fun p hp => by
    have h : ∃ q ∈ (𝔓.only B).dom 𝔇 r U, π q = π p := ⟨p, hp, rfl⟩
    have h1 : rep (π p) = h.choose := dif_pos h
    rw [h1]; exact h.choose_spec
  have hrepD : ∀ e ∈ 𝔓.A \ B, ∀ p ∈ 𝔇.D e, rep (π p) = p := fun e he p hp =>
    (huniq e he p hp _ (hrep p (hD e he hp)).1 (hrep p (hD e he hp)).2.symm).symm
  -- representatives of points of the domain lie in the domain
  have hrepdom : ∀ p ∈ (𝔓.only B).dom 𝔇 r U, ∀ q ∈ (𝔓.only B).dom 𝔇 r U, π p = π q → p ∈ 𝔓.dom 𝔇 r U → q ∈ 𝔓.dom 𝔇 r U := fun p hp q hq h hp' =>
    ⟨hq.1, fun e he hc hqe => by
      by_cases heB : e ∈ B
      · exact hq.2 e heB hc hqe
      · obtain rfl := huniq e ⟨he, heB⟩ q hqe p hp h.symm
        exact hp'.2 e he hc hqe⟩
  let 𝔇' : EndDiscs S' E := ⟨fun e => π '' 𝔇.D e, fun e ζ => 𝔇.h e (rep ζ)⟩
  have hh : ∀ e ∈ 𝔓.A \ B, ∀ p ∈ 𝔇.D e, 𝔇'.h e (π p) = 𝔇.h e p := fun e he p hp => congrArg (𝔇.h e) (hrepD e he p hp)
  have hΘ : ∀ p ∈ 𝔓.dom 𝔇 r U, Θ (rep (π p)) = Θ p := fun p hp => by
    have h1 := hrep p (hdB hp)
    have h2 := hrepdom p (hdB hp) _ h1.1 h1.2.symm hp
    refine (H.eq_iff _ h2 p hp).2 (((K.eq_iff _ h1.1 p (hdB hp)).1 h1.2).imp id ?_)
    rintro ⟨e, he, h⟩
    exact ⟨e, hB he, h⟩
  have hdom : ∀ p ∈ (𝔓.only B).dom 𝔇 r U, (π p ∈ (𝔓.without B).dom 𝔇' r U' ↔ p ∈ 𝔓.dom 𝔇 r U) := fun p hp => by
    constructor
    · rintro ⟨-, h⟩
      refine ⟨hp.1, fun e he hc hpe => ?_⟩
      by_cases heB : e ∈ B
      · exact hp.2 e heB hc hpe
      · have := h e ⟨he, heB⟩ hc ⟨p, hpe, rfl⟩
        rwa [hh e ⟨he, heB⟩ p hpe] at this
    · intro h
      refine ⟨(K.onto _).2 ⟨p, hp, rfl⟩, ?_⟩
      rintro e he hc ⟨q, hq, h1⟩
      obtain rfl := huniq e he q hq p hp h1
      rw [hh e he q hq]
      exact h.2 e he.1 hc hq
  refine ⟨𝔇', fun ζ => Θ (rep ζ), ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨hσB, fun e he => H.pairs.invol e he.1, fun e he => H.pairs.ne e he.1, fun e he => H.pairs.c_σ e he.1, fun e he => H.pairs.c_lt e he.1⟩,
    fun t => ?_, ?_⟩, fun _ => rfl, hh, hΘ, hdom⟩
  · rintro e he _ ⟨p, hp, rfl⟩
    exact (K.onto _).2 ⟨p, hD e he hp, rfl⟩
  · rintro e he _ ⟨p, hp, rfl⟩
    rw [hh e he p hp]; exact H.discs.lt e he.1 p hp
  · intro e he z hz
    obtain ⟨p, hp, h⟩ := H.discs.onto e he.1 z hz
    exact ⟨π p, ⟨p, hp, rfl⟩, (hh e he p hp).trans h⟩
  · rintro e he _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [hh e he p hp, hh e he q hq] at h
    rw [H.discs.inj e he.1 hp hq h]
  · rintro e he e' he' _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    obtain rfl := huniq e' he' q hq p (hD e he hp) h
    exact H.discs.disj e he.1 e' he'.1 q hp hq
  · constructor
    · intro ht
      obtain ⟨p, hp, rfl⟩ := (H.onto t).1 ht
      exact ⟨π p, (hdom p (hdB hp)).2 hp, hΘ p hp⟩
    · rintro ⟨ζ, hζ, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (K.onto ζ).1 hζ.1
      have := (hdom p hp).1 hζ
      exact (H.onto _).2 ⟨p, this, (hΘ p this).symm⟩
  · intro ζ hζ ζ' hζ'
    obtain ⟨p, hp, rfl⟩ := (K.onto ζ).1 hζ.1
    obtain ⟨q, hq, rfl⟩ := (K.onto ζ').1 hζ'.1
    have hp' := (hdom p hp).1 hζ
    have hq' := (hdom q hq).1 hζ'
    change Θ (rep (π p)) = Θ (rep (π q)) ↔ _
    rw [hΘ p hp', hΘ q hq', H.eq_iff p hp' q hq', K.eq_iff p hp q hq]
    constructor
    · rintro (h | ⟨e, he, h⟩)
      · exact Or.inl (Or.inl h)
      by_cases heB : e ∈ B
      · exact Or.inl (Or.inr ⟨e, heB, h⟩)
      · obtain ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩ := h
        have hσ := hσB e ⟨he, heB⟩
        refine Or.inr ⟨e, ⟨he, heB⟩, a1, ⟨⟨p, a2, rfl⟩, ?_⟩, ⟨⟨q, a4, rfl⟩, ?_⟩, ?_⟩
        · rw [hh e ⟨he, heB⟩ p a2]; exact a3
        · exact (congrArg norm (hh _ hσ q a4)).trans_lt a5
        · exact (congrArg₂ (· * ·) (hh e ⟨he, heB⟩ p a2) (hh _ hσ q a4)).trans a6
    · rintro ((h | ⟨e, he, h⟩) | ⟨e, he, a1, ⟨⟨p', a2, b2⟩, a3⟩, ⟨⟨q', a4, b4⟩, a5⟩, a6⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, hB he, h⟩
      · have hσ := hσB e he
        obtain rfl := huniq e he p' a2 p hp b2
        obtain rfl := huniq _ hσ q' a4 q hq b4
        have e1 := hh e he p' a2
        have e2 : 𝔇'.h ((𝔓.without B).σ e) (π q') = 𝔇.h (𝔓.σ e) q' := hh _ hσ q' a4
        rw [e1] at a3 a6
        rw [e2] at a5 a6
        exact Or.inr ⟨e, he.1, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩

end IsEndGluing

end SFT

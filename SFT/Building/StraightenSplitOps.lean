import SFT.Building.StraightenSplitJoin

/-!
# Decomposition of glued surfaces, 8: operations with gluings at ends

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

* `EndDiscs.scale`, **`IsEndGluing.scale`**: smaller discs `{|h_e| < ρ}` with the coordinates `h_e / ρ`; the constants become `c_e / ρ²`.
* `EndDiscs.pull`, **`IsEndGluing.union`**: a gluing of a disjoint union, from the gluings of its parts.
* `IsEndGluing.pull_range`: a gluing of the image of an injective map.
* `EndPairs.atPts`, **`IsEndGluing.atPts`**: the ends are the centres of the discs.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology

noncomputable section

namespace SFT

variable {S S' T E : Type}

/-! ## 1. Smaller discs -/

/-- The discs `{|h_e| < ρ}` with the coordinates `h_e / ρ`. -/
def EndDiscs.scale (𝔇 : EndDiscs S E) (ρ : ℝ) : EndDiscs S E := ⟨fun e => {p | p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ < ρ}, fun e p => 𝔇.h e p / ρ⟩

/-- The constants for the coordinates `h_e / ρ`. -/
def EndPairs.scaleBy (𝔓 : EndPairs E) (ρ : ℝ) : EndPairs E := ⟨𝔓.A, 𝔓.σ, fun e => 𝔓.c e / ρ ^ 2⟩

section Scale

variable {r ρ : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T} {A : Set E} {pt : E → S}

theorem norm_div_real (hρ : 0 < ρ) (z : ℂ) : ‖z / (ρ : ℂ)‖ = ‖z‖ / ρ := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]

theorem EndDiscs.IsDiscs.scale (h : 𝔇.IsDiscs U A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : (𝔇.scale ρ).IsDiscs U A where
  sub e he p hp := h.sub e he hp.1
  lt e _ p hp := by
    change ‖𝔇.h e p / (ρ : ℂ)‖ < 1
    rw [norm_div_real hρ, div_lt_one hρ]; exact hp.2
  onto e he z hz := by
    have h1 : ‖z * (ρ : ℂ)‖ < ρ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]; exact mul_lt_of_lt_one_left hρ hz
    obtain ⟨p, hp, h2⟩ := h.onto e he (z * ρ) (h1.trans_le hρ1)
    exact ⟨p, ⟨hp, by rw [h2]; exact h1⟩, by change 𝔇.h e p / (ρ : ℂ) = z; rw [h2, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]⟩
  inj e he p hp q hq hpq := h.inj e he hp.1 hq.1 ((div_left_inj' (Complex.ofReal_ne_zero.2 hρ.ne')).1 hpq)
  disj e he e' he' p hp hp' := h.disj e he e' he' p hp.1 hp'.1

theorem EndDiscs.IsCentre.scale (h : 𝔇.IsCentre A pt) (hρ : 0 < ρ) : (𝔇.scale ρ).IsCentre A pt :=
  ⟨fun e he => ⟨h.mem e he, by rw [h.zero e he, norm_zero]; exact hρ⟩, fun e he => by change 𝔇.h e (pt e) / (ρ : ℂ) = 0; rw [h.zero e he, zero_div]⟩

theorem EndDiscs.IsTop.scale [TopologicalSpace S] (h : 𝔇.IsTop A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : (𝔇.scale ρ).IsTop A where
  isOpen e he := (h.cont e he).norm.isOpen_inter_preimage (h.isOpen e he) isOpen_Iio
  isClosed e he s hs := by
    have e1 : {p | p ∈ (𝔇.scale ρ).D e ∧ ‖(𝔇.scale ρ).h e p‖ ≤ s} = {p | p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ ≤ s * ρ} := by
      ext p
      have e2 : ‖(𝔇.scale ρ).h e p‖ ≤ s ↔ ‖𝔇.h e p‖ ≤ s * ρ := by
        change ‖𝔇.h e p / (ρ : ℂ)‖ ≤ s ↔ _
        rw [norm_div_real hρ, div_le_iff₀ hρ]
      exact ⟨fun hp => ⟨hp.1.1, e2.1 hp.2⟩, fun hp => ⟨⟨hp.1, hp.2.trans_lt (mul_lt_of_lt_one_left hρ hs)⟩, e2.2 hp.2⟩⟩
    rw [e1]; exact h.isClosed e he _ ((mul_lt_of_lt_one_left hρ hs).trans_le hρ1)
  cont e he := ((h.cont e he).mono fun _ hp => hp.1).div_const _

theorem EndPairs.dom_scale (hr : 0 < r) (hr1 : r ≤ 1) (hρ : 0 < ρ) (hc : ∀ e ∈ 𝔓.A, ‖𝔓.c e‖ < (r * ρ) ^ 2) : (𝔓.scaleBy ρ).dom (𝔇.scale ρ) r U = 𝔓.dom 𝔇 (r * ρ) U := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hc0 : ∀ e, (𝔓.scaleBy ρ).c e ≠ 0 ↔ 𝔓.c e ≠ 0 := fun e => by
    change 𝔓.c e / (ρ : ℂ) ^ 2 ≠ 0 ↔ _
    rw [div_ne_zero_iff]; exact and_iff_left (pow_ne_zero 2 hρ')
  have hlt : ∀ e p, ‖(𝔓.scaleBy ρ).c e‖ < r * ‖(𝔇.scale ρ).h e p‖ ↔ ‖𝔓.c e‖ < r * ρ * ‖𝔇.h e p‖ := fun e p => by
    change ‖𝔓.c e / (ρ : ℂ) ^ 2‖ < r * ‖𝔇.h e p / (ρ : ℂ)‖ ↔ _
    rw [norm_div_real hρ, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀ (by positivity)]
    have : r * (‖𝔇.h e p‖ / ρ) * ρ ^ 2 = r * ρ * ‖𝔇.h e p‖ := by field_simp
    rw [this]
  ext p
  refine and_congr_right fun _ => forall₂_congr fun e he => ?_
  rw [hc0]
  refine forall_congr' fun h0 => ⟨fun h hp => ?_, fun h hp => (hlt e p).2 (h hp.1)⟩
  by_cases h1 : ‖𝔇.h e p‖ < ρ
  · exact (hlt e p).1 (h ⟨hp, h1⟩)
  · refine (hc e he).trans_le ?_
    have h2 := not_lt.1 h1
    have h3 : r * ρ ≤ ‖𝔇.h e p‖ := (mul_le_of_le_one_left hρ.le hr1).trans h2
    nlinarith [mul_pos hr hρ]

/-- **The gluing with smaller discs.** -/
theorem IsEndGluing.scale (H : IsEndGluing (r * ρ) U 𝔇 𝔓 Θ R) (hr : 0 < r) (hr1 : r ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : IsEndGluing r U (𝔇.scale ρ) (𝔓.scaleBy ρ) Θ R := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hd := EndPairs.dom_scale (𝔇 := 𝔇) (U := U) hr hr1 hρ H.pairs.c_lt
  refine ⟨H.discs.scale hρ hρ1, ⟨H.pairs.mem, H.pairs.invol, H.pairs.ne, fun e he => ?_, fun e he => ?_⟩, fun t => by rw [hd]; exact H.onto t, fun p hp q hq => ?_⟩
  · change 𝔓.c (𝔓.σ e) / _ = 𝔓.c e / _; rw [H.pairs.c_σ e he]
  · change ‖𝔓.c e / (ρ : ℂ) ^ 2‖ < r ^ 2
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀ (by positivity), ← mul_pow]; exact H.pairs.c_lt e he
  · rw [hd] at hp hq
    rw [H.eq_iff p hp q hq]
    refine or_congr_right (exists_congr fun e => and_congr_right fun he => ?_)
    have n1 : ∀ e p, ‖𝔇.h e p / (ρ : ℂ)‖ < r ↔ ‖𝔇.h e p‖ < r * ρ := fun e p => by rw [norm_div_real hρ, div_lt_iff₀ hρ]
    have n2 : ∀ a b c : ℂ, a / ρ * (b / ρ) = c / (ρ : ℂ) ^ 2 ↔ a * b = c := fun a b c => by
      rw [div_mul_div_comm, ← pow_two, div_left_inj' (pow_ne_zero 2 hρ')]
    have hs : ∀ e p, ‖𝔇.h e p‖ < r * ρ → ‖𝔇.h e p‖ < ρ := fun e p h => h.trans_le (mul_le_of_le_one_left hρ.le hr1)
    constructor
    · rintro ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
      exact ⟨div_ne_zero a1 (pow_ne_zero 2 hρ'), ⟨⟨a2, hs _ _ a3⟩, (n1 _ _).2 a3⟩, ⟨⟨a4, hs _ _ a5⟩, (n1 _ _).2 a5⟩, (n2 _ _ _).2 a6⟩
    · rintro ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
      exact ⟨fun h => a1 (by change 𝔓.c e / _ = 0; rw [h, zero_div]), ⟨a2.1, (n1 _ _).1 a3⟩, ⟨a4.1, (n1 _ _).1 a5⟩, (n2 _ _ _).1 a6⟩

end Scale

/-! ## 2. Disjoint unions -/

/-- The discs on another set. -/
def EndDiscs.pull (𝔇 : EndDiscs S E) (m : S' → S) : EndDiscs S' E := ⟨fun e => m ⁻¹' 𝔇.D e, fun e p => 𝔇.h e (m p)⟩

section Union

variable {J : Type} {P Tj : J → Type} {M : Type} {r : ℝ} {𝔇 : EndDiscs M E} {𝔓 : EndPairs E}

/-- **A gluing of a disjoint union**, from the gluings `θ_j` of the parts `m_j(P_j)`. On the rest `N` nothing is glued. -/
theorem IsEndGluing.union (m : ∀ j, P j → M) (hm : Injective fun x : Σ j, P j => m x.1 x.2) {Aj : J → Set E} (hA : ∀ e, e ∈ 𝔓.A ↔ ∃ j, e ∈ Aj j) (hsub : ∀ j, ∀ e ∈ Aj j, 𝔇.D e ⊆ range (m j))
    {θ : ∀ j, P j → Tj j} (H : ∀ j, IsEndGluing r univ (𝔇.pull (m j)) (𝔓.only (Aj j)) (θ j) univ) (τ : ∀ j, Tj j → T) (hτ : Injective fun x : Σ j, Tj j => τ x.1 x.2) {Θ : M → T} (hΘ : ∀ j p, Θ (m j p) = τ j (θ j p))
    (hN : InjOn Θ {p | ∀ j, p ∉ range (m j)}) (hNτ : ∀ p, (∀ j, p ∉ range (m j)) → ∀ j t, Θ p ≠ τ j t) :
    IsEndGluing r univ 𝔇 𝔓 Θ ((range fun x : Σ j, Tj j => τ x.1 x.2) ∪ Θ '' {p | ∀ j, p ∉ range (m j)}) := by
  have hj : ∀ {j j' p p'}, m j p = m j' p' → (⟨j, p⟩ : Σ j, P j) = ⟨j', p'⟩ := fun {j j' p p'} h => @hm ⟨j, p⟩ ⟨j', p'⟩ h
  have hmj : ∀ j, Injective (m j) := fun j p p' h => eq_of_heq (Sigma.mk.inj (hj h)).2
  have hdom : ∀ j p, m j p ∈ 𝔓.dom 𝔇 r univ ↔ p ∈ (𝔓.only (Aj j)).dom (𝔇.pull (m j)) r univ := fun j p => by
    refine ⟨fun h => ⟨mem_univ _, fun e he h0 hp => h.2 e ((hA e).2 ⟨j, he⟩) h0 hp⟩, fun h => ⟨mem_univ _, fun e he h0 hp => ?_⟩⟩
    obtain ⟨j', he'⟩ := (hA e).1 he
    obtain ⟨p', hp'⟩ := hsub j' e he' hp
    obtain ⟨rfl, -⟩ := Sigma.mk.inj (hj hp')
    exact h.2 e he' h0 hp
  have hNd : ∀ p, (∀ j, p ∉ range (m j)) → ∀ e ∈ 𝔓.A, p ∉ 𝔇.D e := fun p hp e he h => by
    obtain ⟨j, he⟩ := (hA e).1 he
    exact hp j (hsub j e he h)
  have hNdom : ∀ p, (∀ j, p ∉ range (m j)) → p ∈ 𝔓.dom 𝔇 r univ := fun p hp => ⟨mem_univ _, fun e he _ h => absurd h (hNd p hp e he)⟩
  have hσ : ∀ e ∈ 𝔓.A, ∀ j, e ∈ Aj j → 𝔓.σ e ∈ Aj j := fun e _ j he => (H j).pairs.mem e he
  have cases : ∀ p, (∃ j p', m j p' = p) ∨ ∀ j, p ∉ range (m j) := fun p => by
    by_cases h : ∀ j, p ∉ range (m j)
    · exact Or.inr h
    · push Not at h; obtain ⟨j, p', h⟩ := h; exact Or.inl ⟨j, p', h⟩
  refine ⟨⟨fun _ _ => subset_univ _, fun e he p hp => ?_, fun e he z hz => ?_, fun e he p hp q hq h => ?_, fun e he e' he' p hp hp' => ?_⟩, ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩, fun t => ⟨?_, ?_⟩, fun p hp q hq => ?_⟩
  · obtain ⟨j, hej⟩ := (hA e).1 he
    obtain ⟨p, rfl⟩ := hsub j e hej hp
    exact (H j).discs.lt e hej p hp
  · obtain ⟨j, hej⟩ := (hA e).1 he
    obtain ⟨p, hp, h⟩ := (H j).discs.onto e hej z hz
    exact ⟨m j p, hp, h⟩
  · obtain ⟨j, hej⟩ := (hA e).1 he
    obtain ⟨p, rfl⟩ := hsub j e hej hp
    obtain ⟨q, rfl⟩ := hsub j e hej hq
    exact congrArg _ ((H j).discs.inj e hej hp hq h)
  · obtain ⟨j, hej⟩ := (hA e).1 he
    obtain ⟨j', hej'⟩ := (hA e').1 he'
    obtain ⟨p, rfl⟩ := hsub j e hej hp
    obtain ⟨p', h⟩ := hsub j' e' hej' hp'
    obtain ⟨rfl, -⟩ := Sigma.mk.inj (hj h)
    exact (H j').discs.disj e hej e' hej' p hp hp'
  · obtain ⟨j, hej⟩ := (hA e).1 he
    exact (hA _).2 ⟨j, hσ e he j hej⟩
  · obtain ⟨j, hej⟩ := (hA e).1 he; exact (H j).pairs.invol e hej
  · obtain ⟨j, hej⟩ := (hA e).1 he; exact (H j).pairs.ne e hej
  · obtain ⟨j, hej⟩ := (hA e).1 he; exact (H j).pairs.c_σ e hej
  · obtain ⟨j, hej⟩ := (hA e).1 he; exact (H j).pairs.c_lt e hej
  · rintro (⟨⟨j, t⟩, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨p, hp, rfl⟩ := ((H j).onto t).1 (mem_univ _)
      exact ⟨m j p, (hdom j p).2 hp, hΘ j p⟩
    · exact ⟨p, hNdom p hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rcases cases p with ⟨j, p, rfl⟩ | h
    · exact Or.inl ⟨⟨j, θ j p⟩, (hΘ j p).symm⟩
    · exact Or.inr ⟨p, h, rfl⟩
  · rcases cases p with ⟨j, p, rfl⟩ | h <;> rcases cases q with ⟨j', q, rfl⟩ | h'
    · rw [hΘ, hΘ]
      constructor
      · intro h
        obtain ⟨rfl, h⟩ := Sigma.mk.inj (@hτ ⟨j, θ j p⟩ ⟨j', θ j' q⟩ h)
        rcases ((H j).eq_iff p ((hdom j p).1 hp) q ((hdom j q).1 hq)).1 (eq_of_heq h) with rfl | ⟨e, he, h1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e, (hA e).2 ⟨j, he⟩, h1⟩
      · rintro (h | ⟨e, he, h1⟩)
        · obtain ⟨rfl, h⟩ := Sigma.mk.inj (hj h); obtain rfl := eq_of_heq h; rfl
        · obtain ⟨i, hei⟩ := (hA e).1 he
          obtain ⟨p', hp'⟩ := hsub i e hei h1.2.1.1
          obtain ⟨q', hq'⟩ := hsub i _ (hσ e he i hei) h1.2.2.1.1
          obtain ⟨rfl, -⟩ := Sigma.mk.inj (hj hp')
          obtain ⟨rfl, -⟩ := Sigma.mk.inj (hj hq')
          exact congrArg _ (((H _).eq_iff p ((hdom _ p).1 hp) q ((hdom _ q).1 hq)).2 (Or.inr ⟨e, hei, h1⟩))
    · refine iff_of_false (fun e => hNτ q h' j (θ j p) (e.symm.trans (hΘ j p))) ?_
      rintro (rfl | ⟨e, he, h1⟩)
      · exact h' j ⟨p, rfl⟩
      · obtain ⟨i, hei⟩ := (hA e).1 he
        exact h' i (hsub i _ (hσ e he i hei) h1.2.2.1.1)
    · refine iff_of_false (fun e => hNτ p h j' (θ j' q) (e.trans (hΘ j' q))) ?_
      rintro (rfl | ⟨e, he, h1⟩)
      · exact h j' ⟨q, rfl⟩
      · exact hNd p h e he h1.2.1.1
    · refine ⟨fun e => Or.inl (hN h h' e), ?_⟩
      rintro (rfl | ⟨e, he, h1⟩)
      · rfl
      · exact absurd h1.2.1.1 (hNd p h e he)

end Union

/-! ## 3. Restriction, and the centres as ends -/

section Pts

variable {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T}

theorem EndDiscs.IsDiscs.pull_range {A : Set E} (h : 𝔇.IsDiscs U A) {m : S' → S} (hm : Injective m) (hU : range m = U) : (𝔇.pull m).IsDiscs univ A where
  sub _ _ := subset_univ _
  lt e he p hp := h.lt e he _ hp
  onto e he z hz := by
    obtain ⟨p, hp, h1⟩ := h.onto e he z hz
    obtain ⟨p, rfl⟩ := hU.superset (h.sub e he hp)
    exact ⟨p, hp, h1⟩
  inj e he p hp q hq hpq := hm (h.inj e he hp hq hpq)
  disj e he e' he' p hp hp' := h.disj e he e' he' _ hp hp'

theorem EndPairs.mem_dom_pull {m : S' → S} (hU : range m = U) {p : S'} : p ∈ 𝔓.dom (𝔇.pull m) r univ ↔ m p ∈ 𝔓.dom 𝔇 r U :=
  ⟨fun h => ⟨hU ▸ mem_range_self p, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩

/-- A gluing of the image of an injective map. -/
theorem IsEndGluing.pull_range (H : IsEndGluing r U 𝔇 𝔓 Θ R) {m : S' → S} (hm : Injective m) (hU : range m = U) : IsEndGluing r univ (𝔇.pull m) 𝔓 (Θ ∘ m) R := by
  refine ⟨H.discs.pull_range hm hU, H.pairs, fun t => (H.onto t).trans ⟨?_, ?_⟩, fun p hp q hq => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨p, rfl⟩ := hU.superset hp.1
    exact ⟨p, (EndPairs.mem_dom_pull hU).2 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨m p, (EndPairs.mem_dom_pull hU).1 hp, rfl⟩
  · refine (H.eq_iff _ ((EndPairs.mem_dom_pull hU).1 hp) _ ((EndPairs.mem_dom_pull hU).1 hq)).trans (or_congr hm.eq_iff Iff.rfl)

open Classical in
/-- The pairs, with the points `pt e` as ends. -/
def EndPairs.atPts (𝔓 : EndPairs E) (pt : E → S) : EndPairs S where
  A := pt '' 𝔓.A
  σ x := if h : ∃ e ∈ 𝔓.A, pt e = x then pt (𝔓.σ h.choose) else x
  c x := if h : ∃ e ∈ 𝔓.A, pt e = x then 𝔓.c h.choose else 0

variable {pt : E → S} (hpt : InjOn pt 𝔓.A)

include hpt

theorem EndPairs.atPts_σ {e : E} (he : e ∈ 𝔓.A) : (𝔓.atPts pt).σ (pt e) = pt (𝔓.σ e) := by
  have h : ∃ e' ∈ 𝔓.A, pt e' = pt e := ⟨e, he, rfl⟩
  have h1 := hpt h.choose_spec.1 he h.choose_spec.2
  refine (dif_pos h).trans ?_; rw [h1]

theorem EndPairs.atPts_c {e : E} (he : e ∈ 𝔓.A) : (𝔓.atPts pt).c (pt e) = 𝔓.c e := by
  have h : ∃ e' ∈ 𝔓.A, pt e' = pt e := ⟨e, he, rfl⟩
  have h1 := hpt h.choose_spec.1 he h.choose_spec.2
  refine (dif_pos h).trans ?_; rw [h1]

variable {𝔇' : EndDiscs S S} (hD : ∀ e ∈ 𝔓.A, 𝔇'.D (pt e) = 𝔇.D e) (hh : ∀ e ∈ 𝔓.A, ∀ p ∈ 𝔇.D e, 𝔇'.h (pt e) p = 𝔇.h e p)

include hD hh

theorem EndPairs.dom_atPts : (𝔓.atPts pt).dom 𝔇' r U = 𝔓.dom 𝔇 r U := by
  ext p
  refine and_congr_right fun _ => ⟨fun h e he h0 hp => ?_, ?_⟩
  · have := h (pt e) ⟨e, he, rfl⟩ (by rwa [EndPairs.atPts_c hpt he]) (by rwa [hD e he])
    rwa [EndPairs.atPts_c hpt he, hh e he p hp] at this
  · rintro h _ ⟨e, he, rfl⟩ h0 hp
    rw [hD e he] at hp
    rw [EndPairs.atPts_c hpt he] at h0 ⊢
    rw [hh e he p hp]; exact h e he h0 hp

/-- **The same gluing, with the points `pt e` as ends.** -/
theorem IsEndGluing.atPts (H : IsEndGluing r U 𝔇 𝔓 Θ R) : IsEndGluing r U 𝔇' (𝔓.atPts pt) Θ R := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun t => by rw [EndPairs.dom_atPts hpt hD hh]; exact H.onto t, fun p hp q hq => ?_⟩
  · rintro _ ⟨e, he, rfl⟩; rw [hD e he]; exact H.discs.sub e he
  · rintro _ ⟨e, he, rfl⟩ p hp; rw [hD e he] at hp; rw [hh e he p hp]; exact H.discs.lt e he p hp
  · rintro _ ⟨e, he, rfl⟩ z hz
    obtain ⟨p, hp, h⟩ := H.discs.onto e he z hz
    exact ⟨p, by rwa [hD e he], (hh e he p hp).trans h⟩
  · rintro _ ⟨e, he, rfl⟩ p hp q hq h
    rw [hD e he] at hp hq
    rw [hh e he p hp, hh e he q hq] at h; exact H.discs.inj e he hp hq h
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ p hp hp'
    rw [hD e he] at hp; rw [hD e' he'] at hp'
    rw [H.discs.disj e he e' he' p hp hp']
  · rintro _ ⟨e, he, rfl⟩; exact ⟨_, H.pairs.mem e he, (EndPairs.atPts_σ hpt he).symm⟩
  · rintro _ ⟨e, he, rfl⟩; rw [EndPairs.atPts_σ hpt he, EndPairs.atPts_σ hpt (H.pairs.mem e he), H.pairs.invol e he]
  · rintro _ ⟨e, he, rfl⟩; rw [EndPairs.atPts_σ hpt he]; exact fun h => H.pairs.ne e he (hpt (H.pairs.mem e he) he h)
  · rintro _ ⟨e, he, rfl⟩; rw [EndPairs.atPts_σ hpt he, EndPairs.atPts_c hpt (H.pairs.mem e he), EndPairs.atPts_c hpt he, H.pairs.c_σ e he]
  · rintro _ ⟨e, he, rfl⟩; rw [EndPairs.atPts_c hpt he]; exact H.pairs.c_lt e he
  · rw [EndPairs.dom_atPts hpt hD hh] at hp hq
    refine (H.eq_iff p hp q hq).trans (or_congr_right ⟨?_, ?_⟩)
    · rintro ⟨e, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
      have hσ := H.pairs.mem e he
      refine ⟨pt e, ⟨e, he, rfl⟩, ?_⟩
      unfold EndPairs.Rel
      rw [EndPairs.atPts_c hpt he, EndPairs.atPts_σ hpt he, hD e he, hD _ hσ, hh e he p a2, hh _ hσ q a4]
      exact ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, h⟩
      have hσ := H.pairs.mem e he
      unfold EndPairs.Rel at h
      rw [EndPairs.atPts_c hpt he, EndPairs.atPts_σ hpt he, hD e he, hD _ hσ] at h
      obtain ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩ := h
      rw [hh e he p a2] at a3 a6
      rw [hh _ hσ q a4] at a5 a6
      exact ⟨e, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩

end Pts

end SFT

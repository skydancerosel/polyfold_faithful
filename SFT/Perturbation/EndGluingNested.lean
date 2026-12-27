import SFT.Building.StraightenSplitEnds

/-!
# Gluing at pairs of ends: change of the coordinates, larger radius, two steps

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; blueprint for the consistent perturbations, D1.C4. The statements of this file are on sets only, as in `StraightenSplitEnds.lean`.

* **`IsEndGluing.rescale`**: the coordinates `h'_e` are replaced by `h_e = h'_e / κ_e`, on larger or smaller discs, and the constants by `c_e / (κ_e κ_{σ e})`; the new radius has to be small.
* **`IsEndGluing.enlarge`**: the radius may be made larger, if `Θ` is changed at points which did not belong to the domain (`deepMap`).
* **`IsEndGluing.nest`**: if `π` is the gluing at some pairs, and `Θ'` the gluing of the result at other pairs, then `Θ' ∘ π` is the gluing at all pairs. This is the converse of `IsEndGluing.exists_quot`.
-/

set_option autoImplicit false

open Set Function

noncomputable section

namespace SFT

variable {S S' T E E' : Type}

namespace IsEndGluing

variable {r s : ℝ} {U : Set S} {𝔇 𝔇' : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T}

/-- The pairs with the constants for the coordinates `h_e / κ_e`. -/
def _root_.SFT.EndPairs.scale (𝔓 : EndPairs E) (κ : E → ℂ) : EndPairs E := ⟨𝔓.A, 𝔓.σ, fun e => 𝔓.c e / (κ e * κ (𝔓.σ e))⟩

/-- The domain in the new coordinates is smaller. -/
theorem rescale_dom (H : IsEndGluing r U 𝔇' 𝔓 Θ R) {κ : E → ℂ} (hs : 0 < s) (hs1 : s ≤ 1) (hκ : ∀ e ∈ 𝔓.A, κ e ≠ 0) (hsκ : ∀ e ∈ 𝔓.A, s * ‖κ e‖ ≤ r)
    (h₂ : ∀ e ∈ 𝔓.A, ∀ p ∈ 𝔇'.D e, ‖𝔇'.h e p‖ < ‖κ e‖ → p ∈ 𝔇.D e ∧ 𝔇'.h e p = κ e * 𝔇.h e p)
    (hc : ∀ e ∈ 𝔓.A, ‖𝔓.c e‖ < s ^ 2 * ‖κ e‖ * ‖κ (𝔓.σ e)‖) : (𝔓.scale κ).dom 𝔇 s U ⊆ 𝔓.dom 𝔇' r U := by
  have hn : ∀ e ∈ 𝔓.A, 0 < ‖κ e‖ := fun e he => norm_pos_iff.2 (hκ e he)
  have hσ := H.pairs.mem
  have key : ∀ e ∈ 𝔓.A, ∀ x : ℝ, ‖(𝔓.scale κ).c e‖ < s * x ↔ ‖𝔓.c e‖ < s * ‖κ (𝔓.σ e)‖ * (‖κ e‖ * x) := fun e he x => by
    change ‖𝔓.c e / (κ e * κ (𝔓.σ e))‖ < _ ↔ _
    rw [norm_div, norm_mul, div_lt_iff₀ (mul_pos (hn e he) (hn _ (hσ e he)))]
    constructor <;> intro h <;> linarith
  have hc0 : ∀ e ∈ 𝔓.A, ((𝔓.scale κ).c e ≠ 0 ↔ 𝔓.c e ≠ 0) := fun e he => by
    change 𝔓.c e / (κ e * κ (𝔓.σ e)) ≠ 0 ↔ _
    rw [div_ne_zero_iff]
    exact and_iff_left (mul_ne_zero (hκ e he) (hκ _ (hσ e he)))
  exact fun p hp => ⟨hp.1, fun e he hce hpe => by
    have a1 := hc e he
    have a2 := hsκ _ (hσ e he)
    have a3 := hn e he
    by_cases h : ‖𝔇'.h e p‖ < ‖κ e‖
    · obtain ⟨b1, b2⟩ := h₂ e he p hpe h
      have b3 := (key e he _).1 (hp.2 e he ((hc0 e he).2 hce) b1)
      rw [← norm_mul, ← b2] at b3
      exact b3.trans_le (mul_le_mul_of_nonneg_right a2 (norm_nonneg _))
    · have b1 := not_lt.1 h
      calc ‖𝔓.c e‖ < s ^ 2 * ‖κ e‖ * ‖κ (𝔓.σ e)‖ := a1
        _ = (s * ‖κ (𝔓.σ e)‖) * (s * ‖κ e‖) := by ring
        _ ≤ r * (1 * ‖𝔇'.h e p‖) := mul_le_mul a2 (mul_le_mul hs1 b1 a3.le zero_le_one) (by positivity) ((mul_nonneg hs.le (norm_nonneg _)).trans a2)
        _ = r * ‖𝔇'.h e p‖ := by rw [one_mul]⟩

/-- **Change of the coordinates by constants.** `h'_e = κ_e h_e` where both sides are defined, that is for `|κ_e h_e| < 1`, `|h'_e| < |κ_e|`. The new radius `s` is small compared to the old one, and the constants are small compared to `s`. -/
theorem rescale (H : IsEndGluing r U 𝔇' 𝔓 Θ R) (hr1 : r ≤ 1) (hd : 𝔇.IsDiscs U 𝔓.A) {κ : E → ℂ} (hs : 0 < s) (hs1 : s ≤ 1) (hκ : ∀ e ∈ 𝔓.A, κ e ≠ 0) (hsκ : ∀ e ∈ 𝔓.A, s * ‖κ e‖ ≤ r)
    (h₁ : ∀ e ∈ 𝔓.A, ∀ p ∈ 𝔇.D e, ‖κ e * 𝔇.h e p‖ < 1 → p ∈ 𝔇'.D e ∧ 𝔇'.h e p = κ e * 𝔇.h e p) (h₂ : ∀ e ∈ 𝔓.A, ∀ p ∈ 𝔇'.D e, ‖𝔇'.h e p‖ < ‖κ e‖ → p ∈ 𝔇.D e ∧ 𝔇'.h e p = κ e * 𝔇.h e p)
    (hc : ∀ e ∈ 𝔓.A, ‖𝔓.c e‖ < s ^ 2 * ‖κ e‖ * ‖κ (𝔓.σ e)‖) : IsEndGluing s U 𝔇 (𝔓.scale κ) Θ R := by
  have hn : ∀ e ∈ 𝔓.A, 0 < ‖κ e‖ := fun e he => norm_pos_iff.2 (hκ e he)
  have hσ := H.pairs.mem
  -- the condition of the domain, in the old constants
  have key : ∀ e ∈ 𝔓.A, ∀ x : ℝ, ‖(𝔓.scale κ).c e‖ < s * x ↔ ‖𝔓.c e‖ < s * ‖κ (𝔓.σ e)‖ * (‖κ e‖ * x) := fun e he x => by
    change ‖𝔓.c e / (κ e * κ (𝔓.σ e))‖ < _ ↔ _
    rw [norm_div, norm_mul, div_lt_iff₀ (mul_pos (hn e he) (hn _ (hσ e he)))]
    constructor <;> intro h <;> linarith
  have hc0 : ∀ e ∈ 𝔓.A, ((𝔓.scale κ).c e ≠ 0 ↔ 𝔓.c e ≠ 0) := fun e he => by
    change 𝔓.c e / (κ e * κ (𝔓.σ e)) ≠ 0 ↔ _
    rw [div_ne_zero_iff]
    exact and_iff_left (mul_ne_zero (hκ e he) (hκ _ (hσ e he)))
  have hdom := H.rescale_dom hs hs1 hκ hsκ h₂ hc
  have hcs : ∀ e ∈ 𝔓.A, ‖(𝔓.scale κ).c e‖ < s ^ 2 := fun e he => by
    rw [pow_two, key e he]
    have := hc e he
    calc _ < _ := this
      _ = _ := by ring
  have hpair : (𝔓.scale κ).IsPairing s := ⟨hσ, H.pairs.invol, H.pairs.ne, fun e he => by
    change 𝔓.c (𝔓.σ e) / (κ (𝔓.σ e) * κ (𝔓.σ (𝔓.σ e))) = 𝔓.c e / (κ e * κ (𝔓.σ e))
    rw [H.pairs.c_σ e he, H.pairs.invol e he, mul_comm (κ (𝔓.σ e))], hcs⟩
  -- small points of the new discs
  have hsm : ∀ e ∈ 𝔓.A, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < s → p ∈ 𝔇'.D e ∧ 𝔇'.h e p = κ e * 𝔇.h e p ∧ ‖𝔇'.h e p‖ < r := fun e he p hp h => by
    have b : ‖κ e * 𝔇.h e p‖ < r := by
      rw [norm_mul]
      calc ‖κ e‖ * ‖𝔇.h e p‖ < ‖κ e‖ * s := mul_lt_mul_of_pos_left h (hn e he)
        _ ≤ r := by rw [mul_comm]; exact hsκ e he
    obtain ⟨b1, b2⟩ := h₁ e he p hp (b.trans_le hr1)
    exact ⟨b1, b2, by rw [b2]; exact b⟩
  refine ⟨hd, hpair, fun t => ⟨fun ht => ?_, fun ⟨p, hp, h⟩ => (H.onto t).2 ⟨p, hdom hp, h⟩⟩, fun p hp q hq => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (H.onto t).1 ht
    by_cases hp' : p ∈ (𝔓.scale κ).dom 𝔇 s U
    · exact ⟨p, hp', rfl⟩
    obtain ⟨e, he, hce, hpe, h2⟩ : ∃ e ∈ 𝔓.A, (𝔓.scale κ).c e ≠ 0 ∧ p ∈ 𝔇.D e ∧ ¬ ‖(𝔓.scale κ).c e‖ < s * ‖𝔇.h e p‖ := by
      by_contra hcon
      push Not at hcon
      exact hp' ⟨hp.1, fun e he h1 h2 => hcon e he h1 h2⟩
    have hce' := (hc0 e he).1 hce
    have h5 : ‖𝔇.h e p‖ < s := by
      have := (not_lt.1 h2).trans_lt (hcs e he)
      rw [pow_two] at this
      exact lt_of_mul_lt_mul_left this hs.le
    obtain ⟨b1, b2, b3⟩ := hsm e he p hpe h5
    obtain ⟨q, hq, h3, h4⟩ := H.exists_partner hr1 he (hp.2 e he hce' b1)
    have hσe := hσ e he
    -- the partner is far from the end
    have h6 : s * ‖κ (𝔓.σ e)‖ ≤ ‖𝔇'.h (𝔓.σ e) q‖ := by
      rw [key e he, ← norm_mul, ← b2, not_lt, ← h3, norm_mul, mul_comm (‖𝔇'.h e p‖)] at h2
      exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 fun h => hce' (by rw [← h3, h, zero_mul]))
    have hq' : q ∈ (𝔓.scale κ).dom 𝔇 s U := ⟨H.discs.sub _ hσe hq, fun e' he' hce'' hqe => by
      refine (hcs e' he').trans_le ?_
      rw [pow_two]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      by_cases h7 : ‖κ e' * 𝔇.h e' q‖ < 1
      · obtain ⟨c1, c2⟩ := h₁ e' he' q hqe h7
        obtain rfl := H.discs.disj _ hσe _ he' q hq c1
        rw [c2, norm_mul, mul_comm s] at h6
        exact le_of_mul_le_mul_left h6 (hn _ hσe)
      · rw [norm_mul, not_lt] at h7
        have := (hsκ e' he').trans hr1
        rw [mul_comm] at this
        exact le_of_mul_le_mul_left (this.trans h7) (hn _ he')⟩
    exact ⟨q, hq', ((H.eq_iff p hp q (hdom hq')).2 (Or.inr ⟨e, he, hce', ⟨b1, b3⟩, ⟨hq, h4⟩, h3⟩)).symm⟩
  · rw [H.eq_iff p (hdom hp) q (hdom hq)]
    -- one side of an identified pair
    have side : ∀ e ∈ 𝔓.A, 𝔓.c e ≠ 0 → ∀ p q, q ∈ (𝔓.scale κ).dom 𝔇 s U → p ∈ 𝔇'.D e → q ∈ 𝔇'.D (𝔓.σ e) → 𝔇'.h e p * 𝔇'.h (𝔓.σ e) q = 𝔓.c e → p ∈ 𝔇.D e ∧ 𝔇'.h e p = κ e * 𝔇.h e p ∧ ‖𝔇.h e p‖ < s := by
      intro e he hce p q hq hpe hqe h
      have hσe := hσ e he
      have h1 : 0 < ‖𝔇'.h (𝔓.σ e) q‖ := norm_pos_iff.2 fun h' => hce (by rw [← h, h', mul_zero])
      have h2 : ‖𝔇'.h e p‖ < s * ‖κ e‖ := by
        refine lt_of_mul_lt_mul_right ?_ h1.le
        rw [← norm_mul, h]
        by_cases h3 : ‖𝔇'.h (𝔓.σ e) q‖ < ‖κ (𝔓.σ e)‖
        · obtain ⟨c1, c2⟩ := h₂ _ hσe q hqe h3
          have c3 := (key _ hσe _).1 (hq.2 _ hσe ((hc0 _ hσe).2 (by rwa [H.pairs.c_σ e he])) c1)
          rwa [H.pairs.c_σ e he, H.pairs.invol e he, ← norm_mul, ← c2] at c3
        · calc ‖𝔓.c e‖ < s ^ 2 * ‖κ e‖ * ‖κ (𝔓.σ e)‖ := hc e he
            _ = s * (s * ‖κ e‖ * ‖κ (𝔓.σ e)‖) := by ring
            _ ≤ 1 * (s * ‖κ e‖ * ‖𝔇'.h (𝔓.σ e) q‖) := mul_le_mul hs1 (mul_le_mul_of_nonneg_left (not_lt.1 h3) (by positivity)) (by positivity) zero_le_one
            _ = _ := one_mul _
      obtain ⟨c1, c2⟩ := h₂ e he p hpe (h2.trans_le (by nlinarith [hn e he]))
      refine ⟨c1, c2, ?_⟩
      rw [c2, norm_mul, mul_comm s] at h2
      exact lt_of_mul_lt_mul_left h2 (hn e he).le
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨e, he, a1, ⟨a2, -⟩, ⟨a4, -⟩, a6⟩
      have hσe := hσ e he
      obtain ⟨b1, b2, b3⟩ := side e he a1 p q hq a2 a4 a6
      obtain ⟨c1, c2, c3⟩ := side _ hσe (by rwa [H.pairs.c_σ e he]) q p hp a4 (by rwa [H.pairs.invol e he]) (by rw [H.pairs.invol e he, H.pairs.c_σ e he, mul_comm]; exact a6)
      refine ⟨e, he, (hc0 e he).2 a1, ⟨b1, b3⟩, ⟨c1, c3⟩, ?_⟩
      change 𝔇.h e p * 𝔇.h (𝔓.σ e) q = 𝔓.c e / (κ e * κ (𝔓.σ e))
      rw [eq_div_iff (mul_ne_zero (hκ e he) (hκ _ hσe)), ← a6, b2, c2]; ring
    · rintro ⟨e, he, a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
      have hσe := hσ e he
      obtain ⟨b1, b2, b3⟩ := hsm e he p a2 a3
      obtain ⟨c1, c2, c3⟩ := hsm _ hσe q a4 a5
      refine ⟨e, he, (hc0 e he).1 a1, ⟨b1, b3⟩, ⟨c1, c3⟩, ?_⟩
      have a7 : 𝔇.h e p * 𝔇.h (𝔓.σ e) q = 𝔓.c e / (κ e * κ (𝔓.σ e)) := a6
      rw [eq_div_iff (mul_ne_zero (hκ e he) (hκ _ hσe))] at a7
      rw [b2, c2, ← a7]; ring

/-! ## The larger radius -/

/-- The point `p` lies in the disc at `e` and does not belong to the domain for the radius `s`. -/
def _root_.SFT.EndPairs.DeepAt (𝔓 : EndPairs E) (𝔇 : EndDiscs S E) (s : ℝ) (e : E) (p : S) : Prop := e ∈ 𝔓.A ∧ 𝔓.c e ≠ 0 ∧ p ∈ 𝔇.D e ∧ ‖𝔓.c e‖ ≤ 1 * ‖𝔇.h e p‖ ∧ s * ‖𝔇.h e p‖ ≤ ‖𝔓.c e‖

open Classical in
/-- **`Θ`, continued to deep points of the discs**: `Θ(q)` for `h_e(p) h_{σ e}(q) = c_e`. -/
def _root_.SFT.deepMap (𝔓 : EndPairs E) (𝔇 : EndDiscs S E) (s : ℝ) (Θ : S → T) (p : S) : T :=
  if h : ∃ q, ∃ e, 𝔓.DeepAt 𝔇 s e p ∧ q ∈ 𝔇.D (𝔓.σ e) ∧ 𝔇.h e p * 𝔇.h (𝔓.σ e) q = 𝔓.c e then Θ h.choose else Θ p

/-- The value at a deep point. -/
theorem deepMap_of_deep (H : IsEndGluing s U 𝔇 𝔓 Θ R) {e : E} {p q : S} (h : 𝔓.DeepAt 𝔇 s e p) (hq : q ∈ 𝔇.D (𝔓.σ e)) (hpq : 𝔇.h e p * 𝔇.h (𝔓.σ e) q = 𝔓.c e) : deepMap 𝔓 𝔇 s Θ p = Θ q := by
  have h1 : ∃ q, ∃ e, 𝔓.DeepAt 𝔇 s e p ∧ q ∈ 𝔇.D (𝔓.σ e) ∧ 𝔇.h e p * 𝔇.h (𝔓.σ e) q = 𝔓.c e := ⟨q, e, h, hq, hpq⟩
  rw [deepMap, dif_pos h1]
  obtain ⟨e', h2, h3, h4⟩ := h1.choose_spec
  obtain rfl := H.discs.disj e h.1 e' h2.1 p h.2.2.1 h2.2.2.1
  refine congrArg Θ (H.discs.inj _ (H.pairs.mem e h.1) h3 hq ?_)
  exact mul_left_cancel₀ (fun h' => h.2.1 (by rw [← hpq, h', zero_mul])) (h4.trans hpq.symm)

/-- On the domain nothing is changed. -/
theorem deepMap_of_dom {p : S} (h : p ∈ 𝔓.dom 𝔇 s U) : deepMap 𝔓 𝔇 s Θ p = Θ p := by
  rw [deepMap, dif_neg]
  rintro ⟨q, e, ⟨h1, h2, h3, -, h4⟩, -⟩
  exact absurd (h.2 e h1 h2 h3) (not_lt.2 h4)

/-- At points which are not deep nothing is changed. -/
theorem deepMap_of_not_deep {p : S} (h : ∀ e, ¬ 𝔓.DeepAt 𝔇 s e p) : deepMap 𝔓 𝔇 s Θ p = Θ p := by
  rw [deepMap, dif_neg]
  rintro ⟨q, e, h1, -⟩
  exact h e h1

/-- Off the discs nothing is changed. -/
theorem deepMap_of_notMem {p : S} (h : ∀ e ∈ 𝔓.A, p ∉ 𝔇.D e) : deepMap 𝔓 𝔇 s Θ p = Θ p := by
  rw [deepMap, dif_neg]
  rintro ⟨q, e, ⟨h1, h2, h3, -⟩, -⟩
  exact h e h1 h3

/-- **The radius may be made larger**, for the map which is continued to the deep points. -/
theorem enlarge (H : IsEndGluing s U 𝔇 𝔓 Θ R) (hs : 0 < s) (hsr : s ≤ r) (hr1 : r ≤ 1) : IsEndGluing r U 𝔇 𝔓 (deepMap 𝔓 𝔇 s Θ) R := by
  have hσ := H.pairs.mem
  have hsr2 : s ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hs.le hsr 2
  have hdom : 𝔓.dom 𝔇 s U ⊆ 𝔓.dom 𝔇 r U := fun p hp => ⟨hp.1, fun e he hce hpe => (hp.2 e he hce hpe).trans_le (mul_le_mul_of_nonneg_right hsr (norm_nonneg _))⟩
  -- the partner of a deep point
  have deep : ∀ p ∈ 𝔓.dom 𝔇 r U, p ∉ 𝔓.dom 𝔇 s U → ∃ e ∈ 𝔓.A, ∃ q ∈ 𝔓.dom 𝔇 s U, 𝔓.DeepAt 𝔇 s e p ∧ q ∈ 𝔇.D (𝔓.σ e) ∧ 𝔇.h e p * 𝔇.h (𝔓.σ e) q = 𝔓.c e ∧ ‖𝔇.h (𝔓.σ e) q‖ < r ∧ s ≤ ‖𝔇.h (𝔓.σ e) q‖ ∧ ‖𝔇.h e p‖ < s := by
    intro p hp hp'
    obtain ⟨e, he, hce, hpe, h2⟩ : ∃ e ∈ 𝔓.A, 𝔓.c e ≠ 0 ∧ p ∈ 𝔇.D e ∧ s * ‖𝔇.h e p‖ ≤ ‖𝔓.c e‖ := by
      by_contra hcon
      push Not at hcon
      exact hp' ⟨hp.1, hcon⟩
    have h3 := hp.2 e he hce hpe
    have h0 : 0 < ‖𝔇.h e p‖ := by
      rcases (norm_nonneg (𝔇.h e p)).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at h3; exact absurd h3 (not_lt.2 (norm_nonneg _))
      · exact h0
    have h4 : ‖𝔓.c e / 𝔇.h e p‖ < r := by rw [norm_div, div_lt_iff₀ h0]; exact h3
    obtain ⟨q, hq, h5⟩ := H.discs.onto _ (hσ e he) (𝔓.c e / 𝔇.h e p) (h4.trans_le hr1)
    have h6 : s ≤ ‖𝔇.h (𝔓.σ e) q‖ := by rw [h5, norm_div, le_div_iff₀ h0]; exact h2
    refine ⟨e, he, q, ⟨H.discs.sub _ (hσ e he) hq, fun e' he' _ hqe => ?_⟩, ⟨he, hce, hpe, h3.le.trans (mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)), h2⟩, hq, by rw [h5, mul_div_cancel₀ _ (norm_pos_iff.1 h0)], by rw [h5]; exact h4, h6, ?_⟩
    · obtain rfl := H.discs.disj _ (hσ e he) _ he' q hq hqe
      rw [H.pairs.c_σ e he]
      have := H.pairs.c_lt e he
      nlinarith
    · have := h2.trans_lt (H.pairs.c_lt e he)
      rw [pow_two] at this
      exact lt_of_mul_lt_mul_left this hs.le
  have hP : 𝔓.IsPairing r := ⟨hσ, H.pairs.invol, H.pairs.ne, H.pairs.c_σ, fun e he => (H.pairs.c_lt e he).trans_le hsr2⟩
  -- a representative in the small domain
  have rep : ∀ p ∈ 𝔓.dom 𝔇 r U, ∃ q ∈ 𝔓.dom 𝔇 s U, deepMap 𝔓 𝔇 s Θ p = Θ q ∧ (p = q ∨ ∃ e ∈ 𝔓.A, 𝔓.Rel 𝔇 r e p q ∧ s ≤ ‖𝔇.h (𝔓.σ e) q‖ ∧ ‖𝔇.h e p‖ < s) := fun p hp => by
    by_cases hp' : p ∈ 𝔓.dom 𝔇 s U
    · exact ⟨p, hp', deepMap_of_dom hp', Or.inl rfl⟩
    · obtain ⟨e, he, q, hq, h1, h2, h3, h4, h5, h6⟩ := deep p hp hp'
      exact ⟨q, hq, H.deepMap_of_deep h1 h2 h3, Or.inr ⟨e, he, ⟨h1.2.1, ⟨h1.2.2.1, h6.trans_le hsr⟩, ⟨h2, h4⟩, h3⟩, h5, h6⟩⟩
  -- the relation does not lead out of one pair
  have trans' : ∀ {e e' : E} {p q p' : S}, e ∈ 𝔓.A → e' ∈ 𝔓.A → 𝔓.Rel 𝔇 r e p q → 𝔓.Rel 𝔇 r e' q p' → p = p' := by
    rintro e e' p q p' he he' ⟨h1, ⟨h2, h2'⟩, ⟨h3, h3'⟩, h4⟩ ⟨k1, ⟨k2, -⟩, ⟨k3, -⟩, k4⟩
    obtain rfl := H.discs.disj _ (hσ e he) _ he' q h3 k2
    rw [H.pairs.invol e he] at k3 k4
    refine H.discs.inj e he h2 k3 (mul_left_cancel₀ (a := 𝔇.h (𝔓.σ e) q) (fun h => h1 (by rw [← h4, h, mul_zero])) ?_)
    rw [k4, H.pairs.c_σ e he, mul_comm]; exact h4
  refine ⟨H.discs, hP, fun t => ⟨fun ht => ?_, fun ⟨p, hp, h⟩ => ?_⟩, fun p hp q hq => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (H.onto t).1 ht
    exact ⟨p, hdom hp, deepMap_of_dom hp⟩
  · obtain ⟨q, hq, h1, -⟩ := rep p hp
    exact (H.onto t).2 ⟨q, hq, h1.symm.trans h⟩
  · obtain ⟨p₁, hp₁, h1, h2⟩ := rep p hp
    obtain ⟨q₁, hq₁, k1, k2⟩ := rep q hq
    rw [h1, k1, H.eq_iff p₁ hp₁ q₁ hq₁]
    have big : ∀ {e p q}, 𝔓.Rel 𝔇 s e p q → 𝔓.Rel 𝔇 r e p q := fun ⟨a, ⟨b, c⟩, ⟨d, f⟩, g⟩ => ⟨a, ⟨b, c.trans_le hsr⟩, ⟨d, f.trans_le hsr⟩, g⟩
    constructor
    · intro h
      rcases h2 with rfl | ⟨e, he, h2, h3, h4⟩ <;> rcases k2 with rfl | ⟨e', he', k2, k3, k4⟩
      · exact h.imp id fun ⟨e, he, h⟩ => ⟨e, he, big h⟩
      · rcases h with rfl | ⟨e, he, h⟩
        · exact Or.inr ⟨_, hσ _ he', k2.symm hP he'⟩
        · exact Or.inl (trans' he (hσ _ he') (big h) (k2.symm hP he'))
      · rcases h with rfl | ⟨e', he', h⟩
        · exact Or.inr ⟨e, he, h2⟩
        · exact Or.inl (trans' he he' h2 (big h))
      · rcases h with rfl | ⟨f, hf, h⟩
        · exact Or.inl (trans' he (hσ _ he') h2 (k2.symm hP he'))
        · obtain rfl := H.discs.disj _ (hσ e he) _ hf p₁ h2.2.2.1.1 h.2.1.1
          exact absurd h.2.1.2 (not_lt.2 h3)
    · intro h
      rcases h with rfl | ⟨e, he, h⟩
      · -- the same point
        rcases h2 with rfl | ⟨e, he, h2, h3, h4⟩ <;> rcases k2 with rfl | ⟨e', he', k2, k3, k4⟩
        · exact Or.inl rfl
        · obtain h := hp₁.2 e' he' k2.1 k2.2.1.1
          rw [← k2.2.2.2, norm_mul, mul_comm s] at h
          exact absurd (lt_of_mul_lt_mul_left h (norm_nonneg _)) (not_lt.2 k3)
        · obtain h := hq₁.2 e he h2.1 h2.2.1.1
          rw [← h2.2.2.2, norm_mul, mul_comm s] at h
          exact absurd (lt_of_mul_lt_mul_left h (norm_nonneg _)) (not_lt.2 h3)
        · exact Or.inl (trans' (hσ e he) he' (h2.symm hP he) k2)
      · rcases h2 with rfl | ⟨e₁, he₁, h2, h3, h4⟩ <;> rcases k2 with rfl | ⟨e', he', k2, k3, k4⟩
        · refine Or.inr ⟨e, he, h.1, ⟨h.2.1.1, ?_⟩, ⟨h.2.2.1.1, ?_⟩, h.2.2.2⟩
          · have a := hq₁.2 _ (hσ e he) (by rw [H.pairs.c_σ e he]; exact h.1) h.2.2.1.1
            rw [H.pairs.c_σ e he, ← h.2.2.2, norm_mul] at a
            exact lt_of_mul_lt_mul_right a (norm_nonneg _)
          · have a := hp₁.2 e he h.1 h.2.1.1
            rw [← h.2.2.2, norm_mul, mul_comm s] at a
            exact lt_of_mul_lt_mul_left a (norm_nonneg _)
        · exact Or.inl (trans' he he' h k2)
        · exact Or.inl (trans' (hσ _ he₁) he (h2.symm hP he₁) h)
        · obtain rfl := H.discs.disj e he e₁ he₁ p h.2.1.1 h2.2.1.1
          obtain rfl := H.discs.disj _ (hσ e he) e' he' q h.2.2.1.1 k2.2.1.1
          have a : ‖𝔓.c e‖ < s * s := by
            rw [← h.2.2.2, norm_mul]
            exact mul_lt_mul'' h4 k4 (norm_nonneg _) (norm_nonneg _)
          have b : q = p₁ := trans' (hσ e he) he (h.symm hP he) h2
          subst b
          exact absurd k4 (not_lt.2 h3)

/-! ## Two steps -/

/-- **Gluing in two steps**: `π` is the gluing at the pairs `𝔓₁`, `Θ'` the gluing of the result at the pairs `𝔓'`, whose discs are the images of the discs at the other ends `B` of `S`. Then `Θ' ∘ π` is the gluing at all pairs. -/
theorem nest {U' : Set S'} {𝔓₁ : EndPairs E} {π : S → S'} (K : IsEndGluing r U 𝔇 𝔓₁ π U') {𝔇₂ : EndDiscs S' E'} {𝔓₂ : EndPairs E'} {Θ₂ : S' → T} (H : IsEndGluing r U' 𝔇₂ 𝔓₂ Θ₂ R) {B : Set E} {ε : E → E'}
    (hA : 𝔓.A = 𝔓₁.A ∪ B) (hd : 𝔇.IsDiscs U 𝔓.A) (hne : ∀ e ∈ B, e ∉ 𝔓₁.A) (h₁ : ∀ e ∈ 𝔓₁.A, 𝔓.σ e = 𝔓₁.σ e ∧ 𝔓.c e = 𝔓₁.c e)
    (hB : ∀ e ∈ B, ε e ∈ 𝔓₂.A ∧ 𝔓.σ e ∈ B ∧ ε (𝔓.σ e) = 𝔓₂.σ (ε e) ∧ 𝔓.c e = 𝔓₂.c (ε e)) (hinj : InjOn ε B) (hsurj : ∀ e' ∈ 𝔓₂.A, ∃ e ∈ B, ε e = e')
    (hD : ∀ e ∈ B, ∀ p ∈ 𝔇.D e, π p ∈ 𝔇₂.D (ε e) ∧ 𝔇₂.h (ε e) (π p) = 𝔇.h e p) : IsEndGluing r U 𝔇 𝔓 (Θ₂ ∘ π) R := by
  have m1 : ∀ e ∈ 𝔓₁.A, e ∈ 𝔓.A := fun e he => hA ▸ Or.inl he
  have m2 : ∀ e ∈ B, e ∈ 𝔓.A := fun e he => hA ▸ Or.inr he
  have hU : ∀ e ∈ B, ∀ p ∈ 𝔇.D e, p ∈ 𝔓₁.dom 𝔇 r U := fun e he p hp => ⟨hd.sub e (m2 e he) hp, fun e' he' _ hp' => absurd (hd.disj e (m2 e he) e' (m1 e' he') p hp hp' ▸ he') (hne e he)⟩
  -- the preimage of a disc
  have back : ∀ e ∈ B, ∀ p ∈ 𝔓₁.dom 𝔇 r U, π p ∈ 𝔇₂.D (ε e) → p ∈ 𝔇.D e := fun e he p hp hpe => by
    obtain ⟨q, hq, h1⟩ := hd.onto e (m2 e he) (𝔇₂.h (ε e) (π p)) (H.discs.lt _ (hB e he).1 _ hpe)
    obtain ⟨h2, h3⟩ := hD e he q hq
    have h4 : π p = π q := H.discs.inj _ (hB e he).1 hpe h2 (by rw [h3, h1])
    rcases (K.eq_iff p hp q (hU e he q hq)).1 h4 with rfl | ⟨e', he', h5⟩
    · exact hq
    · exact absurd (hd.disj e (m2 e he) _ (m1 _ (K.pairs.mem _ he')) q hq h5.2.2.1.1 ▸ K.pairs.mem _ he') (hne e he)
  have hdom : ∀ p, p ∈ 𝔓.dom 𝔇 r U ↔ p ∈ 𝔓₁.dom 𝔇 r U ∧ π p ∈ 𝔓₂.dom 𝔇₂ r U' := fun p => by
    constructor
    · intro hp
      have h1 : p ∈ 𝔓₁.dom 𝔇 r U := ⟨hp.1, fun e he hc hpe => by rw [← (h₁ e he).2] at hc ⊢; exact hp.2 e (m1 e he) hc hpe⟩
      refine ⟨h1, (K.onto _).2 ⟨p, h1, rfl⟩, fun e' he' hc hpe => ?_⟩
      obtain ⟨e, he, rfl⟩ := hsurj e' he'
      have h2 := back e he p h1 hpe
      rw [(hD e he p h2).2, ← (hB e he).2.2.2]
      exact hp.2 e (m2 e he) (by rw [(hB e he).2.2.2]; exact hc) h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1.1, fun e he hc hpe => ?_⟩
      rw [hA] at he
      rcases he with he | he
      · rw [(h₁ e he).2] at hc ⊢; exact h1.2 e he hc hpe
      · obtain ⟨h3, h4⟩ := hD e he p hpe
        rw [(hB e he).2.2.2] at hc ⊢
        rw [← h4]; exact h2.2 _ (hB e he).1 hc h3
  have hP : 𝔓.IsPairing r := by
    refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩ <;> rw [hA] at he <;> rcases he with he | he
    · rw [(h₁ e he).1]; exact m1 _ (K.pairs.mem e he)
    · exact m2 _ (hB e he).2.1
    · rw [(h₁ e he).1, (h₁ _ (K.pairs.mem e he)).1]; exact K.pairs.invol e he
    · refine hinj (hB _ (hB e he).2.1).2.1 he ?_
      rw [(hB _ (hB e he).2.1).2.2.1, (hB e he).2.2.1]; exact H.pairs.invol _ (hB e he).1
    · rw [(h₁ e he).1]; exact K.pairs.ne e he
    · intro h
      have h1 := (hB e he).2.2.1
      rw [h] at h1
      exact H.pairs.ne _ (hB e he).1 h1.symm
    · rw [(h₁ e he).1, (h₁ _ (K.pairs.mem e he)).2, (h₁ e he).2]; exact K.pairs.c_σ e he
    · rw [(hB _ (hB e he).2.1).2.2.2, (hB e he).2.2.1, (hB e he).2.2.2]; exact H.pairs.c_σ _ (hB e he).1
    · rw [(h₁ e he).2]; exact K.pairs.c_lt e he
    · rw [(hB e he).2.2.2]; exact H.pairs.c_lt _ (hB e he).1
  refine ⟨hd, hP, fun t => ?_, fun p hp q hq => ?_⟩
  · rw [H.onto]
    constructor
    · rintro ⟨ζ, h1, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (K.onto ζ).1 h1.1
      exact ⟨p, (hdom p).2 ⟨hp, h1⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨π p, ((hdom p).1 hp).2, rfl⟩
  · obtain ⟨p1, p2⟩ := (hdom p).1 hp
    obtain ⟨q1, q2⟩ := (hdom q).1 hq
    rw [comp_apply, comp_apply, H.eq_iff _ p2 _ q2, K.eq_iff p p1 q q1, or_assoc]
    refine or_congr_right ?_
    constructor
    · rintro (⟨e, he, a1, a2, a3, a4⟩ | ⟨e', he', a1, a2, a3, a4⟩)
      · refine ⟨e, m1 e he, by rw [(h₁ e he).2]; exact a1, a2, by rw [(h₁ e he).1]; exact a3, by rw [(h₁ e he).1, (h₁ e he).2]; exact a4⟩
      · obtain ⟨e, he, rfl⟩ := hsurj e' he'
        obtain ⟨-, b2, b3, b4⟩ := hB e he
        rw [← b3] at a3 a4
        have c1 := back e he p p1 a2.1
        have c2 := back _ b2 q q1 a3.1
        rw [(hD e he p c1).2] at a2 a4
        rw [(hD _ b2 q c2).2] at a3 a4
        exact ⟨e, m2 e he, by rw [b4]; exact a1, ⟨c1, a2.2⟩, ⟨c2, a3.2⟩, by rw [b4]; exact a4⟩
    · rintro ⟨e, he, a1, a2, a3, a4⟩
      rw [hA] at he
      rcases he with he | he
      · rw [(h₁ e he).1] at a3 a4
        rw [(h₁ e he).2] at a1 a4
        exact Or.inl ⟨e, he, a1, a2, a3, a4⟩
      · obtain ⟨b1, b2, b3, b4⟩ := hB e he
        obtain ⟨c1, c2⟩ := hD e he p a2.1
        obtain ⟨d1, d2⟩ := hD _ b2 q a3.1
        rw [b4] at a1 a4
        rw [b3] at d1 d2
        refine Or.inr ⟨ε e, b1, a1, ⟨c1, by rw [c2]; exact a2.2⟩, ⟨d1, by rw [d2]; exact a3.2⟩, by rw [c2, d2]; exact a4⟩

end IsEndGluing

/-! ## Families of gluings -/

section Sigma

variable {C : Type} {K : C → Type} {M : ∀ c, K c → Type} {Y : C → Type}

/-- The inclusion of the pieces with the first index `c`. -/
def idxMk (c : C) (q : Σ b, M c b) : Σ i : (Σ c, K c), M i.1 i.2 := ⟨⟨c, q.1⟩, q.2⟩

theorem idxMk_injective (c : C) : Injective (idxMk (M := M) c) := by
  rintro ⟨b, y⟩ ⟨b', y'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq (Sigma.mk.inj h1).2
  exact congrArg _ (eq_of_heq h2)

/-- **A family of gluings is one gluing** of the disjoint unions. -/
theorem IsEndGluing.sigma {r : ℝ} {𝔇c : ∀ c, EndDiscs (Σ b, M c b) (Σ b, M c b)} {𝔓c : ∀ c, EndPairs (Σ b, M c b)} {Θc : ∀ c, (Σ b, M c b) → Y c} (H : ∀ c, IsEndGluing r univ (𝔇c c) (𝔓c c) (Θc c) univ)
    {𝔇 : EndDiscs (Σ i : (Σ c, K c), M i.1 i.2) (Σ i : (Σ c, K c), M i.1 i.2)} {𝔓 : EndPairs (Σ i : (Σ c, K c), M i.1 i.2)} (hA : ∀ c e, idxMk c e ∈ 𝔓.A ↔ e ∈ (𝔓c c).A) (hσ : ∀ c, ∀ e ∈ (𝔓c c).A, 𝔓.σ (idxMk c e) = idxMk c ((𝔓c c).σ e))
    (hc : ∀ c, ∀ e ∈ (𝔓c c).A, 𝔓.c (idxMk c e) = (𝔓c c).c e) (hD : ∀ c, ∀ e ∈ (𝔓c c).A, 𝔇.D (idxMk c e) = idxMk c '' (𝔇c c).D e) (hh : ∀ c, ∀ e ∈ (𝔓c c).A, ∀ p, 𝔇.h (idxMk c e) (idxMk c p) = (𝔇c c).h e p) :
    IsEndGluing r univ 𝔇 𝔓 (fun p => (⟨p.1.1, Θc p.1.1 ⟨p.1.2, p.2⟩⟩ : Σ c, Y c)) univ := by
  have hdom : ∀ c p, idxMk c p ∈ 𝔓.dom 𝔇 r univ ↔ p ∈ (𝔓c c).dom (𝔇c c) r univ := fun c p => by
    constructor
    · refine fun hp => ⟨mem_univ _, fun e he hce hpe => ?_⟩
      have := hp.2 (idxMk c e) ((hA c e).2 he) (by rw [hc c e he]; exact hce) (by rw [hD c e he]; exact ⟨p, hpe, rfl⟩)
      rwa [hc c e he, hh c e he] at this
    · rintro hp
      refine ⟨mem_univ _, ?_⟩
      rintro ⟨⟨c', b⟩, y⟩ he hce hpe
      replace he := (hA c' ⟨b, y⟩).1 he
      change 𝔓.c (idxMk c' ⟨b, y⟩) ≠ 0 at hce
      change idxMk c p ∈ 𝔇.D (idxMk c' ⟨b, y⟩) at hpe
      change ‖𝔓.c (idxMk c' ⟨b, y⟩)‖ < r * ‖𝔇.h (idxMk c' ⟨b, y⟩) (idxMk c p)‖
      rw [hD c' _ he] at hpe
      obtain ⟨q, hq, h1⟩ := hpe
      obtain rfl : c' = c := congrArg (fun p : Σ i : (Σ c, K c), M i.1 i.2 => p.1.1) h1
      obtain rfl := idxMk_injective _ h1
      rw [hc c' _ he] at hce ⊢
      rw [hh c' _ he]
      exact hp.2 _ he hce hq
  have ends : ∀ e ∈ 𝔓.A, ∃ c, ∃ e' ∈ (𝔓c c).A, idxMk c e' = e := fun e he => ⟨e.1.1, ⟨e.1.2, e.2⟩, (hA _ _).1 he, rfl⟩
  refine ⟨⟨fun _ _ => subset_univ _, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun t => ⟨fun _ => ?_, fun _ => mem_univ _⟩, ?_⟩
  · intro e he p hp
    obtain ⟨c, e, he₁, rfl⟩ := ends e he
    replace he := he₁
    rw [hD c e he] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    rw [hh c e he]; exact (H c).discs.lt e he p hp
  · intro e he z hz
    obtain ⟨c, e, he₁, rfl⟩ := ends e he
    replace he := he₁
    obtain ⟨p, hp, h⟩ := (H c).discs.onto e he z hz
    exact ⟨idxMk c p, by rw [hD c e he]; exact ⟨p, hp, rfl⟩, by rw [hh c e he, h]⟩
  · intro e he p hp q hq h
    obtain ⟨c, e, he₁, rfl⟩ := ends e he
    replace he := he₁
    rw [hD c e he] at hp hq
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨q, hq, rfl⟩ := hq
    rw [hh c e he, hh c e he] at h
    rw [(H c).discs.inj e he hp hq h]
  · intro e he e' he' p hp hp'
    obtain ⟨c, e, he₁, rfl⟩ := ends e he
    replace he := he₁
    obtain ⟨c', e', he₂, rfl⟩ := ends e' he'
    replace he' := he₂
    rw [hD c e he] at hp
    rw [hD c' e' he'] at hp'
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨q, hq, h1⟩ := hp'
    obtain rfl : c' = c := congrArg (fun p : Σ i : (Σ c, K c), M i.1 i.2 => p.1.1) h1
    obtain rfl := idxMk_injective _ h1
    rw [(H c').discs.disj e he e' he' _ hp hq]
  · intro e he
    obtain ⟨c, e, he₁, rfl⟩ := ends e he
    replace he := he₁
    rw [hσ c e he]; exact (hA c _).2 ((H c).pairs.mem e he)
  · intro e he
    obtain ⟨c, e, he₁, rfl⟩ := ends e he
    replace he := he₁
    rw [hσ c e he, hσ c _ ((H c).pairs.mem e he), (H c).pairs.invol e he]
  · intro e he
    obtain ⟨c, e, he₁, rfl⟩ := ends e he
    replace he := he₁
    rw [hσ c e he]; exact fun h => (H c).pairs.ne e he (idxMk_injective _ h)
  · intro e he
    obtain ⟨c, e, he₁, rfl⟩ := ends e he
    replace he := he₁
    rw [hσ c e he, hc c _ ((H c).pairs.mem e he), hc c e he, (H c).pairs.c_σ e he]
  · intro e he
    obtain ⟨c, e, he₁, rfl⟩ := ends e he
    replace he := he₁
    rw [hc c e he]; exact (H c).pairs.c_lt e he
  · obtain ⟨c, t⟩ := t
    obtain ⟨p, hp, rfl⟩ := ((H c).onto t).1 (mem_univ _)
    exact ⟨idxMk c p, (hdom c p).2 hp, rfl⟩
  · rintro ⟨⟨c, b⟩, y⟩ hp ⟨⟨c', b'⟩, y'⟩ hq
    replace hp := (hdom c ⟨b, y⟩).1 hp
    replace hq := (hdom c' ⟨b', y'⟩).1 hq
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj h
      change c = c' at h1
      subst h1
      rcases ((H c).eq_iff _ hp _ hq).1 (eq_of_heq h2) with h | ⟨e, he, a1, a2, a3, a4⟩
      · exact Or.inl (congrArg (idxMk c) h)
      · refine Or.inr ⟨idxMk c e, (hA c e).2 he, by rw [hc c e he]; exact a1, ?_, ?_, ?_⟩
        · change idxMk c ⟨b, y⟩ ∈ _ ∧ ‖𝔇.h _ (idxMk c ⟨b, y⟩)‖ < r
          rw [hD c e he, hh c e he]; exact ⟨⟨_, a2.1, rfl⟩, a2.2⟩
        · change idxMk c ⟨b', y'⟩ ∈ _ ∧ ‖𝔇.h _ (idxMk c ⟨b', y'⟩)‖ < r
          rw [hσ c e he, hD c _ ((H c).pairs.mem e he), hh c _ ((H c).pairs.mem e he)]; exact ⟨⟨_, a3.1, rfl⟩, a3.2⟩
        · change 𝔇.h _ (idxMk c ⟨b, y⟩) * 𝔇.h _ (idxMk c ⟨b', y'⟩) = _
          rw [hσ c e he, hh c e he, hh c _ ((H c).pairs.mem e he), hc c e he]; exact a4
    · rintro (h | ⟨e, he, a1, a2, a3, a4⟩)
      · rw [h]
      · obtain ⟨d, e, he₁, rfl⟩ := ends e he
        replace he := he₁
        change 𝔇.h _ (idxMk c ⟨b, y⟩) * 𝔇.h _ (idxMk c' ⟨b', y'⟩) = _ at a4
        change idxMk c ⟨b, y⟩ ∈ _ ∧ ‖𝔇.h _ (idxMk c ⟨b, y⟩)‖ < r at a2
        change idxMk c' ⟨b', y'⟩ ∈ _ ∧ ‖𝔇.h _ (idxMk c' ⟨b', y'⟩)‖ < r at a3
        have hs := (H d).pairs.mem e he
        rw [hσ d e he] at a3 a4
        rw [hD d e he] at a2
        rw [hD d _ hs] at a3
        obtain ⟨⟨p, hp', h1⟩, a2⟩ := a2
        obtain ⟨⟨q, hq', h2⟩, a3⟩ := a3
        obtain rfl : d = c := congrArg (fun p : Σ i : (Σ c, K c), M i.1 i.2 => p.1.1) h1
        obtain rfl : d = c' := congrArg (fun p : Σ i : (Σ c, K c), M i.1 i.2 => p.1.1) h2
        obtain rfl := idxMk_injective _ h1
        obtain rfl := idxMk_injective _ h2
        rw [hh d e he] at a2 a4
        rw [hh d _ hs] at a3 a4
        rw [hc d e he] at a1 a4
        exact congrArg (Sigma.mk d) (((H d).eq_iff _ hp _ hq).2 (Or.inr ⟨e, he, a1, ⟨hp', a2⟩, ⟨hq', a3⟩, a4⟩))

end Sigma

end SFT

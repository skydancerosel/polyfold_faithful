import SFT.Perturbation.PieceLimitsDomain
import SFT.Perturbation.PieceLimitsFree
import SFT.Perturbation.EndGluingNested

/-!
# Comparison of gluings of a part of a surface, with different discs

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 13.

* `IsEndGluing.restrict`: the restriction of a gluing to a part `U` which is a union of discs and other points and is closed under the pairing.
* **`IsEndGluing.exists_embedding`**: let `Θ` be a gluing of `S` onto `R ⊆ T`, `Θ'` a gluing of `S'` onto `T'`, and `ι : S' → S` a bijection onto such a part. If the coordinates at corresponding ends agree up to factors `κ_x`, and the constants up to the factors `κ_x κ_{σ x}`, then `T'` is embedded in `T`,
  by a map which carries `Θ'(p)` to `Θ(ι p)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function

noncomputable section

namespace SFT

variable {S S' T T' E E' : Type}

namespace IsEndGluing

variable {r s : ℝ} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T}

/-- **The restriction of a gluing** to a part `U` of the surface. The ends which are kept are those in `A`: their discs lie in `U`, and the discs at the other ends do not meet `U`. -/
theorem restrict (H : IsEndGluing r univ 𝔇 𝔓 Θ R) {U : Set S} {A : Set E} (hA : A ⊆ 𝔓.A) (hσ : ∀ e ∈ A, 𝔓.σ e ∈ A) (h1 : ∀ e ∈ A, 𝔇.D e ⊆ U) (h2 : ∀ e ∈ 𝔓.A, e ∉ A → Disjoint (𝔇.D e) U) :
    IsEndGluing r U 𝔇 ⟨A, 𝔓.σ, 𝔓.c⟩ Θ (Θ '' (𝔓.dom 𝔇 r univ ∩ U)) ∧ (⟨A, 𝔓.σ, 𝔓.c⟩ : EndPairs E).dom 𝔇 r U = 𝔓.dom 𝔇 r univ ∩ U := by
  have hd : (⟨A, 𝔓.σ, 𝔓.c⟩ : EndPairs E).dom 𝔇 r U = 𝔓.dom 𝔇 r univ ∩ U := by
    ext p
    refine ⟨fun h => ⟨⟨mem_univ _, fun e he hc hp => ?_⟩, h.1⟩, fun h => ⟨h.2, fun e he hc hp => h.1.2 e (hA he) hc hp⟩⟩
    by_cases h3 : e ∈ A
    · exact h.2 e h3 hc hp
    · exact absurd h.1 (disjoint_left.1 (h2 e he h3) hp)
  refine ⟨⟨⟨h1, fun e he => H.discs.lt e (hA he), fun e he => H.discs.onto e (hA he), fun e he => H.discs.inj e (hA he), fun e he e' he' => H.discs.disj e (hA he) e' (hA he')⟩,
    ⟨hσ, fun e he => H.pairs.invol e (hA he), fun e he => H.pairs.ne e (hA he), fun e he => H.pairs.c_σ e (hA he), fun e he => H.pairs.c_lt e (hA he)⟩, fun t => ?_, fun p hp q hq => ?_⟩, hd⟩
  · rw [hd]; rfl
  · rw [hd] at hp hq
    refine (H.eq_iff p hp.1 q hq.1).trans (or_congr Iff.rfl ⟨?_, fun ⟨e, he, h⟩ => ⟨e, hA he, h⟩⟩)
    rintro ⟨e, he, h⟩
    refine ⟨e, ?_, h⟩
    by_contra h3
    exact disjoint_left.1 (h2 e he h3) h.2.1.1 hp.2

/-- **The comparison of two gluings.** See the header; `ε` maps the ends of the second gluing to those of the first which are kept, `s` is a radius which is small compared to both radii. -/
theorem exists_embedding (H : IsEndGluing r univ 𝔇 𝔓 Θ R) (hr1 : r ≤ 1) {ι : S' → S} (hι : Injective ι) {r' : ℝ} (hr' : r' ≤ 1) {𝔇' : EndDiscs S' E'} {𝔓' : EndPairs E'} {Θ' : S' → T'} (H' : IsEndGluing r' univ 𝔇' 𝔓' Θ' univ) {ε : E' → E} (hε : InjOn ε 𝔓'.A)
    (hA : ∀ e' ∈ 𝔓'.A, ε e' ∈ 𝔓.A) (hσ : ∀ e' ∈ 𝔓'.A, 𝔓.σ (ε e') = ε (𝔓'.σ e')) (h1 : ∀ e' ∈ 𝔓'.A, 𝔇.D (ε e') ⊆ range ι) (h2 : ∀ e ∈ 𝔓.A, e ∉ ε '' 𝔓'.A → Disjoint (𝔇.D e) (range ι))
    {κ : E' → ℂ} (hκ : ∀ e', κ e' ≠ 0) (hs : 0 < s) (hsr : s ≤ r') (hsκ : ∀ e' ∈ 𝔓'.A, s * ‖κ e'‖ ≤ r) (hc : ∀ e' ∈ 𝔓'.A, 𝔓.c (ε e') = 𝔓'.c e' * (κ e' * κ (𝔓'.σ e'))) (hcs : ∀ e' ∈ 𝔓'.A, ‖𝔓'.c e'‖ < s ^ 2)
    (h₁ : ∀ e' ∈ 𝔓'.A, ∀ p ∈ 𝔇'.D e', ‖κ e' * 𝔇'.h e' p‖ < 1 → ι p ∈ 𝔇.D (ε e') ∧ 𝔇.h (ε e') (ι p) = κ e' * 𝔇'.h e' p)
    (h₂ : ∀ e' ∈ 𝔓'.A, ∀ p, ι p ∈ 𝔇.D (ε e') → ‖𝔇.h (ε e') (ι p)‖ < ‖κ e'‖ → p ∈ 𝔇'.D e' ∧ 𝔇.h (ε e') (ι p) = κ e' * 𝔇'.h e' p) :
    (∀ p ∈ 𝔓'.dom 𝔇' s univ, ι p ∈ 𝔓.dom 𝔇 r univ) ∧
    ∃ f : T' → T, Injective f ∧ range f = Θ '' (𝔓.dom 𝔇 r univ ∩ range ι) ∧ ∀ p ∈ 𝔓'.dom 𝔇' s univ, f (Θ' p) = Θ (ι p) := by
  have hm := H'.pairs.mem
  have hκ' : ∀ e', κ e' * κ (𝔓'.σ e') ≠ 0 := fun e' => mul_ne_zero (hκ e') (hκ _)
  obtain ⟨H₁, hd⟩ := H.restrict (U := range ι) (A := ε '' 𝔓'.A) (by rintro _ ⟨e', he, rfl⟩; exact hA e' he) (by rintro _ ⟨e', he, rfl⟩; exact ⟨_, hm e' he, (hσ e' he).symm⟩)
    (by rintro _ ⟨e', he, rfl⟩; exact h1 e' he) h2
  -- the first gluing read on `S'`
  let 𝔇₁ : EndDiscs S' E' := ⟨fun e' => ι ⁻¹' 𝔇.D (ε e'), fun e' p => 𝔇.h (ε e') (ι p)⟩
  let 𝔓₁ : EndPairs E' := ⟨𝔓'.A, 𝔓'.σ, fun e' => 𝔓'.c e' * (κ e' * κ (𝔓'.σ e'))⟩
  have H₂ : IsEndGluing r univ 𝔇₁ 𝔓₁ (fun p => Θ (ι p)) (Θ '' (𝔓.dom 𝔇 r univ ∩ range ι)) :=
    H₁.pullback hι rfl ε hε (fun e => Iff.rfl) hm hσ hc (fun _ _ _ => Iff.rfl) fun _ _ _ _ => rfl
  have hsc : 𝔓₁.scale κ = 𝔓' := by
    have : (fun e => 𝔓'.c e * (κ e * κ (𝔓'.σ e)) / (κ e * κ (𝔓'.σ e))) = 𝔓'.c := funext fun e => mul_div_cancel_right₀ _ (hκ' e)
    change (⟨𝔓'.A, 𝔓'.σ, fun e => 𝔓'.c e * (κ e * κ (𝔓'.σ e)) / (κ e * κ (𝔓'.σ e))⟩ : EndPairs E') = 𝔓'
    rw [this]
  have hcc : ∀ e ∈ 𝔓₁.A, ‖𝔓₁.c e‖ < s ^ 2 * ‖κ e‖ * ‖κ (𝔓₁.σ e)‖ := fun e he => by
    change ‖𝔓'.c e * (κ e * κ (𝔓'.σ e))‖ < s ^ 2 * ‖κ e‖ * ‖κ (𝔓'.σ e)‖
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_lt_mul_of_pos_right (hcs e he) (mul_pos (norm_pos_iff.2 (hκ _)) (norm_pos_iff.2 (hκ _)))
  have H₃ := H₂.rescale (𝔇 := 𝔇') hr1 H'.discs hs (hsr.trans hr') (fun e _ => hκ e) hsκ (fun e he p hp h => h₁ e he p hp h) (fun e he p hp h => h₂ e he p hp h) hcc
  have hdom := H₂.rescale_dom (𝔇 := 𝔇') hs (hsr.trans hr') (fun e _ => hκ e) hsκ (fun e he p hp h => h₂ e he p hp h) hcc
  rw [hsc] at H₃ hdom
  refine ⟨fun p hp => ⟨mem_univ _, fun e he hce hpe => ?_⟩, (H'.shrink hr' hs hsr hcs).exists_injective H₃⟩
  by_cases h3 : e ∈ ε '' 𝔓'.A
  · obtain ⟨e', he', rfl⟩ := h3
    have := (hdom hp).2 e' he' (by change 𝔓'.c e' * _ ≠ 0; rwa [← hc e' he']) hpe
    rw [hc e' he']; exact this
  · exact absurd (mem_range_self p) (disjoint_left.1 (h2 e he h3) hpe)

end IsEndGluing

end SFT

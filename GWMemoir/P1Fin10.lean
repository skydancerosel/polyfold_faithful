import GWMemoir.P1BunR16
import GWMemoir.P1Fin9
import GWMemoir.P1UnA8

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` from the orientation over the glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9).

Of the four properties of small families in `GWMemoir.P1Fin8` three are proved: the transitions
between the charts (A) `p1nc1_small_NC`, (B) `p1nc1_small_CC10`, and the bundle transitions
(C) `p1brc_small_halvesC`.  What is left is (D) `P1fbOri`, the orientation over the glued points of
the nodal charts.

* `p1fc_exists_transitions`: with no hypotheses, below all sizes there is a covering family of
  charts with all its transitions and with complex linear bundle transitions, that is, a model
  `P1fbModel` of the strong polyfold bundle `W → Z`;
* `p1fc_model_solutions`: the space `Z` of every model contains every solution, up to isomorphism
  (`GWMemoir.P1Sol10`, with the uniformization theorem in genus `0`, `GWMemoir.P1UnA8`);
* `memoir_theorem_1_12_p1_main9`: `memoir_theorem_1_12_p1_main8` from (D) alone;
* **`p1fc_invariant_eq_one`**: the plain form with the value `1` from (D) alone, together with the
  statement on the solutions.
-/

set_option maxSynthPendingDepth 3

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-- **The strong polyfold bundle `W → Z` with complex linear transitions exists**, with charts
below all sizes; no hypotheses. -/
theorem p1fc_exists_transitions (ρ : P1faSize) : ∃ M : P1fbModel, P1faFit ρ M.F := by
  obtain ⟨F, hF, h1, h2, h3⟩ := (p1fa_small_near.and
    ((p1fb_small_in p1nc1_small_NC p1nc1_small_CC10).and
      (p1fb_small_trans p1brc_small_halvesC))).exists_fit ρ
  obtain ⟨T, hTr, hJ⟩ := h3 h2
  exact ⟨⟨F, h1, h2, T, hTr, hJ⟩, hF⟩

/-- **The space `Z` of a model contains every solution**: a holomorphic stable map of arithmetic
genus `0` with three marked points and class `[ℙ¹]` is isomorphic to an object of `Z`. -/
theorem p1fc_model_solutions (M : P1fbModel) (α : StableMap omS2 3 3 M.F.D.d) (hα : P1soSol α) :
    ∃ β : (p1g2Cat M.F.D).Obj, Nonempty (α.Iso β.1) :=
  p1so_mem_of_unif p1ua_unif M.F M.near hα

/-- **`memoir_theorem_1_12_p1_main8` from the orientation over the glued points alone.** -/
theorem memoir_theorem_1_12_p1_main9 (hO : P1faSmall P1fbOri) (ρ : P1faSize) :
    ∃ F : P1FinFam, P1faFit ρ F ∧ ∃ H : P1fbIn F, (∃ T, P1fbSpec H T ∧ P1fbCx H T) ∧
      ∀ (T : P1fbCoc H) (hTr : P1fbSpec H T), P1fbCx H T →
        ∀ (k' : ℕ) (δ' : ℝ) (τD : P1DiscData), P1fbConcl H T hTr k' δ' τD :=
  memoir_theorem_1_12_p1_main8 p1nc1_small_NC p1nc1_small_CC10 p1brc_small_halvesC hO ρ

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the value `1`** (p. 9), from the orientation
over the glued points alone.  There is a strong polyfold bundle `W → Z`, `∂Z = ∅`, with the
Cauchy–Riemann section `∂̄_J` naturally oriented, of index `6` and with compact solution set, such
that for every control pair admissible perturbations exist and all of them give
`∫ ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = 1`; and `Z` contains every solution, up to isomorphism. -/
theorem p1fc_invariant_eq_one (hO : P1faSmall P1fbOri) :
    ∃ (M : P1fbModel) (h : M.Oriented),
      (M.Z.boundary = ∅ ∧ M.dbar.1.HasCompactSolutionSet ∧ Index_4_6 (M.orient h) 6 ∧
      (∃ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U) ∧
      ∀ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U →
        (∃ P, M.Admissible h n U P) ∧ ∀ P, M.Admissible h n U P → ∀ D : P1DiscData,
          P.integral (ScMap.pullback M.ev 6 (p1Tau D)) = 1) ∧
      ∀ α : StableMap omS2 3 3 M.F.D.d, P1soSol α →
        ∃ β : (p1g2Cat M.F.D).Obj, Nonempty (α.Iso β.1) := by
  obtain ⟨M, h, H⟩ :=
    p1fb_invariant_eq_one p1nc1_small_NC p1nc1_small_CC10 p1brc_small_halvesC hO
  exact ⟨M, h, H, p1fc_model_solutions M⟩

end GWMemoir

import GWMemoir.P1Fin10
import GWMemoir.P1OrjL9

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the value `1`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); 2021
book, Definition 16.6.3 and Theorem 16.6.6 (pp. 736–739).

The statements of `GWMemoir.P1Fin8`–`GWMemoir.P1Fin10` with all four properties of small families
proved: the transitions between the charts `p1nc1_small_NC`, `p1nc1_small_CC10`, the bundle
transitions `p1brc_small_halvesC`, and the orientation over the glued points `p1oll_ori`.  There
are no hypotheses.

* `p1fd_exists_model`: below all sizes there is a model `P1fbModel` of the strong polyfold bundle
  `W → Z` for which `∂̄_J` has the natural orientation;
* **`memoir_theorem_1_12_p1`**: Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, with the value `1`;
* `memoir_theorem_1_12_p1_all`: the same for all complex linear bundle transitions, all fibre
  classes `(k', δ')` and all disc data over a family with charts below given sizes.
-/

set_option maxSynthPendingDepth 3

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-- **A model of `W → Z` with the natural orientation of `∂̄_J` exists**, with charts below all
sizes. -/
theorem p1fd_exists_model (ρ : P1faSize) : ∃ M : P1fbModel, P1faFit ρ M.F ∧ M.Oriented :=
  p1fb_exists_model p1nc1_small_NC p1nc1_small_CC10 p1brc_small_halvesC p1oll_ori ρ

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, with the value
`Ψ^{ℙ¹}_{[ℙ¹],0,3}(α₁, α₂, α₃) = 1`** (p. 9).

There is a strong polyfold bundle `W → Z` over stable maps with `∂Z = ∅`.  The Cauchy–Riemann
section `∂̄_J` is naturally oriented, of index `6`, with compact solution set.  Control pairs exist;
for every control pair `(n, U)` admissible perturbations `λ` exist, and for all of them and all
smooth `2`-forms `α₁, α₂, α₃` of integral `1`, supported in disjoint closed discs of a common radius
in the stereographic chart (`P1DiscData`), `∫_{S(∂̄_J, λ)} ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = 1`.  Every holomorphic stable map of arithmetic genus
`0` with three marked points and class `[ℙ¹]` is isomorphic to an object of `Z`.

Readings.  `Z` consists of the stable maps in the images of finitely many charts, not of all stable
maps of the class.  The integral of `αᵢ` is that of its coefficient in the chart, for the complex
orientation of `S²` (`GWMemoir.P1OrSign`).  "Naturally oriented" is `P1fbModel.Oriented`: continuous,
invariant under the morphisms, and complex at the maps `(p, 0)` of the smooth chart.  `J` is the
standard structure, and one weight sequence is used; independence of these choices is not part of
the statement.  `p1fb_model_value` gives the same conclusion on every model with such an
orientation. -/
theorem memoir_theorem_1_12_p1 :
    ∃ (M : P1fbModel) (h : M.Oriented),
      (M.Z.boundary = ∅ ∧ M.dbar.1.HasCompactSolutionSet ∧ Index_4_6 (M.orient h) 6 ∧
      (∃ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U) ∧
      ∀ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U →
        (∃ P, M.Admissible h n U P) ∧ ∀ P, M.Admissible h n U P → ∀ D : P1DiscData,
          P.integral (ScMap.pullback M.ev 6 (p1Tau D)) = 1) ∧
      ∀ α : StableMap omS2 3 3 M.F.D.d, P1soSol α →
        ∃ β : (p1g2Cat M.F.D).Obj, Nonempty (α.Iso β.1) :=
  p1fc_invariant_eq_one p1oll_ori

/-- **The same for all complex linear bundle transitions `T`, all fibre classes `(k', δ')` and all
disc data `τD`**, over a family of charts below the sizes `ρ`. -/
theorem memoir_theorem_1_12_p1_all (ρ : P1faSize) :
    ∃ F : P1FinFam, P1faFit ρ F ∧ ∃ H : P1fbIn F, (∃ T, P1fbSpec H T ∧ P1fbCx H T) ∧
      ∀ (T : P1fbCoc H) (hTr : P1fbSpec H T), P1fbCx H T →
        ∀ (k' : ℕ) (δ' : ℝ) (τD : P1DiscData), P1fbConcl H T hTr k' δ' τD :=
  memoir_theorem_1_12_p1_main9 p1oll_ori ρ

end GWMemoir

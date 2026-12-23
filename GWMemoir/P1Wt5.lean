import GWMemoir.P1Wt4

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.5 (p. 4),
Theorem 1.7 (p. 5: for every strictly increasing sequence `0 < δ₀ < δ₁ < … < 2π` the space of stable
maps has a polyfold structure) and Theorem 1.12 (p. 9).

* **`p1wt_exists_model`**: for every strictly increasing `δ : ℕ → ℝ` with `0 < δ 0` and `δ m < 2π`,
  and all sizes `ρ`, there is a model `M : P1fbModel` of the strong polyfold bundle `W → Z` whose
  charts have the weights `δ`, with the natural orientation of `∂̄_J`;
* `p1wt_exists_model_and`: the same with a given small property of the family of charts;
* **`memoir_theorem_1_12_p1_weights`**: Theorem 1.12 with the value `1` for every such sequence `δ`;
* `p1wt_value_indep`: for two such sequences the invariants agree, on all oriented models;
* `memoir_theorem_1_12_p1_weights_all`: the form with all complex linear bundle transitions, all
  fibre classes `(k', δ')` and all disc data over a family with the weights `δ`.
-/

set_option maxSynthPendingDepth 3

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1fd_exists_model GWMemoir.P1faFit.left GWMemoir.P1faFit.right

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.memoir_theorem_1_12_p1_all

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **A model of `W → Z` with the weights `δ` and the natural orientation of `∂̄_J` exists**, with
charts below all sizes. -/
theorem p1wt_exists_model (ρ : P1faSize) :
    ∃ M : P1fbModel, P1wtFit δ hδ ρ M.F ∧ M.Oriented :=
  p1wtT.p1fd_exists_model δ hδ ρ

/-- The same with a small property of the family of charts. -/
theorem p1wt_exists_model_and {P : P1FinFam → Prop} (hP : P1wtSmall δ hδ P) (ρ : P1faSize) :
    ∃ M : P1fbModel, P1wtFit δ hδ ρ M.F ∧ M.Oriented ∧ P M.F := by
  obtain ⟨ρ', hρ'⟩ := hP
  obtain ⟨M, hM, h⟩ := p1wt_exists_model δ hδ (ρ.inf ρ')
  exact ⟨M, p1wtT.P1faFit.left δ hδ hM, h, hρ' M.F (p1wtT.P1faFit.right δ hδ hM)⟩

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the value `1`, for every sequence of
weights** (p. 9, with the weights of Theorem 1.7, p. 5).

For every strictly increasing sequence `δ` with `0 < δ 0` and `δ m < 2π` for all `m` there is a
strong polyfold bundle `W → Z` over stable maps of class `(3, δ 0)`, all of whose nodal charts
(at `D₁₂₃`, at one node, at two nodes) have the weights `δ`, with `∂Z = ∅`.  The Cauchy–Riemann
section `∂̄_J` is naturally oriented, of index `6`, with compact solution set.  Control pairs exist;
for every control pair admissible perturbations exist, and for all of them and all disc data
`∫_{S(∂̄_J, λ)} ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = 1`.  Every holomorphic stable map of arithmetic
genus `0` with three marked points and class `[ℙ¹]` is isomorphic to an object of `Z`.
The sphere of the smooth chart has no nodes, so no weight enters there.  The other readings are those of
`GWMemoir.memoir_theorem_1_12_p1`. -/
theorem memoir_theorem_1_12_p1_weights (δ : ℕ → ℝ) (hδ0 : 0 < δ 0) (hmono : StrictMono δ)
    (hδ : ∀ m, δ m < 2 * Real.pi) :
    ∃ (M : P1fbModel) (h : M.Oriented),
      (M.F.D.CT.δ = δ ∧ M.F.NF.C.δ = δ ∧ M.F.D.CC₀.δ = δ ∧ M.F.D.d = δ 0) ∧
      (M.Z.boundary = ∅ ∧ M.dbar.1.HasCompactSolutionSet ∧ Index_4_6 (M.orient h) 6 ∧
      (∃ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U) ∧
      ∀ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U →
        (∃ P, M.Admissible h n U P) ∧ ∀ P, M.Admissible h n U P → ∀ D : P1DiscData,
          P.integral (ScMap.pullback M.ev 6 (p1Tau D)) = 1) ∧
      ∀ α : StableMap omS2 3 3 M.F.D.d, P1soSol α →
        ∃ β : (p1g2Cat M.F.D).Obj, Nonempty (α.Iso β.1) := by
  obtain ⟨M, hM, h⟩ := p1wt_exists_model δ ⟨hδ0, hmono, hδ⟩ p1faOne
  exact ⟨M, h, ⟨hM.δ_eq, hM.CN_δ, hM.CC_δ, hM.d_eq⟩, (p1fb_model_value M h).2,
    p1fc_model_solutions M⟩

/-- The sequence `δ_m = 6 − 5/(m + 1)` satisfies the conditions; its supremum is `6 δ₀`, so it is
not of the kind `sup δ_m < 2 δ₀` for which one exponent serves all levels (`P1ndtWt`). -/
theorem p1wt_example : (0 : ℝ) < 6 - 5 / (((0 : ℕ) : ℝ) + 1) ∧
    StrictMono (fun m : ℕ => 6 - 5 / ((m : ℝ) + 1)) ∧
    (∀ m : ℕ, 6 - 5 / ((m : ℝ) + 1) < 2 * Real.pi) ∧
    ∀ κ D, ¬ P1ndtWt (fun m : ℕ => 6 - 5 / ((m : ℝ) + 1)) κ D := by
  refine ⟨by norm_num, fun i j hij => ?_, fun m => ?_, fun κ D h => ?_⟩
  · have hij' : (i : ℝ) < j := by exact_mod_cast hij
    have : 5 / ((j : ℝ) + 1) < 5 / ((i : ℝ) + 1) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    change 6 - 5 / ((i : ℝ) + 1) < 6 - 5 / ((j : ℝ) + 1)
    linarith
  · have h1 : 0 < 5 / ((m : ℝ) + 1) := by positivity
    linarith [Real.pi_gt_three]
  · have h1 := h.lo
    have h2 := h.bdd 1
    have h3 := h.hi
    norm_num at h1 h2
    linarith

/-- **The invariant does not depend on the weights**: on any two models with the natural
orientation, in particular on models with two different sequences of weights, all admissible
perturbations give the same value for the same disc data. -/
theorem p1wt_value_indep (M M' : P1fbModel) (h : M.Oriented) (h' : M'.Oriented)
    {n : M.WPt → ℝ} {U : Set M.ZPt} (hc : M.dbar.1.ControlsCompactness n U)
    {n' : M'.WPt → ℝ} {U' : Set M'.ZPt} (hc' : M'.dbar.1.ControlsCompactness n' U')
    {P : OrientedPerturbation M.dbar.1 5} (hP : M.Admissible h n U P)
    {P' : OrientedPerturbation M'.dbar.1 5} (hP' : M'.Admissible h' n' U' P') (D : P1DiscData) :
    P.integral (ScMap.pullback M.ev 6 (p1Tau D)) =
      P'.integral (ScMap.pullback M'.ev 6 (p1Tau D)) :=
  (((p1fb_model_value M h).2.2.2.2.2 n U hc).2 P hP D).trans
    (((p1fb_model_value M' h').2.2.2.2.2 n' U' hc').2 P' hP' D).symm

/-- **The form with all complex linear bundle transitions `T`, all fibre classes `(k', δ')` and all
disc data `τD`**, over a family of charts with the weights `δ` below the sizes `ρ`. -/
theorem memoir_theorem_1_12_p1_weights_all (ρ : P1faSize) :
    ∃ F : P1FinFam, P1wtFit δ hδ ρ F ∧ ∃ H : P1fbIn F, (∃ T, P1fbSpec H T ∧ P1fbCx H T) ∧
      ∀ (T : P1fbCoc H) (hTr : P1fbSpec H T), P1fbCx H T →
        ∀ (k' : ℕ) (δ' : ℝ) (τD : P1DiscData), P1fbConcl H T hTr k' δ' τD :=
  p1wtT.memoir_theorem_1_12_p1_all δ hδ ρ

end GWMemoir

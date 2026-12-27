import SFT.Perturbation.LevelSmoothPoints
import SFT.Perturbation.LevelSmoothIntegral

/-!
# Examples for the functions which are smooth on every level

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.3.

* **`zeroPos_spec`**: for maps `u : ℝ² → ℝ²` near `id` the zero `ξ(u)` in the unit disk; it satisfies `LevelSmoothOn`, and `ξ(id - a) = a` for `|a| < 1`.  On a plane, `1/(z - ξ(u))` is then a small disk
  structure at `∞` which depends on the map.
* `zeroPos_not_vacuous`: `(b, id)` and the maps `id - a` lie in the domain.
* `decomposition_example`: the equation of `levelSmoothOn_decomposition` for one piece, `λ = (λ + u(0))/4`, with the solution `u(0)/3`.
* **`exists_levelSmooth_points_self`**: `exists_levelSmooth_points` for a chart `X = X'` and the identity; there are such charts (`SFT.exists_chartData_ellipsoid`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT.Perturbation

/-! ## 1. The position of a zero -/

/-- The equation `u(x) = 0` for `x` in the open disk of radius `2`. -/
def zeroEqn (y : ℝ × E2) (u : E2 → E2) : E2 := u y.2

/-- **The zero of `u` in the closed unit disk.** -/
def zeroPos : ℝ → (E2 → E2) → E2 := sol {q : (ℝ × E2) × (E2 → E2) | q.1 ∈ {y : ℝ × E2 | y.2 ∈ ball 0 2}} zeroEqn (closedBall 0 1)

/-- The maps `u` with exactly one zero in the closed unit disk, in the interior and non-degenerate. -/
def zeroDom : Set (ℝ × (E2 → E2)) := solSet {q : (ℝ × E2) × (E2 → E2) | q.1 ∈ {y : ℝ × E2 | y.2 ∈ ball 0 2}} zeroEqn (closedBall 0 1)

theorem zeroPos_not_vacuous (b : ℝ) {a : E2} (ha : ‖a‖ < 1) : (b, fun x => x - a) ∈ zeroDom := by
  refine ⟨fun x hx => closedBall_subset_ball (by norm_num) hx, a, ?_, sub_self a, ⟨ContinuousLinearEquiv.refl ℝ E2, (hasFDerivAt_id a).sub_const a⟩, fun x' _ h => sub_eq_zero.1 h⟩
  exact ball_subset_interior_closedBall (mem_ball_zero_iff.2 ha)

/-- **The position of the zero satisfies `LevelSmoothOn`**, and it is `a` for the map `x ↦ x - a`, `|a| < 1`. -/
theorem zeroPos_spec : LevelSmoothOn (closedBall (0 : E2) 2) zeroDom zeroPos ∧ (∀ q ∈ zeroDom, q.2 (zeroPos q.1 q.2) = 0) ∧ ∀ (b : ℝ) (a : E2), ‖a‖ < 1 → zeroPos b (fun x => x - a) = a := by
  have ho : IsOpen {y : ℝ × E2 | y.2 ∈ ball (0 : E2) 2} := isOpen_ball.preimage continuous_snd
  have h1 : LevelSmoothOn (M := E2) (closedBall (0 : E2) 2) {q : (ℝ × E2) × (E2 → E2) | q.1 ∈ {y : ℝ × E2 | y.2 ∈ ball 0 2}} zeroEqn :=
    levelSmoothOn_eval ho (x := fun y : ℝ × E2 => y.2) (fun _ _ => contDiff_snd.contMDiff.contMDiffAt) fun _ h => ball_subset_closedBall h
  exact ⟨levelSmoothOn_sol h1 (isCompact_closedBall _ _), fun q hq => (sol_spec hq).2.1, fun b a ha => eq_sol (zeroPos_not_vacuous b ha) (mem_closedBall_zero_iff.2 ha.le) (sub_self a)⟩

/-! ## 2. The equation of a decomposition -/

/-- One piece, with the function `F(b, u) = (b + u(0))/4`. -/
def quarter (b : ℝ) (u : E2 → ℝ) : ℝ := (b + u 0) / 4

theorem levelSmoothOn_quarter : LevelSmoothOn ({0} : Set E2) univ quarter := by
  have h1 : LevelSmoothOn (B := ℝ) (M := ℝ) ({0} : Set E2) {q | q.1 ∈ univ} fun b _ => b := levelSmoothOn_param isOpen_univ contDiffOn_id
  have h2 : LevelSmoothOn (B := ℝ) (M := ℝ) ({0} : Set E2) {q | q.1 ∈ univ} fun _ u => u 0 := levelSmoothOn_eval isOpen_univ (x := fun _ => 0) (fun _ _ => contMDiffAt_const) fun _ _ => rfl
  exact ((h1.add h2).smooth_comp (g := fun t => t / 4) fun _ _ _ => contDiffAt_id.div_const 4).mono isDom_univ fun _ _ => mem_univ _

/-- **The equation `λ = F(λ, u) = (λ + u(0))/4`** as an example for `levelSmoothOn_decomposition`: the hypotheses hold, and for `u = 0` the pair lies in the domain. -/
theorem decomposition_example (b : ℝ) :
    let c : ∀ _ : Unit, (ℝ × (Unit → ℝ)) → ℝ := fun i y => y.2 i
    let θ : ∀ _ : Unit, (ℝ × (Unit → ℝ)) → E2 → E2 := fun _ _ x => x
    let q : ∀ _ : Unit, (ℝ × (Unit → ℝ)) × (E2 × ℝ) → ℝ := fun _ y => y.2.2
    let 𝒲 := pieceDom (M := ℝ) univ c θ q fun _ => univ
    let W : (ℝ × (Unit → ℝ)) → (E2 → ℝ) → Unit → ℝ := fun b u i => quarter (pieceOf c θ q i (b, u)).1 (pieceOf c θ q i (b, u)).2
    LevelSmoothOn ({0} : Set E2) (solSet 𝒲 (fun y u => y.2 - W y u) (closedBall 0 1)) (sol 𝒲 (fun y u => y.2 - W y u) (closedBall 0 1)) ∧
      (b, fun _ => 0) ∈ solSet 𝒲 (fun y u => y.2 - W y u) (closedBall 0 1) := by
  intro c θ q 𝒲 W
  refine ⟨(levelSmoothOn_decomposition (K := fun _ => {0}) isOpen_univ (fun i => ((contDiff_apply ℝ ℝ i).comp contDiff_snd).contDiffOn) (fun _ _ _ _ _ => contMDiffAt_snd) (fun _ _ _ _ hx => hx)
    (fun _ _ _ _ _ _ => contMDiffAt_snd.comp _ contMDiffAt_snd) (fun _ => levelSmoothOn_quarter) (isCompact_closedBall _ _)).1, ?_⟩
  have hW : ∀ x : Unit → ℝ, W (b, x) (fun _ => 0) = (1 / 4 : ℝ) • x := fun x => funext fun i => by
    change (x i + 0) / 4 = 1 / 4 * x i; ring
  refine mem_solSet_of_contraction (W := W) (isCompact_closedBall _ _) (convex_closedBall _ _) ⟨0, mem_closedBall_self zero_le_one⟩ (fun x _ i => ⟨mem_univ _, mem_univ _⟩) (fun x hx => ?_)
    (W' := fun _ => (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (Unit → ℝ)) (fun x _ => ?_) fun x _ => ?_
  · rw [hW]
    refine ball_subset_interior_closedBall (mem_ball_zero_iff.2 ?_)
    rw [norm_smul]
    have := mem_closedBall_zero_iff.1 hx
    rw [Real.norm_of_nonneg (by norm_num)]; linarith
  · rw [show (fun x => W (b, x) fun _ => 0) = fun x => (1 / 4 : ℝ) • x from funext hW]
    exact (hasFDerivAt_id x).const_smul (1 / 4 : ℝ)
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Unit → ℝ)
    linarith

/-! ## 3. The points of a chart -/

section Chart

open SFT NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The points of a chart `X`, on the elements near the centre of `X`.** -/
theorem exists_levelSmooth_points_self (X : ChartData δ) [∀ c, Fintype (markedPieces X.B X.P c).marks] :
    ∃ (Θ : RN X.N → RN X.N) (S : StartIso X.𝓕 X.𝓕 X.L X.L X.β X.β Θ X.center X.center) (D : MoveData S) (M : MovedPoints D X.K X.pts_subset)
      (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set ((∀ c, (X.𝓕.S.G c).Param) × ((NodedSurface.sigma X.Y).S → ℝ × RN X.N)))
      (Ξ : (∀ c, (X.𝓕.S.G c).Param) → ((NodedSurface.sigma X.Y).S → ℝ × RN X.N) → (X.K.pts → E2)), IsCompact K ∧ LevelSmoothOn K 𝒰 Ξ ∧
      ∀ᶠ p in 𝓝 X.center, (X.𝓕.famPar p, mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2) ∈ 𝒰 ∧ M.x p = Ξ (X.𝓕.famPar p) (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2) := by
  obtain ⟨Θ, S, D, M, K, 𝒰, Ξ, -, h1, -, h2, h3⟩ := exists_levelSmooth_points X.center_mem (Building.Iso.refl (X.glued X.center X.center_mem))
  exact ⟨Θ, S, D, M, K, 𝒰, Ξ, h1, h2, h3⟩

end Chart

end SFT.Perturbation

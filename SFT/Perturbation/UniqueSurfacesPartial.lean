import SFT.Perturbation.DecompositionCoherent

/-!
# The equation for a part of the parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 4 (b).

The coordinates at the ends of the pieces depend on parameters `τ_b = (λ_b, w_b)`. Here `λ` is given, and only the equation for `w` is solved.

* `LevelMap.comp_par`: a smooth change of the parameters in a map which respects `LevelSmoothOn`.
* **`PieceMaps.exists_partialSolution`**: there is a function `v(λ, p)`, continuous at `(λ₀, centre)`, such that the value of `F_b` on the piece `Q_{L, b}((λ, v(λ, p)), p)` is `v(λ, p)_b`, for large `L` and `(λ, p)` near `(λ₀, centre)`. It does not depend on `L`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

section LevelMap

variable {B B₁ : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {𝔓 : Type} [NormedAddCommGroup 𝔓] [NormedSpace ℝ 𝔓] {S' : Type} [TopologicalSpace S'] [ChartedSpace E2 S'] {M' : Type} [NormedAddCommGroup M'] [NormedSpace ℝ M']
  {K : Set S} {K' : Set S'} {𝒲 : Set (B × (S → M))} {P : B → (S → M) → 𝔓 × (S' → M')}

/-- **A smooth change of the parameters.** -/
theorem LevelSmoothOn.comp_par {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : B → (S → M) → V} (h : LevelSmoothOn K 𝒲 F) {a : B₁ → B} (ha : ContDiff ℝ ∞ a) :
    LevelSmoothOn K {y : B₁ × (S → M) | (a y.1, y.2) ∈ 𝒲} fun b u => F (a b) u := by
  have h1 : ∀ {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {r : ℕ} {b : T → B₁} {u : T → S → M} {p₀ : T}, IsFam K r b u p₀ → IsFam K r (fun p => a (b p)) u p₀ := fun {T _ _ r b u p₀} hu =>
    hu.withPar (((ha.of_le (by exact_mod_cast le_top)).contDiffAt).comp p₀ hu.par)
  exact ⟨⟨fun hu h0 => h.dom.isOpen (h1 hu) h0, fun h0 he => h.dom.congr h0 he⟩, fun hr _ _ _ hu h0 => h.contDiffAt hr (h1 hu) h0, fun h0 he => h.eq_of_eqOn h0 he⟩

/-- **A smooth change of the parameters** in a map which respects `LevelSmoothOn`. -/
theorem LevelMap.comp_par (h : LevelMap K K' 𝒲 P) {a : B₁ → B} (ha : ContDiff ℝ ∞ a) : LevelMap K K' {y : B₁ × (S → M) | (a y.1, y.2) ∈ 𝒲} fun b u => P (a b) u := by
  refine ⟨?_, fun {V _ _ 𝒰 f} hf => (h.comp hf).comp_par ha⟩
  have h2 : LevelSmoothOn K 𝒲 fun (_ : B) (_ : S → M) => (0 : ℝ) := ⟨h.dom, fun _ _ _ _ _ _ => contDiffAt_const, fun _ _ => rfl⟩
  exact (h2.comp_par ha).dom

end LevelMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

variable {ρ : EndStraightening H} {X : ChartData δ} {K : Type} [Fintype K] {A : K → CenterFam δ} {Λ₁ Λ₂ : K → Type} [∀ b, NormedAddCommGroup (Λ₁ b)] [∀ b, NormedSpace ℝ (Λ₁ b)] [∀ b, FiniteDimensional ℝ (Λ₁ b)]
  [∀ b, NormedAddCommGroup (Λ₂ b)] [∀ b, NormedSpace ℝ (Λ₂ b)] [∀ b, FiniteDimensional ℝ (Λ₂ b)] {G : ∀ b, (NodedSurface.sigma (A b).Y).S → (∀ b, Λ₁ b × Λ₂ b) × ℂ → ℂ} {τ₀ : ∀ b, Λ₁ b × Λ₂ b}

/-- **The equation for the second half of the parameters.**  Let the parameters of the coordinates be `τ_b = (λ_b, w_b)`, and let `F_b((ã, v), ũ)` be functions on the families `A_b` with `LevelSmoothOn`, whose value at the centre is the second half of `(τ₀)_b`.
There is a function `v(λ, p)`, which does not depend on `L`, with `v(λ, p) → w₀` for `(λ, p) → (λ₀, centre)`, such that `F_b(Q_{L, b}((λ, v(λ, p)), p)) = v(λ, p)_b` for large `L` and `(λ, p)` near `(λ₀, centre)`. -/
theorem PieceMaps.exists_partialSolution {R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop} (M : PieceMaps ρ X A R G τ₀) {K₁ : ∀ b, Set (NodedSurface.sigma (A b).Y).S} (hK : ∀ b, (A b).Core (K₁ b)) {𝒰 : ∀ b, Set ((A b).Par × (A b).CoreMap)}
    {F₂ : ∀ b, (A b).Par → (A b).CoreMap → Λ₂ b} (hl : ∀ b, LevelSmoothOn (K₁ b) (𝒰 b) (F₂ b)) (hm : ∀ b, ((A b).𝓕.famPar (A b).center, (A b).uOf (A b).center) ∈ 𝒰 b)
    (h₀ : ∀ b, F₂ b ((A b).𝓕.famPar (A b).center) ((A b).uOf (A b).center) = (τ₀ b).2) :
    ∃ v : (∀ b, Λ₁ b) × X.Sp 0 → ∀ b, Λ₂ b, Tendsto v (𝓝 (fun b => (τ₀ b).1, X.center)) (𝓝 fun b => (τ₀ b).2) ∧
      ∀ᶠ L in atTop, ∀ᶠ y : (∀ b, Λ₁ b) × X.Sp 0 in 𝓝 (fun b => (τ₀ b).1, X.center), y.2 ∈ X.O → ∀ b,
        F₂ b ((A b).𝓕.famPar (M.Q L b (fun b => (y.1 b, v y b), y.2))) ((A b).uOf (M.Q L b (fun b => (y.1 b, v y b), y.2))) = v y b := by
  choose K₀ 𝒲 P a1 a2 a3 a4 C₀ a5 a6 using fun b => M.core b (K₁ b) (hK b)
  have hK' : Core X (⋃ b, K₀ b) := ⟨isCompact_iUnion fun b => (a1 b).1, fun x hx => let ⟨b, hb⟩ := mem_iUnion.1 hx; (a1 b).2 x hb⟩
  -- the parameters `((o, λ), w) ↦ (o, (λ, w))`
  let pr : (∀ b, Λ₁ b) → (∀ b, Λ₂ b) → ∀ b, Λ₁ b × Λ₂ b := fun l w b => (l b, w b)
  let a : (ParOf X × ∀ b, Λ₁ b) × (∀ b, Λ₂ b) → ParOf X × ∀ b, Λ₁ b × Λ₂ b := fun z => (z.1.1, pr z.1.2 z.2)
  have ha : ContDiff ℝ ∞ a := (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.2 fun b => (contDiff_pi.1 (contDiff_snd.comp contDiff_fst) b).prodMk (contDiff_pi.1 contDiff_snd b))
  have hpr : Continuous fun z : (∀ b, Λ₁ b) × (∀ b, Λ₂ b) => pr z.1 z.2 := continuous_pi fun b => ((continuous_apply b).comp continuous_fst).prodMk ((continuous_apply b).comp continuous_snd)
  have b1 : ∀ b, LevelMap (⋃ b, K₀ b) (K₁ b) {y | (a y.1, y.2) ∈ 𝒲 b} (fun z => P b (a z)) := fun b => ((a2 b).superset (subset_iUnion K₀ b)).comp_par ha
  -- at the centre
  have b2 : ∀ b, ∀ᶠ τ in 𝓝 τ₀, P b (X.𝓕.famPar X.center, τ) (uOf X.center) ∈ 𝒰 b ∧ F₂ b (P b (X.𝓕.famPar X.center, τ) (uOf X.center)).1 (P b (X.𝓕.famPar X.center, τ) (uOf X.center)).2 = (τ₀ b).2 :=
    fun b => (a4 b).mono fun τ h => by
      have e : ((A b).𝓕.famPar (A b).center, (P b (X.𝓕.famPar X.center, τ) (uOf X.center)).2) = P b (X.𝓕.famPar X.center, τ) (uOf X.center) := Prod.ext h.1.symm rfl
      refine ⟨e ▸ (hl b).dom.congr (hm b) h.2.symm, ?_⟩
      rw [h.1, ← (hl b).eq_of_eqOn (hm b) h.2.symm]; exact h₀ b
  have hw : Tendsto (fun w : ∀ b, Λ₂ b => pr (fun b => (τ₀ b).1) w) (𝓝 fun b => (τ₀ b).2) (𝓝 τ₀) := (hpr.comp (Continuous.prodMk_right _)).tendsto fun b => (τ₀ b).2
  have hf := isFam_pairs X (fun b => (τ₀ b).1) hK'
  have b3 : ∀ x ∈ ⋃ b, K₀ b, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN X.N) 1 (uOf X.center) x := fun x hx =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, (∀ b, Λ₁ b) × X.Sp 0).prod 𝓘(ℝ, E2)) (g := fun q : ((∀ b, Λ₁ b) × X.Sp 0) × (NodedSurface.sigma X.Y).S => uOf q.1.2 q.2) (f := fun x => (((fun b => (τ₀ b).1), X.center), x)) x
      (hf.map x hx) (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨𝒱, lam, _, _, c2, c3, c4, c5⟩ := exists_levelSmooth_solution (b₀ := (X.𝓕.famPar X.center, fun b => (τ₀ b).1)) (τ₀ := fun b => (τ₀ b).2) b1 b3 hl (fun b => ⟨a3 b, (b2 b).self_of_nhds.1⟩)
    fun b => (hw.eventually (b2 b)).mono fun _ h => h.2
  let v : (∀ b, Λ₁ b) × X.Sp 0 → ∀ b, Λ₂ b := fun y => lam (X.𝓕.famPar y.2, y.1) (uOf y.2)
  have d5 : Tendsto v (𝓝 (fun b => (τ₀ b).1, X.center)) (𝓝 fun b => (τ₀ b).2) := by
    have := (c2.contDiffAt le_rfl hf c3).continuousAt.tendsto
    rw [c4] at this; exact this
  have d6 : Tendsto (fun y : (∀ b, Λ₁ b) × X.Sp 0 => pr y.1 (v y)) (𝓝 (fun b => (τ₀ b).1, X.center)) (𝓝 τ₀) :=
    (hpr.tendsto ((fun b => (τ₀ b).1), fun b => (τ₀ b).2)).comp ((continuous_fst.tendsto _).prodMk_nhds d5)
  refine ⟨v, d5, ?_⟩
  filter_upwards [eventually_all.2 a6] with L e1
  filter_upwards [(continuous_snd.tendsto ((fun b => (τ₀ b).1 : ∀ b, Λ₁ b), X.center)).eventually (eventually_all.2 e1), c2.dom.isOpen hf c3, d6.eventually (iInter_mem.2 a5)] with y f1 f2 f3 hy b
  obtain ⟨g1, g2⟩ := f1 b hy (pr y.1 (v y)) (mem_iInter.1 f3 b)
  obtain ⟨-, g3, g4⟩ := (c5 _ _ f2).1 b
  change F₂ b ((A b).𝓕.famPar (M.Q L b (pr y.1 (v y), y.2))) ((A b).uOf (M.Q L b (pr y.1 (v y), y.2))) = v y b
  rw [g1]
  exact ((hl b).eq_of_eqOn g3 g2).symm.trans g4

end SFT.Perturbation

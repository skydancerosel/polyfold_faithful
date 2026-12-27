import SFT.Perturbation.LevelSmoothIntegral

/-!
# The equation for coherent discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13–16 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179.

Let the pieces of a surface with a map be given for discs with free parameters `τ`, and let `F_i` be functions of the pieces.  The discs are coherent if `τ_i = F_i(piece i)`.  At the base point the pieces do
not depend on `τ`; so the solution is isolated there, no estimate of a contraction is needed, and it is given by a function of the parameters and the map which is smooth on every level.

* `LevelMap`: maps `(b, u) ↦ (c, w)` between parameters and maps on two surfaces, such that the composition with functions which satisfy `LevelSmoothOn` satisfies `LevelSmoothOn`.
* `LevelMap.of_smooth`: the example which is used: `(b, u) ↦ (c(b, ξ), T(b, ξ, x, u(θ_{b, ξ}(x))))`, where `ξ = Ξ(b, u)` satisfies `LevelSmoothOn` (the positions of additional points, the shifts).
* **`exists_levelSmooth_solution`**: the solution and its uniqueness.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Perturbation

section LevelMap

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {𝔓 : Type} [NormedAddCommGroup 𝔓] [NormedSpace ℝ 𝔓] {S' : Type} [TopologicalSpace S'] [ChartedSpace E2 S'] {M' : Type} [NormedAddCommGroup M'] [NormedSpace ℝ M']

/-- **Maps between parameters and maps of two surfaces which respect the condition `LevelSmoothOn`.** -/
structure LevelMap (K : Set S) (K' : Set S') (𝒲 : Set (B × (S → M))) (P : B → (S → M) → 𝔓 × (S' → M')) : Prop where
  dom : IsDom K 𝒲
  comp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝒰 : Set (𝔓 × (S' → M'))} {f : 𝔓 → (S' → M') → V}, LevelSmoothOn K' 𝒰 f →
    LevelSmoothOn K {y | y ∈ 𝒲 ∧ P y.1 y.2 ∈ 𝒰} fun b u => f (P b u).1 (P b u).2

variable {K : Set S} {K' : Set S'} {𝒲 : Set (B × (S → M))} {P : B → (S → M) → 𝔓 × (S' → M')}

theorem LevelMap.superset (h : LevelMap K K' 𝒲 P) {K₁ : Set S} (hK : K ⊆ K₁) : LevelMap K₁ K' 𝒲 P := ⟨h.dom.superset hK, fun hf => (h.comp hf).superset hK⟩

/-- **Smooth changes of the surface and of the values**, with parameters `ξ = Ξ(b, u)`. -/
theorem LevelMap.of_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {O : Set (B × X)} (hO : IsOpen O) {c : B × X → 𝔓} (hc : ContDiffOn ℝ ∞ c O) {θ : B × X → S' → S}
    (hθ : ∀ b ∈ O, ∀ x ∈ K', ContMDiffAt (𝓘(ℝ, B × X).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : (B × X) × S' => θ q.1 q.2) (b, x)) (hK : ∀ b ∈ O, ∀ x ∈ K', θ b x ∈ K)
    {T : (B × X) × (S' × M) → M'} (hT : ∀ b ∈ O, ∀ x ∈ K', ∀ w, ContMDiffAt (𝓘(ℝ, B × X).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, M))) 𝓘(ℝ, M') ∞ T (b, (x, w)))
    {𝒰 : Set (B × (S → M))} {Ξ : B → (S → M) → X} (hΞ : LevelSmoothOn K 𝒰 Ξ) :
    LevelMap K K' {y | y ∈ 𝒰 ∧ (y.1, Ξ y.1 y.2) ∈ O} fun b u => (c (b, Ξ b u), fun x => T ((b, Ξ b u), (x, u (θ (b, Ξ b u) x)))) := by
  have h1 : IsDom K {y : B × (S → M) | y ∈ 𝒰 ∧ (y.1, Ξ y.1 y.2) ∈ O} := ((levelSmoothOn_param (K := K) (M := M) hO (f := fun _ => (0 : ℝ)) contDiffOn_const).subst hΞ).dom
  refine ⟨h1, fun {V _ _ 𝒰' f} hf => ?_⟩
  have h2 := (hf.comp_map hO hc hθ hK hT).subst hΞ
  have e : {y : B × (S → M) | y ∈ 𝒰 ∧ ((y.1, Ξ y.1 y.2), y.2) ∈ {y : (B × X) × (S → M) | y.1 ∈ O ∧ (c y.1, fun x => T (y.1, (x, y.2 (θ y.1 x)))) ∈ 𝒰'}} =
      {y | y ∈ {y : B × (S → M) | y ∈ 𝒰 ∧ (y.1, Ξ y.1 y.2) ∈ O} ∧ (c (y.1, Ξ y.1 y.2), fun x => T ((y.1, Ξ y.1 y.2), (x, y.2 (θ (y.1, Ξ y.1 y.2) x)))) ∈ 𝒰'} := ext fun y => and_assoc.symm
  rw [e] at h2; exact h2

/-- The projection of the parameters, with the same map. -/
theorem levelMap_fst {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] : LevelMap (B := B × Λ) (𝔓 := B) (M := M) K K univ fun b u => (b.1, u) := by
  refine ⟨isDom_univ, fun {V _ _ 𝒰 f} hf => ⟨⟨fun hu h0 => ?_, fun h0 he => ⟨mem_univ _, hf.dom.congr h0.2 he⟩⟩, fun hr _ _ _ hu h0 => hf.contDiffAt hr (hu.withPar hu.par.fst) h0.2, fun h0 he => hf.eq_of_eqOn h0.2 he⟩⟩
  exact (hf.dom.isOpen (hu.withPar hu.par.fst) h0.2).mono fun _ h => ⟨mem_univ _, h⟩

end LevelMap

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {ι : Type} [Fintype ι] {Λ : ι → Type} [∀ i, NormedAddCommGroup (Λ i)] [∀ i, NormedSpace ℝ (Λ i)] [∀ i, FiniteDimensional ℝ (Λ i)]
  {𝔓 : ι → Type} [∀ i, NormedAddCommGroup (𝔓 i)] [∀ i, NormedSpace ℝ (𝔓 i)] {S' : ι → Type} [∀ i, TopologicalSpace (S' i)] [∀ i, ChartedSpace E2 (S' i)]
  {M' : ι → Type} [∀ i, NormedAddCommGroup (M' i)] [∀ i, NormedSpace ℝ (M' i)]

/-- **Coherent discs exist and are unique.**  Let `P_i((b, τ), u)` be the pieces of `(b, u)` for the parameter `τ`.  At `(b₀, u₀)` let the value of `F_i` on the piece be `τ₀`, for all `τ` near `τ₀`.  Then
the equation `F_i(P_i((b, τ), u)) = τ_i` has near `(b₀, u₀)` a solution `lam(b, u)`, which satisfies `LevelSmoothOn` and is unique in a neighbourhood `C` of `τ₀`. -/
theorem exists_levelSmooth_solution {K : ∀ i, Set (S' i)} {K' : Set S} {𝒲 : ∀ i, Set ((B × ∀ i, Λ i) × (S → M))} {P : ∀ i, (B × ∀ i, Λ i) → (S → M) → 𝔓 i × (S' i → M' i)}
    (hP : ∀ i, LevelMap K' (K i) (𝒲 i) (P i)) {b₀ : B} {u₀ : S → M} {τ₀ : ∀ i, Λ i} (hu : ∀ x ∈ K', ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, M) 1 u₀ x)
    {𝒰 : ∀ i, Set (𝔓 i × (S' i → M' i))} {F : ∀ i, 𝔓 i → (S' i → M' i) → Λ i} (hF : ∀ i, LevelSmoothOn (K i) (𝒰 i) (F i))
    (hm : ∀ i, ((b₀, τ₀), u₀) ∈ 𝒲 i ∧ P i (b₀, τ₀) u₀ ∈ 𝒰 i) (h0 : ∀ i, ∀ᶠ τ in 𝓝 τ₀, F i (P i (b₀, τ) u₀).1 (P i (b₀, τ) u₀).2 = τ₀ i) :
    ∃ (𝒱 : Set (B × (S → M))) (lam : B → (S → M) → ∀ i, Λ i) (C : Set (∀ i, Λ i)), C ∈ 𝓝 τ₀ ∧ LevelSmoothOn K' 𝒱 lam ∧ (b₀, u₀) ∈ 𝒱 ∧ lam b₀ u₀ = τ₀ ∧
      ∀ b u, (b, u) ∈ 𝒱 → (∀ i, ((b, lam b u), u) ∈ 𝒲 i ∧ P i (b, lam b u) u ∈ 𝒰 i ∧ F i (P i (b, lam b u) u).1 (P i (b, lam b u) u).2 = lam b u i) ∧
        ∀ τ ∈ C, (∀ i, F i (P i (b, τ) u).1 (P i (b, τ) u).2 = τ i) → τ = lam b u := by
  have : ∀ i, CompleteSpace (Λ i) := fun i => FiniteDimensional.complete ℝ (Λ i)
  let W : (B × ∀ i, Λ i) → (S → M) → ∀ i, Λ i := fun b u i => F i (P i b u).1 (P i b u).2
  let 𝒟 : Set ((B × ∀ i, Λ i) × (S → M)) := {y | ∀ i, y ∈ {y | y ∈ 𝒲 i ∧ P i y.1 y.2 ∈ 𝒰 i}}
  have k1 := fun i => (hP i).comp (hF i)
  have k2 : IsDom K' 𝒟 := IsDom.forall fun i => (k1 i).dom
  have k3 : LevelSmoothOn K' 𝒟 W := LevelSmoothOn.pi k2 fun i => (k1 i).mono k2 fun _ h => h i
  have k4 : LevelSmoothOn K' 𝒟 fun y u => y.2 - W y u := LevelSmoothOn.sub (F := fun q _ => q.2)
    ((levelSmoothOn_param (K := K') isOpen_univ (f := fun q : B × ∀ i, Λ i => q.2) contDiffOn_snd).mono k2 fun _ _ => mem_univ _) k3
  have k5 : ∀ᶠ τ in 𝓝 τ₀, W (b₀, τ) u₀ = τ₀ := (eventually_all.2 h0).mono fun τ h => funext h
  have k6 : HasFDerivAt (fun τ => τ - W (b₀, τ) u₀) (ContinuousLinearEquiv.refl ℝ (∀ i, Λ i) : (∀ i, Λ i) →L[ℝ] ∀ i, Λ i) τ₀ :=
    ((hasFDerivAt_id τ₀).sub_const τ₀).congr_of_eventuallyEq (k5.mono fun τ h => by change τ - W (b₀, τ) u₀ = τ - τ₀; rw [h])
  obtain ⟨ε, ⟨e1, e2⟩, e3⟩ := ((eventually_mem_solSet k4 hu hm (show τ₀ - W (b₀, τ₀) u₀ = 0 by rw [k5.self_of_nhds, sub_self]) k6).and self_mem_nhdsWithin).exists
  refine ⟨_, _, closedBall τ₀ ε, closedBall_mem_nhds _ e3, levelSmoothOn_fix k3 (isCompact_closedBall _ _), e1, e2, fun b u h => ?_⟩
  obtain ⟨a1, a2, -, a3⟩ := sol_spec h
  have a4 := h.1 _ (interior_subset a1)
  exact ⟨fun i => ⟨(a4 i).1, (a4 i).2, congrFun (sub_eq_zero.1 a2).symm i⟩, fun τ hτ h' => a3 τ hτ (sub_eq_zero.2 (funext h').symm)⟩

end SFT.Perturbation

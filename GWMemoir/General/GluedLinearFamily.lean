import GWMemoir.General.GluedLinearAssembly

/-!
# Families of operators which are filled operators on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–§4.4, the linear part of
Proposition 4.23: a family `T_p : H^{3+n,δ_n}_c(u^*TQ) → H^{2+n,δ_n}(Λ)`, `p` near `p₀`, over an
arbitrary nodal surface, which is the filled operator on the necks of all the nodes, glued or not, and
which has a parametrix on the core `s ≤ 6`.

* `leftParametrixAt_comp_iso`, `rightParametrixAt_comp_iso`: parametrices of `M_p ∘ T_p`, for a family of
  isomorphisms `M_p` of `F` which is bounded, together with the inverses, on the levels `m` and `m + 1`.
* `exists_parametricesAt`: the left and the right parametrix, uniformly in `p`.
* **`exists_uniform_estimate`**: `‖η‖_n ≤ C (‖T_p η‖_n + ‖K_p η‖_n)`, with `K_p` bounded into the level
  `n + 1`, `C` independent of `p`.
* **`isScFredholm_of_neckRep`**: `T_{p₀}` is sc-Fredholm, with the same index on all the levels.
* **`exists_uniform_inverse_of_neckRep`**: the stabilized operators have uniformly bounded inverses, and the
  index is constant near `p₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. Composition with bounded families of isomorphisms -/

section Iso

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach} {T : P → ScOperator E F} {p₀ : P} {m : ℕ}
  {M W : P → ScOperator F F}

/-- **The left parametrix of `M_p ∘ T_p`** is `G_p ∘ W_p`, `W_p` the inverse of `M_p`. -/
theorem leftParametrixAt_comp_iso (hWM : ∀ᶠ p in 𝓝 p₀, ∀ y, W p m (M p m y) = y)
    (hW : BddNear (fun p => W p m) p₀) (hW' : BddNear (fun p => W p (m + 1)) p₀)
    (L : LeftParametrixAt T p₀ m) : Nonempty (LeftParametrixAt (fun p => (M p).comp (T p)) p₀ m) := by
  obtain ⟨C₁, h1⟩ := BddNear.comp (A := L.G) ⟨L.C, L.bound.mono fun _ h => h.1⟩ hW
  obtain ⟨C₂, h2⟩ := BddNear.comp (A := L.G') ⟨L.C, L.bound.mono fun _ h => h.2.1⟩ hW'
  refine ⟨⟨max C₁ (max C₂ L.C), fun p => (L.G p).comp (W p m), fun p => (L.G' p).comp (W p (m + 1)), L.K,
    L.S, ?_, ?_, ?_, L.small, L.small_self⟩⟩
  · filter_upwards [h1, h2, L.bound] with p h1 h2 h3
    exact ⟨h1.trans (le_max_left _ _), h2.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h3.2.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · filter_upwards [L.incl_G] with p h y
    exact (h _).trans (congrArg (L.G p) ((W p).incl_comm m y))
  · filter_upwards [L.left_inv, hWM] with p h h' x
    exact (congrArg (L.G p) (h' _)).trans (h x)

/-- **The right parametrix of `M_p ∘ T_p`** is `G_p ∘ W_p`. -/
theorem rightParametrixAt_comp_iso (hMW : ∀ᶠ p in 𝓝 p₀, ∀ y, M p m (W p m y) = y)
    (hW : BddNear (fun p => W p m) p₀) (hM : BddNear (fun p => M p m) p₀)
    (hM' : BddNear (fun p => M p (m + 1)) p₀) (R : RightParametrixAt T p₀ m) :
    Nonempty (RightParametrixAt (fun p => (M p).comp (T p)) p₀ m) := by
  obtain ⟨C₁, h1⟩ := BddNear.comp (A := R.G) ⟨R.C, R.bound.mono fun _ h => h.1⟩ hW
  obtain ⟨C₂, h2⟩ := hM'.comp (BddNear.comp (A := R.K) ⟨R.C, R.bound.mono fun _ h => h.2⟩ hW)
  refine ⟨⟨max C₁ C₂, fun p => (R.G p).comp (W p m), fun p => (M p (m + 1)).comp ((R.K p).comp (W p m)),
    fun p => (M p m).comp ((R.S p).comp (W p m)), ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [h1, h2] with p h1 h2 using ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  · filter_upwards [R.right_inv, hMW] with p h h' y
    refine (congrArg (M p m) (h (W p m y))).trans ?_
    rw [map_add, map_add, h', ← (M p).incl_comm]
    rfl
  · exact tendsto_comp_small hM (tendsto_small_comp R.small hW)
  · simp only [R.small_self]; simp

end Iso

/-! ## 2. The family of operators -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}
  {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {P : Type*} [TopologicalSpace P] {h : IsCentre A δ}
  (hD : A.DisjointNecks) {p₀ : P} {U : Set P} (hU : U ∈ 𝓝 p₀) {Z : NeckFamily X E U}
  {T : P → ScOperator h.sections (h.forms JJ)} (hT : h.IsNeckRep Z fun b : U => T b)
  {C : CutPair h.sections (h.forms JJ)} (hC : h.IsCutPair C)

include hD hU hT hC in
/-- **The uniform parametrices** on the level `n`. -/
theorem exists_parametricesAt (n : ℕ) (hρ : δ (n + 1) < Z.ρ)
    (hs : StronglyContAt (fun p => T p n) p₀) (Co : CoreParametrix T p₀ n C) :
    Nonempty (LeftParametrixAt T p₀ n) ∧ Nonempty (RightParametrixAt T p₀ n) := by
  obtain ⟨K, -, hK⟩ := hs.exists_bound
  obtain ⟨Ne⟩ := exists_neckParametrix hD hU hT hC n hρ ⟨K, hK⟩
  exact ⟨exists_leftParametrixAt Co Ne, exists_rightParametrixAt Co Ne⟩

include hD hU hT hC in
/-- **The a-priori estimate**, uniformly in the gluing parameters of all the nodes. -/
theorem exists_uniform_estimate (n : ℕ) (hρ : δ (n + 1) < Z.ρ)
    (hs : StronglyContAt (fun p => T p n) p₀) (Co : CoreParametrix T p₀ n C) :
    ∃ (K : P → h.sections n →L[ℝ] h.sections (n + 1)) (C' : ℝ), BddNear K p₀ ∧ 0 < C' ∧
      ∀ᶠ p in 𝓝 p₀, ∀ η, ‖η‖ ≤ C' * (‖T p n η‖ + ‖h.sections.incl n (K p η)‖) := by
  obtain ⟨⟨L⟩, -⟩ := exists_parametricesAt hD hU hT hC n hρ hs Co
  obtain ⟨C', h0, h1⟩ := L.exists_estimate
  exact ⟨L.K, C', ⟨L.C, L.bound.mono fun _ h => h.2.2⟩, h0, h1⟩

include hD hC in
/-- **The operators are sc-Fredholm.**  The neighbourhood and the rate of the coefficients may depend on
the level: a smooth section decays faster than `e^{-δ_n s}` for every `n`. -/
theorem isScFredholm_of_neckRep {U : ℕ → Set P} (hU : ∀ n, U n ∈ 𝓝 p₀) {Z : ∀ n, NeckFamily X E (U n)}
    (hT : ∀ n, h.IsNeckRep (Z n) fun b : U n => T b) (hρ : ∀ n, δ (n + 1) < (Z n).ρ)
    (hs : ∀ n, StronglyContAt (fun p => T p n) p₀) (Co : ∀ n, CoreParametrix T p₀ n C) :
    IsScFredholm (T p₀) ∧
      ∀ n, (T p₀ n).IsFredholm ∧ fredholmIndex (T p₀ n) = fredholmIndex (T p₀ 0) := by
  have h1 := fun n => exists_parametricesAt hD (hU n) (hT n) hC n (hρ n) (hs n) (Co n)
  exact isScFredholm_of_parametrixAt (fun n => (h1 n).1.some) (h1 0).2.some

include hD hU hT hC in
/-- **Uniformly bounded inverses** of `(η, c) ↦ T_p η + c`, `η` in a complement of `ker T_{p₀}` and `c` in a
complement of the range of `T_{p₀}`, on the level `n`; the index is constant near `p₀`. -/
theorem exists_uniform_inverse_of_neckRep (n : ℕ) (hρ : δ (n + 1) < Z.ρ)
    (hs : StronglyContAt (fun p => T p n) p₀) (Co : CoreParametrix T p₀ n C)
    (s : ScFredholmSplitting (T p₀)) :
    (∃ B, 0 < B ∧ ∀ᶠ p in 𝓝 p₀,
      ∃ e : (h.sections.levelSub s.X n × (h.forms JJ).levelSub s.C n) ≃L[ℝ] h.forms JJ n,
        (∀ q, e q = T p n q.1 + q.2) ∧ ‖e.toContinuousLinearMap‖ ≤ B ∧
          ‖e.symm.toContinuousLinearMap‖ ≤ B) ∧
      ∀ᶠ p in 𝓝 p₀, (T p n).IsFredholm ∧ fredholmIndex (T p n) = fredholmIndex (T p₀ n) := by
  obtain ⟨⟨L⟩, ⟨R⟩⟩ := exists_parametricesAt hD hU hT hC n hρ hs Co
  exact ⟨exists_uniform_inverse s L R hs, fredholmIndex_eventually_eq s L R hs⟩

end GWMemoir.General

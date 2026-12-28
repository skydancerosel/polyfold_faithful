import SFT.MarkedInvariance.UnionNearby
import SFT.MarkedInvariance.FormSplitUnion

/-!
# The coordinates of the parts of a union, along the solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3 and 15.4.

Let `x` lie over a solution with one floor which is a union of two parts with the common sphere `c`, and let coordinates (value of the sphere, rest) be given at the objects over the two parts and over `c`.

* `SphereCoords.strictAlong_map`, `SphereCoords.contAlong_map`: the coordinates after an sc-smooth map are differentiable along submanifolds.
* **`UnionCuts.eventually_values`**: near `x` the first coordinates of the three parts of a solution are equal: they are the value of the sphere.
* **`UnionCuts.eventually_derivs`**: the same for the derivatives on the kernels.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

namespace SphereCoords

variable {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀)

/-- The coordinates after an sc-smooth map `g` are strictly differentiable along the submanifolds. -/
theorem strictAlong_map {N : Set R.S.A.Obj} (hN : R.S.A.X.PObj.IsSmoothSubmanifold N) {g : R.S.A.Obj → R.S.A.Obj} {U : Set R.S.A.Obj} (hg : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj g U) {y : R.S.A.Obj} (hy : y ∈ N) (hyU : y ∈ U) (hgy : g y ∈ K.V) :
    StrictAlong R.S.A.X.PObj N (fun a => K.F (g a)) (fun α => K.T (tangentMapOn hg α)) y := by
  have h1 := (strictAlong_of_isScSmoothOn hN hg hy hyU K.isChart hgy.1).comp hy (g := K.h) ((K.contDiffOn.contDiffAt (K.isOpen_O.mem_nhds hgy.2)).hasStrictFDerivAt one_ne_zero)
  intro φ hφ hyφ
  obtain ⟨D, h2, h3⟩ := h1 φ hφ hyφ
  refine ⟨D, fun α hα => ?_, h3⟩
  rw [← h2 α hα]
  have h4 : α ∈ R.S.A.X.PObj.tangentPreimage U := by change R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj α) ∈ U; rw [hα]; exact hyU
  change K.T (tangentMapOn hg α) = fderiv ℝ K.h (K.ψ (g y)) (chartVec K.isChart (tangentMapOn hg α))
  unfold SphereCoords.T
  rw [levelVal_tangentProj_tangentMapOn hg h4, hα]

/-- The derivative of the coordinates after an sc-smooth map is continuous along the submanifolds. -/
theorem contAlong_map {N : Set R.S.A.Obj} (hN : R.S.A.X.PObj.IsSmoothSubmanifold N) {g : R.S.A.Obj → R.S.A.Obj} {U : Set R.S.A.Obj} (hg : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj g U) {y : R.S.A.Obj} (hy : y ∈ N) (hyU : y ∈ U) (hgy : g y ∈ K.V) :
    ContAlong R.S.A.X.PObj N (fun α => K.T (tangentMapOn hg α)) y := fun φ hφ hyφ e' he hc => by
  have h1 := contAlong_of_isScSmoothOn hN hg hy hyU K.isChart hgy.1 φ hφ hyφ e' he hc
  have h2 : ContinuousAt (fun a => fderiv ℝ K.h (K.ψ a)) (g y) :=
    ContinuousAt.comp (g := fderiv ℝ K.h) ((K.contDiffOn.continuousOn_fderiv_of_isOpen K.isOpen_O le_rfl).continuousAt (K.isOpen_O.mem_nhds hgy.2)) (K.ψ.continuousOn_toFun.continuousAt (K.ψ.isOpen_source.mem_nhds hgy.1))
  have h3 : ContinuousAt (fun a => fderiv ℝ K.h (K.ψ (g a))) y := ContinuousAt.comp (f := g) h2 (hg.continuousOn.continuousAt (hg.isOpen.mem_nhds hyU))
  have key : ∀ a ∈ U, R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj (e' a)) = a → K.T (tangentMapOn hg (e' a)) = fderiv ℝ K.h (K.ψ (g a)) (chartVec K.isChart (tangentMapOn hg (e' a))) := fun a ha hea => by
    have h4 : e' a ∈ R.S.A.X.PObj.tangentPreimage U := by change R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj (e' a)) ∈ U; rw [hea]; exact ha
    unfold SphereCoords.T
    rw [levelVal_tangentProj_tangentMapOn hg h4, hea]
  refine (h3.continuousWithinAt.clm_apply h1).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [he, mem_nhdsWithin_of_mem_nhds (hg.isOpen.mem_nhds hyU)] with a ha haU
    exact key a haU ha
  · exact key y hyU (he.self_of_nhdsWithin hy)

end SphereCoords

variable (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked)
  {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x)
  {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} (K : ∀ b : Fin 3, SphereCoords R 𝒰 Λ e q₁ q₀ (C.F.xb b))
include h hP hn hR hm

/-- **Near `x` the first coordinates of the three parts of a solution are the value of its sphere.** -/
theorem UnionCuts.eventually_values : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), IsOneSol R 𝒰 Λ a → a ∈ C.O ∧ a ∈ R.S.A.X.PObj.smoothSet ∧ (∀ b, C.cut b a ∈ (K b).V) ∧ (∀ b, IsOneSol R 𝒰 Λ (C.cut b a)) ∧
    ∀ (γ : Building H 3 (δ.δ 0).δ) (q : Q), R.g a = buildingClass δ γ → γ.HasMarkValue q → q ∈ (chartAt E q₁).source ∧ ∀ b, ((K b).F (C.cut b a)).1 = valueChart e q₁ q ∧ ∀ γ' : Building H 3 (δ.δ 0).δ, R.g (C.cut b a) = buildingClass δ γ' → γ'.HasMarkValue q := by
  have hcut : ∀ b, ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), C.cut b a ∈ (K b).V := fun b =>
    ((C.smooth_cut b).continuousOn.continuousAt (C.isOpen_O.mem_nhds C.mem)).eventually_mem (by rw [C.cut_x]; exact (K b).isOpen_V.mem_nhds (K b).mem_V)
  filter_upwards [C.eventually_recentre h hP hR hn hm, eventually_all.2 hcut] with a hrec hV hsol
  obtain ⟨haO, sβ, haβ, hsa, ⟨y₀, rfl⟩, main⟩ := hrec hsol
  obtain ⟨h'', hV'', C', hψ, -, -, hb⟩ := main y₀ rfl
  have hg : ∀ b, R.g (C.cut b (R.S.A.X.PObj.levelVal 1 y₀)) = R.g (R.S.A.X.PObj.levelVal 1 (C'.F.xb b)) := fun b => by
    obtain ⟨ψ, k1, k2⟩ := (hψ b).self_of_nhds
    rw [C'.cut_x] at k1
    rw [← k1, ← k2]
    exact (g_eq_iff R).2 (R.S.A.X.π_eq_π_iff.2 ⟨ψ, rfl, rfl⟩) |>.symm
  have hsb : ∀ b, IsOneSol R 𝒰 Λ (C.cut b (R.S.A.X.PObj.levelVal 1 y₀)) := fun b => by
    obtain ⟨β, hβ, htβ, hbβ⟩ := hb b
    exact ⟨β, (hg b).trans hbβ, htβ, hβ⟩
  refine ⟨haO, hsa, hV, hsb, fun γ q hγ hq => ?_⟩
  obtain ⟨i⟩ := buildingClass_eq.1 (hγ.symm.trans haβ)
  have hq' := hq.iso i
  have hval : ∀ b, ∀ γ' : Building H 3 (δ.δ 0).δ, R.g (C.cut b (R.S.A.X.PObj.levelVal 1 y₀)) = buildingClass δ γ' → γ'.HasMarkValue q := fun b γ' h1 => by
    have h2 : ∃ β : Building H 3 (δ.δ 0).δ, R.g (R.S.A.X.PObj.levelVal 1 (C'.F.xb b)) = buildingClass δ β ∧ β.HasMarkValue q := by
      fin_cases b
      · exact ⟨_, C'.left, hasMarkValue_part _ hq'⟩
      · exact ⟨_, C'.right, hasMarkValue_part _ hq'⟩
      · exact ⟨_, C'.common, hasMarkValue_part _ hq'⟩
    obtain ⟨β, h3, h4⟩ := h2
    obtain ⟨j⟩ := buildingClass_eq.1 ((h3.symm.trans (hg b).symm).trans h1)
    exact h4.iso j
  have key : ∀ b, q ∈ (chartAt E q₁).source ∧ ((K b).F (C.cut b (R.S.A.X.PObj.levelVal 1 y₀))).1 = valueChart e q₁ q := fun b => by
    obtain ⟨β, h1, h2, h3⟩ := hsb b
    exact (K b).value _ (hV b).1 (hV b).2 β h1 h2 h3 q (hval b β h1)
  exact ⟨(key 0).1, fun b => ⟨(key b).2, hval b⟩⟩

variable (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)
include hz

/-- **Near `x` the derivatives of the first coordinates of the three parts are equal on the kernels.** -/
theorem UnionCuts.eventually_derivs : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), IsOneSol R 𝒰 Λ a → ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ v : R.S.A.X.PObj.tangentFiber y, L v = 0 →
    ∀ b, ((K b).T (tangentMapOn (C.smooth_cut b) v.1)).1 = ((K 1).T (tangentMapOn (C.smooth_cut 1) v.1)).1 := by
  filter_upwards [(C.eventually_values h hP hn hR hm K).eventually_nhds] with a hev hsol y hy L hL v hv b
  subst hy
  obtain ⟨l, N, hN, hyN, hNW, hred, hNs, hT⟩ := h.exists_solution_sheet hn hR hsol hev hL
  have hs := fun b => (K b).strictAlong_map hN.1 (C.smooth_cut b) hyN (hNW hyN hsol).1 ((hNW hyN hsol).2.2.1 b)
  have h1 := fun b => (hs b).comp hyN (g := (Prod.fst : Par k × (K b).G → Par k)) (g' := ContinuousLinearMap.fst ℝ _ _) hasStrictFDerivAt_fst
  refine StrictAlong.eq_of_eventuallyEq hN hyN hred (h1 b) (h1 1) ?_ (hT v hv)
  filter_upwards [self_mem_nhdsWithin] with z hzN
  obtain ⟨γ, g1, g2, g3⟩ := hNs z hzN
  obtain ⟨c, q, -, g4⟩ := (hm γ g3).exists_const (hz γ g3)
  have g5 := ((hNW hzN (hNs z hzN)).2.2.2.2 γ q g1 fun x hx => (g4 x (mark_subset_sphereSet hx))).2
  exact (g5 b).1.trans (g5 1).1.symm

end SFT

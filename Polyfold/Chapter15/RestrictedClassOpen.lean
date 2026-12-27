import Polyfold.Chapter15.RelativeLocalFamilies

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §15.3, proof of
**Theorem 15.3.9** (Transversal Extension Theorem), steps (c)–(d), pp. 698–699, and the local
constructions of the proof of **Theorem 15.3.7**, pp. 694–696.

# Openness of (15.1) relative to `Λ₀`

## The text, paraphrased

At `x ∈ supp(Λ₀ ∘ f)` one has a parameter family `t ↦ Λ_t` whose sections, together with the
images of the operators of `T(f, Λ₀)(x)` on `T^R_xX`, fill `W_x`.  The same then holds at the
points of `supp(Λ₀ ∘ f)` near `x`.

## What is formalized (namespace `Polyfold.SBLocalization`)

* **`IsParamOntoAtRel.exists_isOpen`**: for an arbitrary family `t ↦ Λ_t` with (15.1) relative to
  `Λ₀` at one point `x` of `supp(Λ₀ ∘ f)`, (15.1) relative to `Λ₀` holds at every point of
  `supp(Λ₀ ∘ f)` in an open neighbourhood of `x`.  (`hasLocalParamSeedsRel` has this for the
  sections constructed there.)

So a class of multisections in which such families exist at each point can be used in the proof
of Theorem 15.3.9 with no uniformity in the point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace Polyfold

universe u

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15

variable {A : SEP.{u}}

set_option maxHeartbeats 1600000 in
-- Part I's openness of general position for every pair of branches
/-- **(15.1) relative to `Λ₀` is open along `supp(Λ₀ ∘ f)`** (steps (c)–(d) of the proof of
Theorem 15.3.9, pp. 698–699): let `X` be tame with sc-smooth bump functions, `f` an sc-Fredholm
section functor with tame germ data, `Λ₀` an sc⁺-multisection and `t ↦ Λ_t` a family with (15.1)
relative to `Λ₀` at `x ∈ supp(Λ₀ ∘ f)`.  Then (15.1) relative to `Λ₀` holds at every
`y ∈ supp(Λ₀ ∘ f)` in an open neighbourhood of `x`. -/
theorem IsParamOntoAtRel.exists_isOpen (hX : A.X.IsTame)
    (hbump : A.X.PObj.AdmitsBumpFunctions) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    {Λ₀ : A.W → ℚ≥0} (hΛ₀ : IsScPlusMultisection A Λ₀) {ℓ : ℕ}
    {Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0} {x₀ : A.X.PObj.Level 1}
    (hpos₀ : 0 < Λ₀ (f (A.X.PObj.levelVal 1 x₀))) (hon : IsParamOntoAtRel f Λ₀ Λ x₀) :
    ∃ W : Set A.Obj, IsOpen W ∧ A.X.PObj.levelVal 1 x₀ ∈ W ∧ ∀ y : A.X.PObj.Level 1,
      A.X.PObj.levelVal 1 y ∈ W → 0 < Λ₀ (f (A.X.PObj.levelVal 1 y)) →
        IsParamOntoAtRel f Λ₀ Λ y := by
  classical
  obtain ⟨O₁, k, s, σ, hs, hO₁, hxO₁, hrep, hon⟩ := hon
  set x := A.X.PObj.levelVal 1 x₀ with hxdef
  have hsecf : IsSection A.P f := hft.isScSmooth.1
  have hfc : Continuous f := continuousOn_univ.1 hft.isScSmooth.2.continuousOn
  have hxs : x ∈ A.X.PObj.smoothSet := mem_smoothSet_of_pos hft hΛ₀ hpos₀
  obtain ⟨O₂, k₀, s₀', σ₀, hO₂, hxO₂, hrep₀'⟩ := hΛ₀.exists_isLocalRepOn x
  set s₀ : Fin k₀ → A.Obj → A.W := fun a => extendZero O₂ (s₀' a) with hs₀def
  have hs₀ : ∀ a, IsSection A.P (s₀ a) := fun a => isSection_extendZero O₂ _
  have hrep₀ : IsLocalRepOn A Λ₀ O₂ s₀ σ₀ := hrep₀'.extendZero
  -- global sections equal to the branches near `x`
  have hext : ∀ a, ∃ ŝ : A.Obj → A.W, A.B.IsScPlusSection ŝ ∧ ∃ N₁ : Set A.Obj, IsOpen N₁ ∧
      x ∈ N₁ ∧ N₁ ⊆ O₂ ∧ EqOn ŝ (s₀ a) N₁ := fun a =>
    exists_isScPlusSection_eqOn_nhds hbump hO₂ (hrep₀.2.1 a) (hs₀ a) hxO₂
  choose ŝ hŝ N₁ hN₁ hxN₁ hN₁O heq using hext
  have hsO : ∀ i j, IsScPlusSectionOn A (s i j) O₁ := fun i j =>
    isScPlusSectionOn_of_paramSec hs hrep i j
  have hext' : ∀ i j, ∃ ŝ : A.Obj → A.W, A.B.IsScPlusSection ŝ ∧ ∃ N₁ : Set A.Obj, IsOpen N₁ ∧
      x ∈ N₁ ∧ N₁ ⊆ O₁ ∧ EqOn ŝ (s i j) N₁ := fun i j =>
    exists_isScPlusSection_eqOn_nhds hbump hO₁ (hsO i j) (hs i j) hxO₁
  choose S hS N₂ hN₂ hxN₂ hN₂O heqS using hext'
  set M : Set A.Obj := (O₁ ∩ O₂) ∩ ((⋂ a, N₁ a) ∩ ⋂ i, ⋂ j, N₂ i j) with hMdef
  have hM : IsOpen M := (hO₁.inter hO₂).inter ((isOpen_iInter_of_finite hN₁).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hN₂ i)))
  have hxM : x ∈ M := ⟨⟨hxO₁, hxO₂⟩, mem_iInter.2 hxN₁, mem_iInter.2 fun i =>
    mem_iInter.2 (hxN₂ i)⟩
  have hMO₂ : M ⊆ O₂ := fun y hy => hy.1.2
  have hMN : ∀ a, M ⊆ N₁ a := fun a y hy => mem_iInter.1 hy.2.1 a
  have hMS : ∀ i j, ∀ y ∈ M, S i j y = s i j y := fun i j y hy =>
    heqS i j (mem_iInter.1 (mem_iInter.1 hy.2.2 i) j)
  -- a tame chart centred at `x` inside `M`
  obtain ⟨-, c₀, hc₀, hxc₀, hφ0, -⟩ := hft.germTame x hxs
  set c := c₀.restrictInter hM with hcdef
  have hc : A.B.IsTameChart c := hc₀.restrictInter hM
  have hsubM : c.φ.source ⊆ M := c₀.restrictInter_source_subset hM
  have hxc : x ∈ c.φ.source := ⟨hxc₀, hxM⟩
  have hφ0c : c.φ x = 0 := hφ0
  obtain ⟨n, Wq, T, hT⟩ := c.φ.model.isPartialQuadrant
  -- the openness for each pair of branches
  have hopen : ∀ a i, ∃ Wa : Set A.Obj, IsOpen Wa ∧ x ∈ Wa ∧ ∀ y : A.X.PObj.Level 1,
      A.X.PObj.levelVal 1 y ∈ Wa →
        f (A.X.PObj.levelVal 1 y) = s₀ a (A.X.PObj.levelVal 1 y) →
          BranchOnto f (s₀ a) (N₁ a) (S i) (fun j => (hS i j).1) y := by
    intro a i
    by_cases hfa : f x = s₀ a x
    · have hsubO : c.φ.source ⊆ O₂ := hsubM.trans hMO₂
      let d : LocalLinData A Λ₀ x₀ := ⟨O₂, hO₂, k₀, s₀, σ₀, hrep₀, c, hc.1, hsubO, hxc⟩
      have hL : toIntr c hxc (subDeriv c f (s₀ a) (levelLift c.φ 1 x)) ∈
          (linearization f Λ₀ x₀).support := by
        rw [linearization_eq hf d]
        exact (mem_support_linSumIntr_iff hsecf hrep₀.1 (fun b => (hrep₀.2.1 b).1) hsubO hxc
          _).2 ⟨a, hfa.symm, rfl⟩
      have hGP : c.IsParamGP (subSec f (ŝ a) univ) (S i) T := by
        refine (isParamGP_subSec_iff_onto hft (hrep₀.2.1 a) (hŝ a) (hN₁O a) (heq a)
          (fun j => (hS i j).1) hc.1 (hsubM.trans (hMN a)) hxc hφ0c hfa T).2 fun w => ?_
        obtain ⟨v, hv, τ, hτ⟩ := hon _ hL c.φ c.isChart hxc n Wq T hT i w
        refine ⟨v, hv, τ, ?_⟩
        rw [← hτ]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        exact Subtype.ext (hMS i j x hxM)
      exact exists_open_onto_branch hft (hrep₀.2.1 a) (hŝ a) (hN₁O a) (heq a) hX (hN₁ a)
        (hS i) hfa hc (hsubM.trans (hMN a)) hxc hφ0c T hT hGP
    · exact ⟨{y ∈ O₂ | f y ≠ s₀ a y}, isOpen_sep_ne hfc hO₂ (hrep₀.2.1 a).continuousOn,
        ⟨hxO₂, hfa⟩, fun y hy h => absurd h hy.2⟩
  choose Wa hWao hxWa hWa using hopen
  refine ⟨(⋂ a, ⋂ i, Wa a i) ∩ M,
    (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite (hWao a)).inter hM,
    ⟨mem_iInter.2 fun a => mem_iInter.2 (hxWa a), hxM⟩, fun y hyW hpos => ?_⟩
  have hys : A.X.PObj.levelVal 1 y ∈ A.X.PObj.smoothSet := mem_smoothSet_of_pos hft hΛ₀ hpos
  obtain ⟨-, c₁, hc₁, hyc₁, hφ1, -⟩ := hft.germTame _ hys
  set c' := c₁.restrictInter hM with hc'def
  have hc' : A.B.IsTameChart c' := hc₁.restrictInter hM
  have hsub' : c'.φ.source ⊆ M := c₁.restrictInter_source_subset hM
  have hyc' : A.X.PObj.levelVal 1 y ∈ c'.φ.source := ⟨hyc₁, hyW.2⟩
  have hφ1' : c'.φ (A.X.PObj.levelVal 1 y) = 0 := hφ1
  obtain ⟨n', Wq', T', hT'⟩ := c'.φ.model.isPartialQuadrant
  have hsubO : c'.φ.source ⊆ O₂ := hsub'.trans hMO₂
  refine ⟨O₁, k, s, σ, hs, hO₁, hyW.2.1.1, hrep, ?_⟩
  intro L hL φ hφ hyφ m V Tφ hTφ i w
  let d : LocalLinData A Λ₀ y := ⟨O₂, hO₂, k₀, s₀, σ₀, hrep₀, c', hc'.1, hsubO, hyc'⟩
  rw [linearization_eq hf d] at hL
  obtain ⟨a, hay, rfl⟩ := (mem_support_linSumIntr_iff hsecf hrep₀.1
    (fun b => (hrep₀.2.1 b).1) hsubO hyc' L).1 hL
  obtain ⟨u, hu, τ, hτ⟩ := hWa a i y (mem_iInter.1 (mem_iInter.1 hyW.1 a) i) hay.symm c' hc'
    (hsub'.trans (hMN a)) hyc' hφ1' n' Wq' T' hT' w
  refine ⟨u, ?_, τ, ?_⟩
  · rw [reducedTangentFiber_eq (hφ := hφ) (hx := hyφ) (T := Tφ) (hψ := c'.isChart)
      (hx' := hyc') (T' := T') hTφ hT']
    exact hu
  · rw [← hτ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact Subtype.ext (hMS i j _ hyW.2).symm

end SBLocalization

end Polyfold

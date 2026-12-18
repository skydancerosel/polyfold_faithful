import GWMemoir.P1OrChartCov

/-!
# Continuous orientations over a contractible M-polyfold

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 6.6.12, Theorem 6.6.17 and the
remarks after it (p. 275), for the orientation of the Cauchy–Riemann section on the nodal charts
of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (option (B), B1 and B3 of the orientation for Theorem 1.12 of the memoir).
Nothing here is special to `ℙ¹`.

Let `π_f : O_f → X_∞` be the orientation bundle of an sc-Fredholm section `f` with the topology
of Theorem 6.6.17 (`orTopology L`), with two-point fibres.  If `X_∞` contracts to a point `x₀`
(a homotopy `H` with `H₁ = id`, `H₀ ≡ x₀`, `H_t(x₀) = x₀`), then every element of `Or_{x₀}^f`
extends to a continuous orientation over `X`, and the extension is unique.

* `P1onContr PX`: such a contraction of `X_∞`;
  `P1onContr.pathConnectedSpace`, `P1onContr.preconnectedSpace`: `X_∞` is path connected.
* **`p1on_exists_contOr`**: every `a ∈ Or_{x₀}^f` is the value at `x₀` of a continuous
  orientation over `X` (`OrCov.exists_isContOrOn_univ_of_homotopy`; `x ↦ (x₀, a)` is constant).
* **`p1on_contOr_eq_of_eq`**: two continuous orientations over `X` which agree at one smooth
  point agree at every smooth point.
* **`p1on_contOr_eqOn`**: a continuous orientation over `X` and a continuous orientation over an
  open `U` whose smooth part is preconnected agree on `U_∞` as soon as they agree at one point of
  `U_∞`.
* **`p1on_exists_contOr_eqOn`**: for a continuous orientation `o'` over an open `U` with `U_∞`
  preconnected there is a continuous orientation over `X` equal to `o'` on `U_∞` (the extension
  through `x₀`, or its opposite).
-/

set_option linter.unusedSectionVars false

open Set Function Topology

noncomputable section

namespace GWMemoir

open Polyfold

universe u v

/-! ## 1. Contractions of `X_∞` -/

section Contr

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]

/-- **A contraction of `X_∞` to a point** `x₀`: `H : [0, 1] × X_∞ → X_∞` continuous with
`H(1, x) = x`, `H(0, x) = x₀` and `H(t, x₀) = x₀`. -/
structure P1onContr (PX : MPolyfold X) where
  /-- The homotopy. -/
  H : C(unitInterval × PX.SmoothLevel, PX.SmoothLevel)
  /-- The point. -/
  x₀ : PX.SmoothLevel
  one : ∀ x, H (1, x) = x
  zero : ∀ x, H (0, x) = x₀
  stat : ∀ t, H (t, x₀) = x₀

variable {PX : MPolyfold X}

/-- The path `t ↦ H(t, x)` from `x₀` to `x`. -/
def P1onContr.path (K : P1onContr PX) (x : PX.SmoothLevel) : Path K.x₀ x where
  toFun t := K.H (t, x)
  continuous_toFun := K.H.continuous.comp (continuous_id.prodMk continuous_const)
  source' := K.zero x
  target' := K.one x

/-- **`X_∞` is path connected** when it contracts to a point. -/
theorem P1onContr.pathConnectedSpace (K : P1onContr PX) : PathConnectedSpace PX.SmoothLevel :=
  ⟨⟨K.x₀⟩, fun x y => ⟨(K.path x).symm.trans (K.path y)⟩⟩

/-- **`X_∞` is preconnected** when it contracts to a point. -/
theorem P1onContr.preconnectedSpace (K : P1onContr PX) : PreconnectedSpace PX.SmoothLevel :=
  have := K.pathConnectedSpace
  inferInstance

end Contr

/-! ## 2. Continuous orientations over a contractible `X` -/

section Or

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {hf : B.IsScFredholmSection f}
  (L : LocalTransport PX fun x hs => Orx f hf x hs)

/-- **Every element of `Or_{x₀}^f` extends to a continuous orientation over `X`**, when `X_∞`
contracts to `x₀` (homotopy lifting for the covering `π_f`). -/
theorem p1on_exists_contOr (K : P1onContr PX) (h2 : IsTwoPointed f hf)
    (a : Orx f hf (PX.smoothVal K.x₀) (PX.smoothVal_mem K.x₀)) :
    ∃ o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy, IsContOrOn L univ o ∧
      o (PX.smoothVal K.x₀) (PX.smoothVal_mem K.x₀) = a := by
  classical
  let o₀ : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy := fun y hy =>
    if h : y = PX.smoothVal K.x₀ then by subst h; exact a else (h2 y hy).choose
  have ho₀ : o₀ (PX.smoothVal K.x₀) (PX.smoothVal_mem K.x₀) = a := by
    simp only [o₀, dif_pos rfl]
  have hc : @Continuous _ _ _ (orTopology L) fun x => orSec o₀ (K.H (0, x)) := by
    have e : (fun x => orSec o₀ (K.H (0, x))) = fun _ => orSec o₀ K.x₀ :=
      funext fun x => by rw [K.zero x]
    rw [e]
    exact @continuous_const _ _ _ (orTopology L) _
  obtain ⟨o, ho, hagr⟩ := OrCov.exists_isContOrOn_univ_of_homotopy L h2 K.H K.one o₀ hc
  exact ⟨o, ho, (hagr K.x₀ K.stat).trans ho₀⟩

/-- **Uniqueness**: over a contractible `X`, two continuous orientations which agree at one smooth
point agree at every smooth point. -/
theorem p1on_contOr_eq_of_eq (K : P1onContr PX)
    {o o' : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy} (ho : IsContOrOn L univ o)
    (ho' : IsContOrOn L univ o') {x₁ : PX.SmoothLevel}
    (h₁ : o (PX.smoothVal x₁) (PX.smoothVal_mem x₁) = o' (PX.smoothVal x₁) (PX.smoothVal_mem x₁))
    (x : PX.SmoothLevel) :
    o (PX.smoothVal x) (PX.smoothVal_mem x) = o' (PX.smoothVal x) (PX.smoothVal_mem x) :=
  have := K.preconnectedSpace
  OrCov.isContOrOn_univ_eq_of_eq L ho ho' h₁ x

/-- **Agreement on a preconnected open set**: a continuous orientation over `X` and one over an
open `U` with `U_∞` preconnected agree on `U_∞` as soon as they agree at one point of `U_∞`. -/
theorem p1on_contOr_eqOn {U : Set X} {o o' : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy}
    (ho : IsContOrOn L univ o) (ho' : IsContOrOn L U o')
    (hU : IsPreconnected (PX.smoothVal ⁻¹' U)) {x₁ : PX.SmoothLevel}
    (hx₁ : PX.smoothVal x₁ ∈ U)
    (h₁ : o (PX.smoothVal x₁) (PX.smoothVal_mem x₁) = o' (PX.smoothVal x₁) (PX.smoothVal_mem x₁))
    {x : PX.SmoothLevel} (hx : PX.smoothVal x ∈ U) :
    o (PX.smoothVal x) (PX.smoothVal_mem x) = o' (PX.smoothVal x) (PX.smoothVal_mem x) :=
  OrCov.prop_of_preconnected' hU
    (fun z : PX.SmoothLevel => o (PX.smoothVal z) (PX.smoothVal_mem z) =
      o' (PX.smoothVal z) (PX.smoothVal_mem z))
    (fun _ hy => (ho.eventually_iff ho' (mem_univ _) hy).mono fun _ h => h.2.2) hx₁ hx h₁

/-- **Extension of a continuous orientation from a preconnected open set**: over a contractible
`X`, for a continuous orientation `o'` over an open `U` with `U_∞` preconnected there is a
continuous orientation over `X` equal to `o'` at every smooth point of `U`. -/
theorem p1on_exists_contOr_eqOn (K : P1onContr PX) (h2 : IsTwoPointed f hf) {U : Set X}
    {o' : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy} (ho' : IsContOrOn L U o')
    (hU : IsPreconnected (PX.smoothVal ⁻¹' U)) :
    ∃ o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy, IsContOrOn L univ o ∧
      ∀ x : PX.SmoothLevel, PX.smoothVal x ∈ U →
        o (PX.smoothVal x) (PX.smoothVal_mem x) = o' (PX.smoothVal x) (PX.smoothVal_mem x) := by
  obtain ⟨a, -, -, -⟩ := h2 _ (PX.smoothVal_mem K.x₀)
  obtain ⟨o, ho, -⟩ := p1on_exists_contOr L K h2 a
  by_cases hne : ∃ x₁ : PX.SmoothLevel, PX.smoothVal x₁ ∈ U
  · obtain ⟨x₁, hx₁⟩ := hne
    by_cases h₁ : o (PX.smoothVal x₁) (PX.smoothVal_mem x₁) =
        o' (PX.smoothVal x₁) (PX.smoothVal_mem x₁)
    · exact ⟨o, ho, fun x hx => p1on_contOr_eqOn L ho ho' hU hx₁ h₁ hx⟩
    · have hoo := ho.other L h2
      refine ⟨_, hoo, fun x hx => p1on_contOr_eqOn L hoo ho' hU hx₁ ?_ hx⟩
      exact ((eq_orOther_iff h2 _ _).2 (Ne.symm h₁)).symm
  · exact ⟨o, ho, fun x hx => (hne ⟨x, hx⟩).elim⟩

end Or

end GWMemoir

import SFT.Invariance.PathSameRead

/-!
# The readings of the transports of all orientations at a point

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.6, Lemma 6.6.4 and Theorem 6.6.8.

* `PathData.orAt_apply`: the orientation at the operator `T_q`.
* `PathData.ReadsFrom`: the reading at `γ(b)` of the transport of `o` along `γ|[0, b]` is `r(o)`, for all orientations `o` at the point `y = γ(0)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint GWMemoir

noncomputable section

namespace SFT.Orientation

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]

namespace PathData

variable (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough)
  {c : StrongBundleChart PX P} {hc : B.IsChart c} {γ : (Fin 1 → ℝ) → X} {hγ : ∀ q, γ q ∈ c.φ.source} (D : PathData hft.toIsScFredholmSection c hc γ hγ) (hs : ∀ q, γ q ∈ PX.smoothSet)

/-- The orientation at the operator `T_q`. -/
theorem orAt_apply (q : Icc (0 : Fin 1 → ℝ) 1) (o : (chartPtOf c hc (hγ q) (hs q)).Or f hft.toIsScFredholmSection) (hS : (D.op hs q).1 ∈ (chartPtOf c hc (hγ q) (hs q)).linSet f) : D.orAt hs q o = o.1 ⟨(D.op hs q).1, hS⟩ := rfl

/-- **The reading at `γ(b)` of the transport of `o` along `γ|[0, b]` is `r(o)`**, for all orientations `o` at `y = γ(0)`. -/
def ReadsFrom (b : Icc (0 : Fin 1 → ℝ) 1) {C K : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {y : X} (hy : y ∈ PX.smoothSet) (r : Orx f hft.toIsScFredholmSection y hy → Or (zeroCK C K)) {𝒮₁ : Stab (chartPtOf c hc (hγ b) (hs b)).T (chartPtOf c hc (hγ b) (hs b)).K C K} (g₁ : 𝒮₁.Good (D.op hs b)) : Prop :=
  ∀ (hγg : (rnPolyfold 1).IsScSmoothMap PX fun q => γ (q 0 • (b : Fin 1 → ℝ))) (h₀ : γ (pt1 0 0 • (b : Fin 1 → ℝ)) = y) (h₁ : γ (pt1 1 0 • (b : Fin 1 → ℝ)) = γ b) (o : Orx f hft.toIsScFredholmSection y hy),
    Stab.read g₁ (D.orAt hs b (toChartOr hft.toIsScFredholmSection (hs b) c hc (hγ b) ((orLocalTransport hX hbump hft hsec).transport (fun q => γ (q 0 • (b : Fin 1 → ℝ))) hγg h₀ h₁ hy (hs b) o))) = r o

variable {hX hbump hft hsec D hs}

/-- `SameRead` in the form `ReadsFrom`. -/
theorem SameRead.readsFrom {b : Icc (0 : Fin 1 → ℝ) 1} {C K : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {𝒮₀ : Stab (chartPtOf c hc (hγ (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))).T (chartPtOf c hc (hγ (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))).K C K} {𝒮₁ : Stab (chartPtOf c hc (hγ b) (hs b)).T (chartPtOf c hc (hγ b) (hs b)).K C K}
    {g₀ : 𝒮₀.Good (D.op hs par0)} {g₁ : 𝒮₁.Good (D.op hs b)} (h : D.SameRead hX hbump hft hsec hs b g₀ g₁) {r : Orx f hft.toIsScFredholmSection (γ par0) (hs par0) → Or (zeroCK C K)}
    (hr : ∀ o, r o = Stab.read g₀ (D.orAt hs par0 (toChartOr hft.toIsScFredholmSection (hs par0) c hc (hγ par0) o))) : D.ReadsFrom hX hbump hft hsec hs b (hs par0) r g₁ :=
  fun hγg h₀ h₁ o => (h hγg h₀ h₁ o).trans (hr o).symm

end PathData

end SFT.Orientation

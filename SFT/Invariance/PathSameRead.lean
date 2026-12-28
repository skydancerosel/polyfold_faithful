import SFT.Invariance.PathReadSub
import SFT.Invariance.StabColumns

/-!
# Equal readings along a path, as a relation

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.6, Lemma 6.6.4 and Theorem 6.6.8.

* `PathData.SameRead`: the orientations at `γ(0)` and their transports along `γ|[0, b]` have the same reading in the stabilizations `𝒮₀` and `𝒮_b`.
* `PathData.SameRead.mapC`: this does not depend on the coordinates of the columns.
* **`PathData.eventually_sameRead`**, **`eventually_sameRead_strong`**: it holds near `0` for given independent columns, with a constant condition and with conditions which are continuous for each vector.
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

/-- **The orientations at `γ(0)` and their transports along `γ|[0, b]` have the same reading.** -/
def SameRead (b : Icc (0 : Fin 1 → ℝ) 1) {C K : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {𝒮₀ : Stab (chartPtOf c hc (hγ (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))).T (chartPtOf c hc (hγ (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))).K C K} {𝒮₁ : Stab (chartPtOf c hc (hγ b) (hs b)).T (chartPtOf c hc (hγ b) (hs b)).K C K}
    (g₀ : 𝒮₀.Good (D.op hs par0)) (g₁ : 𝒮₁.Good (D.op hs b)) : Prop :=
  ∀ (hγg : (rnPolyfold 1).IsScSmoothMap PX fun q => γ (q 0 • (b : Fin 1 → ℝ))) (h₀ : γ (pt1 0 0 • (b : Fin 1 → ℝ)) = γ par0) (h₁ : γ (pt1 1 0 • (b : Fin 1 → ℝ)) = γ b) (o : Orx f hft.toIsScFredholmSection (γ par0) (hs par0)),
    Stab.read g₁ (D.orAt hs b (toChartOr hft.toIsScFredholmSection (hs b) c hc (hγ b) ((orLocalTransport hX hbump hft hsec).transport (fun q => γ (q 0 • (b : Fin 1 → ℝ))) hγg h₀ h₁ (hs par0) (hs b) o))) =
      Stab.read g₀ (D.orAt hs par0 (toChartOr hft.toIsScFredholmSection (hs par0) c hc (hγ par0) o))

variable {hX hbump hft hsec D hs}

theorem SameRead.mapC {b : Icc (0 : Fin 1 → ℝ) 1} {C C' K : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] [CompleteSpace C'] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
    {𝒮₀ : Stab (chartPtOf c hc (hγ (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))).T (chartPtOf c hc (hγ (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))).K C K} {𝒮₁ : Stab (chartPtOf c hc (hγ b) (hs b)).T (chartPtOf c hc (hγ b) (hs b)).K C K}
    {g₀ : 𝒮₀.Good (D.op hs par0)} {g₁ : 𝒮₁.Good (D.op hs b)} (h : D.SameRead hX hbump hft hsec hs b g₀ g₁) (V : C' ≃L[ℝ] C) (g₀' : (𝒮₀.mapC V).Good (D.op hs par0)) (g₁' : (𝒮₁.mapC V).Good (D.op hs b)) : D.SameRead hX hbump hft hsec hs b g₀' g₁' :=
  fun hγg h₀ h₁ o => Stab.read_mapC_eq V g₁' g₀' (h hγg h₀ h₁ o)

variable (hX hbump hft hsec D hs)

include hX hbump hsec in
/-- A selection of the sections which is independent at `γ(0)` and spans with `T₀`. -/
theorem exists_independent_par0 (hγc : Continuous γ) : ∃ (m : ℕ) (j : Fin m → Fin D.k), Injective (D.phiSub hs j par0) ∧ Surjective ((D.op hs par0).1.coprod (D.phiSub hs j par0)) := by
  have h := D.eventually_read_sub hX hbump hft hsec hγc hs
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1⟩

/-- **Equal readings near `0`**, for given independent columns. -/
theorem eventually_sameRead (hγc : Continuous γ) {m : ℕ} (j : Fin m → Fin D.k) (hinj : Injective (D.phiSub hs j par0)) (hsurj : Surjective ((D.op hs par0).1.coprod (D.phiSub hs j par0))) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {π : c.φ.model.E 0 →L[ℝ] K} (h : (D.stabSub hs j π par0).Good (D.op hs par0)) :
    ∀ᶠ b in 𝓝 par0, ∃ h' : (D.stabSub hs j π b).Good (D.op hs b), D.SameRead hX hbump hft hsec hs b h h' := D.eventually_read_sub_of hX hbump hft hsec hγc hs j hinj hsurj h

/-- **Equal readings near `0`**, for given independent columns and strongly continuous conditions. -/
theorem eventually_sameRead_strong (hγc : Continuous γ) {m : ℕ} (j : Fin m → Fin D.k) (hinj : Injective (D.phiSub hs j par0)) (hsurj : Surjective ((D.op hs par0).1.coprod (D.phiSub hs j par0))) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {π : (Fin 1 → ℝ) → c.φ.model.E 0 →L[ℝ] K} (hπ : ∀ v, Continuous fun q => π q v)
    (h : (D.stabSub hs j (π (par0 : Icc (0 : Fin 1 → ℝ) 1)) par0).Good (D.op hs par0)) : ∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in 𝓝 par0, ∃ h' : (D.stabSub hs j (π b) b).Good (D.op hs b), D.SameRead hX hbump hft hsec hs b h h' :=
  D.eventually_read_sub_strong hX hbump hft hsec hγc hs j hinj hsurj hπ h

end PathData

end SFT.Orientation

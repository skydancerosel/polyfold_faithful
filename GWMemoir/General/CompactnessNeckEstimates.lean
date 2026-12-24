import GWMemoir.General.CompactnessNeckReadings

/-!
# The estimates on long necks which define the convergence in good families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.2 and Proposition 4.9.

Let `f_n` be maps on the necks `|c_n| < |z| ≤ 1`, `c_n → 0`, and let `F` be a map on the disc.  The convergence of stable maps
in the coordinates of a good family uses four properties of `f_n → F` on the necks: the ends of the necks are mapped near `F(0)`,
the maps have values in the charts which contain the image of `F`, the reading of `F` decays, and the derivatives of the
differences of the readings tend to zero with every weight `ν < 2π`.  The almost complex structure does not occur in them.
Holomorphic maps without loss of energy satisfy them.

* `NeckEstimates`: the four properties;
* **`NeckMaps.estimates`**: `J`-holomorphic maps on long necks without loss of energy have them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

variable (E) in
/-- **The estimates for maps `f_n` on long necks** with the limit `F`. -/
structure NeckEstimates (c : ℕ → ℂ) (f : ℕ → ℂ → Q) (F : ℂ → Q) : Prop where
  /-- the parts `s ≥ S` of the necks are mapped near `F(0)` -/
  exists_values : ∀ {O : Set Q}, O ∈ 𝓝 (F 0) →
    ∃ S : ℝ, 0 < S ∧ ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, S ≤ p.1 → p.1 ∈ NeckMaps.range c n → f n (expPolar p) ∈ O
  /-- the maps have values in the domain of a chart which contains the image of `F`, and are smooth -/
  eventually_source : ∀ {ψ : OpenPartialHomeomorph Q E}, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
    (∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ ψ.source) → ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ NeckMaps.range c n →
      f n (expPolar p) ∈ ψ.source ∧ ContDiffAt ℝ ∞ (fun p => ψ (f n (expPolar p))) p
  /-- the reading of the limit -/
  reading : ∀ {ψ : OpenPartialHomeomorph Q E}, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
    (∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ ψ.source) → ∀ {μ : ℝ}, μ ≤ 2 * Real.pi →
      NeckReading μ (fun p => ψ (F (expPolar p))) (ψ (F 0))
  /-- the derivatives of the differences are small with every weight `ν < 2π` -/
  small : ∀ {ψ : OpenPartialHomeomorph Q E}, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
    (∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ ψ.source) → ∀ {ν : ℝ}, 0 ≤ ν → ν < 2 * Real.pi → ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ NeckMaps.range c n →
        ‖iteratedFDeriv ℝ (k + 1) (fun p => ψ (f n (expPolar p)) - ψ (F (expPolar p))) p‖ ≤ ε * Real.exp (-(ν * p.1))

/-- **`J`-holomorphic maps on long necks**, which converge without loss of energy, satisfy the estimates. -/
theorem NeckMaps.estimates [CompactSpace Q] [T2Space Q] {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}
    {c : ℕ → ℂ} {f : ℕ → ℂ → Q} {F : ℂ → Q} (h : NeckMaps om J c f F) (hJ : IsCompatible om J) : NeckEstimates E c f F where
  exists_values hO := h.exists_values hJ hO
  eventually_source hψ hF := h.eventually_source hψ hF hJ
  reading hψ hF _ hμ := h.reading hψ hF hμ
  small hψ hF _ hν hν' k ε hε := h.small hψ hF hJ hν hν' k ε hε

end GWMemoir.General

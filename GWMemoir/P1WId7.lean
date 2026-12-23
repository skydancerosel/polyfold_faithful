import GWMemoir.P1WId5
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The continuous representative of a map given almost everywhere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7): the forms of
class `H²_loc`.  The representatives in blocks see a form almost everywhere only; this file
constructs from it the continuous one.

* `p1wi_ae_change`: a property which holds almost everywhere near a point in one local
  parametrization of the surface holds almost everywhere near the point in every other one;
* `P1WiEss k f y`: near `y` the map `f` agrees almost everywhere with a map which is continuous
  near `y` and of class `k` at `y`; `p1wi_ess_of_par`: this can be tested in a parametrization;
* `p1wiEl f`: the essential limit of `f`; **`p1wi_el`**: it is continuous near `y`, of class `k`
  at `y`, and equal to `f` almost everywhere near `y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Null sets and changes of parametrization -/

section Null

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M]
  {τ τ' : ℝ × ℝ → M} {ρ ρ' : M → ℝ × ℝ} {v₀ v₁ : ℝ × ℝ}

/-- **A property which holds almost everywhere near a point in one parametrization** holds almost
everywhere near this point in every parametrization. -/
theorem p1wi_ae_change (P : P1WiPar τ ρ v₀) (P' : P1WiPar τ' ρ' v₁) (h : τ v₀ = τ' v₁)
    {p : M → Prop} (hp : ∀ᶠ v in 𝓝 v₀ ⊓ ae volume, p (τ v)) :
    ∀ᶠ v in 𝓝 v₁ ⊓ ae volume, p (τ' v) := by
  obtain ⟨h0, hev⟩ := P.change P' h
  obtain ⟨U, hU, t, ht, hUt⟩ := Filter.eventually_inf.1 hp
  have hc : Tendsto (ρ ∘ τ') (𝓝 v₁) (𝓝 v₀) := by
    have h1 : ContinuousAt (ρ ∘ τ') v₁ := hev.self_of_nhds.1.continuousAt
    have h2 := h1.tendsto
    rwa [Function.comp_apply, h0] at h2
  set N : Set (ℝ × ℝ) := {x | x ∉ t ∧ DifferentiableAt ℝ (ρ' ∘ τ) x}
  have hN : volume N = 0 := measure_mono_null (fun x hx => hx.1) (mem_ae_iff.1 ht)
  have hN' : volume ((ρ' ∘ τ) '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun x hx => hx.2.differentiableWithinAt) hN
  refine Filter.eventually_inf.2 ⟨_, hev.and (hc.eventually hU), ((ρ' ∘ τ) '' N)ᶜ,
    compl_mem_ae_iff.2 hN', ?_⟩
  rintro v ⟨⟨h1, h2⟩, h3⟩
  have h4 : ρ (τ' v) ∈ t := by
    by_contra hn
    exact h3 ⟨ρ (τ' v), ⟨hn, h1.2.2.1⟩, h1.2.1⟩
  have h5 := hUt _ ⟨h2, h4⟩
  rwa [Function.comp_apply, h1.2.2.2.1] at h5

/-- A property which holds almost everywhere near `v₀` does so near all points near `v₀`. -/
lemma p1wi_ae_near {p : ℝ × ℝ → Prop} (hp : ∀ᶠ v in 𝓝 v₀ ⊓ ae volume, p v) :
    ∀ᶠ v₁ in 𝓝 v₀, ∀ᶠ v in 𝓝 v₁ ⊓ ae volume, p v := by
  obtain ⟨U, hU, t, ht, hUt⟩ := Filter.eventually_inf.1 hp
  filter_upwards [eventually_mem_nhds_iff.2 hU] with v₁ hv₁
  exact Filter.eventually_inf.2 ⟨U, hv₁, t, ht, hUt⟩

instance p1wi_neBot (v : ℝ × ℝ) : NeBot (𝓝 v ⊓ ae (volume : Measure (ℝ × ℝ))) := by
  refine Filter.inf_neBot_iff.2 fun {s} hs {t} ht => ?_
  by_contra hn
  have h1 : s ⊆ tᶜ := fun x hx hxt => hn ⟨x, hx, hxt⟩
  exact (Measure.measure_pos_of_mem_nhds volume hs).ne' (measure_mono_null h1 (mem_ae_iff.1 ht))

end Null

/-! ## 2. The charts of `S²` as parametrizations by `ℝ²` -/

/-- The chart of `S²` at `y` as a parametrization by `ℝ × ℝ`. -/
def p1wiTau (y : S2) (v : ℝ × ℝ) : S2 := (extChartAt 𝓘(ℝ, E2) y).symm (sobInv_LE2 v)

/-- Its inverse. -/
def p1wiRho (y x : S2) : ℝ × ℝ := sobInv_LE2.symm (extChartAt 𝓘(ℝ, E2) y x)

lemma p1wi_tau_rho {y x : S2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) y).source) :
    p1wiTau y (p1wiRho y x) = x := by
  rw [p1wiTau, p1wiRho, ContinuousLinearEquiv.apply_symm_apply, (extChartAt 𝓘(ℝ, E2) y).left_inv hx]

lemma p1wi_tau_self (y : S2) : p1wiTau y (p1wiRho y y) = y := p1wi_tau_rho (mem_extChartAt_source y)

/-- The parametrization `τ_y` at every point. -/
theorem p1wi_par_tau (y : S2) (v : ℝ × ℝ) : P1WiPar (p1wiTau y) (p1wiRho y) v := by
  have Q := p1wi_par_chart y (sobInv_LE2 v)
  have hL : Tendsto sobInv_LE2 (𝓝 v) (𝓝 (sobInv_LE2 v)) := sobInv_LE2.continuous.tendsto v
  refine ⟨(hL.eventually Q.smooth).mono fun w hw =>
      hw.comp w sobInv_LE2.contDiff.contMDiff.contMDiffAt,
    Q.smooth_inv.mono fun x hx => sobInv_LE2.symm.contDiff.contMDiff.contMDiffAt.comp x hx,
    (hL.eventually Q.left).mono fun w hw => ?_, Q.right.mono fun x hx => ?_⟩
  · exact (congrArg sobInv_LE2.symm hw).trans (sobInv_LE2.symm_apply_apply w)
  · rw [p1wiTau, p1wiRho, ContinuousLinearEquiv.apply_symm_apply, hx]

/-! ## 3. The essential limit -/

section Ess

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f g : S2 → F} {y : S2}

/-- **Near `y` the map `f` agrees almost everywhere** with a map continuous near `y` and of class
`k` at `y`. -/
def P1WiEss (k : ℕ) (f : S2 → F) (y : S2) : Prop :=
  ∃ G : S2 → F, SobInvHloc k G y ∧ (∀ᶠ x in 𝓝 y, ContinuousAt G x) ∧
    ∀ᶠ v in 𝓝 (p1wiRho y y) ⊓ ae volume, f (p1wiTau y v) = G (p1wiTau y v)

/-- **The property in a parametrization.** -/
theorem p1wi_ess_of_par {τ : ℝ × ℝ → S2} {ρ : S2 → ℝ × ℝ} {v₀ : ℝ × ℝ} (P : P1WiPar τ ρ v₀)
    {g : ℝ × ℝ → F} (hg : SobInvAt saGL k g v₀) (hc : ∀ᶠ v in 𝓝 v₀, ContinuousAt g v)
    (he : ∀ᶠ v in 𝓝 v₀ ⊓ ae volume, f (τ v) = g v) : P1WiEss k f (τ v₀) := by
  have hρ : ρ (τ v₀) = v₀ := P.left.self_of_nhds
  have hρc : Tendsto ρ (𝓝 (τ v₀)) (𝓝 v₀) := by
    have := P.cont_inv.tendsto; rwa [hρ] at this
  refine ⟨g ∘ ρ, ?_, ?_, ?_⟩
  · refine p1wi_fun_change (L := saGL) (L' := sobInv_LE2) P (p1wi_par_chart (τ v₀) _)
      (extChartAt_to_inv (τ v₀)).symm (hg.congr (P.left.mono fun v hv => ?_))
    simp only [Function.comp_apply, hv]
  · filter_upwards [hρc.eventually hc, P.smooth_inv] with x h1 h2
    exact ContinuousAt.comp (g := g) (f := ρ) h1 h2.continuousAt
  · refine p1wi_ae_change (p := fun x => f x = (g ∘ ρ) x) P (p1wi_par_tau _ _)
      (p1wi_tau_self _).symm ?_
    filter_upwards [he, mem_inf_of_left P.left] with v h1 h2
    rw [h1, Function.comp_apply, h2]

/-- **The essential limit** of `f` at `y`. -/
def p1wiEl (f : S2 → F) (y : S2) : F :=
  limUnder (𝓝 (p1wiRho y y) ⊓ ae volume) fun v => f (p1wiTau y v)

/-- The essential limit is the value of a continuous map which agrees almost everywhere. -/
lemma p1wi_el_eq {G : S2 → F} (hG : ContinuousAt G y)
    (h : ∀ᶠ v in 𝓝 (p1wiRho y y) ⊓ ae volume, f (p1wiTau y v) = G (p1wiTau y v)) :
    p1wiEl f y = G y := by
  have h1 : Tendsto (fun v => G (p1wiTau y v)) (𝓝 (p1wiRho y y)) (𝓝 (G y)) := by
    have h2 := (p1wi_par_tau y (p1wiRho y y)).cont.tendsto
    rw [p1wi_tau_self] at h2
    exact hG.tendsto.comp h2
  exact ((h1.mono_left inf_le_left).congr' (h.mono fun v hv => hv.symm)).limUnder_eq

/-- **The essential limit is the continuous representative**: near `y` it is continuous, it is of
class `k` at `y`, and it agrees with `f` almost everywhere in every parametrization. -/
theorem p1wi_el (h : P1WiEss k f y) : SobInvHloc k (p1wiEl f) y ∧
    (∀ᶠ x in 𝓝 y, ContinuousAt (p1wiEl f) x) ∧
    ∀ (τ : ℝ × ℝ → S2) (ρ : S2 → ℝ × ℝ) (v₀ : ℝ × ℝ), P1WiPar τ ρ v₀ → τ v₀ = y →
      ∀ᶠ v in 𝓝 v₀ ⊓ ae volume, f (τ v) = p1wiEl f (τ v) := by
  obtain ⟨G, h1, h2, h3⟩ := h
  have hρc : Tendsto (p1wiRho y) (𝓝 y) (𝓝 (p1wiRho y y)) := by
    have := (p1wi_par_tau y (p1wiRho y y)).cont_inv
    rw [p1wi_tau_self] at this
    exact this
  have h4 : ∀ᶠ x in 𝓝 y, G x = p1wiEl f x := by
    filter_upwards [h2, hρc.eventually (p1wi_ae_near h3),
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y] with x hx hx3 hxs
    refine (p1wi_el_eq hx ?_).symm
    exact p1wi_ae_change (p := fun z => f z = G z) (p1wi_par_tau y (p1wiRho y x))
      (p1wi_par_tau x (p1wiRho x x)) ((p1wi_tau_rho hxs).trans (p1wi_tau_self x).symm) hx3
  refine ⟨p1wi_hloc_congr h1 h4, ?_, fun τ ρ v₀ P hv => ?_⟩
  · filter_upwards [h2, h4.eventually_nhds] with x hx hx'
    exact hx.congr hx'
  · have h5 := p1wi_ae_change (p := fun z => f z = G z) (p1wi_par_tau y (p1wiRho y y)) P
      ((p1wi_tau_self y).trans hv.symm) h3
    have h6 : Tendsto τ (𝓝 v₀) (𝓝 y) := by have := P.cont.tendsto; rwa [hv] at this
    filter_upwards [h5, mem_inf_of_left (h6.eventually h4)] with v h7 h8
    rw [h7]; exact h8

/-- **Two maps continuous at `y` which agree almost everywhere near `y`** agree at `y`. -/
theorem p1wi_eq_of_ae (hf : ContinuousAt f y) (hg : ContinuousAt g y) {τ : ℝ × ℝ → S2}
    {ρ : S2 → ℝ × ℝ} {v₀ : ℝ × ℝ} (P : P1WiPar τ ρ v₀) (hv : τ v₀ = y)
    (h : ∀ᶠ v in 𝓝 v₀ ⊓ ae volume, f (τ v) = g (τ v)) : f y = g y := by
  have h1 : Tendsto τ (𝓝 v₀ ⊓ ae volume) (𝓝 y) := by
    have := P.cont.tendsto; rw [hv] at this; exact this.mono_left inf_le_left
  exact tendsto_nhds_unique (hf.tendsto.comp h1)
    ((hg.tendsto.comp h1).congr' (h.mono fun v h => h.symm))

/-- **A closed condition which holds almost everywhere near `y`** holds at `y`. -/
theorem p1wi_closed_of_ae {C : Set F} (hC : IsClosed C) (hf : ContinuousAt f y) {τ : ℝ × ℝ → S2}
    {ρ : S2 → ℝ × ℝ} {v₀ : ℝ × ℝ} (P : P1WiPar τ ρ v₀) (hv : τ v₀ = y)
    (h : ∀ᶠ v in 𝓝 v₀ ⊓ ae volume, f (τ v) ∈ C) : f y ∈ C := by
  have h1 : Tendsto τ (𝓝 v₀ ⊓ ae volume) (𝓝 y) := by
    have := P.cont.tendsto; rw [hv] at this; exact this.mono_left inf_le_left
  exact hC.mem_of_tendsto (hf.tendsto.comp h1) h

end Ess

end GWMemoir

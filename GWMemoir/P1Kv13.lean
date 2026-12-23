import GWMemoir.P1Kv12

/-!
# The memoir's charts at the smooth maps cover the stable maps without nodes

For the type `S` the local addition is `exp_p(v)` of the unit sphere used for the charts of `Z`
(`ncM_localAddition`), for which `exp_p` is injective on the whole tangent plane.

* `p1kvS_chart`: for this local addition the memoir's chart at a smooth map `u` exists for every
  radius, and it is the chart of `Z` at `u`;
* **`p1kvS_cover`**: every stable map without nodes is isomorphic to a stable map in one of these
  charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B}

/-- **The memoir's chart at a smooth map for the local addition `ncM_localAddition`**, for every
radius. -/
theorem p1kvS_chart (u : P1hsSm) {r : ℝ} (hr : 0 < r) :
    ∃ Ψ, P1kjChartS (B := B) Q ncM_localAddition u r Ψ :=
  ⟨_, r, hr, hr, id, injective_id, rfl, ⟨id, p1hs_id_diffeo _⟩, fun _ => ⟨rfl, HEq.rfl⟩⟩

/-- **The memoir's charts of the type `S` cover the stable maps without nodes.** -/
theorem p1kvS_cover (α : p1hmZCat.Obj) (hα : P1hcForm .sm α.1) :
    ∃ (L : LocalAddition E2 S2) (u : P1hsSm) (r : ℝ), (∃ Ψ, P1kjChartS (B := B) Q L u r Ψ) ∧
      ∀ Ψ, P1kjChartS (B := B) Q L u r Ψ → ∃ q : Ψ.O, Nonempty (StableMap.Iso α.1 (Ψ.obj q).1) := by
  obtain ⟨u, hu⟩ := p1hs_countable
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 α.2
  have hn : α.1.dom.nodes = ∅ := by
    obtain ⟨D, x₀, hd, U, ⟨F⟩⟩ := hα
    cases hd
    have h1 := F.φ.nodes
    have h2 : (U.toMap (P1hcDom.stable P1hcDom.sm)).dom.nodes = ∅ := rfl
    rw [h2] at h1
    exact image_eq_empty.1 h1
  obtain ⟨n, m, z, ⟨f⟩⟩ := hu p1zfd α.1 hg hn hc p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
  refine ⟨ncM_localAddition, u n, m + 1, p1kvS_chart (u n) (Nat.cast_add_one_pos m),
    fun Ψ hΨ => ?_⟩
  obtain ⟨R, hR, hr, τ, hτ, rfl, -, H⟩ := hΨ
  obtain ⟨q1, q2⟩ := H z
  have e : p1hsMap (p1hiCen (u n)) (m + 1) p1zfd z =
      ((p1hiFam (Q := Q) (.sm (u n) R hR)).obj (τ z)).1 :=
    p1kv_stable_ext q1.symm q2.symm
  exact ⟨z, ⟨e ▸ f⟩⟩

end GWMemoir

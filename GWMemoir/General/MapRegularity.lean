import GWMemoir.General.SectionClass
import GWMemoir.P1Jc3

/-!
# The regularity of a stable map, read in charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1 and 1.4, for an
arbitrary noded Riemann surface and an arbitrary target manifold.

The definition of a stable map uses the class `(k, δ)` of Definition 1.1 at the nodal points
(`IsClassNear`) and local `H^k` at the other points (`IsHlocNear`), both read in the preferred charts.
For continuous maps these are the conditions `NodeClass` and `SobInvHloc`, which can be read in every
chart.

* `isHlocNear_iff`: local `H^k` of a continuous map.
* `isClassNear_iff`: the class `(k, δ)` at a point, for a map continuous there.
* **`mapClass_iff`**: `MapClass k δ u` is the regularity required of a stable map.
* `StableMap.mapClass`: the map of a stable map is of class `(k, δ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {k : ℕ} {δ : ℝ} {u : X.S → Q} {x : X.S}

/-! ## 1. Local `H^k` -/

/-- **`IsHlocNear` gives `SobInvHloc`** for continuous maps, on a surface with arbitrary
charts. -/
theorem sobInvHloc_of_isHlocNear (hu : Continuous u)
    (h : X.IsHlocNear (E := E) k u x) :
    SobInvHloc k (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) x := by
  obtain ⟨ε, hε, hmaps, hH⟩ := h
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  set ψ := extChartAt 𝓘(ℝ, E) (u x) with hψ
  set f : E2 → E := fun v => ψ (u (κ.symm v)) with hf
  have hκx : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hfx : ContinuousAt f (κ x) := by
    refine ContinuousAt.comp (g := ψ) ?_ (hu.continuousAt.comp (continuousAt_extChartAt_symm x))
    rw [hκx]; exact continuousAt_extChartAt (u x)
  have hplc : Continuous (X.place x ε) := (sobInv_contDiff_pl sobInv_LE2 (κ x) ε).continuous
  have hVc : ContinuousOn (fun p => f (X.place x ε p)) areaHDisc := fun p hp => by
    have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 16 := hp
    obtain ⟨h1, h2⟩ := hmaps p (by linarith)
    exact (ContinuousAt.comp (g := ψ) (f := fun p => u (κ.symm (X.place x ε p)))
      (continuousAt_extChartAt' h2) (hu.continuousAt.comp
        (ContinuousAt.comp (g := κ.symm) (f := X.place x ε)
          (continuousAt_extChartAt_symm'' h1) hplc.continuousAt))).continuousWithinAt
  have hgood : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood k (sobInv_cut sobInv_LE2 f ℓ (κ x) (ε / 2)) := by
    intro ℓ
    obtain ⟨G, hG, hGe⟩ := p1so_good_of_memH (hH ℓ)
      ((sobInv_contDiff_χ.continuous.continuousOn).mul (ℓ.continuous.comp_continuousOn hVc))
    have hTh : ContDiff ℝ ∞ p1jcTh := by unfold p1jcTh; fun_prop
    have hinv : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 * p.1, 1 / 2 + 2 * (p.2 - 1 / 2)) := by fun_prop
    have hl : ∀ p : ℝ × ℝ, (fun p : ℝ × ℝ => (2 * p.1, 1 / 2 + 2 * (p.2 - 1 / 2))) (p1jcTh p) = p :=
      fun p => by ext <;> simp [p1jcTh] <;> ring
    have hsq : ∀ p ∈ sobInv_K, (p1jcTh p).1 ^ 2 + ((p1jcTh p).2 - 1 / 2) ^ 2 < 1 / 16 := by
      intro p hp
      have h1 : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hp
      simp only [p1jcTh]
      nlinarith
    have hop := sobInv_good_op hG (a := fun _ => (1 : ℝ)) isOpen_univ (subset_univ _)
      hTh.contDiffOn contDiffOn_const (fun p _ p' _ h => by rw [← hl p, ← hl p', h])
      (fun p _ => sobInv_injective_fderiv (hTh.differentiable (by simp) p)
        (hinv.differentiable (by simp) _) (Eventually.of_forall hl))
      fun p hp => sobInv_K_sub (show _ ≤ (1 / 8 : ℝ) by linarith [hsq p hp])
    refine hop.congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ sobInv_K
    · have h1 : p1jcTh p ∈ areaHDisc := hsq p hp
      dsimp only
      rw [hGe h1]
      change sobInv_χ p * 1 * (sobInv_χ (p1jcTh p) * ℓ (f (sobInv_pl sobInv_LE2 (κ x) ε (p1jcTh p)))) = _
      rw [sobInv_χ_eq_one (hsq p hp).le, p1jc_pl_Th, sobInv_cut]
      ring
    · dsimp only
      rw [sobInv_cut, sobInv_χ_eq_zero hp]; ring
  refine sobInv_comp_of_good (L₁ := sobInv_LE2) (ψ := id) (φ := id) (h := fun _ => (1 : ℝ))
    hfx (half_pos hε) hgood rfl (Eventually.of_forall fun y =>
      ⟨contDiffAt_id, contDiffAt_const, rfl, differentiableAt_id⟩) |>.congr ?_
  exact Eventually.of_forall fun y => one_smul ℝ (f y)

/-- **`SobInvHloc` of the chart reading gives `IsHlocNear`**, on a surface with arbitrary charts. -/
theorem isHlocNear_of_sobInvHloc (hu : ContinuousAt u x)
    (h : SobInvHloc k (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) x) :
    X.IsHlocNear (E := E) k u x := by
  set κ := extChartAt 𝓘(ℝ, E2) x with hκdef
  set ψ := extChartAt 𝓘(ℝ, E) (u x) with hψ
  have hκ : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hcs : ContinuousAt κ.symm (κ x) := continuousAt_extChartAt_symm x
  have hsrc : ∀ᶠ y in 𝓝 (κ x), y ∈ κ.target ∧ u (κ.symm y) ∈ ψ.source := by
    have hcc : ContinuousAt (u ∘ κ.symm) (κ x) := by
      refine ContinuousAt.comp ?_ hcs
      rw [hκ]; exact hu
    refine Filter.Eventually.and (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x)
      (hcc.preimage_mem_nhds ((isOpen_extChartAt_source (u x)).mem_nhds ?_))
    simp only [Function.comp, hκ]
    exact mem_extChartAt_source _
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 hsrc
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r₀ := nhdsWithin_le_nhds (gt_mem_nhds hr₀)
  obtain ⟨ε, ⟨hgood, hε, hεr⟩⟩ :=
    (h.2.and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and hev)).exists
  have hε : 0 < ε := hε
  refine ⟨ε, hε, fun p hp => hball ?_, fun ℓ => ?_⟩
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (nodeQ_norm_place_le X x ε hε.le p) ?_
    have := nodeQ_abs_add_lt (p := p) (by linarith)
    have hεr' : ε < r₀ := hεr
    nlinarith
  · have := (hgood ℓ).memH
    convert this using 1
    funext p
    rfl

/-- **Local `H^k` of a continuous map**, read in the chart of `Q` at `u(x)`. -/
theorem isHlocNear_iff (hu : Continuous u) :
    X.IsHlocNear (E := E) k u x ↔ SobInvHloc k (fun y => chartAt E (u x) (u y)) x :=
  ⟨fun h => sobInvHloc_of_isHlocNear hu h, fun h => isHlocNear_of_sobInvHloc hu.continuousAt h⟩

/-! ## 2. The class at a nodal point -/

/-- **The class `(k, δ)` of Definition 1.1** is the class in one holomorphic polar coordinate. -/
theorem isClassNear_iff (hδ : 0 ≤ δ) (hu : Continuous u) :
    X.IsClassNear (E := E) k δ u x ↔ NodeClass k δ (fun y => chartAt E (u x) (u y)) x := by
  have hread : ∀ φ : OpenPartialHomeomorph X.S ℂ, x ∈ φ.source → φ x = 0 →
      ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ φ.target ∧
        u (φ.symm (expPolar p)) ∈ (chartAt E (u x)).source := fun φ hx h0 =>
    exists_polar_mem hx h0 (hu.continuousAt.preimage_mem_nhds
      ((chartAt E (u x)).open_source.mem_nhds (mem_chart_source E (u x))))
  constructor
  · rintro ⟨φ, hφ, s₀, hs, hH⟩
    refine ⟨φ, p1jc_holChart hφ, hφ.1, hφ.2.1, p1wi_end_of hδ (s₀ := s₀) (fun p hp => ?_)
      (fun s t _ => by simp only [expPolar_add_one]) fun ℓ => hH ℓ⟩
    obtain ⟨h1, h2⟩ := hs p hp
    rw [extChartAt_source] at h2
    have h3 : ContinuousAt (fun q => φ.symm (expPolar q)) p :=
      ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm h1) continuous_expPolar.continuousAt
    exact (ContinuousAt.comp (g := chartAt E (u x)) (f := fun q => u (φ.symm (expPolar q)))
      ((chartAt E (u x)).continuousAt h2) (hu.continuousAt.comp h3)).sub continuousAt_const
  · rintro ⟨φ, hφ, hx, h0, s₀, -, -, h3⟩
    obtain ⟨s, hs⟩ := hread φ hx h0
    refine ⟨φ, hφ.isHolChart hx h0, max s₀ s, fun p hp => ?_, fun ℓ => ?_⟩
    · rw [extChartAt_source]; exact hs p ((le_max_right _ _).trans hp)
    · exact (h3 _ (le_max_left _ _) ℓ).memH

/-! ## 3. The regularity of a stable map -/

/-- **`MapClass k δ` is the regularity required of a stable map** (Definition 1.4). -/
theorem mapClass_iff (hk : 3 ≤ k) (hδ : 0 ≤ δ) : MapClass (E := E) k δ u ↔ Continuous u ∧
    (∀ p ∈ X.nodes, ∀ x ∈ p, X.IsClassNear (E := E) k δ u x) ∧
      ∀ x, (∀ p ∈ X.nodes, x ∉ p) → X.IsHlocNear (E := E) k u x := by
  constructor
  · intro h
    refine ⟨h.continuous, fun p hp x hx => ?_, fun x hx => ?_⟩
    · exact (isClassNear_iff hδ h.continuous).2
        ((h.read hk (HolAtlas.chartAt_mem _) (mem_chart_source E _)).2 ⟨p, hp, hx⟩)
    · exact (isHlocNear_iff h.continuous).2
        ((h.read hk (HolAtlas.chartAt_mem _) (mem_chart_source E _)).1 fun ⟨p, hp, h⟩ => hx p hp h)
  · rintro ⟨hu, h1, h2⟩
    exact ⟨hu, fun y => ⟨chartAt E (u y), HolAtlas.chartAt_mem _, mem_chart_source E _,
      fun hy => (isHlocNear_iff hu).1 (h2 y fun p hp h => hy ⟨p, hp, h⟩),
      fun ⟨p, hp, h⟩ => (isClassNear_iff hδ hu).1 (h1 p hp y h)⟩⟩

/-- The map of a stable map is of class `(k, δ)`. -/
theorem StableMap.mapClass {om : SymplecticForm E Q} (hk : 3 ≤ k) (hδ : 0 ≤ δ)
    (α : StableMap om m k δ) : MapClass (E := E) k δ α.u :=
  (mapClass_iff hk hδ).2 ⟨α.continuous, α.nodal, α.regular⟩

end GWMemoir.General

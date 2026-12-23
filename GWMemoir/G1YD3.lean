import GWMemoir.TorusMaps
import GWMemoir.GwIsoGlueReg
import GWMemoir.AreaRClass
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Contractible

/-!
# Maps into the flat torus which lift to `E`: regularity, nodal class, area, null-homotopy

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4), for
the target `Q = E/Λ` (`TorusQ L`) and an arbitrary noded surface `X`.

For a continuous map `f : S → E` the conditions of Definition 1.4 for `π ∘ f : S → E/Λ` and for
`f` agree one by one, because `π` is a translation in the charts of `Q`:

* local class `H^k` (`g1yd_isHlocNear_iff`), the class `(k, δ)` at a nodal point
  (`g1yd_isClassNear_iff`), the area of a component (`g1yd_area_comp`; no differentiability of
  `f` is used).

A map `u : S → E/Λ` is **null-homotopic** (`G1ydNull`) if it is `π ∘ f` for a continuous map
`f : S → E` which is constant on every nodal pair, i.e. if it factors through `E` on the noded
surface `S/~`.

* `g1ydNull_unique`: `f` is unique up to a constant of `Λ`;
* `g1ydNull_iff_pi1`: without nodes and for connected `S` this is triviality on `π₁`;
* `g1ydNull_iff_pi1_node`: for simply connected `S` (the sphere with two points identified) it is
  triviality on the loops of `S/~` which run from one point of a nodal pair to the other;
* `g1ydNull_iff_nullhomotopic`: without nodes it is the existence of a homotopy to a constant map.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev
open Neck
open AreaR

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E)

/-! ## 1. The chart of `E/Λ` along a lift -/

/-- At a point `π v` of its domain the chart of `E/Λ` is `v` up to `Λ`. -/
lemma g1yd_chart_sub_mem (x : TorusQ L) {v : E} (hv : torusPi L v ∈ (torusChart L x).source) :
    torusChart L x (torusPi L v) - v ∈ L.Λ := by
  rw [← torus_pi_eq_zero_iff, map_sub, (torus_chart_spec L x _ hv).2, sub_self]

/-- The chart of `E/Λ` along a continuous map `f` on a preconnected set is `f` plus a constant. -/
lemma g1yd_chart_const {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsPreconnected s)
    {f : T → E} (hf : ContinuousOn f s) (x : TorusQ L)
    (hsrc : ∀ t ∈ s, torusPi L (f t) ∈ (torusChart L x).source) {t₀ : T} (ht₀ : t₀ ∈ s) :
    ∀ t ∈ s, torusChart L x (torusPi L (f t)) =
      f t + (torusChart L x (torusPi L (f t₀)) - f t₀) := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  set g : s → E := fun t => torusChart L x (torusPi L (f t)) - f t with hg
  have hfs : Continuous fun t : s => f t := continuousOn_iff_continuous_domRestrict.1 hf
  have hgc : Continuous g := by
    refine Continuous.sub ?_ hfs
    exact (torusChart L x).continuousOn.comp_continuous ((torus_continuous_pi L).comp hfs)
      fun t => hsrc t t.2
  have hΛ : ∀ a b : s, g a - g b ∈ L.Λ := fun a b =>
    sub_mem (g1yd_chart_sub_mem L x (hsrc a a.2)) (g1yd_chart_sub_mem L x (hsrc b b.2))
  intro t ht
  have := torus_const_of_lattice L hgc hΛ ⟨t, ht⟩ ⟨t₀, ht₀⟩
  simp only [hg] at this
  rw [← this]; abel

/-! ## 2. The local class `H^k` -/

section Hloc

variable {m : ℕ} (X : NodalSurface m) {k : ℕ}

/-- **`π ∘ f` is of class `H^k_loc` at `y`** for `f` of local class `H^k` at `y`, on every noded
surface. -/
theorem g1yd_isHlocNear {f : X.S → E} {y : X.S} (h : SobInvHloc k f y) :
    X.IsHlocNear (E := E) k (torusPi L ∘ f) y := by
  set e := extChartAt 𝓘(ℝ, E2) y with hedef
  set g : E2 → E := f ∘ e.symm with hgdef
  set w := e y with hwdef
  have hgw : g w = f y := by
    simp only [hgdef, hwdef, hedef, Function.comp_apply, extChartAt_to_inv]
  obtain ⟨ρ, hρ, hρg⟩ := Metric.continuousAt_iff.1 h.1 (1 / 4) (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) y).mem_nhds (mem_extChartAt_target y))
  set C := ‖(sobInv_LE2 : (ℝ × ℝ) →L[ℝ] E2)‖
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * C < min ρ r := by
    have ht : Tendsto (fun ε : ℝ => ε * C) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_mul_const C).tendsto (0 : ℝ)
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ht (Iio_mem_nhds (lt_min hρ hr))
  obtain ⟨ε, ⟨hgood, hs⟩, hε⟩ := ((h.2.and hsmall).and self_mem_nhdsWithin).exists
  have hε0 : (0 : ℝ) < ε := hε
  have hpt : ∀ p ∈ sobInv_K, ‖g (sobInv_pl sobInv_LE2 w ε p) - f y‖ < 1 / 4 := by
    intro p hp
    have h1 := sobInv_norm_pl_sub sobInv_LE2 w hp hε0.le
    have h2 := hρg (show dist (sobInv_pl sobInv_LE2 w ε p) w < ρ by
      rw [dist_eq_norm]; exact lt_of_le_of_lt h1 (hs.trans_le (min_le_left _ _)))
    rw [dist_eq_norm] at h2
    rw [← hgw]
    exact h2
  have hpl : ∀ p, X.place y ε p = sobInv_pl sobInv_LE2 w ε p := fun p => sobInv_place_eq X y ε p
  refine ⟨ε, hε0, fun p hp => ⟨?_, ?_⟩, fun ℓ => ?_⟩
  · have hK : p ∈ sobInv_K := le_of_lt hp
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hpl]
    exact (sobInv_norm_pl_sub sobInv_LE2 w hK hε0.le).trans_lt (hs.trans_le (min_le_right _ _))
  · have hK : p ∈ sobInv_K := le_of_lt hp
    rw [extChartAt_source]
    change torusPi L (f (e.symm (X.place y ε p))) ∈ (torusChart L (torusPi L (f y))).source
    rw [hpl]
    exact (torus_chart_pi_near L (hpt p hK)).1
  · set k₀ := torusLift L (torusPi L (f y)) - f y
    have hF : (fun p : ℝ × ℝ => Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) *
        ℓ (extChartAt 𝓘(ℝ, E) ((torusPi L ∘ f) y)
          ((torusPi L ∘ f) ((extChartAt 𝓘(ℝ, E2) y).symm (X.place y ε p))))) =
        fun p => sobInv_cut sobInv_LE2 g ℓ w ε p + sobInv_χ p * ℓ k₀ := by
      funext p
      by_cases hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8
      · rw [torus_extChart]
        simp only [Function.comp_apply]
        rw [hpl]
        change _ * ℓ (torusChart L (torusPi L (f y)) (torusPi L (g (sobInv_pl sobInv_LE2 w ε p)))) =
          _
        rw [(torus_chart_pi_near L (hpt p hp.le)).2, map_add, mul_add]
        rfl
      · have h0 : Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by push Not at hp; linarith)
        simp only [sobInv_cut, sobInv_χ, h0, zero_mul, add_zero]
    rw [hF]
    exact (sobInvGood_add' (hgood ℓ) (sobInvGood_cut_const k (ℓ k₀))).memH

/-- The open disc on which the cut-off of Definition 1.4 lives. -/
def g1ydDisc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8}

lemma g1ydDisc_isOpen : IsOpen g1ydDisc := isOpen_lt (by fun_prop) continuous_const

lemma g1ydDisc_isPreconnected : IsPreconnected g1ydDisc := by
  refine (Convex.isPreconnected fun p hp q hq a b ha hb hab => ?_)
  simp only [g1ydDisc, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at *
  obtain rfl : b = 1 - a := by linarith
  have e : (a * p.1 + (1 - a) * q.1) ^ 2 + (a * p.2 + (1 - a) * q.2 - 1 / 2) ^ 2 =
      a * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) + (1 - a) * (q.1 ^ 2 + (q.2 - 1 / 2) ^ 2) -
        a * (1 - a) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by ring
  rw [e]
  have h1 : 0 ≤ a * (1 - a) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add, sub_zero, one_mul] at *; linarith
  · nlinarith [mul_lt_mul_of_pos_left hp ha', mul_le_mul_of_nonneg_left hq.le hb]

lemma g1ydDisc_center : ((0, 1 / 2) : ℝ × ℝ) ∈ g1ydDisc := by
  simp [g1ydDisc]

lemma g1yd_chi_zero {p : ℝ × ℝ} (hp : p ∉ g1ydDisc) : sobInv_χ p = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  simp only [g1ydDisc, mem_ofPred_eq, not_lt] at hp
  linarith

/-- A continuous map `f : S → E` is of local class `H^k` at `y` if, at one scale `ε > 0` at which
the open disc is placed in the chart, the cut-offs of `f + k₀` are of class `H^k`, for a constant
`k₀`. -/
lemma g1yd_sobInvHloc_aux {f : X.S → E} (hf : Continuous f) {y : X.S} {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ p ∈ g1ydDisc, X.place y ε p ∈ (extChartAt 𝓘(ℝ, E2) y).target) (k₀ : E)
    (hH : ∀ ℓ : E →L[ℝ] ℝ, MemH k 0 fun p => sobInv_χ p *
      ℓ (f ((extChartAt 𝓘(ℝ, E2) y).symm (X.place y ε p)) + k₀)) : SobInvHloc k f y := by
  set e := extChartAt 𝓘(ℝ, E2) y with hedef
  set g : E2 → E := f ∘ e.symm with hgdef
  set w := e y with hwdef
  have hpl : ∀ p, X.place y ε p = sobInv_pl sobInv_LE2 w ε p := fun p => sobInv_place_eq X y ε p
  have hgt : ContinuousOn g e.target := hf.comp_continuousOn (continuousOn_extChartAt_symm y)
  have hgp : ContinuousOn (fun p => g (sobInv_pl sobInv_LE2 w ε p)) g1ydDisc :=
    hgt.comp (sobInv_contDiff_pl _ _ ε).continuous.continuousOn fun p hp => by
      rw [← hpl]; exact hs p hp
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := f) hf.continuousOn
  have hχc : HasCompactSupport sobInv_χ :=
    sobInv_isCompact_K.of_isClosed_subset (isClosed_tsupport _) sobInv_tsupport_χ
  have hgood : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood k (sobInv_cut sobInv_LE2 g ℓ w ε) := by
    intro ℓ
    have hL : MeasureTheory.MemLp (sobInv_cut sobInv_LE2 g ℓ w ε) 2 cyl := by
      have hdom : MeasureTheory.MemLp (fun p => sobInv_χ p * (‖ℓ‖ * C)) 2 cyl :=
        (sobInv_contDiff_χ.continuous.mul continuous_const).memLp_of_hasCompactSupport hχc.mul_right
      refine hdom.mono ?_ (Eventually.of_forall fun p => ?_)
      · have e1 : sobInv_cut sobInv_LE2 g ℓ w ε =
            g1ydDisc.indicator (sobInv_cut sobInv_LE2 g ℓ w ε) := by
          funext p
          by_cases hp : p ∈ g1ydDisc
          · rw [indicator_of_mem hp]
          · rw [indicator_of_notMem hp, sobInv_cut, g1yd_chi_zero hp, zero_mul]
        rw [e1, aestronglyMeasurable_indicator_iff g1ydDisc_isOpen.measurableSet]
        exact ContinuousOn.aestronglyMeasurable
          (sobInv_contDiff_χ.continuous.continuousOn.mul (ℓ.continuous.comp_continuousOn hgp))
          g1ydDisc_isOpen.measurableSet
      · rw [sobInv_cut, norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (ℓ.le_opNorm _).trans ?_
        have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y (mem_univ _))
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hC _ (mem_univ _)) (norm_nonneg _)
    have hF : (fun p : ℝ × ℝ => sobInv_χ p * ℓ (f (e.symm (X.place y ε p)) + k₀)) =
        fun p => sobInv_cut sobInv_LE2 g ℓ w ε p + sobInv_χ p * ℓ k₀ := by
      funext p
      rw [hpl, map_add, mul_add]
      rfl
    have hc := sobInvGood_cut_const k (ℓ k₀)
    have h1 : SobInvGood k fun p => sobInv_cut sobInv_LE2 g ℓ w ε p + sobInv_χ p * ℓ k₀ :=
      sobInvGood_of (hL.add hc.memLp) (hF ▸ hH ℓ)
    have h2 := sobInvGood_add' h1 (sobInvGood_cut_const k (-ℓ k₀))
    refine h2.congr_ae (Eventually.of_forall fun p => ?_)
    simp only; ring
  refine saG_sobInvAt_of_cut ?_ hε hgood
  exact hgt.continuousAt ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))

/-- **For continuous maps into `E`, `H^k_loc` in the sense of Definition 1.4 is the local class
`H^k`**, on every noded surface. -/
theorem g1yd_flat_isHlocNear_iff {f : X.S → E} (hf : Continuous f) (y : X.S) :
    X.IsHlocNear (E := E) k f y ↔ SobInvHloc k f y := by
  refine ⟨?_, gwIsoG_isHlocNear X⟩
  rintro ⟨ε, hε, hs, hH⟩
  refine g1yd_sobInvHloc_aux X hf hε (fun p hp => (hs p hp).1) 0 fun ℓ => ?_
  have := hH ℓ
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, add_zero,
    sobInv_χ] using this

lemma g1yd_place_continuous (y : X.S) (ε : ℝ) : Continuous (X.place y ε) := by
  rw [show X.place y ε = sobInv_pl sobInv_LE2 (extChartAt 𝓘(ℝ, E2) y y) ε from
    funext fun p => sobInv_place_eq X y ε p]
  exact (sobInv_contDiff_pl _ _ ε).continuous

/-- **The lift of a map of class `H^k_loc` is of local class `H^k`**: `f` continuous and `π ∘ f` of
class `H^k_loc` at `y`, on every noded surface. -/
theorem g1yd_sobInvHloc {f : X.S → E} (hf : Continuous f) {y : X.S}
    (h : X.IsHlocNear (E := E) k (torusPi L ∘ f) y) : SobInvHloc k f y := by
  obtain ⟨ε, hε, hs, hH⟩ := h
  have hgp : ContinuousOn (fun p => f ((extChartAt 𝓘(ℝ, E2) y).symm (X.place y ε p))) g1ydDisc :=
    (hf.comp_continuousOn (continuousOn_extChartAt_symm y)).comp
      (g1yd_place_continuous X y ε).continuousOn fun p hp => (hs p hp).1
  obtain ⟨k₀, hk⟩ : ∃ k₀ : E, ∀ p ∈ g1ydDisc, torusChart L (torusPi L (f y))
      (torusPi L (f ((extChartAt 𝓘(ℝ, E2) y).symm (X.place y ε p)))) =
        f ((extChartAt 𝓘(ℝ, E2) y).symm (X.place y ε p)) + k₀ :=
    ⟨_, g1yd_chart_const L g1ydDisc_isPreconnected hgp (torusPi L (f y)) (fun p hp => by
      have := (hs p hp).2
      rw [extChartAt_source] at this
      exact this) g1ydDisc_center⟩
  refine g1yd_sobInvHloc_aux X hf hε (fun p hp => (hs p hp).1) k₀ fun ℓ => ?_
  have hℓ := hH ℓ
  rw [torus_extChart] at hℓ
  refine memH_congr hℓ (Eventually.of_forall fun p => ?_)
  change sobInv_χ p * ℓ (torusChart L (torusPi L (f y))
    (torusPi L (f ((extChartAt 𝓘(ℝ, E2) y).symm (X.place y ε p))))) = _
  by_cases hp : p ∈ g1ydDisc
  · rw [hk p hp]
  · simp only [g1yd_chi_zero hp, zero_mul]

/-- **The local class of `π ∘ f` and of `f` agree** for continuous `f`. -/
theorem g1yd_isHlocNear_iff {f : X.S → E} (hf : Continuous f) (y : X.S) :
    X.IsHlocNear (E := E) k (torusPi L ∘ f) y ↔ SobInvHloc k f y :=
  ⟨g1yd_sobInvHloc L X hf, g1yd_isHlocNear L X⟩

end Hloc

/-! ## 3. The class `(k, δ)` at a nodal point -/

section Class

/-- **A later cut-off on the neck**: `β(s - s₀) F` of class `(k, δ)`, with `F` continuous and
bounded on an open set containing the end `s ≥ s₀`, gives `β(s - s₁) F'` of class `(k, δ)` for
`s₁ ≥ s₀ + 1` and `F' = F` on the end `s ≥ s₁`. -/
theorem g1yd_memH_recut {k : ℕ} {δ M s₀ s₁ : ℝ} (hδ : 0 ≤ δ) (hs : s₀ + 1 ≤ s₁) {F F' : ℂ → ℝ}
    {W : Set ℂ} (hWo : IsOpen W) (hF : ContinuousOn F W)
    (hW : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ W) (hM : 0 ≤ M) (hb : ∀ w ∈ W, |F w| ≤ M)
    (h : MemH k δ fun p => Real.smoothTransition (p.1 - s₀) * F (expPolar p))
    (he : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → F (expPolar p) = F' (expPolar p)) :
    MemH k δ fun p => Real.smoothTransition (p.1 - s₁) * F' (expPolar p) := by
  have hc : Continuous fun p => Real.smoothTransition (p.1 - s₀) * F (expPolar p) :=
    areaRRd_continuous hWo hF hW
  have hbd : ∀ p : ℝ × ℝ, |Real.smoothTransition (p.1 - s₀) * F (expPolar p)| ≤ M := fun p => by
    by_cases hp : s₀ ≤ p.1
    · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      calc _ ≤ 1 * M := mul_le_mul (Real.smoothTransition.le_one _) (hb _ (hW p hp))
            (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, abs_zero]; exact hM
  have := areaQ_memH_mul hδ hc.aestronglyMeasurable hbd h (areaQ_mult_tr s₁ k)
  refine memH_congr this (Eventually.of_forall fun p => ?_)
  by_cases hp : p.1 ≤ s₁
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · have hp' : s₁ ≤ p.1 := (not_le.1 hp).le
    simp only
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ p.1 - s₀), one_mul, he p hp']

variable {m : ℕ} (X : NodalSurface m) {k : ℕ} {δ : ℝ}

/-- Far on the end the lift is close to its value at the node. -/
lemma g1yd_end_close {f : X.S → E} (hf : Continuous f) {x : X.S}
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (s₀ : ℝ) :
    ∃ s₁, s₀ + 1 ≤ s₁ ∧ ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ‖f (X.polar φ p) - f x‖ < 1 / 4 := by
  have hx0 : φ x = 0 := hφ.2.1
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hx0]; exact φ.map_source hφ.1
  have hsymm0 : φ.symm 0 = x := by rw [← hx0]; exact φ.left_inv hφ.1
  have hS : {w : ℂ | ‖f (φ.symm w) - f x‖ < 1 / 4} ∈ 𝓝 (0 : ℂ) := by
    have hc : ContinuousAt (fun w => f (φ.symm w)) 0 :=
      hf.continuousAt.comp (φ.continuousAt_symm h0t)
    have h1 := hc.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 4 by norm_num))
    simp only [hsymm0, dist_eq_norm] at h1
    exact h1
  obtain ⟨s₃, hs₃⟩ := areaR_exists_s_mem hS
  exact ⟨max (s₀ + 1) s₃, le_max_left _ _, fun p hp => hs₃ p ((le_max_right _ _).trans hp)⟩

/-- **`π ∘ f` is of class `(k, δ)` at a nodal point** for `f` continuous of class `(k, δ)`. -/
theorem g1yd_isClassNear (hδ : 0 ≤ δ) {f : X.S → E} (hf : Continuous f) {x : X.S}
    (h : X.IsClassNear (E := E) k δ f x) :
    X.IsClassNear (E := E) k δ (torusPi L ∘ f) x := by
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := h
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at hH
  obtain ⟨s₁, hs₁, hcl⟩ := g1yd_end_close X hf hφ s₀
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := f) hf.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (mem_univ _))
  have h0 := torus_chart_pi_near L (z₀ := f x) (v := f x) (by simp)
  refine ⟨φ, hφ, s₁, fun p hp => ⟨(hs p (by linarith)).1, ?_⟩, fun ℓ => ?_⟩
  · rw [extChartAt_source]
    exact (torus_chart_pi_near L (hcl p hp)).1
  · rw [torus_extChart]
    refine g1yd_memH_recut (F := fun w => ℓ (f (φ.symm w) - f x))
      (F' := fun w => ℓ (torusChart L (torusPi L (f x)) (torusPi L (f (φ.symm w))) -
        torusChart L (torusPi L (f x)) (torusPi L (f x)))) hδ hs₁ φ.open_target
      (ℓ.continuous.comp_continuousOn ((hf.comp_continuousOn φ.continuousOn_symm).sub
        continuousOn_const)) (fun p hp => (hs p hp).1) (M := ‖ℓ‖ * (C + C)) (by positivity)
      (fun w _ => ?_) (hH ℓ) fun p hp => ?_
    · rw [← Real.norm_eq_abs]
      refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_sub_le _ _).trans (add_le_add (hC _ (mem_univ _)) (hC _ (mem_univ _)))
    · rw [h0.2, (torus_chart_pi_near L (z₀ := f x) (v := f (φ.symm (expPolar p))) (hcl p hp)).2,
        add_sub_add_right_eq_sub]

/-- **The lift of a map of class `(k, δ)` at a nodal point is of class `(k, δ)`.** -/
theorem g1yd_isClassNear_lift (hδ : 0 ≤ δ) {f : X.S → E} (hf : Continuous f) {x : X.S}
    (h : X.IsClassNear (E := E) k δ (torusPi L ∘ f) x) :
    X.IsClassNear (E := E) k δ f x := by
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := h
  rw [torus_extChart] at hH
  obtain ⟨s₁, hs₁, hcl⟩ := g1yd_end_close X hf hφ s₀
  have h0 := torus_chart_pi_near L (z₀ := f x) (v := f x) (by simp)
  set c := torusChart L (torusPi L (f x)) with hc
  have hsrc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → torusPi L (f (φ.symm (expPolar p))) ∈ c.source :=
    fun p hp => by
      have := (hs p hp).2
      rw [extChartAt_source] at this
      exact this
  refine ⟨φ, hφ, s₁, fun p hp => ⟨(hs p (by linarith)).1, by
    rw [extChartAt_model_space_eq_id]; trivial⟩, fun ℓ => ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  have hcs : ContinuousOn (fun w => torusPi L (f (φ.symm w))) φ.target :=
    ((torus_continuous_pi L).comp hf).comp_continuousOn φ.continuousOn_symm
  refine g1yd_memH_recut (F := fun w => ℓ (c (torusPi L (f (φ.symm w))) - c (torusPi L (f x))))
    (F' := fun w => ℓ (f (φ.symm w) - f x)) hδ hs₁
    (W := φ.target ∩ (fun w => torusPi L (f (φ.symm w))) ⁻¹' c.source)
    (hcs.isOpen_inter_preimage φ.open_target c.open_source)
    (ℓ.continuous.comp_continuousOn ((c.continuousOn.comp (hcs.mono inter_subset_left)
      fun w hw => hw.2).sub continuousOn_const))
    (fun p hp => ⟨(hs p hp).1, hsrc p hp⟩) (M := ‖ℓ‖ * 1) (by positivity)
    (fun w hw => ?_) (hH ℓ) fun p hp => ?_
  · rw [← Real.norm_eq_abs]
    refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    have h1 := (torus_chart_spec L _ _ hw.2).1
    have h2 := (torus_chart_spec L _ _ h0.1).1
    have h3 := dist_triangle_right (c (torusPi L (f (φ.symm w)))) (c (torusPi L (f x)))
      (torusLift L (torusPi L (f x)))
    rw [torusB, Metric.mem_ball] at h1 h2
    linarith
  · rw [h0.2, (torus_chart_pi_near L (z₀ := f x) (v := f (φ.symm (expPolar p))) (hcl p hp)).2,
      add_sub_add_right_eq_sub]

/-- **The class `(k, δ)` of `π ∘ f` and of `f` at a nodal point agree** for continuous `f`. -/
theorem g1yd_isClassNear_iff (hδ : 0 ≤ δ) {f : X.S → E} (hf : Continuous f) (x : X.S) :
    X.IsClassNear (E := E) k δ (torusPi L ∘ f) x ↔ X.IsClassNear (E := E) k δ f x :=
  ⟨g1yd_isClassNear_lift L X hδ hf, g1yd_isClassNear L X hδ hf⟩

end Class

/-! ## 4. The area -/

section Area

variable {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) {m : ℕ} (X : NodalSurface m)

/-- `T(π ∘ f) = T f` at every point, for `f` continuous (both are `0` where `f` is not
differentiable). -/
theorem g1yd_mfderiv_comp {f : X.S → E} (hf : Continuous f) (y : X.S) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (torusPi L ∘ f) y = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) f y
  · exact torus_mfderiv_comp L h
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt]
    · rfl
    · intro h'
      refine h ?_
      set c := torusChart L (torusPi L (f y))
      set k₀ := torusLift L (torusPi L (f y)) - f y
      have h0 := torus_chart_pi_near L (z₀ := f y) (v := f y) (by simp)
      have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (torusPi L (f y)) :=
        (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := torusPi L (f y)))
          |>.mdifferentiableAt (by simp) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun z => by rw [torus_extChart])
      have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => c (torusPi L (f z))) y :=
        MDifferentiableAt.comp y hc h'
      have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => c (torusPi L (f z)) - k₀) y :=
        h1.sub mdifferentiableAt_const
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hf.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (f y) (show (0 : ℝ) < 1 / 4 by norm_num))] with z hz
      rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hz
      rw [(torus_chart_pi_near L hz).2]
      exact (add_sub_cancel_right _ _).symm

/-- **The area of `π ∘ f` on a component is that of `f`**, for `f` continuous. -/
theorem g1yd_area_comp {f : X.S → E} (hf : Continuous f) (x : X.S) :
    X.area (torusOmega L J₀ hsq hskew) (torusPi L ∘ f) x = X.area (flatOmega L hsq hskew) f x := by
  unfold NodalSurface.area
  congr 1
  funext y
  congr 1
  funext z
  rw [g1yd_mfderiv_comp L X hf z]
  rfl

end Area

/-! ## 5. Null-homotopic maps -/

section Null

variable {m : ℕ} (X : NodalSurface m)

/-- **`u : S → E/Λ` is null-homotopic** on the noded surface `S/~`: it is `π ∘ f` for a continuous
`f : S → E` with equal values at the two points of every nodal pair. -/
def G1ydNull (u : X.S → TorusQ L) : Prop :=
  ∃ f : X.S → E, Continuous f ∧ torusPi L ∘ f = u ∧ ∀ x y, s(x, y) ∈ X.nodes → f x = f y

variable {L X}

lemma G1ydNull.continuous {u : X.S → TorusQ L} (h : G1ydNull L X u) : Continuous u := by
  obtain ⟨f, hf, rfl, -⟩ := h
  exact (torus_continuous_pi L).comp hf

lemma G1ydNull.matching {u : X.S → TorusQ L} (h : G1ydNull L X u) {x y : X.S}
    (hxy : s(x, y) ∈ X.nodes) : u x = u y := by
  obtain ⟨f, -, rfl, hm⟩ := h
  exact congrArg (torusPi L) (hm x y hxy)

/-- Two maps into `E` over the same map into `E/Λ` which are constant on nodal pairs differ by one
constant of `Λ`, on every noded surface (`S/~` is connected). -/
theorem g1ydNull_unique {f f' : X.S → E} (hf : Continuous f) (hf' : Continuous f')
    (hm : ∀ x y, s(x, y) ∈ X.nodes → f x = f y) (hm' : ∀ x y, s(x, y) ∈ X.nodes → f' x = f' y)
    (h : torusPi L ∘ f = torusPi L ∘ f') : ∃ l ∈ L.Λ, f' = fun x => f x + l := by
  have hΛ : ∀ y, f' y - f y ∈ L.Λ := fun y => by
    rw [← torus_pi_eq_zero_iff, map_sub]
    exact sub_eq_zero.2 (congrFun h y).symm
  have := X.connected
  set q : Quot (fun x y : X.S => s(x, y) ∈ X.nodes) → E :=
    Quot.lift (fun y => f' y - f y) fun a b hab => by rw [hm a b hab, hm' a b hab]
  have hq : Continuous q := continuous_quot_lift _ (hf'.sub hf)
  obtain ⟨z⟩ := this.toNonempty
  obtain ⟨x₀, rfl⟩ := Quot.exists_rep z
  refine ⟨f' x₀ - f x₀, hΛ x₀, funext fun x => ?_⟩
  have hc := torus_const_of_lattice L hq (by
    rintro ⟨a⟩ ⟨b⟩; exact sub_mem (hΛ a) (hΛ b)) (Quot.mk _ x) (Quot.mk _ x₀)
  change f' x - f x = f' x₀ - f x₀ at hc
  rw [← hc]; abel

/-- **Null-homotopy is preserved by precomposition** with continuous maps preserving the nodal
pairs, in particular by isomorphisms of noded surfaces. -/
theorem G1ydNull.comp {m' : ℕ} {Y : NodalSurface m'} {u : X.S → TorusQ L} (h : G1ydNull L X u)
    {φ : Y.S → X.S} (hφ : Continuous φ)
    (hn : ∀ x y, s(x, y) ∈ Y.nodes → s(φ x, φ y) ∈ X.nodes) : G1ydNull L Y (u ∘ φ) := by
  obtain ⟨f, hf, rfl, hm⟩ := h
  exact ⟨f ∘ φ, hf.comp hφ, rfl, fun x y hxy => hm _ _ (hn x y hxy)⟩

lemma g1yd_iso_nodes {Y : NodalSurface m} (φ : X.Iso Y) {x y : X.S} (h : s(x, y) ∈ X.nodes) :
    s(φ.φ x, φ.φ y) ∈ Y.nodes := by
  rw [← φ.nodes]; exact ⟨_, h, rfl⟩

lemma g1yd_iso_nodes_symm {Y : NodalSurface m} (φ : X.Iso Y) {x y : Y.S} (h : s(x, y) ∈ Y.nodes) :
    s(φ.φ.symm x, φ.φ.symm y) ∈ X.nodes := by
  rw [← φ.nodes] at h
  obtain ⟨p, hp, hpe⟩ := h
  induction p with
  | h a b =>
    have := congrArg (Sym2.map φ.φ.symm) hpe
    simp only [Sym2.map_mk, Diffeomorph.symm_apply_apply] at this
    rw [← this]; exact hp

end Null

/-! ## 6. Null-homotopy and `π₁` -/

section Pi1

/-- **`π : E → E/Λ` is a covering map.** -/
theorem g1yd_isCoveringMap : IsCoveringMap (torusPi L) := by
  have hd : IsDiscrete (L.Λ : Set E) := by
    refine ⟨?_⟩
    refine DiscreteTopology.of_forall_le_dist (r := 1) one_pos fun x y hxy => ?_
    change 1 ≤ dist x y
    rw [Subtype.dist_eq, dist_eq_norm]
    exact L.sep _ (sub_mem x.2 y.2) (sub_ne_zero.2 fun h => hxy (Subtype.ext h))
  exact (L.Λ.isAddQuotientCoveringMap_of_comm hd).isCoveringMap

variable {L}

/-- **Null-homotopic maps on a surface without nodes** are those which are homotopic to a constant
map. -/
theorem g1ydNull_iff_nullhomotopic {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅)
    {u : X.S → TorusQ L} (hu : Continuous u) :
    G1ydNull L X u ↔ (⟨u, hu⟩ : C(X.S, TorusQ L)).Nullhomotopic := by
  constructor
  · rintro ⟨f, hf, rfl, -⟩
    have h1 : (⟨f, hf⟩ : C(X.S, E)).Nullhomotopic :=
      (id_nullhomotopic E).comp_left (⟨f, hf⟩ : C(X.S, E))
    exact h1.comp_right (⟨torusPi L, torus_continuous_pi L⟩ : C(E, TorusQ L))
  · rintro ⟨c, ⟨H⟩⟩
    obtain ⟨c', rfl⟩ := torus_pi_surjective L c
    have cov := g1yd_isCoveringMap L
    have h0 : ∀ a, H.symm.toContinuousMap (0, a) = torusPi L (ContinuousMap.const X.S c' a) :=
      fun a => H.symm.map_zero_left a
    refine ⟨fun a => cov.liftHomotopy H.symm.toContinuousMap (.const X.S c') h0 (1, a),
      (cov.liftHomotopy _ _ h0).continuous.comp (by fun_prop), funext fun a => ?_, ?_⟩
    · have := congrFun (cov.liftHomotopy_lifts H.symm.toContinuousMap (.const X.S c') h0) (1, a)
      exact this.trans (H.symm.map_one_left a)
    · intro x y h; rw [hX] at h; exact absurd h (Set.notMem_empty _)

/-- **Null-homotopic maps on a connected surface without nodes** (for instance on `S¹ × S¹`) are
those which are trivial on `π₁`. -/
theorem g1ydNull_iff_pi1 {m : ℕ} {X : NodalSurface m} [PathConnectedSpace X.S]
    (hX : X.nodes = ∅) {u : X.S → TorusQ L} (hu : Continuous u) (a₀ : X.S) :
    G1ydNull L X u ↔ ∀ γ : FundamentalGroup X.S a₀,
      FundamentalGroup.map (⟨u, hu⟩ : C(X.S, TorusQ L)) a₀ γ = 1 := by
  have hloc : LocallyPathConnectedSpace X.S := ChartedSpace.locallyPathConnectedSpace E2 X.S
  constructor
  · rintro ⟨f, hf, rfl, -⟩ γ
    have hs : Subsingleton (FundamentalGroup E (f a₀)) := inferInstance
    have h1 : FundamentalGroup.map (⟨torusPi L ∘ f, hu⟩ : C(X.S, TorusQ L)) a₀ γ =
        FundamentalGroup.map (⟨torusPi L, torus_continuous_pi L⟩ : C(E, TorusQ L)) (f a₀)
          (FundamentalGroup.map (⟨f, hf⟩ : C(X.S, E)) a₀ γ) := by
      induction γ using Quotient.inductionOn with
      | h p => rfl
    rw [h1, Subsingleton.elim (FundamentalGroup.map (⟨f, hf⟩ : C(X.S, E)) a₀ γ) 1, map_one]
  · intro h
    obtain ⟨e₀, he⟩ := torus_pi_surjective L (u a₀)
    obtain ⟨F, ⟨-, hF⟩, -⟩ := (g1yd_isCoveringMap L).existsUnique_continuousMap_lifts_of_range_le
      (f := (⟨u, hu⟩ : C(X.S, TorusQ L))) (a₀ := a₀) (e₀ := e₀) he (by
        rintro _ ⟨γ, rfl⟩
        rw [h γ]; exact one_mem _)
    exact ⟨F, F.continuous, hF, fun x y h => by rw [hX] at h; exact absurd h (Set.notMem_empty _)⟩

/-- **Null-homotopic maps on a simply connected surface with nodes** (the sphere with two points
identified): `u` is null-homotopic iff for every path `γ` from one point of a nodal pair to the
other, which is a loop in `S/~`, the loop `u ∘ γ` is contractible in `E/Λ`. -/
theorem g1ydNull_iff_pi1_node {m : ℕ} {X : NodalSurface m} [SimplyConnectedSpace X.S]
    {u : X.S → TorusQ L} (hu : Continuous u) (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) :
    G1ydNull L X u ↔ ∀ x y (h : s(x, y) ∈ X.nodes) (γ : Path x y),
      ((γ.map hu).cast rfl (hm x y h)).Homotopic (Path.refl (u x)) := by
  have hloc : LocallyPathConnectedSpace X.S := ChartedSpace.locallyPathConnectedSpace E2 X.S
  constructor
  · rintro ⟨f, hf, rfl, hn⟩ x y h γ
    have h1 : ((γ.map hf).cast rfl (hn x y h)).Homotopic (Path.refl (f x)) :=
      SimplyConnectedSpace.paths_homotopic _ _
    exact h1.map ⟨torusPi L, torus_continuous_pi L⟩
  · intro h
    obtain ⟨a₀⟩ : Nonempty X.S := inferInstance
    obtain ⟨e₀, he⟩ := torus_pi_surjective L (u a₀)
    have cov := g1yd_isCoveringMap L
    obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts
      (⟨u, hu⟩ : C(X.S, TorusQ L)) a₀ e₀ he
    refine ⟨F, F.continuous, hF, fun x y hxy => ?_⟩
    obtain ⟨γ⟩ : Joined x y := PathConnectedSpace.joined x y
    have hFx : torusPi L (F x) = u x := congrFun hF x
    have h2 := cov.liftPath_apply_one_eq_of_homotopicRel (h x y hxy γ) (F x)
      (by simp [hFx]) (by simp [hFx])
    have e1 := (cov.eq_liftPath_iff' (γ := ((γ.map hu).cast rfl (hm x y hxy)).toContinuousMap)
      (e := F x) (γ_0 := by simp [hFx]) (Γ := F.comp γ.toContinuousMap)).2
      ⟨by funext t; exact congrFun hF (γ t), by simp⟩
    have e2 := (cov.eq_liftPath_iff' (γ := (Path.refl (u x)).toContinuousMap)
      (e := F x) (γ_0 := by simp [hFx]) (Γ := .const _ (F x))).2
      ⟨by funext t; exact hFx, rfl⟩
    have h3 : (F.comp γ.toContinuousMap) 1 = (ContinuousMap.const unitInterval (F x)) 1 := by
      rw [e1, e2]; exact h2
    simpa using h3.symm

end Pi1

end GWMemoir

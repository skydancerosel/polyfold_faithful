import GWMemoir.P1NZeroPos

/-!
# The objects over `a = 0` of the ghost-bubble chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3) and
§3.1 (pp. 66–68), for the ghost-bubble chart of `Z_{0,3}(ℙ¹)` (`GWMemoir.P1NodeGlue`): over the
gluing parameter `a = 0` the point `x ∈ E_{u₀}` gives the map `M_c ∘ exp_{u₀}(η_x)` on
`twoSpheres`.  For `‖x‖` small it is a stable map of class `(3, δ₀)`; `0 < δ₀ < 2π`.

* **`p1nz_exists_area0_sec`**: for small sections represented by a block tuple, the area is
  positive on the main sphere (`p1nzp_exists_area_main`) and `0` on the ghost sphere
  (`p1nza_area_ghost`);
* **`p1nz_exists_area0`**: for every centre `c` there is `r₀ > 0` with
  `P1NArea0 (p1NMap0 L c η_x)` for `‖x‖ < r₀`;
* `P1NZeroRad c r₀`: for `‖x‖ < r₀`, `p1NMap0 L c η_x` satisfies `P1NReg0 δ₀` and `P1NArea0`;
  **`p1nz_exists_rad`**: such an `r₀ > 0` exists for every centre `c` (with
  `p1nz_exists_reg0` of `GWMemoir.P1NZeroReg`); `P1NZeroRad.mono`;
* **`p1NZeroObj s h x hx`**: the object `p1NObj0 s δ₀ (p1NMap0 L c η_x) _ _`, a stable map of
  class `(3, δ₀)` with three marked points on the domain `p1NDom0 s`;
* **`p1NZeroObjO s h hr hx`**: the same for a point `(a, x)` of the set `O = p1NO … r` of the
  chart, `r ≤ r₀` (it is the object of the chart at the points with `a = 0`).

No hypothesis on the local addition `L` is used.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (L : LocalAddition E2 S2)

/-! ## 1. The area -/

/-- **`P1NArea0` for small sections**: for a small continuous section `η` along `u₀` represented
by a block tuple with `‖v‖ < r`, `r` the radius of `p1nzp_exists_area_main`, the area of
`M_c ∘ exp_{u₀}(η)` is positive on the main sphere and vanishes on the ghost sphere. -/
theorem p1nz_exists_area0_sec (c : p1Conf3) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      (∀ y : S2, 0 < twoSpheres.area omS2 (p1NMap0 L c η) (Sum.inl y)) ∧
      ∀ y : S2, twoSpheres.area omS2 (p1NMap0 L c η) (Sum.inr y) = 0 := by
  obtain ⟨r₁, hr₁, h1⟩ := p1nzp_exists_area_main hA δ h0 hmono L c hδ0 hδ
  obtain ⟨r₂, hr₂, h2⟩ := p1nz_exists_small L (A := p1NAtlas A hA) twoSpheres_target
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun η v hc hrep hv => ⟨fun y => ?_, fun y => ?_⟩⟩
  · exact h1 η v hc hrep (hv.trans_le (min_le_left _ _)) y
  · exact p1nza_area_ghost hA L (contMDiff_p1Mob_left c) hc hrep
      (h2 η v hc hrep (hv.trans_le (min_le_right _ _))) (p1Mob_injective c) hδ0 hδ y

/-- **`P1NArea0` for small `x`**: for every centre `c` there is `r₀ > 0` such that for every
`x ∈ E_{u₀}` with `‖x‖ < r₀`, `M_c ∘ exp_{u₀}(η_x)` satisfies `P1NArea0`; `0 < δ₀ < 2π`. -/
theorem p1nz_exists_area0 (c : p1Conf3) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) :
    ∃ r₀ > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r₀ →
      P1NArea0 (p1NMap0 L c (p1NEta hA δ h0 hmono hD x)) := by
  obtain ⟨r, hr, h⟩ := p1nz_exists_area0_sec hA δ h0 hmono L c hδ0 hδ
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  obtain ⟨m, g⟩ := h _ x.1 hc hrep hx
  exact ⟨m, fun y => (g y).ge⟩

/-! ## 2. The objects -/

/-- **A radius for the centre `c`**: for `‖x‖ < r₀` the map `M_c ∘ exp_{u₀}(η_x)` satisfies
`P1NReg0 δ₀` and `P1NArea0`. -/
def P1NZeroRad (c : p1Conf3) (r₀ : ℝ) : Prop :=
  ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r₀ →
    P1NReg0 (δ 0) (p1NMap0 L c (p1NEta hA δ h0 hmono hD x)) ∧
      P1NArea0 (p1NMap0 L c (p1NEta hA δ h0 hmono hD x))

/-- **There is a radius for every centre `c`**, `0 < δ₀ < 2π`. -/
theorem p1nz_exists_rad (c : p1Conf3) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) :
    ∃ r₀ > 0, P1NZeroRad hA δ h0 hmono hD L c r₀ := by
  obtain ⟨r₁, hr₁, h1⟩ := p1nz_exists_reg0 hA δ h0 hmono hD L hδ
  obtain ⟨r₂, hr₂, h2⟩ := p1nz_exists_area0 hA δ h0 hmono hD L c hδ0 hδ
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx =>
    ⟨h1 c x (hx.trans_le (min_le_left _ _)), h2 x (hx.trans_le (min_le_right _ _))⟩⟩

lemma P1NZeroRad.mono {c : p1Conf3} {r₀ r : ℝ} (h : P1NZeroRad hA δ h0 hmono hD L c r₀)
    (hr : r ≤ r₀) : P1NZeroRad hA δ h0 hmono hD L c r :=
  fun x hx => h x (hx.trans_le hr)

variable {hA δ h0 hmono hD L}

/-- **The object over `a = 0` at `x ∈ E_{u₀}`**, `‖x‖ < r₀`: the stable map
`(p1NDom0 s, M_c ∘ exp_{u₀}(η_x))` of class `(3, δ₀)` with three marked points. -/
def p1NZeroObj (s : Fin 3) {c : p1Conf3} {r₀ : ℝ} (h : P1NZeroRad hA δ h0 hmono hD L c r₀)
    (x : (p1NEuSc hA δ h0 hmono hD) 0) (hx : ‖x‖ < r₀) : StableMap omS2 3 3 (δ 0) :=
  p1NObj0 s (δ 0) (p1NMap0 L c (p1NEta hA δ h0 hmono hD x)) (h x hx).1 (h x hx).2

@[simp] lemma p1NZeroObj_u (s : Fin 3) {c : p1Conf3} {r₀ : ℝ}
    (h : P1NZeroRad hA δ h0 hmono hD L c r₀) (x : (p1NEuSc hA δ h0 hmono hD) 0)
    (hx : ‖x‖ < r₀) :
    (p1NZeroObj s h x hx).u = p1NMap0 L c (p1NEta hA δ h0 hmono hD x) := rfl

lemma p1NZeroObj_dom (s : Fin 3) {c : p1Conf3} {r₀ : ℝ}
    (h : P1NZeroRad hA δ h0 hmono hD L c r₀) (x : (p1NEuSc hA δ h0 hmono hD) 0)
    (hx : ‖x‖ < r₀) : (p1NZeroObj s h x hx).dom = p1NDom0 s := rfl

variable {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : Neck.IsCutoff β}

/-- **The object over `a = 0` at a point `(a, x)` of `O`** of radius `r ≤ r₀` (used for
`a = 0`): the stable map `(p1NDom0 s, M_c ∘ exp_{u₀}(η_x))`. -/
def p1NZeroObjO (s : Fin 3) {c : p1Conf3} {r₀ r : ℝ}
    (h : P1NZeroRad hA δ h0 hmono hD L c r₀) (hr : r ≤ r₀)
    {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (hx : x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) : StableMap omS2 3 3 (δ 0) :=
  p1NZeroObj s h x.2 (((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx).2.2.trans_le hr)

@[simp] lemma p1NZeroObjO_u (s : Fin 3) {c : p1Conf3} {r₀ r : ℝ}
    (h : P1NZeroRad hA δ h0 hmono hD L c r₀) (hr : r ≤ r₀)
    {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (hx : x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) :
    (p1NZeroObjO s h hr hx).u = p1NMap0 L c (p1NEta hA δ h0 hmono hD x.2) := rfl

lemma p1NZeroObjO_dom (s : Fin 3) {c : p1Conf3} {r₀ r : ℝ}
    (h : P1NZeroRad hA δ h0 hmono hD L c r₀) (hr : r ≤ r₀)
    {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (hx : x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) :
    (p1NZeroObjO s h hr hx).dom = p1NDom0 s := rfl

end GWMemoir

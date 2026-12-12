import GWMemoir.P1NZeroBound
import GWMemoir.NodeQReg
import GWMemoir.AreaRClass
import GWMemoir.S2QForm

/-!
# The maps `M_c ∘ exp_{u₀}(η)` over `a = 0` are of class `(3, δ₀)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3) and
§3.1 (pp. 66–68), for the ghost-bubble chart of `Z_{0,3}(ℙ¹)` (`GWMemoir.P1NodeGlue`): the
domain is `twoSpheres`, the centre is `u_c = M_c ∘ u₀`, and over the gluing parameter `a = 0`
the map of a section `η` along `u₀` is `p1NMap0 L c η = M_c ∘ exp_{u₀}(η)`, for a local addition
`L` of `S²`.  This file shows that for the sections `η_x` of the points `x ∈ E_{u₀}` of small
norm these maps satisfy `P1NReg0 δ₀`: continuous, of class `(3, δ₀)` at the nodal points, of
class `H³_loc` elsewhere, with matching values at the node.  No hypothesis on `L` is used.

## The reading

For `z` in the surface and `y` with `u(y)` in the chart of `Q` at `u(z)`, the pair
`p1nzG u z η y = (φ(u(y)), Γ_{u(y) → u(z)} η(y))` satisfies
`ex(u(y), η(y)) = qEx (u z) (p1nzG u z η y)` (`p1nz_ex_eq`; `qEx`, `qE`, `qDom` of
`GWMemoir.S2QChart`).  On the open set `p1nzU z M q' ⊆ qDom z`, the map
`p1nzT z M q' = φ_{q'} ∘ M ∘ φ_z⁻¹ ∘ qE z` is smooth (`contDiffAt_p1nzT`).  So
`φ_{q'} ∘ M ∘ exp_u(η)` is a smooth function of the pair wherever the pair lies in `qDom`.

## Small sections

`P1nzSmall L A η`: the pair lies in `qDom` on the disc cores (read at the centres), on
`s ≥ s₀ + 1` of the necks and at the nodal points (read at the nodal points).  By the sup
bounds of `GWMemoir.P1NZeroBound` and the tube lemma on the compact sets of base points, this
holds for `‖v‖ < r` (`p1nz_exists_rad_disc`, `p1nz_exists_rad_neck`, **`p1nz_exists_small`**);
the first two give the radius for any open condition on `(base point, c̃, Dc̃)` over a compact
part of a disc core, respectively on `(base point, Γ η)` over a neck.

## The local class

* `p1nz_sobInvHloc_of_smooth`, `p1nz_sobInvHloc_pair`, `p1nz_sobInvHloc_smooth_comp`: the class
  `SobInvHloc 3` of smooth maps, of pairs, and of compositions with smooth maps;
* **`p1nz_continuousAt`**, **`p1nz_sobInvHloc_comp`**: `M ∘ exp_u(η)` is continuous, and
  `φ_{q'} ∘ M ∘ exp_u(η)` is of class `H³_loc`, at a point where the pair lies in `qDom` and the
  section reading is of class `H³_loc`;
* `p1nz_hloc_of_chart`, `p1nz_hloc_of_polar`: on `twoSpheres`, the class `H³_loc` from the
  readings in a disc chart and in the polar coordinates of a neck.

## The nodal points

* `p1nz_memH_add`, `p1nz_rd_cont_bdd`, `p1nz_recut`, `p1nz_recut_full`: polar readings
  `β(s - s₀) G(e^{-2π(s+it)})` of continuous `G`: sums, bounds, and moving the cut-off;
* **`p1nz_memH_comp_polar`**: composition of a polar reading of class `H^{k,δ}` (`k ≥ 3`,
  `δ ≥ 0`) with a map smooth near the value at `0`;
* **`p1nz_class_chart`**: for a small section represented by a block tuple and `0 ≤ δ₀ < 2π`,
  `φ_{q'} ∘ M ∘ exp_{u₀}(η)` is of class `(3, δ₀)` in the neck chart, for every chart `φ_{q'}`
  of `S²` at the value: the pair is `(smooth, class (3, δ₀))` (`nodeSec_memH_neck`,
  `p1nz_neck_memH`);
* **`p1nz_isClassNear`**: the class `(3, δ₀)` of Definition 1.1.

## The statements

* **`p1nz_continuous`**, **`p1nz_sobInvHloc_chart`**, **`p1nz_isHlocNear`**: continuity and the
  class `H³_loc` of `M ∘ exp_{u₀}(η)` for smooth `M : S² → S²`;
* **`p1nz_reg0_of_small`**: `P1NReg0 δ₀ (p1NMap0 L c η_x)` for `η_x` small;
* **`p1nz_exists_small_eta`**, **`p1nz_exists_reg0`**: there is `r₀ > 0` with `η_x` small, and
  `P1NReg0 δ₀ (p1NMap0 L c η_x)` for every centre `c`, for all `x ∈ E_{u₀}` with `‖x‖ < r₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

/-! ## 1. Polar readings -/

section Polar

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sums of functions of class `H^{k,δ}`, `δ ≥ 0`. -/
lemma p1nz_memH_add {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {f g : ℝ × ℝ → ℝ} (hf2 : MemLp f 2 cyl)
    (hg2 : MemLp g 2 cyl) (hf : MemH k δ f) (hg : MemH k δ g) :
    MemH k δ fun p => f p + g p := fun a b hab => by
  obtain ⟨f', hf', hfw⟩ := hf a b hab
  obtain ⟨g', hg', hgw⟩ := hg a b hab
  refine ⟨f' + g', hf'.add hg' hf2 hg2 (memLp_of_weighted hδ hfw) (memLp_of_weighted hδ hgw), ?_⟩
  have := hfw.add hgw
  convert this using 1
  funext x
  simp only [Pi.add_apply]; ring

/-- The points `e^{-2π(s+it)}`, `s ≥ s₀`, and `0` form the closed disc of radius
`e^{-2π s₀}`. -/
lemma p1nz_closedBall_sub {S : Set ℂ} (h0 : (0 : ℂ) ∈ S) {s₀ : ℝ}
    (hs : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ S) :
    closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * s₀)) ⊆ S := fun w hw => by
  by_cases hw0 : w = 0
  · rw [hw0]; exact h0
  obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hw0
  refine hs p ?_
  rw [mem_closedBall_zero_iff, norm_expPolar, Real.exp_le_exp] at hw
  have := Real.pi_pos
  nlinarith

/-- **A polar reading `β(s - s₀) G(e^{-2π(s+it)})` is continuous and bounded**, for `G`
continuous on an open set which contains `0` and the points `e^{-2π(s+it)}`, `s ≥ s₀`. -/
lemma p1nz_rd_cont_bdd {S : Set ℂ} (hS : IsOpen S) (h0 : (0 : ℂ) ∈ S) {s₀ : ℝ}
    (hs : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ S) {G : ℂ → ℝ} (hG : ContinuousOn G S) :
    Continuous (AreaR.areaRRd G s₀) ∧ ∃ M, ∀ p, |AreaR.areaRRd G s₀ p| ≤ M := by
  refine ⟨AreaR.areaRRd_continuous hS hG hs, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * s₀))).exists_bound_of_continuousOn
    (hG.mono (p1nz_closedBall_sub h0 hs))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by
    rw [mem_closedBall_zero_iff, norm_zero]; positivity))
  refine ⟨C, fun p => ?_⟩
  rw [AreaR.areaRRd, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  by_cases hp : s₀ ≤ p.1
  · have hm : expPolar p ∈ closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * s₀)) := by
      rw [mem_closedBall_zero_iff, norm_expPolar, Real.exp_le_exp]
      have := Real.pi_pos
      nlinarith
    calc Real.smoothTransition (p.1 - s₀) * |G (expPolar p)| ≤ 1 * C :=
          mul_le_mul (Real.smoothTransition.le_one _) (by
            rw [← Real.norm_eq_abs]; exact hC _ hm) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]; exact hC0

/-- **Moving the cut-off**: a continuous bounded reading `β(s - a) f` of class `H^{k,δ}` gives
`β(s - b) f` of class `H^{k,δ}` for `b ≥ a + 1`. -/
lemma p1nz_recut {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a + 1 ≤ b)
    (hc : Continuous fun p : ℝ × ℝ => Real.smoothTransition (p.1 - a) * f p)
    (hb : ∃ M, ∀ p : ℝ × ℝ, |Real.smoothTransition (p.1 - a) * f p| ≤ M)
    (hH : MemH k δ fun p : ℝ × ℝ => Real.smoothTransition (p.1 - a) * f p) :
    MemH k δ fun p : ℝ × ℝ => Real.smoothTransition (p.1 - b) * f p := by
  obtain ⟨M, hM⟩ := hb
  have hmul := areaQ_memH_mul hδ hc.aestronglyMeasurable hM hH (areaQ_mult_tr b k)
  refine memH_congr hmul (Eventually.of_forall fun p => ?_)
  by_cases hp : p.1 ≤ b
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hp
    simp only
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 - a by linarith), one_mul]

/-- **Moving the cut-off of a polar reading**: for `G` continuous on an open set which contains
`0` and the points `e^{-2π(s+it)}`, `s ≥ a`, and `b ≥ a + 1`, the class `H^{k,δ}` of
`β(s - a) G(e^{-2π(s+it)})` gives that of `β(s - b) G(e^{-2π(s+it)})`, which lies in `L²`. -/
lemma p1nz_recut_full {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {S : Set ℂ} (hS : IsOpen S)
    (h0 : (0 : ℂ) ∈ S) {a b : ℝ} (hab : a + 1 ≤ b)
    (hs : ∀ p : ℝ × ℝ, a ≤ p.1 → expPolar p ∈ S) {G : ℂ → ℝ} (hG : ContinuousOn G S)
    (hH : MemH k δ fun p : ℝ × ℝ => Real.smoothTransition (p.1 - a) * G (expPolar p)) :
    MemH k δ (fun p : ℝ × ℝ => Real.smoothTransition (p.1 - b) * G (expPolar p)) ∧
      MemLp (fun p : ℝ × ℝ => Real.smoothTransition (p.1 - b) * G (expPolar p)) 2 cyl := by
  obtain ⟨hc, hb⟩ := p1nz_rd_cont_bdd hS h0 hs hG
  have h1 := p1nz_recut hδ hab hc hb hH
  obtain ⟨hc', M, hM⟩ := p1nz_rd_cont_bdd hS h0 (s₀ := b) (fun p hp => hs p (by linarith)) hG
  exact ⟨h1, AreaR.areaR_memLp hδ hc' hM h1⟩

variable [FiniteDimensional ℝ F] {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- **Composition with a smooth map in a polar reading**: let `W : ℂ → F` be continuous on an
open set `S` which contains `0` and the points `e^{-2π(s+it)}`, `s ≥ s₀`, with
`β(s - s₀) ℓ(W(e^{-2π(s+it)}) - W(0)) ∈ H^{k,δ}` for every linear `ℓ`, `k ≥ 3`, `δ ≥ 0`, and `g`
be smooth on an open set `U ∋ W(0)`.  Then there is `s₁ ≥ s₀` such that `W(e^{-2π(s+it)}) ∈ U`
for `s ≥ s₁` and `β(s - s₁) ℓ(g(W(e^{-2π(s+it)})) - g(W(0))) ∈ H^{k,δ}` for every linear `ℓ`. -/
theorem p1nz_memH_comp_polar {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) {S : Set ℂ}
    (hS : IsOpen S) (h0 : (0 : ℂ) ∈ S) {s₀ : ℝ} (hs : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ S)
    {W : ℂ → F} (hW : ContinuousOn W S)
    (hH : ∀ ℓ : F →L[ℝ] ℝ, MemH k δ fun p : ℝ × ℝ =>
      Real.smoothTransition (p.1 - s₀) * ℓ (W (expPolar p) - W 0))
    {U : Set F} (hU : IsOpen U) (hWU : W 0 ∈ U) {g : F → F'}
    (hg : ∀ y ∈ U, ContDiffAt ℝ ∞ g y) :
    ∃ s₁ : ℝ, s₀ ≤ s₁ ∧ (∀ p : ℝ × ℝ, s₁ ≤ p.1 → W (expPolar p) ∈ U) ∧
      ∀ ℓ : F' →L[ℝ] ℝ, MemH k δ fun p : ℝ × ℝ =>
        Real.smoothTransition (p.1 - s₁) * ℓ (g (W (expPolar p)) - g (W 0)) := by
  set L := nodeQH_L F with hL
  obtain ⟨ε, hε, hεU, hext⟩ := nodeQH_exists_ext L hU hWU
  have hSn : {w : ℂ | w ∈ S ∧ ‖W w - W 0‖ < ε} ∈ 𝓝 (0 : ℂ) := by
    have hc : ContinuousAt W 0 := hW.continuousAt (hS.mem_nhds h0)
    have h1 := hc.eventually (Metric.ball_mem_nhds _ hε)
    simp only [dist_eq_norm] at h1
    filter_upwards [hS.mem_nhds h0, h1] with w hw1 hw2 using ⟨hw1, hw2⟩
  obtain ⟨s₃, hs₃⟩ := AreaR.areaR_exists_s_mem hSn
  set s₁ := max (s₀ + 1) s₃ with hs₁
  have hs₀₁ : s₀ + 1 ≤ s₁ := le_max_left _ _
  have hsmall : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ‖W (expPolar p) - W 0‖ < ε := fun p hp =>
    (hs₃ p (le_trans (le_max_right _ _) hp)).2
  refine ⟨s₁, by linarith, fun p hp => ?_, fun ℓ => ?_⟩
  · have := hεU _ (hsmall p hp)
    rwa [add_sub_cancel] at this
  set g' : F → ℝ := fun y => ℓ (g y) with hg'
  have hgd : ∀ y ∈ U, ContDiffAt ℝ ∞ g' y := fun y hy =>
    ℓ.contDiff.contDiffAt.comp y (hg y hy)
  obtain ⟨G, hG, hG0, ⟨M, hM⟩, hGw⟩ := hext g' hgd
  set ℓl : Fin (Module.finrank ℝ F) → F →L[ℝ] ℝ := fun l =>
    (ContinuousLinearMap.proj l).comp (L : F →L[ℝ] (Fin (Module.finrank ℝ F) → ℝ)) with hℓl
  set Fl : Fin (Module.finrank ℝ F) → ℝ × ℝ → ℝ := fun l p =>
    Real.smoothTransition (p.1 - s₀) * ℓl l (W (expPolar p) - W 0) with hFl
  have hFcb : ∀ l, Continuous (Fl l) ∧ ∃ M, ∀ p, |Fl l p| ≤ M := fun l =>
    p1nz_rd_cont_bdd hS h0 hs (G := fun w => ℓl l (W w - W 0))
      ((ℓl l).continuous.comp_continuousOn (hW.sub continuousOn_const))
  have hcomp := nodeQH_memH_comp hk hδ hG hG0 (fun l => (hFcb l).1) (fun l => (hFcb l).2)
    fun l => hH (ℓl l)
  have hcont : Continuous fun p => G fun l => Fl l p :=
    hG.continuous.comp (continuous_pi fun l => (hFcb l).1)
  have hmul := areaQ_memH_mul hδ hcont.aestronglyMeasurable (fun p => hM _) hcomp
    (areaQ_mult_tr s₁ k)
  refine memH_congr hmul (Eventually.of_forall fun p => ?_)
  by_cases hp : p.1 ≤ s₁
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hp
    have hF1 : (fun l => Fl l p) = L (W (expPolar p) - W 0) := by
      funext l
      simp only [hFl, hℓl]
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rfl
    simp only
    rw [hF1, hGw _ (hsmall p hp.le), add_sub_cancel, map_sub]

end Polar

/-! ## 2. The local addition in the charts of an atlas -/

section Chart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (L : LocalAddition E Q)
  {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
variable {m : ℕ} {X : NodalSurface m}

/-- **The pair read at `z`**: `y ↦ (φ_{u(z)}(u(y)), Γ_{u(y) → u(z)} η(y))`. -/
def p1nzG (u : X.S → Q) (z : X.S) (η : Section E X) (y : X.S) : E × E :=
  (extChartAt 𝓘(ℝ, E) (u z) (u y), secAt u z η y)

/-- `ex(u(y), η(y))` through the chart of `TQ` at `u(z)`. -/
lemma p1nz_ex_eq (u : X.S → Q) (z : X.S) (η : Section E X) {y : X.S}
    (hy : u y ∈ (extChartAt 𝓘(ℝ, E) (u z)).source) :
    L.ex ⟨u y, η y⟩ = qEx L (u z) (p1nzG u z η y) := by
  rw [qEx_eq L (u z) (xc := p1nzG u z η y) ((extChartAt 𝓘(ℝ, E) (u z)).map_source hy)]
  have key : ∀ w : Q, w = u y → L.ex ⟨u y, η y⟩ = L.ex ⟨w, tangentCoordChange 𝓘(ℝ, E) (u z) w w
      (tangentCoordChange 𝓘(ℝ, E) (u y) (u z) (u y) (η y))⟩ := by
    rintro w rfl
    rw [q_tcc_inv (u z) (u y) hy]
  exact key _ ((extChartAt 𝓘(ℝ, E) (u z)).left_inv hy)

/-- **`φ_{q'} ∘ M ∘ ex` in the chart of `TQ` at `z`**: `(x, c) ↦ φ_{q'}(M(φ_z⁻¹(qE z (x, c))))`. -/
def p1nzT (z : Q) (M : Q → Q') (q' : Q') (xc : E × E) : E' :=
  extChartAt 𝓘(ℝ, E') q' (M ((extChartAt 𝓘(ℝ, E) z).symm (qE L z xc)))

/-- The open set of `qDom z` where `M ∘ ex` lies in the chart at `q'`. -/
def p1nzU (z : Q) (M : Q → Q') (q' : Q') : Set (E × E) :=
  S2Q.qDom L z ∩ (fun xc => M ((extChartAt 𝓘(ℝ, E) z).symm (qE L z xc))) ⁻¹'
    (extChartAt 𝓘(ℝ, E') q').source

variable {L}

lemma isOpen_p1nzU (z : Q) {M : Q → Q'} (hM : Continuous M) (q' : Q') :
    IsOpen (p1nzU (E' := E') L z M q') := by
  have hc : ContinuousOn (fun xc => M ((extChartAt 𝓘(ℝ, E) z).symm (qE L z xc))) (S2Q.qDom L z) :=
    hM.comp_continuousOn ((continuousOn_extChartAt_symm z).comp (contDiffOn_qE L z).continuousOn
      fun xc h => qE_mem_target L z h)
  exact hc.isOpen_inter_preimage (S2Q.isOpen_qDom L z) (isOpen_extChartAt_source (I := 𝓘(ℝ, E')) q')

lemma mem_p1nzU {z : Q} {M : Q → Q'} {q' : Q'} {xc : E × E} (h : xc ∈ S2Q.qDom L z)
    (h2 : M (qEx L z xc) ∈ (extChartAt 𝓘(ℝ, E') q').source) : xc ∈ p1nzU (E' := E') L z M q' := by
  refine ⟨h, ?_⟩
  change M ((extChartAt 𝓘(ℝ, E) z).symm (qE L z xc)) ∈ (extChartAt 𝓘(ℝ, E') q').source
  rwa [qE_symm L z h]

lemma p1nzT_eq {z : Q} (M : Q → Q') (q' : Q') {xc : E × E} (h : xc ∈ S2Q.qDom L z) :
    p1nzT (E' := E') L z M q' xc = extChartAt 𝓘(ℝ, E') q' (M (qEx L z xc)) := by
  rw [p1nzT, qE_symm L z h]

lemma p1nzU_ex {z : Q} {M : Q → Q'} {q' : Q'} {xc : E × E} (h : xc ∈ p1nzU (E' := E') L z M q') :
    M (qEx L z xc) ∈ (extChartAt 𝓘(ℝ, E') q').source := by
  have := h.2
  change M ((extChartAt 𝓘(ℝ, E) z).symm (qE L z xc)) ∈ (extChartAt 𝓘(ℝ, E') q').source at this
  rwa [qE_symm L z h.1] at this

/-- `p1nzT` is smooth on `p1nzU`. -/
theorem contDiffAt_p1nzT {z : Q} {M : Q → Q'} (hM : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ M) {q' : Q'}
    {xc : E × E} (h : xc ∈ p1nzU (E' := E') L z M q') : ContDiffAt ℝ ∞ (p1nzT (E' := E') L z M q') xc := by
  have h1 : ContDiffAt ℝ ∞ (qE L z) xc :=
    (contDiffOn_qE L z).contDiffAt ((S2Q.isOpen_qDom L z).mem_nhds h.1)
  have ht := qE_mem_target L z h.1
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞
      (fun x => extChartAt 𝓘(ℝ, E') q' (M ((extChartAt 𝓘(ℝ, E) z).symm x))) (qE L z xc) := by
    have hs := contMDiffAt_q_symm z ht
    have hq : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ (extChartAt 𝓘(ℝ, E') q')
        (M ((extChartAt 𝓘(ℝ, E) z).symm (qE L z xc))) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E'))]; exact h.2)
    exact ContMDiffAt.comp (f := fun x => M ((extChartAt 𝓘(ℝ, E) z).symm x)) _ hq
      (ContMDiffAt.comp (f := (extChartAt 𝓘(ℝ, E) z).symm) _ (hM _) hs)
  exact (contMDiffAt_iff_contDiffAt.1 h2).comp xc h1

end Chart

/-! ## 3. Radii -/

section Radii

/-- **The tube lemma**: an open set of `E × F` which contains `K × {0}`, `K` compact, contains
`K × B̄(0, r)` for some `r > 0`. -/
lemma p1nz_tube {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {K : Set E}
    (hK : IsCompact K) {O : Set (E × F)} (hO : IsOpen O) (hKO : ∀ x ∈ K, (x, (0 : F)) ∈ O) :
    ∃ r > 0, ∀ x ∈ K, ∀ c : F, ‖c‖ ≤ r → (x, c) ∈ O := by
  have hKW : K ×ˢ ({0} : Set F) ⊆ O := by
    rintro ⟨x, c⟩ ⟨hxK, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    exact hKO x hxK
  obtain ⟨δ, hδ, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open hO hKW
  refine ⟨δ, hδ, fun x hx c hc => hsub ?_⟩
  refine mem_cthickening_of_dist_le (x, c) (x, 0) δ _ ⟨hx, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_le hδ.le hc

lemma p1nz_isCompact_core :
    IsCompact {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16} :=
  isCompact_closedDisc.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
    fun p hp => p1sa_core_sub hp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {A : SectionAtlas (E := E) X u}
  (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hT hu hA in
/-- **The radius of a disc**: for an open set `O` of triples `(x, c, B)` which contains
`(φ(u(y)), 0, 0)` for the points `y` of the core of the disc `i`, there is `r > 0` such that for
every continuous section `η` represented by `v` with `‖v‖ < r`, the triple
`(φ(u(y)), c̃_i, Dc̃_i)` of `η` lies in `O` at every point of the core. -/
theorem p1nz_exists_rad_disc (i : Fin A.nd) {O : Set (E × (E × (E2 →L[ℝ] E)))}
    (hO : IsOpen O)
    (hK : ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      (extChartAt 𝓘(ℝ, E) (u (A.center i)) (u (X.discPt (A.center i) (A.ε i) p)),
        ((0 : E), (0 : E2 →L[ℝ] E))) ∈ O) :
    ∃ r > 0, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsContSection u η →
      IsRep η v → ‖v‖ < r → ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        (extChartAt 𝓘(ℝ, E) (u (A.center i)) (u (X.discPt (A.center i) (A.ε i) p)),
          (p1nzRd u (A.center i) η (X.place (A.center i) (A.ε i) p),
            fderiv ℝ (p1nzRd u (A.center i) η) (X.place (A.center i) (A.ε i) p))) ∈ O := by
  set a : ℝ × ℝ → E := fun p =>
    extChartAt 𝓘(ℝ, E) (u (A.center i)) (u (X.discPt (A.center i) (A.ε i) p)) with ha
  have hac : ContinuousOn a {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16} := fun p hp => by
    have h1 : ContinuousAt (fun p => u (X.discPt (A.center i) (A.ε i) p)) p :=
      (hu.continuous.comp (continuous_discPt hT _ _)).continuousAt
    exact (ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) (u (A.center i)))
      (f := fun p => u (X.discPt (A.center i) (A.ε i) p))
      (continuousAt_extChartAt' (hA i p (closedDisc_sub_KP (p1sa_core_sub hp)))) h1).continuousWithinAt
  have hKc := p1nz_isCompact_core.image_of_continuousOn hac
  obtain ⟨r, hr, hrO⟩ := p1nz_tube hKc hO (by rintro _ ⟨p, hp, rfl⟩; exact hK p hp)
  obtain ⟨K, hK0, hKb⟩ := p1nz_disc_bound hT hu hA δ h0 hmono
  refine ⟨r / (K + 1), by positivity, fun η v hc hrep hv p hp => ?_⟩
  obtain ⟨-, h1, h2⟩ := hKb η v hc hrep i p hp
  have hle : K * ‖v‖ ≤ r := by
    have hv' : ‖v‖ * (K + 1) < r := (lt_div_iff₀ (by positivity)).1 hv
    nlinarith [norm_nonneg v]
  exact hrO _ ⟨p, hp, rfl⟩ _ (max_le (h1.trans hle) (h2.trans hle))

include hu in
/-- **The radius of a neck**: for an open set `O` of pairs `(x, c)` which contains
`(φ(u(y)), 0)` for the points `y = σ_j(s, t)`, `s ≥ s₀ + 1`, of the neck `j` and for its nodal
point, there is `r > 0` such that for every continuous section `η` represented by `v` with
`‖v‖ < r`, the pair `(φ(u(y)), Γ η(y))` lies in `O` at these points. -/
theorem p1nz_exists_rad_neck (j : Fin A.nn) {O : Set (E × E)} (hO : IsOpen O)
    (hK0 : (extChartAt 𝓘(ℝ, E) (u (A.node j)) (u (A.node j)), (0 : E)) ∈ O)
    (hK : ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 →
      (extChartAt 𝓘(ℝ, E) (u (A.node j)) (u (X.polar (A.hol j) p)), (0 : E)) ∈ O) :
    ∃ r > 0, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsContSection u η →
      IsRep η v → ‖v‖ < r → p1nzG u (A.node j) η (A.node j) ∈ O ∧
        ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 → p1nzG u (A.node j) η (X.polar (A.hol j) p) ∈ O := by
  set φ := A.hol j with hφ
  set ψ := extChartAt 𝓘(ℝ, E) (u (A.node j)) with hψ
  have hx0 : φ (A.node j) = 0 := (A.isHol j).2.1
  have hsymm0 : φ.symm 0 = A.node j := by rw [← hx0]; exact φ.left_inv (A.isHol j).1
  set a : ℂ → E := fun w => ψ (u (φ.symm w)) with ha
  set S : Set ℂ := {w | w ∈ φ.target ∧ u (φ.symm w) ∈ ψ.source} with hS
  have h0S : (0 : ℂ) ∈ S := by
    refine ⟨by rw [← hx0]; exact φ.map_source (A.isHol j).1, ?_⟩
    rw [hsymm0]; exact mem_extChartAt_source _
  have hsS : ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 → expPolar p ∈ S := fun p hp =>
    A.neck_chart j p (by linarith)
  have hsub := p1nz_closedBall_sub h0S hsS
  have hac : ContinuousOn a (closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * (A.s0 j + 1)))) :=
    fun w hw => by
      have h1 : ContinuousAt (fun w => u (φ.symm w)) w :=
        ContinuousAt.comp (g := u) (f := φ.symm) hu.continuous.continuousAt
          (φ.continuousAt_symm (hsub hw).1)
      exact (ContinuousAt.comp (g := ψ) (f := fun w => u (φ.symm w))
        (continuousAt_extChartAt' (hsub hw).2) h1).continuousWithinAt
  have hKc := (isCompact_closedBall (0 : ℂ) _).image_of_continuousOn hac
  have hmem : ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 →
      expPolar p ∈ closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * (A.s0 j + 1))) := fun p hp => by
    rw [mem_closedBall_zero_iff, norm_expPolar, Real.exp_le_exp]
    have := Real.pi_pos
    nlinarith
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * (A.s0 j + 1))) := by
    rw [mem_closedBall_zero_iff, norm_zero]; positivity
  obtain ⟨r, hr, hrO⟩ := p1nz_tube hKc hO (by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hw0 : w = 0
    · subst hw0
      simp only [ha, hsymm0]; exact hK0
    · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hw0
      refine hK p ?_
      rw [mem_closedBall_zero_iff, norm_expPolar, Real.exp_le_exp] at hw
      have := Real.pi_pos
      nlinarith)
  set K : ℝ := 3 * ∑ k, ‖Module.finBasis ℝ E k‖ with hKdef
  have hK0' : 0 ≤ K := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨r / (2 * K + 1), by positivity, fun η v hc hrep hv => ?_⟩
  obtain ⟨h1, h2⟩ := p1nz_neck_bound hu.continuous hc hrep j
  have hle : 2 * (K * ‖v‖) ≤ r := by
    have hv' : ‖v‖ * (2 * K + 1) < r := (lt_div_iff₀ (by positivity)).1 hv
    nlinarith [norm_nonneg v]
  have hKv : 0 ≤ K * ‖v‖ := mul_nonneg hK0' (norm_nonneg _)
  refine ⟨?_, fun p hp => ?_⟩
  · have := hrO _ ⟨0, h0mem, rfl⟩ (η (A.node j)) (h1.trans (by linarith))
    simp only [ha, hsymm0] at this
    simp only [p1nzG, p1nz_secAt_node]
    exact this
  · have hn : ‖secAt u (A.node j) η (X.polar (A.hol j) p)‖ ≤ r := by
      have e : secAt u (A.node j) η (X.polar (A.hol j) p) =
          (secAt u (A.node j) η (X.polar (A.hol j) p) - η (A.node j)) + η (A.node j) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith [h2 p hp])
    exact hrO _ ⟨expPolar p, hmem p hp, rfl⟩ _ hn

end Radii

/-! ## 4. The local class of `M ∘ exp_u(η)` -/

section Hloc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {L : LocalAddition E Q}
  {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
variable {m : ℕ} {X : NodalSurface m}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

lemma p1nz_sobInvHloc_congr {f g : X.S → F} {y₀ : X.S} (hf : SobInvHloc 3 f y₀)
    (h : f =ᶠ[𝓝 y₀] g) : SobInvHloc 3 g y₀ := by
  refine SobInvAt.congr hf ?_
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) y₀).symm (extChartAt 𝓘(ℝ, E2) y₀ y₀) :=
    continuousAt_extChartAt_symm y₀
  have h' : ∀ᶠ y in 𝓝 ((extChartAt 𝓘(ℝ, E2) y₀).symm (extChartAt 𝓘(ℝ, E2) y₀ y₀)), f y = g y := by
    rw [extChartAt_to_inv]; exact h
  filter_upwards [hc.eventually h'] with x hx
  exact hx

/-- A map which is smooth near `y₀` is of class `H³_loc` at `y₀`. -/
lemma p1nz_sobInvHloc_of_smooth {f : X.S → F} {y₀ : X.S} {O : Set X.S} (hO : IsOpen O)
    (hy : y₀ ∈ O) (hf : ∀ y ∈ O, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f y) : SobInvHloc 3 f y₀ := by
  set κ := extChartAt 𝓘(ℝ, E2) y₀ with hκ
  set U : Set E2 := κ.target ∩ κ.symm ⁻¹' O with hU
  have hUo : IsOpen U :=
    (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage (isOpen_extChartAt_target y₀) hO
  have hκU : κ y₀ ∈ U := ⟨mem_extChartAt_target y₀, by
    rw [mem_preimage, extChartAt_to_inv]; exact hy⟩
  have hT : ∀ x ∈ U, ContDiffAt ℝ ∞ (f ∘ κ.symm) x := fun x hx =>
    contMDiffAt_iff_contDiffAt.1 ((hf _ hx.2).comp x
      (((contMDiffOn_extChartAt_symm y₀) x hx.1).contMDiffAt
        ((isOpen_extChartAt_target y₀).mem_nhds hx.1)))
  exact nodeQH_sobInvAt_comp (by norm_num) (p1sr_sobInvAt_id (k := 3) (κ y₀)) hUo hκU hT

/-- The pair of two maps of class `H³_loc`. -/
lemma p1nz_sobInvHloc_pair {a : X.S → F} {b : X.S → F₂} {y₀ : X.S} (ha : SobInvHloc 3 a y₀)
    (hb : SobInvHloc 3 b y₀) : SobInvHloc 3 (fun y => (a y, b y)) y₀ := by
  have h1 := p1sr_sobInvAt_clm ha (ContinuousLinearMap.inl ℝ F F₂)
  have h2 := p1sr_sobInvAt_clm hb (ContinuousLinearMap.inr ℝ F F₂)
  refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
  simp

/-- Composition with a map smooth on an open set. -/
lemma p1nz_sobInvHloc_smooth_comp [FiniteDimensional ℝ F] {G : X.S → F} {y₀ : X.S}
    (hG : SobInvHloc 3 G y₀) {T : F → F₂} {U : Set F} (hU : IsOpen U) (hGU : G y₀ ∈ U)
    (hT : ∀ y ∈ U, ContDiffAt ℝ ∞ T y) : SobInvHloc 3 (fun y => T (G y)) y₀ :=
  nodeQH_sobInvAt_comp (by norm_num) hG hU (by
    rw [Function.comp_apply, extChartAt_to_inv]; exact hGU) hT

/-- **Continuity of `M ∘ exp_u(η)`** at a point `y₀` whose pair, read at `z`, lies in
`qDom`. -/
theorem p1nz_continuousAt {u : X.S → Q} (hu : Continuous u) {M : Q → Q'} (hM : Continuous M)
    {η : Section E X} (hc : IsContSection u η) {z y₀ : X.S}
    (hy₀ : u y₀ ∈ (extChartAt 𝓘(ℝ, E) (u z)).source)
    (hdom : p1nzG u z η y₀ ∈ S2Q.qDom L (u z)) :
    ContinuousAt (fun y => M (L.ex ⟨u y, η y⟩)) y₀ := by
  have hsrc : ∀ᶠ y in 𝓝 y₀, u y ∈ (extChartAt 𝓘(ℝ, E) (u z)).source :=
    hu.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hy₀)
  have hGc : ContinuousAt (p1nzG u z η) y₀ :=
    (ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) (u z)) (f := u)
      (continuousAt_extChartAt' hy₀) hu.continuousAt).prodMk (continuousAt_secAt hu hc hy₀)
  have h1 : ContinuousAt
      (fun y => M ((extChartAt 𝓘(ℝ, E) (u z)).symm (qE L (u z) (p1nzG u z η y)))) y₀ := by
    have hq : ContinuousAt (fun y => qE L (u z) (p1nzG u z η y)) y₀ :=
      ContinuousAt.comp (g := qE L (u z)) ((contDiffOn_qE L (u z)).continuousOn.continuousAt
        ((S2Q.isOpen_qDom L (u z)).mem_nhds hdom)) hGc
    have hs : ContinuousAt
        (fun y => (extChartAt 𝓘(ℝ, E) (u z)).symm (qE L (u z) (p1nzG u z η y))) y₀ :=
      ContinuousAt.comp (g := (extChartAt 𝓘(ℝ, E) (u z)).symm)
        (continuousAt_extChartAt_symm'' (qE_mem_target L (u z) hdom)) hq
    exact ContinuousAt.comp (g := M) hM.continuousAt hs
  refine h1.congr ?_
  filter_upwards [hsrc, hGc.preimage_mem_nhds ((S2Q.isOpen_qDom L (u z)).mem_nhds hdom)]
    with y hy1 hy2
  rw [qE_symm L (u z) hy2, p1nz_ex_eq L u z η hy1]

/-- **The class `H³_loc` of `φ_{q'} ∘ M ∘ exp_u(η)`** at a point `y₀` where the section, read
at `z`, is of class `H³_loc` and the pair lies in `qDom`. -/
theorem p1nz_sobInvHloc_comp {u : X.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {M : Q → Q'}
    (hM : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ M) {η : Section E X} {z y₀ : X.S}
    (hy₀ : u y₀ ∈ (extChartAt 𝓘(ℝ, E) (u z)).source) (hb : SobInvHloc 3 (secAt u z η) y₀)
    (hdom : p1nzG u z η y₀ ∈ S2Q.qDom L (u z)) (q' : Q')
    (hq' : M (L.ex ⟨u y₀, η y₀⟩) ∈ (extChartAt 𝓘(ℝ, E') q').source) :
    SobInvHloc 3 (fun y => extChartAt 𝓘(ℝ, E') q' (M (L.ex ⟨u y, η y⟩))) y₀ := by
  have hsrc : ∀ᶠ y in 𝓝 y₀, u y ∈ (extChartAt 𝓘(ℝ, E) (u z)).source :=
    hu.continuous.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hy₀)
  obtain ⟨O, hOsub, hOo, hyO⟩ := mem_nhds_iff.1 hsrc
  have ha : SobInvHloc 3 (fun y => extChartAt 𝓘(ℝ, E) (u z) (u y)) y₀ :=
    p1nz_sobInvHloc_of_smooth hOo hyO fun y hy =>
      ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E) (u z)) (f := u) y
        (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E)]; exact hOsub hy)) (hu y)
  have hG : SobInvHloc 3 (p1nzG u z η) y₀ := p1nz_sobInvHloc_pair ha hb
  have hUo := isOpen_p1nzU (L := L) (E' := E') (u z) hM.continuous q'
  have hGU : p1nzG u z η y₀ ∈ p1nzU (E' := E') L (u z) M q' :=
    mem_p1nzU hdom (by rw [← p1nz_ex_eq L u z η hy₀]; exact hq')
  have hcomp := p1nz_sobInvHloc_smooth_comp hG hUo hGU
    (T := p1nzT (E' := E') L (u z) M q') fun xc h => contDiffAt_p1nzT hM h
  refine p1nz_sobInvHloc_congr hcomp ?_
  filter_upwards [hsrc, hG.continuousAt.preimage_mem_nhds (hUo.mem_nhds hGU)] with y hy1 hy2
  rw [p1nzT_eq M q' hy2.1, p1nz_ex_eq L u z η hy1]

end Hloc

/-! ## 5. Small sections -/

section Small

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (L : LocalAddition E Q)
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- **A section is small for the atlas `A`**: on the core of every disc, on `s ≥ s₀ + 1` of
every neck and at every nodal point the pair `(φ(u(y)), Γ η(y))`, read at the disc centre or the
nodal point, lies in the domain `qDom` of the local addition in the chart there. -/
def P1nzSmall (A : SectionAtlas (E := E) X u) (η : Section E X) : Prop :=
  (∀ i, ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
    p1nzG u (A.center i) η (X.discPt (A.center i) (A.ε i) p) ∈ S2Q.qDom L (u (A.center i))) ∧
  ∀ j, p1nzG u (A.node j) η (A.node j) ∈ S2Q.qDom L (u (A.node j)) ∧
    ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 →
      p1nzG u (A.node j) η (X.polar (A.hol j) p) ∈ S2Q.qDom L (u (A.node j))

/-- A positive lower bound of finitely many positive numbers. -/
lemma p1nz_inv_sum {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    0 < (1 + ∑ i, (r i)⁻¹)⁻¹ ∧ ∀ i, (1 + ∑ i, (r i)⁻¹)⁻¹ ≤ r i := by
  have hs : 0 ≤ ∑ i, (r i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hr i)).le
  refine ⟨by positivity, fun i => ?_⟩
  have h1 : (r i)⁻¹ ≤ 1 + ∑ i, (r i)⁻¹ := by
    have := Finset.single_le_sum (f := fun i => (r i)⁻¹)
      (fun j _ => (inv_pos.2 (hr j)).le) (Finset.mem_univ i)
    linarith
  exact inv_le_of_inv_le₀ (hr i) h1

variable (hT : ChartsOnto X) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  {A : SectionAtlas (E := E) X u} (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

include hT hu hA in
/-- **Sections of small norm are small for the atlas.** -/
theorem p1nz_exists_small : ∃ r > 0, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0),
    IsContSection u η → IsRep η v → ‖v‖ < r → P1nzSmall L A η := by
  have hd : ∀ i : Fin A.nd, ∃ r > 0, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0),
      IsContSection u η → IsRep η v → ‖v‖ < r →
        ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
          p1nzG u (A.center i) η (X.discPt (A.center i) (A.ε i) p) ∈
            S2Q.qDom L (u (A.center i)) := fun i => by
    have hO : IsOpen ((fun t : E × (E × (E2 →L[ℝ] E)) => (t.1, t.2.1)) ⁻¹'
        S2Q.qDom L (u (A.center i))) :=
      (S2Q.isOpen_qDom L _).preimage (by fun_prop)
    obtain ⟨r, hr, h⟩ := p1nz_exists_rad_disc hT hu hA δ h0 hmono i hO fun p hp =>
      zero_mem_qDom L _ ((extChartAt 𝓘(ℝ, E) (u (A.center i))).map_source
        (hA i p (closedDisc_sub_KP (p1sa_core_sub hp))))
    exact ⟨r, hr, fun η v hc hrep hv p hp => h η v hc hrep hv p hp⟩
  have hn : ∀ j : Fin A.nn, ∃ r > 0, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0),
      IsContSection u η → IsRep η v → ‖v‖ < r →
        p1nzG u (A.node j) η (A.node j) ∈ S2Q.qDom L (u (A.node j)) ∧
        ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 →
          p1nzG u (A.node j) η (X.polar (A.hol j) p) ∈ S2Q.qDom L (u (A.node j)) := fun j =>
    p1nz_exists_rad_neck hu δ h0 hmono j (S2Q.isOpen_qDom L _)
      (zero_mem_qDom L _ (mem_extChartAt_target _))
      fun p hp => zero_mem_qDom L _ ((extChartAt 𝓘(ℝ, E) (u (A.node j))).map_source
        (A.neck_chart j p (by linarith)).2)
  choose rd hrd hd' using hd
  choose rn hrn hn' using hn
  obtain ⟨h1, h1'⟩ := p1nz_inv_sum rd hrd
  obtain ⟨h2, h2'⟩ := p1nz_inv_sum rn hrn
  refine ⟨min (1 + ∑ i, (rd i)⁻¹)⁻¹ (1 + ∑ j, (rn j)⁻¹)⁻¹, lt_min h1 h2,
    fun η v hc hrep hv => ⟨fun i p hp => ?_, fun j => ?_⟩⟩
  · exact hd' i η v hc hrep (lt_of_lt_of_le hv ((min_le_left _ _).trans (h1' i))) p hp
  · exact hn' j η v hc hrep (lt_of_lt_of_le hv ((min_le_right _ _).trans (h2' j)))

end Small

/-! ## 6. The maps over `a = 0` -/

section TwoSpheres

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The class `SobInvAt` read in the chart at `c` gives the class `H^k_loc` at the points of
its source. -/
lemma p1nz_hloc_of_chart {k : ℕ} {c y : twoSpheres.S} (hy : y ∈ (chartAt E2 c).source)
    {f : twoSpheres.S → F}
    (h : SobInvAt sobInv_LE2 k (f ∘ (extChartAt 𝓘(ℝ, E2) c).symm) (extChartAt 𝓘(ℝ, E2) c y)) :
    SobInvHloc k f y := by
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  exact (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy f).2 (by
    rw [saG_chart_coe, saG_chart_symm_coe]; exact h)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

include hA in
/-- The class `SobInvAt` read in the polar coordinates of a neck gives the class `H³_loc`. -/
lemma p1nz_hloc_of_polar (j : Fin A.nn) {f : twoSpheres.S → F} {p₀ : ℝ × ℝ}
    (hS : SobInvAt saGL 3 (fun p => f (twoSpheres.polar (A.hol j) p)) p₀) :
    SobInvHloc 3 f (twoSpheres.polar (A.hol j) p₀) := by
  have hL : SobInvAt sobInv_Lℂ 3 (f ∘ (A.hol j).symm) (expPolar p₀) :=
    saG_sobInvAt_expPolar (F := f ∘ (A.hol j).symm) hS
  set y' := nodeU_chart.symm (expPolar p₀)
  rcases A.node_cases j with hj | hj
  · have hh : A.hol j = holChartInl := by rw [hA j, hj]; rfl
    have hL' : SobInvAt sobInv_Lℂ 3 ((f ∘ Sum.inl) ∘ (holChart (-1) (by norm_num)).symm)
        (expPolar p₀) := hL.congr (Eventually.of_forall fun w => by
          change f ((A.hol j).symm w) = f (Sum.inl ((holChart (-1) _).symm w))
          rw [hh]; exact congrArg f (nodeSec_holChartInl_symm w))
    have h1 : SobInvHloc 3 (f ∘ Sum.inl) y' := by
      refine (sobInvHloc_iff_hol (-1) (by norm_num) (nodeSa_chi_symm_mem _) _).2 ?_
      have e2 : holChart (-1) (by norm_num) y' = expPolar p₀ := nodeSa_chi_chi_symm _
      rw [e2]; exact hL'
    have h2 : SobInvHloc 3 f (Sum.inl y' : S22) := (sobInvHloc_inl_iff f y').2 h1
    have e3 : twoSpheres.polar (A.hol j) p₀ = (Sum.inl y' : S22) := by
      rw [hh]; exact nodeSec_holChartInl_symm (expPolar p₀)
    rw [e3]; exact h2
  · have hh : A.hol j = holChartInr := by rw [hA j, hj]; rfl
    have hL' : SobInvAt sobInv_Lℂ 3 ((f ∘ Sum.inr) ∘ (holChart (-1) (by norm_num)).symm)
        (expPolar p₀) := hL.congr (Eventually.of_forall fun w => by
          change f ((A.hol j).symm w) = f (Sum.inr ((holChart (-1) _).symm w))
          rw [hh]; exact congrArg f (nodeSec_holChartInr_symm w))
    have h1 : SobInvHloc 3 (f ∘ Sum.inr) y' := by
      refine (sobInvHloc_iff_hol (-1) (by norm_num) (nodeSa_chi_symm_mem _) _).2 ?_
      have e2 : holChart (-1) (by norm_num) y' = expPolar p₀ := nodeSa_chi_chi_symm _
      rw [e2]; exact hL'
    have h2 : SobInvHloc 3 f (Sum.inr y' : S22) := (sobInvHloc_inr_iff f y').2 h1
    have e3 : twoSpheres.polar (A.hol j) p₀ = (Sum.inr y' : S22) := by
      rw [hh]; exact nodeSec_holChartInr_symm (expPolar p₀)
    rw [e3]; exact h2

include hA in
/-- `u₀` maps the whole neck chart into the chart of `S²` at `e₂`. -/
lemma p1nz_fold_symm (j : Fin A.nn) (w : ℂ) :
    p1NFold ((A.hol j).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold (A.node j))).source := by
  rw [p1NFold_node j, hA j]
  rcases A.node_cases j with h | h
  · rw [h]
    change p1NFold (holChartInl.symm _) ∈ _
    rw [nodeSec_holChartInl_symm]
    exact p1n_mem_source_pt2 (nodeU_chart.map_target (mem_univ _))
  · rw [h]
    change p1NFold (holChartInr.symm _) ∈ _
    rw [nodeSec_holChartInr_symm]
    exact mem_extChartAt_source _

include hA in
/-- `u₀` in the neck chart and the chart of `S²` at `e₂` is smooth on `ℂ`. -/
lemma p1nz_fold_smooth (j : Fin A.nn) : ContDiff ℝ ∞ fun w : ℂ =>
    extChartAt 𝓘(ℝ, E2) (p1NFold (A.node j)) (p1NFold ((A.hol j).symm w)) := by
  rw [p1NFold_node j, hA j]
  rcases A.node_cases j with h | h
  · rw [h]
    have key : ContDiff ℝ ∞ fun w : ℂ => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w) := by
      refine contMDiff_iff_contDiff.1 fun w => ?_
      exact ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) (pt 2 : S2)) (f := nodeU_chart.symm) w
        (contMDiffAt_extChartAt' (by
          rw [← extChartAt_source 𝓘(ℝ, E2)]
          exact p1n_mem_source_pt2 (nodeU_chart.map_target (mem_univ _))))
        (contMDiff_holChart_symm (-1) (by norm_num) w)
    have key' : ContDiff ℝ ∞ fun w : ℂ =>
        extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold (holChartInl.symm w)) := by
      have e : (fun w : ℂ => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold (holChartInl.symm w))) =
          fun w : ℂ => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w) :=
        funext fun w => by rw [nodeSec_holChartInl_symm]; rfl
      rw [e]; exact key
    exact key'
  · rw [h]
    have key' : ContDiff ℝ ∞ fun w : ℂ =>
        extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold (holChartInr.symm w)) := by
      have e : (fun w : ℂ => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold (holChartInr.symm w))) =
          fun _ : ℂ => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) :=
        funext fun w => by rw [nodeSec_holChartInr_symm]; rfl
      rw [e]; exact contDiff_const
    exact key'

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (L : LocalAddition E2 S2)
  {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M) {η : Section E2 twoSpheres}
  {v : (blocks A δ h0 hmono) 0} (hc : IsContSection p1NFold η)
  (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
  (hs : P1nzSmall L (p1NAtlas A hA) η)

include hM hc hs in
/-- **`M ∘ exp_{u₀}(η)` is continuous** for a small continuous section `η`. -/
theorem p1nz_continuous : Continuous fun y => M (p1NPre L η y) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hu := contMDiff_p1NFold.continuous
  rcases (p1NAtlas A hA).cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact p1nz_continuousAt hu hM.continuous hc
      (p1NAtlas_discsInCharts hA i p (closedDisc_sub_KP (p1sa_core_sub hp))) (hs.1 i p hp)
  · exact p1nz_continuousAt hu hM.continuous hc (mem_extChartAt_source _) (hs.2 j).1
  · exact p1nz_continuousAt hu hM.continuous hc
      ((p1NAtlas A hA).neck_chart j p (by linarith)).2 ((hs.2 j).2 p hp)

include hM hc hr hs in
/-- **`φ_{q'} ∘ M ∘ exp_{u₀}(η)` is of class `H³_loc` away from the nodal points**, for a small
continuous section `η` represented by a block tuple and every chart `φ_{q'}` of `S²` at the
value. -/
theorem p1nz_sobInvHloc_chart {x : twoSpheres.S} (hx : x ∉ twoSpheres.nodalPts) (q' : S2)
    (hq' : M (p1NPre L η x) ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    SobInvHloc 3 (fun y => extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η y))) x := by
  have key : ∀ z y₀ : twoSpheres.S,
      p1NFold y₀ ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold z)).source →
      SobInvHloc 3 (secAt p1NFold z η) y₀ →
      p1nzG p1NFold z η y₀ ∈ S2Q.qDom L (p1NFold z) →
      M (p1NPre L η y₀) ∈ (extChartAt 𝓘(ℝ, E2) q').source →
      SobInvHloc 3 (fun y => extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η y))) y₀ :=
    fun z y₀ h1 h2 h3 h4 =>
      p1nz_sobInvHloc_comp (L := L) contMDiff_p1NFold hM h1 h2 h3 q' h4
  revert hq'
  rcases (p1NAtlas A hA).cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · refine key (A.center i) _
      (p1NAtlas_discsInCharts hA i p (closedDisc_sub_KP (p1sa_core_sub hp))) ?_ (hs.1 i p hp)
    refine p1nz_hloc_of_chart (by
      rw [← extChartAt_source (I := 𝓘(ℝ, E2))]
      exact discPt_mem_source twoSpheres_target _ _ _) ?_
    rw [extChartAt_discPt twoSpheres_target]
    exact p1nz_disc_sobInvAt (A := p1NAtlas A hA) twoSpheres_target contMDiff_p1NFold
      (p1NAtlas_discsInCharts hA) δ h0 hmono hc hr i hp
  · exact absurd (p1n_node_nodal j) hx
  · exact key (A.node j) _ ((p1NAtlas A hA).neck_chart j p (by linarith)).2
      (p1nz_hloc_of_polar hA j
        (p1nz_neck_sobInvAt (A := p1NAtlas A hA) contMDiff_p1NFold.continuous hc hr j hp))
      ((hs.2 j).2 p hp)

include hM hc hr hs in
/-- **`M ∘ exp_{u₀}(η)` is of class `H³_loc` away from the nodal points**, for a small
continuous section `η` represented by a block tuple. -/
theorem p1nz_isHlocNear {x : twoSpheres.S} (hx : x ∉ twoSpheres.nodalPts) :
    twoSpheres.IsHlocNear (E := E2) 3 (fun y => M (p1NPre L η y)) x :=
  p1sr_isHlocNear_of twoSpheres twoSpheres_target
    (p1nz_continuous hA L hM hc hs).continuousAt
    (p1nz_sobInvHloc_chart hA L hM hc hr hs hx _ (mem_extChartAt_source _))

set_option maxHeartbeats 1000000 in
include hA hM hc hr hs in
/-- **The class `(3, δ₀)` of `M ∘ exp_{u₀}(η)` at a nodal point, read in a chart `φ_{q'}` of
`S²`**, `0 ≤ δ₀ < 2π`, for a small continuous section `η` represented by a block tuple: in the
neck chart the pair `(φ(u₀), Γ η)` is the sum of a smooth map and a map of class `(3, δ₀)`
(`p1nz_neck_memH`), and `φ_{q'} ∘ M ∘ ex` is a smooth function of the pair
(`p1nz_memH_comp_polar`). -/
theorem p1nz_class_chart (hδ0 : 0 ≤ δ 0) (hδ : δ 0 < 2 * Real.pi) (j : Fin A.nn) (q' : S2)
    (hq' : M (p1NPre L η (A.node j)) ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    ∃ s₁ : ℝ, (∀ p : ℝ × ℝ, s₁ ≤ p.1 →
        M (p1NPre L η (twoSpheres.polar (A.hol j) p)) ∈ (extChartAt 𝓘(ℝ, E2) q').source) ∧
      ∀ ℓ : E2 →L[ℝ] ℝ, MemH 3 (δ 0) fun p : ℝ × ℝ => Real.smoothTransition (p.1 - s₁) *
        ℓ (extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η (twoSpheres.polar (A.hol j) p))) -
          extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η (A.node j)))) := by
  set x := A.node j with hxdef
  set φ := A.hol j with hφdef
  have hφ : twoSpheres.IsHolChart φ x := A.isHol j
  have hφt : φ.target = univ := by rw [hφdef, hA j]; exact nodeChart_target _
  have hx0 : φ x = 0 := hφ.2.1
  have hsymm0 : φ.symm 0 = x := by rw [← hx0]; exact φ.left_inv hφ.1
  have hsrc : ∀ w : ℂ, p1NFold (φ.symm w) ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold x)).source :=
    p1nz_fold_symm hA j
  set f : ℂ → E2 := fun w => extChartAt 𝓘(ℝ, E2) (p1NFold x) (p1NFold (φ.symm w)) with hfdef
  have hf : ContDiff ℝ ∞ f := p1nz_fold_smooth hA j
  set b : ℂ → E2 := fun w => secAt p1NFold x η (φ.symm w) with hbdef
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (g := secAt p1NFold x η) (f := φ.symm)
      (continuousAt_secAt contMDiff_p1NFold.continuous hc (hsrc w))
      (φ.continuousAt_symm (by rw [hφt]; trivial))
  have hb0 : b 0 = η x := by
    simp only [hbdef, hsymm0]
    exact p1nz_secAt_node (A := p1NAtlas A hA) j η
  set W : ℂ → E2 × E2 := fun w => (f w, b w) with hWdef
  set s' : ℝ := max 0 (A.s0 j) + 1 with hs'
  have hH : ∀ ℓ : E2 × E2 →L[ℝ] ℝ, MemH 3 (δ 0) fun p : ℝ × ℝ =>
      Real.smoothTransition (p.1 - s') * ℓ (W (expPolar p) - W 0) := by
    intro ℓ
    set ℓ₁ : E2 →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.inl ℝ E2 E2) with hℓ₁
    set ℓ₂ : E2 →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.inr ℝ E2 E2) with hℓ₂
    have h1 := nodeSec_memH_neck hf ℓ₁ 3 hδ
    have h1' := p1nz_recut_full hδ0 isOpen_univ (mem_univ (0 : ℂ)) (a := 0) (b := s')
      (by rw [hs']; linarith [le_max_left 0 (A.s0 j)]) (fun _ _ => mem_univ _)
      (G := fun w => ℓ₁ (f w - f 0))
      (ℓ₁.continuous.comp_continuousOn ((hf.continuous.sub continuous_const).continuousOn))
      (by simpa using h1)
    have h2 := p1nz_neck_memH (A := p1NAtlas A hA) hr j ℓ₂
    have h2' := p1nz_recut_full hδ0 isOpen_univ (mem_univ (0 : ℂ)) (a := A.s0 j) (b := s')
      (by rw [hs']; linarith [le_max_right 0 (A.s0 j)]) (fun _ _ => mem_univ _)
      (G := fun w => ℓ₂ (b w - b 0))
      (ℓ₂.continuous.comp_continuousOn ((hbc.sub continuous_const).continuousOn))
      (by rw [hb0]; exact h2)
    refine memH_congr (p1nz_memH_add hδ0 h1'.2 h2'.2 h1'.1 h2'.1)
      (Eventually.of_forall fun p => ?_)
    have e : W (expPolar p) - W 0 =
        ContinuousLinearMap.inl ℝ E2 E2 (f (expPolar p) - f 0) +
          ContinuousLinearMap.inr ℝ E2 E2 (b (expPolar p) - b 0) := by
      simp [hWdef]
    simp only
    rw [e, map_add, mul_add]
    rfl
  have hWc : ContinuousOn W univ := (hf.continuous.prodMk hbc).continuousOn
  have hex : ∀ w : ℂ, p1NPre L η (φ.symm w) = qEx L (p1NFold x) (W w) := fun w =>
    p1nz_ex_eq (X := twoSpheres) L p1NFold x η (hsrc w)
  have hW0 : W 0 ∈ p1nzU (E' := E2) L (p1NFold x) M q' := by
    refine mem_p1nzU (L := L) ?_ ?_
    · have h1 : W 0 = p1nzG p1NFold x η x := by
        change p1nzG p1NFold x η (φ.symm 0) = _
        rw [hsymm0]
      rw [h1]; exact (hs.2 j).1
    · rw [← hex 0, hsymm0]; exact hq'
  obtain ⟨s₁, hs₁, hmemU, hMem⟩ := p1nz_memH_comp_polar (by norm_num) hδ0 isOpen_univ
    (mem_univ (0 : ℂ)) (s₀ := s') (fun _ _ => mem_univ _) hWc hH
    (isOpen_p1nzU (L := L) (E' := E2) (p1NFold x) hM.continuous q') hW0
    (g := p1nzT (E' := E2) L (p1NFold x) M q') (fun y hy => contDiffAt_p1nzT hM hy)
  have hval : ∀ w : ℂ, W w ∈ p1nzU (E' := E2) L (p1NFold x) M q' →
      extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η (φ.symm w))) =
        p1nzT (E' := E2) L (p1NFold x) M q' (W w) ∧
      M (p1NPre L η (φ.symm w)) ∈ (extChartAt 𝓘(ℝ, E2) q').source := fun w hw =>
    ⟨by rw [hex w, p1nzT_eq M q' hw.1], by rw [hex w]; exact p1nzU_ex hw⟩
  refine ⟨s₁, fun p hp => (hval _ (hmemU p hp)).2, fun ℓ => ?_⟩
  refine memH_congr (hMem ℓ) (Eventually.of_forall fun p => ?_)
  by_cases hp : p.1 ≤ s₁
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hp
    have e1 := (hval _ (hmemU p hp.le)).1
    have e0 := (hval 0 hW0).1
    rw [hsymm0] at e0
    simp only
    rw [← e1, ← e0]
    rfl

include hA hM hc hr hs in
/-- **`M ∘ exp_{u₀}(η)` is of class `(3, δ₀)` at the nodal points**, `0 ≤ δ₀ < 2π`, for a small
continuous section `η` represented by a block tuple. -/
theorem p1nz_isClassNear (hδ0 : 0 ≤ δ 0) (hδ : δ 0 < 2 * Real.pi) (j : Fin A.nn) :
    twoSpheres.IsClassNear (E := E2) 3 (δ 0) (fun y => M (p1NPre L η y)) (A.node j) := by
  obtain ⟨s₁, h1, h2⟩ := p1nz_class_chart hA L hM hc hr hs hδ0 hδ j
    (M (p1NPre L η (A.node j))) (mem_extChartAt_source _)
  have hφt : (A.hol j).target = univ := by rw [hA j]; exact nodeChart_target _
  exact ⟨A.hol j, A.isHol j, s₁, fun p hp => ⟨by rw [hφt]; trivial, h1 p hp⟩, h2⟩

end TwoSpheres

/-! ## 7. The regularity over `a = 0` -/

section Reg0

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (L : LocalAddition E2 S2)

/-- **The regularity of the maps over `a = 0`**: for `x ∈ E_{u₀}` whose section `η_x` is small
for the atlas at `u₀`, and `0 ≤ δ₀ < 2π`, the map `M_c ∘ exp_{u₀}(η_x)` is continuous, of class
`(3, δ₀)` at the nodal points, of class `H³_loc` elsewhere, and has matching values at the
node. -/
theorem p1nz_reg0_of_small (hδ : δ 0 < 2 * Real.pi) (c : p1Conf3)
    (x : (p1NEuSc hA δ h0 hmono hD) 0)
    (hs : P1nzSmall L (p1NAtlas A hA) (p1NEta hA δ h0 hmono hD x)) :
    P1NReg0 (δ 0) (p1NMap0 L c (p1NEta hA δ h0 hmono hD x)) := by
  obtain ⟨hc, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hM := contMDiff_p1Mob_left c
  refine ⟨p1nz_continuous hA L hM hc hs, fun y hy => ?_, fun y hy =>
    p1nz_isHlocNear hA L hM hc hr hs hy, p1NMap0_matching L c hm⟩
  obtain ⟨q, hq, hyq⟩ := hy
  obtain ⟨j, rfl⟩ := A.nodal_node q hq y hyq
  exact p1nz_isClassNear hA L hM hc hr hs h0 hδ j

/-- **The radius of regularity**: there is `r₀ > 0` such that for every `x ∈ E_{u₀}` with
`‖x‖ < r₀` the section `η_x` is small for the atlas at `u₀`. -/
theorem p1nz_exists_small_eta : ∃ r₀ > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r₀ →
    P1nzSmall L (p1NAtlas A hA) (p1NEta hA δ h0 hmono hD x) := by
  obtain ⟨r, hr, h⟩ := p1nz_exists_small L (A := p1NAtlas A hA) twoSpheres_target
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  exact h _ x.1 hc hrep hx

/-- **`P1NReg0` for small `x`**: there is `r₀ > 0` such that for every centre `c` and every
`x ∈ E_{u₀}` with `‖x‖ < r₀`, `M_c ∘ exp_{u₀}(η_x)` satisfies `P1NReg0 δ₀`; `0 ≤ δ₀ < 2π`. -/
theorem p1nz_exists_reg0 (hδ : δ 0 < 2 * Real.pi) :
    ∃ r₀ > 0, ∀ (c : p1Conf3) (x : (p1NEuSc hA δ h0 hmono hD) 0), ‖x‖ < r₀ →
      P1NReg0 (δ 0) (p1NMap0 L c (p1NEta hA δ h0 hmono hD x)) := by
  obtain ⟨r₀, hr₀, h⟩ := p1nz_exists_small_eta hA δ h0 hmono hD L
  exact ⟨r₀, hr₀, fun c x hx => p1nz_reg0_of_small hA δ h0 hmono hD L hδ c x (h x hx)⟩

end Reg0

end GWMemoir

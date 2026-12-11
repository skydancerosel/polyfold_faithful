import GWMemoir.P1HolSF
import GWMemoir.S2SecDeriv
import GWMemoir.S2MapDisc

/-!
# Regularity of `ex_id(ξ)` for sections of class `(3, δ₀)` at `u = id`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), (4.2)
(p. 102) and Theorem 1.12 (p. 9), for `sphere3`, `Q = S²` with the radial local addition, an
almost complex structure `J` of `S²`, at the centre `u = id` (`ncMU`), for a section atlas `A`
whose discs lie in the charts of `S²`.

The disc blocks of an element of `H^{3,δ₀}_c(S², u*TS²)` lie in `H³` of the strip, and `H³ ⊂ C¹`
(`GWMemoir.exists_C1_rep`, packaged per disc and coordinate as `GWMemoir.DiscC1U`).  Hence a
continuous section `ξ` represented by a block tuple is `C¹` read in the chart of `S²` at every disc
centre, on the disc `r² < 1/8`.  For `ξ` in the ball of radius `s2Rad J A` the pair
`(x, c̃(x))` lies where the local addition and the transport are defined and invertible in the
chart (`s2Good`), and the two regularity inputs of `GWMemoir.p1_s2F_zero_iff` follow.

* `p1r_contDiffAt_cU`: the disc coordinate `c_{i,k}` is `C¹` on `r² < 1/8`;
* **`p1r_contDiffAt_s2C`**: `c̃_i = s2C (A.center i) ξ` is `C¹` at `place_i(p)` for `r²(p) < 1/8`;
* **`p1_mdifferentiableAt_ex`**: `ex_id(ξ)` is differentiable at every point;
* **`p1_isContForm_s2Fu`**: the form `f_u(ξ) = Γ⁻¹ ∂̄_J ex_id(ξ)` is continuous (`IsContForm`);
* **`p1_s2F_zero_iff'`**: for `‖x‖ < p1SecRad A` representing a continuous `ξ` with
  `ξ(eᵢ) = 0`, `s2F x = 0 ↔ x = 0`, with no further hypotheses;
* `p1_s2F_zero_iff'_hyps`: `x = 0` satisfies its hypotheses;
* `p1_s2F_zero_iff_of_rep`: the same statement with the section taken from `x`
  (`GWMemoir.s2_exists_rep`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Metric Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The section is `C¹` in the disc charts -/

section Disc

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The `C¹` representative of a disc block is `C¹` on the open strip. -/
lemma p1r_contDiffAt_g {v : (blocks A δ h0 hmono) 0} {η : Section E2 sphere3} {i : Fin A.nd}
    {k : Fin (Module.finrank ℝ E2)} (D : DiscC1U A δ h0 hmono v η i k) {p : ℝ × ℝ}
    (hp : p ∈ openStrip) : ContDiffAt ℝ 1 D.g p := by
  refine contDiffAt_one_iff.2 ⟨fun x => D.gd 0 x • ContinuousLinearMap.fst ℝ ℝ ℝ +
    D.gd 1 x • ContinuousLinearMap.snd ℝ ℝ ℝ, openStrip, isOpen_openStrip.mem_nhds hp, ?_, D.deriv⟩
  exact (((D.cont_gd 0).smul continuous_const).add
    ((D.cont_gd 1).smul continuous_const)).continuousOn

/-- **The disc coordinate `c_{i,k}` is `C¹` on `r² < 1/8`.** -/
lemma p1r_contDiffAt_cU {v : (blocks A δ h0 hmono) 0} {η : Section E2 sphere3} {i : Fin A.nd}
    {k : Fin (Module.finrank ℝ E2)} (D : DiscC1U A δ h0 hmono v η i k) {p : ℝ × ℝ}
    (hp : p ∈ discD) : ContDiffAt ℝ 1 (cU A i k η) p := by
  have hev : (fun p => D.g p * (discCut p)⁻¹) =ᶠ[𝓝 p] cU A i k η := by
    filter_upwards [isOpen_discD.mem_nhds hp] with p' hp'
    rw [D.eq (discD_sub hp'), mul_comm, ← mul_assoc, inv_mul_cancel₀ (discCut_pos hp').ne',
      one_mul]
  have hcut : ContDiffAt ℝ 1 discCut p :=
    contDiff_discCut.contDiffAt.of_le (by exact_mod_cast le_top)
  exact ((p1r_contDiffAt_g D (discD_sub hp)).mul
    (hcut.inv (discCut_pos hp).ne')).congr_of_eventuallyEq hev.symm

variable {η : Section E2 sphere3} (hc : IsContSection ncMU η) {v : (blocks A δ h0 hmono) 0}
  (hr : IsRep η v)

include hA hc hr in
/-- **The section read in the chart at a disc centre is `C¹` on the disc**: `c̃_i = s2C z_i ξ` is
`C¹` at every `x` with `placeInv x` in `r² < 1/8`. -/
theorem p1r_contDiffAt_s2C (i : Fin A.nd) {x : E2}
    (hx : placeInv (X := sphere3) (A.center i) (A.ε i) x ∈ discD) :
    ContDiffAt ℝ 1 (s2C (A.center i) η) x := by
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  have D : ∀ k, DiscC1U A δ h0 hmono v η i k := fun k =>
    (exists_discC1U sphere3_chartsOnto contMDiff_ncMU hA δ h0 hmono hc hr i k).some
  have he : s2C (A.center i) η = fun x =>
      ∑ k, cU A i k η (placeInv (X := sphere3) (A.center i) (A.ε i) x) •
        Module.finBasis ℝ E2 k := funext (s2C_eq_sum A i η hε)
  rw [he]
  have hpi : ContDiffAt ℝ 1 (placeInv (X := sphere3) (A.center i) (A.ε i)) x :=
    (contDiff_placeInv (X := sphere3) _ _).contDiffAt.of_le (by exact_mod_cast le_top)
  exact ContDiffAt.sum fun k _ =>
    ((p1r_contDiffAt_cU (D k) hx).comp x hpi).smul contDiffAt_const

end Disc

/-! ## 2. At a point of a disc core -/

section Core

variable (J : AlmostComplexStructure E2 S2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hA : DiscsInCharts A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {η : Section E2 sphere3} (hc : IsContSection ncMU η) {v : (blocks A δ h0 hmono) 0}
  (hr : IsRep η v) (hv : ‖v‖ < s2Rad J A)

include hc hr hv in
/-- On the ball, `(x, c̃_i(x))` lies in `s2Good` at the points `x = place_i(p)`, `p ∈ KP`. -/
lemma p1r_mem_s2Good (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ KP) :
    (sphere3.place (A.center i) (A.ε i) p,
      s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) ∈ s2Good J (A.center i) :=
  s2BlkEps_spec J A i p hp _
    ((s2_small_of_norm_lt J hc hr hv i p hp).trans (by linarith [s2BlkEps_pos J A]))

include hA hc hr in
/-- At `x = place_i(p)`, `r²(p) < 1/8`, the chart coordinate `c̃_i` is `C¹`. -/
lemma p1r_contDiffAt_s2C_place (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    ContDiffAt ℝ 1 (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) p) := by
  refine p1r_contDiffAt_s2C hA hc hr i ?_
  rwa [placeInv_place _ (A.ε_pos i).ne']

include hA hc hr hv in
/-- **At a point of a disc, `W = s2W z_i ξ` is `C¹`.** -/
lemma p1r_contDiffAt_s2W (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    ContDiffAt ℝ 1 (s2W (A.center i) η) (sphere3.place (A.center i) (A.ε i) p) := by
  set z := A.center i
  set x := sphere3.place z (A.ε i) p
  have hcd := p1r_contDiffAt_s2C_place hA hc hr i hp
  have hdom : (x, s2C z η x) ∈ s2Dom z :=
    s2Good_sub J z (p1r_mem_s2Good J hc hr hv i (discD_sub_KP hp))
  have hE : ContDiffAt ℝ 1 (s2E z) (x, s2C z η x) :=
    ((contDiffOn_s2E z).contDiffAt ((isOpen_s2Dom z).mem_nhds hdom)).of_le
      (by exact_mod_cast le_top)
  exact hE.comp x (contDiffAt_id.prodMk hcd)

include hA hc hr hv in
/-- **`ex_id(ξ)` is differentiable at the points of the discs.** -/
lemma p1r_mdifferentiableAt_discPt (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Ex η) (sphere3.discPt (A.center i) (A.ε i) p) := by
  set z := A.center i
  set x := sphere3.place z (A.ε i) p
  have hcd := p1r_contDiffAt_s2C_place hA hc hr i hp
  have hdom : (x, s2C z η x) ∈ s2Dom z :=
    s2Good_sub J z (p1r_mem_s2Good J hc hr hv i (discD_sub_KP hp))
  exact (s2_mfderiv_of_chart z (f := p1Ex η)
    ((p1r_contDiffAt_s2W J hA hc hr hv i hp).differentiableAt one_ne_zero)
    (s2W_eventually z η hdom hcd.continuousAt)).1

set_option maxRecDepth 20000 in
include hA hc hr hv in
/-- **`f_u(ξ)` read in the chart at a disc centre is continuous at the points of the disc.** -/
lemma p1r_continuousAt_formAt_chart (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    ContinuousAt (fun x => formAt ncMU (A.center i) (s2Fu J ncMU η)
      ((extChartAt 𝓘(ℝ, E2) (A.center i)).symm x)) (sphere3.place (A.center i) (A.ε i) p) := by
  set z := A.center i
  set x₀ := sphere3.place z (A.ε i) p
  have hcd := p1r_contDiffAt_s2C_place hA hc hr i hp
  have hWd := p1r_contDiffAt_s2W J hA hc hr hv i hp
  have hgood := p1r_mem_s2Good J hc hr hv i (discD_sub_KP hp)
  have hpair : ContinuousAt (fun x => (x, s2C z η x)) x₀ := continuousAt_id.prodMk hcd.continuousAt
  -- the formula holds near `x₀`
  have hev1 : ∀ᶠ x in 𝓝 x₀, (x, s2C z η x) ∈ s2Good J z :=
    hpair.preimage_mem_nhds (isOpen_s2Good.mem_nhds hgood)
  have hev2 : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 (s2C z η) x := hcd.eventually (by simp)
  have hEq : (fun x => formAt ncMU z (s2Fu J ncMU η) ((extChartAt 𝓘(ℝ, E2) z).symm x)) =ᶠ[𝓝 x₀]
      fun x => Ring.inverse (s2Gam J z (x, s2C z η x)) ∘L
        ((1 / 2 : ℝ) • (fderiv ℝ (s2W z η) x +
          (s2J J z (s2W z η x)) ∘L (fderiv ℝ (s2W z η) x) ∘L s2J jStd z x)) := by
    filter_upwards [hev1, hev2] with x h1 h2
    exact s2_formAt_eq J z η (s2Good_sub J z h1) (h2.differentiableAt one_ne_zero)
  refine ContinuousAt.congr ?_ hEq.symm
  -- continuity of the formula
  have hG0 : ContinuousAt (s2Gam J z) (x₀, s2C z η x₀) :=
    (contDiffOn_s2Gam J z).continuousOn.continuousAt
      ((isOpen_s2Dom z).mem_nhds (s2Good_sub J z hgood))
  have hGam : ContinuousAt (s2Gam J z ∘ fun x => (x, s2C z η x)) x₀ :=
    ContinuousAt.comp_of_eq hG0 hpair rfl
  have hU : IsUnit (s2Gam J z (x₀, s2C z η x₀)) := hgood.2
  have hInv : ContinuousAt (Ring.inverse ∘ s2Gam J z ∘ fun x => (x, s2C z η x)) x₀ := by
    have h : ContinuousAt Ring.inverse (s2Gam J z (x₀, s2C z η x₀)) := by
      have h' := NormedRing.inverse_continuousAt hU.unit
      rwa [hU.unit_spec] at h'
    exact ContinuousAt.comp_of_eq h hGam rfl
  have hDW : ContinuousAt (fderiv ℝ (s2W z η)) x₀ :=
    (hWd.fderiv_right (m := 0) (by simp)).continuousAt
  have hJW : ContinuousAt (fun x => s2J J z (s2W z η x)) x₀ :=
    (contDiff_s2J J z).continuous.continuousAt.comp hWd.continuousAt
  have hj : ContinuousAt (s2J jStd z) x₀ := (contDiff_s2J jStd z).continuous.continuousAt
  have hin : ContinuousAt (fun x => (1 / 2 : ℝ) • (fderiv ℝ (s2W z η) x +
      (s2J J z (s2W z η x)) ∘L (fderiv ℝ (s2W z η) x) ∘L s2J jStd z x)) x₀ :=
    (ContinuousAt.add hDW (hJW.clm_comp (hDW.clm_comp hj))).const_smul (1 / 2 : ℝ)
  exact hInv.clm_comp hin

end Core

/-! ## 3. The regularity inputs of Lemma A -/

section Reg

variable (J : AlmostComplexStructure E2 S2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hA : DiscsInCharts A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {η : Section E2 sphere3} (hc : IsContSection ncMU η) {v : (blocks A δ h0 hmono) 0}
  (hr : IsRep η v) (hv : ‖v‖ < s2Rad J A)

include hA hc hr hv in
/-- **`ex_id(ξ)` is differentiable at every point** for a continuous section `ξ` represented by a
block tuple in the ball of radius `s2Rad J A`. -/
theorem p1_mdifferentiableAt_ex (y : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Ex η) y := by
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · exact p1r_mdifferentiableAt_discPt J hA hc hr hv i (mem_discD_of_core hp)
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

/-- A form read in the charts at `z` and at `z'`: `formAt z' ξ y = Γ_{z → z'} ∘ formAt z ξ y ∘
Γ_{z' → z}` on the common chart domain (`u = id`). -/
lemma p1r_formAt_change (ξ : Form E2 sphere3) {z z' y : S2}
    (hz : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (hz' : y ∈ (extChartAt 𝓘(ℝ, E2) z').source) :
    formAt ncMU z' ξ y = (tangentCoordChange 𝓘(ℝ, E2) z z' y) ∘L (formAt ncMU z ξ y) ∘L
      (tangentCoordChange 𝓘(ℝ, E2) z' z y) := by
  ext1 w
  simp only [formAt, ContinuousLinearMap.comp_apply]
  change tangentCoordChange 𝓘(ℝ, E2) y z' y (ξ y (tangentCoordChange 𝓘(ℝ, E2) z' y y w)) =
    tangentCoordChange 𝓘(ℝ, E2) z z' y (tangentCoordChange 𝓘(ℝ, E2) y z y
      (ξ y (tangentCoordChange 𝓘(ℝ, E2) z y y (tangentCoordChange 𝓘(ℝ, E2) z' z y w))))
  have hy : y ∈ (extChartAt 𝓘(ℝ, E2) y).source := mem_extChartAt_source y
  rw [tangentCoordChange_comp (w := z') (x := z) (y := y) (z := y) ⟨⟨hz', hz⟩, hy⟩,
    tangentCoordChange_comp (w := y) (x := z) (y := z') (z := y) ⟨⟨hy, hz⟩, hz'⟩]

include hA hc hr hv in
/-- **The form `f_u(ξ) = Γ⁻¹ ∂̄_J ex_id(ξ)` is continuous** (`IsContForm`) for a continuous
section `ξ` represented by a block tuple in the ball of radius `s2Rad J A`. -/
theorem p1_isContForm_s2Fu : IsContForm ncMU (s2Fu J ncMU η) := by
  intro z' y₀ hy₀
  have hy₀' : y₀ ∈ (extChartAt 𝓘(ℝ, E2) z').source := hy₀.1
  refine ContinuousAt.continuousWithinAt ?_
  rcases A.cover y₀ with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  set z := A.center i
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set y₀ := sphere3.discPt z (A.ε i) p with hy₀_def
  have hpD : p ∈ discD := mem_discD_of_core hp
  have hyz : y₀ ∈ ψ.source := discPt_mem_source sphere3_chartsOnto _ _ _
  have hψy : ψ y₀ = sphere3.place z (A.ε i) p := extChartAt_discPt sphere3_chartsOnto _ _ _
  -- continuity in the chart at `z`
  have h1 : ContinuousAt (formAt ncMU z (s2Fu J ncMU η)) y₀ := by
    have hc1 := p1r_continuousAt_formAt_chart J hA hc hr hv i hpD
    rw [← hψy] at hc1
    have hc2 := hc1.comp (continuousAt_extChartAt' (I := 𝓘(ℝ, E2)) hyz)
    refine hc2.congr ?_
    filter_upwards [(isOpen_extChartAt_source z).mem_nhds hyz] with y hy
    simp only [Function.comp_apply]
    rw [ψ.left_inv hy]
  -- the change to the chart at `z'`
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ ψ.source ∩ (extChartAt 𝓘(ℝ, E2) z').source :=
    ((isOpen_extChartAt_source z).inter (isOpen_extChartAt_source z')).mem_nhds ⟨hyz, hy₀'⟩
  have hT1 : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) z z' y) y₀ :=
    continuousAt_tcc hyz hy₀'
  have hT2 : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) z' z y) y₀ :=
    continuousAt_tcc hy₀' hyz
  refine (hT1.clm_comp (h1.clm_comp hT2)).congr ?_
  filter_upwards [hev] with y hy
  exact (p1r_formAt_change _ hy.1 hy.2).symm

end Reg

/-! ## 4. The zeros of `f_u` without regularity hypotheses -/

section Zero

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The zeros of `f_u` at `u = id` with the marked points fixed**: let `‖x‖ < p1SecRad A`
represent the continuous section `ξ` with `ξ(eᵢ) = 0` for `i = 0, 1, 2`.  Then `s2F x = 0`
exactly when `x = 0`.  The differentiability of `ex_id(ξ)` and the continuity of `f_u(ξ)`
(`GWMemoir.p1_s2F_zero_iff`) follow from `H³ ⊂ C¹` on the discs. -/
theorem p1_s2F_zero_iff' {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {x : (s2SecSc hA δ h0 hmono) 0} (hx : ‖x‖ < p1SecRad A) (hr : IsRep η x.1)
    (hz : ∀ i, η (pt i) = 0) :
    s2F jStd hA G δ h0 hmono x = 0 ↔ x = 0 := by
  have hv : ‖x.1‖ < s2Rad jStd A := hx.trans_le p1SecRad_le
  exact p1_s2F_zero_iff hA G δ h0 hmono hc hx hr hz
    (p1_mdifferentiableAt_ex jStd hA hc hr hv) (p1_isContForm_s2Fu jStd hA hc hr hv)

/-- **The hypotheses of `p1_s2F_zero_iff'` are satisfiable**: `x = 0` with `ξ = 0`. -/
theorem p1_s2F_zero_iff'_hyps :
    IsContSection ncMU (0 : Section E2 sphere3) ∧
      ‖(0 : (s2SecSc hA δ h0 hmono) 0)‖ < p1SecRad A ∧
      IsRep (0 : Section E2 sphere3) (0 : (s2SecSc hA δ h0 hmono) 0).1 ∧
      (∀ i, (0 : Section E2 sphere3) (pt i) = 0) :=
  let h := p1_s2F_zero_iff_hyps hA δ h0 hmono
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **The zeros of `f_u` on the ball, with the section taken from `x`**: if `‖x‖ < p1SecRad A`
and some continuous section `ξ` represented by `x` vanishes at `e₀, e₁, e₂`, then
`s2F x = 0 ↔ x = 0`. -/
theorem p1_s2F_zero_iff_of_rep {x : (s2SecSc hA δ h0 hmono) 0} (hx : ‖x‖ < p1SecRad A)
    (hz : ∃ η : Section E2 sphere3, IsContSection ncMU η ∧ IsRep η x.1 ∧ ∀ i, η (pt i) = 0) :
    s2F jStd hA G δ h0 hmono x = 0 ↔ x = 0 := by
  obtain ⟨η, hc, hr, hz⟩ := hz
  exact p1_s2F_zero_iff' hA G δ h0 hmono hc hx hr hz

/-- `x = 0` satisfies the hypotheses of `p1_s2F_zero_iff_of_rep`. -/
theorem p1_s2F_zero_iff_of_rep_hyps :
    ‖(0 : (s2SecSc hA δ h0 hmono) 0)‖ < p1SecRad A ∧
      ∃ η : Section E2 sphere3, IsContSection ncMU η ∧
        IsRep η (0 : (s2SecSc hA δ h0 hmono) 0).1 ∧ ∀ i, η (pt i) = 0 :=
  let h := p1_s2F_zero_iff'_hyps hA δ h0 hmono
  ⟨h.2.1, 0, h.1, h.2.2.1, h.2.2.2⟩

end Zero

end GWMemoir

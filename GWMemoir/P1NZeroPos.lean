import GWMemoir.P1NZeroArea
import GWMemoir.P1NZeroClose

/-!
# The area of `M_c ∘ exp_{u₀}(η)` on the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3), for
the ghost-bubble chart of `Z_{0,3}(ℙ¹)` over the gluing parameter `a = 0`
(`GWMemoir.P1NodeGlue`): for a section `η` along `u₀` of small norm, the area of
`w = M_c ∘ exp_{u₀}(η)` on the main sphere of `twoSpheres` is positive.

## The argument

The centre `w₀ = M_c ∘ u₀` is holomorphic with injective differential on the main sphere.  The
map `w` is `C¹` away from the nodal point and decays there (`GWMemoir.P1NZeroArea`), and it is
`C¹`-close to `w₀` on the disc cores (`GWMemoir.P1NZeroClose`).  The interpolation of
`GWMemoir.P1NAreaInterp` and `GWMemoir.P1NAreaCol` replaces `w` by `w₀` near the nodal point:

* `N = p1nzpN A`, a closed disc about `e₂` in the coordinate `σ₋₁` which contains the nodal
  point and the necks `s ≥ s₀ + 1` of the main sphere (`p1nzp_neck_mem`); a point of the main
  sphere outside `N` lies in a disc core (`p1nzp_cover`);
* `U = {y | d₀ < dist(y, -e₂)}` on the main sphere, with `N ⊆ U`; `β` a cut-off with `β = 1`
  near `N` and support in `U`;
* on `C = {d₀ ≤ dist(y, -e₂)}` the charts are `φ_i` at `i = inl e₂` and `φ_q` at
  `q = -M_c(-e₂)`; on `D = {dist(y, -e₂) ≤ d₀}` they are the charts at `inl (-e₂)` and at
  `-M_c(e₂)`;
* where `β = 0` nearby, `ω(dw v, dw (j v)) ≥ 0` by the radius of `p1na_col_exists_rho` on `C`
  and on `D` and `C¹`-closeness (`p1nzp_form_nonneg`); on the collar the bounds are those of
  `P1NAInterp.area_pos_of_holo_col`.

## Contents

* `p1nzp_form_nonneg`: `ω(dw v, dw (j v)) ≥ 0` from the reading in a chart of the surface and a
  chart of `S²`;
* `p1nzpRho`, `p1nzpN`, `p1nzp_neck_mem`, `p1nzp_cover`: the neck region of the main sphere;
* **`p1nzp_exists_close`**: `C¹`-closeness on the disc cores inside a closed set, all discs at
  once; **`p1nzp_exists_close_neck`**: `C⁰`-closeness on the necks;
* **`p1nzp_exists_area_main`**: there is `r > 0` such that for every continuous section `η`
  represented by `v` with `‖v‖ < r`, the area of `M_c ∘ exp_{u₀}(η)` on the main sphere is
  positive; `0 < δ₀ < 2π`.  The radius depends on the centre `c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

/-! ## 1. From the chart to the form -/

section Conv

variable {m : ℕ} (X : NodalSurface m)

/-- **`ω(dw v, dw (j v)) ≥ 0` from the reading in charts**: if `w` is `C¹` at `y`, `y` lies in
the chart `φ_i` of the surface and `w(y)` in the chart `φ_q` of `S²`, and
`ω_q(V(y))(A a, A (J_i a)) ≥ 0` for `A = D(V ∘ φ_i⁻¹)(φ_i(y))`, `V = φ_q ∘ w`. -/
lemma p1nzp_form_nonneg {w : X.S → S2} {i y : X.S} {q : S2}
    (hyi : y ∈ (extChartAt 𝓘(ℝ, E2) i).source)
    (hw : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w y)
    (hs : w y ∈ (extChartAt 𝓘(ℝ, E2) q).source)
    (hpos : ∀ a, 0 ≤ inChart omS2.form q (extChartAt 𝓘(ℝ, E2) q (w y))
      (fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E2) q (w z)) ∘ X.areaPt i)
        (extChartAt 𝓘(ℝ, E2) i y) a)
      (fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E2) q (w z)) ∘ X.areaPt i)
        (extChartAt 𝓘(ℝ, E2) i y) (X.areaJ i (extChartAt 𝓘(ℝ, E2) i y) a))) (v : E2) :
    0 ≤ omS2.form (w y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y (X.j.J y v)) := by
  obtain ⟨y', hy't, rfl⟩ : ∃ y' ∈ (extChartAt 𝓘(ℝ, E2) i).target, X.areaPt i y' = y :=
    ⟨extChartAt 𝓘(ℝ, E2) i y, (extChartAt 𝓘(ℝ, E2) i).map_source hyi,
      (extChartAt 𝓘(ℝ, E2) i).left_inv hyi⟩
  rw [NodalSurface.extChartAt_areaPt hy't] at hpos
  have hVd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => extChartAt 𝓘(ℝ, E2) q (w z))
      (X.areaPt i y') :=
    ((contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E2) q) ▸ hs)).comp _
      hw).mdifferentiableAt one_ne_zero
  rw [p1na_fderiv_chart X hy't hVd] at hpos
  have k := hpos (tangentCoordChange 𝓘(ℝ, E2) (X.areaPt i y') i (X.areaPt i y') v)
  simp only [ContinuousLinearMap.comp_apply] at k
  rw [p1na_areaT_areaJ X hy't, (p1na_areaT_inv X hy't v).1] at k
  have hp : omS2.form (w (X.areaPt i y')) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w (X.areaPt i y') v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w (X.areaPt i y') (X.j.J (X.areaPt i y') v)) =
      inChart omS2.form q (extChartAt 𝓘(ℝ, E2) q (w (X.areaPt i y')))
        (X.areaMD (fun z => extChartAt 𝓘(ℝ, E2) q (w z)) (X.areaPt i y') v)
        (X.areaMD (fun z => extChartAt 𝓘(ℝ, E2) q (w z)) (X.areaPt i y')
          (X.j.J (X.areaPt i y') v)) :=
    congrArg (fun B : E2 →L[ℝ] E2 →L[ℝ] ℝ => B v (X.j.J (X.areaPt i y') v))
      (p1na_pull_chart X omS2 q hw.continuousAt hs)
  rw [hp]
  exact k

end Conv

/-! ## 2. The neck region of the main sphere -/

section Neck

variable (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)))

/-- A radius which bounds `e^{-2π(s₀ + 1)}` for all necks. -/
def p1nzpRho : ℝ := ∑ j : Fin A.nn, Real.exp (-2 * Real.pi * (A.s0 j + 1))

/-- The closed disc of radius `p1nzpRho` about `e₂` in the coordinate `σ₋₁`. -/
def p1nzpN : Set S2 := nodeU_chart.symm '' closedBall (0 : ℂ) (p1nzpRho A)

lemma p1nzpRho_nonneg : 0 ≤ p1nzpRho A := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

lemma p1nzp_isCompact_N : IsCompact (p1nzpN A) :=
  (isCompact_closedBall 0 _).image (contMDiff_holChart_symm (-1) (by norm_num)).continuous

lemma p1nzp_pt2_mem : (pt 2 : S2) ∈ p1nzpN A :=
  ⟨0, mem_closedBall_self (p1nzpRho_nonneg A), nodeSa_chi_symm_zero⟩

lemma p1nzp_N_ne {y : S2} (hy : y ∈ p1nzpN A) : y ≠ -pt 2 := by
  obtain ⟨z, -, rfl⟩ := hy
  exact (nodeSa_mem_chi_source_iff _).1 (nodeSa_chi_symm_mem z)

lemma p1nzp_pt2_ne : (pt 2 : S2) ≠ -pt 2 :=
  (nodeSa_mem_chi_source_iff _).1 (by rw [← nodeSa_chi_symm_zero]; exact nodeSa_chi_symm_mem 0)

variable {A} (hA : IsStdNeck A)

include hA in
lemma p1nzp_neck_mem (j : Fin A.nn) (hj : A.node j = Sum.inl (pt 2)) {p : ℝ × ℝ}
    (hp : A.s0 j + 1 ≤ p.1) :
    ∃ y ∈ p1nzpN A, twoSpheres.polar (A.hol j) p = Sum.inl y := by
  refine ⟨nodeU_chart.symm (expPolar p), ⟨expPolar p, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_expPolar]
    refine le_trans (Real.exp_le_exp.2 ?_)
      (Finset.single_le_sum (f := fun j : Fin A.nn => Real.exp (-2 * Real.pi * (A.s0 j + 1)))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j))
    nlinarith [Real.pi_pos]
  · rw [hA j, hj]; exact polar_nodeChart_inl p

include hA in
/-- **A point of the main sphere outside the neck region lies in a disc core.** -/
lemma p1nzp_cover {y : S2} (hy : y ∉ p1nzpN A) :
    ∃ (k : Fin A.nd) (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      (Sum.inl y : twoSpheres.S) = twoSpheres.discPt (A.center k) (A.ε k) p := by
  obtain ⟨x, hx⟩ : ∃ x : twoSpheres.S, x = Sum.inl y := ⟨_, rfl⟩
  rw [← hx]
  rcases (p1NAtlas A hA).cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact ⟨i, p, hp, rfl⟩
  · exfalso
    rcases A.node_cases j with hj | hj
    · have : (pt 2 : S2) = y := Sum.inl_injective (hj.symm.trans hx)
      exact hy (this ▸ p1nzp_pt2_mem A)
    · exact Sum.inl_ne_inr (hx.symm.trans hj)
  · exfalso
    rcases A.node_cases j with hj | hj
    · obtain ⟨y', hy', e⟩ := p1nzp_neck_mem hA j hj hp
      have : y' = y := Sum.inl_injective (e.symm.trans hx)
      exact hy (this ▸ hy')
    · have e : twoSpheres.polar (A.hol j) p =
          Sum.inr ((holChart (-1) (by norm_num)).symm (expPolar p)) := by
        rw [hA j, hj]; exact polar_nodeChart_inr p
      exact Sum.inl_ne_inr (hx.symm.trans e)

end Neck

/-! ## 3. Closeness on `twoSpheres` -/

section CloseTS

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (L : LocalAddition E2 S2)
  {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)

include hA hM in
/-- **`C¹`-closeness on the disc cores inside a closed set `K_c`** which lies in the chart `φ_i`
of `twoSpheres` and which `M ∘ u₀` maps into the chart `φ_q` of `S²`. -/
theorem p1nzp_exists_close (i : twoSpheres.S) (q : S2) {Kc : Set twoSpheres.S}
    (hKc : IsClosed Kc) (hKi : Kc ⊆ (extChartAt 𝓘(ℝ, E2) i).source)
    (hKq : ∀ y ∈ Kc, M (p1NFold y) ∈ (extChartAt 𝓘(ℝ, E2) q).source) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ (k : Fin A.nd) (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        twoSpheres.discPt (A.center k) (A.ε k) p ∈ Kc →
        M (p1NPre L η (twoSpheres.discPt (A.center k) (A.ε k) p)) ∈
          (extChartAt 𝓘(ℝ, E2) q).source ∧
        ‖extChartAt 𝓘(ℝ, E2) q (M (p1NPre L η (twoSpheres.discPt (A.center k) (A.ε k) p))) -
          extChartAt 𝓘(ℝ, E2) q (M (p1NFold (twoSpheres.discPt (A.center k) (A.ε k) p)))‖ < ε ∧
        DifferentiableAt ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (p1NPre L η y))) ∘
            twoSpheres.areaPt i)
          (extChartAt 𝓘(ℝ, E2) i (twoSpheres.discPt (A.center k) (A.ε k) p)) ∧
        ‖fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (p1NPre L η y))) ∘ twoSpheres.areaPt i)
            (extChartAt 𝓘(ℝ, E2) i (twoSpheres.discPt (A.center k) (A.ε k) p)) -
          fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (p1NFold y))) ∘ twoSpheres.areaPt i)
            (extChartAt 𝓘(ℝ, E2) i (twoSpheres.discPt (A.center k) (A.ε k) p))‖ < ε := by
  have hk : ∀ k : Fin A.nd, ∃ r > 0, ∀ (η : Section E2 twoSpheres)
      (v : (blocks A δ h0 hmono) 0), IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ p ∈ {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16} ∩
          twoSpheres.discPt (A.center k) (A.ε k) ⁻¹' Kc,
        M (p1NPre L η (twoSpheres.discPt (A.center k) (A.ε k) p)) ∈
          (extChartAt 𝓘(ℝ, E2) q).source ∧
        ‖extChartAt 𝓘(ℝ, E2) q (M (p1NPre L η (twoSpheres.discPt (A.center k) (A.ε k) p))) -
          extChartAt 𝓘(ℝ, E2) q (M (p1NFold (twoSpheres.discPt (A.center k) (A.ε k) p)))‖ < ε ∧
        DifferentiableAt ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (p1NPre L η y))) ∘
            twoSpheres.areaPt i)
          (extChartAt 𝓘(ℝ, E2) i (twoSpheres.discPt (A.center k) (A.ε k) p)) ∧
        ‖fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (p1NPre L η y))) ∘ twoSpheres.areaPt i)
            (extChartAt 𝓘(ℝ, E2) i (twoSpheres.discPt (A.center k) (A.ε k) p)) -
          fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q (M (p1NFold y))) ∘ twoSpheres.areaPt i)
            (extChartAt 𝓘(ℝ, E2) i (twoSpheres.discPt (A.center k) (A.ε k) p))‖ < ε := fun k =>
    p1nz_exists_close (A := p1NAtlas A hA) L twoSpheres_target contMDiff_p1NFold
      (p1NAtlas_discsInCharts hA) δ h0 hmono hM k i q
      (p1nz_isCompact_core.inter_right
        (hKc.preimage (continuous_discPt twoSpheres_target (A.center k) (A.ε k))))
      (fun p hp => hp.1) (fun p hp => hKi hp.2) (fun p hp => hKq _ hp.2) hε
  choose r hr h using hk
  obtain ⟨hpos, hle⟩ := p1nz_inv_sum r hr
  exact ⟨_, hpos, fun η v hc hrep hv k p hp hy =>
    h k η v hc hrep (hv.trans_le (hle k)) p ⟨hp, hy⟩⟩

include hA hM in
/-- **`C⁰`-closeness on the necks of the main sphere**, in the chart `φ_q` of `S²` for a `q`
such that `M` maps the chart of `S²` at `e₂` into the chart `φ_q`. -/
theorem p1nzp_exists_close_neck (q : S2)
    (hq : ∀ y : S2, y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source →
      M y ∈ (extChartAt 𝓘(ℝ, E2) q).source) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ (j : Fin A.nn) (y : twoSpheres.S),
        (y = A.node j ∨ ∃ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 ∧ y = twoSpheres.polar (A.hol j) p) →
        M (p1NPre L η y) ∈ (extChartAt 𝓘(ℝ, E2) q).source ∧
        ‖extChartAt 𝓘(ℝ, E2) q (M (p1NPre L η y)) -
          extChartAt 𝓘(ℝ, E2) q (M (p1NFold y))‖ < 1 := by
  have hj : ∀ j : Fin A.nn, ∃ r > 0, ∀ (η : Section E2 twoSpheres)
      (v : (blocks A δ h0 hmono) 0), IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ y : twoSpheres.S,
        (y = A.node j ∨ ∃ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 ∧ y = twoSpheres.polar (A.hol j) p) →
        M (p1NPre L η y) ∈ (extChartAt 𝓘(ℝ, E2) q).source ∧
        ‖extChartAt 𝓘(ℝ, E2) q (M (p1NPre L η y)) -
          extChartAt 𝓘(ℝ, E2) q (M (p1NFold y))‖ < 1 := fun j =>
    p1nz_exists_close_neck (A := p1NAtlas A hA) L contMDiff_p1NFold δ h0 hmono hM j q
      (hq _ (by
        change p1NFold (A.node j) ∈ _
        rw [p1NFold_node (A := A) j]; exact mem_extChartAt_source _))
      (fun p hp => hq _ (by
        have this : p1NFold (twoSpheres.polar (A.hol j) p) ∈
            (extChartAt 𝓘(ℝ, E2) (p1NFold (A.node j))).source :=
          ((p1NAtlas A hA).neck_chart j p (le_trans (le_add_of_nonneg_right zero_le_one) hp)).2
        rw [p1NFold_node (A := A) j] at this
        exact this))
  choose r hr h using hj
  obtain ⟨hpos, hle⟩ := p1nz_inv_sum r hr
  exact ⟨_, hpos, fun η v hc hrep hv j y hy => h j η v hc hrep (hv.trans_le (hle j)) y hy⟩

end CloseTS

/-! ## 4. The main sphere -/

section Main

/-- A point of the main sphere in the chart of `S²` at `c` lies in the chart of `twoSpheres` at
`inl c`. -/
lemma p1nzp_inl_mem_source {c y : S2} (h : y ∈ (extChartAt 𝓘(ℝ, E2) c).source) :
    (Sum.inl y : twoSpheres.S) ∈ (extChartAt 𝓘(ℝ, E2) (Sum.inl c : twoSpheres.S)).source := by
  have e := congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) c)
    (extChartAt 𝓘(ℝ, E2) c y)
  have := (extChartAt 𝓘(ℝ, E2) (Sum.inl c : twoSpheres.S)).map_target
    (x := extChartAt 𝓘(ℝ, E2) c y) ((twoSpheres_target (Sum.inl c)).symm ▸ mem_univ _)
  rw [e, Function.comp_apply, (extChartAt 𝓘(ℝ, E2) c).left_inv h] at this
  exact this

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (L : LocalAddition E2 S2)

set_option maxHeartbeats 1000000 in
include hA in
/-- **The area on the main sphere is positive**: there is `r > 0` such that for every
continuous section `η` along `u₀` represented by `v` with `‖v‖ < r`, the area of
`M_c ∘ exp_{u₀}(η)` on the main sphere is positive; `0 < δ₀ < 2π`. -/
theorem p1nzp_exists_area_main (c : p1Conf3) (hδpos : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ y : S2, 0 < twoSpheres.area omS2 (fun x => p1Mob c (p1NPre L η x)) (Sum.inl y) := by
  obtain ⟨M, hMdef⟩ : ∃ M : S2 → S2, M = p1Mob c := ⟨_, rfl⟩
  have hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M := hMdef ▸ contMDiff_p1Mob_left c
  have hMi : Injective M := hMdef ▸ p1Mob_injective c
  have hw₀ : p1NCentreU c = fun z : twoSpheres.S => M (p1NFold z) := by rw [hMdef]; rfl
  have hholo : ∀ (z : twoSpheres.S) (v : E2),
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : twoSpheres.S => M (p1NFold z)) z (twoSpheres.j.J z v) =
        jStdMap (M (p1NFold z))
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : twoSpheres.S => M (p1NFold z)) z v) := by
    have h := p1NCentreU_holo c
    rw [hw₀] at h
    exact h
  have hinj : ∀ (y : S2) (v : E2), v ≠ 0 →
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : twoSpheres.S => M (p1NFold z)) (Sum.inl y) v ≠ 0 := by
    rw [← hw₀]; exact fun y v hv => p1NCentreU_inj_main c y hv
  have hw₀1 : ∀ z : twoSpheres.S, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1
      (fun z : twoSpheres.S => M (p1NFold z)) z := by
    rw [← hw₀]; exact fun z => ((contMDiff_p1NCentreU c) z).of_le (by simp)
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : S2, q₁ = -M (-(pt 2 : S2)) := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : S2, q₂ = -M (pt 2 : S2) := ⟨_, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : twoSpheres.S, i₁ = Sum.inl (pt 2) := ⟨_, rfl⟩
  obtain ⟨i₂, hi₂⟩ : ∃ i₂ : twoSpheres.S, i₂ = Sum.inl (-(pt 2 : S2)) := ⟨_, rfl⟩
  have hsrc₁ : ∀ y : S2, y ≠ -pt 2 → M y ∈ (extChartAt 𝓘(ℝ, E2) q₁).source := fun y hy => by
    rw [p1nza_source, hq₁, neg_neg]; exact fun h => hy (hMi h)
  have hsrc₂ : ∀ y : S2, y ≠ pt 2 → M y ∈ (extChartAt 𝓘(ℝ, E2) q₂).source := fun y hy => by
    rw [p1nza_source, hq₂, neg_neg]; exact fun h => hy (hMi h)
  have hch₁ : ∀ y : S2, y ≠ -pt 2 →
      (Sum.inl y : twoSpheres.S) ∈ (extChartAt 𝓘(ℝ, E2) i₁).source := fun y hy => by
    rw [hi₁]; exact p1nzp_inl_mem_source (by rw [p1nza_source]; exact hy)
  have hch₂ : ∀ y : S2, y ≠ pt 2 →
      (Sum.inl y : twoSpheres.S) ∈ (extChartAt 𝓘(ℝ, E2) i₂).source := fun y hy => by
    rw [hi₂]; exact p1nzp_inl_mem_source (by rw [p1nza_source, neg_neg]; exact hy)
  -- the distance to `-e₂`
  obtain ⟨y₁, hy₁N, hmin⟩ := (p1nzp_isCompact_N A).exists_isMinOn ⟨pt 2, p1nzp_pt2_mem A⟩
    (f := fun y : S2 => dist y (-(pt 2 : S2))) (continuous_id.dist continuous_const).continuousOn
  have hm : 0 < dist y₁ (-(pt 2 : S2)) := dist_pos.2 (p1nzp_N_ne A hy₁N)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℝ, d₀ = dist y₁ (-(pt 2 : S2)) / 2 := ⟨_, rfl⟩
  have hd₀pos : 0 < d₀ := by rw [hd₀]; positivity
  have hNd : ∀ y ∈ p1nzpN A, d₀ < dist y (-(pt 2 : S2)) := fun y hy => by
    have : dist y₁ (-(pt 2 : S2)) ≤ dist y (-(pt 2 : S2)) := isMinOn_iff.1 hmin y hy
    linarith
  have hfar : ∀ y : S2, d₀ ≤ dist y (-(pt 2 : S2)) → y ≠ -pt 2 := fun y hy h => by
    rw [h, dist_self] at hy; linarith
  have hnear : ∀ y : S2, dist y (-(pt 2 : S2)) ≤ d₀ → y ≠ pt 2 := fun y hy h => by
    have := hNd _ (p1nzp_pt2_mem A); rw [h] at hy; linarith
  have hdc : Continuous fun y : S2 => dist y (-(pt 2 : S2)) := continuous_id.dist continuous_const
  set U : Set twoSpheres.S := Sum.inl '' {y : S2 | d₀ < dist y (-(pt 2 : S2))} with hU
  set C : Set twoSpheres.S := Sum.inl '' {y : S2 | d₀ ≤ dist y (-(pt 2 : S2))} with hC
  set D : Set twoSpheres.S := Sum.inl '' {y : S2 | dist y (-(pt 2 : S2)) ≤ d₀} with hD
  set NS : Set twoSpheres.S := Sum.inl '' p1nzpN A with hNS
  have hUo : IsOpen U := isOpenMap_inl _ (isOpen_lt continuous_const hdc)
  have hCc : IsClosed C := isClosedMap_inl _ (isClosed_le continuous_const hdc)
  have hDc : IsClosed D := isClosedMap_inl _ (isClosed_le hdc continuous_const)
  have hNSc : IsClosed NS := isClosedMap_inl _ (p1nzp_isCompact_N A).isClosed
  have hNU : NS ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hNd y hy, rfl⟩
  have hUC : U ⊆ C := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, le_of_lt (show d₀ < dist y (-(pt 2 : S2)) from hy), rfl⟩
  have hCi : C ⊆ (extChartAt 𝓘(ℝ, E2) i₁).source := by
    rintro _ ⟨y, hy, rfl⟩; exact hch₁ y (hfar y hy)
  have hDi : D ⊆ (extChartAt 𝓘(ℝ, E2) i₂).source := by
    rintro _ ⟨y, hy, rfl⟩; exact hch₂ y (hnear y hy)
  have hCq : ∀ z ∈ C, M (p1NFold z) ∈ (extChartAt 𝓘(ℝ, E2) q₁).source := by
    rintro _ ⟨y, hy, rfl⟩; exact hsrc₁ y (hfar y hy)
  have hDq : ∀ z ∈ D, M (p1NFold z) ∈ (extChartAt 𝓘(ℝ, E2) q₂).source := by
    rintro _ ⟨y, hy, rfl⟩; exact hsrc₂ y (hnear y hy)
  have hmain : ∀ z ∈ C ∪ D, ∃ y : S2, z = Sum.inl y := by
    rintro _ (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) <;> exact ⟨y, rfl⟩
  -- the cut-off
  obtain ⟨β, hβs, hβ1, hβU, hβI⟩ := p1na_exists_cutoff twoSpheres hNSc hUo hNU
  -- the radii of robust positivity
  obtain ⟨ρ₁, hρ₁, hrob₁⟩ := p1na_col_exists_rho twoSpheres i₁ q₁ hCc.isCompact hCi
    (w₀ := fun z : twoSpheres.S => M (p1NFold z)) (fun z _ => hw₀1 z) hCq
    (fun z _ v => hholo z v) (fun z hz v hv => by
      obtain ⟨y, rfl⟩ := hmain z (Or.inl hz); exact hinj y v hv)
  obtain ⟨ρ₂, hρ₂, hrob₂⟩ := p1na_col_exists_rho twoSpheres i₂ q₂ hDc.isCompact hDi
    (w₀ := fun z : twoSpheres.S => M (p1NFold z)) (fun z _ => hw₀1 z) hDq
    (fun z _ v => hholo z v) (fun z hz v hv => by
      obtain ⟨y, rfl⟩ := hmain z (Or.inr hz); exact hinj y v hv)
  -- the bound of `Dβ`
  have hβc : Continuous (fderiv ℝ (β ∘ twoSpheres.areaPt i₁)) := by
    have h := NodalSurface.contDiffOn_comp_areaPt (X := twoSpheres) le_rfl hβs i₁
    rw [twoSpheres_target, contDiffOn_univ] at h
    exact h.continuous_fderiv (by simp)
  obtain ⟨Lβ, hLβ⟩ := (hCc.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt i₁).mono hCi)).exists_bound_of_continuousOn hβc.continuousOn
  obtain ⟨L', hL'⟩ : ∃ L' : ℝ, L' = max Lβ 0 := ⟨_, rfl⟩
  have hL'0 : 0 ≤ L' := hL' ▸ le_max_right _ _
  have hLL' : Lβ ≤ L' := hL' ▸ le_max_left _ _
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (min ρ₁ ρ₂) 1 / (1 + L') := ⟨_, rfl⟩
  have hmpos : 0 < min (min ρ₁ ρ₂) 1 := lt_min (lt_min hρ₁ hρ₂) one_pos
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεm : ε * (1 + L') = min (min ρ₁ ρ₂) 1 := by rw [hεdef]; field_simp
  have hεle : ε ≤ min (min ρ₁ ρ₂) 1 := by nlinarith
  have hε1 : ε ≤ 1 := hεle.trans (min_le_right _ _)
  have hερ₁ : ε ≤ ρ₁ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hερ₂ : ε ≤ ρ₂ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs1 : ε + Lβ * ε ≤ ρ₁ := by
    have : ε * (1 + L') ≤ ρ₁ := hεm ▸ ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith
  -- the bound of `V₀`
  obtain ⟨R₀, hR₀⟩ := hCc.isCompact.exists_bound_of_continuousOn
    (f := fun z : twoSpheres.S => extChartAt 𝓘(ℝ, E2) q₁ (M (p1NFold z)))
    ((continuousOn_extChartAt q₁).comp
      (hM.continuous.comp contMDiff_p1NFold.continuous).continuousOn hCq)
  have hR₀' : ∀ z ∈ C, ‖extChartAt 𝓘(ℝ, E2) q₁ (M (p1NFold z))‖ ≤ R₀ := hR₀
  -- the radii
  obtain ⟨r₁, hr₁, hcl₁⟩ := p1nzp_exists_close hA δ h0 hmono L hM i₁ q₁ hCc hCi hCq hε
  obtain ⟨r₂, hr₂, hcl₂⟩ := p1nzp_exists_close hA δ h0 hmono L hM i₂ q₂ hDc hDi hDq hε
  obtain ⟨r₃, hr₃, hneck⟩ := p1nzp_exists_close_neck hA δ h0 hmono L hM q₁
    fun y hy => hsrc₁ y (by rwa [p1nza_source] at hy)
  obtain ⟨r₄, hr₄, hsm⟩ := p1nz_exists_small L (A := p1NAtlas A hA) twoSpheres_target
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono
  refine ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
    fun η v hc hrep hv y₀ => ?_⟩
  have hv₁ : ‖v‖ < r₁ := hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv₂ : ‖v‖ < r₂ := hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hv₃ : ‖v‖ < r₃ := hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hv₄ : ‖v‖ < r₄ := hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs : P1nzSmall L (p1NAtlas A hA) η := hsm η v hc hrep hv₄
  rw [← hMdef]
  have hwc := p1nz_continuous hA L hM hc hs
  have hcl₁' := hcl₁ η v hc hrep hv₁
  have hcl₂' := hcl₂ η v hc hrep hv₂
  have hneck' := hneck η v hc hrep hv₃
  clear hcl₁ hcl₂ hneck hsm
  -- the values on `C`
  have hstar : ∀ y : S2, d₀ ≤ dist y (-(pt 2 : S2)) →
      M (p1NPre L η (Sum.inl y)) ∈ (extChartAt 𝓘(ℝ, E2) q₁).source ∧
      ‖extChartAt 𝓘(ℝ, E2) q₁ (M (p1NPre L η (Sum.inl y))) -
        extChartAt 𝓘(ℝ, E2) q₁ (M (p1NFold (Sum.inl y)))‖ < 1 := by
    intro y hy
    obtain ⟨x, hx⟩ : ∃ x : twoSpheres.S, x = Sum.inl y := ⟨_, rfl⟩
    rw [← hx]
    rcases (p1NAtlas A hA).cover x with ⟨k, p, hp, rfl⟩ | ⟨j, hj⟩
    · obtain ⟨a, b, -, -⟩ := hcl₁' k p hp ⟨y, hy, hx.symm⟩
      exact ⟨a, b.trans_le hε1⟩
    · exact hneck' j x hj
  have hnn : ∀ y : S2, y ≠ pt 2 → (Sum.inl y : twoSpheres.S) ∉ twoSpheres.nodalPts :=
    fun y hy => by
      rintro ⟨p, hp, hxp⟩
      exact sobInv_inl_not_nodal hy p hp hxp
  have hI : P1NAInterp twoSpheres q₁ (0 : E2) (R₀ + 2) (Sum.inl y₀) U {Sum.inl (pt 2)} β
      (fun x => M (p1NPre L η x)) (fun z : twoSpheres.S => M (p1NFold z)) :=
    { ball_subset := by rw [S2_target]; exact subset_univ _
      isOpen := hUo
      subset_comp := by
        rintro _ ⟨y, -, rfl⟩
        exact (connectedComponent_inl y₀).ge ⟨y, rfl⟩
      smooth := hβs
      mem_Icc := hβI
      tsupport_subset := hβU
      punct := fun p hp => by
        rw [Finset.mem_singleton.1 hp]
        exact hβ1 _ ⟨pt 2, p1nzp_pt2_mem A, rfl⟩
      contMDiffAt := fun y hy hyP => by
        obtain ⟨c', rfl⟩ := (connectedComponent_inl y₀).le hy
        have hc2 : c' ≠ pt 2 := fun h => hyP (by rw [h]; exact Finset.mem_singleton_self _)
        exact p1nza_contMDiffAt hA L hM hc hrep hs (hnn c' hc2)
      continuousOn := hwc.continuousOn
      decay := fun p hp => by
        obtain rfl := Finset.mem_singleton.1 hp
        obtain ⟨j, hj⟩ : ∃ j, A.node j = Sum.inl (pt 2) :=
          A.nodal_node _ rfl _ (Sym2.mem_mk_left _ _)
        have h := p1nza_decay hA L hM hc hrep hs hδpos hδ j q₁ (by
          rw [hj]; exact (hstar (pt 2) (hNd _ (p1nzp_pt2_mem A)).le).1)
        rw [hj] at h
        exact h
      mem_source := fun y hy => by
        obtain ⟨c', hc', rfl⟩ := hy
        exact (hstar c' (le_of_lt hc')).1
      mem_ball := fun y hy => by
        obtain ⟨c', hc', rfl⟩ := hy
        have h1 := (hstar c' (le_of_lt hc')).2
        have h2 := hR₀' _ ⟨c', le_of_lt (show d₀ < dist c' (-(pt 2 : S2)) from hc'), rfl⟩
        rw [mem_ball_zero_iff]
        calc ‖extChartAt 𝓘(ℝ, E2) q₁ (M (p1NPre L η (Sum.inl c')))‖
            ≤ ‖extChartAt 𝓘(ℝ, E2) q₁ (M (p1NPre L η (Sum.inl c'))) -
                extChartAt 𝓘(ℝ, E2) q₁ (M (p1NFold (Sum.inl c')))‖ +
              ‖extChartAt 𝓘(ℝ, E2) q₁ (M (p1NFold (Sum.inl c')))‖ := by
              have := norm_add_le (extChartAt 𝓘(ℝ, E2) q₁ (M (p1NPre L η (Sum.inl c'))) -
                extChartAt 𝓘(ℝ, E2) q₁ (M (p1NFold (Sum.inl c'))))
                (extChartAt 𝓘(ℝ, E2) q₁ (M (p1NFold (Sum.inl c'))))
              rwa [sub_add_cancel] at this
          _ < R₀ + 2 := by linarith
      contMDiffAt₀ := fun y _ => hw₀1 y
      mem_source₀ := fun y hy => hCq y (hUC hy)
      mem_ball₀ := fun y hy => by
        rw [mem_ball_zero_iff]
        have := hR₀' y (hUC hy)
        linarith }
  have hcoll : ∀ y ∈ U, p1naCollar twoSpheres β y →
      ∃ (k : Fin A.nd) (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
        y = twoSpheres.discPt (A.center k) (A.ε k) p := by
    rintro _ ⟨c', -, rfl⟩ hcol
    exact p1nzp_cover hA fun h => hcol.2 (hβ1 _ ⟨c', h, rfl⟩)
  refine hI.area_pos_of_holo_col i₁ (ρ := ρ₁) (ε₀ := ε) (ε₁ := ε) (L := Lβ)
    (fun y hy _ => hCi (hUC hy)) (fun y hy _ => hrob₁ y (hUC hy)) ?_ ?_
    (fun y hy _ => hLβ _ ⟨y, hUC hy, rfl⟩) hs1 hερ₁ ?_ (fun y _ _ v => hholo y v)
    ⟨Sum.inl (pt 2), (connectedComponent_inl y₀).ge ⟨_, rfl⟩,
      hβ1 _ ⟨pt 2, p1nzp_pt2_mem A, rfl⟩, fun v hv => hinj (pt 2) v hv⟩
  · intro y hy hcol
    obtain ⟨k, p, hp, rfl⟩ := hcoll y hy hcol
    exact (hcl₁' k p hp (hUC hy)).2.1.le
  · intro y hy hcol
    obtain ⟨k, p, hp, rfl⟩ := hcoll y hy hcol
    exact (hcl₁' k p hp (hUC hy)).2.2.2.le
  · intro y hy hβ0 v
    obtain ⟨c', rfl⟩ := (connectedComponent_inl y₀).le hy
    have hcN : c' ∉ p1nzpN A := fun h => by
      have h1 := (hβ1 _ ⟨c', h, rfl⟩).self_of_nhds
      rw [hβ0.self_of_nhds] at h1
      exact zero_ne_one h1
    obtain ⟨k, p, hp, e⟩ := p1nzp_cover hA hcN
    have hc2 : c' ≠ pt 2 := fun h => hcN (h ▸ p1nzp_pt2_mem A)
    have hwC1 := p1nza_contMDiffAt hA L hM hc hrep hs (hnn c' hc2)
    rcases le_total d₀ (dist c' (-(pt 2 : S2))) with hd | hd
    · have hyC : (Sum.inl c' : twoSpheres.S) ∈ C := ⟨c', hd, rfl⟩
      obtain ⟨a1, a2, -, a4⟩ := hcl₁' k p hp (by rw [← e]; exact hyC)
      rw [← e] at a1 a2 a4
      exact p1nzp_form_nonneg twoSpheres (hCi hyC) hwC1 a1
        (fun a => hrob₁ _ hyC _ _ (a2.le.trans hερ₁) (a4.le.trans hερ₁) a) v
    · have hyD : (Sum.inl c' : twoSpheres.S) ∈ D := ⟨c', hd, rfl⟩
      obtain ⟨a1, a2, -, a4⟩ := hcl₂' k p hp (by rw [← e]; exact hyD)
      rw [← e] at a1 a2 a4
      exact p1nzp_form_nonneg twoSpheres (hDi hyD) hwC1 a1
        (fun a => hrob₂ _ hyD _ _ (a2.le.trans hερ₂) (a4.le.trans hερ₂) a) v

end Main

end GWMemoir

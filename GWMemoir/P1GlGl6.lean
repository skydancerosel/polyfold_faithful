import GWMemoir.P1GlGl5
import GWMemoir.LocAddBlkChart
import GWMemoir.LocAddCmpPt

/-!
# A smooth centre for every continuous map `S² → S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the section
spaces `H^{3,δ₀}(S², u*TS²)` at smooth maps `u`) and Lemmas 3.14–3.17 (pp. 72–75), for genus
`0`, three marked points and `Q = S²`, with the radial local addition
`ex(q, v) = (q + v)/‖q + v‖` (`ncM_localAddition`).

A map `w : S² → S²` is read at a smooth centre `u` as `w = ex(u, η)`, `η(y) = ex_{u(y)}⁻¹(w(y))`;
this needs `w(y)` in the open hemisphere of `u(y)` for every `y`.  Here such a centre is
produced for every continuous `w`:

* `p1g6SmAlg`: the smooth functions `S² → ℝ` as a subalgebra of `C(S², ℝ)`; it separates the
  points (`p1g6SmAlg_separatesPoints`, by the linear forms `⟪x - y, ·⟫`);
* **`p1g6_exists_smooth_hemi`**: for continuous `w` there is a smooth `u : S² → S²` with
  `w(y) ∈ ncM_hemi (u y)` for all `y` (Stone–Weierstrass for the three coordinates of `w`,
  `P` with `|Pᵢ − wᵢ| < 1/6`, and `u = P/‖P‖`).

## The section `η = ex_u⁻¹ ∘ w`

* `p1g6Eta u w y = ex_{u(y)}⁻¹(w(y))`; `p1g6_ex_eta`: `ex(u(y), η(y)) = w(y)`;
* `p1g6T z`: the chart reading at `z`: for `q = ψ_z⁻¹(x)`,
  `p1g6T z (x, W) = lbM z x (⟪ι q, W⟫⁻¹ W − ι q)`, `C^∞` where `⟪ι q, W⟫ ≠ 0`
  (`contDiffAt_p1g6T`); **`p1g6T_eq`**: for `u(y)` in the chart at `z`,
  `Γ_{u(y) → z} η(y) = p1g6T z (ψ_z(u y), ι w(y))`;
* **`p1g6_isContSection`**: for continuous `u`, `w` with `w(y)` in the hemisphere of `u(y)`, the
  section `η` is continuous.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Smooth approximation -/

section Approx

/-- **The smooth functions `S² → ℝ`** as a subalgebra of `C(S², ℝ)`. -/
def p1g6SmAlg : Subalgebra ℝ C(S2, ℝ) where
  carrier := {f | ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ f}
  mul_mem' := fun ha hb => ha.mul hb
  add_mem' := fun ha hb => ha.add hb
  algebraMap_mem' := fun _ => contMDiff_const

lemma p1g6_contMDiff_coe : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun y : S2 => (y : E3)) :=
  contMDiff_coe_sphere (n := 2)

/-- The linear form `⟪v, ·⟫` on `S²` is smooth. -/
lemma p1g6_contMDiff_inner (v : E3) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun y : S2 => inner ℝ v (y : E3)) :=
  (innerSL ℝ v).contDiff.contMDiff.comp p1g6_contMDiff_coe

/-- **The smooth functions separate the points of `S²`.** -/
theorem p1g6SmAlg_separatesPoints : p1g6SmAlg.SeparatesPoints := by
  intro x y hxy
  have hne : (x : E3) - y ≠ 0 := sub_ne_zero.2 fun h => hxy (Subtype.ext h)
  let f : C(S2, ℝ) := ⟨fun z => inner ℝ ((x : E3) - y) (z : E3),
    (p1g6_contMDiff_inner _).continuous⟩
  refine ⟨f, ⟨f, p1g6_contMDiff_inner _, rfl⟩, fun h => ?_⟩
  have h' : inner ℝ ((x : E3) - y) (x : E3) - inner ℝ ((x : E3) - y) (y : E3) = 0 :=
    sub_eq_zero.2 h
  rw [← inner_sub_right, real_inner_self_eq_norm_sq] at h'
  exact hne (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h'))

/-- **A smooth centre for a continuous map**: for continuous `w : S² → S²` there is a smooth
`u : S² → S²` with `w(y)` in the open hemisphere of `u(y)` for every `y`. -/
theorem p1g6_exists_smooth_hemi {w : S2 → S2} (hw : Continuous w) :
    ∃ u : S2 → S2, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u ∧ ∀ y, w y ∈ ncM_hemi (u y) := by
  have hwi : ∀ i : Fin 3, Continuous fun y => (w y : E3) i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp hw))
  choose g hg using fun i : Fin 3 =>
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints p1g6SmAlg
      p1g6SmAlg_separatesPoints _ (hwi i) (1 / 6) (by norm_num)
  set P : S2 → E3 := fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => (g i : C(S2, ℝ)) y
    with hPdef
  have hPi : ∀ y i, P y i = (g i : C(S2, ℝ)) y := fun y i => rfl
  have hPs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ P := by
    have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i => (g i : C(S2, ℝ)) y :=
      contMDiff_pi_space.2 fun i => (g i).2
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp h1
  have hnear : ∀ y, ‖P y - (w y : E3)‖ < 1 := by
    intro y
    have h2 : ‖P y - (w y : E3)‖ ^ 2 ≤ 3 * (1 / 6) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i, ‖(P y - (w y : E3)) i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 / 6 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := hg i y
            rw [PiLp.sub_apply, hPi]
            exact pow_le_pow_left₀ (norm_nonneg _) this.le 2
        _ = 3 * (1 / 6) ^ 2 := by simp
    nlinarith [norm_nonneg (P y - (w y : E3))]
  have hpos : ∀ y, 0 < inner ℝ (P y) (w y : E3) := by
    intro y
    have hw1 : ‖(w y : E3)‖ = 1 := norm_eq_of_mem_sphere (w y)
    have e : inner ℝ (P y) (w y : E3) =
        inner ℝ (P y - (w y : E3)) (w y : E3) + 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hw1]; ring
    have hb := abs_real_inner_le_norm (P y - (w y : E3)) (w y : E3)
    rw [hw1, mul_one] at hb
    have := hnear y
    rw [e]
    linarith [neg_abs_le (inner ℝ (P y - (w y : E3)) (w y : E3))]
  have hP0 : ∀ y, P y ≠ 0 := fun y h => by
    have := hpos y; rw [h, inner_zero_left] at this; exact lt_irrefl _ this
  refine ⟨fun y => retr (P y), fun y => (ncM_contMDiffAt_retr (hP0 y)).comp y (hPs y), fun y => ?_⟩
  change 0 < inner ℝ ((retr (P y) : S2) : E3) (w y : E3)
  rw [ncM_retr_coe (hP0 y), inner_smul_left]
  simp only [RCLike.conj_to_real]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hP0 y))) (hpos y)

end Approx

/-! ## 2. The section `η = ex_u⁻¹ ∘ w` -/

section Eta

/-- **The section `η(y) = ex_{u(y)}⁻¹(w(y))`** along `u`. -/
def p1g6Eta (u w : S2 → S2) : Section E2 sphere3 := fun y => ncM_exInv (u y) (w y)

/-- `ex(u(y), η(y)) = w(y)`. -/
theorem p1g6_ex_eta {u w : S2 → S2} (hh : ∀ y, w y ∈ ncM_hemi (u y)) (y : S2) :
    ncM_localAddition.ex ⟨u y, p1g6Eta u w y⟩ = w y :=
  ncM_ex_exInv (hh y)

/-- **The chart reading of `ex_q⁻¹(W)`**: `q = ψ_z⁻¹(x)`,
`p1g6T z (x, W) = lbM z x (⟪ι q, W⟫⁻¹ W − ι q)`. -/
def p1g6T (z : S2) (xW : E2 × E3) : E2 :=
  lbM z xW.1 ((inner ℝ (s2Inc z xW.1) xW.2)⁻¹ • xW.2 - s2Inc z xW.1)

/-- **`p1g6T z` is smooth** where `⟪ι q, W⟫ ≠ 0`. -/
theorem contDiffAt_p1g6T (z : S2) {xW : E2 × E3} (h : inner ℝ (s2Inc z xW.1) xW.2 ≠ 0) :
    ContDiffAt ℝ ∞ (p1g6T z) xW := by
  have hI : ContDiff ℝ ∞ fun xW : E2 × E3 => s2Inc z xW.1 := (contDiff_s2Inc z).comp contDiff_fst
  have hin : ContDiff ℝ ∞ fun xW : E2 × E3 => inner ℝ (s2Inc z xW.1) xW.2 :=
    hI.inner ℝ contDiff_snd
  have hv : ContDiffAt ℝ ∞ (fun xW : E2 × E3 =>
      (inner ℝ (s2Inc z xW.1) xW.2)⁻¹ • xW.2 - s2Inc z xW.1) xW :=
    ((hin.contDiffAt.inv h).smul contDiff_snd.contDiffAt).sub hI.contDiffAt
  exact (((contDiff_lbM z).comp contDiff_fst).contDiffAt).clm_apply hv

lemma p1g6_symm_chart {z q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z q) = q :=
  (extChartAt 𝓘(ℝ, E2) z).left_inv hq

lemma p1g6_s2Inc_chart {z q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    s2Inc z (extChartAt 𝓘(ℝ, E2) z q) = (q : E3) := by
  simp only [s2Inc, p1g6_symm_chart hq]

/-- **`Γ_{q → z} ex_q⁻¹(W)` in the chart at `z`.** -/
theorem p1g6T_eq {z q W : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hW : W ∈ ncM_hemi q) :
    tangentCoordChange 𝓘(ℝ, E2) q z q (ncM_exInv q W) =
      p1g6T z (extChartAt 𝓘(ℝ, E2) z q, (W : E3)) := by
  have h := lbM_incD z (extChartAt 𝓘(ℝ, E2) z q) (ncM_exInv q W)
  rw [p1g6_symm_chart hq] at h
  rw [← h, incD_exInv q W hW, p1g6T, p1g6_s2Inc_chart hq]

/-- The inner product `⟪ι q, W⟫` at the chart reading. -/
lemma p1g6_inner_chart {z q W : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hW : W ∈ ncM_hemi q) :
    inner ℝ (s2Inc z (extChartAt 𝓘(ℝ, E2) z q)) (W : E3) ≠ 0 := by
  rw [p1g6_s2Inc_chart hq]; exact (show 0 < inner ℝ (q : E3) (W : E3) from hW).ne'

/-- **The section `η` is continuous.** -/
theorem p1g6_isContSection {u w : S2 → S2} (hu : Continuous u) (hw : Continuous w)
    (hh : ∀ y, w y ∈ ncM_hemi (u y)) : IsContSection (X := sphere3) u (p1g6Eta u w) := by
  suffices key : ∀ x : S2, ContinuousAt
      (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) (u y) (u x) (u y) (ncM_exInv (u y) (w y))) x from
    fun x => key x
  intro x
  set z := u x
  have hsrc : ∀ᶠ y in 𝓝 x, u y ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    hu.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source z).mem_nhds (mem_extChartAt_source z))
  have h1 : ContinuousAt (fun y : S2 => (extChartAt 𝓘(ℝ, E2) z (u y), ((w y : S2) : E3))) x :=
    ((continuousAt_extChartAt z).comp hu.continuousAt).prodMk
      (continuous_subtype_val.comp hw).continuousAt
  have hg : ContinuousAt (p1g6T z) (extChartAt 𝓘(ℝ, E2) z (u x), ((w x : S2) : E3)) :=
    (contDiffAt_p1g6T z (xW := (extChartAt 𝓘(ℝ, E2) z (u x), ((w x : S2) : E3)))
      (p1g6_inner_chart (mem_extChartAt_source z) (hh x))).continuousAt
  have hc : ContinuousAt (fun y : S2 => p1g6T z (extChartAt 𝓘(ℝ, E2) z (u y), ((w y : S2) : E3)))
      x :=
    ContinuousAt.comp (g := p1g6T z)
      (f := fun y : S2 => (extChartAt 𝓘(ℝ, E2) z (u y), ((w y : S2) : E3))) (x := x) hg h1
  refine hc.congr ?_
  filter_upwards [hsrc] with y hy
  exact (p1g6T_eq hy (hh y)).symm

end Eta

end GWMemoir

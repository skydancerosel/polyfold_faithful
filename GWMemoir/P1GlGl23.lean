import GWMemoir.P1GlGl22

/-!
# The model at a smooth centre: the section read in a disc is `C¹`, continuously in the section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 72–75) and Theorem 1.12 (p. 9), for genus `0`, three marked points and `Q = S²`.

For a point `v` of the model `C.W = H^{3,δ₀}(S², u*TS²)` at a smooth centre `C`, the continuous
section `ξ_v = p1g20Sec C v` read in the disc `i` of the atlas of `u`,

  `c̃_v(x) = Γ_{u(y) → u(z_i)} ξ_v(y)`,  `y = ψ_{z_i}⁻¹(x)`   (`p1g23Rd`),

is `C¹` on the open core of the disc (the derivatives of the disc coordinates are the continuous
representatives of `∂_d` of the blocks, `GWMemoir.DiscC1U`), and the pair
`(c̃_v(x), Dc̃_v(x))` depends continuously on `(v, x)` there (`p1nz_disc_bound` applied to
`v − v₀`).

* `p1g23Core`: the open core `{p | p₁² + (p₂ − 1/2)² < 1/16}`; `p1g23O C i`: its image in the
  chart at `z_i`, open (`isOpen_p1g23O`);
* **`p1g23_contDiffOn_cU`**, **`p1g23_contDiffOn_rd`**: `c̃_v` is `C¹` on `p1g23O C i`;
* `p1g23Rd_add`, `p1g23Rd_sub`: `c̃` is additive in `v`;
* **`p1g23_continuousAt`**: `(v, x) ↦ c̃_v(x)` and `(v, x) ↦ Dc̃_v(x)` are continuous at every
  `(v₀, x₀)` with `x₀ ∈ p1g23O C i`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-- The open core of the disc. -/
def p1g23Core : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 16}

lemma isOpen_p1g23Core : IsOpen p1g23Core := isOpen_lt (by fun_prop) continuous_const

lemma p1g23Core_sub_strip : p1g23Core ⊆ openStrip := fun _ hp =>
  discD_sub (mem_discD_of_core (le_of_lt hp))

section C1

variable (C : P1ggCentre)

/-- The image of the open core in the chart at the centre of the disc `i`. -/
def p1g23O (i : Fin C.A.nd) : Set E2 :=
  placeInv (X := sphere3) (C.A.center i) (C.A.ε i) ⁻¹' p1g23Core

lemma isOpen_p1g23O (i : Fin C.A.nd) : IsOpen (p1g23O C i) :=
  isOpen_p1g23Core.preimage (contDiff_placeInv _ _).continuous

/-- **The disc coordinates of a continuous section along `u` are `C¹` on the open core.** -/
theorem p1g23_contDiffOn_cU {η : Section E2 sphere3} (hc : IsContSection C.u η)
    {v : (blocks C.A C.δ C.h0 C.hmono) 0} (hr : IsRep η v) (i : Fin C.A.nd)
    (k : Fin (Module.finrank ℝ E2)) : ContDiffOn ℝ 1 (cU C.A i k η) p1g23Core := by
  have D := (exists_discC1U sphere3_chartsOnto C.hu C.hA C.δ C.h0 C.hmono hc hr i k).some
  set G : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun x =>
    D.gd 0 x • ContinuousLinearMap.fst ℝ ℝ ℝ + D.gd 1 x • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hG : Continuous G :=
    ((D.cont_gd 0).smul continuous_const).add ((D.cont_gd 1).smul continuous_const)
  have hg : ContDiffOn ℝ 1 D.g openStrip := by
    have hso : IsOpen openStrip := isOpen_univ.prod isOpen_Ioo
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hso]
    refine ⟨fun x hx => (D.deriv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hG.continuousOn.congr fun x hx => (D.deriv x hx).fderiv
  refine (hg.mono p1g23Core_sub_strip).congr fun p hp => ?_
  rw [D.eq (p1g23Core_sub_strip hp)]
  change cU C.A i k η p = discCut p * cU C.A i k η p
  rw [discCut_eq_one (le_of_lt hp), one_mul]

/-- **The section read in the disc is `C¹` on the open core.** -/
theorem p1g23_contDiffOn_rd {η : Section E2 sphere3} (hc : IsContSection C.u η)
    {v : (blocks C.A C.δ C.h0 C.hmono) 0} (hr : IsRep η v) (i : Fin C.A.nd) :
    ContDiffOn ℝ 1 (p1nzRd C.u (C.A.center i) η) (p1g23O C i) := by
  have hε := (C.A.ε_pos i).ne'
  have e : EqOn (p1nzRd C.u (C.A.center i) η) (fun x => ∑ k, cU C.A i k η
      (placeInv (X := sphere3) (C.A.center i) (C.A.ε i) x) • Module.finBasis ℝ E2 k)
      (p1g23O C i) := fun x _ => p1nzRd_eq_sum i η hε x
  refine ContDiffOn.congr ?_ e
  refine ContDiffOn.sum fun k _ => ?_
  have hP : ContDiff ℝ 1 (placeInv (X := sphere3) (C.A.center i) (C.A.ε i)) :=
    (contDiff_placeInv _ _).of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast le_top)
  exact ((p1g23_contDiffOn_cU C hc hr i k).comp hP.contDiffOn
    fun x hx => hx).smul contDiffOn_const

/-- **The section `ξ_v` read in the disc `i`.** -/
def p1g23Rd (i : Fin C.A.nd) (v : C.W 0) : E2 → E2 :=
  p1nzRd C.u (C.A.center i) (p1g20Sec C v)

variable {C}

lemma p1g23Rd_add (i : Fin C.A.nd) (v w : C.W 0) :
    p1g23Rd C i (v + w) = p1g23Rd C i v + p1g23Rd C i w := by
  funext x
  simp only [p1g23Rd, p1nzRd, Pi.add_apply, p1g20Sec_add, secAt, map_add]

lemma p1g23Rd_sub (i : Fin C.A.nd) (v w : C.W 0) :
    p1g23Rd C i v = p1g23Rd C i w + p1g23Rd C i (v - w) := by
  rw [← p1g23Rd_add, add_sub_cancel]

lemma p1g23_contDiffOn (i : Fin C.A.nd) (v : C.W 0) :
    ContDiffOn ℝ 1 (p1g23Rd C i v) (p1g23O C i) :=
  p1g23_contDiffOn_rd C (p1g20Sec_spec C v).1 (p1g20Sec_spec C v).2 i

lemma p1g23_differentiableAt (i : Fin C.A.nd) (v : C.W 0) {x : E2} (hx : x ∈ p1g23O C i) :
    DifferentiableAt ℝ (p1g23Rd C i v) x :=
  ((p1g23_contDiffOn i v).differentiableOn one_ne_zero x hx).differentiableAt
    ((isOpen_p1g23O C i).mem_nhds hx)

/-- The `C¹` bound of `p1nz_disc_bound` on the open core, for the sections of the model. -/
lemma p1g23_exists_bound (i : Fin C.A.nd) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : C.W 0) (x : E2),
    x ∈ p1g23O C i → ‖p1g23Rd C i v x‖ ≤ K * ‖v‖ ∧ ‖fderiv ℝ (p1g23Rd C i v) x‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK0, hK⟩ := p1nz_disc_bound sphere3_chartsOnto C.hu C.hA C.δ C.h0 C.hmono
  refine ⟨K, hK0, fun v x hx => ?_⟩
  have hε := (C.A.ε_pos i).ne'
  set p := placeInv (X := sphere3) (C.A.center i) (C.A.ε i) x
  have hxp : sphere3.place (C.A.center i) (C.A.ε i) p = x := place_placeInv _ hε x
  have h := hK (p1g20Sec C v) v.1 (p1g20Sec_spec C v).1 (p1g20Sec_spec C v).2 i p (le_of_lt hx)
  rw [hxp] at h
  exact ⟨h.2.1, h.2.2⟩

/-- **The section read in a disc and its derivative depend continuously on the point of the
model and on the point of the open core.** -/
theorem p1g23_continuousAt (i : Fin C.A.nd) (v₀ : C.W 0) {x₀ : E2} (hx₀ : x₀ ∈ p1g23O C i) :
    ContinuousAt (fun p : C.W 0 × E2 => p1g23Rd C i p.1 p.2) (v₀, x₀) ∧
      ContinuousAt (fun p : C.W 0 × E2 => fderiv ℝ (p1g23Rd C i p.1) p.2) (v₀, x₀) := by
  obtain ⟨K, hK0, hK⟩ := p1g23_exists_bound (C := C) i
  have hO := isOpen_p1g23O C i
  have hev : ∀ᶠ p : C.W 0 × E2 in 𝓝 (v₀, x₀), p.2 ∈ p1g23O C i :=
    continuous_snd.continuousAt.preimage_mem_nhds (hO.mem_nhds hx₀)
  have hc0 : ContinuousAt (p1g23Rd C i v₀) x₀ :=
    (p1g23_differentiableAt i v₀ hx₀).continuousAt
  have hd0 : ContinuousAt (fderiv ℝ (p1g23Rd C i v₀)) x₀ :=
    ((p1g23_contDiffOn i v₀).continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt
      (hO.mem_nhds hx₀)
  have hvn : Tendsto (fun p : C.W 0 × E2 => K * ‖p.1 - v₀‖) (𝓝 (v₀, x₀)) (𝓝 0) := by
    have : Tendsto (fun p : C.W 0 × E2 => ‖p.1 - v₀‖) (𝓝 (v₀, x₀)) (𝓝 0) := by
      have h := (((continuous_fst (X := C.W 0) (Y := E2)).sub
        (continuous_const (y := v₀))).norm.tendsto (v₀, x₀))
      simpa using h
    simpa using this.const_mul K
  constructor
  · have h1 : Tendsto (fun p : C.W 0 × E2 => p1g23Rd C i v₀ p.2) (𝓝 (v₀, x₀))
        (𝓝 (p1g23Rd C i v₀ x₀)) := hc0.tendsto.comp continuous_snd.continuousAt
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).add hvn
    rw [zero_add] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hev] with p hp
    rw [p1g23Rd_sub i p.1 v₀, Pi.add_apply]
    calc ‖p1g23Rd C i v₀ p.2 + p1g23Rd C i (p.1 - v₀) p.2 - p1g23Rd C i v₀ x₀‖
        ≤ ‖p1g23Rd C i v₀ p.2 - p1g23Rd C i v₀ x₀‖ + ‖p1g23Rd C i (p.1 - v₀) p.2‖ := by
          rw [add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ ‖p1g23Rd C i v₀ p.2 - p1g23Rd C i v₀ x₀‖ + K * ‖p.1 - v₀‖ := by
          gcongr; exact (hK _ _ hp).1
  · have h1 : Tendsto (fun p : C.W 0 × E2 => fderiv ℝ (p1g23Rd C i v₀) p.2) (𝓝 (v₀, x₀))
        (𝓝 (fderiv ℝ (p1g23Rd C i v₀) x₀)) := hd0.tendsto.comp continuous_snd.continuousAt
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).add hvn
    rw [zero_add] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hev] with p hp
    have hfd : fderiv ℝ (p1g23Rd C i p.1) p.2 =
        fderiv ℝ (p1g23Rd C i v₀) p.2 + fderiv ℝ (p1g23Rd C i (p.1 - v₀)) p.2 := by
      rw [p1g23Rd_sub i p.1 v₀]
      exact fderiv_add (p1g23_differentiableAt i v₀ hp) (p1g23_differentiableAt i _ hp)
    rw [hfd]
    calc ‖fderiv ℝ (p1g23Rd C i v₀) p.2 + fderiv ℝ (p1g23Rd C i (p.1 - v₀)) p.2 -
          fderiv ℝ (p1g23Rd C i v₀) x₀‖
        ≤ ‖fderiv ℝ (p1g23Rd C i v₀) p.2 - fderiv ℝ (p1g23Rd C i v₀) x₀‖ +
            ‖fderiv ℝ (p1g23Rd C i (p.1 - v₀)) p.2‖ := by
          rw [add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ ‖fderiv ℝ (p1g23Rd C i v₀) p.2 - fderiv ℝ (p1g23Rd C i v₀) x₀‖ + K * ‖p.1 - v₀‖ := by
          gcongr; exact (hK _ _ hp).2

end C1

end GWMemoir

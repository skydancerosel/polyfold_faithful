import GWMemoir.P1GlGl23
import GWMemoir.S2DegLinChart

/-!
# The model at a smooth centre: `ex(u, ξ)` read in a disc is locally invertible, uniformly in `ξ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 72–75) and Theorem 1.12 (p. 9), for genus `0`, three marked points and `Q = S²`.

For a point `v` of the model `C.W` at a smooth centre `C` and a disc `i` of the atlas of `u`
with centre `z`, the map `ex(u, ξ_v)` read from the chart at `z` to the chart at `u(z)` is

  `W_v(x) = s2E (u z) (U(x), c̃_v(x))`   (`p1g24W`, `S2DegLin.s2W`),

`U = ψ_{u z} ∘ u ∘ ψ_z⁻¹` and `c̃_v = p1g23Rd C i v`.  At a point `x₀` of the open core of the
disc where `W_{v₀}` is defined:

* `p1g24_eventually_dom`: `(v, x) ↦ (U x, c̃_v x)` stays in the domain of `s2E` near `(v₀, x₀)`;
* `p1g24D`, **`p1g24_hasFDerivAt`**: `DW_v(x) = D₁ s2E ∘ DU(x) + D₂ s2E ∘ Dc̃_v(x)` there;
* **`p1g24_continuousAt_D`**: `(v, x) ↦ DW_v(x)` is continuous at `(v₀, x₀)`;
* **`p1g24_local_inv`**: if `DW_{v₀}(x₀)` is injective, there are `e > 0` (below any given
  radius), `κ > 0` such that for
  `v` near `v₀`, `W_v` is injective on `closedBall x₀ e` and its image contains
  `closedBall (W_v x₀) (κ e)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

section W

variable {C : P1ggCentre} (i : Fin C.A.nd)

/-- **`ex(u, ξ_v)` read in the disc `i`**: `W_v(x) = s2E (u z) (U x, c̃_v x)`. -/
def p1g24W (v : C.W 0) : E2 → E2 := S2DegLin.s2W C.u (C.A.center i) (p1g20Sec C v)

/-- The pair `(U x, c̃_v x)`. -/
def p1g24P (v : C.W 0) (x : E2) : E2 × E2 :=
  (S2DegLin.s2U C.u (C.A.center i) x, p1g23Rd C i v x)

/-- The derivative `DW_v(x)`. -/
def p1g24D (v : C.W 0) (x : E2) : E2 →L[ℝ] E2 :=
  (s2D1 (C.u (C.A.center i)) (p1g24P i v x)).comp (fderiv ℝ (S2DegLin.s2U C.u (C.A.center i)) x) +
    (s2D2 (C.u (C.A.center i)) (p1g24P i v x)).comp (fderiv ℝ (p1g23Rd C i v) x)

lemma p1g24_s2C (v : C.W 0) : S2DegLin.s2C C.u (C.A.center i) (p1g20Sec C v) = p1g23Rd C i v := rfl

/-- The set of the base points: the open core, the domain of `U`, and `(U x, c̃_v x)` in the
domain of `s2E`. -/
def p1g24Ok (v : C.W 0) (x : E2) : Prop :=
  x ∈ p1g23O C i ∧ x ∈ S2DegLin.s2UDom C.u (C.A.center i) ∧
    p1g24P i v x ∈ s2Dom (C.u (C.A.center i))

lemma p1g24_contDiffAt_U {x : E2} (hx : x ∈ S2DegLin.s2UDom C.u (C.A.center i)) :
    ContDiffAt ℝ ∞ (S2DegLin.s2U C.u (C.A.center i)) x :=
  (S2DegLin.contDiffOn_s2U C.hu _).contDiffAt ((S2DegLin.isOpen_s2UDom C.hu.continuous _).mem_nhds hx)

lemma p1g24_continuousAt_P {v₀ : C.W 0} {x₀ : E2} (h : p1g24Ok i v₀ x₀) :
    ContinuousAt (fun p : C.W 0 × E2 => p1g24P i p.1 p.2) (v₀, x₀) :=
  ((p1g24_contDiffAt_U i h.2.1).continuousAt.comp continuous_snd.continuousAt).prodMk
    (p1g23_continuousAt i v₀ h.1).1

/-- **Near a base point, the base point conditions hold.** -/
theorem p1g24_eventually_ok {v₀ : C.W 0} {x₀ : E2} (h : p1g24Ok i v₀ x₀) :
    ∀ᶠ p : C.W 0 × E2 in 𝓝 (v₀, x₀), p1g24Ok i p.1 p.2 := by
  have h1 : ∀ᶠ p : C.W 0 × E2 in 𝓝 (v₀, x₀), p.2 ∈ p1g23O C i :=
    continuous_snd.continuousAt.preimage_mem_nhds ((isOpen_p1g23O C i).mem_nhds h.1)
  have h2 : ∀ᶠ p : C.W 0 × E2 in 𝓝 (v₀, x₀), p.2 ∈ S2DegLin.s2UDom C.u (C.A.center i) :=
    continuous_snd.continuousAt.preimage_mem_nhds
      ((S2DegLin.isOpen_s2UDom C.hu.continuous _).mem_nhds h.2.1)
  have h3 : ∀ᶠ p : C.W 0 × E2 in 𝓝 (v₀, x₀), p1g24P i p.1 p.2 ∈ s2Dom (C.u (C.A.center i)) :=
    (p1g24_continuousAt_P i h).preimage_mem_nhds ((isOpen_s2Dom _).mem_nhds h.2.2)
  filter_upwards [h1, h2, h3] with p a b c
  exact ⟨a, b, c⟩

/-- **The derivative of `W_v`.** -/
theorem p1g24_hasFDerivAt {v : C.W 0} {x : E2} (h : p1g24Ok i v x) :
    HasFDerivAt (p1g24W i v) (p1g24D i v x) x := by
  have hd := S2DegLin.fderiv_s2W (u := C.u) (z := C.A.center i) (p1g20Sec C v) h.2.2
    ((p1g24_contDiffAt_U i h.2.1).differentiableAt (by simp))
    (p1g23_differentiableAt i v h.1)
  have e : fderiv ℝ (p1g24W i v) x = p1g24D i v x := hd.2
  rw [← e]
  exact hd.1.hasFDerivAt

/-- **The derivative of `W_v(x)` is continuous in `(v, x)`.** -/
theorem p1g24_continuousAt_D {v₀ : C.W 0} {x₀ : E2} (h : p1g24Ok i v₀ x₀) :
    ContinuousAt (fun p : C.W 0 × E2 => p1g24D i p.1 p.2) (v₀, x₀) := by
  have hP := p1g24_continuousAt_P i h
  have hD1 : ContinuousAt (s2D1 (C.u (C.A.center i))) (p1g24P i v₀ x₀) :=
    ((contDiffOn_s2D1 _).contDiffAt ((isOpen_s2Dom _).mem_nhds h.2.2)).continuousAt
  have hD2 : ContinuousAt (s2D2 (C.u (C.A.center i))) (p1g24P i v₀ x₀) :=
    ((contDiffOn_s2D2 _).contDiffAt ((isOpen_s2Dom _).mem_nhds h.2.2)).continuousAt
  have hdU : ContinuousAt (fderiv ℝ (S2DegLin.s2U C.u (C.A.center i))) x₀ :=
    ((S2DegLin.contDiffOn_s2U C.hu _).continuousOn_fderiv_of_isOpen
      (S2DegLin.isOpen_s2UDom C.hu.continuous _) (by simp)).continuousAt
      ((S2DegLin.isOpen_s2UDom C.hu.continuous _).mem_nhds h.2.1)
  have a1 : ContinuousAt (fun p : C.W 0 × E2 => s2D1 (C.u (C.A.center i)) (p1g24P i p.1 p.2))
      (v₀, x₀) := ContinuousAt.comp (g := s2D1 (C.u (C.A.center i))) hD1 hP
  have a2 : ContinuousAt (fun p : C.W 0 × E2 => s2D2 (C.u (C.A.center i)) (p1g24P i p.1 p.2))
      (v₀, x₀) := ContinuousAt.comp (g := s2D2 (C.u (C.A.center i))) hD2 hP
  have a3 : ContinuousAt (fun p : C.W 0 × E2 => fderiv ℝ (S2DegLin.s2U C.u (C.A.center i)) p.2) (v₀, x₀) :=
    hdU.comp continuous_snd.continuousAt
  exact (a1.clm_comp a3).add (a2.clm_comp (p1g23_continuousAt i v₀ h.1).2)

/-- **`W_v` is locally invertible near `x₀`, uniformly for `v` near `v₀`**, when `DW_{v₀}(x₀)`
is injective. -/
theorem p1g24_local_inv {v₀ : C.W 0} {x₀ : E2} (h : p1g24Ok i v₀ x₀)
    (hinj : Injective (p1g24D i v₀ x₀)) {r : ℝ} (hr : 0 < r) :
    ∃ e > 0, e < r ∧ ∃ κ > 0, ∀ᶠ v in 𝓝 v₀, InjOn (p1g24W i v) (closedBall x₀ e) ∧
      SurjOn (p1g24W i v) (closedBall x₀ e) (closedBall (p1g24W i v x₀) (κ * e)) := by
  set L : E2 ≃L[ℝ] E2 := (LinearEquiv.ofInjectiveEndo (p1g24D i v₀ x₀).toLinearMap
    hinj).toContinuousLinearEquiv with hL
  have hLc : (L : E2 →L[ℝ] E2) = p1g24D i v₀ x₀ := by
    ext y; rfl
  have hev := p1g24_eventually_ok i h
  rw [nhds_prod_eq] at hev
  obtain ⟨P₁, hP₁, Q₁, hQ₁, hPQ⟩ := eventually_prod_iff.1 hev
  obtain ⟨e₀, he₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ₁
  obtain ⟨e, he, her, hH⟩ := p1g22_local_inv (ξ₀ := v₀) (F := p1g24W i) (F' := p1g24D i)
    (x₀ := x₀) L (lt_min he₀ hr)
    (by
      filter_upwards [hP₁] with v hv x hx
      exact p1g24_hasFDerivAt i (hPQ hv (hball x (ball_subset_ball (min_le_left _ _) hx))))
    (fun ε hε => by
      have hc := p1g24_continuousAt_D i h
      rw [hLc]
      have := (hc.tendsto.sub_const (p1g24D i v₀ x₀)).norm
      rw [sub_self, norm_zero] at this
      rw [← nhds_prod_eq]
      exact this (Iio_mem_nhds hε))
  exact ⟨e, he, lt_of_lt_of_le her (min_le_right _ _), p1g22K L, p1g22K_pos L, hH⟩

end W

section Witness

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (i : Fin (p1ggcStd δ h0 hmono).A.nd)

lemma p1g24_rd_zero : p1g23Rd (p1ggcStd δ h0 hmono) i 0 = 0 := by
  funext x
  simp only [p1g23Rd, p1g20Sec_zero, p1nzRd, secAt, Pi.zero_apply, map_zero]

/-- The chart point of the centre of the disc. -/
abbrev p1g24X0 : E2 :=
  extChartAt 𝓘(ℝ, E2) ((p1ggcStd δ h0 hmono).A.center i) ((p1ggcStd δ h0 hmono).A.center i)

lemma p1g24_ok_std : p1g24Ok i (0 : (p1ggcStd δ h0 hmono).W 0) (p1g24X0 δ h0 hmono i) := by
  set z := (p1ggcStd δ h0 hmono).A.center i
  have hz : (extChartAt 𝓘(ℝ, E2) z).symm (p1g24X0 δ h0 hmono i) = z :=
    extChartAt_to_inv (I := 𝓘(ℝ, E2)) z
  refine ⟨?_, ?_, ?_⟩
  · change placeInv (X := sphere3) z _ (extChartAt 𝓘(ℝ, E2) z z) ∈ p1g23Core
    simp only [placeInv, sub_self, smul_zero]
    change (0 : ℝ) ^ 2 + ((0 : ℝ) + 1 / 2 - 1 / 2) ^ 2 < 1 / 16
    norm_num
  · change ncMU ((extChartAt 𝓘(ℝ, E2) z).symm (p1g24X0 δ h0 hmono i)) ∈
      (extChartAt 𝓘(ℝ, E2) (ncMU z)).source
    rw [hz]
    exact mem_extChartAt_source z
  · unfold p1g24P
    rw [p1g24_rd_zero]
    exact zero_mem_s2Dom _ _

lemma p1g24_D_std : p1g24D i (0 : (p1ggcStd δ h0 hmono).W 0) (p1g24X0 δ h0 hmono i) =
    ContinuousLinearMap.id ℝ E2 := by
  set z := (p1ggcStd δ h0 hmono).A.center i
  set x₀ := p1g24X0 δ h0 hmono i
  have hU : S2DegLin.s2U (p1ggcStd δ h0 hmono).u z =ᶠ[𝓝 x₀] id := by
    filter_upwards [extChartAt_target_mem_nhds' (I := 𝓘(ℝ, E2)) (mem_extChartAt_target z)]
      with x hx
    exact (extChartAt 𝓘(ℝ, E2) z).right_inv hx
  have hdU : fderiv ℝ (S2DegLin.s2U (p1ggcStd δ h0 hmono).u z) x₀ = ContinuousLinearMap.id ℝ E2 :=
    hU.fderiv_eq.trans fderiv_id
  have hP : p1g24P i (0 : (p1ggcStd δ h0 hmono).W 0) x₀ = (x₀, 0) := by
    unfold p1g24P
    rw [p1g24_rd_zero, hU.eq_of_nhds]
    rfl
  have hD1 : s2D1 (ncMU z) (x₀, 0) = ContinuousLinearMap.id ℝ E2 := by
    have hin : HasFDerivAt (fun x : E2 => ((x, (0 : E2)) : E2 × E2))
        (ContinuousLinearMap.inl ℝ E2 E2) x₀ := (ContinuousLinearMap.inl ℝ E2 E2).hasFDerivAt
    have h1 : HasFDerivAt (fun x : E2 => s2E (ncMU z) (x, 0)) (s2D1 (ncMU z) (x₀, 0)) x₀ :=
      HasFDerivAt.comp (g := s2E (ncMU z)) (f := fun x : E2 => ((x, (0 : E2)) : E2 × E2)) x₀
        (differentiableAt_s2E (ncMU z) (zero_mem_s2Dom _ x₀)).hasFDerivAt hin
    have e : (fun x : E2 => s2E (ncMU z) (x, 0)) = id := funext fun x => s2E_zero _ x
    rw [e] at h1
    exact h1.unique (hasFDerivAt_id x₀)
  unfold p1g24D
  rw [hdU, hP, p1g24_rd_zero]
  change (s2D1 (ncMU z) (x₀, 0)).comp _ + _ = _
  rw [hD1, show fderiv ℝ (0 : E2 → E2) x₀ = 0 from fderiv_const_apply 0]
  simp

/-- **Witness for `p1g24_local_inv`**: at the centre `u = id`, `v₀ = 0` and the chart point of
the centre of any disc, the base point conditions hold and `DW_0 = id`. -/
theorem p1g24_local_inv_witness :
    ∃ e > 0, e < 1 ∧ ∃ κ > 0, ∀ᶠ v in 𝓝 (0 : (p1ggcStd δ h0 hmono).W 0),
      InjOn (p1g24W i v) (closedBall (p1g24X0 δ h0 hmono i) e) ∧
      SurjOn (p1g24W i v) (closedBall (p1g24X0 δ h0 hmono i) e)
        (closedBall (p1g24W i v (p1g24X0 δ h0 hmono i)) (κ * e)) := by
  refine p1g24_local_inv i (p1g24_ok_std δ h0 hmono i) ?_ one_pos
  rw [p1g24_D_std]
  exact injective_id

end Witness

end GWMemoir

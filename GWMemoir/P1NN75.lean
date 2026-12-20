import GWMemoir.P1NN74
import GWMemoir.Comp51Base

/-!
# The neck part of the transition between two ghost-bubble charts: the embedding of the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (the
equation `⊕_a(η) = ⊕'_{b(a,v)}(ξ) ∘ φ_(a,v)`) and Lemmas 3.14–3.17 (transitions between
ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

In `GWMemoir.P1NN74` the neck part `η` of the transition satisfies `V = U ∘ φ` a.e. on
`(0, R(α)) × S¹` for the representatives `V` of `⊕_α η` and `U` of the glued input, and
`U = G(⊕_a ξ₀)_k` a.e. on `(0, R(a)) × S¹`.  Here the embedding `φ` is made concrete and the two
almost-everywhere identities are composed.

## Main results

* **`p1ney_ae_comp`**: for a map `ψ` of `ℝ²`, differentiable with invertible derivative and
  injective on a measurable set `S`, functions which agree `cyl`-a.e. agree a.e. on `S` after
  composing with the map `ψ̄ = (ψ₁, rot₀ ψ₂)` of the strip coordinates.
* `p1neyRe F`: a map `ℂ → ℂ` read on `ℝ²`; `tr257_cylMap F = ψ̄` for `ψ = p1neyRe F`;
  **`p1ney_hasFDerivAt_re`**, **`p1ney_det_re_ne`**: a holomorphic `F` with `F′ ≠ 0` has an
  invertible real derivative.
* **`p1ney_Np_hasDerivAt`**, **`p1ney_Np_deriv_ne`**: the derivative of the neck map
  `N₊(p, w) = w + d₊ + Lg(κ₂E₊) − Lg(κ₁ξ)` is `1 − κ₂E₊/(1 + κ₂E₊) − κ₁ξ/(1 + κ₁ξ)`, nonzero
  when both arguments are at most `1/8`.
* **`p1ney_comp_strip`**: for neck data `p1ncLfData H` with shift `h₁`, every function equal
  a.e. on `(0, R(b)) × S¹` to `Ψ` is a.e. equal to `Ψ ∘ φ` on `(0, R(α_{h₁}(a′))) × S¹` after
  composing with `φ = tr257_cylMap (N₊(p, · + h₁))`.
* **`p1ney_neck_comp`**: the neck part of the transition: every representative `V` of the glued
  part of `η` is `G(⊕_a ξ₀)_k ∘ φ` a.e. on `(0, R(α)) × S¹`, and `⊖_α η = 0`.
* **`p1ney_Np_mob`**, **`p1ney_Np_sphere`**: the inverse neck maps are the inverse of the domain
  map: `T_c(E₊(N₊(a′, v)(w))) = E₊(w)` (`c = c(a)`, `T = M_{c′}⁻¹ ∘ m_λ ∘ M_c` in the coordinate
  `ζ` of `p1NGl`), and on `S²`: `Ψ_{a′}⁻¹ μ_p Ψ_a(χ⁻¹ E₊(N₊ w)) = χ⁻¹ E₊(w)`;
  **`p1ney_cZ_B`**: `c(B(a′, v)) = h(c(a′), Z v)`.
* Witnesses: `p1ney_ae_comp_witness`, `p1ney_neck_comp_witness`, `p1ney_Np_sphere_witness`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff ENNReal

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257
open GWMemoir.Comp51 (c51_w c51_bar)

/-! ## 1. Almost-everywhere identities under maps of the cylinder -/

section Null

/-- **The periodic extension of a `cyl`-null set is null**: `c51_w⁻¹ N` is the union of the
translates of `N ∩ (ℝ × (0, 1])` by `(0, k)`, `k ∈ ℤ`. -/
lemma p1ney_vol_w {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) (h0 : cyl N = 0) :
    volume (c51_w ⁻¹' N) = 0 := by
  have hs : volume (N ∩ univ ×ˢ Ioc (0 : ℝ) 1) = 0 := by
    rw [cyl_eq_vol_restrict, Measure.restrict_apply hN] at h0
    exact h0
  have hsub : c51_w ⁻¹' N ⊆ ⋃ k : ℤ,
      (fun y : ℝ × ℝ => y + (0, (k : ℝ))) ⁻¹' (N ∩ univ ×ˢ Ioc (0 : ℝ) 1) := by
    intro y hy
    obtain ⟨k, hk⟩ := rot_int 0 y.2
    refine mem_iUnion.2 ⟨k, ?_⟩
    have e : y + (0, (k : ℝ)) = c51_w y := by
      refine Prod.ext ?_ ?_
      · simp [c51_w]
      · simp only [c51_w, Prod.snd_add, hk, sub_zero]
    simp only [mem_preimage, e]
    exact ⟨hy, mem_univ _, rot_mem 0 y.2⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  rw [measure_preimage_add_right]
  exact hs

/-- **Almost-everywhere identities under a map of the strip coordinates.**  Let `ψ : ℝ² → ℝ²` be
continuous, with a derivative within `S` which is invertible at every point of the measurable
set `S`, and injective on `S`.  If `f = g` `cyl`-a.e., then `f ∘ ψ̄ = g ∘ ψ̄` a.e. on `S`,
`ψ̄ = (ψ₁, rot₀ ψ₂)`. -/
theorem p1ney_ae_comp {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {ψ : ℝ × ℝ → ℝ × ℝ}
    (hψ : Continuous ψ) {ψ' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hd : ∀ x ∈ S, HasFDerivWithinAt ψ (ψ' x) S x) (hdet : ∀ x ∈ S, (ψ' x).det ≠ 0)
    (hinj : InjOn ψ S) {f g : ℝ × ℝ → ℝ} (hfg : f =ᵐ[cyl] g) :
    ∀ᵐ x ∂cyl, x ∈ S → f (c51_bar ψ x) = g (c51_bar ψ x) := by
  set N := toMeasurable cyl {y | f y ≠ g y} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : cyl N = 0 := by
    rw [hNdef, measure_toMeasurable]
    exact ae_iff.1 hfg
  set S' := S ∩ ψ ⁻¹' (c51_w ⁻¹' N) with hS'def
  have hS' : MeasurableSet S' := hS.inter (hψ.measurable (Comp51.measurable_c51_w hN))
  have hd' : ∀ x ∈ S', HasFDerivWithinAt ψ (ψ' x) S' x := fun x hx =>
    (hd x hx.1).mono inter_subset_left
  have h1 := lintegral_abs_det_fderiv_le_addHaar_image (μ := volume) hS' hd'
    (hinj.mono inter_subset_left)
  have h2 : volume (ψ '' S') = 0 :=
    measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) (p1ney_vol_w hN hN0)
  rw [h2, nonpos_iff_eq_zero, lintegral_eq_zero_iff'
    (aemeasurable_ofReal_abs_det_fderivWithin volume hS' hd'),
    Filter.EventuallyEq, ae_restrict_iff' hS'] at h1
  have hvol : volume S' = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1] with x hx hxS
    have h := hx hxS
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h
    exact hdet x hxS.1 (abs_nonpos_iff.1 h)
  have hcyl : cyl S' = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 cyl_le_vol S').trans hvol.le)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcyl] with x hx hxS
  by_contra hne
  exact hx ⟨hxS, subset_toMeasurable cyl {y | f y ≠ g y} hne⟩

end Null

/-! ## 2. Holomorphic maps read on `ℝ²` -/

section Re

/-- A map `ℂ → ℂ` read on `ℝ²`: `x ↦ (Re F(x₁ + i x₂), Im F(x₁ + i x₂))`. -/
def p1neyRe (F : ℂ → ℂ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((F (x.1 + x.2 * Complex.I)).re, (F (x.1 + x.2 * Complex.I)).im)

lemma p1ney_cylMap_eq (F : ℂ → ℂ) : tr257_cylMap F = c51_bar (p1neyRe F) := rfl

lemma p1ney_symm_eq (x : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm x = (x.1 : ℂ) + x.2 * Complex.I := by
  apply Complex.ext <;> simp

lemma p1neyRe_eq (F : ℂ → ℂ) :
    p1neyRe F = Complex.equivRealProdCLM ∘ F ∘ Complex.equivRealProdCLM.symm := by
  funext x
  simp only [Function.comp_apply, p1ney_symm_eq]
  rfl

/-- The real derivative of `p1neyRe F`: multiplication by `d`, read on `ℝ²`. -/
def p1neyDer (d : ℂ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
    (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ).comp
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ))

/-- **The real derivative of a holomorphic map read on `ℝ²`.** -/
theorem p1ney_hasFDerivAt_re {F : ℂ → ℂ} {d : ℂ} {x : ℝ × ℝ}
    (hF : HasDerivAt F d ((x.1 : ℂ) + x.2 * Complex.I)) :
    HasFDerivAt (p1neyRe F) (p1neyDer d) x := by
  rw [p1neyRe_eq]
  have h1 : HasFDerivAt (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ)
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) x :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt
  have hF' : HasFDerivAt F ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ)
      (Complex.equivRealProdCLM.symm x) := by
    rw [p1ney_symm_eq]
    exact hF.hasFDerivAt.restrictScalars ℝ
  exact (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp x (hF'.comp x h1)

/-- **The real derivative is invertible** for `d ≠ 0`. -/
theorem p1ney_det_re_ne {d : ℂ} (hd : d ≠ 0) : (p1neyDer d).det ≠ 0 := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    (Complex.equivRealProdLm.symm.trans
      ((LinearEquiv.smulOfNeZero ℂ ℂ d hd).restrictScalars ℝ)).trans Complex.equivRealProdLm
  have he : (p1neyDer d : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = e.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    simp only [p1neyDer, e, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
    simp [mul_comm]
  rw [ContinuousLinearMap.det, he]
  exact (LinearEquiv.isUnit_det' e).ne_zero

end Re

/-! ## 3. The derivative of the neck maps -/

section Deriv

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `Lg′(u) = 1/(2π(1 + u))` on `|u| < 1/2`. -/
lemma p1ney_Lg_hasDerivAt {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    HasDerivAt p1ncLfLg (1 / (1 + u) / (2 * Real.pi)) u := by
  have hev : p1ncLfLg =ᶠ[𝓝 u] fun u => Complex.log (1 + u) / (2 * Real.pi) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show u ∈ Metric.ball (0 : ℂ) (1 / 2) by simpa using hu)] with v hv
    have hv' : ‖v‖ ≤ 1 / 2 := by simpa using (mem_ball_zero_iff.1 hv).le
    rw [p1ncLfLg, p1nc_lf_rho_one hv', Complex.ofReal_one, mul_one]
  have hs : 1 + u ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one (by linarith)
  have h := (((hasDerivAt_id u).const_add 1).clog hs).div_const (2 * Real.pi : ℂ)
  simp only [id] at h
  exact h.congr_of_eventuallyEq hev

lemma p1ney_Ep_hasDerivAt (w : ℂ) :
    HasDerivAt p1ncLfEp (-2 * Real.pi * p1ncLfEp w) w := by
  have h := ((hasDerivAt_id w).add_const (1 : ℂ)).const_mul (-2 * (Real.pi : ℂ))
  simp only [id, mul_one] at h
  exact h.cexp.congr_deriv (by unfold p1ncLfEp; ring)

lemma p1ney_Xv_hasDerivAt (a w : ℂ) :
    HasDerivAt (p1ncLfXv a) (2 * Real.pi * p1ncLfXv a w) w := by
  have h := ((hasDerivAt_id w).add_const (1 : ℂ)).const_mul (2 * (Real.pi : ℂ))
  simp only [id, mul_one] at h
  have h' := h.cexp.const_mul (sdnl_cZ a)
  have e : sdnl_cZ a * (Complex.exp (2 * Real.pi * (w + 1)) * (2 * Real.pi)) =
      2 * Real.pi * p1ncLfXv a w := by
    unfold p1ncLfXv; ring
  rw [e] at h'
  exact h'

/-- The derivative `1 − κ₂E₊/(1 + κ₂E₊) − κ₁ξ/(1 + κ₁ξ)` of the neck map. -/
def p1neyNpD (k1 k2 : ℂ × W → ℂ) (p : ℂ × W) (w : ℂ) : ℂ :=
  1 - k2 p * p1ncLfEp w / (1 + k2 p * p1ncLfEp w) -
    k1 p * p1ncLfXv p.1 w / (1 + k1 p * p1ncLfXv p.1 w)

/-- **The derivative of the main-side neck map** where both arguments of `Lg` are `< 1/2`. -/
theorem p1ney_Np_hasDerivAt {k1 k2 dp : ℂ × W → ℂ} {p : ℂ × W} {w : ℂ}
    (h2 : ‖k2 p * p1ncLfEp w‖ < 1 / 2) (h1 : ‖k1 p * p1ncLfXv p.1 w‖ < 1 / 2) :
    HasDerivAt (p1ncLfNp k1 k2 dp p) (p1neyNpD k1 k2 p w) w := by
  have hpi := p1nc_lf_two_pi_ne
  have hA := (p1ney_Lg_hasDerivAt h2).comp w ((p1ney_Ep_hasDerivAt w).const_mul (k2 p))
  have hB := (p1ney_Lg_hasDerivAt h1).comp w ((p1ney_Xv_hasDerivAt p.1 w).const_mul (k1 p))
  have h := ((((hasDerivAt_id w).add_const (dp p)).add hA).sub hB)
  have e : p1ncLfNp k1 k2 dp p = fun w => id w + dp p + (p1ncLfLg ∘ fun w => k2 p * p1ncLfEp w) w -
      (p1ncLfLg ∘ fun w => k1 p * p1ncLfXv p.1 w) w := by
    funext w; rfl
  rw [e]
  refine h.congr_deriv ?_
  have n2 : 1 + k2 p * p1ncLfEp w ≠ 0 := p1nc_lf_one_add_ne (by linarith)
  have n1 : 1 + k1 p * p1ncLfXv p.1 w ≠ 0 := p1nc_lf_one_add_ne (by linarith)
  simp only [p1neyNpD]
  field_simp
  ring

lemma p1ney_norm_frac_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 8) : ‖u / (1 + u)‖ ≤ 1 / 7 := by
  have h1 : (1 : ℝ) ≤ ‖1 + u‖ + ‖u‖ := by
    calc (1 : ℝ) = ‖(1 + u) - u‖ := by simp
      _ ≤ ‖1 + u‖ + ‖u‖ := norm_sub_le _ _
  have h2 : (7 : ℝ) / 8 ≤ ‖1 + u‖ := by linarith
  rw [norm_div, div_le_iff₀ (by linarith)]
  linarith

/-- **The derivative of the neck map does not vanish** when both arguments are at most
`1/8`. -/
theorem p1ney_Np_deriv_ne {k1 k2 : ℂ × W → ℂ} {p : ℂ × W} {w : ℂ}
    (h2 : ‖k2 p * p1ncLfEp w‖ ≤ 1 / 8) (h1 : ‖k1 p * p1ncLfXv p.1 w‖ ≤ 1 / 8) :
    p1neyNpD k1 k2 p w ≠ 0 := by
  intro h0
  have e : (1 : ℂ) = k2 p * p1ncLfEp w / (1 + k2 p * p1ncLfEp w) +
      k1 p * p1ncLfXv p.1 w / (1 + k1 p * p1ncLfXv p.1 w) := by
    unfold p1neyNpD at h0; linear_combination h0
  have := norm_add_le (k2 p * p1ncLfEp w / (1 + k2 p * p1ncLfEp w))
    (k1 p * p1ncLfXv p.1 w / (1 + k1 p * p1ncLfXv p.1 w))
  rw [← e, norm_one] at this
  linarith [p1ney_norm_frac_le h2, p1ney_norm_frac_le h1]

end Deriv

/-! ## 4. Composition on the strip -/

section Strip

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

/-- The point `x₁ + i x₂ + h`. -/
lemma p1ney_mem_strip (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {x : ℝ × ℝ}
    (hx : x.1 ∈ Ioo 0 (glLength (h257_α h p.1))) :
    (x.1 : ℂ) + x.2 * Complex.I + h ∈ h257_stripP h p.1 := by
  have hok : h257_Ok h p.1 := h257_ok_of_le H.h_pos.le (hp.1.le.trans H.ε_le)
  rw [h257_len_α hok ha] at hx
  refine ⟨?_, Or.inr ?_⟩ <;> simp <;> linarith [hx.1, hx.2]

/-- **Composition with the shifted neck map on the strip `(0, R(α_h(a′))) × S¹`**: if `U = Ψ`
a.e. on `(0, R(b)) × S¹`, then `U ∘ φ = Ψ ∘ φ` a.e. on `(0, R(α_h(a′))) × S¹`,
`φ = tr257_cylMap (N₊(p, · + h))`, for `p = (a′, v)` in the domain of the data, `a′ ≠ 0`. -/
theorem p1ney_comp_strip (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {U Ψ : ℝ × ℝ → ℝ}
    (hU : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (b p)) → U y = Ψ y) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength (h257_α h p.1)) →
      U (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) x) =
        Ψ (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) x) := by
  set F : ℂ → ℂ := fun z => p1ncLfNp k1 k2 dp p (z + h) with hFdef
  set S : Set (ℝ × ℝ) := {x | x.1 ∈ Ioo 0 (glLength (h257_α h p.1))} ∩ univ ×ˢ Ioc (0 : ℝ) 1
    with hSdef
  have hSm : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).inter (MeasurableSet.univ.prod measurableSet_Ioc)
  have hbne : b p ≠ 0 := H.b_ne p hp ha
  -- the map is continuous
  have hFc : Continuous F :=
    (p1nc_lf_contDiff_Np H.k1_smooth H.k2_smooth H.dp_smooth).continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const))
  have hψc : Continuous (p1neyRe F) := by
    have hz : Continuous fun x : ℝ × ℝ => (x.1 : ℂ) + x.2 * Complex.I :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (Complex.continuous_re.comp (hFc.comp hz)).prodMk
      (Complex.continuous_im.comp (hFc.comp hz))
  -- the derivative
  have hder : ∀ x ∈ S, HasFDerivWithinAt (p1neyRe F)
      (p1neyDer (p1neyNpD k1 k2 p ((x.1 : ℂ) + x.2 * Complex.I + h))) S x := fun x hx => by
    obtain ⟨s2, s1⟩ := p1nc_lf_Np_small H hp (p1ney_mem_strip H hp ha hx.1)
    have hN := p1ney_Np_hasDerivAt (dp := dp) (k1 := k1) (k2 := k2) (p := p)
      (w := (x.1 : ℂ) + x.2 * Complex.I + h) (by linarith) (by linarith)
    exact (p1ney_hasFDerivAt_re (F := F) (hN.comp_add_const _ _)).hasFDerivWithinAt
  have hdet : ∀ x ∈ S, (p1neyDer (p1neyNpD k1 k2 p ((x.1 : ℂ) + x.2 * Complex.I + h))).det ≠ 0 :=
    fun x hx => by
      obtain ⟨s2, s1⟩ := p1nc_lf_Np_small H hp (p1ney_mem_strip H hp ha hx.1)
      exact p1ney_det_re_ne (p1ney_Np_deriv_ne s2 s1)
  -- injectivity
  have hinj : InjOn (p1neyRe F) S := by
    intro x hx y hy hxy
    have hFxy : F ((x.1 : ℂ) + x.2 * Complex.I) = F ((y.1 : ℂ) + y.2 * Complex.I) :=
      Complex.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    obtain ⟨k, hk⟩ := p1nc_lf_Np_inj' H hp (p1ney_mem_strip H hp ha hx.1)
      (p1ney_mem_strip H hp ha hy.1) ⟨0, by simpa using hFxy⟩
    have hre := congrArg Complex.re hk
    have him := congrArg Complex.im hk
    simp at hre him
    have hx2 := hx.2.2
    have hy2 := hy.2.2
    have hk1 : (-1 : ℤ) < k := by
      have : (-1 : ℝ) < k := by rw [mem_Ioc] at hx2 hy2; linarith
      exact_mod_cast this
    have hk2 : k < 1 := by
      have : (k : ℝ) < 1 := by rw [mem_Ioc] at hx2 hy2; linarith
      exact_mod_cast this
    have hk0 : k = 0 := by omega
    subst hk0
    simp at him
    exact Prod.ext hre him
  -- the identity
  set g : ℝ × ℝ → ℝ := fun y => if y.1 ∈ Ioo 0 (glLength (b p)) then Ψ y else U y with hgdef
  have hfg : U =ᵐ[cyl] g := by
    filter_upwards [hU] with y hy
    simp only [hgdef]
    split_ifs with h1
    · exact hy h1
    · rfl
  have hstrip : ∀ᵐ x ∂cyl, x ∈ (univ ×ˢ Ioc (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
    rw [cyl_eq_vol_restrict]
    exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)
  filter_upwards [p1ney_ae_comp hSm hψc hder hdet hinj hfg, hstrip] with x hx hxs hxI
  have hxS : x ∈ S := ⟨hxI, hxs⟩
  have e := hx hxS
  rw [p1ney_cylMap_eq]
  rw [e]
  have hmap := p1nc_lf_Np_maps H hp (p1ney_mem_strip H hp ha hxI)
  have hI : (c51_bar (p1neyRe F) x).1 ∈ Ioo 0 (glLength (b p)) :=
    ⟨hmap.1, hmap.2.resolve_left hbne⟩
  simp only [hgdef, if_pos hI]

end Strip

/-! ## 5. The neck part of the transition, composed -/

section NeckComp

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β γ : ℝ → ℝ} (hβ : IsCutoff β)
  (hγ : IsCutoff γ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- The parameter `α_h(a′)` of the output is nonzero and `|α_h(a′)| < 1/2`. -/
lemma p1ney_alpha (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) :
    h257_α h p.1 ≠ 0 ∧ ‖h257_α h p.1‖ < 1 / 2 := by
  have hh := Hy.h_pos.le
  have hok : h257_Ok h p.1 := h257_ok_of_le hh (hp.1.le.trans Hy.ε_le)
  refine ⟨h257_α_ne hok ha, ?_⟩
  have := h257_norm_α_lt hh Hy.ε_pos Hy.ε_le hp.1
  have := h257_εs_le hh Hy.ε_pos Hy.ε_le
  linarith

/-- **The neck part of the transition, composed with the embedding of the necks.**  Let
`p = (a′, v)` lie in the domain of the neck data with `a′ ≠ 0`, `a = b(p)`, `α = α_h(a′)`,
`ξ₀ ∈ D₂`, and let `η` solve the equations of the parameter `α`, the target parameter `a`, the
embedding `φ = tr257_cylMap (N₊(p, · + h))` and the input `[Ξ(a, ξ₀)]_k`.  Then every
representative `V` of `⊕_α η` is `G(⊕_a ξ₀)_k ∘ φ` a.e. on `(0, R(α)) × S¹`, and
`⊖_α η = 0`. -/
theorem p1ney_neck_comp (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) (ξ₀ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2)
    {fm : ℝ × ℝ → ℝ × ℝ} {η : (scPair δ h0 hmono) 0}
    (hS : tr257_Solves δ h0 hmono hγ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h)) fm
      (p1nexQk δ h0 hmono k 0 (p1ndtXi hG hβ δ h0 hmono hW (b p, ξ₀))) η) :
    (∀ V : H (3 + 0) (hdm 0),
      qZ δ h0 hmono (R := glLength (h257_α h p.1)) 0 V =
        (Phi δ h0 hmono hγ (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
          (glTwist (h257_α h p.1)) 0 η).1 →
      ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength (h257_α h p.1)) →
        (vl V) x = G (fun j => p1ndtGl β δ h0 hmono (glLength (b p)) (glTwist (b p)) ξ₀ j
          (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) x)) k) ∧
    (Phi δ h0 hmono hγ (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
      (glTwist (h257_α h p.1)) 0 η).2 = 0 := by
  have hb := Hy.b_ne p hp ha
  have hb' := Hy.b_lt p hp
  obtain ⟨U, -, hU, hV, h2⟩ := p1nex_neck_glued hG hβ hγ δ h0 hmono hW hb hb' ξ₀ k
    (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2 hS
  refine ⟨fun V hV' => ?_, h2⟩
  filter_upwards [hV V hV', p1ney_comp_strip Hy hp ha hU] with x e1 e2 hx
  rw [e1 hx, e2 hx]

end NeckComp

/-! ## 6. The inverse neck maps invert the domain map -/

section Mob

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {z₀ : ℂ} {h : ℂ × ℂ → ℂ} {ρ : ℝ} {Z : W → ℂ} {ε : ℝ} {V : Set W} {h₁ : ℝ} {M : ℝ}

/-- The cut-off coefficients are the coefficients near `(0, z₀)`. -/
lemma p1ney_Kc_eq (hρ : 0 < ρ) (f : ℂ × ℂ → ℂ) {p : ℂ × W} (h1 : ‖sdnl_cZ p.1‖ ≤ ρ / 4)
    (h2 : ‖Z p.2 - z₀‖ ≤ ρ / 4) : p1ncLfKc z₀ ρ f Z p = f (sdnl_cZ p.1, Z p.2) :=
  p1nc_lf_Gl_eq hρ h1 h2

lemma p1ney_dist_lt (hρ : 0 < ρ) {p : ℂ × W} (h1 : ‖sdnl_cZ p.1‖ ≤ ρ / 4)
    (h2 : ‖Z p.2 - z₀‖ ≤ ρ / 4) : dist (sdnl_cZ p.1, Z p.2) ((0 : ℂ), z₀) < ρ := by
  rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
  exact max_lt (by linarith) (by linarith)

/-- **The gluing parameter of the target**: `c(B(a′, v)) = h(c(a′), Z v)` (the `c` with
`c Λ̃(c, Z v) = c(a′)`). -/
theorem p1ney_cZ_B (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    (Hy : p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
      (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
      (p1ncLfKc z₀ ρ (p1nexSm h) Z) M)
    {p : ℂ × W} (hp : p ∈ tr257_dom ε V) (h1 : ‖sdnl_cZ p.1‖ ≤ ρ / 4)
    (h2 : ‖Z p.2 - z₀‖ ≤ ρ / 4) :
    sdnl_cZ (p1nexB h Z p) = h (sdnl_cZ p.1, Z p.2) := by
  obtain ⟨⟨hc, -, hN, hDn, hQp, hQm, -, hCt, -, -, -, -, -, -, hL⟩, -⟩ :=
    hIB _ (p1ney_dist_lt hρ h1 h2)
  rw [Hy.cb p hp, p1ney_Kc_eq hρ _ h1 h2, p1ney_Kc_eq hρ _ h1 h2, ← hL, p1nexL]
  rw [inv_mul_eq_iff_eq_mul₀ hCt, mul_comm]
  exact hc.symm

/-- **The inverse neck map inverts the domain map**: for `p = (a′, v)` in the domain of the
inverse neck data with `c(a′)`, `Z v − z₀` in the disc of radius `ρ/4`, and `w ∈ Z_{a′}(−h₁)`,
`T_c(E₊(N₊(p, w))) = E₊(w)` with `c = h(c(a′), Z v) = c(B(a′, v))`, `T_c = T(c, c(a′), λ(c, Z v))`
the domain map of `GWMemoir.P1NN50`. -/
theorem p1ney_Np_mob (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    (Hy : p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
      (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
      (p1ncLfKc z₀ ρ (p1nexSm h) Z) M)
    {p : ℂ × W} (hp : p ∈ tr257_dom ε V) (h1 : ‖sdnl_cZ p.1‖ ≤ ρ / 4)
    (h2 : ‖Z p.2 - z₀‖ ≤ ρ / 4) {w : ℂ} (hw : w ∈ h257_stripP h₁ p.1) :
    p1ncLfT (h (sdnl_cZ p.1, Z p.2)) (sdnl_cZ p.1)
        (p1ncLfLam (h (sdnl_cZ p.1, Z p.2)) (Z p.2))
        (p1ncLfEp (p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z) (p1ncLfKc z₀ ρ (p1nexK2 h) Z)
          (p1ncLfKc z₀ ρ (p1nexSp h) Z) p w)) = p1ncLfEp w := by
  set x : ℂ × ℂ := (sdnl_cZ p.1, Z p.2) with hxdef
  obtain ⟨⟨hc, -, hN, hDn, hQp, hQm, hQ, -, hdet, -⟩, -⟩ := hIB x (p1ney_dist_lt hρ h1 h2)
  obtain ⟨s2, s1⟩ := p1nc_lf_Np_small Hy hp hw
  rw [p1nc_lf_Np_exp (by linarith) (by linarith)]
  rw [p1ney_Kc_eq hρ _ h1 h2] at s2
  rw [p1ney_Kc_eq hρ _ h1 h2, p1ney_Kc_eq hρ _ h1 h2, p1ney_Kc_eq hρ _ h1 h2]
  have hcp : p1ncLfCp (h x) x.2 = x.1 := by rw [p1ncLfCp, mul_comm]; exact hc
  have hexp : Complex.exp (-2 * Real.pi * p1nexSp h x) = (p1ncLfQp (p1nexP h x))⁻¹ := by
    rw [p1nexSp, ← p1nc_lf_exp_Sp hQp, ← Complex.exp_neg]
    congr 1
    ring
  have key := p1nc_lf_mob_T (x := p1nexP h x) hN hDn
    ((p1ncLfQp (p1nexP h x))⁻¹ *
      ((p1ncLfEp w + p1nexK1 h x * x.1) / (1 + p1nexK2 h x * p1ncLfEp w)))
  simp only [p1nexP] at key
  rw [hcp] at key
  rw [hexp, ← key]
  have hη : 1 + p1nexK2 h x * p1ncLfEp w ≠ 0 := p1nc_lf_one_add_ne (by linarith)
  have hinv := p1nex_mob_inv (h := h) (x := x) hc hQp hQm hQ hdet hη
  rw [← mul_div_assoc]
  exact hinv

lemma p1ney_norm_Ep_lt {z : ℂ} (hz : 0 < z.re) : ‖p1ncLfEp z‖ < 1 := by
  rw [p1nc_lf_norm_Ep]
  calc Real.exp (-2 * Real.pi * (z.re + 1)) < Real.exp 0 :=
        Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    _ = 1 := Real.exp_zero

lemma p1ney_Ep_ne_I {z : ℂ} (hz : 0 < z.re) : p1ncLfEp z ≠ Complex.I := fun h => by
  have := p1ney_norm_Ep_lt hz
  rw [h, Complex.norm_I] at this
  exact lt_irrefl _ this

/-- **The inverse neck map on `S²`**: under the hypotheses of `p1ney_Np_mob`, with `a′ ≠ 0`,
`a = B(a′, v)`, and `P ≠ e₀, e₂, −e₂` with `λ(χ P) = λ(c(a), Z v) ≠ 0` (the Möbius parameter of
the transition, `GWMemoir.p1nc_lf_chi_p`):
`Ψ_{a′}⁻¹(μ_P(Ψ_a(χ⁻¹ E₊(N₊(p, w))))) = χ⁻¹(E₊ w)`, `Ψ_a = nodeSa_mob (c(a))` on the main
region. -/
theorem p1ney_Np_sphere (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    (Hy : p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
      (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
      (p1ncLfKc z₀ ρ (p1nexSm h) Z) M)
    {p : ℂ × W} (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) (h1 : ‖sdnl_cZ p.1‖ ≤ ρ / 4)
    (h2 : ‖Z p.2 - z₀‖ ≤ ρ / 4) {w : ℂ} (hw : w ∈ h257_stripP h₁ p.1)
    {P : S2} {hP0 : P ≠ pt 0} {hP2 : P ≠ pt 2} (hPn : P ≠ -pt 2)
    (hlam : p1nnLam (nodeU_chart P) = p1ncLfLam (h (sdnl_cZ p.1, Z p.2)) (Z p.2))
    (hl0 : p1ncLfLam (h (sdnl_cZ p.1, Z p.2)) (Z p.2) ≠ 0) :
    nodeSa_mobInv (nodeSa_c p.1) (p1nnMu P hP0 hP2 (nodeSa_mob (nodeSa_c (p1nexB h Z p))
        (nodeU_chart.symm (p1ncLfEp (p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z) p w))))) =
      nodeU_chart.symm (p1ncLfEp w) := by
  set c := h (sdnl_cZ p.1, Z p.2) with hcdef
  set ζ := p1ncLfEp (p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z) (p1ncLfKc z₀ ρ (p1nexK2 h) Z)
    (p1ncLfKc z₀ ρ (p1nexSp h) Z) p w) with hζdef
  have hp' := hp.1.trans_le (Hy.ε_le.trans (h257_ρ_le Hy.h_pos.le))
  have ha' : ‖p.1‖ < 1 / 2 := by linarith
  have hb := Hy.b_ne p hp ha
  have hb' := Hy.b_lt p hp
  have hcB : nodeSa_c (p1nexB h Z p) = c := by
    rw [← sdnl_cZ_eq hb]; exact p1ney_cZ_B hρ hIB Hy hp h1 h2
  have hc' : sdnl_cZ p.1 = nodeSa_c p.1 := sdnl_cZ_eq ha
  have hT := p1ney_Np_mob hρ hIB Hy hp h1 h2 hw
  rw [← hζdef, ← hcdef, hc'] at hT
  rw [hcB]
  have hc1 : c ≠ 1 := hcB ▸ nodeSa_c_ne_one hb hb'
  have hc1' := nodeSa_c_ne_one ha ha'
  have hcI' := nodeSa_c_ne_I ha ha'
  have hw0 : 0 < w.re := lt_trans Hy.h_pos hw.1
  have hTD : p1ncLfTD c (nodeSa_c p.1) (p1ncLfLam c (Z p.2)) ζ ≠ 0 := by
    intro h0
    rw [p1ncLfT, h0, div_zero] at hT
    exact p1nc_lf_Ep_ne w hT.symm
  have hmaps := p1nc_lf_Np_maps Hy hp hw
  have hζI : ζ ≠ Complex.I := p1ney_Ep_ne_I hmaps.1
  have hden : 1 + (p1nnLam (nodeU_chart P) - 1) * nodeSa_M c ζ ≠ 0 := by
    rw [hlam, p1nc_lf_one_add_M hc1 hζI]
    intro h0
    have hne : (1 - c) * (ζ - Complex.I) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (Ne.symm hc1)) (sub_ne_zero.2 hζI)
    have hDm : p1ncLfDm c (p1ncLfLam c (Z p.2)) ζ = 0 := by
      rcases div_eq_zero_iff.1 h0 with h | h
      · exact h
      · exact absurd h hne
    have e := p1nc_lf_TN_subI (ζ := ζ) hc1 hc1' hcI' hl0
    rw [hDm, zero_div, sub_eq_zero] at e
    have hTI : p1ncLfT c (nodeSa_c p.1) (p1ncLfLam c (Z p.2)) ζ = Complex.I := by
      rw [p1ncLfT, e, mul_div_assoc, div_self hTD, mul_one]
    rw [hTI] at hT
    exact p1ney_Ep_ne_I hw0 hT.symm
  rw [p1nc_lf_T_sphere hPn hc1 hc1' hcI' (by rw [hlam]; exact hl0) hζI hden
    (by rw [hlam]; exact hTD), hlam, hT]

end Mob

/-! ## 7. Witnesses -/

section Witness

/-- **The hypotheses of `p1ney_ae_comp` are satisfiable**: `ψ = id` on the strip. -/
theorem p1ney_ae_comp_witness :
    MeasurableSet (univ ×ˢ Ioc (0 : ℝ) 1 : Set (ℝ × ℝ)) ∧ Continuous (id : ℝ × ℝ → ℝ × ℝ) ∧
      (∀ x ∈ (univ ×ˢ Ioc (0 : ℝ) 1 : Set (ℝ × ℝ)),
        HasFDerivWithinAt (id : ℝ × ℝ → ℝ × ℝ) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
          (univ ×ˢ Ioc (0 : ℝ) 1) x) ∧
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det ≠ 0 ∧
      InjOn (id : ℝ × ℝ → ℝ × ℝ) (univ ×ˢ Ioc (0 : ℝ) 1) :=
  ⟨MeasurableSet.univ.prod measurableSet_Ioc, continuous_id,
    fun x _ => (hasFDerivAt_id x).hasFDerivWithinAt,
    by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
      exact one_ne_zero,
    injOn_id _⟩

/-- A point `p = (t, v)`, `0 < t`, of the domain with `c(t)` small, and `h₁ + 1` in its strip. -/
lemma p1ney_point {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {ε : ℝ} {V : Set W}
    {h₁ : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} (Hy : p1ncLfHyp ε V h₁ b k1 k2 dp dm M)
    {v : W} (hv : v ∈ V) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ ((t : ℂ), v) ∈ tr257_dom ε V ∧ ‖sdnl_cZ (t : ℂ)‖ ≤ r ∧ t < r ∧
      ((h₁ + 1 : ℝ) : ℂ) ∈ h257_stripP h₁ (t : ℂ) := by
  have hc : ContinuousAt sdnl_cZ 0 := sdnl_contDiff_cZ.continuous.continuousAt
  obtain ⟨δc, hδc, hδ⟩ := Metric.continuousAt_iff.1 hc r hr
  set t : ℝ := min ε (min δc r) / 2 with htdef
  have hm : 0 < min ε (min δc r) := lt_min Hy.ε_pos (lt_min hδc hr)
  have ht : 0 < t := by positivity
  have hte : t < ε := by
    have := min_le_left ε (min δc r); linarith
  have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hp : ((t : ℂ), v) ∈ tr257_dom ε V := ⟨by rw [htn]; exact hte, hv⟩
  have ht0 : ((t : ℂ), v).1 ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  refine ⟨t, ht, hp, ?_, ?_, ?_⟩
  · have := hδ (x := (t : ℂ)) (by
      rw [dist_zero_right, htn]
      have := (min_le_right ε (min δc r)).trans (min_le_left δc r); linarith)
    rw [dist_eq_norm, sdnl_cZ_zero, sub_zero] at this
    exact this.le
  · have := (min_le_right ε (min δc r)).trans (min_le_right δc r); linarith
  · obtain ⟨hα0, hα⟩ := p1ney_alpha Hy hp ht0
    have hR := two_le_glLength hα0 hα
    have hok : h257_Ok h₁ (t : ℂ) := h257_ok_of_le Hy.h_pos.le (hp.1.le.trans Hy.ε_le)
    rw [h257_len_α hok ht0] at hR
    refine ⟨by simp, Or.inr ?_⟩
    simp only [Complex.ofReal_re]
    linarith

/-- **The hypotheses of `p1ney_Np_mob` and `p1ney_Np_sphere` are satisfiable**: at `z₀ = i`,
`Z = i` constant on `W = ℂ`, `V = ℂ`, `P = e₁` (`λ = 1`), a real `a′ > 0` small and
`w = h₁ + 1`. -/
theorem p1ney_Np_sphere_witness :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧ ∃ M h₁ ε : ℝ,
      ∃ Hy : p1ncLfHyp ε (univ : Set ℂ) h₁ (p1nexB h (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSm h) (fun _ : ℂ => Complex.I)) M,
      ∃ (p : ℂ × ℂ) (w : ℂ), p ∈ tr257_dom ε univ ∧ p.1 ≠ 0 ∧ ‖sdnl_cZ p.1‖ ≤ ρ / 4 ∧
        ‖(fun _ : ℂ => Complex.I) p.2 - Complex.I‖ ≤ ρ / 4 ∧ w ∈ h257_stripP h₁ p.1 ∧
        pt 1 ≠ -pt 2 ∧
        p1nnLam (nodeU_chart (pt 1)) =
          p1ncLfLam (h (sdnl_cZ p.1, (fun _ : ℂ => Complex.I) p.2))
            ((fun _ : ℂ => Complex.I) p.2) ∧
        p1ncLfLam (h (sdnl_cZ p.1, (fun _ : ℂ => Complex.I) p.2))
            ((fun _ : ℂ => Complex.I) p.2) ≠ 0 := by
  obtain ⟨h, ρ, hρ, hIB, M, hM, hall⟩ := p1nex_hyp_witness
  obtain ⟨ε, hε, Hy⟩ := hall (3 * M + 1) le_rfl
  obtain ⟨t, ht, hp, hc, -, hw⟩ := p1ney_point Hy (mem_univ (0 : ℂ)) (r := ρ / 4) (by positivity)
  refine ⟨h, ρ, hρ, hIB, M, 3 * M + 1, ε, Hy, ((t : ℂ), 0), _, hp,
    Complex.ofReal_ne_zero.2 ht.ne', hc, by simp; positivity, hw, pt_ne_neg 1, ?_, ?_⟩
  · rw [nodeU_chart_pt1, p1nnLam_I, p1nc_lfLam_I]
  · rw [p1nc_lfLam_I]; exact one_ne_zero

/-- **The hypotheses of `p1ney_neck_comp` are satisfiable**: the nodal weights, standard
cut-offs, the Möbius change for `c′ = c`, `z₀ = i`, `Z = i` on `V` the unit disc of `ℂ`, and a
point `p = (a′, 0)` with `a′ ≠ 0` of the open set of `GWMemoir.p1nex_theorem_2_57_sol`; the
equations hold for the neck part `η = Φ(p, [Ξ(b(p), ξ₀)]_k)`. -/
theorem p1ney_neck_comp_witness (c : p1Conf3)
    (ξ₀ : (p1ndtD2 nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) 0) (k : Fin 2) :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧ ∃ M h₁ ε : ℝ,
      ∃ Hy : p1ncLfHyp ε (Metric.ball (0 : ℂ) 1) h₁ (p1nexB h (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSm h) (fun _ : ℂ => Complex.I)) M,
      ∃ p : ℂ × ℂ, p ∈ tr257_dom ε (Metric.ball (0 : ℂ) 1) ∧ p.1 ≠ 0 ∧
        ∃ (fm : ℝ × ℝ → ℝ × ℝ) (η : (scPair nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1) 0),
          tr257_Solves nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            isCutoff_stdCutoff isCutoff_stdCutoff (h257_α h₁ p.1)
            (p1nexB h (fun _ : ℂ => Complex.I) p)
            (tr257_cylMap fun z => p1ncLfNp
              (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
              (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
              (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I)) p (z + h₁)) fm
            (p1nexQk nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 k 0
              (p1ndtXi (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
                isCutoff_stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
                p1ndtWt_nodeWeights (p1nexB h (fun _ : ℂ => Complex.I) p, ξ₀))) η := by
  obtain ⟨h0', hD, hl, hs⟩ := p1nc_lf_G_witness
  obtain ⟨h, ρ, hρ, hIB⟩ := p1nex_inv_ball h0' hD hl hs
  obtain ⟨M, -, δ', hδ', h₀, -, hall⟩ :=
    p1nex_theorem_2_57_sol nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      isCutoff_stdCutoff isCutoff_stdCutoff nodeWeights_spec.1 hρ hIB
      (Z := fun _ : ℂ => Complex.I) contDiff_const (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨ε, -, Hy, O, hO, hOd, hV0, -, hsol⟩ := hall _ Metric.isOpen_ball
    Metric.ball_subset_closedBall (fun v _ => by simpa using hδ') h₀ le_rfl
  have h00 : ((0 : ℂ), (0 : ℂ)) ∈ O := hV0 0 (by simp)
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ h00
  set p : ℂ × ℂ := (((r / 2 : ℝ) : ℂ), 0) with hpdef
  have hpO : p ∈ O := hrO (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), max_eq_left (by positivity)]
    linarith)
  have hp0 : p.1 ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  set ξ := p1nexQk nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 k 0
    (p1ndtXi (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
      isCutoff_stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      p1ndtWt_nodeWeights (p1nexB h (fun _ : ℂ => Complex.I) p, ξ₀))
  exact ⟨h, ρ, hρ, hIB, M, h₀, ε, Hy, p, hOd hpO, hp0, _, _, hsol (p, ξ) hpO⟩

end Witness

end GWMemoir

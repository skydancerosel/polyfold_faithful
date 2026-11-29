import GWMemoir.NodeSaProp312
import GWMemoir.CokernelSphere
import GWMemoir.NeckModelsSolve

/-!
# Smooth maps of the sphere are of the class of Memoir Definition 1.4

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1 and 1.4
(pp. 3–4): the regularity fields `IsHlocNear` and `IsClassNear` of the library's `StableMap`, for
smooth maps into a model space `E`, read through the holomorphic charts `χ = σ₋₁` and `σ = σ₁`
of `S²`.

* `nodeSec_memH_cutoff`: the cut-off of `IsHlocNear` times a smooth function lies in
  `H^{k,δ}(ℝ × S¹)` (the product, periodized in `t`, is a test function).
* `nodeSec_isHlocNear`: a smooth map `u : S → E` is of class `H^k_loc` near every point of a
  surface whose charts are onto `ℝ²` (the sphere, `twoSpheres`).
* `nodeSec_contMDiff_of_charts`: a map `S² → F` which is smooth in both charts `χ`, `σ` is smooth;
  `nodeSec_contDiff_chart`: conversely.
* `nodeSec_contMDiffAt_chi`, `nodeSec_contMDiffAt_sig`: smoothness at a point from a local
  formula in one chart.
* `nodeSec_isClassNear_inl`, `nodeSec_isClassNear_inr`: a map of `twoSpheres` whose restriction
  to a sphere is smooth in the chart `χ` is of class `(k, δ)` at the nodal point of that sphere for
  every `δ < 2π`, in the lifted chart `σ₋₁` (through the neck class of `GWMemoir.NeckModelsSolve`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Cut-offs of smooth functions lie in `H^{k,δ}` -/

section Cutoff

/-- The periodization `(s, t) ↦ χ(2 - 16(s² + (fract t - 1/2)²)) g(s, fract t)`. -/
def nodeSec_per (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  bumpProfile 1 (p.1, Int.fract p.2 - 1 / 2) * g (p.1, Int.fract p.2)

theorem nodeSec_isTest_per {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : IsTest (nodeSec_per g) where
  smooth := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨s₀, t₀⟩
    have hft := Int.self_sub_floor t₀
    rcases eq_or_ne (Int.fract t₀) 0 with h0 | h0
    · have hn : t₀ = ⌊t₀⌋ := by linarith
      have hnear : ∀ᶠ p : ℝ × ℝ in nhds (s₀, t₀),
          p.2 ∈ Ioo ((⌊t₀⌋ : ℝ) - 1 / 10) (⌊t₀⌋ + 1 / 10) :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ⟨by simp only; linarith, by simp only; linarith⟩)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with p hp
      unfold nodeSec_per
      rw [bumpProfile_eq_zero, zero_mul]
      have := fract_far ⌊t₀⌋ (t := p.2) (by rw [abs_lt]; constructor <;> linarith [hp.1, hp.2])
      have h2 : (2 / 5 : ℝ) ^ 2 ≤ (Int.fract p.2 - 1 / 2) ^ 2 := by
        rw [← sq_abs (Int.fract p.2 - 1 / 2)]; exact pow_le_pow_left₀ (by norm_num) this 2
      dsimp only; nlinarith [sq_nonneg p.1]
    · have hpos : 0 < Int.fract t₀ := lt_of_le_of_ne (Int.fract_nonneg t₀) (Ne.symm h0)
      have hlt := Int.fract_lt_one t₀
      have hnear : ∀ᶠ p : ℝ × ℝ in nhds (s₀, t₀), p.2 ∈ Ioo (⌊t₀⌋ : ℝ) (⌊t₀⌋ + 1) :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ⟨by simp only; linarith, by simp only; linarith⟩)
      have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          bumpProfile 1 (p.1, p.2 - ⌊t₀⌋ - 1 / 2) * g (p.1, p.2 - ⌊t₀⌋) :=
        ((contDiff_bumpProfile 1).comp (by fun_prop)).mul (hg.comp (by fun_prop))
      refine hsm.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hnear] with p hp
      have : Int.fract p.2 = p.2 - ⌊t₀⌋ :=
        Int.fract_eq_iff.2 ⟨by linarith [hp.1], by linarith [hp.2], ⌊t₀⌋, by ring⟩
      simp only [nodeSec_per, this]
  periodic s t := by simp [nodeSec_per, Int.fract_add_one]
  bddSupp := ⟨1, fun s t hs => by
    unfold nodeSec_per
    rw [bumpProfile_eq_zero, zero_mul]
    have : 1 < s ^ 2 := by nlinarith [abs_mul_abs_self s, sq_abs s]
    dsimp only; nlinarith [sq_nonneg (Int.fract t - 1 / 2)]⟩

/-- The periodization agrees with the cut-off product on the strip `ℝ × (0, 1]`. -/
theorem nodeSec_per_ae_eq (g : ℝ × ℝ → ℝ) :
    nodeSec_per g =ᵐ[cyl]
      fun p => Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) * g p := by
  have hnull : cyl {p : ℝ × ℝ | p.2 ∉ Ioc (0 : ℝ) 1} = 0 := by
    have : {p : ℝ × ℝ | p.2 ∉ Ioc (0 : ℝ) 1} = univ ×ˢ (Ioc (0 : ℝ) 1)ᶜ := by ext; simp
    rw [this, cyl, Measure.prod_prod]
    simp [Measure.restrict_apply' measurableSet_Ioc]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p hp
  simp only [not_not] at hp
  obtain ⟨h0, h1⟩ := hp
  rcases h1.lt_or_eq with h1 | h1
  · have : Int.fract p.2 = p.2 := Int.fract_eq_iff.2 ⟨h0.le, h1, 0, by simp⟩
    simp [nodeSec_per, bumpProfile, this]
  · have hz : Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by rw [h1]; nlinarith [sq_nonneg p.1])
    have hz' : bumpProfile 1 (p.1, Int.fract p.2 - 1 / 2) = 0 := by
      apply bumpProfile_eq_zero
      rw [h1]; simp only [Int.fract_one]; nlinarith [sq_nonneg p.1]
    simp only [nodeSec_per, hz, hz', zero_mul]

/-- **The cut-off of `IsHlocNear` times a smooth function lies in `H^{k,δ}(ℝ × S¹)`.** -/
theorem nodeSec_memH_cutoff {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (δ : ℝ) :
    MemH k δ fun p => Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) * g p :=
  fun a b _ => ⟨pD a b (nodeSec_per g),
    ((nodeSec_isTest_per hg).smPer.hasWeakDeriv a b).congr_ae (nodeSec_per_ae_eq g)
      (ae_eq_refl _),
    ((nodeSec_isTest_per hg).pD a b).memLp_wt δ⟩

end Cutoff

/-! ## 2. Smooth maps are of class `H^k_loc` -/

section Hloc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A smooth map into `E` is of class `H^k_loc` near every point** of a noded surface whose
charts are onto `ℝ²`. -/
theorem nodeSec_isHlocNear {m : ℕ} (X : NodalSurface m)
    (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ) {u : X.S → E}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (k : ℕ) (x : X.S) :
    X.IsHlocNear (E := E) k u x := by
  refine ⟨1, one_pos, fun _ _ => ⟨by rw [hX]; trivial, by
    rw [extChartAt_model_space_eq_id]; trivial⟩, fun ℓ => ?_⟩
  have hc : ContDiff ℝ ∞ (u ∘ (extChartAt 𝓘(ℝ, E2) x).symm) := by
    have h := hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) x)
    rw [hX] at h
    exact contDiffOn_univ.1 (contMDiffOn_iff_contDiffOn.1 h)
  have hs : ∀ i : Fin 2, ContDiff ℝ ∞ fun r : ℝ => EuclideanSpace.single i r := fun i => by
    have : (fun r : ℝ => EuclideanSpace.single i r) = fun r => r • EuclideanSpace.single i 1 := by
      funext r; ext j; simp [PiLp.single_apply]
    rw [this]; exact contDiff_id.smul contDiff_const
  have hp : ContDiff ℝ ∞ (X.place x 1) := by
    unfold NodalSurface.place
    have h01 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (EuclideanSpace.single (0 : Fin 2) p.1 : E2) +
        EuclideanSpace.single (1 : Fin 2) (p.2 - 1 / 2) :=
      ((hs 0).comp contDiff_fst).add ((hs 1).comp (contDiff_snd.sub contDiff_const))
    exact contDiff_const.add (h01.const_smul (1 : ℝ))
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ℓ (extChartAt 𝓘(ℝ, E) (u x) (u ((extChartAt 𝓘(ℝ, E2) x).symm (X.place x 1 p)))) := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    exact ℓ.contDiff.comp (hc.comp hp)
  exact nodeSec_memH_cutoff hg k 0

end Hloc

/-! ## 3. Smoothness on the sphere through the charts `χ`, `σ` -/

section Charts

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma nodeSec_pt2_mem_chi_source : pt 2 ∈ nodeU_chart.source := pt2_mem_holChart_neg_source

/-- Smoothness at `y ≠ -e₂` from a local formula `f = g ∘ χ`. -/
theorem nodeSec_contMDiffAt_chi {f : S2 → F} {y : S2} (hy : y ≠ -pt 2) {g : ℂ → F}
    (hg : ContDiffAt ℝ ∞ g (nodeU_chart y)) (he : f =ᶠ[𝓝 y] g ∘ nodeU_chart) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f y :=
  (hg.contMDiffAt.comp y (contMDiffAt_holChart (-1) (by norm_num)
    ((nodeSa_mem_chi_source_iff y).2 hy))).congr_of_eventuallyEq he

/-- Smoothness at `y ≠ e₂` from a local formula `f = g ∘ σ`. -/
theorem nodeSec_contMDiffAt_sig {f : S2 → F} {y : S2} (hy : y ≠ pt 2) {g : ℂ → F}
    (hg : ContDiffAt ℝ ∞ g (sig y)) (he : f =ᶠ[𝓝 y] g ∘ sig) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f y :=
  (hg.contMDiffAt.comp y (contMDiffAt_holChart 1 (by norm_num)
    ((mem_sig_source_iff y).2 hy))).congr_of_eventuallyEq he

/-- **A map of `S²` which is smooth in both charts `χ` and `σ` is smooth.** -/
theorem nodeSec_contMDiff_of_charts {f : S2 → F} (h1 : ContDiff ℝ ∞ (f ∘ nodeU_chart.symm))
    (h2 : ContDiff ℝ ∞ (f ∘ sig.symm)) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f := by
  intro y
  by_cases hy : y = pt 2
  · subst hy
    refine nodeSec_contMDiffAt_chi nodeSa_pt2_ne_neg h1.contDiffAt ?_
    filter_upwards [nodeU_chart.open_source.mem_nhds nodeSec_pt2_mem_chi_source] with y' hy'
    simp only [Function.comp_apply, nodeU_chart.left_inv hy']
  · refine nodeSec_contMDiffAt_sig hy h2.contDiffAt ?_
    filter_upwards [sig.open_source.mem_nhds ((mem_sig_source_iff _).2 hy)] with y' hy'
    simp only [Function.comp_apply, sig.left_inv hy']

/-- A smooth map of `S²` is smooth in the chart `σ_s`. -/
theorem nodeSec_contDiff_chart {f : S2 → F} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f) (s : ℝ)
    (hs : s ^ 2 = 1) : ContDiff ℝ ∞ (f ∘ (holChart s hs).symm) :=
  contMDiff_iff_contDiff.1 (hf.comp (contMDiff_holChart_symm s hs))

end Charts

/-! ## 4. The class `(k, δ)` at the nodal points of `twoSpheres` -/

section ClassNear

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The radial cut-off `w ↦ χ(-log|w| / 2π)` in the coordinate `w = e^{-2π(s+it)}`, `1` at `0`. -/
def nodeSec_rho (w : ℂ) : ℝ :=
  if w = 0 then 1 else Real.smoothTransition (-Real.log ‖w‖ / (2 * Real.pi))

lemma nodeSec_rho_expPolar (p : ℝ × ℝ) : nodeSec_rho (expPolar p) = Real.smoothTransition p.1 := by
  have h0 : expPolar p ≠ 0 := by
    intro h
    have := norm_expPolar p
    rw [h, norm_zero] at this
    exact (Real.exp_pos _).ne this
  rw [nodeSec_rho, if_neg h0, norm_expPolar, Real.log_exp]
  congr 1
  field_simp

lemma nodeSec_contDiff_rho : ContDiff ℝ ∞ nodeSec_rho := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
    have hb : Metric.ball (0 : ℂ) (Real.exp (-2 * Real.pi)) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds _ (Real.exp_pos _)
    filter_upwards [hb] with w hw'
    rw [mem_ball_zero_iff] at hw'
    unfold nodeSec_rho
    split_ifs with h
    · rfl
    · have hpos : 0 < ‖w‖ := norm_pos_iff.2 h
      have hlog : Real.log ‖w‖ < -2 * Real.pi := by
        rw [Real.log_lt_iff_lt_exp hpos]; exact hw'
      refine Real.smoothTransition.one_of_one_le ?_
      rw [le_div_iff₀ (by positivity)]
      linarith
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) w := contDiffAt_norm ℝ hw
    have hl : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) w :=
      (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hw)).comp w hn
    have hs : ContDiffAt ℝ ∞ (fun w : ℂ =>
        Real.smoothTransition (-Real.log ‖w‖ / (2 * Real.pi))) w :=
      Real.smoothTransition.contDiff.contDiffAt.comp w (hl.neg.div_const _)
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
    simp [nodeSec_rho, hw']

lemma nodeSec_rho_zero_of_gt {w : ℂ} (hw : 1 < ‖w‖) : nodeSec_rho w = 0 := by
  have h0 : w ≠ 0 := by rintro rfl; norm_num at hw
  rw [nodeSec_rho, if_neg h0]
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := Real.log_pos hw
  have hpi := Real.pi_pos
  rw [div_nonpos_iff]
  right
  constructor <;> linarith

/-- The neck profile `H(w) = ρ(w) ℓ(f(w) - f(0))` of a function smooth at `w = 0`. -/
def nodeSec_neckH (f : ℂ → E) (ℓ : E →L[ℝ] ℝ) (w : ℂ) : ℝ := nodeSec_rho w * ℓ (f w - f 0)

lemma nodeSec_neckCls {f : ℂ → E} (hf : ContDiff ℝ ∞ f) (ℓ : E →L[ℝ] ℝ) :
    NeckCls 1 (nodeSec_neckH f ℓ) where
  smooth := nodeSec_contDiff_rho.mul (ℓ.contDiff.comp (hf.sub contDiff_const))
  zero := by simp [nodeSec_neckH]
  vanish w hw := by simp [nodeSec_neckH, nodeSec_rho_zero_of_gt hw]

/-- The core of the nodal estimate: for `f` smooth on `ℂ` and `δ < 2π`,
`χ(s) ℓ(f(e^{-2π(s+it)}) - f(0)) ∈ H^{k,δ}(ℝ × S¹)`. -/
theorem nodeSec_memH_neck {f : ℂ → E} (hf : ContDiff ℝ ∞ f) (ℓ : E →L[ℝ] ℝ) (k : ℕ) {δ : ℝ}
    (hδ : δ < 2 * Real.pi) :
    MemH k δ fun p => Real.smoothTransition p.1 * ℓ (f (expPolar p) - f 0) := by
  have h := ((nodeSec_neckCls hf ℓ).smoothW hδ).memH k
  convert h using 1
  funext p
  simp only [Function.comp_apply, nodeSec_neckH, ePol, add_zero]
  rw [nodeSec_rho_expPolar]

lemma nodeSec_holChartInl_symm (w : ℂ) :
    holChartInl.symm w = (Sum.inl (nodeU_chart.symm w) : S22) := by
  rw [holChartInl, OpenPartialHomeomorph.lift_openEmbedding_symm]
  rfl

lemma nodeSec_holChartInr_symm (w : ℂ) :
    holChartInr.symm w = (Sum.inr (nodeU_chart.symm w) : S22) := by
  rw [holChartInr, OpenPartialHomeomorph.lift_openEmbedding_symm]
  rfl

lemma nodeSec_holChartInl_target : holChartInl.target = univ := rfl
lemma nodeSec_holChartInr_target : holChartInr.target = univ := rfl

/-- **Class `(k, δ)` at the nodal point of the first sphere**: if `u = q + f ∘ χ` on the first
sphere with `f` smooth on `ℂ`, then `u` is of class `(k, δ)` at `inl e₂` for `δ < 2π`. -/
theorem nodeSec_isClassNear_inl {u : twoSpheres.S → E} {f : ℂ → E} (hf : ContDiff ℝ ∞ f)
    (q : E) (hu : ∀ w, u (Sum.inl (nodeU_chart.symm w)) = q + f w) (k : ℕ) {δ : ℝ}
    (hδ : δ < 2 * Real.pi) : twoSpheres.IsClassNear (E := E) k δ u (Sum.inl (pt 2)) := by
  refine ⟨holChartInl, isHolChart_inl, 0, fun _ _ => ⟨?_, ?_⟩, fun ℓ => ?_⟩
  · rw [nodeSec_holChartInl_target]; trivial
  · rw [extChartAt_model_space_eq_id]; trivial
  have h := nodeSec_memH_neck hf ℓ k hδ
  convert h using 1
  funext p
  have hx : u (Sum.inl (pt 2)) = q + f 0 := by rw [← hu 0, nodeSa_chi_symm_zero]
  have hp : twoSpheres.polar holChartInl p = (Sum.inl (nodeU_chart.symm (expPolar p)) : S22) :=
    (twoSpheres.polar_eq _ p).trans (nodeSec_holChartInl_symm _)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, sub_zero]
  rw [hp, hu, hx]
  congr 2
  abel

/-- **Class `(k, δ)` at the nodal point of the second sphere.** -/
theorem nodeSec_isClassNear_inr {u : twoSpheres.S → E} {f : ℂ → E} (hf : ContDiff ℝ ∞ f)
    (q : E) (hu : ∀ w, u (Sum.inr (nodeU_chart.symm w)) = q + f w) (k : ℕ) {δ : ℝ}
    (hδ : δ < 2 * Real.pi) : twoSpheres.IsClassNear (E := E) k δ u (Sum.inr (pt 2)) := by
  refine ⟨holChartInr, isHolChart_inr, 0, fun _ _ => ⟨?_, ?_⟩, fun ℓ => ?_⟩
  · rw [nodeSec_holChartInr_target]; trivial
  · rw [extChartAt_model_space_eq_id]; trivial
  have h := nodeSec_memH_neck hf ℓ k hδ
  convert h using 1
  funext p
  have hx : u (Sum.inr (pt 2)) = q + f 0 := by rw [← hu 0, nodeSa_chi_symm_zero]
  have hp : twoSpheres.polar holChartInr p = (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) :=
    (twoSpheres.polar_eq _ p).trans (nodeSec_holChartInr_symm _)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, sub_zero]
  rw [hp, hu, hx]
  congr 2
  abel

end ClassNear

end GWMemoir

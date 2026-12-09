import GWMemoir.Torus4NodeFillZerosNeck

/-!
# Zeros of the filled section on `S_a`: the glued map in the chart `χ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, p. 13), (4.4)–(4.6) (pp. 103–104) and Theorem 1.11 (p. 8).

On `S_a = S²` the glued section is `G_a = b · η(σ_x⁻¹ ·) + (1 - b) · η(σ_y⁻¹(c / ·))` in the chart
`χ` (`nodeSec_G_chi`), and the glued map is `u_a = q + G_a ∘ M_a⁻¹` (`nodeSec_u`).

* `t4fz_CR_of_one`, `t4fz_chart_holo_inl`, `t4fz_chart_holo_inr`, `t4fz_holo_comp_cdiv`,
  `t4fz_CR_cyl`: transport of the Cauchy–Riemann equation `dg(i v) = J₀ dg(v)` along the charts,
  `w ↦ c / w` and `(s, t) ↦ e^{-2π(s + 1 + it)}`.
* **`t4fz_glued_const`**: if `η` is `J₀`-holomorphic near the two nodal points out to
  `s < R/2 - 3/2`, and `⊕_a η` on `(1, R - 1) × (0, 1)`, with `R ≥ 8`, then `u_a` is constant
  (Liouville for the `C¹` map `g = G_a ∘ χ⁻¹`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist βa S1)

section Chart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A real-linear `D : ℂ → E` with `D u + J₀ D(i u) = 0` for one `u ≠ 0` is complex-linear for
`J₀`: `D(i v) = J₀ D v` for every `v`. -/
lemma t4fz_CR_of_one {J₀ : E →L[ℝ] E} (hJ : ∀ e, J₀ (J₀ e) = -e) (D : ℂ →L[ℝ] E) {u : ℂ}
    (hu : u ≠ 0) (h : D u + J₀ (D (Complex.I * u)) = 0) (v : ℂ) :
    D (Complex.I * v) = J₀ (D v) := by
  obtain ⟨α, β, rfl⟩ : ∃ α β : ℝ, v = α • u + β • (Complex.I * u) := by
    refine ⟨(v / u).re, (v / u).im, ?_⟩
    have e : (((v / u).re : ℂ) + (v / u).im * Complex.I) * u = v := by
      rw [Complex.re_add_im, div_mul_cancel₀ v hu]
    simp only [Complex.real_smul]
    linear_combination -e
  have e : Complex.I * (α • u + β • (Complex.I * u)) = α • (Complex.I * u) - β • u := by
    simp only [Complex.real_smul]
    linear_combination ((β : ℂ) * u) * Complex.I_sq
  have hDu : D u = -J₀ (D (Complex.I * u)) := eq_neg_of_add_eq_zero_left h
  rw [e, map_sub, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    hDu, map_neg, hJ, neg_neg, smul_neg, sub_neg_eq_add]

/-- `w ↦ η(σ_x⁻¹ χ⁻¹(w))` is `J₀`-holomorphic where `η` is. -/
lemma t4fz_chart_holo_inl {η : twoSpheres.S → E} {J₀ : E →L[ℝ] E} {u : ℂ}
    (hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inl (nodeU_chart.symm u)))
    (hh : ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inl (nodeU_chart.symm u))
      (twoSpheres.j.J (Sum.inl (nodeU_chart.symm u)) w) =
        J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inl (nodeU_chart.symm u)) w)) :
    DifferentiableAt ℝ (fun u => η (Sum.inl (nodeU_chart.symm u))) u ∧ ∀ v,
      fderiv ℝ (fun u => η (Sum.inl (nodeU_chart.symm u))) u (Complex.I * v) =
        J₀ (fderiv ℝ (fun u => η (Sum.inl (nodeU_chart.symm u))) u v) := by
  have hι : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => (Sum.inl (nodeU_chart.symm z) : S22)) u :=
    ((ContMDiff.inl (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (n := ∞)).mdifferentiable
      (by simp) _).comp u (mdifferentiable_holChart_symm (-1) (by norm_num) u)
  have hm := hmd.comp u hι
  have hmf : ∀ v, fderiv ℝ (fun u => η (Sum.inl (nodeU_chart.symm u))) u v =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inl (nodeU_chart.symm u)) (DtauS (-1) (by norm_num) u v) := by
    intro v
    have h := mfderiv_comp u hmd hι
    rw [mfderiv_inl_holChart_symm, mfderiv_eq_fderiv] at h
    exact congrArg (fun T => T v) h
  refine ⟨mdifferentiableAt_iff_differentiableAt.1 hm, fun v => ?_⟩
  rw [hmf, hmf, DtauS_I]
  exact hh _

/-- `w ↦ η(σ_y⁻¹ χ⁻¹(w))` is `J₀`-holomorphic where `η` is. -/
lemma t4fz_chart_holo_inr {η : twoSpheres.S → E} {J₀ : E →L[ℝ] E} {u : ℂ}
    (hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inr (nodeU_chart.symm u)))
    (hh : ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inr (nodeU_chart.symm u))
      (twoSpheres.j.J (Sum.inr (nodeU_chart.symm u)) w) =
        J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inr (nodeU_chart.symm u)) w)) :
    DifferentiableAt ℝ (fun u => η (Sum.inr (nodeU_chart.symm u))) u ∧ ∀ v,
      fderiv ℝ (fun u => η (Sum.inr (nodeU_chart.symm u))) u (Complex.I * v) =
        J₀ (fderiv ℝ (fun u => η (Sum.inr (nodeU_chart.symm u))) u v) := by
  have hι : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => (Sum.inr (nodeU_chart.symm z) : S22)) u :=
    ((ContMDiff.inr (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (n := ∞)).mdifferentiable
      (by simp) _).comp u (mdifferentiable_holChart_symm (-1) (by norm_num) u)
  have hm := hmd.comp u hι
  have hmf : ∀ v, fderiv ℝ (fun u => η (Sum.inr (nodeU_chart.symm u))) u v =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inr (nodeU_chart.symm u)) (DtauS (-1) (by norm_num) u v) := by
    intro v
    have h := mfderiv_comp u hmd hι
    rw [mfderiv_inr_holChart_symm, mfderiv_eq_fderiv] at h
    exact congrArg (fun T => T v) h
  refine ⟨mdifferentiableAt_iff_differentiableAt.1 hm, fun v => ?_⟩
  rw [hmf, hmf, DtauS_I]
  exact hh _

/-- Precomposition with the holomorphic `w ↦ c / w` keeps `J₀`-holomorphy. -/
lemma t4fz_holo_comp_cdiv {f : ℂ → E} {J₀ : E →L[ℝ] E} {c w : ℂ} (hw : w ≠ 0)
    (hf : DifferentiableAt ℝ f (c / w))
    (hCR : ∀ v, fderiv ℝ f (c / w) (Complex.I * v) = J₀ (fderiv ℝ f (c / w) v)) :
    DifferentiableAt ℝ (fun w => f (c / w)) w ∧ ∀ v,
      fderiv ℝ (fun w => f (c / w)) w (Complex.I * v) =
        J₀ (fderiv ℝ (fun w => f (c / w)) w v) := by
  have e : (fun y : ℂ => c / y) = fun y => c * y⁻¹ := funext fun y => div_eq_mul_inv c y
  have hm : HasFDerivAt (fun y : ℂ => c / y)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (c * -(w ^ 2)⁻¹)).restrictScalars ℝ) w := by
    rw [e]
    exact ((hasDerivAt_inv hw).const_mul c).hasFDerivAt.restrictScalars ℝ
  have hc := hf.hasFDerivAt.comp w hm
  refine ⟨hc.differentiableAt, fun v => ?_⟩
  rw [show (fun w => f (c / w)) = f ∘ (fun y => c / y) from rfl, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
  rw [mul_assoc, hCR]

lemma t4fz_expPolar_div (p p' : ℝ × ℝ) :
    expPolar p / expPolar p' = expPolar (p.1 - p'.1, p.2 - p'.2) := by
  rw [expPolar, expPolar, expPolar, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- **The Cauchy–Riemann equation on the cylinder gives it in the chart**: if
`g(e^{-2π(s + 1 + it)}) = F(s, t)` near `x` and `∂_s F + J₀ ∂_t F = 0` at `x`, then `g` is
`J₀`-holomorphic at `e^{-2π(x₁ + 1 + i x₂)}`. -/
lemma t4fz_CR_cyl {J₀ : E →L[ℝ] E} (hJ : ∀ e, J₀ (J₀ e) = -e) {g : ℂ → E} {F : ℝ × ℝ → E}
    {x : ℝ × ℝ} (hg : DifferentiableAt ℝ g (expPolar (x.1 + 1, x.2)))
    (hgF : ∀ᶠ y in 𝓝 x, g (expPolar (y.1 + 1, y.2)) = F y) {Vs Vt : E}
    (hF : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Vs +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Vt) x) (hV : Vs + J₀ Vt = 0) (v : ℂ) :
    fderiv ℝ g (expPolar (x.1 + 1, x.2)) (Complex.I * v) =
      J₀ (fderiv ℝ g (expPolar (x.1 + 1, x.2)) v) := by
  set p : ℝ × ℝ := (x.1 + 1, x.2)
  obtain ⟨L, hL, hLI⟩ := hasFDerivAt_expPolar p
  have hL10 : L (1, 0) = -2 * Real.pi * expPolar p := by
    rw [← hL.fderiv]; exact fderiv_expPolar_one_zero p
  have hT : HasFDerivAt (fun y : ℝ × ℝ => expPolar (y.1 + 1, y.2)) L x := by
    have hA : HasFDerivAt (fun y : ℝ × ℝ => y + (1, 0)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
      (hasFDerivAt_id x).add_const _
    have e1 : x + (1, 0) = p := Prod.ext rfl (add_zero _)
    rw [← e1] at hL
    have h := hL.comp x hA
    rw [ContinuousLinearMap.comp_id] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change expPolar (y.1 + 1, y.2) = expPolar (y + (1, 0))
    congr 1
    exact Prod.ext rfl (add_zero _).symm
  have hgT := hg.hasFDerivAt.comp x hT
  have hFT : HasFDerivAt F ((fderiv ℝ g (expPolar p)).comp L) x :=
    hgT.congr_of_eventuallyEq (hgF.mono fun y hy => hy.symm)
  have hu := hF.unique hFT
  have hs : Vs = fderiv ℝ g (expPolar p) (L (1, 0)) := by
    have := congrArg (fun T : ℝ × ℝ →L[ℝ] E => T (1, 0)) hu; simpa using this
  have ht : Vt = fderiv ℝ g (expPolar p) (Complex.I * L (1, 0)) := by
    have := congrArg (fun T : ℝ × ℝ →L[ℝ] E => T (0, 1)) hu
    rw [← hLI]; simpa using this
  have hu0 : L (1, 0) ≠ 0 := by
    rw [hL10]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      (expPolar_ne_zero p)
  exact t4fz_CR_of_one hJ _ hu0 (by rw [← hs, ← ht]; exact hV) v

/-- `⊕_a η` read in the chart `χ` of `S_a`: `g(e^{-2π(s + 1 + it)}) = ⊕_a η (s, t)` on
`[0, R] × ℝ`. -/
lemma t4fz_G_ep {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (η : twoSpheres.S → E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (glLength a)) (t : ℝ) :
    nodeSec_G β a η (nodeU_chart.symm (expPolar (s + 1, t))) =
      saQW_gv β (glLength a) (glTwist a) η (s, t) := by
  have h1 := nodeSec_glued_eq hβ ha0 ha 0 η (Sum.inr (⟨s, hs⟩, (t : S1)))
  rw [memoir_glued_neck_node, nodeSec_exp, saQW_glue_eq, nodeSa_Phi_cyl] at h1
  simp only [zero_add] at h1
  rw [h1, saU_ep]

/-- **A glued section whose pieces are `J₀`-holomorphic is constant.**  Let `g = G_a ∘ χ⁻¹`,
`G_a` the glued section on `S_a = S²`.  If `η` is `J₀`-holomorphic at `σ_x(s, t)` and at
`σ_y(s, t)` for `s < R/2 - 3/2`, and `⊕_a η` is on `(1, R - 1) × (0, 1)`, with `R ≥ 8`, then
`g` is `C¹` (`H³ ⊂ C¹`), `J₀`-holomorphic on `{Im w ≠ 0}`, hence on `ℂ`, and bounded, so constant
(Liouville); the glued map `u_a = q + G_a ∘ M_a⁻¹` is constant. -/
theorem t4fz_glued_const {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hR : 8 ≤ glLength a) {q : E} {η : twoSpheres.S → E} {k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    (hsob : SobInvSec k δ η) (hfc : Continuous (nodeSec_u β a q η)) {J₀ : E →L[ℝ] E}
    (hJ : ∀ e, J₀ (J₀ e) = -e)
    (hl : ∀ p : ℝ × ℝ, p.1 < glLength a / 2 - 3 / 2 →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inl (nodeU_chart.symm (expPolar p))) ∧ ∀ w,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inl (nodeU_chart.symm (expPolar p)))
          (twoSpheres.j.J (Sum.inl (nodeU_chart.symm (expPolar p))) w) =
        J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inl (nodeU_chart.symm (expPolar p))) w))
    (hr : ∀ p : ℝ × ℝ, p.1 < glLength a / 2 - 3 / 2 →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inr (nodeU_chart.symm (expPolar p))) ∧ ∀ w,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inr (nodeU_chart.symm (expPolar p)))
          (twoSpheres.j.J (Sum.inr (nodeU_chart.symm (expPolar p))) w) =
        J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inr (nodeU_chart.symm (expPolar p))) w))
    (hcyl : ∀ x ∈ t4fzU (glLength a), ∃ Vs Vt : E,
      HasFDerivAt (saQW_gv β (glLength a) (glTwist a) η)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Vs +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Vt) x ∧ Vs + J₀ Vt = 0) :
    ∃ e : E, nodeSec_u β a q η = fun _ => e := by
  set c := nodeSa_c a
  set g : ℂ → E := fun w => nodeSec_G β a η (nodeU_chart.symm w) with hgdef
  have hpi := Real.pi_pos
  -- `g` is `C¹`
  have hsi := fun w => sobInv_G_chi hβ ha0 ha hsob w
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun w => (hsi w).1
  have hC : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.2 fun w =>
    areaH_contDiffAt_of_sobInvAt sobInv_Lℂ hk univ_mem hgc.continuousOn (hsi w)
  have hD : Differentiable ℝ g := hC.differentiable one_ne_zero
  have hDc : Continuous (fderiv ℝ g) := hC.continuous_fderiv one_ne_zero
  -- the three regions
  have hreg : ∀ w : ℂ, w.im ≠ 0 → ∀ v,
      fderiv ℝ g w (Complex.I * v) = J₀ (fderiv ℝ g w v) := by
    intro w hw v
    have hw0 : w ≠ 0 := fun h => hw (by rw [h, Complex.zero_im])
    obtain ⟨p, hp, -⟩ := exists_expPolar_eq hw0
    have hnw : ‖w‖ = Real.exp (-2 * Real.pi * p.1) := by rw [← hp, norm_expPolar]
    by_cases h1 : p.1 < (glLength a) / 2 - 3 / 2
    · -- near the first sphere: `g = η(σ_x⁻¹ χ⁻¹ ·)`
      have hev : g =ᶠ[𝓝 w] fun u => η (Sum.inl (nodeU_chart.symm u)) := by
        have hlt : Real.exp (-Real.pi * (glLength a)) < ‖w‖ := by
          rw [hnw]; exact Real.exp_lt_exp.2 (by nlinarith)
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with u hu
        have hu0 : u ≠ 0 := fun h => by
          rw [h, norm_zero] at hu; exact absurd hu (not_lt.2 (Real.exp_pos _).le)
        simp only [hgdef, nodeSec_G_chi, if_neg hu0, nodeSec_b_eq_one hβ hu0 hu.le, one_smul,
          sub_self, zero_smul, add_zero]
      obtain ⟨hm, hh⟩ := hl p h1
      rw [hp] at hm hh
      rw [hev.fderiv_eq]
      exact (t4fz_chart_holo_inl hm hh).2 v
    by_cases h2 : p.1 < (glLength a)
    · -- on the neck: `g(e^{-2π(s + 1 + it)}) = ⊕_a η (s, t)`
      set n : ℤ := ⌊p.2⌋
      set x : ℝ × ℝ := (p.1 - 1, p.2 - n)
      have hx1 : (x.1 + 1, x.2) = (p.1, p.2 - n) := by simp [x]
      have hwx : expPolar (x.1 + 1, x.2) = w := by
        rw [hx1, ← hp]
        have := expPolar_add_int p.1 (p.2 - n) n
        rw [sub_add_cancel] at this
        exact this.symm
      have ht0 : 0 ≤ x.2 := sub_nonneg.2 (Int.floor_le p.2)
      have ht1 : x.2 < 1 := by have := Int.lt_floor_add_one p.2; simp only [x]; linarith
      have ht0' : 0 < x.2 := by
        refine lt_of_le_of_ne ht0 fun h => hw ?_
        have e : expPolar (x.1 + 1, 0) = ((Real.exp (-2 * Real.pi * (x.1 + 1)) : ℝ) : ℂ) := by
          rw [expPolar, Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [← hwx, ← h, e, Complex.ofReal_im]
      have hxU : x ∈ t4fzU (glLength a) :=
        ⟨⟨by simp only [x]; linarith, by simp only [x]; linarith⟩, ht0', ht1⟩
      obtain ⟨Vs, Vt, hF, hV⟩ := hcyl x hxU
      have hgF : ∀ᶠ y in 𝓝 x, g (expPolar (y.1 + 1, y.2)) =
          saQW_gv β (glLength a) (glTwist a) η y := by
        have hO : IsOpen {y : ℝ × ℝ | y.1 ∈ Ioo (0 : ℝ) (glLength a)} :=
          isOpen_Ioo.preimage continuous_fst
        filter_upwards [hO.mem_nhds (show x.1 ∈ Ioo (0 : ℝ) (glLength a) from
          ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩)] with y hy
        exact t4fz_G_ep hβ ha0 ha η ⟨hy.1.le, hy.2.le⟩ y.2
      have := t4fz_CR_cyl hJ (hD _) hgF hF hV v
      rwa [hwx] at this
    · -- near the second sphere: `g = η(σ_y⁻¹ χ⁻¹(c / ·))`
      have h3 : (glLength a) / 2 + 7 / 2 < p.1 := by linarith
      have hev : g =ᶠ[𝓝 w] fun u => η (Sum.inr (nodeU_chart.symm (c / u))) := by
        have hlt : ‖w‖ < Real.exp (-2 * Real.pi * ((glLength a) / 2 + 2)) := by
          rw [hnw]; exact Real.exp_lt_exp.2 (by nlinarith)
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt,
          isOpen_ne.mem_nhds hw0] with u hu hu0
        simp only [hgdef, nodeSec_G_chi, if_neg (show u ≠ 0 from hu0),
          nodeSec_b_eq_zero hβ (le_of_lt hu), zero_smul, zero_add, sub_zero, one_smul]
        rfl
      have hc : c = expPolar ((glLength a) + 2, glTwist a) := by
        simp only [c, nodeSa_c, saU_ep]
        congr 2
        ring
      set p' : ℝ × ℝ := ((glLength a) + 2 - p.1, glTwist a - p.2)
      have hcw : c / w = expPolar p' := by rw [hc, ← hp, t4fz_expPolar_div]
      obtain ⟨hm, hh⟩ := hr p' (by simp only [p']; linarith)
      rw [← hcw] at hm hh
      rw [hev.fderiv_eq]
      have hh2 := t4fz_chart_holo_inr hm hh
      exact (t4fz_holo_comp_cdiv (f := fun u => η (Sum.inr (nodeU_chart.symm u))) hw0
        hh2.1 hh2.2).2 v
  -- the Cauchy–Riemann equation everywhere, by density of `{Im w ≠ 0}`
  have hCR : ∀ w v, fderiv ℝ g w (Complex.I * v) = J₀ (fderiv ℝ g w v) := by
    intro w v
    by_cases hw : w.im ≠ 0
    · exact hreg w hw v
    rw [not_not] at hw
    set wn : ℕ → ℂ := fun n => w + Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hT : Tendsto wn atTop (𝓝 w) := by
      have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Complex.ofReal_zero] at this
        exact this
      have := tendsto_const_nhds (x := w) |>.add (h0.const_mul Complex.I)
      rw [mul_zero, add_zero] at this
      exact this
    have hne : ∀ n, (wn n).im ≠ 0 := fun n => by
      simp only [wn, Complex.add_im, hw, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_add, mul_zero]
      positivity
    have hA : Tendsto (fun n => fderiv ℝ g (wn n) (Complex.I * v)) atTop
        (𝓝 (fderiv ℝ g w (Complex.I * v))) :=
      ((hDc.clm_apply continuous_const).tendsto w).comp hT
    have hB : Tendsto (fun n => fderiv ℝ g (wn n) (Complex.I * v)) atTop
        (𝓝 (J₀ (fderiv ℝ g w v))) := by
      have := ((J₀.continuous.comp (hDc.clm_apply (continuous_const (y := v)))).tendsto w).comp hT
      refine this.congr fun n => ?_
      exact (hreg _ (hne n) v).symm
    exact tendsto_nhds_unique hA hB
  -- `g` is bounded
  have hGu : ∀ y, nodeSec_G β a η y = nodeSec_u β a q η (nodeSa_mob c y) - q := fun y => by
    rw [nodeSec_u, nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha),
      add_sub_cancel_left]
  have hb : Bornology.IsBounded (range g) := by
    refine (((isCompact_range hfc).image (continuous_sub_right q)).isBounded).subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (hGu _).symm⟩
  have hconst := const_of_CR hD J₀ hJ hCR hb
  -- `G` is constant
  have hG : ∀ y, nodeSec_G β a η y = g 0 := by
    intro y
    by_cases hy : y = -pt 2
    · -- the limit at `-e₂`
      subst hy
      have hG0 : nodeSec_G β a η (-pt 2) = η (Sum.inl (-pt 2)) := by
        simp [nodeSec_G]
      rw [hG0]
      have hcont : ContinuousAt (fun ζ => η (Sum.inl (sig.symm ζ) : S22)) 0 :=
        (hsob.1.comp continuous_inl).continuousAt.comp
          (mdifferentiable_holChart_symm 1 (by norm_num) 0).continuousAt
      have h1 : Tendsto (fun ζ => η (Sum.inl (sig.symm ζ) : S22)) (𝓝[≠] 0)
          (𝓝 (η (Sum.inl (-pt 2)))) := by
        rw [← nodeSa_sig_symm_zero]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun ζ => η (Sum.inl (sig.symm ζ) : S22)) (𝓝[≠] 0) (𝓝 (g 0)) := by
        have hr0 : (0 : ℝ) < Real.exp (Real.pi * (glLength a)) := Real.exp_pos _
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr0)] with ζ hζ hζr
        have hζ0 : ζ ≠ 0 := hζ
        rw [mem_ball_zero_iff] at hζr
        have hn : Real.exp (-Real.pi * (glLength a)) ≤ ‖ζ⁻¹‖ := by
          rw [norm_inv, neg_mul, Real.exp_neg]
          exact inv_anti₀ (norm_pos_iff.2 hζ0) hζr.le
        have hi0 : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
        rw [← hconst ζ⁻¹]
        simp only [hgdef, nodeSec_G_chi, if_neg hi0, nodeSec_b_eq_one hβ hi0 hn, one_smul,
          sub_self, zero_smul, add_zero, nodeSa_chi_symm_inv hζ0]
      exact tendsto_nhds_unique h1 h2
    · rw [← nodeSa_chi_symm_chi hy]
      exact hconst _
  exact ⟨q + g 0, funext fun y => by rw [nodeSec_u, hG]⟩

end Chart

end GWMemoir

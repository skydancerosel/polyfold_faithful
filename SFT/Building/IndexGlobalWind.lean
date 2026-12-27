import SFT.Building.IndexGlobalSard

/-!
# Functions with one zero and one pole

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. Second step in the construction of a frame over a punctured surface.

* `exists_unit`: a function which is smooth and `≠ 0` near a point is, near this point, equal to a function which is smooth and `≠ 0` everywhere, and `1` off a given neighbourhood.
* `HasZero`, `HasPole`: `g = φ u`, `g = u / φ` near a point, with a holomorphic coordinate `φ` and `u` smooth, `u ≠ 0`.
* `Joined a b`: there is a function, smooth and `≠ 0` off `a`, `b`, with a zero at `a` and a pole at `b`. `joined_local`: for two points in one disc, by `(w - α)/(w - β)`.
* **`exists_phase`**: for `a ≠ x` in the same component and a finite set `T` there is a function, smooth and `≠ 0` off `a`, `x`, equal to a coordinate near `a` and to `1` near the points of `T`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Global

variable {X : NodedSurface}

/-- Smooth near `y`. -/
def Sm (g : X.S → ℂ) (y : X.S) : Prop := ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ g y

lemma Sm.mul {g h : X.S → ℂ} {y : X.S} (hg : Sm g y) (hh : Sm h y) : Sm (fun z => g z * h z) y :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.contMDiffAt.comp y (ContMDiffAt.prodMk_space hg hh)

lemma Sm.comp {g : X.S → ℂ} {y : X.S} (hg : Sm g y) {q : ℂ → ℂ} (hq : ContDiffAt ℝ ∞ q (g y)) : Sm (fun z => q (g z)) y := hq.contMDiffAt.comp y hg

lemma Sm.inv {g : X.S → ℂ} {y : X.S} (hg : Sm g y) (h0 : g y ≠ 0) : Sm (fun z => (g z)⁻¹) y := hg.comp ((contDiffAt_inv ℂ h0).restrict_scalars ℝ)

lemma sm_const (c : ℂ) (y : X.S) : Sm (fun _ => c) y := contMDiffAt_const

lemma Sm.congr {g h : X.S → ℂ} {y : X.S} (hg : Sm g y) (e : h =ᶠ[𝓝 y] g) : Sm h y := ContMDiffAt.congr_of_eventuallyEq hg e

/-- **Extension of a non-vanishing function by `1`.** -/
theorem exists_unit {h : X.S → ℂ} {t : X.S} (hh : ∀ᶠ y in 𝓝 t, Sm h y) (h0 : h t ≠ 0) {O : Set X.S} (hO : O ∈ 𝓝 t) :
    ∃ m : X.S → ℂ, (∀ y, Sm m y) ∧ (∀ y, m y ≠ 0) ∧ m =ᶠ[𝓝 t] h ∧ ∀ y ∉ O, m =ᶠ[𝓝 y] fun _ => 1 := by
  have hc := hh.self_of_nhds.continuousAt
  have h1 : ∀ᶠ y in 𝓝 t, h y / h t ∈ Complex.slitPlane := by
    have h2 : ContinuousAt (fun y => h y / h t) t := hc.div_const _
    exact h2.eventually (Complex.isOpen_slitPlane.mem_nhds (by beta_reduce; rw [div_self h0]; exact Complex.one_mem_slitPlane))
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) t).mem_iff.1 (inter_mem hO (hh.and h1))
  let m : X.S → ℂ := fun y => Complex.exp (((f y : ℝ) : ℂ) * (Complex.log (h t) + Complex.log (h y / h t)))
  have hf1 : ∀ y ∉ tsupport f, m =ᶠ[𝓝 y] fun _ => 1 := fun y hy => by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with z hz
    simp only [m]
    rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  refine ⟨m, fun y => ?_, fun y => Complex.exp_ne_zero _, ?_, fun y hy => hf1 y fun h => hy (hf h).1⟩
  · by_cases hy : y ∈ tsupport f
    · obtain ⟨-, h2, h3⟩ := hf hy
      have a1 : Sm (fun z => ((f z : ℝ) : ℂ)) y := (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt).comp y (f.contMDiff y)
      have a2 : Sm (fun z => h z / h t) y := by simpa only [div_eq_mul_inv] using! h2.mul (sm_const (h t)⁻¹ y)
      have a3 : Sm (fun z => Complex.log (h z / h t)) y := a2.comp ((Complex.contDiffAt_log h3).restrict_scalars ℝ)
      have a4 : Sm (fun z => Complex.log (h t) + Complex.log (h z / h t)) y := ContMDiffAt.add (sm_const _ y) a3
      exact (a1.mul a4).comp ((Complex.contDiff_exp (𝕜 := ℂ)).contDiffAt.restrict_scalars ℝ)
    · exact (sm_const 1 y).congr (hf1 y hy)
  · filter_upwards [f.eventuallyEq_one, h1] with z hz hz1
    have h2 : h z / h t ≠ 0 := Complex.slitPlane_ne_zero hz1
    have h3 : f z = 1 := hz
    simp only [m]
    rw [h3, Complex.ofReal_one, one_mul, Complex.exp_add, Complex.exp_log h0, Complex.exp_log h2, mul_div_cancel₀ _ h0]

/-! ## 1. Zeros and poles -/

/-- `g = φ u` near `a`. -/
def HasZero (g : X.S → ℂ) (a : X.S) : Prop := ∃ φ, X.IsHolChart φ a ∧ ∃ u : X.S → ℂ, (∀ᶠ y in 𝓝 a, Sm u y) ∧ u a ≠ 0 ∧ ∀ᶠ y in 𝓝[≠] a, g y = φ y * u y

/-- `g = u / φ` near `a`. -/
def HasPole (g : X.S → ℂ) (a : X.S) : Prop := ∃ φ, X.IsHolChart φ a ∧ ∃ u : X.S → ℂ, (∀ᶠ y in 𝓝 a, Sm u y) ∧ u a ≠ 0 ∧ ∀ᶠ y in 𝓝[≠] a, g y = u y / φ y

/-- **The quotient of two coordinates** is smooth and does not vanish. -/
theorem exists_quot {φ φ' : OpenPartialHomeomorph X.S ℂ} {a : X.S} (hφ : X.IsHolChart φ a) (hφ' : X.IsHolChart φ' a) :
    ∃ u : X.S → ℂ, (∀ᶠ y in 𝓝 a, Sm u y) ∧ u a ≠ 0 ∧ ∀ᶠ y in 𝓝 a, φ y = φ' y * u y := by
  obtain ⟨h1, h2, h3⟩ := hφ.analytic_change hφ'
  set h : ℂ → ℂ := fun w => φ (φ'.symm w)
  obtain ⟨p, hp⟩ := h1
  have h4 : AnalyticAt ℂ (dslope h 0) 0 := ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hs : ∀ᶠ y in 𝓝 a, Sm φ' y ∧ y ∈ φ'.source := (φ'.open_source.eventually_mem hφ'.1).mono fun y hy => ⟨hφ'.smooth y hy, hy⟩
  have hc : Tendsto φ' (𝓝 a) (𝓝 0) := by have := (hs.self_of_nhds.1).continuousAt.tendsto; rwa [hφ'.2.1] at this
  refine ⟨fun y => dslope h 0 (φ' y), ?_, ?_, ?_⟩
  · filter_upwards [hs, hc.eventually h4.eventually_analyticAt] with y hy hy'
    exact hy.1.comp (hy'.contDiffAt.restrict_scalars ℝ)
  · beta_reduce; rw [hφ'.2.1, dslope_same]; exact h3
  · filter_upwards [hs] with y hy
    have h5 := sub_smul_dslope h 0 (φ' y)
    rw [show h 0 = 0 from h2, sub_zero, sub_zero, smul_eq_mul] at h5
    rw [h5]; change φ y = φ (φ'.symm (φ' y)); rw [φ'.left_inv hy.2]

/-- The coordinate `φ - φ(b)`. -/
theorem exists_translate {φ : OpenPartialHomeomorph X.S ℂ} {a b : X.S} (hφ : X.IsHolChart φ a) (hb : b ∈ φ.source) : ∃ ψ, X.IsHolChart ψ b ∧ ∀ y, ψ y = φ y - φ b := by
  let ψ := φ.trans (Homeomorph.addRight (-φ b)).toOpenPartialHomeomorph
  have hψ : ∀ y, ψ y = φ y - φ b := fun y => (sub_eq_add_neg _ _).symm
  refine ⟨ψ, ⟨by simpa [ψ] using hb, by rw [hψ, sub_self], fun y hy => ?_⟩, hψ⟩
  have hy' : y ∈ φ.source := by simpa [ψ] using hy
  obtain ⟨h1, h2⟩ := hφ.2.2 y hy'
  have e : (ψ : X.S → ℂ) = fun y => φ y - φ b := funext hψ
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y) := by
    rw [e]
    have := h1.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) (φ b) y)
    exact this.congr_mfderiv (sub_zero _)
  refine ⟨h3.mdifferentiableAt, fun v => ?_⟩
  rw [h3.mfderiv]; exact h2 v

/-- **`a` and `b` are joined** by a function with one zero and one pole. -/
def Joined (a b : X.S) : Prop := ∃ g : X.S → ℂ, (∀ y, y ≠ a → y ≠ b → Sm g y ∧ g y ≠ 0) ∧ HasZero g a ∧ HasPole g b

/-- The product. -/
theorem Joined.trans {a b x : X.S} (h : Joined a b) (h' : Joined b x) (hab : a ≠ b) (hbx : b ≠ x) (hax : a ≠ x) : Joined a x := by
  obtain ⟨g, g1, ⟨φ, hφ, u, u1, u2, u3⟩, ψ, hψ, v, v1, v2, v3⟩ := h
  obtain ⟨g', g1', ⟨φ', hφ', u', u1', u2', u3'⟩, ψ', hψ', v', v1', v2', v3'⟩ := h'
  obtain ⟨q, q1, q2, q3⟩ := exists_quot hφ' hψ
  classical
  let G : X.S → ℂ := update (fun y => g y * g' y) b (v b * q b * u' b)
  have hG : ∀ y ≠ b, G =ᶠ[𝓝 y] fun y => g y * g' y := fun y hy => by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz using update_of_ne hz _ _
  have hGb : G =ᶠ[𝓝 b] fun y => v y * q y * u' y := by
    have h1 : ∀ᶠ y in 𝓝[≠] b, G y = v y * q y * u' y := by
      filter_upwards [v3, u3', nhdsWithin_le_nhds q3, self_mem_nhdsWithin, nhdsWithin_le_nhds (ψ.open_source.eventually_mem hψ.1)] with y h1 h2 h3 h4 h5
      have h6 : ψ y ≠ 0 := fun h => h4 (ψ.injOn h5 hψ.1 (h.trans hψ.2.1.symm))
      change update _ _ _ y = _
      rw [update_of_ne h4, h1, h2, h3]
      field_simp
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with y hy
    by_cases hyb : y = b
    · rw [hyb]; exact update_self _ _ _
    · exact hy hyb
  refine ⟨G, fun y hya hyx => ?_, ⟨φ, hφ, fun y => u y * g' y, ?_, mul_ne_zero u2 (g1' a hab hax).2, ?_⟩, ψ', hψ', fun y => g y * v' y, ?_, mul_ne_zero (g1 x hax.symm hbx.symm).2 v2', ?_⟩
  · by_cases hyb : y = b
    · subst hyb
      refine ⟨((v1.self_of_nhds.mul q1.self_of_nhds).mul u1'.self_of_nhds).congr hGb, ?_⟩
      rw [hGb.self_of_nhds]; exact mul_ne_zero (mul_ne_zero v2 q2) u2'
    · have h1 := g1 y hya hyb; have h2 := g1' y hyb hyx
      refine ⟨(h1.1.mul h2.1).congr (hG y hyb), ?_⟩
      rw [(hG y hyb).self_of_nhds]; exact mul_ne_zero h1.2 h2.2
  · filter_upwards [u1, isOpen_ne.mem_nhds hab, isOpen_ne.mem_nhds hax] with y h1 h2 h3 using h1.mul (g1' y h2 h3).1
  · filter_upwards [u3, nhdsWithin_le_nhds (hG a hab)] with y h1 h2
    rw [h2, h1, mul_assoc]
  · filter_upwards [v1', isOpen_ne.mem_nhds hax.symm, isOpen_ne.mem_nhds hbx.symm] with y h1 h2 h3 using (g1 y h2 h3).1.mul h1
  · filter_upwards [v3', nhdsWithin_le_nhds (hG x hbx.symm)] with y h1 h2
    rw [h2, h1, mul_div_assoc]

/-- **The function `(w - α)/(w - β)`**, changed to `1` for `|w| ≥ 4r`. -/
theorem exists_flat {r : ℝ} (hr : 0 < r) {α β : ℂ} (hα : ‖α‖ < r) (hβ : ‖β‖ < r) : ∃ q : ℂ → ℂ, (∀ w, w ≠ α → w ≠ β → ContDiffAt ℝ ∞ q w ∧ q w ≠ 0) ∧
    (∀ w, ‖w‖ < 3 * r → q w = (w - α) / (w - β)) ∧ ∀ w, 4 * r ≤ ‖w‖ → q w = 1 := by
  let Q : ℂ → ℂ := fun w => (w - α) / (w - β)
  let c : ℂ → ℝ := fun w => Real.smoothTransition ((‖w‖ ^ 2 - (3 * r) ^ 2) / ((4 * r) ^ 2 - (3 * r) ^ 2))
  have hd : 0 < (4 * r) ^ 2 - (3 * r) ^ 2 := by nlinarith [mul_pos hr hr]
  have hc : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hc0 : ∀ w, ‖w‖ ≤ 3 * r → c w = 0 := fun w hw => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg w]) hd.le)
  have hc1 : ∀ w, 4 * r ≤ ‖w‖ → c w = 1 := fun w hw => Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by nlinarith [norm_nonneg w]))
  have hQ : ∀ w, w ≠ β → ContDiffAt ℝ ∞ Q w := fun w hw =>
    ((contDiffAt_id.sub contDiffAt_const).mul (((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 hw)) : ContDiffAt ℂ ∞ (fun w : ℂ => (w - β)⁻¹) w)).restrict_scalars ℝ
  have hQ0 : ∀ w, w ≠ α → w ≠ β → Q w ≠ 0 := fun w h1 h2 => div_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2)
  have hs : ∀ w, 3 * r ≤ ‖w‖ → Q w ∈ Complex.slitPlane := fun w hw => by
    have h1 : 2 * r < ‖w - β‖ := by have := norm_sub_norm_le w β; linarith
    have h2 : w - β ≠ 0 := norm_pos_iff.1 (by linarith)
    have h3 : Q w = 1 + (β - α) / (w - β) := by change (w - α) / (w - β) = _; field_simp; ring
    rw [h3]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 h2)]
    have := norm_sub_le β α
    linarith
  refine ⟨fun w => Q w * Complex.exp (-((c w : ℝ) : ℂ) * Complex.log (Q w)), fun w h1 h2 => ⟨?_, mul_ne_zero (hQ0 w h1 h2) (Complex.exp_ne_zero _)⟩, fun w hw => ?_, fun w hw => ?_⟩
  · by_cases hw : ‖w‖ < 3 * r
    · refine (hQ w h2).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with z hz
      rw [hc0 z hz.le, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
    · have a1 : ContDiffAt ℝ ∞ (fun w => -((c w : ℝ) : ℂ)) w := (Complex.ofRealCLM.contDiff.comp hc).neg.contDiffAt
      have a2 : ContDiffAt ℝ ∞ (fun w => Complex.log (Q w)) w := ((Complex.contDiffAt_log (hs w (not_lt.1 hw))).restrict_scalars ℝ).comp w (hQ w h2)
      exact (hQ w h2).mul (((Complex.contDiff_exp (𝕜 := ℂ)).contDiffAt.restrict_scalars ℝ).comp w (a1.mul a2))
  · beta_reduce; rw [hc0 w hw.le, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  · have h1 : Q w ≠ 0 := Complex.slitPlane_ne_zero (hs w (by linarith))
    beta_reduce; rw [hc1 w hw, Complex.ofReal_one, neg_one_mul, Complex.exp_neg, Complex.exp_log h1, mul_inv_cancel₀ h1]

/-- **Two points of a small disc are joined.** -/
theorem joined_local (p : X.S) : ∃ V : Set X.S, IsOpen V ∧ p ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, a ≠ b → Joined a b := by
  classical
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart p
  obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.1 φ.open_target 0 (by have := φ.map_source hφ.1; rwa [hφ.2.1] at this)
  obtain ⟨r, hr, hr4⟩ : ∃ r : ℝ, 0 < r ∧ 4 * r < R := ⟨R / 5, by positivity, by linarith⟩
  refine ⟨φ.source ∩ φ ⁻¹' ball 0 r, φ.isOpen_inter_preimage isOpen_ball, ⟨hφ.1, by rw [mem_preimage, hφ.2.1]; exact mem_ball_self hr⟩, fun a ha b hb hab => ?_⟩
  obtain ⟨q, q1, q2, q3⟩ := exists_flat hr (mem_ball_zero_iff.1 ha.2) (mem_ball_zero_iff.1 hb.2)
  let g : X.S → ℂ := fun y => if y ∈ φ.source then q (φ y) else 1
  have g1 : ∀ y ∈ φ.source, g =ᶠ[𝓝 y] fun z => q (φ z) := fun y hy => by
    filter_upwards [φ.open_source.mem_nhds hy] with z hz using if_pos hz
  have hinj : ∀ y ∈ φ.source, ∀ c ∈ φ.source, y ≠ c → φ y ≠ φ c := fun y hy c hc h h' => h (φ.injOn hy hc h')
  have near : ∀ c ∈ φ.source ∩ φ ⁻¹' ball 0 r, ∀ᶠ y in 𝓝 c, y ∈ φ.source ∧ g y = (φ y - φ a) / (φ y - φ b) := fun c hc => by
    have h1 := (φ.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := r))).mem_nhds hc
    filter_upwards [h1] with y hy
    exact ⟨hy.1, (if_pos hy.1).trans (q2 _ (by have := mem_ball_zero_iff.1 hy.2; linarith))⟩
  have sq : ∀ (c : ℂ) {y : X.S}, y ∈ φ.source → φ y ≠ c → Sm (fun z => (φ z - c)⁻¹) y := fun c y hy h => by
    have h1 : Sm (fun z => φ z - c) y := (show Sm φ y from hφ.smooth y hy).comp (contDiffAt_id.sub contDiffAt_const)
    exact h1.inv (sub_ne_zero.2 h)
  refine ⟨g, fun y hya hyb => ?_, ?_, ?_⟩
  · by_cases hy : y ∈ φ.source
    · obtain ⟨h1, h2⟩ := q1 (φ y) (hinj y hy a ha.1 hya) (hinj y hy b hb.1 hyb)
      refine ⟨((show Sm φ y from hφ.smooth y hy).comp h1).congr (g1 y hy), ?_⟩
      rw [(g1 y hy).self_of_nhds]; exact h2
    · let C := φ.symm '' closedBall 0 (4 * r)
      have hs : closedBall (0 : ℂ) (4 * r) ⊆ φ.target := (closedBall_subset_ball hr4).trans hRt
      have hC : IsClosed C := ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hs)).isClosed
      have hyC : y ∉ C := by rintro ⟨w, hw, rfl⟩; exact hy (φ.map_target (hs hw))
      have h1 : g =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [hC.isOpen_compl.mem_nhds hyC] with z hz
        by_cases hzs : z ∈ φ.source
        · refine (if_pos hzs).trans (q3 _ (le_of_lt (not_le.1 fun h => hz ⟨φ z, mem_closedBall_zero_iff.2 h, φ.left_inv hzs⟩)))
        · exact if_neg hzs
      exact ⟨(sm_const 1 y).congr h1, by rw [h1.self_of_nhds]; exact one_ne_zero⟩
  · obtain ⟨ψ, hψ, e⟩ := exists_translate hφ ha.1
    refine ⟨ψ, hψ, fun y => (φ y - φ b)⁻¹, ?_, inv_ne_zero (sub_ne_zero.2 (hinj a ha.1 b hb.1 hab)), ?_⟩
    · filter_upwards [φ.open_source.mem_nhds ha.1, isOpen_ne.mem_nhds hab] with y h1 h2 using sq _ h1 (hinj y h1 b hb.1 h2)
    · filter_upwards [nhdsWithin_le_nhds (near a ha)] with y hy
      rw [hy.2, e, div_eq_mul_inv]
  · obtain ⟨ψ, hψ, e⟩ := exists_translate hφ hb.1
    refine ⟨ψ, hψ, fun y => φ y - φ a, ?_, sub_ne_zero.2 (hinj b hb.1 a ha.1 hab.symm), ?_⟩
    · filter_upwards [φ.open_source.mem_nhds hb.1] with y h1 using (show Sm φ y from hφ.smooth y h1).comp (contDiffAt_id.sub contDiffAt_const)
    · filter_upwards [nhdsWithin_le_nhds (near b hb)] with y hy
      rw [hy.2, e]

/-- **All points of a component are joined.** -/
theorem joined_of_mem {a x : X.S} (h : a ∈ connectedComponent x) (hax : a ≠ x) : Joined a x := by
  let A : Set X.S := {a | a = x ∨ Joined a x}
  have key : ∀ p, ∃ V : Set X.S, IsOpen V ∧ p ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, b ∈ A → a ∈ A := fun p => by
    obtain ⟨V, h1, h2, h3⟩ := joined_local p
    refine ⟨V, h1, h2, fun a ha b hb hbA => ?_⟩
    by_cases hax : a = x
    · exact Or.inl hax
    by_cases hab : a = b
    · rw [hab]; exact hbA
    rcases hbA with rfl | h
    · exact Or.inr (h3 a ha b hb hab)
    · by_cases hbx : b = x
      · subst hbx; exact Or.inr (h3 a ha b hb hab)
      · exact Or.inr ((h3 a ha b hb hab).trans h hab hbx hax)
  have hA : IsClopen A := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun p hp => ?_⟩, isOpen_iff_mem_nhds.2 fun p hp => ?_⟩
    · obtain ⟨V, h1, h2, h3⟩ := key p
      exact mem_of_superset (h1.mem_nhds h2) fun b hb hbA => hp (h3 p h2 b hb hbA)
    · obtain ⟨V, h1, h2, h3⟩ := key p
      exact mem_of_superset (h1.mem_nhds h2) fun b hb => h3 b hb p h2 hp
  exact (hA.connectedComponent_subset (show x ∈ A from Or.inl rfl) h).resolve_left hax

/-- **A function with the phase of a coordinate at `a`**, smooth and `≠ 0` off `a` and `x`, equal to `1` near the points of a finite set. -/
theorem exists_phase {a x : X.S} (h : a ∈ connectedComponent x) (hax : a ≠ x) : ∃ φ : OpenPartialHomeomorph X.S ℂ, X.IsHolChart φ a ∧
    ∀ T : Set X.S, T.Finite → a ∉ T → x ∉ T → ∃ g : X.S → ℂ, (∀ y, y ≠ a → y ≠ x → Sm g y ∧ g y ≠ 0) ∧ (∀ᶠ y in 𝓝[≠] a, g y = φ y) ∧ ∀ t ∈ T, ∀ᶠ y in 𝓝 t, g y = 1 := by
  obtain ⟨g₀, h1, ⟨φ, hφ, u, u1, u2, u3⟩, -⟩ := joined_of_mem h hax
  refine ⟨φ, hφ, fun T hT haT hxT => ?_⟩
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    obtain ⟨m, m1, m2, m3, -⟩ := exists_unit u1 u2 univ_mem
    refine ⟨fun y => g₀ y * (m y)⁻¹, fun y hy hy' => ⟨(h1 y hy hy').1.mul ((m1 y).inv (m2 y)), mul_ne_zero (h1 y hy hy').2 (inv_ne_zero (m2 y))⟩, ?_, fun _ h => absurd h (notMem_empty _)⟩
    filter_upwards [u3, nhdsWithin_le_nhds m3] with y e1 e2
    rw [e1, ← e2, mul_assoc, mul_inv_cancel₀ (m2 y), mul_one]
  | @insert t T ht hT ih =>
    rw [mem_insert_iff, not_or] at haT hxT
    obtain ⟨g, g1, g2, g3⟩ := ih haT.2 hxT.2
    have hs : ∀ᶠ y in 𝓝 t, Sm g y := by
      filter_upwards [isOpen_ne.mem_nhds (Ne.symm haT.1), isOpen_ne.mem_nhds (Ne.symm hxT.1)] with y h2 h3 using (g1 y h2 h3).1
    have hO : (insert a T)ᶜ ∈ 𝓝 t := (hT.insert a).isClosed.isOpen_compl.mem_nhds fun h => by
      rcases mem_insert_iff.1 h with h | h
      · exact haT.1 h.symm
      · exact ht h
    obtain ⟨m, m1, m2, m3, m4⟩ := exists_unit hs (g1 t (Ne.symm haT.1) (Ne.symm hxT.1)).2 hO
    refine ⟨fun y => g y * (m y)⁻¹, fun y hy hy' => ⟨(g1 y hy hy').1.mul ((m1 y).inv (m2 y)), mul_ne_zero (g1 y hy hy').2 (inv_ne_zero (m2 y))⟩, ?_, fun s hs => ?_⟩
    · filter_upwards [g2, nhdsWithin_le_nhds (m4 a fun h => h (mem_insert _ _))] with y e1 e2
      rw [e1, e2, inv_one, mul_one]
    · rcases mem_insert_iff.1 hs with rfl | hs
      · filter_upwards [m3] with y e
        rw [← e, mul_inv_cancel₀ (m2 y)]
      · filter_upwards [g3 s hs, m4 s fun h => h (mem_insert_of_mem _ hs)] with y e1 e2
        rw [e1, e2, inv_one, mul_one]

end SFT.Global

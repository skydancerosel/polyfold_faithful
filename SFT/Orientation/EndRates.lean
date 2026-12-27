import SFT.Orientation.NeckRate
import SFT.Orientation.NeckWindow
import SFT.Orientation.FrameAsy
import SFT.Building.PubBuildingIff

/-!
# Exponential decay with all derivatives, in a long neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

A smooth map on the end of a cylinder which is of class `H^{k,δ}` for every `k` is bounded by `C e^{-δs}` with all derivatives. In the middle of a neck of length `2R` it is, with every weight `δ' < δ`, of size `o(e^{-δ'R})`.

* `exists_exp_bound`: `‖F(s, t)‖ ≤ C e^{-δs}`.
* **`exists_exp_jet`**: the same for all derivatives.
* **`RateConv.of_end`**: `e^{δ'R} (f(s + R, t) - g(t)) → 0` with all derivatives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ : ℝ}

/-- The part of the cylinder with `s > a`. -/
def Hf (a : ℝ) : Set (ℝ × ℝ) := {p | a < p.1}

theorem isOpen_Hf (a : ℝ) : IsOpen (Hf a) := isOpen_lt continuous_const continuous_fst

theorem exists_exp_bound_real (hδ : 0 ≤ δ) {k : ℕ} (hk : 2 ≤ k) {F : ℝ × ℝ → ℝ} {a : ℝ} (hF : ContDiffOn ℝ ∞ F (Hf a)) (h : P1WiEnd k δ F) : ∃ C s : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, s ≤ p.1 → |F p| ≤ C * Real.exp (-(δ * p.1)) := by
  obtain ⟨s₀, c0, per, h3⟩ := h
  set b := max s₀ (max a 0) + 1 with hb
  have b1 : s₀ ≤ b := by have := le_max_left s₀ (max a 0); linarith
  have b2 : a < b := by have := (le_max_left a 0).trans (le_max_right s₀ (max a 0)); linarith
  have b3 : 0 ≤ b := by have := (le_max_right a 0).trans (le_max_right s₀ (max a 0)); linarith
  let G : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (p.1 - b) * F p
  have z : ∀ p : ℝ × ℝ, p.1 ≤ b → G p = 0 := fun p hp => by
    change Real.smoothTransition _ * _ = 0; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  have o : ∀ p : ℝ × ℝ, b + 1 ≤ p.1 → G p = F p := fun p hp => by
    change Real.smoothTransition _ * _ = _; rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have sm : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun p => by
    rcases lt_or_ge p.1 b with hp | hp
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq using z q hq.le
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp p (contDiffAt_fst.sub contDiffAt_const)).mul (hF.contDiffAt ((isOpen_Hf a).mem_nhds (b2.trans_le hp)))
  have pG : ∀ s t, G (s, t + 1) = G (s, t) := fun s t => by
    rcases le_or_gt s b with hs | hs
    · rw [z _ hs, z _ hs]
    · change _ * _ = _ * _; rw [per s t (b1.trans hs.le)]
  obtain ⟨u, hu⟩ := exists_H_of_end (hd := hδ) hk pG (fun p => sobInvAt_of_smooth k sm p) z (P1WiEnd.congr ⟨s₀, c0, per, h3⟩ (s₁ := b + 1) fun p hp => (o p hp).symm)
  obtain ⟨C, hC⟩ := exists_repC_bound hk u
  refine ⟨√C, b + 1, Real.sqrt_nonneg _, fun p hp => ?_⟩
  have h4 := hC (p.1, (p.2 : AddCircle (1 : ℝ)))
  simp only [abs_of_nonneg (show 0 ≤ p.1 by linarith)] at h4
  have h5 : Real.exp (δ * p.1) * |F p| ≤ √C := by
    rw [← o p hp, ← hu, ← abs_of_pos (Real.exp_pos (δ * p.1)), ← abs_mul]
    exact Real.abs_le_sqrt h4
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact h5

/-- **Exponential decay** of a map of class `H^{k,δ}`. -/
theorem exists_exp_bound [FiniteDimensional ℝ V] (hδ : 0 ≤ δ) {k : ℕ} (hk : 2 ≤ k) {F : ℝ × ℝ → V} {a : ℝ} (hF : ContDiffOn ℝ ∞ F (Hf a)) (h : P1WiEnd k δ F) : ∃ C s : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, s ≤ p.1 → ‖F p‖ ≤ C * Real.exp (-(δ * p.1)) := by
  let e : V ≃L[ℝ] (Fin (finrank ℝ V) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let l : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i ∘L (e : V →L[ℝ] (Fin (finrank ℝ V) → ℝ))
  have h1 : ∀ i, P1WiEnd k δ fun p => l i (F p) := fun i => by
    obtain ⟨s₀, c0, per, h3⟩ := h
    exact ⟨s₀, fun p hp => (l i).continuous.continuousAt.comp (c0 p hp), fun s t hs => congrArg (l i) (per s t hs), fun s hs m => h3 s hs (m ∘L l i)⟩
  choose C s hC hb using fun i => exists_exp_bound_real hδ hk ((l i).contDiff.comp_contDiffOn hF) (h1 i)
  refine ⟨‖(e.symm : (Fin (finrank ℝ V) → ℝ) →L[ℝ] V)‖ * ∑ i, C i, ∑ i, |s i|, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => hC i), fun p hp => ?_⟩
  have h2 : ‖e (F p)‖ ≤ (∑ i, C i) * Real.exp (-(δ * p.1)) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => hC i) (Real.exp_pos _).le)).2 fun i => ?_
    have h3 : s i ≤ p.1 := (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |s i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hp)
    exact (hb i p h3).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ i)) (Real.exp_pos _).le)
  calc ‖F p‖ = ‖(e.symm : (Fin (finrank ℝ V) → ℝ) →L[ℝ] V) (e (F p))‖ := by rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
    _ ≤ ‖(e.symm : (Fin (finrank ℝ V) → ℝ) →L[ℝ] V)‖ * ‖e (F p)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- **Exponential decay with all derivatives.** -/
theorem exists_exp_jet (hδ : 0 ≤ δ) (n : ℕ) : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : ℝ × ℝ → V} {a : ℝ} (_ : ContDiffOn ℝ ∞ F (Hf a)) (_ : ∀ k, P1WiEnd k δ F),
    ∃ C s : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, s ≤ p.1 → ‖iteratedFDeriv ℝ n F p‖ ≤ C * Real.exp (-(δ * p.1)) := by
  induction n with
  | zero =>
    intro V _ _ _ F a hF h
    obtain ⟨C, s, hC, hb⟩ := exists_exp_bound hδ le_rfl hF (h 2)
    exact ⟨C, s, hC, fun p hp => by rw [norm_iteratedFDeriv_zero]; exact hb p hp⟩
  | succ n ih =>
    intro V _ _ _ F a hF h
    have h1 : ∀ k, P1WiEnd k δ (fderiv ℝ F) := fun k => by
      obtain ⟨e1, e2⟩ := end_fderiv (k := max k 2) (le_max_right _ _) (h (max k 2 + 1))
      refine (P1WiEnd.congr ((e1.clm (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) V (ContinuousLinearMap.fst ℝ ℝ ℝ))).add (e2.clm (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) V (ContinuousLinearMap.snd ℝ ℝ ℝ)))) (s₁ := 0) fun p _ => ?_).mono (le_max_left _ _)
      refine ContinuousLinearMap.ext fun v => ?_
      change v.1 • fderiv ℝ F p (1, 0) + v.2 • fderiv ℝ F p (0, 1) = _
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
    obtain ⟨C, s, hC, hb⟩ := ih (hF.fderiv_of_isOpen (isOpen_Hf a) (m := ∞) (by simp)) h1
    exact ⟨C, s, hC, fun p hp => by rw [← norm_iteratedFDeriv_fderiv]; exact hb p hp⟩

/-! ## 2. In the middle of a long neck -/

namespace RateConv

variable {ι : Type*} {l : Filter ι} {R : ι → ℝ}

/-- **The map in the middle of the neck converges with all derivatives**, with the factor `e^{δ'R}` for each `δ' < δ`. -/
theorem of_end [FiniteDimensional ℝ V] (hR : Tendsto R l atTop) (hδ : 0 ≤ δ) {δ' : ℝ} (hδ' : δ' < δ) {f : ℝ × ℝ → V} {g : ℝ → V} {a : ℝ} (hf : ContDiffOn ℝ ∞ f (Hf a)) (hg : ContDiff ℝ ∞ g) (h : ∀ k, P1WiEnd k δ fun p => f p - g p.2) (y : ℝ × ℝ) :
    RateConv l (fun i => Real.exp (δ' * R i)) (fun i q => f (q.1 + R i, q.2)) (fun q => g q.2) y := by
  have hg' : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.2 := hg.comp contDiff_snd
  have ev : ∀ c : ℝ, ∀ᶠ p : ι × (ℝ × ℝ) in l ×ˢ 𝓝 y, c < p.2.1 + R p.1 := fun c => by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 y, y.1 - 1 < q.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [tendsto_fst.eventually (hR.eventually_gt_atTop (c - y.1 + 1)), tendsto_snd.eventually h1] with p h2 h3
    linarith
  have ht : ∀ r : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 + r, q.2) := fun r => (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have s1 : ∀ᶠ p : ι × (ℝ × ℝ) in l ×ˢ 𝓝 y, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => f (q.1 + R p.1, q.2)) p.2 := by
    filter_upwards [ev a] with p hp
    exact (hf.contDiffAt ((isOpen_Hf a).mem_nhds hp)).comp p.2 (ht (R p.1)).contDiffAt
  refine ⟨s1, Eventually.of_forall fun _ => hg'.contDiffAt, ⟨?_, Eventually.of_forall fun _ => contDiffAt_const, fun n _ => ?_⟩⟩
  · filter_upwards [s1] with p hp using contDiffAt_const.smul (hp.sub hg'.contDiffAt)
  have hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p - g p.2) (Hf a) := hf.sub hg'.contDiffOn
  obtain ⟨C, s, hC, hb⟩ := exists_exp_jet hδ n hF h
  rw [show iteratedFDeriv ℝ n (fun _ : ℝ × ℝ => (0 : V)) y = 0 by rw [iteratedFDeriv_fun_zero]; rfl]
  have lim : Tendsto (fun p : ι × (ℝ × ℝ) => C * Real.exp (δ * (1 - y.1)) * Real.exp (-((δ - δ') * R p.1))) (l ×ˢ 𝓝 y) (𝓝 0) := by
    have h1 : Tendsto (fun i => Real.exp (-((δ - δ') * R i))) l (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hR.const_mul_atTop (sub_pos.2 hδ'))
    have h2 := (h1.comp (tendsto_fst (f := l) (g := 𝓝 y))).const_mul (C * Real.exp (δ * (1 - y.1)))
    rwa [mul_zero] at h2
  refine squeeze_zero_norm' ?_ lim
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 y, y.1 - 1 < q.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith))
  filter_upwards [ev a, ev s, tendsto_snd.eventually h1] with p h2 h3 h4
  have e1 : (fun q : ℝ × ℝ => Real.exp (δ' * R p.1) • (f (q.1 + R p.1, q.2) - g q.2)) = Real.exp (δ' * R p.1) • fun q : ℝ × ℝ => (fun z : ℝ × ℝ => f z - g z.2) (q + (R p.1, 0)) := by
    funext q
    have e0 : q + (R p.1, 0) = (q.1 + R p.1, q.2) := Prod.ext rfl (add_zero _)
    simp only [Pi.smul_apply, e0]
  have h5 : p.2 + (R p.1, 0) ∈ Hf a := h2
  have c1 : ContDiffAt ℝ n (fun q : ℝ × ℝ => (fun z : ℝ × ℝ => f z - g z.2) (q + (R p.1, 0))) p.2 := ((hF.contDiffAt ((isOpen_Hf a).mem_nhds h5)).comp p.2 (contDiff_id.add contDiff_const).contDiffAt).of_le (by exact_mod_cast le_top)
  rw [e1, iteratedFDeriv_const_smul_apply c1, iteratedFDeriv_comp_add_right (f := fun z : ℝ × ℝ => f z - g z.2), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (hb _ (by exact h3.le)) (Real.exp_pos _).le).trans ?_
  have e2 : Real.exp (-(δ * (p.2.1 + R p.1))) ≤ Real.exp (δ * (1 - y.1)) * Real.exp (-(δ * R p.1)) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have e3 : Real.exp (δ' * R p.1) * Real.exp (-(δ * R p.1)) = Real.exp (-((δ - δ') * R p.1)) := by rw [← Real.exp_add]; congr 1; ring
  rw [← e3]
  calc _ ≤ Real.exp (δ' * R p.1) * (C * (Real.exp (δ * (1 - y.1)) * Real.exp (-(δ * R p.1)))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hC) (Real.exp_pos _).le
    _ = _ := by ring

end RateConv

end SFT.Orientation

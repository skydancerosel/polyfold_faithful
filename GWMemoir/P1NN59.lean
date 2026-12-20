import GWMemoir.P1NN58

/-!
# Two ghost-bubble charts of one stratum: the corrections of the neck maps decay

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, (5.4)–(5.5),
and §2.6, Theorem 2.57 (2), for the neck maps `N₊`, `N₋` of the transition between the
ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (`GWMemoir.P1NN56`–`GWMemoir.P1NN58`).

On the window `Re w ≤ R(a)/2 + Δ` of (5.4) the corrections of `N₊`, `N₋` are

  `r₊ = Lg(κ₂ ζ̃) − Lg(κ₁ ξ̃)`,  `r₋(w) = Lg(κ₂ ξ̃(−w)) − Lg(κ₁ ζ̃(−w))`

with the cut exponentials `ζ̃ = p1ncLfZt 0`, `ξ̃ = p1ncLfXg` of `GWMemoir.P1NN54`
(`p1ncLfRP`, `p1ncLfRM`); the parameter enters through a smooth map `g` (the identity, or the
change of gluing parameter `a ↦ A_h(a)` of the shifted data).  They are smooth on all of
`(ℂ × W) × ℂ`, periodic, and all derivatives decay with every rate `ε < 2π`
(`p1nc_lf_dec_RP`, `p1nc_lf_dec_RM`).  The first derivatives are bounded by
`(C_ζ + C_ξ e^{−1/E(a)}) e^{−Re w}` where `C_ζ` does not depend on `Δ` (`p1nc_lf_RP_bound`): the
`ξ̃`-part is small for small `|a|`.

## Main results

* `p1nc_lf_Lg_const`, `p1nc_lf_Lg_comp1`: `Lg` is Lipschitz with bounded derivative.
* `p1nc_lf_Xg_val`: `ξ̃ = c(a) e^{2π(w + 1)}` on the window.
* `p1nc_lf_RP_per`, `p1nc_lf_RM_per`; **`p1nc_lf_dec_RP`**, **`p1nc_lf_dec_RM`**.
* **`p1nc_lf_RP_bound`** (both corrections), `p1nc_lf_unif_P`, `p1nc_lf_unif_M`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Nat
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist)
open Neck.Trans257

/-! ## 1. Bounds for `Lg` -/

section LgB

/-- `Lg` is Lipschitz and has a bounded derivative. -/
lemma p1nc_lf_Lg_const : ∃ CL, 0 ≤ CL ∧ (∀ u, ‖p1ncLfLg u‖ ≤ CL * ‖u‖) ∧
    ∀ u, ‖fderiv ℝ p1ncLfLg u‖ ≤ CL := by
  obtain ⟨C, hC0, hC⟩ := p1nc_lf_bdd_Lg.2 1
  have hd : ∀ v, ‖fderiv ℝ p1ncLfLg v‖ ≤ C := fun v => by
    rw [← norm_iteratedFDeriv_one]; exact hC v (mem_univ _)
  refine ⟨C, hC0, fun u => ?_, hd⟩
  have := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => (p1nc_lf_contDiff_Lg.differentiable (by simp)) v) (fun v _ => hd v) convex_univ
    (mem_univ 0) (mem_univ u)
  simpa [p1nc_lf_Lg_zero] using this

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **First-order bound for `Lg ∘ u`.** -/
lemma p1nc_lf_Lg_comp1 {CL : ℝ} (hCL0 : 0 ≤ CL) (hL : ∀ u, ‖p1ncLfLg u‖ ≤ CL * ‖u‖)
    (hD : ∀ u, ‖fderiv ℝ p1ncLfLg u‖ ≤ CL) {u : X → ℂ} (hu : ContDiff ℝ ∞ u) (x : X) {B : ℝ}
    (hB : ∀ i ≤ 1, ‖iteratedFDeriv ℝ i u x‖ ≤ B) :
    ∀ i ≤ 1, ‖iteratedFDeriv ℝ i (fun y => p1ncLfLg (u y)) x‖ ≤ CL * B := by
  intro i hi
  interval_cases i
  · rw [norm_iteratedFDeriv_zero]
    have := hB 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    exact (hL _).trans (mul_le_mul_of_nonneg_left this hCL0)
  · rw [norm_iteratedFDeriv_one]
    have hdu : DifferentiableAt ℝ u x := hu.differentiable (by simp) x
    have hdL : DifferentiableAt ℝ p1ncLfLg (u x) := p1nc_lf_contDiff_Lg.differentiable (by simp) _
    have e : (fun y => p1ncLfLg (u y)) = p1ncLfLg ∘ u := rfl
    rw [e, fderiv_comp x hdL hdu]
    have h1 := hB 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h1
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hD _) h1 (norm_nonneg _) hCL0)

end LgB

/-! ## 2. The corrections -/

section Corr

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `ξ̃(p, w) = α(a) e^{2πi Im w} Θ_m(E(a), Re w)` with `a = g(p)₁`. -/
def p1ncLfXg (m : ℝ) (g : ℂ × W → ℂ × W) (q : (ℂ × W) × ℂ) : ℂ :=
  p1ncLfAl (g q.1).1 * p1ncLfPhase q.2 * p1ncLfTh m (fun p : ℂ × W => em257_E (g p).1) q

/-- **The correction of the main side**: `Lg(κ₂ ζ̃) − Lg(κ₁ ξ̃)`. -/
def p1ncLfRP (m : ℝ) (k1 k2 : ℂ × W → ℂ) (g : ℂ × W → ℂ × W) (q : (ℂ × W) × ℂ) : ℂ :=
  p1ncLfLg (k2 (g q.1) * p1ncLfZt 0 q.2) - p1ncLfLg (k1 (g q.1) * p1ncLfXg m g q)

/-- **The correction of the ghost side**, at `−w`: `Lg(κ₂ ξ̃) − Lg(κ₁ ζ̃)`. -/
def p1ncLfRM (m : ℝ) (k1 k2 : ℂ × W → ℂ) (g : ℂ × W → ℂ × W) (q : (ℂ × W) × ℂ) : ℂ :=
  p1ncLfLg (k2 (g q.1) * p1ncLfXg m g q) - p1ncLfLg (k1 (g q.1) * p1ncLfZt 0 q.2)

/-- **On the window `ξ̃` is `ξ(a, w) = c(a) e^{2π(w + 1)}`.** -/
theorem p1nc_lf_Xg_val {Δ : ℝ} (g : ℂ × W → ℂ × W) {p : ℂ × W} {w : ℂ}
    (hw : (g p).1 = 0 ∨ w.re ≤ glLength (g p).1 / 2 + Δ) :
    p1ncLfXg (Real.exp (2 * Real.pi * Δ)) g (p, w) = p1ncLfXv (g p).1 w := by
  by_cases ha : (g p).1 = 0
  · simp [p1ncLfXg, p1ncLfXv, p1ncLfAl, ha, sdnl_cZ_zero]
  have hz := hw.resolve_left ha
  have hpi := Real.pi_pos
  have hE := em257_E_pos ha
  have hR := glw257_len_E ha
  have hX : Real.exp (-(Real.pi / em257_E (g p).1)) * Real.exp (2 * Real.pi * w.re) ≤
      Real.exp (2 * Real.pi * Δ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 2 * Real.pi * w.re ≤ Real.pi * (em257_E (g p).1)⁻¹ - Real.pi * Real.exp 1 +
        2 * Real.pi * Δ := by
      have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      rw [hR] at this; linarith
    have h2 : 0 ≤ Real.pi * Real.exp 1 := by positivity
    rw [div_eq_mul_inv]; linarith
  have hTh := p1nc_lf_Th_val (Real.exp_pos (2 * Real.pi * Δ))
    (fun p : ℂ × W => em257_E (g p).1) (q := (p, w)) hE hX
  rw [p1ncLfXg, hTh, p1ncLfXv, p1nc_lf_cZ_exp]

lemma p1nc_lf_phase_add_int (z : ℂ) (k : ℤ) : p1ncLfPhase (z + k * Complex.I) = p1ncLfPhase z := by
  unfold p1ncLfPhase
  rw [show ((z + k * Complex.I).im : ℂ) = (z.im : ℂ) + k by simp,
    show 2 * Real.pi * Complex.I * ((z.im : ℂ) + k) = 2 * Real.pi * Complex.I * (z.im : ℂ) +
      (k : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma p1nc_lf_Zt_add_int (s₀ : ℝ) (z : ℂ) (k : ℤ) :
    p1ncLfZt s₀ (z + k * Complex.I) = p1ncLfZt s₀ z := by
  unfold p1ncLfZt p1ncLfChi
  rw [show z + k * Complex.I = z - ((-k : ℤ) : ℂ) * Complex.I by push_cast; ring,
    p1nc_lf_Ep_sub_int]
  simp

lemma p1nc_lf_Th_add_int (m : ℝ) (hf : ℂ × W → ℝ) (p : ℂ × W) (z : ℂ) (k : ℤ) :
    p1ncLfTh m hf (p, z + k * Complex.I) = p1ncLfTh m hf (p, z) := by
  simp [p1ncLfTh]

lemma p1nc_lf_Xg_add_int (m : ℝ) (g : ℂ × W → ℂ × W) (p : ℂ × W) (z : ℂ) (k : ℤ) :
    p1ncLfXg m g (p, z + k * Complex.I) = p1ncLfXg m g (p, z) := by
  simp only [p1ncLfXg, p1nc_lf_phase_add_int]
  rw [p1nc_lf_Th_add_int]

/-- **Periodicity of the corrections** (for all `k ∈ ℤ`). -/
lemma p1nc_lf_RP_per (m : ℝ) (k1 k2 : ℂ × W → ℂ) (g : ℂ × W → ℂ × W) (p : ℂ × W) (z : ℂ)
    (k : ℤ) : p1ncLfRP m k1 k2 g (p, z + k * Complex.I) = p1ncLfRP m k1 k2 g (p, z) := by
  simp only [p1ncLfRP, p1nc_lf_Zt_add_int, p1nc_lf_Xg_add_int]

lemma p1nc_lf_RM_per (m : ℝ) (k1 k2 : ℂ × W → ℂ) (g : ℂ × W → ℂ × W) (p : ℂ × W) (z : ℂ)
    (k : ℤ) : p1ncLfRM m k1 k2 g (p, z + k * Complex.I) = p1ncLfRM m k1 k2 g (p, z) := by
  simp only [p1ncLfRM, p1nc_lf_Zt_add_int, p1nc_lf_Xg_add_int]

variable [FiniteDimensional ℝ W]

lemma p1nc_lf_dec_Xg {S K : Set (ℂ × W)} (hK : IsCompact K) (hSK : S ⊆ K) {m : ℝ} (hm : 1 ≤ m)
    {g : ℂ × W → ℂ × W} (hg : ContDiff ℝ ∞ g) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 2 * Real.pi) :
    p1ncLfDec S ε (p1ncLfXg m g) := by
  have hAl : p1ncLfBdd S (fun p : ℂ × W => p1ncLfAl (g p).1) :=
    p1nc_lf_bdd_of_isCompact (p1nc_lf_contDiff_Al.comp (contDiff_fst.comp hg)) hK hSK
  have hE : p1ncLfBdd S (fun p : ℂ × W => em257_E (g p).1) :=
    p1nc_lf_bdd_of_isCompact (em257_contDiff_E.comp (contDiff_fst.comp hg)) hK hSK
  have hb2 : p1ncLfBdd (p1ncLfHalf S)
      (fun q : (ℂ × W) × ℂ => p1ncLfAl (g q.1).1 * p1ncLfPhase q.2) :=
    p1nc_lf_bdd_mul (p1nc_lf_bdd_fst hAl) (p1nc_lf_bdd_snd p1nc_lf_bdd_phase _)
  exact p1nc_lf_dec_mul hb2 (p1nc_lf_Th_dec hE (fun p _ => em257_E_nonneg _)
    (fun p _ => em257_E_le_one _) hm hε0 hε)

/-- **The correction of the main side decays** with every rate `0 ≤ ε < 2π` on a set `S` inside
a compact set. -/
theorem p1nc_lf_dec_RP {S K : Set (ℂ × W)} (hK : IsCompact K) (hSK : S ⊆ K) {m : ℝ}
    (hm : 1 ≤ m) {k1 k2 : ℂ × W → ℂ} (hk1 : ContDiff ℝ ∞ k1) (hk2 : ContDiff ℝ ∞ k2)
    {g : ℂ × W → ℂ × W} (hg : ContDiff ℝ ∞ g) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 2 * Real.pi) :
    p1ncLfDec S ε (p1ncLfRP m k1 k2 g) :=
  p1nc_lf_dec_Rem hε0 (p1nc_lf_bdd_of_isCompact (hk2.comp hg) hK hSK)
    (p1nc_lf_bdd_of_isCompact (hk1.comp hg) hK hSK)
    (p1nc_lf_dec_mono (p1nc_lf_dec_Zt S 0) hε.le) (p1nc_lf_dec_Xg hK hSK hm hg hε0 hε)

/-- **The correction of the ghost side decays** with every rate `0 ≤ ε < 2π`. -/
theorem p1nc_lf_dec_RM {S K : Set (ℂ × W)} (hK : IsCompact K) (hSK : S ⊆ K) {m : ℝ}
    (hm : 1 ≤ m) {k1 k2 : ℂ × W → ℂ} (hk1 : ContDiff ℝ ∞ k1) (hk2 : ContDiff ℝ ∞ k2)
    {g : ℂ × W → ℂ × W} (hg : ContDiff ℝ ∞ g) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 2 * Real.pi) :
    p1ncLfDec S ε (p1ncLfRM m k1 k2 g) :=
  p1nc_lf_dec_Rem hε0 (p1nc_lf_bdd_of_isCompact (hk2.comp hg) hK hSK)
    (p1nc_lf_bdd_of_isCompact (hk1.comp hg) hK hSK)
    (p1nc_lf_dec_Xg hK hSK hm hg hε0 hε) (p1nc_lf_dec_mono (p1nc_lf_dec_Zt S 0) hε.le)

/-! ## 3. First-order bounds with a small `ξ̃`-part -/

/-- The weighted first-order bound of the `ξ̃`-term `Lg(κ ξ̃)`. -/
lemma p1nc_lf_Gxi_bound {K : Set (ℂ × W)} (hK : IsCompact K) {m : ℝ} (hm : 1 ≤ m)
    {k : ℂ × W → ℂ} (hk : ContDiff ℝ ∞ k) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ K, ∀ s : ℂ, 0 ≤ s.re → ∀ i ≤ 1,
      ‖iteratedFDeriv ℝ i (fun x : (ℂ × W) × ℂ => p1ncLfLg (k x.1 * p1ncLfXg m id x)) (q, s)‖ ≤
        C * Real.exp (-s.re) * expNegInvGlue (em257_E q.1) := by
  obtain ⟨CL, hCL0, hL, hD⟩ := p1nc_lf_Lg_const
  have hE : p1ncLfBdd K (fun p : ℂ × W => em257_E (id p).1) :=
    p1nc_lf_bdd_of_isCompact (em257_contDiff_E.comp (contDiff_fst.comp contDiff_id)) hK subset_rfl
  have hpi := Real.pi_gt_three
  obtain ⟨C0, hC00, hC0⟩ := p1nc_lf_Th_decW hE (fun p _ => em257_E_nonneg _)
    (fun p _ => em257_E_le_one _) hm (ε := 1) (θ := 1) zero_le_one one_pos (by linarith) 0
  obtain ⟨C1, hC10, hC1⟩ := p1nc_lf_Th_decW hE (fun p _ => em257_E_nonneg _)
    (fun p _ => em257_E_le_one _) hm (ε := 1) (θ := 1) zero_le_one one_pos (by linarith) 1
  have hb : p1ncLfBdd (p1ncLfHalf K) (fun x : (ℂ × W) × ℂ =>
      k x.1 * (p1ncLfAl (id x.1).1 * p1ncLfPhase x.2)) :=
    p1nc_lf_bdd_mul (p1nc_lf_bdd_fst (p1nc_lf_bdd_of_isCompact hk hK subset_rfl))
      (p1nc_lf_bdd_mul (p1nc_lf_bdd_fst (p1nc_lf_bdd_of_isCompact
        (p1nc_lf_contDiff_Al.comp (contDiff_fst.comp contDiff_id)) hK subset_rfl))
        (p1nc_lf_bdd_snd p1nc_lf_bdd_phase _))
  obtain ⟨A, hA0, hA⟩ := p1nc_lf_bdd_unif hb 1
  have hThc : ContDiff ℝ ∞ (p1ncLfTh m (fun p : ℂ × W => em257_E (id p).1)) :=
    p1nc_lf_contDiff_Th m hE.1
  have hu : ContDiff ℝ ∞ (fun x : (ℂ × W) × ℂ =>
      k x.1 * (p1ncLfAl (id x.1).1 * p1ncLfPhase x.2) *
        p1ncLfTh m (fun p : ℂ × W => em257_E (id p).1) x) := hb.1.mul hThc
  refine ⟨CL * (2 * A * max C0 C1), by positivity, fun q hq s hs i hi => ?_⟩
  have e : (fun x : (ℂ × W) × ℂ => p1ncLfLg (k x.1 * p1ncLfXg m id x)) =
      fun x => p1ncLfLg (k x.1 * (p1ncLfAl (id x.1).1 * p1ncLfPhase x.2) *
        p1ncLfTh m (fun p : ℂ × W => em257_E (id p).1) x) := by
    funext x; simp only [p1ncLfXg]; ring_nf
  rw [e]
  set w := expNegInvGlue (em257_E q.1)
  have hw0 : 0 ≤ w := expNegInvGlue.nonneg _
  have hTh : ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (p1ncLfTh m (fun p : ℂ × W => em257_E (id p).1))
      (q, s)‖ ≤ max C0 C1 * Real.exp (-s.re) * w := by
    intro j hj
    interval_cases j
    · have := hC0 q hq s hs
      simp only [one_mul, div_one, id] at this
      refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.exp_pos _).le) hw0)
    · have := hC1 q hq s hs
      simp only [one_mul, div_one, id] at this
      refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (Real.exp_pos _).le) hw0)
  have hprod := glw257_mul_le hb.1 hThc (q, s) 1 (fun j hj => hA (q, s) ⟨hq, hs⟩ j hj) hTh
  have hcomp := p1nc_lf_Lg_comp1 hCL0 hL hD hu (q, s) (B := 2 ^ 1 * A * (max C0 C1 *
    Real.exp (-s.re) * w)) hprod i hi
  refine hcomp.trans (le_of_eq ?_)
  ring

/-- **First-order bounds of the corrections**: there is `C_ζ` (independent of `m`) such that for
every `m ≥ 1` some `C_ξ` gives, on `K` and `Re w ≥ 0`, for both corrections,
`‖D^i r(q, w)‖ ≤ (C_ζ + C_ξ e^{−1/E(a)}) e^{−Re w}`, `i ≤ 1`. -/
theorem p1nc_lf_RP_bound {K : Set (ℂ × W)} (hK : IsCompact K) {k1 k2 : ℂ × W → ℂ}
    (hk1 : ContDiff ℝ ∞ k1) (hk2 : ContDiff ℝ ∞ k2) :
    ∃ Cζ, 0 ≤ Cζ ∧ ∀ m, 1 ≤ m → ∃ Cξ, 0 ≤ Cξ ∧ ∀ q ∈ K, ∀ s : ℂ, 0 ≤ s.re → ∀ i ≤ 1,
      ‖iteratedFDeriv ℝ i (p1ncLfRP m k1 k2 id) (q, s)‖ ≤
          (Cζ + Cξ * expNegInvGlue (em257_E q.1)) * Real.exp (-s.re) ∧
      ‖iteratedFDeriv ℝ i (p1ncLfRM m k1 k2 id) (q, s)‖ ≤
          (Cζ + Cξ * expNegInvGlue (em257_E q.1)) * Real.exp (-s.re) := by
  have hpi := Real.pi_gt_three
  -- the `ζ̃`-parts
  have hZ : ∀ k : ℂ × W → ℂ, ContDiff ℝ ∞ k → p1ncLfDec K 1
      (fun x : (ℂ × W) × ℂ => p1ncLfLg (k (id x.1) * p1ncLfZt 0 x.2)) := fun k hk =>
    p1nc_lf_dec_mono (p1nc_lf_dec_comp (by positivity) p1nc_lf_bdd_Lg p1nc_lf_Lg_zero
      (p1nc_lf_dec_mul (p1nc_lf_bdd_fst (p1nc_lf_bdd_of_isCompact (hk.comp contDiff_id) hK
        subset_rfl)) (p1nc_lf_dec_Zt K 0))) (by linarith)
  obtain ⟨C2, hC20, hC2⟩ := p1nc_lf_dec_unif (hZ k2 hk2) 1
  obtain ⟨C1, hC10, hC1⟩ := p1nc_lf_dec_unif (hZ k1 hk1) 1
  refine ⟨max C1 C2, le_max_of_le_left hC10, fun m hm => ?_⟩
  obtain ⟨D1, hD10, hD1⟩ := p1nc_lf_Gxi_bound hK hm hk1
  obtain ⟨D2, hD20, hD2⟩ := p1nc_lf_Gxi_bound hK hm hk2
  refine ⟨max D1 D2, le_max_of_le_left hD10, fun q hq s hs i hi => ?_⟩
  have hw0 : 0 ≤ expNegInvGlue (em257_E q.1) := expNegInvGlue.nonneg _
  have hes := (Real.exp_pos (-s.re)).le
  have hc1 : ContDiff ℝ ∞ (fun x : (ℂ × W) × ℂ => p1ncLfLg (k1 (id x.1) * p1ncLfZt 0 x.2)) :=
    (hZ k1 hk1).1
  have hc2 : ContDiff ℝ ∞ (fun x : (ℂ × W) × ℂ => p1ncLfLg (k2 (id x.1) * p1ncLfZt 0 x.2)) :=
    (hZ k2 hk2).1
  have hXg : ContDiff ℝ ∞ (p1ncLfXg m (id : ℂ × W → ℂ × W)) :=
    (p1nc_lf_dec_Xg hK subset_rfl hm contDiff_id le_rfl (by positivity)).1
  have hx1 : ContDiff ℝ ∞ (fun x : (ℂ × W) × ℂ => p1ncLfLg (k1 x.1 * p1ncLfXg m id x)) :=
    p1nc_lf_contDiff_Lg.comp ((hk1.comp contDiff_fst).mul hXg)
  have hx2 : ContDiff ℝ ∞ (fun x : (ℂ × W) × ℂ => p1ncLfLg (k2 x.1 * p1ncLfXg m id x)) :=
    p1nc_lf_contDiff_Lg.comp ((hk2.comp contDiff_fst).mul hXg)
  have hi' : (i : WithTop ℕ∞) ≤ ∞ := p1nc_lf_le_inf i
  have b1 := hC1 q hq s hs i hi
  have b2 := hC2 q hq s hs i hi
  have b3 := hD1 q hq s hs i hi
  have b4 := hD2 q hq s hs i hi
  simp only [one_mul] at b1 b2
  have e1 : p1ncLfRP m k1 k2 id = (fun x : (ℂ × W) × ℂ => p1ncLfLg (k2 (id x.1) *
      p1ncLfZt 0 x.2)) - fun x => p1ncLfLg (k1 x.1 * p1ncLfXg m id x) := rfl
  have e2 : p1ncLfRM m k1 k2 id = (fun x : (ℂ × W) × ℂ => p1ncLfLg (k2 x.1 *
      p1ncLfXg m id x)) - fun x => p1ncLfLg (k1 (id x.1) * p1ncLfZt 0 x.2) := rfl
  have hmx1 : max C1 C2 * Real.exp (-s.re) ≥ C1 * Real.exp (-s.re) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hes
  have hmx2 : max C1 C2 * Real.exp (-s.re) ≥ C2 * Real.exp (-s.re) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hes
  have hmy1 : max D1 D2 * expNegInvGlue (em257_E q.1) * Real.exp (-s.re) ≥
      D1 * Real.exp (-s.re) * expNegInvGlue (em257_E q.1) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hes) hw0
  have hmy2 : max D1 D2 * expNegInvGlue (em257_E q.1) * Real.exp (-s.re) ≥
      D2 * Real.exp (-s.re) * expNegInvGlue (em257_E q.1) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hes) hw0
  constructor
  · rw [e1, iteratedFDeriv_sub_apply (hc2.contDiffAt.of_le hi') (hx1.contDiffAt.of_le hi')]
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  · rw [e2, iteratedFDeriv_sub_apply (hx2.contDiffAt.of_le hi') (hc1.contDiffAt.of_le hi')]
    refine (norm_sub_le _ _).trans ?_
    nlinarith

/-- **Uniform decay on the `+` side** for `r(p, w) = F(g(p), w)` from first-order bounds of `F`
on a set containing `g(B)`. -/
theorem p1nc_lf_unif_P {B T : Set (ℂ × W)} {g : ℂ × W → ℂ × W} (hg : ∀ p ∈ B, g p ∈ T)
    {F : (ℂ × W) × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {C : ℝ}
    (hC : ∀ q ∈ T, ∀ s : ℂ, 0 ≤ s.re → ∀ i ≤ 1,
      ‖iteratedFDeriv ℝ i F (q, s)‖ ≤ C * Real.exp (-s.re)) :
    wide257_UnifDecay B 1 (fun p s => F (g p, s)) C := by
  refine ⟨fun p hp z hz => ?_, fun p hp z hz => ?_⟩
  · have hz' : 0 ≤ z.re := by simpa using hz
    have := hC (g p) (hg p hp) z hz' 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  · have hz' : 0 ≤ z.re := by simpa using hz
    have hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => (fun q s => F (q, s)) q.1 q.2 := hF
    refine (wide257_norm_fderiv_slice_le (r := fun q s => F (q, s)) hr (g p) z).trans ?_
    have := hC (g p) (hg p hp) z hz' 1 le_rfl
    rw [norm_iteratedFDeriv_one] at this
    simpa using this

/-- **Uniform decay on the `−` side** for `r(p, w) = F(g(p), −w)`. -/
theorem p1nc_lf_unif_M {B T : Set (ℂ × W)} {g : ℂ × W → ℂ × W} (hg : ∀ p ∈ B, g p ∈ T)
    {F : (ℂ × W) × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {C : ℝ}
    (hC : ∀ q ∈ T, ∀ s : ℂ, 0 ≤ s.re → ∀ i ≤ 1,
      ‖iteratedFDeriv ℝ i F (q, s)‖ ≤ C * Real.exp (-s.re)) :
    wide257_UnifDecay B (-1) (fun p s => F (g p, -s)) C := by
  have hGc : ContDiff ℝ ∞ (F ∘ p1ncLfNeg) := hF.comp (p1ncLfNeg (W := W)).contDiff
  refine ⟨fun p hp w hw => ?_, fun p hp w hw => ?_⟩
  · have hw' : 0 ≤ (-w).re := by simp at hw ⊢; linarith
    have := hC (g p) (hg p hp) (-w) hw' 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  · have hw' : 0 ≤ (-w).re := by simp at hw ⊢; linarith
    have e : (fun q : (ℂ × W) × ℂ => (fun q s => F (q, -s)) q.1 q.2) = F ∘ p1ncLfNeg := by
      funext q; simp [p1ncLfNeg]
    have hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => (fun q s => F (q, -s)) q.1 q.2 := e ▸ hGc
    refine (wide257_norm_fderiv_slice_le (r := fun q s => F (q, -s)) hr (g p) w).trans ?_
    rw [e, ← norm_iteratedFDeriv_one]
    refine (glw257_comp_clm_le hF _ p1nc_lf_norm_neg (g p, w) 1).trans ?_
    have hn : p1ncLfNeg (g p, w) = (g p, -w) := by simp [p1ncLfNeg]
    rw [hn]
    have := hC (g p) (hg p hp) (-w) hw' 1 le_rfl
    simpa using this

end Corr

end GWMemoir

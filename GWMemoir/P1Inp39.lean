import GWMemoir.P1Inp38
import GWMemoir.P1Inp30

/-!
# The corner parameters of a configuration near the small diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (three marked
points, degree 1: compactness near the small diagonal).

A configuration near `(q, q, q)` is written in the frame `Q = (e_i, e_j, q)` as
`(M_Q(χ⁻¹(t s_k)), M_Q(χ⁻¹(t s_i)), M_Q(χ⁻¹(t s_j)))`, `p1ccnP Q t s`, with `t` small and
`s ∈ ℂ³`.  For a centre `κ` with `(κ₀, κ₁, q) ∈ Conf₃` the corner inversion `p1cptCA` of
`GWMemoir.P1CptInv` gives gluing parameters and a node value.  They extend continuously over
`t = 0`:

* `p1ij_W_zero`, `p1ij_C_zero'`: `w̃` and `c̃₁` at `t = 0`; `p1ijR0 s = w̃/c̃₁`;
* `p1ijMu`, `p1ij_frame`: the change of frame from `(e_i, e_j, q)` to `(κ₀, κ₁, q)` is
  `u ↦ μ(q) u/(1 - s(q) u)` in `χ`, with `μ`, `s` continuous;
* `p1ijPar`: the parameters `(w, (a₁, a₂))`; **`p1ij_par`**: they are continuous at
  `(q₀, 0, s₀)`, equal `(w(q), (0, c⁻¹(R₀(s))))` at `t = 0`, and for `t ≠ 0` the three values
  `M_b(χ⁻¹ c₁)`, `M_b(χ⁻¹(c₁c₂))`, `M_b(χ⁻¹(-i c₁c₂))`, `b = M_κ(P'(w))`, are the configuration.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The rescaled formulas at `t = 0` -/

section Base

lemma p1ij_K_zero (s : ℂ × ℂ × ℂ) : p1ccnK 0 s = (1 + Complex.I) * (s.2.2 - s.2.1) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  rw [p1ccnK, zero_mul, zero_mul, sub_zero, one_mul, zero_sub, div_eq_iff (neg_ne_zero.2 hI)]
  linear_combination (s.2.2 - s.2.1) * Complex.I_sq

lemma p1ij_L_zero (s : ℂ × ℂ × ℂ) : p1ccnL 0 s = (1 + Complex.I) * (s.1 - s.2.1) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  rw [p1ccnL, zero_mul, zero_mul, sub_zero, one_mul, zero_sub, div_eq_iff (neg_ne_zero.2 hI)]
  linear_combination (s.1 - s.2.1) * Complex.I_sq

/-- `w̃(0, s) = (i - 1)(s_j - s_i)/2`. -/
lemma p1ij_W_zero (s : ℂ × ℂ × ℂ) : p1ccnW 0 s = (Complex.I - 1) * (s.2.2 - s.2.1) / 2 := by
  rw [p1ccnW, p1ij_K_zero, zero_mul, zero_pow two_ne_zero, sub_zero, p1ccn_sq_one,
    one_add_one_eq_two]
  congr 1
  linear_combination (s.2.2 - s.2.1) * Complex.I_sq

/-- `c̃₁(0, s) = (s_k - s_i) + (i - 1)(s_j - s_i)/2`. -/
lemma p1ij_C_zero' (s : ℂ × ℂ × ℂ) :
    p1ccnC 0 s = (s.1 - s.2.1) + (Complex.I - 1) * (s.2.2 - s.2.1) / 2 := by
  have h1 := nodeSa_one_sub_I_ne
  rw [p1ccnC, p1ij_W_zero, p1ij_L_zero, zero_mul, zero_mul, sub_zero, mul_one, zero_mul,
    zero_sub, div_eq_iff (neg_ne_zero.2 h1)]
  linear_combination (s.1 - s.2.1) * Complex.I_sq

/-- **The second gluing coordinate over `t = 0`**: `R₀(s) = w̃(0, s)/c̃₁(0, s)`. -/
def p1ijR0 (s : ℂ × ℂ × ℂ) : ℂ := p1ccnW 0 s / p1ccnC 0 s

lemma p1ij_C_smul (m : ℂ) (s : ℂ × ℂ × ℂ) :
    p1ccnC 0 (m * s.1, m * s.2.1, m * s.2.2) = m * p1ccnC 0 s := by
  rw [p1ij_C_zero', p1ij_C_zero']; ring

lemma p1ij_W_smul (m : ℂ) (s : ℂ × ℂ × ℂ) :
    p1ccnW 0 (m * s.1, m * s.2.1, m * s.2.2) = m * p1ccnW 0 s := by
  rw [p1ij_W_zero, p1ij_W_zero]; ring

lemma p1ij_R0_smul {m : ℂ} (hm : m ≠ 0) (s : ℂ × ℂ × ℂ) :
    p1ijR0 (m * s.1, m * s.2.1, m * s.2.2) = p1ijR0 s := by
  rw [p1ijR0, p1ij_C_smul, p1ij_W_smul, mul_div_mul_left _ _ hm]; rfl

variable (s₀ : ℂ × ℂ × ℂ)

lemma p1ij_continuousAt_K :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => p1ccnK q.1 q.2) (0, s₀) := by
  have hn : Continuous fun q : ℂ × ℂ × ℂ × ℂ => (1 - Complex.I) * (q.2.2.2 - q.2.2.1) := by
    fun_prop
  have hd : Continuous fun q : ℂ × ℂ × ℂ × ℂ =>
      (1 - q.1 * q.2.2.1) * (q.1 * q.2.2.2 - Complex.I) := by fun_prop
  exact hn.continuousAt.div hd.continuousAt (by simp [Complex.I_ne_zero])

lemma p1ij_continuousAt_L :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => p1ccnL q.1 q.2) (0, s₀) := by
  have hn : Continuous fun q : ℂ × ℂ × ℂ × ℂ => (1 - Complex.I) * (q.2.1 - q.2.2.1) := by
    fun_prop
  have hd : Continuous fun q : ℂ × ℂ × ℂ × ℂ =>
      (1 - q.1 * q.2.2.1) * (q.1 * q.2.1 - Complex.I) := by fun_prop
  exact hn.continuousAt.div hd.continuousAt (by simp [Complex.I_ne_zero])

lemma p1ij_continuousAt_W :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => p1ccnW q.1 q.2) (0, s₀) := by
  have hK := p1ij_continuousAt_K s₀
  have htK : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => 1 - (q.1 * p1ccnK q.1 q.2) ^ 2)
      (0, s₀) := continuousAt_const.sub ((continuousAt_fst.mul hK).pow 2)
  have hv : 1 - ((0 : ℂ) * p1ccnK 0 s₀) ^ 2 = 1 := by simp
  have hslit : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have hS : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => p1cfSq (1 - (q.1 * p1ccnK q.1 q.2) ^ 2))
      (0, s₀) := by
    have hlog : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ =>
        Complex.log (1 - (q.1 * p1ccnK q.1 q.2) ^ 2)) (0, s₀) := by
      refine ContinuousAt.comp (g := Complex.log) ?_ htK
      change ContinuousAt Complex.log (1 - ((0 : ℂ) * p1ccnK 0 s₀) ^ 2)
      rw [hv]; exact continuousAt_clog hslit
    exact Complex.continuous_exp.continuousAt.comp (hlog.div_const 2)
  have hden : (1 + p1cfSq (1 - ((0 : ℂ) * p1ccnK 0 s₀) ^ 2)) ≠ 0 := by
    rw [hv, p1ccn_sq_one]; norm_num
  exact (continuousAt_const.mul hK).div (continuousAt_const.add hS) hden

lemma p1ij_continuousAt_den :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => q.1 * p1ccnL q.1 q.2 *
      (1 - q.1 * p1ccnW q.1 q.2) - (1 - Complex.I)) (0, s₀) :=
  ((continuousAt_fst.mul (p1ij_continuousAt_L s₀)).mul
    (continuousAt_const.sub (continuousAt_fst.mul (p1ij_continuousAt_W s₀)))).sub
      continuousAt_const

lemma p1ij_den_ne : (0 : ℂ) * p1ccnL 0 s₀ * (1 - 0 * p1ccnW 0 s₀) - (1 - Complex.I) ≠ 0 := by
  simp only [zero_mul, zero_sub]
  exact neg_ne_zero.2 nodeSa_one_sub_I_ne

lemma p1ij_continuousAt_C :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => p1ccnC q.1 q.2) (0, s₀) := by
  have hL := p1ij_continuousAt_L s₀
  have hW := p1ij_continuousAt_W s₀
  have h1 : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => 1 - q.1 * p1ccnW q.1 q.2) (0, s₀) :=
    continuousAt_const.sub (continuousAt_fst.mul hW)
  have hn : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => Complex.I * p1ccnL q.1 q.2 *
      (1 - q.1 * p1ccnW q.1 q.2) - p1ccnW q.1 q.2 * (1 - Complex.I)) (0, s₀) :=
    ((continuousAt_const.mul hL).mul h1).sub (hW.mul continuousAt_const)
  exact hn.div (p1ij_continuousAt_den s₀) (p1ij_den_ne s₀)

/-- **The conditions `P1ccnOK η` near `(0, s₀)`** for `c̃₁(0, s₀) ≠ 0`, `|R₀(s₀)| < η`. -/
theorem p1ij_eventually_ok (hC0 : p1ccnC 0 s₀ ≠ 0) {η : ℝ} (hη : ‖p1ijR0 s₀‖ < η) :
    ∀ᶠ q in 𝓝 ((0 : ℂ), s₀), P1ccnOK η q.1 q.2 := by
  have hη0 : 0 < η := (norm_nonneg _).trans_lt hη
  have hK := p1ij_continuousAt_K s₀
  have hW := p1ij_continuousAt_W s₀
  have hC := p1ij_continuousAt_C s₀
  have hti : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => q.1 * q.2.2.1) (0, s₀) := by fun_prop
  have htj : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => q.1 * q.2.2.2) (0, s₀) := by fun_prop
  have htk : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => q.1 * q.2.1) (0, s₀) := by fun_prop
  have h9 : ∀ᶠ q : ℂ × ℂ × ℂ × ℂ in 𝓝 (0, s₀), ‖p1ccnW q.1 q.2 / p1ccnC q.1 q.2‖ < η :=
    (hW.div hC hC0).norm.eventually (gt_mem_nhds (show ‖p1ijR0 s₀‖ < η from hη))
  have h1 : ∀ᶠ q : ℂ × ℂ × ℂ × ℂ in 𝓝 (0, s₀), q.1 * q.2.2.1 ≠ 1 :=
    hti.eventually_ne (by simp)
  have h2 : ∀ᶠ q : ℂ × ℂ × ℂ × ℂ in 𝓝 (0, s₀), q.1 * q.2.2.1 ≠ Complex.I :=
    hti.eventually_ne (by simp [Complex.I_ne_zero, eq_comm])
  have h3 : ∀ᶠ q : ℂ × ℂ × ℂ × ℂ in 𝓝 (0, s₀), q.1 * q.2.2.2 ≠ Complex.I :=
    htj.eventually_ne (by simp [Complex.I_ne_zero, eq_comm])
  have h4 : ∀ᶠ q : ℂ × ℂ × ℂ × ℂ in 𝓝 (0, s₀), q.1 * q.2.1 ≠ Complex.I :=
    htk.eventually_ne (by simp [Complex.I_ne_zero, eq_comm])
  filter_upwards [h1, h2, h3, h4,
    (continuousAt_fst.mul hK).norm.eventually_lt_const (u := 1 / 4) (by simp),
    (p1ij_continuousAt_den s₀).eventually_ne (p1ij_den_ne s₀), hC.eventually_ne hC0,
    (continuousAt_fst.mul hC).norm.eventually_lt_const (u := η) (by simpa using hη0),
    h9] with q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

section Comp

attribute [local irreducible] p1ccnC p1ccnW p1ccnK p1ccnL

variable {X : Type*} [TopologicalSpace X] {T : X → ℂ} {V : X → ℂ × ℂ × ℂ} {x₀ : X} {s₀}
  (hT : ContinuousAt T x₀) (hV : ContinuousAt V x₀) (hT0 : T x₀ = 0) (hV0 : V x₀ = s₀)

include hT hV hT0 hV0

lemma p1ij_comp_C : ContinuousAt (fun x => p1ccnC (T x) (V x)) x₀ := by
  have h : Tendsto (fun x => (T x, V x)) (𝓝 x₀) (𝓝 (0, s₀)) := by
    have := (hT.prodMk hV).tendsto; rwa [hT0, hV0] at this
  have h2 := (p1ij_continuousAt_C s₀).tendsto.comp h
  change Tendsto _ _ (𝓝 (p1ccnC (T x₀) (V x₀)))
  rw [hT0, hV0]
  exact h2

lemma p1ij_comp_W : ContinuousAt (fun x => p1ccnW (T x) (V x)) x₀ := by
  have h : Tendsto (fun x => (T x, V x)) (𝓝 x₀) (𝓝 (0, s₀)) := by
    have := (hT.prodMk hV).tendsto; rwa [hT0, hV0] at this
  have h2 := (p1ij_continuousAt_W s₀).tendsto.comp h
  change Tendsto _ _ (𝓝 (p1ccnW (T x₀) (V x₀)))
  rw [hT0, hV0]
  exact h2

lemma p1ij_comp_ok (hC0 : p1ccnC 0 s₀ ≠ 0) {η : ℝ} (hη : ‖p1ijR0 s₀‖ < η) :
    ∀ᶠ x in 𝓝 x₀, P1ccnOK η (T x) (V x) := by
  have h : Tendsto (fun x => (T x, V x)) (𝓝 x₀) (𝓝 (0, s₀)) := by
    have := (hT.prodMk hV).tendsto; rwa [hT0, hV0] at this
  exact h.eventually (p1ij_eventually_ok s₀ hC0 hη)

/-- The gluing parameters are continuous. -/
lemma p1ij_comp_A (hC0 : p1ccnC 0 s₀ ≠ 0) (hη : ‖p1ijR0 s₀‖ < nodeDef212_r0) :
    ContinuousAt (fun x => ((nodeDef212_ccInv (T x * p1ccnC (T x) (V x)),
      nodeDef212_ccInv (p1ccnW (T x) (V x) / p1ccnC (T x) (V x))) : ℂ × ℂ)) x₀ := by
  have hCc := p1ij_comp_C hT hV hT0 hV0
  have hWc := p1ij_comp_W hT hV hT0 hV0
  have h1 : ContinuousAt nodeDef212_ccInv (T x₀ * p1ccnC (T x₀) (V x₀)) :=
    p1cpt_continuousAt_ccInv (by rw [hT0, zero_mul, norm_zero]; exact nodeDef212_r0_pos)
  have h2 : ContinuousAt nodeDef212_ccInv (p1ccnW (T x₀) (V x₀) / p1ccnC (T x₀) (V x₀)) :=
    p1cpt_continuousAt_ccInv (by rw [hT0, hV0]; exact hη)
  exact (ContinuousAt.comp (g := nodeDef212_ccInv) (f := fun x => T x * p1ccnC (T x) (V x)) h1
    (hT.mul hCc)).prodMk (ContinuousAt.comp (g := nodeDef212_ccInv)
      (f := fun x => p1ccnW (T x) (V x) / p1ccnC (T x) (V x)) h2
      (hWc.div hCc (by rw [hT0, hV0]; exact hC0)))

end Comp

end Base

attribute [local irreducible] p1ccnC p1ccnW p1ccnK p1ccnL

/-! ## 2. The change of frame -/

section Frame

variable (c : p1Conf3) (i j : Fin 3) (e : ℂ)

/-- The multiplier `μ(q)` of the change of frame, read at the point `χ⁻¹ e`. -/
def p1ijMu (q : S2) : ℂ :=
  nodeU_chart (p1cfMobInv (p1inyGc c q) (p1cfMob (pt i, pt j, q) (nodeU_chart.symm e))) *
    (1 - p1inyS c i j q * e) / e

variable {c i j e}

/-- **The change of frame**: `M_{(e_i, e_j, q)}(χ⁻¹ u) = M_{(κ₀, κ₁, q)}(χ⁻¹(μ u/(1 - s u)))`,
`μ ≠ 0`. -/
theorem p1ij_frame {q : S2} (hQ : (pt i, pt j, q) ∈ p1Conf3) (hG : p1inyGc c q ∈ p1Conf3)
    (he : e ≠ 0) (hes : 1 - p1inyS c i j q * e ≠ 0) :
    p1ijMu c i j e q ≠ 0 ∧ ∀ u : ℂ, 1 - p1inyS c i j q * u ≠ 0 →
      p1cfMob (pt i, pt j, q) (nodeU_chart.symm u) =
        p1cfMob (p1inyGc c q) (nodeU_chart.symm (p1ijMu c i j e q * u /
          (1 - p1inyS c i j q * u))) := by
  set Φ := p1MAutComp (p1MobAut ⟨_, hQ⟩) (p1MobAut ⟨_, hG⟩).symm with hΦd
  have hΦ : ∀ y, Φ.φ y = p1cfMobInv (p1inyGc c q) (p1cfMob (pt i, pt j, q) y) := fun y => by
    rw [p1cfMobInv_of hG, p1cfMob_of hQ]; rfl
  have hΨ : Φ.ψ (-pt 2) = p1cfMobInv (pt i, pt j, q) (p1cfMob (p1inyGc c q) (-pt 2)) := by
    rw [p1cfMobInv_of hQ, p1cfMob_of hG]; rfl
  have h2 : Φ.φ (pt 2) = pt 2 := by
    rw [hΦ, (p1cpt_mob_pt _ hQ).2.2]
    exact p1iny_Ginv_q hG
  obtain ⟨μ, hμ, H⟩ := p1iny_frac Φ h2
  rw [hΨ] at H
  change ∀ t, 1 - p1inyS c i j q * t ≠ 0 → Φ.φ (nodeU_chart.symm t) =
    nodeU_chart.symm (μ * t / (1 - p1inyS c i j q * t)) at H
  have hM : p1ijMu c i j e q = μ := by
    rw [p1ijMu, ← hΦ, H e hes, nodeSa_chi_chi_symm, div_mul_cancel₀ _ hes,
      mul_div_cancel_right₀ _ he]
  rw [hM]
  refine ⟨hμ, fun u hu => ?_⟩
  rw [← H u hu, hΦ, p1cpt_mob_eq hG]

/-- **`μ` is continuous.** -/
theorem continuousAt_p1ijMu {q₀ : S2} (hQ : (pt i, pt j, q₀) ∈ p1Conf3)
    (hG : p1inyGc c q₀ ∈ p1Conf3) (he : e ≠ 0) (hes : 1 - p1inyS c i j q₀ * e ≠ 0) :
    ContinuousAt (p1ijMu c i j e) q₀ := by
  have hGc : Continuous (p1inyGc c) := continuous_const.prodMk (continuous_const.prodMk
    continuous_id)
  have hQc : Continuous fun q : S2 => ((pt i : S2), (pt j : S2), q) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have h1 : ContinuousAt (fun q => p1cfMob (pt i, pt j, q) (nodeU_chart.symm e)) q₀ :=
    ContinuousAt.comp (g := fun x : (S2 × S2 × S2) × S2 => p1cfMob x.1 x.2)
      (f := fun q => (((pt i : S2), (pt j : S2), q), nodeU_chart.symm e))
      (p1cf_continuousAt_mob hQ _) (hQc.prodMk continuous_const).continuousAt
  have hn : p1cfMob (pt i, pt j, q₀) (nodeU_chart.symm e) ≠ p1cfMob (p1inyGc c q₀) (-pt 2) := by
    rw [(p1ij_frame hQ hG he hes).2 e hes]
    exact fun h => nodeSa_chi_symm_ne _ (p1cpt_mob_injective hG h)
  have h2 : ContinuousAt (fun q => nodeU_chart (p1cfMobInv (p1inyGc c q)
      (p1cfMob (pt i, pt j, q) (nodeU_chart.symm e)))) q₀ :=
    ContinuousAt.comp (g := fun x : (S2 × S2 × S2) × S2 => nodeU_chart (p1cfMobInv x.1 x.2))
      (f := fun q => (p1inyGc c q, p1cfMob (pt i, pt j, q) (nodeU_chart.symm e)))
      (p1cpt_continuousAt_chiInv hG hn) (hGc.continuousAt.prodMk h1)
  exact (h2.mul (continuousAt_const.sub ((continuousAt_p1inyS hQ hG).mul
    continuousAt_const))).div_const e

/-- A base point `e ≠ 0` with `1 - s e ≠ 0`. -/
lemma p1ij_exists_e (s : ℂ) : ∃ e : ℂ, e ≠ 0 ∧ 1 - s * e ≠ 0 := by
  by_cases h : s = 1
  · exact ⟨2, two_ne_zero, by rw [h]; norm_num⟩
  · exact ⟨1, one_ne_zero, by rw [mul_one]; exact sub_ne_zero.2 (Ne.symm h)⟩

end Frame

/-! ## 3. The parameters -/

section Par

variable (c : p1Conf3) (i j : Fin 3) (e : ℂ)

/-- The slopes in the frame of the centre `c`: `μ s/(1 - s(q) t s)` in each entry. -/
def p1ijFr (y : S2 × ℂ × (ℂ × ℂ × ℂ)) : ℂ × ℂ × ℂ :=
  (p1ijMu c i j e y.1 * y.2.2.1 / (1 - p1inyS c i j y.1 * (y.2.1 * y.2.2.1)),
    p1ijMu c i j e y.1 * y.2.2.2.1 / (1 - p1inyS c i j y.1 * (y.2.1 * y.2.2.2.1)),
    p1ijMu c i j e y.1 * y.2.2.2.2 / (1 - p1inyS c i j y.1 * (y.2.1 * y.2.2.2.2)))

/-- The configuration of `y = (q, t, s)`. -/
def p1ijCf (y : S2 × ℂ × (ℂ × ℂ × ℂ)) : S2 × S2 × S2 := p1ccnP (pt i, pt j, y.1) y.2.1 y.2.2

/-- The node value. -/
def p1ijQn (y : S2 × ℂ × (ℂ × ℂ × ℂ)) : S2 := p1cptCQ (p1Pt c 0, p1Pt c 1) (p1ijCf i j y)

/-- The gluing parameters. -/
def p1ijA (y : S2 × ℂ × (ℂ × ℂ × ℂ)) : ℂ × ℂ :=
  (nodeDef212_ccInv (y.2.1 * p1ccnC y.2.1 (p1ijFr c i j e y)),
    nodeDef212_ccInv (p1ccnW y.2.1 (p1ijFr c i j e y) / p1ccnC y.2.1 (p1ijFr c i j e y)))

/-- **The parameters `(w, (a₁, a₂))`.** -/
def p1ijPar (y : S2 × ℂ × (ℂ × ℂ × ℂ)) : (Fin 4 → ℝ) × (ℂ × ℂ) :=
  (p1intHit c (p1Pt c 0, p1ijQn c i j y), p1ijA c i j e y)

variable {c i j e}

/-- The chart domain of `p1intHit c` in the second entry is open. -/
lemma p1ij_hitDom_nhds {q₀ : S2} (h : P1inxHitDom c (p1Pt c 0, q₀)) :
    ∀ᶠ q in 𝓝 q₀, P1inxHitDom c (p1Pt c 0, q) := by
  have hinv : Continuous (p1MobInv c) := (p1MobAut c).smooth_ψ.continuous
  have h1 : ∀ᶠ q in 𝓝 q₀, p1MobInv c q ∈ (p1intφ 2).source :=
    hinv.continuousAt.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) _).mem_nhds h.2.2.1)
  have h2 : ContinuousAt (fun q => ‖p1intφ 2 (p1MobInv c q)‖) q₀ :=
    (ContinuousAt.comp (g := p1intφ 2) (f := p1MobInv c)
      (continuousAt_extChartAt' h.2.2.1) hinv.continuousAt).norm
  filter_upwards [h1, h2.eventually (gt_mem_nhds h.2.2.2)] with q e1 e2
  exact ⟨h.1, h.2.1, e1, e2⟩

/-- A node value reached at `c` by a corner chart lies in the chart domains. -/
theorem p1ij_hitDom_of_mem {C : NTChart chain3 ntCentre3} {r : ℝ} {q : S2}
    (h : q ∈ p1invUC C c r) : P1inxHitDom c (p1Pt c 0, q) := by
  obtain ⟨-, -, e2⟩ := h
  have h2 : p1MobInv c q = p1intP2 (p1intHit c (p1Pt c 0, q)) :=
    (congrArg (p1MobInv c) e2).symm.trans (p1MobInv_p1Mob c _)
  have h0 : p1MobInv c (p1Pt c 0) = pt 0 := p1MobInv_eval c 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; exact mem_extChartAt_source (pt 0 : S2)
  · rw [p1int_chart_inv c 0]; rw [norm_zero]; exact p1intRho_pos
  · change p1MobInv c q ∈ (p1intφ 2).source
    rw [h2]; exact (p1intφ 2).map_target (s2_mem_target _ _)
  · change ‖p1intφ 2 (p1MobInv c q)‖ < p1intRho
    rw [h2, p1intP2, (p1intφ 2).right_inv (s2_mem_target _ _)]; exact norm_rho_sq_lt _

lemma p1ij_Cf_zero {q : S2} (hQ : (pt i, pt j, q) ∈ p1Conf3) (s : ℂ × ℂ × ℂ) :
    p1ijCf i j (q, 0, s) = (q, q, q) := by
  have h := (p1cpt_mob_pt _ hQ).2.2
  simp only [p1ijCf, p1ccnP, zero_mul, nodeSa_chi_symm_zero, h]

lemma p1ij_good_diag {q : S2} (hG : p1inyGc c q ∈ p1Conf3) :
    p1cfGood (1 / 4) (p1cptCx (p1Pt c 0, p1Pt c 1) (q, q, q)) (q, q, q).2.2 := by
  have hT : p1cfT (p1inyGc c q) q = pt 2 := (p1cfT_eq_pt2_iff hG).2 rfl
  refine ⟨hG, hG.2.2.symm, ?_⟩
  change ‖p1cfK (p1inyGc c q) q‖ < 1 / 4
  rw [p1cfK, hT, p1cf_chi_pt2, norm_zero]; norm_num

/-- The node value of `(q, q, q)` is `q`. -/
lemma p1ij_CQ_diag {q : S2} (hG : p1inyGc c q ∈ p1Conf3) :
    p1cptCQ (p1Pt c 0, p1Pt c 1) (q, q, q) = q := by
  obtain ⟨-, hQ, h1, -, h0⟩ := p1cf_pair_spec le_rfl (p1ij_good_diag hG)
  rw [h0.2 rfl, nodeSa_chi_symm_zero, (p1cpt_mob_pt _ hQ).2.2] at h1
  exact h1

lemma p1ij_continuousAt_Cf {y₀ : S2 × ℂ × (ℂ × ℂ × ℂ)} (hQ : (pt i, pt j, y₀.1) ∈ p1Conf3) :
    ContinuousAt (p1ijCf i j) y₀ := by
  have hf : ContinuousAt (fun z : S2 × ℂ × (ℂ × ℂ × ℂ) => ((pt i : S2), (pt j : S2), z.1)) y₀ :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_fst)).continuousAt
  exact (p1ins_continuousAt_mobChi hf (by fun_prop) hQ).prodMk
    ((p1ins_continuousAt_mobChi hf (by fun_prop) hQ).prodMk
      (p1ins_continuousAt_mobChi hf (by fun_prop) hQ))

/-- The three values `(M_b(χ⁻¹ c₁), M_b(χ⁻¹(c₁c₂)), M_b(χ⁻¹(-i c₁c₂)))` at the parameters
`p = (w, (a₁, a₂))`, `b = M_c(P'(w))`. -/
def p1ijVal (c : p1Conf3) (p : (Fin 4 → ℝ) × (ℂ × ℂ)) : S2 × S2 × S2 :=
  (p1Mob (p1intQ c (p1inuPT p.1)) (nodeU_chart.symm (nodeDef212_cc p.2.1)),
    p1Mob (p1intQ c (p1inuPT p.1))
      (nodeU_chart.symm (nodeDef212_cc p.2.1 * nodeDef212_cc p.2.2)),
    p1Mob (p1intQ c (p1inuPT p.1))
      (nodeU_chart.symm (-Complex.I * (nodeDef212_cc p.2.1 * nodeDef212_cc p.2.2))))

/-- **The parameters at `t ≠ 0`** produce the configuration. -/
lemma p1ij_par_ne {y : S2 × ℂ × (ℂ × ℂ × ℂ)}
    (yok : P1ccnOK nodeDef212_r0 y.2.1 (p1ijFr c i j e y))
    (yHD : P1inxHitDom c (p1Pt c 0, p1ijQn c i j y)) (yG : p1inyGc c y.1 ∈ p1Conf3)
    (yfr : ∀ u : ℂ, 1 - p1inyS c i j y.1 * u ≠ 0 →
      p1cfMob (pt i, pt j, y.1) (nodeU_chart.symm u) =
        p1cfMob (p1inyGc c y.1) (nodeU_chart.symm (p1ijMu c i j e y.1 * u /
          (1 - p1inyS c i j y.1 * u))))
    (d1 : 1 - p1inyS c i j y.1 * (y.2.1 * y.2.2.1) ≠ 0)
    (d2 : 1 - p1inyS c i j y.1 * (y.2.1 * y.2.2.2.1) ≠ 0)
    (d3 : 1 - p1inyS c i j y.1 * (y.2.1 * y.2.2.2.2) ≠ 0) (ht : y.2.1 ≠ 0) :
    (p1ijPar c i j e y).2.1 ≠ 0 ∧ p1ijVal c (p1ijPar c i j e y) = p1ijCf i j y ∧
      P1cptCGood (p1Pt c 0, p1Pt c 1) (p1ijCf i j y) ∧
      p1cptCA (p1Pt c 0, p1Pt c 1) (p1ijCf i j y) = (p1ijPar c i j e y).2 := by
  have hcf : p1ccnP (p1inyGc c y.1) y.2.1 (p1ijFr c i j e y) = p1ijCf i j y := by
    have key : ∀ s : ℂ, 1 - p1inyS c i j y.1 * (y.2.1 * s) ≠ 0 →
        p1cfMob (p1inyGc c y.1) (nodeU_chart.symm (y.2.1 * (p1ijMu c i j e y.1 * s /
          (1 - p1inyS c i j y.1 * (y.2.1 * s))))) =
        p1cfMob (pt i, pt j, y.1) (nodeU_chart.symm (y.2.1 * s)) := fun s hs => by
      rw [yfr _ hs]
      congr 2
      ring
    exact Prod.ext (key _ d1) (Prod.ext (key _ d2) (key _ d3))
  obtain ⟨hg, hA⟩ := p1ccn_C_good yG le_rfl ht yok
  rw [hcf] at hg hA
  change P1cptCGood (p1Pt c 0, p1Pt c 1) (p1ijCf i j y) at hg
  change p1cptCA (p1Pt c 0, p1Pt c 1) (p1ijCf i j y) = p1ijA c i j e y at hA
  obtain ⟨hA0, -, -, hconf, v1, v2, v3, -, -⟩ := p1cpt_C_invert hg
  have hA' := hA
  rw [hA] at hA0 v1 v2 v3
  have hmob : ∀ z, p1Mob (p1intQ c (p1inuPT (p1ijPar c i j e y).1)) z =
      p1cfMob (p1cptCm (p1Pt c 0, p1Pt c 1) (p1ijCf i j y)) z := fun z =>
    p1iny_mob_intQ yHD z
  refine ⟨hA0, ?_, hg, hA'⟩
  rw [p1ijVal, hmob, hmob, hmob]
  exact Prod.ext v1 (Prod.ext v2 v3)

/-- **The parameters near `t = 0`**: for `q₀` in the chart domain at `c`, `(e_i, e_j, q₀) ∈ Conf₃`,
`c̃₁(0, s₀) ≠ 0` and `|R₀(s₀)| < r₀`, with a suitable `e`: the parameters are continuous at
`(q₀, 0, s₀)`; near it, at `t = 0` they are `(w(q), (0, c⁻¹(R₀(s))))`, and at `t ≠ 0` one has
`a₁ ≠ 0`, the three values at `b = M_c(P'(w))` are the configuration, and the configuration lies in
the corner domain `P1cptCGood (c₀, c₁)` with the gluing parameters `(a₁, a₂)`. -/
theorem p1ij_par {q₀ : S2} {s₀ : ℂ × ℂ × ℂ} (hq : P1inxHitDom c (p1Pt c 0, q₀))
    (hQ : (pt i, pt j, q₀) ∈ p1Conf3) (hC0 : p1ccnC 0 s₀ ≠ 0) (hR0 : ‖p1ijR0 s₀‖ < nodeDef212_r0) :
    ∃ e : ℂ, ContinuousAt (p1ijPar c i j e) (q₀, 0, s₀) ∧
      ∀ᶠ y in 𝓝 (q₀, (0 : ℂ), s₀),
        P1inxHitDom c (p1Pt c 0, p1ijQn c i j y) ∧
        (y.2.1 = 0 → p1ijPar c i j e y =
          (p1intHit c (p1Pt c 0, y.1), (0, nodeDef212_ccInv (p1ijR0 y.2.2)))
            ∧ p1ijQn c i j y = y.1) ∧
        (y.2.1 ≠ 0 → (p1ijPar c i j e y).2.1 ≠ 0 ∧
          p1ijVal c (p1ijPar c i j e y) = p1ijCf i j y ∧
          P1cptCGood (p1Pt c 0, p1Pt c 1) (p1ijCf i j y) ∧
          p1cptCA (p1Pt c 0, p1Pt c 1) (p1ijCf i j y) = (p1ijPar c i j e y).2) := by
  have hG := p1iny_G_mem hq
  obtain ⟨e, he, hes⟩ := p1ij_exists_e (p1inyS c i j q₀)
  refine ⟨e, ?_⟩
  set y₀ : S2 × ℂ × (ℂ × ℂ × ℂ) := (q₀, 0, s₀) with hy₀
  have hμ0 := (p1ij_frame hQ hG he hes).1
  set μ₀ := p1ijMu c i j e q₀ with hμ₀
  have hSc : ContinuousAt (fun y : S2 × ℂ × (ℂ × ℂ × ℂ) => p1inyS c i j y.1) y₀ :=
    ContinuousAt.comp (g := p1inyS c i j) (f := Prod.fst) (continuousAt_p1inyS hQ hG)
      continuousAt_fst
  have hMc : ContinuousAt (fun y : S2 × ℂ × (ℂ × ℂ × ℂ) => p1ijMu c i j e y.1) y₀ :=
    ContinuousAt.comp (g := p1ijMu c i j e) (f := Prod.fst) (continuousAt_p1ijMu hQ hG he hes)
      continuousAt_fst
  have hden : ∀ {g : S2 × ℂ × (ℂ × ℂ × ℂ) → ℂ}, Continuous g →
      ContinuousAt (fun y => 1 - p1inyS c i j y.1 * (y.2.1 * g y)) y₀ := fun {g} hg =>
    continuousAt_const.sub (hSc.mul ((continuous_fst.comp continuous_snd).continuousAt.mul
      hg.continuousAt))
  have hden0 : ∀ g : S2 × ℂ × (ℂ × ℂ × ℂ) → ℂ,
      1 - p1inyS c i j y₀.1 * (y₀.2.1 * g y₀) ≠ 0 := fun g => by
    change 1 - p1inyS c i j q₀ * (0 * _) ≠ 0
    rw [zero_mul, mul_zero, sub_zero]; exact one_ne_zero
  have cg1 : Continuous fun y : S2 × ℂ × (ℂ × ℂ × ℂ) => y.2.2.1 := by fun_prop
  have cg2 : Continuous fun y : S2 × ℂ × (ℂ × ℂ × ℂ) => y.2.2.2.1 := by fun_prop
  have cg3 : Continuous fun y : S2 × ℂ × (ℂ × ℂ × ℂ) => y.2.2.2.2 := by fun_prop
  have key : ∀ {g : S2 × ℂ × (ℂ × ℂ × ℂ) → ℂ}, Continuous g →
      ContinuousAt (fun y => p1ijMu c i j e y.1 * g y / (1 - p1inyS c i j y.1 * (y.2.1 * g y)))
        y₀ := fun {g} hg => (hMc.mul hg.continuousAt).div (hden hg) (hden0 g)
  have hFrc : ContinuousAt (p1ijFr c i j e) y₀ := (key cg1).prodMk ((key cg2).prodMk (key cg3))
  have hFr0 : ∀ (q : S2) (s : ℂ × ℂ × ℂ), p1ijFr c i j e (q, 0, s) =
      (p1ijMu c i j e q * s.1, p1ijMu c i j e q * s.2.1, p1ijMu c i j e q * s.2.2) := fun q s => by
    simp only [p1ijFr, zero_mul, mul_zero, sub_zero, div_one]
  set v₀ : ℂ × ℂ × ℂ := (μ₀ * s₀.1, μ₀ * s₀.2.1, μ₀ * s₀.2.2) with hv₀
  have hCv : p1ccnC 0 v₀ ≠ 0 := by rw [hv₀, p1ij_C_smul]; exact mul_ne_zero hμ0 hC0
  have hRv : ‖p1ijR0 v₀‖ < nodeDef212_r0 := by rw [hv₀, p1ij_R0_smul hμ0]; exact hR0
  have hTc : ContinuousAt (fun y : S2 × ℂ × (ℂ × ℂ × ℂ) => y.2.1) y₀ :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hv : p1ijFr c i j e y₀ = v₀ := hFr0 q₀ s₀
  -- the node value
  have hCf0 : p1ijCf i j y₀ = (q₀, q₀, q₀) := p1ij_Cf_zero hQ s₀
  have hQn0 : p1ijQn c i j y₀ = q₀ := by rw [p1ijQn, hCf0]; exact p1ij_CQ_diag hG
  have hQnc : ContinuousAt (p1ijQn c i j) y₀ :=
    ContinuousAt.comp (g := p1cptCQ (p1Pt c 0, p1Pt c 1)) (f := p1ijCf i j)
      (by rw [hCf0]; exact p1cpt_C_continuousAt_Q (p1ij_good_diag hG)) (p1ij_continuousAt_Cf hQ)
  refine ⟨?_, ?_⟩
  · have hw : ContinuousAt (fun y => p1intHit c (p1Pt c 0, p1ijQn c i j y)) y₀ :=
      ContinuousAt.comp (g := p1intHit c) (f := fun y => (p1Pt c 0, p1ijQn c i j y))
        (by rw [hQn0]; exact continuousAt_p1inxHit hq) (continuousAt_const.prodMk hQnc)
    exact hw.prodMk (p1ij_comp_A hTc hFrc rfl hv hCv hRv)
  · have hok : ∀ᶠ y in 𝓝 y₀, P1ccnOK nodeDef212_r0 y.2.1 (p1ijFr c i j e y) :=
      p1ij_comp_ok hTc hFrc rfl hv hCv hRv
    have hfst : Tendsto (fun y : S2 × ℂ × (ℂ × ℂ × ℂ) => y.1) (𝓝 y₀) (𝓝 q₀) :=
      continuous_fst.tendsto y₀
    have hQnt : Tendsto (p1ijQn c i j) (𝓝 y₀) (𝓝 q₀) := by
      have := hQnc.tendsto; rwa [hQn0] at this
    have hHD : ∀ᶠ y in 𝓝 y₀, P1inxHitDom c (p1Pt c 0, p1ijQn c i j y) :=
      hQnt.eventually (p := fun q => P1inxHitDom c (p1Pt c 0, q)) (p1ij_hitDom_nhds hq)
    have hHq : ∀ᶠ y : S2 × ℂ × (ℂ × ℂ × ℂ) in 𝓝 y₀, P1inxHitDom c (p1Pt c 0, y.1) :=
      hfst.eventually (p := fun q => P1inxHitDom c (p1Pt c 0, q)) (p1ij_hitDom_nhds hq)
    have hQe : ∀ᶠ y : S2 × ℂ × (ℂ × ℂ × ℂ) in 𝓝 y₀, (pt i, pt j, y.1) ∈ p1Conf3 :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_fst)).continuousAt.eventually
        (p1Conf3.isOpen.mem_nhds hQ)
    have hese : ∀ᶠ y : S2 × ℂ × (ℂ × ℂ × ℂ) in 𝓝 y₀, 1 - p1inyS c i j y.1 * e ≠ 0 :=
      (continuousAt_const.sub (hSc.mul continuousAt_const)).eventually_ne hes
    filter_upwards [hok, hHD, hHq, hQe, hese, (hden cg1).eventually_ne (hden0 fun y => y.2.2.1),
      (hden cg2).eventually_ne (hden0 fun y => y.2.2.2.1),
      (hden cg3).eventually_ne (hden0 fun y => y.2.2.2.2)]
      with y yok yHD yHq yQ yes d1 d2 d3
    have yG := p1iny_G_mem yHq
    obtain ⟨yμ, yfr⟩ := p1ij_frame yQ yG he yes
    refine ⟨yHD, fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨q, t, s⟩ := y
      change t = 0 at ht
      subst ht
      have hqn : p1ijQn c i j (q, 0, s) = q := by
        rw [p1ijQn, p1ij_Cf_zero yQ]; exact p1ij_CQ_diag yG
      refine ⟨?_, hqn⟩
      refine Prod.ext (by change p1intHit c _ = _; rw [hqn]) (Prod.ext ?_ ?_)
      · change nodeDef212_ccInv (0 * _) = 0
        rw [zero_mul, p1cpt_ccInv_zero]
      · change nodeDef212_ccInv (p1ijR0 (p1ijFr c i j e (q, 0, s))) = _
        rw [hFr0, p1ij_R0_smul yμ]
    · exact p1ij_par_ne yok yHD yG yfr d1 d2 d3 ht

end Par

end GWMemoir

import GWMemoir.P1NSmInv6

/-!
# The point `y♯` of the smooth chart near any point of the open core of a disc

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map of a ghost-bubble chart into the smooth chart
`Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  `GWMemoir.P1NSmInv6` solves
`M_{p(π)}(ex_id(ξ)(ψ_z⁻¹ λ)) = t` for `λ` near a solution `λ₀` of the ball `ball(ψ_z(z), ε/8)`
around the centre of a disc.  Here `λ₀` may be any point `λ₁` of the ball `ball(ψ_z(z), ε/4)`
(the open core of the disc, `p1nsiBall`): the parameter set is the ball `ball(λ₁, R)` with
`R = min(ε/64, ε/4 − ‖λ₁ − ψ_z(z)‖)` (`p1nsiL1`), on which the canonical strip coordinates
`p1nsiQ = placeInv` stay within `1/64` of `q₀ = placeInv(λ₁)` while `ball(q₀, 1/32) ⊆ discD`.

* `p1nsiR`, `p1nsiR_pos`, `p1nsiL1`, `p1nsiL1_sub_ball`: the radius and the parameter ball;
* `p1nsiQ_hyp1`: the canonical strip coordinates satisfy the hypotheses of `p1nsi_sharp_of_sol`
  on `p1nsiL1` with `q₀ = placeInv(λ₁)` and `ρ = 1/64`;
* `p1nsiO_isOpen1`: the neighbourhood of local existence `p1nsiO` is open for `λ₀ ∈ p1nsiL1`;
* **`p1nsi_exists_sharp1`**: if `M_{p(π₀)}(ex_id(ξ₀)(ψ_z⁻¹ λ₀)) = t` with `λ₀ ∈ p1nsiL1 λ₁`,
  then on an open neighbourhood `O` of `(π₀, ξ₀)` there is a solution `λ = g(π, ξ)` in
  `p1nsiL1 λ₁`, unique there, with `g(π₀, ξ₀) = λ₀`, and `g` is sc-smooth on `O`.

## Witness

`p1nsi_exists_sharp1_witness`: for every point `λ₁` of the open core of a disc, at
`(π₀, ξ₀) = (ψ(p₀), 0)`, `λ₀ = λ₁` and `t = M_{p₀}(ψ_z⁻¹ λ₁)`, all hypotheses hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. Strip coordinates around a point of the open core -/

section Canon

variable {A : SectionAtlas (E := E2) sphere3 ncMU}

/-- The radius of the parameter ball around `λ₁`: `min(ε/64, ε/4 − ‖λ₁ − ψ_z(z)‖)`. -/
def p1nsiR (i : Fin A.nd) (l₁ : E2) : ℝ :=
  min (A.ε i / 64)
    (A.ε i / 4 - ‖l₁ - extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (ncMU (A.center i))‖)

/-- **The parameter ball** `ball(λ₁, p1nsiR λ₁)` around a point `λ₁` of the open core. -/
abbrev p1nsiL1 (i : Fin A.nd) (l₁ : E2) : Set E2 := ball l₁ (p1nsiR (A := A) i l₁)

lemma p1nsiR_pos (i : Fin A.nd) {l₁ : E2} (hl₁ : l₁ ∈ p1nsiBall (A := A) i) :
    0 < p1nsiR (A := A) i l₁ := by
  rw [mem_ball, dist_eq_norm] at hl₁
  exact lt_min (by linarith [A.ε_pos i]) (by linarith)

lemma p1nsiL1_self (i : Fin A.nd) {l₁ : E2} (hl₁ : l₁ ∈ p1nsiBall (A := A) i) :
    l₁ ∈ p1nsiL1 (A := A) i l₁ :=
  mem_ball_self (p1nsiR_pos i hl₁)

lemma p1nsiL1_sub_ball (i : Fin A.nd) (l₁ : E2) :
    p1nsiL1 (A := A) i l₁ ⊆ p1nsiBall (A := A) i := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw ⊢
  have h1 : p1nsiR (A := A) i l₁ ≤ _ := min_le_right _ _
  have h2 := norm_sub_le_norm_sub_add_norm_sub w l₁
    (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (ncMU (A.center i)))
  linarith

lemma p1nsi_mem_p1emV1 {i : Fin A.nd} {l₁ l : E2} (hl : l ∈ p1nsiL1 (A := A) i l₁) :
    l ∈ (p1emV (p1nsiL1 (A := A) i l₁) (0 : E2) : Set E2) := by
  change (0 : E2) + l ∈ p1nsiL1 (A := A) i l₁
  rwa [zero_add]

/-- `r²` of the canonical coordinates of a point of the open core is `< 1/16`. -/
lemma p1nsiQ_core1 (i : Fin A.nd) {w : E2} (hw : w ∈ p1nsiBall (A := A) i) :
    (p1nsiQ (A := A) i w).1 ^ 2 + ((p1nsiQ (A := A) i w).2 - 1 / 2) ^ 2 < 1 / 16 := by
  have hε := A.ε_pos i
  have e : sphere3.place (ncMU (A.center i)) (A.ε i) (p1nsiQ (A := A) i w) = w :=
    place_placeInv (X := sphere3) (A.center i) hε.ne' w
  have key := p1nsi_norm_place (ncMU (A.center i)) hε (p1nsiQ (A := A) i w)
  rw [e] at key
  rw [mem_ball, dist_eq_norm, key] at hw
  set r := (p1nsiQ (A := A) i w).1 ^ 2 + ((p1nsiQ (A := A) i w).2 - 1 / 2) ^ 2
  have hr : 0 ≤ r := by positivity
  have h1 : Real.sqrt r < 1 / 4 := by nlinarith
  have h2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 4)).1 h1
  linarith

/-- The difference of the canonical coordinates is `ε⁻¹` times the difference of the points,
in each component. -/
lemma p1nsiQ_sub_le (i : Fin A.nd) (w w' : E2) :
    |(p1nsiQ (A := A) i w).1 - (p1nsiQ (A := A) i w').1| ≤ (A.ε i)⁻¹ * ‖w - w'‖ ∧
      |(p1nsiQ (A := A) i w).2 - (p1nsiQ (A := A) i w').2| ≤ (A.ε i)⁻¹ * ‖w - w'‖ := by
  have hε := A.ε_pos i
  have e : ∀ (c : E2) (j : Fin 2), ((A.ε i)⁻¹ • (w - c)) j - ((A.ε i)⁻¹ • (w' - c)) j =
      ((A.ε i)⁻¹ • (w - w')) j := by
    intro c j
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hb : ∀ j : Fin 2, |((A.ε i)⁻¹ • (w - w')) j| ≤ (A.ε i)⁻¹ * ‖w - w'‖ := by
    intro j
    have h := PiLp.norm_apply_le ((A.ε i)⁻¹ • (w - w')) j
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), Real.norm_eq_abs] at h
    exact h
  refine ⟨?_, ?_⟩
  · simp only [p1nsiQ, placeInv]
    rw [e]
    exact hb 0
  · simp only [p1nsiQ, placeInv, add_sub_add_right_eq_sub]
    rw [e]
    exact hb 1

/-- **The canonical strip coordinates satisfy the hypotheses of `p1nsi_sharp_of_sol`** on the
parameter ball `p1nsiL1 λ₁`, with `q₀ = placeInv(λ₁)` and `ρ = 1/64`. -/
theorem p1nsiQ_hyp1 (i : Fin A.nd) {l₁ : E2} (hl₁ : l₁ ∈ p1nsiBall (A := A) i) :
    IsOpen (p1nsiL1 (A := A) i l₁) ∧ ContDiffOn ℝ ∞ (p1nsiQ (A := A) i) (p1nsiL1 i l₁) ∧
      InjOn (p1nsiQ (A := A) i) (p1nsiL1 i l₁) ∧
      (∀ κ ∈ p1nsiL1 (A := A) i l₁, Injective (fderiv ℝ (p1nsiQ (A := A) i) κ)) ∧
      (∀ κ ∈ p1nsiL1 (A := A) i l₁,
        (p1nsiQ (A := A) i κ).1 ^ 2 + ((p1nsiQ (A := A) i κ).2 - 1 / 2) ^ 2 < 1 / 16) ∧
      (∀ κ ∈ p1nsiL1 (A := A) i l₁, dist (p1nsiQ (A := A) i κ) (p1nsiQ (A := A) i l₁) < 1 / 64) ∧
      ball (p1nsiQ (A := A) i l₁) (2 * (1 / 64)) ⊆ discD := by
  have hε := A.ε_pos i
  have hQ : ContDiff ℝ ∞ (p1nsiQ (A := A) i) :=
    contDiff_placeInv (X := sphere3) (A.center i) (A.ε i)
  refine ⟨isOpen_ball, hQ.contDiffOn, fun a _ b _ e => ?_, fun κ _ => ?_,
    fun κ hκ => p1nsiQ_core1 i (p1nsiL1_sub_ball i l₁ hκ), fun κ hκ => ?_, fun x hx => ?_⟩
  · have := congrArg (sphere3.place (A.center i) (A.ε i)) e
    simp only [p1nsiQ, place_placeInv _ hε.ne'] at this
    exact this
  · refine p1nsi_inj_of_leftInv (hQ.differentiable (by simp) κ)
      ((contDiff_place (X := sphere3) (A.center i) (A.ε i)).differentiable (by simp) _) ?_
    exact Eventually.of_forall fun w => place_placeInv _ hε.ne' w
  · obtain ⟨h1, h2⟩ := p1nsiQ_sub_le (A := A) i κ l₁
    have hk : ‖κ - l₁‖ < A.ε i / 64 := by
      have := mem_ball.1 hκ
      rw [dist_eq_norm] at this
      exact this.trans_le (min_le_left _ _)
    have hb : (A.ε i)⁻¹ * ‖κ - l₁‖ < 1 / 64 := by
      rw [inv_mul_lt_iff₀ hε]
      linarith
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨h1.trans_lt hb, h2.trans_lt hb⟩
  · have hc := p1nsiQ_core1 i hl₁
    set a := (p1nsiQ (A := A) i l₁).1
    set b := (p1nsiQ (A := A) i l₁).2 - 1 / 2
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx1l, hx1r⟩ := abs_lt.1 hx1
    obtain ⟨hx2l, hx2r⟩ := abs_lt.1 hx2
    have ha : a < 1 / 4 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1 / 4)]
    have ha' : -(1 / 4) < a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1 / 4)]
    have hb : b < 1 / 4 := by nlinarith [sq_nonneg a, sq_nonneg (b - 1 / 4)]
    have hb' : -(1 / 4) < b := by nlinarith [sq_nonneg a, sq_nonneg (b + 1 / 4)]
    change x.1 ^ 2 + (x.2 - 1 / 2) ^ 2 < 1 / 8
    have e1 : x.1 = a + (x.1 - a) := by ring
    have e2 : x.2 - 1 / 2 = b + (x.2 - (p1nsiQ (A := A) i l₁).2) := by
      simp only [b]; ring
    rw [e1, e2]
    set d := x.1 - a
    set f := x.2 - (p1nsiQ (A := A) i l₁).2
    have hd : |d| < 1 / 32 := by rw [abs_lt]; constructor <;> linarith
    have hf : |f| < 1 / 32 := by rw [abs_lt]; constructor <;> linarith
    have had : a * d < 1 / 128 := by
      have h1 : |a * d| < 1 / 128 := by
        rw [abs_mul]
        have : |a| < 1 / 4 := abs_lt.2 ⟨ha', ha⟩
        nlinarith [abs_nonneg a, abs_nonneg d]
      exact (le_abs_self _).trans_lt h1
    have hbf : b * f < 1 / 128 := by
      have h1 : |b * f| < 1 / 128 := by
        rw [abs_mul]
        have : |b| < 1 / 4 := abs_lt.2 ⟨hb', hb⟩
        nlinarith [abs_nonneg b, abs_nonneg f]
      exact (le_abs_self _).trans_lt h1
    have hd2 : d ^ 2 < 1 / 1024 := by
      have := sq_abs d ▸ (pow_lt_pow_left₀ hd (abs_nonneg d) (by norm_num : (2 : ℕ) ≠ 0))
      linarith
    have hf2 : f ^ 2 < 1 / 1024 := by
      have := sq_abs f ▸ (pow_lt_pow_left₀ hf (abs_nonneg f) (by norm_num : (2 : ℕ) ≠ 0))
      linarith
    nlinarith

end Canon

/-! ## 2. Local existence near a point of the open core -/

section Exist

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The neighbourhood of local existence is open** for `λ₀` in the parameter ball of a point of
the open core. -/
theorem p1nsiO_isOpen1 (i : Fin A.nd) (t : S2) (p₀ : p1Conf3) {l₁ l₀ : E2}
    (hl₁ : l₁ ∈ p1nsiBall (A := A) i) (hl₀ : l₀ ∈ p1nsiL1 (A := A) i l₁) (e : ℝ) :
    IsOpen (p1nsiO hA δ h0 hmono i t p₀ l₀ e) := by
  obtain ⟨hL0o, hq, -, -, -, hqρ, hD⟩ := p1nsiQ_hyp1 (A := A) i hl₁
  have hl₀B : l₀ ∈ p1nsiBall (A := A) i := p1nsiL1_sub_ball i l₁ hl₀
  have hRd := ((p1nsi_rdH_isScSmooth hA δ h0 hmono i hL0o 0 hq (by norm_num : (0 : ℝ) < 1 / 64)
    hqρ hD) 0).continuousOn_base
  set ψ := extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))
  have hm := p1nsi_m_continuousOn t p₀
  set T' := (extChartAt p1I3 p₀).target ∩
    (fun π => p1MobInv (p1nsiCf p₀ π) t) ⁻¹' ψ.source with hT'
  have hT'o : IsOpen T' :=
    hm.isOpen_inter_preimage (isOpen_extChartAt_target p₀) (isOpen_extChartAt_source _)
  have hO1 := p1nsi_isOpen_fst_norm (S := p1H0 hA δ h0 hmono) hT'o (p1nsiRad hA δ h0 hmono)
  have hψm : ContinuousOn (fun π => ψ (p1MobInv (p1nsiCf p₀ π) t)) T' :=
    (continuousOn_extChartAt _).comp (hm.mono inter_subset_left) fun π hπ => hπ.2
  have h1 := p1nsi_continuousOn_fst (S := p1H0 hA δ h0 hmono) hψm
    {x | x.1 ∈ T' ∧ ‖x.2‖ < p1nsiRad hA δ h0 hmono} fun x hx => hx.1
  have hfix := p1nsi_continuous_fix (P := E2 × E2 × E2) hRd (p1nsi_mem_p1emV1 hl₀)
  have h2 : ContinuousOn (fun x : ((ScBanach.const (E2 × E2 × E2)).prod
      (p1H0 hA δ h0 hmono)) 0 => s2E (ncMU (A.center i))
        (l₀, p1nsiRdH hA δ h0 hmono i (p1nsiQ i) 0 (l₀, x.2)))
      {x | x.1 ∈ T' ∧ ‖x.2‖ < p1nsiRad hA δ h0 hmono} := by
    refine (contDiffOn_s2E _).continuousOn.comp (continuous_const.prodMk hfix).continuousOn
      fun x hx => ?_
    have hsp := p1H0Sec_spec hA δ h0 hmono x.2.1
    change (l₀, p1nsiRdH hA δ h0 hmono i (p1nsiQ i) 0 (l₀, x.2)) ∈ s2Dom (ncMU (A.center i))
    rw [p1nsi_rdQ_eq]
    exact (p1nsi_spec_ball hA δ h0 hmono hsp.1 hsp.2 hx.2 i hl₀B).1
  have h := (h1.sub h2).norm.isOpen_inter_preimage hO1 (isOpen_Iio (a := e / 2))
  convert h using 1
  ext x
  simp only [p1nsiO, hT', mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iio]
  rfl

/-- **Local existence and sc-smoothness of `y♯` near a point `λ₁` of the open core**: if
`M_{p(π₀)}(ex_id(ξ₀)(ψ_z⁻¹ λ₀)) = t` for `λ₀` in the parameter ball `p1nsiL1 λ₁`, with `π₀` in
the chart target at `p₀` and `‖ξ₀‖ < p1nsiRad`, then there are an open neighbourhood `O` of
`(π₀, ξ₀)` and `g` with `g(π₀, ξ₀) = λ₀` such that for `(π, ξ) ∈ O`, `λ = g(π, ξ)` is a solution
in `p1nsiL1 λ₁`, the only one there, and `g` is sc-smooth on `O`. -/
theorem p1nsi_exists_sharp1 (i : Fin A.nd) (t : S2) (p₀ : p1Conf3)
    {x₀ : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0}
    (hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target) (hx₀r : ‖x₀.2‖ < p1nsiRad hA δ h0 hmono)
    {l₁ l₀ : E2} (hl₁ : l₁ ∈ p1nsiBall (A := A) i) (hl₀ : l₀ ∈ p1nsiL1 (A := A) i l₁)
    (hsol : p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x₀, l₀) = t) :
    ∃ (O : Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0))
      (g : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 →
        (ScBanach.const E2) 0),
      IsOpen O ∧ x₀ ∈ O ∧ g x₀ = l₀ ∧
      (∀ x ∈ O, g x ∈ p1nsiL1 (A := A) i l₁ ∧
        p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, g x) = t) ∧
      (∀ x ∈ O, ∀ l ∈ p1nsiL1 (A := A) i l₁,
        p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, l) = t → l = g x) ∧
      IsScSmooth (F := ScBanach.const E2) O g := by
  classical
  obtain ⟨hL0o, hq, hqi, hqd, hqc, hqρ, hD⟩ := p1nsiQ_hyp1 (A := A) i hl₁
  set ψ := extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))
  obtain ⟨e₁, he₁, hball⟩ := Metric.isOpen_iff.1 hL0o l₀ hl₀
  set e := e₁ / 2 with he_def
  have he : 0 < e := by positivity
  have hcb : closedBall l₀ e ⊆ p1nsiL1 (A := A) i l₁ :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hcbB : closedBall l₀ e ⊆ p1nsiBall (A := A) i := hcb.trans (p1nsiL1_sub_ball i l₁)
  have hl₀B : l₀ ∈ p1nsiBall (A := A) i := hcbB (mem_closedBall_self he.le)
  set O := p1nsiO hA δ h0 hmono i t p₀ l₀ e with hO_def
  have hO : IsOpen O := p1nsiO_isOpen1 hA δ h0 hmono i t p₀ hl₁ hl₀ e
  have hsp₀ := p1H0Sec_spec hA δ h0 hmono x₀.2.1
  have hdom₀ := (p1nsi_spec_ball hA δ h0 hmono hsp₀.1 hsp₀.2 hx₀r i hl₀B).1
  have hG₀ : p1Mob (p1nsiCf p₀ x₀.1)
      (ψ.symm (s2W (ncMU (A.center i)) (p1H0Sec hA δ h0 hmono x₀.2.1) l₀)) = t := by
    rw [← p1nsi_ex_eq_W (ncMU (A.center i)) _ hdom₀, ← p1nsi_pt_Q (A := A) i l₀]
    exact hsol
  have hM₀ : p1MobInv (p1nsiCf p₀ x₀.1) t =
      ψ.symm (s2W (ncMU (A.center i)) (p1H0Sec hA δ h0 hmono x₀.2.1) l₀) := by
    rw [← hG₀, p1MobInv_p1Mob]
  have hx₀O : x₀ ∈ O := by
    refine ⟨⟨⟨hx₀t, ?_⟩, hx₀r⟩, ?_⟩
    · change p1MobInv (p1nsiCf p₀ x₀.1) t ∈ ψ.source
      rw [hM₀]
      exact s2_symm_mem_source _ _
    · change ‖ψ (p1MobInv (p1nsiCf p₀ x₀.1) t) - s2E (ncMU (A.center i))
        (l₀, p1nsiRdH hA δ h0 hmono i (p1nsiQ i) 0 (l₀, x₀.2))‖ < e / 2
      rw [hM₀, ψ.right_inv (s2_mem_target _ _), p1nsi_rdQ_eq]
      change ‖s2W (ncMU (A.center i)) _ l₀ - s2W (ncMU (A.center i)) _ l₀‖ < e / 2
      rw [sub_self, norm_zero]
      positivity
  have hex : ∀ x ∈ O, ∃ l ∈ closedBall l₀ e,
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, l) = t := by
    intro x hx
    have hsp := p1H0Sec_spec hA δ h0 hmono x.2.1
    have hxr : ‖x.2.1.1‖ < p1nsiRad hA δ h0 hmono := hx.1.2
    have hS := p1nsi_W_surjOn hA δ h0 hmono hsp.1 hsp.2 hxr i he.le hcbB
    have hmem : ψ (p1MobInv (p1nsiCf p₀ x.1) t) ∈
        closedBall (s2W (ncMU (A.center i)) (p1H0Sec hA δ h0 hmono x.2.1) l₀) (e / 2) := by
      have h := hx.2
      change ‖ψ (p1MobInv (p1nsiCf p₀ x.1) t) - s2E (ncMU (A.center i))
        (l₀, p1nsiRdH hA δ h0 hmono i (p1nsiQ i) 0 (l₀, x.2))‖ < e / 2 at h
      rw [p1nsi_rdQ_eq] at h
      rw [mem_closedBall, dist_eq_norm]
      exact h.le
    obtain ⟨l, hl, hWl⟩ := hS hmem
    exact ⟨l, hl, (p1nsi_G_iff hA δ h0 hmono i t p₀ hx.1.2 (hcbB hl) hx.1.1.2).2 hWl⟩
  set g : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 →
      (ScBanach.const E2) 0 := fun x =>
    if h : ∃ l ∈ closedBall l₀ e, p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, l) = t then
      h.choose else l₀ with hg_def
  have hg : ∀ x ∈ O, g x ∈ closedBall l₀ e ∧
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, g x) = t := by
    intro x hx
    have h := hex x hx
    simp only [hg_def, dif_pos h]
    exact h.choose_spec
  have huniq : ∀ x ∈ O, ∀ l ∈ p1nsiL1 (A := A) i l₁,
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, l) = t → l = g x := by
    intro x hx l hl hGl
    refine p1nsi_unique hA δ h0 hmono i hqi hqc 0 (p1nsiCf p₀ x.1) hx.1.2
      (p1nsi_mem_p1emV1 hl) (p1nsi_mem_p1emV1 (hcb (hg x hx).1)) ?_
    exact hGl.trans (hg x hx).2.symm
  refine ⟨O, g, hO, hx₀O, (huniq x₀ hx₀O l₀ hl₀ hsol).symm, fun x hx =>
    ⟨hcb (hg x hx).1, (hg x hx).2⟩, huniq, ?_⟩
  exact p1nsi_sharp_of_sol hA δ h0 hmono i hL0o 0 hq hqi hqd hqc (by norm_num : (0 : ℝ) < 1 / 64)
    hqρ hD (isCompact_closedBall l₀ e) (fun l hl => p1nsi_mem_p1emV1 (hcb hl)) t p₀ hO
    (fun x hx => hx.1.1.1) (fun x hx => hx.1.2) (fun x hx => (hg x hx).1)
    fun x hx => (hg x hx).2

end Exist

/-! ## 3. Witness -/

section Witness

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Witness for `p1nsi_exists_sharp1`**: for every point `λ₁` of the open core of a disc and
every `p₀ ∈ Conf₃`, at `(π₀, ξ₀) = (ψ(p₀), 0)`, `λ₀ = λ₁` and `t = M_{p₀}(ψ_z⁻¹ λ₁)`, all
hypotheses hold. -/
theorem p1nsi_exists_sharp1_witness (i : Fin A.nd) (p₀ : p1Conf3) {l₁ : E2}
    (hl₁ : l₁ ∈ p1nsiBall (A := A) i) :
    let x₀ : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 :=
      (extChartAt p1I3 p₀ p₀, 0)
    x₀.1 ∈ (extChartAt p1I3 p₀).target ∧ ‖x₀.2‖ < p1nsiRad hA δ h0 hmono ∧
      l₁ ∈ p1nsiL1 (A := A) i l₁ ∧
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x₀, l₁) =
          p1Mob p₀ ((extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).symm l₁) := by
  intro x₀
  refine ⟨mem_extChartAt_target p₀, ?_, p1nsiL1_self i hl₁, ?_⟩
  · change ‖(0 : (p1H0 hA δ h0 hmono) 0)‖ < _
    rw [norm_zero]
    exact p1nsiRad_pos hA δ h0 hmono
  · change p1Mob (p1nsiCf p₀ (extChartAt p1I3 p₀ p₀))
      (p1SmEx (p1H0Sec hA δ h0 hmono (0 : (s2SecSc hA δ h0 hmono) 0))
        (ncMU (p1nsiPt (A := A) i (p1nsiQ (A := A) i (0 + l₁))))) = _
    rw [p1nsi_pt_Q, p1nsi_sec_zero]
    have e1 : p1nsiCf p₀ (extChartAt p1I3 p₀ p₀) = p₀ :=
      (extChartAt p1I3 p₀).left_inv (mem_extChartAt_source p₀)
    rw [e1]
    congr 1
    exact p1sm_ex_zero _

end Witness

end GWMemoir

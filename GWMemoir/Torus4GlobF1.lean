import GWMemoir.Torus4GlobN5

/-!
# The family form of Theorem 2.55 near the nodes, I: Möbius families and cut-offs on `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55,
p. 56) and §3.3, for the chart map `T4gNodeSmSc` of `GWMemoir.Torus4GlobN5`.

* `t4k_mob_smul`: Möbius maps of proportional coefficients agree.
* `t4kN P Q R T κ`: the Möbius diffeomorphism of `(P κ, Q κ, R κ, T κ)`; `t4kN_apply`,
  `t4kN_symm_apply`; `t4k_comp_contMDiffAt` for compositions of jointly smooth families.
* `t4kM`, `t4kI`, `t4kJ`, `t4kK`: the maps `M_{c(a)}`, `z ↦ c(a)/z`, `z ↦ 1/z`, `z ↦ 1/(λz)`.
* `t4kG R`: the cut-off `y ↦ b_R(χ(y))` on `S²` (`1` at `-e₂`), smooth (`t4kG_contMDiff`),
  `0` near `e₂` (`t4kG_eventually_zero`).
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Möbius families -/

section Mob

/-- **Möbius maps of proportional coefficients agree.** -/
lemma t4k_mob_smul {k : ℂ} (hk : k ≠ 0) (p q r t : ℂ) :
    nodeSaMfd_mob (k * p) (k * q) (k * r) (k * t) = nodeSaMfd_mob p q r t := by
  funext y
  by_cases hy : y = -pt 2
  · rw [hy, nodeSaMfd_mob_neg, nodeSaMfd_mob_neg, mul_div_mul_left _ _ hk]
  have e1 : -(k * t) / (k * r) = -t / r := by rw [← mul_neg, mul_div_mul_left _ _ hk]
  by_cases hp : nodeU_chart y = -t / r
  · rw [nodeSaMfd_mob_pole hy hp, nodeSaMfd_mob_pole hy (by rw [e1]; exact hp)]
  · rw [nodeSaMfd_mob_of hy hp, nodeSaMfd_mob_of hy (by rw [e1]; exact hp)]
    congr 1
    unfold nodeSaMfd_F
    rw [show k * p * nodeU_chart y + k * q = k * (p * nodeU_chart y + q) by ring,
      show k * r * nodeU_chart y + k * t = k * (r * nodeU_chart y + t) by ring,
      mul_div_mul_left _ _ hk]

/-- The coefficient condition of a Möbius map. -/
def T4kOk (p q r t : ℂ) : Prop := r ≠ 0 ∧ p * t - q * r ≠ 0

open Classical in
/-- **The Möbius diffeomorphism of `(P κ, Q κ, R κ, T κ)`** where the coefficients are those of a
Möbius map, the identity elsewhere. -/
def t4kN (P Q R T : ℂ → ℂ) (κ : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  if h : T4kOk (P κ) (Q κ) (R κ) (T κ) then nodeSaMfd_mobD h.1 h.2 else Diffeomorph.refl _ _ _

variable {P Q R T : ℂ → ℂ}

lemma t4kN_apply {κ : ℂ} (h : T4kOk (P κ) (Q κ) (R κ) (T κ)) (y : S2) :
    t4kN P Q R T κ y = nodeSaMfd_mob (P κ) (Q κ) (R κ) (T κ) y := by
  rw [t4kN, dif_pos h]; rfl

lemma t4kN_symm_apply {κ : ℂ} (h : T4kOk (P κ) (Q κ) (R κ) (T κ)) (y : S2) :
    (t4kN P Q R T κ).symm y = nodeSaMfd_mob (T κ) (-Q κ) (-R κ) (P κ) y := by
  rw [t4kN, dif_pos h]; rfl

lemma T4kOk.symm {p q r t : ℂ} (h : T4kOk p q r t) : T4kOk t (-q) (-r) p :=
  ⟨neg_ne_zero.2 h.1, by rw [nodeSaMfd_hd']; exact h.2⟩

/-- **A Möbius map with smooth coefficients is jointly smooth** (`t4r4_mob_contMDiffAt`). -/
lemma t4k_mob_contMDiffAt (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R)
    (hT : ContDiff ℝ ∞ T) {κ : ℂ} (h : T4kOk (P κ) (Q κ) (R κ) (T κ)) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => nodeSaMfd_mob (P q.1) (Q q.1) (R q.1) (T q.1) q.2) (κ, y) :=
  t4r4_mob_contMDiffAt hP hQ hR hT h.1 h.2 y

/-- **Compositions of jointly smooth families are jointly smooth.** -/
lemma t4k_comp_contMDiffAt {f g : ℂ × S2 → S2} {κ : ℂ} {y : S2}
    (hg : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ g (κ, y))
    (hf : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ f (κ, g (κ, y))) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q => f (q.1, g q)) (κ, y) :=
  ContMDiffAt.comp (κ, y) hf (contMDiffAt_fst.prodMk hg)

end Mob

/-! ## 2. The four maps -/

section Four

/-- `c(a)`, smooth in `a` (`nodeDef212_cc`). -/
abbrev t4kc (a : ℂ) : ℂ := nodeDef212_cc a

lemma t4kc_contDiff : ContDiff ℝ ∞ t4kc := t4γ_cc_contDiff

lemma t4kc_eq {a : ℂ} (ha : a ≠ 0) : t4kc a = nodeSa_c a := nodeDef212_cc_of_ne ha

/-- The coefficients of `M_c`: `(1 - i, -(1 - i)c, 1 - c, -(1 - c)i)`. -/
def t4kMP (_ : ℂ) : ℂ := 1 - Complex.I
def t4kMQ (a : ℂ) : ℂ := -(1 - Complex.I) * t4kc a
def t4kMR (a : ℂ) : ℂ := 1 - t4kc a
def t4kMT (a : ℂ) : ℂ := -(1 - t4kc a) * Complex.I

/-- The coefficients of `z ↦ c/z`. -/
def t4kIP (_ : ℂ) : ℂ := 0
def t4kIQ (a : ℂ) : ℂ := t4kc a
def t4kIR (_ : ℂ) : ℂ := 1
def t4kIT (_ : ℂ) : ℂ := 0

lemma t4kM_contDiff : ContDiff ℝ ∞ t4kMP ∧ ContDiff ℝ ∞ t4kMQ ∧ ContDiff ℝ ∞ t4kMR ∧
    ContDiff ℝ ∞ t4kMT :=
  ⟨contDiff_const, contDiff_const.mul t4kc_contDiff, contDiff_const.sub t4kc_contDiff,
    (contDiff_const.sub t4kc_contDiff).neg.mul contDiff_const⟩

lemma t4kI_contDiff : ContDiff ℝ ∞ t4kIP ∧ ContDiff ℝ ∞ t4kIQ ∧ ContDiff ℝ ∞ t4kIR ∧
    ContDiff ℝ ∞ t4kIT :=
  ⟨contDiff_const, t4kc_contDiff, contDiff_const, contDiff_const⟩

/-- The region of the parameters: `0 < |a| < 1/2`. -/
def t4kΛ : Set ℂ := {a | a ≠ 0 ∧ ‖a‖ < 1 / 2}

lemma isOpen_t4kΛ : IsOpen t4kΛ :=
  (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const))

lemma t4kM_ok {a : ℂ} (ha : a ∈ t4kΛ) : T4kOk (t4kMP a) (t4kMQ a) (t4kMR a) (t4kMT a) := by
  have h1 := nodeSa_c_ne_one ha.1 ha.2
  have hI := nodeSa_c_ne_I ha.1 ha.2
  rw [← t4kc_eq ha.1] at h1 hI
  exact ⟨sub_ne_zero.2 (Ne.symm h1), nodeSaMfd_det_M h1 hI⟩

lemma t4kI_ok {a : ℂ} (ha : a ∈ t4kΛ) : T4kOk (t4kIP a) (t4kIQ a) (t4kIR a) (t4kIT a) := by
  refine ⟨one_ne_zero, ?_⟩
  have h0 := nodeSa_c_ne_zero a
  rw [← t4kc_eq ha.1] at h0
  exact nodeSaMfd_det_inv h0

/-- `M_{c(a)}`. -/
abbrev t4kM : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := t4kN t4kMP t4kMQ t4kMR t4kMT

/-- `z ↦ c(a)/z`. -/
abbrev t4kI : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := t4kN t4kIP t4kIQ t4kIR t4kIT

lemma t4kM_eq {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) : t4kM a y = nodeSa_mob (nodeSa_c a) y := by
  rw [t4kN_apply (t4kM_ok ha), nodeSaMfd_mob_eq (nodeSa_c_ne_one ha.1 ha.2)]
  simp only [t4kMP, t4kMQ, t4kMR, t4kMT, t4kc_eq ha.1]

lemma t4kM_symm_eq {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    (t4kM a).symm y = nodeSa_mobInv (nodeSa_c a) y := by
  have h : t4kM a (nodeSa_mobInv (nodeSa_c a) y) = y := by
    rw [t4kM_eq ha, nodeSa_mob_mobInv (nodeSa_c_ne_one ha.1 ha.2) (nodeSa_c_ne_I ha.1 ha.2)]
  rw [← h, Diffeomorph.symm_apply_apply, h]

/-- `I_a(y) = χ⁻¹(c(a)/χ(y))` off `-e₂`, `e₂`. -/
lemma t4kI_of {a : ℂ} (ha : a ∈ t4kΛ) {y : S2} (hy : y ≠ -pt 2) (h0 : nodeU_chart y ≠ 0) :
    t4kI a y = nodeU_chart.symm (nodeSa_c a / nodeU_chart y) := by
  rw [t4kN_apply (t4kI_ok ha), nodeSaMfd_mob_of hy (by simpa [t4kIT, t4kIR] using h0)]
  congr 1
  simp [nodeSaMfd_F, t4kIP, t4kIQ, t4kIR, t4kIT, t4kc_eq ha.1]

lemma t4kI_pt2 {a : ℂ} (ha : a ∈ t4kΛ) : t4kI a (pt 2) = -pt 2 := by
  rw [t4kN_apply (t4kI_ok ha), nodeSaMfd_mob_pole nodeSa_pt2_ne_neg]
  rw [(nodeSa_chi_eq_zero_iff nodeSa_pt2_ne_neg).2 rfl]
  simp [t4kIT]

lemma t4kI_neg {a : ℂ} (ha : a ∈ t4kΛ) : t4kI a (-pt 2) = pt 2 := by
  rw [t4kN_apply (t4kI_ok ha), nodeSaMfd_mob_neg]
  simp [t4kIP, t4kIR, nodeSa_chi_symm_zero]

/-- `I_a` is an involution. -/
lemma t4kI_invol {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) : t4kI a (t4kI a y) = y := by
  by_cases hy : y = -pt 2
  · rw [hy, t4kI_neg ha, t4kI_pt2 ha]
  by_cases h0 : nodeU_chart y = 0
  · have h2 : y = pt 2 := (nodeSa_chi_eq_zero_iff hy).1 h0
    rw [h2, t4kI_pt2 ha, t4kI_neg ha]
  have hc := nodeSa_c_ne_zero a
  rw [t4kI_of ha hy h0, t4kI_of ha (nodeSa_chi_symm_ne _)
    (by rw [nodeSa_chi_chi_symm]; exact div_ne_zero hc h0), nodeSa_chi_chi_symm,
    div_div_cancel₀ hc, nodeSa_chi_symm_chi hy]

end Four

/-! ## 3. The cut-off `b_R ∘ χ` on `S²` -/

section Cut

/-- **The cut-off of the gluing on `S²`**: `y ↦ b_R(χ(y))`, `1` at `-e₂`. -/
def t4kG (R : ℝ) (y : S2) : ℝ :=
  if y = -pt 2 then 1 else nodeSec_b stdCutoff R (nodeU_chart y)

lemma t4kG_of {R : ℝ} {y : S2} (hy : y ≠ -pt 2) :
    t4kG R y = nodeSec_b stdCutoff R (nodeU_chart y) := if_neg hy

lemma t4kG_neg (R : ℝ) : t4kG R (-pt 2) = 1 := if_pos rfl

lemma t4kG_pt2 (R : ℝ) : t4kG R (pt 2) = 0 := by
  rw [t4kG_of nodeSa_pt2_ne_neg, (nodeSa_chi_eq_zero_iff nodeSa_pt2_ne_neg).2 rfl]
  simp [nodeSec_b]

/-- `b_R` is smooth on `ℂ`. -/
lemma t4k_b_contDiff (R : ℝ) : ContDiff ℝ ∞ (nodeSec_b stdCutoff R) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hpos : 0 < Real.exp (-2 * Real.pi * (R / 2 + 2)) := Real.exp_pos _
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hpos] with w' hw'
    exact nodeSec_b_eq_zero isCutoff_stdCutoff
      (by rw [Metric.mem_ball, dist_zero_right] at hw'; exact hw'.le)
  · exact nodeSec_contDiffAt_b isCutoff_stdCutoff hw

/-- Near `-e₂`, `|χ| > e^{-πR}` and `y ≠ e₂`. -/
lemma t4k_ev_neg (r : ℝ) :
    ∀ᶠ y : S2 in 𝓝 (-pt 2), y = -pt 2 ∨ (y ≠ -pt 2 ∧ y ≠ pt 2 ∧ r < ‖nodeU_chart y‖) := by
  have hs : (-pt 2 : S2) ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
  have hc : ContinuousAt sig (-pt 2) := sig.continuousAt hs
  have hpos : 0 < (max r 1)⁻¹ := inv_pos.2 (lt_max_of_lt_right one_pos)
  have h1 : ∀ᶠ y in 𝓝 (-pt 2 : S2), ‖sig y‖ < (max r 1)⁻¹ := by
    have h0 : ‖sig (-pt 2)‖ < (max r 1)⁻¹ := by rw [nodeSa_sig_neg_pt2, norm_zero]; exact hpos
    exact hc.norm.eventually (Iio_mem_nhds h0)
  filter_upwards [h1, sig.open_source.mem_nhds hs] with y hy hys
  by_cases hy' : y = -pt 2
  · exact Or.inl hy'
  have h2 : y ≠ pt 2 := (mem_sig_source_iff y).1 hys
  refine Or.inr ⟨hy', h2, ?_⟩
  rw [nodeSa_sig_eq_inv hy' h2, norm_inv] at hy
  have h0 : nodeU_chart y ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hy').1 h)
  have hn : 0 < ‖nodeU_chart y‖ := norm_pos_iff.2 h0
  have hm : 0 < max r 1 := lt_max_of_lt_right one_pos
  have : max r 1 < ‖nodeU_chart y‖ := by
    rw [inv_lt_inv₀ hn hm] at hy; exact hy
  exact (le_max_left r 1).trans_lt this

/-- **`t4kG R` is smooth.** -/
theorem t4kG_contMDiff (R : ℝ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (t4kG R) := by
  intro y
  by_cases hy : y = -pt 2
  · subst hy
    refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [t4k_ev_neg (Real.exp (-Real.pi * R))] with y' hy'
    rcases hy' with h | ⟨h1, h2, h3⟩
    · rw [h, t4kG_neg]
    · rw [t4kG_of h1, nodeSec_b_eq_one isCutoff_stdCutoff
        (fun h => by rw [h, norm_zero] at h3; exact (Real.exp_pos _).not_ge h3.le) h3.le]
  · have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞
        (fun y' => nodeSec_b stdCutoff R (nodeU_chart y')) y :=
      (contMDiffAt_iff_contDiffAt.2 (t4k_b_contDiff R).contDiffAt).comp y
        (contMDiffAt_holChart (-1) (by norm_num) hys)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [nodeU_chart.open_source.mem_nhds hys] with y' hy'
    exact t4kG_of ((nodeSa_mem_chi_source_iff y').1 hy')

/-- **`t4kG R` vanishes near `e₂`.** -/
theorem t4kG_eventually_zero (R : ℝ) : ∀ᶠ y in 𝓝 (pt 2 : S2), t4kG R y = 0 := by
  have hys : (pt 2 : S2) ∈ nodeU_chart.source :=
    (nodeSa_mem_chi_source_iff _).2 nodeSa_pt2_ne_neg
  have hc : ContinuousAt nodeU_chart (pt 2) := nodeU_chart.continuousAt hys
  have hpos : 0 < Real.exp (-2 * Real.pi * (R / 2 + 2)) := Real.exp_pos _
  have h0 : nodeU_chart (pt 2) = 0 := (nodeSa_chi_eq_zero_iff nodeSa_pt2_ne_neg).2 rfl
  have h1 : ∀ᶠ y in 𝓝 (pt 2 : S2), nodeU_chart y ∈ Metric.ball (0 : ℂ)
      (Real.exp (-2 * Real.pi * (R / 2 + 2))) :=
    hc.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds _ hpos)
  filter_upwards [h1, nodeU_chart.open_source.mem_nhds hys] with y hy hys'
  rw [t4kG_of ((nodeSa_mem_chi_source_iff y).1 hys')]
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact nodeSec_b_eq_zero isCutoff_stdCutoff hy.le

/-- `t4kG R` as a smooth map. -/
def t4kGs (R : ℝ) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := ⟨t4kG R, t4kG_contMDiff R⟩

end Cut

end GWMemoir

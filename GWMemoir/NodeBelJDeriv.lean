import GWMemoir.NodeBelQSmooth

/-!
# The z-derivatives of ψ_{μ_t} are C^∞ in t

For s > 2, m > s + 2 and μ supported in a closed disc, ψ_μ = z + C h̃_μ with h_μ ∈ H^s
(`GWMemoir.NodeBelDiff`), and t ↦ h_{μ_t} is C^∞ into H^s for a smooth family μ_t
(`nodeBelQ_hsol_smooth`).

* `nodeBelJ_dir n v f` = ∂_{v 0} ⋯ ∂_{v (n-1)} f; `nodeBelJ_dir_eq`: for f of class C^n it is
  D^n f(w)(v). `nodeBelJ_dir_cauchyT`: ∂_{v 0} ⋯ ∂_{v (n-1)} (C h) = C(∂_{v 0} ⋯ ∂_{v (n-1)} h)
  for h of class C^n with compact support (iterating `nodeBel_fderiv_cauchyT`).
* `nodeBelJ_lam`: for n + 1 < s, x ↦ C(cut · D^n x̃(v)) as a bounded linear map from H^s to the
  bounded continuous functions on ℂ with the sup norm (bound S_n·∏|v_i|·K_{R+1}, from the Sobolev
  bound on D^n x̃); `nodeBelJ_lam_eq`: it is D^n(C x̃)(v) on x with x̃ supported in the disc.
* **`nodeBelJ_psi_deriv_smooth_partial`** (item 1): for n + 1 < s and v ∈ ℂⁿ,
  t ↦ D^n_z(ψ_{μ_t} - z)(·)(v) is C^∞ from (-1, 1) into the bounded continuous functions with
  the sup norm; it is `nodeBelJ_lam` applied to t ↦ h_{μ_t}.
* `nodeBelJ_psi_deriv_cont_partial`: (t, z) ↦ D^n_z(ψ_{μ_t} - z)(z)(v) is jointly continuous on
  (-1, 1) × ℂ.
* **`nodeBelJ_step7_deriv_partial`**: the same for a jointly smooth family K_t on S², each j
  outside χ⁻¹ of a disc.
* Witness `nodeBelJ_witness_concl` (s = 7/2, m = 6, n = 2; the family with chart forms
  k_{sin t · μ₀(z)}).

The order n is limited by n + 1 < s for a given s, and the smallness δ depends on (s, m).
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold NNReal SchwartzMap BoundedContinuousFunction
open Set Function Filter Metric Complex

noncomputable section

namespace GWMemoir

variable {s : ℝ≥0}

/-! ## 1. Iterated directional derivatives and the Cauchy transform -/

/-- The iterated directional derivative `∂_{v 0} ⋯ ∂_{v (n-1)} f`. -/
def nodeBelJ_dir : (n : ℕ) → (Fin n → ℂ) → (ℂ → ℂ) → ℂ → ℂ
  | 0, _, f => f
  | n + 1, v, f => fun w => fderiv ℝ (nodeBelJ_dir n (Fin.tail v) f) w (v 0)

/-- For `f` of class `C^n`, the iterated directional derivative is `D^n f(w)(v)`. -/
lemma nodeBelJ_dir_eq {n : ℕ} {f : ℂ → ℂ} (hf : ContDiff ℝ n f) (v : Fin n → ℂ) (w : ℂ) :
    nodeBelJ_dir n v f w = iteratedFDeriv ℝ n f w v := by
  induction n generalizing w with
  | zero => simp [nodeBelJ_dir]
  | succ n ih =>
    have e : nodeBelJ_dir n (Fin.tail v) f = fun y => iteratedFDeriv ℝ n f y (Fin.tail v) :=
      funext fun y => ih (hf.of_le (by exact_mod_cast Nat.le_succ n)) _ y
    rw [(hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
      w).iteratedFDeriv_succ_apply_left']
    simp only [nodeBelJ_dir, e]

lemma nodeBelJ_dir_contDiff {n k : ℕ} {f : ℂ → ℂ} (hf : ContDiff ℝ (n + k : ℕ) f)
    (v : Fin n → ℂ) : ContDiff ℝ k (nodeBelJ_dir n v f) := by
  have e : nodeBelJ_dir n v f = fun w => iteratedFDeriv ℝ n f w v :=
    funext fun w => nodeBelJ_dir_eq (hf.of_le (by exact_mod_cast Nat.le_add_right n k)) v w
  rw [e]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℂ) ℂ v).contDiff.comp
    (hf.iteratedFDeriv_right (by norm_cast; omega))

lemma nodeBelJ_dir_supp {n : ℕ} {f : ℂ → ℂ} (hf : ContDiff ℝ n f) (v : Fin n → ℂ) :
    support (nodeBelJ_dir n v f) ⊆ tsupport f := fun w hw => by
  rw [mem_support, nodeBelJ_dir_eq hf] at hw
  apply support_iteratedFDeriv_subset (𝕜 := ℝ) n
  rw [mem_support]
  intro h
  exact hw (by simp [h])

/-- **`∂_{v 0} ⋯ ∂_{v (n-1)} (C h) = C(∂_{v 0} ⋯ ∂_{v (n-1)} h)`** for `h` of class `C^n` with
compact support. -/
lemma nodeBelJ_dir_cauchyT {n : ℕ} {h : ℂ → ℂ} (hh : ContDiff ℝ n h) (hc : HasCompactSupport h)
    (v : Fin n → ℂ) (z : ℂ) :
    nodeBelJ_dir n v (cauchyT nodeBel_Jc h) z = cauchyT nodeBel_Jc (nodeBelJ_dir n v h) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have hh' : ContDiff ℝ n h := hh.of_le (by exact_mod_cast Nat.le_succ n)
    have e : nodeBelJ_dir n (Fin.tail v) (cauchyT nodeBel_Jc h) =
        cauchyT nodeBel_Jc (nodeBelJ_dir n (Fin.tail v) h) :=
      funext fun y => ih hh' _ y
    have h1 : ContDiff ℝ 1 (nodeBelJ_dir n (Fin.tail v) h) :=
      nodeBelJ_dir_contDiff (k := 1) hh _
    have h2 : HasCompactSupport (nodeBelJ_dir n (Fin.tail v) h) :=
      hc.mono' (nodeBelJ_dir_supp hh' _)
    simp only [nodeBelJ_dir]
    rw [e, nodeBel_fderiv_cauchyT h1 h2]


/-! ## 2. `x ↦ C(cut · D^n x̃(v))` as a bounded linear map -/

/-- The cut-off `n`-th derivative `w ↦ cut(w) · D^n x̃(w)(v)` of `x ∈ H^s`. -/
def nodeBelJ_cr (s : ℝ≥0) (R : ℝ) (n : ℕ) (v : Fin n → ℂ) (x : nodeBel_H s) (w : ℂ) : ℂ :=
  (nodeBelQ_cut R w : ℂ) * iteratedFDeriv ℝ n (nodeBel_rep s x) w v

lemma nodeBelJ_cr_cont {n : ℕ} (hs : (n : ℝ) + 1 < s) (R : ℝ) (v : Fin n → ℂ)
    (x : nodeBel_H s) : Continuous (nodeBelJ_cr s R n v x) :=
  (Complex.continuous_ofReal.comp (nodeBelQ_cut_cont R)).mul
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℂ) ℂ v).continuous.comp
      ((nodeBel_sobolev_partial hs x).1.continuous_iteratedFDeriv le_rfl))

lemma nodeBelJ_cr_supp (R : ℝ) {n : ℕ} (v : Fin n → ℂ) (x : nodeBel_H s) :
    support (nodeBelJ_cr s R n v x) ⊆ closedBall 0 (R + 1) := fun w hw => by
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hw (by simp [nodeBelJ_cr, nodeBelQ_cut_zero (lt_of_not_ge h)])

lemma nodeBelJ_cr_cs (R : ℝ) {n : ℕ} (v : Fin n → ℂ) (x : nodeBel_H s) :
    HasCompactSupport (nodeBelJ_cr s R n v x) :=
  nodeBel_hasCompactSupport_of_support (nodeBelJ_cr_supp R v x)

lemma nodeBelJ_cr_le {n : ℕ} (hs : (n : ℝ) + 1 < s) (R : ℝ) (v : Fin n → ℂ)
    (x : nodeBel_H s) (w : ℂ) :
    ‖nodeBelJ_cr s R n v x w‖ ≤ nodeBel_sobC s n * (∏ i, ‖v i‖) * ‖x‖ := by
  rw [nodeBelJ_cr, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := ((iteratedFDeriv ℝ n (nodeBel_rep s x) w).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((nodeBel_sobolev_partial hs x).2.2 n le_rfl w)
      (Finset.prod_nonneg fun i _ => norm_nonneg (v i)))
  calc |nodeBelQ_cut R w| * ‖iteratedFDeriv ℝ n (nodeBel_rep s x) w v‖
      ≤ 1 * (nodeBel_sobC s n * ‖x‖ * ∏ i, ‖v i‖) :=
        mul_le_mul (nodeBelQ_cut_le R w) h1 (norm_nonneg _) zero_le_one
    _ = _ := by ring

lemma nodeBelJ_rep_add (hs : 1 < (s : ℝ)) (x y : nodeBel_H s) :
    nodeBel_rep s (x + y) = nodeBel_rep s x + nodeBel_rep s y :=
  funext (nodeBel_rep_add hs x y)

lemma nodeBelJ_rep_smul (c : ℂ) (x : nodeBel_H s) :
    nodeBel_rep s (c • x) = c • nodeBel_rep s x :=
  funext fun w => by rw [nodeBel_rep_smul]; rfl

/-- `C(cut · D^n x̃(v))` as a bounded continuous function. -/
def nodeBelJ_lamF {n : ℕ} (hs : (n : ℝ) + 1 < s) (R : ℝ) (v : Fin n → ℂ) (x : nodeBel_H s) :
    ℂ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨cauchyT nodeBel_Jc (nodeBelJ_cr s R n v x),
      nodeBel_continuous_cauchyT (nodeBelJ_cr_cont hs R v x) (nodeBelJ_cr_cs R v x)⟩
    (2 * (nodeBel_sobC s n * (∏ i, ‖v i‖) * ‖x‖ * nodeBel_KR (R + 1))) fun z w => by
      have h := fun z => nodeBel_norm_cauchyT_le (nodeBelJ_cr_supp R v x)
        (nodeBelJ_cr_le hs R v x) z
      change dist (cauchyT nodeBel_Jc (nodeBelJ_cr s R n v x) z)
        (cauchyT nodeBel_Jc (nodeBelJ_cr s R n v x) w) ≤ _
      rw [dist_eq_norm]
      linarith [norm_sub_le (cauchyT nodeBel_Jc (nodeBelJ_cr s R n v x) z)
        (cauchyT nodeBel_Jc (nodeBelJ_cr s R n v x) w), h z, h w]

lemma nodeBelJ_lamF_apply {n : ℕ} (hs : (n : ℝ) + 1 < s) (R : ℝ) (v : Fin n → ℂ)
    (x : nodeBel_H s) (z : ℂ) :
    nodeBelJ_lamF hs R v x z = cauchyT nodeBel_Jc (nodeBelJ_cr s R n v x) z := rfl

/-- **`x ↦ C(cut · D^n x̃(v))` is a bounded linear map from `H^s` to the bounded continuous
functions with the sup norm**, for `n + 1 < s`. -/
def nodeBelJ_lam {n : ℕ} (hs : (n : ℝ) + 1 < s) (R : ℝ) (v : Fin n → ℂ) :
    nodeBel_H s →L[ℂ] (ℂ →ᵇ ℂ) :=
  have hs1 : 1 < (s : ℝ) := by have := n.cast_nonneg (α := ℝ); linarith
  have hC := fun x : nodeBel_H s => ((nodeBel_sobolev_partial hs x).1.contDiffAt (x := ·))
  LinearMap.mkContinuous
    { toFun := nodeBelJ_lamF hs R v
      map_add' := fun x y => by
        ext z
        rw [BoundedContinuousFunction.add_apply, nodeBelJ_lamF_apply, nodeBelJ_lamF_apply,
          nodeBelJ_lamF_apply, nodeBel_cauchyT_add' (nodeBelJ_cr_cont hs R v x)
            (nodeBelJ_cr_cs R v x) (nodeBelJ_cr_cont hs R v y) (nodeBelJ_cr_cs R v y)]
        congr 1; funext w
        simp only [nodeBelJ_cr, nodeBelJ_rep_add hs1, iteratedFDeriv_add_apply (hC x w) (hC y w),
          add_apply]
        ring
      map_smul' := fun c x => by
        ext z
        rw [BoundedContinuousFunction.smul_apply, nodeBelJ_lamF_apply, nodeBelJ_lamF_apply,
          RingHom.id_apply, smul_eq_mul, ← nodeBel_cauchyT_smul']
        congr 1; funext w
        simp only [nodeBelJ_cr, nodeBelJ_rep_smul, iteratedFDeriv_const_smul_apply (hC x w),
          smul_apply, smul_eq_mul]
        ring }
    (nodeBel_sobC s n * (∏ i, ‖v i‖) * nodeBel_KR (R + 1)) fun x => by
      refine (BoundedContinuousFunction.norm_le (by
        have := nodeBel_sobC_nonneg s n; have := nodeBel_KR_nonneg (R + 1)
        have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (v i)
        positivity)).2 fun z => ?_
      refine (nodeBel_norm_cauchyT_le (nodeBelJ_cr_supp R v x) (nodeBelJ_cr_le hs R v x)
        z).trans ?_
      change nodeBel_sobC s n * (∏ i, ‖v i‖) * ‖x‖ * nodeBel_KR (R + 1) ≤ _
      rw [mul_right_comm]

lemma nodeBelJ_lam_apply {n : ℕ} (hs : (n : ℝ) + 1 < s) (R : ℝ) (v : Fin n → ℂ)
    (x : nodeBel_H s) (z : ℂ) :
    nodeBelJ_lam hs R v x z = cauchyT nodeBel_Jc (nodeBelJ_cr s R n v x) z := rfl

/-- On `x` with representative supported in the disc of radius `R`, the cutoff is invisible:
`C(cut · D^n x̃(v)) = D^n(C x̃)(v)`. -/
lemma nodeBelJ_lam_eq {n : ℕ} (hs : (n : ℝ) + 1 < s) {R : ℝ} (v : Fin n → ℂ)
    {x : nodeBel_H s} (hx : support (nodeBel_rep s x) ⊆ closedBall 0 R) (z : ℂ) :
    nodeBelJ_lam hs R v x z = iteratedFDeriv ℝ n (cauchyT nodeBel_Jc (nodeBel_rep s x)) z v := by
  have hC := (nodeBel_sobolev_partial hs x).1
  have hc := nodeBel_hasCompactSupport_of_support hx
  have hCT : ContDiff ℝ n (cauchyT nodeBel_Jc (nodeBel_rep s x)) :=
    hc.contDiff_convolution_right (cmulL nodeBel_Jc) locallyIntegrable_cauchyKer hC
  have hT : tsupport (nodeBel_rep s x) ⊆ closedBall 0 R :=
    closure_minimal hx isClosed_closedBall
  rw [← nodeBelJ_dir_eq hCT, nodeBelJ_dir_cauchyT hC hc, nodeBelJ_lam_apply]
  congr 1; funext w
  rw [nodeBelJ_dir_eq hC]
  by_cases hw : w ∈ support (fun w => iteratedFDeriv ℝ n (nodeBel_rep s x) w v)
  · have hw' : w ∈ support (iteratedFDeriv ℝ n (nodeBel_rep s x)) := by
      rw [mem_support]; intro h; exact hw (by simp [h])
    have := hT (support_iteratedFDeriv_subset (𝕜 := ℝ) n hw')
    rw [mem_closedBall, dist_zero_right] at this
    rw [nodeBelJ_cr, nodeBelQ_cut_one this, Complex.ofReal_one, one_mul]
  · rw [nodeBelJ_cr, notMem_support.1 hw, mul_zero]


/-! ## 3. `t ↦ D^n_z ψ_{μ_t}` is `C^∞` into the sup norm -/

/-- **Item 1: the `z`-derivatives of `ψ_{μ_t}` are `C^∞` in `t` into the sup norm.** Let `s > 2`,
`m > s + 2` and `R` be given. There is `δ > 0` with the following property. Let `F` be smooth on
`ℝ × ℂ` and zero for `‖z‖ > R`, with Schwartz maps `μ_t = F(t, ·)` and `‖μ_t‖_{C^m} < δ` on
`[-1, 1]`. Then for every `n` with `n + 1 < s` and every `v ∈ ℂⁿ` there is a `C^∞` map `Ψ` from
`(-1, 1)` to the bounded continuous functions on `ℂ` with the sup norm, with
`Ψ(t)(z) = D^n_z(ψ_{μ_t} - z)(z)(v)`. It is `t ↦ C(cut · D^n h̃_{μ_t}(v))`, a bounded linear map
applied to the `C^∞` curve `t ↦ h_{μ_t}` in `H^s`. -/
theorem nodeBelJ_psi_deriv_smooth_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∀ n : ℕ, (n : ℝ) + 1 < s → ∀ v : Fin n → ℂ,
          ∃ Ψ : ℝ → ℂ →ᵇ ℂ, ContDiffOn ℝ ∞ Ψ (Ioo (-1 : ℝ) 1) ∧
            ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ z,
              Ψ t z = iteratedFDeriv ℝ n (fun z => nodeBel_psi s (μ t) z - z) z v := by
  have hs1 : 1 < (s : ℝ) := by linarith
  refine ⟨nodeBel_d0 s m R, nodeBel_d0_pos s m R, fun F hF hR μ hμ hμδ n hn v => ?_⟩
  have e : ∀ t ∈ Icc (-1 : ℝ) 1, μ t = nodeBelP_sl hF hR t := fun t ht =>
    SchwartzMap.ext fun z => by rw [hμ t ht]; rfl
  have hδ : ∀ t ∈ Ioo (-1 : ℝ) 1, nodeBel_Cm m (nodeBelP_sl hF hR t) ≤ nodeBel_d0 s m R :=
    fun t ht => by
      rw [← e t (Ioo_subset_Icc_self ht)]; exact (hμδ t (Ioo_subset_Icc_self ht)).le
  have hx := nodeBelQ_hsol_smooth hm hF hR hδ
  refine ⟨fun t => nodeBelJ_lam hn R v (nodeBel_hsol s (nodeBelP_sl hF hR t)),
    ((nodeBelJ_lam hn R v).restrictScalars ℝ).contDiff.comp_contDiffOn hx, fun t ht z => ?_⟩
  have ep : (fun z => nodeBel_psi s (μ t) z - z) =
      cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s (μ t))) :=
    funext fun z => by rw [nodeBel_psi, add_sub_cancel_left]
  rw [ep, e t (Ioo_subset_Icc_self ht), nodeBelJ_lam_eq hn v (nodeBel_support_rep_hsol hs1 hm
    (nodeBelP_tsupport hR rfl) (hδ t ht))]

/-- **Joint continuity of the `z`-derivatives**: under the hypotheses of
`nodeBelJ_psi_deriv_smooth_partial`, for `n + 1 < s` and `v ∈ ℂⁿ`,
`(t, z) ↦ D^n_z(ψ_{μ_t} - z)(z)(v)` is continuous on `(-1, 1) × ℂ`; for `n = 0` this is
`(t, z) ↦ ψ_{μ_t}(z) - z`. -/
theorem nodeBelJ_psi_deriv_cont_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∀ n : ℕ, (n : ℝ) + 1 < s → ∀ v : Fin n → ℂ,
          ContinuousOn (fun p : ℝ × ℂ =>
            iteratedFDeriv ℝ n (fun z => nodeBel_psi s (μ p.1) z - z) p.2 v)
            (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨δ, hδ, H⟩ := nodeBelJ_psi_deriv_smooth_partial hs hm R
  refine ⟨δ, hδ, fun F hF hR μ hμ hμδ n hn v => ?_⟩
  obtain ⟨Ψ, hΨ, hΨe⟩ := H F hF hR μ hμ hμδ n hn v
  have hc : ContinuousOn (fun p : ℝ × ℂ => Ψ p.1 p.2) (Ioo (-1 : ℝ) 1 ×ˢ univ) :=
    continuous_eval.comp_continuousOn
      ((hΨ.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
        continuous_snd.continuousOn)
  exact hc.congr fun p hp => (hΨe p.1 hp.1 p.2).symm

/-- **The same for a family on `S²`.** Let `s > 2`, `m > s + 2` and `R` be given. There is
`δ > 0` with the following property. Let `t ↦ K_t` be a jointly smooth family of almost complex
structures on `S²`, each `j` outside `χ⁻¹` of the disc of radius `R`, and let the Schwartz maps
`μ_t = μ_{k_t}` have `‖μ_t‖_{C^m} < δ` on `[-1, 1]`. Then for `n + 1 < s` and `v ∈ ℂⁿ`,
`t ↦ D^n_z(ψ_{μ_t} - z)(·)(v)` is `C^∞` from `(-1, 1)` into the bounded continuous functions with
the sup norm. -/
theorem nodeBelJ_step7_deriv_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K →
      (∀ t, ∀ y : S2, y ≠ -pt 2 → R < ‖nodeU_chart y‖ → (K t).J y = jStdMap y) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ),
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∀ n : ℕ, (n : ℝ) + 1 < s → ∀ v : Fin n → ℂ,
          ∃ Ψ : ℝ → ℂ →ᵇ ℂ, ContDiffOn ℝ ∞ Ψ (Ioo (-1 : ℝ) 1) ∧
            ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ z,
              Ψ t z = iteratedFDeriv ℝ n (fun z => nodeBel_psi s (μ t) z - z) z v := by
  obtain ⟨δ, hδ, H⟩ := nodeBelJ_psi_deriv_smooth_partial hs hm R
  refine ⟨δ, hδ, fun K hK hKR μ hμ hμδ => ?_⟩
  have hfar := nodeBelF_far hKR
  have hF := nodeBelK_contDiff_muK (nodeBelF_kChart_smooth hK)
    (fun p => nodeBelK_orient (hfar p.1) p.2)
  have hFR : ∀ t z, R < ‖z‖ → nodeBel_muK (nodeBel_kChart (K (t, z).1) (t, z).2) = 0 :=
    fun t z hz => by
      change nodeBel_muK (nodeBel_kChart (K t) z) = 0
      rw [hfar t z hz, nodeBel_muK_Jc]
  exact H _ hF hFR μ hμ hμδ

/-! ## 4. Witness -/

/-- **Witness for the conclusion** of `nodeBelJ_step7_deriv_partial` (`s = 7/2`, `m = 6`,
`R = 2`, so `n ≤ 2`): there is a jointly smooth family `K_t` on `S²` (chart forms
`k_{sin t · μ₀(z)}`, `μ̇_0 ≠ 0`) for which `t ↦ D²_z(ψ_{μ_t} - z)(·)(v)` is `C^∞` into the sup
norm for every `v ∈ ℂ²`. -/
lemma nodeBelJ_witness_concl :
    ∃ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K ∧
      ∃ μ ν : ℝ → 𝓢(ℂ, ℂ), (∀ t, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) ∧
        (∀ t, ⇑(ν t) = fun z =>
          nodeBelP_dt (fun p => nodeBel_muK (nodeBel_kChart (K p.1) p.2)) (t, z)) ∧
        ν 0 ≠ 0 ∧ ∀ v : Fin 2 → ℂ,
          ∃ Ψ : ℝ → ℂ →ᵇ ℂ, ContDiffOn ℝ ∞ Ψ (Ioo (-1 : ℝ) 1) ∧
            ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ z,
              Ψ t z = iteratedFDeriv ℝ 2 (fun z => nodeBel_psi (7 / 2) (μ t) z - z) z v := by
  have h72 : ((7 / 2 : ℝ≥0) : ℝ) = 7 / 2 := by norm_num
  obtain ⟨δ, hδ, H⟩ := nodeBelJ_step7_deriv_partial (s := 7 / 2) (m := 6)
    (by rw [h72]; norm_num) (by rw [h72]; norm_num) 2
  obtain ⟨K, hK, hKR, μ, ν, hμ, hν, hC, h0⟩ := nodeBelF_witness hδ
  exact ⟨K, hK, μ, ν, hμ, hν, h0, H K hK hKR μ (fun t _ => hμ t) (fun t _ => hC t) 2
    (by rw [h72]; norm_num)⟩

end GWMemoir

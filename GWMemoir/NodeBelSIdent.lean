import GWMemoir.NodeBelIJoint

/-!
# ψ_μ across Sobolev orders, and joint C^k for every k

The solution h_μ^{(s)} ∈ H^s of h − K_μBh = μ represents, in L², a solution of f − μBf = μ
(`nodeBelS_eq_L2`). For ‖μ‖_∞ < 1 that solution is unique (`nodeBel_beltrami_unique_partial`).

* **`nodeBelS_real_eq`**: for μ small at the orders s and s′, h_μ^{(s)} and h_μ^{(s′)} give the
  same element of L².
* **`nodeBelS_psi_indep_partial`**: for 1 < s, s′ and μ supported in a disc with
  ‖μ‖_{C^m} ≤ δ₀(s, m, R) and ‖μ‖_{C^{m′}} ≤ δ₀(s′, m′, R), the continuous representatives of
  h_μ^{(s)} and h_μ^{(s′)} coincide, so ψ_μ^{(s)} = ψ_μ^{(s′)}.
* **`nodeBelS_joint_k_partial`**: for s > 2, m > s + 2, R and every k there are m_k ≥ m and
  δ_k > 0 such that, for a smooth family μ_t = F(t, ·) zero outside the disc with
  ‖μ_t‖_{C^{m_k}} < δ_k on [−1, 1], (t, z) ↦ ψ_{μ_t}(z) is C^k on (−1, 1) × ℂ and
  (t, y) ↦ Φ_t(y) is C^k on (−1, 1) × S², with ψ at the order s. The order s_k = k + 3 is used
  and identified with s.
* Witness `nodeBelS_witness_concl`: for every k, a family sin t · μ₀ with μ₀ ≠ 0.

The smallness δ_k and the order m_k depend on k; a bound uniform in k is not shown here.
-/

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped Topology ContDiff Manifold NNReal SchwartzMap
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. `ψ_μ` does not depend on the Sobolev order -/

/-- The `H^s` Beltrami equation read in `L²`: `f - μ·Bf = μ` for `f` the function of `h_μ`. -/
lemma nodeBelS_eq_L2 {s : ℝ≥0} {μ : 𝓢(ℂ, ℂ)}
    (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1) :
    nodeBel_real s (nodeBel_hsol s μ) - nodeBel_M (nodeBel_schwL μ)
      (nodeBel_B (nodeBel_real s (nodeBel_hsol s μ))) = μ.toLp 2 volume := by
  have := congrArg (nodeBel_real s) (nodeBel_RH_spec_partial hK (nodeBel_ofSchwartz s μ))
  rw [map_sub, nodeBel_real_MulH_partial, ← nodeBel_real_B_partial,
    nodeBel_real_ofSchwartz] at this
  exact this

lemma nodeBelS_Cm_mono {m m' : ℕ} (h : m ≤ m') (μ : 𝓢(ℂ, ℂ)) :
    nodeBel_Cm m μ ≤ nodeBel_Cm m' μ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => apply_nonneg _ _

lemma nodeBelS_schwL_le (m : ℕ) (μ : 𝓢(ℂ, ℂ)) : ‖nodeBel_schwL μ‖ ≤ nodeBel_Cm m μ :=
  SchwartzMap.norm_toLp_top_le.trans (Finset.single_le_sum
    (f := fun i => SchwartzMap.seminorm ℝ 0 i μ) (fun _ _ => apply_nonneg _ _)
    (Finset.mem_range.2 (Nat.succ_pos m)))

lemma nodeBelS_d0_le (s : ℝ≥0) (m : ℕ) (R : ℝ) : nodeBel_d0 s m R ≤ 1 / 2 := by
  have := nodeBel_Aq_nonneg s m R
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- **The `L²` solutions agree across orders**: for `‖μ‖_∞ < 1` and `μ` small at both orders,
`h_μ^{(s)}` and `h_μ^{(s')}` represent the same function in `L²`, by uniqueness in `L²`. -/
theorem nodeBelS_real_eq {s s' : ℝ≥0} {μ : 𝓢(ℂ, ℂ)} (hμ : ‖nodeBel_schwL μ‖ < 1)
    (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1)
    (hK' : 2 ^ ((s' : ℝ) / 2) * ‖nodeBel_mulK s' μ‖ < 1) :
    nodeBel_real s (nodeBel_hsol s μ) = nodeBel_real s' (nodeBel_hsol s' μ) :=
  (nodeBel_beltrami_unique_partial hμ (μ.toLp 2 volume)).unique (nodeBelS_eq_L2 hK)
    (nodeBelS_eq_L2 hK')

/-- **`ψ_μ` does not depend on the Sobolev order.** Let `1 < s, s'`, `m > s + 2`, `m' > s' + 2`
and `μ` supported in the disc of radius `R` with `‖μ‖_{C^m} ≤ δ₀(s, m, R)` and
`‖μ‖_{C^{m'}} ≤ δ₀(s', m', R)`. Then the continuous representatives of `h_μ^{(s)}` and
`h_μ^{(s')}` coincide, and so do `ψ_μ^{(s)}` and `ψ_μ^{(s')}`. -/
theorem nodeBelS_psi_indep_partial {s s' : ℝ≥0} (hs : 1 < (s : ℝ)) (hs' : 1 < (s' : ℝ))
    {m m' : ℕ} (hm : (s : ℝ) + 2 < m) (hm' : (s' : ℝ) + 2 < m') {R : ℝ} {μ : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hC : nodeBel_Cm m μ ≤ nodeBel_d0 s m R)
    (hC' : nodeBel_Cm m' μ ≤ nodeBel_d0 s' m' R) :
    nodeBel_rep s (nodeBel_hsol s μ) = nodeBel_rep s' (nodeBel_hsol s' μ) ∧
      nodeBel_psi s μ = nodeBel_psi s' μ := by
  have hμ : ‖nodeBel_schwL μ‖ < 1 := by
    linarith [nodeBelS_schwL_le m μ, nodeBelS_d0_le s m R]
  have h1 := (nodeBel_sobolev_partial (m := 0) (by simpa using hs) (nodeBel_hsol s μ)).2.1
  have h2 := (nodeBel_sobolev_partial (m := 0) (by simpa using hs') (nodeBel_hsol s' μ)).2.1
  rw [nodeBelS_real_eq hμ (nodeBel_q_lt hm hμR hC) (nodeBel_q_lt hm' hμR hC')] at h1
  have e := (Continuous.ae_eq_iff_eq volume (nodeBel_continuous_rep hs _)
    (nodeBel_continuous_rep hs' _)).1 (h1.symm.trans h2)
  refine ⟨e, funext fun z => ?_⟩
  rw [nodeBel_psi, nodeBel_psi, e]


/-! ## 2. Joint `C^k` for every `k`, with smallness depending on `k` -/

/-- **Joint `C^k` of `ψ_{μ_t}` and `Φ_t` for every `k`.** Let `s > 2`, `m > s + 2` and `R` be
given. For every `k` there are `m_k ≥ m` and `δ_k > 0` with the following property. Let `F` be
smooth on `ℝ × ℂ` and zero for `‖z‖ > R`, with Schwartz maps `μ_t = F(t, ·)` and
`‖μ_t‖_{C^{m_k}} < δ_k` on `[-1, 1]`. Then `(t, z) ↦ ψ_{μ_t}(z)` is `C^k` on `(-1, 1) × ℂ` and
`(t, y) ↦ Φ_t(y)` is `C^k` on `(-1, 1) × S²` (both with `ψ` computed at the order `s`). The
proof works at the order `s_k = k + 3`, where `k + 1 < s_k`, and identifies `ψ^{(s_k)}` with
`ψ^{(s)}` (`nodeBelS_psi_indep_partial`). -/
theorem nodeBelS_joint_k_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) (k : ℕ) :
    ∃ mk : ℕ, m ≤ mk ∧ ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F →
      (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm mk (μ t) < δ) →
        ContDiffOn ℝ k (fun p : ℝ × ℂ => nodeBel_psi s (μ p.1) p.2)
            (Ioo (-1 : ℝ) 1 ×ˢ univ) ∧
          ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) k
            (fun p : ℝ × S2 => nodeKT_lift (nodeBel_N (nodeBel_psi s (μ p.1))) p.2)
            (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  set sk : ℝ≥0 := (k : ℝ≥0) + 3
  have hsk : (sk : ℝ) = k + 3 := by simp [sk]
  set mk := max m (k + 6)
  have hmk : (sk : ℝ) + 2 < mk := by
    rw [hsk]; have : ((k + 6 : ℕ) : ℝ) ≤ mk := by exact_mod_cast le_max_right m (k + 6)
    push_cast at this; linarith
  have hs2 : 2 < (sk : ℝ) := by rw [hsk]; have := k.cast_nonneg (α := ℝ); linarith
  have hk : (k : ℝ) + 1 < sk := by rw [hsk]; linarith
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBelJC_psi_joint_partial hs2 hmk R
  obtain ⟨δ₂, hδ₂, H₂⟩ := nodeBelI_Phi_joint_partial hs2 hmk R
  refine ⟨mk, le_max_left _ _, min (min δ₁ δ₂) (min (nodeBel_d0 sk mk R) (nodeBel_d0 s m R)),
    lt_min (lt_min hδ₁ hδ₂) (lt_min (nodeBel_d0_pos _ _ _) (nodeBel_d0_pos _ _ _)),
    fun F hF hR μ hμ hμδ => ?_⟩
  have hl : ∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm mk (μ t) < min δ₁ δ₂ ∧
      nodeBel_Cm mk (μ t) < nodeBel_d0 sk mk R ∧ nodeBel_Cm mk (μ t) < nodeBel_d0 s m R :=
    fun t ht => by
      have := hμδ t ht
      exact ⟨lt_of_lt_of_le this (min_le_left _ _),
        lt_of_lt_of_le this ((min_le_right _ _).trans (min_le_left _ _)),
        lt_of_lt_of_le this ((min_le_right _ _).trans (min_le_right _ _))⟩
  have e : ∀ t ∈ Ioo (-1 : ℝ) 1, nodeBel_psi s (μ t) = nodeBel_psi sk (μ t) := fun t ht =>
    have ht' := Ioo_subset_Icc_self ht
    (nodeBelS_psi_indep_partial (by linarith) (by linarith) hm hmk
      (nodeBelP_tsupport hR (hμ t ht'))
      (((nodeBelS_Cm_mono (le_max_left _ _) _).trans_lt (hl t ht').2.2).le)
      (hl t ht').2.1.le).2
  refine ⟨(H₁ F hF hR μ hμ (fun t ht => lt_of_lt_of_le (hl t ht).1 (min_le_left _ _)) k
    hk).congr fun p hp => by rw [e p.1 hp.1], (H₂ F hF hR μ hμ
    (fun t ht => lt_of_lt_of_le (hl t ht).1 (min_le_right _ _)) k hk).congr fun p hp => ?_⟩
  rw [e p.1 hp.1]

/-! ## 3. Witness -/

/-- **Witness**: for every `k`, with `s = 3`, `m = 6` and `R = 2`, there is a nonzero family
`μ_t = sin t · μ₀` with `μ₀ ≠ 0` supported in the disc of radius `2`, for which
`(t, z) ↦ ψ_{μ_t}(z)` and `(t, y) ↦ Φ_t(y)` are `C^k` on `(-1, 1) × ℂ` and `(-1, 1) × S²`. -/
lemma nodeBelS_witness_concl (k : ℕ) :
    ∃ μ₀ : 𝓢(ℂ, ℂ), μ₀ ≠ 0 ∧
      ContDiffOn ℝ k (fun p : ℝ × ℂ => nodeBel_psi 3 (Real.sin p.1 • μ₀) p.2)
          (Ioo (-1 : ℝ) 1 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) k
          (fun p : ℝ × S2 => nodeKT_lift (nodeBel_N (nodeBel_psi 3 (Real.sin p.1 • μ₀))) p.2)
          (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨mk, -, δ, hδ, H⟩ := nodeBelS_joint_k_partial (s := 3) (m := 6) (by norm_num)
    (by norm_num) 2 k
  obtain ⟨μ₀, h0, hR, hC⟩ := nodeBel_small_nbhd_witness_partial mk le_rfl hδ
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (Real.sin p.1 : ℂ) * μ₀ p.2) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)).mul
      ((μ₀.smooth ⊤).comp contDiff_snd)
  have hz0 : ∀ z : ℂ, 2 < ‖z‖ → μ₀ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h' => by
      have := hR h'; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hFR : ∀ t z, (2 : ℝ) < ‖z‖ → (fun p : ℝ × ℂ => (Real.sin p.1 : ℂ) * μ₀ p.2) (t, z) = 0 :=
    fun t z hz => by simp [hz0 z hz]
  refine ⟨μ₀, h0, H _ hF hFR (fun t => Real.sin t • μ₀) (fun t _ => ?_) fun t _ => ?_⟩
  · funext z
    change Real.sin t • μ₀ z = _
    rw [Complex.real_smul]
  · rw [nodeBelP_Cm_smul]
    have h0' := nodeBel_Cm_nonneg mk μ₀
    calc |Real.sin t| * nodeBel_Cm mk μ₀ ≤ 1 * nodeBel_Cm mk μ₀ := by
          gcongr; exact Real.abs_sin_le_one _
      _ < δ := by rw [one_mul]; exact hC

end GWMemoir

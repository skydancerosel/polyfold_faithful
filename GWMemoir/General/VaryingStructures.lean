import GWMemoir.General.StructureCharts
import GWMemoir.General.BubbleTreeJets
import GWMemoir.General.DbarCohomology
import GWMemoir.NodeBelSIdent
import GWMemoir.NodeBelJDeriv

/-!
# Holomorphic coordinates for converging structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.9 and Remark 4.10: in the
compactness theorem the structures `j_k` on the domains converge in `C^∞` to a limit structure `j`, but are
not constant.  This file reduces the local questions to structures which do not vary.

If `k_n → k`, the normalized solutions of the Beltrami equations of `k_n` in a holomorphic chart of `k`
converge to the identity with all derivatives.  Patched with the identity they give diffeomorphisms
`f_n → id` of the surface such that `f_n^* k_n → k` and `f_n^* k_n = k` near finitely many given points.
Near such a point the centre may be moved by a sequence `x_n → 0` of translations in the chart.

## Main results

* `tendsto_iteratedFDeriv_beltrami`, **`exists_normalized_solutions_jets`**: the normalized solutions
  converge to the identity with all derivatives;
* **`exists_patched_homeomorph`**: patching a sequence of maps of a disc with the identity;
* `chartDiffeo`, `pushJ`: diffeomorphisms supported in a chart, the structure `Tg ∘ k ∘ Tg⁻¹`;
* **`tendsto_acs_of_pointJetConv`**: convergence in the `C^∞`-topology can be tested in charts;
* **`exists_adjustment`**: adjusting converging structures near a point;
* **`exists_freeze_point`**, **`exists_freeze_finset`**: structures which do not vary near a point, near
  finitely many points;
* **`exists_move_point`**: moving the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function Complex
open scoped Manifold ContDiff SchwartzMap NNReal

noncomputable section

namespace GWMemoir.General

/-! ## 1. The normalized solutions of the Beltrami equations -/

section Beltrami

variable {ι : Type*} {l : Filter ι} {R : ℝ}

/-- The derivatives of the normalized solution of the Beltrami equation are bounded by the norms of the
coefficient. -/
lemma norm_iteratedFDeriv_cauchyT_hsol_le {s : ℝ≥0} {n m : ℕ} (hn : (n : ℝ) + 1 < s)
    (hm : (s : ℝ) + 2 < m) {μ : 𝓢(ℂ, ℂ)} (hμR : tsupport μ ⊆ closedBall 0 R)
    (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) (z : ℂ) :
    ‖iteratedFDeriv ℝ n (cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ))) z‖ ≤
      nodeBel_sobC s n * (2 * nodeBel_ofC s m R) * nodeBel_KR (R + 1) * nodeBel_Cm m μ := by
  have hs1 : 1 < (s : ℝ) := by have := n.cast_nonneg (α := ℝ); linarith
  have hsupp := nodeBel_support_rep_hsol hs1 hm hμR hμ
  have h1 := nodeBel_norm_hsol_le hm hμR (nodeBel_q_half hm hμR hμ)
  have a := nodeBel_sobC_nonneg s n
  have b := nodeBel_KR_nonneg (R + 1)
  have c := nodeBel_ofC_nonneg s m R
  have d := nodeBel_Cm_nonneg m μ
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [← nodeBelJ_lam_eq hn v hsupp z, nodeBelJ_lam_apply]
  have h2 := nodeBel_norm_cauchyT_le (nodeBelJ_cr_supp R v (nodeBel_hsol s μ))
    (nodeBelJ_cr_le hn R v (nodeBel_hsol s μ)) z
  refine h2.trans ?_
  have e : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  calc nodeBel_sobC s n * (∏ i, ‖v i‖) * ‖nodeBel_hsol s μ‖ * nodeBel_KR (R + 1)
      = nodeBel_sobC s n * (∏ i, ‖v i‖) * nodeBel_KR (R + 1) * ‖nodeBel_hsol s μ‖ := by ring
    _ ≤ nodeBel_sobC s n * (∏ i, ‖v i‖) * nodeBel_KR (R + 1) *
        (2 * nodeBel_ofC s m R * nodeBel_Cm m μ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- **The normalized solutions of Beltrami equations with coefficients tending to zero converge to the
identity with all derivatives.** -/
theorem tendsto_iteratedFDeriv_beltrami {μ : ι → 𝓢(ℂ, ℂ)} (hμ : ∀ᶠ k in l, tsupport (μ k) ⊆ closedBall 0 R)
    (hC : ∀ m, Tendsto (fun k => nodeBel_Cm m (μ k)) l (𝓝 0)) (n : ℕ) :
    ∃ b : ι → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ k in l, ∀ z,
      ‖iteratedFDeriv ℝ n (cauchyT nodeBel_Jc (nodeBel_rep 3 (nodeBel_hsol 3 (μ k)))) z‖ ≤ b k := by
  set s : ℝ≥0 := (n : ℝ≥0) + 2 with hs
  have hsr : (s : ℝ) = n + 2 := by rw [hs]; push_cast; rfl
  have hn0 := n.cast_nonneg (α := ℝ)
  have hn : (n : ℝ) + 1 < s := by rw [hsr]; linarith
  have hm : (s : ℝ) + 2 < (n + 5 : ℕ) := by rw [hsr]; push_cast; linarith
  refine ⟨fun k => nodeBel_sobC s n * (2 * nodeBel_ofC s (n + 5) R) * nodeBel_KR (R + 1) *
    nodeBel_Cm (n + 5) (μ k), by simpa using (hC (n + 5)).const_mul _, ?_⟩
  filter_upwards [hμ, (hC (n + 5)).eventually_lt_const (nodeBel_d0_pos s (n + 5) R),
    (hC 6).eventually_lt_const (nodeBel_d0_pos 3 6 R)] with k a b c z
  have h3 : 1 < ((3 : ℝ≥0) : ℝ) := by norm_num
  have h6 : ((3 : ℝ≥0) : ℝ) + 2 < (6 : ℕ) := by norm_num
  rw [(nodeBelS_psi_indep_partial h3 (by linarith) h6 hm a c.le b.le).1]
  exact norm_iteratedFDeriv_cauchyT_hsol_le hn hm a b.le z


/-- **Fields of complex structures `K_n → i` on a disc**: the normalized solutions `e_n` of the Beltrami
equations are diffeomorphisms of `ℂ`, holomorphic from `K_n` to `i` on the smaller disc, and converge to
the identity with all derivatives. -/
theorem exists_normalized_solutions_jets {K : ι → ℂ → ℂ →L[ℝ] ℂ} (hR : 0 < R)
    (hK : ∀ z ∈ closedBall (0 : ℂ) R, SmoothConv l K (fun _ => nodeBel_Jc) z)
    (hsq : ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ∀ v, K n z (K n z v) = -v) :
    ∃ e : ι → ℂ ≃ₜ ℂ, (∀ᶠ n in l, ContDiff ℝ ∞ (e n) ∧ ContDiff ℝ ∞ (e n).symm ∧
      ∀ z ∈ ball (0 : ℂ) (R / 2), ∀ v, fderiv ℝ (e n) z (K n z v) = I * fderiv ℝ (e n) z v) ∧
      ∀ i : ℕ, ∃ b : ι → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ n in l, ∀ z,
        ‖iteratedFDeriv ℝ i (fun z => e n z - z) z‖ ≤ b n := by
  classical
  have hs : 2 < ((3 : ℝ≥0) : ℝ) := by norm_num
  have hm : ((3 : ℝ≥0) : ℝ) + 2 < (6 : ℕ) := by norm_num
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBel_psi_smooth_partial hs hm R
  obtain ⟨δ₂, hδ₂, L, hL, H₂⟩ := nodeBel_psi_sup_partial hs hm R
  -- the coefficients
  let χ : ContDiffBump (0 : ℂ) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  set f : ι → ℂ → ℂ := fun n z => χ z • nodeBel_muK (K n z) with hf
  have hconv : ∀ z ∈ closedBall (0 : ℂ) R, SmoothConv l f (fun _ => 0) z := fun z hz => by
    have h1 := (hK z hz).comp_left (F₀ := fun _ : ℂ => nodeBel_Jc) (g := nodeBel_muK)
      (eventually_contDiffAt_muK.mono fun _ h => h.1)
    have h2 : SmoothConv l (fun _ : ι => (χ : ℂ → ℝ)) (χ : ℂ → ℝ) z :=
      SmoothConv.const (Eventually.of_forall fun y => χ.contDiffAt)
    refine (h2.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h1).congr
      (Eventually.of_forall fun p => rfl) (Eventually.of_forall fun y => ?_)
    simp [nodeBel_muK_Jc]
  have hzero : ∀ n z, z ∉ closedBall (0 : ℂ) R → f n z = 0 := fun n z hz => by
    have h1 : χ z = 0 := χ.zero_of_le_dist (by
      rw [mem_closedBall, not_le] at hz; exact hz.le)
    simp only [hf, h1, zero_smul]
  have hzn : ∀ n z, z ∉ closedBall (0 : ℂ) R → f n =ᶠ[𝓝 z] fun _ => 0 := fun n z hz => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw using hzero n w hw
  have hts : ∀ n, tsupport (f n) ⊆ closedBall 0 R := fun n =>
    closure_minimal (fun z hz => by by_contra h; exact hz (hzero n z h)) isClosed_closedBall
  have hcs : ∀ n, HasCompactSupport (f n) := fun n =>
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport _) (hts n)
  have hsm : ∀ᶠ n in l, ContDiff ℝ ∞ (f n) := by
    filter_upwards [SmoothConv.eventually_contDiffAt (isCompact_closedBall _ _) hconv] with n hn
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · exact hn z hz
    · exact contDiffAt_const.congr_of_eventuallyEq (hzn n z hz)
  set μ : ι → 𝓢(ℂ, ℂ) := fun n => if h : ContDiff ℝ ∞ (f n) then (hcs n).toSchwartzMap h else 0
    with hμ
  have hμf : ∀ᶠ n in l, ⇑(μ n) = f n := hsm.mono fun n hn => by
    simp only [hμ, dif_pos hn]; rfl
  -- the norms tend to zero
  have hCM : ∀ M, Tendsto (fun n => nodeBel_Cm M (μ n)) l (𝓝 0) := fun M => by
    have h1 : ∀ i ∈ Finset.range (M + 1),
        Tendsto (fun n => SchwartzMap.seminorm ℝ 0 i (μ n)) l (𝓝 0) := fun i _ => by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hμf, SmoothConv.eventually_norm_le (isCompact_closedBall _ _) hconv i
        (half_pos hε)] with n a b
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
      refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ 0 i (μ n) (half_pos hε).le
        fun z => ?_) (half_lt_self hε)
      rw [pow_zero, one_mul, a]
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · exact b z hz
      · rw [((hzn n z hz).iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]
        simpa using (half_pos hε).le
    have h2 := tendsto_finsetSum _ h1
    simpa [nodeBel_Cm] using h2
  have hCm := hCM 6
  have hgood : ∀ᶠ n in l, ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi 3 (μ n) ∧ ContDiff ℝ ∞ e ∧
      ContDiff ℝ ∞ e.symm := by
    filter_upwards [hμf, hCm.eventually_lt_const hδ₁] with n a b
    obtain ⟨h1, e, h2, h3, -⟩ := H₁ (μ n) (by rw [a]; exact hts n) b
    exact ⟨e, h2, by rw [h2]; exact h1, h3⟩
  set e : ι → ℂ ≃ₜ ℂ := fun n => if h : ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi 3 (μ n) ∧ ContDiff ℝ ∞ e ∧
      ContDiff ℝ ∞ e.symm then h.choose else Homeomorph.refl ℂ with he
  have hee : ∀ᶠ n in l, ⇑(e n) = nodeBel_psi 3 (μ n) := hgood.mono fun n h1 => by
    have h5 : e n = h1.choose := by simp only [he, dif_pos h1]
    rw [h5]; exact h1.choose_spec.1
  refine ⟨e, ?_, fun i => ?_⟩
  swap
  · obtain ⟨b, hb, hb'⟩ := tendsto_iteratedFDeriv_beltrami (R := R)
      (hμf.mono fun n h2 => by rw [h2]; exact hts n) hCM i
    refine ⟨b, hb, ?_⟩
    filter_upwards [hee, hb'] with n g1 g2 z
    have : (fun z => e n z - z) = cauchyT nodeBel_Jc (nodeBel_rep 3 (nodeBel_hsol 3 (μ n))) := by
      funext z; rw [g1, nodeBel_psi]; ring
    rw [this]; exact g2 z
  have hne : ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) R, K n z 1 ≠ -I := by
    have h1 : {p : ι × ℂ | K p.1 p.2 1 ≠ -I} ∈ l ×ˢ 𝓝ˢ (closedBall (0 : ℂ) R) :=
      (isCompact_closedBall _ _).mem_prod_nhdsSet_of_forall fun z hz =>
        (hK z hz).tendsto.eventually (eventually_contDiffAt_muK.mono fun _ h => h.2)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h1
    filter_upwards [hA] with i hi y hy using hAB (mk_mem_prod hi (subset_of_mem_nhdsSet hB hy))
  filter_upwards [hgood, hμf, hCm.eventually_lt_const hδ₂, hne] with n h1 h2 h3 h4
  have h5 : e n = h1.choose := by simp only [he, dif_pos h1]
  obtain ⟨g1, g2, g3⟩ := h1.choose_spec
  rw [← h5] at g1 g2 g3
  have h2' : tsupport (μ n) ⊆ closedBall 0 R := by rw [h2]; exact hts n
  obtain ⟨g4, g5⟩ := H₂ (μ n) h2' h3
  refine ⟨g2, g3, fun z hz v => ?_⟩
  · have hz' : z ∈ closedBall (0 : ℂ) R :=
      ball_subset_closedBall (ball_subset_ball (half_le_self hR.le) hz)
    have h6 := (nodeBel_psi_beltrami_partial hs (nodeBel_hasCompactSupport_of_tsupport h2')
      (by linarith)).2.2 z
    have h7 : μ n z = nodeBel_muK (K n z) := by
      have : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
      rw [h2]; simp only [hf, this, one_smul]
    rw [h7] at h6
    have h8 := (nodeBel_hol_iff (hsq n z hz') (h4 z hz') (fderiv ℝ (nodeBel_psi 3 (μ n)) z)).2 h6 v
    rw [g1]; exact h8

end Beltrami

/-! ## 2. Diffeomorphisms of the plane close to the identity -/

section Plane

variable {ι : Type*} {l : Filter ι}

/-- A smooth perturbation of the identity with small derivative is a diffeomorphism. -/
lemma exists_homeomorph_id_add {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (h : ∀ z, ‖fderiv ℝ g z‖ ≤ 1 / 2) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = z + g z) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hLip : LipschitzWith (1 / 2) g := by
    refine lipschitzWith_of_nnnorm_fderiv_le hd fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    simpa using h x
  have hA : ApproximatesLinearOn (fun z => z + g z)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) Set.univ (1 / 2) := by
    intro x _ y _
    have := hLip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    have e : x + g x - (y + g y) -
        ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) = g x - g y := by
      simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
      ring
    rw [e]
    simpa using this
  have hcA : Subsingleton ℂ ∨ (1 / 2 : ℝ≥0) <
      ‖(((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnnorm_id, inv_one]
    norm_num
  set e := hA.toHomeomorph (fun z => z + g z) hcA
  have he : ⇑e = fun z => z + g z := rfl
  have hes : ContDiff ℝ ∞ e := by rw [he]; exact contDiff_id.add hg
  refine ⟨e, fun z => rfl, hes, contDiff_iff_contDiffAt.2 fun y => ?_⟩
  set x := e.symm y
  have hu : ‖-fderiv ℝ g x‖ < 1 := by rw [norm_neg]; linarith [h x]
  set L := ContinuousLinearEquiv.unitsEquiv ℝ ℂ (Units.oneSub (-fderiv ℝ g x) hu)
  have hL : (L : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ g x := by
    ext1 v
    simp only [L, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquiv_apply,
      Units.val_oneSub, sub_neg_eq_add, add_apply, one_apply_eq_self,
      ContinuousLinearMap.id_apply]
  have hf : HasFDerivAt e (L : ℂ →L[ℝ] ℂ) (e.toOpenPartialHomeomorph.symm y) := by
    rw [hL, he]; exact (hasFDerivAt_id x).add (hd x).hasFDerivAt
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ y) hf hes.contDiffAt

/-- Uniform convergence to zero with all derivatives gives convergence of the jets. -/
lemma pointJetConv_id_of_bounds {e : ι → ℂ → ℂ} (hs : ∀ᶠ n in l, ContDiff ℝ ∞ (e n))
    (h : ∀ i : ℕ, ∃ b : ι → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ n in l, ∀ z,
      ‖iteratedFDeriv ℝ i (fun z => e n z - z) z‖ ≤ b n) (z : ℂ) :
    PointJetConv ⊤ l e (fun z => z) z := by
  have h1 : PointJetConv ⊤ l (fun n z => e n z - z) (fun _ => (0 : ℂ)) z := by
    refine ⟨?_, Eventually.of_forall fun _ => contDiffAt_const, fun i _ => ?_⟩
    · filter_upwards [tendsto_fst.eventually hs] with p hp using
        hp.contDiffAt.sub contDiffAt_id
    · obtain ⟨b, hb, hb'⟩ := h i
      rw [iteratedFDeriv_fun_zero]
      refine squeeze_zero_norm' ?_ (hb.comp tendsto_fst)
      filter_upwards [tendsto_fst.eventually hb'] with p hp using hp p.2
  have h2 := (h1.prodMk (PointJetConv.const (N := ⊤) (l := l) (y := z) (g := fun z : ℂ => z)
    (Eventually.of_forall fun _ => contDiffAt_id))).smooth_comp (g₂ := fun p : ℂ × ℂ => p.1 + p.2)
    (Eventually.of_forall fun _ => (contDiff_fst.add contDiff_snd).contDiffAt)
  exact h2.congr (Eventually.of_forall fun p => by simp) (Eventually.of_forall fun p => by simp)

/-- The inverses of diffeomorphisms which converge to the identity converge to the identity. -/
lemma pointJetConv_id_symm {e : ι → ℂ ≃ₜ ℂ} (hs : ∀ᶠ n in l, ContDiff ℝ ∞ (e n).symm)
    (h : ∀ z, PointJetConv ⊤ l (fun n => e n) (fun z => z) z)
    (h0 : ∃ b : ι → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ n in l, ∀ z, ‖e n z - z‖ ≤ b n) (z : ℂ) :
    PointJetConv ⊤ l (fun n => (e n).symm) (fun z => z) z := by
  obtain ⟨b, hb, hb'⟩ := h0
  refine PointJetConv.symm (K := fun z => z) (h z)
    ⟨ContinuousLinearEquiv.refl ℝ ℂ, by
      rw [show (fun z : ℂ => z) = id from rfl, fderiv_id]; rfl⟩ ?_
    (Eventually.of_forall fun _ => contDiffAt_id) ?_ ?_ (Eventually.of_forall fun _ => rfl)
  · filter_upwards [tendsto_fst.eventually hs] with p hp using hp.contDiffAt
  · have h1 : Tendsto (fun p : ι × ℂ => (e p.1).symm p.2 - p.2) (l ×ˢ 𝓝 z) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hb.comp tendsto_fst)
      filter_upwards [tendsto_fst.eventually hb'] with p hp
      have := hp ((e p.1).symm p.2)
      rwa [(e p.1).apply_symm_apply, norm_sub_rev] at this
    simpa using h1.add (tendsto_snd (f := l) (g := 𝓝 z))
  · exact Eventually.of_forall fun p => (e p.1).apply_symm_apply p.2

/-- **Patching with the identity**: maps `h_n` of a disc which converge to the identity with all
derivatives agree on the disc of half the radius with diffeomorphisms of the plane which are the
identity off the disc and converge to the identity. -/
theorem exists_patched_homeomorph {r : ℝ} (hr : 0 < r) {h : ι → ℂ → ℂ}
    (hh : ∀ z ∈ closedBall (0 : ℂ) r, PointJetConv ⊤ l h (fun z => z) z) :
    ∃ e : ι → ℂ ≃ₜ ℂ, (∀ n, ContDiff ℝ ∞ (e n) ∧ ContDiff ℝ ∞ (e n).symm ∧
      (∀ z ∉ ball (0 : ℂ) r, e n z = z)) ∧
      (∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) (r / 2), e n z = h n z) ∧
      (∀ z, PointJetConv ⊤ l (fun n => e n) (fun z => z) z) ∧
      (∀ z, PointJetConv ⊤ l (fun n => (e n).symm) (fun z => z) z) := by
  classical
  let χ : ContDiffBump (0 : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set g : ι → ℂ → ℂ := fun n z => χ z • (h n z - z) with hg
  have h1 : ∀ z ∈ closedBall (0 : ℂ) r, PointJetConv ⊤ l g (fun _ => 0) z := fun z hz => by
    have h2 := ((hh z hz).prodMk (PointJetConv.const (N := ⊤) (l := l) (y := z)
      (g := fun z : ℂ => ((χ z : ℝ), z)) (Eventually.of_forall fun _ =>
        χ.contDiff.contDiffAt.prodMk contDiffAt_id))).smooth_comp
        (g₂ := fun p : ℂ × ℝ × ℂ => p.2.1 • (p.1 - p.2.2)) (Eventually.of_forall fun p =>
          ((contDiff_fst.comp contDiff_snd).smul
            (contDiff_fst.sub (contDiff_snd.comp contDiff_snd))).contDiffAt)
    exact h2.congr (Eventually.of_forall fun p => rfl) (Eventually.of_forall fun p => by simp)
  have hz0 : ∀ n, ∀ z ∉ ball (0 : ℂ) r, g n z = 0 := fun n z hz => by
    have : χ z = 0 := χ.zero_of_le_dist (by rw [mem_ball, not_lt] at hz; exact hz)
    simp only [hg, this, zero_smul]
  have hzn : ∀ n, ∀ z ∉ closedBall (0 : ℂ) r, g n =ᶠ[𝓝 z] fun _ => 0 := fun n z hz => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw using
      hz0 n w fun h => hw (ball_subset_closedBall h)
  have hb : ∀ i : ℕ, ∃ b : ι → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ n in l, ∀ z,
      ‖iteratedFDeriv ℝ i (g n) z‖ ≤ b n := fun i => by
    have h3 := PointJetConv.tendstoUniformlyOn (isCompact_closedBall (0 : ℂ) r) h1 i
    rw [iteratedFDeriv_fun_zero, Metric.tendstoUniformlyOn_iff] at h3
    have h4 : ∀ ε > 0, ∀ᶠ n in l, ∀ z, ‖iteratedFDeriv ℝ i (g n) z‖ ≤ ε := fun ε hε => by
      filter_upwards [h3 ε hε] with n hn z
      by_cases hz : z ∈ closedBall (0 : ℂ) r
      · have := hn z hz
        rw [dist_comm, dist_eq_norm] at this
        simpa using this.le
      · rw [((hzn n z hz).iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]
        simpa using hε.le
    refine ⟨fun n => if BddAbove (range fun z => ‖iteratedFDeriv ℝ i (g n) z‖) then
      ⨆ z, ‖iteratedFDeriv ℝ i (g n) z‖ else 0, ?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h4 (ε / 2) (half_pos hε)] with n hn
      have hB : BddAbove (range fun z => ‖iteratedFDeriv ℝ i (g n) z‖) :=
        ⟨ε / 2, by rintro _ ⟨z, rfl⟩; exact hn z⟩
      rw [if_pos hB, Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)]
      exact (ciSup_le hn).trans_lt (half_lt_self hε)
    · filter_upwards [h4 1 one_pos] with n hn z
      have hB : BddAbove (range fun z => ‖iteratedFDeriv ℝ i (g n) z‖) :=
        ⟨1, by rintro _ ⟨z, rfl⟩; exact hn z⟩
      rw [if_pos hB]
      exact le_ciSup hB z
  have hs : ∀ᶠ n in l, ContDiff ℝ ∞ (g n) := by
    have h3 : {p : ι × ℂ | ContDiffAt ℝ ∞ (g p.1) p.2} ∈ l ×ˢ 𝓝ˢ (closedBall (0 : ℂ) r) :=
      (isCompact_closedBall _ _).mem_prod_nhdsSet_of_forall fun z hz => (h1 z hz).smooth
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h3
    filter_upwards [hA] with n hn
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ closedBall (0 : ℂ) r
    · exact hAB (mk_mem_prod hn (subset_of_mem_nhdsSet hB hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzn n z hz)
  have hgood : ∀ᶠ n in l, ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = z + g n z) ∧ ContDiff ℝ ∞ e ∧
      ContDiff ℝ ∞ e.symm := by
    obtain ⟨b, hb0, hb1⟩ := hb 1
    filter_upwards [hs, hb1, hb0.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)]
      with n a1 a2 a3
    exact exists_homeomorph_id_add a1 fun z => by
      rw [← norm_iteratedFDeriv_one]; exact (a2 z).trans a3.le
  set e : ι → ℂ ≃ₜ ℂ := fun n => if h : ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = z + g n z) ∧ ContDiff ℝ ∞ e ∧
      ContDiff ℝ ∞ e.symm then h.choose else Homeomorph.refl ℂ with he
  have he1 : ∀ n, (h : ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = z + g n z) ∧ ContDiff ℝ ∞ e ∧
      ContDiff ℝ ∞ e.symm) → e n = h.choose := fun n h => by simp only [he, dif_pos h]
  have hsm : ∀ n, ContDiff ℝ ∞ (e n) ∧ ContDiff ℝ ∞ (e n).symm ∧
      (∀ z ∉ ball (0 : ℂ) r, e n z = z) := fun n => by
    by_cases h : ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = z + g n z) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm
    · rw [he1 n h]
      exact ⟨h.choose_spec.2.1, h.choose_spec.2.2, fun z hz => by
        rw [h.choose_spec.1, hz0 n z hz, add_zero]⟩
    · have : e n = Homeomorph.refl ℂ := by simp only [he, dif_neg h]
      rw [this]
      exact ⟨contDiff_id, contDiff_id, fun z _ => rfl⟩
  have hee : ∀ᶠ n in l, ∀ z, e n z = z + g n z := hgood.mono fun n h => by
    rw [he1 n h]; exact h.choose_spec.1
  have hsub : ∀ i : ℕ, ∃ b : ι → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ n in l, ∀ z,
      ‖iteratedFDeriv ℝ i (fun z => e n z - z) z‖ ≤ b n := fun i => by
    obtain ⟨b, hb0, hb1⟩ := hb i
    refine ⟨b, hb0, ?_⟩
    filter_upwards [hee, hb1] with n a1 a2 z
    have : (fun z => e n z - z) = g n := by funext z; rw [a1]; ring
    rw [this]; exact a2 z
  have hj := pointJetConv_id_of_bounds (l := l) (e := fun n => e n)
    (Eventually.of_forall fun n => (hsm n).1) hsub
  refine ⟨e, hsm, ?_, hj, pointJetConv_id_symm (Eventually.of_forall fun n => (hsm n).2.1) hj ?_⟩
  · filter_upwards [hee] with n hn z hz
    have : χ z = 1 := χ.one_of_mem_closedBall hz
    rw [hn, hg]; simp only [this, one_smul]; ring
  · obtain ⟨b, hb0, hb1⟩ := hsub 0
    exact ⟨b, hb0, hb1.mono fun n hn z => by simpa using hn z⟩

end Plane

/-! ## 3. Diffeomorphisms supported in a chart -/

section Chart

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [T2Space M]

/-- A map which is the identity off a disc and injective preserves the disc. -/
lemma mem_ball_of_support {e : ℂ ≃ₜ ℂ} {r : ℝ} (h : ∀ z ∉ ball (0 : ℂ) r, e z = z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) : e z ∈ ball (0 : ℂ) r := by
  by_contra h1
  have h2 := e.injective (h _ h1)
  rw [h2] at h1
  exact h1 hz

/-- A smooth bijection of the plane supported in a disc, transported by a chart. -/
def chartMap (φ : OpenPartialHomeomorph M ℂ) (e : ℂ → ℂ) (q : M) : M :=
  open Classical in if q ∈ φ.source then φ.symm (e (φ q)) else q

variable {φ : OpenPartialHomeomorph M ℂ} {e : ℂ ≃ₜ ℂ} {r : ℝ}

omit [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [T2Space M] in
lemma chartMap_of_mem {e : ℂ → ℂ} {q : M} (hq : q ∈ φ.source) : chartMap φ e q = φ.symm (e (φ q)) :=
  if_pos hq

omit [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [T2Space M] in
lemma chartMap_of_notMem {e : ℂ → ℂ} {q : M} (hq : q ∉ φ.source) : chartMap φ e q = q := if_neg hq

omit [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [T2Space M] in
lemma mapsTo_target_of_support (hr : closedBall 0 r ⊆ φ.target) (h : ∀ z ∉ ball (0 : ℂ) r, e z = z)
    {z : ℂ} (hz : z ∈ φ.target) : e z ∈ φ.target := by
  by_cases h1 : z ∈ ball (0 : ℂ) r
  · exact hr (ball_subset_closedBall (mem_ball_of_support h h1))
  · rw [h z h1]; exact hz

omit [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [T2Space M] in
lemma support_symm (h : ∀ z ∉ ball (0 : ℂ) r, e z = z) : ∀ z ∉ ball (0 : ℂ) r, e.symm z = z :=
  fun z hz => by rw [Homeomorph.symm_apply_eq, h z hz]

omit [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] in
/-- Off the image of the closed disc the transported map is the identity. -/
lemma chartMap_eventuallyEq_id (hr : closedBall 0 r ⊆ φ.target)
    (h : ∀ z ∉ ball (0 : ℂ) r, e z = z) {q : M} (hq : q ∉ φ.symm '' closedBall 0 r) :
    chartMap φ e =ᶠ[𝓝 q] fun q => q := by
  have hc : IsClosed (φ.symm '' closedBall 0 r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hr)).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds hq] with q' hq'
  by_cases h1 : q' ∈ φ.source
  · rw [chartMap_of_mem h1, h _ fun h2 => hq' ⟨φ q', ball_subset_closedBall h2, φ.left_inv h1⟩,
      φ.left_inv h1]
  · exact chartMap_of_notMem h1

omit [T2Space M] [IsManifold 𝓘(ℝ, E2) ∞ M] in
lemma chartMap_smooth_of_mem (hφ : SmoothChart φ) (hr : closedBall 0 r ⊆ φ.target)
    (h : ∀ z ∉ ball (0 : ℂ) r, e z = z) (he : ContDiff ℝ ∞ e) {q : M} (hq : q ∈ φ.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartMap φ e) q := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun q => φ.symm (e (φ q))) q :=
    ContMDiffAt.comp q (g := φ.symm) (f := fun q => e (φ q)) (I' := 𝓘(ℝ, ℂ))
      (hφ.smooth_symm _ (mapsTo_target_of_support hr h (φ.map_source hq)))
      (ContMDiffAt.comp q (g := e) (f := φ) (I' := 𝓘(ℝ, ℂ)) he.contDiffAt.contMDiffAt (hφ.smooth q hq))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hq] with q' hq' using chartMap_of_mem hq'

omit [IsManifold 𝓘(ℝ, E2) ∞ M] in
lemma chartMap_smooth (hφ : SmoothChart φ) (hr : closedBall 0 r ⊆ φ.target)
    (h : ∀ z ∉ ball (0 : ℂ) r, e z = z) (he : ContDiff ℝ ∞ e) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartMap φ e) := fun q => by
  by_cases hq : q ∈ φ.source
  · exact chartMap_smooth_of_mem hφ hr h he hq
  · exact contMDiffAt_id.congr_of_eventuallyEq (chartMap_eventuallyEq_id hr h fun ⟨z, hz, h2⟩ =>
      hq (h2 ▸ φ.map_target (hr hz)))

omit [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [T2Space M] in
lemma chartMap_symm_chartMap (hr : closedBall 0 r ⊆ φ.target)
    (h : ∀ z ∉ ball (0 : ℂ) r, e z = z) (q : M) : chartMap φ e.symm (chartMap φ e q) = q := by
  by_cases hq : q ∈ φ.source
  · have h1 := mapsTo_target_of_support hr h (φ.map_source hq)
    rw [chartMap_of_mem hq, chartMap_of_mem (φ.map_target h1), φ.right_inv h1, e.symm_apply_apply,
      φ.left_inv hq]
  · rw [chartMap_of_notMem hq, chartMap_of_notMem hq]

/-- **The diffeomorphism of the surface which is given in the chart `φ` by a diffeomorphism of the
plane with support in a disc.** -/
def chartDiffeo (hφ : SmoothChart φ) (hr : closedBall 0 r ⊆ φ.target)
    (h : ∀ z ∉ ball (0 : ℂ) r, e z = z) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞ where
  toFun := chartMap φ e
  invFun := chartMap φ e.symm
  left_inv := chartMap_symm_chartMap hr h
  right_inv q := chartMap_symm_chartMap (e := e.symm) hr (support_symm h) q
  contMDiff_toFun := chartMap_smooth hφ hr h he
  contMDiff_invFun := chartMap_smooth (e := e.symm) hφ hr (support_symm h) he'

/-- The almost complex structure `Tg ∘ k ∘ Tg⁻¹`. -/
def pushJ {M' : Type} [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']
    (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) (k : AlmostComplexStructure E2 M) :
    AlmostComplexStructure E2 M' where
  J := pushField g k.J
  sq y := by
    ext1 v
    have h1 : ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y : E2 →L[ℝ] E2)
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y) : E2 →L[ℝ] E2) w) = w := fun w => by
      have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y) _ :=
        (g.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm (g (g.symm y))
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y) := by
        rw [g.apply_symm_apply]
        exact (g.symm.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      have a3 := a2.comp (g.symm y) a1
      have a4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g.symm ∘ g) (g.symm y)
          (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E2) (g.symm y))) :=
        (hasMFDerivAt_id (g.symm y)).congr_of_eventuallyEq
          (Eventually.of_forall fun q => g.symm_apply_apply q)
      exact congrArg (fun T : E2 →L[ℝ] E2 => T w) (hasMFDerivAt_unique a3 a4)
    have h2 : ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y) : E2 →L[ℝ] E2)
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y : E2 →L[ℝ] E2) w) = w := fun w => by
      have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y) _ :=
        (g.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y _ :=
        (g.symm.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      have a4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ g.symm) y
          (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E2) y)) :=
        (hasMFDerivAt_id y).congr_of_eventuallyEq
          (Eventually.of_forall fun q => g.apply_symm_apply q)
      exact congrArg (fun T : E2 →L[ℝ] E2 => T w) (hasMFDerivAt_unique (a1.comp y a2) a4)
    let T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y)
    let T' : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y
    have h3 : k.J (g.symm y) (k.J (g.symm y) (T' v)) = -T' v :=
      congrArg (fun T : E2 →L[ℝ] E2 => T (T' v)) (k.sq (g.symm y))
    have h4 : T' (T (k.J (g.symm y) (T' v))) = k.J (g.symm y) (T' v) := h1 _
    have h5 : T (T' v) = v := h2 v
    change T (k.J (g.symm y) (T' (T (k.J (g.symm y) (T' v))))) = -v
    rw [h4, h3, map_neg, h5]
  smooth := SmoothField.push k.smooth g

/-- Where the diffeomorphism is the identity the field does not change. -/
lemma pushField_of_id {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞} {q : M} (h : g =ᶠ[𝓝 q] fun q => q)
    (h' : g.symm =ᶠ[𝓝 q] fun q => q) (A : M → E2 →L[ℝ] E2) : pushField g A q = A q := by
  have e0 : g.symm q = q := h'.eq_of_nhds
  have h1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 :=
    ((hasMFDerivAt_id q).congr_of_eventuallyEq h).mfderiv
  have h2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm q : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 :=
    ((hasMFDerivAt_id q).congr_of_eventuallyEq h').mfderiv
  have h3 : pushField g A q = (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm q)).comp
      ((A (g.symm q)).comp (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm q)) := rfl
  rw [h3, e0]
  ext1 v
  have a1 := congrArg (fun T : E2 →L[ℝ] E2 => T v) h2
  have a2 := congrArg (fun T : E2 →L[ℝ] E2 => T (A q v)) h1
  exact (congrArg (fun w : E2 => (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q) (A q w)) a1).trans
    a2

end Chart

/-! ## 4. Convergence of structures, read in charts -/

section Converge

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  {ι : Type*} {l : Filter ι} {k : AlmostComplexStructure E2 M} {kk : ι → AlmostComplexStructure E2 M}

/-- The two notions of convergence of jets agree. -/
lemma smoothConv_iff_pointJetConv {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ι → V → W} {F₀ : V → W} {z : V} :
    SmoothConv l F F₀ z ↔ PointJetConv ⊤ l F F₀ z :=
  ⟨fun h => ⟨h.smooth, h.smooth₀, fun i _ => h.iteratedFDeriv i⟩,
    fun h => smoothConv_of_iteratedFDeriv h.smooth h.smooth_lim fun i => h.tendsto i le_top⟩

lemma PointJetConv.fderiv_top {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ι → V → W} {g : V → W} {y : V}
    (h : PointJetConv ⊤ l f g y) :
    PointJetConv ⊤ l (fun n => _root_.fderiv ℝ (f n)) (_root_.fderiv ℝ g) y :=
  PointJetConv.of_forall_nat fun _ => (h.mono le_top).fderiv

lemma PointJetConv.clm_comp {V W₁ W₂ W₃ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] {f : ι → V → W₂ →L[ℝ] W₃} {g : V → W₂ →L[ℝ] W₃}
    {f' : ι → V → W₁ →L[ℝ] W₂} {g' : V → W₁ →L[ℝ] W₂} {y : V} (h : PointJetConv ⊤ l f g y)
    (h' : PointJetConv ⊤ l f' g' y) :
    PointJetConv ⊤ l (fun n z => (f n z).comp (f' n z)) (fun z => (g z).comp (g' z)) y :=
  (h.prodMk h').smooth_comp (g₂ := fun p : (W₂ →L[ℝ] W₃) × (W₁ →L[ℝ] W₂) => p.1.comp p.2)
    (Eventually.of_forall fun _ => (contDiff_fst.clm_comp contDiff_snd).contDiffAt)

/-- **The convergence of the readings does not depend on the chart.** -/
lemma pointJetConv_readE_change {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {φ : OpenPartialHomeomorph M F}
    {ψ : OpenPartialHomeomorph M F'} (hφ : SmoothChart φ) (hψ : SmoothChart ψ)
    {A : ι → M → E2 →L[ℝ] E2} {B : M → E2 →L[ℝ] E2} {x : M} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source)
    (h : PointJetConv ⊤ l (fun n => readE φ (A n)) (readE φ B) (φ x)) :
    PointJetConv ⊤ l (fun n => readE ψ (A n)) (readE ψ B) (ψ x) := by
  have hev : ∀ᶠ w in 𝓝 (ψ x), w ∈ ψ.target ∧ ψ.symm w ∈ φ.source :=
    SmoothChart.eventually_symm hx' (φ.open_source.mem_nhds hx)
  have hτ : ∀ᶠ w in 𝓝 (ψ x), ContDiffAt ℝ ∞ (fun w => φ (ψ.symm w)) w := by
    filter_upwards [hev] with w hw
    have := hψ.contDiffAt_change hφ (ψ.map_target hw.1) hw.2
    rwa [ψ.right_inv hw.1] at this
  have hσ : ∀ᶠ w in 𝓝 (φ x), ContDiffAt ℝ ∞ (fun w => ψ (φ.symm w)) w := by
    filter_upwards [SmoothChart.eventually_symm hx (ψ.open_source.mem_nhds hx')] with w hw
    have := hφ.contDiffAt_change hψ (φ.map_target hw.1) hw.2
    rwa [φ.right_inv hw.1] at this
  have ex : φ (ψ.symm (ψ x)) = φ x := by rw [ψ.left_inv hx']
  have h2 : PointJetConv ⊤ l (fun n w => readE φ (A n) (φ (ψ.symm w)))
      (fun w => readE φ B (φ (ψ.symm w))) (ψ x) :=
    PointJetConv.comp_smooth (g := fun w => φ (ψ.symm w)) (by simpa only [ex] using h) hτ
  have h3 : PointJetConv ⊤ l (fun _ w => fderiv ℝ (fun w => ψ (φ.symm w)) (φ (ψ.symm w)))
      (fun w => fderiv ℝ (fun w => ψ (φ.symm w)) (φ (ψ.symm w))) (ψ x) :=
    PointJetConv.comp_smooth (g := fun w => φ (ψ.symm w)) (by
      simp only [ex]
      exact PointJetConv.const (hσ.mono fun w hw => hw.fderiv_right (m := ∞) (by simp))) hτ
  have h4 : PointJetConv ⊤ l (fun _ w => fderiv ℝ (fun w => φ (ψ.symm w)) w)
      (fun w => fderiv ℝ (fun w => φ (ψ.symm w)) w) (ψ x) :=
    PointJetConv.const (hτ.mono fun w hw => hw.fderiv_right (m := ∞) (by simp))
  have key : ∀ A : M → E2 →L[ℝ] E2, ∀ w, w ∈ ψ.target ∧ ψ.symm w ∈ φ.source →
      readE ψ A w = (fderiv ℝ (fun w => ψ (φ.symm w)) (φ (ψ.symm w))).comp
        ((readE φ A (φ (ψ.symm w))).comp (fderiv ℝ (fun w => φ (ψ.symm w)) w)) := fun A w hw => by
    have := readE_change hφ hψ A hw.2 (ψ.map_target hw.1)
    rwa [ψ.right_inv hw.1] at this
  refine (h3.clm_comp (h2.clm_comp h4)).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually hev] with p hp using key _ _ hp
  · filter_upwards [hev] with w hw using key _ _ hw

/-- **Convergence in the `C^∞`-topology can be tested in charts.** -/
theorem tendsto_acs_of_pointJetConv (h : ∀ x : M, PointJetConv ⊤ l
      (fun n => readE (chartAt E2 x) (kk n).J) (readE (chartAt E2 x) k.J) (chartAt E2 x x)) :
    Tendsto kk l (𝓝 k) := by
  rw [cInftyTopology, nhds_iInf]
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff]
  intro x₀ n
  refine (UniformOnFun.tendsto_iff_tendstoUniformlyOn).2 fun K hK => ?_
  have hO := (chartAt E2 x₀).open_target
  have hKt : K ⊆ (chartAt E2 x₀).target := fun y hy => by
    have := hK.2 hy
    rw [extChartAt_target] at this
    exact this.1
  have h1 : ∀ y ∈ K, PointJetConv ⊤ l (fun n => readE (chartAt E2 x₀) (kk n).J)
      (readE (chartAt E2 x₀) k.J) y := fun y hy => by
    have h2 := pointJetConv_readE_change (smoothChart_chartAt ((chartAt E2 x₀).symm y))
      (smoothChart_chartAt x₀) (mem_chart_source E2 _) ((chartAt E2 x₀).map_target (hKt hy)) (h _)
    rwa [(chartAt E2 x₀).right_inv (hKt hy)] at h2
  have he : ∀ k : AlmostComplexStructure E2 M, ∀ y ∈ K, iteratedFDeriv ℝ n (readJField k x₀) y =
        iteratedFDeriv ℝ n (readE (chartAt E2 x₀) k.J) y := fun k y hy => by
    refine Filter.EventuallyEq.eq_of_nhds (EventuallyEq.iteratedFDeriv ℝ ?_ n)
    filter_upwards [hO.mem_nhds (hKt hy)] with w hw using readField_eq_readE _ _ hw
  have h3 := (PointJetConv.tendstoUniformlyOn hK.1 h1 n).congr
    (Eventually.of_forall fun i y hy => (he (kk i) y hy).symm)
  exact h3.congr_right fun y hy => (he k y hy).symm

/-- The reading of a pushed structure is the reading in the composed chart. -/
lemma readE_pushField {M' : Type} [TopologicalSpace M'] [ChartedSpace E2 M']
    [IsManifold 𝓘(ℝ, E2) ∞ M'] {φ : OpenPartialHomeomorph M' ℂ} (hφ : SmoothChart φ)
    (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) (A : M → E2 →L[ℝ] E2) {z : ℂ} (hz : z ∈ φ.target) :
    readE φ (pushField g A) z = readE (g.toHomeomorph.toOpenPartialHomeomorph.trans φ) A z := by
  have hs := φ.map_target hz
  set y := φ.symm z with hy
  have e0 : (g.toHomeomorph.toOpenPartialHomeomorph.trans φ).symm z = g.symm y := rfl
  have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y) _ :=
    (g.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y _ :=
    (g.symm.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have b1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (g (g.symm y)) (dc φ (g (g.symm y))) :=
    hφ.hasMFDerivAt (by rw [g.apply_symm_apply]; exact hs)
  have c1 : dc (g.toHomeomorph.toOpenPartialHomeomorph.trans φ) (g.symm y) =
      (dc φ (g (g.symm y))).comp (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y)) :=
    (b1.comp (g.symm y) a1).mfderiv
  have ez : φ y = z := φ.right_inv hz
  have b2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y) (dci φ y) := hφ.hasMFDerivAt_symm hs
  have a2' : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm (φ.symm (φ y))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y) := by rw [φ.left_inv hs]; exact a2
  have c2 : dci (g.toHomeomorph.toOpenPartialHomeomorph.trans φ) (g.symm y) =
      (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y).comp (dci φ y) := by
    have e1 : (g.toHomeomorph.toOpenPartialHomeomorph.trans φ) (g.symm y) = φ y := by
      change φ (g (g.symm y)) = φ y
      rw [g.apply_symm_apply]
    rw [dci, e1]
    exact (a2'.comp (φ y) b2).mfderiv
  rw [readE, readE, e0, ← hy, c1, c2, pushField]
  simp only [g.apply_symm_apply]
  rfl

end Converge

/-! ## 5. Adjusting the structures near a point -/

section Adjust

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [T2Space M]
  {ι : Type*} {l : Filter ι} {k : AlmostComplexStructure E2 M} {kk : ι → AlmostComplexStructure E2 M}
  {φ : OpenPartialHomeomorph M ℂ} {r : ℝ}

omit [T2Space M] in
lemma eq_of_readE_eq (hφ : SmoothChart φ) {A B : M → E2 →L[ℝ] E2} {z : ℂ} (hz : z ∈ φ.target)
    (h : readE φ A z = readE φ B z) : A (φ.symm z) = B (φ.symm z) := by
  have hx := φ.map_target hz
  have h1 : ∀ A : M → E2 →L[ℝ] E2, ∀ v, A (φ.symm z) v =
      dci φ (φ.symm z) (readE φ A z (dc φ (φ.symm z) v)) := fun A v => by
    have := readE_apply hx A (dc φ (φ.symm z) v)
    rw [φ.right_inv hz] at this
    rw [this, hφ.dci_dc hx, hφ.dci_dc hx]
  ext1 v
  rw [h1 A, h1 B, h]

/-- The reading of the structure pulled back by a diffeomorphism supported in the chart. -/
lemma readE_pullback {e : ℂ ≃ₜ ℂ} (hφ : SmoothChart φ) (hr : closedBall 0 r ⊆ φ.target)
    (h : ∀ z ∉ ball (0 : ℂ) r, e z = z) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm)
    (k' : AlmostComplexStructure E2 M) {z : ℂ} (hz : z ∈ φ.target) :
    readE φ (pushJ (chartDiffeo hφ hr h he he').symm k').J z =
      (fderiv ℝ e.symm (e z)).comp ((readE φ k'.J (e z)).comp (fderiv ℝ e z)) := by
  set f := chartDiffeo hφ hr h he he' with hf
  have h1 : readE φ (pushJ f.symm k').J z = _ := readE_pushField hφ f.symm k'.J hz
  set ψ := f.symm.toHomeomorph.toOpenPartialHomeomorph.trans φ with hψ
  have hez := mapsTo_target_of_support hr h hz
  have es : ∀ w ∈ φ.target, ψ.symm w = φ.symm (e w) := fun w hw => by
    change chartMap φ e (φ.symm w) = _
    rw [chartMap_of_mem (φ.map_target hw), φ.right_inv hw]
  have et : ∀ w ∈ φ.target, f.symm (φ.symm w) = φ.symm (e.symm w) := fun w hw => by
    change chartMap φ e.symm (φ.symm w) = _
    rw [chartMap_of_mem (φ.map_target hw), φ.right_inv hw]
  have hψs : SmoothChart ψ := by
    refine ⟨fun y hy => ?_, fun w hw => ?_⟩
    · have hy' : f.symm y ∈ φ.source := by simpa [hψ] using hy
      exact ContMDiffAt.comp y (g := φ) (f := f.symm) (hφ.smooth _ hy') f.symm.contMDiffAt
    · have hw' : w ∈ φ.target := by simpa [hψ] using hw
      exact ContMDiffAt.comp w (g := f) f.contMDiffAt (hφ.smooth_symm w hw')
  have hx : φ.symm (e z) ∈ φ.source := φ.map_target hez
  have hx' : φ.symm (e z) ∈ ψ.source := by
    simp only [hψ, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter]
    change f.symm (φ.symm (e z)) ∈ φ.source
    rw [et _ hez, e.symm_apply_apply]
    exact φ.map_target hz
  have h2 := readE_change hφ hψs k'.J hx hx'
  have e1 : ψ (φ.symm (e z)) = z := by
    change φ (f.symm (φ.symm (e z))) = z
    rw [et _ hez, e.symm_apply_apply, φ.right_inv hz]
  have e2 : φ (φ.symm (e z)) = e z := φ.right_inv hez
  rw [e1, e2] at h2
  rw [h1, h2]
  have d1 : (fun w => ψ (φ.symm w)) =ᶠ[𝓝 (e z)] e.symm := by
    filter_upwards [φ.open_target.mem_nhds hez] with w hw
    change φ (f.symm (φ.symm w)) = _
    rw [et _ hw, φ.right_inv (mapsTo_target_of_support (e := e.symm) hr (support_symm h) hw)]
  have d2 : (fun w => φ (ψ.symm w)) =ᶠ[𝓝 z] e := by
    filter_upwards [φ.open_target.mem_nhds hz] with w hw
    rw [es _ hw, φ.right_inv (mapsTo_target_of_support hr h hw)]
  rw [d1.fderiv_eq, d2.fderiv_eq]

/-- **Adjusting converging structures near a point.** Let `k_n → k`, let `φ` be a holomorphic chart for
`k` whose image contains the closed disc of radius `r`, and let `h_n` be maps of the disc which converge
to the identity with all derivatives and are holomorphic from `i` to `k_n` on the disc of radius `r / 2`.
Then there are diffeomorphisms `f_n` of the surface, equal to the identity off the disc and to `h_n`
on the disc of radius `r / 2`, which converge to the identity, such that the structures `f_n^* k_n` converge
to `k` and are equal to `k` on the disc of radius `r / 2`. -/
theorem exists_adjustment (hk : Tendsto kk l (𝓝 k)) (hφ : HolChart k φ) (hr0 : 0 < r)
    (hr : closedBall 0 r ⊆ φ.target) {h : ι → ℂ → ℂ}
    (hh : ∀ z ∈ closedBall (0 : ℂ) r, PointJetConv ⊤ l h (fun z => z) z)
    (hol : ∀ᶠ n in l, ∀ z ∈ ball (0 : ℂ) (r / 2), ∀ v,
      readE φ (kk n).J (h n z) (fderiv ℝ (h n) z v) = fderiv ℝ (h n) z (I * v)) :
    ∃ f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞,
      (∀ n, ∀ q ∉ φ.symm '' closedBall 0 r, f n =ᶠ[𝓝 q] fun q => q) ∧
      (∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) (r / 2), f n (φ.symm z) = φ.symm (h n z)) ∧
      (∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q) ∧
      Tendsto (fun n => pushJ (f n).symm (kk n)) l (𝓝 k) ∧
      ∀ᶠ n in l, ∀ z ∈ ball (0 : ℂ) (r / 2),
        (pushJ (f n).symm (kk n)).J (φ.symm z) = k.J (φ.symm z) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_patched_homeomorph hr0 hh
  have hs := hφ.smoothChart
  have hKc : IsClosed (φ.symm '' closedBall 0 r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hr)).isClosed
  set f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞ := fun n =>
    chartDiffeo hs hr (h1 n).2.2 (h1 n).1 (h1 n).2.1 with hf
  have hfid : ∀ n, ∀ q ∉ φ.symm '' closedBall 0 r, f n q = q := fun n q hq =>
    (chartMap_eventuallyEq_id hr (h1 n).2.2 hq).eq_of_nhds
  have hfsid : ∀ n, ∀ q ∉ φ.symm '' closedBall 0 r, (f n).symm q = q := fun n q hq =>
    (chartMap_eventuallyEq_id (e := (e n).symm) hr (support_symm (h1 n).2.2) hq).eq_of_nhds
  have hf1 : ∀ n, ∀ z ∈ φ.target, f n (φ.symm z) = φ.symm (e n z) := fun n z hz => by
    change chartMap φ (e n) (φ.symm z) = _
    rw [chartMap_of_mem (φ.map_target hz), φ.right_inv hz]
  have hin : closedBall (0 : ℂ) (r / 2) ⊆ closedBall 0 r := closedBall_subset_closedBall (by linarith)
  refine ⟨f, fun n q hq => chartMap_eventuallyEq_id hr (h1 n).2.2 hq, ?_, fun q => ?_, ?_, ?_⟩
  · filter_upwards [h2] with n hn z hz
    rw [hf1 n z (hr (hin hz)), hn z hz]
  · by_cases hq : q ∈ φ.source
    · have a1 : SmoothConvAt E2 ℂ l (fun _ => φ) φ q := smoothConvAt_const (by
        filter_upwards [φ.open_source.mem_nhds hq] with q' hq' using hs.smooth q' hq')
      have a2 : SmoothConvAt ℂ ℂ l (fun n => e n) (fun z => z) (φ q) :=
        smoothConvAt_iff_pointJetConv.2 (h3 _)
      have a3 : SmoothConvAt ℂ E2 l (fun _ => φ.symm) φ.symm (φ q) := smoothConvAt_const (by
        filter_upwards [φ.open_target.mem_nhds (φ.map_source hq)] with z hz using hs.smooth_symm z hz)
      refine (SmoothConvAt.comp (g := fun q => φ q) a3 (a2.comp a1)).congr ?_ ?_
      · filter_upwards [tendsto_snd.eventually (φ.open_source.mem_nhds hq)] with p hp
        exact chartMap_of_mem hp
      · filter_upwards [φ.open_source.mem_nhds hq] with q' hq' using (φ.left_inv hq').symm
    · have hq' : q ∉ φ.symm '' closedBall 0 r := fun ⟨z, hz, h2⟩ => hq (h2 ▸ φ.map_target (hr hz))
      refine (smoothConvAt_const (l := l) (E₁ := E2) (E₂ := E2) (g := fun q : M => q)
        (Eventually.of_forall fun _ => contMDiffAt_id)).congr ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [tendsto_snd.eventually (hKc.isOpen_compl.mem_nhds hq')] with p hp
        using hfid p.1 p.2 hp
  · refine tendsto_acs_of_pointJetConv fun x => ?_
    by_cases hx : x ∈ φ.source
    · refine pointJetConv_readE_change hs (smoothChart_chartAt x) hx (mem_chart_source E2 x) ?_
      have hz := φ.map_source hx
      have b1 : ∀ z ∈ φ.target, PointJetConv ⊤ l (fun n => readE φ (kk n).J) (readE φ k.J) z :=
        fun z hz => smoothConv_iff_pointJetConv.1 (smoothConv_readE hk hs hz)
      have b2 := (h4 (φ x)).fderiv_top.comp (f := fun n => e n) (g := fun z => z) (h3 (φ x))
      have b3 := (b1 _ hz).comp (f := fun n => e n) (g := fun z => z) (h3 (φ x))
      have b4 := b2.clm_comp (b3.clm_comp (h3 (φ x)).fderiv_top)
      refine b4.congr ?_ ?_
      · filter_upwards [tendsto_snd.eventually (φ.open_target.mem_nhds hz)] with p hp
        exact readE_pullback hs hr (h1 p.1).2.2 (h1 p.1).1 (h1 p.1).2.1 (kk p.1) hp
      · refine Eventually.of_forall fun z => ?_
        have : fderiv ℝ (fun z : ℂ => z) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
        simp only [this, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    · have hx' : x ∉ φ.symm '' closedBall 0 r := fun ⟨z, hz, h2⟩ => hx (h2 ▸ φ.map_target (hr hz))
      refine (smoothConv_iff_pointJetConv.1 (smoothConv_readE hk (smoothChart_chartAt x)
        (mem_chart_target E2 x))).congr ?_ (Eventually.of_forall fun _ => rfl)
      have h5 := SmoothChart.eventually_symm (mem_chart_source E2 x) (hKc.isOpen_compl.mem_nhds hx')
      filter_upwards [tendsto_snd.eventually h5] with p hp
      have h6 : (pushJ (f p.1).symm (kk p.1)).J ((chartAt E2 x).symm p.2) =
          (kk p.1).J ((chartAt E2 x).symm p.2) := pushField_of_id
            ((chartMap_eventuallyEq_id (e := (e p.1).symm) hr (support_symm (h1 p.1).2.2) hp.2))
            (chartMap_eventuallyEq_id hr (h1 p.1).2.2 hp.2) _
      rw [readE, readE, h6]
  · filter_upwards [h2, hol] with n h5 h6 z hz
    have hz1 := ball_subset_closedBall hz
    have hzt := hr (hin hz1)
    refine eq_of_readE_eq hs hzt ?_
    rw [readE_of_holChart hφ hzt]
    have h7 : readE φ (pushJ (f n).symm (kk n)).J z = _ :=
      readE_pullback hs hr (h1 n).2.2 (h1 n).1 (h1 n).2.1 (kk n) hzt
    rw [h7]
    have h8 : (e n : ℂ → ℂ) =ᶠ[𝓝 z] h n := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using h5 w (ball_subset_closedBall hw)
    ext1 v
    simp only [ContinuousLinearMap.comp_apply]
    rw [h8.fderiv_eq, h5 z hz1, h6 z hz v, ← h8.fderiv_eq, ← h5 z hz1, nodeBel_Jc_apply]
    have h9 : HasFDerivAt (fun w => (e n).symm (e n w)) ((fderiv ℝ (e n).symm (e n z)).comp
        (fderiv ℝ (e n) z)) z :=
      (((h1 n).2.1.differentiable (by simp)) _).hasFDerivAt.comp z
        (((h1 n).1.differentiable (by simp)) z).hasFDerivAt
    have h10 : (fun w => (e n).symm (e n w)) = id := funext fun w => (e n).symm_apply_apply w
    rw [h10] at h9
    exact congrArg (fun T : ℂ →L[ℝ] ℂ => T (I * v)) (h9.unique (hasFDerivAt_id z))

end Adjust

/-! ## 6. Structures which do not vary near finitely many points -/

section Freeze

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  {ι : Type*} {l : Filter ι} {k : AlmostComplexStructure E2 M} {kk : ι → AlmostComplexStructure E2 M}
  {φ : OpenPartialHomeomorph M ℂ} {r : ℝ}

/-- The pulled back structure makes the diffeomorphism holomorphic. -/
lemma isHolDiffeo_pushJ_symm {M' : Type} [TopologicalSpace M'] [ChartedSpace E2 M']
    [IsManifold 𝓘(ℝ, E2) ∞ M'] (f : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞)
    (k : AlmostComplexStructure E2 M') : IsHolDiffeo f (pushJ f.symm k) k := by
  intro q
  have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.symm (f q) _ :=
    (f.symm.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (f.symm (f q))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q) := by
    rw [f.symm_apply_apply]
    exact (f.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have a4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f ∘ f.symm) (f q)
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E2) (f q))) :=
    (hasMFDerivAt_id (f q)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => f.apply_symm_apply q)
  have a5 := hasMFDerivAt_unique (a2.comp (f q) a1) a4
  let T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q
  let T' : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.symm (f q)
  have a6 : ∀ v, T (T' v) = v := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) a5
  ext1 v
  change T (T' (k.J (f q) (T v))) = k.J (f q) (T v)
  exact a6 _

variable [T2Space M]

/-- **Structures which do not vary near a point**, up to diffeomorphisms which converge to the identity
and are the identity off a disc about the point. -/
theorem exists_freeze_point (hk : Tendsto kk l (𝓝 k)) (hφ : HolChart k φ) (hr0 : 0 < r)
    (hr : closedBall 0 r ⊆ φ.target) :
    ∃ (f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞) (k' : ι → AlmostComplexStructure E2 M),
      (∀ n, ∀ q ∉ φ.symm '' closedBall 0 r, f n =ᶠ[𝓝 q] fun q => q) ∧
      (∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q) ∧
      (∀ n, IsHolDiffeo (f n) (k' n) (kk n)) ∧ Tendsto k' l (𝓝 k) ∧
      ∀ᶠ n in l, ∀ z ∈ ball (0 : ℂ) (r / 4), (k' n).J (φ.symm z) = k.J (φ.symm z) := by
  have hs := hφ.smoothChart
  have hK : ∀ z ∈ closedBall (0 : ℂ) r,
      SmoothConv l (fun n => readE φ (kk n).J) (fun _ => nodeBel_Jc) z := fun z hz =>
    (smoothConv_readE hk hs (hr hz)).congr (Eventually.of_forall fun _ => rfl) (by
      filter_upwards [φ.open_target.mem_nhds (hr hz)] with w hw using readE_of_holChart hφ hw)
  obtain ⟨e, he, hb⟩ := exists_normalized_solutions_jets hr0 hK fun n z hz v =>
    readE_sq hs (hr hz) v
  have hj := pointJetConv_id_of_bounds (l := l) (e := fun n => e n) (he.mono fun n h => h.1) hb
  have h0 : ∃ b : ι → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ n in l, ∀ z, ‖e n z - z‖ ≤ b n := by
    obtain ⟨b, hb0, hb1⟩ := hb 0
    exact ⟨b, hb0, hb1.mono fun n hn z => by simpa using hn z⟩
  have hj' := pointJetConv_id_symm (he.mono fun n h => h.2.1) hj h0
  obtain ⟨b, hb0, hb1⟩ := h0
  have hr2 : 0 < r / 2 := half_pos hr0
  have hrs : closedBall (0 : ℂ) (r / 2) ⊆ closedBall 0 r := closedBall_subset_closedBall (by linarith)
  obtain ⟨f, h1, -, h3, h4, h5⟩ := exists_adjustment (h := fun n => (e n).symm) hk hφ hr2
    (hrs.trans hr) (fun z _ => hj' z) (by
      filter_upwards [he, hb1, hb0.eventually_lt_const (show 0 < r / 4 by positivity)]
        with n a1 a2 a3 z hz v
      have b1 : (e n).symm z ∈ ball (0 : ℂ) (r / 2) := by
        rw [mem_ball_zero_iff] at hz ⊢
        have := a2 ((e n).symm z)
        rw [(e n).apply_symm_apply] at this
        have h6 := norm_sub_norm_le ((e n).symm z) z
        rw [norm_sub_rev] at h6
        linarith
      have c1 : HasFDerivAt (e n) (fderiv ℝ (e n) ((e n).symm z)) ((e n).symm z) :=
        ((a1.1.differentiable (by simp)) _).hasFDerivAt
      have c2 : HasFDerivAt (e n).symm (fderiv ℝ (e n).symm z) z :=
        ((a1.2.1.differentiable (by simp)) _).hasFDerivAt
      have c3 : ∀ w, fderiv ℝ (e n) ((e n).symm z) (fderiv ℝ (e n).symm z w) = w := fun w => by
        have c4 := c1.comp z c2
        have c5 : (e n ∘ (e n).symm) = id := funext fun w => (e n).apply_symm_apply w
        rw [c5] at c4
        exact congrArg (fun T : ℂ →L[ℝ] ℂ => T w) (c4.unique (hasFDerivAt_id z))
      have c2' : HasFDerivAt (e n).symm (fderiv ℝ (e n).symm z) (e n ((e n).symm z)) := by
        rw [(e n).apply_symm_apply]; exact c2
      have c6 : ∀ w, fderiv ℝ (e n).symm z (fderiv ℝ (e n) ((e n).symm z) w) = w := fun w => by
        have c4 := c2'.comp ((e n).symm z) c1
        have c5 : ((e n).symm ∘ e n) = id := funext fun w => (e n).symm_apply_apply w
        rw [c5] at c4
        exact congrArg (fun T : ℂ →L[ℝ] ℂ => T w) (c4.unique (hasFDerivAt_id _))
      have c7 := a1.2.2 _ b1 (fderiv ℝ (e n).symm z v)
      rw [c3] at c7
      rw [← c7, c6])
  refine ⟨f, fun n => pushJ (f n).symm (kk n), fun n q hq => h1 n q fun h => hq
    (image_mono hrs h), h3, fun n => isHolDiffeo_pushJ_symm _ _, h4, ?_⟩
  have e1 : r / 2 / 2 = r / 4 := by ring
  rwa [e1] at h5

/-- **Moving the centre**: if the structures `k_n → k` are equal to `k` on a disc about `p`, there are
diffeomorphisms which are translations by given `x_n → 0` near `p` in the holomorphic chart, the
identity off the disc, converge to the identity, and preserve these properties. -/
theorem exists_move_point (hk : Tendsto kk l (𝓝 k)) (hφ : HolChart k φ) (hr0 : 0 < r)
    (hr : closedBall 0 r ⊆ φ.target)
    (hfr : ∀ᶠ n in l, ∀ z ∈ ball (0 : ℂ) r, (kk n).J (φ.symm z) = k.J (φ.symm z))
    {x : ι → ℂ} (hx : Tendsto x l (𝓝 0)) :
    ∃ (f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞) (k' : ι → AlmostComplexStructure E2 M),
      (∀ n, ∀ q ∉ φ.symm '' closedBall 0 r, f n =ᶠ[𝓝 q] fun q => q) ∧
      (∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) (r / 2), f n (φ.symm z) = φ.symm (x n + z)) ∧
      (∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q) ∧
      (∀ n, IsHolDiffeo (f n) (k' n) (kk n)) ∧ Tendsto k' l (𝓝 k) ∧
      ∀ᶠ n in l, ∀ z ∈ ball (0 : ℂ) (r / 2), (k' n).J (φ.symm z) = k.J (φ.symm z) := by
  have hj : ∀ z, PointJetConv ⊤ l (fun n z => x n + z) (fun z => z) z := fun z => by
    have h2 := ((PointJetConv.of_const (N := ⊤) (y := z) hx).prodMk (PointJetConv.const (N := ⊤)
      (l := l) (y := z) (g := fun z : ℂ => z) (Eventually.of_forall fun _ => contDiffAt_id))).smooth_comp
      (g₂ := fun p : ℂ × ℂ => p.1 + p.2)
      (Eventually.of_forall fun _ => (contDiff_fst.add contDiff_snd).contDiffAt)
    exact h2.congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun p => by simp)
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_adjustment (h := fun n z => x n + z) hk hφ hr0 hr
    (fun z _ => hj z) (by
      have hx' : ∀ᶠ n in l, ‖x n‖ < r / 2 := by
        have := hx.norm; rw [norm_zero] at this
        exact this.eventually_lt_const (half_pos hr0)
      filter_upwards [hfr, hx'] with n a1 a2 z hz v
      have b1 : x n + z ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff] at hz ⊢
        linarith [norm_add_le (x n) z]
      have b2 : fderiv ℝ (fun z => x n + z) z = ContinuousLinearMap.id ℝ ℂ :=
        ((hasFDerivAt_id z).const_add (x n)).fderiv
      have b3 : readE φ (kk n).J (x n + z) = readE φ k.J (x n + z) := by
        rw [readE, readE, a1 _ b1]
      rw [b2, b3, readE_of_holChart hφ (hr (ball_subset_closedBall b1)), nodeBel_Jc_apply]
      rfl)
  exact ⟨f, fun n => pushJ (f n).symm (kk n), h1, h2, h3, fun n => isHolDiffeo_pushJ_symm _ _, h4, h5⟩

end Freeze

/-! ## 7. The case of finitely many points -/

section FreezeFinset

variable {m : ℕ} {X : NodalSurface m} {ι : Type*} {l : Filter ι} {k : AlmostComplexStructure E2 X.S}
  {kk : ι → AlmostComplexStructure E2 X.S}

/-- Two structures related by a diffeomorphism which is the identity near `q` are equal at `q`. -/
lemma IsHolDiffeo.eq_of_id {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold 𝓘(ℝ, E2) ∞ M] {f : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞}
    {k₁ k₂ : AlmostComplexStructure E2 M} (h : IsHolDiffeo f k₁ k₂) {q : M}
    (hq : f =ᶠ[𝓝 q] fun q => q) : k₁.J q = k₂.J q := by
  have h1 : dg f q = ContinuousLinearMap.id ℝ E2 :=
    ((hasMFDerivAt_id q).congr_of_eventuallyEq hq).mfderiv
  have h2 : f q = q := hq.eq_of_nhds
  ext1 v
  have h3 := h.apply q v
  rw [h1, h2] at h3
  exact h3

/-- The scaled chart `z ↦ z / δ`. -/
lemma exists_unit_chart {k : AlmostComplexStructure E2 X.S} (p : X.S) {W : Set X.S} (hW : W ∈ 𝓝 p) :
    ∃ φ : OpenPartialHomeomorph X.S ℂ, HolChart k φ ∧ p ∈ φ.source ∧ φ p = 0 ∧
      closedBall 0 1 ⊆ φ.target ∧ φ.source ⊆ W := by
  obtain ⟨φ, hφ, hp, h0⟩ := p1so_exists_holChart (withJ X k) p
  obtain ⟨O, hOW, hO, hpO⟩ := mem_nhds_iff.1 hW
  have hφO := SmallDiskStructure.P1soHolChart_restrOpen hφ hO
  set φ' := φ.restrOpen O hO with hφ'
  have hp' : p ∈ φ'.source := ⟨hp, hpO⟩
  have h0' : φ' p = 0 := h0
  have h1 : φ'.target ∈ 𝓝 (0 : ℂ) := φ'.open_target.mem_nhds (h0' ▸ φ'.map_source hp')
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  set ρ := r / 2 with hρdef
  have hρ : 0 < ρ := half_pos hr
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set L : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((ρ : ℂ)⁻¹) (inv_ne_zero hρc) with hL
  have hLa : ∀ z, L z = (ρ : ℂ)⁻¹ * z := fun z => rfl
  have hLs : ∀ z, L.symm z = (ρ : ℂ) * z := fun z => by
    rw [Homeomorph.symm_apply_eq, hLa, inv_mul_cancel_left₀ hρc]
  have hLc : ContDiff ℝ ∞ L := by
    have : (L : ℂ → ℂ) = fun z => (ρ : ℂ)⁻¹ * z := rfl
    rw [this]; exact contDiff_const.mul contDiff_id
  have hLsc : ContDiff ℝ ∞ L.symm := by
    have : (L.symm : ℂ → ℂ) = fun z => (ρ : ℂ) * z := funext hLs
    rw [this]; exact contDiff_const.mul contDiff_id
  have hφs : HolChart k φ' := ⟨hφO.smooth, hφO.smooth_symm, hφO.holo⟩
  have hd : ∀ z v, fderiv ℝ L z v = (ρ : ℂ)⁻¹ * v := fun z v => by
    have h2 : HasFDerivAt L ((ContinuousLinearMap.mul ℝ ℂ) (ρ : ℂ)⁻¹) z :=
      ((ContinuousLinearMap.mul ℝ ℂ) (ρ : ℂ)⁻¹).hasFDerivAt
    rw [h2.fderiv]; rfl
  have h2 := holChart_trans (k := k) hφs.smoothChart L hLc hLsc fun z hz v => by
    rw [hd, hd, readE_of_holChart hφs hz, nodeBel_Jc_apply]; ring
  refine ⟨φ'.trans L.toOpenPartialHomeomorph, ⟨h2.smooth, h2.smooth_symm, h2.holo⟩, by simpa using hp',
    ?_, fun z hz => ?_, fun q hq => ?_⟩
  · change L (φ' p) = 0
    rw [h0', hLa, mul_zero]
  · have : L.symm z ∈ φ'.target := hrt (by
      rw [hLs, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      rw [mem_closedBall_zero_iff] at hz
      nlinarith)
    simpa using this
  · have : q ∈ φ'.source := by simpa using hq
    exact hOW this.2

/-- **Structures which do not vary near finitely many points**, up to diffeomorphisms which converge to
the identity and are the identity near a given closed set. -/
theorem exists_freeze_finset (hk : Tendsto kk l (𝓝 k)) (A : Finset X.S) {C : Set X.S}
    (hC : IsClosed C) (hAC : ∀ p ∈ A, p ∉ C) :
    ∃ (f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (k' : ι → AlmostComplexStructure E2 X.S),
      (∀ n, ∀ q ∈ C, f n =ᶠ[𝓝 q] fun q => q) ∧
      (∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q) ∧
      (∀ n, IsHolDiffeo (f n) (k' n) (kk n)) ∧ Tendsto k' l (𝓝 k) ∧
      ∃ U, IsOpen U ∧ (∀ p ∈ A, p ∈ U) ∧ ∀ᶠ n in l, ∀ q ∈ U, (k' n).J q = k.J q := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Diffeomorph.refl _ _ _, kk, fun _ _ _ => Eventually.of_forall fun _ => rfl,
      fun q => smoothConvAt_const (Eventually.of_forall fun _ => contMDiffAt_id),
      fun n => isHolDiffeo_refl _, hk, ∅, isOpen_empty, by simp, by simp⟩
  | insert p A hpA ih =>
    obtain ⟨f, k', h1, h2, h3, h4, U, hU, hAU, h5⟩ := ih fun q hq => hAC q (Finset.mem_insert_of_mem hq)
    have hW : (C ∪ A)ᶜ ∈ 𝓝 p := (hC.union A.finite_toSet.isClosed).isOpen_compl.mem_nhds fun h =>
      h.elim (hAC p (Finset.mem_insert_self _ _)) fun h => hpA h
    obtain ⟨φ, hφ, hp, h0, hφ1, hφW⟩ := exists_unit_chart (k := k) p hW
    obtain ⟨g, k'', g1, g2, g3, g4, g5⟩ := exists_freeze_point h4 hφ one_pos hφ1
    set K := φ.symm '' closedBall 0 1 with hKdef
    have hK : IsClosed K :=
      ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hφ1)).isClosed
    have hKW : ∀ q ∈ K, q ∉ C ∧ q ∉ A := fun q ⟨z, hz, hzq⟩ => by
      have := hφW (hzq ▸ φ.map_target (hφ1 hz))
      exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
    refine ⟨fun n => (g n).trans (f n), k'', fun n q hq => ?_, fun q => ?_, fun n =>
      (g3 n).trans (h3 n), g4, (U ∩ Kᶜ) ∪ (φ.source ∩ φ ⁻¹' ball 0 (1 / 4)),
      (hU.inter hK.isOpen_compl).union (φ.isOpen_inter_preimage isOpen_ball), fun q hq => ?_, ?_⟩
    · have a1 := g1 n q fun h => (hKW q h).1 hq
      have a2 : Tendsto (g n) (𝓝 q) (𝓝 q) := by
        have := (g n).continuous.tendsto q
        rwa [a1.eq_of_nhds] at this
      filter_upwards [a1, a2.eventually (h1 n q hq)] with q' b1 b2
      change f n (g n q') = q'
      rw [b2, b1]
    · exact SmoothConvAt.comp (f := fun n => g n) (g := fun q => q) (f₂ := fun n => f n) (h2 q) (g2 q)
    · rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Or.inr ⟨hp, by rw [mem_preimage, h0]; exact mem_ball_self (by norm_num)⟩
      · exact Or.inl ⟨hAU q hq, fun h => (hKW q h).2 hq⟩
    · filter_upwards [h5, g5] with n b1 b2 q hq
      rcases hq with hq | hq
      · rw [← b1 q hq.1]
        exact (g3 n).eq_of_id (g1 n q hq.2)
      · have := b2 (φ q) hq.2
        rwa [φ.left_inv hq.1] at this

end FreezeFinset

end GWMemoir.General

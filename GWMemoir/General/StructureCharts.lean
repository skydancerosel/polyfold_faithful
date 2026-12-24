import GWMemoir.General.GluedDegeneration
import GWMemoir.General.SmoothConvergence
import GWMemoir.General.CInftyTopology
import GWMemoir.General.DeformationReading
import GWMemoir.NodeBelSmooth

/-!
# Holomorphic charts for convergent almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the `C^∞`-topology on almost
complex structures) and Appendix 5.2 (the sequences `j(a_k, v_k) → j`).

If `k_n → k` in the `C^∞`-topology, then near every point there are holomorphic charts for `k_n` which
converge uniformly to a holomorphic chart for `k`: in a holomorphic chart `φ` for `k` the structures
`k_n` are fields `K_n → i`, and `ψ_n ∘ φ` is holomorphic for `k_n` if `ψ_n` is the normalized solution
of the Beltrami equation with the coefficient `χ μ_{K_n}`, where `χ` is a cut-off function; and
`ψ_n → id` uniformly.

## Main results

* `smoothConv_readE`: the readings of `k_n` in a smooth chart converge with all derivatives;
* **`chartsConverge_of_tendsto`**: `k_n → k` in the `C^∞`-topology implies `ChartsConverge`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function Complex
open scoped Manifold ContDiff SchwartzMap NNReal

noncomputable section

namespace GWMemoir.General

section Read

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  {ι : Type*} {l : Filter ι} {k : AlmostComplexStructure E2 M}
  {kk : ι → AlmostComplexStructure E2 M}

lemma readField_eq_readE (A : M → E2 →L[ℝ] E2) (x₀ : M) {y : E2}
    (hy : y ∈ (chartAt E2 x₀).target) : readField A x₀ y = readE (chartAt E2 x₀) A y := by
  have h : dci (chartAt E2 x₀) ((chartAt E2 x₀).symm y) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chartAt E2 x₀).symm y : E2 →L[ℝ] E2) := by
    rw [dci, (chartAt E2 x₀).right_inv hy]
  rw [readE, h]; rfl

/-- The convergence in the charts of the atlas. -/
lemma smoothConv_readE_chartAt (h : Tendsto kk l (𝓝 k)) (x₀ : M) {z : E2}
    (hz : z ∈ (chartAt E2 x₀).target) :
    SmoothConv l (fun n => readE (chartAt E2 x₀) (kk n).J) (readE (chartAt E2 x₀) k.J) z := by
  have hO := (chartAt E2 x₀).open_target
  have hs : ∀ k : AlmostComplexStructure E2 M, ∀ y ∈ (chartAt E2 x₀).target,
      ContDiffAt ℝ ∞ (readE (chartAt E2 x₀) k.J) y := fun k y hy =>
    (SmoothField.contDiffOn (A := k.J) k.smooth (smoothChart_chartAt x₀)).contDiffAt
      (hO.mem_nhds hy)
  have he : ∀ k : AlmostComplexStructure E2 M, ∀ y ∈ (chartAt E2 x₀).target, ∀ n,
      iteratedFDeriv ℝ n (readJField k x₀) y =
        iteratedFDeriv ℝ n (readE (chartAt E2 x₀) k.J) y := fun k y hy n => by
    refine Filter.EventuallyEq.eq_of_nhds (EventuallyEq.iteratedFDeriv ℝ ?_ n)
    filter_upwards [hO.mem_nhds hy] with w hw using readField_eq_readE _ _ hw
  refine smoothConv_of_iteratedFDeriv ?_ ?_ fun n => ?_
  · exact (tendsto_snd.eventually (hO.eventually_mem hz)).mono fun p hp => hs _ _ hp
  · filter_upwards [hO.mem_nhds hz] with y hy using hs _ _ hy
  · obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz)
    have h1 := continuousAt_acs_iff.1 (continuousAt_id (x := k)) x₀ n (closedBall z r)
      (isCompact_closedBall _ _) (fun y hy => by
        rw [extChartAt_target]; exact ⟨hrs hy, mem_range_self _⟩)
    have hc : ContinuousAt (iteratedFDeriv ℝ n (readE (chartAt E2 x₀) k.J)) z :=
      ((hs k z hz).iteratedFDeriv_right (m := 0) (i := n)
        (by rw [zero_add]; exact_mod_cast le_top)).continuousAt
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h2 := h.eventually (Metric.tendstoUniformlyOn_iff.1 h1 (ε / 2) (half_pos hε))
    have h3 := (Metric.tendsto_nhds.1 hc.tendsto (ε / 2) (half_pos hε)).and
      (closedBall_mem_nhds z hr)
    filter_upwards [h2.prod_mk h3] with p hp
    obtain ⟨a, b, c⟩ := hp
    have a' := a p.2 c
    simp only [id] at a'
    rw [he _ _ (hrs c), he _ _ (hrs c), dist_comm] at a'
    linarith [dist_triangle (iteratedFDeriv ℝ n (readE (chartAt E2 x₀) (kk p.1).J) p.2)
      (iteratedFDeriv ℝ n (readE (chartAt E2 x₀) k.J) p.2)
      (iteratedFDeriv ℝ n (readE (chartAt E2 x₀) k.J) z)]

/-- **The readings of `k_n → k` in a smooth chart converge with all derivatives.** -/
theorem smoothConv_readE {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Tendsto kk l (𝓝 k)) {φ : OpenPartialHomeomorph M F}
    (hφ : SmoothChart φ) {z : F} (hz : z ∈ φ.target) :
    SmoothConv l (fun n => readE φ (kk n).J) (readE φ k.J) z := by
  set x₀ := φ.symm z with hx₀
  have hx : x₀ ∈ φ.source := φ.map_target hz
  have hzx : φ x₀ = z := φ.right_inv hz
  set c := chartAt E2 x₀ with hcdef
  have hc : SmoothChart c := smoothChart_chartAt x₀
  have hxc : x₀ ∈ c.source := mem_chart_source E2 x₀
  -- a neighbourhood on which both charts are defined
  have hev : ∀ᶠ w in 𝓝 z, w ∈ φ.target ∧ φ.symm w ∈ c.source := by
    rw [← hzx]; exact SmoothChart.eventually_symm hx (c.open_source.mem_nhds hxc)
  have hτ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun w => c (φ.symm w)) w := by
    filter_upwards [hev] with w hw
    have := hφ.contDiffAt_change hc (φ.map_target hw.1) hw.2
    rwa [φ.right_inv hw.1] at this
  have hσ : ∀ᶠ w in 𝓝 (c x₀), ContDiffAt ℝ ∞ (fun w => φ (c.symm w)) w := by
    filter_upwards [SmoothChart.eventually_symm hxc (φ.open_source.mem_nhds hx)] with w hw
    have := hc.contDiffAt_change hφ (c.map_target hw.1) hw.2
    rwa [c.right_inv hw.1] at this
  have h1 := smoothConv_readE_chartAt h x₀ (c.map_source hxc)
  have h2 : SmoothConv l (fun n w => readE c (kk n).J (c (φ.symm w)))
      (fun w => readE c k.J (c (φ.symm w))) z := h1.comp_right (τ := fun w => c (φ.symm w)) hτ
  have h3 : SmoothConv l (fun _ w => fderiv ℝ (fun w => φ (c.symm w)) (c (φ.symm w)))
      (fun w => fderiv ℝ (fun w => φ (c.symm w)) (c (φ.symm w))) z :=
    (SmoothConv.const (hσ.mono fun w hw => hw.fderiv_right (m := ∞) (by simp))).comp_right
      (τ := fun w => c (φ.symm w)) hτ
  have h4 : SmoothConv l (fun _ w => fderiv ℝ (fun w => c (φ.symm w)) w)
      (fun w => fderiv ℝ (fun w => c (φ.symm w)) w) z :=
    SmoothConv.const (hτ.mono fun w hw => hw.fderiv_right (m := ∞) (by simp))
  have h5 := h3.bilinear (ContinuousLinearMap.compL ℝ F E2 F)
    (h2.bilinear (ContinuousLinearMap.compL ℝ F E2 E2) h4)
  have key : ∀ A : M → E2 →L[ℝ] E2, ∀ w, w ∈ φ.target ∧ φ.symm w ∈ c.source →
      readE φ A w = (fderiv ℝ (fun w => φ (c.symm w)) (c (φ.symm w))).comp
        ((readE c A (c (φ.symm w))).comp (fderiv ℝ (fun w => c (φ.symm w)) w)) := fun A w hw => by
    have := readE_change hc hφ A hw.2 (φ.map_target hw.1)
    rwa [φ.right_inv hw.1] at this
  refine h5.congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually hev] with p hp using (key _ _ hp).symm
  · filter_upwards [hev] with w hw using (key _ _ hw).symm

/-- In a holomorphic chart the structure is the multiplication by `i`. -/
lemma readE_of_holChart {φ : OpenPartialHomeomorph M ℂ} (hφ : HolChart k φ) {z : ℂ}
    (hz : z ∈ φ.target) : readE φ k.J z = nodeBel_Jc := by
  have hx := φ.map_target hz
  ext1 v
  have h := readE_apply hx k.J v
  rw [φ.right_inv hz] at h
  rw [h, nodeBel_Jc_apply]
  have h1 := hφ.holo _ hx (dci φ (φ.symm z) v)
  exact h1.trans (congrArg (I * ·) (hφ.smoothChart.dc_dci hx v))

/-- The reading of an almost complex structure is one. -/
lemma readE_sq {φ : OpenPartialHomeomorph M ℂ} (hφ : SmoothChart φ) {z : ℂ}
    (hz : z ∈ φ.target) (v : ℂ) : readE φ k.J z (readE φ k.J z v) = -v := by
  have hx := φ.map_target hz
  have h := fun v => readE_apply hx k.J v
  rw [φ.right_inv hz] at h
  rw [h, h, hφ.dci_dc hx]
  have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T (dci φ (φ.symm z) v)) (k.sq (φ.symm z))
  change (k.J _) ((k.J _) _) = -_ at h1
  rw [h1, map_neg]
  exact congrArg Neg.neg (hφ.dc_dci hx v)

end Read

/-- The Beltrami coefficient depends smoothly on the structure, near `i`. -/
lemma eventually_contDiffAt_muK :
    ∀ᶠ K : ℂ →L[ℝ] ℂ in 𝓝 nodeBel_Jc, ContDiffAt ℝ ∞ nodeBel_muK K ∧ K 1 ≠ -I := by
  have h1 : Continuous fun K : ℂ →L[ℝ] ℂ => K 1 :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous
  have h2 : (nodeBel_Jc : ℂ →L[ℝ] ℂ) 1 ≠ -I := by
    rw [nodeBel_Jc_apply, mul_one]
    intro h
    have := congrArg Complex.im h
    simp at this; norm_num at this
  filter_upwards [h1.continuousAt.eventually_ne h2] with K hK
  refine ⟨?_, hK⟩
  have h3 : ContDiffAt ℝ ∞ (fun K : ℂ →L[ℝ] ℂ => K 1) K :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.contDiffAt
  have h4 : ContDiffAt ℝ ∞ (fun K : ℂ →L[ℝ] ℂ => I - (starRingEnd ℂ) (K 1)) K :=
    contDiffAt_const.sub (Complex.conjCLE.contDiff.contDiffAt.comp K h3)
  have h5 := (h3.sub (contDiffAt_const (c := I))).mul (h4.inv (nodeBel_conj_ne hK))
  exact h5.congr_of_eventuallyEq (Eventually.of_forall fun K => by
    simp only [nodeBel_muK, div_eq_mul_inv]; rfl)

/-! ## The normalized solutions of the Beltrami equations -/

section Beltrami

variable {ι : Type*} {l : Filter ι} {K : ι → ℂ → ℂ →L[ℝ] ℂ} {R : ℝ}

/-- **Fields of complex structures `K_n → i` on a disc**: there are diffeomorphisms `e_n` of `ℂ`,
holomorphic from `K_n` to `i` on the smaller disc, which converge uniformly to the identity. -/
theorem exists_normalized_solutions (hR : 0 < R)
    (hK : ∀ z ∈ closedBall (0 : ℂ) R, SmoothConv l K (fun _ => nodeBel_Jc) z)
    (hsq : ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ∀ v, K n z (K n z v) = -v) :
    ∃ (e : ι → ℂ ≃ₜ ℂ) (b : ι → ℝ), Tendsto b l (𝓝 0) ∧ ∀ᶠ n in l, ContDiff ℝ ∞ (e n) ∧
      ContDiff ℝ ∞ (e n).symm ∧ (∀ z, ‖e n z - z‖ ≤ b n) ∧
      ∀ z ∈ ball (0 : ℂ) (R / 2), ∀ v, fderiv ℝ (e n) z (K n z v) = I * fderiv ℝ (e n) z v := by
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
  have hCm : Tendsto (fun n => nodeBel_Cm 6 (μ n)) l (𝓝 0) := by
    have h1 : ∀ i ∈ Finset.range (6 + 1),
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
  have hgood : ∀ᶠ n in l, ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi 3 (μ n) ∧ ContDiff ℝ ∞ e ∧
      ContDiff ℝ ∞ e.symm := by
    filter_upwards [hμf, hCm.eventually_lt_const hδ₁] with n a b
    obtain ⟨h1, e, h2, h3, -⟩ := H₁ (μ n) (by rw [a]; exact hts n) b
    exact ⟨e, h2, by rw [h2]; exact h1, h3⟩
  set e : ι → ℂ ≃ₜ ℂ := fun n => if h : ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi 3 (μ n) ∧ ContDiff ℝ ∞ e ∧
      ContDiff ℝ ∞ e.symm then h.choose else Homeomorph.refl ℂ with he
  refine ⟨e, fun n => L * nodeBel_Cm 6 (μ n), by simpa using hCm.const_mul L, ?_⟩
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
  refine ⟨g2, g3, fun z => ?_, fun z hz v => ?_⟩
  · have h6 : e n z - z = cauchyT nodeBel_Jc (nodeBel_rep 3 (nodeBel_hsol 3 (μ n))) z := by
      rw [g1, nodeBel_psi]; ring
    rw [h6]; exact g5 z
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

/-! ## The charts -/

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X : NodalSurface m}

/-- The chart `ψ ∘ φ` for a chart `φ` which is not holomorphic and a map `ψ` which is holomorphic for
the structure read in `φ`. -/
lemma holChart_trans {k : AlmostComplexStructure E2 X.S} {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : SmoothChart φ) (e : ℂ ≃ₜ ℂ) (h1 : ContDiff ℝ ∞ e) (h2 : ContDiff ℝ ∞ e.symm)
    (h3 : ∀ z ∈ φ.target, ∀ v, fderiv ℝ e z (readE φ k.J z v) = I * fderiv ℝ e z v) :
    P1soHolChart (withJ X k) (φ.trans e.toOpenPartialHomeomorph) where
  smooth y hy := by
    have hy' : y ∈ φ.source := by simpa using hy
    have h := ContMDiffAt.comp (M := X.S) (g := e) (f := φ) y (I' := 𝓘(ℝ, ℂ))
      h1.contDiffAt.contMDiffAt (hφ.smooth y hy')
    exact h
  smooth_symm z hz := by
    have hz' : e.symm z ∈ φ.target := by simpa using hz
    have h := ContMDiffAt.comp (g := φ.symm) (f := e.symm) z (I' := 𝓘(ℝ, ℂ))
      (hφ.smooth_symm _ hz') h2.contDiffAt.contMDiffAt
    exact h
  holo y hy v := by
    have hy' : y ∈ φ.source := by simpa using hy
    have h4 : ∀ v, (withJ X k).areaMD (φ.trans e.toOpenPartialHomeomorph) y v =
        fderiv ℝ e (φ y) (dc φ y v) := fun v => by
      have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (φ y) (fderiv ℝ e (φ y)) :=
        ((h1.differentiable (by simp)) (φ y)).hasFDerivAt.hasMFDerivAt
      have h6 := (h5.comp y (hφ.hasMFDerivAt hy')).mfderiv
      exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) h6
    rw [h4, h4, ← h3 _ (φ.map_source hy')]
    congr 1
    rw [readE_apply hy', hφ.dci_dc hy']

/-- **Charts for convergent structures**: if `k_n → k` in the `C^∞`-topology, then near every point there
are holomorphic charts for `k_n` which converge to a holomorphic chart for `k`. -/
theorem chartsConverge_of_tendsto {k : AlmostComplexStructure E2 X.S}
    {kk : ι → AlmostComplexStructure E2 X.S} (h : Tendsto kk 𝒰 (𝓝 k)) :
    ChartsConverge 𝒰 X k kk := by
  intro p _ V hV
  obtain ⟨φ, hφ, hp, h0⟩ := p1so_exists_holChart (withJ X k) p
  have hφk : HolChart k φ := ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
  have h0t : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hp
  have hs0 : φ.symm 0 = p := by rw [← h0, φ.left_inv hp]
  have hV' : V ∈ 𝓝 (φ.symm 0) := by rw [hs0]; exact hV
  obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((φ.open_target.eventually_mem h0t).and ((φ.continuousAt_symm h0t).eventually hV'))
  have hK : ∀ z ∈ closedBall (0 : ℂ) r,
      SmoothConv (𝒰 : Filter ι) (fun n => readE φ (kk n).J) (fun _ => nodeBel_Jc) z := fun z hz =>
    (smoothConv_readE h hφk.smoothChart (hrb hz).1).congr (Eventually.of_forall fun _ => rfl) (by
      filter_upwards [φ.open_target.mem_nhds (hrb hz).1] with w hw using readE_of_holChart hφk hw)
  obtain ⟨e, b, hb, he⟩ := exists_normalized_solutions hr hK fun n z hz v =>
    readE_sq hφk.smoothChart (hrb hz).1 v
  -- the restriction of `φ` to a disc
  set φ' : OpenPartialHomeomorph X.S ℂ :=
    φ.restrOpen (φ.source ∩ φ ⁻¹' ball 0 (r / 2)) (φ.isOpen_inter_preimage isOpen_ball) with hφ'
  have hsrc : ∀ q, q ∈ φ'.source ↔ q ∈ φ.source ∧ φ q ∈ ball (0 : ℂ) (r / 2) := fun q => by
    rw [hφ', OpenPartialHomeomorph.restrOpen_source]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hbr : ball (0 : ℂ) (r / 2) ⊆ closedBall 0 r :=
    (ball_subset_ball (half_le_self hr.le)).trans ball_subset_closedBall
  have htgt : ∀ z, z ∈ φ'.target ↔ z ∈ ball (0 : ℂ) (r / 2) := fun z => by
    constructor
    · intro hz
      have h1 := (hsrc _).1 (φ'.map_target hz)
      have h2 : φ (φ'.symm z) = z := φ'.right_inv hz
      rw [← h2]; exact h1.2
    · intro hz
      have h1 := (hrb (hbr hz)).1
      have h2 := φ'.map_source ((hsrc (φ.symm z)).2 ⟨φ.map_target h1, by
        rw [φ.right_inv h1]; exact hz⟩)
      have h3 : φ' (φ.symm z) = z := φ.right_inv h1
      rwa [h3] at h2
  have hφ's : SmoothChart φ' := ⟨fun y hy => hφ.smooth y ((hsrc y).1 hy).1,
    fun z hz => hφ.smooth_symm z (hrb (hbr ((htgt z).1 hz))).1⟩
  have hφ'h : P1soHolChart (withJ X k) φ' := SmallDiskStructure.P1soHolChart_restrOpen hφ _
  have hread : ∀ n, ∀ z ∈ φ'.target, readE φ' (kk n).J z = readE φ (kk n).J z := fun n z hz => by
    have h1 : φ (φ.symm z) = z := φ.right_inv (hrb (hbr ((htgt z).1 hz))).1
    rfl
  have hφ'V : φ'.source ⊆ V := fun q hq => by
    have h1 := (hsrc q).1 hq
    have h2 : φ.symm (φ q) ∈ V := (hrb (hbr h1.2)).2
    rwa [φ.left_inv h1.1] at h2
  have hρ : (0 : ℝ) < r / 4 := by positivity
  have hρc : ((r / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hmul : ∀ z ∈ ball (0 : ℂ) 1, ((r / 4 : ℝ) : ℂ) * z ∈ ball (0 : ℂ) (r / 4) := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hz)
  have hsub : ball (0 : ℂ) (r / 4) ⊆ ball 0 (r / 2) := ball_subset_ball (by linarith)
  have hbs : ∀ᶠ n in 𝒰, b n < r / 4 := hb.eventually_lt_const hρ
  -- the inverse maps are close to the identity
  have hsymm : ∀ᶠ n in 𝒰, ∀ w, ‖(e n).symm w - w‖ ≤ b n := he.mono fun n hn w => by
    have := hn.2.2.1 ((e n).symm w)
    rwa [(e n).apply_symm_apply, norm_sub_rev] at this
  have hsrc' : ∀ n, (φ'.trans (e n).toOpenPartialHomeomorph).source = φ'.source := fun n => by
    ext q; simp
  refine ⟨discChart φ' (r / 4) hρc,
    fun n => discChart (φ'.trans (e n).toOpenPartialHomeomorph) (r / 4) hρc,
    ⟨discChart_hol (Z := withJ X k) hρc hφ'h, ?_, ?_,
      ball_subset_discChart_target hρc hρ fun z hz => (htgt z).2 (hsub hz), ?_⟩, ?_, ?_, ?_⟩
  · rw [discChart_source]
    refine ⟨(hsrc p).2 ⟨hp, by rw [h0]; exact mem_ball_self (half_pos hr)⟩, ?_⟩
    have : φ' p = 0 := h0
    rw [mem_preimage, this]; exact mem_ball_self hρ
  · have : φ' p = 0 := h0
    rw [discChart_apply, this, mul_zero]
  · rw [discChart_source]; exact inter_subset_left.trans hφ'V
  · filter_upwards [he, hbs, hsymm] with n h1 h2 h3
    refine ⟨discChart_hol (Z := withJ X (kk n)) hρc (holChart_trans hφ's (e n) h1.1 h1.2.1
      fun z hz v => ?_), ball_subset_discChart_target hρc hρ fun z hz => ?_, ?_⟩
    · rw [hread n z hz]; exact h1.2.2.2 z ((htgt z).1 hz) v
    · have : (e n).symm z ∈ φ'.target := (htgt _).2 (by
        rw [mem_ball_zero_iff] at hz ⊢
        have := norm_le_norm_add_norm_sub' ((e n).symm z) z
        linarith [h3 z])
      simpa using this
    · rw [discChart_source, hsrc']; exact inter_subset_left.trans hφ'V
  · intro z hz ζ hζ
    have h1 : Tendsto (fun n => (e n).symm (((r / 4 : ℝ) : ℂ) * ζ n)) 𝒰
        (𝓝 (((r / 4 : ℝ) : ℂ) * z)) := by
      have h2 : Tendsto (fun n => (e n).symm (((r / 4 : ℝ) : ℂ) * ζ n) - ((r / 4 : ℝ) : ℂ) * ζ n) 𝒰
          (𝓝 0) := squeeze_zero_norm' (hsymm.mono fun n hn => hn _) hb
      simpa using h2.add (hζ.const_mul ((r / 4 : ℝ) : ℂ))
    have h3 : ContinuousAt φ'.symm (((r / 4 : ℝ) : ℂ) * z) :=
      φ'.continuousAt_symm ((htgt _).2 (hsub (hmul z hz)))
    simp only [discChart_symm]
    exact h3.tendsto.comp h1
  · intro z hz q hq
    rw [discChart_symm] at hq
    have hzt := (htgt _).2 (hsub (hmul z hz))
    have h1 : Tendsto (fun n => φ' (q n)) 𝒰 (𝓝 (((r / 4 : ℝ) : ℂ) * z)) := by
      have := (φ'.continuousAt (φ'.map_target hzt)).tendsto.comp hq
      rwa [φ'.right_inv hzt] at this
    have h2 : Tendsto (fun n => e n (φ' (q n))) 𝒰 (𝓝 (((r / 4 : ℝ) : ℂ) * z)) := by
      have h2 : Tendsto (fun n => e n (φ' (q n)) - φ' (q n)) 𝒰 (𝓝 0) :=
        squeeze_zero_norm' (he.mono fun n hn => hn.2.2.1 _) hb
      simpa using h2.add h1
    constructor
    · filter_upwards [hq.eventually (φ'.open_source.mem_nhds (φ'.map_target hzt)),
        h2.eventually (isOpen_ball.mem_nhds (hmul z hz))] with n a b
      rw [discChart_source, hsrc']; exact ⟨a, b⟩
    · have h3 := h2.const_mul (((r / 4 : ℝ) : ℂ)⁻¹)
      rw [inv_mul_cancel_left₀ hρc] at h3
      exact h3

end GWMemoir.General

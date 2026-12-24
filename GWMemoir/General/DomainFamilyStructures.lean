import GWMemoir.General.DomainFamilyHomeomorphism
import GWMemoir.General.StructureCharts
import GWMemoir.General.DomainFamilyJointSmoothness

/-!
# Complex structures as parameters, and holomorphic maps from solutions

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1: tools for Theorems 2.13 and 2.19.

The readings of a complex structure of the source are an element of a Banach space of functions of class
`C^{0,1/2}`, which depends continuously on the structure in the `C^∞`-topology, and smoothly along smooth
families of structures.  Where the nonlinear Cauchy–Riemann expression of a small field `V` vanishes, the
map `ψ_V` is holomorphic.

## Main results

* **`DiscAtlas.continuous_toEndJ`**, **`DiscAtlas.contDiffAt_toEndJ`**.
* `exists_refined_model`: models of the equation with prescribed open conditions on the data.
* **`exists_holomorphic_model`**: the vanishing of the expression at a point gives the equation
  `T ∘ k = J ∘ T` for the derivative of `ψ_V`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

/-! ## 1. Structures as elements of the Banach space -/

/-- A bound for a function and its derivative on the disc gives a Hölder bound. -/
lemma holOn_of_deriv_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ → V} {b : ℝ}
    (hd : ∀ z ∈ Disc, DifferentiableAt ℝ f z) (h1 : ∀ z ∈ Disc, ‖f z‖ ≤ b)
    (h2 : ∀ z ∈ Disc, ‖fderiv ℝ f z‖ ≤ b) : HolOn Disc f (2 * b) := by
  have h0 : 0 ≤ b := (norm_nonneg _).trans (h1 0 (mem_closedBall_self zero_le_one))
  refine ⟨fun z hz => (h1 z hz).trans (by linarith), fun z hz w hw => ?_⟩
  have h3 := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) hd h2 hw hz
  have h4 : ‖z - w‖ ≤ 2 := (norm_sub_le _ _).trans (by
    have := mem_closedBall_zero_iff.1 hz; have := mem_closedBall_zero_iff.1 hw; linarith)
  have h5 : ‖z - w‖ ≤ 2 * √‖z - w‖ := by
    have h6 := Real.sq_sqrt (norm_nonneg (z - w))
    have h7 := Real.sqrt_nonneg ‖z - w‖
    have h8 : √‖z - w‖ ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    nlinarith
  calc ‖f z - f w‖ ≤ b * ‖z - w‖ := h3
    _ ≤ b * (2 * √‖z - w‖) := mul_le_mul_of_nonneg_left h5 h0
    _ = 2 * b * √‖z - w‖ := by ring

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S}

namespace DiscAtlas

variable {k : AlmostComplexStructure E2 X.S} (𝒜 : DiscAtlas k Z)

/-- **The element of the Banach space depends continuously on the structure** in the `C^∞`-topology. -/
theorem continuous_toEndJ : Continuous 𝒜.toEndJ := by
  refine continuous_iff_continuousAt.2 fun k₀ => ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : ∀ i, ∀ᶠ k' in 𝓝 k₀, ∀ z ∈ Disc,
      ‖readE (𝒜.ψ i) k'.J z - readE (𝒜.ψ i) k₀.J z‖ ≤ ε / 8 ∧
      ‖fderiv ℝ (readE (𝒜.ψ i) k'.J) z - fderiv ℝ (readE (𝒜.ψ i) k₀.J) z‖ ≤ ε / 8 := fun i => by
    refine domainFamily_eventually_forall_compact (Q := fun (k' : AlmostComplexStructure E2 X.S) z =>
      ‖readE (𝒜.ψ i) k'.J z - readE (𝒜.ψ i) k₀.J z‖ ≤ ε / 8 ∧
      ‖fderiv ℝ (readE (𝒜.ψ i) k'.J) z - fderiv ℝ (readE (𝒜.ψ i) k₀.J) z‖ ≤ ε / 8)
      (isCompact_closedBall (0 : ℂ) 1) fun z hz => ?_
    have h2 := smoothConv_readE (l := 𝓝 k₀) (kk := fun k' => k') tendsto_id (𝒜.smooth i)
      (𝒜.closedBall_subset_target i hz)
    have h3 := h2.tendsto
    have h4 := (h2.tend 1).2.tendsto
    rw [← nhds_prod_eq] at h3 h4
    have hc : ∀ {V : Type} [NormedAddCommGroup V] {F : AlmostComplexStructure E2 X.S → ℂ → V},
        Tendsto (fun p : AlmostComplexStructure E2 X.S × ℂ => F p.1 p.2) (𝓝 (k₀, z)) (𝓝 (F k₀ z)) →
        ∀ᶠ p in 𝓝 (k₀, z), ‖F p.1 p.2 - F k₀ p.2‖ ≤ ε / 8 := fun {V _ F} h => by
      have h5 : Tendsto (fun p : AlmostComplexStructure E2 X.S × ℂ => F k₀ p.2) (𝓝 (k₀, z)) (𝓝 (F k₀ z)) :=
        h.comp ((continuous_const.prodMk continuous_snd).tendsto (k₀, z))
      have h6 := (h.sub h5).norm
      rw [sub_self, norm_zero] at h6
      exact (h6.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))).mono fun _ h => h.le
    exact (hc (F := fun k' z => readE (𝒜.ψ i) k'.J z) h3).and
      (hc (F := fun k' z => fderiv ℝ (readE (𝒜.ψ i) k'.J) z) h4)
  filter_upwards [eventually_all.2 h1] with k' hk'
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ ε / 2 by positivity)).2 fun i => ?_)
    (half_lt_self hε)
  have hd : ∀ k : AlmostComplexStructure E2 X.S, ∀ z ∈ Disc, DifferentiableAt ℝ (readE (𝒜.ψ i) k.J) z :=
    fun k z hz => ((SmoothField.contDiffOn (A := k.J) k.smooth (𝒜.smooth i)).contDiffAt
      ((𝒜.ψ i).open_target.mem_nhds (𝒜.closedBall_subset_target i hz))).differentiableAt (by simp)
  have h2 : HolOn Disc (fun z => readE (𝒜.ψ i) k'.J z - readE (𝒜.ψ i) k₀.J z) (2 * (ε / 8)) :=
    holOn_of_deriv_bound (fun z hz => (hd k' z hz).sub (hd k₀ z hz)) (fun z hz => (hk' i z hz).1)
      fun z hz => by
        rw [fderiv_fun_sub (hd k' z hz) (hd k₀ z hz)]; exact (hk' i z hz).2
  have h3 : ((𝒜.toEndJ k').1 - (𝒜.toEndJ k₀).1) i = HolderSpace.mk _ ⟨_, h2⟩ :=
    HolderSpace.ext fun z hz => by
      change ((𝒜.toEndJ k').1 i - (𝒜.toEndJ k₀).1 i).fn z = _
      rw [HolderSpace.fn_sub, 𝒜.toEndJ_fn _ i hz, 𝒜.toEndJ_fn _ i hz, HolderSpace.fn_mk _ hz]
  refine (le_of_eq (congrArg norm h3)).trans ((HolderSpace.norm_mk_le _ h2).trans ?_)
  linarith

/-- **Along smooth families of structures the element of the Banach space is smooth.** -/
theorem contDiffAt_toEndJ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {τ : W → AlmostComplexStructure E2 X.S} {w₀ : W} (hτ : SmoothJ τ w₀) :
    ContDiffAt ℝ ∞ (fun w => 𝒜.toEndJ (τ w)) w₀ := by
  refine contDiffAt_infty.2 fun n => ?_
  refine contDiffAt_of_isometry n 𝒜.EndSpace.subtypeL (fun _ => rfl) _ w₀ ?_
  refine contDiffAt_pi.2 fun i => ?_
  let G : W × ℂ → ℂ →L[ℝ] ℂ := fun p => readE (𝒜.ψ i) (τ p.1).J p.2
  have hG : ∀ᶠ w in 𝓝 w₀, ∀ z ∈ closedBall (0 : ℂ) 2, ContDiffAt ℝ (n + 1 : ℕ) G (w, z) := by
    refine domainFamily_eventually_forall_compact (Q := fun w z => ContDiffAt ℝ (n + 1 : ℕ) G (w, z))
      (isCompact_closedBall (0 : ℂ) 2) fun z hz => ?_
    have h1 : ContDiffAt ℝ ∞ G (w₀, z) := contDiffAt_readE_family (J := τ) (𝒜.hol i) hτ (𝒜.target i hz)
    exact (h1.of_le (m := ((n + 1 : ℕ) : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)).eventually
      (by exact_mod_cast ENat.natCast_ne_coe_top (n + 1))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hG
  let φ : ContDiffBump w₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  let F : W × ℂ → ℂ →L[ℝ] ℂ := fun p => (φ p.1 * χ p.2) • G p
  have hF : ContDiff ℝ (n + 1 : ℕ) F := contDiff_cutMul
    ((φ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)) fun p hp => by
      have h1 : tsupport (fun p : W × ℂ => φ p.1 * χ p.2) ⊆ closedBall w₀ (r / 2) ×ˢ closedBall 0 (3 / 2) := by
        refine closure_minimal (fun q hq => ?_) (isClosed_closedBall.prod isClosed_closedBall)
        exact ⟨ball_subset_closedBall (φ.support_eq ▸ left_ne_zero_of_mul hq),
          ball_subset_closedBall (χ.support_eq ▸ right_ne_zero_of_mul hq)⟩
      exact hball p.1 (closedBall_subset_ball (by linarith) (h1 hp).1) p.2
        (closedBall_subset_closedBall (by norm_num) (h1 hp).2)
  have hR : ∀ a z, (3 / 2 : ℝ) < ‖z‖ → F (a, z) = 0 := fun a z hz => by
    have h1 : χ z = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
    simp only [F, h1, mul_zero, zero_smul]
  obtain ⟨h, h2⟩ := contDiff_holderSlice (n := n) hF hR
  refine h2.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds w₀ (show (0 : ℝ) < r / 4 by positivity)] with w hw
  refine HolderSpace.ext fun z hz => ?_
  rw [HolderSpace.fn_mk _ hz]
  change ((𝒜.toEndJ (τ w)).1 i).fn z = _
  rw [𝒜.toEndJ_fn _ i hz]
  simp only [F, φ.one_of_mem_closedBall hw, χ.one_of_mem_closedBall hz, mul_one, one_smul]
  rfl

end DiscAtlas

/-! ## 2. Refined models -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : LocalAddition E2 X.S} {J : E → AlmostComplexStructure E2 X.S} {𝒜 : DiscAtlas (J 0) Z}

/-- **Models with prescribed open conditions on the data.** -/
theorem exists_refined_model (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v) {P : 𝒜.ι → Set (CRData E)}
    (hP : ∀ i, ∀ z ∈ Disc, P i ∈ 𝓝 (crBase E z)) :
    ∃ 𝓜 : CRModel L 𝒜, ∀ i, ∀ z ∈ Disc, ∀ a, dist a (crBase E z) < 𝓜.ε → a ∈ P i := by
  obtain ⟨𝓜⟩ := nonempty_crModel (L := L) 𝒜 hJ
  have hb : Continuous (crBase E) := by unfold crBase; fun_prop
  have hK : IsCompact (crBase E '' Disc) := (isCompact_closedBall (0 : ℂ) 1).image hb
  have h1 : ∀ i, ∃ δ > 0, thickening δ (crBase E '' Disc) ⊆ interior (P i) := fun i =>
    hK.exists_thickening_subset_open isOpen_interior (by
      rintro - ⟨z, hz, rfl⟩; exact mem_interior_iff_mem_nhds.2 (hP i z hz))
  choose δ hδ hsub using h1
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ i, ε ≤ δ i := by
    by_cases hι : Nonempty 𝒜.ι
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun i _ => hδ i,
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (hι ⟨i⟩).elim⟩
  refine ⟨⟨𝓜.M, 𝓜.smooth, min ε 𝓜.ε, lt_min hε 𝓜.pos,
    fun i z hz a ha => 𝓜.spec i z hz a (ha.trans_le (min_le_right _ _))⟩, fun i z hz a ha => ?_⟩
  exact interior_subset (hsub i (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz,
    ha.trans_le ((min_le_left _ _).trans (hε' i))⟩))

/-- The equation `T ∘ k = J(v) ∘ T` at the point `z` of the disc `i`, in the readings. -/
def DiscAtlas.HoloAt (𝒜 : DiscAtlas (J 0) Z) (L : LocalAddition E2 X.S) (k : AlmostComplexStructure E2 X.S)
    (v : E) (u : 𝒜.FieldSpace) (i : 𝒜.ι) (z : ℂ) : Prop :=
  𝒜.tanR L i (z, (u.1 i).1.fn z, (u.1 i).2.fn z) * readE (𝒜.ψ i) k.J z =
    readE (𝒜.ψ i) (J v).J (exR L (𝒜.ψ i) (z, (u.1 i).1.fn z)) *
      𝒜.tanR L i (z, (u.1 i).1.fn z, (u.1 i).2.fn z)

/-- The equation in the readings gives the equation on the surface. -/
theorem DiscAtlas.HoloAt.exists_mfderiv {k : AlmostComplexStructure E2 X.S} {v : E} {u : 𝒜.FieldSpace}
    (hg : 𝒜.GoodData L u) {i : 𝒜.ι} {x : X.S} (hx : x ∈ (𝒜.ψ i).source) (hd : ‖𝒜.ψ i x‖ < 1)
    (h : 𝒜.HoloAt L (J := J) k v u i (𝒜.ψ i x)) :
    ∃ T : E2 →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒜.psi L u) x T ∧
      ∀ w, T (k.J x w) = (J v).J (𝒜.psi L u x) (T w) := by
  refine ⟨_, hg.hasMFDerivAt hx hd, fun w => ?_⟩
  have hread := hg.read hx (mem_closedBall_zero_iff.2 hd.le)
  set T := 𝒜.tanR L i (𝒜.ψ i x, (u.1 i).1.fn (𝒜.ψ i x), (u.1 i).2.fn (𝒜.ψ i x)) with hT
  have h5 := congrArg (fun S : ℂ →L[ℝ] ℂ => S (dc (𝒜.ψ i) x w)) h
  change T (readE (𝒜.ψ i) k.J (𝒜.ψ i x) (dc (𝒜.ψ i) x w)) = readE (𝒜.ψ i) (J v).J
    (exR L (𝒜.ψ i) (𝒜.ψ i x, (u.1 i).1.fn (𝒜.ψ i x))) (T (dc (𝒜.ψ i) x w)) at h5
  rw [← hread.2, readE_apply hx, readE_apply hread.1, (𝒜.smooth i).dci_dc hx] at h5
  change dci (𝒜.ψ i) (𝒜.psi L u x) (T (dc (𝒜.ψ i) x (k.J x w))) = (J v).J (𝒜.psi L u x)
    (dci (𝒜.ψ i) (𝒜.psi L u x) (T (dc (𝒜.ψ i) x w)))
  rw [h5, (𝒜.smooth i).dci_dc hread.1]

/-- **Holomorphic maps from solutions.**  There is a model of the equation such that for small data the
vanishing of the expression at a point is the Cauchy–Riemann equation for the derivative of `ψ_V`. -/
theorem exists_holomorphic_model (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v) :
    ∃ 𝓜 : CRModel L 𝒜, ∀ (k : AlmostComplexStructure E2 X.S) (v : E) (u : 𝒜.FieldSpace),
      𝓜.Small ((𝒜.toEndJ k).1, v, u.1) → ∀ (i : 𝒜.ι), ∀ z ∈ Disc,
      (𝓜.map ((𝒜.toEndJ k).1, v, u.1) i).fn z = 0 → 𝒜.HoloAt L (J := J) k v u i z := by
  obtain ⟨ε, hε, hcr⟩ := eq_zero_of_antiPart
  obtain ⟨𝓜, h𝓜⟩ := exists_refined_model (L := L) (𝒜 := 𝒜) hJ
    (P := fun i => {a | ‖crP L (𝒜.ψ i) a - 1‖ < ε ∧ ‖crJ L J (𝒜.ψ i) a - mulI‖ < ε ∧ ‖a.2.1 - mulI‖ < ε})
    (fun i z hz => by
      have ht := 𝒜.closedBall_subset_target i hz
      have hm : crBase E z ∈ eqDom L J (𝒜.ψ i) := crBase_mem (𝒜.smooth i) hJ ht
      have h1 : ContinuousAt (fun a : CRData E => ‖crP L (𝒜.ψ i) a - 1‖) (crBase E z) :=
        ((contDiffAt_crP (𝒜.smooth i) hm.1).continuousAt.sub continuousAt_const).norm
      have h2 : ContinuousAt (fun a : CRData E => ‖crJ L J (𝒜.ψ i) a - mulI‖) (crBase E z) :=
        ((contDiffAt_crJ (𝒜.hol i) hm).continuousAt.sub continuousAt_const).norm
      have h3 : ContinuousAt (fun a : CRData E => ‖a.2.1 - mulI‖) (crBase E z) := by fun_prop
      have e2 : crJ L J (𝒜.ψ i) (crBase E z) = mulI := by
        change readE (𝒜.ψ i) (J 0).J (exR L (𝒜.ψ i) (z, 0)) = _
        rw [exR_zero ht, readE_j (𝒜.hol i) ht]
      refine (h1.eventually_lt continuousAt_const ?_).and ((h2.eventually_lt continuousAt_const ?_).and
        (h3.eventually_lt continuousAt_const ?_))
      · rw [crP_base (𝒜.smooth i) ht, sub_self, norm_zero]; exact hε
      · rw [e2, sub_self, norm_zero]; exact hε
      · change ‖mulI - mulI‖ < ε
        rw [sub_self, norm_zero]; exact hε)
  refine ⟨𝓜, fun k v u hs i z hz h0 => ?_⟩
  have hdist := hs.dist i hz
  obtain ⟨c1, c2, c3⟩ := h𝓜 i _ hz _ hdist
  have hdom := (𝓜.spec i _ hz _ hdist).1
  rw [𝓜.map_apply_small hs i hz] at h0
  set a : CRData E := (z, ((𝒜.toEndJ k).1 i).fn z, v, (u.1 i).1.fn z, (u.1 i).2.fn z) with ha
  have hK : a.2.1 = readE (𝒜.ψ i) k.J z := 𝒜.toEndJ_fn k i hz
  have hpi : piI (crB L J (𝒜.ψ i) a) = 0 := by
    have h1 : mulI * piI (crB L J (𝒜.ψ i) a) = 0 := (smul_eq_zero.1 h0).resolve_left (by norm_num)
    have h2 : mulI * (mulI * piI (crB L J (𝒜.ψ i) a)) = 0 := by rw [h1, mul_zero]
    rwa [← mul_assoc, mulI_sq, neg_one_mul, neg_eq_zero] at h2
  have hsq1 : a.2.1 * a.2.1 = -1 := by
    rw [hK]
    exact ContinuousLinearMap.ext fun w => readE_sq (𝒜.smooth i) (𝒜.closedBall_subset_target i hz) w
  have hsq2 : crJ L J (𝒜.ψ i) a * crJ L J (𝒜.ψ i) a = -1 :=
    ContinuousLinearMap.ext fun w => readE_sq (𝒜.smooth i) (exR_mem_target hdom.1) w
  have hT := hcr _ (crT L (𝒜.ψ i) a) _ _ hdom.2.1 c1 c3 c2 hsq1 hsq2 hpi
  rw [hK] at hT
  exact hT

end GWMemoir.General

import GWMemoir.General.DeformationReading
import GWMemoir.General.HolAtlasExists

/-!
# Uniform estimates for `∂̄` on a closed surface, and compactness

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, p. 15: "First order elliptic theory shows that `∂̄` is a Fredholm operator".

* `DiscAtlas k Z`: finitely many holomorphic charts `ψ_i` of `(S, k)` whose images contain the closed
  disc of radius `2`, such that the discs `|ψ_i| < 1` cover `S`, and which contain no point of `Z`
  except possibly the centre; **`exists_discAtlas`**.
* `BddV`, `BddE`: the uniform norms of vector fields and of fields of endomorphisms in the charts of
  the atlas; **`DiscAtlas.exists_bound`**: they bound the readings in every smooth chart, on compact
  sets.
* **`DiscAtlas.exists_local_bound`**: the cut-off readings of a vector field `V` are Hölder
  continuous with exponent `1/2`, by the uniform norms of `V` and `∂̄V`.
* **`DiscAtlas.exists_limit`**: if `V_n` is uniformly bounded and `∂̄V_n → B` uniformly, with `B`
  smooth, then a subsequence of `V_n` converges uniformly to a smooth `W` with `∂̄W = B`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Functions on the disc of radius `2` -/

/-- **Bounded families which are uniformly Hölder continuous** have uniformly convergent
subsequences on the disc of radius `2`. -/
theorem exists_uniform_subseq {ι : Type*} [Finite ι] (u : ℕ → ι → ℂ → ℂ) (C : ℝ)
    (hb : ∀ n i z, ‖u n i z‖ ≤ C) (hh : ∀ n i z w, ‖u n i z - u n i w‖ ≤ C * √‖z - w‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ι → ℂ → ℂ, (∀ i, ContinuousOn (w i) (closedBall 0 2)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, ∀ z ∈ closedBall (0 : ℂ) 2, ‖u (φ n) i z - w i z‖ ≤ ε := by
  have := Fintype.ofFinite ι
  let D := closedBall (0 : ℂ) 2
  have hD : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)
  let A : Set (BoundedContinuousFunction D ℂ) :=
    {f | (∀ x, ‖f x‖ ≤ C) ∧ ∀ x y : D, ‖f x - f y‖ ≤ C * √‖(x : ℂ) - y‖}
  have hlim : Tendsto (fun r : ℝ => C * √r) (𝓝 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => C * √r := by fun_prop
    simpa using this.tendsto 0
  have hcont : ∀ g : ℂ → ℂ, (∀ z w, ‖g z - g w‖ ≤ C * √‖z - w‖) → Continuous g := fun g hg => by
    refine continuous_iff_continuousAt.2 fun w => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => hg z w) ?_
    have h1 : Tendsto (fun z : ℂ => ‖z - w‖) (𝓝 w) (𝓝 0) := by
      have : Continuous fun z : ℂ => ‖z - w‖ := by fun_prop
      simpa using this.tendsto w
    exact hlim.comp h1
  have hA : IsCompact A := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (closedBall 0 C) (isCompact_closedBall 0 C) A
      ?_ (fun f x hf => mem_closedBall_zero_iff.2 (hf.1 x)) ?_
    · have e : ∀ x : D, Continuous fun f : BoundedContinuousFunction D ℂ => f x := fun x =>
        continuous_eval_const x
      have e2 : A = (⋂ x, {f | ‖f x‖ ≤ C}) ∩ ⋂ x : D, ⋂ y : D,
          {f | ‖f x - f y‖ ≤ C * √‖(x : ℂ) - y‖} := by
        ext f; simp [A]
      rw [e2]
      exact (isClosed_iInter fun x => isClosed_le (e x).norm continuous_const).inter
        (isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_le ((e x).sub (e y)).norm continuous_const)
    · refine fun x => Metric.equicontinuousAt_of_continuity_modulus
        (fun y : D => C * √‖(x : ℂ) - y‖) ?_ _ (Eventually.of_forall fun y f => ?_)
      · have h1 : Tendsto (fun y : D => ‖(x : ℂ) - y‖) (𝓝 x) (𝓝 0) := by
          have : Continuous fun y : D => ‖(x : ℂ) - y‖ := by fun_prop
          simpa using this.tendsto x
        exact hlim.comp h1
      · rw [dist_eq_norm]; exact f.2.2 x y
  let F : ℕ → ι → BoundedContinuousFunction D ℂ := fun n i =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : D => u n i x, (hcont _ (hh n i)).comp continuous_subtype_val⟩
  obtain ⟨W, -, φ, hφ, hW⟩ := (isCompact_univ_pi fun _ : ι => hA).tendsto_subseq (x := F)
    fun n i _ => ⟨fun x => hb n i x, fun x y => hh n i x y⟩
  classical
  refine ⟨φ, hφ, fun i z => if h : z ∈ D then W i ⟨z, h⟩ else 0, fun i => ?_, fun ε hε => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (W i).continuous.congr fun x => ?_
    have hx : (x : ℂ) ∈ D := x.2
    simp only [domRestrict_apply, hx, dif_pos, Subtype.coe_eta]
  · have h1 := Metric.tendsto_nhds.1 hW ε hε
    filter_upwards [h1] with n hn i z hz
    have h2 := ((dist_le_pi_dist (F (φ n)) W i).trans_lt hn).le
    have h3 := (BoundedContinuousFunction.dist_coe_le_dist (f := F (φ n) i) (g := W i)
      (⟨z, hz⟩ : D)).trans h2
    rw [dist_eq_norm] at h3
    simp only [show z ∈ D from hz, dif_pos]
    exact h3

/-- The cut-off function: `1` for `|z| ≤ 3/2`, support in `|z| ≤ 2`. -/
def discBump : ContDiffBump (0 : ℂ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩

lemma discBump_one {z : ℂ} (hz : ‖z‖ ≤ 3 / 2) : discBump z = 1 :=
  discBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)

lemma discBump_zero {z : ℂ} (hz : 2 ≤ ‖z‖) : discBump z = 0 :=
  discBump.zero_of_le_dist (by rwa [dist_zero_right])

lemma tsupport_discBump : tsupport (discBump : ℂ → ℝ) = closedBall 0 2 := discBump.tsupport_eq

/-- The function `f` cut off to the disc of radius `2`. -/
def cutDisc (f : ℂ → ℂ) (z : ℂ) : ℂ := discBump z • f z

lemma contDiff_cutDisc {f : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (h : closedBall 0 2 ⊆ O) : ContDiff ℝ ∞ (cutDisc f) :=
  p1so_contDiff_cut discBump.contDiff hO hf (by rw [tsupport_discBump]; exact h)

lemma cutDisc_eq_zero (f : ℂ → ℂ) {z : ℂ} (hz : 2 ≤ ‖z‖) : cutDisc f z = 0 := by
  rw [cutDisc, discBump_zero hz, zero_smul]

lemma cutDisc_eq (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 2) : cutDisc f z = f z := by
  rw [cutDisc, discBump_one hz, one_smul]

lemma norm_cutDisc_le (f : ℂ → ℂ) (z : ℂ) : ‖cutDisc f z‖ ≤ ‖f z‖ := by
  rw [cutDisc, norm_smul, Real.norm_of_nonneg discBump.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) discBump.le_one

lemma hasCompactSupport_of_disc {f : ℂ → ℂ} (h : ∀ z, 2 < ‖z‖ → f z = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2) fun t ht => by
    rw [mem_closedBall_zero_iff]; by_contra h'; exact ht (h t (not_le.1 h'))

/-- The product rule for `∂/∂z̄`. -/
lemma dbar_smul {b : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ} (hb : DifferentiableAt ℝ b z)
    (hf : DifferentiableAt ℝ f z) : dbar nodeKS_J (fun z => b z • f z) z =
      b z • dbar nodeKS_J f z + dbar nodeKS_J (fun z => (b z : ℂ)) z * f z := by
  have h1 : HasFDerivAt (fun z => (b z : ℂ)) (ofRealCLM.comp (fderiv ℝ b z)) z :=
    ofRealCLM.hasFDerivAt.comp z hb.hasFDerivAt
  have h2 := (hb.hasFDerivAt.smul hf.hasFDerivAt).fderiv
  have h2' : fderiv ℝ (fun z => b z • f z) z = _ := h2
  rw [nodeKS_dbar_apply, nodeKS_dbar_apply, nodeKS_dbar_apply, h2', h1.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, real_smul]
  ring

/-- `∂β/∂z̄` for the cut-off function. -/
def bumpBar (z : ℂ) : ℂ := dbar nodeKS_J (fun z => (discBump z : ℂ)) z

lemma contDiff_ofReal_bump : ContDiff ℝ ∞ fun z => (discBump z : ℂ) :=
  ofRealCLM.contDiff.comp discBump.contDiff

lemma contDiff_bumpBar : ContDiff ℝ ∞ bumpBar := nodeKS_contDiff_dbar contDiff_ofReal_bump

lemma bumpBar_eq_zero {z : ℂ} (hz : ‖z‖ < 3 / 2) : bumpBar z = 0 := by
  have h : (fun z => (discBump z : ℂ)) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    rw [discBump_one (le_of_lt hw)]; simp
  rw [bumpBar, dbar_congr h, nodeKS_dbar_holo (differentiableAt_const _)]

lemma bumpBar_eq_zero' {z : ℂ} (hz : 2 < ‖z‖) : bumpBar z = 0 := by
  have h : (fun z => (discBump z : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    rw [discBump_zero (le_of_lt hw)]; simp
  rw [bumpBar, dbar_congr h, nodeKS_dbar_holo (differentiableAt_const _)]

lemma exists_bumpBar_bound : ∃ C, 0 ≤ C ∧ ∀ z, ‖bumpBar z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_of_disc fun z => bumpBar_eq_zero').exists_bound_of_continuous
    contDiff_bumpBar.continuous
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- `∂̄` of a function cut off. -/
lemma dbar_cutDisc {f : ℂ → ℂ} {z : ℂ} (hf : ‖z‖ ≤ 2 → DifferentiableAt ℝ f z) :
    dbar nodeKS_J (cutDisc f) z = cutDisc (dbar nodeKS_J f) z + bumpBar z * f z := by
  by_cases hz : ‖z‖ ≤ 2
  · exact dbar_smul ((discBump.contDiff (n := 1)).differentiable (by simp) z) (hf hz)
  · have hz := not_le.1 hz
    have h : cutDisc f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw
      exact cutDisc_eq_zero f (le_of_lt hw)
    rw [dbar_congr h, nodeKS_dbar_holo (differentiableAt_const _), cutDisc_eq_zero _ hz.le,
      bumpBar_eq_zero' hz, zero_mul, add_zero]

/-- The formula of Pompeiu for smooth functions with support in the disc. -/
lemma cauchyT_dbar {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (h : ∀ z, 2 < ‖z‖ → u z = 0) :
    cauchyT nodeKS_J (dbar nodeKS_J u) = u :=
  funext fun z => pompeiu nodeKS_J_sq (hu.of_le (by simp)) (hasCompactSupport_of_disc h) z

/-! ## 2. The comparison of charts -/

section Compare

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [T2Space M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- **The readings in two charts are comparable** over compact sets. -/
theorem exists_compare {φ : OpenPartialHomeomorph M F} {ψ : OpenPartialHomeomorph M F'}
    (hφ : SmoothChart φ) (hψ : SmoothChart ψ) {K : Set F} {K' : Set F'} (hK : IsCompact K)
    (hK' : IsCompact K') (hKt : K ⊆ φ.target) (hKt' : K' ⊆ ψ.target) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ φ.source, φ x ∈ K → x ∈ ψ.source → ψ x ∈ K' →
      (∀ V : M → E2, ‖readV φ V (φ x)‖ ≤ C * ‖readV ψ V (ψ x)‖) ∧
      ∀ A : M → E2 →L[ℝ] E2, ‖readE φ A (φ x)‖ ≤ C * ‖readE ψ A (ψ x)‖ := by
  set L : Set F := K ∩ φ.symm ⁻¹' (ψ.symm '' K') with hL
  have hcl : IsCompact L := hK.of_isClosed_subset
    ((φ.continuousOn_symm.mono hKt).preimage_isClosed_of_isClosed hK.isClosed
      (hK'.image_of_continuousOn (ψ.continuousOn_symm.mono hKt')).isClosed) inter_subset_left
  have hLs : ∀ z ∈ L, z ∈ φ.target ∧ φ.symm z ∈ φ.source ∧ φ.symm z ∈ ψ.source := by
    rintro z ⟨hz, w, hw, hwz⟩
    refine ⟨hKt hz, φ.map_target (hKt hz), ?_⟩
    rw [← hwz]; exact ψ.map_target (hKt' hw)
  have c1 : ContinuousOn (fun z => fderiv ℝ (fun w => ψ (φ.symm w)) z) L := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hLs z hz
    have h4 := (hφ.contDiffAt_change hψ h2 h3).fderiv_right (m := ∞) (by simp)
    rw [φ.right_inv h1] at h4
    exact h4.continuousAt.continuousWithinAt
  have c2 : ContinuousOn (fun z => fderiv ℝ (fun w => φ (ψ.symm w)) (ψ (φ.symm z))) L :=
    fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hLs z hz
      have h4 := ((hψ.contDiffAt_change hφ h3 h2).fderiv_right (m := ∞) (by simp)).continuousAt
      have h5 := (hφ.contDiffAt_change hψ h2 h3).continuousAt
      rw [φ.right_inv h1] at h5
      exact (ContinuousAt.comp (g := fderiv ℝ (fun w => φ (ψ.symm w)))
        (f := fun z => ψ (φ.symm z)) h4 h5).continuousWithinAt
  obtain ⟨a, ha⟩ := hcl.exists_bound_of_continuousOn c1
  obtain ⟨b, hb⟩ := hcl.exists_bound_of_continuousOn c2
  refine ⟨|b| * (1 + |a|), by positivity, fun x hx hxK hx' hxK' => ?_⟩
  have hxL : φ x ∈ L := ⟨hxK, ψ x, hxK', by rw [φ.left_inv hx, ψ.left_inv hx']⟩
  have h1 := (ha _ hxL).trans (le_abs_self a)
  have h2 := (hb _ hxL).trans (le_abs_self b)
  rw [φ.left_inv hx] at h2
  constructor
  · intro V
    rw [readV_change hψ hφ V hx' hx]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_mul_of_nonneg_right (h2.trans ?_) (norm_nonneg _)
    nlinarith [abs_nonneg a, abs_nonneg b, mul_nonneg (abs_nonneg b) (abs_nonneg a)]
  · intro A
    rw [readE_change hψ hφ A hx' hx]
    calc _ ≤ |b| * (‖readE ψ A (ψ x)‖ * |a|) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h2
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _))
      _ ≤ _ := by
          have : 0 ≤ |b| * ‖readE ψ A (ψ x)‖ := by positivity
          nlinarith

end Compare

/-! ## 3. Atlases of discs -/

variable {m : ℕ} {X : NodalSurface m}

/-- **Finitely many holomorphic discs** which cover the surface.  A point of `Z` lies in a chart only
as its centre. -/
structure DiscAtlas (k : AlmostComplexStructure E2 X.S) (Z : Set X.S) where
  /-- the index set -/
  ι : Type
  [fin : Fintype ι]
  /-- the charts -/
  ψ : ι → OpenPartialHomeomorph X.S ℂ
  hol : ∀ i, HolChart k (ψ i)
  target : ∀ i, closedBall 0 2 ⊆ (ψ i).target
  cover : ∀ x, ∃ i, x ∈ (ψ i).source ∧ ‖ψ i x‖ < 1
  special : ∀ i, ∀ x ∈ Z, x ∈ (ψ i).source → ψ i x = 0

attribute [instance] DiscAtlas.fin

/-- **A small holomorphic disc centred at a point.** -/
theorem exists_centredDisc (k : AlmostComplexStructure E2 X.S) (x : X.S) {W : Set X.S} (hW : W ∈ 𝓝 x) :
    ∃ ψ : OpenPartialHomeomorph X.S ℂ, HolChart k ψ ∧ x ∈ ψ.source ∧ ψ x = 0 ∧
      closedBall 0 2 ⊆ ψ.target ∧ ψ.source ⊆ W := by
  obtain ⟨φ, h1, h2, h3⟩ := p1so_exists_holChart (withJ X k) x
  obtain ⟨r, hr, h4⟩ := exists_scaled (X := withJ X k) h2 h3 (W := W) hW
  have h5 := isHol_scaledChart (X := withJ X k) (r := r) (hr := hr) (S := interior W)
    (hS := isOpen_interior) h1
  refine ⟨_, ⟨h5.smooth, h5.smooth_symm, h5.holo⟩, ?_, ?_, h4 r hr le_rfl, ?_⟩
  · rw [scaledChart_source]; exact ⟨h2, mem_interior_iff_mem_nhds.2 hW⟩
  · rw [scaledChart_apply, h3, smul_zero]
  · rw [scaledChart_source]; exact inter_subset_right.trans interior_subset

/-- **There is an atlas of discs** for a finite set `Z`. -/
theorem exists_discAtlas (k : AlmostComplexStructure E2 X.S) {Z : Set X.S} (hZ : Z.Finite) :
    Nonempty (DiscAtlas k Z) := by
  choose ψ hψ hx h0 ht hs using fun x : X.S => exists_centredDisc k x (W := (Z \ {x})ᶜ)
    ((hZ.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨t, htc⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X.S => (ψ x).source ∩ ψ x ⁻¹' ball 0 1)
    (fun x => (ψ x).isOpen_inter_preimage isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, hx x, by
      rw [mem_preimage, h0]; exact mem_ball_self one_pos⟩)
  refine ⟨⟨t, fun i => ψ i.1, fun i => hψ i.1, fun i => ht i.1, fun x => ?_,
    fun i x hxZ hxs => ?_⟩⟩
  · obtain ⟨y, hy, h1, h2⟩ := mem_iUnion₂.1 (htc (mem_univ x))
    exact ⟨⟨y, hy⟩, h1, mem_ball_zero_iff.1 h2⟩
  · have h1 := hs i.1 hxs
    have h2 : x = i.1 := by
      by_contra h
      exact h1 ⟨hxZ, h⟩
    rw [h2]; exact h0 i.1

namespace DiscAtlas

variable {k : AlmostComplexStructure E2 X.S} {Z : Set X.S} (𝒜 : DiscAtlas k Z)

/-- `|V| ≤ M` in the discs of the atlas. -/
def BddV (V : X.S → E2) (B : ℝ) : Prop :=
  ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖readV (𝒜.ψ i) V z‖ ≤ B

/-- `|A| ≤ M` in the discs of the atlas. -/
def BddE (A : X.S → E2 →L[ℝ] E2) (B : ℝ) : Prop :=
  ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖readE (𝒜.ψ i) A z‖ ≤ B

lemma mem_target {i : 𝒜.ι} {z : ℂ} (hz : ‖z‖ ≤ 2) : z ∈ (𝒜.ψ i).target :=
  𝒜.target i (mem_closedBall_zero_iff.2 hz)

lemma smooth (i : 𝒜.ι) : SmoothChart (𝒜.ψ i) := (𝒜.hol i).smoothChart

/-- **The norms of the atlas bound the readings in all charts over compact sets.** -/
theorem exists_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : OpenPartialHomeomorph X.S F} (hφ : SmoothChart φ) {K : Set F} (hK : IsCompact K)
    (hKt : K ⊆ φ.target) : ∃ C, 0 ≤ C ∧
      (∀ V B, 𝒜.BddV V B → ∀ z ∈ K, ‖readV φ V z‖ ≤ C * B) ∧
      ∀ A B, 𝒜.BddE A B → ∀ z ∈ K, ‖readE φ A z‖ ≤ C * B := by
  choose c hc0 hc using fun i => exists_compare hφ (𝒜.smooth i) hK
    (isCompact_closedBall (0 : ℂ) 1) hKt
    ((closedBall_subset_closedBall one_le_two).trans (𝒜.target i))
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ => hc0 i, fun V B hB z hz => ?_,
    fun A B hB z hz => ?_⟩
  all_goals
    obtain ⟨i, h1, h2⟩ := 𝒜.cover (φ.symm z)
    have h3 := hc i (φ.symm z) (φ.map_target (hKt hz)) (by rwa [φ.right_inv (hKt hz)]) h1
      (mem_closedBall_zero_iff.2 h2.le)
    rw [φ.right_inv (hKt hz)] at h3
    have h5 : c i ≤ ∑ i, c i := Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_univ i)
    have h4 := hB i _ h2.le
    have h6 := (norm_nonneg _).trans h4
  · exact (h3.1 V).trans (mul_le_mul h5 h4 (norm_nonneg _) ((hc0 i).trans h5))
  · exact (h3.2 A).trans (mul_le_mul h5 h4 (norm_nonneg _) ((hc0 i).trans h5))

/-- The bound on the discs of radius `2` of the atlas. -/
theorem exists_bound_two : ∃ C, 0 ≤ C ∧
    (∀ V B, 𝒜.BddV V B → ∀ i z, ‖z‖ ≤ 2 → ‖readV (𝒜.ψ i) V z‖ ≤ C * B) ∧
      ∀ A B, 𝒜.BddE A B → ∀ i z, ‖z‖ ≤ 2 → ‖readE (𝒜.ψ i) A z‖ ≤ C * B := by
  choose c hc0 hc hc' using fun i => 𝒜.exists_bound (𝒜.smooth i) (isCompact_closedBall (0 : ℂ) 2)
    (𝒜.target i)
  have hle : ∀ i, c i ≤ ∑ i, c i := fun i =>
    Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_univ i)
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ => hc0 i, fun V B hB i z hz => ?_,
    fun A B hB i z hz => ?_⟩
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i 0 (by simp))
    exact (hc i V B hB z (mem_closedBall_zero_iff.2 hz)).trans
      (mul_le_mul_of_nonneg_right (hle i) hB0)
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i 0 (by simp))
    exact (hc' i A B hB z (mem_closedBall_zero_iff.2 hz)).trans
      (mul_le_mul_of_nonneg_right (hle i) hB0)

lemma norm_coeff_le (φ : OpenPartialHomeomorph X.S ℂ) (A : X.S → E2 →L[ℝ] E2) (z : ℂ) :
    ‖coeff φ A z‖ ≤ ‖readE φ A z‖ := by
  have := (readE φ A z).le_opNorm 1
  rwa [norm_one, mul_one] at this

lemma contDiffOn_coeff {φ : OpenPartialHomeomorph X.S ℂ} (hφ : SmoothChart φ)
    {A : X.S → E2 →L[ℝ] E2} (hA : SmoothField A) : ContDiffOn ℝ ∞ (coeff φ A) φ.target :=
  (hA.contDiffOn hφ).clm_apply contDiffOn_const

/-- The cut-off reading of a vector field in a disc of the atlas. -/
def cutV (V : X.S → E2) (i : 𝒜.ι) : ℂ → ℂ := cutDisc (readV (𝒜.ψ i) V)

lemma contDiff_cutV {V : X.S → E2} (hV : SmoothVectorField V) (i : 𝒜.ι) :
    ContDiff ℝ ∞ (𝒜.cutV V i) :=
  contDiff_cutDisc (𝒜.ψ i).open_target (hV.contDiffOn (𝒜.smooth i)) (𝒜.target i)

lemma dbar_cutV {V : X.S → E2} (hV : SmoothVectorField V) {A : Omega01 k} (h : IsDbar k V A.val)
    (i : 𝒜.ι) (z : ℂ) : dbar nodeKS_J (𝒜.cutV V i) z =
      cutDisc (coeff (𝒜.ψ i) A.val) z + bumpBar z * readV (𝒜.ψ i) V z := by
  have hd : ‖z‖ ≤ 2 → DifferentiableAt ℝ (readV (𝒜.ψ i) V) z := fun hz =>
    ((hV.contDiffOn (𝒜.smooth i)).contDiffAt ((𝒜.ψ i).open_target.mem_nhds
      (𝒜.mem_target hz))).differentiableAt (by simp)
  rw [cutV, dbar_cutDisc hd]
  congr 1
  by_cases hz : ‖z‖ ≤ 2
  · have h1 := (isDbar_iff_coeff hV A).1 h _ (𝒜.hol i) _ ((𝒜.ψ i).map_target (𝒜.mem_target hz))
    rw [(𝒜.ψ i).right_inv (𝒜.mem_target hz)] at h1
    rw [cutDisc, cutDisc, h1]
  · rw [cutDisc_eq_zero _ (not_le.1 hz).le, cutDisc_eq_zero _ (not_le.1 hz).le]

/-- **The interior estimate**: the cut-off readings of `V` are Hölder continuous. -/
theorem exists_local_bound : ∃ C, 0 ≤ C ∧ ∀ (V : X.S → E2) (A : Omega01 k) (B : ℝ),
    SmoothVectorField V → IsDbar k V A.val → 𝒜.BddV V B → 𝒜.BddE A.val B → ∀ i,
      (∀ z, ‖𝒜.cutV V i z‖ ≤ C * B) ∧
        ∀ z w, ‖𝒜.cutV V i z - 𝒜.cutV V i w‖ ≤ C * B * √‖z - w‖ := by
  obtain ⟨C₁, h1, h1V, h1E⟩ := 𝒜.exists_bound_two
  obtain ⟨C₂, h2, h2b⟩ := exists_bumpBar_bound
  obtain ⟨C₃, h3, h3T⟩ := exists_cauchyT_holder
  refine ⟨C₃ * (C₁ + C₂ * C₁), by positivity, fun V A B hV hA hB hB' i => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i 0 (by simp))
  have hu := 𝒜.contDiff_cutV hV i
  have hu0 : ∀ z, 2 < ‖z‖ → 𝒜.cutV V i z = 0 := fun z hz => cutDisc_eq_zero _ hz.le
  have hg : ∀ z, ‖dbar nodeKS_J (𝒜.cutV V i) z‖ ≤ (C₁ + C₂ * C₁) * B := fun z => by
    rw [𝒜.dbar_cutV hV hA]
    by_cases hz : ‖z‖ ≤ 2
    · refine (norm_add_le _ _).trans ?_
      rw [add_mul, norm_mul, mul_assoc]
      exact add_le_add ((norm_cutDisc_le _ _).trans ((norm_coeff_le _ _ _).trans
        (h1E _ _ hB' i z hz))) (mul_le_mul (h2b z) (h1V _ _ hB i z hz) (norm_nonneg _) h2)
    · rw [cutDisc_eq_zero _ (not_le.1 hz).le, bumpBar_eq_zero' (not_le.1 hz), zero_mul, add_zero,
        norm_zero]
      positivity
  have hg0 : ∀ z, 2 < ‖z‖ → dbar nodeKS_J (𝒜.cutV V i) z = 0 := fun z hz => by
    rw [𝒜.dbar_cutV hV hA, cutDisc_eq_zero _ hz.le, bumpBar_eq_zero' hz, zero_mul, add_zero]
  obtain ⟨h4, h5⟩ := h3T _ (nodeKS_contDiff_dbar hu).continuous hg0 _ hg
  rw [cauchyT_dbar hu hu0] at h4 h5
  exact ⟨fun z => (h4 z).trans (le_of_eq (by ring)), fun z w => (h5 z w).trans (le_of_eq (by ring))⟩

/-! ## 4. Compactness -/

lemma readE_sub (φ : OpenPartialHomeomorph X.S ℂ) (A B : Omega01 k) (z : ℂ) :
    readE φ (A - B).val z = readE φ A.val z - readE φ B.val z := by
  ext1 w
  exact map_sub (dc φ (φ.symm z)) (A.val _ _) (B.val _ _)

lemma readE_add (φ : OpenPartialHomeomorph X.S ℂ) (A B : Omega01 k) (z : ℂ) :
    readE φ (A + B).val z = readE φ A.val z + readE φ B.val z := by
  ext1 w
  exact map_add (dc φ (φ.symm z)) (A.val _ _) (B.val _ _)

lemma readV_sub (φ : OpenPartialHomeomorph X.S ℂ) (V W : X.S → E2) (z : ℂ) :
    readV φ (fun x => V x - W x) z = readV φ V z - readV φ W z :=
  map_sub (dc φ (φ.symm z)) _ _

/-- A smooth field of endomorphisms is bounded. -/
lemma exists_bddE {A : X.S → E2 →L[ℝ] E2} (hA : SmoothField A) : ∃ B, 0 ≤ B ∧ 𝒜.BddE A B := by
  choose b hb using fun i => (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((hA.contDiffOn (𝒜.smooth i)).continuousOn.mono
      ((closedBall_subset_closedBall one_le_two).trans (𝒜.target i)))
  refine ⟨∑ i, |b i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i z hz => ?_⟩
  exact ((hb i z (mem_closedBall_zero_iff.2 hz)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

/-- A smooth vector field is bounded. -/
lemma exists_bddV {V : X.S → E2} (hV : SmoothVectorField V) : ∃ B, 0 ≤ B ∧ 𝒜.BddV V B := by
  choose b hb using fun i => (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((hV.contDiffOn (𝒜.smooth i)).continuousOn.mono
      ((closedBall_subset_closedBall one_le_two).trans (𝒜.target i)))
  refine ⟨∑ i, |b i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i z hz => ?_⟩
  exact ((hb i z (mem_closedBall_zero_iff.2 hz)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

lemma dbar_sub' {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dbar nodeKS_J (fun z => f z - g z) z =
      dbar nodeKS_J f z - dbar nodeKS_J g z := by
  rw [nodeKS_dbar_apply, nodeKS_dbar_apply, nodeKS_dbar_apply, fderiv_fun_sub hf hg]
  simp only [_root_.sub_apply]
  ring

lemma dbar_add' {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dbar nodeKS_J (fun z => f z + g z) z =
      dbar nodeKS_J f z + dbar nodeKS_J g z := by
  rw [nodeKS_dbar_apply, nodeKS_dbar_apply, nodeKS_dbar_apply, fderiv_fun_add hf hg]
  simp only [_root_.add_apply]
  ring

lemma cauchyT_sub {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ z, 2 < ‖z‖ → f z = 0) (hg0 : ∀ z, 2 < ‖z‖ → g z = 0) (z : ℂ) :
    cauchyT nodeKS_J (fun z => f z - g z) z = cauchyT nodeKS_J f z - cauchyT nodeKS_J g z := by
  rw [cauchyT_apply, cauchyT_apply, cauchyT_apply, ← MeasureTheory.integral_sub
    (integrable_cauchy hf (hasCompactSupport_of_disc hf0) z)
    (integrable_cauchy hg (hasCompactSupport_of_disc hg0) z)]
  simp only [map_sub]

/-- The cut-off coefficient of a form in a disc of the atlas. -/
def cutE (A : X.S → E2 →L[ℝ] E2) (i : 𝒜.ι) : ℂ → ℂ := cutDisc (coeff (𝒜.ψ i) A)

lemma contDiff_cutE {A : X.S → E2 →L[ℝ] E2} (hA : SmoothField A) (i : 𝒜.ι) :
    ContDiff ℝ ∞ (𝒜.cutE A i) :=
  contDiff_cutDisc (𝒜.ψ i).open_target (contDiffOn_coeff (𝒜.smooth i) hA) (𝒜.target i)

lemma cutE_eq_zero (A : X.S → E2 →L[ℝ] E2) (i : 𝒜.ι) (z : ℂ) (hz : 2 < ‖z‖) :
    𝒜.cutE A i z = 0 := cutDisc_eq_zero _ hz.le

/-- **Compactness**: if `V_n` is uniformly bounded and `∂̄V_n → B` uniformly, `B` smooth, a
subsequence converges uniformly to a smooth vector field `W` with `∂̄W = B`. -/
theorem exists_limit {V : ℕ → X.S → E2} {A : ℕ → Omega01 k} {B : Omega01 k} {C : ℝ}
    (hV : ∀ n, SmoothVectorField (V n)) (hA : ∀ n, IsDbar k (V n) (A n).val)
    (hC : ∀ n, 𝒜.BddV (V n) C)
    (hB : ∀ ε > 0, ∀ᶠ n in atTop, 𝒜.BddE (A n - B).val ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W, SmoothVectorField W ∧ IsDbar k W B.val ∧
      ∀ ε > 0, ∀ᶠ n in atTop, 𝒜.BddV (fun x => V (φ n) x - W x) ε := by
  obtain ⟨C₀, hC₀, hloc⟩ := 𝒜.exists_local_bound
  obtain ⟨C₁, hC₁, -, h1E⟩ := 𝒜.exists_bound_two
  obtain ⟨C₃, hC₃, h3T⟩ := exists_cauchyT_holder
  obtain ⟨b, hb0, hb⟩ := 𝒜.exists_bddE B.smooth
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hB 1 one_pos)
  -- the bounds from `N` on
  have hC' : ∀ n, 𝒜.BddV (V (n + N)) (max C (b + 1)) := fun n i z hz =>
    (hC _ i z hz).trans (le_max_left _ _)
  have hA' : ∀ n, 𝒜.BddE (A (n + N)).val (max C (b + 1)) := fun n i z hz => by
    have h1 := hN (n + N) (Nat.le_add_left _ _) i z hz
    rw [readE_sub] at h1
    have h2 := norm_le_norm_add_norm_sub' (readE (𝒜.ψ i) (A (n + N)).val z)
      (readE (𝒜.ψ i) B.val z)
    exact (h2.trans (add_le_add (hb i z hz) h1)).trans (le_max_right _ _)
  obtain ⟨φ, hφ, w, -, hwl⟩ := exists_uniform_subseq (fun n i => 𝒜.cutV (V (n + N)) i)
    (C₀ * max C (b + 1)) (fun n i => (hloc _ _ _ (hV _) (hA _) (hC' n) (hA' n) i).1)
    (fun n i => (hloc _ _ _ (hV _) (hA _) (hC' n) (hA' n) i).2)
  set ν : ℕ → ℕ := fun n => φ n + N with hν
  have hνm : StrictMono ν := hφ.add_const N
  -- the limit field
  have hptw : ∀ i, ∀ x ∈ (𝒜.ψ i).source, ‖𝒜.ψ i x‖ ≤ 1 →
      Tendsto (fun n => V (ν n) x) atTop (𝓝 (dci (𝒜.ψ i) x (w i (𝒜.ψ i x)))) := by
    intro i x hx hx1
    have h1 : Tendsto (fun n => 𝒜.cutV (V (ν n)) i (𝒜.ψ i x)) atTop (𝓝 (w i (𝒜.ψ i x))) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hwl (ε / 2) (half_pos hε)] with n hn
      rw [dist_eq_norm]
      exact (hn i _ (mem_closedBall_zero_iff.2 (by linarith))).trans_lt (half_lt_self hε)
    refine (((dci (𝒜.ψ i) x).continuous.tendsto _).comp h1).congr fun n => ?_
    rw [comp_apply, cutV, cutDisc_eq _ (by linarith), readV_apply hx, (𝒜.smooth i).dci_dc hx]
  choose idx hidx hidx1 using 𝒜.cover
  set W : X.S → E2 := fun x => dci (𝒜.ψ (idx x)) x (w (idx x) (𝒜.ψ (idx x) x)) with hW
  have hWr : ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → readV (𝒜.ψ i) W z = w i z := by
    intro i z hz
    have hzt := 𝒜.mem_target (i := i) (hz.trans one_le_two)
    have hx := (𝒜.ψ i).map_target hzt
    have h1 := tendsto_nhds_unique (hptw _ _ (hidx ((𝒜.ψ i).symm z)) (hidx1 _).le)
      (hptw i _ hx (by rwa [(𝒜.ψ i).right_inv hzt]))
    rw [readV, hW]
    dsimp only
    rw [h1, (𝒜.smooth i).dc_dci hx, (𝒜.ψ i).right_inv hzt]
  -- the readings of the limit
  have hreg : ∀ i, ∀ z : ℂ, ‖z‖ < 1 → ContDiffAt ℝ ∞ (readV (𝒜.ψ i) W) z ∧
      dbar nodeKS_J (readV (𝒜.ψ i) W) z = coeff (𝒜.ψ i) B.val z := by
    intro i z₀ hz₀
    have hgs := 𝒜.contDiff_cutE B.smooth i
    have hgc := hasCompactSupport_of_disc (𝒜.cutE_eq_zero B.val i)
    have hball : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ < 1 := fun z hz => mem_ball_zero_iff.1 hz
    set T := cauchyT nodeKS_J with hT
    have hTs : ∀ A : Omega01 k, ContDiff ℝ ∞ (T (𝒜.cutE A.val i)) := fun A =>
      contDiff_cauchyT (𝒜.contDiff_cutE A.smooth i)
        (hasCompactSupport_of_disc (𝒜.cutE_eq_zero A.val i))
    have hTd : ∀ (A : Omega01 k) z, dbar nodeKS_J (T (𝒜.cutE A.val i)) z = 𝒜.cutE A.val i z :=
      fun A z => dbar_cauchyT nodeKS_J_sq ((𝒜.contDiff_cutE A.smooth i).of_le (by simp))
        (hasCompactSupport_of_disc (𝒜.cutE_eq_zero A.val i)) z
    have hhol : DifferentiableOn ℂ (fun z => w i z - T (𝒜.cutE B.val i) z) (ball 0 1) := by
      refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop)
        (F := fun n z => 𝒜.cutV (V (ν n)) i z - T (𝒜.cutE (A (ν n)).val i) z)
        (TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_) (Eventually.of_forall fun n z hz => ?_)
        isOpen_ball
      · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
        have hε' : 0 < ε / (4 * (C₃ * C₁ + 1)) := by positivity
        filter_upwards [hwl (ε / 4) (by positivity),
          hνm.tendsto_atTop.eventually (hB _ hε')] with n h1 h2 z hz
        have h3 := h1 i z (mem_closedBall_zero_iff.2 (by linarith [hball z hz]))
        have h4 : ∀ y, ‖𝒜.cutE (A (ν n)).val i y - 𝒜.cutE B.val i y‖ ≤
            C₁ * (ε / (4 * (C₃ * C₁ + 1))) := fun y => by
          by_cases hy : ‖y‖ ≤ 2
          · have h5 := h1E _ _ h2 i y hy
            rw [readE_sub] at h5
            have h6 : 𝒜.cutE (A (ν n)).val i y - 𝒜.cutE B.val i y = cutDisc (fun y =>
                coeff (𝒜.ψ i) (A (ν n)).val y - coeff (𝒜.ψ i) B.val y) y := by
              simp only [cutE, cutDisc, smul_sub]
            rw [h6]
            refine (norm_cutDisc_le _ _).trans (le_trans ?_ h5)
            have h7 := (readE (𝒜.ψ i) (A (ν n)).val y - readE (𝒜.ψ i) B.val y).le_opNorm 1
            rw [norm_one, mul_one] at h7
            exact h7
          · rw [𝒜.cutE_eq_zero _ i y (not_le.1 hy), 𝒜.cutE_eq_zero _ i y (not_le.1 hy), sub_zero,
              norm_zero]
            positivity
        have h8 := (h3T (fun y => 𝒜.cutE (A (ν n)).val i y - 𝒜.cutE B.val i y)
          ((𝒜.contDiff_cutE (A (ν n)).smooth i).continuous.sub hgs.continuous)
          (fun y hy => by
            rw [𝒜.cutE_eq_zero _ i y hy, 𝒜.cutE_eq_zero _ i y hy, sub_zero]) _ h4).1 z
        rw [hT, cauchyT_sub (𝒜.contDiff_cutE (A (ν n)).smooth i).continuous hgs.continuous
          (𝒜.cutE_eq_zero _ i) (𝒜.cutE_eq_zero _ i)] at h8
        have h9 : C₃ * (C₁ * (ε / (4 * (C₃ * C₁ + 1)))) ≤ ε / 4 := by
          have h0 : 0 ≤ C₃ * C₁ := by positivity
          rw [show C₃ * (C₁ * (ε / (4 * (C₃ * C₁ + 1)))) = ε / 4 * (C₃ * C₁ / (C₃ * C₁ + 1)) by
            field_simp]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
        rw [dist_comm, dist_eq_norm, sub_sub_sub_comm]
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ ε / 4 + ε / 4 := add_le_add h3 (h8.trans h9)
          _ < ε := by linarith
      · have hz1 := hball z hz
        have d1 := ((𝒜.contDiff_cutV (hV (ν n)) i).differentiable (by simp)) z
        have d2 := ((hTs (A (ν n))).differentiable (by simp)) z
        refine (nodeKS_differentiableAt_of_dbar (d1.sub d2) ?_).differentiableWithinAt
        change dbar nodeKS_J (fun z => 𝒜.cutV (V (ν n)) i z - T (𝒜.cutE (A (ν n)).val i) z) z = 0
        rw [dbar_sub' d1 d2, 𝒜.dbar_cutV (hV _) (hA _), hTd, bumpBar_eq_zero (by linarith), zero_mul,
          add_zero, cutE, sub_self]
    have hz₀b : ball (0 : ℂ) 1 ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)
    have hev : readV (𝒜.ψ i) W =ᶠ[𝓝 z₀] fun z =>
        (w i z - T (𝒜.cutE B.val i) z) + T (𝒜.cutE B.val i) z := by
      filter_upwards [hz₀b] with z hz
      rw [hWr i z (hball z hz).le]; ring
    have han : AnalyticAt ℂ (fun z => w i z - T (𝒜.cutE B.val i) z) z₀ := hhol.analyticAt hz₀b
    have hs1 : ContDiffAt ℝ ∞ (fun z => w i z - T (𝒜.cutE B.val i) z) z₀ :=
      (han.contDiffAt (n := ∞)).restrict_scalars ℝ
    refine ⟨(hs1.add (hTs B).contDiffAt).congr_of_eventuallyEq hev, ?_⟩
    rw [dbar_congr hev, dbar_add' (hs1.differentiableAt (by simp))
      ((hTs B).differentiable (by simp) z₀), hTd, nodeKS_dbar_holo han.differentiableAt, zero_add,
      cutE, cutDisc_eq _ (by linarith)]
  have hWs : SmoothVectorField W := smoothVectorField_of_read fun x =>
    ⟨𝒜.ψ (idx x), 𝒜.smooth _, hidx x, (hreg _ _ (hidx1 x)).1⟩
  refine ⟨ν, hνm, W, hWs, isDbar_of_coeff hWs B fun x =>
    ⟨𝒜.ψ (idx x), 𝒜.hol _, hidx x, (hreg _ _ (hidx1 x)).2⟩, fun ε hε => ?_⟩
  filter_upwards [hwl ε hε] with n hn i z hz
  rw [readV_sub, hWr i z hz]
  have := hn i z (mem_closedBall_zero_iff.2 (by linarith))
  rwa [cutV, cutDisc_eq _ (by linarith)] at this

end DiscAtlas

end GWMemoir.General

import GWMemoir.NodeBelDiff
import GWMemoir.General.DomainFamilyHolderSpace

/-!
# Linear maps applied to the slices of a smooth family

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1: tools for Theorems 2.13 and 2.19.

Let `F(a, z)` be a function of class `C^n` on `A × ℂ`, `A` a finite-dimensional space, which vanishes for
`|z| > R`.  Then `a ↦ F(a, ·)` is of class `C^n` as a map into the bounded continuous functions.  If `F` is
of class `C^{n+m}`, the slices are smooth, and `T` is a linear map from the Schwartz functions into a
Banach space which is bounded in a `C^m`-norm on the functions supported in the disc of radius `R`, then
`a ↦ T(F(a, ·))` is of class `C^n`.

## Main results

* **`contDiff_bcfS`**: smoothness in the sup norm.
* **`contDiff_slice`**: smoothness of `a ↦ T(F(a, ·))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ContDiff Topology SchwartzMap BoundedContinuousFunction
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-! ## 1. The slices in the sup norm -/

section Taylor

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : A × ℂ → V} {R : ℝ}

lemma hasFDerivAt_sliceFst (hF : ContDiff ℝ 1 F) (a : A) (z : ℂ) :
    HasFDerivAt (fun a => F (a, z)) ((fderiv ℝ F (a, z)).comp (ContinuousLinearMap.inl ℝ A ℂ)) a :=
  ((hF.differentiable one_ne_zero) (a, z)).hasFDerivAt.comp a (hasFDerivAt_prodMk_left a z)

lemma fderiv_eq_zero_far (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (a : A) {z : ℂ} (hz : R < ‖z‖) :
    fderiv ℝ F (a, z) = 0 := by
  have h1 : F =ᶠ[𝓝 (a, z)] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_snd.norm)).mem_nhds
      (show R < ‖((a, z) : A × ℂ).2‖ from hz)] with p hp using hR p.1 p.2 hp
  rw [h1.fderiv_eq]; simp

/-- **The Taylor formula in the parameter**, uniformly in `z`. -/
lemma eventually_taylor_zero (hF : ContDiff ℝ 1 F) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (a : A) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : A), ∀ z, ‖F (a + h, z) - F (a, z) - fderiv ℝ F (a, z) (h, 0)‖ ≤ ε * ‖h‖ := by
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have h1 : ∀ᶠ h in 𝓝 (0 : A), ∀ z ∈ closedBall (0 : ℂ) R,
      ‖(fderiv ℝ F (a + h, z) - fderiv ℝ F (a, z)).comp (ContinuousLinearMap.inl ℝ A ℂ)‖ < ε := by
    refine (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually fun z _ => ?_
    have h2 : Continuous fun p : A × ℂ =>
        ‖(fderiv ℝ F (a + p.1, p.2) - fderiv ℝ F (a, p.2)).comp (ContinuousLinearMap.inl ℝ A ℂ)‖ := by
      refine (Continuous.clm_comp ?_ continuous_const).norm
      exact (hD.comp (by fun_prop)).sub (hD.comp (by fun_prop))
    exact h2.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [ball_mem_nhds (0 : A) hδ] with h hh z
  by_cases hz : R < ‖z‖
  · rw [hR _ _ hz, hR _ _ hz, fderiv_eq_zero_far hR a hz]
    simpa using mul_nonneg hε.le (norm_nonneg h)
  · have hz' : z ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2 (not_lt.1 hz)
    have h3 := (convex_ball (0 : A) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun s => F (a + s, z)) (C := ε)
      (f' := fun s => (fderiv ℝ F (a + s, z)).comp (ContinuousLinearMap.inl ℝ A ℂ))
      (φ := (fderiv ℝ F (a, z)).comp (ContinuousLinearMap.inl ℝ A ℂ))
      (fun s _ => by
        have h4 := hasFDerivAt_sliceFst hF (a + s) z
        have h5 : HasFDerivAt (fun s : A => a + s) (ContinuousLinearMap.id ℝ A) s :=
          (hasFDerivAt_id s).const_add a
        exact (HasFDerivAt.comp s (g := fun a => F (a, z)) h4 h5).hasFDerivWithinAt)
      (fun s hs => by
        have := (h2 s hs z hz').le
        rwa [ContinuousLinearMap.sub_comp] at this) (mem_ball_self hδ) hh
    simpa using h3

lemma exists_bound_slice (hF : Continuous F) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (a : A) :
    ∃ C, ∀ z, ‖F (a, z)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (f := fun z => F (a, z)) (by fun_prop)
  refine ⟨max C 0, fun z => ?_⟩
  by_cases hz : R < ‖z‖
  · rw [hR _ _ hz, norm_zero]; exact le_max_right _ _
  · exact (hC z (mem_closedBall_zero_iff.2 (not_lt.1 hz))).trans (le_max_left _ _)

/-- The slice `F(a, ·)` as a bounded continuous function. -/
def bcfS (hF : Continuous F) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (a : A) : ℂ →ᵇ V :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => F (a, z)) (by fun_prop)
    (exists_bound_slice hF hR a).choose (exists_bound_slice hF hR a).choose_spec

lemma bcfS_apply (hF : Continuous F) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (a : A) (z : ℂ) :
    bcfS hF hR a z = F (a, z) := rfl

lemma dirDeriv_far (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (v : A) (a : A) (z : ℂ) (hz : R < ‖z‖) :
    fderiv ℝ F (a, z) (v, 0) = 0 := by rw [fderiv_eq_zero_far hR a hz]; rfl

lemma continuous_dirDeriv (hF : ContDiff ℝ 1 F) (v : A) : Continuous fun p => fderiv ℝ F p (v, 0) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

variable [FiniteDimensional ℝ A]

/-- The derivative of `a ↦ F(a, ·)`. -/
def bcfD (hF : ContDiff ℝ 1 F) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (a : A) : A →L[ℝ] (ℂ →ᵇ V) :=
  LinearMap.toContinuousLinearMap
  { toFun := fun v => bcfS (continuous_dirDeriv hF v) (dirDeriv_far hR v) a
    map_add' := fun v w => by
      ext z
      change fderiv ℝ F (a, z) (v + w, 0) = fderiv ℝ F (a, z) (v, 0) + fderiv ℝ F (a, z) (w, 0)
      rw [← map_add]; simp
    map_smul' := fun r v => by
      ext z
      change fderiv ℝ F (a, z) (r • v, 0) = r • fderiv ℝ F (a, z) (v, 0)
      rw [← map_smul]; simp }

theorem hasFDerivAt_bcfS (hF : ContDiff ℝ 1 F) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (a : A) :
    HasFDerivAt (bcfS hF.continuous hR) (bcfD hF hR a) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_taylor_zero hF hR a hc] with h hh
  exact (BoundedContinuousFunction.norm_le (by positivity)).2 hh

/-- **The slices of a family of class `C^n` are of class `C^n` in the sup norm.** -/
theorem contDiff_bcfS (n : ℕ) : ∀ {F : A × ℂ → V} (hF : ContDiff ℝ n F)
    (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0), ContDiff ℝ n (bcfS hF.continuous hR) := by
  induction n with
  | zero =>
    intro F hF hR
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun a => ?_)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ b in 𝓝 a, ∀ z ∈ closedBall (0 : ℂ) R, ‖F (b, z) - F (a, z)‖ < ε / 2 := by
      refine (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually fun z _ => ?_
      have hFc := hF.continuous
      have h2 : Continuous fun p : A × ℂ => ‖F (p.1, p.2) - F (a, p.2)‖ := by fun_prop
      exact h2.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hε)
    filter_upwards [h1] with b hb
    rw [dist_zero_right, norm_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun z => ?_)
      (half_lt_self hε)
    change ‖F (b, z) - F (a, z)‖ ≤ _
    by_cases hz : R < ‖z‖
    · rw [hR _ _ hz, hR _ _ hz, sub_zero, norm_zero]; exact (half_pos hε).le
    · exact (hb z (mem_closedBall_zero_iff.2 (not_lt.1 hz))).le
  | succ n ih =>
    intro F hF hR
    have h1 : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by rw [h1]; exact le_add_self)
    have h2 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) F := h1 ▸ hF
    have h3 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (bcfS hF1.continuous hR) := by
      rw [contDiff_succ_iff_hasFDerivAt]
      exact ⟨bcfD hF1 hR, contDiff_clm_apply_iff.2 fun v =>
        ih ((h2.fderiv_right le_rfl).clm_apply contDiff_const) (dirDeriv_far hR v),
        hasFDerivAt_bcfS hF1 hR⟩
    exact h3.of_le h1.le

end Taylor

/-! ## 2. The derivatives of the slices -/

section Slice

variable {F : A × ℂ → ℂ} {R : ℝ}

/-- The `i`-th derivative of the slices. -/
def iterSlice (F : A × ℂ → ℂ) (i : ℕ) (p : A × ℂ) : ℂ [×i]→L[ℝ] ℂ :=
  iteratedFDeriv ℝ i (fun z => F (p.1, z)) p.2

lemma contDiff_iterSlice {n i : ℕ} (hF : ContDiff ℝ (n + i : ℕ) F) : ContDiff ℝ n (iterSlice F i) := by
  have e : iterSlice F i = fun p => (iteratedFDeriv ℝ i F p).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ A ℂ) := by
    funext ⟨a, z⟩
    have e1 : (fun z => F (a, z)) =
        (fun p : A × ℂ => F ((a, 0) + p)) ∘ ContinuousLinearMap.inr ℝ A ℂ := by funext w; simp
    have hF' : ContDiff ℝ (n + i : ℕ) (fun p : A × ℂ => F ((a, 0) + p)) :=
      hF.comp (contDiff_const.add contDiff_id)
    rw [iterSlice]; dsimp only
    rw [e1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hF' z (by exact_mod_cast Nat.le_add_left i n),
      iteratedFDeriv_comp_add_left]
    simp
  rw [e]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℂ)
    (fun _ : Fin i => ContinuousLinearMap.inr ℝ A ℂ)).contDiff.comp
      (hF.iteratedFDeriv_right (by exact_mod_cast le_rfl))

lemma iterSlice_far (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (i : ℕ) (a : A) (z : ℂ) (hz : R < ‖z‖) :
    iterSlice F i (a, z) = 0 := by
  have h1 : (fun z => F (a, z)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw using hR a w hw
  rw [iterSlice]
  exact (h1.iteratedFDeriv ℝ i).eq_of_nhds.trans (by simp)

/-- The slice `F(a, ·)` as a Schwartz function. -/
def sliceS (hF : ∀ a, ContDiff ℝ ∞ fun z => F (a, z)) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (a : A) :
    𝓢(ℂ, ℂ) :=
  (HasCompactSupport.intro (f := fun z => F (a, z)) (isCompact_closedBall (0 : ℂ) R) fun z hz => hR a z (by
    rwa [mem_closedBall_zero_iff, not_le] at hz)).toSchwartzMap (hF a)

lemma sliceS_apply (hF : ∀ a, ContDiff ℝ ∞ fun z => F (a, z)) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) (a : A)
    (z : ℂ) : sliceS hF hR a z = F (a, z) := rfl

lemma tsupport_subset_of_far {μ : 𝓢(ℂ, ℂ)} (h : ∀ z, R < ‖z‖ → μ z = 0) :
    tsupport μ ⊆ closedBall 0 R := closure_minimal (fun z hz => by
      by_contra h'
      rw [mem_closedBall_zero_iff, not_le] at h'
      exact hz (h z h')) isClosed_closedBall

/-- The Schwartz functions supported in the disc of radius `R`. -/
def suppS (R : ℝ) : Submodule ℝ 𝓢(ℂ, ℂ) where
  carrier := {μ | ∀ z, R < ‖z‖ → μ z = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {μ ν} h h' := fun z hz => by
    change μ z + ν z = 0
    rw [h z hz, h' z hz, add_zero]
  smul_mem' r μ h := fun z hz => by
    change r • μ z = 0
    rw [h z hz, smul_zero]

/-- The bounded continuous functions with values in the `i`-linear maps. -/
def DerivB (i : ℕ) : Type := ℂ →ᵇ (ℂ [×i]→L[ℝ] ℂ)

instance (i : ℕ) : NormedAddCommGroup (DerivB i) :=
  inferInstanceAs (NormedAddCommGroup (ℂ →ᵇ (ℂ [×i]→L[ℝ] ℂ)))

instance (i : ℕ) : NormedSpace ℝ (DerivB i) := inferInstanceAs (NormedSpace ℝ (ℂ →ᵇ (ℂ [×i]→L[ℝ] ℂ)))

instance (i : ℕ) : CompleteSpace (DerivB i) :=
  inferInstanceAs (CompleteSpace (ℂ →ᵇ (ℂ [×i]→L[ℝ] ℂ)))

/-- The space of the tuples of the derivatives up to order `m`. -/
abbrev JetB (m : ℕ) : Type := (i : Fin (m + 1)) → DerivB i

/-- The `i`-th derivative of a Schwartz function as a bounded continuous function. -/
def derS (i : ℕ) (μ : 𝓢(ℂ, ℂ)) : ℂ →ᵇ (ℂ [×i]→L[ℝ] ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (iteratedFDeriv ℝ i μ)
    ((μ.smooth i).continuous_iteratedFDeriv le_rfl) (SchwartzMap.seminorm ℝ 0 i μ)
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ μ i)

lemma derS_add (i : ℕ) (μ ν : 𝓢(ℂ, ℂ)) : derS i (μ + ν) = derS i μ + derS i ν := by
  ext1 z
  change iteratedFDeriv ℝ i (⇑μ + ⇑ν) z = iteratedFDeriv ℝ i μ z + iteratedFDeriv ℝ i ν z
  exact iteratedFDeriv_add_apply (μ.smooth i).contDiffAt (ν.smooth i).contDiffAt

lemma derS_smul (i : ℕ) (r : ℝ) (μ : 𝓢(ℂ, ℂ)) : derS i (r • μ) = r • derS i μ := by
  ext1 z
  change iteratedFDeriv ℝ i (r • ⇑μ) z = r • iteratedFDeriv ℝ i μ z
  exact iteratedFDeriv_const_smul_apply (μ.smooth i).contDiffAt

/-- The derivatives of a Schwartz function as bounded continuous functions. -/
def jetS (m : ℕ) : 𝓢(ℂ, ℂ) →ₗ[ℝ] JetB m where
  toFun μ i := derS i μ
  map_add' μ ν := funext fun i => derS_add i μ ν
  map_smul' r μ := funext fun i => derS_smul i r μ

lemma cm_le_jetS (m : ℕ) (μ : 𝓢(ℂ, ℂ)) : nodeBel_Cm m μ ≤ (m + 1) * ‖jetS m μ‖ := by
  rw [nodeBel_Cm]
  refine (Finset.sum_le_card_nsmul _ _ ‖jetS m μ‖ fun i hi => ?_).trans_eq (by simp)
  refine SchwartzMap.seminorm_le_bound ℝ 0 i μ (norm_nonneg _) fun z => ?_
  rw [pow_zero, one_mul]
  let j : Fin (m + 1) := ⟨i, Finset.mem_range.1 hi⟩
  exact ((derS i μ).norm_coe_le_norm z).trans (norm_le_pi_norm (jetS m μ) j)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A linear map `T` with `‖T μ‖ ≤ C ‖J μ‖` factors through the closure of the range of `J`. -/
theorem exists_extend_range {M B : Type} [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (J : M →ₗ[ℝ] B) (T : M →ₗ[ℝ] Y) {C : ℝ} (h : ∀ μ, ‖T μ‖ ≤ C * ‖J μ‖) :
    ∃ T' : (LinearMap.range J).topologicalClosure →L[ℝ] Y, ∀ μ,
      T' ⟨J μ, Submodule.le_topologicalClosure _ ⟨μ, rfl⟩⟩ = T μ := by
  have h0 : ∀ μ ν, J μ = J ν → T μ = T ν := fun μ ν e => by
    have h1 := h (μ - ν)
    rw [map_sub, map_sub, e, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  let σ : LinearMap.range J → M := fun p => p.2.choose
  have hσ : ∀ p, J (σ p) = p.1 := fun p => p.2.choose_spec
  let t : LinearMap.range J →L[ℝ] Y := LinearMap.mkContinuous
    { toFun := fun p => T (σ p)
      map_add' := fun p q => by
        rw [← map_add]; exact h0 _ _ (by rw [map_add, hσ, hσ, hσ]; rfl)
      map_smul' := fun r p => by
        rw [RingHom.id_apply, ← map_smul]; exact h0 _ _ (by rw [map_smul, hσ, hσ]; rfl) } C
    fun p => (h (σ p)).trans_eq (by rw [hσ]; rfl)
  let e : LinearMap.range J →L[ℝ] (LinearMap.range J).topologicalClosure :=
    ⟨Submodule.inclusion (Submodule.le_topologicalClosure _),
      continuous_inclusion (Submodule.le_topologicalClosure _)⟩
  have he : DenseRange e := by
    intro p
    have hi : Topology.IsInducing ((↑) : (LinearMap.range J).topologicalClosure → B) :=
      Topology.IsInducing.subtypeVal
    rw [hi.closure_eq_preimage_closure_image]
    have e1 : Subtype.val '' range e = (LinearMap.range J : Set B) := by
      ext y; constructor
      · rintro ⟨-, ⟨q, rfl⟩, rfl⟩; exact q.2
      · intro hy; exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    rw [mem_preimage, e1]
    exact p.2
  have hu : IsUniformInducing e := (AddMonoidHomClass.isometry_of_norm e fun _ => rfl).isUniformInducing
  refine ⟨t.extend e, fun μ => ?_⟩
  exact (ContinuousLinearMap.extend_eq t he hu ⟨J μ, ⟨μ, rfl⟩⟩).trans (h0 _ _ (hσ _))

/-- **A linear map which is bounded in a `C^m`-norm** factors through the closure of the space of jets. -/
theorem exists_extend (T : 𝓢(ℂ, ℂ) →ₗ[ℝ] Y) {m : ℕ} {C : ℝ}
    (hT : ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → ‖T μ‖ ≤ C * nodeBel_Cm m μ) :
    ∃ T' : (LinearMap.range ((jetS m).comp (suppS R).subtype)).topologicalClosure →L[ℝ] Y,
      ∀ μ : suppS R, T' ⟨jetS m μ.1, Submodule.le_topologicalClosure _ ⟨μ, rfl⟩⟩ = T μ.1 := by
  refine exists_extend_range ((jetS m).comp (suppS R).subtype) (T.comp (suppS R).subtype)
    (C := (|C| + 1) * (m + 1)) fun μ => ?_
  calc ‖T μ.1‖ ≤ C * nodeBel_Cm m μ.1 := hT _ (tsupport_subset_of_far μ.2)
    _ ≤ (|C| + 1) * nodeBel_Cm m μ.1 := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith))
      (nodeBel_Cm_nonneg m μ.1)
    _ ≤ (|C| + 1) * ((m + 1) * ‖jetS m μ.1‖) := mul_le_mul_of_nonneg_left (cm_le_jetS m μ.1) (by positivity)
    _ = _ := by rw [mul_assoc]; rfl

/-- If `a ↦ J(μ_a)` is of class `C^n` and `‖T μ‖ ≤ C ‖J μ‖`, then `a ↦ T(μ_a)` is of class `C^n`. -/
theorem contDiff_of_bound {M B : Type} [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (J : M →ₗ[ℝ] B) (T : M →ₗ[ℝ] Y) {C : ℝ}
    (h : ∀ μ, ‖T μ‖ ≤ C * ‖J μ‖) {μ : A → M} {n : ℕ} (hμ : ContDiff ℝ n fun a => J (μ a)) :
    ContDiff ℝ n fun a => T (μ a) := by
  obtain ⟨T', hT'⟩ := exists_extend_range J T h
  have := (Submodule.isClosed_topologicalClosure (LinearMap.range J)).completeSpace_coe
  have h3 : ContDiff ℝ n fun a => (⟨J (μ a), Submodule.le_topologicalClosure _ ⟨μ a, rfl⟩⟩ :
      (LinearMap.range J).topologicalClosure) :=
    contDiff_iff_contDiffAt.2 fun a => contDiffAt_of_isometry n
      (LinearMap.range J).topologicalClosure.subtypeL (fun _ => rfl) _ a hμ.contDiffAt
  have h4 : (fun a => T (μ a)) = fun a => T' ⟨J (μ a), Submodule.le_topologicalClosure _ ⟨μ a, rfl⟩⟩ :=
    funext fun a => (hT' (μ a)).symm
  rw [h4]
  exact T'.contDiff.comp h3

variable [FiniteDimensional ℝ A]

/-- **Smooth families have smooth images.** -/
theorem contDiff_slice (T : 𝓢(ℂ, ℂ) →ₗ[ℝ] Y) {m : ℕ} {C : ℝ}
    (hT : ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → ‖T μ‖ ≤ C * nodeBel_Cm m μ) {n : ℕ}
    (hF : ContDiff ℝ (n + m : ℕ) F) (hFz : ∀ a, ContDiff ℝ ∞ fun z => F (a, z))
    (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) :
    ContDiff ℝ n fun a => T (sliceS hFz hR a) := by
  refine contDiff_of_bound ((jetS m).comp (suppS R).subtype) (T.comp (suppS R).subtype)
    (C := (|C| + 1) * (m + 1)) (fun μ => ?_)
    (μ := fun a => (⟨sliceS hFz hR a, fun z hz => hR a z hz⟩ : suppS R)) ?_
  · calc ‖T μ.1‖ ≤ C * nodeBel_Cm m μ.1 := hT _ (tsupport_subset_of_far μ.2)
      _ ≤ (|C| + 1) * nodeBel_Cm m μ.1 := mul_le_mul_of_nonneg_right
        ((le_abs_self C).trans (by linarith)) (nodeBel_Cm_nonneg m μ.1)
      _ ≤ (|C| + 1) * ((m + 1) * ‖jetS m μ.1‖) :=
        mul_le_mul_of_nonneg_left (cm_le_jetS m μ.1) (by positivity)
      _ = _ := by rw [mul_assoc]; rfl
  · refine contDiff_pi.2 fun i => ?_
    have h2 : ContDiff ℝ n (iterSlice F i) := contDiff_iterSlice (hF.of_le (by
      exact_mod_cast Nat.add_le_add_left (Nat.lt_succ_iff.1 i.2) n))
    exact contDiff_bcfS n h2 (iterSlice_far hR i)

end Slice

/-! ## 3. The slices in the Hölder norm -/

section Holder

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : A × ℂ → V} {R : ℝ}

/-- The functions of class `C¹` which vanish for `|z| > R`. -/
def suppC (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (R : ℝ) : Submodule ℝ (ℂ → V) where
  carrier := {f | ContDiff ℝ 1 f ∧ ∀ z, R < ‖z‖ → f z = 0}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  add_mem' {f g} h h' := ⟨h.1.add h'.1, fun z hz => by
    change f z + g z = 0
    rw [h.2 z hz, h'.2 z hz, add_zero]⟩
  smul_mem' r f h := ⟨h.1.const_smul r, fun z hz => by
    change r • f z = 0
    rw [h.2 z hz, smul_zero]⟩

lemma suppC_fderiv_far {f : ℂ → V} (hf : f ∈ suppC V R) (z : ℂ) (hz : R < ‖z‖) : fderiv ℝ f z = 0 := by
  have h1 : f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw using hf.2 w hw
  rw [h1.fderiv_eq]; simp

/-- An element of `suppC` as a bounded continuous function. -/
def bcfC (f : ℂ → V) (hf : Continuous f) (h : ∀ z, R < ‖z‖ → f z = 0) : ℂ →ᵇ V :=
  bcfS (A := ℝ) (F := fun p => f p.2) (hf.comp continuous_snd) (fun _ z hz => h z hz) 0

/-- The function and its derivative. -/
def jetC (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (R : ℝ) :
    suppC V R →ₗ[ℝ] (ℂ →ᵇ V) × (ℂ →ᵇ (ℂ →L[ℝ] V)) where
  toFun f := (bcfC f.1 f.2.1.continuous f.2.2,
    bcfC (fderiv ℝ f.1) (f.2.1.continuous_fderiv one_ne_zero) (suppC_fderiv_far f.2))
  map_add' f g := Prod.ext (by ext1 z; rfl) (by
    ext1 z
    exact fderiv_add (f.2.1.differentiable one_ne_zero z) (g.2.1.differentiable one_ne_zero z))
  map_smul' r f := Prod.ext (by ext1 z; rfl) (by
    ext1 z
    exact fderiv_const_smul (f.2.1.differentiable one_ne_zero z) r)

lemma holOn_of_jetC (f : suppC V R) : HolOn Disc f.1 (2 * ‖jetC V R f‖) := by
  have h1 : ∀ z, ‖f.1 z‖ ≤ ‖jetC V R f‖ := fun z =>
    ((jetC V R f).1.norm_coe_le_norm z).trans (norm_fst_le _)
  have h2 : ∀ z, ‖fderiv ℝ f.1 z‖ ≤ ‖jetC V R f‖ := fun z =>
    ((jetC V R f).2.norm_coe_le_norm z).trans (norm_snd_le _)
  have h0 := norm_nonneg (jetC V R f)
  refine ⟨fun z _ => (h1 z).trans (by linarith), fun z hz w hw => ?_⟩
  have h3 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f.1)
    (fun x _ => f.2.1.differentiable one_ne_zero x) (fun x _ => h2 x) (mem_univ w) (mem_univ z)
  have h4 : ‖z - w‖ ≤ 2 := (norm_sub_le _ _).trans (by
    have := mem_closedBall_zero_iff.1 hz; have := mem_closedBall_zero_iff.1 hw; linarith)
  have h5 : ‖z - w‖ ≤ 2 * √‖z - w‖ := by
    have h6 := Real.sq_sqrt (norm_nonneg (z - w))
    have h7 := Real.sqrt_nonneg ‖z - w‖
    have h8 : √‖z - w‖ ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    nlinarith
  calc ‖f.1 z - f.1 w‖ ≤ ‖jetC V R f‖ * ‖z - w‖ := h3
    _ ≤ ‖jetC V R f‖ * (2 * √‖z - w‖) := mul_le_mul_of_nonneg_left h5 h0
    _ = 2 * ‖jetC V R f‖ * √‖z - w‖ := by ring

/-- The restriction to the unit disc as a Hölder function. -/
def holC (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (R : ℝ) : suppC V R →ₗ[ℝ] HolderSpace V where
  toFun f := HolderSpace.mk f.1 ⟨_, holOn_of_jetC f⟩
  map_add' f g := HolderSpace.ext fun z hz => by
    rw [HolderSpace.fn_add, HolderSpace.fn_mk _ hz, HolderSpace.fn_mk _ hz, HolderSpace.fn_mk _ hz]; rfl
  map_smul' r f := HolderSpace.ext fun z hz => by
    rw [RingHom.id_apply, HolderSpace.fn_smul, HolderSpace.fn_mk _ hz, HolderSpace.fn_mk _ hz]; rfl

/-- **The slices of a family of class `C^{n+1}` are of class `C^n` in the Hölder norm.** -/
theorem contDiff_holderSlice [FiniteDimensional ℝ A] [CompleteSpace V] {n : ℕ}
    (hF : ContDiff ℝ (n + 1 : ℕ) F) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) :
    ∃ h : ∀ a, ∃ b, HolOn Disc (fun z => F (a, z)) b,
      ContDiff ℝ n fun a => HolderSpace.mk (fun z => F (a, z)) (h a) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  let f : A → suppC V R := fun a => ⟨fun z => F (a, z), hF1.comp (contDiff_const.prodMk contDiff_id), hR a⟩
  refine ⟨fun a => ⟨_, holOn_of_jetC (f a)⟩, ?_⟩
  refine contDiff_of_bound (B := (ℂ →ᵇ V) × (ℂ →ᵇ (ℂ →L[ℝ] V))) (jetC V R) (holC V R) (C := 2) ?_ (μ := f) ?_
  · exact fun f => HolderSpace.norm_mk_le ⟨_, holOn_of_jetC f⟩ (holOn_of_jetC f)
  have hD : ContDiff ℝ n fun p : A × ℂ => (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ A ℂ) :=
    (hF.fderiv_right (m := n) (by push_cast; rfl)).clm_comp contDiff_const
  have hDR : ∀ a z, R < ‖z‖ → (fderiv ℝ F (a, z)).comp (ContinuousLinearMap.inr ℝ A ℂ) = 0 :=
    fun a z hz => by rw [fderiv_eq_zero_far hR a hz, ContinuousLinearMap.zero_comp]
  have h2 : (fun a => jetC V R (f a)) = fun a =>
      (bcfS (hF.of_le (by exact_mod_cast Nat.le_succ n) : ContDiff ℝ n F).continuous hR a,
        bcfS hD.continuous hDR a) := by
    funext a
    refine Prod.ext (by ext1 z; rfl) ?_
    ext1 z
    exact (((hF1.differentiable one_ne_zero) (a, z)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right a z)).fderiv
  rw [h2]
  have h3 := contDiff_bcfS n (hF.of_le (by exact_mod_cast Nat.le_succ n) : ContDiff ℝ n F) hR
  have h4 := contDiff_bcfS n hD hDR
  exact ContDiff.prodMk (F := ℂ →ᵇ V) (G := ℂ →ᵇ (ℂ →L[ℝ] V)) h3 h4

end Holder

end GWMemoir.General

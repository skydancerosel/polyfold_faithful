import GWMemoir.General.DomainFamilySolution
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# A smooth retraction onto an embedded closed manifold

A tool for the countability of the set of types of noded surfaces (HWZ, *Applications of Polyfold Theory I*, Memoirs
AMS 248, no. 1179, §2.1, Theorem 2.2).

Let `f : M → V` be a smooth embedding of a closed manifold into a Euclidean space.  The map which assigns to `y ∈ V`
a point `p ∈ M` for which `|y - f(p)|` is minimal is smooth near `f(M)`: near `f(x₀)` it is the solution `p` of the equation
`⟨y - f(p), Df(p) w⟩ = 0`, `w ∈ T_p M`, given by the implicit function theorem.

* **`exists_smooth_retraction`**: `π : V → M` with `π ∘ f = id`, smooth near every point of `f(M)`;
  `exists_smooth_retraction_normed`: the same for a normed space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

set_option linter.unusedSectionVars false

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The equation of the critical points of `z ↦ |y - g(z)|²`. -/
private def critEq (g : E → V) (p : V × E) : E →L[ℝ] ℝ :=
  (innerSL ℝ (p.1 - g p.2)).comp (fderiv ℝ g p.2)

private lemma critEq_of_isLocalMin {g : E → V} {y : V} {z : E} (hg : DifferentiableAt ℝ g z)
    (h : IsLocalMin (fun z => ‖y - g z‖ ^ 2) z) : critEq g (y, z) = 0 := by
  have h1 : HasFDerivAt (fun z => y - g z) (-fderiv ℝ g z) z := hg.hasFDerivAt.const_sub y
  have h2 := h.hasFDerivAt_eq_zero h1.norm_sq
  ext w
  have h3 := congrArg (fun T : E →L[ℝ] ℝ => T w) h2
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    _root_.neg_apply, inner_neg_right, _root_.zero_apply] at h3
  change ⟪y - g z, fderiv ℝ g z w⟫ = 0
  simpa using h3

/-- The Gram form `w ↦ ⟨A w, A ·⟩` of an injective linear map is an isomorphism. -/
private def gramEquiv (A : E →L[ℝ] V) (hA : Injective A) : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  let T : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := fun w => (innerSL ℝ (A w)).comp A
      map_add' := fun v w => by ext; simp
      map_smul' := fun c w => by ext; simp }
  have hT : Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun w hw => ?_
    have h1 : ⟪A w, A w⟫ = 0 := congrArg (fun T : E →L[ℝ] ℝ => T w) hw
    exact hA ((inner_self_eq_zero.1 h1).trans (map_zero A).symm)
  (LinearEquiv.ofInjectiveOfFinrankEq T hT (by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm)).toContinuousLinearEquiv

private lemma gramEquiv_apply (A : E →L[ℝ] V) (hA : Injective A) (w : E) :
    gramEquiv A hA w = (innerSL ℝ (A w)).comp A := rfl

/-- **The nearest point near an immersed piece**: near `(g(z₀), z₀)` the critical points of `z ↦ |y - g(z)|²` are given by a
smooth map `y ↦ σ(y)`. -/
private theorem exists_critMap {g : E → V} {z₀ : E} (hg : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ g z)
    (hi : Injective (fderiv ℝ g z₀)) : ∃ U ∈ 𝓝 (g z₀), ∃ W ∈ 𝓝 z₀, ∃ σ : V → E, ∀ y ∈ U,
      (∀ z ∈ W, critEq g (y, z) = 0 → z = σ y) ∧ ContDiffAt ℝ ∞ σ y := by
  have hG : ∀ᶠ p in 𝓝 (g z₀, z₀), ContDiffAt ℝ ∞ (critEq g) p := by
    filter_upwards [continuousAt_snd.eventually hg] with p hp
    have h1 : ContDiffAt ℝ ∞ (fun p : V × E => p.1 - g p.2) p :=
      contDiffAt_fst.sub (hp.comp p contDiffAt_snd)
    have h2 : ContDiffAt ℝ ∞ (fun p : V × E => fderiv ℝ g p.2) p :=
      (hp.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_snd
    exact ((innerSL ℝ).contDiff.contDiffAt.comp p h1).clm_comp h2
  have h0 : critEq g (g z₀, z₀) = 0 := by ext; simp [critEq]
  have hg0 := hg.self_of_nhds
  set A := fderiv ℝ g z₀ with hA
  have hder : ∀ w : E, fderiv ℝ (critEq g) (g z₀, z₀) (0, w) =
      ((gramEquiv A hi).trans (ContinuousLinearEquiv.neg ℝ)) w := by
    intro w
    have a1 : HasFDerivAt (fun p : V × E => p.1 - g p.2) (ContinuousLinearMap.fst ℝ V E -
        A.comp (ContinuousLinearMap.snd ℝ V E)) (g z₀, z₀) :=
      hasFDerivAt_fst.sub (HasFDerivAt.comp (g := g) (g z₀, z₀)
        (hg0.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd)
    have a2 := (innerSL ℝ (E := V)).hasFDerivAt.comp (g z₀, z₀) a1
    have a3 : DifferentiableAt ℝ (fun p : V × E => fderiv ℝ g p.2) (g z₀, z₀) :=
      DifferentiableAt.comp (g := fderiv ℝ g) (g z₀, z₀)
        ((hg0.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) differentiableAt_snd
    have a4 := a2.clm_comp a3.hasFDerivAt
    have a5 : fderiv ℝ (critEq g) (g z₀, z₀) = _ := a4.fderiv
    rw [a5]
    ext v
    simp [gramEquiv_apply, ← hA]
    rfl
  obtain ⟨U, hU, W, hW, σ, -, h⟩ := exists_solution_map hG h0 _ hder
  exact ⟨U, hU, W, hW, σ, fun y hy => ⟨(h y hy).2.2.1, (h y hy).2.2.2⟩⟩

end Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A smooth retraction onto an embedded closed manifold**: for a smooth injective immersion `f : M → V` of a
closed manifold there is a map `π : V → M` with `π ∘ f = id` which is smooth near every point of `f(M)`. -/
theorem exists_smooth_retraction [Nonempty M] {f : M → V} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) (hi : Injective f)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x)) :
    ∃ π : V → M, (∀ x, π (f x) = x) ∧ ∀ x, ∀ᶠ y in 𝓝 (f x), ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π y := by
  have hmin : ∀ y : V, ∃ p : M, ∀ q, ‖y - f p‖ ≤ ‖y - f q‖ := fun y => by
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := M))
      (f := fun p => ‖y - f p‖) (continuous_const.sub hf.continuous).norm.continuousOn
    exact ⟨p, fun q => hp (mem_univ q)⟩
  choose π hπ using hmin
  refine ⟨π, fun x => hi ?_, fun x => ?_⟩
  · have := hπ (f x) x
    rw [sub_self, norm_zero] at this
    exact (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this (norm_nonneg _)))).symm
  set φ := chartAt E x with hφ
  have hx : x ∈ φ.source := mem_chart_source E x
  let g : E → V := fun z => f (φ.symm z)
  have hgs : ∀ z ∈ φ.target, ContDiffAt ℝ ∞ g z := fun z hz => by
    rw [← contMDiffAt_iff_contDiffAt]
    exact hf.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) hz)
  have hinj : Injective (fderiv ℝ g (φ x)) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ x := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) hx
    have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) (fun p => g (φ p)) x
        ((fderiv ℝ g (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x)) :=
      HasMFDerivAt.comp x (g := g) (((hgs _ (φ.map_source hx)).differentiableAt
        (by simp)).hasFDerivAt.hasMFDerivAt) (h1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : (fun p => g (φ p)) =ᶠ[𝓝 x] f := by
      filter_upwards [φ.open_source.mem_nhds hx] with p hp
      exact congrArg f (φ.left_inv hp)
    have h4 := (h2.congr_of_eventuallyEq h3.symm).mfderiv
    obtain ⟨T, hT⟩ : ∃ T : E →L[ℝ] E, T = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := ⟨_, rfl⟩
    have h5 : Injective ((fderiv ℝ g (φ x)).comp T) := by
      have := hd x
      rw [h4] at this; rw [hT]; exact this
    have h5' : Injective (fderiv ℝ g (φ x) ∘ T) := h5
    have h7 : Surjective T := LinearMap.surjective_of_injective (f := (T : E →ₗ[ℝ] E)) h5'.of_comp
    exact h5'.of_comp_right h7
  have hgx : g (φ x) = f x := congrArg f (φ.left_inv hx)
  obtain ⟨U, hU, W, hW, σ, hσ⟩ := exists_critMap (Filter.mem_of_superset
    (φ.open_target.mem_nhds (φ.map_source hx)) hgs) hinj
  rw [hgx] at hU
  -- the points `p` with `f(p)` near `f(x)`
  have hN : φ.source ∩ φ ⁻¹' W ∈ 𝓝 x :=
    inter_mem (φ.open_source.mem_nhds hx) ((φ.continuousAt hx).preimage_mem_nhds hW)
  rw [(hf.continuous.isClosedEmbedding hi).isInducing.nhds_eq_comap] at hN
  obtain ⟨N, hN, hNs⟩ := hN
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  have h1 : ∀ᶠ y in 𝓝 (f x), π y = φ.symm (σ y) := by
    filter_upwards [ball_mem_nhds (f x) (half_pos hr), hU] with y hy hyU
    have h2 : f (π y) ∈ ball (f x) r := by
      have a1 := hπ y x
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have a2 := norm_sub_le_norm_sub_add_norm_sub (f (π y)) y (f x)
      rw [norm_sub_rev (f (π y)) y] at a2
      linarith
    obtain ⟨h3, h4⟩ := hNs (hrN h2)
    have h5 := (hσ y hyU).1 (φ (π y)) h4 (critEq_of_isLocalMin
      ((hgs _ (φ.map_source h3)).differentiableAt (by simp)) (Eventually.of_forall fun z => by
        have a1 : g (φ (π y)) = f (π y) := congrArg f (φ.left_inv h3)
        change ‖y - g (φ (π y))‖ ^ 2 ≤ ‖y - g z‖ ^ 2
        rw [a1]
        exact pow_le_pow_left₀ (norm_nonneg _) (hπ y _) 2))
    rw [← h5, φ.left_inv h3]
  have hσx : ∀ᶠ y in 𝓝 (f x), σ y ∈ φ.target := by
    have h2 := (hσ (f x) (mem_of_mem_nhds hU)).2.continuousAt
    have h3 : σ (f x) = φ x := ((hσ (f x) (mem_of_mem_nhds hU)).1 (φ x) (mem_of_mem_nhds hW) (by
      ext; simp [critEq, hgx])).symm
    exact h2.eventually_mem (by rw [h3]; exact φ.open_target.mem_nhds (φ.map_source hx))
  filter_upwards [eventually_eventually_nhds.2 h1, hσx, hU] with y hy hy2 hyU
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hy
  exact ContMDiffAt.comp y (g := φ.symm) (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x) hy2) (hσ y hyU).2.contMDiffAt

/-- The retraction for an embedding into a normed space. -/
theorem exists_smooth_retraction_normed [Nonempty M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {f : M → W} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ f) (hi : Injective f)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) f x)) :
    ∃ π : W → M, (∀ x, π (f x) = x) ∧ ∀ x, ∀ᶠ y in 𝓝 (f x), ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E) ∞ π y := by
  let T := toEuclidean (E := W)
  have hT : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) ∞ T := T.contDiff.contMDiff
  obtain ⟨π, h1, h2⟩ := exists_smooth_retraction (f := fun x => T (f x)) (hT.comp hf) (T.injective.comp hi)
    fun x => by
      have a0 : HasMFDerivAt 𝓘(ℝ, W) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) T (f x)
        (T : W →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) := T.hasFDerivAt.hasMFDerivAt
      have a1 := a0.comp x (hf.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      change Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) (T ∘ f) x)
      rw [a1.mfderiv]
      exact T.injective.comp (hd x)
  refine ⟨fun y => π (T y), h1, fun x => ?_⟩
  filter_upwards [(T.continuous.continuousAt (x := f x)).eventually (h2 x)] with y hy
  exact ContMDiffAt.comp y (g := π) (f := T) hy hT.contMDiffAt

end GWMemoir.General

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Smooth retractions onto properly embedded manifolds

Fish–Hofer, *Notes on Polyfold Constructions II*, Definition 3.27 and Theorem 3.28 (Section 3.1.4; Theorem 3.67).

A manifold `Q` without boundary, not necessarily compact, is given together with a proper embedding `φ : Q → ℝᴺ`.  Here we
construct a smooth map `ℛ : ℝᴺ → ℝᴺ` which is the identity on `φ(Q)` and maps a neighbourhood of `φ(Q)` into `φ(Q)`, and extend
smooth maps from `φ(Q)` to `ℝᴺ`.

The map which assigns to `y ∈ ℝᴺ` a point `p ∈ Q` for which `|y - φ(p)|` is minimal is smooth near `φ(Q)`: it exists since
`φ(Q)` is closed, and near `φ(x₀)` it is the solution `p` of the equation `⟨y - φ(p), Dφ(p) w⟩ = 0`, `w ∈ T_p Q`, given by the
inverse function theorem.  For closed manifolds see also `GWMemoir.General.exists_smooth_retraction`.

## Main results

* `IsProperEmbedding φ`: a proper injective immersion of class `C^∞`; `IsProperEmbedding.isClosedEmbedding`,
  `isProperEmbedding_iff`; `IsProperEmbedding.of_compactSpace`; `isProperEmbedding_inl`: a non-compact example.
* **`exists_open_retraction`**: an open set `O ⊃ φ(Q)` and a smooth map `π : O → Q` with `π ∘ φ = id`.
* **`exists_contDiff_retraction`**: a smooth map `ℛ : V → V` and an open set `O₁ ⊃ φ(Q)` with `ℛ ∘ φ = φ` and
  `ℛ(O₁) ⊂ φ(Q)`.
* **`exists_contDiff_extension`**: for every smooth `g : Q → W` into a vector space there is a smooth `G : V → W` with
  `G ∘ φ = g`; `exists_contDiff_extension_map`: a smooth map `h : Q → Q'` is induced by a smooth map of the ambient spaces;
  `exists_contDiff_change`: change of the embedding.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function Filter Metric Topology

noncomputable section

namespace SFT

/-! ## 1. The nearest point near an immersed piece -/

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

/-- Near `(g(z₀), z₀)` the critical points of `z ↦ |y - g(z)|²` are given by a smooth map `y ↦ σ(y)`. -/
private theorem exists_critMap {g : E → V} {z₀ : E} (hg : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ g z)
    (hi : Injective (fderiv ℝ g z₀)) : ∃ U ∈ 𝓝 (g z₀), ∃ W ∈ 𝓝 z₀, ∃ σ : V → E, σ (g z₀) = z₀ ∧
      ∀ y ∈ U, ContDiffAt ℝ ∞ σ y ∧ ∀ z ∈ W, critEq g (y, z) = 0 → z = σ y := by
  have hg0 := hg.self_of_nhds
  have hGe : ∀ᶠ p in 𝓝 (g z₀, z₀), ContDiffAt ℝ ∞ (critEq g) p := by
    filter_upwards [continuousAt_snd.eventually hg] with p hp
    have h1 : ContDiffAt ℝ ∞ (fun p : V × E => p.1 - g p.2) p :=
      contDiffAt_fst.sub (hp.comp p contDiffAt_snd)
    have h2 : ContDiffAt ℝ ∞ (fun p : V × E => fderiv ℝ g p.2) p :=
      (hp.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_snd
    exact ((innerSL ℝ).contDiff.contDiffAt.comp p h1).clm_comp h2
  have hG := hGe.self_of_nhds
  have h0 : critEq g (g z₀, z₀) = 0 := by ext; simp [critEq]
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
  -- the map `(y, z) ↦ (y, critEq g (y, z))` is a local diffeomorphism
  let Θ : V × E → V × (E →L[ℝ] ℝ) := fun a => (a.1, critEq g a)
  have hΘ : ContDiffAt ℝ ∞ Θ (g z₀, z₀) := contDiffAt_fst.prodMk hG
  let B : (V × E) ≃L[ℝ] V × (E →L[ℝ] ℝ) := (ContinuousLinearEquiv.refl ℝ V).skewProd
    ((gramEquiv A hi).trans (ContinuousLinearEquiv.neg ℝ))
    ((fderiv ℝ (critEq g) (g z₀, z₀)).comp (ContinuousLinearMap.inl ℝ V E))
  have hB : HasFDerivAt Θ (B : V × E →L[ℝ] V × (E →L[ℝ] ℝ)) (g z₀, z₀) := by
    have h1 := hasFDerivAt_fst.prodMk (hG.differentiableAt (by simp)).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun ⟨p, q⟩ => Prod.ext rfl ?_)
    change fderiv ℝ (critEq g) (g z₀, z₀) (p, q) =
      ((gramEquiv A hi).trans (ContinuousLinearEquiv.neg ℝ)) q + fderiv ℝ (critEq g) (g z₀, z₀) (p, 0)
    rw [← hder, ← map_add]; simp
  let e := hΘ.toOpenPartialHomeomorph Θ hB (by simp)
  have hs : (g z₀, z₀) ∈ e.source := hΘ.mem_toOpenPartialHomeomorph_source hB (by simp)
  have he0 : Θ (g z₀, z₀) = (g z₀, 0) := Prod.ext rfl h0
  have ht : (g z₀, 0) ∈ e.target := by rw [← he0]; exact e.map_source hs
  have hs0 : e.symm (g z₀, 0) = (g z₀, z₀) := by rw [← he0]; exact e.left_inv hs
  -- the derivative is invertible near the point
  have hΘe : ∀ᶠ a in 𝓝 (g z₀, z₀), ContDiffAt ℝ ∞ Θ a := hGe.mono fun a ha => contDiffAt_fst.prodMk ha
  have hinv : ∀ᶠ a in 𝓝 (g z₀, z₀), ∃ B : (V × E) ≃L[ℝ] V × (E →L[ℝ] ℝ),
      HasFDerivAt Θ (B : V × E →L[ℝ] V × (E →L[ℝ] ℝ)) a := by
    have h1 : ContinuousAt (fderiv ℝ Θ) (g z₀, z₀) :=
      (hΘ.fderiv_right (m := ∞) (by simp)).continuousAt
    have h2 := h1.preimage_mem_nhds (by rw [hB.fderiv]; exact B.nhds)
    filter_upwards [h2, hΘe] with a ⟨B, hB⟩ ha
    exact ⟨B, by rw [hB]; exact (ha.differentiableAt (by simp)).hasFDerivAt⟩
  have hline : Continuous fun y : V => ((y, 0) : V × (E →L[ℝ] ℝ)) := by fun_prop
  have hcont : Tendsto (fun y : V => e.symm (y, 0)) (𝓝 (g z₀)) (𝓝 (e.symm (g z₀, 0))) :=
    ContinuousAt.comp (g := e.symm) (e.continuousAt_symm ht) hline.continuousAt
  rw [hs0] at hcont
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (e.open_source.mem_nhds hs)
  refine ⟨{y | y ∈ U ∧ (y, (0 : E →L[ℝ] ℝ)) ∈ e.target ∧ ContDiffAt ℝ ∞ Θ (e.symm (y, 0)) ∧
    ∃ B : (V × E) ≃L[ℝ] V × (E →L[ℝ] ℝ), HasFDerivAt Θ (B : V × E →L[ℝ] V × (E →L[ℝ] ℝ)) (e.symm (y, 0))}, ?_,
    W, hW, fun y => (e.symm (y, 0)).2, congrArg Prod.snd hs0, fun y ⟨hy, hyt, hy1, B', hy2⟩ => ⟨?_, fun z hz h => ?_⟩⟩
  · filter_upwards [hU, hline.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht),
      hcont.eventually hΘe, hcont.eventually hinv] with y h1 h2 h3 h4
      using ⟨h1, h2, h3, h4⟩
  · exact contDiffAt_snd.comp y (ContDiffAt.comp (g := e.symm) y (e.contDiffAt_symm hyt hy2 hy1)
      (contDiffAt_id.prodMk contDiffAt_const))
  · have h4 : e (y, z) = (y, 0) := Prod.ext rfl h
    have h5 := e.left_inv (hUW (mk_mem_prod hy hz))
    rw [h4] at h5
    exact (congrArg Prod.snd h5).symm

end Local

/-! ## 2. Proper embeddings -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (E) in
/-- **A proper embedding** `φ : Q → V` of a manifold without boundary into a vector space (Notes II, Definition 3.27): a proper
injective immersion of class `C^∞`. -/
structure IsProperEmbedding (φ : Q → V) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ
  injective : Injective φ
  injective_mfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ x)
  isProperMap : IsProperMap φ

theorem IsProperEmbedding.isClosedEmbedding {φ : Q → V} (h : IsProperEmbedding E φ) : IsClosedEmbedding φ :=
  .of_continuous_injective_isClosedMap h.contMDiff.continuous h.injective h.isProperMap.isClosedMap

theorem IsProperEmbedding.isClosed_range {φ : Q → V} (h : IsProperEmbedding E φ) : IsClosed (range φ) :=
  h.isClosedEmbedding.isClosed_range

/-- Proper embeddings are the closed embeddings which are smooth immersions. -/
theorem isProperEmbedding_iff {φ : Q → V} : IsProperEmbedding E φ ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ ∧
    IsClosedEmbedding φ ∧ ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ x) :=
  ⟨fun h => ⟨h.contMDiff, h.isClosedEmbedding, h.injective_mfderiv⟩,
    fun h => ⟨h.1, h.2.1.injective, h.2.2, h.2.1.isProperMap⟩⟩

/-- For a compact manifold every injective immersion is a proper embedding. -/
theorem IsProperEmbedding.of_compactSpace [CompactSpace Q] {φ : Q → V} (h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ)
    (h2 : Injective φ) (h3 : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ x)) : IsProperEmbedding E φ :=
  ⟨h1, h2, h3, (h1.continuous.isClosedEmbedding h2).isProperMap⟩

/-- A non-compact example: a vector space as a factor of a larger one. -/
theorem isProperEmbedding_inl (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : IsProperEmbedding E (fun x : E => (x, (0 : F))) := by
  refine isProperEmbedding_iff.2 ⟨(contDiff_id.prodMk contDiff_const).contMDiff, ?_, fun x => ?_⟩
  · refine IsClosedEmbedding.of_continuous_injective_isClosedMap (by fun_prop)
      (fun x y h => congrArg Prod.fst h) fun s hs => ?_
    have h : (fun x : E => (x, (0 : F))) '' s = s ×ˢ {0} := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨x, hx, h⟩; cases h; exact ⟨hx, rfl⟩
      · rintro ⟨h1, h2⟩; exact ⟨a, h1, Prod.ext rfl (mem_singleton_iff.1 h2).symm⟩
    rw [h]; exact hs.prod isClosed_singleton
  · have h : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E × F) (fun x : E => (x, (0 : F))) x (ContinuousLinearMap.inl ℝ E F) :=
      (ContinuousLinearMap.inl ℝ E F).hasFDerivAt.hasMFDerivAt
    rw [h.mfderiv]
    exact fun a b h => congrArg Prod.fst h

/-- The composition with a linear isomorphism of the target. -/
theorem IsProperEmbedding.linearEquiv_comp {φ : Q → V} (h : IsProperEmbedding E φ) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (T : V ≃L[ℝ] W) : IsProperEmbedding E fun x => T (φ x) := by
  refine ⟨T.contDiff.contMDiff.comp h.contMDiff, T.injective.comp h.injective, fun x => ?_,
    T.toHomeomorph.isProperMap.comp h.isProperMap⟩
  have a0 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, W) T (φ x) (T : V →L[ℝ] W) := T.hasFDerivAt.hasMFDerivAt
  have a1 := a0.comp x (h.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  change Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (T ∘ φ) x)
  rw [a1.mfderiv]
  exact T.injective.comp (h.injective_mfderiv x)

/-! ## 3. The retraction -/

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q]

private theorem exists_retraction_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nonempty Q] {f : Q → V} (hf : IsProperEmbedding E f) :
    ∃ π : V → Q, (∀ x, π (f x) = x) ∧ ∀ x, ∀ᶠ y in 𝓝 (f x), ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π y := by
  have hmin : ∀ y : V, ∃ p : Q, ∀ q, ‖y - f p‖ ≤ ‖y - f q‖ := fun y => by
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hf.isClosed_range.exists_infDist_eq_dist (range_nonempty f) y
    refine ⟨p, fun q => ?_⟩
    rw [← dist_eq_norm, ← dist_eq_norm, ← hp]
    exact infDist_le_dist_of_mem (mem_range_self q)
  choose π hπ using hmin
  refine ⟨π, fun x => hf.injective ?_, fun x => ?_⟩
  · have := hπ (f x) x
    rw [sub_self, norm_zero] at this
    exact (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this (norm_nonneg _)))).symm
  set φ := chartAt E x with hφ
  have hx : x ∈ φ.source := mem_chart_source E x
  let g : E → V := fun z => f (φ.symm z)
  have hgs : ∀ z ∈ φ.target, ContDiffAt ℝ ∞ g z := fun z hz => by
    rw [← contMDiffAt_iff_contDiffAt]
    exact hf.contMDiff.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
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
      have := hf.injective_mfderiv x
      rw [h4] at this; rw [hT]; exact this
    have h5' : Injective (fderiv ℝ g (φ x) ∘ T) := h5
    have h7 : Surjective T := LinearMap.surjective_of_injective (f := (T : E →ₗ[ℝ] E)) h5'.of_comp
    exact h5'.of_comp_right h7
  have hgx : g (φ x) = f x := congrArg f (φ.left_inv hx)
  obtain ⟨U, hU, W, hW, σ, hσ0, hσ⟩ := exists_critMap (Filter.mem_of_superset
    (φ.open_target.mem_nhds (φ.map_source hx)) hgs) hinj
  rw [hgx] at hU hσ0
  -- the points `p` with `f(p)` near `f(x)`
  have hN : φ.source ∩ φ ⁻¹' W ∈ 𝓝 x :=
    inter_mem (φ.open_source.mem_nhds hx) ((φ.continuousAt hx).preimage_mem_nhds hW)
  rw [hf.isClosedEmbedding.isInducing.nhds_eq_comap] at hN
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
    have h5 := (hσ y hyU).2 (φ (π y)) h4 (critEq_of_isLocalMin
      ((hgs _ (φ.map_source h3)).differentiableAt (by simp)) (Eventually.of_forall fun z => by
        have a1 : g (φ (π y)) = f (π y) := congrArg f (φ.left_inv h3)
        change ‖y - g (φ (π y))‖ ^ 2 ≤ ‖y - g z‖ ^ 2
        rw [a1]
        exact pow_le_pow_left₀ (norm_nonneg _) (hπ y _) 2))
    rw [← h5, φ.left_inv h3]
  have hσx : ∀ᶠ y in 𝓝 (f x), σ y ∈ φ.target :=
    (hσ (f x) (mem_of_mem_nhds hU)).1.continuousAt.eventually_mem
      (by rw [hσ0]; exact φ.open_target.mem_nhds (φ.map_source hx))
  filter_upwards [eventually_eventually_nhds.2 h1, hσx, hU] with y hy hy2 hyU
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hy
  exact ContMDiffAt.comp y (g := φ.symm) (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x) hy2) (hσ y hyU).1.contMDiffAt

variable [FiniteDimensional ℝ V]

/-- **A smooth retraction of a neighbourhood of `φ(Q)`**, for a properly embedded manifold which need not be compact: an open set
`O ⊃ φ(Q)` and a smooth map `π : O → Q` with `π ∘ φ = id`. -/
theorem exists_open_retraction [Nonempty Q] {φ : Q → V} (hφ : IsProperEmbedding E φ) :
    ∃ (O : Set V) (π : V → Q), IsOpen O ∧ (∀ x, φ x ∈ O) ∧ (∀ x, π (φ x) = x) ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π O := by
  let T := toEuclidean (E := V)
  obtain ⟨π, h1, h2⟩ := exists_retraction_inner (hφ.linearEquiv_comp T)
  have h3 : ∀ x, ∀ᶠ y in 𝓝 (φ x), ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun y => π (T y)) y := fun x => by
    filter_upwards [(T.continuous.continuousAt (x := φ x)).eventually (h2 x)] with y hy
    exact ContMDiffAt.comp y (g := π) (f := T) hy T.contDiff.contMDiff.contMDiffAt
  refine ⟨interior {y | ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun y => π (T y)) y}, fun y => π (T y), isOpen_interior,
    fun x => mem_interior_iff_mem_nhds.2 (h3 x), h1, fun y hy => ?_⟩
  have h4 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun y => π (T y)) y := interior_subset hy
  exact h4.contMDiffWithinAt

/-- A smooth cut-off function for a closed set in an open set. -/
theorem exists_contDiff_cutoff {C O : Set V} (hC : IsClosed C) (hO : IsOpen O) (h : C ⊆ O) :
    ∃ (χ : V → ℝ) (O₁ : Set V), ContDiff ℝ ∞ χ ∧ IsOpen O₁ ∧ C ⊆ O₁ ∧ O₁ ⊆ O ∧ (∀ y ∈ O₁, χ y = 1) ∧
      tsupport χ ⊆ O ∧ ∀ y, χ y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨O₂, h1, h2, h3⟩ := normal_exists_closure_subset hC hO h
  obtain ⟨O₁, h4, h5, h6⟩ := normal_exists_closure_subset hC h1 h2
  obtain ⟨χ, a1, a2, a3⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, V) (n := ⊤) h1.isClosed_compl
    (isClosed_closure (s := O₁)) (disjoint_left.2 fun x hx hx' => hx (h6 hx'))
  refine ⟨χ, O₁, χ.contMDiff.contDiff, h4, h5, subset_closure.trans (h6.trans (subset_closure.trans h3)),
    fun y hy => a2 (subset_closure hy), (closure_mono fun y hy => ?_).trans h3, a3⟩
  by_contra h7
  exact hy (a1 h7)

/-- The product of a cut-off function with a map which is smooth on a neighbourhood of its support is smooth. -/
theorem contDiff_cutoff_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {χ : V → ℝ} {O : Set V} {g : V → W}
    (hχ : ContDiff ℝ ∞ χ) (hO : IsOpen O) (hs : tsupport χ ⊆ O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiff ℝ ∞ fun y => χ y • g y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hg.contDiffAt (hO.mem_nhds (hs hy)))
  · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
    rw [hz]; simp

/-- **Extension of smooth maps from `φ(Q)` to the ambient space**: for a smooth map `g : Q → W` into a vector space there is a
smooth map `G : V → W` with `G ∘ φ = g`. -/
theorem exists_contDiff_extension {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : Q → V}
    (hφ : IsProperEmbedding E φ) {g : Q → W} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ g) :
    ∃ G : V → W, ContDiff ℝ ∞ G ∧ ∀ x, G (φ x) = g x := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨0, contDiff_const, fun x => hQ.elim x⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction hφ
  obtain ⟨χ, O₁, a1, -, a3, -, a5, a6, -⟩ := exists_contDiff_cutoff hφ.isClosed_range hO (range_subset_iff.2 h1)
  refine ⟨fun y => χ y • g (π y), contDiff_cutoff_smul a1 hO a6 (hg.comp_contMDiffOn h3).contDiffOn, fun x => ?_⟩
  simp only
  rw [a5 _ (a3 (mem_range_self x)), one_smul, h2]

/-- **A smooth map `ℛ` of the whole space which retracts a neighbourhood of `φ(Q)` onto `φ(Q)`**: `ℛ ∘ φ = φ` and `ℛ` maps the
open set `O₁ ⊃ φ(Q)` into `φ(Q)` (first step of the proof of Notes II, Theorem 3.28).  Here `Q` may be empty. -/
theorem exists_contDiff_retraction {φ : Q → V} (hφ : IsProperEmbedding E φ) :
    ∃ (ℛ : V → V) (O₁ : Set V), ContDiff ℝ ∞ ℛ ∧ IsOpen O₁ ∧ range φ ⊆ O₁ ∧ (∀ x, ℛ (φ x) = φ x) ∧
      ∀ y ∈ O₁, ℛ y ∈ range φ := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨id, ∅, contDiff_id, isOpen_empty, by rw [range_eq_empty], fun x => hQ.elim x, by simp⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction hφ
  obtain ⟨χ, O₁, a1, a2, a3, -, a5, a6, -⟩ := exists_contDiff_cutoff hφ.isClosed_range hO (range_subset_iff.2 h1)
  have h4 : ∀ y ∈ O₁, χ y • φ (π y) + (1 - χ y) • y = φ (π y) := fun y hy => by rw [a5 y hy]; simp
  refine ⟨fun y => χ y • φ (π y) + (1 - χ y) • y, O₁, ?_, a2, a3, fun x => ?_, fun y hy => ?_⟩
  · exact (contDiff_cutoff_smul a1 hO a6 (hφ.contMDiff.comp_contMDiffOn h3).contDiffOn).add
      ((contDiff_const.sub a1).smul contDiff_id)
  · exact (h4 _ (a3 (mem_range_self x))).trans (by rw [h2])
  · exact ⟨π y, (h4 y hy).symm⟩

/-- **Smooth maps between properly embedded manifolds are induced by smooth maps of the ambient spaces**: for `h : Q → Q'`
smooth there is a smooth `G : V → V'` with `G ∘ φ = φ' ∘ h`. -/
theorem exists_contDiff_extension_map {E' Q' V' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace Q']
    [ChartedSpace E' Q'] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {φ : Q → V} (hφ : IsProperEmbedding E φ) {φ' : Q' → V'}
    (hφ' : IsProperEmbedding E' φ') {h : Q → Q'} (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ h) :
    ∃ G : V → V', ContDiff ℝ ∞ G ∧ ∀ x, G (φ x) = φ' (h x) :=
  exists_contDiff_extension hφ (hφ'.contMDiff.comp hh)

/-- **Change of the embedding**: two proper embeddings of `Q` are related by smooth maps of the ambient spaces, in both
directions. -/
theorem exists_contDiff_change {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    {φ : Q → V} (hφ : IsProperEmbedding E φ) {φ' : Q → V'} (hφ' : IsProperEmbedding E φ') :
    ∃ (G : V → V') (G' : V' → V), ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ G' ∧ (∀ x, G (φ x) = φ' x) ∧ ∀ x, G' (φ' x) = φ x := by
  obtain ⟨G, h1, h2⟩ := exists_contDiff_extension hφ hφ'.contMDiff
  obtain ⟨G', h3, h4⟩ := exists_contDiff_extension hφ' hφ.contMDiff
  exact ⟨G, G', h1, h3, h2, h4⟩

end SFT

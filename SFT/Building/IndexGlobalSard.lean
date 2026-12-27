import SFT.Building.IndexBundleMap

/-!
# Generic sections of a bundle over a surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. The first Chern number relative to frames at the punctures is defined by a frame over the punctured
surface; here is the first step of its construction.

Let `K` be a smooth family of linear maps of `F` with `K³ = -K` over an open subset `Ω` of a surface: the bundle `im K` with the complex structure `K`.

* `sard_flat`: for a smooth family of linear maps `M w : H → F`, `w ∈ ℝ²`, `dim H + 2 ≤ dim F`, and almost every `v`, the solutions of `M w h = v` have isolated `w`. This is Sard's theorem.
* `IsFr K Ω G`: `G y : F₀ → im K_y` is injective, complex linear and smooth over `Ω`.
* `exists_extend`: a frame of a subbundle of rank `k < n` is extended by a section `P v`, `v` constant, off a closed set of isolated points.
* **`exists_generic_frame`**: there is a frame off a countable closed set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Global

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-! ## 1. Sard's theorem -/

/-- **For almost every `v` the solutions of `M w h = v` are isolated.** -/
theorem sard_flat [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] {O : Set E2} (hO : IsOpen O) {M : E2 → H →L[ℝ] F} (hM : ContDiffOn ℝ ∞ M O)
    (hd : finrank ℝ H + 2 ≤ finrank ℝ F) : ∃ N : Set F, μ N = 0 ∧ ∀ v ∉ N, ∀ w ∈ O, ∀ h, M w h = v → ∀ᶠ q : E2 × H in 𝓝 (w, h), M q.1 q.2 = v → q.1 = w := by
  let d := finrank ℝ F - (finrank ℝ H + 2)
  have e : finrank ℝ F = finrank ℝ (E2 × H × (Fin d → ℝ)) := by
    rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_fin_fun]; omega
  let T : F ≃L[ℝ] E2 × H × (Fin d → ℝ) := (LinearEquiv.ofFinrankEq F _ e).toContinuousLinearEquiv
  let f : F → F := fun x => M (T x).1 (T x).2.1
  have hf : ∀ x, (T x).1 ∈ O → ContDiffAt ℝ ∞ f x := fun x hx => by
    have h1 : ContDiffAt ℝ ∞ (fun x => (T x).1) x := (contDiff_fst.comp T.contDiff).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun x => (T x).2.1) x := (contDiff_fst.comp (contDiff_snd.comp T.contDiff)).contDiffAt
    exact ((hM.contDiffAt (hO.mem_nhds hx)).comp x h1).clm_apply h2
  let s : Set F := {x | (T x).1 ∈ O ∧ (fderiv ℝ f x).det = 0}
  refine ⟨f '' s, addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (fun x hx => ((hf x hx.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) fun x hx => hx.2,
    fun v hv w hw h hwh => ?_⟩
  let x : F := T.symm (w, h, 0)
  have hx : T x = (w, h, 0) := T.apply_symm_apply _
  have hxO : (T x).1 ∈ O := by rw [hx]; exact hw
  have hfx : f x = v := by change M (T x).1 (T x).2.1 = v; rw [hx]; exact hwh
  have hdet : (fderiv ℝ f x).det ≠ 0 := fun h0 => hv ⟨x, ⟨hxO, h0⟩, hfx⟩
  let A : F ≃L[ℝ] F := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (fderiv ℝ f x) hdet
  have hA : HasFDerivAt f (A : F →L[ℝ] F) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact ((hf x hxO).differentiableAt (by simp)).hasFDerivAt
  have h1 := ((hf x hxO).hasStrictFDerivAt' hA (by simp)).eventually_left_inverse
  have hc : Continuous fun q : E2 × H => T.symm (q.1, q.2, 0) := T.symm.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have h2 : ∀ᶠ q : E2 × H in 𝓝 (w, h), _ := (hc.tendsto (w, h)).eventually h1
  have h3 := h1.self_of_nhds
  filter_upwards [h2] with q hq hqv
  have h4 : f (T.symm (q.1, q.2, 0)) = v := by change M (T (T.symm _)).1 (T (T.symm _)).2.1 = v; rw [T.apply_symm_apply]; exact hqv
  rw [h4] at hq
  rw [hfx] at h3
  have h5 := T.symm.injective (hq.symm.trans h3)
  exact congrArg Prod.fst h5

/-! ## 2. Frames -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]

/-- A smooth family of linear maps with `K³ = -K`, over `Ω`. -/
structure IsCx (K : S → F →L[ℝ] F) (Ω : Set S) : Prop where
  isOpen : IsOpen Ω
  smooth : ∀ y ∈ Ω, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ K y
  cube : ∀ y ∈ Ω, ∀ v, K y (K y (K y v)) = -K y v

/-- **A frame of a complex subbundle of `im K`** over `Ω`. -/
structure IsFr (K : S → F →L[ℝ] F) (Ω : Set S) (G : S → F₀ →L[ℝ] F) : Prop where
  isOpen : IsOpen Ω
  smooth : ∀ y ∈ Ω, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F) ∞ G y
  cplx : ∀ y ∈ Ω, ∀ v, K y (G y v) = G y (Complex.I • v)
  inj : ∀ y ∈ Ω, Injective (G y)

lemma IsCx.mono {K : S → F →L[ℝ] F} {Ω Ω' : Set S} (h : IsCx K Ω) (ho : IsOpen Ω') (hs : Ω' ⊆ Ω) : IsCx K Ω' := ⟨ho, fun y hy => h.smooth y (hs hy), fun y hy => h.cube y (hs hy)⟩

lemma IsFr.mono {K : S → F →L[ℝ] F} {Ω Ω' : Set S} {G : S → F₀ →L[ℝ] F} (h : IsFr K Ω G) (ho : IsOpen Ω') (hs : Ω' ⊆ Ω) : IsFr K Ω' G :=
  ⟨ho, fun y hy => h.smooth y (hs hy), fun y hy => h.cplx y (hs hy), fun y hy => h.inj y (hs hy)⟩

/-- **Smooth left inverses** on an open set which contains all injective maps. -/
theorem exists_left (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ (U : Set (V →L[ℝ] F)) (𝓛 : (V →L[ℝ] F) → F →L[ℝ] V), IsOpen U ∧ (∀ A : V →L[ℝ] F, Injective A → A ∈ U) ∧ ContDiffOn ℝ ∞ 𝓛 U ∧ ∀ A ∈ U, ∀ v, 𝓛 A (A v) = v := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) := (LinearEquiv.ofFinrankEq V _ finrank_euclideanSpace_fin.symm).toContinuousLinearEquiv
  obtain ⟨U, 𝓛, h1, h2, h3, h4⟩ := SFT.Fredholm.exists_leftInv (EuclideanSpace ℝ (Fin (finrank ℝ V))) F
  have hc : ContDiff ℝ ∞ fun A : V →L[ℝ] F => A ∘L (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ V)) →L[ℝ] V) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V))) V F).flip (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ V)) →L[ℝ] V)).contDiff
  refine ⟨(fun A : V →L[ℝ] F => A ∘L (e.symm : _ →L[ℝ] V)) ⁻¹' U, fun A => (e.symm : _ →L[ℝ] V) ∘L 𝓛 (A ∘L (e.symm : _ →L[ℝ] V)), h1.preimage hc.continuous,
    fun A hA => h2 _ (hA.comp e.symm.injective), contDiffOn_const.clm_comp (h3.comp hc.contDiffOn fun A hA => hA), fun A hA v => ?_⟩
  have := h4 _ hA (e v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this ⊢
  rw [this, ContinuousLinearEquiv.symm_apply_apply]

/-- A smooth left inverse of the injective maps `V → F`. -/
def lft (V F : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    (V →L[ℝ] F) → F →L[ℝ] V := (exists_left V F).choose_spec.choose

lemma lft_spec (V F : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ U : Set (V →L[ℝ] F), IsOpen U ∧ (∀ A : V →L[ℝ] F, Injective A → A ∈ U) ∧ ContDiffOn ℝ ∞ (lft V F) U ∧ ∀ A ∈ U, ∀ v, lft V F A (A v) = v :=
  ⟨_, (exists_left V F).choose_spec.choose_spec⟩

lemma lft_apply {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : V →L[ℝ] F} (hA : Injective A) (v : V) : lft V F A (A v) = v := by
  obtain ⟨U, -, h1, -, h2⟩ := lft_spec V F; exact h2 A (h1 A hA) v

lemma contDiffAt_lft {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : V →L[ℝ] F} (hA : Injective A) : ContDiffAt ℝ ∞ (lft V F) A ∧ ∀ᶠ B : V →L[ℝ] F in 𝓝 A, Injective B := by
  obtain ⟨U, h0, h1, h2, h3⟩ := lft_spec V F
  exact ⟨h2.contDiffAt (h0.mem_nhds (h1 A hA)), by
    filter_upwards [h0.mem_nhds (h1 A hA)] with B hB v w hvw
    rw [← h3 B hB v, ← h3 B hB w, hvw]⟩

/-! ## 3. A generic section -/

section Extend

variable {K : S → F →L[ℝ] F} {Ω : Set S} {n k : ℕ}

/-- The projection `-K²` onto the bundle. -/
def prj (K : S → F →L[ℝ] F) (y : S) : F →L[ℝ] F := -(K y ∘L K y)

lemma prj_apply (y : S) (v : F) : prj K y v = -K y (K y v) := rfl

lemma IsCx.K_prj (h : IsCx K Ω) {y : S} (hy : y ∈ Ω) (v : F) : K y (prj K y v) = K y v := by rw [prj_apply, map_neg, h.cube y hy, neg_neg]

lemma IsCx.prj_K (h : IsCx K Ω) {y : S} (hy : y ∈ Ω) (v : F) : prj K y (K y v) = K y v := by rw [prj_apply, h.cube y hy, neg_neg]

lemma IsCx.prj_prj (h : IsCx K Ω) {y : S} (hy : y ∈ Ω) (v : F) : prj K y (prj K y v) = prj K y v := by rw [prj_apply y (prj K y v), h.K_prj hy, prj_apply]

lemma IsCx.smooth_prj (h : IsCx K Ω) {y : S} (hy : y ∈ Ω) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ (prj K) y := ((h.smooth y hy).clm_comp (h.smooth y hy)).neg

lemma IsFr.prj {G : S → F₀ →L[ℝ] F} (h : IsFr K Ω G) {y : S} (hy : y ∈ Ω) (v : F₀) : prj K y (G y v) = G y v := by
  rw [prj_apply, h.cplx y hy, h.cplx y hy, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg]

/-- `dim ker P = dim F - 2n`. -/
lemma IsCx.finrank_ker (h : IsCx K Ω) {y : S} (hy : y ∈ Ω) (hr : finrank ℝ (LinearMap.range (K y : F →ₗ[ℝ] F)) = 2 * n) :
    finrank ℝ (LinearMap.ker (Global.prj K y : F →ₗ[ℝ] F)) + 2 * n = finrank ℝ F := by
  have e : LinearMap.ker (Global.prj K y : F →ₗ[ℝ] F) = LinearMap.ker (K y : F →ₗ[ℝ] F) := by
    ext v
    change Global.prj K y v = 0 ↔ K y v = 0
    exact ⟨fun h1 => by rw [← h.K_prj hy, h1, map_zero], fun h1 => by rw [prj_apply, h1, map_zero, neg_zero]⟩
  rw [e, ← hr, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

variable {G : S → (Fin k → ℂ) →L[ℝ] F}

/-- **The vectors `v` with `P_y v` in the subbundle**, near a point, as the images of injective maps of a fixed space. -/
theorem exists_param (h : IsCx K Ω) (hr : ∀ y ∈ Ω, finrank ℝ (LinearMap.range (K y : F →ₗ[ℝ] F)) = 2 * n) (hG : IsFr K Ω G) {y₀ : S} (hy₀ : y₀ ∈ Ω) :
    ∃ (U : Set S) (M : S → ((Fin k → ℂ) × LinearMap.ker (prj K y₀ : F →ₗ[ℝ] F)) →L[ℝ] F), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ Ω ∧ (∀ y ∈ U, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ((Fin k → ℂ) × LinearMap.ker (prj K y₀ : F →ₗ[ℝ] F)) →L[ℝ] F) ∞ M y) ∧
      (∀ y ∈ U, Injective (M y)) ∧ ∀ y ∈ U, ∀ v, prj K y v ∈ range (G y) ↔ v ∈ range (M y) := by
  let R := LinearMap.ker (prj K y₀ : F →ₗ[ℝ] F)
  let M : S → ((Fin k → ℂ) × R) →L[ℝ] F := fun y => G y ∘L ContinuousLinearMap.fst ℝ _ _ + (ContinuousLinearMap.id ℝ F - prj K y) ∘L (R.subtypeL ∘L ContinuousLinearMap.snd ℝ _ _)
  have hM : ∀ y c (w : R), M y (c, w) = G y c + ((w : F) - prj K y w) := fun y c w => rfl
  have hs : ∀ y ∈ Ω, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ((Fin k → ℂ) × R) →L[ℝ] F) ∞ M y := fun y hy =>
    ((hG.smooth y hy).clm_comp contMDiffAt_const).add ((contMDiffAt_const.sub (h.smooth_prj hy)).clm_comp contMDiffAt_const)
  have hi : Injective (M y₀) := (injective_iff_map_eq_zero _).2 fun ⟨c, w⟩ hq => by
    have hw : prj K y₀ w = 0 := w.2
    rw [hM, hw, sub_zero] at hq
    have h1 := congrArg (prj K y₀) hq
    rw [map_add, hG.prj hy₀, hw, add_zero, map_zero] at h1
    rw [h1, zero_add] at hq
    exact Prod.ext (hG.inj y₀ hy₀ (h1.trans (map_zero _).symm)) (Subtype.ext hq)
  obtain ⟨U, hU, hUo, hy⟩ := _root_.eventually_nhds_iff.1 ((h.isOpen.eventually_mem hy₀).and ((hs y₀ hy₀).continuousAt.eventually (contDiffAt_lft hi).2))
  refine ⟨U, M, hUo, hy, fun y hy => (hU y hy).1, fun y hy => hs y (hU y hy).1, fun y hy => (hU y hy).2, fun y hy v => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc⟩
    have hyΩ := (hU y hy).1
    -- `1 - P_y : ker P_{y₀} → ker P_y` is onto
    let R' := LinearMap.ker (prj K y : F →ₗ[ℝ] F)
    let q : R →ₗ[ℝ] R' := LinearMap.codRestrict R' ((LinearMap.id - (prj K y : F →ₗ[ℝ] F)) ∘ₗ R.subtype) fun w => by
      change prj K y ((w : F) - prj K y w) = 0
      rw [map_sub, h.prj_prj hyΩ, sub_self]
    have hqi : Injective q := (injective_iff_map_eq_zero _).2 fun w hw => by
      have h1 : (w : F) - prj K y w = 0 := congrArg Subtype.val hw
      have h2 : M y (0, w) = 0 := by rw [hM, map_zero, h1, add_zero]
      exact congrArg Prod.snd ((hU y hy).2 (h2.trans (map_zero _).symm))
    have hdim : finrank ℝ R = finrank ℝ R' := by
      have h1 := h.finrank_ker hy₀ (hr y₀ hy₀); have h2 := h.finrank_ker hyΩ (hr y hyΩ)
      exact Nat.add_right_cancel (h1.trans h2.symm)
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hqi ⟨v - prj K y v, by
      change prj K y (v - prj K y v) = 0
      rw [map_sub, h.prj_prj hyΩ, sub_self]⟩
    refine ⟨(c, w), ?_⟩
    have h1 : (w : F) - prj K y w = v - prj K y v := congrArg Subtype.val hw
    rw [hM, h1, hc]; abel
  · rintro ⟨⟨c, w⟩, rfl⟩
    refine ⟨c, ?_⟩
    rw [hM, map_add, hG.prj (hU y hy).1, map_sub, h.prj_prj (hU y hy).1, sub_self, add_zero]

/-- **One more section.** A frame of a subbundle of rank `k < n` is extended by `P v` for almost every constant `v`, off a closed set of isolated points. -/
theorem exists_extend [SecondCountableTopology S] (h : IsCx K Ω) (hr : ∀ y ∈ Ω, finrank ℝ (LinearMap.range (K y : F →ₗ[ℝ] F)) = 2 * n) (hk : k < n) (hG : IsFr K Ω G) :
    ∃ Z : Set S, Z.Countable ∧ IsOpen (Ω \ Z) ∧ ∃ G' : S → (Fin (k + 1) → ℂ) →L[ℝ] F, IsFr K (Ω \ Z) G' := by
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let μ : Measure F := Measure.addHaar
  have loc : ∀ y₀ : S, ∃ (U : Set S) (N : Set F), IsOpen U ∧ (y₀ ∈ Ω → y₀ ∈ U) ∧ μ N = 0 ∧ ∀ v ∉ N, ∀ y ∈ U, ∀ᶠ z in 𝓝[≠] y, prj K z v ∉ range (G z) := fun y₀ => by
    by_cases hy₀ : y₀ ∈ Ω
    swap
    · exact ⟨∅, ∅, isOpen_empty, fun h => absurd h hy₀, measure_empty, fun _ _ _ hy => absurd hy (notMem_empty _)⟩
    obtain ⟨U, M, hU, hyU, hUΩ, hM, hi, hv⟩ := exists_param h hr hG hy₀
    let ψ := extChartAt 𝓘(ℝ, E2) y₀
    have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' U) := (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage (isOpen_extChartAt_target y₀) hU
    have hMs : ContDiffOn ℝ ∞ (fun w => M (ψ.symm w)) (ψ.target ∩ ψ.symm ⁻¹' U) := fun w hw =>
      (contMDiffAt_iff_contDiffAt.1 ((hM _ hw.2).comp w ((contMDiffOn_extChartAt_symm y₀).contMDiffAt ((isOpen_extChartAt_target y₀).mem_nhds hw.1)))).contDiffWithinAt
    have hd : finrank ℝ ((Fin k → ℂ) × LinearMap.ker (prj K y₀ : F →ₗ[ℝ] F)) + 2 ≤ finrank ℝ F := by
      have h1 := h.finrank_ker hy₀ (hr y₀ hy₀)
      have h2 : finrank ℝ (Fin k → ℂ) = 2 * k := by rw [finrank_real_of_complex, finrank_fin_fun]
      rw [finrank_prod, h2]; omega
    obtain ⟨N, hN, hsol⟩ := sard_flat μ hO hMs hd
    refine ⟨U ∩ ψ.source, N, hU.inter (isOpen_extChartAt_source y₀), fun _ => ⟨hyU, mem_extChartAt_source y₀⟩, hN, fun v hvN y hy => ?_⟩
    have hML : ∀ y ∈ U, ∀ h, lft _ F (M y) (M y h) = h := fun y hy h => lft_apply (hi y hy) h
    have hcM : ContinuousAt M y := (hM y hy.1).continuousAt
    have hcL : ContinuousAt (fun z => lft _ F (M z) v) y := by
      have h1 : ContinuousAt (fun z => lft _ F (M z)) y := (contDiffAt_lft (hi y hy.1)).1.continuousAt.comp hcM
      exact h1.clm_apply continuousAt_const
    have hyn : ∀ᶠ z in 𝓝 y, z ∈ U ∩ ψ.source := (hU.inter (isOpen_extChartAt_source y₀)).mem_nhds hy
    by_cases hyv : v ∈ range (M y)
    · obtain ⟨c, hc⟩ := hyv
      have hy' : ψ.symm (ψ y) = y := ψ.left_inv hy.2
      have h1 := hsol v hvN (ψ y) ⟨ψ.map_source hy.2, by change ψ.symm (ψ y) ∈ U; rw [hy']; exact hy.1⟩ c (by rw [hy']; exact hc)
      have h2 : Tendsto (fun z => (ψ z, lft _ F (M z) v)) (𝓝 y) (𝓝 (ψ y, c)) := by
        have h3 : lft _ F (M y) v = c := by rw [← hc, hML y hy.1]
        rw [← h3]
        exact ((continuousAt_extChartAt' (I := 𝓘(ℝ, E2)) hy.2).prodMk hcL)
      filter_upwards [nhdsWithin_le_nhds (h2.eventually h1), nhdsWithin_le_nhds hyn, self_mem_nhdsWithin] with z hz hzU hzy hzv
      obtain ⟨c', hc'⟩ := (hv z hzU.1 v).1 hzv
      refine hzy (ψ.injOn hzU.2 hy.2 (hz ?_))
      change M (ψ.symm (ψ z)) (lft _ F (M z) v) = v
      rw [ψ.left_inv hzU.2, ← hc', hML z hzU.1]
    · have h1 : M y (lft _ F (M y) v) - v ≠ 0 := fun h0 => hyv ⟨_, sub_eq_zero.1 h0⟩
      have h2 : ContinuousAt (fun z => M z (lft _ F (M z) v) - v) y := (hcM.clm_apply hcL).sub continuousAt_const
      filter_upwards [nhdsWithin_le_nhds (h2.eventually_ne h1), nhdsWithin_le_nhds hyn] with z hz hzU hzv
      obtain ⟨c', hc'⟩ := (hv z hzU.1 v).1 hzv
      exact hz (by rw [← hc', hML z hzU.1, sub_self])
  choose U N hU hyU hN hloc using loc
  obtain ⟨t, ht, hct⟩ : ∃ t : Set S, t.Countable ∧ Ω ⊆ ⋃ y ∈ t, U y := by
    obtain ⟨t, -, ht, hc⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := Ω) (f := U) fun y hy => mem_nhdsWithin_of_mem_nhds ((hU y).mem_nhds (hyU y hy))
    exact ⟨t, ht, hc⟩
  have hnull : μ (⋃ y ∈ t, N y) = 0 := (measure_biUnion_null_iff ht).2 fun y _ => hN y
  obtain ⟨v, hv⟩ : ∃ v, v ∉ ⋃ y ∈ t, N y := by
    by_contra hcon
    push Not at hcon
    rw [eq_univ_of_forall hcon] at hnull
    exact (NeZero.ne (μ univ)) hnull
  let Z : Set S := {y | y ∈ Ω ∧ prj K y v ∈ range (G y)}
  have hZ : ∀ y ∈ Ω, ∀ᶠ z in 𝓝[≠] y, z ∉ Z := fun y hy => by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hct hy)
    exact (hloc i v (fun hvi => hv (mem_iUnion₂.2 ⟨i, hi, hvi⟩)) y hyi).mono fun z hz hzZ => hz hzZ.2
  have hopen : IsOpen (Ω \ Z) := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [h.isOpen.mem_nhds hy.1, eventually_nhdsWithin_iff.1 (hZ y hy.1)] with z hz hz'
    refine ⟨hz, ?_⟩
    by_cases hzy : z = y
    · rw [hzy]; exact hy.2
    · exact hz' hzy
  refine ⟨Z, ?_, hopen, fun y => G y ∘L ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℂ) i.succ) +
    (ContinuousLinearMap.smulRightL ℝ (Fin (k + 1) → ℂ) F (Complex.reCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℂ) 0) (prj K y v) +
      ContinuousLinearMap.smulRightL ℝ (Fin (k + 1) → ℂ) F (Complex.imCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℂ) 0) (K y v)), ?_⟩
  · have hdisc : DiscreteTopology Z := discreteTopology_subtype_iff.2 fun y hy => by
      rw [← disjoint_iff, disjoint_principal_right]; exact hZ y hy.1
    exact (HereditarilyLindelofSpace.isLindelof Z).countable hdisc
  · refine ⟨hopen, fun y hy => ?_, fun y hy c => ?_, fun y hy => ?_⟩
    · have hyΩ := hy.1
      have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => prj K y v) y := (h.smooth_prj hyΩ).clm_apply contMDiffAt_const
      have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => K y v) y := (h.smooth y hyΩ).clm_apply contMDiffAt_const
      exact ((hG.smooth y hyΩ).clm_comp contMDiffAt_const).add ((contMDiffAt_const.clm_apply h1).add (contMDiffAt_const.clm_apply h2))
    · change K y (G y (fun i => c i.succ) + ((c 0).re • prj K y v + (c 0).im • K y v)) = G y (fun i => Complex.I • c i.succ) + ((Complex.I • c 0).re • prj K y v + (Complex.I • c 0).im • K y v)
      rw [map_add, map_add, map_smul, map_smul, hG.cplx y hy.1, h.K_prj hy.1]
      have e1 : K y (K y v) = -prj K y v := by rw [prj_apply, neg_neg]
      have e2 : (Complex.I • c 0).re = -(c 0).im := by simp
      have e3 : (Complex.I • c 0).im = (c 0).re := by simp
      rw [e1, e2, e3, smul_neg, neg_smul, add_comm ((c 0).re • K y v)]
      rfl
    · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
      have hc' : G y (fun i => c i.succ) + ((c 0).re • prj K y v + (c 0).im • K y v) = 0 := hc
      have hI : K y v = K y (prj K y v) := (h.K_prj hy.1 v).symm
      have h0 : c 0 = 0 := by
        by_contra h0
        refine hy.2 ⟨hy.1, ?_⟩
        -- apply `c₀⁻¹`
        let q : F → F := fun u => (c 0)⁻¹.re • u + (c 0)⁻¹.im • K y u
        have h1 : (c 0).re * (c 0)⁻¹.re - (c 0).im * (c 0)⁻¹.im = 1 := by rw [← Complex.mul_re, mul_inv_cancel₀ h0, Complex.one_re]
        have h2 : (c 0).re * (c 0)⁻¹.im + (c 0).im * (c 0)⁻¹.re = 0 := by rw [← Complex.mul_im, mul_inv_cancel₀ h0, Complex.one_im]
        have h3 : prj K y v = -((c 0)⁻¹.re • G y (fun i => c i.succ) + (c 0)⁻¹.im • K y (G y (fun i => c i.succ))) := by
          rw [eq_neg_of_add_eq_zero_left hc', map_neg, map_add, map_smul, map_smul, h.K_prj hy.1, show K y (K y v) = -prj K y v by rw [prj_apply, neg_neg]]
          have : prj K y v = ((c 0).re * (c 0)⁻¹.re - (c 0).im * (c 0)⁻¹.im) • prj K y v + ((c 0).re * (c 0)⁻¹.im + (c 0).im * (c 0)⁻¹.re) • K y v := by
            rw [h1, h2, one_smul, zero_smul, add_zero]
          conv_lhs => rw [this]
          module
        rw [h3, hG.cplx y hy.1, ← map_smul, ← map_smul, ← map_add, ← map_neg]
        exact ⟨_, rfl⟩
      rw [h0, Complex.zero_re, Complex.zero_im, zero_smul, zero_smul, add_zero, add_zero] at hc'
      have h1 := hG.inj y hy.1 (hc'.trans (map_zero _).symm)
      funext i
      refine Fin.cases h0 (fun j => ?_) i
      exact congrFun h1 j

/-- **A frame of the bundle off a countable closed set.** -/
theorem exists_generic_frame [SecondCountableTopology S] (h : IsCx K Ω) (hr : ∀ y ∈ Ω, finrank ℝ (LinearMap.range (K y : F →ₗ[ℝ] F)) = 2 * finrank ℂ F₀) :
    ∃ Z : Set S, Z.Countable ∧ ∃ G : S → F₀ →L[ℝ] F, IsFr K (Ω \ Z) G := by
  have key : ∀ k ≤ finrank ℂ F₀, ∃ Z : Set S, Z.Countable ∧ ∃ G : S → (Fin k → ℂ) →L[ℝ] F, IsFr K (Ω \ Z) G := fun k => by
    induction k with
    | zero => exact fun _ => ⟨∅, countable_empty, fun _ => 0, by rw [sdiff_empty]; exact h.isOpen, fun y _ => contMDiffAt_const, fun y _ v => by simp, fun y _ v w _ => Subsingleton.elim _ _⟩
    | succ k ih =>
      intro hk
      obtain ⟨Z, hZ, G, hG⟩ := ih (by omega)
      obtain ⟨Z', hZ', -, G', hG'⟩ := exists_extend (h.mono hG.isOpen sdiff_subset) (fun y hy => hr y hy.1) (by omega) hG
      exact ⟨Z ∪ Z', hZ.union hZ', G', by rw [show Ω \ (Z ∪ Z') = (Ω \ Z) \ Z' from by ext y; simp only [Set.mem_sdiff, mem_union, not_or, and_assoc]]; exact hG'⟩
  obtain ⟨Z, hZ, G, hG⟩ := key _ le_rfl
  let e : F₀ ≃L[ℂ] (Fin (finrank ℂ F₀) → ℂ) := (LinearEquiv.ofFinrankEq F₀ _ (finrank_fin_fun ℂ).symm).toContinuousLinearEquiv
  let e' : F₀ →L[ℝ] (Fin (finrank ℂ F₀) → ℂ) := (e : F₀ →L[ℂ] _).restrictScalars ℝ
  refine ⟨Z, hZ, fun y => G y ∘L e', hG.isOpen, fun y hy => (hG.smooth y hy).clm_comp contMDiffAt_const, fun y hy v => ?_, fun y hy => (hG.inj y hy).comp e.injective⟩
  change K y (G y (e v)) = G y (e (Complex.I • v))
  rw [hG.cplx y hy, map_smul e]

end Extend

end SFT.Global

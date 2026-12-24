import SFT.Orbit.CircleManifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The circle `ℝ/ℤ` as a smooth manifold, and local diffeomorphisms

Preparation for Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.1.2: the
manifold `S_γ` of standard maps is built from lines and from circles `S¹ = ℝ/ℤ`.

* `S¹ = ℝ/ℤ` has the smooth structure of `SFT.Orbit.CircleManifold`; the projection `ℝ → S¹` is a local
  diffeomorphism (`isLocalDiffeomorph_coeCircle`), and `S¹` is a Lie group.
* Local diffeomorphisms: composition, products, and the two descent statements along a surjective
  local diffeomorphism `p`: `f` is smooth if `f ∘ p` is (`contMDiff_of_comp`), and `f` is a local
  diffeomorphism if `f ∘ p` is (`isLocalDiffeomorph_of_comp`).
* `Transport`: the smooth structure on a set `X` for which a given bijection `X ≃ M` onto a
  manifold is a diffeomorphism.
-/

set_option autoImplicit false

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SFT

/-! ## 1. Local diffeomorphisms -/

section LocalDiffeo

variable {E₁ E₂ E₃ E₄ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  {H₁ H₂ H₃ H₄ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  [TopologicalSpace H₄]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂} {I₃ : ModelWithCorners ℝ E₃ H₃}
  {I₄ : ModelWithCorners ℝ E₄ H₄}
  {M₁ M₂ M₃ M₄ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [TopologicalSpace M₄] [ChartedSpace H₄ M₄] {n : ℕ∞ω}

/-- The composition of two local diffeomorphisms is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp {g : M₂ → M₃} {f : M₁ → M₂} (hg : IsLocalDiffeomorph I₂ I₃ n g)
    (hf : IsLocalDiffeomorph I₁ I₂ n f) : IsLocalDiffeomorph I₁ I₃ n (g ∘ f) := fun x =>
  (hf x).comp I₃ M₃ (hg (f x))

/-- The product of two local diffeomorphisms is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap {f : M₁ → M₂} {g : M₃ → M₄} (hf : IsLocalDiffeomorph I₁ I₂ n f)
    (hg : IsLocalDiffeomorph I₃ I₄ n g) :
    IsLocalDiffeomorph (I₁.prod I₃) (I₂.prod I₄) n (Prod.map f g) := by
  rintro ⟨x, y⟩
  obtain ⟨Φ, hx, hΦ⟩ := hf x
  obtain ⟨Ψ, hy, hΨ⟩ := hg y
  refine ⟨⟨Φ.toPartialEquiv.prod Ψ.toPartialEquiv, Φ.open_source.prod Ψ.open_source,
    Φ.open_target.prod Ψ.open_target, Φ.contMDiffOn_toFun.prodMap Ψ.contMDiffOn_toFun,
    Φ.contMDiffOn_invFun.prodMap Ψ.contMDiffOn_invFun⟩, ⟨hx, hy⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  exact Prod.ext (hΦ ha) (hΨ hb)

/-- Smoothness descends along a surjective local diffeomorphism. -/
theorem contMDiff_of_comp {p : M₁ → M₂} (hp : IsLocalDiffeomorph I₁ I₂ n p) (hs : Surjective p)
    {f : M₂ → M₃} (h : ContMDiff I₁ I₃ n (f ∘ p)) : ContMDiff I₂ I₃ n f := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  have h1 := (hp x).localInverse_contMDiffAt
  have h2 : (hp x).localInverse (p x) = x :=
    (hp x).localInverse_left_inv ((hp x).localInverse_mem_target)
  have h3 : ContMDiffAt I₂ I₃ n ((f ∘ p) ∘ (hp x).localInverse) (p x) :=
    ContMDiffAt.comp (p x) (by rw [h2]; exact h x) h1
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [(hp x).localInverse_eventuallyEq_right] with z hz
  exact (congrArg f hz).symm

/-- `f` is smooth if and only if `f ∘ p` is, for a surjective local diffeomorphism `p`. -/
theorem contMDiff_iff_comp {p : M₁ → M₂} (hp : IsLocalDiffeomorph I₁ I₂ n p) (hs : Surjective p)
    {f : M₂ → M₃} : ContMDiff I₂ I₃ n f ↔ ContMDiff I₁ I₃ n (f ∘ p) :=
  ⟨fun h => h.comp hp.contMDiff, contMDiff_of_comp hp hs⟩

/-- A map `f` is a local diffeomorphism if `f ∘ p` is, for a surjective local diffeomorphism
`p`. -/
theorem isLocalDiffeomorph_of_comp {p : M₁ → M₂} (hp : IsLocalDiffeomorph I₁ I₂ n p)
    (hs : Surjective p) {f : M₂ → M₃} (h : IsLocalDiffeomorph I₁ I₃ n (f ∘ p)) :
    IsLocalDiffeomorph I₂ I₃ n f := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  have h2 : (hp x).localInverse (p x) = x :=
    (hp x).localInverse_left_inv ((hp x).localInverse_mem_target)
  have h1 : IsLocalDiffeomorphAt I₂ I₃ n ((f ∘ p) ∘ (hp x).localInverse) (p x) :=
    (hp x).localInverse_isLocalDiffeomorphAt.comp I₃ M₃ (by rw [h2]; exact h x)
  obtain ⟨Φ, hΦ, hE⟩ := h1
  have hU := ((hp x).localInverse_open_source).inter Φ.open_source
  have hxU : p x ∈ (hp x).localInverse.source ∩ Φ.source :=
    ⟨(hp x).localInverse_mem_source, hΦ⟩
  let e := Φ.toOpenPartialHomeomorph.restrOpen _ (hp x).localInverse_open_source
  refine ⟨⟨e.toPartialEquiv, e.open_source, e.open_target,
    Φ.contMDiffOn_toFun.mono inter_subset_left,
    Φ.contMDiffOn_invFun.mono inter_subset_left⟩, ⟨hΦ, hxU.1⟩, ?_⟩
  rintro z ⟨hz1, hz2⟩
  have := hE hz1
  exact (congrArg f ((hp x).localInverse_right_inv hz2)).symm.trans this

end LocalDiffeo

/-! ## 2. Transport of a smooth structure along a bijection -/

namespace Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : Type*} [TopologicalSpace X] {n : ℕ∞ω}

/-- The charts of `M`, read on `X` through a homeomorphism `X ≃ₜ M`. -/
@[reducible]
def chartedSpace (e : X ≃ₜ M) : ChartedSpace H X where
  atlas := (fun c => e.toOpenPartialHomeomorph.trans c) '' atlas H M
  chartAt x := e.toOpenPartialHomeomorph.trans (chartAt H (e x))
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨_, chart_mem_atlas H (e x), rfl⟩

theorem isManifold (e : X ≃ₜ M) [IsManifold I n M] :
    @IsManifold ℝ _ E _ _ H _ I n X _ (chartedSpace e) := by
  let _ := chartedSpace (H := H) e
  refine isManifold_of_contDiffOn I n X ?_
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  have h := (HasGroupoid.compatible (G := contDiffGroupoid n I) hc hc').1
  refine (h.congr ?_).mono ?_
  · intro y hy
    simp
  · intro y hy
    simpa using hy

/-- **`e` is a diffeomorphism for the transported structure.** -/
def diffeo (e : X ≃ₜ M) [IsManifold I n M] :
    @Diffeomorph ℝ _ E _ _ E _ _ H _ H _ I I X _ (chartedSpace e) M _ _ n := by
  letI := chartedSpace (H := H) e
  haveI : IsManifold I n X := isManifold e
  have hc : ∀ x x' : X, chartAt H x x' = chartAt H (e x) (e x') := fun x x' => rfl
  have hs : ∀ x x' : X, x' ∈ (chartAt H x).source ↔ e x' ∈ (chartAt H (e x)).source := by
    intro x x'
    change x' ∈ (e.toOpenPartialHomeomorph.trans (chartAt H (e x))).source ↔ _
    simp
  exact
  { toEquiv := e.toEquiv
    contMDiff_toFun := by
      intro x
      have h1 : ContMDiffOn I I n (chartAt H x) (chartAt H x).source := contMDiffOn_chart
      have h2 : ContMDiffOn I I n (chartAt H (e x)).symm (chartAt H (e x)).target :=
        contMDiffOn_chart_symm
      have h3 := h2.comp h1 (fun x' hx' => by
        change chartAt H x x' ∈ (chartAt H (e x)).target
        rw [hc]; exact (chartAt H (e x)).map_source ((hs x x').1 hx'))
      refine (h3.congr fun x' hx' => ?_).contMDiffAt
        ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
      exact ((chartAt H (e x)).left_inv ((hs x x').1 hx')).symm
    contMDiff_invFun := by
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      have h1 : ContMDiffOn I I n (chartAt H (e x)) (chartAt H (e x)).source := contMDiffOn_chart
      have h2 : ContMDiffOn I I n (chartAt H x).symm (chartAt H x).target :=
        contMDiffOn_chart_symm
      have hy' : ∀ y ∈ (chartAt H (e x)).source, e.symm y ∈ (chartAt H x).source :=
        fun y hy => (hs x _).2 (by rwa [e.apply_symm_apply])
      have hc' : ∀ y, chartAt H (e x) y = chartAt H x (e.symm y) := fun y => by
        rw [hc, e.apply_symm_apply]
      have h3 := h2.comp h1 (fun y hy => by
        change chartAt H (e x) y ∈ (chartAt H x).target
        rw [hc']; exact (chartAt H x).map_source (hy' y hy))
      refine (h3.congr fun y hy => ?_).contMDiffAt
        ((chartAt H (e x)).open_source.mem_nhds (mem_chart_source H (e x)))
      change e.symm y = (chartAt H x).symm (chartAt H (e x) y)
      rw [hc', (chartAt H x).left_inv (hy' y hy)] }

end Transport

/-! ## 3. The circle -/

lemma coeCircle_surj : Surjective ((↑) : ℝ → UnitAddCircle) :=
  QuotientAddGroup.mk_surjective

/-- **The projection `ℝ → ℝ/ℤ` is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_coeCircle :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ((↑) : ℝ → UnitAddCircle) := by
  intro x
  obtain ⟨Φ, hx, hΦ⟩ := isLocalHomeomorph_coeCircle x
  refine ⟨⟨Φ.toPartialEquiv, Φ.open_source, Φ.open_target, ?_, ?_⟩, hx, fun y _ => congrFun hΦ y⟩
  · change ContMDiffOn _ _ _ Φ _
    rw [← hΦ]; exact contMDiff_coeCircle.contMDiffOn
  · intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    change ContMDiffAt _ _ _ Φ.symm y
    have h1 : ∀ z ∈ Φ.target, ((Φ.symm z : ℝ) : UnitAddCircle) = z := fun z hz =>
      (congrFun hΦ _).trans (Φ.right_inv hz)
    obtain ⟨n, hn⟩ := chart_coe_eventuallyEq (Φ.symm y)
    rw [h1 y hy] at hn
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (chartAt ℝ y) y :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℝ y)
    refine (h2.sub (contMDiffAt_const (c := (n : ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [(Φ.continuousAt_symm hy).eventually hn, Φ.open_target.mem_nhds hy] with z hz hzt
    rw [h1 z hzt] at hz
    change Φ.symm z = chartAt ℝ y z - n
    rw [hz]; ring

/-- **`S¹ = ℝ/ℤ` is a Lie group.** -/
instance instLieAddGroupCircle : LieAddGroup 𝓘(ℝ, ℝ) ∞ UnitAddCircle where
  contMDiff_add := fun _ => contMDiffAt_circle_add contMDiffAt_fst contMDiffAt_snd
  contMDiff_neg := fun _ => contMDiffAt_circle_neg contMDiffAt_id

end SFT

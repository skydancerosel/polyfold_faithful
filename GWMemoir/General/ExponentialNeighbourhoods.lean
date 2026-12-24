import GWMemoir.General.ExponentialData

/-!
# Close maps are small sections, for the exponential map of a closed manifold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (3)–(5), p. 65.

`Q` is a closed manifold, `L` a local addition on `Q` (the reading of `exp`), `g` a Riemannian
metric.

Main results.

* `ExpRadius L g`: a radius `ε` for which `{|v|_g < ε} ⊆ O` and `(π, ex)` is a diffeomorphism of
  `{|v|_g < ε}` onto a neighbourhood of the diagonal, with inverse `ExpRadius.log`.
  **`exists_expRadius`**: all sufficiently small `ε > 0` are such radii.
* `ExpRadius.mem_target_iff`: close pairs `(q, q')` are those with `q' = ex(q, v)` for a unique
  `|v|_g < ε`; `ExpRadius.contMDiffAt_log`: `v` depends smoothly on `(q, q')`.
* **`ExpRadius.hasBasis_nhds_sections`**: for compact `S`, the sets `{ex_u(η) : |η|_g < δ}` form a
  basis of neighbourhoods of `u` in `C(S, Q)`; `ExpRadius.eventually_existsUnique_section` gives the
  unique section `η`, and `ExpRadius.contMDiffAt_section` its smoothness.
* `ex_mem_submanifold_iff`, `submanifold_eq_image_ex` (Definition 3.6 (4)): `ψ_w⁻¹(P)`, for a linear
  subspace `P`, is totally geodesic near `w`, and is there the image of its tangent space at `w`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option autoImplicit false

open scoped Manifold ContDiff ENNReal
open Set Function Bundle Topology Filter Uniformity

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. `(π, ex)` is a local diffeomorphism along the zero section -/

/-- The fields of a local addition give `IsAdditionAt` at every point. -/
theorem isAdditionAt_ex (L : LocalAddition E Q) (q : Q) : IsAdditionAt L.ex q := by
  have hs : ∀ x ∈ L.O, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ L.ex x :=
    fun x hx => L.smooth.contMDiffAt (L.isOpen.mem_nhds hx)
  refine ⟨?_, Eventually.of_forall fun p => ⟨L.ex_zero p, ?_⟩⟩
  · filter_upwards [L.isOpen.mem_nhds (L.zero_mem q)] with x hx using hs x hx
  · have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun v : E => (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) Q)) := by
      have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) p
      have hp : p ∈ (chartAt E p).source := mem_chart_source E p
      have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E × E) ∞
          (fun v : E => (chartAt E p p, dchart (chartAt E p) p v)) :=
        contMDiff_iff_contDiff.2 (contDiff_const.prodMk (dchart (chartAt E p) p).contDiff)
      refine ((contMDiffOn_tangentChart_symm he).comp_contMDiff h1
        (fun v => ⟨(chartAt E p).map_source hp, mem_univ _⟩)).congr fun v => ?_
      exact ((tangentChart _ he).left_inv (x := ⟨p, v⟩) hp).symm
    have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => L.ex ⟨p, v⟩) 0 :=
      (ContMDiffAt.comp (g := L.ex) (0 : E) (hs _ (L.zero_mem p)) hv.contMDiffAt).mdifferentiableAt
        (by simp)
    have := hd.hasMFDerivAt
    rwa [L.deriv_zero p] at this

/-- Near `(q, 0)` the map `(π, ex)` is a diffeomorphism onto a neighbourhood of `(q, q)`. -/
theorem exists_pairMap_local (L : LocalAddition E Q) (q : Q) :
    ∃ Ψ : OpenPartialHomeomorph (TangentBundle 𝓘(ℝ, E) Q) (Q × Q),
      zeroAt q ∈ Ψ.source ∧ (∀ x ∈ Ψ.source, Ψ x = L.pairMap x) ∧
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞ Ψ.symm Ψ.target := by
  set e := chartAt E q
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := IsManifold.chart_mem_maximalAtlas q
  have hq : q ∈ e.source := mem_chart_source E q
  have hL := isAdditionAt_ex L q
  set T := tangentChart e he
  set G := readMap e L.ex
  have hT0 : T (zeroAt q) = (e q, 0) := tangentChart_zeroAt he q
  have hx0 : zeroAt q ∈ T.source := hq
  have hs0 : T.symm (e q, 0) = zeroAt q := by rw [← hT0]; exact T.left_inv hx0
  have hz0 : ((e q, 0) : E × E) ∈ T.target := by rw [← hT0]; exact T.map_source hx0
  let H : E × E → E × E := fun z => (z.1, G z)
  -- the good points
  have hexs : ∀ᶠ x in 𝓝 (zeroAt (E := E) q), L.ex x ∈ e.source :=
    hL.continuousAt.eventually_mem (by rw [hL.apply_zero]; exact e.open_source.mem_nhds hq)
  have hGev : ∀ᶠ z in 𝓝 ((e q, 0) : E × E), z ∈ T.target ∧ L.ex (T.symm z) ∈ e.source ∧
      ContDiffAt ℝ ∞ G z := by
    have hc : Tendsto T.symm (𝓝 (e q, 0)) (𝓝 (zeroAt q)) := by
      have := T.continuousAt_symm hz0
      rwa [ContinuousAt, hs0] at this
    filter_upwards [T.open_target.mem_nhds hz0, hc.eventually hexs, hc.eventually hL.1]
      with z hz h1 h2
    refine ⟨hz, h1, ?_⟩
    have := contDiffAt_readMap he (x := T.symm z) (T.map_target hz) h2 h1
    rwa [show tangentChart e he (T.symm z) = z from T.right_inv hz] at this
  have hG0 : ContDiffAt ℝ ∞ G (e q, 0) := hGev.self_of_nhds.2.2
  have hH0 : ContDiffAt ℝ ∞ H (e q, 0) := contDiffAt_fst.prodMk hG0
  set D := fderiv ℝ G (e q, 0)
  have hDb : ∀ b : E, D (0, b) = b := hL.fderiv_readMap he hq
  have hDs : ∀ a b : E, D (a, b) = D (a, 0) + b := fun a b => by
    rw [show ((a, b) : E × E) = (a, 0) + (0, b) by simp, map_add, hDb]
  let A : (E × E) ≃L[ℝ] (E × E) :=
    ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ E E).prod D)
      ((ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.snd ℝ E E -
        D.comp ((ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.fst ℝ E E))))
      (fun z => by
        obtain ⟨a, b⟩ := z
        simp [hDs a b])
      (fun z => by
        obtain ⟨a, c⟩ := z
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          sub_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
        rw [hDs a]
        simp)
  have hHA : HasFDerivAt H (A : E × E →L[ℝ] E × E) (e q, 0) :=
    hasFDerivAt_fst.prodMk (hG0.differentiableAt (by simp)).hasFDerivAt
  let H₀ := hH0.toOpenPartialHomeomorph H hHA (by simp)
  have hinv : ∀ᶠ z in 𝓝 ((e q, 0) : E × E), ∃ B : (E × E) ≃L[ℝ] (E × E),
      HasFDerivAt H (B : E × E →L[ℝ] E × E) z := by
    have hc : ContinuousAt (fderiv ℝ H) (e q, 0) :=
      (hH0.fderiv_right (m := 0) (by simp)).continuousAt
    have h1 := hc.eventually_mem (s := range ((↑) : ((E × E) ≃L[ℝ] (E × E)) → _)) (by
      rw [hHA.fderiv]; exact ContinuousLinearEquiv.nhds A)
    filter_upwards [h1, hGev] with z hz hz'
    obtain ⟨B, hB⟩ := hz
    refine ⟨B, ?_⟩
    rw [hB]
    exact ((contDiffAt_fst.prodMk hz'.2.2 : ContDiffAt ℝ ∞ H z).differentiableAt
      (by simp)).hasFDerivAt
  obtain ⟨V, hVs, hVo, hVz⟩ := eventually_nhds_iff.1 (hGev.and hinv)
  let H₁ := H₀.restrOpen V hVo
  have hz1 : ((e q, 0) : E × E) ∈ H₁.source :=
    ⟨hH0.mem_toOpenPartialHomeomorph_source hHA (by simp), hVz⟩
  have hGT : ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ e.source → G (T x) = e (L.ex x) :=
    fun x hx => readMap_tangentChart he L.ex hx
  let P := (e.prod e).symm
  let Ψ := (T.trans H₁).trans P
  have hΨs : ∀ x, x ∈ Ψ.source → x ∈ T.source ∧ T x ∈ H₁.source := fun x hx => hx.1
  have hΨ : ∀ x ∈ Ψ.source, Ψ x = L.pairMap x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hΨs x hx
    have h3 : L.ex (T.symm (T x)) ∈ e.source := (hVs _ h2.2).1.2.1
    rw [T.left_inv h1] at h3
    change (e.symm (e x.proj), e.symm (G (T x))) = (x.proj, L.ex x)
    rw [hGT x h1, e.left_inv h1, e.left_inv h3]
  refine ⟨Ψ, ⟨⟨hx0, ?_⟩, ?_⟩, hΨ, ?_⟩
  · change T (zeroAt q) ∈ H₁.source
    rw [hT0]; exact hz1
  · change H₁ (T (zeroAt q)) ∈ e.target ×ˢ e.target
    have : H₁ (T (zeroAt q)) = (e q, e (L.ex (zeroAt q))) := by
      change ((T (zeroAt q)).1, G (T (zeroAt q))) = _
      rw [hGT _ hx0, hT0]
    rw [this, hL.apply_zero]
    exact ⟨e.map_source hq, e.map_source hq⟩
  · intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hy1 : y ∈ e.source ×ˢ e.source := hy.1
    have hy2 : (e y.1, e y.2) ∈ H₁.target := hy.2.1
    have hy3 : H₁.symm (e y.1, e y.2) ∈ T.target := hy.2.2
    have h1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) ∞
        (fun y : Q × Q => (e y.1, e y.2)) y :=
      ((contMDiffAt_of_mem_maximalAtlas he hy1.1).comp y contMDiffAt_fst).prodMk_space
        ((contMDiffAt_of_mem_maximalAtlas he hy1.2).comp y contMDiffAt_snd)
    have h2 : ContDiffAt ℝ ∞ H₁.symm (e y.1, e y.2) := by
      have hz := H₁.map_target hy2
      obtain ⟨hz', B, hB⟩ := hVs _ hz.2
      exact H₁.contDiffAt_symm hy2 hB (contDiffAt_fst.prodMk hz'.2.2)
    have h3 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ T.symm (H₁.symm (e y.1, e y.2)) :=
      (contMDiffOn_tangentChart_symm he).contMDiffAt (T.open_target.mem_nhds hy3)
    exact ContMDiffAt.comp (g := T.symm) y h3
      (ContMDiffAt.comp (g := H₁.symm) y h2.contMDiffAt h1)

/-! ## 2. The uniform radius -/

/-- **A uniform radius for a local addition.** A number `ε > 0` such that all vectors with
`|v|_g < ε` lie in `O` and `(p, v) ↦ (p, ex(p, v))` is a diffeomorphism of `{|v|_g < ε}` onto a
neighbourhood of the diagonal of `Q × Q`. -/
structure ExpRadius (L : LocalAddition E Q) (g : RiemMetric E Q) where
  /-- the radius -/
  ε : ℝ
  pos : 0 < ε
  /-- `(π, ex)` on the disc bundle of radius `ε` -/
  pair : OpenPartialHomeomorph (TangentBundle 𝓘(ℝ, E) Q) (Q × Q)
  source_eq : pair.source = {x | metricNorm g x < ε}
  coe_eq : ∀ x, pair x = L.pairMap x
  subset : ∀ x, metricNorm g x < ε → x ∈ L.O
  contMDiffOn_symm : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞ pair.symm pair.target

/-- **Uniform radius on a closed manifold** (used in Memoir Definition 3.6 (5)): there is `ε₀ > 0`
such that every `ε ∈ (0, ε₀]` is a uniform radius. -/
theorem exists_expRadius [CompactSpace Q] [T2Space Q] (L : LocalAddition E Q)
    (g : RiemMetric E Q) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ ρ : ExpRadius L g, ρ.ε = ε := by
  classical
  obtain ⟨O', hO', hO'O, hO'0, hinj, -⟩ := L.exists_isOpen_injOn_pairMap (isCompact_univ (X := Q))
  choose Ψ hΨ0 hΨ hΨs using exists_pairMap_local L
  obtain ⟨ε₀, hε₀, h⟩ := exists_radius g (Ω := O' ∩ ⋃ q, (Ψ q).source) (fun q =>
    inter_mem (hO'.mem_nhds (hO'0 q (mem_univ q)))
      ((isOpen_iUnion fun q => (Ψ q).open_source).mem_nhds (mem_iUnion.2 ⟨q, hΨ0 q⟩)))
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  set B : Set (TangentBundle 𝓘(ℝ, E) Q) := {x | metricNorm g x < ε}
  have hB : IsOpen B := isOpen_lt (continuous_metricNorm g) continuous_const
  have hBO : ∀ x ∈ B, x ∈ O' ∩ ⋃ q, (Ψ q).source := fun x hx => h x (lt_of_lt_of_le hx hεε)
  have hBi : InjOn L.pairMap B := hinj.mono fun x hx => (hBO x hx).1
  let inv : Q × Q → TangentBundle 𝓘(ℝ, E) Q := fun y =>
    if h : ∃ x ∈ B, L.pairMap x = y then h.choose else zeroAt y.1
  have hinv : ∀ x ∈ B, inv (L.pairMap x) = x := by
    intro x hx
    have h : ∃ x' ∈ B, L.pairMap x' = L.pairMap x := ⟨x, hx, rfl⟩
    have h' : inv (L.pairMap x) = h.choose := dif_pos h
    rw [h']
    exact hBi h.choose_spec.1 hx h.choose_spec.2
  have hpt : ∀ x ∈ B, L.pairMap '' B ∈ 𝓝 (L.pairMap x) ∧
      ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞ inv (L.pairMap x) := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hBO x hx).2
    have hxt : L.pairMap x ∈ (Ψ q).target := by rw [← hΨ q x hq]; exact (Ψ q).map_source hq
    have hxs : (Ψ q).symm (L.pairMap x) = x := by rw [← hΨ q x hq]; exact (Ψ q).left_inv hq
    have hsm : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞ (Ψ q).symm (L.pairMap x) :=
      (hΨs q).contMDiffAt ((Ψ q).open_target.mem_nhds hxt)
    have hev : ∀ᶠ y in 𝓝 (L.pairMap x), y ∈ (Ψ q).target ∧ (Ψ q).symm y ∈ B :=
      Eventually.and ((Ψ q).open_target.mem_nhds hxt)
        (hsm.continuousAt.eventually_mem (by rw [hxs]; exact hB.mem_nhds hx))
    have hy : ∀ y, y ∈ (Ψ q).target → L.pairMap ((Ψ q).symm y) = y := fun y hy => by
      rw [← hΨ q _ ((Ψ q).map_target hy), (Ψ q).right_inv hy]
    refine ⟨?_, ?_⟩
    · filter_upwards [hev] with y hy'
      exact ⟨_, hy'.2, hy y hy'.1⟩
    · refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy'
      have := hinv _ hy'.2
      rwa [hy y hy'.1] at this
  have hsymm : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞ inv (L.pairMap '' B) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hpt x hx).2.contMDiffWithinAt
  refine ⟨⟨ε, hε,
    { toFun := L.pairMap
      invFun := inv
      source := B
      target := L.pairMap '' B
      map_source' := fun x hx => ⟨x, hx, rfl⟩
      map_target' := by rintro _ ⟨x, hx, rfl⟩; rwa [hinv x hx]
      left_inv' := hinv
      right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hinv x hx]
      open_source := hB
      open_target := isOpen_iff_mem_nhds.2 (by rintro _ ⟨x, hx, rfl⟩; exact (hpt x hx).1)
      continuousOn_toFun := fun x hx => ContinuousAt.continuousWithinAt
        (continuous_proj'.continuousAt.prodMk
          (L.smooth.contMDiffAt (L.isOpen.mem_nhds (hO'O (hBO x hx).1))).continuousAt)
      continuousOn_invFun := hsymm.continuousOn }, rfl, fun _ => rfl,
    fun x hx => hO'O (hBO x hx).1, hsymm⟩, rfl⟩

namespace ExpRadius

variable {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g)

/-- The inverse of `(π, ex)`: `log(q, q')` is the vector `v ∈ T_q Q`, `|v|_g < ε`, with
`ex(q, v) = q'`, for `(q, q')` in `ρ.pair.target`. -/
def log (y : Q × Q) : TangentBundle 𝓘(ℝ, E) Q := ρ.pair.symm y

theorem mem_target {x : TangentBundle 𝓘(ℝ, E) Q} (hx : metricNorm g x < ρ.ε) :
    (x.proj, L.ex x) ∈ ρ.pair.target := by
  have := ρ.pair.map_source (x := x) (by rw [ρ.source_eq]; exact hx)
  rwa [ρ.coe_eq] at this

theorem log_ex {x : TangentBundle 𝓘(ℝ, E) Q} (hx : metricNorm g x < ρ.ε) :
    ρ.log (x.proj, L.ex x) = x := by
  have := ρ.pair.left_inv (x := x) (by rw [ρ.source_eq]; exact hx)
  rwa [ρ.coe_eq] at this

theorem pairMap_log {y : Q × Q} (hy : y ∈ ρ.pair.target) : L.pairMap (ρ.log y) = y := by
  rw [← ρ.coe_eq]; exact ρ.pair.right_inv hy

theorem log_proj {y : Q × Q} (hy : y ∈ ρ.pair.target) : (ρ.log y).proj = y.1 :=
  congrArg Prod.fst (ρ.pairMap_log hy)

theorem ex_log {y : Q × Q} (hy : y ∈ ρ.pair.target) : L.ex (ρ.log y) = y.2 :=
  congrArg Prod.snd (ρ.pairMap_log hy)

theorem metricNorm_log {y : Q × Q} (hy : y ∈ ρ.pair.target) : metricNorm g (ρ.log y) < ρ.ε := by
  have := ρ.pair.map_target hy
  rwa [ρ.source_eq] at this

theorem diag_mem (q : Q) : (q, q) ∈ ρ.pair.target := by
  have h := ρ.mem_target (x := zeroAt q) (by rw [metricNorm_zero]; exact ρ.pos)
  rwa [L.ex_zero q] at h

theorem log_self (q : Q) : ρ.log (q, q) = zeroAt q := by
  have h := ρ.log_ex (x := zeroAt q) (by rw [metricNorm_zero]; exact ρ.pos)
  rwa [L.ex_zero q] at h

/-- Two vectors of length `< ε` at the same point with the same end point are equal. -/
theorem eq_of_ex_eq {x x' : TangentBundle 𝓘(ℝ, E) Q} (hx : metricNorm g x < ρ.ε)
    (hx' : metricNorm g x' < ρ.ε) (hp : x.proj = x'.proj) (he : L.ex x = L.ex x') : x = x' := by
  rw [← ρ.log_ex hx, ← ρ.log_ex hx', hp, he]

/-- **Pairs `(q, q')` close to each other are related by a unique small vector**: `(q, q')` belongs
to the open set `ρ.pair.target` exactly when `q' = ex(q, v)` for a unique `v` with `|v|_g < ε`. -/
theorem mem_target_iff {y : Q × Q} : y ∈ ρ.pair.target ↔
    ∃! x : TangentBundle 𝓘(ℝ, E) Q, x.proj = y.1 ∧ metricNorm g x < ρ.ε ∧ L.ex x = y.2 := by
  constructor
  · intro hy
    refine ⟨ρ.log y, ⟨ρ.log_proj hy, ρ.metricNorm_log hy, ρ.ex_log hy⟩, ?_⟩
    rintro x ⟨h1, h2, h3⟩
    exact ρ.eq_of_ex_eq h2 (ρ.metricNorm_log hy) (by rw [h1, ρ.log_proj hy])
      (by rw [h3, ρ.ex_log hy])
  · rintro ⟨x, ⟨h1, h2, h3⟩, -⟩
    have := ρ.mem_target h2
    rwa [h1, h3] at this

theorem contMDiffAt_log {y : Q × Q} (hy : y ∈ ρ.pair.target) :
    ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞ ρ.log y :=
  ρ.contMDiffOn_symm.contMDiffAt (ρ.pair.open_target.mem_nhds hy)

/-- The pairs related by a vector of length `< δ` form an open set. -/
theorem isOpen_tube (δ : ℝ) : IsOpen {y ∈ ρ.pair.target | metricNorm g (ρ.log y) < δ} :=
  ((continuous_metricNorm g).comp_continuousOn
    ρ.contMDiffOn_symm.continuousOn).isOpen_inter_preimage ρ.pair.open_target isOpen_Iio

/-! ## 3. Neighbourhoods of a map and small sections -/

section Sections

variable {S : Type*} [TopologicalSpace S]

/-- **`C⁰`-close maps are small sections.** Let `S` be compact, `u : S → Q` continuous and
`0 < δ ≤ ε`.  Every `u'` near `u` in the compact-open topology is `u' = ex_u(η)` for a unique
continuous section `η` of `u*TQ` with `|η|_g < δ` everywhere. -/
theorem eventually_existsUnique_section [CompactSpace S] [CompactSpace Q] [T2Space Q]
    (u : C(S, Q)) {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ρ.ε) :
    ∀ᶠ u' in 𝓝 u, ∃! η : C(S, TangentBundle 𝓘(ℝ, E) Q),
      (∀ z, (η z).proj = u z) ∧ (∀ z, metricNorm g (η z) < δ) ∧ ∀ z, L.ex (η z) = u' z := by
  set Ω : Set (Q × Q) := {y ∈ ρ.pair.target | metricNorm g (ρ.log y) < δ}
  have hΩ : IsOpen Ω := ρ.isOpen_tube δ
  have hdiag : ∀ q, (q, q) ∈ Ω := fun q => by
    refine ⟨ρ.diag_mem q, ?_⟩
    rw [ρ.log_self, metricNorm_zero]; exact hδ
  let _ : UniformSpace Q := uniformSpaceOfCompactR1
  have hV : Ω ∈ 𝓤 Q := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    refine hΩ.mem_nhdsSet.2 ?_
    rintro ⟨q, q'⟩ hqq
    have : q = q' := hqq
    subst this; exact hdiag q
  have h1 : ∀ᶠ u' in 𝓝 u, ∀ z, (u z, u' z) ∈ Ω :=
    (nhds_basis_uniformity'
      (ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact (α := S) (β := Q))).mem_of_mem
      hV
  filter_upwards [h1] with u' hz
  refine ⟨⟨fun z => ρ.log (u z, u' z), continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := ρ.log) (ρ.contMDiffAt_log (hz z).1).continuousAt
      (u.continuous.prodMk u'.continuous).continuousAt⟩,
    ⟨fun z => ρ.log_proj (hz z).1, fun z => (hz z).2, fun z => ρ.ex_log (hz z).1⟩, ?_⟩
  rintro η ⟨h2, h3, h4⟩
  ext1 z
  have := ρ.log_ex ((h3 z).trans_le hδε)
  rw [h2, h4] at this
  exact this.symm

/-- If `u`, `u'` are smooth and pointwise close, the section `η` with `u' = ex_u(η)` is smooth. -/
theorem contMDiffAt_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [ChartedSpace H S] {n : ℕ∞} {u u' : S → Q}
    {z : S} (hu : ContMDiffAt J 𝓘(ℝ, E) n u z) (hu' : ContMDiffAt J 𝓘(ℝ, E) n u' z)
    (hz : (u z, u' z) ∈ ρ.pair.target) :
    ContMDiffAt J 𝓘(ℝ, E).tangent n (fun z => ρ.log (u z, u' z)) z :=
  ContMDiffAt.comp (g := ρ.log) z
    ((ρ.contMDiffAt_log hz).of_le (by exact_mod_cast le_top)) (hu.prodMk hu')

end Sections

end ExpRadius

section Sections

variable {S : Type*} [TopologicalSpace S]

/-- **Small sections give `C⁰`-close maps.** For a compact `S` and a neighbourhood `N` of
`u : S → Q` in the compact-open topology there is `δ > 0` such that `ex_u(η) ∈ N` for every section
`η` of `u*TQ` with `|η|_g < δ`. -/
theorem exists_radius_section_mem [CompactSpace S] [CompactSpace Q] [T2Space Q]
    (L : LocalAddition E Q) (g : RiemMetric E Q) (u : C(S, Q)) {N : Set C(S, Q)} (hN : N ∈ 𝓝 u) :
    ∃ δ > 0, ∀ (η : S → TangentBundle 𝓘(ℝ, E) Q) (u' : C(S, Q)), (∀ z, (η z).proj = u z) →
      (∀ z, metricNorm g (η z) < δ) → (∀ z, L.ex (η z) = u' z) → u' ∈ N := by
  let _ : UniformSpace Q := uniformSpaceOfCompactR1
  obtain ⟨V, hV, hVN⟩ := (nhds_basis_uniformity'
    (ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact (α := S) (β := Q))).mem_iff.1 hN
  have h0 : ∀ q : Q, {x : TangentBundle 𝓘(ℝ, E) Q | (x.proj, L.ex x) ∈ V} ∈ 𝓝 (zeroAt q) := by
    intro q
    have hc : ContinuousAt L.pairMap (zeroAt (E := E) q) :=
      continuous_proj'.continuousAt.prodMk (L.continuousAt_ex q)
    refine hc.preimage_mem_nhds ?_
    have h1 : L.pairMap (zeroAt q) = (q, q) := Prod.ext rfl (L.ex_zero q)
    rw [h1]
    exact nhds_le_uniformity q hV
  obtain ⟨δ, hδ, h⟩ := exists_radius g h0
  refine ⟨δ, hδ, fun η u' h1 h2 h3 => hVN fun z => ?_⟩
  have := h (η z) (h2 z)
  rw [mem_ofPred_eq, h1, h3] at this
  exact this

/-- **The `C⁰`-neighbourhoods of a map** (Memoir Definition 3.6 (5), through `H³ ⊂ C⁰`): the sets
`{ex_u(η) : |η|_g < δ}`, `0 < δ ≤ ε`, form a basis of the neighbourhoods of `u` in the compact-open
topology of `C(S, Q)`. -/
theorem ExpRadius.hasBasis_nhds_sections [CompactSpace S] [CompactSpace Q] [T2Space Q]
    {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g) (u : C(S, Q)) :
    (𝓝 u).HasBasis (fun δ : ℝ => 0 < δ ∧ δ ≤ ρ.ε) fun δ =>
      {u' | ∃ η : C(S, TangentBundle 𝓘(ℝ, E) Q),
        (∀ z, (η z).proj = u z) ∧ (∀ z, metricNorm g (η z) < δ) ∧ ∀ z, L.ex (η z) = u' z} := by
  refine ⟨fun N => ⟨fun hN => ?_, ?_⟩⟩
  · obtain ⟨δ, hδ, h⟩ := exists_radius_section_mem L g u hN
    refine ⟨min δ ρ.ε, ⟨lt_min hδ ρ.pos, min_le_right _ _⟩, ?_⟩
    rintro u' ⟨η, h1, h2, h3⟩
    exact h η u' h1 (fun z => (h2 z).trans_le (min_le_left _ _)) h3
  · rintro ⟨δ, ⟨hδ, hδε⟩, h⟩
    filter_upwards [ρ.eventually_existsUnique_section u hδ hδε] with u' hu'
    exact h hu'.exists

end Sections

/-! ## 4. The submanifolds `M_w = ψ_w⁻¹(P)` -/

section Submanifold

variable {L : LocalAddition E Q} {ψ : OpenPartialHomeomorph Q E}

/-- The affinity of `ex` in the chart `ψ`, with the norm of `E`. -/
theorem ex_of_isAffineIn (h : L.IsAffineIn ψ) {p : Q} (hp : p ∈ ψ.source) (hp2 : ‖ψ p‖ < 2)
    {V : E} (hV : ‖dchart ψ p V‖ ≤ 2) :
    L.ex ⟨p, V⟩ ∈ ψ.source ∧ ψ (L.ex ⟨p, V⟩) = ψ p + dchart ψ p V :=
  h p hp hp2 V (by rw [norm_tangentSpace_vectorSpace]; exact hV)

/-- **`ψ⁻¹(P)` is totally geodesic** (Memoir Definition 3.6 (4)): for a linear subspace `P ⊂ E`,
`p ∈ R₂` with `ψ(p) ∈ P`, and `|Tψ(p) V| ≤ 2`, the point `ex(p, V)` lies in `ψ⁻¹(P)` exactly when
`Tψ(p) V ∈ P`. -/
theorem ex_mem_submanifold_iff (h : L.IsAffineIn ψ) (P : Submodule ℝ E) {p : Q}
    (hp : p ∈ ψ.source) (hp2 : ‖ψ p‖ < 2) (hP : ψ p ∈ P) {V : E} (hV : ‖dchart ψ p V‖ ≤ 2) :
    (L.ex ⟨p, V⟩ ∈ ψ.source ∧ ψ (L.ex ⟨p, V⟩) ∈ P) ↔ dchart ψ p V ∈ P := by
  obtain ⟨h1, h2⟩ := ex_of_isAffineIn h hp hp2 hV
  rw [h2, P.add_mem_iff_right hP]
  exact and_iff_right h1

/-- **Near `w` the manifold `M_w = ψ⁻¹(P)` is the image of the vectors of `T_w M_w` under the
exponential map** (the last sentence of Memoir Definition 3.6 (4)). -/
theorem submanifold_eq_image_ex (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (h : L.IsAffineIn ψ) (P : Submodule ℝ E) {w : Q} (hw : w ∈ ψ.source) (hw0 : ψ w = 0) :
    {q | q ∈ ψ.source ∧ ψ q ∈ P ∧ ‖ψ q‖ ≤ 2} =
      (fun V : E => L.ex ⟨w, V⟩) '' {V | dchart ψ w V ∈ P ∧ ‖dchart ψ w V‖ ≤ 2} := by
  have hex : ∀ V : E, ‖dchart ψ w V‖ ≤ 2 →
      L.ex ⟨w, V⟩ ∈ ψ.source ∧ ψ (L.ex ⟨w, V⟩) = dchart ψ w V := fun V hV => by
    obtain ⟨h1, h2⟩ := ex_of_isAffineIn h hw (by simp [hw0]) hV
    exact ⟨h1, by rw [h2, hw0, zero_add]⟩
  ext q
  constructor
  · rintro ⟨hq, hqP, hq2⟩
    have hV : dchart ψ w (dchartSymm ψ (ψ w) (ψ q)) = ψ q := dchart_dchartSymm' hψ hw _
    refine ⟨dchartSymm ψ (ψ w) (ψ q), ⟨by rwa [hV], by rwa [hV]⟩, ?_⟩
    obtain ⟨h1, h2⟩ := hex (dchartSymm ψ (ψ w) (ψ q)) (by rwa [hV])
    exact ψ.injOn h1 hq (h2.trans hV)
  · rintro ⟨V, ⟨hV, hV2⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hex V hV2
    exact ⟨h1, by change ψ (L.ex _) ∈ P; rwa [h2], by change ‖ψ (L.ex _)‖ ≤ 2; rwa [h2]⟩

end Submanifold

end GWMemoir.General

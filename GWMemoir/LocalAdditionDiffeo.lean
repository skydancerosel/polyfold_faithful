import GWMemoir.LocalAddition
import GWMemoir.GluingSplicing

/-!
# What a local addition provides (Memoir Definition 3.6 (3)–(5), Proposition 2.51)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6, p. 65,
§2.5, pp. 52–53, and p. 93.

`GWMemoir.LocalAddition` reads the exponential map of Definition 3.6 (3) as a local addition
`ex : TQ → Q` (smooth on an open, fibrewise convex `O ⊇ 0_Q`, `ex(q, 0) = q`, `d(ex_q)(0) = id`,
`ex_q` an embedding on `O_q`).  Here we derive from these fields the facts the memoir uses.

* **E2** (inverse of `exp`, transitions): `(π, ex) : TQ → Q × Q` (`pairMap`) read in the charts at
  `(q, 0)` and `(q, q)` (`chartExpr`) has derivative `(a, b) ↦ (a, D(a, b))` with `D(0, ·) = id`
  (`derivEquiv`), so by the inverse function theorem it is a local diffeomorphism there
  (`localDiffeo`, `contDiffAt_localDiffeo_symm`).  Over a compact `K ⊆ Q` (`Q` Hausdorff) it is
  injective on an open `O' ⊆ O` containing the zero section over `K`, and `pairMap '' O'` is a
  neighbourhood of every `(q, q)`, `q ∈ K` (`exists_isOpen_injOn_pairMap`).
* **E3** (uniform radius, used in Definition 3.6 (5) through `H³ ⊂ C⁰`): `exists_radius_chart` in a
  chart; on the model space `exists_radius_model` and `exists_radius_sections`.
* **E4** (affinity in the charts `ψ_w`, p. 52): `isFlatExp_of_isAffineIn` turns
  `LocalAddition.IsAffineIn ψ` into the hypothesis `IsFlatExp` of `memoir_proposition_2_51`, so
  `exp_{⊕_a u}(⊕_a η) = ⊕_a(exp_u η)` holds for a local addition affine in `ψ`.
* **Witness** `Q = E`, `ex = +`: `(π, ex)` is the isomorphism `(p, v) ↦ (p, p + v)`
  (`modelLocalAddition_pairMap_bijective`), and `ex` is affine in every translation chart
  `y ↦ y - w` (`modelLocalAddition_isAffineIn_transl`, `modelLocalAddition_isFlatExp`).

On a general `Q`, a local addition affine in a prescribed chart (the interpolation of `ψ ∘ ex` with
`ψ(p) + Tψ(p) V`) is not constructed here; the memoir needs it only at nodes and at the
stabilizing points `Σ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff ENNReal
open Set Function Bundle Topology

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

namespace LocalAddition

/-- The chart of `TQ` at `(q, 0)`. -/
abbrev tchart (q : Q) : PartialEquiv (TangentBundle 𝓘(ℝ, E) Q) (E × E) :=
  extChartAt 𝓘(ℝ, E).tangent (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q)

theorem tchart_fst (q : Q) (x : TangentBundle 𝓘(ℝ, E) Q) :
    (tchart q x).1 = extChartAt 𝓘(ℝ, E) q x.proj := by
  simp [tchart]

theorem tchart_mk (q : Q) (w : E) :
    tchart q (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) = (extChartAt 𝓘(ℝ, E) q q, w) := by
  rw [Prod.ext_iff, tchart_fst]
  refine ⟨rfl, ?_⟩
  change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q ⟨q, w⟩).2 = w
  rw [TangentBundle.trivializationAt_apply]
  exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source q)


theorem mem_tchart_source (q : Q) {x : TangentBundle 𝓘(ℝ, E) Q} :
    x ∈ (tchart q).source ↔ x.proj ∈ (chartAt E q).source := by
  simp [tchart]

theorem tchart_symm_mk (q : Q) (w : E) :
    (tchart q).symm (extChartAt 𝓘(ℝ, E) q q, w) = (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
  rw [← tchart_mk]
  exact (tchart q).left_inv ((mem_tchart_source q).2 (mem_chart_source E q))

variable (L : LocalAddition E Q)

/-- The map `(π, ex) : TQ → Q × Q`, `(p, V) ↦ (p, ex(p, V))`. -/
def pairMap (x : TangentBundle 𝓘(ℝ, E) Q) : Q × Q := (x.proj, L.ex x)

/-- `(π, ex)` read in the chart of `TQ` at `(q, 0)` and the chart of `Q × Q` at `(q, q)`. -/
def chartExpr (q : Q) (z : E × E) : E × E :=
  (z.1, extChartAt 𝓘(ℝ, E) q (L.ex ((tchart q).symm z)))

/-- The second component of `chartExpr`. -/
def chartExprSnd (q : Q) (z : E × E) : E :=
  extChartAt 𝓘(ℝ, E) q (L.ex ((tchart q).symm z))

theorem chartExpr_tchart (q : Q) {x : TangentBundle 𝓘(ℝ, E) Q} (hx : x ∈ (tchart q).source) :
    L.chartExpr q (tchart q x) =
      (extChartAt 𝓘(ℝ, E) q x.proj, extChartAt 𝓘(ℝ, E) q (L.ex x)) := by
  simp only [chartExpr, tchart_fst, (tchart q).left_inv hx]

theorem contMDiffAt_ex (q : Q) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ L.ex (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) :=
  L.smooth.contMDiffAt (L.isOpen.mem_nhds (L.zero_mem q))

theorem contDiffAt_chartExprSnd (q : Q) :
    ContDiffAt ℝ ∞ (L.chartExprSnd q) (extChartAt 𝓘(ℝ, E) q q, 0) := by
  have h := (contMDiffAt_iff.1 (L.contMDiffAt_ex q)).2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, L.ex_zero] at h
  have h0 := tchart_mk (E := E) q 0
  simp only [tchart] at h0
  convert h using 1
  · rfl
  · exact h0.symm

theorem chartExprSnd_mk (q : Q) (w : E) :
    L.chartExprSnd q (extChartAt 𝓘(ℝ, E) q q, w) = extChartAt 𝓘(ℝ, E) q (L.ex ⟨q, w⟩) := by
  simp only [chartExprSnd, tchart_symm_mk]

/-- The fibre map `ex_q` read in the chart at `q`. -/
def fibreExpr (q : Q) (w : E) : E := extChartAt 𝓘(ℝ, E) q (L.ex ⟨q, w⟩)

theorem fibreExpr_eq (q : Q) :
    L.fibreExpr q = L.chartExprSnd q ∘ fun w => (extChartAt 𝓘(ℝ, E) q q, w) := by
  funext w; exact (L.chartExprSnd_mk q w).symm

theorem contDiffAt_fibreExpr (q : Q) : ContDiffAt ℝ ∞ (L.fibreExpr q) 0 := by
  rw [fibreExpr_eq]
  exact (L.contDiffAt_chartExprSnd q).comp _ (contDiffAt_const.prodMk contDiffAt_id)

/-- `d(ex_q)(0) = id`, read in the chart at `q`. -/
theorem hasFDerivAt_fibreExpr (q : Q) :
    HasFDerivAt (L.fibreExpr q) (ContinuousLinearMap.id ℝ E) 0 := by
  have hd : DifferentiableAt ℝ (L.fibreExpr q) 0 :=
    (L.contDiffAt_fibreExpr q).differentiableAt (by simp)
  have hw : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) (0 : E) (fun v : E => L.ex ⟨q, v⟩) =
      L.fibreExpr q := by
    funext w
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      fibreExpr]
    have h0 : L.ex ⟨q, (0 : E)⟩ = q := L.ex_zero q
    rw [h0]
    simp
  have hc : ContinuousAt (fun v : E => L.ex ⟨q, v⟩) 0 :=
    (L.contMDiffAt_ex q).continuousAt.comp
      (FiberBundle.continuous_totalSpaceMk E (TangentSpace 𝓘(ℝ, E)) q).continuousAt
  have hm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => L.ex ⟨q, v⟩) 0 := by
    rw [mdifferentiableAt_iff, hw]
    refine ⟨hc, ?_⟩
    simpa [chartAt_self_eq] using hd.differentiableWithinAt
  have h := L.deriv_zero q
  rw [hm.mfderiv, hw] at h
  simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h
  simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq] at h
  rw [← h]
  simpa using hd.hasFDerivAt

/-- The point `(q, 0)` read in the chart of `TQ` at `(q, 0)`. -/
abbrev z0 (q : Q) : E × E := (extChartAt 𝓘(ℝ, E) q q, 0)

/-- The derivative of the second component of `chartExpr` at `(q, 0)`. -/
def dSnd (q : Q) : E × E →L[ℝ] E := fderiv ℝ (L.chartExprSnd q) (z0 q)

theorem hasFDerivAt_chartExprSnd (q : Q) :
    HasFDerivAt (L.chartExprSnd q) (L.dSnd q) (z0 q) :=
  ((L.contDiffAt_chartExprSnd q).differentiableAt (by simp)).hasFDerivAt

/-- In the fibre direction the derivative is the identity (from `d(ex_q)(0) = id`). -/
theorem dSnd_inr (q : Q) (w : E) : L.dSnd q (0, w) = w := by
  have h2 := (L.hasFDerivAt_chartExprSnd q).comp (0 : E)
    (hasFDerivAt_prodMk_right (extChartAt 𝓘(ℝ, E) q q) (0 : E))
  rw [← fibreExpr_eq] at h2
  have := h2.unique (L.hasFDerivAt_fibreExpr q)
  exact congrArg (fun T : E →L[ℝ] E => T w) this

theorem dSnd_split (q : Q) (a b : E) : L.dSnd q (a, b) = L.dSnd q (a, 0) + b := by
  rw [show ((a, b) : E × E) = (a, 0) + (0, b) by simp, map_add, dSnd_inr]

/-- The derivative of `chartExpr` at `(q, 0)`, `(a, b) ↦ (a, D(a, b))`, as an isomorphism; its
inverse is `(a, c) ↦ (a, c - D(a, 0))`. -/
def derivEquiv (q : Q) : (E × E) ≃L[ℝ] (E × E) :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ E E).prod (L.dSnd q))
    ((ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.snd ℝ E E -
      (L.dSnd q).comp ((ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.fst ℝ E E))))
    (fun z => by
      obtain ⟨a, b⟩ := z
      simp [dSnd_split (L := L) q a b])
    (fun z => by
      obtain ⟨a, c⟩ := z
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        sub_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      rw [dSnd_split (L := L) q a]
      simp)

theorem contDiffAt_chartExpr (q : Q) : ContDiffAt ℝ ∞ (L.chartExpr q) (z0 q) :=
  contDiffAt_fst.prodMk (L.contDiffAt_chartExprSnd q)

theorem hasFDerivAt_chartExpr (q : Q) :
    HasFDerivAt (L.chartExpr q) ((L.derivEquiv q : (E × E) ≃L[ℝ] (E × E)) : E × E →L[ℝ] E × E)
      (z0 q) :=
  (hasFDerivAt_fst).prodMk (L.hasFDerivAt_chartExprSnd q)

/-- The inverse function theorem applied to `chartExpr q` at `(q, 0)`. -/
def localDiffeo (q : Q) : OpenPartialHomeomorph (E × E) (E × E) :=
  (L.contDiffAt_chartExpr q).toOpenPartialHomeomorph (L.chartExpr q) (L.hasFDerivAt_chartExpr q)
    (by simp)

theorem coe_localDiffeo (q : Q) : (L.localDiffeo q : E × E → E × E) = L.chartExpr q := rfl

theorem z0_mem_localDiffeo_source (q : Q) : z0 q ∈ (L.localDiffeo q).source :=
  (L.contDiffAt_chartExpr q).mem_toOpenPartialHomeomorph_source _ _

/-- The local inverse is smooth at `(q, q)`. -/
theorem contDiffAt_localDiffeo_symm (q : Q) :
    ContDiffAt ℝ ∞ (L.localDiffeo q).symm (L.chartExpr q (z0 q)) :=
  (L.contDiffAt_chartExpr q).to_localInverse (L.hasFDerivAt_chartExpr q) (by simp)

theorem chartExpr_z0 (q : Q) :
    L.chartExpr q (z0 q) = (extChartAt 𝓘(ℝ, E) q q, extChartAt 𝓘(ℝ, E) q q) := by
  have h := L.chartExprSnd_mk q 0
  have h0 : L.ex ⟨q, (0 : E)⟩ = q := L.ex_zero q
  rw [h0] at h
  exact Prod.ext rfl h

theorem continuousAt_ex (q : Q) : ContinuousAt L.ex (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) :=
  (L.contMDiffAt_ex q).continuousAt

theorem tchart_zero (q : Q) :
    extChartAt 𝓘(ℝ, E).tangent (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ⟨q, 0⟩ = z0 q :=
  tchart_mk q 0

/-- `(π, ex)` is injective on a neighbourhood of `(q, 0)`. -/
theorem injOn_nhds (q : Q) :
    ∃ U ∈ 𝓝 (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q), InjOn L.pairMap U := by
  set e := L.localDiffeo q
  refine ⟨(tchart q).source ∩ tchart q ⁻¹' e.source,
    Filter.inter_mem (extChartAt_source_mem_nhds _) ?_, ?_⟩
  · apply (continuousAt_extChartAt _).preimage_mem_nhds
    rw [tchart_zero]
    exact e.open_source.mem_nhds (L.z0_mem_localDiffeo_source q)
  · intro x hx x' hx' h
    have hp : x.proj = x'.proj := congrArg Prod.fst h
    have he : L.ex x = L.ex x' := congrArg Prod.snd h
    have : e (tchart q x) = e (tchart q x') := by
      rw [coe_localDiffeo, chartExpr_tchart _ _ hx.1, chartExpr_tchart _ _ hx'.1, hp, he]
    exact (tchart q).injOn hx.1 hx'.1 (e.injOn hx.2 hx'.2 this)

/-- `(π, ex)` maps every neighbourhood of `(q, 0)` onto a neighbourhood of `(q, q)`. -/
theorem pairMap_image_mem_nhds (q : Q) {V : Set (TangentBundle 𝓘(ℝ, E) Q)}
    (hV : V ∈ 𝓝 (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q)) : L.pairMap '' V ∈ 𝓝 (q, q) := by
  set e := L.localDiffeo q
  have hq0 : L.ex ⟨q, 0⟩ = q := L.ex_zero q
  set V' := V ∩ (tchart q).source ∩ L.ex ⁻¹' (chartAt E q).source
  have hV' : V' ∈ 𝓝 (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
    refine Filter.inter_mem (Filter.inter_mem hV (extChartAt_source_mem_nhds _)) ?_
    apply (L.continuousAt_ex q).preimage_mem_nhds
    rw [hq0]; exact chart_source_mem_nhds E q
  have h1 : tchart q '' V' ∈ 𝓝 (z0 q) := by
    have := extChartAt_image_nhds_mem_nhds_of_boundaryless (I := 𝓘(ℝ, E).tangent) hV'
    rwa [tchart_zero] at this
  have hz := L.z0_mem_localDiffeo_source q
  have h2 : e '' (tchart q '' V' ∩ e.source) ∈ 𝓝 (e (z0 q)) :=
    e.image_mem_nhds hz (Filter.inter_mem h1 (e.open_source.mem_nhds hz))
  rw [coe_localDiffeo, chartExpr_z0] at h2
  have hg : ContinuousAt (fun y : Q × Q => (extChartAt 𝓘(ℝ, E) q y.1, extChartAt 𝓘(ℝ, E) q y.2))
      (q, q) :=
    have hφ := continuousAt_extChartAt (I := 𝓘(ℝ, E)) q
    (hφ.comp (continuousAt_fst (p := (q, q)))).prodMk (hφ.comp (continuousAt_snd (p := (q, q))))
  have h4 : (chartAt E q).source ×ˢ (chartAt E q).source ∈ 𝓝 (q, q) :=
    prod_mem_nhds (chart_source_mem_nhds E q) (chart_source_mem_nhds E q)
  refine Filter.mem_of_superset (Filter.inter_mem (hg.preimage_mem_nhds h2) h4) ?_
  rintro ⟨a, b⟩ ⟨⟨_, ⟨⟨x, hxV, rfl⟩, -⟩, hxe⟩, ha, hb⟩
  rw [chartExpr_tchart _ _ hxV.1.2] at hxe
  have hxp : x.proj ∈ (extChartAt 𝓘(ℝ, E) q).source := by
    rw [extChartAt_source]; exact (mem_tchart_source q).1 hxV.1.2
  have hxe' : L.ex x ∈ (extChartAt 𝓘(ℝ, E) q).source := by
    rw [extChartAt_source]; exact hxV.2
  have ha' : a ∈ (extChartAt 𝓘(ℝ, E) q).source := by rw [extChartAt_source]; exact ha
  have hb' : b ∈ (extChartAt 𝓘(ℝ, E) q).source := by rw [extChartAt_source]; exact hb
  have h5 : x.proj = a := (extChartAt 𝓘(ℝ, E) q).injOn hxp ha' (congrArg Prod.fst hxe)
  have h6 : L.ex x = b := (extChartAt 𝓘(ℝ, E) q).injOn hxe' hb' (congrArg Prod.snd hxe)
  exact ⟨x, hxV.1.1, by simp [pairMap, h5, h6]⟩

/-- **E2.** Over a compact `K ⊆ Q`, `(π, ex)` is injective on an open neighbourhood `O' ⊆ O` of the
zero section over `K`, and maps it onto a neighbourhood of every `(q, q)`, `q ∈ K`; at each
`(q, 0)` it is a local diffeomorphism in charts (`localDiffeo`, `contDiffAt_localDiffeo_symm`).
This gives `ex_u⁻¹` and the transitions `ex_{u'}⁻¹ ∘ ex_u` for maps `u` with image in `K`. -/
theorem exists_isOpen_injOn_pairMap [T2Space Q] {K : Set Q} (hK : IsCompact K) :
    ∃ O' : Set (TangentBundle 𝓘(ℝ, E) Q), IsOpen O' ∧ O' ⊆ L.O ∧
      (∀ q ∈ K, (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O') ∧ InjOn L.pairMap O' ∧
      ∀ q ∈ K, L.pairMap '' O' ∈ 𝓝 (q, q) := by
  set s := (fun q : Q => (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q)) '' K
  have hs : IsCompact s :=
    hK.image (Bundle.Trivialization.continuous_zeroSection ℝ (F := E) (E := TangentSpace 𝓘(ℝ, E)))
  have hinj : InjOn L.pairMap s := by
    rintro _ ⟨q, -, rfl⟩ _ ⟨q', -, rfl⟩ h
    have : q = q' := congrArg Prod.fst h
    subst this; rfl
  have hc : ∀ x ∈ s, ContinuousAt L.pairMap x := by
    rintro _ ⟨q, -, rfl⟩
    exact (FiberBundle.continuous_proj E _).continuousAt.prodMk (L.continuousAt_ex q)
  have hloc : ∀ x ∈ s, ∃ u ∈ 𝓝 x, InjOn L.pairMap u := by
    rintro _ ⟨q, -, rfl⟩; exact L.injOn_nhds q
  obtain ⟨t, ht, hst, htinj⟩ := hinj.exists_isOpen_superset hs hc hloc
  refine ⟨t ∩ L.O, ht.inter L.isOpen, inter_subset_right,
    fun q hq => ⟨hst ⟨q, hq, rfl⟩, L.zero_mem q⟩, htinj.mono inter_subset_left, fun q hq => ?_⟩
  exact L.pairMap_image_mem_nhds q ((ht.inter L.isOpen).mem_nhds ⟨hst ⟨q, hq, rfl⟩, L.zero_mem q⟩)

theorem tchart_zero_section (q₀ x : Q) :
    tchart q₀ (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) = (extChartAt 𝓘(ℝ, E) q₀ x, 0) :=
  Prod.ext (tchart_fst q₀ _) (by
    rw [tchart, FiberBundle.extChartAt]
    simp only [PartialEquiv.coe_trans, comp_apply, PartialEquiv.prod_coe,
      PartialEquiv.refl_coe, id]
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀ ⟨x, 0⟩).2 = 0
    rw [TangentBundle.trivializationAt_apply]
    exact map_zero _)

/-- **E3** (uniform radius on compacts, in a chart). For a compact `K` inside the domain of the
chart at `q₀`, there is `ε > 0` such that every `(x, v)`, `x ∈ K`, whose fibre coordinate in the
chart at `q₀` has norm `< ε`, lies in `O`. -/
theorem exists_radius_chart (q₀ : Q) {K : Set Q} (hK : IsCompact K)
    (hKs : K ⊆ (chartAt E q₀).source) :
    ∃ ε > 0, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖(tchart q₀ ⟨x, v⟩).2‖ < ε → (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O := by
  set W := (tchart q₀).target ∩ (tchart q₀).symm ⁻¹' L.O
  have hW : IsOpen W :=
    (continuousOn_extChartAt_symm _).isOpen_inter_preimage (isOpen_extChartAt_target _) L.isOpen
  have hKc : IsCompact (extChartAt 𝓘(ℝ, E) q₀ '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt q₀).mono (by rwa [extChartAt_source]))
  have hsub : (extChartAt 𝓘(ℝ, E) q₀ '' K) ×ˢ ({0} : Set E) ⊆ W := by
    rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, h0⟩
    rw [mem_singleton_iff] at h0
    subst h0
    have hx' : (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ (tchart q₀).source :=
      (mem_tchart_source q₀).2 (hKs hx)
    rw [← tchart_zero_section]
    exact ⟨(tchart q₀).map_source hx', by
      rw [mem_preimage, (tchart q₀).left_inv hx']; exact L.zero_mem x⟩
  obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hKc isCompact_singleton hW hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨ε, hε, fun x hx w hw => ?_⟩
  have hx' : (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ (tchart q₀).source :=
    (mem_tchart_source q₀).2 (hKs hx)
  have hmem : tchart q₀ ⟨x, w⟩ ∈ W :=
    huv ⟨by rw [tchart_fst]; exact hKu ⟨x, hx, rfl⟩, hball (by simpa using hw)⟩
  have := hmem.2
  rwa [mem_preimage, (tchart q₀).left_inv hx'] at this

end LocalAddition

/-! ## The model space `Q = E` -/

section Model

variable (L : LocalAddition E E)

theorem tchart_model (q₀ x v : E) :
    LocalAddition.tchart q₀ (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) E) = (x, v) := by
  simp [LocalAddition.tchart]
  rfl

/-- **E3 on the model space.** For a local addition on `E` and a compact `K ⊆ E` there is
`ε > 0` with `(x, v) ∈ O` whenever `x ∈ K` and `‖v‖ < ε`. -/
theorem LocalAddition.exists_radius_model {K : Set E} (hK : IsCompact K) :
    ∃ ε > 0, ∀ x ∈ K, ∀ v : E, ‖v‖ < ε → (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) E) ∈ L.O := by
  obtain ⟨ε, hε, h⟩ := L.exists_radius_chart (0 : E) hK (by
    rw [chartAt_self_eq, OpenPartialHomeomorph.refl_source]; exact subset_univ _)
  exact ⟨ε, hε, fun x hx v hv => h x hx v (by rwa [tchart_model])⟩

/-- **Memoir Definition 3.6 (5) on the model space**, through `C⁰`: for a map `u : S → E` with
compact image there is `ε > 0` such that every section `η` with `sup ‖η‖ < ε` has its image in
`u*O`. -/
theorem LocalAddition.exists_radius_sections {S : Type*} (u : S → E) (hu : IsCompact (range u)) :
    ∃ ε > 0, ∀ η : S → E, (∀ z, ‖η z‖ < ε) →
      ∀ z, (⟨u z, η z⟩ : TangentBundle 𝓘(ℝ, E) E) ∈ L.O := by
  obtain ⟨ε, hε, h⟩ := L.exists_radius_model hu
  exact ⟨ε, hε, fun η hη z => h _ (mem_range_self z) _ (hη z)⟩

/-- For `ex(q, v) = q + v`, the map `(π, ex)` is the linear isomorphism `(p, v) ↦ (p, p + v)` of
`TE = E × E`, with inverse `(a, b) ↦ (a, b - a)`. -/
theorem modelLocalAddition_pairMap (x : TangentBundle 𝓘(ℝ, E) E) :
    (modelLocalAddition E).pairMap x = (x.proj, x.proj + (show E from x.2)) := rfl

theorem modelLocalAddition_pairMap_bijective :
    Bijective (modelLocalAddition E).pairMap := by
  refine ⟨fun x y h => ?_, fun ab => ⟨⟨ab.1, (show E from ab.2 - ab.1)⟩, ?_⟩⟩
  · rw [modelLocalAddition_pairMap, modelLocalAddition_pairMap, Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at h1 h2
    subst h1
    have : x2 = y2 := add_left_cancel (G := E) h2
    subst this; rfl
  · rw [modelLocalAddition_pairMap]
    simp

end Model

/-! ## E4: the chart affinity used in Proposition 2.51 -/

section Affine

variable (L : LocalAddition E Q) (ψ : OpenPartialHomeomorph Q E)

/-- A chart onto `E`, read as a bijection `R(w) = ψ.source ≃ E`. -/
def chartEquiv (hψ : ψ.target = univ) : ψ.source ≃ E :=
  ψ.toHomeomorphSourceTarget.toEquiv.trans ((Equiv.setCongr hψ).trans (Equiv.Set.univ E))

@[simp] theorem chartEquiv_apply (hψ : ψ.target = univ) (p : ψ.source) :
    chartEquiv ψ hψ p = ψ p := rfl

open Classical in
/-- `ex` restricted to `R(w)`, with value `p` where `ex(p, V)` leaves `R(w)`. -/
def exOn (p : ψ.source) (V : TangentSpace 𝓘(ℝ, E) (p : Q)) : ψ.source :=
  if h : L.ex ⟨p, V⟩ ∈ ψ.source then ⟨_, h⟩ else p

/-- **The chart affinity in the form used by Proposition 2.51.** If `ex` is affine in a chart `ψ`
onto `E` (`IsAffineIn`, Memoir p. 52), then the flatness hypothesis `IsFlatExp` of
`memoir_proposition_2_51` holds for `ψ : R(w) ≃ ℝ²ⁿ`, `ex` on `R(w)`, and any linear isomorphisms
`dψ(p)` equal to `Tψ(p)`. -/
theorem isFlatExp_of_isAffineIn (h : L.IsAffineIn ψ) (hψ : ψ.target = univ)
    (dψ : ∀ p : ψ.source, TangentSpace 𝓘(ℝ, E) (p : Q) ≃ₗ[ℝ] E)
    (hdψ : ∀ p V, dψ p V = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p V) :
    Neck.IsFlatExp (chartEquiv ψ hψ) dψ (exOn L ψ) := by
  intro p V hp hV
  rw [hdψ] at hV ⊢
  obtain ⟨hmem, heq⟩ := h p p.2 hp V (by rwa [norm_tangentSpace_vectorSpace])
  simp only [chartEquiv_apply, exOn, dif_pos hmem]
  exact heq

/-- The translation chart `y ↦ y - w` of `E`, centred at `w` and onto `E`. -/
def translChart (w : E) : OpenPartialHomeomorph E E :=
  (Homeomorph.addRight (-w)).toOpenPartialHomeomorph

theorem translChart_apply (w y : E) : translChart w y = y - w := by
  simp [translChart, sub_eq_add_neg]

theorem mfderiv_translChart (w p : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (translChart w) p = ContinuousLinearMap.id ℝ E := by
  rw [mfderiv_eq_fderiv]
  have : (translChart w : E → E) = fun y => y + -w := by
    funext y; rw [translChart_apply, sub_eq_add_neg]
  rw [this, fderiv_add_const, fderiv_fun_id]

/-- **Witness.** `ex(q, v) = q + v` is affine in every translation chart `y ↦ y - w`. -/
theorem modelLocalAddition_isAffineIn_transl (w : E) :
    (modelLocalAddition E).IsAffineIn (translChart w) := by
  intro p _ _ V _
  refine ⟨by simp [translChart], ?_⟩
  rw [mfderiv_translChart, translChart_apply, translChart_apply]
  change p + (show E from V) - w = p - w + (show E from V)
  abel

/-- The flatness hypothesis of Proposition 2.51 for `ex(q, v) = q + v` in the chart `y ↦ y - w`. -/
theorem modelLocalAddition_isFlatExp (w : E) :
    Neck.IsFlatExp (chartEquiv (translChart w) (by simp [translChart]))
      (fun _ => LinearEquiv.refl ℝ E) (exOn (modelLocalAddition E) (translChart w)) :=
  isFlatExp_of_isAffineIn _ _ (modelLocalAddition_isAffineIn_transl w) _ _
    (fun p V => by rw [mfderiv_translChart]; rfl)

end Affine

end GWMemoir

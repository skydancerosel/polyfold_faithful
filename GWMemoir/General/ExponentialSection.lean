import GWMemoir.General.GluedArea
import GWMemoir.General.HomotopyClass
import GWMemoir.General.SectionClass
import GWMemoir.General.ExponentialNeighbourhoods

/-!
# The maps `exp_u(η)` and the glued maps `⊕_a exp_u(η)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.5 (the gluing into the
manifold `Q`), Definition 3.6 (3)–(5) and Definition 3.9.

`L` is a local addition on `Q` (the reading of the exponential map), `u : S → Q` a map and `η` a section
of `u^*TQ` with values in the domain `O` of `L`.

* `expMap L u η`: the map `z ↦ exp_{u(z)}(η(z))`; `InDomain L u η`: `η` takes values in `O`.
* **`mapClass_expMap`**: it is of class `(k, δ)` if `u` and `η` are, `k ≥ 3`.
* **`area_expMap`**: `∫_C exp_u(η)*ω = ∫_C u*ω` for every component `C`.
* `SmallOnDisks 𝒟 ψ u η`: on the discs `D_x` the map `u` takes values in `R₁(u(x))` and `|η| ≤ 1` in the
  chart; `glueCharts_expMap`: then `exp_u(η)` can be glued.
* **`gluedMap_expMap_neck`**: on the necks `⊕_a exp_u(η) = exp_{⊕_a u}(⊕_a η)`, the glued section being
  read in the chart `ψ_x`; `gluedMap_expMap_core`: on the core it is `exp_u(η)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {om : SymplecticForm E Q}

open HolAtlas (rd rdInv chartAt_mem rd_rdInv rdInv_rd)

/-- The point `(u(z), η(z))` of `TQ`. -/
def vecAt (u : X.S → Q) (η : Section E X) (z : X.S) : TangentBundle 𝓘(ℝ, E) Q := ⟨u z, η z⟩

/-- **The map `exp_u(η)`.** -/
def expMap (L : LocalAddition E Q) (u : X.S → Q) (η : Section E X) (z : X.S) : Q :=
  L.ex (vecAt u η z)

/-- The section `η` takes values in the domain `O ⊆ TQ` of the exponential map. -/
def InDomain (L : LocalAddition E Q) (u : X.S → Q) (η : Section E X) : Prop :=
  ∀ z, vecAt u η z ∈ L.O

variable {L : LocalAddition E Q} {u : X.S → Q} {η : Section E X} {k : ℕ} {δ : ℝ}

lemma expMap_zero : expMap L u (0 : Section E X) = u := funext fun z => L.ex_zero (u z)

lemma inDomain_zero : InDomain L u (0 : Section E X) := fun z => L.zero_mem (u z)

lemma InDomain.smul (h : InDomain L u η) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    InDomain L u (t • η) := fun z => L.smul_mem (h z) ht

/-- A continuous section is continuous as a map to `TQ`. -/
lemma continuous_vecAt (hu : Continuous u) (hη : IsContSection u η) : Continuous (vecAt u η) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  set e := chartAt E (u y) with he'
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem (u y)
  have hy : u y ∈ e.source := mem_chart_source E (u y)
  set T := tangentChart e he
  have h1 : ContinuousAt (fun z => (e (u z), rd e (u z) (η z))) y :=
    (ContinuousAt.comp (g := e) (e.continuousAt hy) hu.continuousAt).prodMk
      (hη.continuousAt_rd hu he hy)
  have h2 : ContinuousAt (fun z => T.symm (e (u z), rd e (u z) (η z))) y :=
    ContinuousAt.comp (g := T.symm) (T.continuousAt_symm ⟨e.map_source hy, mem_univ _⟩) h1
  refine h2.congr ?_
  filter_upwards [hu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy)] with z hz
  exact T.left_inv (x := vecAt u η z) hz

lemma continuous_expMap (hu : Continuous u) (hη : IsContSection u η) (hO : InDomain L u η) :
    Continuous (expMap L u η) := L.smooth.continuousOn.comp_continuous (continuous_vecAt hu hη) hO

/-- The homotopy `t ↦ exp_u(tη)` is continuous. -/
lemma continuous_expMap_smul (hu : Continuous u) (hη : IsContSection u η) (hO : InDomain L u η) :
    Continuous fun q : unitInterval × X.S => expMap L u ((q.1 : ℝ) • η) q.2 :=
  L.smooth.continuousOn.comp_continuous (continuous_smul_tangent.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_vecAt hu hη).comp
      continuous_snd))) fun q => hO.smul q.1.2 q.2

/-- **The map `exp_u(η)` is of class `(k, δ)`** if `u` and `η` are. -/
theorem mapClass_expMap (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) (hη : SecClass k δ u η)
    (hO : InDomain L u η) : MapClass (E := E) k δ (expMap L u η) := by
  have hηc := hη.isContSection hk hu.continuous
  refine ⟨continuous_expMap hu.continuous hηc hO, fun y => ?_⟩
  set e := chartAt E (u y) with he'
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem (u y)
  have hy : u y ∈ e.source := mem_chart_source E (u y)
  set e' := chartAt E (expMap L u η y)
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem _
  have hy' : expMap L u η y ∈ e'.source := mem_chart_source E _
  refine ⟨e', he', hy', ?_⟩
  set T := tangentChart e he with hT
  have hTy : T.symm (e (u y), rd e (u y) (η y)) = vecAt u η y := T.left_inv (x := vecAt u η y) hy
  have h1 : PtClass k δ (fun z => (e (u z), rd e (u z) (η z))) y :=
    (hu.read hk he hy).pair (hη.read hk hu he hy)
  have ht : (e (u y), rd e (u y) (η y)) ∈ T.target := ⟨e.map_source hy, mem_univ _⟩
  have h2 : ∀ᶠ w in 𝓝 (e (u y), rd e (u y) (η y)),
      ContDiffAt ℝ ∞ (fun w => e' (L.ex (T.symm w))) w := by
    have hc : ContinuousAt (fun w => L.ex (T.symm w)) (e (u y), rd e (u y) (η y)) :=
      ContinuousAt.comp (g := L.ex) (by
        rw [hTy]; exact (L.smooth.continuousOn).continuousAt (L.isOpen.mem_nhds (hO y)))
        (T.continuousAt_symm ht)
    filter_upwards [T.open_target.mem_nhds ht, (T.continuousAt_symm ht).preimage_mem_nhds
      (L.isOpen.mem_nhds (by rw [hTy]; exact hO y)), hc.preimage_mem_nhds
        (e'.open_source.mem_nhds (by rw [hTy]; exact hy'))] with w hw hw1 hw2
    have h3 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ T.symm w :=
      (contMDiffOn_tangentChart_symm he).contMDiffAt (T.open_target.mem_nhds hw)
    have h4 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ L.ex (T.symm w) :=
      L.smooth.contMDiffAt (L.isOpen.mem_nhds hw1)
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := e') w
      (contMDiffAt_of_mem_maximalAtlas he' hw2) (ContMDiffAt.comp (g := L.ex) w h4 h3))
  refine (h1.comp hk h2).congr ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy)]
    with z hz
  exact congrArg (fun x => e' (L.ex x)) (T.left_inv (x := vecAt u η z) hz)

/-- **The integrals of `exp_u(η)*ω` and of `u*ω`** over an open and closed set are equal. -/
theorem areaOn_expMap (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (hu : MapClass (E := E) k δ u) (hη : SecClass k δ u η) (hO : InDomain L u η) {W : Set X.S}
    (hW : IsClopen W) : areaOn X om (expMap L u η) W = areaOn X om u W := by
  have h := areaOn_eq_of_homotopy (om := om) (P := nodalFinset X)
    (continuous_expMap_smul hu.continuous (hη.isContSection hk hu.continuous) hO)
    (fun t => (mapClass_expMap hk hu (hη.smul (t : ℝ)) (hO.smul t.2)).punctAdm hk hδ hδ') hW 0 1
  simpa only [Icc.coe_zero, Icc.coe_one, zero_smul, one_smul, expMap_zero] using h.symm

/-- **`∫_C exp_u(η)*ω = ∫_C u*ω`** for every component `C`. -/
theorem area_expMap (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (hu : MapClass (E := E) k δ u) (hη : SecClass k δ u η) (hO : InDomain L u η) (x : X.S) :
    X.area om (expMap L u η) x = X.area om u x :=
  areaOn_expMap hk hδ hδ' hu hη hO (isClopen_component x)

/-- `exp_u(η)` takes equal values at the nodal pairs. -/
lemma expMap_matching (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hη : IsMatchingSection X η)
    (x y : X.S) (h : s(x, y) ∈ X.nodes) : expMap L u η x = expMap L u η y := by
  have h1 : (vecAt u η x : TangentBundle 𝓘(ℝ, E) Q) = vecAt u η y :=
    Bundle.TotalSpace.ext (hm x y h) (heq_of_eq (hη x y h))
  rw [expMap, expMap, h1]

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X}
  {ψ : nodalPts X → OpenPartialHomeomorph Q E} {β : ℝ → ℝ} {x : nodalPts X} {p : X.S}

/-- **The conditions of Definition 3.6 (2), (3), (5) on the discs**: charts `ψ_x` of `Q`, onto `E` and
equal at the points of a nodal pair, in which `L` is affine; `u(D_x) ⊆ R₁(u(x))`, and the section `η`
is of length `≤ 1` over `D_x` in the chart. -/
structure SmallOnDisks (𝒟 : SmallDiskStructure X) (L : LocalAddition E Q)
    (ψ : nodalPts X → OpenPartialHomeomorph Q E) (u : X.S → Q) (η : Section E X) : Prop where
  charts : 𝒟.GlueCharts ψ u
  affine : ∀ x, L.IsAffineIn (ψ x)
  map_lt : ∀ x, ∀ p ∈ 𝒟.cdisk x 1, ‖ψ x (u p)‖ < 1
  sec_le : ∀ x, ∀ p ∈ 𝒟.cdisk x 1, ‖rd (ψ x) (u p) (η p)‖ ≤ 1

/-- In the chart `ψ_x` the exponential map is the addition. -/
lemma SmallOnDisks.chart_expMap (h : 𝒟.SmallOnDisks L ψ u η) (hp : p ∈ 𝒟.cdisk x 1) :
    expMap L u η p ∈ (ψ x).source ∧
      ψ x (expMap L u η p) = ψ x (u p) + rd (ψ x) (u p) (η p) :=
  ex_of_isAffineIn (h.affine x) (h.charts.maps x p hp) ((h.map_lt x p hp).trans one_lt_two)
    ((h.sec_le x p hp).trans one_le_two)

/-- **The map `exp_u(η)` can be glued.** -/
theorem glueCharts_expMap (h : 𝒟.SmallOnDisks L ψ u η) : 𝒟.GlueCharts ψ (expMap L u η) :=
  ⟨h.charts.atlas, h.charts.onto, h.charts.partner, fun _ _ hp => (h.chart_expMap hp).1⟩

/-- On the core `⊕_a exp_u(η)` is `exp_u(η)`. -/
theorem gluedMap_expMap_core (hβ : IsCutoff β) (h : 𝒟.SmallOnDisks L ψ u η)
    (hp : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) :
    𝒟.gluedMap c β ψ (expMap L u η) (𝒟.proj c p) = expMap L u η p :=
  gluedMap_core hβ (glueCharts_expMap h) hp

/-- **The reading of the glued section** `⊕_a η` at the point `[p]` of a neck, in the chart `ψ_x`. -/
def glueRead (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) (β : ℝ → ℝ)
    (ψ : nodalPts X → OpenPartialHomeomorph Q E) (u : X.S → Q) (η : Section E X) (x : nodalPts X)
    (p : X.S) : E :=
  weight β (c.at' x) (𝒟.chart x p) • rd (ψ x) (u p) (η p) +
    (1 - weight β (c.at' x) (𝒟.chart x p)) • rd (ψ x) (u (𝒟.trans c x p)) (η (𝒟.trans c x p))

/-- **In the chart `ψ_x` the glued map `⊕_a exp_u(η)` is the sum** of `⊕_a u` and `⊕_a η`. -/
theorem chart_gluedMap_expMap (hβ : IsCutoff β) (h : 𝒟.SmallOnDisks L ψ u η) (h0 : c.at' x ≠ 0)
    (hx : p ∈ 𝒟.disk x 1) (hp : p ∈ 𝒟.dom c) :
    ψ x (𝒟.gluedMap c β ψ (expMap L u η) (𝒟.proj c p)) =
      ψ x (𝒟.gluedMap c β ψ u (𝒟.proj c p)) + glueRead 𝒟 c β ψ u η x p := by
  have hR := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)
  have h2 := (h.chart_expMap (x := partner x) (disk_subset_cdisk _ _ hR.2.2.1)).2
  rw [h.charts.partner] at h2
  have ht : ∀ w : E, w ∈ (ψ x).target := fun w => by rw [h.charts.onto]; trivial
  rw [gluedMap_proj hβ (glueCharts_expMap h) hp, gluedMap_proj hβ h.charts hp,
    preGlue_of_mem h0 hx, preGlue_of_mem h0 hx, (ψ x).right_inv (ht _), (ψ x).right_inv (ht _),
    (h.chart_expMap (disk_subset_cdisk _ _ hx)).2, h2, glueRead]
  module

/-- **`⊕_a exp_u(η) = exp_{⊕_a u}(⊕_a η)` on the necks**: the glued section takes at `[p]` the
value in `T_{⊕_a u [p]}Q` which is read as `glueRead` in the chart `ψ_x`. -/
theorem gluedMap_expMap_neck (hβ : IsCutoff β) (h : 𝒟.SmallOnDisks L ψ u η) (h0 : c.at' x ≠ 0)
    (hx : p ∈ 𝒟.disk x 1) (hp : p ∈ 𝒟.dom c) :
    𝒟.gluedMap c β ψ (expMap L u η) (𝒟.proj c p) =
      L.ex ⟨𝒟.gluedMap c β ψ u (𝒟.proj c p),
        rdInv (ψ x) (𝒟.gluedMap c β ψ u (𝒟.proj c p)) (glueRead 𝒟 c β ψ u η x p)⟩ := by
  have hR := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)
  have hx' := disk_subset_cdisk _ _ hx
  have hy' := disk_subset_cdisk _ _ hR.2.2.1
  have ht : ∀ w : E, w ∈ (ψ x).target := fun w => by rw [h.charts.onto]; trivial
  have hconv : ∀ {v w : E}, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖weight β (c.at' x) (𝒟.chart x p) • v + (1 - weight β (c.at' x) (𝒟.chart x p)) • w‖ ≤ 1 := by
    intro v w hv hw
    have hw1 := weight_mem hβ (c := c.at' x) (z := 𝒟.chart x p)
    have := (convex_closedBall (0 : E) 1) (mem_closedBall_zero_iff.2 hv)
      (mem_closedBall_zero_iff.2 hw) hw1.1 (sub_nonneg.2 hw1.2) (add_sub_cancel _ _)
    exact mem_closedBall_zero_iff.1 this
  set q := 𝒟.gluedMap c β ψ u (𝒟.proj c p) with hq
  have hqe : q = (ψ x).symm (weight β (c.at' x) (𝒟.chart x p) • ψ x (u p) +
      (1 - weight β (c.at' x) (𝒟.chart x p)) • ψ x (u (𝒟.trans c x p))) := by
    rw [hq, gluedMap_proj hβ h.charts hp, preGlue_of_mem h0 hx]
  have hqs : q ∈ (ψ x).source := by rw [hqe]; exact (ψ x).map_target (ht _)
  have hq1 : ‖ψ x q‖ ≤ 1 := by
    rw [hqe, (ψ x).right_inv (ht _)]
    refine hconv (h.map_lt x p hx').le ?_
    have := h.map_lt _ _ hy'
    rw [h.charts.partner] at this
    exact this.le
  have hg1 : ‖glueRead 𝒟 c β ψ u η x p‖ ≤ 1 := by
    refine hconv (h.sec_le x p hx') ?_
    have := h.sec_le _ _ hy'
    rwa [h.charts.partner] at this
  have hrd : dchart (ψ x) q (rdInv (ψ x) q (glueRead 𝒟 c β ψ u η x p)) =
      glueRead 𝒟 c β ψ u η x p := rd_rdInv (h.charts.atlas x) hqs _
  obtain ⟨h1, h2⟩ := ex_of_isAffineIn (h.affine x) hqs (hq1.trans_lt one_lt_two)
    (V := rdInv (ψ x) q (glueRead 𝒟 c β ψ u η x p)) (by rw [hrd]; exact hg1.trans one_le_two)
  have hs : 𝒟.gluedMap c β ψ (expMap L u η) (𝒟.proj c p) ∈ (ψ x).source := by
    rw [gluedMap_proj hβ (glueCharts_expMap h) hp, preGlue_of_mem h0 hx]
    exact (ψ x).map_target (ht _)
  refine (ψ x).injOn hs h1 ?_
  rw [h2, hrd, chart_gluedMap_expMap hβ h h0 hx hp]

end SmallDiskStructure

end GWMemoir.General

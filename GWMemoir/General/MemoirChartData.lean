import GWMemoir.General.GoodUniformizer
import GWMemoir.General.DomainFamilyUniformizing
import GWMemoir.General.GoodDataWithinRadius
import GWMemoir.TorusEvalMap

/-!
# The good data of the memoir, with the exponential map of a metric

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Definition 3.6 (pp. 65–66), Definition 3.9 (pp. 67–68).

This file states Definition 3.6 clause by clause, with `exp` the exponential map of the Riemannian metric `g`, and the family
`(a, v, η) ↦ (S_a, j(a, v), M_a, D_a, ⊕_a exp_u(η))` with its parameter set (3.1).  The structures `GoodDiscs`, `GoodData` of this
project are another version of these data; `MemoirCharts.lean` compares the two.

## The exponential map

`IsExpOf g Õ exp` says that for `(q, v) ∈ TQ` the curve `s ↦ exp(q, s v)` starts at `q` with the velocity `v` and solves the
geodesic equation of `g` at the times `t` with `(q, t v) ∈ Õ`.  The geodesic equation is written in charts, with the metric in the
chart in place of its inverse and the Christoffel symbols; it does not depend on the chart.  In a region where `g` is the pull-back
of the Euclidean metric by a chart, `exp` is the addition in the chart.

## Relation to the text of Definition 3.6

The clauses are those of the memoir, with the following conventions.

* The centre is *smooth data* of Definition 3.9 with a map `u` of class `C^∞` on all of `S`, also at the nodal points
  (`IsCentre.smooth`).  The memoir asks for `u` of class `(m + 3, δ_m)` for all `m`, which allows more maps near the nodal points.
* The holomorphic coordinate of a disc `D_x`, `x ∈ |D|`, is defined on a neighbourhood of the closed disc.  In the memoir it is a
  biholomorphic map of the closed unit disc onto a disc with smooth boundary.  The discs `D_z`, `z ∈ Σ`, are
  arbitrary closed discs with smooth boundary, given by a smooth coordinate on a neighbourhood; no complex structure is used.
* (1) The memoir asks that the union of all discs is invariant under `G*`.  Here this is asked for the discs at the nodal points; for
  the discs at the points of `Σ` it is asked that `g(D_z) = D_{g(z)}` whenever `z, g(z) ∈ Σ`, `g ∈ G*`.  This follows from the
  condition of the memoir, since `D_{g(z)}` is the component of the union which contains `g(z)`.
* (3) That `exp` is smooth on `Õ` is stated in `LocalAddition`; for the exponential map of a smooth metric it is a property of
  the geodesic flow.
* (5) The norm of `H^{3,δ₀}_c(S, u^*TQ)` is defined by a holomorphic atlas along `u`, as in the memoir (p. 66).

## Main definitions and results

* `metricIn`, `GeodesicEqIn`: the metric and the geodesic equation in a chart; **`GeodesicEqIn.change`**: independence of the chart;
* **`IsExpOf`**; `IsExpOf.of_exists_chart`: it is enough to have one chart about each point; **`IsExpOf.eq_chartAdd`**: in a
  flat region the exponential map is the addition in the chart;
* `torusMetric`, `torusAddition`, **`isExpOf_torus`**: the exponential map of the flat torus is an example, with a `LocalAddition`;
* `splicedSection`: the projection `π_a` by the formula (2.10);
* `MemoirDiscs` (clauses (1)–(8)), `MemoirDiscs.member`, `MemoirDiscs.params`; **`MemoirData`** (clauses (1)–(10));
* `exists_memoirData_of_const`, **`exists_memoirData_torus`**: an example of `MemoirData`, for the constant maps `S² → T^{2n}`.  In
  this example there are no discs; the existence of `MemoirData` for a general stable map needs the exponential map of a general
  metric and is not proved here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Bundle
open GWMemoir.Neck GWMemoir.General.SmallDiskStructure
open GWMemoir.General.HolAtlas (rd rdInv)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The geodesic equation -/

/-- The metric `g` read in the chart `e`: the bilinear form `g_{e⁻¹(a)}(Te⁻¹ v, Te⁻¹ w)` on `E`. -/
def metricIn (g : RiemMetric E Q) (e : OpenPartialHomeomorph Q E) (a : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner (e.symm a)
  B.bilinearComp (dchartSymm e a) (dchartSymm e a)

lemma metricIn_apply (g : RiemMetric E Q) (e : OpenPartialHomeomorph Q E) (a v w : E) :
    metricIn g e a v w = g.inner (e.symm a) (dchartSymm e a v) (dchartSymm e a w) := rfl

lemma metricIn_symm (g : RiemMetric E Q) (e : OpenPartialHomeomorph Q E) (a v w : E) :
    metricIn g e a v w = metricIn g e a w v := g.symm (e.symm a) (dchartSymm e a v) (dchartSymm e a w)

theorem contDiffOn_metricIn (g : RiemMetric E Q) {e : OpenPartialHomeomorph Q E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) : ContDiffOn ℝ ∞ (metricIn g e) e.target := by
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  have hs : ∀ v : E, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun a : E => (⟨e.symm a, dchartSymm e a v⟩ : TangentBundle 𝓘(ℝ, E) Q)) e.target := fun v =>
    (contMDiffOn_tangentSymm he).comp (f := fun a : E => (a, v))
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun a ha => ⟨ha, trivial⟩
  intro a ha
  have hn := e.open_target.mem_nhds ha
  have h : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (fun a : E =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial Q ℝ) (e.symm a) (metricIn g e a v w)) a := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact (g.contMDiff (e.symm a)).comp a (contMDiffAt_symm_of_mem_maximalAtlas he ha)
    · exact (hs v).contMDiffAt hn
    · exact (hs w).contMDiffAt hn
  exact (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_totalSpace.1 h).2).contDiffWithinAt

/-- **The geodesic equation at the time `t`, in the chart `e`.** The curve `γ` is continuous at `t`, `c = e ∘ γ` is of class `C²`
near `t`, and with `G = metricIn g e`, for every `w ∈ E`,
`G_c(c'', w) + (D_{c'} G)_c(c', w) = ½ (D_w G)_c(c', c')`;
this is `c'' + Γ_c(c', c') = 0` with the Christoffel symbols `Γ` of `g`, multiplied by the matrix of `g`. -/
structure GeodesicEqIn (g : RiemMetric E Q) (e : OpenPartialHomeomorph Q E) (γ : ℝ → Q) (t : ℝ) : Prop where
  continuousAt : ContinuousAt γ t
  contDiffAt : ContDiffAt ℝ 2 (fun s => e (γ s)) t
  eq : ∀ w : E, metricIn g e (e (γ t)) (deriv (deriv fun s => e (γ s)) t) w +
      fderiv ℝ (metricIn g e) (e (γ t)) (deriv (fun s => e (γ s)) t) (deriv (fun s => e (γ s)) t) w =
    1 / 2 * fderiv ℝ (metricIn g e) (e (γ t)) w (deriv (fun s => e (γ s)) t) (deriv (fun s => e (γ s)) t)

section Change


variable {g : RiemMetric E Q} {e e' : OpenPartialHomeomorph Q E}

private lemma contDiffAt_trans' (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : E} (hy : y ∈ e'.target) (hy' : e'.symm y ∈ e.source) :
    ContDiffAt ℝ ∞ (fun y => e (e'.symm y)) y :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas he hy').comp y (contMDiffAt_symm_of_mem_maximalAtlas he' hy))

private lemma dchartSymm_trans (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : E} (hy : y ∈ e'.target) (hy' : e'.symm y ∈ e.source) (v : E) :
    dchartSymm e' y v = dchartSymm e (e (e'.symm y)) (fderiv ℝ (fun y => e (e'.symm y)) y v) := by
  have h1 : (fun y => e.symm (e (e'.symm y))) =ᶠ[𝓝 y] e'.symm := by
    filter_upwards [(e'.isOpen_inter_preimage_symm e.open_source).mem_nhds ⟨hy, hy'⟩] with z hz
    exact e.left_inv hz.2
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => e (e'.symm y)) y (fderiv ℝ (fun y => e (e'.symm y)) y) :=
    ((contDiffAt_trans' he he' hy hy').differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (e'.symm y)) (dchartSymm e (e (e'.symm y)) : E →L[ℝ] E) :=
    ((mdifferentiable_of_mem he).mdifferentiableAt_symm (e.map_source hy')).hasMFDerivAt
  have h4 := (HasMFDerivAt.comp y h3 h2).congr_of_eventuallyEq h1.symm
  exact congrArg (fun A : E →L[ℝ] E => A v) h4.mfderiv

/-- The metric in two charts. -/
theorem metricIn_change (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : E} (hy : y ∈ e'.target) (hy' : e'.symm y ∈ e.source) (v w : E) :
    metricIn g e' y v w = metricIn g e (e (e'.symm y)) (fderiv ℝ (fun y => e (e'.symm y)) y v)
      (fderiv ℝ (fun y => e (e'.symm y)) y w) := by
  have key : ∀ q q' : Q, q = q' → ∀ a b : E, (g.inner q : E →L[ℝ] E →L[ℝ] ℝ) a b = (g.inner q' : E →L[ℝ] E →L[ℝ] ℝ) a b := by
    rintro q _ rfl a b; rfl
  rw [metricIn_apply, metricIn_apply, dchartSymm_trans he he' hy hy', dchartSymm_trans he he' hy hy']
  exact key _ _ (e.left_inv hy').symm _ _

/-- **The geodesic equation does not depend on the chart.** -/
theorem GeodesicEqIn.change (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {γ : ℝ → Q} {t : ℝ} (hs : γ t ∈ e.source) (hs' : γ t ∈ e'.source)
    (h : GeodesicEqIn g e γ t) : GeodesicEqIn g e' γ t := by
  set τ : E → E := fun y => e (e'.symm y) with hτ
  set y₀ := e' (γ t) with hy₀
  have hy : y₀ ∈ e'.target := e'.map_source hs'
  have hinv : e'.symm y₀ = γ t := e'.left_inv hs'
  have hy' : e'.symm y₀ ∈ e.source := by rwa [hinv]
  have hτs : ContDiffAt ℝ ∞ τ y₀ := contDiffAt_trans' he he' hy hy'
  have hτ0 : τ y₀ = e (γ t) := by simp only [hτ, hinv]
  have hev : ∀ᶠ s in 𝓝 t, γ s ∈ e.source ∩ e'.source :=
    h.continuousAt.eventually_mem ((e.open_source.inter e'.open_source).mem_nhds ⟨hs, hs'⟩)
  -- the curve in the chart `e'`
  have hc' : ContDiffAt ℝ 2 (fun s => e' (γ s)) t := by
    have h1 : ContDiffAt ℝ 2 (fun y => e' (e.symm y)) (e (γ t)) :=
      (contDiffAt_trans' he' he (e.map_source hs) (by rwa [e.left_inv hs])).of_le two_le_infty
    refine (ContDiffAt.comp t h1 h.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs2
    simp only [comp_apply, e.left_inv hs2.1]
  refine ⟨h.continuousAt, hc', fun w => ?_⟩
  have hcomp : (fun s => e (γ s)) =ᶠ[𝓝 t] fun s => τ (e' (γ s)) := by
    filter_upwards [hev] with s hs2
    simp only [hτ, e'.left_inv hs2.2]
  set c' : ℝ → E := fun s => e' (γ s) with hc'd
  -- first derivatives
  have hd1 : ∀ᶠ s in 𝓝 t, deriv (fun s => e (γ s)) s = fderiv ℝ τ (c' s) (deriv c' s) := by
    have a1 : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ τ y :=
      ((hτs.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
    have a2 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ c' s :=
      (hc'.eventually (by simp)).mono fun s hs => hs.differentiableAt two_ne_zero
    filter_upwards [hcomp.eventuallyEq_nhds, (show ContinuousAt c' t from hc'.continuousAt).eventually a1, a2] with s b1 b2 b3
    rw [b1.deriv_eq]
    exact (b2.hasFDerivAt.comp_hasDerivAt s b3.hasDerivAt).deriv
  have hd1t := hd1.self_of_nhds
  -- second derivatives
  have hD2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y₀) y₀ :=
    ((hτs.fderiv_right (m := 1) (by rw [one_add_one_eq_two]; exact two_le_infty)).differentiableAt one_ne_zero).hasFDerivAt
  have hc1 : HasDerivAt c' (deriv c' t) t := (hc'.differentiableAt two_ne_zero).hasDerivAt
  have hc2 : HasDerivAt (deriv c') (deriv (deriv c') t) t := by
    have a1 : ContDiffAt ℝ 1 (fderiv ℝ c') t := hc'.fderiv_right (by norm_num)
    have a2 : DifferentiableAt ℝ (deriv c') t := by
      have : deriv c' = fun s => fderiv ℝ c' s 1 := funext fun s => (fderiv_apply_one_eq_deriv).symm
      rw [this]
      exact (a1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
    exact a2.hasDerivAt
  have hd2 : deriv (deriv fun s => e (γ s)) t =
      fderiv ℝ (fderiv ℝ τ) y₀ (deriv c' t) (deriv c' t) + fderiv ℝ τ y₀ (deriv (deriv c') t) := by
    rw [EventuallyEq.deriv_eq hd1]
    have a1 : HasDerivAt (fun s => fderiv ℝ τ (c' s)) (fderiv ℝ (fderiv ℝ τ) y₀ (deriv c' t)) t :=
      hD2.comp_hasDerivAt t hc1
    exact (a1.clm_apply hc2).deriv
  -- the derivative of the metric
  have hG : HasFDerivAt (metricIn g e) (fderiv ℝ (metricIn g e) (τ y₀)) (τ y₀) :=
    (((contDiffOn_metricIn g he).contDiffAt (e.open_target.mem_nhds (e.map_source hy'))).differentiableAt (by simp)).hasFDerivAt
  have hG' : HasFDerivAt (metricIn g e') (fderiv ℝ (metricIn g e') y₀) y₀ :=
    (((contDiffOn_metricIn g he').contDiffAt (e'.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hT1 : HasFDerivAt τ (fderiv ℝ τ y₀) y₀ := (hτs.differentiableAt (by simp)).hasFDerivAt
  have hdG : ∀ u v w : E, fderiv ℝ (metricIn g e') y₀ u v w =
      fderiv ℝ (metricIn g e) (τ y₀) (fderiv ℝ τ y₀ u) (fderiv ℝ τ y₀ v) (fderiv ℝ τ y₀ w) +
        metricIn g e (τ y₀) (fderiv ℝ (fderiv ℝ τ) y₀ u v) (fderiv ℝ τ y₀ w) +
        metricIn g e (τ y₀) (fderiv ℝ τ y₀ v) (fderiv ℝ (fderiv ℝ τ) y₀ u w) := fun u v w => by
    have a1 : HasFDerivAt (fun y => metricIn g e' y v w) _ y₀ :=
      (hG'.clm_apply (hasFDerivAt_const v y₀)).clm_apply (hasFDerivAt_const w y₀)
    have a2 := ((hG.comp y₀ hT1).clm_apply (hD2.clm_apply (hasFDerivAt_const v y₀))).clm_apply
      (hD2.clm_apply (hasFDerivAt_const w y₀))
    have a3 : (fun y => metricIn g e' y v w) =ᶠ[𝓝 y₀]
        fun y => metricIn g e (τ y) (fderiv ℝ τ y v) (fderiv ℝ τ y w) := by
      filter_upwards [(e'.isOpen_inter_preimage_symm e.open_source).mem_nhds ⟨hy, hy'⟩] with y hy
      exact metricIn_change he he' hy.1 hy.2 v w
    have a4 := congrArg (fun A : E →L[ℝ] ℝ => A u) (a1.unique (a2.congr_of_eventuallyEq a3))
    simpa [add_comm, add_left_comm, add_assoc] using a4
  have hsymm : ∀ u v : E, fderiv ℝ (fderiv ℝ τ) y₀ u v = fderiv ℝ (fderiv ℝ τ) y₀ v u := fun u v =>
    (hτs.isSymmSndFDerivAt (by simpa using two_le_infty)) u v
  have hmain := h.eq (fderiv ℝ τ y₀ w)
  rw [← hτ0, hd1t, hd2] at hmain
  have hm : ∀ v w : E, metricIn g e' y₀ v w = metricIn g e (τ y₀) (fderiv ℝ τ y₀ v) (fderiv ℝ τ y₀ w) :=
    metricIn_change he he' hy hy'
  change metricIn g e' y₀ (deriv (deriv c') t) w + fderiv ℝ (metricIn g e') y₀ (deriv c' t) (deriv c' t) w =
    1 / 2 * fderiv ℝ (metricIn g e') y₀ w (deriv c' t) (deriv c' t)
  change metricIn g e (τ y₀) (_ + _) _ + fderiv ℝ (metricIn g e) (τ y₀) (fderiv ℝ τ y₀ (deriv c' t)) (fderiv ℝ τ y₀ (deriv c' t)) _ =
    1 / 2 * fderiv ℝ (metricIn g e) (τ y₀) _ (fderiv ℝ τ y₀ (deriv c' t)) (fderiv ℝ τ y₀ (deriv c' t)) at hmain
  rw [hm, hdG, hdG, hsymm w (deriv c' t), metricIn_symm g e (τ y₀) (fderiv ℝ τ y₀ (deriv c' t)) (fderiv ℝ (fderiv ℝ τ) y₀ (deriv c' t) w)]
  rw [map_add, add_apply] at hmain
  linarith

end Change

/-! ## 2. The exponential map of a metric -/

/-- The point `(q, s v)` of `TQ`, for a tangent vector `v` at `q`. -/
def ray (q : Q) (v : E) (s : ℝ) : TangentBundle 𝓘(ℝ, E) Q := ⟨q, (show E from s • v)⟩

lemma ray_zero (q : Q) (v : E) : ray q v 0 = ⟨q, 0⟩ := by rw [ray, zero_smul]; rfl

lemma ray_one (q : Q) (v : E) : ray q v 1 = ⟨q, v⟩ := by rw [ray, one_smul]

lemma continuous_ray (q : Q) (v : E) : Continuous (ray q v) :=
  (continuous_fibre q).comp (continuous_id.smul continuous_const)

/-- **`ex` is the exponential map of the metric `g` on `Õ ⊂ TQ`** (Definition 3.6 (3)): for `(q, v) ∈ TQ` the curve
`s ↦ ex(q, s v)` starts at `q` with the velocity `v` and solves the geodesic equation of `g` at every time `t` with
`(q, t v) ∈ Õ`, in every smooth chart about its value at `t`.  Nothing is required about the lengths of the curves. -/
structure IsExpOf (g : RiemMetric E Q) (O : Set (TangentBundle 𝓘(ℝ, E) Q)) (ex : TangentBundle 𝓘(ℝ, E) Q → Q) : Prop where
  ex_zero : ∀ q : Q, ex ⟨q, 0⟩ = q
  velocity : ∀ (q : Q) (v : E), ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, q ∈ e.source →
    HasDerivAt (fun s : ℝ => e (ex (ray q v s))) (dchart e q v) 0
  geodesic : ∀ (q : Q) (v : E) (t : ℝ), ray q v t ∈ O →
    ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, ex (ray q v t) ∈ e.source →
      GeodesicEqIn g e (fun s => ex (ray q v s)) t

/-- It is enough to have the equations in one chart about each point. -/
theorem IsExpOf.of_exists_chart {g : RiemMetric E Q} {O : Set (TangentBundle 𝓘(ℝ, E) Q)}
    {ex : TangentBundle 𝓘(ℝ, E) Q → Q} (h0 : ∀ q : Q, ex ⟨q, 0⟩ = q)
    (h1 : ∀ (q : Q) (v : E), ContinuousAt (fun s : ℝ => ex (ray q v s)) 0 ∧
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, q ∈ e.source ∧
        HasDerivAt (fun s : ℝ => e (ex (ray q v s))) (dchart e q v) 0)
    (h2 : ∀ (q : Q) (v : E) (t : ℝ), ray q v t ∈ O →
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, ex (ray q v t) ∈ e.source ∧
        GeodesicEqIn g e (fun s => ex (ray q v s)) t) : IsExpOf g O ex where
  ex_zero := h0
  velocity q v e' he' hq' := by
    obtain ⟨hc, e, he, hq, hd⟩ := h1 q v
    have hz : ex (ray q v 0) = q := by rw [ray_zero]; exact h0 q
    have a1 : HasFDerivAt (fun y => e' (e.symm y)) (fderiv ℝ (fun y => e' (e.symm y)) (e q)) (e (ex (ray q v 0))) := by
      rw [hz]
      exact ((contDiffAt_trans' he' he (e.map_source hq) (by rwa [e.left_inv hq])).differentiableAt (by simp)).hasFDerivAt
    have a2 := (a1.comp_hasDerivAt (0 : ℝ) hd).congr_of_eventuallyEq
      (f₁ := fun s : ℝ => e' (ex (ray q v s))) (by
        filter_upwards [hc.eventually_mem (e.open_source.mem_nhds (by rwa [hz]))] with s hs
        simp only [comp_apply, e.left_inv hs])
    have a3 : fderiv ℝ (fun y => e' (e.symm y)) (e q) (dchart e q v) = dchart e' q v := by
      have b1 := dchartSymm_trans he' he (e.map_source hq) (by rwa [e.left_inv hq]) (dchart e q v)
      rw [dchartSymm_dchart he hq, e.left_inv hq] at b1
      rw [b1, dchart_dchartSymm' he' hq', ← b1]
    rwa [a3] at a2
  geodesic q v t ht e' he' hq' := by
    obtain ⟨e, he, hq, hd⟩ := h2 q v t ht
    exact hd.change he he' hq hq'

section Flat

variable {g : RiemMetric E Q} {ψ : OpenPartialHomeomorph Q E} {r : ℝ}

/-- Where `g` is the pull-back of the Euclidean metric by `ψ`, it is constant in the chart `ψ`. -/
theorem metricIn_of_isFlatOver (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hf : IsFlatOver g ψ r) {a : E}
    (ha : a ∈ ψ.target) (hr : ‖a‖ < r) : metricIn g ψ a = (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
  ext v w
  have h := hf (ψ.symm a) (ψ.map_target ha) (by rwa [ψ.right_inv ha]) (dchartSymm ψ a v) (dchartSymm ψ a w)
  refine h.trans ?_
  change Inner.inner ℝ (dchart ψ (ψ.symm a) (dchartSymm ψ a v)) (dchart ψ (ψ.symm a) (dchartSymm ψ a w)) = _
  rw [dchart_dchartSymm hψ ha, dchart_dchartSymm hψ ha]
  rfl

/-- In a flat region the geodesics are straight lines in the chart. -/
private lemma affine_of_geodesicEqIn (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hf : IsFlatOver g ψ r) {γ : ℝ → Q} {t : ℝ}
    (hs : γ t ∈ ψ.source) (hr : ‖ψ (γ t)‖ < r) (h : ∀ᶠ s in 𝓝 t, GeodesicEqIn g ψ γ s) :
    ∃ a b : E, ∀ᶠ s in 𝓝 t, γ s ∈ ψ.source ∧ ψ (γ s) = a + s • b := by
  have hc := h.self_of_nhds.continuousAt
  have hc' : ContinuousAt (fun s => ψ (γ s)) t := h.self_of_nhds.contDiffAt.continuousAt
  have hev : ∀ᶠ s in 𝓝 t, γ s ∈ ψ.source ∧ ContDiffAt ℝ 2 (fun s => ψ (γ s)) s ∧ deriv (deriv fun s => ψ (γ s)) s = 0 := by
    filter_upwards [h, hc.eventually_mem (ψ.open_source.mem_nhds hs), hc'.norm.eventually_lt continuousAt_const hr] with s h1 h2 h3
    refine ⟨h2, h1.contDiffAt, ?_⟩
    have ha : ψ (γ s) ∈ ψ.target := ψ.map_source h2
    have e1 : metricIn g ψ =ᶠ[𝓝 (ψ (γ s))] fun _ => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
      filter_upwards [ψ.open_target.mem_nhds ha, (isOpen_lt continuous_norm continuous_const).mem_nhds h3] with a h4 h5
      exact metricIn_of_isFlatOver hψ hf h4 h5
    have e2 := h1.eq (deriv (deriv fun s => ψ (γ s)) s)
    rw [e1.fderiv_eq, e1.self_of_nhds, fderiv_const_apply] at e2
    simp only [zero_apply, add_zero, mul_zero] at e2
    exact inner_self_eq_zero.1 e2
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set c : ℝ → E := fun s => ψ (γ s)
  have hpre : IsPreconnected (ball t ε) := (convex_ball t ε).isPreconnected
  have hd1 : ∀ s ∈ ball t ε, DifferentiableAt ℝ (deriv c) s := fun s hs => by
    have a1 : ContDiffAt ℝ 1 (fderiv ℝ c) s := (hB s hs).2.1.fderiv_right (by norm_num)
    have : deriv c = fun s => fderiv ℝ c s 1 := funext fun s => (fderiv_apply_one_eq_deriv).symm
    rw [this]
    exact (a1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have hb : ∀ s ∈ ball t ε, deriv c s = deriv c t := fun s hs =>
    isOpen_ball.is_const_of_deriv_eq_zero hpre (fun x hx => (hd1 x hx).differentiableWithinAt) (fun x hx => (hB x hx).2.2) hs
      (mem_ball_self hε)
  have hD : ∀ s ∈ ball t ε, HasDerivAt (fun s => c s - s • deriv c t) (deriv c t - (1 : ℝ) • deriv c t) s := fun s hs => by
    have a1 : HasDerivAt c (deriv c t) s := by
      rw [← hb s hs]; exact ((hB s hs).2.1.differentiableAt two_ne_zero).hasDerivAt
    exact a1.sub ((hasDerivAt_id s).smul_const _)
  have ha : ∀ s ∈ ball t ε, c s - s • deriv c t = c t - t • deriv c t := fun s hs =>
    isOpen_ball.is_const_of_deriv_eq_zero hpre (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hD x hx).deriv]; simp) hs (mem_ball_self hε)
  refine ⟨c t - t • deriv c t, deriv c t, ?_⟩
  filter_upwards [ball_mem_nhds t hε] with s hs
  exact ⟨(hB s hs).1, by rw [← ha s hs]; exact (sub_add_cancel _ _).symm⟩

/-- **In a flat region the exponential map is the addition in the chart** (memoir (4), last sentence, and p. 69): if `g` is the
pull-back of the Euclidean metric over `R_r = {|ψ| < r}`, the vectors `t v`, `0 ≤ t ≤ 1`, belong to `Õ` and the segment from
`ψ(q)` to `ψ(q) + Tψ(q) v` lies in the ball of radius `r`, then `exp_q(v) = ψ⁻¹(ψ(q) + Tψ(q) v)`. -/
theorem IsExpOf.eq_chartAdd [T2Space Q] {O : Set (TangentBundle 𝓘(ℝ, E) Q)} {ex : TangentBundle 𝓘(ℝ, E) Q → Q}
    (h : IsExpOf g O ex) (hO : IsOpen O) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hψt : ψ.target = univ)
    (hf : IsFlatOver g ψ r) {q : Q} {v : E} (hq : q ∈ ψ.source)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ray q v t ∈ O)
    (hball : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ q + t • dchart ψ q v‖ < r) :
    ex ⟨q, v⟩ = chartAdd ψ ⟨q, v⟩ := by
  set γ : ℝ → Q := fun s => ex (ray q v s) with hγ
  set b := dchart ψ q v with hb
  set l : ℝ → E := fun s => ψ q + s • b with hl
  have hlc : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have hsc : Continuous ψ.symm := by
    rw [← continuousOn_univ, ← hψt]; exact ψ.continuousOn_symm
  have hray : Continuous (ray q v) := continuous_ray q v
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, γ t = ψ.symm (l t) →
      ∃ a' b' : E, ∀ᶠ s in 𝓝 t, γ s ∈ ψ.source ∧ ψ (γ s) = a' + s • b' := fun t ht hγt => by
    have hs : γ t ∈ ψ.source := by rw [hγt]; exact ψ.map_target (hψt ▸ mem_univ _)
    refine affine_of_geodesicEqIn hψ hf hs (by rw [hγt, ψ.right_inv (hψt ▸ mem_univ _)]; exact hball t ht) ?_
    have hce := (h.geodesic q v t (hseg t ht) ψ hψ hs).continuousAt
    filter_upwards [hray.continuousAt.eventually_mem (hO.mem_nhds (hseg t ht)), hce.eventually_mem (ψ.open_source.mem_nhds hs)] with s h1 h2
    exact h.geodesic q v s h1 ψ hψ h2
  -- the set of the times near which `γ` is the straight line
  set T : Set ℝ := {t | ∀ᶠ s in 𝓝 t, γ s = ψ.symm (l s)} with hT
  have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun t ht => eventually_eventually_nhds.2 ht
  have h0 : γ 0 = q := by simp only [hγ, ray_zero]; exact h.ex_zero q
  have hγc : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt γ t := fun t ht =>
    (h.geodesic q v t (hseg t ht) (chartAt E (γ t)) (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source E _)).continuousAt
  have h0T : (0 : ℝ) ∈ T := by
    have a0 : γ 0 = ψ.symm (l 0) := by simp only [hl, zero_smul, add_zero, h0, ψ.left_inv hq]
    obtain ⟨a', b', he⟩ := hloc 0 ⟨le_rfl, zero_le_one⟩ a0
    have e1 : a' = ψ q := by
      have := he.self_of_nhds.2
      rw [h0, zero_smul, add_zero] at this; exact this.symm
    have e2 : b' = b := by
      have a1 : HasDerivAt (fun s => ψ (γ s)) b' 0 := by
        have : HasDerivAt (fun s : ℝ => a' + s • b') ((1 : ℝ) • b') 0 := ((hasDerivAt_id (0 : ℝ)).smul_const b').const_add a'
        rw [one_smul] at this
        exact this.congr_of_eventuallyEq (he.mono fun s hs => hs.2)
      exact a1.unique (h.velocity q v ψ hψ hq)
    filter_upwards [he] with s hs
    rw [← ψ.left_inv hs.1, hs.2, e1, e2]
  have hcl : closure T ∩ Icc (0 : ℝ) 1 ⊆ T := by
    rintro t ⟨ht, ht1⟩
    have a0 : γ t = ψ.symm (l t) := by
      have hf1 : ∃ᶠ s in 𝓝 t, γ s = ψ.symm (l s) := (mem_closure_iff_frequently.1 ht).mono fun s hs => hs.self_of_nhds
      by_contra hne
      have := ((hγc t ht1).prodMk (hsc.comp hlc).continuousAt).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)
      exact hf1 (this.mono fun s hs => hs)
    obtain ⟨a', b', he⟩ := hloc t ht1 a0
    obtain ⟨U, hU, hUo, htU⟩ := _root_.eventually_nhds_iff.1 he
    obtain ⟨t₁, h1U, h1T⟩ := mem_closure_iff.1 ht U hUo htU
    have e0 : ∀ᶠ s in 𝓝 t₁, a' + s • b' = l s := by
      filter_upwards [hUo.mem_nhds h1U, h1T] with s h1 h2
      rw [← (hU s h1).2, h2, ψ.right_inv (hψt ▸ mem_univ _)]
    have e2 : b' = b := by
      have a1 : HasDerivAt (fun s : ℝ => a' + s • b') ((1 : ℝ) • b') t₁ := ((hasDerivAt_id t₁).smul_const b').const_add a'
      have a2 : HasDerivAt l ((1 : ℝ) • b) t₁ := ((hasDerivAt_id t₁).smul_const b).const_add (ψ q)
      have := a1.unique (a2.congr_of_eventuallyEq e0)
      rwa [one_smul, one_smul] at this
    have e1 : a' = ψ q := by
      have := e0.self_of_nhds
      rw [e2] at this
      exact add_right_cancel this
    filter_upwards [he] with s hs
    rw [← ψ.left_inv hs.1, hs.2, e1, e2]
  have h1 := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).subset_of_closure_inter_subset hTo ⟨0, ⟨le_rfl, zero_le_one⟩, h0T⟩ hcl
    ⟨zero_le_one, le_rfl⟩
  have h2 := (h1 : ∀ᶠ s in 𝓝 (1 : ℝ), γ s = ψ.symm (l s)).self_of_nhds
  simp only [hγ, hl, ray_one, one_smul] at h2
  exact h2

end Flat

/-! ## 3. The exponential map of the flat torus -/

section Torus

variable (Λ : TorusLattice E)

private lemma dchart_torus {x q : TorusQ Λ} (hq : q ∈ (chartAt E x).source) : dchart (chartAt E x) q = ContinuousLinearMap.id ℝ E := by
  have h1 := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, E)) (x := q) (y := x) hq
  rw [torus_tcc Λ (mem_chart_source E q) hq] at h1
  exact h1

/-- **The flat metric of the torus `E / Λ`.** -/
def torusMetric : RiemMetric E (TorusQ Λ) where
  inner _ := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
  symm _ v w := real_inner_comm (F := E) w v
  pos _ v hv := by
    exact real_inner_self_pos.2 (show (v : E) ≠ 0 from hv)
  isVonNBounded _ := isVonNBounded_of_pos (E := E) (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) fun v hv => real_inner_self_pos.2 hv
  contMDiff q₀ := by
    have hq := mem_chart_source E q₀
    have h := (contMDiffOn_flatForm (E := E) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) q₀)).contMDiffAt
      ((chartAt E q₀).open_source.mem_nhds hq)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E q₀).open_source.mem_nhds hq] with q hq'
    refine congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q) ?_
    ext v w
    change Inner.inner ℝ (v : E) (w : E) = Inner.inner ℝ (dchart (chartAt E q₀) q v) (dchart (chartAt E q₀) q w)
    rw [dchart_torus Λ hq']
    rfl

/-- The exponential map `(q, v) ↦ q + [v]` of the torus. -/
def torusExp (x : TangentBundle 𝓘(ℝ, E) (TorusQ Λ)) : TorusQ Λ := x.proj + torusPi Λ (x.2 : E)

private lemma contMDiff_torusPi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (torusPi Λ) := fun w => by
  set x := torusPi Λ w
  set k : E := torusLift Λ x - w with hk
  have h0 : torusPi Λ k = 0 := by rw [hk, map_sub, torus_pi_lift, sub_self]
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (torusChart Λ x).symm (w + k) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x)
      (by change w + k ∈ torusB Λ x; rw [hk, add_sub_cancel]; exact torus_lift_mem Λ x)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun w : E => w + k) w :=
    (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  refine (h1.comp w h2).congr_of_eventuallyEq (Eventually.of_forall fun w' => ?_)
  change _ = torusPi Λ (w' + k)
  rw [map_add, h0, add_zero]

private lemma torusExp_eq {x₀ : TorusQ Λ} {x : TangentBundle 𝓘(ℝ, E) (TorusQ Λ)} (hx : x.proj ∈ (chartAt E x₀).source) :
    torusExp Λ x = torusPi Λ (chartAt E x₀ x.proj + vecCoord (chartAt E x₀) x) := by
  rw [vecCoord, dchart_torus Λ hx, map_add]
  exact congrArg (· + _) (torus_chart_spec Λ x₀ _ hx).2.symm

private lemma contMDiff_torusExp : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (torusExp Λ) := fun x => by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x.proj
  have hO := (isOpen_over (chartAt E x.proj)).mem_nhds (mem_chart_source E x.proj)
  refine (((contMDiff_torusPi Λ) _).comp x (((contMDiffOn_baseCoord he).contMDiffAt hO).add
    ((contMDiffOn_vecCoord he).contMDiffAt hO))).congr_of_eventuallyEq ?_
  filter_upwards [hO] with y hy
  exact torusExp_eq Λ hy

private lemma metricNorm_torus (x : TangentBundle 𝓘(ℝ, E) (TorusQ Λ)) : metricNorm (torusMetric Λ) x = ‖(show E from x.2)‖ :=
  (norm_eq_sqrt_real_inner (show E from x.2)).symm

/-- **The exponential map of the flat torus on the vectors of length `< 1/4`, as a `LocalAddition`.** -/
def torusAddition : LocalAddition E (TorusQ Λ) where
  O := {x | metricNorm (torusMetric Λ) x < 1 / 4}
  isOpen := isOpen_lt (continuous_metricNorm _) continuous_const
  zero_mem q := by change metricNorm _ _ < _; rw [metricNorm_zero]; norm_num
  convex q := convex_metricNorm_lt _ q _
  ex := torusExp Λ
  smooth := (contMDiff_torusExp Λ).contMDiffOn
  ex_zero q := by change q + torusPi Λ 0 = q; rw [map_zero, add_zero]
  deriv_zero q := by
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) q
    have h := (isAdditionAt_chartAdd (E := E) he (mem_chart_source E q)).2.self_of_nhds.2
    refine (h.congr_of_eventuallyEq ?_).mfderiv
    have h2 : ContinuousAt (fun v : E => torusLift Λ q + v) 0 := by fun_prop
    filter_upwards [h2.eventually_mem (show torusB Λ q ∈ 𝓝 (torusLift Λ q + 0) by
      rw [add_zero]; exact Metric.isOpen_ball.mem_nhds (torus_lift_mem Λ q))] with v hv
    rw [torusExp_eq Λ (x₀ := q) (mem_chart_source E q)]; rfl
  embedding q := by
    have ho : IsOpen {v : E | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) (TorusQ Λ)) ∈
        {x : TangentBundle 𝓘(ℝ, E) (TorusQ Λ) | metricNorm (torusMetric Λ) x < 1 / 4}} :=
      (isOpen_lt (continuous_metricNorm (torusMetric Λ)) continuous_const).preimage (continuous_fibre q)
    have : IsTopologicalAddGroup (TorusQ Λ) := inferInstanceAs (IsTopologicalAddGroup (E ⧸ Λ.Λ))
    have h1 : IsOpenMap fun v : E => q + torusPi Λ v := (isOpenMap_add_left q).comp (torus_isOpenMap_pi Λ)
    have h2 : Continuous fun v : E => q + torusPi Λ v := continuous_const.add (torus_continuous_pi Λ)
    refine (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (h2.comp continuous_subtype_val) ?_
      (h1.comp ho.isOpenMap_subtype_val)).isEmbedding
    rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
    have hv' : ‖(v : E)‖ < 1 / 4 := (metricNorm_torus Λ ⟨q, v⟩).symm.trans_lt hv
    have hw' : ‖(w : E)‖ < 1 / 4 := (metricNorm_torus Λ ⟨q, w⟩).symm.trans_lt hw
    exact Subtype.ext (torus_eq_of_close Λ (add_left_cancel hvw) (by linarith [norm_sub_le (v : E) w]))

/-- **`(q, v) ↦ q + [v]` is the exponential map of the flat metric.** -/
theorem isExpOf_torus : IsExpOf (torusMetric Λ) (torusAddition Λ).O (torusAddition Λ).ex := by
  have hc : ∀ (q : TorusQ Λ) (v : E), Continuous fun s : ℝ => torusExp Λ (ray q v s) := fun q v =>
    (contMDiff_torusExp Λ).continuous.comp (continuous_ray q v)
  have key : ∀ (q : TorusQ Λ) (v : E) (t : ℝ), ∃ a : E, ∀ᶠ s in 𝓝 t, torusExp Λ (ray q v s) ∈ (chartAt E (torusExp Λ (ray q v t))).source ∧
      chartAt E (torusExp Λ (ray q v t)) (torusExp Λ (ray q v s)) = a + s • v := fun q v t => by
    set x₀ := torusExp Λ (ray q v t) with hx₀
    set a : E := torusLift Λ x₀ - t • v with ha
    have h1 : torusPi Λ a = q := by
      rw [ha, map_sub, torus_pi_lift, hx₀]; exact add_sub_cancel_right _ _
    have h2 : ContinuousAt (fun s : ℝ => a + s • v) t := by fun_prop
    refine ⟨a, ?_⟩
    filter_upwards [h2.eventually_mem (show torusB Λ x₀ ∈ 𝓝 (a + t • v) by
      rw [ha, sub_add_cancel]; exact Metric.isOpen_ball.mem_nhds (torus_lift_mem Λ x₀))] with s hs
    have h3 : torusExp Λ (ray q v s) = (chartAt E x₀).symm (a + s • v) := by
      change _ = torusPi Λ (a + s • v)
      rw [map_add, h1]; rfl
    rw [h3]
    exact ⟨(chartAt E x₀).map_target hs, (chartAt E x₀).right_inv hs⟩
  have hD : ∀ (a v : E) (t : ℝ), HasDerivAt (fun s : ℝ => a + s • v) v t := fun a v t => by
    have := ((hasDerivAt_id t).smul_const v).const_add a
    rwa [one_smul] at this
  refine IsExpOf.of_exists_chart (torusAddition Λ).ex_zero (fun q v => ⟨(hc q v).continuousAt, ?_⟩) fun q v t _ => ?_
  · obtain ⟨a, h⟩ := key q v 0
    have h0 : torusExp Λ (ray q v 0) = q := by
      rw [ray_zero]; exact (torusAddition Λ).ex_zero q
    rw [h0] at h
    refine ⟨chartAt E q, IsManifold.chart_mem_maximalAtlas q, mem_chart_source E q, ?_⟩
    rw [dchart_torus Λ (mem_chart_source E q)]
    exact (hD a v 0).congr_of_eventuallyEq (h.mono fun s hs => hs.2)
  · obtain ⟨a, h⟩ := key q v t
    set e := chartAt E (torusExp Λ (ray q v t)) with he
    have hat : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (TorusQ Λ) := IsManifold.chart_mem_maximalAtlas _
    refine ⟨e, hat, mem_chart_source E _, (hc q v).continuousAt, ?_, fun w => ?_⟩
    · exact ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt (x := t)
        (f := fun s : ℝ => a + s • v)).congr_of_eventuallyEq (h.mono fun s hs => hs.2)
    · have h1 : deriv (fun s => e (torusExp Λ (ray q v s))) =ᶠ[𝓝 t] fun _ => v := by
        filter_upwards [h.eventually_nhds] with s hs
        exact ((hD a v s).congr_of_eventuallyEq (hs.mono fun s hs => hs.2)).deriv
      have h2 : metricIn (torusMetric Λ) e =ᶠ[𝓝 (e (torusExp Λ (ray q v t)))] fun _ => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
        filter_upwards [e.open_target.mem_nhds (e.map_source h.self_of_nhds.1)] with b hb
        have h3 : dchartSymm e b = ContinuousLinearMap.id ℝ E := by
          ext w
          have := dchart_dchartSymm hat hb w
          rwa [dchart_torus Λ (e.map_target hb)] at this
        ext v w
        rw [metricIn_apply, h3]; rfl
      change metricIn (torusMetric Λ) e (e (torusExp Λ (ray q v t))) (deriv (deriv fun s => e (torusExp Λ (ray q v s))) t) w + _ = _
      have h4 : deriv (deriv fun s => e (torusExp Λ (ray q v s))) t = 0 := by rw [h1.deriv_eq, deriv_const]
      rw [h4]
      change _ + fderiv ℝ (metricIn (torusMetric Λ) e) (e (torusExp Λ (ray q v t))) _ _ _ =
        1 / 2 * fderiv ℝ (metricIn (torusMetric Λ) e) (e (torusExp Λ (ray q v t))) _ _ _
      rw [h2.fderiv_eq, fderiv_const_apply]
      simp

end Torus

/-! ## 4. The projection `π_a` in the coordinates of the discs -/

section Splice

variable {m : ℕ} {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (ψ : nodalPts X → OpenPartialHomeomorph Q E) (u : X.S → Q)
  (β : ℝ → ℝ) (a : X.nodes → ℂ) (η : Section E X)

/-- The section `η` in the positive polar coordinates at `x` and the chart `ψ_{u(x)}`:
`(s, t) ↦ Tψ(u(z)) η(z)`, `z = h_x(s, t)`. -/
def polarReading (x : nodalPts X) (p : ℝ × ℝ) : E := rd (ψ x) (u (𝒟.pos x p)) (η (𝒟.pos x p))

/-- The mean of the averages over the middle circles, `[η]_a` in (2.10). -/
def spliceMean (x : nodalPts X) : E := HolAtlas.vecMean (glLength (a (nodeOf x))) (polarReading 𝒟 ψ u η x) (polarReading 𝒟 ψ u η (partner x))

open Classical in
/-- The formula (2.10) on the disc `D_x`; at `x` it is the mean. -/
def spliceAt (x : nodalPts X) (z : X.S) : E :=
  if z = x.1 then spliceMean 𝒟 ψ u a η x else
    neckFormula β (glLength (a (nodeOf x))) (glTwist (a (nodeOf x))) (spliceMean 𝒟 ψ u a η x) (polarReading 𝒟 ψ u η x)
      (polarReading 𝒟 ψ u η (partner x)) (logE (𝒟.chart x z))

open Classical in
/-- **The splicing projection `π_a η`** of the memoir (p. 68): on the discs `D_x` of the nodal pairs with `a ≠ 0` it is given by
the formula (2.10) in the charts `ψ_{u(x)}`, elsewhere `π_a η = η`. -/
def splicedSection : Section E X := fun z =>
  if h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ 𝒟.cdisk x 1 then rdInv (ψ h.choose) (u z) (spliceAt 𝒟 ψ u β a η h.choose z) else η z

end Splice

/-! ## 5. Good data -/

variable {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

/-- **Memoir Definition 3.6, clauses (1)–(8)**, for the stable map `α = (S, j, M, D, u)`.

The structure is narrower than the text in two places: `u` is of class `C^∞` on all of `S`, also at the nodal points (field `centre`; the
memoir asks for the class `(m + 3, δ_m)` for all `m`); and the coordinates of the closed discs `D_z`, `z ∈ |D| ∪ Σ`, are defined on
neighbourhoods of the discs.  The other conventions are listed at the beginning of the file. -/
structure MemoirDiscs (α : StableMap om m 3 (δ 0)) where
  /-- (1) the stabilization `Σ` -/
  stabSet : Set α.dom.S
  stab : IsStabilization α stabSet
  /-- (1) the family `(a, v) ↦ (S_a, j(a, v), (M ∪ Σ)_a, D_a)`, `(a, v) ∈ O`, `M ∪ Σ` unordered, with its small disk
  structure, whose union of discs is invariant under `G*` -/
  family : LocalFamily (stabSurface α stabSet)
  /-- (1) it is a good uniformizing family (Definition 2.12) for the exponential gluing profile -/
  uniformizing : IsUniformizing .exponential family
  /-- the cut-off function `β` of the gluing (Section 2.4) -/
  β : ℝ → ℝ
  cutoff : IsCutoff β
  /-- (1) the discs `D_z = {|χ_z| ≤ 1}` around the points `z ∈ Σ`, in smooth coordinates `χ_z` with `χ_z(z) = 0` -/
  χ : α.dom.S → OpenPartialHomeomorph α.dom.S ℂ
  χ_smooth : ∀ z ∈ stabSet, IsSmoothChart E2 (χ z)
  χ_mem : ∀ z ∈ stabSet, z ∈ (χ z).source
  χ_zero : ∀ z ∈ stabSet, χ z z = 0
  χ_target : ∀ z ∈ stabSet, closedBall 0 1 ⊆ (χ z).target
  /-- (1) all the discs are mutually disjoint -/
  disc_disjoint : stabSet.PairwiseDisjoint fun z => chartDisc (χ z) 1
  disc_off : ∀ z ∈ stabSet, Disjoint (chartDisc (χ z) 1) family.𝒟.union
  /-- (1) the discs around the points of `Σ` are permuted by the elements of `G*`, where they map `Σ` to `Σ` -/
  disc_invariant : ∀ g : (stabSurface α stabSet).Aut, ∀ z ∈ stabSet, g.1.φ z ∈ stabSet →
    g.1.φ '' chartDisc (χ z) 1 = chartDisc (χ (g.1.φ z)) 1
  /-- (2), (4) the charts `ψ_w : (R(w), w) → (E, 0)`, `w ∈ W = u(|D| ∪ Σ)`, onto `E`, with disjoint closures of the domains; the
  submanifolds `M_w`, `w ∈ u(Σ)`, with `ψ_w(M_w)` a linear subspace and `H_w = T_wM_w` a complement of the image of `T_zu` -/
  T : TargetCharts α stabSet
  /-- (2) `u(D_x) ⊂ R₁(u(x))` for `x ∈ |D|` -/
  nodal_image : ∀ x : nodalPts α.dom, MapsTo α.u (family.𝒟.cdisk x 1) (chartBall (T.chart (α.u x.1)) 1)
  /-- (2) `u(D_z) ⊂ R₁(u(z))` for `z ∈ Σ` -/
  disc_image : ∀ z ∈ stabSet, MapsTo α.u (chartDisc (χ z) 1) (chartBall (T.chart (α.u z)) 1)
  /-- (3) the Riemannian metric; over `R₄(w)` it is the pull-back of the Euclidean metric by `ψ_w` -/
  g : RiemMetric E Q
  flat : ∀ w ∈ sliceValues α stabSet, IsFlatOver g (T.chart w) 4
  /-- (3) the open neighbourhood `Õ` of the zero section, convex in the fibres, and the map `exp`, which is smooth on `Õ` and
  an embedding on each fibre `Õ ∩ T_qQ` -/
  exp : LocalAddition E Q
  /-- (3) `exp` is the exponential map of `g` -/
  isExp : IsExpOf g exp.O exp.ex
  /-- (5) a holomorphic atlas along `u`; it defines the norm of `H^{3,δ₀}_c(S, u^*TQ)` (all choices give equivalent norms) -/
  A : HolAtlas (E := E) α.dom α.u
  centre : IsCentre A δ
  /-- (5) the open `G`-invariant neighbourhood `U` of `0` in `H^{3,δ₀}_c(S, u^*TQ)` -/
  U : Set (centre.sections 0)
  isOpen_U : IsOpen U
  zero_mem_U : 0 ∈ U
  invariant_U : ∀ h : StableMap.Iso α α, ∀ v ∈ U, centre.act h 0 v ∈ U
  /-- (5) the sections `η ∈ U` have their images in `Õ` -/
  inDomain : ∀ v ∈ U, InDomain exp α.u (centre.sec v)
  /-- (6) the concentric subdiscs `SD_z = {|χ_z| ≤ ρ_z}`, `0 < ρ_z < 1`; `G` permutes them -/
  ρ : α.dom.S → ℝ
  ρ_mem : ∀ z ∈ stabSet, ρ z ∈ Ioo (0 : ℝ) 1
  subdisc_invariant : ∀ h : StableMap.Iso α α, ∀ z ∈ stabSet,
    h.φ.φ '' chartDisc (χ z) (ρ z) = chartDisc (χ (h.φ.φ z)) (ρ (h.φ.φ z))
  /-- (7) `u|D_z` is an embedding transversal to `M_{u(z)}`, and `z' ∈ D_z`, `u(z') ∈ M_{u(z)}` only for `z' = z` -/
  slice : ∀ z ∈ stabSet, IsSliceDisc T (χ z) z α.u 1 ∧ ∀ y ∈ chartDisc (χ z) 1, α.u y ∈ T.slice (α.u z) → y = z
  /-- (8) for `η ∈ U` and `z ∈ Σ` the map `f = exp_u(η)` satisfies `f(D_z) ⊂ R₂(u(z))`, `f|D_z` is an embedding transversal to
  `M_{u(z)}`, and `f` meets `M_{u(z)}` on `D_z` in a single point `f(z')`, for a unique `z' ∈ SD_z` -/
  slice_U : ∀ v ∈ U, ∀ z ∈ stabSet, IsSliceDisc T (χ z) z (expMap exp α.u (centre.sec v)) 1 ∧
    MapsTo (expMap exp α.u (centre.sec v)) (chartDisc (χ z) 1) (chartBall (T.chart (α.u z)) 2) ∧
      ∃ y ∈ chartDisc (χ z) (ρ z), expMap exp α.u (centre.sec v) y ∈ T.slice (α.u z) ∧
        ∀ y' ∈ chartDisc (χ z) 1, expMap exp α.u (centre.sec v) y' ∈ T.slice (α.u z) → y' = y

namespace MemoirDiscs

variable {α : StableMap om m 3 (δ 0)} (M : MemoirDiscs α)

/-- The small disk structure, for the surface `(S, j, M, D)` with its ordered marked points. -/
def 𝒟 : SmallDiskStructure α.dom := M.family.𝒟.remark
  (M.family.off_marks.mono_right (by rw [marks_stabSurface]; exact subset_union_left))

/-- The chart of `Q` at the nodal value `u(x)`. -/
def ψ (x : nodalPts α.dom) : OpenPartialHomeomorph Q E := M.T.chart (α.u x.1)

/-- The plumbing parameter `c = e^{-2π(φ(|a|) + iϑ)}` of `o = (a, v)`. -/
def pl (o : M.family.O) : PlumbingPar α.dom := M.family.c .exponential o

lemma agreesOn (o : M.family.O) : M.𝒟.AgreesOn (M.family.𝔡.j o.1.2) := M.family.agreesOn o

/-- The noded surface `(S_a, j(a, v), M_a, D_a)`. -/
abbrev surface (o : M.family.O) : NodalSurface m := M.𝒟.glueC (M.pl o) (M.family.𝔡.j o.1.2) (M.agreesOn o)

/-- The map `⊕_a exp_u(η) : S_a → Q`. -/
def map (o : M.family.O) (η : Section E α.dom) : (M.surface o).S → Q :=
  M.𝒟.gluedMap (M.pl o) M.β M.ψ (expMap M.exp α.u η)

/-- **The tuple `α_{(a, v, η)} = (S_a, j(a, v), M_a, D_a, ⊕_a exp_u(η))`** of Definition 3.6 (9). -/
def member (o : M.family.O) (η : Section E α.dom) : Σ X : NodalSurface m, X.S → Q := ⟨M.surface o, M.map o η⟩

/-- The class in `S_a` of a point `p ∈ S`. -/
def pr (o : M.family.O) (p : α.dom.S) : (M.surface o).S := M.𝒟.proj (M.pl o) p

/-- The space of the triples `(a, v, η)`. -/
abbrev Par : Type := M.family.Param × M.centre.sections 0

/-- **Memoir Definition 3.9, (3.1): the parameter set `O`** of the good uniformizing family: the triples `(a, v, η)` with
`(a, v) ∈ O`, `η ∈ U`, `η(z) ∈ H_{u(z)}` for `z ∈ Σ`, and `π_a η = η`. -/
def params : Set M.Par :=
  {p | p.1 ∈ M.family.O ∧ p.2 ∈ M.U ∧ (∀ z ∈ M.stabSet, (M.centre.sec p.2 z : E) ∈ M.T.tangent (α.u z) (α.u z)) ∧
    splicedSection M.𝒟 M.ψ α.u M.β p.1.1 (M.centre.sec p.2) = M.centre.sec p.2}

end MemoirDiscs

/-- **Memoir Definition 3.6: good data centred at `α = (S, j, M, D, u)`.** -/
structure MemoirData (α : StableMap om m 3 (δ 0)) extends MemoirDiscs α where
  /-- (9) an isomorphism `φ : α_{(a, v, η)} → α_{(a', v', η')}`, `(a, v), (a', v') ∈ O`, `η, η' ∈ U`, satisfies
  `φ(SD_z) ⊂ D_{g(z)}`, `z ∈ Σ`, for some `g ∈ G` -/
  iso_disc : ∀ (o o' : family.O), ∀ v ∈ U, ∀ v' ∈ U,
    ∀ φ : (toMemoirDiscs.surface o).Iso (toMemoirDiscs.surface o'),
      (∀ ζ, toMemoirDiscs.map o' (centre.sec v') (φ.φ ζ) = toMemoirDiscs.map o (centre.sec v) ζ) →
        ∃ h : StableMap.Iso α α, ∀ z ∈ stabSet,
          φ.φ '' (toMemoirDiscs.pr o '' chartDisc (χ z) (ρ z)) ⊆ toMemoirDiscs.pr o' '' chartDisc (χ (h.φ.φ z)) 1
  /-- (10) if moreover `φ((M ∪ Σ)_a) = (M ∪ Σ)_{a'}`, then `φ = g_a` for some `g ∈ G`, and `(a', v') = g ∗ (a, v)` -/
  iso_canonical : ∀ (o o' : family.O), ∀ v ∈ U, ∀ v' ∈ U,
    ∀ φ : (toMemoirDiscs.surface o).Iso (toMemoirDiscs.surface o'),
      (∀ ζ, toMemoirDiscs.map o' (centre.sec v') (φ.φ ζ) = toMemoirDiscs.map o (centre.sec v) ζ) →
        φ.φ '' (toMemoirDiscs.pr o '' (range α.dom.marked ∪ stabSet)) = toMemoirDiscs.pr o' '' (range α.dom.marked ∪ stabSet) →
          ∃ h : StableMap.Iso α α, o' = stabAut stab.toIsPartialStabilization h • o ∧
            ∀ p ∈ toMemoirDiscs.𝒟.dom (toMemoirDiscs.pl o), φ.φ (toMemoirDiscs.pr o p) = toMemoirDiscs.pr o' (h.φ.φ p)

/-! ## 6. An example -/

section Example

variable [CompactSpace Q] [T2Space Q]

/-- **Good data in the sense of Definition 3.6 for a constant map**: if `u` is constant, `S` has no nodal points and `Σ = ∅` is
a stabilization, then for every metric `g` and every exponential map `L` of `g` there are good data centred at `α` with this
exponential map.  Here `|D| ∪ Σ = ∅`, so that the clauses on the discs and on the charts are empty; the other clauses are not. -/
theorem exists_memoirData_of_const {α : StableMap om m 3 (δ 0)} (hu : ∀ z z', α.u z = α.u z') (hD : α.dom.nodalPts = ∅)
    (hA : IsStabilization α ∅) {g : RiemMetric E Q} {L : LocalAddition E Q} (hL : IsExpOf g L.O L.ex) (h0 : 0 < δ 0)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) : ∃ M : MemoirData α, M.g = g ∧ M.exp = L := by
  have hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u := by
    rcases isEmpty_or_nonempty α.dom.S with h | ⟨⟨z⟩⟩
    · exact fun z => h.elim z
    · rw [show α.u = fun _ => α.u z from funext fun z' => hu z' z]; exact contMDiff_const
  obtain ⟨D, hS⟩ := exists_goodData_of_stab (prop_2_7 Unit) (theorem_2_13 Unit) α hus h0 hmono hlt hA
  have hz : ∀ z ∈ D.stabSet, False := fun z hz => by rw [hS] at hz; exact hz
  have hx : ∀ x : nodalPts α.dom, False := fun x => by
    have h : x.1 ∈ α.dom.nodalPts := x.2
    rw [hD] at h; exact h
  have hw : ∀ w ∈ sliceValues α D.stabSet, False := by
    rintro _ ⟨z, h | h, -⟩
    · exact hx ⟨z, h⟩
    · exact hz z h
  -- the neighbourhood `U`
  have hsub : Tendsto (fun v : D.centre.sections 0 => v.1) (𝓝 0) (𝓝 (0 : _)) :=
    (continuous_subtype_val (p := fun x => x ∈ D.A.sectionSpace δ D.centre.pos.le D.centre.mono)).tendsto (0 : D.centre.sections 0)
  have e1 : ∀ᶠ v in 𝓝 (0 : D.centre.sections 0), InDomain L α.u (D.centre.sec v) :=
    (hsub.eventually (HolAtlas.eventually_vecAt_mem (A := D.A) (h0 := D.centre.pos.le)
      (hmono := D.centre.mono) α.continuous L.isOpen fun z => L.zero_mem _)).mono fun v hv =>
        hv _ (D.centre.isContSection_sec v) (D.centre.isRep_sec v)
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 e1
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  let U : Set (D.centre.sections 0) := ⋂ h : StableMap.Iso α α, D.centre.act h 0 ⁻¹' V
  have hUV : ∀ v ∈ U, v ∈ V := fun v hv => by
    have h4 : D.centre.act (1 : StableMap.Iso α α) 0 v ∈ V := mem_iInter.1 hv 1
    have h5 : D.centre.act (1 : StableMap.Iso α α) 0 v = v := D.centre.push_refl v
    rwa [h5] at h4
  let M : MemoirDiscs α :=
    { stabSet := D.stabSet
      stab := D.stab
      family := D.family
      uniformizing := D.uniformizing
      β := stdCutoff
      cutoff := isCutoff_stdCutoff
      χ := D.κ
      χ_smooth := fun z h => (hz z h).elim
      χ_mem := fun z h => (hz z h).elim
      χ_zero := fun z h => (hz z h).elim
      χ_target := fun z h => (hz z h).elim
      disc_disjoint := fun z h => (hz z h).elim
      disc_off := fun z h => (hz z h).elim
      disc_invariant := fun _ z h => (hz z h).elim
      T := D.T
      nodal_image := fun x => (hx x).elim
      disc_image := fun z h => (hz z h).elim
      g := g
      flat := fun w h => (hw w h).elim
      exp := L
      isExp := hL
      A := D.A
      centre := D.centre
      U := U
      isOpen_U := isOpen_iInter_of_finite fun h => hVo.preimage (D.centre.act h 0).continuous
      zero_mem_U := mem_iInter.2 fun h => by rw [mem_preimage, map_zero]; exact h0V
      invariant_U := fun h v hv => mem_iInter.2 fun h' => by
        have h4 : D.centre.act (h' * h) 0 v ∈ V := mem_iInter.1 hv (h' * h)
        have h5 : D.centre.act (h' * h) 0 v = D.centre.act h' 0 (D.centre.act h 0 v) :=
          D.centre.push_trans D.centre D.centre h.φ h.comm h'.φ h'.comm v
        rwa [h5] at h4
      inDomain := fun v hv => hV v (hUV v hv)
      ρ := fun _ => 1 / 2
      ρ_mem := fun z h => (hz z h).elim
      subdisc_invariant := fun _ z h => (hz z h).elim
      slice := fun z h => (hz z h).elim
      slice_U := fun _ _ z h => (hz z h).elim }
  refine ⟨{ toMemoirDiscs := M, iso_disc := fun o o' v _ v' _ φ _ => ⟨1, fun z h => (hz z h).elim⟩, iso_canonical := ?_ }, rfl, rfl⟩
  intro o o' v _ v' _ φ _ hS'
  let φ' : MarkedSurface.Iso (D.family.surf .exponential o) (D.family.surf .exponential o') :=
    ⟨⟨φ.φ, φ.holo, fun i => i.elim0, φ.nodes⟩, fun _ => hS'⟩
  obtain ⟨h, h1, h2⟩ := D.uniformizing.iso o o' φ'
  have hdom : ∀ (o : D.family.O) p, p ∈ M.𝒟.dom (M.pl o) := fun o p x => (hx x).elim
  have hm : ∀ i, h.1.φ (α.dom.marked i) = α.dom.marked i := fun i => by
    have a1 : φ.φ (M.pr o (α.dom.marked i)) = M.pr o' (h.1.φ (α.dom.marked i)) := h2 _ (hdom o _)
    have a2 : φ.φ (M.pr o (α.dom.marked i)) = M.pr o' (α.dom.marked i) := φ.marked i
    rcases (proj_eq_iff (hdom o' _) (hdom o' _)).1 (a1.symm.trans a2) with h3 | ⟨x, -⟩
    · exact h3
    · exact (hx x).elim
  exact ⟨⟨⟨h.1.φ, h.1.holo, hm, h.1.nodes⟩, fun z => hu _ _⟩, h1, fun p hp => h2 p hp⟩

/-- **An example**: good data in the sense of Definition 3.6 for the constant maps `S² → T^{2n}` with three marked points and the
exponential map `(q, v) ↦ q + [v]` of the flat torus. -/
theorem exists_memoirData_torus (n : ℕ) (q : StdTorus n) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) :
    ∃ M : MemoirData (δ := δ) (stdTorusConst n q 3 (δ 0)), M.g = torusMetric (stdLattice n) ∧ M.exp = torusAddition (stdLattice n) :=
  have : CompactSpace (StdTorus n) := (stdLattice_cocompact n).compactSpace
  exists_memoirData_of_const (fun _ _ => rfl) (eq_empty_of_forall_notMem fun _ ⟨_, hp, _⟩ => hp)
    (isStabilization_empty sphere3_not_unstable) (isExpOf_torus _) h0 hmono hlt

end Example

end GWMemoir.General

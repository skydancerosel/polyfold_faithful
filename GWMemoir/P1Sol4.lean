import GWMemoir.P1Sol3
import GWMemoir.AreaQInj

/-!
# Holomorphic maps `S → S²`: constant or open on each component

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 8): solutions of
`∂̄ u = 0`.

Read in holomorphic charts a holomorphic map is a holomorphic function, so near a point it is
constant, or it is open there with non-vanishing derivative off the point.

* `P1soLC`, `P1soNC`, **`p1so_local`**: the local alternative; `p1so_local_inj`: `u` is injective
  near a point where the differential is injective; `p1so_inj_Du`: an injective holomorphic map has
  injective differential.
* **`p1so_component`**: on a component of `S` the map is constant, or it is open with isolated
  critical points; then the critical points are finite in number (`p1so_crit_finite`) and the map is
  onto `S²` (`p1so_surj`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Complex (I)

noncomputable section

namespace GWMemoir

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

/-! ## 1. The local alternative -/

/-- `u` is constant near `x`. -/
def P1soLC (X : NodalSurface m) (u : X.S → S2) (x : X.S) : Prop := ∀ᶠ y in 𝓝 x, u y = u x

/-- `u` is open at `x`, and near `x`, off `x`, the differential of `u` is injective. -/
structure P1soNC (X : NodalSurface m) (u : X.S → S2) (x : X.S) : Prop where
  opn : 𝓝 (u x) ≤ map u (𝓝 x)
  reg : ∀ᶠ y in 𝓝[≠] x, Injective (p1soDu X u y)

lemma p1so_Du_of_LC {x : X.S} (h : P1soLC X u x) : p1soDu X u x = 0 := by
  have : u =ᶠ[𝓝 x] fun _ => u x := h
  rw [p1soDu, this.mfderiv_eq, mfderiv_const]
  rfl

lemma p1so_not_inj_of_LC {x : X.S} (h : P1soLC X u x) : ¬Injective (p1soDu X u x) := fun hi => by
  have h1 : (areaE 0 : E2) = 0 := hi (by rw [p1so_Du_of_LC h]; rfl)
  have := congrArg (fun w : E2 => w 0) h1
  simp [areaE] at this

/-- The charts at a point: a holomorphic chart `φ` of `S` at `x` and a chart `σ_s` of `S²` at
`u(x)`, with an open set on which `u` is read in them. -/
lemma p1so_charts (hu : P1soHol X u) (x : X.S) :
    ∃ (φ : OpenPartialHomeomorph X.S ℂ) (s : ℝ) (hs : s ^ 2 = 1) (V : Set ℂ),
      P1soHolChart X φ ∧ x ∈ φ.source ∧ IsOpen V ∧ φ x ∈ V ∧ V ⊆ φ.target ∧
        (∀ z ∈ V, u (φ.symm z) ∈ (holChart s hs).source) ∧
        DifferentiableOn ℂ (p1soRead φ hs u) V := by
  obtain ⟨φ, hφ, hx, -⟩ := p1so_exists_holChart X x
  obtain ⟨s, hs, hm⟩ : ∃ (s : ℝ) (hs : s ^ 2 = 1), u x ∈ (holChart s hs).source := by
    rcases p1cls_mem_source_or (u x) with h | h
    exacts [⟨1, _, h⟩, ⟨-1, _, h⟩]
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu.smooth x).continuousAt
  refine ⟨φ, s, hs, φ.target ∩ φ.symm ⁻¹' (u ⁻¹' (holChart s hs).source), hφ, hx,
    φ.symm.isOpen_inter_preimage ((holChart s hs).open_source.preimage huc),
    ⟨φ.map_source hx, by rw [mem_preimage, φ.left_inv hx]; exact hm⟩, inter_subset_left,
    fun z hz => hz.2, fun z hz => ?_⟩
  exact (p1so_read_differentiableAt hφ hs hz.1
    ((hu.smooth _).mdifferentiableAt (by simp)) hz.2 (hu.holo _)).differentiableWithinAt

section Read

variable {φ : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X φ) {s : ℝ} (hs : s ^ 2 = 1)
  {z : ℂ}

include h

/-- The differential of `u` is injective where the derivative of the reading is not zero. -/
lemma p1so_inj_of_deriv (hu : P1soHol X u) (hz : z ∈ φ.target)
    (hm : u (φ.symm z) ∈ (holChart s hs).source) (hd : deriv (p1soRead φ hs u) z ≠ 0) :
    Injective (p1soDu X u (φ.symm z)) := by
  have hdiff := (hu.smooth (φ.symm z)).mdifferentiableAt (by simp)
  have hf := p1so_read_fderiv h hs hz hdiff hm
  have hg := (p1so_read_differentiableAt h hs hz hdiff hm (hu.holo _))
  have e := (hg.hasFDerivAt.restrictScalars ℝ).unique hf
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T (X.areaMD φ (φ.symm z) v)) e
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply] at h1
  rw [h.Dsymm_D hz, hv, map_zero] at h1
  have h2 : fderiv ℂ (p1soRead φ hs u) z (X.areaMD φ (φ.symm z) v) =
      X.areaMD φ (φ.symm z) v * deriv (p1soRead φ hs u) z := by
    rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h2] at h1
  have h3 := (mul_eq_zero.1 h1).resolve_right hd
  rw [← h.Dsymm_D hz v, h3, map_zero]

/-- The converse. -/
lemma p1so_deriv_of_inj (hu : P1soHol X u) (hz : z ∈ φ.target)
    (hm : u (φ.symm z) ∈ (holChart s hs).source) (hi : Injective (p1soDu X u (φ.symm z))) :
    deriv (p1soRead φ hs u) z ≠ 0 := by
  intro hd
  have hdiff := (hu.smooth (φ.symm z)).mdifferentiableAt (by simp)
  have hf := p1so_read_fderiv h hs hz hdiff hm
  have hg := (p1so_read_differentiableAt h hs hz hdiff hm (hu.holo _))
  have e := (hg.hasFDerivAt.restrictScalars ℝ).unique hf
  have h1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) e
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply] at h1
  rw [fderiv_apply_one_eq_deriv, hd] at h1
  have hi1 := injective_DsigS s hs (holChart s hs (u (φ.symm z)))
  rw [(holChart s hs).left_inv hm] at hi1
  have h2 : p1soDu X u (φ.symm z) (P1soHolChart.Dsymm φ z 1) = 0 :=
    hi1 (h1.symm.trans (map_zero _).symm)
  have h3 : P1soHolChart.Dsymm φ z 1 = 0 := hi (h2.trans (map_zero _).symm)
  have h4 := h.D_Dsymm hz 1
  rw [h3, map_zero] at h4
  exact zero_ne_one h4

end Read

/-- **The local alternative**: a holomorphic map is constant near `x`, or it is open at `x` with
injective differential near `x` off `x`. -/
theorem p1so_local (hu : P1soHol X u) (x : X.S) : P1soLC X u x ∨ P1soNC X u x := by
  obtain ⟨φ, s, hs, V, hφ, hx, hVo, hxV, hVt, hVm, hd⟩ := p1so_charts hu x
  set g := p1soRead φ hs u with hg
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu.smooth x).continuousAt
  have hga : AnalyticAt ℂ g (φ x) := hd.analyticAt (hVo.mem_nhds hxV)
  have hφc : ContinuousAt φ x := φ.continuousAt hx
  have hxx : φ.symm (φ x) = x := φ.left_inv hx
  have hVn : ∀ᶠ y in 𝓝 x, y ∈ φ.source ∧ φ y ∈ V :=
    Filter.Eventually.and (φ.open_source.mem_nhds hx)
      (hφc.preimage_mem_nhds (hVo.mem_nhds hxV))
  have hrec : ∀ y, y ∈ φ.source ∧ φ y ∈ V → u y = (holChart s hs).symm (g (φ y)) := by
    rintro y ⟨h1, h2⟩
    have := hVm _ h2
    rw [φ.left_inv h1] at this
    simp only [hg, p1soRead, φ.left_inv h1]
    exact ((holChart s hs).left_inv this).symm
  rcases hga.eventually_constant_or_nhds_le_map_nhds with hc | ho
  · left
    filter_upwards [hVn, hφc.eventually hc] with y hy hy2
    rw [hrec y hy, hy2, ← hrec x hVn.self_of_nhds]
  · by_cases hLC : ∀ᶠ z in 𝓝 (φ x), deriv g z = 0
    · left
      obtain ⟨r, hr, hr2⟩ := Metric.eventually_nhds_iff_ball.1 (hLC.and (hVo.mem_nhds hxV))
      have hconst : ∀ z ∈ ball (φ x) r, g z = g (φ x) := fun z hz =>
        (convex_ball (φ x) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
          (hd.mono fun z hz => (hr2 z hz).2) (fun z hz => by
            rw [fderivWithin_of_isOpen isOpen_ball hz]
            ext1
            rw [fderiv_apply_one_eq_deriv, (hr2 z hz).1]; rfl) hz (mem_ball_self hr)
      filter_upwards [hVn, hφc.preimage_mem_nhds (ball_mem_nhds _ hr)] with y hy hy2
      rw [hrec y hy, hconst _ hy2, ← hrec x hVn.self_of_nhds]
    · right
      refine ⟨?_, ?_⟩
      · have h1 : map ((holChart s hs).symm) (𝓝 (g (φ x))) = 𝓝 (u x) := by
          rw [(holChart s hs).symm.map_nhds_eq (mem_univ _), ← hrec x hVn.self_of_nhds]
        have h2 : map φ.symm (𝓝 (φ x)) = 𝓝 x := by
          rw [φ.symm.map_nhds_eq (φ.map_source hx), hxx]
        rw [← h1, ← h2, map_map]
        refine (map_mono ho).trans (le_of_eq ?_)
        rw [map_map]
        refine Filter.map_congr ?_
        filter_upwards [hVo.mem_nhds hxV] with z hz
        exact (holChart s hs).left_inv (hVm z hz)
      · have hne : ∀ᶠ z in 𝓝[≠] (φ x), deriv g z ≠ 0 :=
          hga.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left hLC
        have ht : Tendsto φ (𝓝[≠] x) (𝓝[≠] (φ x)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hφc.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hx),
            self_mem_nhdsWithin] with y hy hne h
          exact hne (φ.injOn hy hx h)
        filter_upwards [ht.eventually hne, mem_nhdsWithin_of_mem_nhds hVn] with y h1 h2
        have := p1so_inj_of_deriv hφ hs hu (hVt h2.2) (hVm _ h2.2) h1
        rwa [φ.left_inv h2.1] at this

/-- `u` is injective near a point where its differential is injective. -/
theorem p1so_local_inj (hu : P1soHol X u) {x : X.S} (hi : Injective (p1soDu X u x)) :
    ∃ U : Set X.S, IsOpen U ∧ x ∈ U ∧ InjOn u U := by
  obtain ⟨φ, s, hs, V, hφ, hx, hVo, hxV, hVt, hVm, hd⟩ := p1so_charts hu x
  set g := p1soRead φ hs u with hg
  have hga : AnalyticAt ℂ g (φ x) := hd.analyticAt (hVo.mem_nhds hxV)
  have hxx : φ.symm (φ x) = x := φ.left_inv hx
  have hdg : deriv g (φ x) ≠ 0 := p1so_deriv_of_inj hφ hs hu (hVt hxV) (hVm _ hxV)
    (by rw [hxx]; exact hi)
  have hst := hga.hasStrictDerivAt.hasStrictFDerivAt_equiv hdg
  set e := hst.toOpenPartialHomeomorph g with he
  refine ⟨φ.source ∩ φ ⁻¹' (e.source ∩ V),
    φ.isOpen_inter_preimage (e.open_source.inter hVo),
    ⟨hx, hst.mem_toOpenPartialHomeomorph_source, hxV⟩, fun y hy y' hy' h => ?_⟩
  have h1 : g (φ y) = g (φ y') := by
    simp only [hg, p1soRead]; rw [φ.left_inv hy.1, φ.left_inv hy'.1, h]
  exact φ.injOn hy.1 hy'.1 (e.injOn hy.2.1 hy'.2.1 h1)

/-- **An injective holomorphic map has injective differential.** -/
theorem p1so_inj_Du (hu : P1soHol X u) {O : Set X.S} (hO : IsOpen O) (hi : InjOn u O) {x : X.S}
    (hx : x ∈ O) : Injective (p1soDu X u x) := by
  obtain ⟨φ, s, hs, V, hφ, hxs, hVo, hxV, hVt, hVm, hd⟩ := p1so_charts hu x
  have hxx : φ.symm (φ x) = x := φ.left_inv hxs
  have hW : φ.target ∩ φ.symm ⁻¹' O ∩ V ∈ 𝓝 (φ x) :=
    inter_mem ((φ.symm.isOpen_inter_preimage hO).mem_nhds ⟨φ.map_source hxs, by
      rw [mem_preimage, hxx]; exact hx⟩) (hVo.mem_nhds hxV)
  have h1 := areaQ_deriv_ne_zero (hd.analyticAt (hVo.mem_nhds hxV)) hW fun z hz z' hz' h => by
    have h2 := (holChart s hs).injOn (hVm z hz.2) (hVm z' hz'.2) h
    exact φ.symm.injOn hz.1.1 hz'.1.1 (hi hz.1.2 hz'.1.2 h2)
  have := p1so_inj_of_deriv hφ hs hu (hVt hxV) (hVm _ hxV) h1
  rwa [hxx] at this

/-! ## 2. The alternative on a component -/

/-- A surface has no isolated points. -/
lemma p1so_neBot (X : NodalSurface m) (x : X.S) : (𝓝[≠] x).NeBot := by
  obtain ⟨φ, -, hx, -⟩ := p1so_exists_holChart X x
  have ht : Tendsto φ.symm (𝓝[≠] (φ x)) (𝓝[≠] x) := by
    have hz := φ.map_source hx
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := φ.continuousAt_symm hz
      rw [ContinuousAt, φ.left_inv hx] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds hz),
        self_mem_nhdsWithin] with y hy hne h
      exact hne (by rw [mem_singleton_iff, ← mem_singleton_iff.1 h, φ.right_inv hy])
  exact ht.neBot

lemma P1soNC.not_LC {x : X.S} (h : P1soNC X u x) : ¬P1soLC X u x := fun hc => by
  have := p1so_neBot X x
  have h1 : ∀ᶠ y in 𝓝[≠] x, P1soLC X u y := by
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [eventually_eventually_nhds.2 hc] with z hz
    rw [P1soLC, hz.self_of_nhds]; exact hz
  obtain ⟨y, h2, h3⟩ := (h1.and h.reg).exists
  exact p1so_not_inj_of_LC h2 h3

lemma P1soHol.continuous (hu : P1soHol X u) : Continuous u :=
  continuous_iff_continuousAt.2 fun x => (hu.smooth x).continuousAt

/-- **Constant or open**: on the component of `x` a holomorphic map is constant, or it is open with
isolated critical points at every point. -/
theorem p1so_component (hu : P1soHol X u) (x : X.S) :
    (∀ y ∈ connectedComponent x, u y = u x) ∨ ∀ y ∈ connectedComponent x, P1soNC X u y := by
  set L : Set X.S := {y | P1soLC X u y} with hL
  have hLo : IsOpen L := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [eventually_eventually_nhds.2 (show ∀ᶠ z in 𝓝 y, u z = u y from hy)] with z hz
    change P1soLC X u z
    rw [P1soLC, hz.self_of_nhds]; exact hz
  have hLc : IsOpen Lᶜ := isOpen_iff_mem_nhds.2 fun y hy => by
    have hN := (p1so_local hu y).resolve_left hy
    have h1 := eventually_nhdsWithin_iff.1 hN.reg
    filter_upwards [h1] with z hz
    by_cases h : z = y
    · rw [h]; exact hy
    · exact fun hzL => p1so_not_inj_of_LC hzL (hz h)
  have hcl : IsClopen L := ⟨isOpen_compl_iff.1 hLc, hLo⟩
  by_cases hx : x ∈ L
  · left
    have hC : IsClopen (L ∩ u ⁻¹' {u x}) := by
      refine ⟨hcl.1.inter (isClosed_singleton.preimage hu.continuous),
        isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
      have h1 : ∀ᶠ z in 𝓝 y, u z = u y := hy.1
      filter_upwards [hLo.mem_nhds hy.1, h1] with z hz hz2
      exact ⟨hz, hz2.trans hy.2⟩
    exact fun y hy => (hC.connectedComponent_subset ⟨hx, rfl⟩ hy).2
  · right
    exact fun y hy => (p1so_local hu y).resolve_left
      (hcl.compl.connectedComponent_subset hx hy)

/-- **The critical points on a non-constant component are finite in number.** -/
theorem p1so_crit_finite {K : Set X.S} (hK : IsCompact K) (h : ∀ y ∈ K, P1soNC X u y) :
    (K ∩ {y | ¬Injective (p1soDu X u y)}).Finite := by
  have key : ∀ y ∈ K, ∃ t ∈ 𝓝[K] y, (t ∩ {y | ¬Injective (p1soDu X u y)}).Finite := by
    intro y hy
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 (h y hy).reg),
      (finite_singleton y).subset fun z hz => ?_⟩
    by_contra hne
    exact hz.2 (hz.1 hne)
  exact hK.induction_on (p := fun s => (s ∩ {y | ¬Injective (p1soDu X u y)}).Finite)
    (by simp) (fun s t hst ht => ht.subset (inter_subset_inter_left _ hst))
    (fun s t hs ht => by rw [union_inter_distrib_right]; exact hs.union ht) key

/-- A map which is open at every point of an open set `O` maps open subsets of `O` to open
sets. -/
lemma p1so_isOpen_image {O : Set X.S} (h : ∀ y ∈ O, P1soNC X u y) {V : Set X.S} (hV : IsOpen V)
    (hVO : V ⊆ O) : IsOpen (u '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (h y (hVO hy)).opn (image_mem_map (hV.mem_nhds hy))

/-- **A non-constant holomorphic map is onto on its component.** -/
theorem p1so_surj (hu : P1soHol X u) (x : X.S) (h : ∀ y ∈ connectedComponent x, P1soNC X u y) :
    u '' connectedComponent x = univ := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have h1 : IsOpen (u '' connectedComponent x) :=
    p1so_isOpen_image h isOpen_connectedComponent le_rfl
  have h2 : IsClosed (u '' connectedComponent x) :=
    (isClosed_connectedComponent.isCompact.image hu.continuous).isClosed
  exact IsClopen.eq_univ ⟨h2, h1⟩ ⟨u x, x, mem_connectedComponent, rfl⟩

end GWMemoir

import GWMemoir.P1OrSm2Sign
import Polyfold.Chapter15.CanonicalLiftContinuityLocalKer
import Polyfold.Chapter15.CylinderFrameConventionLocalRestr

/-!
# Positive frames read in any chart, and orientations carried by a local strong bundle isomorphism

HWZ, *Applications of Polyfold Theory I* (Mem. AMS 248, no. 1179), Theorem 1.12 (p. 9); read
through the 2021 book, Definition 6.6.16 (p. 225), Theorem 6.6.17 and the remarks after it,
Theorem 15.4.1 and Definition 15.4.2 (pp. 701–702).

## Positive frames in any chart (generic)

`p1k_mem_frames_iff` (`GWMemoir.P1OrSm2Sign`) reads the positive frames of a sheet of a structure
described by kernels for `Λ₀` in a chart whose domain lies in the domain `O` of the structure.
Here the chart is arbitrary: the reading is carried to the chart restricted to `O` by the tangent
map of the transition (`tangentOrAt_toChartOr`, `chartVec_eq_scDeriv_transition`).

* `p1o4_finrank_linKer`: in a chart with domain in `O`, `dim ker f'(y) = dim Mᵢ`.
* `p1o4_chartVec_mem_linKer`: the chart vectors of `T_yMᵢ` lie in `ker f'(y)`, in any chart.
* **`p1o4_isPos_of_chartPt`**, **`p1o4_isPos_of_chart`**: a frame `v` of `T_yMᵢ` is positive for
  the orientation of the sheet as soon as, in some chart point at `y`, its chart vectors lie in
  `ker f'(y)` and their wedge spans the tangent orientation of `o_y` read there.

## Rays of wedges

* `p1o4_ray_map_wedge`, `p1o4_ray_chain`: `λ(e)[u₁ ∧ … ∧ uₙ] = [e u₁ ∧ … ∧ e uₙ]`, also through
  three isomorphisms.

## Orientations carried by a local strong bundle isomorphism `L` (generic)

For `f = Ψ ∘ f' ∘ ϕ` on `U` and `ϕ(a) = x`:

* `p1o4_linKer_mpullPt`: `ker f'(x)` read in a chart point `p` of `B'` is `ker f(a)` read in the
  chart point `L.mpullPt p` of `B` (the same subspace of the same model).
* `p1o4_tangentOr_morPull`, **`p1o4_tangentOr_mpullPt`**: the tangent orientation of
  `L.orxViaAt o'` read in `L.mpullPt p` is that of `o'` read in `p`.
* `p1o4_orxVia_eq`: `orxVia` and `orxViaAt` agree.
* **`p1o4_tangentOr_chain`**: with a further chart point `p₁` of `B'` in which `o'` reads as
  `λ(e₁)[u₁ ∧ … ∧ uₙ]`, the tangent orientation of `L.orxViaAt o'` in `L.mpullPt p` is the ray of
  the wedge of the vectors `T(e₁ uₖ)`.

## Restricted chart points

* `p1o4_linKer_restr`, `p1o4_coe_tangentKerEquiv_restr`: restricting a chart point to an open set
  keeps `ker f'(x)`, and the kernel isomorphism is the identity in the model.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.EpGroupoid MPolyfold StrongRetr

/-! ## 1. Positive frames read in any chart -/

section Kernel

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.Obj}

/-- Wedges of equal families are equal. -/
lemma p1o4_wedge_congr {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ} {v v' : Fin k → M}
    (h : v = v') (hk : k = finrank ℝ M) (hk' : k = finrank ℝ M) : wedge v hk = wedge v' hk' := by
  subst h; rfl

/-- Rays of equal nonzero vectors are equal. -/
lemma p1o4_ray_congr {M : Type*} [AddCommGroup M] [Module ℝ M] {a b : M} (h : a = b)
    (ha : a ≠ 0) (hb : b ≠ 0) : rayOfNeZero ℝ a ha = rayOfNeZero ℝ b hb := by
  subst h; rfl

/-- **For `Λ₀` all sheets coincide**: the local sections are the zero section on `O ⊇ U`, so
`Mᵢ = {z ∈ U | f(z) = 0}` for every `i`. -/
theorem p1o4_M_eq (K : KernelBranching A f (zeroMultisection A) x) (i j : K.ι) :
    K.M i = K.M j := by
  rw [K.M_eq, K.M_eq]
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, h.trans ?_⟩
    rw [kernelBranching_sAll_eq_fiberZero K _ (K.U_subset hz),
      kernelBranching_sAll_eq_fiberZero K _ (K.U_subset hz)]
  · rintro ⟨hz, h⟩
    refine ⟨hz, h.trans ?_⟩
    rw [kernelBranching_sAll_eq_fiberZero K _ (K.U_subset hz),
      kernelBranching_sAll_eq_fiberZero K _ (K.U_subset hz)]

/-- **`dim ker f'(y) = dim Mᵢ`** in any chart at `y ∈ Mᵢ` whose domain lies in `O` (the kernel is
the set of chart vectors of `T_yMᵢ`, `tangent_eq`). -/
theorem p1o4_finrank_linKer (hf : A.B.IsScFredholmSection f)
    (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i)
    {c : StrongBundleChart A.X.PObj A.P} (hc : A.B.IsChart c) (hyc : y ∈ c.φ.source)
    (hsub : c.φ.source ⊆ K.O) :
    finrank ℝ (c.linKer f (chartPtOf c hc hyc (K.smooth i y hy)).z) = K.dim i := by
  set p := chartPtOf c hc hyc (K.smooth i y hy) with hp
  obtain ⟨N', hN', -, hn⟩ := exists_submodule_chartVec_image c.isChart
    (K.isSubmanifoldOfDim i).1 ((K.isSubmanifoldOfDim i).2 y hy) hyc
  have h := (kerSet_eq_coe_map_ker hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hy)).symm.trans
    ((K.tangent_eq i y hy c hc hsub hyc p.z p.toBase_z).symm.trans hN'.symm)
  rw [p1k_subOp_eq hf K hy p hsub, p.map_ker_linZero hf (p1k_isZeroAt K hy)] at h
  exact (congrArg (fun N : Submodule ℝ (c.φ.model.E 0) => finrank ℝ N)
    (SetLike.coe_injective h)).trans hn

/-- **The chart vectors of the tangent vectors of a sheet lie in `ker f'(y)`** in every chart
point at `y ∈ Mᵢ` (`tangent_eq` in the chart restricted to `O`, carried by the tangent map of the
transition). -/
theorem p1o4_chartVec_mem_linKer (hf : A.B.IsScFredholmSection f)
    (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i)
    (q : ChartPoint A.B y) {α : A.X.PObj.TangentSpace}
    (hα : α ∈ A.X.PObj.submanifoldTangent (K.M i) y) :
    chartVec q.c.isChart α ∈ q.c.linKer f q.z := by
  have hys := K.smooth i y hy
  have hx0 := p1k_isZeroAt K hy
  obtain ⟨c', hc', hyc', hsub⟩ : ∃ c' : StrongBundleChart A.X.PObj A.P, A.B.IsChart c' ∧
      y ∈ c'.φ.source ∧ c'.φ.source ⊆ K.O :=
    ⟨q.c.restrictInter K.isOpen_O, q.isChart.restrictInter K.isOpen_O,
      ⟨q.mem_source, K.mem_O hy⟩, fun _ h => h.2⟩
  set p' := chartPtOf c' hc' hyc' hys with hp'
  have h1 : chartVec c'.isChart α ∈ p'.c.linKer f p'.z := by
    have h0 := (K.tangent_eq i y hy c' hc' hsub hyc' p'.z p'.toBase_z) ▸ mem_image_of_mem _ hα
    have h : chartVec p'.c.isChart α ∈ kerSet p'.c f (K.s i) p'.z := h0
    rw [kerSet_eq_coe_map_ker hf.isScSmooth (K.isScPlus i) p' hsub (K.eq_of_mem hy),
      p1k_subOp_eq hf K hy p' hsub, p'.map_ker_linZero hf hx0] at h
    exact h
  have hzl : levelLift p'.c.φ 1 y = p'.z :=
    p'.c.φ.model.E.toBase_injective 1 ((A.X.PObj.toBase_levelLift p'.c.isChart p'.mem_source
      (smoothSet_subset_levelSet 1 hys)).trans p'.toBase_z.symm)
  have h2 : chartVec q.c.isChart α =
      ((p'.tangentKerEquiv q hf hx0 ⟨_, h1⟩ : q.c.linKer f q.z) : q.c.φ.model.E 0) := by
    have h := chartVec_eq_scDeriv_transition p'.c.isChart q.c.isChart (p'.baseRet_retract q)
      p'.mem_source q.mem_source hα.1
    rw [hzl] at h
    exact h.trans (ChartPoint.coe_tangentKerEquiv p' q hf hx0 ⟨_, h1⟩).symm
  rw [h2]
  exact (p'.tangentKerEquiv q hf hx0 ⟨_, h1⟩).2

/-- **Positive frames of a sheet read in any chart point** (2021 Theorem 15.4.1, Definition
15.4.2, pp. 701–702, with the independence of the chart of point G.68): for `y ∈ Mᵢ` and a chart
point `q` at `y`, a family `v` of tangent vectors of `Mᵢ` at `y` whose chart vectors in `q` lie in
`ker f'(y)`, of the dimension of the kernel, with wedge spanning the tangent orientation of `o_y`
read in `q`, is a positive frame of `(T_yMᵢ, o_{i,y})`. -/
theorem p1o4_isPos_of_chartPt (hf : A.B.IsScFredholmSection f)
    (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy)
    (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i)
    (q : ChartPoint A.B y) {n : ℕ} (v : Fin n → A.X.PObj.TangentSpace)
    (hv : ∀ j, v j ∈ A.X.PObj.submanifoldTangent (K.M i) y)
    (hmem : ∀ j, chartVec q.c.isChart (v j) ∈ q.c.linKer f q.z)
    (hn : finrank ℝ (q.c.linKer f q.z) = n)
    (hne : wedge (fun j => (⟨chartVec q.c.isChart (v j), hmem j⟩ : q.c.linKer f q.z))
      hn.symm ≠ 0)
    (htan : q.tangentOr hf (p1k_isZeroAt K hy) (p1k_isLinSurjAt hf K hy)
        ((orxPt A.B y (K.smooth i y hy)).orTransfer q hf (K.smooth i y hy)
          (o y (K.smooth i y hy))) = rayOfNeZero ℝ _ hne) :
    (K.orTangent hf hsec o i y).IsPos v := by
  have hys := K.smooth i y hy
  have hx0 := p1k_isZeroAt K hy
  have hL := p1k_isLinSurjAt hf K hy
  obtain ⟨c', hc', hyc', hsub⟩ : ∃ c' : StrongBundleChart A.X.PObj A.P, A.B.IsChart c' ∧
      y ∈ c'.φ.source ∧ c'.φ.source ⊆ K.O :=
    ⟨q.c.restrictInter K.isOpen_O, q.isChart.restrictInter K.isOpen_O,
      ⟨q.mem_source, K.mem_O hy⟩, fun _ h => h.2⟩
  set p' := chartPtOf c' hc' hyc' hys with hp'
  set e := q.tangentKerEquiv p' hf hx0 with he
  have hn' : finrank ℝ (c'.linKer f p'.z) = n := e.finrank_eq.symm.trans hn
  have hd : K.dim i = n := (p1o4_finrank_linKer hf K hy hc' hyc' hsub).symm.trans hn'
  subst hd
  -- the chart vectors in `c'`
  have hzl : levelLift q.c.φ 1 y = q.z :=
    q.c.φ.model.E.toBase_injective 1 ((A.X.PObj.toBase_levelLift q.c.isChart q.mem_source
      (smoothSet_subset_levelSet 1 hys)).trans q.toBase_z.symm)
  have hcv : ∀ j, chartVec c'.isChart (v j) =
      ((e ⟨chartVec q.c.isChart (v j), hmem j⟩ : p'.c.linKer f p'.z) : p'.c.φ.model.E 0) :=
    fun j => by
      have h := chartVec_eq_scDeriv_transition q.c.isChart p'.c.isChart (q.baseRet_retract p')
        q.mem_source p'.mem_source (hv j).1
      rw [hzl] at h
      exact h.trans (ChartPoint.coe_tangentKerEquiv q p' hf hx0
        ⟨chartVec q.c.isChart (v j), hmem j⟩).symm
  have hmem' : ∀ j, chartVec c'.isChart (v j) ∈ c'.linKer f p'.z := fun j =>
    (hcv j).symm ▸ (e ⟨chartVec q.c.isChart (v j), hmem j⟩).2
  have hfam : (fun j => (⟨chartVec c'.isChart (v j), hmem' j⟩ : p'.c.linKer f p'.z)) =
      e ∘ fun j => (⟨chartVec q.c.isChart (v j), hmem j⟩ : q.c.linKer f q.z) :=
    funext fun j => Subtype.ext (hcv j)
  have hw : wedge (fun j => (⟨chartVec c'.isChart (v j), hmem' j⟩ : p'.c.linKer f p'.z))
      hn'.symm = maxPowEquiv e (wedge (fun j => (⟨chartVec q.c.isChart (v j), hmem j⟩ :
        q.c.linKer f q.z)) hn.symm) :=
    (p1o4_wedge_congr hfam _ _).trans (maxPowEquiv_wedge e _ _).symm
  have hne' : wedge (fun j => (⟨chartVec c'.isChart (v j), hmem' j⟩ : p'.c.linKer f p'.z))
      hn'.symm ≠ 0 := by
    rw [hw]; exact (LinearEquiv.map_ne_zero_iff _).2 hne
  have htr : toChartOr hf hys c' hc' hyc' (o y hys) =
      q.orTransfer p' hf hys ((orxPt A.B y hys).orTransfer q hf hys (o y hys)) :=
    (DFunLike.congr_fun (ChartPoint.orTransfer_trans (orxPt A.B y hys) q p' hf hys)
      (o y hys)).symm
  have hfr : v ∈ K.frames hf hsec o i y := by
    refine (p1k_mem_frames_iff hf hsec o K hy hc' hyc' hsub hn' v).2
      ⟨fun j => hv j, hmem', hne', ?_⟩
    refine (congrArg (p'.tangentOr hf hx0 hL) htr).trans ?_
    refine (q.tangentOr_orTransfer p' hf hx0 hL hys _).trans ?_
    refine (congrArg (Module.Ray.map (maxPowEquiv e)) htan).trans ?_
    refine (Module.Ray.map_apply (maxPowEquiv e) _ hne).trans ?_
    congr 1
    exact hw.symm
  exact ⟨rfl, hfr⟩

/-- **Positive frames of a sheet read in any chart**: `p1o4_isPos_of_chartPt` in the chart point
of Part I of a chart `c` at `y`. -/
theorem p1o4_isPos_of_chart (hf : A.B.IsScFredholmSection f)
    (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy)
    (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i)
    {c : StrongBundleChart A.X.PObj A.P} (hc : A.B.IsChart c) (hyc : y ∈ c.φ.source) {n : ℕ}
    (v : Fin n → A.X.PObj.TangentSpace)
    (hv : ∀ j, v j ∈ A.X.PObj.submanifoldTangent (K.M i) y)
    (hmem : ∀ j, chartVec c.isChart (v j) ∈ c.linKer f (chartPtOf c hc hyc (K.smooth i y hy)).z)
    (hn : finrank ℝ (c.linKer f (chartPtOf c hc hyc (K.smooth i y hy)).z) = n)
    (hne : wedge (fun j => (⟨chartVec c.isChart (v j), hmem j⟩ :
      c.linKer f (chartPtOf c hc hyc (K.smooth i y hy)).z)) hn.symm ≠ 0)
    (htan : (chartPtOf c hc hyc (K.smooth i y hy)).tangentOr hf (p1k_isZeroAt K hy)
        (p1k_isLinSurjAt hf K hy)
        (toChartOr hf (K.smooth i y hy) c hc hyc (o y (K.smooth i y hy))) =
      rayOfNeZero ℝ _ hne) :
    (K.orTangent hf hsec o i y).IsPos v :=
  p1o4_isPos_of_chartPt hf hsec o K hy (chartPtOf c hc hyc (K.smooth i y hy)) v hv hmem hn hne
    htan

end Kernel

/-! ## 2. Tangent orientations carried by a local strong bundle isomorphism -/

section Ray

/-- The ray of a wedge under `λ(e)`. -/
lemma p1o4_ray_map_wedge {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (e : M ≃ₗ[ℝ] N) {k : ℕ} (u : Fin k → M) (hk : k = finrank ℝ M)
    (hu : wedge u hk ≠ 0) (hk' : k = finrank ℝ N) (hu' : wedge (e ∘ u) hk' ≠ 0) :
    Module.Ray.map (maxPowEquiv e) (rayOfNeZero ℝ (wedge u hk) hu) =
      rayOfNeZero ℝ (wedge (e ∘ u) hk') hu' :=
  (Module.Ray.map_apply _ _ hu).trans (p1o4_ray_congr (maxPowEquiv_wedge e u hk) _ _)

/-- **A wedge carried through three linear isomorphisms**: the image of `[u₁ ∧ … ∧ uₙ]` under
`λ(e₃) λ(e₂) λ(e₁)` is `[v₁ ∧ … ∧ vₙ]` for `v = e₃ e₂ e₁ u`, and that wedge is non-zero.  The
last three spaces carry their structures as plain implicit arguments. -/
lemma p1o4_ray_chain {M N K L : Type*} [AddCommGroup M] [Module ℝ M] {iN : AddCommGroup N}
    {mN : Module ℝ N} {iK : AddCommGroup K} {mK : Module ℝ K} {iL : AddCommGroup L}
    {mL : Module ℝ L} (e₁ : M ≃ₗ[ℝ] N) (e₂ : N ≃ₗ[ℝ] K) (e₃ : K ≃ₗ[ℝ] L) {n : ℕ} (u : Fin n → M)
    (hk : n = finrank ℝ M) (hu : wedge u hk ≠ 0) (hk' : n = finrank ℝ L) (v : Fin n → L)
    (hv : v = e₃ ∘ (e₂ ∘ (e₁ ∘ u))) :
    ∃ hne : wedge v hk' ≠ 0, Module.Ray.map (maxPowEquiv e₃) (Module.Ray.map (maxPowEquiv e₂)
      (Module.Ray.map (maxPowEquiv e₁) (rayOfNeZero ℝ (wedge u hk) hu))) =
        rayOfNeZero ℝ (wedge v hk') hne := by
  subst hv
  have hne : wedge (((e₁ ≪≫ₗ e₂) ≪≫ₗ e₃) ∘ u) hk' ≠ 0 := by
    have h := maxPowEquiv_wedge ((e₁ ≪≫ₗ e₂) ≪≫ₗ e₃) u hk
    rw [← h]; exact (LinearEquiv.map_ne_zero_iff _).2 hu
  refine ⟨hne, ?_⟩
  rw [ray_map_map, ray_map_map, ← maxPowEquiv_trans, ← maxPowEquiv_trans]
  exact p1o4_ray_map_wedge _ u hk hu hk' hne

end Ray

section Transport

universe u v u' v'

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {f : X → Y} {f' : X' → Y'} {U : Set X} {U' : Set X'} (L : StrongBundle.LocalIso B B' U U')
  {x : X'} {a : X}

/-- **The tangent orientation in a carried chart point** (point G.68 through a local strong bundle
isomorphism): for `f = Ψ ∘ f' ∘ ϕ` on `U`, the orientation `morPull o` read in the chart point
carried from `p` gives on `ker f'(a) = ker f'(x)` (the same subspace of the same model) the tangent
orientation of `ow` read in `p`. -/
theorem p1o4_tangentOr_morPull (hf : B.IsScFredholmSection f)
    (hf' : B'.IsScFredholmSection f') (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U)
    (p : ChartPoint B' x) (hp : p.c.φ.source ⊆ U') (ha : a ∈ U) (hϕ : L.ϕ a = x)
    (hlin : (L.mpullPt p hp ha hϕ).linSet f = p.linSet f')
    (hx0 : IsZeroAt P f a) (hL : B.IsLinSurjAt f a) (hx0' : IsZeroAt P' f' x)
    (hL' : B'.IsLinSurjAt f' x)
    (hker : p.c.linKer f' p.z = (L.mpullPt p hp ha hϕ).c.linKer f (L.mpullPt p hp ha hϕ).z)
    (ow : p.Or f' hf') :
    (L.mpullPt p hp ha hϕ).tangentOr hf hx0 hL (L.morPull hf hf' p hp ha hϕ hlin ow) =
      Module.Ray.map (maxPowEquiv (LinearEquiv.ofEq _ _ hker)) (p.tangentOr hf' hx0' hL' ow) := by
  have hconj : ∀ v, (L.mpullPt p hp ha hϕ).linZero hf hx0 (L.mcastT p hp ha hϕ v) =
      L.mcastK p hp ha hϕ (p.linZero hf' hx0' v) := fun v => Subtype.ext (by
    change scDeriv p.c.U ((L.transportChart p.c hp).principal f ∘ r p.c.R) p.z v =
      scDeriv p.c.U (p.c.principal f' ∘ r p.c.R) p.z v
    have h := scDeriv_congr p.c.relOpen.isScDomain
      (hf'.isScSmooth.isSc1_principal_comp_r p.isChart)
      (f' := (L.transportChart p.c hp).principal f ∘ r p.c.R)
      (fun u hu => (L.principal_transportChart p.c hp hfL hf'.isScSmooth.1
        (p.c.r_mem_O hu)).symm) p.mem_U
    exact congrArg (fun T => T (v : p.c.φ.model.E 0)) h)
  have e1 : (L.mpullPt p hp ha hϕ).tangentOr hf hx0 hL (L.morPull hf hf' p hp ha hϕ hlin ow) =
      surjRay ((L.mpullPt p hp ha hϕ).linZero_surjective hf hx0 hL)
        (L.mpullPt p hp ha hϕ).T.subtypeL Subtype.val_injective
        ((L.mpullPt p hp ha hϕ).map_ker_linZero hf hx0)
        (ow.conj (hC' := (L.mpullPt p hp ha hϕ).isFredholm_of_mem_linSet hf)
          (L.mcastT p hp ha hϕ) (L.mcastK p hp ha hϕ) (StrongBundle.LocalIso.mcastT_mem hlin)
          ⟨_, (L.mpullPt p hp ha hϕ).linZero_mem_linSet hf hx0⟩) := rfl
  have e2 : p.tangentOr hf' hx0' hL' ow =
      surjRay (p.linZero_surjective hf' hx0' hL') p.T.subtypeL Subtype.val_injective
        (p.map_ker_linZero hf' hx0') (ow ⟨_, p.linZero_mem_linSet hf' hx0'⟩) := rfl
  refine e1.trans (Eq.trans ?_ (congrArg (Module.Ray.map _) e2).symm)
  have e3 := LineOrientation.conj_apply (hC' := (L.mpullPt p hp ha hϕ).isFredholm_of_mem_linSet hf)
    (L.mcastT p hp ha hϕ) (L.mcastK p hp ha hϕ) (StrongBundle.LocalIso.mcastT_mem hlin) ow
    (p.linZero_mem_linSet hf' hx0') ((L.mpullPt p hp ha hϕ).linZero_mem_linSet hf hx0) hconj
  refine (congrArg (surjRay _ _ _ _) e3).trans ?_
  refine (surjRay_conjDet _ _ (p.linZero_surjective hf' hx0' hL')
    ((L.mpullPt p hp ha hϕ).linZero_surjective hf hx0 hL) hconj p.T.subtypeL
    Subtype.val_injective (p.map_ker_linZero hf' hx0') (L.mpullPt p hp ha hϕ).T.subtypeL
    Subtype.val_injective ((L.mpullPt p hp ha hϕ).map_ker_linZero hf hx0) _).trans ?_
  congr 3
  refine LinearEquiv.ext fun w => Subtype.ext ?_
  obtain ⟨u, rfl⟩ := (kerEquivOfMap _ p.T.subtypeL Subtype.val_injective
    (p.map_ker_linZero hf' hx0')).surjective w
  exact (coe_conjKerEquivOfMap _ _ hconj _ _ _ _ _ _ u).trans rfl

/-- **The tangent orientation of a carried orientation in a carried chart point** (point G.68
through a local strong bundle isomorphism): for `f = Ψ ∘ f' ∘ ϕ` on `U`, `a ∈ U` and `x = ϕ(a)`,
the image `orxViaAt o'` of `o' ∈ Or_x^{f'}`, read in the chart point carried from `p`, gives on
`ker f'(a) = ker f'(x)` the tangent orientation of `o'` read in `p`
(`orTransfer_mpullPt_orxViaAt`, `p1o4_tangentOr_morPull`). -/
theorem p1o4_tangentOr_mpullPt (hf : B.IsScFredholmSection f)
    (hf' : B'.IsScFredholmSection f') (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U)
    (hsec : B.HasScPlusSectionsThrough) (hsec' : B'.HasScPlusSectionsThrough) (ha : a ∈ U)
    (has : a ∈ PX.smoothSet) (hϕ : L.ϕ a = x) (p : ChartPoint B' x) (hp : p.c.φ.source ⊆ U')
    (hx0 : IsZeroAt P f a) (hL : B.IsLinSurjAt f a) (hx0' : IsZeroAt P' f' x)
    (hL' : B'.IsLinSurjAt f' x)
    (hker : p.c.linKer f' p.z = (L.mpullPt p hp ha hϕ).c.linKer f (L.mpullPt p hp ha hϕ).z)
    (o' : Orx f' hf' x (L.mem_smoothSet_of_ϕ_eq ha has hϕ)) :
    (L.mpullPt p hp ha hϕ).tangentOr hf hx0 hL ((orxPt B a has).orTransfer
        (L.mpullPt p hp ha hϕ) hf has (L.orxViaAt hf hf' hfL hsec hsec' ha has hϕ o')) =
      Module.Ray.map (maxPowEquiv (LinearEquiv.ofEq _ _ hker))
        (p.tangentOr hf' hx0' hL' ((orxPt B' x (L.mem_smoothSet_of_ϕ_eq ha has hϕ)).orTransfer p
          hf' (L.mem_smoothSet_of_ϕ_eq ha has hϕ) o')) :=
  (congrArg ((L.mpullPt p hp ha hϕ).tangentOr hf hx0 hL)
    (L.orTransfer_mpullPt_orxViaAt hf hf' hfL hsec hsec' ha has hϕ p hp o')).trans
    (p1o4_tangentOr_morPull L hf hf' hfL p hp ha hϕ _ hx0 hL hx0' hL' hker _)

/-- **`ker f'(a) = ker f'(x)` in a carried chart point**: the local representatives of
`f = Ψ ∘ f' ∘ ϕ` and of `f'` agree (`principal_transportChart`). -/
theorem p1o4_linKer_mpullPt (hf' : B'.IsScSmoothSection f') (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U)
    (p : ChartPoint B' x) (hp : p.c.φ.source ⊆ U') (ha : a ∈ U) (hϕ : L.ϕ a = x) :
    p.c.linKer f' p.z = (L.mpullPt p hp ha hϕ).c.linKer f (L.mpullPt p hp ha hϕ).z := by
  have hlin : linAt p.c.U p.c.R ((L.transportChart p.c hp).principal f) p.z =
      linAt p.c.U p.c.R (p.c.principal f') p.z := ContinuousLinearMap.ext fun v => by
    change scDeriv p.c.U ((L.transportChart p.c hp).principal f ∘ r p.c.R) p.z v =
      scDeriv p.c.U (p.c.principal f' ∘ r p.c.R) p.z v
    have h := scDeriv_congr p.c.relOpen.isScDomain (hf'.isSc1_principal_comp_r p.isChart)
      (f' := (L.transportChart p.c hp).principal f ∘ r p.c.R)
      (fun u hu => (L.principal_transportChart p.c hp hfL hf'.1 (p.c.r_mem_O hu)).symm) p.mem_U
    exact congrArg (fun T => T (v : p.c.φ.model.E 0)) h
  exact (congrArg (fun T : ↥(rangeS (scDeriv p.c.U (r p.c.R) p.z)) →L[ℝ] p.c.F 0 =>
    (LinearMap.ker (T : ↥(rangeS (scDeriv p.c.U (r p.c.R) p.z)) →ₗ[ℝ] p.c.F 0)).map
      (rangeS (scDeriv p.c.U (r p.c.R) p.z)).subtype) hlin).symm

/-- `orxVia` at `a` of the value at `ϕ(a)` is `orxViaAt` of the value at `x = ϕ(a)`. -/
theorem p1o4_orxVia_eq (hf : B.IsScFredholmSection f) (hf' : B'.IsScFredholmSection f')
    (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hsec : B.HasScPlusSectionsThrough)
    (hsec' : B'.HasScPlusSectionsThrough) (ha : a ∈ U) (has : a ∈ PX.smoothSet)
    (hϕ : L.ϕ a = x) (o' : ∀ y (hy : y ∈ PX'.smoothSet), Orx f' hf' y hy) :
    L.orxVia hf hf' hfL hsec hsec' ha has (o' (L.ϕ a) ((L.mem_smoothSet_iff ha).1 has)) =
      L.orxViaAt hf hf' hfL hsec hsec' ha has hϕ (o' x (L.mem_smoothSet_of_ϕ_eq ha has hϕ)) := by
  subst hϕ
  rfl


/-- **The tangent orientation in a carried chart point from a chart point `p₁` of `B'`**: if the
tangent orientation of `o'` in `p₁` is the image of `r₀ = [u₁ ∧ … ∧ uₙ]` under `λ(e₁)`, and
`vₖ = T(e₁ uₖ)` in the model (`T` the kernel isomorphism from `p₁` to `p`), then the tangent
orientation of the carried orientation `orxViaAt o'` in the chart point carried from `p` is
`[v₁ ∧ … ∧ vₙ]`, and that wedge is non-zero. -/
theorem p1o4_tangentOr_chain (hf : B.IsScFredholmSection f)
    (hf' : B'.IsScFredholmSection f') (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U)
    (hsec : B.HasScPlusSectionsThrough) (hsec' : B'.HasScPlusSectionsThrough) (ha : a ∈ U)
    (has : a ∈ PX.smoothSet) (hϕ : L.ϕ a = x) (hxs : x ∈ PX'.smoothSet) (p₁ p : ChartPoint B' x)
    (hp : p.c.φ.source ⊆ U') (hx0 : IsZeroAt P f a) (hL : B.IsLinSurjAt f a)
    (hx0' : IsZeroAt P' f' x) (hL' : B'.IsLinSurjAt f' x)
    (hker : p.c.linKer f' p.z = (L.mpullPt p hp ha hϕ).c.linKer f (L.mpullPt p hp ha hϕ).z)
    (o' : Orx f' hf' x hxs) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e₁ : V ≃ₗ[ℝ] p₁.c.linKer f' p₁.z) {n : ℕ} (u : Fin n → V) (hk : n = finrank ℝ V)
    (hu : wedge u hk ≠ 0) (r₀ : Module.Ray ℝ (maxPow V))
    (h₁ : p₁.tangentOr hf' hx0' hL' ((orxPt B' x hxs).orTransfer p₁ hf' hxs o') =
      Module.Ray.map (maxPowEquiv e₁) r₀) (hr₀ : r₀ = rayOfNeZero ℝ (wedge u hk) hu)
    (v : Fin n → (L.mpullPt p hp ha hϕ).c.linKer f (L.mpullPt p hp ha hϕ).z)
    (hn : n = finrank ℝ ((L.mpullPt p hp ha hϕ).c.linKer f (L.mpullPt p hp ha hϕ).z))
    (hv : ∀ k, Subtype.val (v k) = Subtype.val (p₁.tangentKerEquiv p hf' hx0' (e₁ (u k)))) :
    ∃ hne : wedge v hn ≠ 0,
      (L.mpullPt p hp ha hϕ).tangentOr hf hx0 hL ((orxPt B a has).orTransfer
        (L.mpullPt p hp ha hϕ) hf has (L.orxViaAt hf hf' hfL hsec hsec' ha has hϕ o')) =
      rayOfNeZero ℝ (wedge v hn) hne := by
  subst hr₀
  have hT := p1o4_tangentOr_mpullPt L hf hf' hfL hsec hsec' ha has hϕ p hp hx0 hL hx0' hL' hker
    o'
  have hC : p.tangentOr hf' hx0' hL' ((orxPt B' x hxs).orTransfer p hf' hxs o') =
      Module.Ray.map (maxPowEquiv (p₁.tangentKerEquiv p hf' hx0'))
        (Module.Ray.map (maxPowEquiv e₁) (rayOfNeZero ℝ (wedge u hk) hu)) := by
    rw [← ChartPoint.orTransfer_trans (orxPt B' x hxs) p₁ p hf' hxs, Equiv.trans_apply,
      ChartPoint.tangentOr_orTransfer, h₁]
  obtain ⟨hne, hray⟩ := p1o4_ray_chain (iL := Submodule.addCommGroup _)
    (mL := Submodule.module _) e₁ (p₁.tangentKerEquiv p hf' hx0')
    (LinearEquiv.ofEq _ _ hker) u hk hu hn v (funext fun k => Subtype.ext (hv k))
  exact ⟨hne, hT.trans ((congrArg _ hC).trans hray)⟩

end Transport

/-! ## 3. The kernel in a restricted chart point -/

section Restr

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X}

lemma p1o4_linKer_le_T (p : ChartPoint B x) {w : p.c.φ.model.E 0}
    (hw : w ∈ p.c.linKer f p.z) : w ∈ p.T := by
  obtain ⟨u, -, rfl⟩ := hw
  exact u.2

/-- **`ker f'(x)` is the same in the chart restricted to `dom φ ∩ V`** (the tangent map of the
transition is the identity on `T_zO`, `restr_baseDeriv`, `baseDeriv_restr`). -/
theorem p1o4_linKer_restr (hf : B.IsScFredholmSection f) (hx0 : IsZeroAt P f x)
    (p : ChartPoint B x) {V : Set X} (hV : IsOpen V) (hxV : x ∈ V) :
    (p.restr hV hxV).c.linKer f (p.restr hV hxV).z = p.c.linKer f p.z := by
  ext w
  constructor
  · intro hw
    have hT : w ∈ p.T := by
      have hT := p1o4_linKer_le_T (p.restr hV hxV) hw
      rwa [p.restr_T hV hxV] at hT
    have e : Subtype.val ((p.restr hV hxV).tangentKerEquiv p hf hx0 ⟨w, hw⟩) = w :=
      (ChartPoint.coe_tangentKerEquiv (p.restr hV hxV) p hf hx0 ⟨w, hw⟩).trans
        ((p.restr_baseDeriv hV hxV w).trans (p.scDeriv_r_of_mem_T hT))
    exact e ▸ ((p.restr hV hxV).tangentKerEquiv p hf hx0 ⟨w, hw⟩).2
  · intro hw
    have e : Subtype.val (p.tangentKerEquiv (p.restr hV hxV) hf hx0 ⟨w, hw⟩) = w :=
      (ChartPoint.coe_tangentKerEquiv p (p.restr hV hxV) hf hx0 ⟨w, hw⟩).trans
        ((p.baseDeriv_restr hV hxV w).trans (p.scDeriv_r_of_mem_T (p1o4_linKer_le_T p hw)))
    exact e ▸ (p.tangentKerEquiv (p.restr hV hxV) hf hx0 ⟨w, hw⟩).2

/-- The tangent map of the transition to the restricted chart point is the identity on the
kernel. -/
theorem p1o4_coe_tangentKerEquiv_restr (hf : B.IsScFredholmSection f) (hx0 : IsZeroAt P f x)
    (p : ChartPoint B x) {V : Set X} (hV : IsOpen V) (hxV : x ∈ V) (w : p.c.linKer f p.z) :
    Subtype.val (p.tangentKerEquiv (p.restr hV hxV) hf hx0 w) = (w : p.c.φ.model.E 0) :=
  (ChartPoint.coe_tangentKerEquiv p (p.restr hV hxV) hf hx0 w).trans
    ((p.baseDeriv_restr hV hxV w).trans (p.scDeriv_r_of_mem_T (p1o4_linKer_le_T p w.2)))

end Restr

end GWMemoir

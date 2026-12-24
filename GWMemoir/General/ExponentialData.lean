import GWMemoir.General.ExponentialCharts

/-!
# Good data for the exponential map on an arbitrary closed manifold (Memoir Definition 3.6 (2)–(3))

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (2)–(3), p. 65,
and §2.5, p. 52.

Let `Q` be a closed manifold (compact, Hausdorff, smooth, modelled on a finite-dimensional `E`) and
`W ⊂ Q` a finite set.  The memoir chooses charts `ψ_w`, a metric which over `R₄(w)` is the pull-back
of the Euclidean one, its exponential map, and a fibrewise convex neighbourhood `O` of the zero
section on whose fibres `exp_q` is an embedding.  `GWMemoir.LocalAddition` lists the properties of
`exp` that are used.  Here all these data are constructed, without hypotheses.

Mathlib has local flows of `C¹` vector fields but not their smooth dependence on the initial values,
so the geodesic exponential map is not available; the local addition is built by interpolation.
For a chart `e`, `chartAdd e (p, v) = e⁻¹(e(p) + Te(p) v)`.  If `f : TQ → Q` satisfies
`f(p, 0) = p` and `d(f_p)(0) = id` near `q`, and `χ` is a cut-off with support in the domain of `e`,
then so does `patch e χ f (p, v) = e⁻¹(e(p) + χ(p) Te(p) v + (1 - χ(p)) (e(f(p, v)) - e(p)))`
(`isAdditionAt_patch`), and it is `chartAdd e` where `χ = 1`.  Finitely many steps cover `Q`; the
charts `ψ_w` are used last.  On small discs the fibre maps are embeddings because, read in a chart,
they differ from a linear isomorphism by a map with Lipschitz constant `½`
(`IsAdditionAt.eventually_fibre_estimate`).

Main results.

* `exists_localAddition`: for given charts `ψ_w` onto `E` with disjoint domains, a metric `g` flat
  over `R_r(w)`, and any `R`, a local addition equal to `chartAdd ψ_w` over `R_r(w)`, whose domain
  contains `{|v|_g < ε}` and, over `R_r(w)`, `{|v|_g < R}`.
* `exists_goodExpData_of_charts`: `GoodExpData E Q W` with given charts `ψ_w` as in
  Definition 3.6 (2).
* **`exists_goodExpData`**: `GoodExpData E Q W` with the domains of the charts in given
  neighbourhoods, together with a metric flat over `R₅(w)`; over `R₅(w)` all vectors with
  `|Tψ_w v| < 5` belong to `O`, which contains the range `p ∈ R₂(w)`, `|V| ≤ 2` of p. 52.
* `nonempty_goodExpData`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option autoImplicit false

open scoped Manifold ContDiff ENNReal
open Set Function Bundle Topology Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Maps `TQ → Q` that are a local addition near the zero section -/

/-- The zero vector at `q`, a point of `TQ`. -/
abbrev zeroAt (q : Q) : TangentBundle 𝓘(ℝ, E) Q := ⟨q, 0⟩

theorem continuous_zeroAt : Continuous (zeroAt (E := E) (Q := Q)) :=
  (Bundle.contMDiff_zeroSection (n := ∞) (IB := 𝓘(ℝ, E)) (F := E) ℝ
    (TangentSpace 𝓘(ℝ, E) : Q → Type _)).continuous

@[simp] theorem vecCoord_zeroAt (e : OpenPartialHomeomorph Q E) (q : Q) :
    vecCoord e (zeroAt q) = 0 := map_zero (dchart e q)

theorem continuous_fibre (q : Q) :
    Continuous (fun v : E => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q)) :=
  FiberBundle.continuous_totalSpaceMk E (TangentSpace 𝓘(ℝ, E)) q

/-- `f : TQ → Q` is a local addition near `(q, 0)`: it is smooth near `(q, 0)`, and for `p` near
`q`, `f(p, 0) = p` and `d(f_p)(0) = id`. -/
def IsAdditionAt (f : TangentBundle 𝓘(ℝ, E) Q → Q) (q : Q) : Prop :=
  (∀ᶠ x in 𝓝 (zeroAt q), ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ f x) ∧
    ∀ᶠ p in 𝓝 q, f (zeroAt p) = p ∧
      HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => f ⟨p, v⟩) 0 (ContinuousLinearMap.id ℝ E)

theorem IsAdditionAt.congr {f f' : TangentBundle 𝓘(ℝ, E) Q → Q} {q : Q} (h : IsAdditionAt f q)
    (hf : f' =ᶠ[𝓝 (zeroAt q)] f) : IsAdditionAt f' q := by
  have hf2 := eventually_eventually_nhds.2 hf
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1, hf2] with x hx hx'
    exact hx.congr_of_eventuallyEq hx'
  · filter_upwards [h.2, continuous_zeroAt.continuousAt.eventually hf2] with p hp hp'
    refine ⟨hp'.self_of_nhds.trans hp.1, hp.2.congr_of_eventuallyEq ?_⟩
    exact ((continuous_fibre p).tendsto 0).eventually hp'

theorem IsAdditionAt.apply_zero {f : TangentBundle 𝓘(ℝ, E) Q → Q} {q : Q}
    (h : IsAdditionAt f q) : f (zeroAt q) = q := h.2.self_of_nhds.1

theorem IsAdditionAt.continuousAt {f : TangentBundle 𝓘(ℝ, E) Q → Q} {q : Q}
    (h : IsAdditionAt f q) : ContinuousAt f (zeroAt q) := h.1.self_of_nhds.continuousAt

variable {e : OpenPartialHomeomorph Q E}

/-- Addition in the chart `e`: `(p, v) ↦ e⁻¹(e(p) + Te(p) v)`. -/
def chartAdd (e : OpenPartialHomeomorph Q E) (x : TangentBundle 𝓘(ℝ, E) Q) : Q :=
  e.symm (e x.proj + vecCoord e x)

/-- The coordinate expression of the interpolation between `f` and the addition in the chart. -/
def patchExpr (e : OpenPartialHomeomorph Q E) (χ : Q → ℝ) (f : TangentBundle 𝓘(ℝ, E) Q → Q)
    (x : TangentBundle 𝓘(ℝ, E) Q) : E :=
  e x.proj + (χ x.proj • vecCoord e x + (1 - χ x.proj) • (e (f x) - e x.proj))

theorem hasMFDerivAt_symm_comp (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {p : Q}
    (hp : p ∈ e.source) {F : E → E} (h0 : F 0 = e p) (hF : HasFDerivAt F (dchart e p) 0) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => e.symm (F v)) 0
      (ContinuousLinearMap.id ℝ E) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (F 0)
      (dchartSymm e (F 0) : E →L[ℝ] E) := by
    rw [h0]
    exact ((mdifferentiable_of_mem he).mdifferentiableAt_symm (e.map_source hp)).hasMFDerivAt
  have hF' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) F 0 (dchart e p : E →L[ℝ] E) :=
    hF.hasMFDerivAt
  have hid : (dchartSymm e (F 0)).comp (dchart e p) = ContinuousLinearMap.id ℝ E := by
    ext v
    change dchartSymm e (F 0) (dchart e p v) = v
    rw [h0, dchartSymm_dchart he hp]
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ((e.symm : E → Q) ∘ F) 0
      (((dchartSymm e (F 0) : E →L[ℝ] E).comp (dchart e p : E →L[ℝ] E) : E →L[ℝ] E)) :=
    HasMFDerivAt.comp (0 : E) h1 hF'
  rw [hid] at h2
  exact h2

theorem isAdditionAt_chartAdd (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q}
    (hq : q ∈ e.source) : IsAdditionAt (chartAdd e) q := by
  have hsm : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun x : TangentBundle 𝓘(ℝ, E) Q => e x.proj + vecCoord e x)
      {x | x.proj ∈ e.source} := (contMDiffOn_baseCoord he).add (contMDiffOn_vecCoord he)
  have h0 : ∀ p : Q, e (zeroAt (E := E) p).proj + vecCoord e (zeroAt p) = e p := fun p => by
    simp
  refine ⟨?_, ?_⟩
  · have hO := isOpen_over e
    have h1 : ∀ᶠ x in 𝓝 (zeroAt (E := E) q), e x.proj + vecCoord e x ∈ e.target := by
      refine (hsm.contMDiffAt (hO.mem_nhds hq)).continuousAt.eventually_mem ?_
      rw [h0]; exact e.open_target.mem_nhds (e.map_source hq)
    filter_upwards [h1, hO.mem_nhds hq] with x hx hx'
    exact (contMDiffAt_symm_of_mem_maximalAtlas he hx).comp x (hsm.contMDiffAt (hO.mem_nhds hx'))
  · filter_upwards [e.open_source.mem_nhds hq] with p hp
    refine ⟨?_, ?_⟩
    · change e.symm (_ + _) = p
      rw [h0, e.left_inv hp]
    · refine hasMFDerivAt_symm_comp he hp (F := fun v => e p + dchart e p v) (by simp) ?_
      exact (dchart e p).hasFDerivAt.const_add _

theorem isAdditionAt_interp (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q}
    (hq : q ∈ e.source) {χ : Q → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ)
    {f : TangentBundle 𝓘(ℝ, E) Q → Q} (hf : IsAdditionAt f q) :
    IsAdditionAt (fun x => e.symm (patchExpr e χ f x)) q := by
  have hsm : ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ e.source → f x ∈ e.source →
      ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ f x →
      ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (patchExpr e χ f) x := by
    intro x hx hfx hfs
    have hO := (isOpen_over e).mem_nhds hx
    have hb := (contMDiffOn_baseCoord he).contMDiffAt hO
    have hv := (contMDiffOn_vecCoord he).contMDiffAt hO
    have hc : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ) ∞
        (fun x : TangentBundle 𝓘(ℝ, E) Q => χ x.proj) x :=
      hχ.contMDiffAt.comp x contMDiff_proj.contMDiffAt
    have he' : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (fun x => e (f x)) x :=
      (contMDiffAt_of_mem_maximalAtlas he hfx).comp x hfs
    exact hb.add ((hc.smul hv).add ((contMDiffAt_const.sub hc).smul (he'.sub hb)))
  have h0 : ∀ p : Q, f (zeroAt p) = p → patchExpr e χ f (zeroAt p) = e p := fun p hp => by
    simp [patchExpr, hp]
  refine ⟨?_, ?_⟩
  · have hfq := hf.apply_zero
    have h1 : ∀ᶠ x in 𝓝 (zeroAt (E := E) q), patchExpr e χ f x ∈ e.target := by
      refine (hsm (zeroAt q) hq (by rwa [hfq]) hf.1.self_of_nhds).continuousAt.eventually_mem ?_
      rw [h0 q hfq]; exact e.open_target.mem_nhds (e.map_source hq)
    have h2 : ∀ᶠ x in 𝓝 (zeroAt (E := E) q), f x ∈ e.source :=
      hf.continuousAt.eventually_mem (by rw [hfq]; exact e.open_source.mem_nhds hq)
    filter_upwards [h1, h2, (isOpen_over e).mem_nhds hq, hf.1] with x hx hfx hxp hfs
    exact (contMDiffAt_symm_of_mem_maximalAtlas he hx).comp x (hsm x hxp hfx hfs)
  · filter_upwards [e.open_source.mem_nhds hq, hf.2] with p hp hfp
    refine ⟨?_, ?_⟩
    · rw [h0 p hfp.1, e.left_inv hp]
    · refine hasMFDerivAt_symm_comp he hp (F := fun v => patchExpr e χ f ⟨p, v⟩)
        (h0 p hfp.1) ?_
      have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (f ⟨p, (0 : E)⟩)
          (dchart e p : E →L[ℝ] E) := by
        have h' : f ⟨p, (0 : E)⟩ = p := hfp.1
        rw [h']
        exact ((mdifferentiable_of_mem he).mdifferentiableAt hp).hasMFDerivAt
      have h2 : HasFDerivAt (fun v : E => e (f ⟨p, v⟩)) (dchart e p) 0 := by
        have h2' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ((e : Q → E) ∘ fun v : E => f ⟨p, v⟩) 0
            ((dchart e p).comp (ContinuousLinearMap.id ℝ E) : E →L[ℝ] E) :=
          HasMFDerivAt.comp (0 : E) h1 hfp.2
        exact hasMFDerivAt_iff_hasFDerivAt.1 h2'
      have h3 := (((dchart e p).hasFDerivAt (x := (0 : E))).const_smul (χ p)).add
        ((h2.sub_const (e p)).const_smul (1 - χ p))
      refine (h3.const_add (e p)).congr_fderiv ?_
      rw [← add_smul]; simp

open Classical in
/-- The interpolation of `f` with the addition in the chart `e`, by a cut-off `χ`. -/
def patch (e : OpenPartialHomeomorph Q E) (χ : Q → ℝ) (f : TangentBundle 𝓘(ℝ, E) Q → Q)
    (x : TangentBundle 𝓘(ℝ, E) Q) : Q :=
  if x.proj ∈ tsupport χ then e.symm (patchExpr e χ f x) else f x

theorem patch_of_notMem {χ : Q → ℝ} {f : TangentBundle 𝓘(ℝ, E) Q → Q}
    {x : TangentBundle 𝓘(ℝ, E) Q} (hx : x.proj ∉ tsupport χ) : patch e χ f x = f x :=
  if_neg hx

theorem patch_of_eq_one {χ : Q → ℝ} {f : TangentBundle 𝓘(ℝ, E) Q → Q}
    {x : TangentBundle 𝓘(ℝ, E) Q} (hx : χ x.proj = 1) : patch e χ f x = chartAdd e x := by
  have h : x.proj ∈ tsupport χ := subset_tsupport χ (by simp [hx])
  simp [patch, if_pos h, patchExpr, hx, chartAdd]

theorem isAdditionAt_patch (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} {χ : Q → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ) (hsupp : tsupport χ ⊆ e.source)
    {f : TangentBundle 𝓘(ℝ, E) Q → Q} (hf : IsAdditionAt f q) : IsAdditionAt (patch e χ f) q := by
  have hproj : ContinuousAt (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (zeroAt q) :=
    continuous_proj'.continuousAt
  by_cases hq : q ∈ tsupport χ
  · refine (isAdditionAt_interp he (hsupp hq) hχ hf).congr ?_
    have h2 : ∀ᶠ x in 𝓝 (zeroAt (E := E) q), f x ∈ e.source :=
      hf.continuousAt.eventually_mem
        (by rw [hf.apply_zero]; exact e.open_source.mem_nhds (hsupp hq))
    filter_upwards [h2] with x hx
    by_cases hx' : x.proj ∈ tsupport χ
    · exact if_pos hx'
    · rw [patch_of_notMem hx']
      have : χ x.proj = 0 := image_eq_zero_of_notMem_tsupport hx'
      simp [patchExpr, this, e.left_inv hx]
  · refine hf.congr ?_
    filter_upwards [hproj.preimage_mem_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds hq)]
      with x hx
    exact patch_of_notMem hx

theorem isAdditionAt_patch_of_one (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q}
    {χ : Q → ℝ} (hq : q ∈ e.source) (h1 : ∀ᶠ p in 𝓝 q, χ p = 1)
    (f : TangentBundle 𝓘(ℝ, E) Q → Q) : IsAdditionAt (patch e χ f) q := by
  refine (isAdditionAt_chartAdd he hq).congr ?_
  have hproj : ContinuousAt (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (zeroAt q) :=
    continuous_proj'.continuousAt
  filter_upwards [hproj.eventually h1] with x hx
  exact patch_of_eq_one hx

/-- On a compact Hausdorff `Q` there is `f : TQ → Q` that is a local addition near every
`(q, 0)`: the additions of finitely many charts are interpolated one after the other. -/
theorem exists_isAdditionAt [CompactSpace Q] [T2Space Q] :
    ∃ f : TangentBundle 𝓘(ℝ, E) Q → Q, ∀ q, IsAdditionAt f q := by
  classical
  have hloc : ∀ q : Q, ∃ χ : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧
      tsupport χ ⊆ (chartAt E q).source ∧ ∀ᶠ p in 𝓝 q, χ p = 1 := by
    intro q
    obtain ⟨φ⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, E) q) := inferInstance
    exact ⟨φ, φ.contMDiff, φ.tsupport_subset_chartAt_source, φ.eventuallyEq_one⟩
  choose χ hχ hsupp h1 using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun q => {p | ∀ᶠ p' in 𝓝 p, χ q p' = 1})
    (fun q _ => eventually_eventually_nhds.2 (h1 q))
  have hind : ∀ s : Finset Q, ∃ f : TangentBundle 𝓘(ℝ, E) Q → Q,
      ∀ q ∈ s, ∀ p, (∀ᶠ p' in 𝓝 p, χ q p' = 1) → IsAdditionAt f p := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun x => x.proj, by simp⟩
    | insert a s ha ih =>
      obtain ⟨f, hf⟩ := ih
      have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) a
      refine ⟨patch (chartAt E a) (χ a) f, fun q hq p hp => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · refine isAdditionAt_patch_of_one hat (hsupp q (subset_tsupport _ ?_)) hp f
        simp [hp.self_of_nhds]
      · exact isAdditionAt_patch hat (hχ a) (hsupp a) (hf q hq p hp)
  obtain ⟨f, hf⟩ := hind t
  refine ⟨f, fun p => ?_⟩
  obtain ⟨q, hq, hp⟩ := mem_iUnion₂.1 (ht.2 (mem_univ p))
  exact hf q hq p hp

/-- As `exists_isAdditionAt`, with `f(p, v) = ψ_w⁻¹(ψ_w(p) + Tψ_w(p) v)` for all `p ∈ R_r(w)`,
`w ∈ W`, and all `v`. -/
theorem exists_isAdditionAt_chartAdd [CompactSpace Q] [T2Space Q] (W : Finset Q)
    (ψ : Q → OpenPartialHomeomorph Q E)
    (hψ : ∀ w ∈ W, ψ w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (honto : ∀ w ∈ W, (ψ w).target = univ)
    (hdisj : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (ψ w).source (ψ w').source) (r : ℝ) :
    ∃ f : TangentBundle 𝓘(ℝ, E) Q → Q, (∀ q, IsAdditionAt f q) ∧
      ∀ w ∈ W, ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (ψ w).source → ‖ψ w x.proj‖ ≤ r →
        f x = chartAdd (ψ w) x := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_isAdditionAt (E := E) (Q := Q)
  have hloc : ∀ w : Q, ∃ χ : Q → ℝ, w ∈ W → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧
      tsupport χ ⊆ (ψ w).source ∧ ∀ q, q ∈ (ψ w).source → ‖ψ w q‖ ≤ r → χ q = 1 := by
    intro w
    by_cases hw : w ∈ W
    · have hK := isCompact_chartBall (honto w hw) r
      have hK' := isCompact_chartBall (honto w hw) (r + 1)
      have hint : {q | q ∈ (ψ w).source ∧ ‖ψ w q‖ ≤ r} ⊆
          interior {q | q ∈ (ψ w).source ∧ ‖ψ w q‖ ≤ r + 1} := by
        refine Subset.trans ?_ (interior_maximal ?_ (isOpen_chartBall (ψ w) (r + 1)))
        · exact fun q hq => ⟨hq.1, by linarith [hq.2]⟩
        · exact fun q hq => ⟨hq.1, hq.2.le⟩
      obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E)
        hK.isClosed hint
      refine ⟨χ, fun _ => ⟨χ.contMDiff, ?_, fun q hq hq' => h1.self_of_nhdsSet q ⟨hq, hq'⟩⟩⟩
      refine Subset.trans (closure_minimal (fun q hq => ?_) hK'.isClosed) (fun q hq => hq.1)
      by_contra h
      exact hq (h2 q h)
    · exact ⟨0, fun h => absurd h hw⟩
  choose χ hχ using hloc
  have hind : ∀ s : Finset Q, s ⊆ W → ∃ f : TangentBundle 𝓘(ℝ, E) Q → Q,
      (∀ q, IsAdditionAt f q) ∧
      ∀ w ∈ s, ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (ψ w).source → ‖ψ w x.proj‖ ≤ r →
        f x = chartAdd (ψ w) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨f₀, hf₀, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨f, hf, hfa⟩ := ih ((Finset.subset_insert a s).trans hs)
      have haW := hs (Finset.mem_insert_self a s)
      obtain ⟨hs1, hs2, hs3⟩ := hχ a haW
      refine ⟨patch (ψ a) (χ a) f, fun q => isAdditionAt_patch (hψ a haW) hs1 hs2 (hf q),
        fun w hw x hx hxr => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact patch_of_eq_one (hs3 _ hx hxr)
      · have hne : a ≠ w := by rintro rfl; exact ha hw'
        rw [patch_of_notMem fun h =>
          disjoint_left.1 (hdisj a haW w (hs hw) hne) (hs2 h) hx]
        exact hfa w hw' x hx hxr
  exact hind W subset_rfl

/-! ## 2. The fibre maps are embeddings on small discs -/

/-- A continuous map that does not contract the distances of an embedding by more than a factor is
an embedding. -/
theorem isEmbedding_of_dist_le {X : Type*} [TopologicalSpace X] {β Φ : X → E} (hβ : IsEmbedding β)
    (hΦ : Continuous Φ) (h : ∀ x y, dist (β x) (β y) ≤ 2 * dist (Φ x) (Φ y)) : IsEmbedding Φ := by
  refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm hΦ.continuousAt.tendsto.le_comap ?_, ?_⟩
  · rw [hβ.isInducing.nhds_eq_comap, ← tendsto_iff_comap, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun y => 2 * dist (Φ y) (Φ x)) (comap Φ (𝓝 (Φ x))) (𝓝 0) := by
      have h2 := (tendsto_iff_dist_tendsto_zero.1
        (tendsto_comap (f := Φ) (x := 𝓝 (Φ x)))).const_mul (2 : ℝ)
      simpa using h2
    exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x) h1
  · intro x y hxy
    have := h x y
    rw [hxy, dist_self, mul_zero] at this
    exact hβ.injective (dist_le_zero.1 this)

/-- If on a subset `S` of a fibre `f` takes values in the domain of a chart `e`, is continuous and
satisfies `|(e f(v) - e f(v')) - Te(v - v')| ≤ ½ |Te(v - v')|`, then `f` is an embedding on `S`. -/
theorem isEmbedding_fibre (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q}
    (hq : q ∈ e.source) {f : TangentBundle 𝓘(ℝ, E) Q → Q} {S : Set E}
    (hmem : ∀ v ∈ S, f ⟨q, v⟩ ∈ e.source)
    (hcont : ∀ v ∈ S, ContinuousAt f (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q))
    (hle : ∀ v ∈ S, ∀ v' ∈ S,
      ‖(e (f ⟨q, v⟩) - e (f ⟨q, v'⟩)) - (dchart e q v - dchart e q v')‖ ≤
        1 / 2 * ‖dchart e q v - dchart e q v'‖) :
    IsEmbedding (fun v : S => f ⟨q, v.1⟩) := by
  have hc : Continuous (fun v : S => f ⟨q, v.1⟩) := continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp (f := fun v : S => (⟨q, v.1⟩ : TangentBundle 𝓘(ℝ, E) Q)) (hcont v.1 v.2)
      ((continuous_fibre q).comp continuous_subtype_val).continuousAt
  let j : S → e.source := fun v => ⟨f ⟨q, v.1⟩, hmem v.1 v.2⟩
  have hj : Continuous j := hc.subtype_mk _
  have hr : Continuous (e.source.domRestrict e) :=
    continuousOn_iff_continuous_domRestrict.1 e.continuousOn
  have hβ : IsEmbedding (fun v : S => dchart e q v.1) :=
    (dchartEquiv he hq).toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  have hΦ : IsEmbedding (e.source.domRestrict e ∘ j) := by
    refine isEmbedding_of_dist_le hβ (hr.comp hj) fun v v' => ?_
    have h := hle v.1 v.2 v'.1 v'.2
    change dist (dchart e q v.1) (dchart e q v'.1) ≤
      2 * dist (e (f ⟨q, v.1⟩)) (e (f ⟨q, v'.1⟩))
    rw [dist_eq_norm, dist_eq_norm]
    have h2 := norm_sub_norm_le (dchart e q v.1 - dchart e q v'.1)
      (e (f ⟨q, v.1⟩) - e (f ⟨q, v'.1⟩))
    have h3 := norm_sub_rev (dchart e q v.1 - dchart e q v'.1)
      (e (f ⟨q, v.1⟩) - e (f ⟨q, v'.1⟩))
    linarith
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hj hr hΦ)

/-- A map `f : TQ → Q` read in the chart `e` and the induced chart of `TQ`:
`(a, b) ↦ e(f(e⁻¹ a, Te(e⁻¹ a)⁻¹ b))`. -/
def readMap (e : OpenPartialHomeomorph Q E) (f : TangentBundle 𝓘(ℝ, E) Q → Q) (z : E × E) : E :=
  e (f ⟨e.symm z.1, dchartSymm e z.1 z.2⟩)

theorem readMap_tangentChart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (f : TangentBundle 𝓘(ℝ, E) Q → Q) {x : TangentBundle 𝓘(ℝ, E) Q} (hx : x.proj ∈ e.source) :
    readMap e f (tangentChart e he x) = e (f x) := by
  change e (f ((tangentChart e he).symm (tangentChart e he x))) = _
  rw [(tangentChart e he).left_inv hx]

/-- Where `f` is smooth and takes values in the domain of `e`, `readMap e f` is smooth. -/
theorem contDiffAt_readMap (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {f : TangentBundle 𝓘(ℝ, E) Q → Q} {x : TangentBundle 𝓘(ℝ, E) Q} (hx : x.proj ∈ e.source)
    (hf : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ f x) (hfx : f x ∈ e.source) :
    ContDiffAt ℝ ∞ (readMap e f) (tangentChart e he x) := by
  set T := tangentChart e he
  have hs0 : T.symm (T x) = x := T.left_inv hx
  have h1 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ T.symm (T x) :=
    (contMDiffOn_tangentChart_symm he).contMDiffAt (T.open_target.mem_nhds (T.map_source hx))
  have h2 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ f (T.symm (T x)) := by rwa [hs0]
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e (f (T.symm (T x))) := by
    rw [hs0]; exact contMDiffAt_of_mem_maximalAtlas he hfx
  exact contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp (g := e) (T x) h3 (ContMDiffAt.comp (g := f) (T x) h2 h1))

theorem tangentChart_zeroAt (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (q : Q) :
    tangentChart e he (zeroAt q) = (e q, 0) := Prod.ext rfl (vecCoord_zeroAt e q)

/-- In the fibre direction the derivative of `readMap e f` at `(e(q), 0)` is the identity. -/
theorem IsAdditionAt.fderiv_readMap (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {q : Q} (hq : q ∈ e.source) {f : TangentBundle 𝓘(ℝ, E) Q → Q} (hf : IsAdditionAt f q)
    (b : E) : fderiv ℝ (readMap e f) (e q, 0) (0, b) = b := by
  have hG : ContDiffAt ℝ ∞ (readMap e f) (e q, 0) := by
    rw [← tangentChart_zeroAt he q]
    exact contDiffAt_readMap he hq hf.1.self_of_nhds (by rwa [hf.apply_zero])
  have hD := hG.hasStrictFDerivAt (by simp)
  have h1 := hD.hasFDerivAt.comp (0 : E) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (e q) (0 : E))
  have h2 : HasFDerivAt (fun b : E => e (f ⟨q, dchartSymm e (e q) b⟩))
      (ContinuousLinearMap.id ℝ E) 0 := by
    have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => f ⟨q, v⟩) (dchartSymm e (e q) 0)
        (ContinuousLinearMap.id ℝ E) := by
      rw [map_zero]; exact hf.2.self_of_nhds.2
    have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (dchartSymm e (e q) : E → E) (0 : E)
        (dchartSymm e (e q) : E →L[ℝ] E) :=
      (dchartSymm e (e q)).hasFDerivAt.hasMFDerivAt
    have h5 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (f ⟨q, dchartSymm e (e q) 0⟩)
        (dchart e q : E →L[ℝ] E) := by
      have h' : f ⟨q, dchartSymm e (e q) 0⟩ = q := by
        rw [map_zero]; exact hf.apply_zero
      rw [h']
      exact ((mdifferentiable_of_mem he).mdifferentiableAt hq).hasMFDerivAt
    have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        ((fun v : E => f ⟨q, v⟩) ∘ (dchartSymm e (e q) : E → E)) (0 : E)
        (((ContinuousLinearMap.id ℝ E).comp (dchartSymm e (e q) : E →L[ℝ] E) :
          E →L[ℝ] E)) := HasMFDerivAt.comp (0 : E) h3 h4
    have h7 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        ((e : Q → E) ∘ ((fun v : E => f ⟨q, v⟩) ∘ (dchartSymm e (e q) : E → E))) (0 : E)
        (((dchart e q : E →L[ℝ] E).comp ((ContinuousLinearMap.id ℝ E).comp
          (dchartSymm e (e q) : E →L[ℝ] E)) : E →L[ℝ] E)) :=
      HasMFDerivAt.comp (0 : E) h5 h6
    refine (hasMFDerivAt_iff_hasFDerivAt.1 h7).congr_fderiv ?_
    ext b
    exact dchart_dchartSymm' he hq b
  have h3 : (fun b : E => e (f ⟨q, dchartSymm e (e q) b⟩)) =
      readMap e f ∘ fun b => (e q, b) := by
    funext b
    change _ = e (f ⟨e.symm (e q), dchartSymm e (e q) b⟩)
    rw [e.left_inv hq]
  rw [h3] at h2
  exact congrArg (fun A : E →L[ℝ] E => A b) (h1.unique h2)

/-- Near `(q, 0)` a local addition `f`, read in a chart `e` at `q`, differs along the fibres from
`Te` by a map with Lipschitz constant `½`. -/
theorem IsAdditionAt.eventually_fibre_estimate (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {q : Q} (hq : q ∈ e.source) {f : TangentBundle 𝓘(ℝ, E) Q → Q} (hf : IsAdditionAt f q) :
    ∃ U ∈ 𝓝 (zeroAt (E := E) q), ∀ x ∈ U, ∀ y ∈ U, x.proj = y.proj →
      ‖(e (f x) - e (f y)) - (vecCoord e x - vecCoord e y)‖ ≤
        1 / 2 * ‖vecCoord e x - vecCoord e y‖ := by
  have hx0 : zeroAt q ∈ (tangentChart e he).source := hq
  have hT0 := tangentChart_zeroAt he q
  have hG : ContDiffAt ℝ ∞ (readMap e f) (e q, 0) := by
    rw [← hT0]
    exact contDiffAt_readMap he hq hf.1.self_of_nhds (by rwa [hf.apply_zero])
  have hD := hG.hasStrictFDerivAt (by simp)
  have hDb := hf.fderiv_readMap he hq
  set T := tangentChart e he
  set z₀ : E × E := (e q, 0)
  set G := readMap e f
  set D := fderiv ℝ G z₀
  have hev : ∀ᶠ p : (E × E) × (E × E) in 𝓝 (z₀, z₀),
      ‖G p.1 - G p.2 - D (p.1 - p.2)‖ ≤ 1 / 2 * ‖p.1 - p.2‖ :=
    hD.isLittleO.def (by norm_num)
  rw [nhds_prod_eq] at hev
  obtain ⟨V, hV, hVe⟩ := mem_prod_self_iff.1 hev
  have hc : ContinuousAt T (zeroAt q) := T.continuousAt hx0
  refine ⟨T.source ∩ T ⁻¹' V, inter_mem (T.open_source.mem_nhds hx0)
    (hc.preimage_mem_nhds (by rw [hT0]; exact hV)), fun x hx y hy hxy => ?_⟩
  have h := hVe (mk_mem_prod hx.2 hy.2)
  have hGT : ∀ x ∈ T.source, G (T x) = e (f x) := fun x hx => readMap_tangentChart he f hx
  have hsub : T x - T y = (0, vecCoord e x - vecCoord e y) := by
    change (e x.proj - e y.proj, vecCoord e x - vecCoord e y) = _
    rw [hxy, sub_self]
  simp only [mem_ofPred_eq] at h
  rw [hGT x hx.1, hGT y hy.1, hsub, hDb] at h
  simpa using h

/-! ## 3. The local addition -/

/-- **A local addition on an arbitrary closed manifold, affine in given charts.** Let `ψ_w`,
`w ∈ W`, be smooth charts of the compact Hausdorff manifold `Q` onto `E` with disjoint domains, and
`g` a metric that is the pull-back of the Euclidean one over `R_r(w)`.  Then there are a local
addition `L` and `ε > 0` such that

* `{|v|_g < ε} ⊆ O`, and `{|v|_g < R} ⊆ O` over `R_r(w)`;
* `ex(p, v) = ψ_w⁻¹(ψ_w(p) + Tψ_w(p) v)` for all `p ∈ R_r(w)` and all `v`. -/
theorem exists_localAddition [CompactSpace Q] [T2Space Q] (W : Finset Q)
    (ψ : Q → OpenPartialHomeomorph Q E)
    (hψ : ∀ w ∈ W, ψ w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (honto : ∀ w ∈ W, (ψ w).target = univ)
    (hdisj : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (ψ w).source (ψ w').source)
    (g : RiemMetric E Q) (r R : ℝ) :
    ∃ (L : LocalAddition E Q) (ε : ℝ), 0 < ε ∧ (∀ x, metricNorm g x < ε → x ∈ L.O) ∧
      (∀ w ∈ W, ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (ψ w).source → ‖ψ w x.proj‖ < r →
        metricNorm g x < R → x ∈ L.O) ∧
      ∀ w ∈ W, ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (ψ w).source → ‖ψ w x.proj‖ < r →
        L.ex x = chartAdd (ψ w) x := by
  classical
  obtain ⟨f, hf, hfa⟩ := exists_isAdditionAt_chartAdd W ψ hψ honto hdisj r
  obtain ⟨ε, hε, hP⟩ := exists_uniform_radius
    (P := fun (q : Q) ε => (∀ v : E, metricNorm g ⟨q, v⟩ < ε →
        ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ f (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q)) ∧
      ∀ S : Set E, (∀ v ∈ S, metricNorm g ⟨q, v⟩ < ε) → IsEmbedding (fun v : S => f ⟨q, v.1⟩))
    (fun q ε ε' hε h => ⟨fun v hv => h.1 v (hv.trans_le hε),
      fun S hS => h.2 S fun v hv => (hS v hv).trans_le hε⟩)
    (by
      intro q
      set e := chartAt E q
      have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := IsManifold.chart_mem_maximalAtlas q
      have hq : q ∈ e.source := mem_chart_source E q
      obtain ⟨U, hU, hUe⟩ := (hf q).eventually_fibre_estimate he hq
      have h2 : ∀ᶠ x in 𝓝 (zeroAt (E := E) q), f x ∈ e.source :=
        (hf q).continuousAt.eventually_mem
          (by rw [(hf q).apply_zero]; exact e.open_source.mem_nhds hq)
      obtain ⟨ε, hε, h⟩ := exists_radius_nhds g q (inter_mem hU (inter_mem h2 (hf q).1))
      refine ⟨ε, hε, ?_⟩
      filter_upwards [h, e.open_source.mem_nhds hq] with p hp hpe
      refine ⟨fun v hv => (hp ⟨p, v⟩ rfl hv).2.2, fun S hS => ?_⟩
      exact isEmbedding_fibre he hpe (fun v hv => (hp ⟨p, v⟩ rfl (hS v hv)).2.1)
        (fun v hv => (hp ⟨p, v⟩ rfl (hS v hv)).2.2.continuousAt)
        (fun v hv v' hv' => hUe _ (hp ⟨p, v⟩ rfl (hS v hv)).1 _ (hp ⟨p, v'⟩ rfl (hS v' hv')).1 rfl))
  -- the part of `TQ` over the balls `R_r(w)`
  let A : Set Q := {q | ∃ w ∈ W, q ∈ (ψ w).source ∧ ‖ψ w q‖ < r}
  have hA : IsOpen A := by
    have : A = ⋃ w ∈ W, {q | q ∈ (ψ w).source ∧ ‖ψ w q‖ < r} := by ext; simp [A, and_left_comm]
    rw [this]
    exact isOpen_biUnion fun w _ => isOpen_chartBall (ψ w) r
  have hfA : ∀ q ∈ A, (∀ v : E,
      ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ f (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q)) ∧
      ∀ S : Set E, IsEmbedding (fun v : S => f ⟨q, v.1⟩) := by
    rintro q ⟨w, hw, hq, hqr⟩
    have hsm : ∀ v : E,
        ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ f (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
      intro v
      have hO := (isOpen_over (ψ w)).mem_nhds (x := ⟨q, v⟩) hq
      have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (chartAdd (ψ w))
          (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) :=
        (contMDiffAt_symm_of_mem_maximalAtlas (hψ w hw) (by rw [honto w hw]; trivial)).comp _
          (((contMDiffOn_baseCoord (hψ w hw)).contMDiffAt hO).add
            ((contMDiffOn_vecCoord (hψ w hw)).contMDiffAt hO))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_chartBall (ψ w) r).preimage continuous_proj').mem_nhds
        (x := (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q)) ⟨hq, hqr⟩] with x hx
      exact hfa w hw x hx.1 hx.2.le
    refine ⟨hsm, fun S => ?_⟩
    have hval : ∀ v : E, f ⟨q, v⟩ = (ψ w).symm (ψ w q + dchart (ψ w) q v) :=
      fun v => hfa w hw ⟨q, v⟩ hq hqr.le
    have hval' : ∀ v : E, ψ w (f ⟨q, v⟩) = ψ w q + dchart (ψ w) q v := fun v => by
      rw [hval, (ψ w).right_inv (by rw [honto w hw]; trivial)]
    refine isEmbedding_fibre (hψ w hw) hq (fun v _ => ?_) (fun v _ => (hsm v).continuousAt)
      (fun v _ v' _ => ?_)
    · rw [hval]; exact (ψ w).map_target (by rw [honto w hw]; trivial)
    · rw [hval', hval', add_sub_add_left_eq_sub, sub_self, norm_zero]; positivity
  let O : Set (TangentBundle 𝓘(ℝ, E) Q) :=
    {x | metricNorm g x < ε ∨ x.proj ∈ A ∧ metricNorm g x < R}
  have hfib : ∀ q : Q, ∃ ρ, ({v : TangentSpace 𝓘(ℝ, E) q |
      (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O} =
      {v | metricNorm g (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) < ρ}) := by
    intro q
    by_cases hq : q ∈ A
    · exact ⟨max ε R, by ext v; simp [O, hq]⟩
    · exact ⟨ε, by ext v; simp [O, hq]⟩
  have hgood : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ f x := by
    rintro ⟨q, v⟩ (hx | hx)
    · exact (hP q).1 v hx
    · exact (hfA q hx.1).1 v
  let L : LocalAddition E Q :=
    { O := O
      isOpen := (isOpen_lt (continuous_metricNorm g) continuous_const).union
        ((hA.preimage continuous_proj').inter
          (isOpen_lt (continuous_metricNorm g) continuous_const))
      zero_mem := fun q => Or.inl (by rw [metricNorm_zero]; exact hε)
      convex := fun q => by
        obtain ⟨ρ, hρ⟩ := hfib q
        rw [hρ]
        exact convex_metricNorm_lt g q ρ
      ex := f
      smooth := fun x hx => (hgood x hx).contMDiffWithinAt
      ex_zero := fun q => (hf q).apply_zero
      deriv_zero := fun q => (hf q).2.self_of_nhds.2.mfderiv
      embedding := fun q => by
        by_cases hq : q ∈ A
        · exact (hfA q hq).2 {v : E | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O}
        · refine (hP q).2 {v : E | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O} fun v hv => ?_
          exact hv.resolve_right fun h => hq h.1 }
  exact ⟨L, ε, hε, fun x hx => Or.inl hx, fun w hw x hx hxr hxR =>
    Or.inr ⟨⟨w, hw, hx, hxr⟩, hxR⟩, fun w hw x hx hxr => hfa w hw x hx hxr.le⟩

/-- A local addition that is the addition of `ψ` over `R_r`, `r ≥ 2`, is affine in `ψ`. -/
theorem isAffineIn_of_eq_chartAdd {L : LocalAddition E Q} {ψ : OpenPartialHomeomorph Q E}
    (honto : ψ.target = univ) {r : ℝ} (hr : 2 ≤ r)
    (h : ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ ψ.source → ‖ψ x.proj‖ < r →
      L.ex x = chartAdd ψ x) : L.IsAffineIn ψ := by
  intro p hp hp2 V _
  have ht : ψ p + dchart ψ p V ∈ ψ.target := by rw [honto]; trivial
  rw [h ⟨p, V⟩ hp (hp2.trans_le hr)]
  exact ⟨ψ.map_target ht, ψ.right_inv ht⟩

/-- **Memoir Definition 3.6 (3) for given charts.** Let `ψ_w`, `w ∈ W`, be the charts of
Definition 3.6 (2) on the closed manifold `Q`: smooth, centred at `w`, onto `E`, with disjoint
closures of the domains.  Then there are data `GoodExpData E Q W` with these charts, a smooth
Riemannian metric `g`, and `ε > 0` such that

* over `R₅(w)` the metric `g` is the pull-back of the Euclidean metric by `ψ_w`;
* `{|v|_g < ε} ⊆ O`, while over `R₅(w)` all `v` with `|v|_g = |Tψ_w v| < 5` lie in `O`, and there
  `ex(p, v) = ψ_w⁻¹(ψ_w(p) + Tψ_w(p) v)`. -/
theorem exists_goodExpData_of_charts [CompactSpace Q] [T2Space Q] (W : Finset Q)
    (ψ : Q → OpenPartialHomeomorph Q E)
    (hψ : ∀ w ∈ W, ψ w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hcen : ∀ w ∈ W, w ∈ (ψ w).source ∧ ψ w w = 0) (honto : ∀ w ∈ W, (ψ w).target = univ)
    (hdisj : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
      Disjoint (closure (ψ w).source) (closure (ψ w').source)) :
    ∃ (D : GoodExpData E Q W) (g : RiemMetric E Q) (ε : ℝ), D.ψ = ψ ∧
      (∀ w ∈ W, IsFlatOver g (ψ w) 5) ∧
      0 < ε ∧ (∀ x, metricNorm g x < ε → x ∈ D.L.O) ∧
      ∀ w ∈ W, ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (ψ w).source → ‖ψ w x.proj‖ < 5 →
        D.L.ex x = chartAdd (ψ w) x ∧ (‖vecCoord (ψ w) x‖ < 5 → x ∈ D.L.O) := by
  have hd : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (ψ w).source (ψ w').source :=
    fun w hw w' hw' hne => (hdisj w hw w' hw' hne).mono subset_closure subset_closure
  obtain ⟨g, hg⟩ := exists_metric_isFlatOver W ψ hψ honto hd 5
  obtain ⟨L, ε, hε, hO, hOR, hL⟩ := exists_localAddition W ψ hψ honto hd g 5 5
  refine ⟨⟨ψ, hψ, hcen, honto, hdisj, L, fun w hw =>
    isAffineIn_of_eq_chartAdd (honto w hw) (by norm_num) (hL w hw)⟩, g, ε, rfl, hg, hε, hO,
    fun w hw x hx hxr => ⟨hL w hw x hx hxr, fun hv => hOR w hw x hx hxr ?_⟩⟩
  rwa [metricNorm_of_isFlatOver (hg w hw) hx hxr]

/-- **Memoir Definition 3.6 (2)–(3) on an arbitrary closed manifold.** For every finite set `W ⊂ Q`
and neighbourhoods `U(w)` there are

* charts `ψ_w : (R(w), w) → (E, 0)` onto `E` with disjoint closures of the domains, contained in
  `U(w)`, and a local addition affine in every `ψ_w` (`GoodExpData E Q W`);
* a smooth Riemannian metric `g` which over `R₅(w)` is the pull-back of the Euclidean metric;
* `ε > 0` with `{|v|_g < ε} ⊆ O`, while over `R₅(w)` all `v` with `|v|_g = |Tψ_w v| < 5` lie in `O`,
  and there `ex(p, v) = ψ_w⁻¹(ψ_w(p) + Tψ_w(p) v)`. -/
theorem exists_goodExpData [CompactSpace Q] [T2Space Q] (W : Finset Q) (U : Q → Set Q)
    (hU : ∀ w ∈ W, U w ∈ 𝓝 w) :
    ∃ (D : GoodExpData E Q W) (g : RiemMetric E Q) (ε : ℝ),
      (∀ w ∈ W, closure (D.ψ w).source ⊆ U w) ∧ (∀ w ∈ W, IsFlatOver g (D.ψ w) 5) ∧
      0 < ε ∧ (∀ x, metricNorm g x < ε → x ∈ D.L.O) ∧
      ∀ w ∈ W, ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (D.ψ w).source → ‖D.ψ w x.proj‖ < 5 →
        D.L.ex x = chartAdd (D.ψ w) x ∧ (‖vecCoord (D.ψ w) x‖ < 5 → x ∈ D.L.O) := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_disjoint_charts (E := E) W U hU
  obtain ⟨D, g, ε, hD, h⟩ := exists_goodExpData_of_charts W ψ h1 h2 h3 h5
  subst hD
  exact ⟨D, g, ε, h4, h⟩

/-- The data of Definition 3.6 (2)–(3) exist for every finite subset of a closed manifold. -/
theorem nonempty_goodExpData [CompactSpace Q] [T2Space Q] (W : Finset Q) :
    Nonempty (GoodExpData E Q W) :=
  let ⟨D, _⟩ := exists_goodExpData (E := E) W (fun _ => univ) fun _ _ => univ_mem
  ⟨D⟩

end GWMemoir.General

import GWMemoir.ComplexTransport

/-!
# An open subset `V ⊊ E` as the target manifold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7), Definition 3.6
(3) (p. 65) and p. 93, for a target manifold `Q = V`, an open subset of a finite-dimensional real
inner-product space `E` with the charts of Mathlib (`TopologicalSpace.Opens`): one chart,
the restriction of the identity of `E`.

* `ncQ_tcc`: the tangent coordinate changes of `V` are the identity;
* `ncQ_contMDiffAt_iff`, `ncQ_mfderiv`: a map `w : M → V` is smooth, and has derivative, as
  `w` read in `E`;
* `ncQ_inTangentCoordinates`, `ncQ_acs`, `ncQ_contMDiff_J`: an almost complex structure on `V`
  is a smooth field `V → End E` with square `−1`; `ncQ_restrict` restricts one of `E`;
* **`ncQ_localAddition`**: for `V ≠ E`, the local addition `ex(q, v) = q + v` on the open, fibrewise
  convex set `‖v‖ < dist(q, Vᶜ)` (`ncQ_O`), with `d(ex_q)(v) = 1` there (`ncQ_dex`), so that its
  complex transport is `Γ(q + v, q) = ½ (1 − J(q + v) J(q))` (`ncQ_transport`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section
namespace GWMemoir
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : TopologicalSpace.Opens E}
  {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

lemma ncQ_extChartAt_apply (x y : V) : extChartAt 𝓘(ℝ, E) x y = (y : E) := by
  rw [extChartAt_coe, TopologicalSpace.Opens.chartAt_eq]
  rfl

lemma ncQ_writtenIn (w : M → V) (x : M) :
    extChartAt 𝓘(ℝ, E) (w x) ∘ w ∘ (extChartAt I x).symm =
      extChartAt 𝓘(ℝ, E) ((w x : V) : E) ∘ (Subtype.val ∘ w) ∘ (extChartAt I x).symm := by
  funext p
  simp only [comp_apply, ncQ_extChartAt_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    id]

lemma ncQ_continuousAt_iff (w : M → V) (x : M) :
    ContinuousAt w x ↔ ContinuousAt (Subtype.val ∘ w) x :=
  Topology.IsInducing.subtypeVal.continuousAt_iff

/-- **Smoothness into an open subset** is smoothness of the composite with the inclusion. -/
lemma ncQ_contMDiffAt_iff {n : WithTop ℕ∞} (w : M → V) (x : M) :
    ContMDiffAt I 𝓘(ℝ, E) n w x ↔ ContMDiffAt I 𝓘(ℝ, E) n (Subtype.val ∘ w) x := by
  rw [contMDiffAt_iff, contMDiffAt_iff, ncQ_continuousAt_iff, ncQ_writtenIn]
  rfl

lemma ncQ_mdifferentiableAt_iff (w : M → V) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, E) w x ↔ MDifferentiableAt I 𝓘(ℝ, E) (Subtype.val ∘ w) x := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff, ncQ_continuousAt_iff]
  unfold writtenInExtChartAt
  rw [ncQ_writtenIn]
  rfl

/-- **The derivative of a map into an open subset** is that of the composite with the inclusion. -/
lemma ncQ_mfderiv (w : M → V) (x : M) :
    mfderiv I 𝓘(ℝ, E) w x = mfderiv I 𝓘(ℝ, E) (Subtype.val ∘ w) x := by
  unfold mfderiv
  rw [ncQ_mdifferentiableAt_iff]
  unfold writtenInExtChartAt
  rw [ncQ_writtenIn]
  rfl

lemma ncQ_tcc (x y z : V) :
    tangentCoordChange 𝓘(ℝ, E) x y z = ContinuousLinearMap.id ℝ E := by
  rw [tangentCoordChange_def, ncQ_extChartAt_apply, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ]
  set e := chartAt E (x : E) with he
  have hx : ((x : E) ∈ e.source) := by simp [he, chartAt_self_eq]
  have hz : ((z : E) ∈ e.source) := by simp [he, chartAt_self_eq]
  have hT : (e.subtypeRestr ⟨x⟩).target ∈ 𝓝 (e z) :=
    (e.subtypeRestr ⟨x⟩).open_target.mem_nhds (e.map_subtype_source ⟨x⟩ hz)
  have hez : e z = (z : E) := by simp [he, chartAt_self_eq]
  rw [hez] at hT
  have heq : (extChartAt 𝓘(ℝ, E) y ∘ (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[𝓝 (z : E)] id := by
    filter_upwards [hT] with p hp
    have h1 := e.subtypeRestr_symm_apply ⟨x⟩ hp
    simp only [comp_apply, ncQ_extChartAt_apply, id]
    rw [extChartAt_coe_symm, TopologicalSpace.Opens.chartAt_eq]
    simp only [comp_apply, modelWithCornersSelf_coe_symm, id] at h1 ⊢
    rw [h1, he, chartAt_self_eq]
    rfl
  rw [heq.fderiv_eq, fderiv_id]


lemma ncQ_mem_chart_source (x y : V) : x ∈ (chartAt E y).source := by
  rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  simp [chartAt_self_eq]

/-- A field of endomorphisms of `TV` read in the charts is the field itself. -/
lemma ncQ_inTangentCoordinates (J : V → E →L[ℝ] E) (x₀ x : V) :
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id J x₀ x = J x := by
  rw [inTangentCoordinates_eq _ _ _ (ncQ_mem_chart_source _ _) (ncQ_mem_chart_source _ _),
    tangentBundleCore_coordChange_achart, tangentBundleCore_coordChange_achart,
    ← tangentCoordChange_def, ← tangentCoordChange_def, ncQ_tcc, ncQ_tcc]
  rfl

/-- The almost complex structure on `V` of a smooth field `F` with `F² = −1`. -/
def ncQ_acs (F : V → E →L[ℝ] E) (hsq : ∀ q, F q ∘L F q = -ContinuousLinearMap.id ℝ E)
    (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ F) : AlmostComplexStructure E V where
  J := F
  sq := hsq
  smooth x₀ := by
    refine (hF x₀).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    exact ncQ_inTangentCoordinates F x₀ x

/-- An almost complex structure on `V` is a smooth field. -/
lemma ncQ_contMDiff_J (J : AlmostComplexStructure E V) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ J.J := fun x₀ =>
  (J.smooth x₀).congr_of_eventuallyEq (Eventually.of_forall fun x =>
    (ncQ_inTangentCoordinates J.J x₀ x).symm)

/-- **The restriction to `V` of an almost complex structure on `E`.** -/
def ncQ_restrict (J : AlmostComplexStructure E E) : AlmostComplexStructure E V :=
  ncQ_acs (fun q => J.J q) (fun q => J.sq q)
    (J.contDiff_model.contMDiff.comp contMDiff_subtype_val)

lemma ncQ_restrict_J (J : AlmostComplexStructure E E) (q : V) :
    (ncQ_restrict J).J q = J.J q := rfl

/-! ## The local addition -/

lemma ncQ_mfderiv_val (q : V) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : V → E) q = ContinuousLinearMap.id ℝ E := by
  have h := ncQ_mfderiv (I := 𝓘(ℝ, E)) (id : V → V) q
  rw [mfderiv_id] at h
  exact h.symm

/-- `(q, v) ↦ (q, v)`, `TV → E × E`. -/
def ncQ_flat (p : TangentBundle 𝓘(ℝ, E) V) : ModelProd E E := ((p.proj : E), (p.2 : E))

lemma contMDiff_ncQ_flat :
    ContMDiff 𝓘(ℝ, E).tangent (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (ncQ_flat (V := V)) := by
  have h1 := (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := ∞) (U := V)).contMDiff_tangentMap
    (m := ∞) (by simp)
  have h2 := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, E)) (n := ∞)).comp h1
  refine h2.congr fun p => ?_
  simp only [comp_apply, ncQ_flat, tangentMap, ncQ_mfderiv_val]
  rfl

lemma ncQ_flat_mk (q : V) (v : E) :
    ncQ_flat (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) V) = ((q : E), v) := rfl

/-- The distance to the complement of `V`. -/
def ncQ_rho (V : TopologicalSpace.Opens E) (x : E) : ℝ := Metric.infDist x (V : Set E)ᶜ

lemma ncQ_rho_pos (hV : ((V : Set E)ᶜ).Nonempty) (q : V) : 0 < ncQ_rho V q :=
  (IsClosed.notMem_iff_infDist_pos V.isOpen.isClosed_compl hV).1 (fun h => h q.2)

lemma ncQ_add_mem {x v : E} (h : ‖v‖ < ncQ_rho V x) : x + v ∈ V := by
  by_contra hc
  have := Metric.infDist_le_dist_of_mem (x := x) (show x + v ∈ (V : Set E)ᶜ from hc)
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg] at this
  exact absurd h (not_lt.2 this)

lemma continuous_ncQ_rho : Continuous (ncQ_rho V) := Metric.continuous_infDist_pt _

open scoped Classical in
/-- `ex(q, v) = q + v` when `q + v ∈ V`. -/
def ncQ_ex (p : TangentBundle 𝓘(ℝ, E) V) : V :=
  if h : (p.proj : E) + (show E from p.2) ∈ V then ⟨_, h⟩ else p.proj

lemma ncQ_ex_val {q : V} {v : E} (h : (q : E) + v ∈ V) :
    ((ncQ_ex (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) V) : V) : E) = q + v := by
  rw [ncQ_ex, dif_pos h]

/-- The domain `‖v‖ < dist(q, Vᶜ)`. -/
def ncQ_O (V : TopologicalSpace.Opens E) : Set (TangentBundle 𝓘(ℝ, E) V) :=
  {p | ‖(show E from p.2)‖ < ncQ_rho V p.proj}

lemma isOpen_ncQ_O : IsOpen (ncQ_O V) := by
  change IsOpen (ncQ_flat ⁻¹' {z : ModelProd E E | ‖(z.2 : E)‖ < ncQ_rho V z.1})
  exact (isOpen_lt (continuous_snd (X := E) (Y := E)).norm
    ((continuous_ncQ_rho (V := V)).comp continuous_fst)).preimage
    (contMDiff_ncQ_flat (V := V)).continuous

/-- **`d(ex_q)(v) = 1`** for `‖v‖ < dist(q, Vᶜ)`. -/
lemma ncQ_dex {q : V} {v : E} (hv : ‖v‖ < ncQ_rho V q) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => ncQ_ex (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) V)) v =
      ContinuousLinearMap.id ℝ E := by
  rw [ncQ_mfderiv, mfderiv_eq_fderiv]
  have he : (Subtype.val ∘ fun w : E => ncQ_ex (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) V)) =ᶠ[𝓝 v]
      fun w => (q : E) + w := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : E)) (ε := ncQ_rho V q)).mem_nhds
      (by rwa [Metric.mem_ball, dist_zero_right])] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ncQ_ex_val (ncQ_add_mem hw)
  rw [he.fderiv_eq, fderiv_const_add, fderiv_fun_id]

variable (V) in
/-- **The local addition `ex(q, v) = q + v` of an open `V ⊊ E`**, on `‖v‖ < dist(q, Vᶜ)`. -/
def ncQ_localAddition (hV : ((V : Set E)ᶜ).Nonempty) : LocalAddition E V where
  O := ncQ_O V
  isOpen := isOpen_ncQ_O
  zero_mem q := by
    have h := ncQ_rho_pos hV q
    rw [← norm_zero (E := E)] at h
    exact h
  convex q := by
    intro x hx y hy a b ha hb hab
    have h := convex_ball (0 : E) (ncQ_rho V q) (x := show E from x) (y := show E from y)
      (mem_ball_zero_iff.2 hx) (mem_ball_zero_iff.2 hy) ha hb hab
    exact mem_ball_zero_iff.1 h
  ex := ncQ_ex
  smooth p hp := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [ncQ_contMDiffAt_iff]
    have hadd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun z : ModelProd E E => z.1 + z.2) := by
      have h' : ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun z : E × E => z.1 + z.2) :=
        contMDiff_iff_contDiff.2 (contDiff_fst.add contDiff_snd)
      rw [modelWithCornersSelf_prod] at h'; exact h'
    refine ((hadd.comp (contMDiff_ncQ_flat (V := V))) p).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ncQ_O.mem_nhds hp] with z hz
    exact ncQ_ex_val (ncQ_add_mem hz)
  ex_zero q := by
    apply Subtype.ext
    have h := ncQ_ex_val (q := q) (v := 0) (by rw [add_zero]; exact q.2)
    rw [add_zero] at h
    exact h
  deriv_zero q := ncQ_dex (by rw [norm_zero]; exact ncQ_rho_pos hV q)
  embedding q := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    have e : (Subtype.val ∘ fun v : {v : TangentSpace 𝓘(ℝ, E) q //
        (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) V) ∈ ncQ_O V} =>
          ncQ_ex (⟨q, v.1⟩ : TangentBundle 𝓘(ℝ, E) V)) = fun v => (q : E) + (v.1 : E) := by
      funext v; exact ncQ_ex_val (ncQ_add_mem v.2)
    rw [e]
    exact (Homeomorph.addLeft (q : E)).isEmbedding.comp Topology.IsEmbedding.subtypeVal

/-- **The complex transport of `ex = +` on `V`**: `Γ(q + v, q) = ½ (1 − J(q + v) J(q))` for
`‖v‖ < dist(q, Vᶜ)`. -/
theorem ncQ_transport (hV : ((V : Set E)ᶜ).Nonempty) (J : AlmostComplexStructure E V) {q : V}
    {v : E} (hv : ‖v‖ < ncQ_rho V q) :
    (ncQ_localAddition V hV).transport J q v =
      complexPart (J.J q) (J.J (ncQ_ex (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) V)))
        (ContinuousLinearMap.id ℝ E) := by
  unfold LocalAddition.transport LocalAddition.dex
  rw [show (ncQ_localAddition V hV).ex = ncQ_ex from rfl, ncQ_dex hv]

end GWMemoir

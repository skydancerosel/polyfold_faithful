import GWMemoir.Witnesses
import GWMemoir.ComplexTransport
import GWMemoir.SectionSpaces

/-!
# A local addition on the round sphere, and a centre that needs two charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (3) (p. 65)
and §4 (pp. 93–121), for the target manifold `Q = S²`, Mathlib's unit sphere of `ℝ³` with its
stereographic atlas (`GWMemoir.S2`), which is not covered by one chart.

* **`ncM_localAddition`**: the local addition of `S²` given by radial projection,
  `ex(q, v) = (q + v) / ‖q + v‖` for `v ∈ T_q S² = q^⊥` (read through `T ι = GWMemoir.incD`), on
  all of `TS²`.  It is smooth (`contMDiff_ncM_ex`), `ex(q, 0) = q`, `d(ex_q)(0) = id`
  (`ncM_deriv_zero`), and each `ex_q` is an embedding of `T_q S²` onto the open hemisphere
  `⟪q, ·⟫ > 0`, with inverse `y ↦ ⟪q, y⟫⁻¹ y − q` (`ncM_embedding`).
* **`ncM_witness_centre`**: the centre `u = id : sphere3.S → S²` is smooth and onto, so its image
  lies in no chart domain of `S²` (`ncM_range_not_chart`: the chart at `v` is the
  stereographic projection from `−v` and omits that point).  With the almost complex structure
  `GWMemoir.jStd` of `S²` this gives the data `(Q, J, ex, u)` of §4 with a centre whose image needs
  several charts.
* **`ncM_sectionAtlas`**: a section atlas for `u = id` exists (`GWMemoir.exists_sectionAtlas`), so
  the blocks and the closed subspaces `sectionSpace`, `fibreSpace` of §3 are defined at this
  centre; each disc representative is read in the stereographic chart at `u(centre)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section
namespace GWMemoir

/-! ## The radial retraction near any nonzero point -/

theorem ncM_contMDiffAt_retr {y : E3} (hy : y ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) ∞ retr y := by
  have : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) ∞ (fun z : U0 => retr z) ⟨y, hy⟩ := by
    refine (contMDiff_retrU ⟨y, hy⟩).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => ?_)
    change retr z = retrU z
    have hz : (z : E3) ≠ 0 := z.2
    rw [retr, dif_pos hz]
  exact contMDiffAt_subtype_iff.1 this

theorem ncM_retr_coe {y : E3} (hy : y ≠ 0) : ((retr y : S2) : E3) = ‖y‖⁻¹ • y := by
  rw [retr, dif_pos hy]
  rfl

/-! ## The lift `q + T ι (v)` -/

/-- `(q, v) ↦ q + T ι(v)`, `TS² → ℝ³`. -/
def ncM_lift (p : TangentBundle 𝓘(ℝ, E2) S2) : E3 := (p.proj : E3) + incD p.proj p.2

theorem contMDiff_ncM_lift : ContMDiff 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3) ∞ ncM_lift := by
  have h1 := (contMDiff_coe_sphere (m := ∞) (n := 2) (E := E3)).contMDiff_tangentMap
    (m := ∞) (by simp)
  have h2 := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, E3)) (n := ∞)).comp h1
  have hadd : ContMDiff (𝓘(ℝ, E3).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞
      (fun z : ModelProd E3 E3 => z.1 + z.2) := by
    have h' : ContMDiff 𝓘(ℝ, E3 × E3) 𝓘(ℝ, E3) ∞ (fun z : E3 × E3 => z.1 + z.2) :=
      contMDiff_iff_contDiff.2 (contDiff_fst.add contDiff_snd)
    rw [modelWithCornersSelf_prod] at h'; exact h'
  refine (hadd.comp h2).congr fun p => ?_
  rfl

theorem ncM_inner_lift (q : S2) (v : E2) :
    inner ℝ (q : E3) ((q : E3) + incD q v) = 1 := by
  rw [inner_add_right, inner_incD, add_zero, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q]
  norm_num

theorem ncM_lift_ne_zero (q : S2) (v : E2) : (q : E3) + incD q v ≠ 0 := by
  intro h
  have := ncM_inner_lift q v
  rw [h, inner_zero_right] at this
  norm_num at this

/-! ## The local addition -/

/-- `ex(q, v) = (q + v) / ‖q + v‖`. -/
def ncM_ex (p : TangentBundle 𝓘(ℝ, E2) S2) : S2 := retr (ncM_lift p)

theorem ncM_ex_coe (q : S2) (v : E2) :
    ((ncM_ex ⟨q, v⟩ : S2) : E3) = ‖(q : E3) + incD q v‖⁻¹ • ((q : E3) + incD q v) :=
  ncM_retr_coe (ncM_lift_ne_zero q v)

theorem contMDiff_ncM_ex : ContMDiff 𝓘(ℝ, E2).tangent 𝓘(ℝ, E2) ∞ ncM_ex := fun p =>
  (ncM_contMDiffAt_retr (ncM_lift_ne_zero p.proj p.2)).comp p (contMDiff_ncM_lift p)

theorem ncM_ex_zero (q : S2) : ncM_ex ⟨q, 0⟩ = q := by
  change retr ((q : E3) + incD q 0) = q
  rw [map_zero, add_zero, retr_coe]

theorem ncM_deriv_zero (q : S2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => ncM_ex ⟨q, v⟩) 0 = ContinuousLinearMap.id ℝ E2 := by
  have hld : DifferentiableAt ℝ (fun v : E2 => (q : E3) + incD q v) 0 :=
    (incD q).differentiableAt.const_add _
  have hl : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun v : E2 => (q : E3) + incD q v) 0 :=
    hld.mdifferentiableAt
  have hl' : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun v : E2 => (q : E3) + incD q v) 0 = incD q := by
    rw [mfderiv_eq_fderiv, fderiv_const_add, ContinuousLinearMap.fderiv]
  have h0 : (q : E3) + incD q 0 = q := by rw [map_zero, add_zero]
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr ((q : E3) + incD q 0) := by
    rw [h0]
    exact (contMDiffAt_retr q).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (retr ∘ fun v : E2 => (q : E3) + incD q v) 0 = _
  rw [mfderiv_comp 0 hr hl, hl']
  refine ContinuousLinearMap.ext fun e => ?_
  change mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr ((q : E3) + incD q 0) (incD q e) = e
  rw [h0]
  exact retrD_incD q e

/-- The open hemisphere `⟪q, ·⟫ > 0`. -/
def ncM_hemi (q : S2) : Set S2 := {y | 0 < inner ℝ (q : E3) (y : E3)}

theorem ncM_ex_mem_hemi (q : S2) (v : E2) : ncM_ex ⟨q, v⟩ ∈ ncM_hemi q := by
  change 0 < inner ℝ (q : E3) ((ncM_ex ⟨q, v⟩ : S2) : E3)
  rw [ncM_ex_coe, inner_smul_right, ncM_inner_lift, mul_one]
  exact inv_pos.2 (norm_pos_iff.2 (ncM_lift_ne_zero q v))

/-- The inverse of `ex_q` on the hemisphere: `y ↦ T ι⁻¹(⟪q, y⟫⁻¹ y − q)`. -/
def ncM_exInv (q : S2) (y : S2) : E2 :=
  retrD q ((inner ℝ (q : E3) (y : E3))⁻¹ • (y : E3) - q)

theorem ncM_exInv_ex (q : S2) (v : E2) : ncM_exInv q (ncM_ex ⟨q, v⟩) = v := by
  have hw := ncM_lift_ne_zero q v
  have hn : ‖(q : E3) + incD q v‖ ≠ 0 := norm_ne_zero_iff.2 hw
  unfold ncM_exInv
  rw [ncM_ex_coe, inner_smul_right, ncM_inner_lift, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hn, one_smul, add_sub_cancel_left, retrD_incD]

theorem continuousOn_ncM_exInv (q : S2) : ContinuousOn (ncM_exInv q) (ncM_hemi q) := by
  have hc : Continuous fun y : S2 => inner ℝ (q : E3) (y : E3) :=
    continuous_const.inner continuous_subtype_val
  refine (retrD q).continuous.comp_continuousOn ?_
  refine ContinuousOn.sub ?_ continuousOn_const
  have hi : ContinuousOn (fun y : S2 => (inner ℝ (q : E3) (y : E3))⁻¹) (ncM_hemi q) :=
    hc.continuousOn.inv₀ fun y hy => ne_of_gt hy
  exact hi.smul (continuous_subtype_val (p := fun y : E3 => y ∈ S2)).continuousOn

theorem ncM_embedding (q : S2) :
    Topology.IsEmbedding (fun v : {v : TangentSpace 𝓘(ℝ, E2) q //
      (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ (univ : Set (TangentBundle 𝓘(ℝ, E2) S2))} =>
        ncM_ex ⟨q, v.1⟩) := by
  set T := {v : TangentSpace 𝓘(ℝ, E2) q //
    (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ (univ : Set (TangentBundle 𝓘(ℝ, E2) S2))}
  have hg : Continuous fun v : T => ncM_ex ⟨q, v.1⟩ := by
    have hi : Continuous fun v : E2 => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) :=
      FiberBundle.continuous_totalSpaceMk E2 (TangentSpace 𝓘(ℝ, E2)) q
    exact (contMDiff_ncM_ex.continuous.comp hi).comp continuous_subtype_val
  let g' : T → ncM_hemi q := fun v => ⟨ncM_ex ⟨q, v.1⟩, ncM_ex_mem_hemi q v.1⟩
  let h' : ncM_hemi q → T := fun y => ⟨ncM_exInv q y, trivial⟩
  have hli : LeftInverse h' g' := fun v => Subtype.ext (ncM_exInv_ex q v.1)
  have hh' : Continuous h' :=
    ((continuousOn_ncM_exInv q).domRestrict).subtype_mk _
  have hg' : Continuous g' := hg.subtype_mk _
  exact Topology.IsEmbedding.subtypeVal.comp (hli.isEmbedding hh' hg')

/-- **The local addition of the round sphere**: `ex(q, v) = (q + v) / ‖q + v‖` on all of
`TS²`. -/
def ncM_localAddition : LocalAddition E2 S2 where
  O := univ
  isOpen := isOpen_univ
  zero_mem _ := trivial
  convex _ := fun _ _ _ _ _ _ _ _ _ => trivial
  ex := ncM_ex
  smooth := contMDiff_ncM_ex.contMDiffOn
  ex_zero := ncM_ex_zero
  deriv_zero := ncM_deriv_zero
  embedding := ncM_embedding

theorem ncM_localAddition_ex_coe (q : S2) (v : E2) :
    ((ncM_localAddition.ex ⟨q, v⟩ : S2) : E3) =
      ‖(q : E3) + incD q v‖⁻¹ • ((q : E3) + incD q v) :=
  ncM_ex_coe q v

/-! ## A centre whose image needs two charts -/

/-- **The centre** `u = id : sphere3.S → S²`. -/
def ncMU (y : sphere3.S) : S2 := y

theorem contMDiff_ncMU : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ncMU := contMDiff_id

theorem ncMU_surjective : Surjective ncMU := fun y => ⟨y, rfl⟩

/-- The chart of `S²` at `v` omits the point `−v`. -/
theorem ncM_neg_not_mem_chart (v : S2) : -v ∉ (chartAt E2 v).source := by
  have h : (chartAt E2 v).source = {-v}ᶜ := stereographic'_source (n := 2) (-v)
  rw [h]
  exact fun hv => hv rfl

/-- **No chart domain of `S²` contains the image of `u`.** -/
theorem ncM_range_not_chart (v : S2) : ¬ range ncMU ⊆ (chartAt E2 v).source := by
  intro h
  obtain ⟨y, hy⟩ := ncMU_surjective (-v)
  exact ncM_neg_not_mem_chart v (h ⟨y, hy⟩)

/-- **The data of §4 on `Q = S²` with a centre needing several charts**: the almost complex
structure `jStd`, the local addition `ncM_localAddition` (radial projection, on all of `TS²`) and
the smooth centre `u = id`, whose image lies in no chart domain. -/
theorem ncM_witness_centre :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ncMU ∧ (∀ v : S2, ¬ range ncMU ⊆ (chartAt E2 v).source) ∧
      ncM_localAddition.O = univ ∧ (∀ q : S2, ncM_localAddition.ex ⟨q, 0⟩ = q) ∧
      (∀ x : S2, (jStd.J x).comp (jStd.J x) = -ContinuousLinearMap.id ℝ E2) :=
  ⟨contMDiff_ncMU, ncM_range_not_chart, rfl, ncM_ex_zero, jStd.sq⟩

/-- **A section atlas at `u = id`**: disc charts of `sphere3` whose images under `u` lie in the
chart of `S²` at the image of their centre. -/
theorem ncM_sectionAtlas : Nonempty (SectionAtlas (E := E2) sphere3 ncMU) :=
  exists_sectionAtlas sphere3 ncMU contMDiff_ncMU.continuous rfl

end GWMemoir

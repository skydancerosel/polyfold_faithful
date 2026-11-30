import GWMemoir.S2DegLinChart
import GWMemoir.LocalAdditionDiffeo

/-!
# A local addition of a general target `Q` read in a chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), p. 93 and
§3.1 (p. 66), for a finite-dimensional manifold `Q` (Mathlib's `IsManifold 𝓘(ℝ, E) ∞ Q`, `E` a
finite-dimensional real inner-product space) which need not be covered by one chart, with a local
addition `L` (`GWMemoir.LocalAddition`, the reading of Definition 3.6 (3)) and an almost complex
structure `J`.  Write `φ = φ_w` for the chart of `Q` at `w`, `q = φ⁻¹ x` and `T(x) = Γ_{w → q}`
for the change of trivialization.

* `qEx w (x, c) = ex(q, T(x) c)` (`qEx_eq`), `qE w = φ ∘ qEx w`, smooth on the open set `qDom w`
  where `x` lies in the chart, `(q, T c) ∈ O` and the value lies in the chart (`contDiffOn_qE`;
  this is `L` read in the chart of `TQ` at `(w, 0)`);
* `qD1`, `qD2`: the partial derivatives; **`qD2_eq`**: `D₂ qE (x, c) = Γ_{e → w} ∘ d(ex_q)(T c) ∘
  T(x)`, `e = ex(q, T c)`;
* `qJ w x = J(q)` in the chart, smooth on the chart target (`contDiffOn_qJ`);
* `qGam w (x, c)`: the transport `Γ(ex(q, T c), q)` in the chart; **`qGam_eq`**, `qGam_zero`,
  **`exists_qGam_isUnit`** (over a compact subset of the chart target);
* `qGood w`: where the transport in the chart is invertible, with `contDiffOn_qGamInv`;
* `qFu J L u η`: the section `f_u(η)(y) = Γ(ex(u y, η y), u y)⁻¹ ∂̄_J(ex(u, η))(y)` of (4.2) for
  a centre `u : S² → Q`; `qFu_zero`, `qFu_mem`, `qFu_isAntiOff`.

For `Q = S²` with the radial local addition these are `GWMemoir.s2E`, `GWMemoir.s2Gam` and
`GWMemoir.s2Fu`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory Bundle
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Charts of `Q` -/

section Charts

lemma q_symm_mem_source (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    (extChartAt 𝓘(ℝ, E) w).symm x ∈ (extChartAt 𝓘(ℝ, E) w).source :=
  (extChartAt 𝓘(ℝ, E) w).map_target hx

lemma q_mdifferentiableAt_symm (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm x := by
  have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) hx
  rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h

/-- The derivative of the inverse chart is `Γ_{w → q}`, `q = φ⁻¹ x`. -/
lemma q_mfderiv_symm (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm x =
      tangentCoordChange 𝓘(ℝ, E) w ((extChartAt 𝓘(ℝ, E) w).symm x)
        ((extChartAt 𝓘(ℝ, E) w).symm x) := by
  rw [(q_mdifferentiableAt_symm w hx).mfderiv, tangentCoordChange_def,
    (extChartAt 𝓘(ℝ, E) w).right_inv hx]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe]
  rfl

/-- The derivative of the chart at `w`, at a point `e` of its source, is `Γ_{e → w}`. -/
lemma q_mfderiv_chart (w e : Q) (he : e ∈ (extChartAt 𝓘(ℝ, E) w).source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w) e =
      tangentCoordChange 𝓘(ℝ, E) e w e := by
  rw [extChartAt_source] at he
  have h := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, E)) he
  rw [← h]
  rfl

lemma q_mdifferentiableAt_chart (w e : Q) (he : e ∈ (extChartAt 𝓘(ℝ, E) w).source) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w) e :=
  mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at he)

lemma q_tcc_inv (w y : Q) (hy : y ∈ (extChartAt 𝓘(ℝ, E) w).source) (v : E) :
    tangentCoordChange 𝓘(ℝ, E) w y y (tangentCoordChange 𝓘(ℝ, E) y w y v) = v := by
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
    tangentCoordChange_self (mem_extChartAt_source y)]

lemma q_tcc_inv' (w y : Q) (hy : y ∈ (extChartAt 𝓘(ℝ, E) w).source) (v : E) :
    tangentCoordChange 𝓘(ℝ, E) y w y (tangentCoordChange 𝓘(ℝ, E) w y y v) = v := by
  rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩,
    tangentCoordChange_self hy]

/-- The change of trivialization `Γ_{b → a}` at `b` as a unit, with inverse `Γ_{a → b}`. -/
def qTccUnit (a b : Q) (hb : b ∈ (extChartAt 𝓘(ℝ, E) a).source) : (E →L[ℝ] E)ˣ where
  val := tangentCoordChange 𝓘(ℝ, E) b a b
  inv := tangentCoordChange 𝓘(ℝ, E) a b b
  val_inv := ContinuousLinearMap.ext fun v => q_tcc_inv' a b hb v
  inv_val := ContinuousLinearMap.ext fun v => q_tcc_inv a b hb v

lemma contMDiffAt_q_symm (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) w).symm x :=
  ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) w) x hx).contMDiffAt
    ((isOpen_extChartAt_target w).mem_nhds hx)

/-- The chart of `TQ` at `(w, 0)` on the vector `v` at a point `p` of the chart at `w`. -/
lemma tchart_apply (w p : Q) (v : E) :
    LocalAddition.tchart w (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) Q) =
      (extChartAt 𝓘(ℝ, E) w p, tangentCoordChange 𝓘(ℝ, E) p w p v) := by
  rw [Prod.ext_iff, LocalAddition.tchart_fst]
  exact ⟨rfl, rfl⟩

lemma tchart_symm_apply (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) (c : E) :
    (LocalAddition.tchart w).symm (x, c) =
      (⟨(extChartAt 𝓘(ℝ, E) w).symm x, tangentCoordChange 𝓘(ℝ, E) w
        ((extChartAt 𝓘(ℝ, E) w).symm x) ((extChartAt 𝓘(ℝ, E) w).symm x) c⟩ :
          TangentBundle 𝓘(ℝ, E) Q) := by
  set q := (extChartAt 𝓘(ℝ, E) w).symm x
  have hq : q ∈ (extChartAt 𝓘(ℝ, E) w).source := q_symm_mem_source w hx
  have h1 : LocalAddition.tchart w (⟨q, tangentCoordChange 𝓘(ℝ, E) w q q c⟩ :
      TangentBundle 𝓘(ℝ, E) Q) = (x, c) := by
    rw [tchart_apply, (extChartAt 𝓘(ℝ, E) w).right_inv hx, q_tcc_inv' w q hq]
  rw [← h1]
  refine (LocalAddition.tchart w).left_inv ?_
  rw [LocalAddition.mem_tchart_source]
  rwa [extChartAt_source] at hq

lemma mem_tchart_target (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) (c : E) :
    (x, c) ∈ (LocalAddition.tchart w).target := by
  rw [LocalAddition.tchart, FiberBundle.extChartAt_target]
  refine ⟨⟨hx, ?_⟩, mem_univ _⟩
  change (extChartAt 𝓘(ℝ, E) w).symm x ∈ (chartAt E w).source
  rw [← extChartAt_source 𝓘(ℝ, E)]
  exact q_symm_mem_source w hx

lemma fst_mem_of_tchart_target (w : Q) {xc : E × E} (h : xc ∈ (LocalAddition.tchart w).target) :
    xc.1 ∈ (extChartAt 𝓘(ℝ, E) w).target := by
  rw [LocalAddition.tchart, FiberBundle.extChartAt_target] at h
  exact h.1.1

end Charts

/-! ## 2. The local addition in a chart -/

section Ex

variable (L : LocalAddition E Q)

/-- The local addition read through the chart of `TQ` at `(w, 0)`: `ex(q, T(x) c)`. -/
def qEx (w : Q) (xc : E × E) : Q := L.ex ((LocalAddition.tchart w).symm xc)

lemma qEx_eq (w : Q) {xc : E × E} (hx : xc.1 ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    qEx L w xc = L.ex ⟨(extChartAt 𝓘(ℝ, E) w).symm xc.1, tangentCoordChange 𝓘(ℝ, E) w
      ((extChartAt 𝓘(ℝ, E) w).symm xc.1) ((extChartAt 𝓘(ℝ, E) w).symm xc.1) xc.2⟩ := by
  rw [qEx, ← tchart_symm_apply w hx xc.2]

/-- **The local addition in the chart at `w`**: `qE w (x, c) = φ(ex(φ⁻¹ x, T(x) c))`. -/
def qE (w : Q) (xc : E × E) : E := extChartAt 𝓘(ℝ, E) w (qEx L w xc)

/-- The open set where `x` lies in the chart, `(q, T c)` lies in `O` and the value lies in the
chart. -/
def qDom (w : Q) : Set (E × E) :=
  (LocalAddition.tchart w).target ∩
    (LocalAddition.tchart w).symm ⁻¹' (L.O ∩ L.ex ⁻¹' (extChartAt 𝓘(ℝ, E) w).source)

lemma isOpen_qDom (w : Q) : IsOpen (qDom L w) := by
  have hO : IsOpen (L.O ∩ L.ex ⁻¹' (extChartAt 𝓘(ℝ, E) w).source) :=
    L.smooth.continuousOn.isOpen_inter_preimage L.isOpen (isOpen_extChartAt_source w)
  exact (continuousOn_extChartAt_symm _).isOpen_inter_preimage (isOpen_extChartAt_target _) hO

variable {L} in
lemma qDom_fst {w : Q} {xc : E × E} (h : xc ∈ qDom L w) :
    xc.1 ∈ (extChartAt 𝓘(ℝ, E) w).target := fst_mem_of_tchart_target w h.1

variable {L} in
lemma qDom_ex {w : Q} {xc : E × E} (h : xc ∈ qDom L w) :
    qEx L w xc ∈ (extChartAt 𝓘(ℝ, E) w).source := h.2.2

lemma qEx_zero (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    qEx L w (x, 0) = (extChartAt 𝓘(ℝ, E) w).symm x := by
  rw [qEx_eq L w (xc := (x, 0)) hx, map_zero]
  exact L.ex_zero _

lemma zero_mem_qDom (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    (x, (0 : E)) ∈ qDom L w := by
  refine ⟨mem_tchart_target w hx 0, ?_, ?_⟩
  · rw [tchart_symm_apply w hx, map_zero]; exact L.zero_mem _
  · change qEx L w (x, 0) ∈ (extChartAt 𝓘(ℝ, E) w).source
    rw [qEx_zero L w hx]
    exact q_symm_mem_source w hx

theorem contDiffOn_qE (w : Q) : ContDiffOn ℝ ∞ (qE L w) (qDom L w) := by
  have h := (contMDiffOn_iff.1 L.smooth).2 (⟨w, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) w
  exact h.congr_mono (fun _ _ => rfl) (fun _ h => h)

lemma qE_zero (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    qE L w (x, 0) = x := by
  rw [qE, qEx_zero L w hx, (extChartAt 𝓘(ℝ, E) w).right_inv hx]

lemma qE_symm (w : Q) {xc : E × E} (h : xc ∈ qDom L w) :
    (extChartAt 𝓘(ℝ, E) w).symm (qE L w xc) = qEx L w xc :=
  (extChartAt 𝓘(ℝ, E) w).left_inv (qDom_ex h)

lemma qE_mem_target (w : Q) {xc : E × E} (h : xc ∈ qDom L w) :
    qE L w xc ∈ (extChartAt 𝓘(ℝ, E) w).target :=
  (extChartAt 𝓘(ℝ, E) w).map_source (qDom_ex h)

end Ex

/-! ## 3. The fibre derivative of the local addition in a chart -/

section D2

variable (L : LocalAddition E Q)

/-- The fibre derivative `D₂ qE (x, c)`. -/
def qD2 (w : Q) (xc : E × E) : E →L[ℝ] E :=
  (fderiv ℝ (qE L w) xc).comp (ContinuousLinearMap.inr ℝ E E)

/-- The base derivative `D₁ qE (x, c)`. -/
def qD1 (w : Q) (xc : E × E) : E →L[ℝ] E :=
  (fderiv ℝ (qE L w) xc).comp (ContinuousLinearMap.inl ℝ E E)

theorem contDiffOn_fderiv_qE (w : Q) :
    ContDiffOn ℝ ∞ (fun xc => fderiv ℝ (qE L w) xc) (qDom L w) :=
  (contDiffOn_qE L w).fderiv_of_isOpen (isOpen_qDom L w) (by simp)

theorem contDiffOn_qD2 (w : Q) : ContDiffOn ℝ ∞ (qD2 L w) (qDom L w) :=
  (contDiffOn_fderiv_qE L w).clm_comp contDiffOn_const

theorem contDiffOn_qD1 (w : Q) : ContDiffOn ℝ ∞ (qD1 L w) (qDom L w) :=
  (contDiffOn_fderiv_qE L w).clm_comp contDiffOn_const

lemma differentiableAt_qE (w : Q) {xc : E × E} (h : xc ∈ qDom L w) :
    DifferentiableAt ℝ (qE L w) xc :=
  ((contDiffOn_qE L w).contDiffAt ((isOpen_qDom L w).mem_nhds h)).differentiableAt (by simp)

/-- **The fibre derivative in the chart**: for `(x, c) ∈ qDom w`, with `q = φ⁻¹ x`,
`T = Γ_{w → q}` and `e = ex(q, T c)`, `D₂ qE (x, c) = Γ_{e → w} ∘ d(ex_q)(T c) ∘ T`. -/
theorem qD2_eq (w : Q) {xc : E × E} (h : xc ∈ qDom L w) :
    qD2 L w xc = (tangentCoordChange 𝓘(ℝ, E) (qEx L w xc) w (qEx L w xc)).comp
      ((L.dex ((extChartAt 𝓘(ℝ, E) w).symm xc.1)
        (tangentCoordChange 𝓘(ℝ, E) w ((extChartAt 𝓘(ℝ, E) w).symm xc.1)
          ((extChartAt 𝓘(ℝ, E) w).symm xc.1) xc.2)).comp
        (tangentCoordChange 𝓘(ℝ, E) w ((extChartAt 𝓘(ℝ, E) w).symm xc.1)
          ((extChartAt 𝓘(ℝ, E) w).symm xc.1))) := by
  obtain ⟨x, c⟩ := xc
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target := qDom_fst h
  set q := (extChartAt 𝓘(ℝ, E) w).symm x
  have hq : q ∈ (extChartAt 𝓘(ℝ, E) w).source := q_symm_mem_source w hx
  set T := tangentCoordChange 𝓘(ℝ, E) w q q
  set Ti := tangentCoordChange 𝓘(ℝ, E) q w q
  have hTi : ∀ v, T (Ti v) = v := q_tcc_inv w q hq
  have hiT : ∀ v, Ti (T v) = v := q_tcc_inv' w q hq
  set g : E → E := fun v => qE L w (x, Ti v)
  set e := qEx L w (x, c)
  have he : e ∈ (extChartAt 𝓘(ℝ, E) w).source := qDom_ex h
  -- `g` near `T c`
  have hpi : HasFDerivAt (fun v : E => ((x, Ti v) : E × E))
      ((ContinuousLinearMap.inr ℝ E E).comp Ti) (T c) := by
    have := (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (Ti (T c))).comp (T c) Ti.hasFDerivAt
    exact this
  have hxc : ((x, Ti (T c)) : E × E) = (x, c) := by rw [hiT]
  have hgd : HasFDerivAt g ((fderiv ℝ (qE L w) (x, c)).comp
      ((ContinuousLinearMap.inr ℝ E E).comp Ti)) (T c) := by
    have h2 : HasFDerivAt (qE L w) (fderiv ℝ (qE L w) (x, c)) (x, Ti (T c)) := by
      rw [hxc]; exact (differentiableAt_qE L w h).hasFDerivAt
    exact h2.comp (T c) hpi
  have hgc : g (T c) = qE L w (x, c) := by simp only [g, hiT]
  have hev : ∀ᶠ v in 𝓝 (T c), L.ex ⟨q, v⟩ = (extChartAt 𝓘(ℝ, E) w).symm (g v) := by
    have hm : ∀ᶠ v in 𝓝 (T c), ((x, Ti v) : E × E) ∈ qDom L w := by
      have hc : ContinuousAt (fun v : E => ((x, Ti v) : E × E)) (T c) :=
        hpi.differentiableAt.continuousAt
      exact hc.preimage_mem_nhds (by rw [hxc]; exact (isOpen_qDom L w).mem_nhds h)
    filter_upwards [hm] with v hv
    rw [qE_symm L w hv, qEx_eq L w (xc := (x, Ti v)) hx]
    exact congrArg (fun t : E => L.ex ⟨q, t⟩) (hTi v).symm
  have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm (g (T c)) := by
    rw [hgc]; exact q_mdifferentiableAt_symm w (qE_mem_target L w h)
  have hmd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => L.ex ⟨q, v⟩) (T c) =
      (tangentCoordChange 𝓘(ℝ, E) w e e).comp ((fderiv ℝ (qE L w) (x, c)).comp
        ((ContinuousLinearMap.inr ℝ E E).comp Ti)) := by
    rw [Filter.EventuallyEq.mfderiv_eq (show (fun v : E => L.ex ⟨q, v⟩) =ᶠ[𝓝 (T c)]
      ((extChartAt 𝓘(ℝ, E) w).symm ∘ g) from hev)]
    rw [mfderiv_comp (T c) hs hgd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hgd.fderiv, hgc, q_mfderiv_symm w (qE_mem_target L w h), qE_symm L w h]
    rfl
  have hdex : L.dex q (T c) = (tangentCoordChange 𝓘(ℝ, E) w e e).comp
      ((fderiv ℝ (qE L w) (x, c)).comp ((ContinuousLinearMap.inr ℝ E E).comp Ti)) := hmd
  rw [hdex]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [qD2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [q_tcc_inv' w e he, hiT]

end D2

/-! ## 4. The almost complex structure and the transport in a chart -/

section Gam

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

/-- `J(φ⁻¹ x)` read in the chart at `w`. -/
def qJ (w : Q) (x : E) : E →L[ℝ] E := qJMat J w ((extChartAt 𝓘(ℝ, E) w).symm x)

theorem contDiffAt_qJ (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    ContDiffAt ℝ ∞ (qJ J w) x := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact (contMDiffAt_qJMat J (q_symm_mem_source w hx)).comp x (contMDiffAt_q_symm w hx)

theorem contDiffOn_qJ (w : Q) : ContDiffOn ℝ ∞ (qJ J w) (extChartAt 𝓘(ℝ, E) w).target :=
  fun _ hx => (contDiffAt_qJ J w hx).contDiffWithinAt

/-- **The transport in the chart at `w`**:
`complexPart (J̃(x)) (J̃(qE (x, c))) (D₂ qE (x, c))`. -/
def qGam (w : Q) (xc : E × E) : E →L[ℝ] E :=
  complexPart (qJ J w xc.1) (qJ J w (qE L w xc)) (qD2 L w xc)

lemma contDiffOn_qJfst (w : Q) :
    ContDiffOn ℝ ∞ (fun xc : E × E => qJ J w xc.1) (qDom L w) :=
  (contDiffOn_qJ J w).comp contDiff_fst.contDiffOn fun _ h => qDom_fst h

lemma contDiffOn_qJE (w : Q) :
    ContDiffOn ℝ ∞ (fun xc => qJ J w (qE L w xc)) (qDom L w) :=
  (contDiffOn_qJ J w).comp (contDiffOn_qE L w) fun _ h => qE_mem_target L w h

theorem contDiffOn_qGam (w : Q) : ContDiffOn ℝ ∞ (qGam J L w) (qDom L w) :=
  ((contDiffOn_qD2 L w).sub (((contDiffOn_qJE J L w).clm_comp (contDiffOn_qD2 L w)).clm_comp
    (contDiffOn_qJfst J L w))).const_smul _

/-- **The transport read in the chart**: for `(x, c) ∈ qDom w`, with `q = φ⁻¹ x`,
`T = Γ_{w → q}` and `e = ex(q, T c)`, `qGam w (x, c) = Γ_{e → w} ∘ Γ(ex(q, T c), q) ∘ T`. -/
theorem qGam_eq (w : Q) {xc : E × E} (h : xc ∈ qDom L w) :
    qGam J L w xc = (tangentCoordChange 𝓘(ℝ, E) (qEx L w xc) w (qEx L w xc)).comp
      ((L.transport J ((extChartAt 𝓘(ℝ, E) w).symm xc.1)
        (tangentCoordChange 𝓘(ℝ, E) w ((extChartAt 𝓘(ℝ, E) w).symm xc.1)
          ((extChartAt 𝓘(ℝ, E) w).symm xc.1) xc.2)).comp
        (tangentCoordChange 𝓘(ℝ, E) w ((extChartAt 𝓘(ℝ, E) w).symm xc.1)
          ((extChartAt 𝓘(ℝ, E) w).symm xc.1))) := by
  have hx := qDom_fst h
  have he := qDom_ex h
  rw [qGam, qD2_eq L w h, qJ, qJ, qE_symm L w h, qJMat, qJMat]
  rw [complexPart_conj (q_tcc_inv w _ (q_symm_mem_source w hx)) (q_tcc_inv w _ he)]
  congr 2

/-- **`qGam w (x, 0) = id`.** -/
theorem qGam_zero (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    qGam J L w (x, 0) = ContinuousLinearMap.id ℝ E := by
  rw [qGam_eq J L w (zero_mem_qDom L w hx)]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, map_zero]
  have h0 : L.transport J ((extChartAt 𝓘(ℝ, E) w).symm x) (0 : E) =
      ContinuousLinearMap.id ℝ E := L.transport_zero J _
  rw [h0, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, qEx_zero L w hx]
  exact q_tcc_inv' w _ (q_symm_mem_source w hx) v

/-- **Uniform invertibility near the zero section**: over a compact subset `K` of the chart
target there is `ε₀ > 0` such that `(x, c) ∈ qDom w` and `qGam w (x, c)` is invertible for
`x ∈ K`, `‖c‖ ≤ ε₀`. -/
theorem exists_qGam_isUnit (w : Q) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) w).target) :
    ∃ ε₀ > 0, ∀ x ∈ K, ∀ c : E, ‖c‖ ≤ ε₀ → (x, c) ∈ qDom L w ∧ IsUnit (qGam J L w (x, c)) := by
  set W := qDom L w ∩ qGam J L w ⁻¹' {T | IsUnit T}
  have hW : IsOpen W :=
    (contDiffOn_qGam J L w).continuousOn.isOpen_inter_preimage (isOpen_qDom L w) Units.isOpen
  have hKW : K ×ˢ ({0} : Set E) ⊆ W := by
    rintro ⟨x, c⟩ ⟨hxK, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    refine ⟨zero_mem_qDom L w (hKt hxK), ?_⟩
    change IsUnit (qGam J L w (x, 0))
    rw [qGam_zero J L w (hKt hxK)]; exact isUnit_one
  obtain ⟨δ, hδ, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open hW hKW
  refine ⟨δ, hδ, fun x hx c hc => hsub ?_⟩
  refine mem_cthickening_of_dist_le (x, c) (x, 0) δ _ ⟨hx, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_le hδ.le hc

/-- The open set where the local addition stays in the chart and the transport is invertible. -/
def qGood (w : Q) : Set (E × E) := qDom L w ∩ qGam J L w ⁻¹' {T | IsUnit T}

lemma isOpen_qGood (w : Q) : IsOpen (qGood J L w) :=
  (contDiffOn_qGam J L w).continuousOn.isOpen_inter_preimage (isOpen_qDom L w) Units.isOpen

lemma qGood_sub (w : Q) : qGood J L w ⊆ qDom L w := inter_subset_left

lemma contDiffOn_qGamInv (w : Q) :
    ContDiffOn ℝ ∞ (fun xc => Ring.inverse (qGam J L w xc)) (qGood J L w) := by
  intro xc hxc
  have h1 : ContDiffAt ℝ ∞ (qGam J L w) xc :=
    (contDiffOn_qGam J L w).contDiffAt ((isOpen_qDom L w).mem_nhds hxc.1)
  have hu : IsUnit (qGam J L w xc) := hxc.2
  have h2 : ContDiffAt ℝ ∞ Ring.inverse (qGam J L w xc) := by
    have := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
    rwa [hu.unit_spec] at this
  exact (h2.comp xc h1).contDiffWithinAt

/-- If the transport read in the chart at `w` is invertible at `(X, c)`, so is the transport at
`φ⁻¹ X`, at the vector `Γ_{w → φ⁻¹ X} c`. -/
theorem isUnit_transport_of_qGam (w : Q) {X c : E} (hdom : (X, c) ∈ qDom L w)
    (h : IsUnit (qGam J L w (X, c))) :
    IsUnit (L.transport J ((extChartAt 𝓘(ℝ, E) w).symm X)
      (tangentCoordChange 𝓘(ℝ, E) w ((extChartAt 𝓘(ℝ, E) w).symm X)
        ((extChartAt 𝓘(ℝ, E) w).symm X) c)) := by
  set q := (extChartAt 𝓘(ℝ, E) w).symm X
  have hq : q ∈ (extChartAt 𝓘(ℝ, E) w).source := q_symm_mem_source w (qDom_fst hdom)
  have hes : qEx L w (X, c) ∈ (extChartAt 𝓘(ℝ, E) w).source := qDom_ex hdom
  set UB := qTccUnit w (qEx L w (X, c)) hes
  set UT := qTccUnit w q hq
  set Γ := L.transport J q (tangentCoordChange 𝓘(ℝ, E) w q q c)
  have hG : qGam J L w (X, c) = (UB : E →L[ℝ] E) * Γ * ((UT⁻¹ : (E →L[ℝ] E)ˣ)) := by
    rw [qGam_eq J L w hdom]
    rfl
  have e : Γ = ↑UB⁻¹ * qGam J L w (X, c) * (UT : E →L[ℝ] E) := by
    rw [hG, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul,
      mul_one]
  rw [e]
  exact (UB⁻¹.isUnit.mul h).mul UT.isUnit

end Gam

/-! ## 5. The section of (4.2) at a centre `u : S² → Q` -/

section Fu

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

/-- **The section at the centre `u`** (Memoir (4.2), p. 102), for a local addition `L` of `Q`:
`f_u(η)(y) = Γ(ex(u(y), η(y)), u(y))⁻¹ ∂̄_J(ex(u, η))(y)`. -/
def qFu (u : sphere3.S → Q) (η : Section E sphere3) : Form E sphere3 := fun y =>
  Ring.inverse (L.transport J (u y) (η y)) ∘L sphere3.dbar J (fun x => L.ex ⟨u x, η x⟩) y

/-- `f_u(0) = ∂̄_J u`. -/
theorem qFu_zero (u : sphere3.S → Q) : qFu J L u 0 = sphere3.dbar J u := by
  funext y
  have e : (fun x => L.ex ⟨u x, (0 : Section E sphere3) x⟩) = u :=
    funext fun x => L.ex_zero (u x)
  have e2 : L.transport J (u y) ((0 : Section E sphere3) y) = ContinuousLinearMap.id ℝ E :=
    L.transport_zero J (u y)
  simp only [qFu, e, e2]
  rw [← ContinuousLinearMap.one_def, Ring.inverse_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]

/-- **`f_u(η)(y)` is anti-linear for `(j, J(u(y)))`** where the transport is invertible. -/
theorem qFu_mem (u : sphere3.S → Q) (η : Section E sphere3) (y : sphere3.S)
    (h : IsUnit (L.transport J (u y) (η y))) :
    qFu J L u η y ∈ sphere3.antiLinearForms J (u y) y := by
  obtain ⟨U, hU⟩ := h
  set w : sphere3.S → Q := fun x => L.ex ⟨u x, η x⟩
  have hd := (NodalSurface.mem_antiLinearForms J sphere3).1
    (NodalSurface.dbar_mem_antiLinearForms J sphere3 w y)
  have hc := L.transport_comp_J J (u y) (η y)
  rw [← hU] at hc
  have hinv : ∀ x, (↑U⁻¹ : E →L[ℝ] E) ((U : E →L[ℝ] E) x) = x := fun x => by
    change ((↑U⁻¹ * ↑U : E →L[ℝ] E)) x = x
    rw [Units.inv_mul]; rfl
  have hinv' : ∀ x, (U : E →L[ℝ] E) ((↑U⁻¹ : E →L[ℝ] E) x) = x := fun x => by
    change ((↑U * ↑U⁻¹ : E →L[ℝ] E)) x = x
    rw [Units.mul_inv]; rfl
  have hcomm : ∀ x, J.J (u y) ((↑U⁻¹ : E →L[ℝ] E) x) =
      (↑U⁻¹ : E →L[ℝ] E) (J.J (w y) x) := fun x => by
    have h1 := congrArg (fun T => T ((↑U⁻¹ : E →L[ℝ] E) x)) hc
    simp only [ContinuousLinearMap.comp_apply, hinv'] at h1
    rw [← h1, hinv]
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  simp only [qFu, ← hU, Ring.inverse_unit, ContinuousLinearMap.comp_apply]
  rw [hcomm, hd v, map_neg]

/-- **`f_u(η)` lies in the fibre at `u` pointwise** if the transport is invertible at every
point. -/
theorem qFu_isAntiOff (u : sphere3.S → Q) (η : Section E sphere3)
    (h : ∀ y, IsUnit (L.transport J (u y) (η y))) :
    IsAntiOff J sphere3 u (qFu J L u η) :=
  fun y _ => qFu_mem J L u η y (h y)

end Fu

end S2Q

end GWMemoir

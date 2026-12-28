import SFT.MarkedInvariance.UnionCoords
import SFT.Marked.LocalSheetProduct
import SFT.Marked.IsotropyNull
import SFT.Invariance.SphereContinuous
import SFT.Invariance.SphereVarLift

/-!
# The parameters of a chart with a constant map on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§2.4 and 9.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13.2 and 14.

Let `X` be a chart which is adapted to the marked sphere. A parameter whose map has the constant value `(a, ι(q))` on the sphere is determined by `a`, `q` and the parameter with the map `0` on the sphere.

* `exists_valueFn`: a smooth function on `ℝᴺ` which gives the coordinates of a point `q` of `Q` near a given point, and its inverse.
* `ChartData.IsSphereChart.eq_zeroOp_add`, `rep_eq_zeroOp_add`: the decomposition of a parameter, and the replacement of the value.
* `ChartData.IsSphereChart.eventually_rep_mem_val`: the replacement of the value by a near value leads to points of the chart.
* **`MPolyfold.fderiv_chartVec_eq_zero`**: the derivative of a function which vanishes along a submanifold vanishes on the tangent vectors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization Polyfold.MPolyfold

noncomputable section

namespace SFT

universe u

/-! ## 1. Functions which vanish along a submanifold -/

section Tangent

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : MPolyfold Y} {m : ℕ} {N : Set Y}

/-- **The derivative of a function which vanishes along a submanifold vanishes on the tangent vectors**, at a point where the tangent vectors are reduced. -/
theorem MPolyfold.fderiv_chartVec_eq_zero (hN : P.IsSubmanifoldOfDim N m) {y : Y} (hy : y ∈ N) (hred : ∀ α ∈ P.submanifoldTangent N y, P.IsReducedVec y α) {ψ : MChart Y} (hψ : P.IsChart ψ) (hyψ : y ∈ ψ.source)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {κ : ψ.model.E 0 → Z} {κ' : ψ.model.E 0 →L[ℝ] Z} (hκ : HasFDerivAt κ κ' (ψ y)) (h0 : ∀ᶠ a in 𝓝[N] y, κ (ψ a) = 0) {α : P.TangentSpace} (hα : α ∈ P.submanifoldTangent N y) :
    κ' (chartVec hψ α) = 0 := by
  obtain ⟨V, hV, hyV, ⟨c⟩⟩ := P.exists_graphChart hN hy
  have hN' := hN.inter_isOpen hV
  have hy' : y ∈ N ∩ V := ⟨hy, hyV⟩
  have hT : P.submanifoldTangent (N ∩ V) y = P.submanifoldTangent N y := submanifoldTangent_inter_isOpen hV hyV
  have hd := dom_mem_nhds c hN'.1 hy' (by rw [hT]; exact hred)
  obtain ⟨D, h1, h2⟩ := (strictAlong_chart hN'.1 hy' hψ hyψ).exists_hasFDerivWithinAt c hy'
  have hα' : α ∈ P.submanifoldTangent (N ∩ V) y := hT.symm ▸ hα
  obtain ⟨v, hv⟩ : chartVec c.isChart α ∈ range (c.L y) := by rw [c.range_L y hy']; exact ⟨α, hα', rfl⟩
  have h3 : HasFDerivAt (fun u => κ (ψ (c.q u))) (κ'.comp (D.comp (c.L y))) (c.coord y) := by
    have h4 : ψ (c.q (c.coord y)) = ψ y := by rw [c.q_coord' hy']
    exact HasFDerivAt.comp (g := κ) (c.coord y) (h4.symm ▸ hκ) (h2.hasFDerivAt hd)
  have h5 : (fun u => κ (ψ (c.q u))) =ᶠ[𝓝 (c.coord y)] fun _ => 0 := by
    have hq : Tendsto c.q (𝓝 (c.coord y)) (𝓝[N] y) := by
      have h6 := (c.continuousOn_q _ (c.coord_mem_dom hy')).continuousAt hd
      rw [ContinuousAt, c.q_coord' hy'] at h6
      exact tendsto_nhdsWithin_iff.2 ⟨h6, Filter.eventually_of_mem hd fun u hu => (c.q_mem hu).1⟩
    exact hq.eventually h0
  have h7 := h3.unique ((hasFDerivAt_const (0 : Z) (c.coord y)).congr_of_eventuallyEq h5)
  have h8 := DFunLike.congr_fun h7 v
  have h9 : chartVec hψ α = D (c.L y v) := by rw [hv]; exact h1 α hα'.1
  rw [h9]
  exact h8

end Tangent

/-! ## 2. The coordinates of a point of `Q` -/

section Value

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth function on `Q` which agrees with a chart near a point of its domain. -/
theorem exists_contMDiff_eq_extChartAt_of_mem {q q₁ : Q} (hq : q ∈ (chartAt E q₁).source) : ∃ Φ : Q → E, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ ∧ ∀ᶠ q' in 𝓝 q, Φ q' = extChartAt 𝓘(ℝ, E) q₁ q' := by
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) q).mem_iff.1 ((chartAt E q₁).open_source.mem_nhds hq)
  refine ⟨fun q' => ρ q' • extChartAt 𝓘(ℝ, E) q₁ q', contMDiff_of_tsupport fun q' hq' => ?_, ?_⟩
  · have h1 : q' ∈ (chartAt E q₁).source := hρ (tsupport_smul_subset_left ρ _ hq')
    exact ρ.contMDiffAt.smul (contMDiffAt_extChartAt' h1)
  · filter_upwards [ρ.eventuallyEq_one] with q' h1
    rw [h1]; exact one_smul _ _

/-- **The coordinates of a point of `Q` near `q` as a smooth function `g` on the space `V` which contains `Q`**, with the inverse map `G`. -/
theorem exists_valueFn (e : E ≃L[ℝ] Par k) {emb : Q → V} (hemb : IsProperEmbedding E emb) {q q₁ : Q} (hq : q ∈ (chartAt E q₁).source) :
    ∃ (g : V → Par k) (G : Par k → V) (U : Set Q), ContDiff ℝ ∞ g ∧ IsOpen U ∧ q ∈ U ∧ U ⊆ (chartAt E q₁).source ∧ (∀ q' ∈ U, g (emb q') = valueChart e q₁ q') ∧
      ∀ q' ∈ (chartAt E q₁).source, G (valueChart e q₁ q') = emb q' ∧ DifferentiableAt ℝ G (valueChart e q₁ q') := by
  obtain ⟨Φ, hΦ, h1⟩ := exists_contMDiff_eq_extChartAt_of_mem hq
  obtain ⟨F, hF, hF1⟩ := exists_contDiff_extension hemb hΦ
  obtain ⟨U, hU, hUo, hqU⟩ := _root_.mem_nhds_iff.1 (inter_mem h1 ((chartAt E q₁).open_source.mem_nhds hq))
  refine ⟨fun v => e (F v), fun t => emb ((extChartAt 𝓘(ℝ, E) q₁).symm (e.symm t)), U, e.contDiff.comp hF, hUo, hqU, fun _ h => (hU h).2, fun q' hq' => ?_, fun q' hq' => ⟨?_, ?_⟩⟩
  · change e (F (emb q')) = e _
    rw [hF1]; exact congrArg e (hU hq').1
  · change emb ((extChartAt 𝓘(ℝ, E) q₁).symm (e.symm (e _))) = _
    rw [e.symm_apply_apply, (extChartAt 𝓘(ℝ, E) q₁).left_inv (by rw [extChartAt_source]; exact hq')]
  · have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (emb ∘ (extChartAt 𝓘(ℝ, E) q₁).symm) (extChartAt 𝓘(ℝ, E) q₁ q') := by
      refine (hemb.contMDiff _).comp _ ((contMDiffOn_extChartAt_symm q₁).contMDiffAt ?_)
      exact extChartAt_target_mem_nhds' ((extChartAt 𝓘(ℝ, E) q₁).map_source (by rw [extChartAt_source]; exact hq'))
    have h3 := (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp)
    have h4 : e.symm (valueChart e q₁ q') = extChartAt 𝓘(ℝ, E) q₁ q' := e.symm_apply_apply _
    exact DifferentiableAt.comp (g := emb ∘ (extChartAt 𝓘(ℝ, E) q₁).symm) (valueChart e q₁ q') (h4.symm ▸ h3) e.symm.differentiableAt

theorem valueChart_injOn (e : E ≃L[ℝ] Par k) (q₁ : Q) : InjOn (valueChart e q₁) (chartAt E q₁).source := fun a ha b hb h => by
  rw [← extChartAt_source 𝓘(ℝ, E)] at ha hb
  exact (extChartAt 𝓘(ℝ, E) q₁).injOn ha hb (e.injective h)

end Value

/-! ## 3. The parameters -/

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q]

/-- The value `(a, ι(u))` of the map at the point `y`, for a point off the discs. -/
def evCLM (X : ChartData δ) (y : (NodedSurface.sigma X.Y).S) : X.Sp 0 →L[ℝ] ℝ × RN X.N where
  toFun p := (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest p.1.2.2)
  map_add' p q := map_add ((endSystem δ X.hB).ev (ℝ × RN X.N) _ 0 y) (ZSp.rest p.1.2.2) (ZSp.rest q.1.2.2)
  map_smul' r p := map_smul ((endSystem δ X.hB).ev (ℝ × RN X.N) _ 0 y) r (ZSp.rest p.1.2.2)
  cont := ((endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y).continuous.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {j : Fin (X.B.top + 1)} (hX : X.IsSphereChart j)

include hX in
theorem mapOf_eq_ev (p : X.Sp 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.sph) : mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = evCLM X y p := by
  rw [mapOf_eq, hX.levelPart.free.stdMap_eq_zero X.𝓕.𝔅 X.L _ hy, add_zero]; rfl

/-- The constant vector with the value `w` on the sphere, as a linear function of `w`. -/
def constL : (ℝ × RN X.N) →L[ℝ] X.Sp 0 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ((0, 0, ZSp.mk 0 ((hX.levelPart.free.exists_constLin (N := X.N) X.hB).choose w)), 0)
      map_add' := fun w w' => by
        rw [map_add]
        exact Prod.ext (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl))) (add_zero _).symm
      map_smul' := fun r w => by
        rw [map_smul]
        exact Prod.ext (Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm rfl))) (smul_zero _).symm }

open Classical in
theorem ev_constL (w : ℝ × RN X.N) (y : (NodedSurface.sigma X.Y).S) : evCLM X y (hX.constL w) = if y ∈ X.sph then w else 0 := (hX.levelPart.free.exists_constLin (N := X.N) X.hB).choose_spec w y

/-- Two parameters with the same maps and the same other components agree. -/
theorem _root_.SFT.ChartData.sp_ext {p p' : X.Sp 0} (h1 : p.1.1 = p'.1.1) (h2 : p.1.2.1 = p'.1.2.1) (h3 : ZSp.par p.1.2.2 = ZSp.par p'.1.2.2) (h4 : p.2 = p'.2) (h5 : ∀ y, evCLM X y p = evCLM X y p') : p = p' :=
  Prod.ext (Prod.ext h1 (Prod.ext h2 (ZSp.ext h3 (EndSystem.ev_injective h5)))) h4

/-- The parameter `z` with the map `w` on the sphere. -/
def glueVal (z : X.Sp 0) (w : ℝ × RN X.N) : X.Sp 0 := hX.zeroOp 0 z + hX.constL w

open Classical in
theorem ev_glueVal (z : X.Sp 0) (w : ℝ × RN X.N) (y : (NodedSurface.sigma X.Y).S) : evCLM X y (hX.glueVal z w) = if y ∈ X.sph then w else evCLM X y z := by
  rw [glueVal, map_add, hX.ev_constL, show evCLM X y (hX.zeroOp 0 z) = (if y ∈ X.sph then (0 : ℝ) else 1) • evCLM X y z from hX.ev_zeroOp z y]
  split_ifs
  · rw [zero_smul, zero_add]
  · rw [one_smul, add_zero]

/-- **A parameter whose map has the constant value `w` on the sphere.** -/
theorem glueVal_eq_self {p : X.Sp 0} {w : ℝ × RN X.N} (h : ∀ y ∈ X.sph, evCLM X y p = w) : hX.glueVal p w = p := by
  classical
  refine ChartData.sp_ext (add_zero _) (add_zero _) (add_zero _) (add_zero _) fun y => ?_
  rw [hX.ev_glueVal]
  split_ifs with hy
  · exact (h y hy).symm
  · rfl

include hX in
theorem anchorLevel_of_const {p : X.Sp 0} {w : ℝ × RN X.N} (h : ∀ y ∈ X.sph, evCLM X y p = w) : anchorLevel X.𝓕.𝔅 X.L X.hB X.A p.1.2.2 j = w.1 := by
  unfold anchorLevel
  have h2 : ((X.A.Υ j).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 (X.A.nonempty j)).ne'
  rw [Finset.sum_congr rfl fun x hx => by rw [hX.mapOf_eq_ev p (hX.levelPart.anchor x hx), h x (hX.levelPart.anchor x hx)], Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ h2]

/-- The mean of the levels of the anchors on the sphere, as a linear function. -/
def levCLM (_ : X.IsSphereChart j) : X.Sp 0 →L[ℝ] ℝ := ((X.A.Υ j).card : ℝ)⁻¹ • ∑ x ∈ X.A.Υ j, (ContinuousLinearMap.fst ℝ ℝ (RN X.N)).comp (evCLM X x)

theorem levCLM_eq (p : X.Sp 0) : hX.levCLM p = anchorLevel X.𝓕.𝔅 X.L X.hB X.A p.1.2.2 j := by
  unfold levCLM anchorLevel
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun x hx => (congrArg Prod.fst (hX.mapOf_eq_ev p (hX.levelPart.anchor x hx))).symm)

theorem levCLM_of_const {p : X.Sp 0} {w : ℝ × RN X.N} (h : ∀ y ∈ X.sph, evCLM X y p = w) : hX.levCLM p = w.1 := (hX.levCLM_eq p).trans (hX.anchorLevel_of_const h)

/-- **The replacement of the value on the sphere** is an affine map. -/
theorem rep_eq_glueVal (p : X.Sp 0) (q : Q) : hX.rep q p = hX.glueVal p (hX.levCLM p, X.L.emb q) := by
  classical
  refine ChartData.sp_ext (add_zero _).symm (add_zero _).symm (add_zero _).symm (add_zero _).symm fun y => ?_
  rw [hX.ev_glueVal]
  refine (ev_replV hX.levelPart.free X.hB _ _ y).trans ?_
  rw [hX.levCLM_eq]
  rfl

theorem zeroOp_glueVal (z : X.Sp 0) (w : ℝ × RN X.N) : hX.zeroOp 0 (hX.glueVal z w) = hX.zeroOp 0 z := by
  classical
  refine ChartData.sp_ext (add_zero _) (add_zero _) (add_zero _) (add_zero _) fun y => ?_
  rw [show evCLM X y (hX.zeroOp 0 (hX.glueVal z w)) = _ from hX.ev_zeroOp _ y, show evCLM X y (hX.zeroOp 0 z) = _ from hX.ev_zeroOp z y]
  split_ifs with hy
  · rw [zero_smul, zero_smul]
  · exact congrArg _ ((hX.ev_glueVal z w y).trans (if_neg hy))

theorem levCLM_glueVal (z : X.Sp 0) (w : ℝ × RN X.N) : hX.levCLM (hX.glueVal z w) = w.1 := by
  classical
  exact hX.levCLM_of_const fun y hy => (hX.ev_glueVal z w y).trans (if_pos hy)

/-- **The replacement of the value by a near value leads to points of the chart**, if the sphere at the centre is constant with the value `q`. -/
theorem eventually_rep_mem_val {q : Q} (h₀ : hX.rep q X.center = X.center) : ∀ᶠ x : Q × X.Sp 0 in 𝓝 (q, X.center), x.2 ∈ X.O → hX.rep x.1 x.2 ∈ X.O := by
  have hc := hX.continuous_rep₂
  have hO := ChartData.mem_O_iff.1 X.center_mem
  obtain ⟨W, hW, hWe⟩ := (isRelOpen_tgtDom X.hβ X.𝓕.𝔅 X.R X.hB).2
  have h2 : Continuous fun x : Q × X.Sp 0 => (hX.rep x.1 x.2).1.2.2 := continuous_snd.comp (continuous_snd.comp (continuous_fst.comp hc))
  have e1 : ∀ᶠ x : Q × X.Sp 0 in 𝓝 (q, X.center), hX.rep x.1 x.2 ∈ X.U := hc.continuousAt.eventually (X.isOpen_U.mem_nhds (by
    change hX.rep q X.center ∈ _
    rw [h₀]; exact hO.1.1))
  have e2 : ∀ᶠ x : Q × X.Sp 0 in 𝓝 (q, X.center), (hX.rep x.1 x.2).1 ∈ W := (continuous_fst.comp hc).continuousAt.eventually (hW.mem_nhds (by
    change (hX.rep q X.center).1 ∈ W
    rw [h₀]; exact (hWe ▸ hO.1.2.1).1))
  have e3 : ∀ᶠ x : Q × X.Sp 0 in 𝓝 (q, X.center), (hX.rep x.1 x.2).1.2.2 ∈ X.K.dom X.L X.hB := h2.continuousAt.eventually ((Constraints.isOpen_dom (K := X.K) (L := X.L) (hB := X.hB)).mem_nhds (by
    change (hX.rep q X.center).1.2.2 ∈ _
    rw [h₀]; exact hO.1.2.2.1))
  filter_upwards [e1, e2, e3] with x h3 h4 h5 hp
  obtain ⟨q', p⟩ := x
  have g2 := r_nonneg hp
  obtain ⟨⟨-, -, g3, g4, g5⟩, g6⟩ := ChartData.mem_O_iff.1 hp
  refine ChartData.mem_O_iff.2 ⟨⟨h3, by rw [hWe]; exact ⟨h4, g2⟩, h5, ?_, ?_⟩, ?_⟩
  · exact (hX.tgt_rep q' p).trans (congrArg (fun x : (GSp δ X.hB X.N) 0 => ((p.1.1, p.1.2.1, replL hX.levelPart X.𝓕.𝔅 X.L q' x.2.2) : (GSp δ X.hB X.N) 0)) g4)
  · refine Constraints.kap_eq_of_sat h5 (Constraints.sat_replL hX.levelPart q' hX.pts_notMem ?_)
    have h6 := Constraints.sat_kap (K := X.K) (L := X.L) (hB := X.hB) g3
    rw [g5] at h6
    exact h6
  · exact (anchorLevel_replL hX.levelPart X.𝓕.𝔅 X.L q' p.1.2.2).trans g6

end ChartData.IsSphereChart

end SFT

import GWMemoir.General.DomainCompactnessPlane
import GWMemoir.General.StructureCharts
import GWMemoir.General.VaryingStructures

/-!
# Complex structures pulled back from the plane

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.

* `PlaneReg Ψ z`: `Ψ` is a local diffeomorphism at `z`; `pullI Ψ z = DΨ(z)⁻¹ i DΨ(z)`.
* `PlaneConv.pullI`: if `Ψ_n → id` after affine maps, then `Ψ_n^* i → i`.
* `exists_pullStructure`: an almost complex structure with given readings in local charts.
* `tendsto_pullStructure`: the convergence of such structures.
* `HolChart.trans_plane_symm`, `holChart_trans_plane`: the charts `Ψ⁻¹ ∘ φ` and `Ψ ∘ φ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open Complex (I)

noncomputable section

namespace GWMemoir.General

/-! ## 1. The plane -/

/-- `Ψ` is a local diffeomorphism at `z`. -/
def PlaneReg (Ψ : ℂ → ℂ) (z : ℂ) : Prop :=
  ContDiffAt ℝ ∞ Ψ z ∧ ∃ A : ℂ ≃L[ℝ] ℂ, (A : ℂ →L[ℝ] ℂ) = fderiv ℝ Ψ z

/-- `T⁻¹ i T`. -/
def conjI (T : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.inverse T).comp (nodeBel_Jc.comp T)

/-- **The structure `Ψ^* i`**: `DΨ(z)⁻¹ i DΨ(z)`. -/
def pullI (Ψ : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ := conjI (fderiv ℝ Ψ z)

lemma conjI_equiv (A : ℂ ≃L[ℝ] ℂ) (v : ℂ) : conjI A v = A.symm (I * A v) := by
  rw [conjI, ContinuousLinearMap.inverse_equiv]; rfl

lemma contDiffAt_conjI (A : ℂ ≃L[ℝ] ℂ) : ContDiffAt ℝ ∞ conjI (A : ℂ →L[ℝ] ℂ) :=
  (contDiffAt_map_inverse A).clm_comp (contDiffAt_const.clm_comp contDiffAt_id)

namespace PlaneReg

variable {Ψ Ψ' : ℂ → ℂ} {z : ℂ}

lemma injective (h : PlaneReg Ψ z) : Injective (fderiv ℝ Ψ z) := by
  obtain ⟨-, A, hA⟩ := h; rw [← hA]; exact A.injective

lemma hasFDerivAt (h : PlaneReg Ψ z) : HasFDerivAt Ψ (fderiv ℝ Ψ z) z :=
  (h.1.differentiableAt (by simp)).hasFDerivAt

lemma fderiv_pullI (h : PlaneReg Ψ z) (v : ℂ) : fderiv ℝ Ψ z (pullI Ψ z v) = I * fderiv ℝ Ψ z v := by
  obtain ⟨-, A, hA⟩ := h
  rw [pullI, ← hA, conjI_equiv]; exact A.apply_symm_apply _

lemma eq_pullI (h : PlaneReg Ψ z) {v w : ℂ} (hw : fderiv ℝ Ψ z w = I * fderiv ℝ Ψ z v) :
    w = pullI Ψ z v := h.injective (hw.trans (h.fderiv_pullI v).symm)

lemma pullI_sq (h : PlaneReg Ψ z) (v : ℂ) : pullI Ψ z (pullI Ψ z v) = -v := by
  refine h.injective ?_
  rw [h.fderiv_pullI, h.fderiv_pullI, map_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

lemma contDiffAt_pullI (h : PlaneReg Ψ z) : ContDiffAt ℝ ∞ (pullI Ψ) z := by
  obtain ⟨h1, A, hA⟩ := h
  have h2 : ContDiffAt ℝ ∞ conjI (fderiv ℝ Ψ z) := hA ▸ contDiffAt_conjI A
  exact ContDiffAt.fun_comp (g := conjI) (f := fderiv ℝ Ψ) z h2 (h1.fderiv_right (m := ∞) (by simp))

lemma congr (h : PlaneReg Ψ z) (he : Ψ' =ᶠ[𝓝 z] Ψ) : PlaneReg Ψ' z :=
  ⟨h.1.congr_of_eventuallyEq he, by rw [he.fderiv_eq]; exact h.2⟩

end PlaneReg

private lemma hasFDerivAt_affine_comp {Ψ : ℂ → ℂ} {T : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt Ψ T z) (a : ℝ) (c : ℂ) :
    HasFDerivAt (fun w => (a : ℂ) * Ψ w + c) (a • T) z := by
  refine ((h.const_smul a).add_const c).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp

/-- Affine changes in the target. -/
lemma planeReg_affine {Ψ : ℂ → ℂ} {z : ℂ} {a : ℝ} (ha : a ≠ 0) (c : ℂ)
    (h : PlaneReg (fun w => (a : ℂ) * Ψ w + c) z) : PlaneReg Ψ z := by
  have h1 : ContDiffAt ℝ ∞ Ψ z := by
    refine ((h.1.sub (contDiffAt_const (c := c))).const_smul a⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    simp [this]
  obtain ⟨A, hA⟩ := h.2
  have h2 := hasFDerivAt_affine_comp (h1.differentiableAt (by simp)).hasFDerivAt a c
  refine ⟨h1, A.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)⁻¹ : ℂ ≃L[ℝ] ℂ), ?_⟩
  ext1 v
  have h3 : A v = a • fderiv ℝ Ψ z v := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) (hA.trans h2.fderiv)
  change a⁻¹ • A v = _
  rw [h3, inv_smul_smul₀ ha]

lemma pullI_affine {Ψ : ℂ → ℂ} {z : ℂ} {a : ℝ} (ha : a ≠ 0) (c : ℂ)
    (h : PlaneReg (fun w => (a : ℂ) * Ψ w + c) z) : pullI (fun w => (a : ℂ) * Ψ w + c) z = pullI Ψ z := by
  have h1 := planeReg_affine ha c h
  ext1 v
  refine (h.eq_pullI ?_).symm
  rw [(hasFDerivAt_affine_comp h1.hasFDerivAt a c).fderiv]
  change a • fderiv ℝ Ψ z (pullI Ψ z v) = I * (a • fderiv ℝ Ψ z v)
  rw [h1.fderiv_pullI, mul_smul_comm]

lemma fderiv_id' (z : ℂ) : fderiv ℝ (fun w : ℂ => w) z = ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) :
    ℂ →L[ℝ] ℂ) := (hasFDerivAt_id z).fderiv

lemma planeReg_id (z : ℂ) : PlaneReg (fun w => w) z :=
  ⟨contDiffAt_id, ContinuousLinearEquiv.refl ℝ ℂ, (fderiv_id' z).symm⟩

lemma pullI_id (z : ℂ) : pullI (fun w => w) z = nodeBel_Jc := by
  ext1 v; rw [pullI, fderiv_id', conjI_equiv]; rfl

/-- Near a point where `Ψ` is `w ↦ a w + c` with `a > 0`, the structure is `i`. -/
lemma planeReg_of_affine {Ψ : ℂ → ℂ} {z : ℂ} {a : ℝ} (ha : a ≠ 0) {c : ℂ}
    (h : ∀ᶠ w in 𝓝 z, Ψ w = a * w + c) : PlaneReg Ψ z ∧ pullI Ψ z = nodeBel_Jc := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h1 : PlaneReg (fun w => ((a⁻¹ : ℝ) : ℂ) * Ψ w + -(a⁻¹ * c)) z := by
    refine (planeReg_id z).congr (h.mono fun w hw => ?_)
    change ((a⁻¹ : ℝ) : ℂ) * Ψ w + -(a⁻¹ * c) = w
    rw [hw]; push_cast; field_simp; ring
  refine ⟨planeReg_affine (inv_ne_zero ha) _ h1, ?_⟩
  rw [← pullI_affine (inv_ne_zero ha) _ h1, ← pullI_id z, pullI, pullI]
  congr 1
  refine Filter.EventuallyEq.fderiv_eq (h.mono fun w hw => ?_)
  change ((a⁻¹ : ℝ) : ℂ) * Ψ w + -(a⁻¹ * c) = w
  rw [hw]; push_cast; field_simp; ring

namespace PlaneConv

variable {Ψ : ℕ → ℂ → ℂ} {z : ℂ}

private lemma eventually_unit : ∀ᶠ T : ℂ →L[ℝ] ℂ in 𝓝 (fderiv ℝ (fun w : ℂ => w) z),
    ∃ A : ℂ ≃L[ℝ] ℂ, (A : ℂ →L[ℝ] ℂ) = T := by
  rw [fderiv_id']
  exact ContinuousLinearEquiv.nhds _

/-- For large `n` the maps are local diffeomorphisms near `z`. -/
theorem eventually_reg (h : PlaneConv Ψ z) : ∀ᶠ p in atTop ×ˢ 𝓝 z, PlaneReg (Ψ p.1) p.2 := by
  obtain ⟨a, c, ha, h1⟩ := h
  filter_upwards [h1.smooth, h1.fderiv_top.tendsto_zero.eventually eventually_unit] with p hp hp'
  exact planeReg_affine (ha p.1).ne' (c p.1) ⟨hp, hp'⟩

/-- **`Ψ_n^* i → i`** near `z`, with all derivatives. -/
theorem pullI (h : PlaneConv Ψ z) :
    PointJetConv ⊤ atTop (fun n => pullI (Ψ n)) (fun _ => nodeBel_Jc) z := by
  have hr := h.eventually_reg
  obtain ⟨a, c, ha, h1⟩ := h
  have h2 : PointJetConv ⊤ atTop (fun n w => conjI (fderiv ℝ (fun w => (a n : ℂ) * Ψ n w + c n) w))
      (fun w => conjI (fderiv ℝ (fun w : ℂ => w) w)) z := by
    refine PointJetConv.smooth_comp ?_ h1.fderiv_top
    filter_upwards [eventually_unit] with T hT
    obtain ⟨A, rfl⟩ := hT
    exact contDiffAt_conjI A
  refine h2.congr ?_ (Eventually.of_forall fun w => (pullI_id w).symm)
  filter_upwards [h1.smooth, h1.fderiv_top.tendsto_zero.eventually eventually_unit] with p hp hp'
  exact (pullI_affine (ha p.1).ne' (c p.1) ⟨hp, hp'⟩).symm

end PlaneConv

/-! ## 2. Structures with given readings -/

section Structure

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]

/-- `φ` is a smooth chart at `y`, equal to `q`. -/
structure ReadsAs (q : M → ℂ) (φ : OpenPartialHomeomorph M ℂ) (y : M) : Prop where
  smooth : SmoothChart φ
  mem : y ∈ φ.source
  eq : EqOn q φ φ.source

lemma ReadsAs.eventually {q : M → ℂ} {φ : OpenPartialHomeomorph M ℂ} {y : M} (h : ReadsAs q φ y) :
    ∀ᶠ x in 𝓝 y, ReadsAs q φ x := by
  filter_upwards [φ.open_source.mem_nhds h.mem] with x hx using ⟨h.smooth, hx, h.eq⟩

/-- The reading at the point does not depend on the chart. -/
lemma ReadsAs.readE_eq {q : M → ℂ} {φ ψ : OpenPartialHomeomorph M ℂ} {y : M} (h : ReadsAs q φ y)
    (h' : ReadsAs q ψ y) (A : M → E2 →L[ℝ] E2) : readE φ A (φ y) = readE ψ A (ψ y) := by
  have e : φ =ᶠ[𝓝 y] ψ := by
    filter_upwards [φ.open_source.mem_nhds h.mem, ψ.open_source.mem_nhds h'.mem] with x h1 h2
    rw [← h.eq h1, h'.eq h2]
  have e1 : dc φ y = dc ψ y := e.mfderiv_eq
  have e2 : dci φ y = dci ψ y := by
    ext1 w
    have := h'.smooth.dci_dc h'.mem (dci φ y w)
    rw [← e1, h.smooth.dc_dci h.mem] at this
    exact this.symm
  ext1 w
  rw [readE_apply h.mem, readE_apply h'.mem, e1, e2]

variable {O A : Set M} {q : M → ℂ}

/-- **An almost complex structure with given readings**: it is `L` in the charts `q` on `O`, and `j`
outside the closed set `A ⊆ O`. -/
theorem exists_pullStructure (j : AlmostComplexStructure E2 M) (hO : IsOpen O) (hA : IsClosed A)
    (hAO : A ⊆ O) (hq : ∀ y ∈ O, ∃ φ, ReadsAs q φ y) {L : ℂ → ℂ →L[ℝ] ℂ}
    (hL : ∀ y ∈ O, ContDiffAt ℝ ∞ L (q y)) (hsq : ∀ y ∈ O, ∀ v, L (q y) (L (q y) v) = -v)
    (hj : ∀ y ∈ O, y ∉ A → ∀ φ, ReadsAs q φ y → readE φ j.J (φ y) = L (q y)) :
    ∃ κ : AlmostComplexStructure E2 M, (∀ y ∈ O, ∀ φ, ReadsAs q φ y → readE φ κ.J (φ y) = L (q y)) ∧
      ∀ y ∉ A, κ.J y = j.J y := by
  classical
  rcases O.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨j, fun y hy => hy.elim, fun _ _ => rfl⟩
  have : Nonempty (OpenPartialHomeomorph M ℂ) := ⟨(hq y₀ hy₀).choose⟩
  choose! c hc using hq
  let B : M → E2 →L[ℝ] E2 := fun y =>
    if y ∈ O then (dci (c y) y).comp ((L (q y)).comp (dc (c y) y)) else j.J y
  have h1 : ∀ y ∈ O, ∀ φ, ReadsAs q φ y → readE φ B (φ y) = L (q y) := by
    intro y hy φ hφ
    rw [hφ.readE_eq (hc y hy)]
    ext1 w
    rw [readE_apply (hc y hy).mem]
    have e : B y = (dci (c y) y).comp ((L (q y)).comp (dc (c y) y)) := if_pos hy
    rw [e]
    change dc (c y) y (dci (c y) y (L (q y) (dc (c y) y (dci (c y) y w)))) = _
    rw [(hc y hy).smooth.dc_dci (hc y hy).mem, (hc y hy).smooth.dc_dci (hc y hy).mem]
  have h2 : ∀ y ∉ A, B y = j.J y := by
    intro y hy
    by_cases hyO : y ∈ O
    · have h3 := (h1 y hyO _ (hc y hyO)).trans (hj y hyO hy _ (hc y hyO)).symm
      ext1 v
      have h4 := congrArg (fun T : ℂ →L[ℝ] ℂ => dci (c y) y (T (dc (c y) y v))) h3
      simp only [readE_apply (hc y hyO).mem, (hc y hyO).smooth.dci_dc (hc y hyO).mem] at h4
      exact h4
    · exact if_neg hyO
  have h3 : SmoothField B := by
    refine smoothField_iff_chartAt.2 fun y => ?_
    by_cases hy : y ∈ O
    · have hφ := hc y hy
      refine contDiffAt_readE_change hφ.smooth (smoothChart_chartAt y) hφ.mem (mem_chart_source E2 y) ?_
      have h4 := hL y hy
      rw [hφ.eq hφ.mem] at h4
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [SmoothChart.eventually_symm hφ.mem
        (Filter.Eventually.and (hO.mem_nhds hy) hφ.eventually)] with z ⟨hz, hz1, hz2⟩
      have h5 := h1 _ hz1 _ hz2
      rwa [hz2.eq hz2.mem, (c y).right_inv hz] at h5
    · refine (smoothField_iff_chartAt.1 (smoothField_J j) y).congr_of_eventuallyEq
        (readE_congr _ (mem_chart_source E2 y) ?_)
      filter_upwards [hA.isOpen_compl.mem_nhds fun h => hy (hAO h)] with x hx using h2 x hx
  refine ⟨⟨B, fun y => ?_, h3⟩, h1, h2⟩
  by_cases hy : y ∈ O
  · ext1 v
    have e : B y = (dci (c y) y).comp ((L (q y)).comp (dc (c y) y)) := if_pos hy
    rw [e]
    change dci (c y) y (L (q y) (dc (c y) y (dci (c y) y (L (q y) (dc (c y) y v))))) = -v
    rw [(hc y hy).smooth.dc_dci (hc y hy).mem, hsq y hy, map_neg,
      (hc y hy).smooth.dci_dc (hc y hy).mem]
  · rw [show B y = j.J y from if_neg hy]; exact j.sq y

/-- **Convergence of the structures.** -/
theorem tendsto_pullStructure (hO : IsOpen O) (hA : IsClosed A) (hAO : A ⊆ O)
    (hq : ∀ y ∈ O, ∃ φ, ReadsAs q φ y) {κ : ℕ → AlmostComplexStructure E2 M}
    {κ' : AlmostComplexStructure E2 M} {L : ℕ → ℂ → ℂ →L[ℝ] ℂ} {L' : ℂ → ℂ →L[ℝ] ℂ}
    (h : ∀ n, ∀ y ∈ O, ∀ φ, ReadsAs q φ y → readE φ (κ n).J (φ y) = L n (q y))
    (h' : ∀ y ∈ O, ∀ φ, ReadsAs q φ y → readE φ κ'.J (φ y) = L' (q y))
    (he : ∀ n, ∀ y ∉ A, (κ n).J y = κ'.J y)
    (hL : ∀ y ∈ O, PointJetConv ⊤ atTop L L' (q y)) : Tendsto κ atTop (𝓝 κ') := by
  refine tendsto_acs_of_pointJetConv fun y => ?_
  by_cases hy : y ∈ O
  · obtain ⟨φ, hφ⟩ := hq y hy
    refine pointJetConv_readE_change hφ.smooth (smoothChart_chartAt y) hφ.mem (mem_chart_source E2 y) ?_
    have h4 := hL y hy
    rw [hφ.eq hφ.mem] at h4
    have hev : ∀ᶠ z in 𝓝 (φ y), z ∈ φ.target ∧ φ.symm z ∈ O ∧ ReadsAs q φ (φ.symm z) :=
      SmoothChart.eventually_symm hφ.mem (Filter.Eventually.and (hO.mem_nhds hy) hφ.eventually)
    refine h4.congr ?_ ?_
    · filter_upwards [eventually_snd (l := atTop) hev] with p ⟨hz, hz1, hz2⟩
      have h5 := h p.1 _ hz1 _ hz2
      rwa [hz2.eq hz2.mem, φ.right_inv hz] at h5
    · filter_upwards [hev] with z ⟨hz, hz1, hz2⟩
      have h5 := h' _ hz1 _ hz2
      rwa [hz2.eq hz2.mem, φ.right_inv hz] at h5
  · have h1 : ∀ᶠ z in 𝓝 (chartAt E2 y y), ContDiffAt ℝ ∞ (readE (chartAt E2 y) κ'.J) z := by
      filter_upwards [(chartAt E2 y).open_target.mem_nhds (mem_chart_target E2 y)] with z hz
      have := (smoothField_J κ').read (smoothChart_chartAt y) ((chartAt E2 y).map_target hz)
      rwa [(chartAt E2 y).right_inv hz] at this
    refine (PointJetConv.const h1).congr ?_ EventuallyEq.rfl
    filter_upwards [eventually_snd (l := atTop) (SmoothChart.eventually_symm (mem_chart_source E2 y)
      (hA.isOpen_compl.mem_nhds fun h => hy (hAO h)))] with p hp
    rw [readE, readE, he _ _ hp.2]

/-! ## 3. Composition of charts with maps of the plane -/

/-- The homeomorphism `Ψ` restricted to an open set. -/
def planeChart (Ψ : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) : OpenPartialHomeomorph ℂ ℂ :=
  Ψ.toOpenPartialHomeomorph.restrOpen U hU

variable {Ψ : ℂ ≃ₜ ℂ} {U : Set ℂ} (hU : IsOpen U)

@[simp] lemma planeChart_coe : ⇑(planeChart Ψ hU) = Ψ := rfl

@[simp] lemma planeChart_symm_coe : ⇑(planeChart Ψ hU).symm = Ψ.symm := rfl

lemma mem_planeChart_source {z : ℂ} : z ∈ (planeChart Ψ hU).source ↔ z ∈ U := by
  rw [planeChart, OpenPartialHomeomorph.restrOpen_source]; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

lemma mem_planeChart_target {z : ℂ} : z ∈ (planeChart Ψ hU).target ↔ Ψ.symm z ∈ U := by
  constructor
  · exact fun h => (mem_planeChart_source hU).1 ((planeChart Ψ hU).map_target h)
  · intro h
    have := (planeChart Ψ hU).map_source ((mem_planeChart_source hU).2 h)
    rwa [planeChart_coe, Ψ.apply_symm_apply] at this

lemma contDiffAt_symm_of_reg {z : ℂ} (h : PlaneReg Ψ (Ψ.symm z)) : ContDiffAt ℝ ∞ Ψ.symm z := by
  obtain ⟨h1, B, hB⟩ := h
  exact Ψ.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := B) trivial
    (by rw [hB]; exact (h1.differentiableAt (by simp)).hasFDerivAt) h1

variable {φ : OpenPartialHomeomorph M ℂ}

lemma SmoothChart.trans_plane (hφ : SmoothChart φ) (hΨ : ∀ z ∈ U, PlaneReg Ψ z) :
    SmoothChart (φ.trans (planeChart Ψ hU)) where
  smooth y hy := by
    rw [OpenPartialHomeomorph.trans_source] at hy
    exact ContMDiffAt.comp y (g := Ψ) (f := φ) (contMDiffAt_iff_contDiffAt.2 (hΨ _ ((mem_planeChart_source hU).1 hy.2)).1)
      (hφ.smooth y hy.1)
  smooth_symm z hz := by
    rw [OpenPartialHomeomorph.trans_target] at hz
    exact ContMDiffAt.comp z (g := φ.symm) (f := Ψ.symm) (hφ.smooth_symm _ hz.2) (contMDiffAt_iff_contDiffAt.2
      (contDiffAt_symm_of_reg (hΨ _ ((mem_planeChart_target hU).1 hz.1))))

lemma SmoothChart.trans_plane_symm (hφ : SmoothChart φ) (hΨ : ∀ z ∈ U, PlaneReg Ψ z) :
    SmoothChart (φ.trans (planeChart Ψ hU).symm) where
  smooth y hy := by
    rw [OpenPartialHomeomorph.trans_source] at hy
    exact ContMDiffAt.comp y (g := Ψ.symm) (f := φ) (contMDiffAt_iff_contDiffAt.2
      (contDiffAt_symm_of_reg (hΨ _ ((mem_planeChart_target hU).1 hy.2)))) (hφ.smooth y hy.1)
  smooth_symm z hz := by
    rw [OpenPartialHomeomorph.trans_target] at hz
    exact ContMDiffAt.comp z (g := φ.symm) (f := Ψ) (hφ.smooth_symm _ hz.2)
      (contMDiffAt_iff_contDiffAt.2 (hΨ _ ((mem_planeChart_source hU).1 hz.1)).1)

private lemma dc_comp_plane {ψ : OpenPartialHomeomorph M ℂ} (hφ : SmoothChart φ) {y : M}
    (hy : y ∈ φ.source) (he : ψ =ᶠ[𝓝 y] fun x => Ψ (φ x)) (h : PlaneReg Ψ (φ y)) :
    dc ψ y = (fderiv ℝ Ψ (φ y)).comp (dc φ y) :=
  (((hasMFDerivAt_iff_hasFDerivAt.2 h.hasFDerivAt).comp y
    (hφ.hasMFDerivAt hy)).congr_of_eventuallyEq he).mfderiv

/-- **If the structure is `Ψ^* i` in the chart `φ`, then `Ψ ∘ φ` is holomorphic.** -/
theorem holChart_trans_plane {κ : AlmostComplexStructure E2 M} (hφ : SmoothChart φ)
    (hΨ : ∀ z ∈ U, PlaneReg Ψ z) (h : ∀ y ∈ φ.source, φ y ∈ U → readE φ κ.J (φ y) = pullI Ψ (φ y)) :
    HolChart κ (φ.trans (planeChart Ψ hU)) := by
  have hs := hφ.trans_plane hU hΨ
  refine ⟨hs.smooth, hs.smooth_symm, fun y hy v => ?_⟩
  rw [OpenPartialHomeomorph.trans_source] at hy
  have hyU := (mem_planeChart_source hU).1 hy.2
  have hr := hΨ _ hyU
  have h1 : dc (φ.trans (planeChart Ψ hU)) y = (fderiv ℝ Ψ (φ y)).comp (dc φ y) :=
    dc_comp_plane hφ hy.1 EventuallyEq.rfl hr
  change dc (φ.trans (planeChart Ψ hU)) y (κ.J y v) = I * dc (φ.trans (planeChart Ψ hU)) y v
  rw [h1]
  change fderiv ℝ Ψ (φ y) (dc φ y (κ.J y v)) = I * fderiv ℝ Ψ (φ y) (dc φ y v)
  rw [← hr.fderiv_pullI, ← h y hy.1 hyU, readE_apply hy.1, hφ.dci_dc hy.1]

/-- **In the chart `Ψ⁻¹ ∘ φ`, `φ` holomorphic, the structure is `Ψ^* i`.** -/
theorem HolChart.readE_trans_plane_symm {j : AlmostComplexStructure E2 M} (hφ : HolChart j φ)
    (hΨ : ∀ z ∈ U, PlaneReg Ψ z) {y : M} (hy : y ∈ (φ.trans (planeChart Ψ hU).symm).source) :
    readE (φ.trans (planeChart Ψ hU).symm) j.J (Ψ.symm (φ y)) = pullI Ψ (Ψ.symm (φ y)) := by
  have hs := hφ.smoothChart.trans_plane_symm hU hΨ
  set ψ := φ.trans (planeChart Ψ hU).symm with hψ
  have hy' := hy
  rw [hψ, OpenPartialHomeomorph.trans_source] at hy'
  have hr : PlaneReg Ψ (ψ y) := hΨ _ ((mem_planeChart_target hU).1 hy'.2)
  have h1 : dc φ y = (fderiv ℝ Ψ (ψ y)).comp (dc ψ y) :=
    dc_comp_plane hs hy (Eventually.of_forall fun x => (Ψ.apply_symm_apply (φ x)).symm) hr
  ext1 w
  refine hr.eq_pullI ?_
  change fderiv ℝ Ψ (ψ y) (readE ψ j.J (ψ y) w) = I * fderiv ℝ Ψ (ψ y) w
  rw [readE_apply hy]
  have h2 : dc φ y (j.J y (dci ψ y w)) = I * dc φ y (dci ψ y w) := hφ.holo y hy'.1 _
  rw [h1] at h2
  change fderiv ℝ Ψ (ψ y) (dc ψ y _) = I * fderiv ℝ Ψ (ψ y) (dc ψ y _) at h2
  rwa [hs.dc_dci hy] at h2

end Structure

end GWMemoir.General

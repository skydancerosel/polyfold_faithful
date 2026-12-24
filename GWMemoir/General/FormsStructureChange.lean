import GWMemoir.General.GluedForms

/-!
# Forms for a varying almost complex structure on the surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 92–93, (3.7)–(3.9):
the complex linear maps `δ(v) = ½(id - j ∘ j(v))` and `δ(a, v)` on the glued surfaces, and the forms
`⊕̂_a(ξ) ∘ δ(a, v)` for the structure `j(a, v)` on `S_a`.

`X = (S, j, M, D)` is an arbitrary nodal surface and `k` an almost complex structure on `S` with
`k = j` near the nodal points and with injective `δ = ½(id - j ∘ k)`; this holds for `k` near `j`
(`shiftJ_injective_of_norm_lt`).

## Main results

* `shiftJ j k`: the map `δ = ½(id - j k)`; `shiftJ_comp`: `δ ∘ k = j ∘ δ`; `shiftJ_eq_id`: `δ = id`
  where `k = j`.
* `shiftForm j k ξ`: the form `ξ ∘ δ`; `isAnti_shiftForm`: it is anti-linear for `k`.
* **`formReg_shiftForm_iff`**, **`formCont_shiftForm_iff`**, **`formEnd_shiftForm_iff`**: its class
  is that of `ξ`.
* **`shiftFormsEquiv`**: `ξ ↦ ξ ∘ δ` as a linear bijection of the `(0,1)`-forms for `j` and for `k`;
  **`formClass_shiftForm_iff`**: its levels.
* `SmallDiskStructure.shiftJ_proj`: `δ(a, v)` is induced by `δ(v)`;
  **`SmallDiskStructure.pullForm_shiftForm`**: `⊕̂_a(ξ ∘ δ(v)) = ⊕̂_a(ξ) ∘ δ(a, v)` on `S°`.
* **`SmallDiskStructure.glueFormShiftEquiv`**: `ξ ↦ ⊕̂_a(ξ) ∘ δ(a, v)` as a linear bijection from
  `{ξ | ρ_a ξ = ξ}` onto the `(0,1)`-forms along the glued map over `(S_a, j(a, v), M_a, D_a)`;
  **`SmallDiskStructure.formClass_glueFormShift_iff`**: its levels.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open P1soHolChart
open HolAtlas (rd rdInv rd_rdInv)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {δ : ℝ}

lemma AlmostComplexStructure.apply_apply {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold 𝓘(ℝ, E2) ∞ S]
    (j : AlmostComplexStructure E2 S) (y : S) (v : E2) : j.J y (j.J y v) = -v := by
  simpa using congrArg (fun L : E2 →L[ℝ] E2 => L v) (j.sq y)

/-! ## 1. The maps `δ` -/

section Shift

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold 𝓘(ℝ, E2) ∞ S] (j κ : AlmostComplexStructure E2 S)

/-- **The map `δ = ½(id - j ∘ k)`** of (3.7), (3.8). -/
def shiftJ (y : S) : E2 →L[ℝ] E2 :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E2 - (j.J y).comp (κ.J y))

variable {j κ}

lemma shiftJ_apply (y : S) (v : E2) : shiftJ j κ y v = (1 / 2 : ℝ) • (v - j.J y (κ.J y v)) := rfl

/-- **`δ ∘ k = j ∘ δ`.** -/
lemma shiftJ_comp (y : S) (v : E2) : shiftJ j κ y (κ.J y v) = j.J y (shiftJ j κ y v) := by
  rw [shiftJ_apply, shiftJ_apply, AlmostComplexStructure.apply_apply, map_smul, map_sub, map_neg,
    AlmostComplexStructure.apply_apply]
  module

/-- `δ = id` where `k = j`. -/
lemma shiftJ_eq_id {y : S} (h : κ.J y = j.J y) (v : E2) : shiftJ j κ y v = v := by
  rw [shiftJ_apply, h, AlmostComplexStructure.apply_apply]; module

/-- **`δ` is injective for `k` near `j`.** -/
theorem shiftJ_injective_of_norm_lt {y : S} (h : ‖j.J y‖ * ‖κ.J y - j.J y‖ < 2) :
    Function.Injective (shiftJ j κ y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : v = j.J y (κ.J y v) := by
    rw [shiftJ_apply] at hv
    exact sub_eq_zero.1 ((smul_eq_zero.1 hv).resolve_left (by norm_num))
  have h2 : (2 : ℝ) • v = j.J y ((κ.J y - j.J y) v) := by
    rw [sub_apply, map_sub, AlmostComplexStructure.apply_apply, ← h1]; module
  have h3 : 2 * ‖v‖ ≤ ‖j.J y‖ * ‖κ.J y - j.J y‖ * ‖v‖ := by
    calc 2 * ‖v‖ = ‖(2 : ℝ) • v‖ := by rw [norm_smul]; norm_num
      _ ≤ ‖j.J y‖ * ‖(κ.J y - j.J y) v‖ := by rw [h2]; exact (j.J y).le_opNorm _
      _ ≤ ‖j.J y‖ * (‖κ.J y - j.J y‖ * ‖v‖) := by gcongr; exact (κ.J y - j.J y).le_opNorm _
      _ = _ := by ring
  by_contra hne
  have := norm_pos_iff.2 hne
  nlinarith

end Shift

/-- **The form `ξ ∘ δ`.** -/
def shiftForm {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold 𝓘(ℝ, E2) ∞ S] (j κ : AlmostComplexStructure E2 S) :
    (S → E2 →L[ℝ] E) →ₗ[ℝ] (S → E2 →L[ℝ] E) where
  toFun ξ y := (ξ y).comp (shiftJ j κ y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shiftForm_apply {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold 𝓘(ℝ, E2) ∞ S] (j κ : AlmostComplexStructure E2 S) (ξ : S → E2 →L[ℝ] E)
    (y : S) (v : E2) :
    shiftForm j κ ξ y v = ξ y (shiftJ j κ y v) := rfl

/-- The complex structure along `u`, for another structure on the surface. -/
def ComplexAlong.overJ (JJ : ComplexAlong (E := E) u) (κ : AlmostComplexStructure E2 X.S) :
    ComplexAlong (E := E) (X := withJ X κ) u := ⟨JJ.J, JJ.sq, JJ.smooth⟩

variable {JJ : ComplexAlong (E := E) u} {κ : AlmostComplexStructure E2 X.S} {ξ : Form E X}
  {y : X.S}

/-- **`ξ ∘ δ` is complex anti-linear for `k`.** -/
lemma isAnti_shiftForm (h : JJ.IsAnti ξ y) :
    (JJ.overJ κ).IsAnti (X := withJ X κ) (shiftForm X.j κ ξ) y := fun v => by
  change ξ y (shiftJ X.j κ y (κ.J y v)) = -(JJ.J y (ξ y (shiftJ X.j κ y v)))
  rw [shiftJ_comp, h]

/-! ## 2. The readings -/

section Read

variable {φ φ' : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
  (hφ' : P1soHolChart (withJ X κ) φ')

include hφ hφ' in
/-- The derivatives of the change of two smooth charts are smooth. -/
lemma smoothNear_chartDeriv (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) (v : ℂ) :
    SmoothNear (fun z => X.areaMD φ z (Dsymm φ' (φ' z) v)) y := by
  have hO : φ.source ∩ φ'.source ∈ 𝓝 y := (φ.open_source.inter φ'.open_source).mem_nhds ⟨hy, hy'⟩
  have h1 : ∀ z ∈ φ.source ∩ φ'.source,
      ContDiffAt ℝ ∞ (fun w => fderiv ℝ (fun w => φ (φ'.symm w)) w v) (φ' z) := fun z hz => by
    have h2 : ContDiffAt ℝ ∞ (fun w => φ (φ'.symm w)) (φ' z) := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (φ' z) ?_
        (hφ'.smooth_symm _ (φ'.map_source hz.2)))
      rw [φ'.left_inv hz.2]; exact hφ.smooth z hz.1
    exact (h2.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h3 : ∀ z ∈ φ.source ∩ φ'.source,
      X.areaMD φ z (Dsymm φ' (φ' z) v) = fderiv ℝ (fun w => φ (φ'.symm w)) (φ' z) v :=
      fun z hz => by
    have h4 := (hφ'.mdiff_symm (φ'.map_source hz.2)).hasMFDerivAt
    have h5 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ'.symm (φ' z))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ'.symm (φ' z))) := by
      refine MDifferentiableAt.hasMFDerivAt ?_
      rw [φ'.left_inv hz.2]; exact hφ.mdiff hz.1
    have h6 : HasFDerivAt (fun w => φ (φ'.symm w))
        ((X.areaMD φ (φ'.symm (φ' z))).comp (Dsymm φ' (φ' z))) (φ' z) :=
      (HasMFDerivAt.comp (φ' z) h5 h4).hasFDerivAt
    rw [h6.fderiv, ContinuousLinearMap.comp_apply, φ'.left_inv hz.2]
  filter_upwards [eventually_mem_nhds_iff.2 hO] with z hz
  have hz' := mem_of_mem_nhds hz
  refine (((h1 z hz').contMDiffAt).comp z (hφ'.smooth z hz'.2)).congr_of_eventuallyEq ?_
  filter_upwards [hz] with w hw
  exact h3 w hw

/-- The coordinate `D φ (δ ∂_x)`, `∂_x` the coordinate vector of `φ'`. -/
def shiftFactor (κ : AlmostComplexStructure E2 X.S) (φ φ' : OpenPartialHomeomorph X.S ℂ)
    (z : X.S) : ℂ := X.areaMD φ z (shiftJ X.j κ z (Dsymm φ' (φ' z) 1))

include hφ hφ' in
/-- `D φ (δ ∂_x) = ∂(φ ∘ φ'⁻¹)`, the complex linear part of the derivative. -/
lemma shiftFactor_eq {z : X.S} (hz : z ∈ φ.source) (hz' : z ∈ φ'.source) :
    shiftFactor κ φ φ' z = (1 / 2 : ℝ) • (X.areaMD φ z (Dsymm φ' (φ' z) 1) -
      Complex.I * X.areaMD φ z (Dsymm φ' (φ' z) Complex.I)) := by
  have h1 := hφ'.Dsymm_I (φ'.map_source hz') 1
  rw [φ'.left_inv hz', mul_one] at h1
  have h2 : Dsymm φ' (φ' z) Complex.I = κ.J z (Dsymm φ' (φ' z) 1) := h1
  rw [shiftFactor, shiftJ_apply, map_smul, map_sub, hφ.holo z hz, h2]

include hφ hφ' in
lemma smoothNear_shiftFactor (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) :
    SmoothNear (shiftFactor κ φ φ') y := by
  have h1 := smoothNear_chartDeriv hφ hφ' hy hy' 1
  have h2 := smoothNear_chartDeriv hφ hφ' hy hy' Complex.I
  have hO : φ.source ∩ φ'.source ∈ 𝓝 y := (φ.open_source.inter φ'.open_source).mem_nhds ⟨hy, hy'⟩
  filter_upwards [h1, h2, eventually_mem_nhds_iff.2 hO] with z h1 h2 hz
  have h3 : ContDiff ℝ ∞ fun q : ℂ × ℂ => (1 / 2 : ℝ) • (q.1 - Complex.I * q.2) :=
    (contDiff_fst.sub (contDiff_const.mul contDiff_snd)).const_smul _
  refine ((h3.contMDiff.contMDiffAt).comp z (h1.prodMk_space h2)).congr_of_eventuallyEq ?_
  filter_upwards [hz] with w hw
  exact shiftFactor_eq hφ hφ' hw.1 hw.2

include hφ hφ' in
lemma shiftFactor_ne_zero {z : X.S} (hz : z ∈ φ.source) (hz' : z ∈ φ'.source)
    (hi : Function.Injective (shiftJ X.j κ z)) : shiftFactor κ φ φ' z ≠ 0 := by
  intro h
  have h1 : shiftJ X.j κ z (Dsymm φ' (φ' z) 1) = 0 := by
    have h2 := hφ.Dsymm_D (φ.map_source hz) (shiftJ X.j κ z (Dsymm φ' (φ' z) 1))
    rw [φ.left_inv hz] at h2
    rw [← h2]
    exact (congrArg (Dsymm φ (φ z)) h).trans (map_zero _)
  have h3 := hi (h1.trans (map_zero _).symm)
  have h4 := hφ'.D_Dsymm (φ'.map_source hz') 1
  rw [φ'.left_inv hz'] at h4
  have h5 : X.areaMD φ' z (Dsymm φ' (φ' z) 1) = 0 :=
    (congrArg (X.areaMD φ' z) h3).trans (map_zero _)
  exact zero_ne_one (h5.symm.trans h4)

include hφ in
/-- **The readings of `ξ ∘ δ`** in a chart which is holomorphic for `k`. -/
lemma formRead_shiftForm {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {z : X.S} (hz : z ∈ φ.source)
    (hu : u z ∈ ψ.source) (h : JJ.IsAnti ξ z) :
    formRead (X := withJ X κ) u φ' ψ (shiftForm X.j κ ξ) z =
      cmat (shiftFactor κ φ φ' z) (JJ.mat ψ z) (formRead u φ ψ ξ z) := by
  have h0 := φ.left_inv hz
  have h1 := ComplexAlong.IsAnti.apply (JJ := JJ) (ξ := ξ) hφ (φ.map_source hz) (by rwa [h0])
    (shiftFactor κ φ φ' z) 1
  have h2 := hφ.Dsymm_D (φ.map_source hz) (shiftJ X.j κ z (Dsymm φ' (φ' z) 1))
  rw [h0] at h2
  have h3 : Dsymm φ (φ z) (shiftFactor κ φ φ' z) = shiftJ X.j κ z (Dsymm φ' (φ' z) 1) := h2
  rw [h0, mul_one, h3] at h1
  change rd ψ (u z) (ξ z (shiftJ X.j κ z (Dsymm φ' (φ' z) 1))) = _
  rw [h1, cmat_apply, cmat_apply, map_sub, map_smul, map_smul, formRead, JJ.mat_rd hψ hu]

end Read

/-! ## 3. The classes -/

section Classes

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hi : ∀ y, Function.Injective (shiftJ X.j κ y))

include hu in
lemma eventually_anti_shift (hξ : ∀ᶠ z in 𝓝 y, JJ.IsAnti ξ z) :
    ∀ᶠ z in 𝓝 y, (JJ.overJ κ).IsAnti (X := withJ X κ) (shiftForm X.j κ ξ) z :=
  hξ.mono fun _ h => isAnti_shiftForm h

/-- The two readings of `ξ` and `ξ ∘ δ` near a point differ by smooth invertible matrices. -/
lemma exists_shift_read (y : X.S) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hi : ∀ y, Function.Injective (shiftJ X.j κ y)) (hξ : ∀ᶠ z in 𝓝 y, JJ.IsAnti ξ z) :
    ∃ (φ φ' : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
      (B B' : X.S → E →L[ℝ] E), P1soHolChart X φ ∧ P1soHolChart (withJ X κ) φ' ∧
        y ∈ φ.source ∧ y ∈ φ'.source ∧ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧
        u y ∈ ψ.source ∧ SmoothNear B y ∧ SmoothNear B' y ∧
        (∀ᶠ z in 𝓝 y, formRead (X := withJ X κ) u φ' ψ (shiftForm X.j κ ξ) z =
          B z (formRead u φ ψ ξ z)) ∧
        ∀ᶠ z in 𝓝 y, formRead u φ ψ ξ z =
          B' z (formRead (X := withJ X κ) u φ' ψ (shiftForm X.j κ ξ) z) := by
  obtain ⟨φ, hφ, hy, -⟩ := p1so_exists_holChart X y
  obtain ⟨φ', hφ', hy', -⟩ := p1so_exists_holChart (withJ X κ) y
  have hψ := HolAtlas.chartAt_mem (E := E) (u y)
  have hs := mem_chart_source E (u y)
  have hJ := JJ.smoothNear_mat hu.continuous hψ hs
  have hc := smoothNear_shiftFactor (κ := κ) hφ hφ' hy hy'
  have hev : ∀ᶠ z in 𝓝 y, z ∈ φ.source ∧ z ∈ φ'.source ∧ u z ∈ (chartAt E (u y)).source ∧
      JJ.IsAnti ξ z := by
    filter_upwards [φ.open_source.mem_nhds hy, φ'.open_source.mem_nhds hy',
      eventually_source hu.continuous hs, hξ] with z h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hc' : SmoothNear (fun z => (shiftFactor κ φ φ' z)⁻¹) y := by
    filter_upwards [hc, hev] with z h1 h2
    exact (contDiffAt_inv ℝ (shiftFactor_ne_zero hφ hφ' h2.1 h2.2.1 (hi z))).contMDiffAt.comp z h1
  refine ⟨φ, φ', chartAt E (u y), _, _, hφ, hφ', hy, hy', hψ, hs, smoothNear_cmat hc hJ,
    smoothNear_cmat hc' hJ, ?_, ?_⟩
  · filter_upwards [hev] with z ⟨h1, _, h3, h4⟩ using formRead_shiftForm hφ hψ h1 h3 h4
  · filter_upwards [hev] with z ⟨h1, h2, h3, h4⟩
    rw [formRead_shiftForm hφ hψ h1 h3 h4, cmat_mul (JJ.mat_sq hψ h3),
      inv_mul_cancel₀ (shiftFactor_ne_zero hφ hφ' h1 h2 (hi z)), cmat_one]; rfl

include hu hi in
/-- **`ξ ∘ δ` is of class `H^k_loc`** if and only if `ξ` is. -/
theorem formReg_shiftForm_iff (hξ : ∀ᶠ z in 𝓝 y, JJ.IsAnti ξ z) :
    FormReg (X := withJ X κ) u k (shiftForm X.j κ ξ) y ↔ FormReg u k ξ y := by
  obtain ⟨φ, φ', ψ, B, B', hφ, hφ', hy, hy', hψ, hs, hB, hB', e, e'⟩ :=
    exists_shift_read y hu hi hξ
  constructor
  · intro h
    exact ⟨φ, hφ, hy, ψ, hψ, hs, sobInvHloc_congr (sobInvHloc_mul hB'
      (h.all (X := withJ X κ) hu (eventually_anti_shift hu hξ) hφ' hy' hψ hs))
      (e'.mono fun _ h => h.symm)⟩
  · intro h
    exact ⟨φ', hφ', hy', ψ, hψ, hs, sobInvHloc_congr (sobInvHloc_mul hB (h.all hu hξ hφ hy hψ hs))
      (e.mono fun _ h => h.symm)⟩

include hu hi in
/-- **`ξ ∘ δ` is continuous** if and only if `ξ` is. -/
theorem formCont_shiftForm_iff (hξ : ∀ᶠ z in 𝓝 y, JJ.IsAnti ξ z) :
    FormCont (X := withJ X κ) u (shiftForm X.j κ ξ) y ↔ FormCont u ξ y := by
  obtain ⟨φ, φ', ψ, B, B', hφ, hφ', hy, hy', hψ, hs, hB, hB', e, e'⟩ :=
    exists_shift_read y hu hi hξ
  constructor
  · intro h
    exact ⟨φ, hφ, hy, ψ, hψ, hs, (hB'.continuousAt.clm_apply
      (h.all (X := withJ X κ) hu (eventually_anti_shift hu hξ) hφ' hy' hψ hs)).congr
      (e'.mono fun _ h => h.symm)⟩
  · intro h
    exact ⟨φ', hφ', hy', ψ, hψ, hs, (hB.continuousAt.clm_apply (h.all hu hξ hφ hy hψ hs)).congr
      (e.mono fun _ h => h.symm)⟩

/-- The class at a nodal point depends only on the structure near the point. -/
lemma FormEnd.of_withJ {ξ : Form E X} (hκ : ∀ᶠ z in 𝓝 y, κ.J z = X.j.J z)
    (h : FormEnd u k δ ξ y) : FormEnd (X := withJ X κ) u k δ ξ y := by
  obtain ⟨φ, hφ, hy, h0, ψ, hψ, hs, h⟩ := h
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 hκ
  have hsrc : (φ.restrOpen U hUo).source = φ.source ∩ U :=
    OpenPartialHomeomorph.restrOpen_source _ _ _
  exact ⟨φ.restrOpen U hUo, holChart_withJ (SmallDiskStructure.P1soHolChart_restrOpen hφ hUo)
    fun z hz =>
    hU z (hsrc ▸ hz).2, by rw [hsrc]; exact ⟨hy, hyU⟩, h0, ψ, hψ, hs, h⟩

/-- **`ξ ∘ δ` is of class `(k, δ)`** at a point near which `k = j` if and only if `ξ` is. -/
theorem formEnd_shiftForm_iff (hκ : ∀ᶠ z in 𝓝 y, κ.J z = X.j.J z) :
    FormEnd (X := withJ X κ) u k δ (shiftForm X.j κ ξ) y ↔ FormEnd u k δ ξ y := by
  have e : shiftForm X.j κ ξ =ᶠ[𝓝 y] ξ := by
    filter_upwards [hκ] with z hz
    ext v; rw [shiftForm_apply, shiftJ_eq_id hz]
  constructor
  · intro h
    exact FormEnd.congr_both (X := X) (FormEnd.of_withJ (X := withJ X κ) (κ := X.j)
      (hκ.mono fun _ h => h.symm) h) EventuallyEq.rfl e
  · intro h
    exact FormEnd.congr_both (X := withJ X κ) (FormEnd.of_withJ (X := X) hκ h)
      EventuallyEq.rfl e.symm

include hu hi in
/-- **The classes** of `ξ` and `ξ ∘ δ` agree. -/
theorem formClass_shiftForm_iff (hκ : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z)
    (hξ : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) :
    FormClass (X := withJ X κ) u k δ (shiftForm X.j κ ξ) ↔ FormClass u k δ ξ :=
  and_congr (forall₂_congr fun _ hy => formReg_shiftForm_iff hu hi (eventually_anti hξ hy))
    (forall₂_congr fun x hx => formEnd_shiftForm_iff (hκ x hx))

include hu hi in
/-- `ξ ∘ δ` is a `(0,1)`-form for `k` if `ξ` is one for `j`. -/
theorem IsForm.shiftForm (h : IsForm JJ ξ) :
    IsForm (X := withJ X κ) (JJ.overJ κ) (shiftForm X.j κ ξ) where
  anti y hy := isAnti_shiftForm (h.anti y hy)
  cont y hy := (formCont_shiftForm_iff hu hi (eventually_anti h.anti hy)).2 (h.cont y hy)
  node y hy := by ext v; rw [shiftForm_apply, h.node y hy]; rfl

include hu hi in
/-- Every `(0,1)`-form for `k` is of the form `ξ ∘ δ`. -/
theorem exists_shiftForm_eq {η : Form E X} (h : IsForm (X := withJ X κ) (JJ.overJ κ) η) :
    ∃ ξ : Form E X, IsForm JJ ξ ∧ shiftForm X.j κ ξ = η := by
  let e : ∀ y, E2 ≃ₗ[ℝ] E2 := fun y => LinearEquiv.ofInjectiveEndo (shiftJ X.j κ y).toLinearMap
    (hi y)
  have he : ∀ y v, e y v = shiftJ X.j κ y v := fun _ _ => rfl
  let ξ : Form E X := fun y => (η y).comp (LinearMap.toContinuousLinearMap (e y).symm.toLinearMap)
  have hξ : shiftForm X.j κ ξ = η := by
    funext y; ext v
    change η y ((e y).symm (shiftJ X.j κ y v)) = _
    rw [← he, LinearEquiv.symm_apply_apply]
  have ha : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y := fun y hy v => by
    obtain ⟨w, rfl⟩ := (e y).surjective v
    change η y ((e y).symm (X.j.J y (e y w))) = -(JJ.J y (η y ((e y).symm (e y w))))
    rw [he, ← shiftJ_comp, ← he, LinearEquiv.symm_apply_apply, ← he, LinearEquiv.symm_apply_apply]
    exact h.anti y hy w
  refine ⟨ξ, ⟨ha, fun y hy => ?_, fun y hy => ?_⟩, hξ⟩
  · rw [← formCont_shiftForm_iff (κ := κ) hu hi (eventually_anti ha hy), hξ]
    exact h.cont y hy
  · ext v
    change η y _ = 0
    rw [h.node y hy]; rfl

/-- **The composition with `δ`** as a linear bijection from the continuous `(0,1)`-forms along `u`
for `j` onto those for `k`. -/
def shiftFormsEquiv : contForms JJ hu ≃ₗ[ℝ] contForms (X := withJ X κ) (JJ.overJ κ) hu :=
  LinearEquiv.ofBijective
    { toFun := fun ξ => ⟨shiftForm X.j κ ξ.1, IsForm.shiftForm hu hi ξ.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun ξ ξ' h => Subtype.ext (funext fun y => by
      have h1 : shiftForm X.j κ ξ.1 = shiftForm X.j κ ξ'.1 := congrArg Subtype.val h
      ext v
      obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective
        (f := (shiftJ X.j κ y).toLinearMap) (hi y) v
      exact congrArg (fun L : E2 →L[ℝ] E => L w) (congrFun h1 y)),
      fun η => by
        obtain ⟨ξ, h1, h2⟩ := exists_shiftForm_eq hu hi η.2
        exact ⟨⟨ξ, h1⟩, Subtype.ext h2⟩⟩

lemma shiftFormsEquiv_apply (ξ : contForms JJ hu) :
    (shiftFormsEquiv (κ := κ) hu hi ξ).1 = shiftForm X.j κ ξ.1 := rfl

end Classes

/-! ## 4. The glued surfaces -/

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} (hκ : 𝒟.AgreesOn κ) {p : X.S}

/-- **`δ(a, v)` is induced by `δ(v)`.** -/
theorem shiftJ_proj (hp : p ∈ 𝒟.dom c) (v : E2) :
    shiftJ (gluedJ (c := c) (agreesOn_j (𝒟 := 𝒟))) (gluedJ hκ) (𝒟.proj c p)
        ((𝒟.plumb c).dproj p v) =
      (𝒟.plumb c).dproj p (shiftJ X.j κ p v) := by
  rw [shiftJ_apply, shiftJ_apply, ← proj_holo hκ hp, ← proj_holo agreesOn_j hp, map_smul, map_sub]

/-- **`⊕̂_a(ξ ∘ δ(v)) = ⊕̂_a(ξ) ∘ δ(a, v)`**: the pull-back of `Z ∘ δ(a, v)` to `S°` is the
pull-back of `Z` composed with `δ(v)`. -/
theorem pullForm_shiftForm (Z : 𝒟.Glued c → E2 →L[ℝ] E) (hp : p ∈ 𝒟.dom c) :
    𝒟.pullForm c (shiftForm (gluedJ (c := c) (agreesOn_j (𝒟 := 𝒟))) (gluedJ hκ) Z) p =
      shiftForm X.j κ (𝒟.pullForm c Z) p := by
  ext v
  rw [pullForm_apply, shiftForm_apply, shiftJ_proj hκ hp]; rfl

/-- `δ(a, v)` is injective if `δ(v)` is. -/
lemma shiftJ_glued_injective (hi : ∀ y, Function.Injective (shiftJ X.j κ y)) (z : 𝒟.Glued c) :
    Function.Injective (shiftJ (gluedJ (c := c) (agreesOn_j (𝒟 := 𝒟))) (gluedJ hκ) z) := by
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) z
  have hb := GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb c) hp
  intro v w h
  obtain ⟨v, rfl⟩ := hb.2 v
  obtain ⟨w, rfl⟩ := hb.2 w
  have h1 := (shiftJ_proj hκ hp v).symm.trans (h.trans (shiftJ_proj hκ hp w))
  rw [hi p (hb.1 h1)]

/-- The structures on `S_a` agree near the remaining nodal points. -/
lemma gluedJ_eventuallyEq {z : 𝒟.Glued c} (hz : z ∈ nodalPts (𝒟.glueC c X.j agreesOn_j)) :
    ∀ᶠ z' in 𝓝 z, (gluedJ hκ).J z' = (gluedJ (c := c) (agreesOn_j (𝒟 := 𝒟))).J z' := by
  obtain ⟨y, h0, rfl⟩ := (mem_nodalPts_glueC agreesOn_j).1 hz
  have hy := (nodal_mem_dom_iff (𝒟 := 𝒟) y).2 h0
  refine (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hy).2 ?_
  filter_upwards [isOpen_dom.mem_nhds hy, (isOpen_disk y 1).mem_nhds (self_mem_disk y one_pos)]
    with p hp hpd
  ext v
  obtain ⟨v, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb c) hp).2 v
  have h1 := proj_holo hκ hp v
  have h2 := proj_holo (c := c) (agreesOn_j (𝒟 := 𝒟)) hp v
  rw [hκ y p (disk_subset_cdisk _ _ hpd)] at h1
  exact congrFun (congrArg WithLp.ofLp (h1.symm.trans h2)) _

section Glue

variable {A : HolAtlas (E := E) X u} {β : ℝ → ℝ} {a : GluingPar X}
  {JW : ComplexAlong (E := E) (X := 𝒟.glue a X.j agreesOn_j)
    (𝒟.gluedMap a.toPlumbing β A.neckQ u)}
  {σ : ℝ} {T : Set X.S} (h : 𝒟.IsGluingData A) (hβ : IsCutoff β) (hD : A.DeepNecks σ T)
  (hs : HolAtlas.SmallFor σ a.1) (hJ : FitsAlong JJ _ JW)
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated)
  (hi : ∀ y, Function.Injective (shiftJ X.j κ y))

variable (JW) in
/-- The complex structure `𝒥_a` along the glued map over `(S_a, j(a, v), M_a, D_a)`. -/
def glueAlong (hκ : 𝒟.AgreesOn κ) : ComplexAlong (E := E) (X := 𝒟.glue a κ hκ)
    (𝒟.gluedMap a.toPlumbing β A.neckQ u) := JW.overJ (gluedJ hκ)

variable (JW) in
/-- **The form `⊕̂_a(ξ) ∘ δ(a, v)`** of (3.9) along the glued map. -/
def glueFormShift (hκ : 𝒟.AgreesOn κ) (ξ : Form E X) : 𝒟.Glued a.toPlumbing → E2 →L[ℝ] E :=
  shiftForm (gluedJ (agreesOn_j (𝒟 := 𝒟))) (gluedJ hκ) (glueForm JW ξ)

/-- **`ξ ↦ ⊕̂_a(ξ) ∘ δ(a, v)` as a linear bijection** from the continuous `(0,1)`-forms `ξ` along
`u` with `ρ_a ξ = ξ` onto the continuous `(0,1)`-forms along the glued map over the noded surface
`(S_a, j(a, v), M_a, D_a)`. -/
def glueFormShiftEquiv : HolAtlas.fixedForms JJ h.disjointNecks hD hs hβ hu ≃ₗ[ℝ]
    contForms (X := 𝒟.glue a κ hκ) (glueAlong JW hκ) (contMDiff_gluedMap_of h hβ hu) :=
  (glueFormEquiv h hβ hD hs hJ hu hS).trans
    (shiftFormsEquiv (X := 𝒟.glue a X.j agreesOn_j) (κ := gluedJ hκ)
      (contMDiff_gluedMap_of h hβ hu) (shiftJ_glued_injective hκ hi))

lemma glueFormShiftEquiv_apply (ξ : HolAtlas.fixedForms JJ h.disjointNecks hD hs hβ hu) :
    (glueFormShiftEquiv hκ h hβ hD hs hJ hu hS hi ξ).1 = glueFormShift JW hκ ξ.1 := rfl

include h hβ hu hS in
/-- **On the core** `⊕̂_a(ξ) ∘ δ(a, v)` is `ξ ∘ δ(v)`. -/
theorem glueFormShift_core {ξ : Form E X} (hξ : IsForm JJ ξ) (hp : p ∈ A.glueCore a.1) (v : E2) :
    glueFormShift JW hκ ξ (𝒟.proj a.toPlumbing p) ((𝒟.plumb a.toPlumbing).dproj p v) =
      ξ p (shiftJ X.j κ p v) := by
  rw [glueFormShift, shiftForm_apply, shiftJ_proj hκ (mem_dom_of_core h hp)]
  exact glueForm_core h hβ hu hS hξ hp _

include h hβ hD hs hJ hu hS hi in
/-- **The levels**: for `ρ_a ξ = ξ` the form `⊕̂_a(ξ) ∘ δ(a, v)` is of class `H^k_loc` off the
remaining nodal points and of class `(k, δ)` at them if and only if `ξ` is of class `(k, δ)`. -/
theorem formClass_glueFormShift_iff (hδ : 0 ≤ δ) {ξ : Form E X}
    (hξ : ξ ∈ HolAtlas.fixedForms JJ h.disjointNecks hD hs hβ hu) :
    FormClass (X := 𝒟.glue a κ hκ) (𝒟.gluedMap a.toPlumbing β A.neckQ u) k δ
      (glueFormShift JW hκ ξ) ↔ FormClass u k δ ξ := by
  rw [← formClass_glueForm_iff (JW := JW) h hβ hD hs hJ hu hS hδ hξ]
  exact formClass_shiftForm_iff (X := 𝒟.glue a X.j agreesOn_j) (JJ := JW) (κ := gluedJ hκ)
    (contMDiff_gluedMap_of h hβ hu) (shiftJ_glued_injective hκ hi)
    (fun x hx => gluedJ_eventuallyEq hκ hx)
    (glueFormEquiv h hβ hD hs hJ hu hS ⟨ξ, hξ⟩).2.anti

end Glue

end SmallDiskStructure

end GWMemoir.General

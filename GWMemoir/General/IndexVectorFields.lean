import GWMemoir.General.IndexFormula
import GWMemoir.General.DeformationStable

/-!
# The dimension of `H¹(α)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Proposition 2.5: for a stable
noded surface `α = (S, j, M, D)` the space `H¹(α) = Ω^{0,1}(S, j) / ∂̄ Γ₀(α)` has the complex dimension
`3 g_a + #M - #D - 3`.  The memoir derives it from the theorem of Riemann and Roch.

* `vfCoef`, `formCoef`: a vector field and an antilinear field in the coordinates `ctr z`; they are the
  sections and the forms of the frame system `tanSys X` of the tangent bundle.
* **`formEquiv`**: `Ω^{0,1}(S, j)` is the space of the forms of `tanSys X`.
* `D_vfCoef`: the operators `∂̄` agree.
* **`finrank_H1`**: `dim H¹(S, j, Z) = #Z - 3 (1 + #D - g_a)` if `∂̄` is injective on `Γ₀(Z)`.
* **`dimensionFormula`**, **`prop_2_5`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Smooth fields in a holomorphic coordinate -/

lemma ctr_holChart (y : X.S) : HolChart X.j (ctr y) :=
  ⟨(ctr_hol y).smooth, (ctr_hol y).smooth_symm, (ctr_hol y).holo⟩

variable {φ : OpenPartialHomeomorph X.S ℂ}

lemma contMDiffAt_dC (hφ : HolChart X.j φ) {x₀ : X.S} (hx₀ : x₀ ∈ φ.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] ℂ) ∞
      (fun x => (dC φ x).comp (tangentCoordChange 𝓘(ℝ, E2) x₀ x x)) x₀ := by
  refine ((hφ.smooth x₀ hx₀).mfderiv_const (m := ∞) (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds E2 x₀] with x hx
  have hx' : φ x ∈ (chartAt ℂ (φ x₀)).source := mem_univ _
  have e := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) (f := (id : X.S → X.S)) (g := φ)
    (fun y => dC φ y) hx hx'
  rw [tangentBundleCore_coordChange_model_space] at e
  exact e.symm

lemma contMDiffAt_dCsymm (hφh : HolChart X.j φ) {x₀ : X.S} (hx₀ : x₀ ∈ φ.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] E2) ∞
      (fun x => (tangentCoordChange 𝓘(ℝ, E2) x x₀ x).comp (dCsymm φ x)) x₀ := by
  have s2 := hφh.smooth_symm (φ x₀) (φ.map_source hx₀)
  have s3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ
      (fun x => φ.symm (φ x)) (dCsymm φ) x₀) x₀ := by
    refine ContMDiffAt.mfderiv (n := ∞) (fun _ => φ.symm) φ ?_ (hφh.smooth x₀ hx₀) (by simp)
    exact ContMDiffAt.comp (x₀, φ x₀) s2 contMDiffAt_snd
  refine s3.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hx₀, chart_source_mem_nhds E2 x₀] with x hx hxc
  have e1 : φ.symm (φ x) = x := φ.left_inv hx
  have e2 : φ.symm (φ x₀) = x₀ := φ.left_inv hx₀
  rw [inTangentCoordinates_eq (f := φ) (g := fun x => φ.symm (φ x)) _ (mem_univ _)
    (by rw [e1, e2]; exact hxc), tangentBundleCore_coordChange_model_space]
  simp only [e1, e2]
  rfl

lemma smoothField_iff {A : X.S → E2 →L[ℝ] E2} : SmoothField A ↔ ∀ x₀ : X.S,
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (fun x => (tangentCoordChange 𝓘(ℝ, E2) x x₀ x).comp
      ((A x).comp (tangentCoordChange 𝓘(ℝ, E2) x₀ x x))) x₀ := by
  refine forall_congr' fun x₀ => ?_
  have h : inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id A x₀ =ᶠ[𝓝 x₀]
      fun x => (tangentCoordChange 𝓘(ℝ, E2) x x₀ x).comp
        ((A x).comp (tangentCoordChange 𝓘(ℝ, E2) x₀ x x)) := by
    filter_upwards [chart_source_mem_nhds E2 x₀] with x hx using inTCL_apply hx A
  exact ⟨fun h' => h'.congr_of_eventuallyEq h.symm, fun h' => h'.congr_of_eventuallyEq h⟩

/-! ## 2. The coefficients -/

/-- The coefficient of a vector field: `ξ = a ∂/∂w`, `w = ctr z`, at `z`. -/
def vfCoef (ξ : X.S → E2) (z : X.S) : ℂ := dC (ctr z) z (ξ z)

/-- The coefficient of an antilinear field: `A = a dw̄ ⊗ ∂/∂w`, `w = ctr z`, at `z`. -/
def formCoef (A : X.S → E2 →L[ℝ] E2) (z : X.S) : ℂ := dC (ctr z) z (A z (dCsymm (ctr z) z 1))

lemma dC_chart {y z : X.S} (hz : z ∈ (ctr y).source) (v : E2) :
    dC (ctr y) z v = coDeriv (ctr y) z * dC (ctr z) z v := areaMD_eq (ctr_hol y) hz v

lemma readVF_eq {y z : X.S} (hz : z ∈ (ctr y).source) (ξ : X.S → E2) :
    readVF (ctr y) ξ z = coDeriv (ctr y) z * vfCoef ξ z := dC_chart hz _

/-- An antilinear field in a coordinate. -/
lemma dC_anti (hφ : HolChart X.j φ) {z : X.S} (hz : z ∈ φ.source) {A : E2 →L[ℝ] E2}
    (hA : ∀ v, A (X.j.J z v) = -X.j.J z (A v)) (v : E2) :
    dC φ z (A v) = dC φ z (A (dCsymm φ z 1)) * (starRingEnd ℂ) (dC φ z v) := by
  set e := dCsymm φ z 1 with he
  set w := dC φ z v
  have h1 : v = w.re • e + w.im • X.j.J z e := by
    refine hφ.dC_injective hz ?_
    rw [map_add, map_smul, map_smul, hφ.holo z hz, he, hφ.dC_dCsymm hz]
    simp [w]
  rw [h1]
  simp only [map_add, map_smul, hA, map_neg, smul_neg, hφ.holo z hz]
  conv_rhs => rw [← Complex.re_add_im w]
  rw [Complex.real_smul, Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  ring

lemma formCoef_eq {y z : X.S} (hz : z ∈ (ctr y).source) {A : X.S → E2 →L[ℝ] E2}
    (hA : ∀ x v, A x (X.j.J x v) = -X.j.J x (A x v)) :
    formCoef A z = cf y z * ((coDeriv (ctr y) z)⁻¹ * dC (ctr y) z (A z (dCsymm (ctr y) z 1))) := by
  have hc := coDeriv_ne_zero (ctr_hol y) hz
  have h1 := dC_anti (ctr_holChart y) hz (hA z) (dCsymm (ctr z) z 1)
  have h2 : dC (ctr y) z (dCsymm (ctr z) z 1) = coDeriv (ctr y) z := by
    rw [dC_chart hz, (ctr_holChart z).dC_dCsymm (mem_ctr z), mul_one]
  rw [h2, dC_chart hz] at h1
  rw [formCoef, cf]
  field_simp
  linear_combination h1

/-! ## 3. The spaces -/

lemma vfCoef_mem {ξ : X.S → E2} (h : SmoothVectorField ξ) : vfCoef ξ ∈ (tanSys X).sec := by
  refine ⟨fun z hz => absurd hz (Finset.notMem_empty z), fun y => ⟨readVF (ctr y) ξ, ?_, ?_⟩⟩
  · filter_upwards [eventually_mem_ctr y] with z hz using contMDiffAt_readVF (ctr_holChart y) h hz
  · filter_upwards [eventually_mem_ctr y] with z hz _
    rw [readVF_eq hz, tanSys_g]
    change _ = (coDeriv (ctr y) z)⁻¹ * (coDeriv (ctr y) z * vfCoef ξ z)
    rw [inv_mul_cancel_left₀ (coDeriv_ne_zero (ctr_hol y) hz)]

/-- The vector field with the coefficient `η`. -/
def toVF (η : X.S → ℂ) (z : X.S) : E2 := dCsymm (ctr z) z (η z)

lemma vfCoef_toVF (η : X.S → ℂ) : vfCoef (toVF η) = η := funext fun z =>
  (ctr_holChart z).dC_dCsymm (mem_ctr z) _

lemma smooth_toVF {η : X.S → ℂ} (h : η ∈ (tanSys X).sec) : SmoothVectorField (toVF η) := fun x₀ => by
  obtain ⟨s, hs, h1⟩ := h.2 x₀
  refine ((contMDiffAt_dCsymm (ctr_holChart x₀) (mem_ctr x₀)).clm_apply
    hs.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [h1, eventually_mem_ctr x₀] with z h2 h3
  refine congrArg (tangentCoordChange 𝓘(ℝ, E2) z x₀ z) ((ctr_holChart x₀).dC_injective h3 ?_)
  have h4 := readVF_eq h3 (toVF η)
  rw [vfCoef_toVF, h2 (Finset.notMem_empty z), tanSys_g] at h4
  refine Eq.trans ?_ ((ctr_holChart x₀).dC_dCsymm h3 (s z)).symm
  refine h4.trans ?_
  change _ * ((coDeriv (ctr x₀) z)⁻¹ * s z) = _
  rw [mul_inv_cancel_left₀ (coDeriv_ne_zero (ctr_hol x₀) h3)]

lemma formCoef_mem (A : Omega01 X.j) : formCoef A.val ∈ (tanSys X).frm := by
  refine ⟨fun z hz => absurd hz (Finset.notMem_empty z), fun y =>
    ⟨fun z => dC (ctr y) z (A.val z (dCsymm (ctr y) z 1)), ?_, ?_⟩⟩
  · filter_upwards [eventually_mem_ctr y] with x₀ hx₀
    have h1 := contMDiffAt_dC (ctr_holChart y) hx₀
    have h2 := contMDiffAt_dCsymm (ctr_holChart y) hx₀
    have h3 := (h1.clm_comp ((smoothField_iff.1 A.smooth x₀).clm_comp h2)).clm_apply
      (contMDiffAt_const (c := (1 : ℂ)))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x₀] with x hx
    have e : ∀ v, tangentCoordChange 𝓘(ℝ, E2) x₀ x x (tangentCoordChange 𝓘(ℝ, E2) x x₀ x v) = v :=
      fun v => by
        rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩,
          tangentCoordChange_self (mem_extChartAt_source _)]
    simp only [ContinuousLinearMap.comp_apply, e]
  · filter_upwards [eventually_mem_ctr y] with z hz _
    exact formCoef_eq hz A.anti

/-- The antilinear field with the coefficient `θ`. -/
def toField (θ : X.S → ℂ) (z : X.S) : E2 →L[ℝ] E2 :=
  (dCsymm (ctr z) z).comp ((ContinuousLinearMap.mul ℝ ℂ (θ z)).comp
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (dC (ctr z) z)))

lemma dC_toField (θ : X.S → ℂ) (z : X.S) (v : E2) :
    dC (ctr z) z (toField θ z v) = θ z * (starRingEnd ℂ) (dC (ctr z) z v) :=
  (ctr_holChart z).dC_dCsymm (mem_ctr z) _

lemma toField_anti (θ : X.S → ℂ) (z : X.S) (v : E2) :
    toField θ z (X.j.J z v) = -X.j.J z (toField θ z v) := by
  refine (ctr_holChart z).dC_injective (mem_ctr z) ?_
  rw [dC_toField, map_neg, (ctr_holChart z).holo z (mem_ctr z), (ctr_holChart z).holo z (mem_ctr z),
    dC_toField, map_mul, Complex.conj_I]
  ring

lemma formCoef_toField (θ : X.S → ℂ) : formCoef (toField θ) = θ := funext fun z => by
  rw [formCoef, dC_toField, (ctr_holChart z).dC_dCsymm (mem_ctr z), map_one, mul_one]

lemma smooth_toField {θ : X.S → ℂ} (h : θ ∈ (tanSys X).frm) : SmoothField (toField θ) := by
  rw [smoothField_iff]
  intro x₀
  obtain ⟨s, hs, h1⟩ := h.2 x₀
  have k1 := contMDiffAt_dC (ctr_holChart x₀) (mem_ctr x₀)
  have k2 := contMDiffAt_dCsymm (ctr_holChart x₀) (mem_ctr x₀)
  have k3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun x => (ContinuousLinearMap.mul ℝ ℂ (s x)).comp
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x₀ :=
    ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.contMDiffAt.comp x₀ hs.self_of_nhds).clm_comp
      contMDiffAt_const
  refine (k2.clm_comp (k3.clm_comp k1)).congr_of_eventuallyEq ?_
  filter_upwards [h1, eventually_mem_ctr x₀] with z h2 h3
  ext1 v
  refine congrArg (tangentCoordChange 𝓘(ℝ, E2) z x₀ z) ((ctr_holChart x₀).dC_injective h3 ?_)
  set w := tangentCoordChange 𝓘(ℝ, E2) x₀ z z v
  have hc := coDeriv_ne_zero (ctr_hol x₀) h3
  have hc' : (starRingEnd ℂ) (coDeriv (ctr x₀) z) ≠ 0 := (map_ne_zero _).2 hc
  have h4 : θ z = cf x₀ z * ((coDeriv (ctr x₀) z)⁻¹ * s z) := h2 (Finset.notMem_empty z)
  have h5 : dC (ctr x₀) z (dCsymm (ctr x₀) z (s z * (starRingEnd ℂ) (dC (ctr x₀) z w))) =
      s z * (starRingEnd ℂ) (dC (ctr x₀) z w) := (ctr_holChart x₀).dC_dCsymm h3 _
  refine Eq.trans ?_ h5.symm
  change dC (ctr x₀) z (toField θ z w) = _
  rw [dC_chart h3, dC_toField, h4, dC_chart h3, map_mul, cf]
  field_simp

lemma toField_formCoef (A : Omega01 X.j) : toField (formCoef A.val) = A.val := funext fun z =>
  ContinuousLinearMap.ext fun v => (ctr_holChart z).dC_injective (mem_ctr z) (by
    rw [dC_toField, dC_anti (ctr_holChart z) (mem_ctr z) (A.anti z) v]; rfl)

variable (X) in
/-- **`Ω^{0,1}(S, j)` is the space of the forms of the tangent bundle.** -/
def formEquiv : Omega01 X.j ≃ₗ[ℂ] (tanSys X).frm where
  toFun A := ⟨formCoef A.val, formCoef_mem A⟩
  map_add' A B := Subtype.ext (funext fun z => map_add (dC (ctr z) z) _ _)
  map_smul' c A := Subtype.ext (funext fun z => by
    change dC (ctr z) z (c.re • A.val z _ + c.im • X.j.J z (A.val z _)) = c * formCoef A.val z
    rw [map_add, map_smul, map_smul, (ctr_holChart z).holo z (mem_ctr z), formCoef]
    conv_rhs => rw [← Complex.re_add_im c]
    rw [Complex.real_smul, Complex.real_smul]; ring)
  invFun θ := Omega01.mk (toField θ.1) (smooth_toField θ.2) (toField_anti θ.1)
  left_inv A := Omega01.ext fun z v => by
    change toField (formCoef A.val) z v = _
    rw [toField_formCoef]
  right_inv θ := Subtype.ext (formCoef_toField θ.1)

/-- **The operators `∂̄` agree.** -/
theorem D_vfCoef {ξ : X.S → E2} (hξ : SmoothVectorField ξ) {A : Omega01 X.j}
    (h : IsDbar X.j ξ A.val) : (tanSys X).D ⟨vfCoef ξ, vfCoef_mem hξ⟩ = formEquiv X A := by
  refine Subtype.ext (funext fun z => ?_)
  have hs : SmoothNear (readVF (ctr z) ξ) z := by
    filter_upwards [eventually_mem_ctr z] with x hx using contMDiffAt_readVF (ctr_holChart z) hξ hx
  have h1 := (FrameSystem.dfun_eq (𝔤 := tanSys X) (η := vfCoef ξ) hs (by
    filter_upwards [eventually_mem_ctr z] with x hx _
    rw [readVF_eq hx, tanSys_g]
    change _ = (coDeriv (ctr z) x)⁻¹ * (coDeriv (ctr z) x * vfCoef ξ x)
    rw [inv_mul_cancel_left₀ (coDeriv_ne_zero (ctr_hol z) hx)])).self_of_nhds
      (Finset.notMem_empty z)
  change (tanSys X).dfun (vfCoef ξ) z = formCoef A.val z
  rw [h1, cf_self, one_smul, tanSys_g, coDeriv_self, inv_one, one_smul, ContinuousLinearMap.one_apply,
    surfaceDbar, dbarW_eq]
  set e := dCsymm (ctr z) z 1 with he
  have h2 := h _ (ctr_holChart z) z (mem_ctr z) e
  have h3 : dC (ctr z) z e = 1 := (ctr_holChart z).dC_dCsymm (mem_ctr z) 1
  have h4 := areaMD_comp_chart (ctr_hol z) (mem_ctr z) (hs.differentiableAt (ctr_hol z) (mem_ctr z))
  have h5 : ∀ v, dC (readVF (ctr z) ξ) z v =
      fderiv ℝ (fun w => readVF (ctr z) ξ ((ctr z).symm w)) (ctr z z) (dC (ctr z) z v) := fun v =>
    congrArg (fun T : E2 →L[ℝ] ℂ => T v) h4
  rw [h5, h5, (ctr_holChart z).holo z (mem_ctr z), h3, mul_one] at h2
  change _ = dC (ctr z) z (A.val z e)
  rw [Complex.real_smul, smul_eq_mul]
  push_cast
  linear_combination (-(1 / 2 : ℂ)) * h2

/-! ## 4. The dimension -/

variable (X) in
/-- The values at the points of `Z`. -/
def evalAt (Z : Set X.S) : (tanSys X).sec →ₗ[ℂ] (Z → ℂ) where
  toFun s z := s.1 z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalAt_surjective {Z : Set X.S} (hZ : Z.Finite) : Surjective (evalAt X Z) := by
  classical
  have : Fintype Z := hZ.fintype
  intro c
  have key : ∀ p : Z, ∃ s : (tanSys X).sec, s.1 p = c p ∧ ∀ z ∈ Z, z ≠ p → s.1 z = 0 := fun p => by
    have hN : {z | z ≠ p.1 → z ∉ hZ.toFinset} ∈ 𝓝 p.1 := eventually_notMem_of_ne _ _
    obtain ⟨s, h1, h2, N', h3, -, h4⟩ := (tanSys X).exists_sec_near
      (SmoothNear.const (y := p.1) (c p)) hN
    refine ⟨⟨s, h1⟩, ?_, fun z hz hzp => h4 z fun h => h3 h hzp (hZ.mem_toFinset.2 hz)⟩
    change s p = _
    rw [h2.self_of_nhds (Finset.notMem_empty _), tanSys_g, coDeriv_self, inv_one, one_smul]; rfl
  choose s h1 h2 using key
  refine ⟨∑ p, s p, funext fun q => ?_⟩
  have h3 : evalAt X Z (∑ p, s p) q = ∑ p, (s p).1 q := by
    rw [map_sum, Finset.sum_apply]; rfl
  rw [h3, Finset.sum_eq_single q (fun p _ hp => h2 p _ q.2 fun h => hp (Subtype.ext h).symm)
    (fun h => absurd (Finset.mem_univ q) h), h1]

/-- **`dim_ℂ H¹(S, j, Z) = #Z - 3 (1 + #D - g_a)`** if `∂̄` is injective on `Γ₀(Z)`. -/
theorem finrank_H1 {Z : Set X.S} (hZ : Z.Finite)
    (hinj : ∀ ξ ∈ Gamma0 Z, IsDbar X.j ξ (0 : Omega01 X.j).val → ξ = 0) :
    FiniteDimensional ℂ (H1 X.j Z) ∧
      (finrank ℂ (H1 X.j Z) : ℤ) = Z.ncard - 3 * (1 + X.nodes.ncard - X.arithGenus) := by
  classical
  have : Fintype Z := hZ.fintype
  let D := (tanSys X).D
  let M : Submodule ℂ (tanSys X).sec := LinearMap.ker (evalAt X Z)
  let D' : M →ₗ[ℂ] (tanSys X).frm := D ∘ₗ M.subtype
  -- vector fields and sections
  have h1 : ∀ s : M, toVF s.1.1 ∈ Gamma0 Z := fun s => ⟨smooth_toVF s.1.2, fun z hz => by
    have h : s.1.1 z = 0 := congrFun s.2 ⟨z, hz⟩
    rw [toVF, h, map_zero]⟩
  have h2 : ∀ (s : M) (A : Omega01 X.j), IsDbar X.j (toVF s.1.1) A.val → D' s = formEquiv X A :=
    fun s A hA => by
      rw [← D_vfCoef (h1 s).1 hA]
      exact congrArg D (Subtype.ext (vfCoef_toVF _).symm)
  have hker : LinearMap.ker D' = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun s hs => ?_
    obtain ⟨A, hA⟩ := exists_isDbar X.j (h1 s).1
    have h3 : formEquiv X A = 0 := (h2 s A hA).symm.trans hs
    have h4 : A = 0 := (formEquiv X).map_eq_zero_iff.1 h3
    have h5 := hinj _ (h1 s) (h4 ▸ hA)
    refine Subtype.ext (Subtype.ext ?_)
    rw [← vfCoef_toVF s.1.1, h5]
    exact funext fun z => map_zero _
  have hrange : (imDbar X.j Z).map (formEquiv X : Omega01 X.j →ₗ[ℂ] (tanSys X).frm) =
      LinearMap.range D' := by
    ext θ
    constructor
    · rintro ⟨A, ⟨ξ, hξ, hA⟩, rfl⟩
      refine ⟨⟨⟨vfCoef ξ, vfCoef_mem hξ.1⟩, funext fun z => ?_⟩, D_vfCoef hξ.1 hA⟩
      change dC (ctr z.1) z.1 (ξ z.1) = 0
      rw [hξ.2 _ z.2, map_zero]
    · rintro ⟨s, rfl⟩
      obtain ⟨A, hA⟩ := exists_isDbar X.j (h1 s).1
      exact ⟨A, ⟨_, h1 s, hA⟩, (h2 s A hA).symm⟩
  -- the index
  obtain ⟨hf, hi⟩ := index_tangent (finite_funSys X)
  let R : (LinearMap.range (LinearMap.id : (tanSys X).frm →ₗ[ℂ] (tanSys X).frm)).comap D
      →ₗ[ℂ] (Z → ℂ) := evalAt X Z ∘ₗ Submodule.subtype _
  have hR : Surjective R := fun v => by
    obtain ⟨s, hs⟩ := evalAt_surjective hZ v
    exact ⟨⟨s, ⟨_, rfl⟩⟩, hs⟩
  have hk : ∀ a, R a = 0 ↔ ∃ a' : M, M.subtype a' = a := fun a =>
    ⟨fun ha => ⟨⟨a.1, ha⟩, rfl⟩, fun ⟨a', ha'⟩ => by
      change evalAt X Z a.1 = 0; rw [← ha']; exact a'.2⟩
  have hs : ∀ b, ∃ a b', b = D a + (LinearMap.id : (tanSys X).frm →ₗ[ℂ] (tanSys X).frm) b' :=
    fun b => ⟨0, b, by rw [map_zero, zero_add]; rfl⟩
  have f1 : HasFiniteIndex D' := (hasFiniteIndex_extend_iff (D' := D') (i := M.subtype)
    Function.injective_id hs M.injective_subtype (fun _ => rfl) R hR hk).1 hf
  have e1 : linIndex D = linIndex D' + _ := linIndex_extend (D' := D') (i := M.subtype)
    Function.injective_id hs M.injective_subtype (fun _ => rfl) R hR hk f1
  let q := Submodule.Quotient.equiv (imDbar X.j Z) (LinearMap.range D') (formEquiv X) hrange
  have := f1.finite_coker
  refine ⟨Module.Finite.equiv q.symm, ?_⟩
  have e2 : linIndex D = 3 * (1 + X.nodes.ncard - X.arithGenus) := by rw [← index_funSys]; exact hi
  have e3 : (finrank ℂ (Z → ℂ) : ℤ) = Z.ncard := by
    rw [Module.finrank_fintype_fun_eq_card, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have e4 : linIndex D' = -(finrank ℂ (H1 X.j Z) : ℤ) := by
    rw [q.finrank_eq, linIndex, hker, finrank_bot]; simp
  rw [e2, e3, e4] at e1
  linarith

lemma ncard_nodalPts (X : NodalSurface 0) : (nodalPts X).ncard = 2 * X.nodes.ncard := by
  have h := p1so_ncard_special (X := X)
  have h1 : X.special = nodalPts X := by
    change range X.marked ∪ X.nodalPts = _
    rw [range_eq_empty, empty_union]; rfl
  rwa [h1, zero_add] at h

/-- **The dimension formula** `dim_ℂ H¹(α) = 3 g_a + #M - #D - 3` for a stable `α`. -/
theorem dimensionFormula (L : Type) : DimensionFormula L := fun α h hst => by
  have h1 := (finrank_H1 (MarkedSurface.finite_Z h) fun ξ hξ hd =>
    MarkedSurface.dbar_injective_of_stable hst hξ hd).2
  have h2 : α.Z.ncard = α.marks.ncard + 2 * α.X.nodes.ncard := by
    rw [← ncard_nodalPts]
    exact ncard_union_eq h.off_nodes h.finite (finite_nodalPts α.X)
  rw [h2] at h1
  refine h1.trans ?_
  push_cast; ring

/-- **Proposition 2.5** holds: `∂̄` is injective on `Γ₀(α)`, and `H¹(α)` has the dimension
`3 g_a + #M - #D - 3`. -/
theorem prop_2_5 (L : Type) : Prop_2_5 L := (prop_2_5_iff L).2 (dimensionFormula L)

end GWMemoir.General

import GWMemoir.General.DeformationReading
import GWMemoir.General.ExponentialData
import GWMemoir.General.ComplexTransport

/-!
# Maps near the identity of a surface, read in a chart

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19: the maps `ψ_V(x) = exp_x(V(x))` for small vector fields `V`.

Let `exp` be a local addition on the surface and `φ` a chart with values in `ℂ`.  In the chart
`ψ_V` is `z ↦ e(z, u(z))`, with `u` the reading of `V` and `e = φ ∘ exp ∘ Tφ⁻¹`.

## Main results

* `tvc`, `exR`: the vector with the coordinates `(z, u)`, and the function `e(z, u)`.
* `addDom`, `isOpen_addDom`, **`contDiffAt_exR`**: `e` is smooth on an open set which contains `(z, 0)`.
* `exR_zero`, **`fderiv_exR_zero`**: `e(z, 0) = z` and `De(z, 0)(a, b) = a + b`;
  `fderiv_fderiv_exR_zero`: the mixed second derivative vanishes at `(z, 0)`.
* `expId`, **`expId_read`**: `φ(ψ_V(x)) = e(φ(x), u(φ(x)))`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]

/-- **The vector with the coordinates `(z, u)`.** -/
def tvc (φ : OpenPartialHomeomorph M ℂ) (p : ℂ × ℂ) : TangentBundle 𝓘(ℝ, E2) M :=
  ⟨φ.symm p.1, dci φ (φ.symm p.1) p.2⟩

lemma tvc_zero (φ : OpenPartialHomeomorph M ℂ) (z : ℂ) : tvc φ (z, 0) = ⟨φ.symm z, 0⟩ := by
  simp only [tvc, map_zero]; rfl

variable {φ : OpenPartialHomeomorph M ℂ}

lemma tvc_read (hφ : SmoothChart φ) {x : M} (hx : x ∈ φ.source) (v : E2) :
    tvc φ (φ x, dc φ x v) = ⟨x, v⟩ := by
  rw [tvc, φ.left_inv hx, hφ.dci_dc hx]

lemma contMDiffAt_tvc (hφ : SmoothChart φ) {p : ℂ × ℂ} (hp : p.1 ∈ φ.target) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E2).tangent ∞ (tvc φ) p := by
  have hx := φ.map_target hp
  refine (Bundle.contMDiffAt_totalSpace (F := E2) (E := TangentSpace 𝓘(ℝ, E2))).2 ⟨?_, ?_⟩
  · exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) p (g := φ.symm) (hφ.smooth_symm _ hp)
      contDiff_fst.contMDiff.contMDiffAt
  · set x₀ := φ.symm p.1 with hx₀
    set χ := chartAt E2 x₀ with hχ
    have hc : SmoothChart χ := smoothChart_chartAt x₀
    have hxc : x₀ ∈ χ.source := mem_chart_source E2 x₀
    have h1 : ContDiffAt ℝ ∞ (fun z => χ (φ.symm z)) p.1 := by
      have := hφ.contDiffAt_change hc hx hxc
      rwa [φ.right_inv hp] at this
    have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => fderiv ℝ (fun z => χ (φ.symm z)) q.1 q.2) p :=
      (ContDiffAt.comp p (h1.fderiv_right (m := ∞) (by simp)) contDiffAt_fst).clm_apply contDiffAt_snd
    refine h2.contMDiffAt.congr_of_eventuallyEq ?_
    have h3' := SmoothChart.eventually_symm hx (χ.open_source.mem_nhds hxc)
    rw [φ.right_inv hp] at h3'
    have h3 := (continuousAt_fst (p := p)).eventually h3'
    filter_upwards [h3] with q ⟨hq, hq'⟩
    have hqs := φ.map_target hq
    have h4 := (hφ.hasFDerivAt_change hc hqs hq').fderiv
    rw [φ.right_inv hq] at h4
    rw [h4, ContinuousLinearMap.comp_apply, dc_chartAt hq']
    rfl

variable (L : LocalAddition E2 M)

/-- **The local addition in the chart**: `e(z, u) = φ(exp(Tφ⁻¹(z, u)))`. -/
def exR (φ : OpenPartialHomeomorph M ℂ) (p : ℂ × ℂ) : ℂ := φ (L.ex (tvc φ p))

/-- The set on which `e` is smooth. -/
def addDom (φ : OpenPartialHomeomorph M ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ φ.target ∧ tvc φ p ∈ L.O ∧ L.ex (tvc φ p) ∈ φ.source}

variable {L}

lemma zero_mem_addDom {z : ℂ} (hz : z ∈ φ.target) : (z, 0) ∈ addDom L φ := by
  refine ⟨hz, ?_, ?_⟩
  · rw [tvc_zero]; exact L.zero_mem _
  · rw [tvc_zero, L.ex_zero]; exact φ.map_target hz

lemma contMDiffAt_ex_tvc (hφ : SmoothChart φ) {p : ℂ × ℂ} (hp : p.1 ∈ φ.target)
    (hO : tvc φ p ∈ L.O) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E2) ∞ (fun p => L.ex (tvc φ p)) p :=
  ContMDiffAt.comp (g := L.ex) p (contMDiffAt_ex_of_mem L hO) (contMDiffAt_tvc hφ hp)

lemma isOpen_addDom (hφ : SmoothChart φ) : IsOpen (addDom L φ) := isOpen_iff_mem_nhds.2 fun p hp => by
  filter_upwards [continuousAt_fst.preimage_mem_nhds (φ.open_target.mem_nhds hp.1),
    (contMDiffAt_tvc hφ hp.1).continuousAt.preimage_mem_nhds (L.isOpen.mem_nhds hp.2.1),
    (contMDiffAt_ex_tvc hφ hp.1 hp.2.1).continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hp.2.2)] with q a b c using ⟨a, b, c⟩

/-- **`e` is smooth.** -/
theorem contDiffAt_exR (hφ : SmoothChart φ) {p : ℂ × ℂ} (hp : p ∈ addDom L φ) :
    ContDiffAt ℝ ∞ (exR L φ) p := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact ContMDiffAt.comp (g := φ) p (hφ.smooth _ hp.2.2) (contMDiffAt_ex_tvc hφ hp.1 hp.2.1)

lemma exR_mem_target {p : ℂ × ℂ} (hp : p ∈ addDom L φ) : exR L φ p ∈ φ.target :=
  φ.map_source hp.2.2

lemma exR_zero {z : ℂ} (hz : z ∈ φ.target) : exR L φ (z, 0) = z := by
  rw [exR, tvc_zero, L.ex_zero, φ.right_inv hz]

/-- **`De(z, 0)(a, b) = a + b`.** -/
theorem fderiv_exR_zero (hφ : SmoothChart φ) {z : ℂ} (hz : z ∈ φ.target) :
    fderiv ℝ (exR L φ) (z, 0) = ContinuousLinearMap.fst ℝ ℂ ℂ + ContinuousLinearMap.snd ℝ ℂ ℂ := by
  have hx := φ.map_target hz
  have hd := ((contDiffAt_exR (L := L) hφ (zero_mem_addDom hz)).differentiableAt (by simp)).hasFDerivAt
  -- along the zero section
  have h1 : (fderiv ℝ (exR L φ) (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ) =
      ContinuousLinearMap.id ℝ ℂ := by
    have h2 : HasFDerivAt (fun w : ℂ => exR L φ (w, 0))
        ((fderiv ℝ (exR L φ) (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z :=
      HasFDerivAt.comp z (g := exR L φ) hd (hasFDerivAt_prodMk_left z 0)
    refine h2.unique ((hasFDerivAt_id z).congr_of_eventuallyEq ?_)
    filter_upwards [φ.open_target.mem_nhds hz] with w hw using exR_zero hw
  -- along the fibre
  have h3 : (fderiv ℝ (exR L φ) (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ) =
      ContinuousLinearMap.id ℝ ℂ := by
    have h4 : HasFDerivAt (fun w : ℂ => exR L φ (z, w))
        ((fderiv ℝ (exR L φ) (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) 0 :=
      HasFDerivAt.comp (0 : ℂ) (g := exR L φ) hd (hasFDerivAt_prodMk_right z 0)
    set x := φ.symm z with hxd
    have h5 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => L.ex ⟨x, v⟩) 0
        (ContinuousLinearMap.id ℝ E2) := by
      have h6 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => L.ex ⟨x, v⟩) 0 := by
        by_contra hn
        have h7 := mfderiv_zero_of_not_mdifferentiableAt hn
        rw [L.deriv_zero x] at h7
        have h8 := congrArg (fun T : E2 →L[ℝ] E2 => T (dci φ x 1)) h7
        have h9 : (1 : ℂ) = 0 := by
          rw [← hφ.dc_dci hx 1]
          exact (congrArg (dc φ x) h8).trans (map_zero _)
        exact one_ne_zero h9
      have h7 := h6.hasMFDerivAt
      rwa [L.deriv_zero x] at h7
    have h6 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun w : ℂ => L.ex ⟨x, dci φ x w⟩) 0
        ((ContinuousLinearMap.id ℝ E2).comp (dci φ x)) :=
      HasMFDerivAt.comp (0 : ℂ) (g := fun v : E2 => L.ex ⟨x, v⟩) (f := dci φ x)
        (by rw [map_zero]; exact h5) (dci φ x).hasFDerivAt.hasMFDerivAt
    have h7 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => φ (L.ex ⟨x, dci φ x w⟩)) 0
        ((dc φ x).comp ((ContinuousLinearMap.id ℝ E2).comp (dci φ x))) :=
      HasMFDerivAt.comp (0 : ℂ) (g := φ) (by
          have e0 : L.ex ⟨x, dci φ x 0⟩ = x := by
            simp only [map_zero]; exact L.ex_zero x
          rw [e0]; exact hφ.hasMFDerivAt hx) h6
    refine h4.unique ((hasMFDerivAt_iff_hasFDerivAt.1 h7).congr_fderiv ?_)
    exact hφ.dc_comp_dci hx
  refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
  have e : ((a, b) : ℂ × ℂ) = (a, 0) + (0, b) := by simp
  rw [e, map_add]
  exact (congrArg₂ (· + ·) (congrArg (fun T : ℂ →L[ℝ] ℂ => T a) h1)
    (congrArg (fun T : ℂ →L[ℝ] ℂ => T b) h3)).trans (by simp)

/-- **The mixed second derivative** `∂_u ∂_z e` vanishes at `(z, 0)`. -/
theorem fderiv_fderiv_exR_zero (hφ : SmoothChart φ) {z : ℂ} (hz : z ∈ φ.target) (a b : ℂ) :
    fderiv ℝ (fderiv ℝ (exR L φ)) (z, 0) (0, b) (a, 0) = 0 := by
  have hc := contDiffAt_exR (L := L) hφ (zero_mem_addDom hz)
  have hsym : IsSymmSndFDerivAt ℝ (exR L φ) (z, 0) :=
    (hc.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)
  have h1 : HasFDerivAt (fderiv ℝ (exR L φ)) (fderiv ℝ (fderiv ℝ (exR L φ)) (z, 0)) (z, 0) :=
    ((hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => fderiv ℝ (exR L φ) (w, 0))
      ((fderiv ℝ (fderiv ℝ (exR L φ)) (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z :=
    HasFDerivAt.comp z (g := fderiv ℝ (exR L φ)) h1 (hasFDerivAt_prodMk_left z 0)
  have h3 : (fderiv ℝ (fderiv ℝ (exR L φ)) (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ) = 0 := by
    refine h2.unique ((hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.fst ℝ ℂ ℂ +
      ContinuousLinearMap.snd ℝ ℂ ℂ) z).congr_of_eventuallyEq ?_)
    filter_upwards [φ.open_target.mem_nhds hz] with w hw using fderiv_exR_zero hφ hw
  rw [hsym.eq]
  exact congrArg (fun T : ℂ →L[ℝ] (ℂ × ℂ →L[ℝ] ℂ) => T a (0, b)) h3

variable (L) in
/-- **The map `ψ_V(x) = exp_x(V(x))`.** -/
def expId (V : M → E2) (x : M) : M := L.ex ⟨x, V x⟩

/-- **`ψ_V` in the chart**: `φ(ψ_V(x)) = e(φ(x), u(φ(x)))`. -/
theorem expId_read (hφ : SmoothChart φ) (V : M → E2) {x : M} (hx : x ∈ φ.source) :
    φ (expId L V x) = exR L φ (φ x, readV φ V (φ x)) := by
  rw [exR, readV_apply hx, tvc_read hφ hx]; rfl

lemma expId_mem_source (hφ : SmoothChart φ) {V : M → E2} {x : M} (hx : x ∈ φ.source)
    (h : (φ x, readV φ V (φ x)) ∈ addDom L φ) : expId L V x ∈ φ.source := by
  have := h.2.2
  rwa [readV_apply hx, tvc_read hφ hx] at this

end GWMemoir.General

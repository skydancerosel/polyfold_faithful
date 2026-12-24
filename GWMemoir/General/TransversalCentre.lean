import GWMemoir.General.TransversalDeformationDerivative
import GWMemoir.General.IndexComplexLinear
import GWMemoir.General.OrientationStabilizationSlices
import GWMemoir.General.OrientationTypeAtlas
import GWMemoir.General.FilledIndexAtPoint
import GWMemoir.General.ConstantTransversalOrientation
import GWMemoir.Torus4ZM3

/-!
# Surjectivity of the linearization at the centre of a good family

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §2.1, §4.2, §4.4 and Theorem 4.6.

Let `D` be good data at a `J`-holomorphic stable map `α = (S, j, M, D, u)`, on a surface of any genus which may have
nodes, with the stabilization `Σ` and the good deformation `v ↦ j(v)`, `v ∈ E`, of `(S, j, M ∪ Σ, D)`.  If the linearized
Cauchy–Riemann operator `D_u : H^{3,δ₀}_c(S, u^*TQ) → H^{2,δ₀}(S, Λ^{0,1})` is onto, then the derivative of the filled section
at `(0, 0, 0)`, on `N ⊕ E ⊕ E_u`, is onto.  Here `E_u` consists of the sections `η` with `η(z) ∈ H_{u(z)}` for `z ∈ Σ`.

Let `η₀` be a section and `η₀(z) - du(z) y_z ∈ H_{u(z)}`, `z ∈ Σ`.  The Kodaira differential of the good deformation is onto
`H¹(S, j, M ∪ Σ ∪ |D|)`.  Hence there are `e ∈ E` and a smooth vector field `X` on `S` with

  `X(z) = y_z` for `z ∈ Σ`,  `X = 0` on `|D|`,  `∂̄X = ½ j ∘ ∂_e j`.

As `u` is `J`-holomorphic, `D_u(du X) = du ∘ ∂̄X = ½ J(u) ∘ du ∘ ∂_e j`, and this is `D₂ f̂(0, 0, 0) e`.  So
`D_u η₀ = D f̂(0, 0, 0)(0, e, η₀ - du X)`, and `η₀ - du X ∈ E_u`.  The section `du X` is smooth, also at the nodal points, where it
vanishes; hence it satisfies the matching condition and is of class `(3, δ₀)`, as `0 < δ₀ < 2π`.

## Main results

* `crZeroth_of_holomorphic`: the term of order zero of `D_u` in charts, for a `J`-holomorphic map;
* **`crLin_push`**: `D_u(du X) = du ∘ ∂̄X` off the nodal points;
* `secClass_push`: the class of the section `du X`;
* `exists_field_dbar_eq`: the vector fields `X` with `∂̄X = ½ j ∘ ∂_e j`;
* **`GoodData.surjective_scDeriv_fill`**: the derivative of the filled section at the centre is onto if `D_u` is;
* `GoodData.UniformizingDomain.fillerOnto`: a smooth point `e` at which `D f̂(e)` is onto, for the section over the
  parameter set of a good family;
* `isLinSurjAt_typeModelObj`: the section of the model at such a point;
* **`isLinSurjAt_typeModelObj_centre`**, **`surjective_linZero_centre`**: the centre of a family is a zero of the section of the
  model, and the linearization there is onto if `D_u` is.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The term of order zero at a holomorphic map -/

section Zeroth

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} {ψ : OpenPartialHomeomorph Q E}

/-- The mixed second derivative of `Θ` vanishes at `w = 0`: `D₂Θ(a, 0) = id` for all `a`. -/
private lemma hasDerivAt_fderiv_chartEx (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {a : E}
    (ha : a ∈ ψ.target) (w v : E) :
    HasDerivAt (fun ε : ℝ => fderiv ℝ (chartEx L ψ) (a, ε • w) (v, 0)) 0 0 := by
  have hs := contDiffAt_chartEx (L := L) hψ (mem_exDom_zero ha)
  have hd : HasFDerivAt (fderiv ℝ (chartEx L ψ)) (fderiv ℝ (fderiv ℝ (chartEx L ψ)) (a, 0)) (a, 0) :=
    ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ (b c : E) (x : E × E), HasDerivAt
      (fun ε : ℝ => fderiv ℝ (chartEx L ψ) (a + ε • b, ε • c) x)
      (fderiv ℝ (fderiv ℝ (chartEx L ψ)) (a, 0) (b, c) x) 0 := fun b c x => by
    have h1 : ∀ v : E, HasDerivAt (fun ε : ℝ => ε • v) v 0 := fun v => by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasDerivAt (fun ε : ℝ => ((a + ε • b, ε • c) : E × E)) (b, c) 0 :=
      ((h1 b).const_add a).prodMk (h1 c)
    have h3 : HasFDerivAt (fderiv ℝ (chartEx L ψ)) (fderiv ℝ (fderiv ℝ (chartEx L ψ)) (a, 0))
        (((a + (0 : ℝ) • b, (0 : ℝ) • c) : E × E)) := by simpa using hd
    exact (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3.comp_hasDerivAt (0 : ℝ) h2)
  have hsymm : IsSymmSndFDerivAt ℝ (chartEx L ψ) (a, 0) := hs.isSymmSndFDerivAt (by simpa using two_le_infty)
  have h0 : fderiv ℝ (fderiv ℝ (chartEx L ψ)) (a, 0) (v, 0) (0, w) = 0 := by
    refine (key v 0 (0, w)).unique ((hasDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq ?_)
    have hc : Continuous fun ε : ℝ => a + ε • v := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds
      (by simpa using ha))] with ε hε
    rw [smul_zero]
    exact fderiv_chartEx_snd_zero hψ hε w
  have h1 := key 0 w (v, 0)
  rw [hsymm.eq, h0] at h1
  simpa using h1

/-- **The term of order zero** of the linearization for `p + J(a) q = 0`: it is `½ (∂_w J)(a) q`. -/
theorem crZeroth_of_holomorphic (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {a : E}
    (ha : a ∈ ψ.target) {p q : E} (hpq : p + readJ J ψ a q = 0) (w : E) :
    crZeroth J L ψ a p q w = (1 / 2 : ℝ) • fderiv ℝ (readJ J ψ) a w q := by
  have h1 := hasDerivAt_crModel (J := J) (L := L) hψ ha w p 0 q 0
  have h0 : ∀ v : E, HasDerivAt (fun ε : ℝ => ε • v) v 0 := fun v => by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hz : ((a, (0 : ℝ) • w) : E × E) = (a, 0) := by rw [zero_smul]
  have hline : HasDerivAt (fun ε : ℝ => ((a, ε • w) : E × E)) (0, w) 0 :=
    (hasDerivAt_const _ a).prodMk (h0 w)
  have hΘ : HasDerivAt (fun ε : ℝ => chartEx L ψ (a, ε • w)) w 0 := by
    have h2 : HasFDerivAt (chartEx L ψ) (fderiv ℝ (chartEx L ψ) (a, 0)) (a, (0 : ℝ) • w) := by
      rw [hz]
      exact ((contDiffAt_chartEx (L := L) hψ (mem_exDom_zero ha)).differentiableAt (by simp)).hasFDerivAt
    exact (h2.comp_hasDerivAt (0 : ℝ) hline).congr_deriv (fderiv_chartEx_snd_zero hψ ha w)
  have hJ : HasDerivAt (fun ε : ℝ => readJ J ψ (chartEx L ψ (a, ε • w))) (fderiv ℝ (readJ J ψ) a w) 0 := by
    have h2 : HasFDerivAt (readJ J ψ) (fderiv ℝ (readJ J ψ) a) (chartEx L ψ (a, (0 : ℝ) • w)) := by
      rw [hz, chartEx_zero ha]
      exact ((contDiffAt_readJ (J := J) hψ ha).differentiableAt (by simp)).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) hΘ
  have hinv : DifferentiableAt ℝ (fun ε : ℝ => Ring.inverse (transportRead J L ψ (a, ε • w))) 0 := by
    have h2 : DifferentiableAt ℝ (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E)
        (transportRead J L ψ (a, (0 : ℝ) • w)) := by
      rw [hz, transportRead_zero hψ ha]
      exact (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)).differentiableAt
    have h3 : DifferentiableAt ℝ (transportRead J L ψ) (a, (0 : ℝ) • w) := by
      rw [hz]
      exact (contDiffAt_transportRead (J := J) (L := L) hψ (mem_exDom_zero ha)).differentiableAt (by simp)
    exact DifferentiableAt.comp (0 : ℝ) h2 (h3.comp (0 : ℝ) hline.differentiableAt)
  have hN := ((hasDerivAt_fderiv_chartEx (L := L) hψ ha w p).add
    (hJ.clm_apply (hasDerivAt_fderiv_chartEx (L := L) hψ ha w q))).const_smul (1 / 2 : ℝ)
  have h2 := hinv.hasDerivAt.clm_apply hN
  have e1 : ∀ v, fderiv ℝ (chartEx L ψ) (a, (0 : ℝ) • w) (v, 0) = v := fun v => by
    rw [hz, fderiv_chartEx_zero hψ ha, add_zero]
  have e2 : chartEx L ψ (a, (0 : ℝ) • w) = a := by rw [hz, chartEx_zero ha]
  have e3 : Ring.inverse (transportRead J L ψ (a, (0 : ℝ) • w)) = 1 := by
    rw [hz, transportRead_zero hψ ha, Ring.inverse_one]
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun ε => by
    simp only [crModel, smul_zero]; rfl))
  simp only [Pi.add_apply, Pi.smul_apply, e1, e2, e3, hpq, smul_zero, map_zero, add_zero, zero_add] at h3
  exact h3

end Zeroth

/-! ## 2. The computation in coordinates -/

/-- Let `U` be a solution of `∂_x U + 𝒥(U) ∂_y U = 0` and `F = DU ∘ f` for a vector field `f` of the plane.  Then
`½ (∂_x F + 𝒥(U) ∂_y F) + ½ (∂_F 𝒥)(U) ∂_y U = DU(½ (∂_x f + i ∂_y f))`. -/
theorem dbar_push_plane {U : ℂ → E} {𝒥 : E → E →L[ℝ] E} {f : ℂ → ℂ} {z : ℂ} (hU : ContDiffAt ℝ ∞ U z)
    (h𝒥 : DifferentiableAt ℝ 𝒥 (U z)) (hsq : ∀ v, 𝒥 (U z) (𝒥 (U z) v) = -v) (hf : DifferentiableAt ℝ f z)
    (hhol : ∀ᶠ y in 𝓝 z, fderiv ℝ U y 1 + 𝒥 (U y) (fderiv ℝ U y Complex.I) = 0) {F : ℂ → E}
    (hF : F =ᶠ[𝓝 z] fun y => fderiv ℝ U y (f y)) :
    (1 / 2 : ℝ) • (fderiv ℝ F z 1 + 𝒥 (U z) (fderiv ℝ F z Complex.I)) +
        (1 / 2 : ℝ) • fderiv ℝ 𝒥 (U z) (F z) (fderiv ℝ U z Complex.I) =
      fderiv ℝ U z ((1 / 2 : ℝ) • (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)) := by
  have hd : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) z) z :=
    ((hU.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hU1 : HasFDerivAt U (fderiv ℝ U z) z := (hU.differentiableAt (by simp)).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ U z := hU.isSymmSndFDerivAt (by simpa using two_le_infty)
  have hDF : ∀ v, fderiv ℝ F z v = fderiv ℝ (fderiv ℝ U) z v (f z) + fderiv ℝ U z (fderiv ℝ f z v) := fun v => by
    rw [hF.fderiv_eq, (hd.clm_apply hf.hasFDerivAt).fderiv]
    simp [add_comm]
  -- the derivative of the equation in the direction `f(z)`
  have h1 := ((hd.clm_apply (hasFDerivAt_const (1 : ℂ) z)).add
    ((h𝒥.hasFDerivAt.comp z hU1).clm_apply (hd.clm_apply (hasFDerivAt_const Complex.I z))))
  have h2 := h1.unique ((hasFDerivAt_const (0 : E) z).congr_of_eventuallyEq hhol)
  have h3 := congrArg (fun T : ℂ →L[ℝ] E => T (f z)) h2
  have h4 : fderiv ℝ (fderiv ℝ U) z (f z) 1 + (𝒥 (U z) (fderiv ℝ (fderiv ℝ U) z (f z) Complex.I) +
      fderiv ℝ 𝒥 (U z) (fderiv ℝ U z (f z)) (fderiv ℝ U z Complex.I)) = 0 := by
    simpa using h3
  have h5 : fderiv ℝ U z 1 = -(𝒥 (U z) (fderiv ℝ U z Complex.I)) := eq_neg_of_add_eq_zero_left hhol.self_of_nhds
  have h6 : ∀ w : ℂ, 𝒥 (U z) (fderiv ℝ U z w) = fderiv ℝ U z (Complex.I * w) := fun w => by
    have e1 : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp
    have e2 : Complex.I * w = w.re • Complex.I + (-w.im) • (1 : ℂ) := by
      apply Complex.ext <;> simp
    rw [e2]
    conv_lhs => rw [e1]
    simp only [map_add, map_smul, h5, map_neg, hsq, neg_neg, smul_neg, neg_smul]
  have h7 : F z = fderiv ℝ U z (f z) := hF.self_of_nhds
  rw [hDF, hDF, h7, hsymm.eq 1, hsymm.eq Complex.I, map_add, h6, map_smul, map_add]
  have h8 := congrArg (fun x => (1 / 2 : ℝ) • x) h4
  simp only [smul_zero] at h8
  rw [← add_zero ((1 / 2 : ℝ) • (fderiv ℝ U z (fderiv ℝ f z 1) + _)), ← h8]
  module

/-! ## 3. The linearization on the fields `du X` -/

section Push

open HolAtlas _root_.GWMemoir.P1soHolChart

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}

/-- `Tu ∘ j = J(u) ∘ Tu` for a solution of `∂̄_J u = 0`. -/
lemma dAt_j_of_dbar_eq_zero {y : X.S} (h : X.dbar J u y = 0) (v : E2) :
    (dAt u y : E2 →L[ℝ] E) (X.j.J y v) = J.J (u y) ((dAt u y : E2 →L[ℝ] E) v) := by
  set T : E2 →L[ℝ] E := dAt u y with hT
  have h1 : (1 / 2 : ℝ) • (T + (J.J (u y)).comp (T.comp (X.j.J y))) = 0 := h
  have h2 := congrArg (fun S : E2 →L[ℝ] E => S v) ((smul_eq_zero.1 h1).resolve_left (by norm_num))
  have h3 : T v + J.J (u y) (T (X.j.J y v)) = 0 := h2
  rw [eq_neg_of_add_eq_zero_left h3, map_neg, target_sq, neg_neg]

/-- The derivative of the reading of `u`, on the coordinate vectors. -/
private lemma fderiv_mapRead (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {z : ℂ} (hz : z ∈ κ.target) (huz : u (κ.symm z) ∈ ψ.source) (c : ℂ) :
    fderiv ℝ (fun z => ψ (u (κ.symm z))) z c =
      rd ψ (u (κ.symm z)) ((dAt u (κ.symm z) : E2 →L[ℝ] E) (Dsymm κ z c)) :=
  congrArg (fun T : ℂ →L[ℝ] E => T c) (fderiv_reading (V := E2) (κ := κ)
    ⟨fun x hx => (hκ.smooth x hx).contMDiffWithinAt, fun z hz => (hκ.smooth_symm z hz).contMDiffWithinAt⟩
    (isSmoothChart_of_mem_maximalAtlas hψ) hz ((hu _).mdifferentiableAt (by simp)) huz)

/-- The field `du X` in coordinates: it is `DU ∘ f` for the readings `U`, `f` of `u` and `X`. -/
private lemma push_read (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (ξ : X.S → E2) {z : ℂ} (hz : z ∈ κ.target) (huz : u (κ.symm z) ∈ ψ.source) :
    secRead u ψ (fun x => (dAt u x : E2 →L[ℝ] E) (ξ x)) (κ.symm z) =
      fderiv ℝ (fun z => ψ (u (κ.symm z))) z (readV κ ξ z) := by
  rw [fderiv_mapRead hu hκ hψ hz huz]
  exact congrArg (fun v => rd ψ (u (κ.symm z)) ((dAt u (κ.symm z) : E2 →L[ℝ] E) v))
    (hκ.Dsymm_D hz (ξ (κ.symm z))).symm

/-- **`du X` is a smooth section along `u`**, also at the nodal points; it is of every class `(k, δ)`,
`0 ≤ δ < 2π`. -/
theorem secClass_push (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : X.S → E2} (hξ : SmoothVectorField ξ)
    {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) :
    SecClass k δ u (fun x => (dAt u x : E2 →L[ℝ] E) (ξ x)) := fun y => by
  obtain ⟨κ, hκ, hyκ, -⟩ := p1so_exists_holChart X y
  have hκ' : HolChart X.j κ := ⟨hκ.smooth, hκ.smooth_symm, hκ.holo⟩
  have hψ := HolAtlas.chartAt_mem (E := E) (u y)
  have hO : IsOpen (κ.source ∩ u ⁻¹' (chartAt E (u y)).source) :=
    κ.open_source.inter ((chartAt E (u y)).open_source.preimage hu.continuous)
  refine ⟨chartAt E (u y), hψ, mem_chart_source E _, PtClass.of_smooth hk hδ hδ' ?_⟩
  filter_upwards [hO.mem_nhds ⟨hyκ, mem_chart_source E _⟩] with x hx
  have h1 : ContDiffAt ℝ ∞ (fun z => chartAt E (u y) (u (κ.symm z))) (κ x) := by
    have h2 : SmoothNear (fun z => chartAt E (u y) (u z)) x := by
      filter_upwards [eventually_source hu.continuous hx.2] with z hz
      exact ((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hz).comp z (hu z)
    exact (h2.read hκ hx.1).self_of_nhds
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun z => chartAt E (u y) (u (κ.symm z))) z (readV κ ξ z)) (κ x) :=
    (h1.fderiv_right (m := ∞) (by simp)).clm_apply (hξ.read hκ'.smoothChart hx.1)
  refine (h2.contMDiffAt.comp x (hκ.smooth x hx.1)).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hx] with w hw
  have h3 := push_read hu hκ hψ ξ (κ.map_source hw.1) (by rw [κ.left_inv hw.1]; exact hw.2)
  rw [κ.left_inv hw.1] at h3
  exact h3

/-- **`D_u(du X) = du ∘ ∂̄X`** for a `J`-holomorphic map `u` and a smooth vector field `X` on `S`, off the nodal
points. -/
theorem crLin_push (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hol : ∀ x, X.dbar J u x = 0) {ξ : X.S → E2}
    (hξ : SmoothVectorField ξ) {A : X.S → E2 →L[ℝ] E2} (hA : IsDbar X.j ξ A) {y : X.S}
    (hAy : ∀ v, A y (X.j.J y v) = -(X.j.J y (A y v))) (hy : y ∉ nodalPts X) :
    crLin J L u (fun x => (dAt u x : E2 →L[ℝ] E) (ξ x)) y = (dAt u y : E2 →L[ℝ] E).comp (A y) := by
  obtain ⟨κ, hκ, hyκ, -⟩ := p1so_exists_holChart X y
  have hκ' : HolChart X.j κ := ⟨hκ.smooth, hκ.smooth_symm, hκ.holo⟩
  set ψ := chartAt E (u y)
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := IsManifold.chart_mem_maximalAtlas (u y)
  have huy : u y ∈ ψ.source := mem_chart_source E (u y)
  have hψs := isSmoothChart_of_mem_maximalAtlas hψ
  set U : ℂ → E := fun z => ψ (u (κ.symm z)) with hUdef
  set f : ℂ → ℂ := readV κ ξ with hf
  set η : Section E X := fun x => (dAt u x : E2 →L[ℝ] E) (ξ x) with hη
  set F : ℂ → E := fun z => secRead u ψ η (κ.symm z) with hFdef
  have h0 : κ.symm (κ y) = y := κ.left_inv hyκ
  have hsm : SmoothNear (fun z => ψ (u z)) y := by
    filter_upwards [eventually_source hu.continuous huy] with z hz
    exact (hψs.contMDiffAt hz).comp z (hu z)
  have hUs : ∀ᶠ z in 𝓝 (κ y), ContDiffAt ℝ ∞ U z := hsm.read hκ hyκ
  have hfs : ContDiffAt ℝ ∞ f (κ y) := hξ.read hκ'.smoothChart hyκ
  -- the points near `κ(y)`
  have hnear : ∀ᶠ z in 𝓝 (κ y), z ∈ κ.target ∧ u (κ.symm z) ∈ ψ.source :=
    SmoothChart.eventually_symm (φ := κ) hyκ (eventually_source hu.continuous huy)
  have hDU : ∀ z ∈ κ.target, u (κ.symm z) ∈ ψ.source → ∀ c, fderiv ℝ U z c =
      rd ψ (u (κ.symm z)) ((dAt u (κ.symm z) : E2 →L[ℝ] E) (Dsymm κ z c)) :=
    fun z hz huz c => fderiv_mapRead hu hκ hψ hz huz c
  have hF : F =ᶠ[𝓝 (κ y)] fun z => fderiv ℝ U z (f z) :=
    hnear.mono fun z hz => push_read hu hκ hψ ξ hz.1 hz.2
  have hhol : ∀ᶠ z in 𝓝 (κ y), fderiv ℝ U z 1 + readJ J ψ (U z) (fderiv ℝ U z Complex.I) = 0 := by
    filter_upwards [hnear] with z hz
    have h1 := hκ.Dsymm_I hz.1 1
    rw [mul_one] at h1
    rw [hDU z hz.1 hz.2, hDU z hz.1 hz.2, h1, dAt_j_of_dbar_eq_zero (hol _)]
    rw [show U z = ψ (u (κ.symm z)) from rfl, readJ_apply hz.2, rdInv_rd hψ hz.2, target_sq, map_neg, add_neg_cancel]
  have hUy : U (κ y) = ψ (u y) := by simp only [hUdef, h0]
  have hFy : F (κ y) = secRead u ψ η y := by simp only [hFdef, h0]
  have ha : ψ (u y) ∈ ψ.target := ψ.map_source huy
  have hFd : DifferentiableAt ℝ F (κ y) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hF
    exact (((hUs.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))).clm_apply
      (hfs.differentiableAt (by simp))
  have hsq : ∀ v, readJ J ψ (U (κ y)) (readJ J ψ (U (κ y)) v) = -v := fun v => by
    rw [hUy, readJ_apply huy, readJ_apply huy, rdInv_rd hψ huy, target_sq, map_neg, rd_rdInv hψ huy]
  have hplane := dbar_push_plane (𝒥 := readJ J ψ) (f := f) hUs.self_of_nhds
    (((contDiffAt_readJ (J := J) hψ (hUy ▸ ha)).differentiableAt (by simp))) hsq
    (hfs.differentiableAt (by simp)) hhol hF
  have hcr := (hasDerivAt_crCurve (J := J) (L := L) hu hκ hψ hyκ huy hFd).2
  rw [crZeroth_of_holomorphic (J := J) (L := L) hψ ha (hUy ▸ hhol.self_of_nhds)] at hcr
  rw [hUy, hFy] at hplane
  -- `∂̄X` in the chart
  have hv : dC κ y (Dsymm κ (κ y) 1) = 1 := by
    have := hκ.D_Dsymm (κ.map_source hyκ) 1
    rwa [h0] at this
  have hrd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (readVF κ ξ) y :=
    (contMDiffAt_readVF hκ' hξ hyκ).mdifferentiableAt (by simp)
  have hd1 : ∀ v, dC (readVF κ ξ) y v = fderiv ℝ f (κ y) (dC κ y v) := fun v =>
    dC_eq_fderiv hκ'.smoothChart hyκ hrd v
  have hbar : dC κ y (A y (Dsymm κ (κ y) 1)) =
      (1 / 2 : ℝ) • (fderiv ℝ f (κ y) 1 + Complex.I * fderiv ℝ f (κ y) Complex.I) := by
    have h1 := hA κ hκ' y hyκ (Dsymm κ (κ y) 1)
    rw [hd1, hd1, hκ'.holo y hyκ, hv, mul_one] at h1
    rw [← h1, Complex.real_smul]; push_cast; ring
  have hAv : Dsymm κ (κ y) (dC κ y (A y (Dsymm κ (κ y) 1))) = A y (Dsymm κ (κ y) 1) := by
    have := hκ.Dsymm_D (κ.map_source hyκ) (A y (Dsymm κ (κ y) 1))
    rwa [h0] at this
  -- both sides are anti-linear
  refine form_eq_of_formRead (JJ := ComplexAlong.of J hu) (ξ := crLin J L u η)
    (ξ' := fun x => (dAt u x : E2 →L[ℝ] E).comp (A x)) hκ hψ hyκ huy
    ((linearizedCR J L hu).anti η y hy) (fun v => ?_) ?_
  · change (dAt u y : E2 →L[ℝ] E) (A y (X.j.J y v)) = -(J.J (u y) ((dAt u y : E2 →L[ℝ] E) (A y v)))
    rw [hAy, map_neg, dAt_j_of_dbar_eq_zero (hol y)]
  · simp only [formRead, crLin, if_neg hy]
    rw [hcr]
    refine hplane.trans ?_
    rw [← hbar, hDU _ (κ.map_source hyκ) (by rwa [h0]), h0, hAv]
    rfl

end Push

/-! ## 4. The Kodaira–Spencer classes -/

/-- **The fields `X` with `∂̄X = ½ j ∂_e j`.**  Let `v ↦ j(v)` be a good deformation of `(S, j, P, D)` and let `X₁` be a
smooth vector field.  There are `e ∈ E` and a smooth vector field `X` which agrees with `X₁` at the points of `P ∪ |D|`,
such that `∂̄X = ½ j ∘ ∂_e j`.  Indeed `e` is chosen such that `[∂_e j] = -2i [∂̄X₁]` in `H¹(S, j, P ∪ |D|)`. -/
theorem exists_field_dbar_eq {ι : Type} {S : MarkedSurface ι} (𝔡 : GoodDeformation S) (ξ₁ : vfSub S.X) :
    ∃ (e : 𝔡.E) (ξ : vfSub S.X), (∀ x ∈ S.Z, ξ.1 x = ξ₁.1 x) ∧
      IsDbar S.X.j ξ.1 fun x => (1 / 2 : ℝ) • (S.X.j.J x).comp ((KSfield 𝔡.j (𝔡.smooth 0 𝔡.zero_mem) e).val x) := by
  obtain ⟨e, he⟩ := (𝔡.effective 0 𝔡.zero_mem).2
    (H1.mk (𝔡.j 0) S.Z ((-2 * Complex.I) • dbarL (𝔡.j 0) ξ₁))
  set K := KSfield 𝔡.j (𝔡.smooth 0 𝔡.zero_mem) e with hK
  have h1 : H1.mk (𝔡.j 0) S.Z (K - (-2 * Complex.I) • dbarL (𝔡.j 0) ξ₁) = 0 := by
    have h2 : mkH1 (𝔡.j 0) S.Z K = mkH1 (𝔡.j 0) S.Z ((-2 * Complex.I) • dbarL (𝔡.j 0) ξ₁) := he
    rw [← mkH1_apply, map_sub, h2, sub_self]
  obtain ⟨Y, hY, hYd⟩ := mk_eq_zero_iff_dbarL.1 h1
  refine ⟨e, ξ₁ + (1 / 2 : ℝ) • rotVF (𝔡.j 0) Y, fun x hx => ?_, ?_⟩
  · change ξ₁.1 x + (1 / 2 : ℝ) • (𝔡.j 0).J x (Y.1 x) = ξ₁.1 x
    rw [hY x hx, map_zero, smul_zero, add_zero]
  · have h3 := isDbar_dbarL (𝔡.j 0) (ξ₁ + (1 / 2 : ℝ) • rotVF (𝔡.j 0) Y)
    have h5 : dbarL (𝔡.j 0) (ξ₁ + (1 / 2 : ℝ) • rotVF (𝔡.j 0) Y) = (1 / 2 * Complex.I) • K := by
      have h6 : ∀ A : Omega01 (𝔡.j 0), (1 / 2 : ℝ) • A = (1 / 2 : ℂ) • A := fun A => by
        rw [← Complex.coe_smul]; push_cast; rfl
      have h7 : (1 / 2 : ℂ) * Complex.I * (-2 * Complex.I) = 1 := by
        linear_combination (-1 : ℂ) * Complex.I_mul_I
      rw [map_add, map_smul, dbarL_rotVF, hYd, h6, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, h7, one_smul,
        add_sub_cancel]
    have h4 : (dbarL (𝔡.j 0) (ξ₁ + (1 / 2 : ℝ) • rotVF (𝔡.j 0) Y)).val =
        fun x => (1 / 2 : ℝ) • ((𝔡.j 0).J x).comp (K.val x) := by
      rw [h5]
      funext x
      ext1 v
      rw [Omega01.smul_apply]
      change _ = (1 / 2 : ℝ) • (𝔡.j 0).J x (K.val x v)
      simp
    rw [h4] at h3
    have key : ∀ k', k' = 𝔡.j 0 → IsDbar k' (ξ₁ + (1 / 2 : ℝ) • rotVF (𝔡.j 0) Y).1
        fun x => (1 / 2 : ℝ) • (k'.J x).comp (K.val x) := by rintro _ rfl; exact h3
    exact key _ 𝔡.j_zero.symm

/-! ## 5. The derivative of the filled section at the centre -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)
  {J : AlmostComplexStructure E Q} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)

/-- The points of `Σ` are not nodal. -/
private lemma stabSet_notMem_nodalPts {z : α.dom.S} (hz : z ∈ D.stabSet) : z ∉ nodalPts α.dom :=
  fun hn => D.stab.toIsPartialStabilization.notMem_special hz (Or.inr hn)

/-- **The values at `Σ` and the deformation.**  For a section `η₀` along the `J`-holomorphic map `u` there are a direction
`e` of the deformation, `η ∈ E_u` and a section `du X` with `η₀ = η + du X` and `D_u(du X) = D₂ f̂(0, 0, 0) e`. -/
theorem exists_split_section (hu : α.IsHolomorphic J) (v₀ : D.centre.sections 0) :
    ∃ (e : D.family.𝔡.E) (w : D.Eu 0),
      scDeriv D.fillDom (fill hβ hU) 0 ((0, (e, 0)) : D.ParSp 0) =
        (linearizedCR J D.L D.centre.smooth).op D.centre 0 (v₀ - D.incE w) := by
  classical
  -- the components along `T u(S)` of the values at `Σ`
  have h1 : ∀ i : Fin D.constr.ns, ∃ y : E2, (D.centre.sec v₀ (D.constr.pt i) : E) -
      (dAt α.u (D.constr.pt i) : E2 →L[ℝ] E) y ∈ D.constr.H i := fun i => by
    have hc := D.T.isCompl_tangent (D.constr_pt_mem i)
    have h2 := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := (D.centre.sec v₀ (D.constr.pt i) : E)))
    obtain ⟨_, ⟨y, rfl⟩, b, hb, hab⟩ := h2
    refine ⟨y, ?_⟩
    rw [← hab]
    have e1 : (dAt α.u (D.constr.pt i) : E2 →L[ℝ] E) y + b - (dAt α.u (D.constr.pt i) : E2 →L[ℝ] E) y = b :=
      add_sub_cancel_left _ _
    exact e1.symm ▸ hb
  choose y hy using h1
  have hinj : Injective D.constr.pt := fun i j hij =>
    D.stabFinset.equivFin.symm.injective (Subtype.ext hij)
  have hfin : (nodalPts α.dom).Finite := α.dom.finite_nodalPts
  obtain ⟨Lf, hLf⟩ := exists_field_values (X := α.dom) hinj hfin
  obtain ⟨e, ξ, hξ, hbar⟩ := exists_field_dbar_eq D.family.𝔡 (Lf y)
  have hZ : (stabSurface α D.stabSet).Z = (range α.dom.marked ∪ D.stabSet) ∪ nodalPts α.dom := by
    rw [MarkedSurface.Z, marks_stabSurface]; rfl
  have hξ1 : ∀ i, ξ.1 (D.constr.pt i) = y i := fun i =>
    (hξ _ (hZ ▸ Or.inl (Or.inr (D.constr_pt_mem i)))).trans ((hLf y).1 i)
  have hξD : ∀ x ∈ nodalPts α.dom, ξ.1 x = 0 := fun x hx =>
    (hξ _ (hZ ▸ Or.inr hx)).trans ((hLf y).2 x hx (by
      rintro ⟨i, rfl⟩; exact D.stabSet_notMem_nodalPts (D.constr_pt_mem i) hx))
  -- the section `du X`
  let ζ : Section E α.dom := fun x => (dAt α.u x : E2 →L[ℝ] E) (ξ.1 x)
  have hζD : ∀ x ∈ nodalPts α.dom, (ζ x : E) = 0 := fun x hx => by
    change (dAt α.u x : E2 →L[ℝ] E) (ξ.1 x) = 0; rw [hξD x hx, map_zero]
  have hm : IsMatchingSection α.dom ζ := fun z w hzw => by
    rw [hζD z ⟨_, hzw, Sym2.mem_mk_left _ _⟩, hζD w ⟨_, hzw, Sym2.mem_mk_right _ _⟩]
  obtain ⟨v₁, hv₁⟩ := D.centre.exists_sec_eq hm
    (secClass_push D.centre.smooth ξ.2 le_rfl (D.centre.nonneg 0) (D.centre.lt 0))
  -- `η₀ - du X ∈ E_u`
  obtain ⟨w, hw⟩ := D.exists_sec_eq (v := v₀ - v₁) ((D.constr_iff _).1 fun i => by
    rw [map_sub, hv₁]
    change (D.centre.sec v₀ (D.constr.pt i) : E) - (dAt α.u (D.constr.pt i) : E2 →L[ℝ] E) (ξ.1 _) ∈ _
    rw [hξ1]; exact hy i)
  refine ⟨e, w, ?_⟩
  rw [hw, sub_sub_cancel]
  refine D.centre.form_injective (JJ := D.JJ J) (funext fun x => ?_)
  refine Eq.trans ?_ (congrFun ((linearizedCR J D.L D.centre.smooth).op_spec D.centre v₁) x).symm
  by_cases hx : x ∈ nodalPts α.dom
  · exact ((D.isForm_formOf J _).node x hx).trans ((linearizedCR J D.L D.centre.smooth).node _ x hx).symm
  refine (D.formOf_scDeriv_fill_deformation hβ hU hu e x hx).trans ?_
  rw [hv₁]
  refine Eq.trans ?_ (crLin_push (J := J) (L := D.L) D.centre.smooth hu ξ.2 hbar (fun v => ?_) hx).symm
  · ext1 v
    change (1 / 2 : ℝ) • J.J (α.u x) ((dAt α.u x : E2 →L[ℝ] E) _) = (dAt α.u x : E2 →L[ℝ] E) ((1 / 2 : ℝ) • α.dom.j.J x _)
    rw [map_smul, dAt_j_of_dbar_eq_zero (hu x)]
  · have h2 : (D.family.𝔡.j 0).J x = α.dom.j.J x := congrArg (fun k => k.J x) D.family.𝔡.j_zero
    have h3 := (KSfield D.family.𝔡.j (D.family.𝔡.smooth 0 D.family.𝔡.zero_mem) e).anti x v
    rw [h2] at h3
    change (1 / 2 : ℝ) • α.dom.j.J x _ = -(α.dom.j.J x ((1 / 2 : ℝ) • α.dom.j.J x _))
    rw [map_smul, ← smul_neg]
    refine congrArg _ ?_
    rw [← map_neg]
    exact congrArg _ h3

/-- **The derivative of the filled section at `(0, 0, 0)` is onto** if the linearized Cauchy–Riemann operator `D_u` is onto, for a
`J`-holomorphic map `u` on a surface of any genus, with or without nodes. -/
theorem surjective_scDeriv_fill (hu : α.IsHolomorphic J)
    (hD : Surjective ((linearizedCR J D.L D.centre.smooth).op D.centre 0)) :
    Surjective (scDeriv D.fillDom (fill hβ hU) 0) := fun θ => by
  obtain ⟨v₀, rfl⟩ := hD θ
  obtain ⟨e, w, h⟩ := D.exists_split_section hβ hU hu v₀
  refine ⟨((0, (e, 0)) : D.ParSp 0) + D.etaInc w, ?_⟩
  rw [map_add, h, D.scDeriv_fill_eta hβ hU]
  exact (map_add _ _ _).symm.trans (congrArg _ (sub_add_cancel _ _))

/-- **`f̂(0, 0, 0) = 0`** for a `J`-holomorphic map `u`. -/
theorem fill_zero_of_isHolomorphic (hu : α.IsHolomorphic J) : fill hβ hU (0 : D.ParSp 0) = 0 := by
  refine D.centre.form_injective (JJ := D.JJ J) (funext fun y => ?_)
  refine Eq.trans ?_ (congrFun (map_zero (D.formOf J)) y).symm
  by_cases hy : y ∈ nodalPts α.dom
  · exact (D.isForm_formOf J _).node y hy
  refine (D.formOf_fill_deformation hβ hU (v := 0) D.zero_mem_fillDom y).trans ?_
  refine (crSection_zero_off hy).trans ?_
  have h : dbarStr J (D.family.𝔡.j 0) α.u y = 0 :=
    (congrArg (fun k => dbarStr (X := α.dom) J k α.u y) D.family.𝔡.j_zero).trans (hu y)
  exact (congrArg (fun T : E2 →L[ℝ] E => T.comp _) h).trans (ContinuousLinearMap.zero_comp _)

end GoodData

/-! ## 6. Surjective fillings -/

section Filling

open Polyfold.CylinderSobolev Polyfold.StrongBundle Polyfold.StrongRetr

/-- A surjective filling is carried by a local strong bundle isomorphism. -/
theorem fillerOnto_iso {X Y X' Y' : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
    [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
    [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
    [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
    [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
    [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
    {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {U : Set X} {U' : Set X'} (L : LocalIso B B' U U')
    {f : X → Y} {f' : X' → Y'} (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hf' : IsSection P' f') {x : X}
    (hx : x ∈ U) (h : T4zmFillerOnto B' f' (L.ϕ x)) : T4zmFillerOnto B f x := by
  obtain ⟨c, hc, hxc, hφ0, hC, h0, g, hfill, hg, hs⟩ := h
  have hU' := L.isOpen_U'
  have hxU' := L.base.mapsTo hx
  have h0' := c.zero_mem_restrictInter_U hU' hxc hφ0 hxU'
  have hsub := c.restrictInter_U_subset hU'
  have hU₀ := (c.restrictInter hU').relOpen
  have hg' : IsScSmooth (c.restrictInter hU').U g := hg.of_subset hU₀.isScDomain hsub
  have hd : scDeriv (c.restrictInter hU').U g 0 = scDeriv c.U g 0 :=
    p1hm_scDeriv hU₀ hsub hg hg' (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0')
  refine ⟨L.transportChart (c.restrictInter hU') (c.restrictInter_source_subset hU'),
    L.isChart_transportChart _ _ (hc.restrictInter hU'),
    ⟨hx, c.mem_restrictInter_source hU' hxc hxU'⟩, hφ0, hC, h0', g,
    g2c_filling_iso L hf hf' hx hxc hφ0 h0 hfill, hg', ?_⟩
  change Surjective (scDeriv (c.restrictInter hU').U g 0)
  rw [hd]
  exact hs

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}

/-- **A filled section with a surjective linearization `Dg(e)`** at a smooth point `e`: in the chart centred at `e` the
filled version is `v ↦ g(v + e)`. -/
theorem fillerOnto_of_filling (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (D : P1BgBase O Φ)
    {g : (parDom V W) 0 → Φ.X 0} (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x) (hg : IsScSmooth D.r.U g)
    {e : (parDom V W) 0} (heO : e ∈ O) (he : e ∈ (parDom V W).smooth)
    (hfix : ∀ y ∈ D.r.U, Φ.P y.1 0 (g y) = g y → D.r y = y)
    (hker : ∃ Ψ : LinearMap.ker (scDeriv D.r.U D.r (ncMap_lift he 1) :
        (parDom V W) 0 →ₗ[ℝ] (parDom V W) 0) ≃L[ℝ]
        LinearMap.ker ((Φ.P e.1 0 : Φ.X 0 →L[ℝ] Φ.X 0) : Φ.X 0 →ₗ[ℝ] Φ.X 0),
      ∀ v, (Ψ v : Φ.X 0) = scDeriv D.r.U (fun y => g y - Φ.P y.1 0 (g y)) (ncMap_lift he 1)
        (v : (parDom V W) 0))
    (hs : Surjective (scDeriv D.r.U g (ncMap_lift he 1))) :
    T4zmFillerOnto (p1bgBundle hO o₀ D) (p1bgSec hgK) (ULift.up ⟨e, heO⟩) := by
  have hfv := isFilledVersion_translate hO o₀ D hgK hg heO he hfix hker
  have hU : IsOpen D.r.U := D.isOpen
  have hUeq := p1bg_Ue_eq D hO o₀ he
  have heU : e ∈ D.r.U := p1bg_mem_O_U D heO
  have hx : (0 : (parDom V W) 1) ∈ (parDom V W).lvlSet ((fun v => v + e) ⁻¹' D.r.U) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; change (0 : (parDom V W) 0) + e ∈ D.r.U; rwa [zero_add]
  have e2 := p1b4_scDeriv_transl hU hU subset_rfl he hg.isSc1 (p1b4_isScSmooth_transl hU he hg).isSc1 hx
  rw [zero_add] at e2
  have e3 : scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e)) 0 = scDeriv D.r.U g (ncMap_lift he 1) := by
    rw [hUeq]; exact e2
  refine ⟨p1bgCe D hO o₀ he, (isChart_p1bgChart hO o₀ D).recentre _ _ _ he,
    MChart.mem_recentre_source (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he (mem_univ _) rfl,
    MChart.recentre_apply_self (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he rfl,
    p1bg_CC_eq D hO o₀ he,
    p1bg_zero_mem_Ue hO o₀ he heO, fun v : (parDom V W) 0 => g (v + e),
    hfv.isFilling2021 (p1bg_zero_mem_O hO o₀ he heO), hfv.isScSmooth, ?_⟩
  change Surjective (scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e)) 0)
  rw [e3]
  exact hs

/-- The restriction to an open subset of the base `O' = O ∩ G`. -/
theorem fillerOnto_of_subset {O' : Set ((parDom V W) 0)}
    (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (D : P1BgBase O Φ)
    (hO' : IsScRetract (parDom V W) (univ ×ˢ univ) O') (o₀' : O') (D' : P1BgBase O' Φ)
    {G : Set ((parDom V W) 0)} (hG : IsOpen G) (hE : O' = O ∩ G) {g : (parDom V W) 0 → Φ.X 0}
    (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x) (hgK' : ∀ x ∈ O', Φ.P x.1 0 (g x) = g x)
    {e : (parDom V W) 0} (heO : e ∈ O) (heO' : e ∈ O')
    (h : T4zmFillerOnto (p1bgBundle hO o₀ D) (p1bgSec hgK) (ULift.up ⟨e, heO⟩)) :
    T4zmFillerOnto (p1bgBundle hO' o₀' D') (p1bgSec hgK') (ULift.up ⟨e, heO'⟩) := by
  have hs : O' ⊆ O := by rw [hE]; exact inter_subset_left
  obtain ⟨L, hLϕ, hLΦ⟩ := exists_localIso_of_subset hO o₀ D hO' o₀' D' hG hE hs
  have hcomm : ∀ x ∈ (univ : Set (ULift.{1} O')), L.Φ (p1bgSec hgK' x) = p1bgSec hgK (L.ϕ x) := fun x _ => by
    refine ULift.ext _ _ (Subtype.ext ((hLΦ _).trans ?_))
    rw [hLϕ]; rfl
  refine fillerOnto_iso L (g2c_eqOn_of_comm L (fun _ => rfl) hcomm) (fun _ => rfl) (mem_univ _) ?_
  have hx : L.ϕ (ULift.up ⟨e, heO'⟩) = (ULift.up ⟨e, heO⟩ : ULift.{1} O) := by rw [hLϕ]; rfl
  rw [hx]; exact h

end Filling

namespace GoodData.UniformizingDomain

variable [T2Space Q] {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}
  {J : AlmostComplexStructure E Q} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT) (hU : D.IsShort J)

/-- **The Cauchy–Riemann section on a good family** at a smooth point `e` at which `D f̂(e)` is onto: the filled section is a
filling with a surjective linearization.  The surface at `e` may have nodes. -/
theorem fillerOnto {e : D.ParSp 0} (heV : e ∈ V.dom) (he : e ∈ D.ParSp.smooth)
    (hs : Surjective (scDeriv D.fillDom (fill hβ hU) (ncMap_lift he 1))) :
    T4zmFillerOnto (V.bundleData J).B (fun q => (V.bundleData J).lift q (V.crVal hU q))
      (ULift.up ⟨e, heV⟩ : V.Space) := by
  rw [lift_crVal]
  have hb : D.ParSp.toBase 1 (ncMap_lift he 1) = e := ncMap_toBase_lift he 1
  have heU : e ∈ D.fillOpen J o hβ := p1bg_mem_O_U (D.fillBase J o hβ) heV.1
  have hker := exists_fillComplement_equiv (J := J) o hβ hU (q := ncMap_lift he 1) (by rw [hb]; exact heU)
  rw [hb] at hker
  have hg : IsScSmooth (D.fillOpen J o hβ) (fill hβ hU) :=
    (isScSmooth_fill hβ hU).of_subset (D.fillBase J o hβ).r.isScDomain (fillOpen_subset o hβ)
  have hd : scDeriv (D.fillOpen J o hβ) (fill hβ hU) (ncMap_lift he 1) =
      scDeriv D.fillDom (fill hβ hU) (ncMap_lift he 1) :=
    p1hm_scDeriv (fillOpen_relOpen o hβ) (fillOpen_subset o hβ) (isScSmooth_fill hβ hU) hg
      (by rw [ScBanach.mem_lvlSet, hb]; exact heU)
  exact fillerOnto_of_subset isScRetract_params ⟨e, heV.1⟩ (D.fillBase J o hβ) V.isScRetract
    ⟨0, V.zero_mem_dom⟩ (V.bundleBase J) V.isOpen rfl (fun _ hx => hatFam_fill hU hx) _ heV.1 heV
    (fillerOnto_of_filling isScRetract_params ⟨e, heV.1⟩ (D.fillBase J o hβ)
      (fun _ hx => hatFam_fill hU hx) hg heV.1 he
      (fun y hy hP => p1bg_r_eq_self _ (mem_params_of_fixed hU (fillOpen_subset o hβ hy) hP)) hker (hd ▸ hs))

end GoodData.UniformizingDomain

/-! ## 7. The section of the model at the centre of a family -/

section Model

open Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.GCT Polyfold.GCT.VectorBundle
open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction TopologicalSpace
open GoodData GoodData.UniformizingDomain

variable [T2Space Q] {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) (i : TypeIndex h0 h1 g c hm A)

/-- A zero of `f̂` is a zero of the section of the model. -/
theorem isZeroAt_typeModelObj {q : (A i.1).V.Space} (hq : fill (A i.1).hβ (A i.1).short q.down.1 = 0) :
    IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs)
      (typeModelObj h0 h1 g c hm A hcov hs i q) := by
  refine ((typeModelChart h0 h1 g c hm A hcov hs i).isZeroAt_iff
    (isSection_modelSection _ _ _) (mem_source_typeModelChart h0 h1 g c hm A hcov hs i q)).2 ?_
  rw [typeModelChart_apply, principal_typeModelChart h0 h1 g c hm A hcov hs i q.down.2]
  exact hq

set_option maxHeartbeats 800000 in -- the model is unfolded several times
/-- **At a smooth point `e` of the family `i` with `f̂(e) = 0` and `D f̂(e)` onto the linearization of the section of the
model is onto.** -/
theorem isLinSurjAt_typeModelObj
    (hF : (typeModel h0 h1 g c hm A hcov hs).B.IsScSmoothSection (typeDbar h0 h1 g c hm A hcov hs))
    {e : (A i.1).D.ParSp 0} (heV : e ∈ (A i.1).V.dom) (he : e ∈ (A i.1).D.ParSp.smooth)
    (hz : fill (A i.1).hβ (A i.1).short e = 0)
    (hD : Surjective (scDeriv (A i.1).D.fillDom (fill (A i.1).hβ (A i.1).short) (ncMap_lift he 1))) :
    (typeModel h0 h1 g c hm A hcov hs).B.IsLinSurjAt (typeDbar h0 h1 g c hm A hcov hs)
      (typeModelObj h0 h1 g c hm A hcov hs i (ULift.up ⟨e, heV⟩)) := by
  have e2 := g2cPiece_eq (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs) (typeSec hm A) 2 (δ 0) (ULift.up i)
  refine t4zm_isLinSurjAt_of_fillerOnto hF
    (isZeroAt_typeModelObj h0 h1 g c hm A hcov hs i (q := ULift.up ⟨e, heV⟩) hz) ?_
  have e1 := g2cDbar_eq_pieces (Fb := typeBundleUniformizers h0 h1 g c hm A hcov hs)
    (h339 := type_proposition_3_39 h0 h1 g c hm A hcov hs) (ιV := typeRep h0 h1 g c hm A hcov hs)
    (hd := typeRep_dbarInDom h0 h1 g c hm A hcov hs) (c := typeCover h0 h1 g c hm A hcov hs)
  have h3 := t4zm_fillerOnto_sigmaSection (i := ULift.up i)
    (B := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.B)
    (g2cPiece (typeBundleUniformizers h0 h1 g c hm A hcov hs) (type_proposition_3_39 h0 h1 g c hm A hcov hs)
      (typeRep h0 h1 g c hm A hcov hs) (typeRep_dbarInDom h0 h1 g c hm A hcov hs) (typeCover h0 h1 g c hm A hcov hs))
    (x := ULift.up ⟨e, heV⟩) ((congrArg (fun f => T4zmFillerOnto ((typeCover h0 h1 g c hm A hcov hs).Ψ (ULift.up i)).1.B f
      (ULift.up ⟨e, heV⟩)) e2).mpr ((A i.1).V.fillerOnto (A i.1).short heV he hD))
  exact (congrArg (fun f => T4zmFillerOnto (typeModel h0 h1 g c hm A hcov hs).B f
    (typeModelObj h0 h1 g c hm A hcov hs i (ULift.up ⟨e, heV⟩))) e1).mpr h3

/-- **The centre of a family.**  Let the map `u` at the centre of the family `i` be `J`-holomorphic and `D_u` be onto.  Then the
centre is a zero of the section `∂̄_J` of the model and the linearization of this section there is onto.  The surface at the centre may
have nodes. -/
theorem isLinSurjAt_typeModelObj_centre
    (hF : (typeModel h0 h1 g c hm A hcov hs).B.IsScSmoothSection (typeDbar h0 h1 g c hm A hcov hs))
    (hu : (A i.1).α.IsHolomorphic J)
    (hD : Surjective ((linearizedCR J (A i.1).D.L (A i.1).D.centre.smooth).op (A i.1).D.centre 0)) :
    IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs)
        (typeModelObj h0 h1 g c hm A hcov hs i (centrePt (A i.1).V)) ∧
      (typeModel h0 h1 g c hm A hcov hs).B.IsLinSurjAt (typeDbar h0 h1 g c hm A hcov hs)
        (typeModelObj h0 h1 g c hm A hcov hs i (centrePt (A i.1).V)) := by
  have hz := (A i.1).D.fill_zero_of_isHolomorphic (A i.1).hβ (A i.1).short hu
  have hl : ncMap_lift ((A i.1).D.ParSp.smooth.zero_mem) 1 = 0 := lift_zero 1
  refine ⟨isZeroAt_typeModelObj h0 h1 g c hm A hcov hs i hz,
    isLinSurjAt_typeModelObj h0 h1 g c hm A hcov hs i hF (A i.1).V.zero_mem_dom (A i.1).D.ParSp.smooth.zero_mem hz ?_⟩
  rw [hl]
  exact (A i.1).D.surjective_scDeriv_fill (A i.1).hβ (A i.1).short hu hD

/-- **The linearization at the centre in a chart**: `f'(x) : T_zO → K_z` is onto for every strong bundle chart at the centre. -/
theorem surjective_linZero_centre
    (hf : (typeModel h0 h1 g c hm A hcov hs).B.IsScFredholmSection (typeDbar h0 h1 g c hm A hcov hs))
    (hu : (A i.1).α.IsHolomorphic J)
    (hD : Surjective ((linearizedCR J (A i.1).D.L (A i.1).D.centre.smooth).op (A i.1).D.centre 0))
    (p : ChartPoint (typeModel h0 h1 g c hm A hcov hs).B
      (typeModelObj h0 h1 g c hm A hcov hs i (centrePt (A i.1).V)))
    (hx : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs)
      (typeModelObj h0 h1 g c hm A hcov hs i (centrePt (A i.1).V))) :
    Surjective (p.linZero hf hx) :=
  p.linZero_surjective hf hx
    (isLinSurjAt_typeModelObj_centre h0 h1 g c hm A hcov hs i hf.isScSmooth hu hD).2

end Model

end GWMemoir.General

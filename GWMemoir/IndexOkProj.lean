import GWMemoir.VarCoeffCRFredholm
import GWMemoir.NcGenFibre
import GWMemoir.LevelRegularityDense

/-!
# Cauchy–Riemann operators on a holomorphic quotient of the trivial bundle over the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101, the
index `n(2 − 2g) + 2c₁(u*TQ)` of the linearized Cauchy–Riemann operator) and Proposition 4.23 (1),
(3) (p. 118), on `sphere3` at a constant map, for line bundles which are not trivial.

The library's Fredholm theory on `sphere3` is that of the trivial bundle `S² × E`: the operator
`D₀ = ∂̄_{J₀}` (`crSc`) from `H^{3,δ₀}_c(S², E)` to the fibre `H^{2,δ₀}` is sc-Fredholm of index
`dim E`, onto on every level.  A non-trivial bundle is reached here as a quotient of it.

## The data

`IsHoloProj J₀ P`: a smooth field `P : S² → End E` of projections (`P² = P`), complex linear
(`J₀ P = P J₀`), whose image is a **holomorphic subbundle** `L = im P` of `S² × E`:
`P Z_P = Z_P`, where `Z_P(y) e = ½ (dP(·) e + J₀ dP(j ·) e)` is the anti-linear part of `dP`
(`zConj`).  The complement `L^⊥ = ker P` is then a model of the quotient bundle `E/L`, and

  `D_Q ξ = (1 − P) ∂̄_{J₀} ξ`,  `ξ` a section of `ker P`,

is a real Cauchy–Riemann operator on it (the induced holomorphic structure of `E/L`).

## The argument

The product rule for sections of class `C¹` (`iok_projF_mul`):
`∂̄(Pξ) = P ∂̄ξ + Z_P ξ`.  So

* `(1 − P) ∂̄(Pξ) = 0` for every section `ξ` (`iok_key_sub`): the holomorphic subbundle is
  preserved by `D₀`.  Since `D₀` is onto, `D_Q` is onto on every level: a preimage `x` of `η`
  under `D₀` gives the preimage `(1 − P)x` under `D_Q`;
* on sections of `ker P`, `P ∂̄ξ = −Z_P ξ` (`iok_key_ker`), a term of order zero.  So `D₀ ξ =
  D_Q ξ + K ξ` with `K` an sc⁺-operator, and the regularity of `D₀` (sc-Fredholm) gives that of
  `D_Q` by the bootstrap of the book, 2021 p. 9.

## Main results

* `iokSec`, `iokFib`: the sections of `ker P` and the `(0,1)`-forms with values in `ker P`, as
  sc-subspaces of `secSc` and `fibSc` (`iok_isScSubspace_sec`, `iok_isScSubspace_fib`);
* `iokOp`: the sc-operator `D_Q`;
* **`iokOp_surjective`**: `D_Q` is onto on every level;
* **`iokOp_isRegularizing`**;
* **`iokOp_isScFredholm`**: if the kernel of `D_Q` on level `0` is finite-dimensional, `D_Q` is
  sc-Fredholm of index `dim ker D_Q`, and every level map is Fredholm of this index.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The product rule for sections of class `C¹` -/

section Leibniz

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C)

include hC in
/-- **The product rule** `d(Cξ) = (dC) ξ + C dξ` at a point where `ξ` is differentiable. -/
theorem iok_dForm_mul {ξ : sphere3.S → E} {y : sphere3.S}
    (hξ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ y) :
    dForm (X := sphere3) (fun y => C y (ξ y)) y =
      dCflip C y (ξ y) + (C y).comp (dForm (X := sphere3) ξ y) := by
  have hCd := contDiff_comp_discPt' hC y 1
  have hdisc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (sphere3.discPt y 1) (0, 1 / 2) :=
    ((contMDiff_discPt sphere3_chartsOnto y 1) (0, 1 / 2)).mdifferentiableAt (by simp)
  have hξ' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ (sphere3.discPt y 1 (0, 1 / 2)) := by
    rw [discPt_center]; exact hξ
  have hd3 : DifferentiableAt ℝ (fun p => ξ (sphere3.discPt y 1 p)) (0, 1 / 2) :=
    mdifferentiableAt_iff_differentiableAt.1 (hξ'.comp _ hdisc)
  have hCD : DifferentiableAt ℝ (fun p => C (sphere3.discPt y 1 p)) (0, 1 / 2) :=
    hCd.differentiable (by simp) _
  have hd1 : DifferentiableAt ℝ (fun p => C (sphere3.discPt y 1 p) (ξ (sphere3.discPt y 1 p)))
      (0, 1 / 2) := hCD.clm_apply hd3
  have hd2 : DifferentiableAt ℝ (fun p => C (sphere3.discPt y 1 p) (ξ y)) (0, 1 / 2) :=
    (hCd.clm_apply contDiff_const).differentiable (by simp) _
  obtain ⟨-, h1⟩ := mfderiv_of_disc (f := fun y => C y (ξ y)) sphere3_chartsOnto one_ne_zero hd1
  obtain ⟨-, h2⟩ := mfderiv_of_disc (f := fun y' => C y' (ξ y)) sphere3_chartsOnto one_ne_zero hd2
  obtain ⟨-, h3⟩ := mfderiv_of_disc (f := ξ) sphere3_chartsOnto one_ne_zero hd3
  have f1 := (hCD.hasFDerivAt.clm_apply hd3.hasFDerivAt).fderiv
  have f2 := (hCD.hasFDerivAt.clm_apply (hasFDerivAt_const (ξ y) ((0 : ℝ), (1 / 2 : ℝ)))).fderiv
  refine E2_ext fun d => ?_
  have e1 := h1 d
  have e2 := h2 d
  have e3 := h3 d
  have htc : tangentCoordChange 𝓘(ℝ, E2) (y : sphere3.S) y y (EuclideanSpace.single d 1) =
      EuclideanSpace.single d 1 := tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y)
  rw [discPt_center, inv_one, one_smul] at e1 e2 e3
  erw [htc] at e1 e2 e3
  rw [f1, discPt_center] at e1
  rw [f2, discPt_center] at e2
  have e4 := mfderiv_apply_const hC y (ξ y) (EuclideanSpace.single d 1)
  have hmid : ((C y).comp (fderiv ℝ (fun p => ξ (sphere3.discPt y 1 p)) (0, 1 / 2)) +
      (fderiv ℝ (fun p => C (sphere3.discPt y 1 p)) (0, 1 / 2)).flip (ξ y)) (dir2 d) =
      ((C y).comp (0 : ℝ × ℝ →L[ℝ] E) +
        (fderiv ℝ (fun p => C (sphere3.discPt y 1 p)) (0, 1 / 2)).flip (ξ y)) (dir2 d) +
        C y (fderiv ℝ (fun p => ξ (sphere3.discPt y 1 p)) (0, 1 / 2) (dir2 d)) := by
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add]
    abel
  exact e1.trans (hmid.trans (congrArg₂ (· + ·) (e2.symm.trans e4) (congrArg (C y) e3.symm)))

variable {J₀ : E →L[ℝ] E}

include hC in
/-- **The product rule for `∂̄`**: if `J₀ C = C J₀` and `ξ` is differentiable at `y`, then
`∂̄(Cξ)(y) = C ∂̄ξ(y) + Z_C ξ(y)`. -/
theorem iok_projF_mul (hJ : ∀ y, J₀.comp (C y) = (C y).comp J₀) {ξ : sphere3.S → E}
    {y : sphere3.S} (hξ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ y) :
    projF J₀ (dForm (X := sphere3) fun y => C y (ξ y)) y =
      (C y).comp (projF J₀ (dForm (X := sphere3) ξ) y) + zConj J₀ C y (ξ y) := by
  have h := iok_dForm_mul hC hξ
  have hJv := fun w => congrArg (fun T => T w) (hJ y)
  simp only [ContinuousLinearMap.comp_apply] at hJv
  have hL : ∀ om : Form E sphere3, projF J₀ om y =
      (1 / 2 : ℝ) • (om y + J₀.comp ((om y).comp (sphere3.j.J y))) := fun _ => rfl
  rw [hL, hL, h]
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul,
    zConj_apply, dCflip, ContinuousLinearMap.flip_apply, hJv]
  module

end Leibniz

/-! ## 2. Representatives -/

section Reps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **An element of `H^{3,δ₀}_c(S², E)` represents a continuous section, differentiable at every
point** (`H³ ⊂ C¹` in the disc charts). -/
theorem iok_exists_rep {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    ∃ η : Section E sphere3, IsContSection (fun _ => q) η ∧ IsRep η v ∧
      MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E) η := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  refine ⟨η, hc, hr, fun y => ?_⟩
  have hu : ∀ x, (fun _ : sphere3.S => q) x = q := fun _ => rfl
  have hηc := continuous_of_isContSection hu hc
  have hnn := isEmpty_neck_of_nodes_empty (rfl : sphere3.nodes = ∅) A
  rcases A.cover y with ⟨i, p₀, hp₀, rfl⟩ | ⟨j, -⟩
  swap
  · exact (hnn.false j).elim
  have hp₀D : p₀ ∈ discD := mem_discD_of_core hp₀
  have D := fun k => (exists_discC1 sphere3_chartsOnto hu hηc hr i k).some
  exact (formDiscRep_dForm sphere3_chartsOnto hu D hp₀D).1

/-- A continuous section represented by `0` is `0`. -/
lemma iok_eq_zero_of_isRep {η : Section E sphere3} (hc : IsContSection (fun _ => q) η)
    (hr : IsRep η (0 : (blocks A δ h0 hmono) 0)) : η = 0 :=
  eq_of_isRep rfl (fun _ => rfl) hc isContSection_zero hr isRep_zero

/-- **A form `C ∂̄η` represented by `0` vanishes at every point**, for `η` represented in
`H^{3,δ₀}_c(S², E)` and `C` smooth (its disc representatives are continuous). -/
theorem iok_form_eq_zero {C : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C) (J₀ : E →L[ℝ] E)
    {η : Section E sphere3} {v : (blocks A δ h0 hmono) 0} (hc : IsContSection (fun _ => q) η)
    (hr : IsRep η v)
    (h : IsFormRep (A := A) (fun y => (C y).comp (projF J₀ (dForm η) y))
      (0 : (fibreBlocks A δ h0 hmono) 0)) (y : sphere3.S) :
    (C y).comp (projF J₀ (dForm η) y) = 0 := by
  have hu : ∀ x, (fun _ : sphere3.S => q) x = q := fun _ => rfl
  have hηc := continuous_of_isContSection hu hc
  have hnn := isEmpty_neck_of_nodes_empty (rfl : sphere3.nodes = ∅) A
  rcases A.cover y with ⟨i, p₀, hp₀, rfl⟩ | ⟨j, -⟩
  swap
  · exact (hnn.false j).elim
  have hp₀D : p₀ ∈ discD := mem_discD_of_core hp₀
  have D := fun k => (exists_discC1 sphere3_chartsOnto hu hηc hr i k).some
  have hp2 : 1 / 4 ≤ p₀.2 ∧ p₀.2 ≤ 3 / 4 := by
    constructor <;> nlinarith [sq_nonneg p₀.1, sq_nonneg (p₀.2 - 1 / 4),
      sq_nonneg (p₀.2 - 3 / 4)]
  have hzero : formAt (fun _ : sphere3.S => q) (A.center i)
      (fun y => (C y).comp (projF J₀ (dForm η) y))
      (sphere3.discPt (A.center i) (A.ε i) p₀) = 0 := by
    refine E2_ext fun d => ?_
    refine (Module.finBasis ℝ E).ext_elem fun k => ?_
    have hae : formDiscRep A i d k (fun y => (C y).comp (projF J₀ (dForm η) y)) =ᵐ[cyl] 0 :=
      (h.1 i d k).symm.trans (val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0))
    have he : formDiscRep A i d k (fun y => (C y).comp (projF J₀ (dForm η) y)) = fun x =>
        ∑ l, mulCoef A C i k l x * formDiscRep A i d l (projF J₀ (dForm η)) x :=
      funext fun x => (ncGen_mulF_pt (A := A) _ i d k x).symm
    have hcont : ContinuousAt
        (formDiscRep A i d k (fun y => (C y).comp (projF J₀ (dForm η) y))) p₀ := by
      rw [he]
      exact tendsto_finsetSum _ fun l _ =>
        (contDiff_mulCoef A hC i k l).continuous.continuousAt.mul
          (continuousAt_formDiscRep_projF sphere3_chartsOnto hu D hηc J₀ hp₀D d l)
    have := eq_zero_of_ae_of_continuousAt (by linarith) (by linarith) hcont hae
    rw [formDiscRep, discCut_eq_one hp₀, one_mul] at this
    simpa using this
  refine eq_zero_of_formAt (u := fun _ : sphere3.S => q)
    (discPt_mem_source sphere3_chartsOnto _ _ _) ?_ hzero
  exact mem_extChartAt_source (I := 𝓘(ℝ, E)) q

end Reps

/-! ## 3. Holomorphic subbundles -/

section Holo

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A holomorphic subbundle of `S² × E`, given by its projection**: `P : S² → End E` is smooth,
`P² = P`, `J₀ P = P J₀`, and `P Z_P = Z_P` for the anti-linear part `Z_P` of `dP` (`zConj`).
For `P(y)` the orthogonal projection onto a complex line `L_y`, the last condition says that `L`
is spanned near each point by a holomorphic section (`GWMemoir.IndexOkLine`). -/
structure IsHoloProj (J₀ : E →L[ℝ] E) (P : sphere3.S → E →L[ℝ] E) : Prop where
  smooth : IsSmoothMat P
  idem : ∀ y, (P y).comp (P y) = P y
  comm : ∀ y, J₀.comp (P y) = (P y).comp J₀
  holo : ∀ y e w, P y (zConj J₀ P y e w) = zConj J₀ P y e w

variable {J₀ : E →L[ℝ] E} {P : sphere3.S → E →L[ℝ] E}

lemma IsHoloProj.idem_apply (hP : IsHoloProj J₀ P) (y : sphere3.S) (e : E) :
    P y (P y e) = P y e :=
  congrArg (fun T : E →L[ℝ] E => T e) (hP.idem y)

lemma IsHoloProj.comm_apply (hP : IsHoloProj J₀ P) (y : sphere3.S) (e : E) :
    J₀ (P y e) = P y (J₀ e) :=
  congrArg (fun T : E →L[ℝ] E => T e) (hP.comm y)

/-- `P ∂̄(Pξ) = ∂̄(Pξ)`: the subbundle `im P` is preserved by `∂̄`. -/
theorem IsHoloProj.projF_mul (hP : IsHoloProj J₀ P) {ξ : sphere3.S → E}
    (hξ : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ) (y : sphere3.S) :
    (P y).comp (projF J₀ (dForm (X := sphere3) fun y => P y (ξ y)) y) =
      projF J₀ (dForm (X := sphere3) fun y => P y (ξ y)) y := by
  rw [iok_projF_mul hP.smooth hP.comm (hξ y)]
  ext w
  simp only [ContinuousLinearMap.comp_apply, add_apply, map_add, hP.idem_apply, hP.holo]

/-- `Pξ = 0` gives `P ∂̄ξ = −Z_P ξ`. -/
theorem IsHoloProj.projF_ker (hP : IsHoloProj J₀ P) {ξ : sphere3.S → E}
    (hξ : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ) (h0 : ∀ y, P y (ξ y) = 0) (y : sphere3.S) :
    (P y).comp (projF J₀ (dForm (X := sphere3) ξ) y) = -zConj J₀ P y (ξ y) := by
  have h := iok_projF_mul hP.smooth hP.comm (hξ y)
  have e : (fun y => P y (ξ y)) = fun _ => (0 : E) := funext h0
  rw [e, dForm_const, projF_zero] at h
  rw [eq_neg_iff_add_eq_zero, ← h]
  rfl

end Holo

/-! ## 4. Multiplication by `P` on the blocks -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {P : sphere3.S → E →L[ℝ] E} (hP : IsHoloProj (J.J q) P)

include hP in
/-- `M_P M_P = M_P` on `H^{3,δ₀}_c(S², E)`. -/
theorem iok_mulSec_idem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    mulSecL A δ h0 hmono hP.smooth 0 (mulSecL A δ h0 hmono hP.smooth 0 v) =
      mulSecL A δ h0 hmono hP.smooth 0 v := by
  obtain ⟨η, -, hr, -⟩ := iok_exists_rep hv
  have h1 := isRep_mulSec A δ h0 hmono hP.smooth (isRep_mulSec A δ h0 hmono hP.smooth hr)
  have h2 := isRep_mulSec A δ h0 hmono hP.smooth hr
  have e : (fun y => P y (P y (η y))) = fun y => P y (η y) :=
    funext fun y => hP.idem_apply y _
  rw [e] at h1
  exact isRep_unique rfl h1 h2

/-- Multiplication by `C` preserves the representatives of the anti-linear forms, when
`J₀ C = C J₀`. -/
lemma iok_mulF_formsSub {C : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C)
    (hJC : ∀ y, (J.J q).comp (C y) = (C y).comp (J.J q)) {w : (fibreBlocks A δ h0 hmono) 0}
    (hw : w ∈ formsSub J A δ h0 hmono) :
    ncGen_mulF δ h0 hmono hC 0 w ∈ formsSub J A δ h0 hmono := by
  obtain ⟨ξ, ha, hr⟩ := hw
  refine ⟨fun y => (C y).comp (ξ y), fun x hx => ?_, ncGen_isFormRep_mulF δ h0 hmono hC hr⟩
  have h' : (J.J q).comp (ξ x) = -((ξ x).comp (sphere3.j.J x)) := ha x hx
  change (J.J q).comp ((C x).comp (ξ x)) = -(((C x).comp (ξ x)).comp (sphere3.j.J x))
  rw [← ContinuousLinearMap.comp_assoc, hJC x, ContinuousLinearMap.comp_assoc, h']
  ext v
  simp

/-- **Multiplication by `C` maps the fibre into itself**, when `J₀ C = C J₀`. -/
theorem iok_mulF_mem {C : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C)
    (hJC : ∀ y, (J.J q).comp (C y) = (C y).comp (J.J q)) {w : (fibreBlocks A δ h0 hmono) 0}
    (hw : w ∈ fibreSpace J A δ h0 hmono) :
    ncGen_mulF δ h0 hmono hC 0 w ∈ fibreSpace J A δ h0 hmono := by
  have hw' : w ∈ closure (formsSub J A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hw
  have := map_mem_closure (ncGen_mulF δ h0 hmono hC 0).continuous hw'
    (fun _ hx => iok_mulF_formsSub J δ h0 hmono hC hJC hx)
  change _ ∈ (((formsSub J A δ h0 hmono).topologicalClosure :
    Submodule ℝ ((fibreBlocks A δ h0 hmono) 0)) : Set ((fibreBlocks A δ h0 hmono) 0))
  rw [Submodule.topologicalClosure_coe]; exact this

include hP in
/-- `M_P M_P = M_P` on the fibre. -/
theorem iok_mulF_idem {w : (fibreBlocks A δ h0 hmono) 0} (hw : w ∈ fibreSpace J A δ h0 hmono) :
    ncGen_mulF δ h0 hmono hP.smooth 0 (ncGen_mulF δ h0 hmono hP.smooth 0 w) =
      ncGen_mulF δ h0 hmono hP.smooth 0 w := by
  have hw' : w ∈ closure (formsSub J A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hw
  refine Set.EqOn.closure (f := fun w => ncGen_mulF δ h0 hmono hP.smooth 0
      (ncGen_mulF δ h0 hmono hP.smooth 0 w)) (g := ncGen_mulF δ h0 hmono hP.smooth 0)
    (fun x hx => ?_) ((ncGen_mulF δ h0 hmono hP.smooth 0).continuous.comp
      (ncGen_mulF δ h0 hmono hP.smooth 0).continuous)
    (ncGen_mulF δ h0 hmono hP.smooth 0).continuous hw'
  obtain ⟨ξ, -, hr⟩ := hx
  have h1 := ncGen_isFormRep_mulF δ h0 hmono hP.smooth
    (ncGen_isFormRep_mulF δ h0 hmono hP.smooth hr)
  have h2 := ncGen_isFormRep_mulF δ h0 hmono hP.smooth hr
  have e : (fun y => (P y).comp ((P y).comp (ξ y))) = fun y => (P y).comp (ξ y) :=
    funext fun y => by rw [← ContinuousLinearMap.comp_assoc, hP.idem]
  rw [e] at h1
  exact h1.unique h2

include hP in
/-- **The subbundle `im P` is preserved by `D₀`**: `D₀(M_P v) = M_P D₀(M_P v)` on
`H^{3,δ₀}_c(S², E)`. -/
theorem iok_key_sub_blocks {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    linOp sphere3_chartsOnto G δ h0 hmono (J.J q) (mulSecL A δ h0 hmono hP.smooth 0 v) =
      ncGen_mulF δ h0 hmono hP.smooth 0
        (linOp sphere3_chartsOnto G δ h0 hmono (J.J q) (mulSecL A δ h0 hmono hP.smooth 0 v)) := by
  obtain ⟨η, hc, hr, hd⟩ := iok_exists_rep hv
  have hc' := isContSection_mul hP.smooth hc
  have hr' := isRep_mulSec A δ h0 hmono hP.smooth hr
  have h1 := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc' hr' (J.J q)
  have h2 := ncGen_isFormRep_mulF δ h0 hmono hP.smooth h1
  rw [show (fun y => (P y).comp (projF (J.J q) (dForm fun y => P y (η y)) y)) =
    projF (J.J q) (dForm fun y => P y (η y)) from funext (hP.projF_mul hd)] at h2
  exact h1.unique h2

/-- The zeroth-order term `−Z_P`. -/
def iokZ (J₀ : E →L[ℝ] E) (P : sphere3.S → E →L[ℝ] E) : sphere3.S → E →L[ℝ] E2 →L[ℝ] E :=
  -zConj J₀ P

include hP in
lemma iok_isDiscSmooth_Z : IsDiscSmooth (iokZ (J.J q) P) :=
  isDiscSmooth_neg (isDiscSmooth_zConj (J.J q) hP.smooth)

include hP in
lemma iok_isAntiZ_Z : IsAntiZ (J.J q) (iokZ (J.J q) P) :=
  isAntiZ_neg (isAntiZ_zConj (J.J q) hP.smooth (acs_sq J q))

include hP in
/-- **On sections of `ker P` the component `P D₀` has order zero**: `M_P D₀ v = K_{−Z_P} v` for
`M_P v = 0`. -/
theorem iok_key_ker_blocks {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (h : mulSecL A δ h0 hmono hP.smooth 0 v = 0) :
    ncGen_mulF δ h0 hmono hP.smooth 0 (linOp sphere3_chartsOnto G δ h0 hmono (J.J q) v) =
      zerOpB A δ h0 hmono (iok_isDiscSmooth_Z J hP) v := by
  obtain ⟨η, hc, hr, hd⟩ := iok_exists_rep hv
  have hr' := isRep_mulSec A δ h0 hmono hP.smooth hr
  rw [h] at hr'
  have hz := iok_eq_zero_of_isRep (isContSection_mul hP.smooth hc) hr'
  have hz' : ∀ y, P y (η y) = 0 := fun y => congrFun hz y
  have h1 := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hr (J.J q)
  have h2 := ncGen_isFormRep_mulF δ h0 hmono hP.smooth h1
  have e : (fun y => (P y).comp (projF (J.J q) (dForm η) y)) = zerForm (iokZ (J.J q) P) η := by
    funext y
    rw [hP.projF_ker hd hz' y]
    rfl
  rw [e] at h2
  exact h2.unique (isFormRep_zerOp A δ h0 hmono (iok_isDiscSmooth_Z J hP) hr)

end Blocks

/-! ## 5. The sc-spaces of sections and of forms with values in `ker P` -/

/-- The whole space is an sc-subspace. -/
lemma iok_isScSubspace_top (F : ScBanach) : F.IsScSubspace ⊤ := by
  refine ⟨by simp, fun m x _ => ?_⟩
  have : (F.levelSub ⊤ m : Set (F m)) = univ := by
    ext y; simp [ScBanach.mem_levelSub]
  rw [this, univ_inter]
  exact F.dense_smooth m x

section Sc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {P : sphere3.S → E →L[ℝ] E} (hP : IsHoloProj (J.J q) P)

/-- `M_P` on level `m` of the fibre. -/
def iokMulF (m : ℕ) : (fibSc J A δ h0 hmono) m →L[ℝ] (fibSc J A δ h0 hmono) m :=
  ((ncGen_mulF δ h0 hmono hP.smooth m).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase m (ncGen_mulF δ h0 hmono hP.smooth m x.1) ∈
        fibreSpace J A δ h0 hmono
      rw [ncGen_toBase_mulF]
      exact iok_mulF_mem J δ h0 hmono hP.smooth hP.comm x.2

lemma iokMulF_val (m : ℕ) (x : (fibSc J A δ h0 hmono) m) :
    (iokMulF J A δ h0 hmono hP m x).1 = ncGen_mulF δ h0 hmono hP.smooth m x.1 := rfl

lemma iok_toBase_mulF (m : ℕ) (x : (fibSc J A δ h0 hmono) m) :
    (fibSc J A δ h0 hmono).toBase m (iokMulF J A δ h0 hmono hP m x) =
      iokMulF J A δ h0 hmono hP 0 ((fibSc J A δ h0 hmono).toBase m x) := by
  apply Subtype.ext
  rw [fibSc_coe_toBase, iokMulF_val, ncGen_toBase_mulF, iokMulF_val, fibSc_coe_toBase]

lemma iok_incl_mulF (m : ℕ) (x : (fibSc J A δ h0 hmono) (m + 1)) :
    (fibSc J A δ h0 hmono).incl m (iokMulF J A δ h0 hmono hP (m + 1) x) =
      iokMulF J A δ h0 hmono hP m ((fibSc J A δ h0 hmono).incl m x) := by
  apply (fibSc J A δ h0 hmono).toBase_injective m
  rw [← ScScale.toBase_succ, iok_toBase_mulF, iok_toBase_mulF, ScScale.toBase_succ]

lemma iok_toBase_mulLvl (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    (secSc A δ h0 hmono).toBase m (mulLvl A δ h0 hmono hP.smooth m x) =
      mulLvl A δ h0 hmono hP.smooth 0 ((secSc A δ h0 hmono).toBase m x) := by
  apply Subtype.ext
  rw [secSc_coe_toBase, toBase_mulLvl, mulLvl_val, secSc_coe_toBase]

lemma iok_mulLvl_idem (x : (secSc A δ h0 hmono) 0) :
    mulLvl A δ h0 hmono hP.smooth 0 (mulLvl A δ h0 hmono hP.smooth 0 x) =
      mulLvl A δ h0 hmono hP.smooth 0 x :=
  Subtype.ext (iok_mulSec_idem J δ h0 hmono hP (show x.1 ∈ sectionSpace A δ h0 hmono from x.2))

lemma iokMulF_idem (x : (fibSc J A δ h0 hmono) 0) :
    iokMulF J A δ h0 hmono hP 0 (iokMulF J A δ h0 hmono hP 0 x) = iokMulF J A δ h0 hmono hP 0 x :=
  Subtype.ext (iok_mulF_idem J δ h0 hmono hP (show x.1 ∈ fibreSpace J A δ h0 hmono from x.2))

/-- The sections of `ker P`, level `0`: `M_P ξ = 0`. -/
def iokSec0 : Submodule ℝ ((secSc A δ h0 hmono) 0) :=
  LinearMap.ker (mulLvl A δ h0 hmono hP.smooth 0).toLinearMap

/-- The forms with values in `ker P`, level `0`: `M_P η = 0`. -/
def iokFib0 : Submodule ℝ ((fibSc J A δ h0 hmono) 0) :=
  LinearMap.ker (iokMulF J A δ h0 hmono hP 0).toLinearMap

lemma iok_sub_mem_sec0 (x : (secSc A δ h0 hmono) 0) :
    x - mulLvl A δ h0 hmono hP.smooth 0 x ∈ iokSec0 J A δ h0 hmono hP := by
  change mulLvl A δ h0 hmono hP.smooth 0 (x - mulLvl A δ h0 hmono hP.smooth 0 x) = 0
  rw [map_sub, iok_mulLvl_idem J A δ h0 hmono hP, sub_self]

lemma iok_sub_mem_fib0 (x : (fibSc J A δ h0 hmono) 0) :
    x - iokMulF J A δ h0 hmono hP 0 x ∈ iokFib0 J A δ h0 hmono hP := by
  change iokMulF J A δ h0 hmono hP 0 (x - iokMulF J A δ h0 hmono hP 0 x) = 0
  rw [map_sub, iokMulF_idem, sub_self]

/-- **The sections of `ker P` are an sc-subspace** of `H^{3,δ₀}_c(S², E)`. -/
theorem iok_isScSubspace_sec : (secSc A δ h0 hmono).IsScSubspace (iokSec0 J A δ h0 hmono hP) := by
  refine ncGen_isScSubspace_of (iok_isScSubspace_top _)
    (ContinuousLinearMap.isClosed_ker (mulLvl A δ h0 hmono hP.smooth 0))
    (fun n => ContinuousLinearMap.id ℝ _ - mulLvl A δ h0 hmono hP.smooth n)
    (fun n => ContinuousLinearMap.id ℝ _ - mulLvl A δ h0 hmono hP.smooth n)
    (fun n x => ?_) (fun n x => ?_) (fun x _ => iok_sub_mem_sec0 J A δ h0 hmono hP x)
    (fun _ _ => Submodule.mem_top) (fun x hx => ?_)
  · simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub,
      iok_toBase_mulLvl J A δ h0 hmono hP]
  · simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub,
      iok_toBase_mulLvl J A δ h0 hmono hP]
  · have hx' : mulLvl A δ h0 hmono hP.smooth 0 x = 0 := hx
    simp only [sub_apply, ContinuousLinearMap.id_apply, hx', sub_zero]

/-- **The forms with values in `ker P` are an sc-subspace** of the fibre. -/
theorem iok_isScSubspace_fib : (fibSc J A δ h0 hmono).IsScSubspace (iokFib0 J A δ h0 hmono hP) := by
  refine ncGen_isScSubspace_of (iok_isScSubspace_top _)
    (ContinuousLinearMap.isClosed_ker (iokMulF J A δ h0 hmono hP 0))
    (fun n => ContinuousLinearMap.id ℝ _ - iokMulF J A δ h0 hmono hP n)
    (fun n => ContinuousLinearMap.id ℝ _ - iokMulF J A δ h0 hmono hP n)
    (fun n x => ?_) (fun n x => ?_) (fun x _ => iok_sub_mem_fib0 J A δ h0 hmono hP x)
    (fun _ _ => Submodule.mem_top) (fun x hx => ?_)
  · simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub,
      iok_toBase_mulF J A δ h0 hmono hP]
  · simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub,
      iok_toBase_mulF J A δ h0 hmono hP]
  · have hx' : iokMulF J A δ h0 hmono hP 0 x = 0 := hx
    simp only [sub_apply, ContinuousLinearMap.id_apply, hx', sub_zero]

/-- **The sections of the quotient bundle**: `H^{3,δ₀}_c(S², ker P)`, levels `H^{3+m,δ_m}`. -/
abbrev iokSec : ScBanach := (secSc A δ h0 hmono).ofSubspace (iok_isScSubspace_sec J A δ h0 hmono hP)

/-- **The `(0,1)`-forms with values in the quotient bundle**, levels `H^{2+m,δ_m}`. -/
abbrev iokFib : ScBanach :=
  (fibSc J A δ h0 hmono).ofSubspace (iok_isScSubspace_fib J A δ h0 hmono hP)

/-- The level map of `D_Q = (1 − P) D₀`. -/
def iokOpLvl (m : ℕ) : (iokSec J A δ h0 hmono hP) m →L[ℝ] (iokFib J A δ h0 hmono hP) m :=
  ((ContinuousLinearMap.id ℝ _ - iokMulF J A δ h0 hmono hP m).comp ((crSc J G δ h0 hmono m).comp
    ((secSc A δ h0 hmono).levelSub (iokSec0 J A δ h0 hmono hP) m).subtypeL)).codRestrict _
    fun x => by
      change (fibSc J A δ h0 hmono).toBase m (crSc J G δ h0 hmono m x.1 -
        iokMulF J A δ h0 hmono hP m (crSc J G δ h0 hmono m x.1)) ∈ iokFib0 J A δ h0 hmono hP
      rw [map_sub, iok_toBase_mulF]
      exact iok_sub_mem_fib0 J A δ h0 hmono hP _

lemma iokOpLvl_val (m : ℕ) (x : (iokSec J A δ h0 hmono hP) m) :
    (iokOpLvl J A G δ h0 hmono hP m x).1 = crSc J G δ h0 hmono m x.1 -
      iokMulF J A δ h0 hmono hP m (crSc J G δ h0 hmono m x.1) := rfl

/-- **The Cauchy–Riemann operator of the quotient bundle**, `D_Q ξ = (1 − P) ∂̄_{J₀} ξ`, as an
sc-operator from the sections of `ker P` to the forms with values in `ker P`. -/
def iokOp : ScOperator (iokSec J A δ h0 hmono hP) (iokFib J A δ h0 hmono hP) where
  lvl m := iokOpLvl J A G δ h0 hmono hP m
  incl_comm m x := by
    apply Subtype.ext
    change (fibSc J A δ h0 hmono).incl m (crSc J G δ h0 hmono (m + 1) x.1 -
        iokMulF J A δ h0 hmono hP (m + 1) (crSc J G δ h0 hmono (m + 1) x.1)) =
      crSc J G δ h0 hmono m ((secSc A δ h0 hmono).incl m x.1) -
        iokMulF J A δ h0 hmono hP m (crSc J G δ h0 hmono m ((secSc A δ h0 hmono).incl m x.1))
    rw [map_sub, iok_incl_mulF, (crSc J G δ h0 hmono).incl_comm]

lemma iokOp_val (m : ℕ) (x : (iokSec J A δ h0 hmono hP) m) :
    (iokOp J A G δ h0 hmono hP m x).1 = crSc J G δ h0 hmono m x.1 -
      iokMulF J A δ h0 hmono hP m (crSc J G δ h0 hmono m x.1) := rfl

end Sc

/-! ## 6. `D_Q` is onto, regularizing and sc-Fredholm -/

section Fredholm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {P : sphere3.S → E →L[ℝ] E} (hP : IsHoloProj (J.J q) P)

/-- **`D₀` preserves the sections of `im P`** on level `0` of the sc-structures. -/
theorem iok_key_sub (x : (secSc A δ h0 hmono) 0) :
    crSc J G δ h0 hmono 0 (mulLvl A δ h0 hmono hP.smooth 0 x) =
      iokMulF J A δ h0 hmono hP 0 (crSc J G δ h0 hmono 0 (mulLvl A δ h0 hmono hP.smooth 0 x)) := by
  apply Subtype.ext
  rw [iokMulF_val, crSc_zero, crBase_apply, mulLvl_val]
  exact iok_key_sub_blocks J G δ h0 hmono hP (show x.1 ∈ sectionSpace A δ h0 hmono from x.2)

/-- **On the sections of `ker P`, `P D₀ = K_{−Z_P}`**, an sc⁺-operator. -/
theorem iok_key_ker (x : (secSc A δ h0 hmono) 0) (hx : mulLvl A δ h0 hmono hP.smooth 0 x = 0) :
    iokMulF J A δ h0 hmono hP 0 (crSc J G δ h0 hmono 0 x) =
      (zerSc J A δ h0 hmono (iok_isDiscSmooth_Z J hP) (iok_isAntiZ_Z J hP)).toScOperator 0 x := by
  apply Subtype.ext
  rw [iokMulF_val, crSc_zero, crBase_apply, zerSc_zero_val]
  exact iok_key_ker_blocks J G δ h0 hmono hP (show x.1 ∈ sectionSpace A δ h0 hmono from x.2)
    (congrArg Subtype.val hx)

/-- **`D_Q` is onto on every level** (`0 < δ₀`): `D₀ x = η` gives `D_Q (x − Px) = η`. -/
theorem iokOp_surjective (hδ : 0 < δ 0) (m : ℕ) : Surjective (iokOp J A G δ h0 hmono hP m) := by
  intro w
  obtain ⟨x, hx⟩ := crSc_surjective J G δ h0 hmono hδ m w.1
  have hx' : x - mulLvl A δ h0 hmono hP.smooth m x ∈
      (secSc A δ h0 hmono).levelSub (iokSec0 J A δ h0 hmono hP) m := by
    rw [ScBanach.mem_levelSub, map_sub, iok_toBase_mulLvl J A δ h0 hmono hP]
    exact iok_sub_mem_sec0 J A δ h0 hmono hP _
  refine ⟨⟨_, hx'⟩, Subtype.ext ?_⟩
  change crSc J G δ h0 hmono m (x - mulLvl A δ h0 hmono hP.smooth m x) -
    iokMulF J A δ h0 hmono hP m (crSc J G δ h0 hmono m (x - mulLvl A δ h0 hmono hP.smooth m x)) =
      w.1
  have hw0 : iokMulF J A δ h0 hmono hP m w.1 = 0 := by
    apply (fibSc J A δ h0 hmono).toBase_injective m
    rw [iok_toBase_mulF J A δ h0 hmono hP, map_zero]
    exact w.2
  have hk : crSc J G δ h0 hmono m (mulLvl A δ h0 hmono hP.smooth m x) =
      iokMulF J A δ h0 hmono hP m (crSc J G δ h0 hmono m (mulLvl A δ h0 hmono hP.smooth m x)) := by
    apply (fibSc J A δ h0 hmono).toBase_injective m
    rw [iok_toBase_mulF J A δ h0 hmono hP, ScOperator.toBase_comm,
      iok_toBase_mulLvl J A δ h0 hmono hP]
    exact iok_key_sub J A G δ h0 hmono hP _
  rw [map_sub, map_sub, hx, hw0, ← hk]
  abel

lemma iok_range_toBase_mono (F : ScBanach) {n m : ℕ} (h : n ≤ m) :
    range (F.toBase m) ⊆ range (F.toBase n) := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact (F.range_toBase_succ_le _).trans ih

/-- **`D_Q` is regularizing**: a section of `ker P` of class `(3, δ₀)` whose image is of class
`(2+m, δ_m)` is of class `(3+m, δ_m)` (`0 < δ₀`).  Since `D₀ = D_Q + K` with `K = K_{−Z_P}` of
order zero on these sections, the regularity of `D₀` applies level by level. -/
theorem iokOp_isRegularizing (hδ : 0 < δ 0) : (iokOp J A G δ h0 hmono hP).IsRegularizing := by
  intro m e he
  have hreg := (crSc_isScFredholm_uncond J G δ h0 hmono hδ).isRegularizing
  set K := (zerSc J A δ h0 hmono (iok_isDiscSmooth_Z J hP) (iok_isAntiZ_Z J hP))
  have he0 : mulLvl A δ h0 hmono hP.smooth 0 e.1 = 0 := e.2
  have hsplit : crSc J G δ h0 hmono 0 e.1 =
      (iokOp J A G δ h0 hmono hP 0 e).1 + K.toScOperator 0 e.1 := by
    rw [← iok_key_ker J A G δ h0 hmono hP e.1 he0]
    exact (sub_add_cancel _ _).symm
  obtain ⟨y, hy⟩ := he
  have hDQ : (iokOp J A G δ h0 hmono hP 0 e).1 ∈ range ((fibSc J A δ h0 hmono).toBase m) :=
    ⟨y.1, ((fibSc J A δ h0 hmono).ofSubspaceScale_coe_toBase
      (iok_isScSubspace_fib J A δ h0 hmono hP).isClosed m y).symm.trans (congrArg Subtype.val hy)⟩
  have key : ∀ n, n ≤ m → e.1 ∈ range ((secSc A δ h0 hmono).toBase n) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨e.1, rfl⟩
    | succ n ih =>
      intro hn
      have h1 := ih (Nat.le_of_succ_le hn)
      have hK := K.toScOperator_mem_range_toBase_succ h1
      have hD := iok_range_toBase_mono (fibSc J A δ h0 hmono) hn hDQ
      obtain ⟨a, ha⟩ := hD
      obtain ⟨b, hb⟩ := hK
      exact hreg (n + 1) e.1 ⟨a + b, by rw [map_add, ha, hb, hsplit]⟩
  obtain ⟨x, hx⟩ := key m le_rfl
  have hxm : x ∈ (secSc A δ h0 hmono).levelSub (iokSec0 J A δ h0 hmono hP) m := by
    rw [ScBanach.mem_levelSub, hx]; exact e.2
  exact ⟨⟨x, hxm⟩, Subtype.ext (((secSc A δ h0 hmono).ofSubspaceScale_coe_toBase
    (iok_isScSubspace_sec J A δ h0 hmono hP).isClosed m _).trans hx)⟩

/-- **`D_Q` is sc-Fredholm of index `dim ker D_Q`** (Memoir Proposition 4.23 (1), (3), p. 118,
for this operator; `0 < δ₀`), as soon as its kernel on level `0` is finite-dimensional; every
level map `H^{3+m,δ_m} → H^{2+m,δ_m}` is Fredholm of the same index. -/
theorem iokOp_isScFredholm (hδ : 0 < δ 0)
    [FiniteDimensional ℝ (LinearMap.ker (iokOp J A G δ h0 hmono hP 0).toLinearMap)] :
    IsScFredholm (iokOp J A G δ h0 hmono hP) ∧
      scIndex (iokOp J A G δ h0 hmono hP) =
        Module.finrank ℝ (LinearMap.ker (iokOp J A G δ h0 hmono hP 0).toLinearMap) ∧
      ∀ m, (iokOp J A G δ h0 hmono hP m).IsFredholm ∧
        fredholmIndex (iokOp J A G δ h0 hmono hP m) =
          Module.finrank ℝ (LinearMap.ker (iokOp J A G δ h0 hmono hP 0).toLinearMap) := by
  have htop : (iokOp J A G δ h0 hmono hP 0).range = ⊤ :=
    LinearMap.range_eq_top.2 (iokOp_surjective J A G δ h0 hmono hP hδ 0)
  have hF : (iokOp J A G δ h0 hmono hP 0).IsFredholm :=
    isFredholm_of_banach _ (by assumption) (by rw [htop]; exact isClosed_univ)
      (by rw [htop]; exact Submodule.CoFG.top)
  have hind : scIndex (iokOp J A G δ h0 hmono hP) =
      Module.finrank ℝ (LinearMap.ker (iokOp J A G δ h0 hmono hP 0).toLinearMap) := by
    have hs : LinearMap.range (iokOp J A G δ h0 hmono hP 0).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 (iokOp_surjective J A G δ h0 hmono hP hδ 0)
    unfold scIndex
    rw [hs]
    have : Subsingleton ((iokFib J A δ h0 hmono hP) 0 ⧸
        (⊤ : Submodule ℝ ((iokFib J A δ h0 hmono hP) 0))) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    rw [Module.finrank_zero_of_subsingleton (R := ℝ)
      (M := (iokFib J A δ h0 hmono hP) 0 ⧸ (⊤ : Submodule ℝ ((iokFib J A δ h0 hmono hP) 0)))]
    simp
  obtain ⟨h1, h2⟩ := isScFredholm_of_isRegularizing_index hF
    (iokOp_isRegularizing J A G δ h0 hmono hP hδ)
  refine ⟨h1, hind, fun m => ⟨(h2 m).1, ?_⟩⟩
  rw [(h2 m).2, ← scIndex_eq_fredholmIndex, hind]

end Fredholm

end GWMemoir

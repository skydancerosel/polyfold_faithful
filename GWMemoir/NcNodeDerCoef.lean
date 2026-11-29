import GWMemoir.NcNodeDerSmooth
import GWMemoir.NcAnyLin

/-!
# The coefficients of the linearization of the filled section near a nonconstant nodal map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and (4.29) (p. 124), on two spheres joined at a node, for the data `NcNodeData`.  Take a
smooth section `ζ̃` (the point at which we linearize, on the core).  With `θ = χ ζ̃`,
`a = u`, `𝒞 = 𝒞(u, θ)` the frame of `GWMemoir.NcNodeBase`:

* `ncDerC`: `c = 𝒞(u, θ) − 1 = M₁(u, θ)`, with `(1 + c')(1 + c) = (1 + c)(1 + c') = 1` for
  `c' = 𝒞(u, θ)⁻¹ − 1` (`ncDerC_inv`, `ncDerC_inv'`);
* `ncDerZ`: the zeroth-order term `Z = Z₀ − Z_c`, where `Z₀` collects the derivatives of `𝒞` and of
  `J` in the direction of the section and `Z_c` is the anti-linear part of `(dc) ·`.

## Main results

* `ncDer_dForm_mul`: the product rule `d(cξ) = (dc) ξ + c dξ` at a point where `ξ` is
  differentiable.
* `ncDer_Nform_eq_zero`: where `χ = 0`, `Ñ(η) = 0` for every section `η`.
* **`ncDer_hasDerivAt`**: for `ζ = ζ̃` near the points of the support of `χ` and `ξ`
  differentiable at `y`, `d/dt Ñ(ζ + tξ)(y)` at `t = 0` is
  `L(ξ)(y) = ½ (d(cξ) + J₀ d(cξ) j)(y) + Z(y) ξ(y)` (`ncDerL`).
* `ncDerC_core`, `ncDerC'_core`, `ncDerZ_core`, `ncDerZ_anti`: for `χ = 0` near the polar regions
  and the nodal points, `c`, `c'` and `Z` are carried by the cores, and `Z` is anti-linear for
  `(j, J₀)`: they satisfy the hypotheses of `GWMemoir.ncFrFam`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-! ## 1. The product rule on the two spheres -/

section Product

/-- `e ↦ (v ↦ dc_y(v) e)`. -/
def ncDerdC (c : twoSpheres.S → E →L[ℝ] E) (y : twoSpheres.S) : E →L[ℝ] E2 →L[ℝ] E :=
  (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) c y).flip

lemma ncDer_discPt_center (y : twoSpheres.S) : twoSpheres.discPt y 1 (0, 1 / 2) = y := by
  have h : twoSpheres.place y 1 (0, 1 / 2) = extChartAt 𝓘(ℝ, E2) y y := by
    ext i; fin_cases i <;> simp [NodalSurface.place]
  change (extChartAt 𝓘(ℝ, E2) y).symm (twoSpheres.place y 1 (0, 1 / 2)) = y
  rw [h]
  exact (extChartAt 𝓘(ℝ, E2) y).left_inv (mem_extChartAt_source y)

lemma ncDer_contDiff_comp_discPt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : twoSpheres.S → F} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f) (c : twoSpheres.S) (ε : ℝ) :
    ContDiff ℝ ∞ fun p => f (twoSpheres.discPt c ε p) :=
  contMDiff_iff_contDiff.1 (hf.comp (contMDiff_discPt twoSpheres_chartsOnto _ _))

lemma ncDer_mfderiv_apply_const {c : twoSpheres.S → E →L[ℝ] E}
    (hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ c) (y : twoSpheres.S) (e : E) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y' => c y' e) y v = ncDerdC c y e v := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, E →L[ℝ] E)) (I'' := 𝓘(ℝ, E)) y
    (ContinuousLinearMap.apply ℝ E e).mdifferentiableAt ((hc y).mdifferentiableAt (by simp))
  rw [ContinuousLinearMap.mfderiv_eq] at h
  exact congrArg (fun L => L v) h

/-- **The product rule** `d(cξ) = (dc) ξ + c dξ`, at a point where `ξ` is differentiable. -/
theorem ncDer_dForm_mul {c : twoSpheres.S → E →L[ℝ] E}
    (hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ c) {ξ : twoSpheres.S → E} {y : twoSpheres.S}
    (hξ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ y) :
    dForm (X := twoSpheres) (fun y => c y (ξ y)) y =
      ncDerdC c y (ξ y) + (c y).comp (dForm (X := twoSpheres) ξ y) := by
  have hCd := ncDer_contDiff_comp_discPt hc y 1
  have hd3 : DifferentiableAt ℝ (fun p => ξ (twoSpheres.discPt y 1 p)) (0, 1 / 2) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.discPt y 1) (0, 1 / 2) :=
      (contMDiff_discPt twoSpheres_chartsOnto y 1 _).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ (twoSpheres.discPt y 1 (0, 1 / 2)) := by
      rw [ncDer_discPt_center]; exact hξ
    exact mdifferentiableAt_iff_differentiableAt.1 (h2.comp _ h1)
  have hCD : DifferentiableAt ℝ (fun p => c (twoSpheres.discPt y 1 p)) (0, 1 / 2) :=
    hCd.differentiable (by simp) _
  have hd1 : DifferentiableAt ℝ (fun p => c (twoSpheres.discPt y 1 p)
      (ξ (twoSpheres.discPt y 1 p))) (0, 1 / 2) := hCD.clm_apply hd3
  have hd2 : DifferentiableAt ℝ (fun p => c (twoSpheres.discPt y 1 p) (ξ y)) (0, 1 / 2) :=
    hCD.clm_apply (differentiableAt_const _)
  obtain ⟨-, h1⟩ := mfderiv_of_disc (f := fun y => c y (ξ y)) twoSpheres_chartsOnto one_ne_zero hd1
  obtain ⟨-, h2⟩ := mfderiv_of_disc (f := fun y' => c y' (ξ y)) twoSpheres_chartsOnto one_ne_zero
    hd2
  obtain ⟨-, h3⟩ := mfderiv_of_disc (f := ξ) twoSpheres_chartsOnto one_ne_zero hd3
  have f1 := (hCD.hasFDerivAt.clm_apply hd3.hasFDerivAt).fderiv
  have f2 := (hCD.hasFDerivAt.clm_apply
    (hasFDerivAt_const (ξ y) ((0 : ℝ), (1 / 2 : ℝ)))).fderiv
  refine E2_ext fun d => ?_
  have e1 := h1 d
  have e2 := h2 d
  have e3 := h3 d
  have htc : tangentCoordChange 𝓘(ℝ, E2) (y : twoSpheres.S) y y (EuclideanSpace.single d 1) =
      EuclideanSpace.single d 1 :=
    tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y)
  rw [ncDer_discPt_center, inv_one, one_smul] at e1 e2 e3
  erw [htc] at e1 e2 e3
  rw [f1, ncDer_discPt_center] at e1
  rw [f2, ncDer_discPt_center] at e2
  have e4 := ncDer_mfderiv_apply_const hc y (ξ y) (EuclideanSpace.single d 1)
  have hmid : ((c y).comp (fderiv ℝ (fun p => ξ (twoSpheres.discPt y 1 p)) (0, 1 / 2)) +
      (fderiv ℝ (fun p => c (twoSpheres.discPt y 1 p)) (0, 1 / 2)).flip (ξ y)) (dir2 d) =
      ((c y).comp (0 : ℝ × ℝ →L[ℝ] E) +
        (fderiv ℝ (fun p => c (twoSpheres.discPt y 1 p)) (0, 1 / 2)).flip (ξ y)) (dir2 d) +
        c y (fderiv ℝ (fun p => ξ (twoSpheres.discPt y 1 p)) (0, 1 / 2) (dir2 d)) := by
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add]
    abel
  refine e1.trans (hmid.trans ?_)
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  exact congrArg₂ (· + ·) (e2.symm.trans e4) (congrArg (c y) e3.symm)

end Product

/-! ## 2. The coefficients -/

section Coef

variable (N : NcNodeData E A) (Zt : Section E twoSpheres)

/-- `c = 𝒞(u, χζ̃) − 1`. -/
def ncDerC (y : twoSpheres.S) : E →L[ℝ] E := M1 N.D (N.u y) (N.chiEta Zt y)

/-- `c' = 𝒞(u, χζ̃)⁻¹ − 1`. -/
def ncDerC' (y : twoSpheres.S) : E →L[ℝ] E :=
  frmInv N.D (N.u y) (N.chiEta Zt y) - ContinuousLinearMap.id ℝ E

lemma one_add_ncDerC (y : twoSpheres.S) :
    ContinuousLinearMap.id ℝ E + N.ncDerC Zt y = frm N.D (N.u y) (N.chiEta Zt y) := by
  rw [ncDerC, M1]; abel

lemma one_add_ncDerC' (y : twoSpheres.S) :
    ContinuousLinearMap.id ℝ E + N.ncDerC' Zt y = frmInv N.D (N.u y) (N.chiEta Zt y) := by
  rw [ncDerC']; abel

theorem ncDerC_inv (y : twoSpheres.S) :
    (ContinuousLinearMap.id ℝ E + N.ncDerC' Zt y).comp (ContinuousLinearMap.id ℝ E + N.ncDerC Zt y) =
      ContinuousLinearMap.id ℝ E := by
  rw [one_add_ncDerC, one_add_ncDerC', frmInv_frm]

theorem ncDerC_inv' (y : twoSpheres.S) :
    (ContinuousLinearMap.id ℝ E + N.ncDerC Zt y).comp (ContinuousLinearMap.id ℝ E + N.ncDerC' Zt y) =
      ContinuousLinearMap.id ℝ E := by
  rw [one_add_ncDerC, one_add_ncDerC', frm_frmInv]

/-- `∂₂𝒞(a, b)`. -/
def ncDerD2 (a b : E) : E →L[ℝ] E →L[ℝ] E := fderiv ℝ (frm N.D a) b

lemma contDiff_frm2 (a : E) : ContDiff ℝ ∞ (frm N.D a) := by
  have e : frm N.D a = Function.uncurry (frm N.D) ∘ fun b : E => (a, b) := rfl
  rw [e]
  exact (contDiff_frm N.D).comp (contDiff_const.prodMk contDiff_id)

lemma hasFDerivAt_frm2 (a b : E) : HasFDerivAt (frm N.D a) (N.ncDerD2 a b) b :=
  ((N.contDiff_frm2 a).differentiable (by simp) b).hasFDerivAt

lemma contDiff_ncDerD2 : ContDiff ℝ ∞ (Function.uncurry N.ncDerD2) := by
  have e : Function.uncurry (fun p : E × E => frm N.D p.1) =
      Function.uncurry (frm N.D) ∘ fun x : (E × E) × E => (x.1.1, x.2) := rfl
  have hf : ContDiff ℝ ∞ (Function.uncurry (fun p : E × E => frm N.D p.1)) := by
    rw [e]
    exact (contDiff_frm N.D).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact ContDiff.fderiv (f := fun p : E × E => frm N.D p.1) (g := Prod.snd) hf contDiff_snd
    (by simp)

/-- `T₀ = d(ζ̃ + u)`. -/
def ncDerT0 (y : twoSpheres.S) : E2 →L[ℝ] E := dForm (Zt + N.u) y

/-- `B = ½ (T₀ + J(u + θ) T₀ j)`. -/
def ncDerB (y : twoSpheres.S) : E2 →L[ℝ] E :=
  (1 / 2 : ℝ) • (N.ncDerT0 Zt y + (N.D.acs.J (N.u y + N.chiEta Zt y)).comp
    ((N.ncDerT0 Zt y).comp (twoSpheres.j.J y)))

/-- **`Z₀(y) e = ∂₂𝒞(u, θ)(χe) B + ½ 𝒞(u, θ) (DJ(u + θ)(χe)) T₀ j`**. -/
def ncDerZ0 (y : twoSpheres.S) : E →L[ℝ] E2 →L[ℝ] E :=
  (((ContinuousLinearMap.compL ℝ E2 E E).flip (N.ncDerB Zt y)).comp
      ((N.ncDerD2 (N.u y) (N.chiEta Zt y)).comp (N.chi y • ContinuousLinearMap.id ℝ E))) +
    (1 / 2 : ℝ) • ((ContinuousLinearMap.compL ℝ E2 E E (frm N.D (N.u y) (N.chiEta Zt y))).comp
      (((ContinuousLinearMap.compL ℝ E2 E E).flip
        ((N.ncDerT0 Zt y).comp (twoSpheres.j.J y))).comp
          ((N.D.JD (N.u y + N.chiEta Zt y)).comp (N.chi y • ContinuousLinearMap.id ℝ E))))

lemma ncDerZ0_apply (y : twoSpheres.S) (e : E) :
    N.ncDerZ0 Zt y e = (N.ncDerD2 (N.u y) (N.chiEta Zt y) (N.chi y • e)).comp (N.ncDerB Zt y) +
      (1 / 2 : ℝ) • (frm N.D (N.u y) (N.chiEta Zt y)).comp
        ((N.D.JD (N.u y + N.chiEta Zt y) (N.chi y • e)).comp
          ((N.ncDerT0 Zt y).comp (twoSpheres.j.J y))) := by
  simp only [ncDerZ0, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply]

/-- `Z_c(y) e = ½ (dc(·) e + J₀ dc(j ·) e)`. -/
def ncDerZC (J₀ : E →L[ℝ] E) (c : twoSpheres.S → E →L[ℝ] E) (y : twoSpheres.S) :
    E →L[ℝ] E2 →L[ℝ] E :=
  (1 / 2 : ℝ) • (ncDerdC c y + (ContinuousLinearMap.compL ℝ E2 E E J₀).comp
    ((ContinuousLinearMap.precomp E (twoSpheres.j.J y)).comp (ncDerdC c y)))

lemma ncDerZC_apply (J₀ : E →L[ℝ] E) (c : twoSpheres.S → E →L[ℝ] E) (y : twoSpheres.S) (e : E)
    (v : E2) : ncDerZC J₀ c y e v =
      (1 / 2 : ℝ) • (ncDerdC c y e v + J₀ (ncDerdC c y e (twoSpheres.j.J y v))) := rfl

/-- **The zeroth-order term** `Z = Z₀ − Z_c`. -/
def ncDerZ (y : twoSpheres.S) : E →L[ℝ] E2 →L[ℝ] E :=
  N.ncDerZ0 Zt y - ncDerZC N.J0 (N.ncDerC Zt) y

/-- **The linearization** `L(ξ) = ½ (d(cξ) + J₀ d(cξ) j) + Zξ`. -/
def ncDerL (ξ : Section E twoSpheres) : Form E twoSpheres :=
  projF N.J0 (dForm (X := twoSpheres) fun y => N.ncDerC Zt y (ξ y)) + ncFrZerForm (N.ncDerZ Zt) ξ

end Coef

/-! ## 3. The section off the core, and the derivative on the core -/

section Deriv

variable (N : NcNodeData E A) (Zt : Section E twoSpheres)

lemma ncDer_dForm_add {f g : Section E twoSpheres} {y : twoSpheres.S}
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) f y) (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) g y) :
    dForm (X := twoSpheres) (f + g) y = dForm (X := twoSpheres) f y + dForm (X := twoSpheres) g y :=
  mfderiv_add hf hg

lemma ncDer_dForm_smul {f : Section E twoSpheres} {y : twoSpheres.S}
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) f y) (t : ℝ) :
    dForm (X := twoSpheres) (t • f) y = t • dForm (X := twoSpheres) f y :=
  const_smul_mfderiv hf t

lemma ncDer_dForm_add_of {η g : Section E twoSpheres} {y : twoSpheres.S}
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) g y) (hg0 : dForm (X := twoSpheres) g y = 0) :
    dForm (X := twoSpheres) (η + g) y = dForm (X := twoSpheres) η y := by
  by_cases hη : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y
  · change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (η + g) y = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η y
    rw [mfderiv_add hη hg]
    have hg0' : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) g y = 0 := hg0
    rw [hg0']; exact add_zero _
  · have hηg : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (η + g) y := fun h => hη (by
      have := h.sub hg
      simpa using this)
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (η + g) y = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η y
    rw [mfderiv_zero_of_not_mdifferentiableAt hη, mfderiv_zero_of_not_mdifferentiableAt hηg]
    rfl

lemma ncDer_projF_apply (J₀ : E →L[ℝ] E) (ξ : Form E twoSpheres) (y : twoSpheres.S) :
    projF J₀ ξ y = (1 / 2 : ℝ) • (ξ y + J₀.comp ((ξ y).comp (twoSpheres.j.J y))) := rfl

/-- **Where `χ = 0`, `Ñ(η) = 0`** for every section `η`. -/
theorem ncDer_Nform_eq_zero {y : twoSpheres.S} (h : N.chi y = 0) (η : Section E twoSpheres) :
    N.Nform η y = 0 := by
  have hu : N.u y = 0 := N.u_zero y (by rw [h]; norm_num)
  have hc : N.chiEta η y = 0 := by rw [chiEta, h, zero_smul]
  have hd : dForm (X := twoSpheres) (N.wv η) y = dForm (X := twoSpheres) η y :=
    ncDer_dForm_add_of ((N.u_smooth y).mdifferentiableAt (by simp)) (N.dForm_u_zero h)
  change N.G η y - projF N.J0 (dForm η) y = 0
  rw [G, hu, hc, frm_zero, hd, ncDer_projF_apply, add_zero, ContinuousLinearMap.id_comp]
  exact sub_self _

lemma ncDer_u_eventually {y : twoSpheres.S} (h : ∀ᶠ y' in 𝓝 y, N.chi y' = 0) :
    ∀ᶠ y' in 𝓝 y, N.u y' = 0 := by
  filter_upwards [h] with y' hy' using N.u_zero y' (by rw [hy']; norm_num)

lemma ncDerC_eventually {y : twoSpheres.S} (h : ∀ᶠ y' in 𝓝 y, N.chi y' = 0) :
    ∀ᶠ y' in 𝓝 y, N.ncDerC Zt y' = 0 := by
  filter_upwards [h] with y' hy' using (N.M_zero_of (η := Zt) hy').1

lemma ncDerC'_eventually {y : twoSpheres.S} (h : ∀ᶠ y' in 𝓝 y, N.chi y' = 0) :
    ∀ᶠ y' in 𝓝 y, N.ncDerC' Zt y' = 0 := by
  filter_upwards [h] with y' hy'
  have hu : N.u y' = 0 := N.u_zero y' (by rw [hy']; norm_num)
  have hc : N.chiEta Zt y' = 0 := by rw [chiEta, hy', zero_smul]
  rw [ncDerC', hu, hc, frmInv, add_zero, gammaFlat_self, ContinuousLinearMap.id_comp, sub_self]

lemma ncDerdC_eq_zero {c : twoSpheres.S → E →L[ℝ] E} {y : twoSpheres.S}
    (h : ∀ᶠ y' in 𝓝 y, c y' = 0) : ncDerdC c y = 0 := by
  have hev : c =ᶠ[𝓝 y] fun _ => (0 : E →L[ℝ] E) := h
  rw [ncDerdC, hev.mfderiv_eq, mfderiv_const]
  ext e v
  rfl

lemma ncDerZ0_eq_zero {y : twoSpheres.S} (h : N.chi y = 0) : N.ncDerZ0 Zt y = 0 := by
  ext e : 1
  rw [ncDerZ0_apply, h, zero_smul, map_zero, map_zero, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, smul_zero, add_zero]
  rfl

lemma ncDerZ_eq_zero {y : twoSpheres.S} (h : ∀ᶠ y' in 𝓝 y, N.chi y' = 0) :
    N.ncDerZ Zt y = 0 := by
  rw [ncDerZ, N.ncDerZ0_eq_zero Zt h.self_of_nhds, ncDerZC,
    ncDerdC_eq_zero (N.ncDerC_eventually Zt h)]
  simp

/-- **Off the support of `χ` the linearization vanishes.** -/
theorem ncDerL_eq_zero {y : twoSpheres.S} (h : ∀ᶠ y' in 𝓝 y, N.chi y' = 0)
    (ξ : Section E twoSpheres) : N.ncDerL Zt ξ y = 0 := by
  have hev : (fun y' => N.ncDerC Zt y' (ξ y')) =ᶠ[𝓝 y] fun _ => (0 : E) := by
    filter_upwards [N.ncDerC_eventually Zt h] with y' hy'
    rw [hy']; rfl
  have hd : dForm (X := twoSpheres) (fun y' => N.ncDerC Zt y' (ξ y')) y = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) _ y = 0
    rw [hev.mfderiv_eq]
    exact mfderiv_const
  change projF N.J0 _ y + N.ncDerZ Zt y (ξ y) = 0
  rw [ncDer_projF_apply, hd, N.ncDerZ_eq_zero Zt h]
  simp

variable {Zt} (hZt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ Zt)

include hZt in
lemma contMDiff_chiEta : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (N.chiEta Zt) :=
  N.chi.contMDiff.smul hZt

include hZt in
lemma contMDiff_ncDerC : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (N.ncDerC Zt) := by
  have e : N.ncDerC Zt = Function.uncurry (M1 N.D) ∘ fun y => (N.u y, N.chiEta Zt y) := rfl
  rw [e]
  exact (contDiff_M1 N.D).comp_contMDiff (N.u_smooth.prodMk_space (N.contMDiff_chiEta hZt))

include hZt in
lemma contMDiff_ncDerC' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (N.ncDerC' Zt) := by
  have hf : ContDiff ℝ ∞ fun p : E × E => frmInv N.D p.1 p.2 := by
    have e : (fun p : E × E => frmInv N.D p.1 p.2) = fun p : E × E =>
        (gammaFlat N.D.acs (p.1 + p.2) p.1).comp (gammaFlat N.D.acs p.1 0) := rfl
    rw [e]
    exact ((contDiff_gammaFlat N.D.acs).comp ((contDiff_fst.add contDiff_snd).prodMk
      contDiff_fst)).clm_comp ((contDiff_gammaFlat N.D.acs).comp
        (contDiff_fst.prodMk contDiff_const))
  have e : N.ncDerC' Zt = (fun y => (fun p : E × E => frmInv N.D p.1 p.2)
      (N.u y, N.chiEta Zt y) - ContinuousLinearMap.id ℝ E) := rfl
  rw [e]
  exact (hf.comp_contMDiff (N.u_smooth.prodMk_space (N.contMDiff_chiEta hZt))).sub
    contMDiff_const


include hZt in
/-- `Ñ(ζ + tξ)(y)` in terms of `t`, at a point where `ζ = ζ̃` near `y` and `ξ` is
differentiable. -/
lemma ncDer_Nform_line {ζ ξ : Section E twoSpheres} {y : twoSpheres.S} (hloc : ζ =ᶠ[𝓝 y] Zt)
    (hξ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ y) :
    (fun t : ℝ => N.Nform (ζ + t • ξ) y) = fun t : ℝ =>
      (frm N.D (N.u y) (N.chiEta Zt y + t • (N.chi y • ξ y))).comp ((1 / 2 : ℝ) •
        ((N.ncDerT0 Zt y + t • dForm (X := twoSpheres) ξ y) +
          (N.D.acs.J (N.u y + (N.chiEta Zt y + t • (N.chi y • ξ y)))).comp
            ((N.ncDerT0 Zt y + t • dForm (X := twoSpheres) ξ y).comp (twoSpheres.j.J y)))) -
      (1 / 2 : ℝ) • ((dForm (X := twoSpheres) Zt y + t • dForm (X := twoSpheres) ξ y) +
        N.J0.comp ((dForm (X := twoSpheres) Zt y + t • dForm (X := twoSpheres) ξ y).comp
          (twoSpheres.j.J y))) := by
  have hZy : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) Zt y := (hZt y).mdifferentiableAt (by simp)
  have hζ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ζ y := hZy.congr_of_eventuallyEq hloc
  have hv : ζ y = Zt y := hloc.eq_of_nhds
  have hdζ : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) ζ y = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) Zt y := hloc.mfderiv_eq
  have huy : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) N.u y := (N.u_smooth y).mdifferentiableAt (by simp)
  funext t
  have hl : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (ζ + t • ξ) y := hζ.add (hξ.const_smul t)
  have h1 : dForm (X := twoSpheres) (ζ + t • ξ) y =
      dForm (X := twoSpheres) Zt y + t • dForm (X := twoSpheres) ξ y := by
    rw [ncDer_dForm_add hζ (hξ.const_smul t), ncDer_dForm_smul hξ t]
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) ζ y + _ = _
    rw [hdζ]
    rfl
  have h2 : dForm (X := twoSpheres) (N.wv (ζ + t • ξ)) y =
      N.ncDerT0 Zt y + t • dForm (X := twoSpheres) ξ y := by
    change dForm (X := twoSpheres) ((ζ + t • ξ) + N.u) y = dForm (X := twoSpheres) (Zt + N.u) y + _
    rw [ncDer_dForm_add hl huy, ncDer_dForm_add hZy huy, h1]
    abel
  have h3 : N.chiEta (ζ + t • ξ) y = N.chiEta Zt y + t • (N.chi y • ξ y) := by
    simp only [chiEta, Pi.add_apply, Pi.smul_apply, hv, smul_add]
    rw [smul_comm]
  change N.G (ζ + t • ξ) y - projF N.J0 (dForm (ζ + t • ξ)) y = _
  rw [G, ncDer_projF_apply, h1, h2, h3]


include hZt in
/-- **The derivative on the core**: `d/dt Ñ(ζ + tξ)(y)` at `t = 0` is `L(ξ)(y)`, where `ζ = ζ̃`
near `y` and `ξ` is differentiable at `y`. -/
theorem ncDer_hasDerivAt_core {ζ ξ : Section E twoSpheres} {y : twoSpheres.S}
    (hloc : ζ =ᶠ[𝓝 y] Zt) (hξ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ y) :
    HasDerivAt (fun t : ℝ => N.Nform (ζ + t • ξ) y) (N.ncDerL Zt ξ y) 0 := by
  rw [N.ncDer_Nform_line hZt hloc hξ]
  set a := N.u y
  set b := N.chiEta Zt y
  set e := N.chi y • ξ y
  set T := N.ncDerT0 Zt y
  set P := dForm (X := twoSpheres) Zt y
  set Q := dForm (X := twoSpheres) ξ y
  set jj := twoSpheres.j.J y
  have hb : HasDerivAt (fun t : ℝ => b + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add b
  have hF : HasDerivAt (fun t : ℝ => frm N.D a (b + t • e)) (N.ncDerD2 a b e) 0 :=
    (N.hasFDerivAt_frm2 a b).comp_hasDerivAt_of_eq (0 : ℝ) hb (by simp)
  have hab : HasDerivAt (fun t : ℝ => a + (b + t • e)) e 0 := hb.const_add a
  have hJ : HasDerivAt (fun t : ℝ => N.D.acs.J (a + (b + t • e))) (N.D.JD (a + b) e) 0 :=
    (N.D.hasFDerivAt_J (a + b)).comp_hasDerivAt_of_eq (0 : ℝ) hab (by simp)
  have hL : HasDerivAt (fun t : ℝ => T + t • Q) Q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Q).const_add T
  have hL' : HasDerivAt (fun t : ℝ => P + t • Q) Q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Q).const_add P
  have hM := (hL.add (hJ.clm_comp (hL.clm_comp (hasDerivAt_const (0 : ℝ) jj)))).const_smul
    (1 / 2 : ℝ)
  have hG := hF.clm_comp hM
  have hP := (hL'.add ((hasDerivAt_const (0 : ℝ) N.J0).clm_comp
    (hL'.clm_comp (hasDerivAt_const (0 : ℝ) jj)))).const_smul (1 / 2 : ℝ)
  have hT := hG.sub hP
  simp only [zero_smul, add_zero] at hT
  refine hT.congr_deriv ?_
  clear hM hG hP
  have hcs := N.contMDiff_ncDerC hZt
  have hpr := ncDer_dForm_mul hcs hξ
  have hconj := fun x => congrArg (fun L : E →L[ℝ] E => L x) (frm_conj N.D a b)
  simp only [ContinuousLinearMap.comp_apply] at hconj
  ext v : 1
  change _ = projF N.J0 _ y v + N.ncDerZ Zt y (ξ y) v
  rw [ncDer_projF_apply, hpr]
  simp only [ncDerZ, ncDerZ0_apply, ncDerZC_apply, ncDerB, ncDerC, M1, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    map_sub, hconj]
  clear hb hF hab hJ hL hL' hT hpr
  simp only [Pi.add_apply, Pi.smul_apply, zero_smul, add_zero, zero_apply, map_zero,
    ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_smul, map_add, NcNodeData.J0,
    a, b, e, T, P, Q, jj] at hconj ⊢
  module

include hZt in
/-- **The derivative of `Ñ` along `ξ`**, at every point `y`: `d/dt Ñ(ζ + tξ)(y)` at `t = 0` is
`L(ξ)(y)`, when `ζ = ζ̃` near the points of the support of `χ` and `ξ` is differentiable there. -/
theorem ncDer_hasDerivAt {ζ ξ : Section E twoSpheres} {y : twoSpheres.S}
    (hloc : y ∈ tsupport N.chi → ζ =ᶠ[𝓝 y] Zt)
    (hξ : y ∈ tsupport N.chi → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ y) :
    HasDerivAt (fun t : ℝ => N.Nform (ζ + t • ξ) y) (N.ncDerL Zt ξ y) 0 := by
  by_cases hy : y ∈ tsupport N.chi
  · exact N.ncDer_hasDerivAt_core hZt (hloc hy) (hξ hy)
  · have h0 : ∀ᶠ y' in 𝓝 y, N.chi y' = 0 := (notMem_tsupport_iff_eventuallyEq.1 hy)
    have e : (fun t : ℝ => N.Nform (ζ + t • ξ) y) = fun _ => 0 :=
      funext fun t => N.ncDer_Nform_eq_zero h0.self_of_nhds _
    rw [e, N.ncDerL_eq_zero Zt h0]
    exact hasDerivAt_const _ _

end Deriv

/-! ## 4. The coefficients are carried by the cores -/

section CoreProps

variable (N : NcNodeData E A) {Zt : Section E twoSpheres}
  (hZt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ Zt)
  (hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0)

include hZt hχ in
theorem ncDerC_core : NcFrCoreMat A (N.ncDerC Zt) :=
  ⟨N.contMDiff_ncDerC hZt, fun y hy => N.ncDerC_eventually Zt (hχ y hy)⟩

include hZt hχ in
theorem ncDerC'_core : NcFrCoreMat A (N.ncDerC' Zt) :=
  ⟨N.contMDiff_ncDerC' hZt, fun y hy => N.ncDerC'_eventually Zt (hχ y hy)⟩

include hZt in
lemma ncDerZC_discSmooth : NcFrDiscSmooth (ncDerZC N.J0 (N.ncDerC Zt)) := by
  have hC := N.contMDiff_ncDerC hZt
  intro c ε hε e w
  set F : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E := fderiv ℝ fun p => N.ncDerC Zt (twoSpheres.discPt c ε p) e
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_infty_iff_fderiv.1 ((ncDer_contDiff_comp_discPt hC c ε).clm_apply
      contDiff_const)).2
  have hm : ∀ p (w' : E2), ncDerdC (N.ncDerC Zt) (twoSpheres.discPt c ε p) e
      (tangentCoordChange 𝓘(ℝ, E2) c (twoSpheres.discPt c ε p) (twoSpheres.discPt c ε p) w') =
        ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d)) := by
    intro p w'
    have hd : DifferentiableAt ℝ (fun p => N.ncDerC Zt (twoSpheres.discPt c ε p) e) p :=
      ((ncDer_contDiff_comp_discPt hC c ε).clm_apply contDiff_const).differentiable (by simp) _
    obtain ⟨-, h⟩ := mfderiv_of_disc (f := fun y' => N.ncDerC Zt y' e) twoSpheres_chartsOnto
      hε.ne' hd
    have hexp := clm_E2_expand ((ncDerdC (N.ncDerC Zt) (twoSpheres.discPt c ε p) e).comp
      (tangentCoordChange 𝓘(ℝ, E2) c (twoSpheres.discPt c ε p) (twoSpheres.discPt c ε p))) w'
    simp only [ContinuousLinearMap.comp_apply] at hexp
    rw [hexp]
    exact Finset.sum_congr rfl fun d _ =>
      congrArg (w' d • ·) ((ncDer_mfderiv_apply_const hC _ e _).symm.trans (h d))
  have heq : (fun p => ncDerZC N.J0 (N.ncDerC Zt) (twoSpheres.discPt c ε p) e
      (tangentCoordChange 𝓘(ℝ, E2) c (twoSpheres.discPt c ε p) (twoSpheres.discPt c ε p) w)) =
      fun p => (1 / 2 : ℝ) • (∑ d : Fin 2, w d • (ε⁻¹ • F p (dir2 d)) + N.J0 (∑ d : Fin 2,
        (jMat c (twoSpheres.discPt c ε p) w) d • (ε⁻¹ • F p (dir2 d)))) := by
    funext p
    rw [ncDerZC_apply, ← tcc_jMat (discPt_mem_source twoSpheres_chartsOnto c ε p), hm, hm]
  rw [heq]
  have hj : ContDiff ℝ ∞ fun p => jMat c (twoSpheres.discPt c ε p) w :=
    (contDiff_jMat twoSpheres_chartsOnto c ε).clm_apply contDiff_const
  refine contDiff_const.smul (ContDiff.add (ContDiff.sum fun d _ => contDiff_const.smul
    (contDiff_const.smul (hF.clm_apply contDiff_const))) (N.J0.contDiff.comp
      (ContDiff.sum fun d _ => ?_)))
  exact ((EuclideanSpace.proj d : E2 →L[ℝ] ℝ).contDiff.comp hj).smul
    (contDiff_const.smul (hF.clm_apply contDiff_const))

include hZt in
lemma ncDerZ0_discSmooth : NcFrDiscSmooth (N.ncDerZ0 Zt) := by
  intro c ε hε e w
  have hw := hZt.add N.u_smooth
  set F : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E := fderiv ℝ fun p => (Zt + N.u) (twoSpheres.discPt c ε p)
  have hwd := ncDer_contDiff_comp_discPt hw c ε
  have hF : ContDiff ℝ ∞ F := (contDiff_infty_iff_fderiv.1 hwd).2
  have hm : ∀ p (w' : E2), N.ncDerT0 Zt (twoSpheres.discPt c ε p)
      (tangentCoordChange 𝓘(ℝ, E2) c (twoSpheres.discPt c ε p) (twoSpheres.discPt c ε p) w') =
        ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d)) := by
    intro p w'
    have hd : DifferentiableAt ℝ (fun p => (Zt + N.u) (twoSpheres.discPt c ε p)) p :=
      hwd.differentiable (by simp) _
    obtain ⟨-, h⟩ := mfderiv_of_disc (f := Zt + N.u) twoSpheres_chartsOnto hε.ne' hd
    have hexp := clm_E2_expand ((N.ncDerT0 Zt (twoSpheres.discPt c ε p)).comp
      (tangentCoordChange 𝓘(ℝ, E2) c (twoSpheres.discPt c ε p) (twoSpheres.discPt c ε p))) w'
    simp only [ContinuousLinearMap.comp_apply] at hexp
    rw [hexp]
    exact Finset.sum_congr rfl fun d _ => congrArg (w' d • ·) (h d)
  set gu : ℝ × ℝ → E := fun p => N.u (twoSpheres.discPt c ε p) with hgu_def
  set gt : ℝ × ℝ → E := fun p => N.chiEta Zt (twoSpheres.discPt c ε p) with hgt_def
  set gx : ℝ × ℝ → ℝ := fun p => N.chi (twoSpheres.discPt c ε p) with hgx_def
  have hgu : ContDiff ℝ ∞ gu := ncDer_contDiff_comp_discPt N.u_smooth c ε
  have hgt : ContDiff ℝ ∞ gt := ncDer_contDiff_comp_discPt (N.contMDiff_chiEta hZt) c ε
  have hgx : ContDiff ℝ ∞ gx := ncDer_contDiff_comp_discPt N.chi.contMDiff c ε
  set S : ℝ × ℝ → E2 → E := fun p w' => ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d))
  have heq : (fun p => N.ncDerZ0 Zt (twoSpheres.discPt c ε p) e (tangentCoordChange 𝓘(ℝ, E2) c
      (twoSpheres.discPt c ε p) (twoSpheres.discPt c ε p) w)) = fun p =>
        N.ncDerD2 (gu p) (gt p) (gx p • e) ((1 / 2 : ℝ) • (S p w +
          N.D.acs.J (gu p + gt p) (S p (jMat c (twoSpheres.discPt c ε p) w)))) +
        (1 / 2 : ℝ) • frm N.D (gu p) (gt p)
          (N.D.JD (gu p + gt p) (gx p • e) (S p (jMat c (twoSpheres.discPt c ε p) w))) := by
    funext p
    have hj := tcc_jMat (discPt_mem_source twoSpheres_chartsOnto c ε p) w
    simp only [ncDerZ0_apply, ncDerB, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      map_add, map_smul, ← hj, hm, S, gu, gt, gx]
  rw [heq]
  have hj : ContDiff ℝ ∞ fun p => jMat c (twoSpheres.discPt c ε p) w :=
    (contDiff_jMat twoSpheres_chartsOnto c ε).clm_apply contDiff_const
  have hS : ∀ {W : ℝ × ℝ → E2}, ContDiff ℝ ∞ W → ContDiff ℝ ∞ fun p => S p (W p) := fun hW =>
    ContDiff.sum fun d _ => ((EuclideanSpace.proj d : E2 →L[ℝ] ℝ).contDiff.comp hW).smul
      ((hF.clm_apply (contDiff_const (c := dir2 d))).const_smul (ε⁻¹ : ℝ))
  have hD2 : ContDiff ℝ ∞ fun p => N.ncDerD2 (gu p) (gt p) := by
    have e : (fun p => N.ncDerD2 (gu p) (gt p)) =
        Function.uncurry N.ncDerD2 ∘ fun p => (gu p, gt p) := rfl
    rw [e]; exact N.contDiff_ncDerD2.comp (hgu.prodMk hgt)
  have hfr : ContDiff ℝ ∞ fun p => frm N.D (gu p) (gt p) := by
    have e : (fun p => frm N.D (gu p) (gt p)) =
        Function.uncurry (frm N.D) ∘ fun p => (gu p, gt p) := rfl
    rw [e]; exact (contDiff_frm N.D).comp (hgu.prodMk hgt)
  have hJ : ContDiff ℝ ∞ fun p => N.D.acs.J (gu p + gt p) := by
    have e : (fun p => N.D.acs.J (gu p + gt p)) = N.D.acs.J ∘ fun p => gu p + gt p := rfl
    rw [e]; exact N.D.contDiff_J.comp (hgu.add hgt)
  have hJD : ContDiff ℝ ∞ fun p => N.D.JD (gu p + gt p) := by
    have e : (fun p => N.D.JD (gu p + gt p)) = N.D.JD ∘ fun p => gu p + gt p := rfl
    rw [e]; exact N.D.contDiff_JD.comp (hgu.add hgt)
  have he : ContDiff ℝ ∞ fun p => gx p • e := hgx.smul contDiff_const
  have hS0 : ContDiff ℝ ∞ fun p => S p w := hS contDiff_const
  have hSj : ContDiff ℝ ∞ fun p => S p (jMat c (twoSpheres.discPt c ε p) w) := hS hj
  have hB : ContDiff ℝ ∞ fun p => (1 / 2 : ℝ) • (S p w +
      N.D.acs.J (gu p + gt p) (S p (jMat c (twoSpheres.discPt c ε p) w))) :=
    (hS0.add (hJ.clm_apply hSj)).const_smul (1 / 2 : ℝ)
  have h1 : ContDiff ℝ ∞ fun p => N.ncDerD2 (gu p) (gt p) (gx p • e) ((1 / 2 : ℝ) • (S p w +
      N.D.acs.J (gu p + gt p) (S p (jMat c (twoSpheres.discPt c ε p) w)))) :=
    (hD2.clm_apply he).clm_apply hB
  have h2 : ContDiff ℝ ∞ fun p => frm N.D (gu p) (gt p)
      (N.D.JD (gu p + gt p) (gx p • e) (S p (jMat c (twoSpheres.discPt c ε p) w))) :=
    hfr.clm_apply ((hJD.clm_apply he).clm_apply hSj)
  exact h1.add (h2.const_smul (1 / 2 : ℝ))

include hZt hχ in
/-- **`Z` is carried by the cores.** -/
theorem ncDerZ_core : NcFrCoreZ A (N.ncDerZ Zt) := by
  refine ⟨fun c ε hε e w => ?_, fun y hy => N.ncDerZ_eq_zero Zt (hχ y hy)⟩
  have e1 := N.ncDerZ0_discSmooth hZt c ε hε e w
  have e2 := N.ncDerZC_discSmooth hZt c ε hε e w
  exact e1.sub e2

include hZt in
/-- **`Z` is anti-linear** for `(j, J₀)`: `Ñ(ζ̃ + te)` is anti-linear for every `t`, so is its
derivative `L(e)`, and so is the `D(ce)` part of `L(e)`. -/
theorem ncDerZ_anti : NcFrAntiZ (N.D.acs.J 0) (N.ncDerZ Zt) := by
  intro y e v
  have hF := N.ncDer_hasDerivAt hZt (ζ := Zt) (ξ := fun _ => e) (y := y)
    (fun _ => Filter.EventuallyEq.rfl) (fun _ => mdifferentiableAt_const)
  have H1 := (hasDerivAt_const (0 : ℝ) (N.D.acs.J 0)).clm_comp hF
  have H2 := (hF.clm_comp (hasDerivAt_const (0 : ℝ) (twoSpheres.j.J y))).neg
  have e1 : (fun t : ℝ => (N.D.acs.J 0).comp (N.Nform (Zt + t • fun _ => e) y)) =
      fun t => -((N.Nform (Zt + t • fun _ => e) y).comp (twoSpheres.j.J y)) := by
    funext t
    ext1 w
    exact (NodalSurface.mem_antiLinearForms N.D.acs twoSpheres).1 (N.Nform_mem _ y) w
  rw [e1] at H1
  simp only [ContinuousLinearMap.zero_comp, zero_add, ContinuousLinearMap.comp_zero,
    add_zero] at H1 H2
  have hu := congrArg (fun L => L v) (H1.unique H2)
  simp only [ContinuousLinearMap.comp_apply, neg_apply] at hu
  have hp := (NodalSurface.mem_antiLinearForms N.D.acs twoSpheres).1
    (projF_mem N.D.acs 0 (dForm (X := twoSpheres) fun y' => N.ncDerC Zt y' e) y) v
  change N.D.acs.J 0 (projF N.J0 _ y v + N.ncDerZ Zt y e v) =
    -(projF N.J0 _ y (twoSpheres.j.J y v) + N.ncDerZ Zt y e (twoSpheres.j.J y v)) at hu
  rw [map_add, NcNodeData.J0, NcAnyData.J0, hp, neg_add] at hu
  exact add_left_cancel hu

end CoreProps


end NcNodeData

end GWMemoir

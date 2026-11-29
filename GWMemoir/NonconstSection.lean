import GWMemoir.VarCoeffCRFredholm

/-!
# The Cauchy–Riemann section at a nonconstant complex structure, in the chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), (4.28)
(p. 124), Proposition 4.23 (1) (p. 118), for the instance (b) of the design
`GW-NONCONST-DESIGN.md`: the surface `sphere3`, the target `Q = ℝ⁴` with the non-integrable
compatible `J = jR4` (`GWMemoir.ComplexTransport`), the centre `u ≡ 0`, the local addition
`ex = +` and `Γ` the complex transport of `ex`.

## The section

For `w = u + η = η`, the filled section in the chart is

  `f(η)(y) = Γ(w(y), 0)⁻¹ ∂̄_J(w)(y)`,  `Γ(w, 0) = ½ (1 - J(w) J(0))`

(`ncF`).  It is quasilinear: the leading part `½ Γ⁻¹ (dη + J(η) dη j)` has coefficients depending
on `η` itself.

## What is formalized

* **The transport is globally invertible.**  `Γ(w, 0) = ncGam (w₂)`, with
  `ncGam t = (1, (t/2)σ; (t/2)σ, 1 + t²/2)` in the splitting `ℝ⁴ = ℝ² × ℝ²`, and
  `Γ(w, 0)⁻¹ = (1 + t²/4)⁻¹ (1 + t²/2, -(t/2)σ; -(t/2)σ, 1)` for every `w`
  (`ringInverse_gammaFlat_jR4`).  So `C = Γ(w, 0)⁻¹` is a global smooth frame with
  `J(0) C = C J(w)` (`ncGinv_conj`): the limit of `GWMemoir.VarCoeffCRFredholm`, that `J` along the
  map is globally conjugate to `J₀`, holds along every map `w : S² → ℝ⁴`.
* `ncF_anti`: `f(η)(y)` is anti-linear for `(j, J(0))`, so `f` takes values in the fibre at `u`.
* **The linearization** (`hasDerivAt_ncF`): for smooth `η`, `ξ` and every `y`,
  `d/ds f(η + sξ)(y)|_{s=0} = C ∂̄_{J(η)} ξ (y) + Z_η(y) ξ(y)`, with `C = Γ(η, 0)⁻¹`,
  `∂̄_{J(η)} ξ = ½ (dξ + J(η) dξ j)` (`dbarVar`) and the explicit zeroth-order term
  `Z_η(y) e = e₂ (DΓ⁻¹ ∂̄_J η + ½ Γ⁻¹ DJ dη j)` (`ncZ`).
* `isDiscSmooth_ncZ`, `isAntiZ_ncZ`: `Z_η` is smooth in the disc charts and anti-linear, so the
  linearization lies in the class of `GWMemoir.VarCoeffCRFredholm`.  Anti-linearity follows from
  that of `f(η + sξ)` for all `s`, by uniqueness of derivatives.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The transport of `ex = +` for `jR4` at `u = 0` -/

section Gamma

/-- `(x, y) ↦ (σy, σx)`, `σ = (0 1; 1 0)`. -/
def ncSg : Euc4 →L[ℝ] Euc4 := mk4 (pr4 3) (pr4 2) (pr4 1) (pr4 0)

/-- The projection `(x, y) ↦ (x, 0)`. -/
def ncPX : Euc4 →L[ℝ] Euc4 := mk4 (pr4 0) (pr4 1) 0 0

/-- The projection `(x, y) ↦ (0, y)`. -/
def ncPY : Euc4 →L[ℝ] Euc4 := mk4 0 0 (pr4 2) (pr4 3)

/-- `Γ(w, 0)` for `t = w₂`: `1 + (t/2) S + (t²/2) P_Y`. -/
def ncGam (t : ℝ) : Euc4 →L[ℝ] Euc4 :=
  ContinuousLinearMap.id ℝ Euc4 + (t / 2) • ncSg + (t ^ 2 / 2) • ncPY

/-- The adjugate of `ncGam t`: `1 + (t²/2) P_X - (t/2) S`. -/
def ncAdj (t : ℝ) : Euc4 →L[ℝ] Euc4 :=
  ContinuousLinearMap.id ℝ Euc4 + (t ^ 2 / 2) • ncPX - (t / 2) • ncSg

/-- The determinant factor `(1 + t²/4)⁻¹`. -/
def ncDen (t : ℝ) : ℝ := (1 + t ^ 2 / 4)⁻¹

/-- `Γ(w, 0)⁻¹` for `t = w₂`. -/
def ncGinv (t : ℝ) : Euc4 →L[ℝ] Euc4 := ncDen t • ncAdj t

lemma ncSg_apply (v : Euc4) (i : Fin 4) : ncSg v i = ![v 3, v 2, v 1, v 0] i := by
  rw [ncSg, mk4_apply]; fin_cases i <;> simp

lemma ncPX_apply (v : Euc4) (i : Fin 4) : ncPX v i = ![v 0, v 1, 0, 0] i := by
  rw [ncPX, mk4_apply]; fin_cases i <;> simp

lemma ncPY_apply (v : Euc4) (i : Fin 4) : ncPY v i = ![0, 0, v 2, v 3] i := by
  rw [ncPY, mk4_apply]; fin_cases i <;> simp

lemma ncGam_apply (t : ℝ) (v : Euc4) (i : Fin 4) :
    ncGam t v i = ![v 0 + t / 2 * v 3, v 1 + t / 2 * v 2, v 2 + t / 2 * v 1 + t ^ 2 / 2 * v 2,
      v 3 + t / 2 * v 0 + t ^ 2 / 2 * v 3] i := by
  simp only [ncGam, add_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, ncSg_apply, ncPY_apply]
  fin_cases i <;> simp

lemma ncAdj_apply (t : ℝ) (v : Euc4) (i : Fin 4) :
    ncAdj t v i = ![v 0 + t ^ 2 / 2 * v 0 - t / 2 * v 3, v 1 + t ^ 2 / 2 * v 1 - t / 2 * v 2,
      v 2 - t / 2 * v 1, v 3 - t / 2 * v 0] i := by
  simp only [ncAdj, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ncSg_apply, ncPX_apply]
  fin_cases i <;> simp

lemma ncDen_pos (t : ℝ) : 0 < 1 + t ^ 2 / 4 := by positivity

lemma jR4_J_zero : jR4.J 0 = jmat 0 := by simp [jR4, jR4fun]

lemma jR4_J_apply (w : Euc4) : jR4.J w = jmat (w 2) := rfl

/-- **`Γ(w, 0) = ½ (1 - J(w) J(0))` is `ncGam (w₂)`.** -/
theorem gammaFlat_jR4 (w : Euc4) : gammaFlat jR4 w 0 = ncGam (w 2) := by
  ext v i
  simp only [gammaFlat, complexPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, jR4_J_apply]
  rw [ncGam_apply]
  fin_cases i <;> simp [jmat_apply] <;> ring

theorem ncGinv_ncGam (t : ℝ) : ncGinv t ∘L ncGam t = ContinuousLinearMap.id ℝ Euc4 := by
  have hd := (ncDen_pos t).ne'
  ext v i
  simp only [ncGinv, ncDen, ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply,
    smul_eq_mul, ContinuousLinearMap.id_apply]
  rw [ncAdj_apply]
  fin_cases i <;> simp [ncGam_apply] <;> field_simp <;> ring

theorem ncGam_ncGinv (t : ℝ) : ncGam t ∘L ncGinv t = ContinuousLinearMap.id ℝ Euc4 := by
  have hd := (ncDen_pos t).ne'
  ext v i
  simp only [ncGinv, ncDen, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [ncGam_apply]
  fin_cases i <;> simp [ncAdj_apply] <;> field_simp <;> ring

/-- `Γ(w, 0)` as a unit. -/
def ncGamUnit (t : ℝ) : (Euc4 →L[ℝ] Euc4)ˣ where
  val := ncGam t
  inv := ncGinv t
  val_inv := ncGam_ncGinv t
  inv_val := ncGinv_ncGam t

/-- **`Γ(w, 0)` is invertible for every `w`**, with inverse `ncGinv (w₂)`. -/
theorem ringInverse_gammaFlat_jR4 (w : Euc4) :
    Ring.inverse (gammaFlat jR4 w 0) = ncGinv (w 2) := by
  rw [gammaFlat_jR4, show ncGam (w 2) = (ncGamUnit (w 2) : Euc4 →L[ℝ] Euc4) from rfl,
    Ring.inverse_unit]
  rfl

theorem mem_gammaFlatUnits_jR4 (w : Euc4) : (w, 0) ∈ gammaFlatUnits jR4 := by
  change IsUnit (gammaFlat jR4 w 0)
  rw [gammaFlat_jR4]
  exact (ncGamUnit (w 2)).isUnit

/-- `Γ(w, 0)` is the transport of the local addition `ex = +` at `p = 0`, `v = w`. -/
theorem transport_jR4_zero (w : Euc4) :
    (modelLocalAddition Euc4).transport jR4 0 w = gammaFlat jR4 w 0 := by
  rw [modelLocalAddition_transport, zero_add]; rfl

/-- **`C = Γ(w, 0)⁻¹` conjugates `J(w)` to `J(0)`**: `J(0) C = C J(w)`. -/
theorem ncGinv_conj (t : ℝ) : jmat 0 ∘L ncGinv t = ncGinv t ∘L jmat t := by
  have hc : ncGam t ∘L jmat 0 = jmat t ∘L ncGam t := by
    have := gammaFlat_comp jR4 (EuclideanSpace.single 2 t) 0
    rwa [gammaFlat_jR4, jR4_J_zero, jR4_J_apply, PiLp.single_apply,
      if_pos rfl] at this
  have h1 := fun v => congrArg (fun L => L v) (ncGinv_ncGam t)
  have h2 := fun v => congrArg (fun L => L v) (ncGam_ncGinv t)
  have h3 := fun v => congrArg (fun L => L v) hc
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2 h3
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply]
  rw [← h1 (jmat 0 (ncGinv t v)), h3, h2]

end Gamma


/-! ## 2. The section and its values in the fibre -/

section Sec

/-- **The filled section in the chart** (Memoir (4.2), p. 102; (4.28), p. 124) at the centre
`u ≡ 0` of `Q = ℝ⁴`, `J = jR4`: `f(η)(y) = Γ(w(y), 0)⁻¹ ∂̄_J(w)(y)`, `w = u + η = η`, with `Γ` the
complex transport of `ex = +` (`transport_jR4_zero`). -/
def ncF (η : Section Euc4 sphere3) : Form Euc4 sphere3 :=
  fun y => Ring.inverse (gammaFlat jR4 (η y) 0) ∘L sphere3.dbar jR4 η y

lemma ncF_apply (η : Section Euc4 sphere3) (y : sphere3.S) :
    ncF η y = ncGinv (η y 2) ∘L sphere3.dbar jR4 η y := by
  rw [ncF, ringInverse_gammaFlat_jR4]

/-- **`f(η)(y)` lies in the fibre at `u`**: it is anti-linear for `(j, J(u(y))) = (j, J(0))`. -/
theorem ncF_mem (η : Section Euc4 sphere3) (y : sphere3.S) :
    ncF η y ∈ sphere3.antiLinearForms jR4 0 y := by
  have h := (NodalSurface.mem_antiLinearForms jR4 sphere3).1
    (NodalSurface.dbar_mem_antiLinearForms jR4 sphere3 η y)
  have hc := fun v => congrArg (fun L => L v) (ncGinv_conj (η y 2))
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  rw [ncF_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, jR4_J_zero, hc,
    ← jR4_J_apply, h, map_neg]

theorem ncF_anti (η : Section Euc4 sphere3) (y : sphere3.S) :
    jR4.J 0 ∘L ncF η y = -(ncF η y ∘L sphere3.j.J y) := by
  ext v : 1
  exact (NodalSurface.mem_antiLinearForms jR4 sphere3).1 (ncF_mem η y) v

/-- At the centre, `f(0) = 0`. -/
theorem ncF_zero : ncF 0 = 0 := by
  funext y
  rw [ncF_apply]
  have : sphere3.dbar jR4 (0 : Section Euc4 sphere3) y = 0 := by
    have h : NodalSurface.Tu sphere3 (0 : Section Euc4 sphere3) y = 0 :=
      mfderiv_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, Euc4)) (c := (0 : Euc4))
    simp [NodalSurface.dbar, h]
  rw [this, ContinuousLinearMap.comp_zero]; rfl

end Sec

/-! ## 3. Derivatives of the coefficients -/

section Deriv

/-- The derivative of `ncAdj`. -/
def ncAdjD (t : ℝ) : Euc4 →L[ℝ] Euc4 := t • ncPX - (1 / 2 : ℝ) • ncSg

/-- **The derivative of `Γ(w, 0)⁻¹` in `t = w₂`.** -/
def ncGinvD (t : ℝ) : Euc4 →L[ℝ] Euc4 :=
  ncDen t • ncAdjD t + (-(t / 2) / (1 + t ^ 2 / 4) ^ 2) • ncAdj t

/-- **The derivative of `J(w) = jmat (w₂)` in `t = w₂`.** -/
def ncJD (t : ℝ) : Euc4 →L[ℝ] Euc4 := jB + (2 * t) • jC

theorem hasDerivAt_ncDen (t : ℝ) : HasDerivAt ncDen (-(t / 2) / (1 + t ^ 2 / 4) ^ 2) t := by
  have h := (((hasDerivAt_pow 2 t).div_const 4).const_add 1).inv (ncDen_pos t).ne'
  exact h.congr_deriv (by norm_num; ring)

theorem hasDerivAt_ncAdj (t : ℝ) : HasDerivAt ncAdj (ncAdjD t) t := by
  have h := ((hasDerivAt_const t (ContinuousLinearMap.id ℝ Euc4)).add
    (((hasDerivAt_pow 2 t).div_const 2).smul_const ncPX)).sub
      (((hasDerivAt_id t).div_const 2).smul_const ncSg)
  exact h.congr_deriv (by simp [ncAdjD])

theorem hasDerivAt_ncGinv (t : ℝ) : HasDerivAt ncGinv (ncGinvD t) t := by
  have h := (hasDerivAt_ncDen t).smul (hasDerivAt_ncAdj t)
  exact h

theorem hasDerivAt_jmat (t : ℝ) : HasDerivAt jmat (ncJD t) t := by
  have e : jmat = fun t => jA + t • jB + t ^ 2 • jC := funext jmat_eq
  rw [e]
  have h := ((hasDerivAt_const t jA).add ((hasDerivAt_id t).smul_const jB)).add
    ((hasDerivAt_pow 2 t).smul_const jC)
  exact h.congr_deriv (by simp [ncJD])

theorem contDiff_ncDen : ContDiff ℝ ∞ ncDen :=
  (contDiff_const.add ((contDiff_id.pow 2).div_const 4)).inv fun t => (ncDen_pos t).ne'

theorem contDiff_ncAdj : ContDiff ℝ ∞ ncAdj :=
  (contDiff_const.add (((contDiff_id.pow 2).div_const 2).smul contDiff_const)).sub
    ((contDiff_id.div_const 2).smul contDiff_const)

theorem contDiff_ncGinv : ContDiff ℝ ∞ ncGinv := contDiff_ncDen.smul contDiff_ncAdj

theorem contDiff_ncGam : ContDiff ℝ ∞ ncGam :=
  (contDiff_const.add ((contDiff_id.div_const 2).smul contDiff_const)).add
    (((contDiff_id.pow 2).div_const 2).smul contDiff_const)

theorem contDiff_ncGinvD : ContDiff ℝ ∞ ncGinvD := by
  have h : ContDiff ℝ ∞ fun t : ℝ => -(t / 2) / (1 + t ^ 2 / 4) ^ 2 :=
    (contDiff_id.div_const 2).neg.div
      ((contDiff_const.add ((contDiff_id.pow 2).div_const 4)).pow 2)
      fun t => (pow_pos (ncDen_pos t) 2).ne'
  exact (contDiff_ncDen.smul (contDiff_id.smul contDiff_const |>.sub contDiff_const)).add
    (h.smul contDiff_ncAdj)

theorem contDiff_jmat : ContDiff ℝ ∞ jmat := by
  have e : jmat = fun t => jA + t • jB + t ^ 2 • jC := funext jmat_eq
  rw [e]
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    ((contDiff_id.pow 2).smul contDiff_const)

theorem contDiff_ncJD : ContDiff ℝ ∞ ncJD :=
  contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)

end Deriv


/-! ## 4. The linearization at a smooth `η` -/

section Lin

/-- The leading coefficient `C(y) = Γ(η(y), 0)⁻¹` of the linearization. -/
def ncC (η : Section Euc4 sphere3) (y : sphere3.S) : Euc4 →L[ℝ] Euc4 := ncGinv (η y 2)

/-- Its inverse `C'(y) = Γ(η(y), 0)`. -/
def ncC' (η : Section Euc4 sphere3) (y : sphere3.S) : Euc4 →L[ℝ] Euc4 := ncGam (η y 2)

/-- The complex structure along `w = η`: `J(y) = J(η(y))`. -/
def ncJv (η : Section Euc4 sphere3) (y : sphere3.S) : Euc4 →L[ℝ] Euc4 := jR4.J (η y)

/-- **The zeroth-order term of the linearization**: for `t = η(y)₂`,
`Z_η(y) e = e₂ (DΓ⁻¹(t) ∂̄_J(η)(y) + ½ Γ⁻¹(t) DJ(t) dη(y) j)`. -/
def ncZ (η : Section Euc4 sphere3) (y : sphere3.S) : Euc4 →L[ℝ] E2 →L[ℝ] Euc4 :=
  (pr4 2).smulRight (ncGinvD (η y 2) ∘L sphere3.dbar jR4 η y +
    (1 / 2 : ℝ) • (ncGinv (η y 2) ∘L ncJD (η y 2) ∘L dForm (X := sphere3) η y ∘L sphere3.j.J y))

/-- **The linearization** `D₃f(η)ξ = C ∂̄_{J(η)} ξ + Z_η ξ`. -/
def ncLin (η ξ : Section Euc4 sphere3) : Form Euc4 sphere3 :=
  fun y => (ncC η y).comp (dbarVar (ncJv η) ξ y) + ncZ η y (ξ y)

variable {η ξ : Section Euc4 sphere3}

lemma tu_eq_dForm (η : Section Euc4 sphere3) (y : sphere3.S) :
    NodalSurface.Tu sphere3 η y = dForm (X := sphere3) η y := rfl

lemma tu_add_smul (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) (s : ℝ) (y : sphere3.S) :
    NodalSurface.Tu sphere3 (η + s • ξ) y =
      dForm (X := sphere3) η y + s • dForm (X := sphere3) ξ y :=
  (((hη y).mdifferentiableAt (by simp)).hasMFDerivAt.add
    (((hξ y).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul s)).mfderiv

/-- `f(η + sξ)(y)` in terms of `s`. -/
lemma ncF_add_smul (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) (y : sphere3.S) :
    (fun s : ℝ => ncF (η + s • ξ) y) = fun s => ncGinv (η y 2 + s * ξ y 2) ∘L
      ((1 / 2 : ℝ) • ((dForm (X := sphere3) η y + s • dForm (X := sphere3) ξ y) +
        jmat (η y 2 + s * ξ y 2) ∘L ((dForm (X := sphere3) η y + s • dForm (X := sphere3) ξ y) ∘L
          sphere3.j.J y))) := by
  funext s
  rw [ncF_apply]
  simp only [NodalSurface.dbar, tu_add_smul hη hξ s y, jR4_J_apply, Pi.add_apply, Pi.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- **The derivative of the section along a smooth direction** (Memoir p. 124, (4.29)): for
smooth `η`, `ξ` and every `y`, `d/ds f(η + sξ)(y)` at `s = 0` is `D₃f(η)ξ(y)`. -/
theorem hasDerivAt_ncF (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) (y : sphere3.S) :
    HasDerivAt (fun s : ℝ => ncF (η + s • ξ) y) (ncLin η ξ y) 0 := by
  rw [ncF_add_smul hη hξ y]
  set T := dForm (X := sphere3) η y
  set T' := dForm (X := sphere3) ξ y
  set j := sphere3.j.J y
  have hτ : HasDerivAt (fun s : ℝ => η y 2 + s * ξ y 2) (ξ y 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ y 2)).const_add (η y 2)
  have hG := (hasDerivAt_ncGinv (η y 2)).scomp_of_eq (0 : ℝ) hτ (by simp)
  have hK := (hasDerivAt_jmat (η y 2)).scomp_of_eq (0 : ℝ) hτ (by simp)
  have hL : HasDerivAt (fun s : ℝ => T + s • T') T' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const T').const_add T
  have hM := (hL.add (hK.clm_comp (hL.clm_comp (hasDerivAt_const (0 : ℝ) j)))).const_smul
    (1 / 2 : ℝ)
  have hF := hG.clm_comp hM
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, zero_mul, add_zero, zero_smul,
    ContinuousLinearMap.comp_zero] at hF
  refine hF.congr_deriv ?_
  ext v : 1
  simp only [ncLin, ncC, ncZ, ncJv, dbarVar, NodalSurface.dbar, tu_eq_dForm, jR4_J_apply,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, T, T', j, PiLp.proj_apply]
  module

end Lin


/-! ## 5. The linearization lies in the class of `GWMemoir.VarCoeffCRFredholm` -/

section Class

variable {η : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)

include hη in
theorem isSmoothMat_ncC : IsSmoothMat (ncC η) :=
  contDiff_ncGinv.comp_contMDiff ((pr4 2).contDiff.contMDiff.comp hη)

include hη in
theorem isSmoothMat_ncC' : IsSmoothMat (ncC' η) :=
  contDiff_ncGam.comp_contMDiff ((pr4 2).contDiff.contMDiff.comp hη)

theorem ncC'_ncC (y : sphere3.S) : (ncC' η y).comp (ncC η y) = ContinuousLinearMap.id ℝ Euc4 :=
  ncGam_ncGinv _

theorem ncC_ncC' (y : sphere3.S) : (ncC η y).comp (ncC' η y) = ContinuousLinearMap.id ℝ Euc4 :=
  ncGinv_ncGam _

/-- **`J(0) C = C J(η)`** along every `η`: the global conjugation needed by
`GWMemoir.VarCoeffCRFredholm` holds for this instance. -/
theorem ncC_conj (y : sphere3.S) : (jR4.J 0).comp (ncC η y) = (ncC η y).comp (ncJv η y) := by
  rw [jR4_J_zero]; exact ncGinv_conj _

lemma dForm_const' (e : Euc4) (y : sphere3.S) :
    dForm (X := sphere3) (fun _ : sphere3.S => e) y = 0 :=
  mfderiv_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, Euc4)) (c := e)

include hη in
/-- **`Z_η` is anti-linear** for `(j, J(0))`.  The section `f(η + s e)` is anti-linear for every
`s` (`ncF_anti`), so is its derivative in `s`, which is `Z_η e` (`hasDerivAt_ncF`). -/
theorem isAntiZ_ncZ : IsAntiZ (jR4.J 0) (ncZ η) := by
  intro y e v
  have hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ (fun _ : sphere3.S => e) := contMDiff_const
  have hF := hasDerivAt_ncF hη hξ y
  have hL : ncLin η (fun _ => e) y = ncZ η y e := by
    simp only [ncLin, dbarVar, dForm_const', ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, add_zero, smul_zero, zero_add]
  rw [hL] at hF
  have H1 := (hasDerivAt_const (0 : ℝ) (jR4.J 0)).clm_comp hF
  have H2 := (hF.clm_comp (hasDerivAt_const (0 : ℝ) (sphere3.j.J y))).neg
  have e1 : (fun s : ℝ => (jR4.J 0).comp (ncF (η + s • fun _ => e) y)) =
      fun s => -((ncF (η + s • fun _ => e) y).comp (sphere3.j.J y)) :=
    funext fun s => ncF_anti _ y
  rw [e1] at H1
  have hu := congrArg (fun L => L v) (H1.unique H2)
  simpa using hu

include hη in
/-- **`Z_η` is smooth in the disc charts.** -/
theorem isDiscSmooth_ncZ : IsDiscSmooth (ncZ η) := by
  intro c ε hε e w
  set F : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] Euc4 := fderiv ℝ fun p => η (sphere3.discPt c ε p)
  have hηd := contDiff_comp_discPt' hη c ε
  have hF : ContDiff ℝ ∞ F := (contDiff_infty_iff_fderiv.1 hηd).2
  have hm : ∀ p (w' : E2), dForm (X := sphere3) η (sphere3.discPt c ε p)
      (tangentCoordChange 𝓘(ℝ, E2) c (sphere3.discPt c ε p) (sphere3.discPt c ε p) w') =
        ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d)) := by
    intro p w'
    have hd : DifferentiableAt ℝ (fun p => η (sphere3.discPt c ε p)) p :=
      hηd.differentiable (by simp) _
    obtain ⟨-, h⟩ := mfderiv_of_disc (f := η) sphere3_chartsOnto hε.ne' hd
    have hexp := clm_E2_expand ((dForm (X := sphere3) η (sphere3.discPt c ε p)).comp
      (tangentCoordChange 𝓘(ℝ, E2) c (sphere3.discPt c ε p) (sphere3.discPt c ε p))) w'
    simp only [ContinuousLinearMap.comp_apply] at hexp
    rw [hexp]
    exact Finset.sum_congr rfl fun d _ => congrArg (w' d • ·) (h d)
  set g : ℝ × ℝ → ℝ := fun p => η (sphere3.discPt c ε p) 2
  have hg : ContDiff ℝ ∞ g := (pr4 2).contDiff.comp hηd
  set S : ℝ × ℝ → E2 → Euc4 := fun p w' => ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d))
  have heq : (fun p => ncZ η (sphere3.discPt c ε p) e (tangentCoordChange 𝓘(ℝ, E2) c
      (sphere3.discPt c ε p) (sphere3.discPt c ε p) w)) = fun p => e 2 •
        (ncGinvD (g p) ((1 / 2 : ℝ) • (S p w + jmat (g p) (S p (jMat c (sphere3.discPt c ε p) w)))) +
          (1 / 2 : ℝ) • ncGinv (g p) (ncJD (g p) (S p (jMat c (sphere3.discPt c ε p) w)))) := by
    funext p
    have hj := tcc_jMat (discPt_mem_source sphere3_chartsOnto c ε p) w
    simp only [ncZ, NodalSurface.dbar, tu_eq_dForm, ContinuousLinearMap.smulRight_apply,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, PiLp.proj_apply,
      jR4_J_apply, ← hj, hm, S, g]
  rw [heq]
  have hj : ContDiff ℝ ∞ fun p => jMat c (sphere3.discPt c ε p) w :=
    (contDiff_jMat sphere3_chartsOnto c ε).clm_apply contDiff_const
  have hS : ∀ {W : ℝ × ℝ → E2}, ContDiff ℝ ∞ W → ContDiff ℝ ∞ fun p => S p (W p) := fun hW =>
    ContDiff.sum fun d _ => ((EuclideanSpace.proj d : E2 →L[ℝ] ℝ).contDiff.comp hW).smul
      ((hF.clm_apply (contDiff_const (c := dir2 d))).const_smul (ε⁻¹ : ℝ))
  have h1 : ContDiff ℝ ∞ fun p => ncGinvD (g p) ((1 / 2 : ℝ) • (S p w +
      jmat (g p) (S p (jMat c (sphere3.discPt c ε p) w)))) :=
    (contDiff_ncGinvD.comp hg).clm_apply (((hS contDiff_const).add
      ((contDiff_jmat.comp hg).clm_apply (hS hj))).const_smul (1 / 2 : ℝ))
  have h2 : ContDiff ℝ ∞ fun p => ncGinv (g p) (ncJD (g p)
      (S p (jMat c (sphere3.discPt c ε p) w))) :=
    (contDiff_ncGinv.comp hg).clm_apply ((contDiff_ncJD.comp hg).clm_apply (hS hj))
  exact (h1.add (h2.const_smul (1 / 2 : ℝ))).const_smul (e 2)

end Class

end GWMemoir

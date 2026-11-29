import GWMemoir.NonconstProps

/-!
# The section at a nonconstant almost complex structure on a vector space: the class

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), (4.28)
(p. 124), Proposition 4.23 (1) (p. 118), on the surface `sphere3`, for a target `Q = E`, a
finite-dimensional real inner-product space, with the local addition `ex = +` and `Γ` the
complex transport of `ex`.

## The class of almost complex structures

`NcJData E` is the data

* a complex structure `J₀` on `E` (`J₀² = -1`);
* a smooth one-parameter subgroup `Φ : ℝ → GL(E)` (`Φ(a + t) = Φ(a) Φ(t)`, with a smooth
  inverse `Φ⁻¹`);
* a linear functional `λ : E → ℝ`;

and the almost complex structure is

  `J(w) = Φ(λ w) J₀ Φ(λ w)⁻¹`  (`NcJData.acs`).

The only further condition is that the transport `Γ(t) = ½ (1 - J_t J₀)`, `J_t = Φ(t) J₀ Φ(t)⁻¹`,
is invertible for every `t` (`isUnit_gam`).  Then for all `w`, `u`:

* `Γ(w, 0) = Γ(λ w)` (`gammaFlat_eq`), invertible, with smooth inverse `C(t) = Γ(t)⁻¹`;
* `J(a + t) = Φ(a) J_t Φ(a)⁻¹` (`Jt_add`), hence `Γ(w, u) = Φ(a) Γ(λ(w - u)) Φ(a)⁻¹` with
  `a = λ u` (`gam_add`): the transport is invertible at every pair of points.

`J` is nonconstant as soon as `Φ(t)` does not commute with `J₀`.  The structure `jR4` of
`GWMemoir.ComplexTransport` is in the class (`Φ(a) = 1 + aN`, `N² = 0`; `ncJ_jR4_acs` in
`GWMemoir.NcJWitness`); a witness on `ℝ²` with `Φ(a) = diag(eᵃ, e⁻ᵃ)`, for which `J` is not
constant, is `ncJ_hyp` there.

## The section at the centre `u ≡ 0`

`F η = Γ(η, 0)⁻¹ ∂̄_J(η)` (`NcJData.F`) takes values in the fibre at `0` (`F_mem`).  Its
derivative along a smooth `ξ` at a smooth `η` is `C ∂̄_{J(η)} ξ + Z_η ξ` (`hasDerivAt_F`) with
`Z_η e = λ(e) (C'(t) ∂̄_J η + ½ C(t) J'(t) dη j)`, `t = λ η`; `Z_η` is smooth in the disc charts
and anti-linear, and `J₀ C = C J(η)`.  So the linearization is the operator `dbarCR` of
`GWMemoir.VarCoeffCRFredholm` (`D3`), sc-Fredholm of index `dim E` (`D3_isScFredholm`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-- **The data of the class**: `J(w) = Φ(λ w) J₀ Φ(λ w)⁻¹` with `Φ` a smooth one-parameter
subgroup of `GL(E)`, `λ` a linear functional, and `Γ(t) = ½ (1 - J_t J₀)` invertible for all
`t`. -/
structure NcJData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- The complex structure at the origin. -/
  J0 : E →L[ℝ] E
  J0_sq : J0 ∘L J0 = -ContinuousLinearMap.id ℝ E
  /-- The frame. -/
  Phi : ℝ → E →L[ℝ] E
  /-- Its inverse. -/
  PhiInv : ℝ → E →L[ℝ] E
  contDiff_Phi : ContDiff ℝ ∞ Phi
  contDiff_PhiInv : ContDiff ℝ ∞ PhiInv
  PhiInv_Phi : ∀ a, PhiInv a ∘L Phi a = ContinuousLinearMap.id ℝ E
  Phi_PhiInv : ∀ a, Phi a ∘L PhiInv a = ContinuousLinearMap.id ℝ E
  Phi_add : ∀ a t, Phi (a + t) = Phi a ∘L Phi t
  /-- The direction in which `J` varies. -/
  lam : E →L[ℝ] ℝ
  isUnit_gam : ∀ t, IsUnit ((1 / 2 : ℝ) •
    (ContinuousLinearMap.id ℝ E - (Phi t ∘L J0 ∘L PhiInv t) ∘L J0))

namespace NcJData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcJData E)

/-! ## 1. The complex structures `J_t` -/

section Basic

/-- `J_t = Φ(t) J₀ Φ(t)⁻¹`. -/
def Jt (t : ℝ) : E →L[ℝ] E := D.Phi t ∘L D.J0 ∘L D.PhiInv t

lemma PhiInv_Phi_apply (a : ℝ) (x : E) : D.PhiInv a (D.Phi a x) = x :=
  congrArg (fun L : E →L[ℝ] E => L x) (D.PhiInv_Phi a)

lemma Phi_PhiInv_apply (a : ℝ) (x : E) : D.Phi a (D.PhiInv a x) = x :=
  congrArg (fun L : E →L[ℝ] E => L x) (D.Phi_PhiInv a)

lemma J0_J0_apply (x : E) : D.J0 (D.J0 x) = -x := by
  have := congrArg (fun L : E →L[ℝ] E => L x) D.J0_sq
  simpa using this

theorem Phi_zero : D.Phi 0 = ContinuousLinearMap.id ℝ E := by
  have h := D.Phi_add 0 0
  rw [add_zero] at h
  ext1 x
  have e := congrArg (fun L : E →L[ℝ] E => D.PhiInv 0 (L x)) h
  simp only [ContinuousLinearMap.comp_apply, PhiInv_Phi_apply] at e
  exact e.symm

theorem PhiInv_zero : D.PhiInv 0 = ContinuousLinearMap.id ℝ E := by
  have h := D.PhiInv_Phi 0
  rwa [Phi_zero, ContinuousLinearMap.comp_id] at h

theorem PhiInv_add (a t : ℝ) : D.PhiInv (a + t) = D.PhiInv t ∘L D.PhiInv a := by
  ext1 x
  have h : D.Phi (a + t) (D.PhiInv t (D.PhiInv a x)) = x := by
    rw [D.Phi_add]
    simp only [ContinuousLinearMap.comp_apply, Phi_PhiInv_apply]
  have := congrArg (D.PhiInv (a + t)) h
  rw [PhiInv_Phi_apply] at this
  exact this.symm

theorem Jt_zero : D.Jt 0 = D.J0 := by
  rw [Jt, Phi_zero, PhiInv_zero, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

theorem Jt_sq (t : ℝ) : D.Jt t ∘L D.Jt t = -ContinuousLinearMap.id ℝ E := by
  ext1 x
  simp only [Jt, ContinuousLinearMap.comp_apply, PhiInv_Phi_apply, J0_J0_apply, map_neg,
    Phi_PhiInv_apply, neg_apply, ContinuousLinearMap.id_apply]

lemma Jt_Jt_apply (t : ℝ) (x : E) : D.Jt t (D.Jt t x) = -x := by
  have := congrArg (fun L : E →L[ℝ] E => L x) (D.Jt_sq t)
  simpa using this

/-- **`J(a + t) = Φ(a) J_t Φ(a)⁻¹`.** -/
theorem Jt_add (a t : ℝ) : D.Jt (a + t) = D.Phi a ∘L D.Jt t ∘L D.PhiInv a := by
  rw [Jt, Jt, D.Phi_add, D.PhiInv_add]
  ext1 x
  simp only [ContinuousLinearMap.comp_apply]

lemma Jt_eq (t : ℝ) : D.Jt t = D.Phi t ∘L D.J0 ∘L D.PhiInv t := rfl

/-- `Φ(a)⁻¹ J(a + t) = J_t Φ(a)⁻¹`. -/
lemma PhiInv_Jt_add (a t : ℝ) (x : E) : D.PhiInv a (D.Jt (a + t) x) = D.Jt t (D.PhiInv a x) := by
  rw [Jt_add]
  simp only [ContinuousLinearMap.comp_apply, PhiInv_Phi_apply]

/-- `J(a) Φ(a) = Φ(a) J₀`. -/
lemma Jt_Phi (a : ℝ) (x : E) : D.Jt a (D.Phi a x) = D.Phi a (D.J0 x) := by
  simp only [Jt, ContinuousLinearMap.comp_apply, PhiInv_Phi_apply]

/-- `Φ(a)⁻¹ J(a) = J₀ Φ(a)⁻¹`. -/
lemma PhiInv_Jt (a : ℝ) (x : E) : D.PhiInv a (D.Jt a x) = D.J0 (D.PhiInv a x) := by
  simp only [Jt, ContinuousLinearMap.comp_apply, PhiInv_Phi_apply]

theorem contDiff_Jt : ContDiff ℝ ∞ D.Jt :=
  D.contDiff_Phi.clm_comp (contDiff_const.clm_comp D.contDiff_PhiInv)

/-- **The almost complex structure** `J(w) = Φ(λ w) J₀ Φ(λ w)⁻¹` on `E`. -/
def acs : AlmostComplexStructure E E where
  J w := D.Jt (D.lam w)
  sq w := D.Jt_sq _
  smooth x₀ := by
    rw [inTangentCoordinates_model_space]
    exact (D.contDiff_Jt.comp D.lam.contDiff).contMDiff.contMDiffAt

lemma acs_J (w : E) : D.acs.J w = D.Jt (D.lam w) := rfl

lemma acs_J_zero : D.acs.J 0 = D.J0 := by rw [acs_J, map_zero, Jt_zero]

end Basic

/-! ## 2. The transport `Γ(t) = ½ (1 - J_t J₀)` and its inverse -/

section Gamma

/-- `Γ(t) = ½ (1 - J_t J₀)`, the transport `Γ(w, 0)` at `t = λ w`. -/
def gam (t : ℝ) : E →L[ℝ] E := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E - D.Jt t ∘L D.J0)

/-- `C(t) = Γ(t)⁻¹`. -/
def C (t : ℝ) : E →L[ℝ] E := Ring.inverse (D.gam t)

/-- **`Γ(w, 0) = Γ(λ w)`.** -/
theorem gammaFlat_eq (w : E) : gammaFlat D.acs w 0 = D.gam (D.lam w) := by
  simp only [gammaFlat, complexPart, gam, acs_J, map_zero, Jt_zero, ContinuousLinearMap.id_comp]

lemma isUnit_gam' (t : ℝ) : IsUnit (D.gam t) := D.isUnit_gam t

theorem C_gam (t : ℝ) : D.C t ∘L D.gam t = ContinuousLinearMap.id ℝ E :=
  Ring.inverse_mul_cancel _ (D.isUnit_gam t)

theorem gam_C (t : ℝ) : D.gam t ∘L D.C t = ContinuousLinearMap.id ℝ E :=
  Ring.mul_inverse_cancel _ (D.isUnit_gam t)

lemma C_gam_apply (t : ℝ) (x : E) : D.C t (D.gam t x) = x :=
  congrArg (fun L : E →L[ℝ] E => L x) (D.C_gam t)

lemma gam_C_apply (t : ℝ) (x : E) : D.gam t (D.C t x) = x :=
  congrArg (fun L : E →L[ℝ] E => L x) (D.gam_C t)

theorem gam_zero : D.gam 0 = ContinuousLinearMap.id ℝ E := by
  ext1 x
  simp only [gam, Jt_zero, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, J0_J0_apply, ContinuousLinearMap.id_apply]
  module

theorem C_zero : D.C 0 = ContinuousLinearMap.id ℝ E := by
  have h := D.C_gam 0
  rwa [gam_zero, ContinuousLinearMap.comp_id] at h

theorem contDiff_gam : ContDiff ℝ ∞ D.gam :=
  (contDiff_const.sub (D.contDiff_Jt.clm_comp contDiff_const)).const_smul _

theorem contDiff_C : ContDiff ℝ ∞ D.C := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨u, hu⟩ := D.isUnit_gam t
  have := contDiffAt_ringInverse ℝ (n := ∞) u
  have hu' : (u : E →L[ℝ] E) = D.gam t := hu
  rw [hu'] at this
  exact this.comp t D.contDiff_gam.contDiffAt

/-- `Γ(t) J₀ = J_t Γ(t)`. -/
lemma gam_J0 (t : ℝ) (x : E) : D.gam t (D.J0 x) = D.Jt t (D.gam t x) := by
  simp only [gam, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, J0_J0_apply, map_smul,
    map_sub, Jt_Jt_apply, map_neg]
  module

/-- **`C(t) = Γ(t)⁻¹` conjugates `J_t` to `J₀`**: `J₀ C(t) = C(t) J_t`. -/
theorem C_conj (t : ℝ) : D.J0 ∘L D.C t = D.C t ∘L D.Jt t := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply]
  rw [← C_gam_apply D t (D.J0 (D.C t x)), gam_J0, gam_C_apply]

lemma C_conj_apply (t : ℝ) (x : E) : D.J0 (D.C t x) = D.C t (D.Jt t x) :=
  congrArg (fun L : E →L[ℝ] E => L x) (D.C_conj t)

/-- **The transport at a pair of points**: `½ (1 - J(a + t) J(a)) = Φ(a) Γ(t) Φ(a)⁻¹`. -/
theorem gam_add (a t : ℝ) :
    (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E - D.Jt (a + t) ∘L D.Jt a) =
      D.Phi a ∘L D.gam t ∘L D.PhiInv a := by
  ext1 x
  rw [Jt_add]
  simp only [gam, Jt, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, map_sub,
    PhiInv_Phi_apply, Phi_PhiInv_apply]

/-- `Γ(u + η, u) = Φ(λu) Γ(λη) Φ(λu)⁻¹`. -/
theorem gammaFlat_add (w e : E) :
    gammaFlat D.acs (w + e) w = D.Phi (D.lam w) ∘L D.gam (D.lam e) ∘L D.PhiInv (D.lam w) := by
  rw [← gam_add]
  simp only [gammaFlat, complexPart, acs_J, map_add, ContinuousLinearMap.id_comp]

/-- **`Γ(w, u)` is invertible for all `w`, `u`.** -/
theorem isUnit_gammaFlat (w u : E) : IsUnit (gammaFlat D.acs w u) := by
  have e : w = u + (w - u) := by abel
  rw [e, gammaFlat_add]
  obtain ⟨g, hg⟩ := D.isUnit_gam (D.lam (w - u))
  refine ⟨⟨D.Phi (D.lam u) ∘L D.gam (D.lam (w - u)) ∘L D.PhiInv (D.lam u),
    D.Phi (D.lam u) ∘L D.C (D.lam (w - u)) ∘L D.PhiInv (D.lam u), ?_, ?_⟩, rfl⟩ <;>
  · ext1 x
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, PhiInv_Phi_apply,
      C_gam_apply, gam_C_apply, Phi_PhiInv_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]

/-- The derivative `C'(t)`. -/
def CD (t : ℝ) : E →L[ℝ] E := deriv D.C t

/-- The derivative `J'(t)`. -/
def JD (t : ℝ) : E →L[ℝ] E := deriv D.Jt t

theorem hasDerivAt_C (t : ℝ) : HasDerivAt D.C (D.CD t) t :=
  ((D.contDiff_C.differentiable (by simp)) t).hasDerivAt

theorem hasDerivAt_Jt (t : ℝ) : HasDerivAt D.Jt (D.JD t) t :=
  ((D.contDiff_Jt.differentiable (by simp)) t).hasDerivAt

theorem contDiff_CD : ContDiff ℝ ∞ D.CD := D.contDiff_C.iterate_deriv 1

theorem contDiff_JD : ContDiff ℝ ∞ D.JD := D.contDiff_Jt.iterate_deriv 1

end Gamma

/-! ## 3. The section at the centre `u ≡ 0` -/

section Sec

/-- **The filled section in the chart** (Memoir (4.2), p. 102; (4.28), p. 124) at the centre
`u ≡ 0` of `Q = E`: `f(η)(y) = Γ(η(y), 0)⁻¹ ∂̄_J(η)(y)`, `Γ` the complex transport of `ex = +`. -/
def F (η : Section E sphere3) : Form E sphere3 :=
  fun y => Ring.inverse (gammaFlat D.acs (η y) 0) ∘L sphere3.dbar D.acs η y

lemma F_apply (η : Section E sphere3) (y : sphere3.S) :
    D.F η y = D.C (D.lam (η y)) ∘L sphere3.dbar D.acs η y := by
  rw [F, gammaFlat_eq]; rfl

/-- `Γ(w, 0)` is the transport of the local addition `ex = +` at `p = 0`, `v = w`. -/
theorem transport_zero (w : E) :
    (modelLocalAddition E).transport D.acs 0 w = gammaFlat D.acs w 0 := by
  rw [modelLocalAddition_transport, zero_add]; rfl

/-- **`f(η)(y)` lies in the fibre at `0`**: it is anti-linear for `(j, J₀)`. -/
theorem F_mem (η : Section E sphere3) (y : sphere3.S) :
    D.F η y ∈ sphere3.antiLinearForms D.acs 0 y := by
  have h := (NodalSurface.mem_antiLinearForms D.acs sphere3).1
    (NodalSurface.dbar_mem_antiLinearForms D.acs sphere3 η y)
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  rw [F_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, acs_J_zero,
    C_conj_apply, ← acs_J, h, map_neg]

theorem F_anti (η : Section E sphere3) (y : sphere3.S) :
    D.J0 ∘L D.F η y = -(D.F η y ∘L sphere3.j.J y) := by
  ext v : 1
  have := (NodalSurface.mem_antiLinearForms D.acs sphere3).1 (D.F_mem η y) v
  rw [acs_J_zero] at this
  exact this

lemma dForm_const (e : E) (y : sphere3.S) :
    dForm (X := sphere3) (fun _ : sphere3.S => e) y = 0 :=
  mfderiv_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E)) (c := e)

lemma tu_eq_dForm (η : Section E sphere3) (y : sphere3.S) :
    NodalSurface.Tu sphere3 η y = dForm (X := sphere3) η y := rfl

lemma dbar_zero (y : sphere3.S) : sphere3.dbar D.acs (0 : Section E sphere3) y = 0 := by
  have h : NodalSurface.Tu sphere3 (0 : Section E sphere3) y = 0 :=
    mfderiv_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E)) (c := (0 : E))
  simp [NodalSurface.dbar, h]

/-- At the centre, `f(0) = 0`. -/
theorem F_zero : D.F 0 = 0 := by
  funext y
  rw [F_apply, dbar_zero, ContinuousLinearMap.comp_zero]; rfl

end Sec

/-! ## 4. The linearization at a smooth `η` -/

section Lin

/-- The leading coefficient `C(y) = Γ(η(y), 0)⁻¹`. -/
def Cv (η : Section E sphere3) (y : sphere3.S) : E →L[ℝ] E := D.C (D.lam (η y))

/-- Its inverse `Γ(η(y), 0)`. -/
def Cv' (η : Section E sphere3) (y : sphere3.S) : E →L[ℝ] E := D.gam (D.lam (η y))

/-- The complex structure along `η`: `J(η(y))`. -/
def Jv (η : Section E sphere3) (y : sphere3.S) : E →L[ℝ] E := D.acs.J (η y)

/-- **The zeroth-order term of the linearization**: for `t = λ(η(y))`,
`Z_η(y) e = λ(e) (C'(t) ∂̄_J(η)(y) + ½ C(t) J'(t) dη(y) j)`. -/
def Z (η : Section E sphere3) (y : sphere3.S) : E →L[ℝ] E2 →L[ℝ] E :=
  D.lam.smulRight (D.CD (D.lam (η y)) ∘L sphere3.dbar D.acs η y +
    (1 / 2 : ℝ) • (D.C (D.lam (η y)) ∘L D.JD (D.lam (η y)) ∘L dForm (X := sphere3) η y ∘L
      sphere3.j.J y))

/-- **The linearization** `D₃f(η)ξ = C ∂̄_{J(η)} ξ + Z_η ξ`. -/
def Lin (η ξ : Section E sphere3) : Form E sphere3 :=
  fun y => (D.Cv η y).comp (dbarVar (D.Jv η) ξ y) + D.Z η y (ξ y)

variable {η ξ : Section E sphere3}

lemma tu_add_smul (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η)
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (s : ℝ) (y : sphere3.S) :
    NodalSurface.Tu sphere3 (η + s • ξ) y =
      dForm (X := sphere3) η y + s • dForm (X := sphere3) ξ y :=
  (((hη y).mdifferentiableAt (by simp)).hasMFDerivAt.add
    (((hξ y).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul s)).mfderiv

/-- `f(η + sξ)(y)` in terms of `s`. -/
lemma F_add_smul (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η)
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (y : sphere3.S) :
    (fun s : ℝ => D.F (η + s • ξ) y) = fun s => D.C (D.lam (η y) + s * D.lam (ξ y)) ∘L
      ((1 / 2 : ℝ) • ((dForm (X := sphere3) η y + s • dForm (X := sphere3) ξ y) +
        D.Jt (D.lam (η y) + s * D.lam (ξ y)) ∘L
          ((dForm (X := sphere3) η y + s • dForm (X := sphere3) ξ y) ∘L sphere3.j.J y))) := by
  funext s
  rw [F_apply]
  simp only [NodalSurface.dbar, tu_add_smul hη hξ s y, acs_J, Pi.add_apply, Pi.smul_apply,
    map_add, map_smul, smul_eq_mul]

/-- **The derivative of the section along a smooth direction** (Memoir p. 124, (4.29)): for
smooth `η`, `ξ` and every `y`, `d/ds f(η + sξ)(y)` at `s = 0` is `D₃f(η)ξ(y)`. -/
theorem hasDerivAt_F (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η)
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (y : sphere3.S) :
    HasDerivAt (fun s : ℝ => D.F (η + s • ξ) y) (D.Lin η ξ y) 0 := by
  rw [F_add_smul D hη hξ y]
  set T := dForm (X := sphere3) η y
  set T' := dForm (X := sphere3) ξ y
  set j := sphere3.j.J y
  have hτ : HasDerivAt (fun s : ℝ => D.lam (η y) + s * D.lam (ξ y)) (D.lam (ξ y)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (D.lam (ξ y))).const_add (D.lam (η y))
  have hG := (D.hasDerivAt_C (D.lam (η y))).scomp_of_eq (0 : ℝ) hτ (by simp)
  have hK := (D.hasDerivAt_Jt (D.lam (η y))).scomp_of_eq (0 : ℝ) hτ (by simp)
  have hL : HasDerivAt (fun s : ℝ => T + s • T') T' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const T').const_add T
  have hM := (hL.add (hK.clm_comp (hL.clm_comp (hasDerivAt_const (0 : ℝ) j)))).const_smul
    (1 / 2 : ℝ)
  have hF := hG.clm_comp hM
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, zero_mul, add_zero, zero_smul,
    ContinuousLinearMap.comp_zero] at hF
  refine hF.congr_deriv ?_
  ext v : 1
  simp only [Lin, Cv, Z, Jv, dbarVar, NodalSurface.dbar, tu_eq_dForm, acs_J,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, T, T', j]
  module

end Lin

/-! ## 5. The linearization lies in the class of `GWMemoir.VarCoeffCRFredholm` -/

section Class

variable {η : Section E sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η)

include hη in
theorem isSmoothMat_Cv : IsSmoothMat (D.Cv η) :=
  D.contDiff_C.comp_contMDiff (D.lam.contDiff.contMDiff.comp hη)

include hη in
theorem isSmoothMat_Cv' : IsSmoothMat (D.Cv' η) :=
  D.contDiff_gam.comp_contMDiff (D.lam.contDiff.contMDiff.comp hη)

theorem Cv'_Cv (y : sphere3.S) : (D.Cv' η y).comp (D.Cv η y) = ContinuousLinearMap.id ℝ E :=
  D.gam_C _

theorem Cv_Cv' (y : sphere3.S) : (D.Cv η y).comp (D.Cv' η y) = ContinuousLinearMap.id ℝ E :=
  D.C_gam _

/-- **`J₀ C = C J(η)`** along every `η`. -/
theorem Cv_conj (y : sphere3.S) : (D.acs.J 0).comp (D.Cv η y) = (D.Cv η y).comp (D.Jv η y) := by
  rw [acs_J_zero]; exact D.C_conj _

include hη in
/-- **`Z_η` is anti-linear** for `(j, J₀)`, by uniqueness of derivatives: `f(η + s e)` is
anti-linear for every `s`. -/
theorem isAntiZ : IsAntiZ (D.acs.J 0) (D.Z η) := by
  intro y e v
  have hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun _ : sphere3.S => e) := contMDiff_const
  have hF := D.hasDerivAt_F hη hξ y
  have hL : D.Lin η (fun _ => e) y = D.Z η y e := by
    simp only [Lin, dbarVar, dForm_const, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, add_zero, smul_zero, zero_add]
  rw [hL] at hF
  have H1 := (hasDerivAt_const (0 : ℝ) (D.acs.J 0)).clm_comp hF
  have H2 := (hF.clm_comp (hasDerivAt_const (0 : ℝ) (sphere3.j.J y))).neg
  have e1 : (fun s : ℝ => (D.acs.J 0).comp (D.F (η + s • fun _ => e) y)) =
      fun s => -((D.F (η + s • fun _ => e) y).comp (sphere3.j.J y)) :=
    funext fun s => by rw [acs_J_zero]; exact D.F_anti _ y
  rw [e1] at H1
  have hu := congrArg (fun L => L v) (H1.unique H2)
  simpa using hu

include hη in
/-- **`Z_η` is smooth in the disc charts.** -/
theorem isDiscSmooth_Z : IsDiscSmooth (D.Z η) := by
  intro c ε hε e w
  set F : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E := fderiv ℝ fun p => η (sphere3.discPt c ε p)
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
  set g : ℝ × ℝ → ℝ := fun p => D.lam (η (sphere3.discPt c ε p))
  have hg : ContDiff ℝ ∞ g := D.lam.contDiff.comp hηd
  set S : ℝ × ℝ → E2 → E := fun p w' => ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d))
  have heq : (fun p => D.Z η (sphere3.discPt c ε p) e (tangentCoordChange 𝓘(ℝ, E2) c
      (sphere3.discPt c ε p) (sphere3.discPt c ε p) w)) = fun p => D.lam e •
        (D.CD (g p) ((1 / 2 : ℝ) • (S p w + D.Jt (g p) (S p (jMat c (sphere3.discPt c ε p) w)))) +
          (1 / 2 : ℝ) • D.C (g p) (D.JD (g p) (S p (jMat c (sphere3.discPt c ε p) w)))) := by
    funext p
    have hj := tcc_jMat (discPt_mem_source sphere3_chartsOnto c ε p) w
    simp only [Z, NodalSurface.dbar, tu_eq_dForm, ContinuousLinearMap.smulRight_apply,
      add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul, acs_J, ← hj, hm, S, g]
  rw [heq]
  have hj : ContDiff ℝ ∞ fun p => jMat c (sphere3.discPt c ε p) w :=
    (contDiff_jMat sphere3_chartsOnto c ε).clm_apply contDiff_const
  have hS : ∀ {W : ℝ × ℝ → E2}, ContDiff ℝ ∞ W → ContDiff ℝ ∞ fun p => S p (W p) := fun hW =>
    ContDiff.sum fun d _ => ((EuclideanSpace.proj d : E2 →L[ℝ] ℝ).contDiff.comp hW).smul
      ((hF.clm_apply (contDiff_const (c := dir2 d))).const_smul (ε⁻¹ : ℝ))
  have h1 : ContDiff ℝ ∞ fun p => D.CD (g p) ((1 / 2 : ℝ) • (S p w +
      D.Jt (g p) (S p (jMat c (sphere3.discPt c ε p) w)))) :=
    (D.contDiff_CD.comp hg).clm_apply (((hS contDiff_const).add
      ((D.contDiff_Jt.comp hg).clm_apply (hS hj))).const_smul (1 / 2 : ℝ))
  have h2 : ContDiff ℝ ∞ fun p => D.C (g p) (D.JD (g p)
      (S p (jMat c (sphere3.discPt c ε p) w))) :=
    (D.contDiff_C.comp hg).clm_apply ((D.contDiff_JD.comp hg).clm_apply (hS hj))
  exact (h1.add (h2.const_smul (1 / 2 : ℝ))).const_smul (D.lam e)

end Class

/-! ## 6. The linearization as an sc-operator -/

section Op

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {η : Section E sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η)

/-- **The linearization `D₃f(η)` as an sc-operator** `H^{3,δ₀}_c(S², u*TQ) → H^{2,δ₀}`:
`ξ ↦ C ∂̄_{J(η)} ξ + Z_η ξ`, `C = Γ(η, 0)⁻¹`. -/
def D3 : ScOperator (secSc A δ h0 hmono) (fibSc D.acs A δ h0 hmono) :=
  dbarCR D.acs G δ h0 hmono (D.isSmoothMat_Cv hη) (D.isSmoothMat_Cv' hη) (D.Cv'_Cv (η := η))
    (D.Cv_Cv' (η := η)) (D.isDiscSmooth_Z hη) (D.isAntiZ hη)

/-- **`D₃f(η)` represents the derivative of `f` at `η`** along smooth directions. -/
theorem isFormRep_D3 {ξ : Section E sphere3} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) :
    IsFormRep (D.Lin η ξ) (D.D3 G δ h0 hmono hη 0
      ⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩).1 :=
  isFormRep_varCR_dbar D.acs G δ h0 hmono (D.isSmoothMat_Cv hη) (D.isSmoothMat_Cv' hη)
    (D.Cv'_Cv (η := η)) (D.Cv_Cv' (η := η)) (D.isDiscSmooth_Z hη) (D.isAntiZ hη) D.Cv_conj hξ

/-- **`D₃f(η)` is sc-Fredholm of index `dim E`** (Memoir Proposition 4.23 (1), p. 118, with the
index `2n + 2c₁(u*TQ) = dim E` of Theorem 4.6, p. 101, `u*TQ` trivial), every level map is
Fredholm of index `dim E`, and it is regularizing. -/
theorem D3_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (D.D3 G δ h0 hmono hη) ∧
      scIndex (D.D3 G δ h0 hmono hη) = Module.finrank ℝ E ∧
      (∀ m, (D.D3 G δ h0 hmono hη m).IsFredholm ∧
        fredholmIndex (D.D3 G δ h0 hmono hη m) = Module.finrank ℝ E) ∧
      (D.D3 G δ h0 hmono hη).IsRegularizing :=
  dbarCR_isScFredholm D.acs G δ h0 hmono (D.isSmoothMat_Cv hη) (D.isSmoothMat_Cv' hη)
    (D.Cv'_Cv (η := η)) (D.Cv_Cv' (η := η)) (D.isDiscSmooth_Z hη) (D.isAntiZ hη) hδ

end Op

end NcJData

end GWMemoir

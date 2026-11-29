import GWMemoir.NcMap

/-!
# The section at an arbitrary smooth centre: the transport and the fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), (4.28)
(p. 124), for `sphere3`, `Q = ℝ⁴`, `J = jR4`, `ex = +` and an arbitrary centre `u`, with no
condition on `u₂`.

`jR4` is `J(y) = Φ_{y₂} J₀ Φ_{y₂}⁻¹` with `Φ_a = 1 + aN`, `N(v) = (0, 0, v₁, v₀)` (`vcN`), and
`Φ_{a+t} = Φ_a Φ_t`.  Hence, with `a = u₂(y)` and `t = η₂(y)`:

* `ncMap_jmat_conj`: `J(a + t) = Φ_a J(t) Φ_a⁻¹`;
* **`ncMap_gammaFlat_eq`**: `Γ(u + η, u) = Φ_a Γ(η, 0) Φ_a⁻¹`;
* **`ncMap_isUnit_gammaFlat`**: `Γ(u + η, u)` is invertible for every `u`, `η`, `y`;
* **`ncMapF_mem_general`**: `f_u(η)(y)` is anti-linear for `(j, J(u(y)))`, so `f_u` takes values
  in the fibre at `u`, for every centre `u`;
* **`ncMapF_general_eq`**: `f_u(η)(y) = Φ_a Γ(η,0)⁻¹ Φ_a⁻¹ ∂̄_J(u + η)(y)`.  So, in the frame
  `Φ_{u₂}` of the fibre, `Φ_a⁻¹ f_u(η) = Γ(η,0)⁻¹ ½(Φ_a⁻¹ dw + J(η₂) Φ_a⁻¹ dw j)`, `w = u + η`:
  the frozen operator of `GWMemoir.NcRegular` applied to `Φ_a⁻¹ dw` in place of `dη`.  When
  `a ≡ 0` this is `f_0(u + η)` (`ncMapF_eq`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-- `Φ_a = 1 + aN`. -/
def ncMap_Phi (a : ℝ) : Euc4 →L[ℝ] Euc4 := ContinuousLinearMap.id ℝ Euc4 + a • vcN

/-- `Φ_a⁻¹ = 1 − aN`. -/
def ncMap_PhiInv (a : ℝ) : Euc4 →L[ℝ] Euc4 := ContinuousLinearMap.id ℝ Euc4 - a • vcN

lemma ncMap_Phi_apply (a : ℝ) (v : Euc4) (i : Fin 4) :
    ncMap_Phi a v i = ![v 0, v 1, v 2 + a * v 1, v 3 + a * v 0] i := by
  simp only [ncMap_Phi, add_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, vcN_apply]
  fin_cases i <;> simp

lemma ncMap_PhiInv_apply (a : ℝ) (v : Euc4) (i : Fin 4) :
    ncMap_PhiInv a v i = ![v 0, v 1, v 2 - a * v 1, v 3 - a * v 0] i := by
  simp only [ncMap_PhiInv, sub_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, vcN_apply]
  fin_cases i <;> simp

theorem ncMap_Phi_PhiInv (a : ℝ) :
    ncMap_Phi a ∘L ncMap_PhiInv a = ContinuousLinearMap.id ℝ Euc4 := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ncMap_Phi_apply]
  fin_cases i <;> simp [ncMap_PhiInv_apply]

theorem ncMap_PhiInv_Phi (a : ℝ) :
    ncMap_PhiInv a ∘L ncMap_Phi a = ContinuousLinearMap.id ℝ Euc4 := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ncMap_PhiInv_apply]
  fin_cases i <;> simp [ncMap_Phi_apply]

/-- **`J(a + t) = Φ_a J(t) Φ_a⁻¹`.** -/
theorem ncMap_jmat_conj (a t : ℝ) :
    jmat (a + t) = ncMap_Phi a ∘L jmat t ∘L ncMap_PhiInv a := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ncMap_Phi_apply, jmat_apply]
  fin_cases i <;> simp [ncMap_PhiInv_apply] <;> ring

/-- **`Γ(w, p) = Φ_{p₂} Γ(w − p, 0) Φ_{p₂}⁻¹`.** -/
theorem ncMap_gammaFlat_eq (w p : Euc4) :
    gammaFlat jR4 w p = ncMap_Phi (p 2) ∘L ncGam (w 2 - p 2) ∘L ncMap_PhiInv (p 2) := by
  ext v i
  simp only [gammaFlat, complexPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, jR4_J_apply,
    ncMap_Phi_apply]
  fin_cases i <;> simp [jmat_apply, ncGam_apply, ncMap_PhiInv_apply] <;> ring

lemma ncMap_PhiInv_Phi_apply (a : ℝ) (x : Euc4) : ncMap_PhiInv a (ncMap_Phi a x) = x :=
  congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) (ncMap_PhiInv_Phi a)

lemma ncMap_Phi_PhiInv_apply (a : ℝ) (x : Euc4) : ncMap_Phi a (ncMap_PhiInv a x) = x :=
  congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) (ncMap_Phi_PhiInv a)

lemma ncMap_ncGam_ncGinv_apply (t : ℝ) (x : Euc4) : ncGam t (ncGinv t x) = x :=
  congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) (ncGam_ncGinv t)

lemma ncMap_ncGinv_ncGam_apply (t : ℝ) (x : Euc4) : ncGinv t (ncGam t x) = x :=
  congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) (ncGinv_ncGam t)

/-- `Γ(w, p)` as a unit, with inverse `Φ_{p₂} Γ(w − p, 0)⁻¹ Φ_{p₂}⁻¹`. -/
def ncMap_gammaUnit (w p : Euc4) : (Euc4 →L[ℝ] Euc4)ˣ where
  val := gammaFlat jR4 w p
  inv := ncMap_Phi (p 2) ∘L ncGinv (w 2 - p 2) ∘L ncMap_PhiInv (p 2)
  val_inv := by
    rw [ncMap_gammaFlat_eq]
    ext1 v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ncMap_PhiInv_Phi_apply, ncMap_ncGam_ncGinv_apply, ncMap_Phi_PhiInv_apply]
    rfl
  inv_val := by
    rw [ncMap_gammaFlat_eq]
    ext1 v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ncMap_PhiInv_Phi_apply, ncMap_ncGinv_ncGam_apply, ncMap_Phi_PhiInv_apply]
    rfl

/-- **`Γ(u + η, u)` is invertible for every centre**. -/
theorem ncMap_isUnit_gammaFlat (w p : Euc4) : IsUnit (gammaFlat jR4 w p) :=
  (ncMap_gammaUnit w p).isUnit

/-- **`f_u` takes values in the fibre at `u`, for every centre `u`**: `f_u(η)(y)` is anti-linear
for `(j, J(u(y)))`. -/
theorem ncMapF_mem_general (u η : Section Euc4 sphere3) (y : sphere3.S) :
    ncMapF u η y ∈ sphere3.antiLinearForms jR4 (u y) y :=
  ncMapF_mem_of_isUnit u η y (ncMap_isUnit_gammaFlat _ _)

/-- **The section at an arbitrary centre in the frame `Φ_{u₂}`**:
`f_u(η)(y) = Φ_a Γ(η(y), 0)⁻¹ Φ_a⁻¹ ∂̄_J(u + η)(y)`, `a = u₂(y)`. -/
theorem ncMapF_general_eq (u η : Section Euc4 sphere3) (y : sphere3.S) :
    ncMapF u η y = ncMap_Phi (u y 2) ∘L ncGinv (η y 2) ∘L ncMap_PhiInv (u y 2) ∘L
      sphere3.dbar jR4 (u + η) y := by
  have e : gammaFlat jR4 (u y + η y) (u y) =
      ((ncMap_gammaUnit (u y + η y) (u y) : (Euc4 →L[ℝ] Euc4)ˣ) : Euc4 →L[ℝ] Euc4) := rfl
  rw [ncMapF, e, Ring.inverse_unit]
  change (ncMap_Phi (u y 2) ∘L ncGinv ((u y + η y) 2 - u y 2) ∘L ncMap_PhiInv (u y 2)) ∘L _ = _
  rw [PiLp.add_apply, add_sub_cancel_left]
  rfl

end GWMemoir

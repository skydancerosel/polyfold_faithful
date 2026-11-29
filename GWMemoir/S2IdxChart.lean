import GWMemoir.S2LinDeriv
import GWMemoir.S2FrIndex

/-!
# `Ψ⁻¹ (1 − P₂) ∂̄ Ψ` in the charts of `S²`: the first-order part of `D f_u(0)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101) and
Proposition 4.23 (1) (p. 118) at `u = id` on `sphere3`, `J = jStd`.  In the chart of `S²` at
`z`, with `Ψ̃(x) = Ψ(φ_z⁻¹ x) ∘ T_{z → y}` (`GWMemoir.s2PsiC`) and `j̃ = J̃` the standard
structure read in the chart (`GWMemoir.s2J jStd z`):

* `s2PsiC_s2J`: `Ψ̃ j̃ = i Ψ̃`;
* `P2_s2PsiC`, `s2PsiInvC_s2PsiC`, `s2PsiInvC_one_sub`: `P₂ Ψ̃ = 0`, `Ψ̃⁻¹ Ψ̃ = 1`,
  `Ψ̃⁻¹ (1 − P₂) = Ψ̃⁻¹`;
* **`s2_conj_dbar`**: for `c̃` differentiable at `x`,

    `Ψ̃⁻¹ (1 − P₂) ½ (d(Ψ̃ c̃) + i d(Ψ̃ c̃) j̃) = Q(x, 0)(dc̃) + Z̃(x) c̃(x)`,

  where `Q(x, 0) L = ½ (L + J̃ L j̃)` is the coefficient of `Dc̃` in the linearization at `η = 0`
  (`GWMemoir.s2Qm_zero`) and `Z̃(x) e = Ψ̃⁻¹ ½ (dΨ̃(·) e + i dΨ̃(j̃ ·) e)` is of order zero
  (`s2ZC`).  So the first-order parts of `D f_u(0)` and of `Ψ⁻¹ (1 − P₂)(∂̄ + Z) Ψ` agree in the
  charts of `S²`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

variable (z : S2)

lemma s2ci_eq (x : E2) : s2ci z x = (extChartAt 𝓘(ℝ, E2) z).symm x := rfl

/-- **`Ψ̃ j̃ = i Ψ̃`** in the chart at `z`. -/
theorem s2PsiC_s2J (x w : E2) : s2PsiC z x (s2J jStd z x w) = J0C (s2PsiC z x w) := by
  simp only [s2PsiC, s2J, qJMat, ContinuousLinearMap.comp_apply, J0C_apply]
  rw [s2ci_eq, s2_tcc_inv z _ (s2_symm_mem_source z x)]
  exact s2Psi_j _ _

lemma P2_s2PsiC (x w : E2) : P2 (s2ci z x) (s2PsiC z x w) = 0 := P2_s2Psi _ _

lemma s2PsiInvC_s2PsiC (x w : E2) : s2PsiInvC z x (s2PsiC z x w) = w := by
  simp only [s2PsiInvC, s2PsiC, ContinuousLinearMap.comp_apply]
  rw [s2PsiInv_s2Psi, s2ci_eq, s2_tcc_inv' z _ (s2_symm_mem_source z x)]

lemma s2PsiInvC_one_sub (x : E2) (w : C2) :
    s2PsiInvC z x ((1 - P2 (s2ci z x)) w) = s2PsiInvC z x w := by
  simp only [s2PsiInvC, ContinuousLinearMap.comp_apply, s2PsiInv_one_sub]

/-- **The zeroth-order term** `Z̃(x) e w = Ψ̃⁻¹ ½ (dΨ̃(w) e + i dΨ̃(j̃ w) e)` in the chart
at `z`. -/
def s2ZC (x e w : E2) : E2 :=
  s2PsiInvC z x ((1 / 2 : ℝ) • (fderiv ℝ (s2PsiC z) x w e +
    J0C (fderiv ℝ (s2PsiC z) x (s2J jStd z x w) e)))

lemma fderiv_s2PsiC_apply {c : E2 → E2} {x : E2} (hc : DifferentiableAt ℝ c x) (w : E2) :
    fderiv ℝ (fun x' => s2PsiC z x' (c x')) x w =
      s2PsiC z x (fderiv ℝ c x w) + fderiv ℝ (s2PsiC z) x w (c x) := by
  have hP : HasFDerivAt (s2PsiC z) (fderiv ℝ (s2PsiC z) x) x :=
    ((contDiff_s2PsiC z).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  rw [(hP.clm_apply hc.hasFDerivAt).fderiv]
  simp

/-- **`Ψ⁻¹ (1 − P₂) ∂̄ Ψ = Q(·, 0) d + Z̃` in the chart at `z`**: for `c̃` differentiable at
`x`, the conjugate of the Cauchy–Riemann operator of `O(2)` applied to `Ψ̃ c̃` is the
first-order part `Q(x, 0)(dc̃) = ½ (dc̃ + J̃ dc̃ j̃)` of the linearization of `f_u` at `η = 0`,
plus `Z̃(x) c̃(x)`. -/
theorem s2_conj_dbar {c : E2 → E2} {x : E2} (hc : DifferentiableAt ℝ c x) (w : E2) :
    s2PsiInvC z x ((1 - P2 (s2ci z x)) ((1 / 2 : ℝ) •
      (fderiv ℝ (fun x' => s2PsiC z x' (c x')) x w +
        J0C (fderiv ℝ (fun x' => s2PsiC z x' (c x')) x (s2J jStd z x w))))) =
      s2Qm jStd z (x, 0) (fderiv ℝ c x) w + s2ZC z x (c x) w := by
  rw [s2PsiInvC_one_sub, fderiv_s2PsiC_apply z hc, fderiv_s2PsiC_apply z hc, map_add J0C,
    ← s2PsiC_s2J, s2Qm_zero, s2ZC]
  simp only [map_smul, map_add, s2PsiInvC_s2PsiC, _root_.smul_apply,
    _root_.add_apply, ContinuousLinearMap.comp_apply, smul_add]
  abel

end GWMemoir

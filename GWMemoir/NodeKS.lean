import GWMemoir.NodeKSH1
import GWMemoir.NodeProp24Kod
import GWMemoir.NodeProp24Mob

/-!
# The Kodaira–Spencer map of the normal forms `S(κ)`, and condition 4 of Definition 2.12

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (pp. 16–21).  For a
family `v ↦ j(v)` of complex structures on one surface `(S, M, D)`, the Kodaira differential
is `δv ↦ [Dj(v) δv] ∈ H¹(α_v)`.  The partial Kodaira differential of Definition 2.12 is the
Kodaira differential of the family obtained by "freezing" the gluing parameters: a family
`j*(b)` of complex structures on the surface `S_{a₀}` itself with
`(S_{a₀}, j*(b), M, D) ≅ α_{a₀ + b}`.

The normal forms `S(κ)` (`nodeDef212_sph`) all carry the standard structure and move the fourth
marked point.  We freeze them at `κ₀ ∉ {0, 1}` in the chart `χ`:

* `ψ_κ(z) = z + (κ - κ₀) β(z)` (`nodeKS_psi`), `β` the bump at `κ₀` of `NodeKSH1`; `ψ_κ` keeps
  `0`, `1` and a neighbourhood of `∞` in place, maps `κ₀` to `κ`, and is a bijection of `ℂ`
  for `κ` near `κ₀` (`nodeKS_psi_marked`, `nodeKS_psi_far`, `nodeKS_psi_bijective`);
* `j*(κ) = ψ_κ^* i` (`nodeKS_jstar`): `Dψ_κ ∘ j*(κ) = i Dψ_κ` (`nodeKS_psi_holo`) and
  `j*(κ₀) = i` (`nodeKS_jstar_base`);
* the Kodaira differential `Dj(δ) = ∂_κ j*(κ)|_{κ₀} δ` (`nodeKS_Dj`) is anti-linear,
  `Dj(δ) v = 2 i δ (∂β/∂z̄) v̄` (`nodeKS_Dj_apply`), so its class is `2 i δ [∂̄(β ∂_z)]`;
* **`nodeKS_KS`**: the Kodaira–Spencer map `ℂ → H¹(S(κ₀))`, complex linear, and
  **`nodeKS_KS_bijective`**: it is an isomorphism at every `κ₀ ∉ {0, 1}`;
* **`nodeKS_iso_natural`**: an isomorphism `S(κ) → S(κ')` has `κ = κ'` and is the identity, so
  the family is symmetric for the trivial group and the Kodaira–Spencer maps are natural;
  **`nodeKS_normalize_unique`**: the isomorphisms of `nodeProp24_normalize` are unique;
* **`memoir_definition_2_12_nodal_cond4`**: at the nodal family `α_a = S(q(a))`,
  `0 < |a| < 1/2`, the partial Kodaira differential — the derivative of the frozen family
  `b ↦ j*(q(b))` at `b = a` — is `KS ∘ Dq(a)`, a real-linear isomorphism `ℂ → H¹(α_a)`; at
  `a = 0`, `N(0) = 0` and the cokernels of the two spheres of `twoSpheres` vanish.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. A function vanishing at a point times a continuous one -/

/-- `y ↦ (y - x) R(y)` has derivative `δ ↦ R(x) δ` at `x` when `R` is continuous at `x`. -/
lemma nodeKS_hasFDerivAt_sub_mul {R : ℂ → ℂ} {x : ℂ} (hR : ContinuousAt R x) :
    HasFDerivAt (fun y => (y - x) * R y) (R x • ContinuousLinearMap.id ℝ ℂ) x := by
  refine .of_isLittleO ?_
  have e : (fun y => (y - x) * R y - (x - x) * R x - (R x • ContinuousLinearMap.id ℝ ℂ) (y - x)) =
      fun y => (y - x) * (R y - R x) := by
    funext y
    simp only [sub_self, zero_mul, sub_zero, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  rw [e]
  have h1 : (fun y => R y - R x) =o[𝓝 x] (fun _ => (1 : ℂ)) :=
    (Asymptotics.isLittleO_one_iff ℂ).2 (tendsto_sub_nhds_zero_iff.2 hR)
  have := (Asymptotics.isBigO_refl (fun y : ℂ => y - x) (𝓝 x)).mul_isLittleO h1
  simpa only [mul_one] using this

variable {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : κ₀ ≠ 1)

/-! ## 2. The bump and its derivatives -/

/-- The bump `β` at `κ₀` as a real function. -/
def nodeKS_beta (z : ℂ) : ℝ := nodeKS_bump h0 h1 z

lemma nodeKS_beta_contDiff : ContDiff ℝ ∞ (nodeKS_beta h0 h1) := (nodeKS_bump h0 h1).contDiff

lemma nodeKS_beta_diff (z : ℂ) : DifferentiableAt ℝ (nodeKS_beta h0 h1) z :=
  ((nodeKS_beta_contDiff h0 h1).differentiable (by simp)) z

/-- `∂β/∂z̄ = ½(β_x + i β_y)`. -/
def nodeKS_bzb (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ (nodeKS_beta h0 h1) z 1 +
    Complex.I * fderiv ℝ (nodeKS_beta h0 h1) z Complex.I)

/-- `∂β/∂z = ½(β_x - i β_y)`. -/
def nodeKS_bz (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ (nodeKS_beta h0 h1) z 1 -
    Complex.I * fderiv ℝ (nodeKS_beta h0 h1) z Complex.I)

/-- `Dβ(z) v = (∂β/∂z) v + (∂β/∂z̄) v̄`. -/
lemma nodeKS_beta_fderiv (z v : ℂ) :
    (fderiv ℝ (nodeKS_beta h0 h1) z v : ℂ) =
      nodeKS_bz h0 h1 z * v + nodeKS_bzb h0 h1 z * (starRingEnd ℂ) v := by
  set L := fderiv ℝ (nodeKS_beta h0 h1) z
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have hL : L v = v.re * L 1 + v.im * L Complex.I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hL, nodeKS_bz, nodeKS_bzb]
  conv_rhs => rw [← Complex.re_add_im v]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `∂β/∂z̄` is `∂̄` of the function `β`. -/
lemma nodeKS_dbar_beta (z : ℂ) :
    dbar nodeKS_J (fun u => (nodeKS_beta h0 h1 u : ℂ)) z = nodeKS_bzb h0 h1 z := by
  have h : HasFDerivAt (fun u => (nodeKS_beta h0 h1 u : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (nodeKS_beta h0 h1) z)) z :=
    (Complex.ofRealCLM.hasFDerivAt (x := nodeKS_beta h0 h1 z)).comp z
      (nodeKS_beta_diff h0 h1 z).hasFDerivAt
  rw [nodeKS_dbar_apply, h.fderiv, nodeKS_bzb]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.ofRealCLM_apply]

/-! ## 3. The freezing maps `ψ_κ` and the frozen structures `j*(κ)` -/

/-- **The freezing map** `ψ_κ(z) = z + (κ - κ₀) β(z)` in the chart `χ`. -/
def nodeKS_psi (κ z : ℂ) : ℂ := z + (κ - κ₀) * (nodeKS_beta h0 h1 z : ℂ)

/-- `ψ_κ` maps the marked points `1, 0, κ₀` of `S(κ₀)` to the points `1, 0, κ` of `S(κ)`. -/
lemma nodeKS_psi_marked (κ : ℂ) :
    nodeKS_psi h0 h1 κ 1 = 1 ∧ nodeKS_psi h0 h1 κ 0 = 0 ∧ nodeKS_psi h0 h1 κ κ₀ = κ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [nodeKS_psi, nodeKS_beta, nodeKS_bump_one, nodeKS_bump_zero, nodeKS_bump_self]

/-- `ψ_κ` is the identity near `∞` (it extends to `S²` keeping `∞ = -e₂` in place). -/
lemma nodeKS_psi_far (κ : ℂ) {z : ℂ} (hz : ‖κ₀‖ + nodeKS_r κ₀ ≤ ‖z‖) :
    nodeKS_psi h0 h1 κ z = z := by
  simp [nodeKS_psi, nodeKS_beta, nodeKS_bump_far h0 h1 hz]

/-- The coefficients `a = 1 + (κ - κ₀) ∂β/∂z`, `b = (κ - κ₀) ∂β/∂z̄` of `Dψ_κ`. -/
def nodeKS_a (κ z : ℂ) : ℂ := 1 + (κ - κ₀) * nodeKS_bz h0 h1 z

def nodeKS_b (κ z : ℂ) : ℂ := (κ - κ₀) * nodeKS_bzb h0 h1 z

/-- `D = |a|² - |b|²`, the Jacobian of `ψ_κ`. -/
def nodeKS_D (κ z : ℂ) : ℂ :=
  nodeKS_a h0 h1 κ z * (starRingEnd ℂ) (nodeKS_a h0 h1 κ z) -
    nodeKS_b h0 h1 κ z * (starRingEnd ℂ) (nodeKS_b h0 h1 κ z)

lemma nodeKS_psi_fderiv (κ z v : ℂ) :
    fderiv ℝ (nodeKS_psi h0 h1 κ) z v =
      nodeKS_a h0 h1 κ z * v + nodeKS_b h0 h1 κ z * (starRingEnd ℂ) v := by
  have hb := (Complex.ofRealCLM.hasFDerivAt (x := nodeKS_beta h0 h1 z)).comp z
    (nodeKS_beta_diff h0 h1 z).hasFDerivAt
  have h : HasFDerivAt (nodeKS_psi h0 h1 κ) (ContinuousLinearMap.id ℝ ℂ +
      (κ - κ₀) • (Complex.ofRealCLM.comp (fderiv ℝ (nodeKS_beta h0 h1) z))) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).add (hb.const_mul (κ - κ₀))
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, nodeKS_beta_fderiv, nodeKS_a, nodeKS_b]
  ring

/-- `μ = i (|a|² + |b|²)/D`, written `i + 2i |b|²/D`. -/
def nodeKS_mu (κ z : ℂ) : ℂ :=
  Complex.I + 2 * Complex.I * (nodeKS_b h0 h1 κ z * (starRingEnd ℂ) (nodeKS_b h0 h1 κ z)) /
    nodeKS_D h0 h1 κ z

/-- `ν = 2i ā b/D`. -/
def nodeKS_nu (κ z : ℂ) : ℂ :=
  2 * Complex.I * ((starRingEnd ℂ) (nodeKS_a h0 h1 κ z) * nodeKS_b h0 h1 κ z) /
    nodeKS_D h0 h1 κ z

/-- **The frozen complex structure** `j*(κ) = ψ_κ^* i`: `v ↦ μ v + ν v̄`. -/
def nodeKS_jstar (κ z : ℂ) : ℂ →L[ℝ] ℂ :=
  nodeKS_mu h0 h1 κ z • ContinuousLinearMap.id ℝ ℂ +
    nodeKS_nu h0 h1 κ z • Complex.conjCLE.toContinuousLinearMap

lemma nodeKS_jstar_apply (κ z v : ℂ) :
    nodeKS_jstar h0 h1 κ z v = nodeKS_mu h0 h1 κ z * v + nodeKS_nu h0 h1 κ z * (starRingEnd ℂ) v :=
  rfl

lemma nodeKS_D_conj (κ z : ℂ) : (starRingEnd ℂ) (nodeKS_D h0 h1 κ z) = nodeKS_D h0 h1 κ z := by
  simp only [nodeKS_D, map_sub, map_mul, Complex.conj_conj]
  ring

/-- **`ψ_κ` is holomorphic from `j*(κ)` to `i`**: `Dψ_κ ∘ j*(κ) = i Dψ_κ` where `D ≠ 0`. -/
theorem nodeKS_psi_holo (κ z : ℂ) (hD : nodeKS_D h0 h1 κ z ≠ 0) (v : ℂ) :
    fderiv ℝ (nodeKS_psi h0 h1 κ) z (nodeKS_jstar h0 h1 κ z v) =
      Complex.I * fderiv ℝ (nodeKS_psi h0 h1 κ) z v := by
  rw [nodeKS_psi_fderiv, nodeKS_psi_fderiv, nodeKS_jstar_apply]
  set a := nodeKS_a h0 h1 κ z
  set b := nodeKS_b h0 h1 κ z
  have hDc := nodeKS_D_conj h0 h1 κ z
  have hDdef : nodeKS_D h0 h1 κ z = a * (starRingEnd ℂ) a - b * (starRingEnd ℂ) b := rfl
  simp only [nodeKS_mu, nodeKS_nu, map_add, map_mul, map_div₀, hDc, Complex.conj_I,
    Complex.conj_conj, map_ofNat]
  set D := nodeKS_D h0 h1 κ z
  field_simp
  rw [hDdef]
  ring

/-- `j*(κ₀) = i`. -/
lemma nodeKS_jstar_base (z v : ℂ) : nodeKS_jstar h0 h1 κ₀ z v = Complex.I * v := by
  simp [nodeKS_jstar_apply, nodeKS_mu, nodeKS_nu, nodeKS_b, nodeKS_D, nodeKS_a]

/-! ## 4. The Kodaira differential of the frozen family -/

/-- The remainder `2i (∂β/∂z̄) b̄/D` of `μ`. -/
def nodeKS_Smu (κ z : ℂ) : ℂ :=
  2 * Complex.I * (nodeKS_bzb h0 h1 z * (starRingEnd ℂ) (nodeKS_b h0 h1 κ z)) / nodeKS_D h0 h1 κ z

/-- The remainder `2i ā (∂β/∂z̄)/D` of `ν`. -/
def nodeKS_Rnu (κ z : ℂ) : ℂ :=
  2 * Complex.I * ((starRingEnd ℂ) (nodeKS_a h0 h1 κ z) * nodeKS_bzb h0 h1 z) / nodeKS_D h0 h1 κ z

lemma nodeKS_mu_eq (z : ℂ) :
    (fun κ => nodeKS_mu h0 h1 κ z) = fun κ => Complex.I + (κ - κ₀) * nodeKS_Smu h0 h1 κ z := by
  funext κ
  simp only [nodeKS_mu, nodeKS_Smu, nodeKS_b]
  ring

lemma nodeKS_nu_eq (z : ℂ) :
    (fun κ => nodeKS_nu h0 h1 κ z) = fun κ => (κ - κ₀) * nodeKS_Rnu h0 h1 κ z := by
  funext κ
  simp only [nodeKS_nu, nodeKS_Rnu, nodeKS_b]
  ring

lemma nodeKS_D_base (z : ℂ) : nodeKS_D h0 h1 κ₀ z = 1 := by
  simp [nodeKS_D, nodeKS_a, nodeKS_b]

lemma nodeKS_continuous_a (z : ℂ) : Continuous fun κ => nodeKS_a h0 h1 κ z := by
  unfold nodeKS_a; fun_prop

lemma nodeKS_continuous_b (z : ℂ) : Continuous fun κ => nodeKS_b h0 h1 κ z := by
  unfold nodeKS_b; fun_prop

lemma nodeKS_continuous_D (z : ℂ) : Continuous fun κ => nodeKS_D h0 h1 κ z := by
  have ha := nodeKS_continuous_a h0 h1 z
  have hb := nodeKS_continuous_b h0 h1 z
  unfold nodeKS_D
  exact (ha.mul (Complex.continuous_conj.comp ha)).sub (hb.mul (Complex.continuous_conj.comp hb))

lemma nodeKS_continuousAt_Smu (z : ℂ) : ContinuousAt (fun κ => nodeKS_Smu h0 h1 κ z) κ₀ := by
  have hb := nodeKS_continuous_b h0 h1 z
  refine ContinuousAt.div ?_ (nodeKS_continuous_D h0 h1 z).continuousAt ?_
  · exact (continuous_const.mul (continuous_const.mul
      (Complex.continuous_conj.comp hb))).continuousAt
  · rw [nodeKS_D_base]; exact one_ne_zero

lemma nodeKS_continuousAt_Rnu (z : ℂ) : ContinuousAt (fun κ => nodeKS_Rnu h0 h1 κ z) κ₀ := by
  have ha := nodeKS_continuous_a h0 h1 z
  refine ContinuousAt.div ?_ (nodeKS_continuous_D h0 h1 z).continuousAt ?_
  · exact (continuous_const.mul ((Complex.continuous_conj.comp ha).mul
      continuous_const)).continuousAt
  · rw [nodeKS_D_base]; exact one_ne_zero

lemma nodeKS_Smu_base (z : ℂ) : nodeKS_Smu h0 h1 κ₀ z = 0 := by
  simp [nodeKS_Smu, nodeKS_b]

lemma nodeKS_Rnu_base (z : ℂ) : nodeKS_Rnu h0 h1 κ₀ z = 2 * Complex.I * nodeKS_bzb h0 h1 z := by
  simp [nodeKS_Rnu, nodeKS_a, nodeKS_D_base]

/-- The derivative of `κ ↦ j*(κ)(z)` at `κ₀`: `δ ↦ (2 i δ ∂β/∂z̄) conj`. -/
theorem nodeKS_hasFDerivAt_jstar (z : ℂ) :
    HasFDerivAt (fun κ => nodeKS_jstar h0 h1 κ z)
      ((ContinuousLinearMap.id ℝ ℂ).smulRight
        ((2 * Complex.I * nodeKS_bzb h0 h1 z) • Complex.conjCLE.toContinuousLinearMap)) κ₀ := by
  have hmu : HasFDerivAt (fun κ => nodeKS_mu h0 h1 κ z) (0 : ℂ →L[ℝ] ℂ) κ₀ := by
    rw [nodeKS_mu_eq]
    have := (nodeKS_hasFDerivAt_sub_mul (nodeKS_continuousAt_Smu h0 h1 z)).const_add Complex.I
    rw [nodeKS_Smu_base] at this
    exact this.congr_fderiv (by ext; simp)
  have hnu : HasFDerivAt (fun κ => nodeKS_nu h0 h1 κ z)
      ((2 * Complex.I * nodeKS_bzb h0 h1 z) • ContinuousLinearMap.id ℝ ℂ) κ₀ := by
    rw [nodeKS_nu_eq]
    have := nodeKS_hasFDerivAt_sub_mul (nodeKS_continuousAt_Rnu h0 h1 z)
    rwa [nodeKS_Rnu_base] at this
  have h := (hmu.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
    (hnu.smul_const Complex.conjCLE.toContinuousLinearMap)
  refine h.congr_fderiv ?_
  ext δ
  simp [ContinuousLinearMap.smulRight_apply, mul_comm, mul_left_comm, mul_assoc]

/-- **The Kodaira differential** `Dj(δ) = ∂_κ j*(κ)|_{κ = κ₀} δ`, a section of
`Hom_ℝ(TS², TS²)` in the chart `χ`. -/
def nodeKS_Dj (δ z : ℂ) : ℂ →L[ℝ] ℂ := fderiv ℝ (fun κ => nodeKS_jstar h0 h1 κ z) κ₀ δ

/-- `Dj(δ) v = 2 i δ (∂β/∂z̄) v̄`: anti-linear, with coefficient `2 i δ ∂β/∂z̄`. -/
theorem nodeKS_Dj_apply (δ z v : ℂ) :
    nodeKS_Dj h0 h1 δ z v = 2 * Complex.I * δ * nodeKS_bzb h0 h1 z * (starRingEnd ℂ) v := by
  rw [nodeKS_Dj, (nodeKS_hasFDerivAt_jstar h0 h1 z).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply]
  ring

/-- `Dj(δ)` is complex anti-linear: `Dj(δ) ∘ i = -i Dj(δ)`. -/
lemma nodeKS_Dj_antilinear (δ z v : ℂ) :
    nodeKS_Dj h0 h1 δ z (Complex.I * v) = -(Complex.I * nodeKS_Dj h0 h1 δ z v) := by
  rw [nodeKS_Dj_apply, nodeKS_Dj_apply]
  simp only [map_mul, Complex.conj_I]
  ring

/-! ## 5. The Kodaira–Spencer map -/

/-- The coefficients of `Dj(δ)` in the two charts: `Dj(δ)(z) 1` in `χ`, and its transform
`w² w̄⁻² Dj(δ)(1/w) 1` in `σ` (`0` at `w = 0`, where `j*(κ) = i` near `∞`). -/
def nodeKS_DjPair (δ : ℂ) : (ℂ → ℂ) × (ℂ → ℂ) :=
  (fun z => nodeKS_Dj h0 h1 δ z 1, fun w => if w = 0 then 0 else
    w ^ 2 * ((starRingEnd ℂ) w ^ 2)⁻¹ * nodeKS_Dj h0 h1 δ w⁻¹ 1)

/-- **`Dj(δ) = 2 i δ ∂̄(β ∂_z)`** as anti-linear forms. -/
theorem nodeKS_DjPair_eq (δ : ℂ) :
    nodeKS_DjPair h0 h1 δ = (2 * Complex.I * δ) • nodeKS_dbarFun (nodeKS_bumpVF h0 h1) := by
  have hfirst : ∀ z, (nodeKS_dbarFun (nodeKS_bumpVF h0 h1)).1 z = nodeKS_bzb h0 h1 z :=
    fun z => nodeKS_dbar_beta h0 h1 z
  have hmem := nodeKS_dbarFun_mem (nodeKS_bumpVF_mem h0 h1)
  refine Prod.ext (funext fun z => ?_) (funext fun w => ?_)
  · change nodeKS_Dj h0 h1 δ z 1 = (2 * Complex.I * δ) * (nodeKS_dbarFun (nodeKS_bumpVF h0 h1)).1 z
    rw [nodeKS_Dj_apply, hfirst, map_one]
    ring
  · change (if w = 0 then 0 else
      w ^ 2 * ((starRingEnd ℂ) w ^ 2)⁻¹ * nodeKS_Dj h0 h1 δ w⁻¹ 1) =
        (2 * Complex.I * δ) * (nodeKS_dbarFun (nodeKS_bumpVF h0 h1)).2 w
    by_cases hw : w = 0
    · subst hw
      have h0' : (nodeKS_dbarFun (nodeKS_bumpVF h0 h1)).2 0 = 0 := by
        change dbar nodeKS_J (nodeKS_bumpVF h0 h1).2 0 = 0
        rw [dbar_congr (nodeKS_bumpVF_snd_eventually h0 h1)]
        exact nodeKS_dbar_holo (differentiableAt_const _)
      rw [if_pos rfl, h0', mul_zero]
    · rw [if_neg hw, hmem.2.2 w hw, nodeKS_Dj_apply, hfirst, map_one]
      ring

lemma nodeKS_DjPair_mem (δ : ℂ) : nodeKS_DjPair h0 h1 δ ∈ nodeKS_Om := by
  rw [nodeKS_DjPair_eq]
  exact nodeKS_Om.smul_mem _ (nodeKS_dbarFun_mem (nodeKS_bumpVF_mem h0 h1))

/-- The Kodaira differential `Dj(δ)` as an element of `Ω^{0,1}(S(κ₀))`. -/
def nodeKS_DjForm (δ : ℂ) : nodeKS_Om := ⟨nodeKS_DjPair h0 h1 δ, nodeKS_DjPair_mem h0 h1 δ⟩

lemma nodeKS_DjForm_eq (δ : ℂ) :
    nodeKS_DjForm h0 h1 δ = (2 * Complex.I * δ) • nodeKS_dbarL (nodeKS_B h0 h1) :=
  Subtype.ext (nodeKS_DjPair_eq h0 h1 δ)

/-- **The Kodaira–Spencer map** `[Dj(κ₀)] : ℂ → H¹(S(κ₀))`, `δ ↦ [Dj(δ)]`, of the family
`κ ↦ S(κ)` frozen at `κ₀`; it is complex linear. -/
def nodeKS_KS : ℂ →ₗ[ℂ] nodeKS_H1 (nodeDef212_pts κ₀) where
  toFun δ := Submodule.Quotient.mk (nodeKS_DjForm h0 h1 δ)
  map_add' δ δ' := by
    simp only [nodeKS_DjForm_eq, mul_add, add_smul, Submodule.Quotient.mk_add]
  map_smul' c δ := by
    simp only [nodeKS_DjForm_eq, RingHom.id_apply, ← Submodule.Quotient.mk_smul, smul_smul]
    congr 2
    ring

lemma nodeKS_KS_apply (δ : ℂ) : nodeKS_KS h0 h1 δ = (2 * Complex.I * δ) • nodeKS_e h0 h1 := by
  change Submodule.Quotient.mk (nodeKS_DjForm h0 h1 δ) = _
  rw [nodeKS_DjForm_eq, Submodule.Quotient.mk_smul]
  rfl

/-- **The Kodaira–Spencer map of `κ ↦ S(κ)` is a complex-linear isomorphism** at every
`κ₀ ∉ {0, 1}`. -/
theorem nodeKS_KS_bijective : Bijective (nodeKS_KS h0 h1) := by
  have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine ⟨fun δ δ' h => ?_, fun c => ?_⟩
  · rw [nodeKS_KS_apply, nodeKS_KS_apply, ← sub_eq_zero, ← sub_smul] at h
    rcases smul_eq_zero.1 h with h | h
    · rw [← mul_sub] at h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left h2I)
    · exact absurd h (nodeKS_e_ne_zero h0 h1)
  · obtain ⟨e, he⟩ := nodeKS_H1_span h0 h1 c
    refine ⟨e / (2 * Complex.I), ?_⟩
    rw [nodeKS_KS_apply, ← he]
    congr 1
    field_simp

/-- The Kodaira–Spencer map as a complex-linear equivalence `ℂ ≃ H¹(S(κ₀))`. -/
def nodeKS_KSEquiv : ℂ ≃ₗ[ℂ] nodeKS_H1 (nodeDef212_pts κ₀) :=
  LinearEquiv.ofBijective (nodeKS_KS h0 h1) (nodeKS_KS_bijective h0 h1)

/-! ## 6. The freezing maps are homeomorphisms near `κ₀` -/

/-- **`ψ_κ` is a bijection of `ℂ` for `κ` near `κ₀`** (a homeomorphism: `ψ_κ - id` is Lipschitz
with a small constant). -/
theorem nodeKS_psi_bijective : ∃ ε > 0, ∀ κ : ℂ, ‖κ - κ₀‖ < ε →
    Bijective (nodeKS_psi h0 h1 κ) := by
  obtain ⟨C, hC⟩ := (nodeKS_beta_contDiff h0 h1).lipschitzWith_of_hasCompactSupport
    (nodeKS_bump h0 h1).hasCompactSupport (by simp)
  refine ⟨1 / ((C : ℝ) + 1), by positivity, fun κ hκ => ?_⟩
  set c : NNReal := ‖κ - κ₀‖₊ * C
  have hc1 : (c : ℝ) < 1 := by
    have hC0 : (0 : ℝ) ≤ C := C.2
    change ‖κ - κ₀‖ * (C : ℝ) < 1
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (C : ℝ) + 1)).1 hκ
    nlinarith [norm_nonneg (κ - κ₀)]
  have hf : ApproximatesLinearOn (nodeKS_psi h0 h1 κ)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ c := by
    intro x _ y _
    have e : nodeKS_psi h0 h1 κ x - nodeKS_psi h0 h1 κ y -
        ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) =
          (κ - κ₀) * ((nodeKS_beta h0 h1 x - nodeKS_beta h0 h1 y : ℝ) : ℂ) := by
      simp only [nodeKS_psi, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
      push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hl := hC.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at hl
    change ‖κ - κ₀‖ * _ ≤ ‖κ - κ₀‖ * (C : ℝ) * ‖x - y‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  have hN : Subsingleton ℂ ∨ c < ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) :
      ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnnorm_id, inv_one]
    exact_mod_cast hc1
  exact ⟨injOn_univ.1 (hf.injOn hN), hf.surjective hN⟩

/-! ## 7. Naturality under isomorphisms -/

/-- **Naturality of the Kodaira–Spencer maps under isomorphisms of the family.**  An isomorphism
`φ : S(κ) → S(κ')` of the normal forms has `κ' = κ` and is the identity of `S²`
(`nodeSa_eq_id_of_fix`): the group `G` of Definition 2.6 is trivial, its natural representation
`[r] ↦ [(Tφ) r (Tφ)⁻¹]` on `H¹` is the identity, and the symmetry condition
`[Dj(φ* κ)(φ* δ)] = [(Tφ)(Dj(κ) δ)(Tφ)⁻¹]` reads `KS_κ = KS_κ`. -/
theorem nodeKS_iso_natural {κ κ' : ℂ} {hk0 : κ ≠ 0} {hk1 : κ ≠ 1} {hk0' : κ' ≠ 0}
    {hk1' : κ' ≠ 1} (f : (nodeDef212_sph κ hk0 hk1).Iso (nodeDef212_sph κ' hk0' hk1')) :
    κ = κ' ∧ ∀ x, f.φ x = x :=
  ⟨nodeDef212_sph_iso_eq f,
    nodeSa_eq_id_of_fix (ψ := f.φ) (f.marked 0) (f.marked 1) (f.marked 2) f.holo⟩

/-- **The isomorphisms of `nodeProp24_normalize` are unique**: two isomorphisms from a
four-pointed sphere to the normal form `S(κ)` agree, since they differ by an automorphism of
`S(κ)`, which is the identity (`nodeKS_iso_natural`).  So the identification of a four-pointed
sphere with its normal form, and with it the transport of `H¹` and of the Kodaira–Spencer map
along it, does not depend on a choice. -/
theorem nodeKS_normalize_unique {P : Fin 4 → S2} {hP : Injective P} {κ : ℂ} {hk0 : κ ≠ 0}
    {hk1 : κ ≠ 1} (f g : (nodeProp24_sphere P hP).Iso (nodeDef212_sph κ hk0 hk1))
    (x : (nodeProp24_sphere P hP).S) : f.φ x = g.φ x := by
  have h := (nodeKS_iso_natural (f.symm.trans g)).2 (f.φ x)
  rw [NodalSurface.Iso.trans_apply, NodalSurface.Iso.symm_apply_apply] at h
  exact h.symm

/-! ## 8. Condition 4 of Definition 2.12 at the nodal family -/

/-- The cross-ratio coordinate `q(b) = κ(c(b))` of `α_b` (`nodeDef212_q`). -/
def nodeKS_q (b : ℂ) : ℂ := nodeSa_kappa (nodeDef212_cc b)

lemma nodeKS_q_ne_zero {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : nodeKS_q a ≠ 0 :=
  nodeSa_kappa_ne_zero (nodeDef212_cc_ne_zero ha0)
    (by linarith [nodeDef212_norm_cc_lt ha, nodeDef212_r0_lt])

lemma nodeKS_q_ne_one {a : ℂ} (ha : ‖a‖ < 1 / 2) : nodeKS_q a ≠ 1 := nodeDef212_kappa_ne_one ha

/-- **The partial Kodaira differential** `PDj(a) : N(a) = ℂ → H¹(α_a)` at `0 < |a| < 1/2`,
`α_a = S(q(a))` (`nodeDef212_family_eq`): the Kodaira–Spencer map at `q(a)` after `Dq(a)`. -/
def nodeKS_PDj {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    ℂ →ₗ[ℝ] nodeKS_H1 (nodeDef212_pts (nodeKS_q a)) :=
  (nodeKS_KS (nodeKS_q_ne_zero ha0 ha) (nodeKS_q_ne_one ha)).restrictScalars ℝ ∘ₗ
    (fderiv ℝ nodeKS_q a).toLinearMap

/-- **The frozen family over the gluing parameter**: `b ↦ j*(q(b))` on `S(q(a))` is isomorphic to
`α_b = S(q(b))` by `ψ_{q(b)}` (Section 3), and its derivative at `b = a` in the direction `δ` is
`Dj(Dq(a) δ)`. -/
theorem nodeKS_frozen_fderiv {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (δ z : ℂ) :
    fderiv ℝ (fun b => nodeKS_jstar (nodeKS_q_ne_zero ha0 ha) (nodeKS_q_ne_one ha)
      (nodeKS_q b) z) a δ =
        nodeKS_Dj (nodeKS_q_ne_zero ha0 ha) (nodeKS_q_ne_one ha) (fderiv ℝ nodeKS_q a δ) z := by
  have hq : DifferentiableAt ℝ nodeKS_q a := (nodeProp24_q_fderiv_bijective ha0 ha).1
  have hj := nodeKS_hasFDerivAt_jstar (nodeKS_q_ne_zero ha0 ha) (nodeKS_q_ne_one ha) z
  have h : HasFDerivAt (fun b => nodeKS_jstar (nodeKS_q_ne_zero ha0 ha) (nodeKS_q_ne_one ha)
      (nodeKS_q b) z) _ a := hj.comp a hq.hasFDerivAt
  rw [h.fderiv, nodeKS_Dj, hj.fderiv]
  rfl

/-- **Condition 4 of Definition 2.12 at the nodal family `a ↦ α_a`** (`E = 0`, the exponential
gluing profile).

* At `a = 0`: `N(0) = 0`, and `H¹(α₀)` is read as the product of the spaces `H¹` of the two
  spheres of `twoSpheres`, each with its special points `e₀, e₁` (marked) and `e₂` (nodal); each
  vanishes (`nodeKS_H1_pts3_subsingleton`), so `PDj(0) : 0 → 0` is an isomorphism.
* At `0 < |a| < 1/2`: the partial Kodaira differential is the class of the derivative of the
  frozen family (`nodeKS_frozen_fderiv`), `PDj(a) = KS_{q(a)} ∘ Dq(a)`, and it is a real-linear
  isomorphism `ℂ → H¹(α_a)`; `KS_{q(a)}` is complex linear and `Dq(a)` is real linear. -/
theorem memoir_definition_2_12_nodal_cond4 :
    Subsingleton (nodeKS_H1 nodeKS_pts3 × nodeKS_H1 nodeKS_pts3) ∧
      ∀ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2),
        (∀ δ, nodeKS_PDj ha0 ha δ = Submodule.Quotient.mk
          (nodeKS_DjForm (nodeKS_q_ne_zero ha0 ha) (nodeKS_q_ne_one ha)
            (fderiv ℝ nodeKS_q a δ))) ∧
        Bijective (nodeKS_PDj ha0 ha) := by
  refine ⟨?_, fun a ha0 ha => ⟨fun δ => rfl, ?_⟩⟩
  · have := nodeKS_H1_pts3_subsingleton
    infer_instance
  · change Bijective ((nodeKS_KS (nodeKS_q_ne_zero ha0 ha) (nodeKS_q_ne_one ha)) ∘
      fderiv ℝ nodeKS_q a)
    exact (nodeKS_KS_bijective _ _).comp (nodeProp24_q_fderiv_bijective ha0 ha).2

end GWMemoir

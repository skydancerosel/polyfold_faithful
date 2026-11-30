import GWMemoir.NodeKTKS

/-!
# The frozen family moving all marked points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (pp. 16–21).  A
deformation of `(S², j, P)` moving the marked points is frozen to a family of complex structures
on `S²` keeping the points in place: for the points `z_k` (in the chart `χ`) and smooth `γ_k` with
`γ_k(z_i) = δ_{ik}` vanishing near `∞`, the map `ψ_c(z) = z + Σ_k c_k γ_k(z)` moves `z_i` to
`z_i + c_i` and is the identity near `∞`, and `j*(c) = ψ_c^* i` is a family of complex
structures with `ψ_c : (ℂ, j*(c)) → (ℂ, i)` holomorphic.

## What is formalized (namespace `GWMemoir`)

* `nodeKT_psi`, `nodeKT_psi_pts`, `nodeKT_psi_far`: the freezing maps;
* `nodeKT_jstar` (`v ↦ μ v + ν v̄`), **`nodeKT_psi_holo`**: `Dψ_c ∘ j*(c) = i Dψ_c` where the
  Jacobian `D = |a|² - |b|²` is nonzero, and `nodeKT_jstar_base`: `j*(0) = i`;
* **`nodeKT_hasFDerivAt_jstar`**: `c ↦ j*(c)(z)` has derivative
  `δ ↦ (v ↦ 2i (Σ_k δ_k ∂γ_k/∂z̄(z)) v̄)` at `c = 0`;
* **`nodeKT_KS_frozen`**: the class of the Kodaira differential `Dj(δ)` is `KS_P (2iδ)`, with
  `KS_P` of `GWMemoir.NodeKTKS`; in particular it does not depend on the `γ_k`
  (`nodeKT_KS_frozen_indep`);
* `nodeKT_exists_moving`: such `γ_k` exist for distinct points.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Linear times continuous -/

/-- `c ↦ L(c) R(c)` has derivative `R(0) L` at `0` for `L` linear and `R` continuous at `0`. -/
lemma nodeKT_hasFDerivAt_lin_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) {R : E → ℂ} (hR : ContinuousAt R 0) :
    HasFDerivAt (fun c => L c * R c) (R 0 • L) 0 := by
  refine .of_isLittleO ?_
  have e : (fun c => L c * R c - L 0 * R 0 - (R 0 • L) (c - 0)) =
      fun c => L c * (R c - R 0) := by
    funext c
    simp only [map_zero, zero_mul, sub_zero, smul_apply, smul_eq_mul]
    ring
  rw [e]
  have h1 : (fun c => R c - R 0) =o[𝓝 0] (fun _ => (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hR)
  have h2 : (fun c => L c) =O[𝓝 0] (fun c => ‖c - 0‖) := by
    simpa using (L.isBigO_id (𝓝 0)).norm_right
  rw [← Asymptotics.isLittleO_norm_right]
  simpa using h2.mul_isLittleO h1

/-- `DF(z) v = (∂F/∂z) v + (∂F/∂z̄) v̄`. -/
lemma nodeKT_fderiv_split (F : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ F z v = (1 / 2 : ℂ) * (fderiv ℝ F z 1 - Complex.I * fderiv ℝ F z Complex.I) * v +
      dbar nodeKS_J F z * (starRingEnd ℂ) v := by
  set L := fderiv ℝ F z
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have hL : L v = v.re * L 1 + v.im * L Complex.I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [hL, nodeKS_dbar_apply]
  conv_rhs => rw [← Complex.re_add_im v]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination ((v.im : ℂ) * L Complex.I) * Complex.I_sq

/-! ## 2. The freezing maps -/

variable {m : ℕ} (γ : Fin m → ℂ → ℂ)

/-- `G_c = Σ_k c_k γ_k`. -/
def nodeKT_G (c : Fin m → ℂ) (z : ℂ) : ℂ := ∑ k, c k * γ k z

/-- **The freezing map** `ψ_c(z) = z + Σ_k c_k γ_k(z)` in the chart `χ`. -/
def nodeKT_psi (c : Fin m → ℂ) (z : ℂ) : ℂ := z + nodeKT_G γ c z

/-- The `γ_k` vanish outside a common ball. -/
def nodeKT_FarAll : Prop := ∃ R : ℝ, 0 < R ∧ ∀ k (z : ℂ), R ≤ ‖z‖ → γ k z = 0

/-- `γ_k(z_i) = δ_{ik}`: `γ_k` moves the `k`-th point only. -/
def nodeKT_Kron (z : Fin m → ℂ) : Prop := ∀ i k, γ k (z i) = if i = k then 1 else 0

lemma nodeKT_G_pts {z : Fin m → ℂ} (hK : nodeKT_Kron γ z) (c : Fin m → ℂ) (i : Fin m) :
    nodeKT_G γ c (z i) = c i := by
  rw [nodeKT_G, Finset.sum_eq_single i (fun k _ hk => by rw [hK i k, if_neg (Ne.symm hk),
    mul_zero]) (fun h => absurd (Finset.mem_univ i) h), hK i i, if_pos rfl, mul_one]

/-- `ψ_c` moves the `i`-th point `z_i` to `z_i + c_i`. -/
lemma nodeKT_psi_pts {z : Fin m → ℂ} (hK : nodeKT_Kron γ z) (c : Fin m → ℂ) (i : Fin m) :
    nodeKT_psi γ c (z i) = z i + c i := by
  rw [nodeKT_psi, nodeKT_G_pts γ hK]

/-- `ψ_c` is the identity near `∞`. -/
lemma nodeKT_psi_far {R : ℝ} (hR : ∀ k (z : ℂ), R ≤ ‖z‖ → γ k z = 0) (c : Fin m → ℂ) {z : ℂ}
    (hz : R ≤ ‖z‖) : nodeKT_psi γ c z = z := by
  simp [nodeKT_psi, nodeKT_G, hR _ _ hz]

variable (hγ : ∀ k, ContDiff ℝ ∞ (γ k))

/-- `∂γ_k/∂z`. -/
def nodeKT_bz (k : Fin m) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ (γ k) z 1 - Complex.I * fderiv ℝ (γ k) z Complex.I)

/-- The coefficients `a = 1 + Σ c_k ∂γ_k/∂z`, `b = Σ c_k ∂γ_k/∂z̄` of `Dψ_c`. -/
def nodeKT_a (c : Fin m → ℂ) (z : ℂ) : ℂ := 1 + ∑ k, c k * nodeKT_bz γ k z

def nodeKT_b (c : Fin m → ℂ) (z : ℂ) : ℂ := ∑ k, c k * dbar nodeKS_J (γ k) z

include hγ in
lemma nodeKT_hasFDerivAt_G (c : Fin m → ℂ) (z : ℂ) :
    HasFDerivAt (nodeKT_G γ c) (∑ k, c k • fderiv ℝ (γ k) z) z := by
  have h : ∀ k ∈ (Finset.univ : Finset (Fin m)), HasFDerivAt (fun y => c k * γ k y)
      (c k • fderiv ℝ (γ k) z) z := fun k _ =>
    (((hγ k).differentiable (by simp)) z).hasFDerivAt.const_mul (c k)
  exact HasFDerivAt.fun_sum h

include hγ in
lemma nodeKT_psi_fderiv (c : Fin m → ℂ) (z v : ℂ) :
    fderiv ℝ (nodeKT_psi γ c) z v =
      nodeKT_a γ c z * v + nodeKT_b γ c z * (starRingEnd ℂ) v := by
  have h : HasFDerivAt (nodeKT_psi γ c)
      (ContinuousLinearMap.id ℝ ℂ + ∑ k, c k • fderiv ℝ (γ k) z) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).add (nodeKT_hasFDerivAt_G γ hγ c z)
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.id_apply, sum_apply, smul_apply, smul_eq_mul]
  rw [nodeKT_a, nodeKT_b, add_mul, one_mul, Finset.sum_mul, Finset.sum_mul, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nodeKT_fderiv_split (γ k) z v, nodeKT_bz]
  ring

/-- `D = |a|² - |b|²`. -/
def nodeKT_D (c : Fin m → ℂ) (z : ℂ) : ℂ :=
  nodeKT_a γ c z * (starRingEnd ℂ) (nodeKT_a γ c z) -
    nodeKT_b γ c z * (starRingEnd ℂ) (nodeKT_b γ c z)

/-- `μ = i + 2i |b|²/D`. -/
def nodeKT_mu (c : Fin m → ℂ) (z : ℂ) : ℂ :=
  Complex.I + 2 * Complex.I * (nodeKT_b γ c z * (starRingEnd ℂ) (nodeKT_b γ c z)) /
    nodeKT_D γ c z

/-- `ν = 2i ā b/D`. -/
def nodeKT_nu (c : Fin m → ℂ) (z : ℂ) : ℂ :=
  2 * Complex.I * ((starRingEnd ℂ) (nodeKT_a γ c z) * nodeKT_b γ c z) / nodeKT_D γ c z

/-- **The frozen complex structure** `j*(c) = ψ_c^* i`: `v ↦ μ v + ν v̄`. -/
def nodeKT_jstar (c : Fin m → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  nodeKT_mu γ c z • ContinuousLinearMap.id ℝ ℂ +
    nodeKT_nu γ c z • Complex.conjCLE.toContinuousLinearMap

lemma nodeKT_jstar_apply (c : Fin m → ℂ) (z v : ℂ) :
    nodeKT_jstar γ c z v = nodeKT_mu γ c z * v + nodeKT_nu γ c z * (starRingEnd ℂ) v := rfl

lemma nodeKT_D_conj (c : Fin m → ℂ) (z : ℂ) :
    (starRingEnd ℂ) (nodeKT_D γ c z) = nodeKT_D γ c z := by
  simp only [nodeKT_D, map_sub, map_mul, Complex.conj_conj]
  ring

include hγ in
/-- **`ψ_c` is holomorphic from `j*(c)` to `i`**: `Dψ_c ∘ j*(c) = i Dψ_c` where `D ≠ 0`. -/
theorem nodeKT_psi_holo (c : Fin m → ℂ) (z : ℂ) (hD : nodeKT_D γ c z ≠ 0) (v : ℂ) :
    fderiv ℝ (nodeKT_psi γ c) z (nodeKT_jstar γ c z v) =
      Complex.I * fderiv ℝ (nodeKT_psi γ c) z v := by
  rw [nodeKT_psi_fderiv γ hγ, nodeKT_psi_fderiv γ hγ, nodeKT_jstar_apply]
  set a := nodeKT_a γ c z
  set b := nodeKT_b γ c z
  have hDc := nodeKT_D_conj γ c z
  have hDdef : nodeKT_D γ c z = a * (starRingEnd ℂ) a - b * (starRingEnd ℂ) b := rfl
  simp only [nodeKT_mu, nodeKT_nu, map_add, map_mul, map_div₀, hDc, Complex.conj_I,
    Complex.conj_conj, map_ofNat]
  set D := nodeKT_D γ c z
  field_simp
  rw [hDdef]
  ring

lemma nodeKT_a_zero (z : ℂ) : nodeKT_a γ 0 z = 1 := by simp [nodeKT_a]

lemma nodeKT_b_zero (z : ℂ) : nodeKT_b γ 0 z = 0 := by simp [nodeKT_b]

lemma nodeKT_D_zero (z : ℂ) : nodeKT_D γ 0 z = 1 := by
  simp [nodeKT_D, nodeKT_a_zero, nodeKT_b_zero]

/-- `j*(0) = i`. -/
lemma nodeKT_jstar_base (z v : ℂ) : nodeKT_jstar γ 0 z v = Complex.I * v := by
  simp [nodeKT_jstar_apply, nodeKT_mu, nodeKT_nu, nodeKT_b_zero]

/-! ## 3. The derivative at `c = 0` -/

/-- `δ ↦ Σ_k δ_k ∂γ_k/∂z̄(z)`, a real-linear map. -/
def nodeKT_bL (z : ℂ) : (Fin m → ℂ) →L[ℝ] ℂ :=
  ∑ k, dbar nodeKS_J (γ k) z • (ContinuousLinearMap.proj k : (Fin m → ℂ) →L[ℝ] ℂ)

lemma nodeKT_bL_apply (z : ℂ) (c : Fin m → ℂ) : nodeKT_bL γ z c = nodeKT_b γ c z := by
  simp only [nodeKT_bL, nodeKT_b, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma nodeKT_continuous_a (z : ℂ) : Continuous fun c => nodeKT_a γ c z := by
  unfold nodeKT_a
  exact continuous_const.add (continuous_finsetSum _ fun k _ =>
    (continuous_apply k).mul continuous_const)

lemma nodeKT_continuous_b (z : ℂ) : Continuous fun c => nodeKT_b γ c z := by
  unfold nodeKT_b
  exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const

lemma nodeKT_continuous_D (z : ℂ) : Continuous fun c => nodeKT_D γ c z := by
  have ha := nodeKT_continuous_a γ z
  have hb := nodeKT_continuous_b γ z
  unfold nodeKT_D
  exact (ha.mul (Complex.continuous_conj.comp ha)).sub (hb.mul (Complex.continuous_conj.comp hb))

/-- **The derivative of the frozen family**: `c ↦ j*(c)(z)` has derivative
`δ ↦ 2i (Σ_k δ_k ∂γ_k/∂z̄(z)) conj` at `c = 0`. -/
theorem nodeKT_hasFDerivAt_jstar (z : ℂ) :
    HasFDerivAt (fun c => nodeKT_jstar γ c z)
      ((nodeKT_bL γ z).smulRight ((2 * Complex.I) • Complex.conjCLE.toContinuousLinearMap))
      0 := by
  have hD0 : nodeKT_D γ 0 z ≠ 0 := by rw [nodeKT_D_zero]; exact one_ne_zero
  have hSmu : ContinuousAt (fun c => 2 * Complex.I * (starRingEnd ℂ) (nodeKT_b γ c z) /
      nodeKT_D γ c z) 0 :=
    ((continuous_const.mul (Complex.continuous_conj.comp
      (nodeKT_continuous_b γ z))).continuousAt).div (nodeKT_continuous_D γ z).continuousAt hD0
  have hRnu : ContinuousAt (fun c => 2 * Complex.I * (starRingEnd ℂ) (nodeKT_a γ c z) /
      nodeKT_D γ c z) 0 :=
    ((continuous_const.mul (Complex.continuous_conj.comp
      (nodeKT_continuous_a γ z))).continuousAt).div (nodeKT_continuous_D γ z).continuousAt hD0
  have hmu : HasFDerivAt (fun c => nodeKT_mu γ c z) (0 : (Fin m → ℂ) →L[ℝ] ℂ) 0 := by
    have e : (fun c => nodeKT_mu γ c z) = fun c => Complex.I + nodeKT_bL γ z c *
        (2 * Complex.I * (starRingEnd ℂ) (nodeKT_b γ c z) / nodeKT_D γ c z) := by
      funext c
      rw [nodeKT_bL_apply, nodeKT_mu]
      ring
    rw [e]
    have := (nodeKT_hasFDerivAt_lin_mul (nodeKT_bL γ z) hSmu).const_add Complex.I
    refine this.congr_fderiv ?_
    simp [nodeKT_b_zero]
  have hnu : HasFDerivAt (fun c => nodeKT_nu γ c z) ((2 * Complex.I) • nodeKT_bL γ z) 0 := by
    have e : (fun c => nodeKT_nu γ c z) = fun c => nodeKT_bL γ z c *
        (2 * Complex.I * (starRingEnd ℂ) (nodeKT_a γ c z) / nodeKT_D γ c z) := by
      funext c
      rw [nodeKT_bL_apply, nodeKT_nu]
      ring
    rw [e]
    refine (nodeKT_hasFDerivAt_lin_mul (nodeKT_bL γ z) hRnu).congr_fderiv ?_
    simp [nodeKT_a_zero, nodeKT_D_zero]
  have h := (hmu.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
    (hnu.smul_const Complex.conjCLE.toContinuousLinearMap)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun δ => ContinuousLinearMap.ext fun v => ?_)
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    zero_apply, zero_smul, zero_add, smul_apply, smul_eq_mul]
  try simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
  ring

/-- **The Kodaira differential** `Dj(δ) = ∂_c j*(c)|_{c = 0} δ` in the chart `χ`. -/
def nodeKT_Dj (δ : Fin m → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun c => nodeKT_jstar γ c z) 0 δ

/-- `Dj(δ) v = 2i (Σ_k δ_k ∂γ_k/∂z̄) v̄`. -/
theorem nodeKT_Dj_apply (δ : Fin m → ℂ) (z v : ℂ) :
    nodeKT_Dj γ δ z v = 2 * Complex.I * nodeKT_b γ δ z * (starRingEnd ℂ) v := by
  rw [nodeKT_Dj, (nodeKT_hasFDerivAt_jstar γ z).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, nodeKT_bL_apply]
  ring

/-! ## 4. The class of the Kodaira differential -/

include hγ in
lemma nodeKT_contDiff_G (c : Fin m → ℂ) : ContDiff ℝ ∞ (nodeKT_G γ c) := by
  unfold nodeKT_G
  exact ContDiff.sum fun k _ => contDiff_const.mul (hγ k)

lemma nodeKT_far_G (hF : nodeKT_FarAll γ) (c : Fin m → ℂ) : nodeKT_Far (nodeKT_G γ c) := by
  obtain ⟨R, hR, hfar⟩ := hF
  exact ⟨R, hR, fun z hz => by simp [nodeKT_G, hfar _ _ hz]⟩

include hγ in
/-- `∂G_δ/∂z̄ = Σ_k δ_k ∂γ_k/∂z̄`. -/
lemma nodeKT_dbar_G (δ : Fin m → ℂ) (z : ℂ) : dbar nodeKS_J (nodeKT_G γ δ) z = nodeKT_b γ δ z := by
  rw [nodeKS_dbar_apply, (nodeKT_hasFDerivAt_G γ hγ δ z).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, nodeKT_b, nodeKS_dbar_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The coefficients of `Dj(δ)` in the two charts (`0` near `w = 0`, where `ψ_c = id`). -/
def nodeKT_DjPair (δ : Fin m → ℂ) : (ℂ → ℂ) × (ℂ → ℂ) :=
  (fun z => nodeKT_Dj γ δ z 1, fun w => if w = 0 then 0 else
    w ^ 2 * ((starRingEnd ℂ) w ^ 2)⁻¹ * nodeKT_Dj γ δ w⁻¹ 1)

variable {γ}

include hγ in
/-- **`Dj(δ) = 2i ∂̄(G_δ ∂_z)`** as anti-linear forms. -/
theorem nodeKT_DjPair_eq (hF : nodeKT_FarAll γ) (δ : Fin m → ℂ) :
    nodeKT_DjPair γ δ = (2 * Complex.I) • nodeKS_dbarFun (nodeKT_vfOf (nodeKT_G γ δ)) := by
  have hmem := nodeKS_dbarFun_mem (nodeKT_vfOf_mem (nodeKT_contDiff_G γ hγ δ) (nodeKT_far_G γ hF δ))
  have hfirst : ∀ z, (nodeKS_dbarFun (nodeKT_vfOf (nodeKT_G γ δ))).1 z = nodeKT_b γ δ z :=
    fun z => nodeKT_dbar_G γ hγ δ z
  refine Prod.ext (funext fun z => ?_) (funext fun w => ?_)
  · change nodeKT_Dj γ δ z 1 =
      (2 * Complex.I) * (nodeKS_dbarFun (nodeKT_vfOf (nodeKT_G γ δ))).1 z
    rw [nodeKT_Dj_apply, hfirst, map_one, mul_one]
  · change (if w = 0 then 0 else w ^ 2 * ((starRingEnd ℂ) w ^ 2)⁻¹ * nodeKT_Dj γ δ w⁻¹ 1) =
        (2 * Complex.I) * (nodeKS_dbarFun (nodeKT_vfOf (nodeKT_G γ δ))).2 w
    by_cases hw : w = 0
    · subst hw
      have h0' : (nodeKS_dbarFun (nodeKT_vfOf (nodeKT_G γ δ))).2 0 = 0 := by
        change dbar nodeKS_J (nodeKT_vfOf (nodeKT_G γ δ)).2 0 = 0
        rw [dbar_congr (nodeKT_vfOf_snd_eventually (nodeKT_far_G γ hF δ))]
        exact nodeKS_dbar_holo (differentiableAt_const _)
      rw [if_pos rfl, h0', mul_zero]
    · rw [if_neg hw, hmem.2.2 w hw, nodeKT_Dj_apply, hfirst, map_one]
      ring

/-- The vector field `G_δ ∂_z` moving the points with velocity `δ`. -/
def nodeKT_Xi (hF : nodeKT_FarAll γ) (δ : Fin m → ℂ) : nodeKS_VF :=
  ⟨nodeKT_vfOf (nodeKT_G γ δ), nodeKT_vfOf_mem (nodeKT_contDiff_G γ hγ δ) (nodeKT_far_G γ hF δ)⟩

include hγ in
lemma nodeKT_DjPair_mem (hF : nodeKT_FarAll γ) (δ : Fin m → ℂ) :
    nodeKT_DjPair γ δ ∈ nodeKS_Om := by
  rw [nodeKT_DjPair_eq hγ hF]
  exact nodeKS_Om.smul_mem _ (nodeKS_dbarL (nodeKT_Xi hγ hF δ)).2

/-- The Kodaira differential `Dj(δ)` as an element of `Ω^{0,1}`. -/
def nodeKT_DjForm (hF : nodeKT_FarAll γ) (δ : Fin m → ℂ) : nodeKS_Om :=
  ⟨nodeKT_DjPair γ δ, nodeKT_DjPair_mem hγ hF δ⟩

lemma nodeKT_DjForm_eq (hF : nodeKT_FarAll γ) (δ : Fin m → ℂ) :
    nodeKT_DjForm hγ hF δ = (2 * Complex.I) • nodeKS_dbarL (nodeKT_Xi hγ hF δ) :=
  Subtype.ext (nodeKT_DjPair_eq hγ hF δ)

/-- **The Kodaira–Spencer class of the frozen family moving all points**: for points
`P_i = χ⁻¹(z_i)` and `γ_k(z_i) = δ_{ik}`, `[Dj(δ)] = KS_P (2iδ)`. -/
theorem nodeKT_KS_frozen (hF : nodeKT_FarAll γ) {P : Fin m → S2} (hP : Injective P)
    {z : Fin m → ℂ} (hz : ∀ i, P i = nodeU_chart.symm (z i)) (hK : nodeKT_Kron γ z)
    (δ : Fin m → ℂ) :
    (Submodule.Quotient.mk (nodeKT_DjForm hγ hF δ) : nodeKS_H1 P) =
      nodeKT_KS P hP ((2 * Complex.I) • δ) := by
  have hev : nodeKT_ev P (nodeKT_Xi hγ hF δ) = δ := by
    funext i
    rw [nodeKT_ev_apply, hz, nodeKT_co_chi_symm]
    exact nodeKT_G_pts γ hK δ i
  conv_rhs => rw [← hev, ← map_smul, nodeKT_KS_ev, map_smul]
  rw [nodeKT_DjForm_eq]

/-- **Independence of the choice of the `γ_k`**: two frozen families moving the same points
have the same Kodaira–Spencer classes. -/
theorem nodeKT_KS_frozen_indep {γ' : Fin m → ℂ → ℂ} (hγ' : ∀ k, ContDiff ℝ ∞ (γ' k))
    (hF : nodeKT_FarAll γ) (hF' : nodeKT_FarAll γ') {P : Fin m → S2} (hP : Injective P)
    {z : Fin m → ℂ} (hz : ∀ i, P i = nodeU_chart.symm (z i)) (hK : nodeKT_Kron γ z)
    (hK' : nodeKT_Kron γ' z) (δ : Fin m → ℂ) :
    (Submodule.Quotient.mk (nodeKT_DjForm hγ hF δ) : nodeKS_H1 P) =
      Submodule.Quotient.mk (nodeKT_DjForm hγ' hF' δ) := by
  rw [nodeKT_KS_frozen hγ hF hP hz hK, nodeKT_KS_frozen hγ' hF' hP hz hK']

/-! ## 5. Existence of the moving functions -/

/-- **The `γ_k` exist for distinct points `z_k`**: bumps of a common small radius. -/
theorem nodeKT_exists_moving {z : Fin m → ℂ} (hz : Injective z) :
    ∃ γ : Fin m → ℂ → ℂ, (∀ k, ContDiff ℝ ∞ (γ k)) ∧ nodeKT_FarAll γ ∧ nodeKT_Kron γ z := by
  have hev : ∀ᶠ N : ℕ in atTop, ∀ i k : Fin m, i ≠ k →
      1 / ((N : ℝ) + 1) ≤ dist (z i) (z k) := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    by_cases hik : i = k
    · exact Eventually.of_forall fun _ h => absurd hik h
    · exact (nodeKT_eventually_lt (dist_pos.2 (hz.ne hik))).mono fun _ h _ => h
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨fun k w => (nodeKT_bump (z k) N w : ℂ), fun k => nodeKT_contDiff_bump (z k) N,
    ⟨∑ k, ‖z k‖ + 1, by positivity, fun k w hw => ?_⟩, fun i k => ?_⟩
  · change (nodeKT_bump (z k) N w : ℂ) = 0
    rw [nodeKT_bump_far' (z k) N, Complex.ofReal_zero]
    rw [dist_eq_norm]
    have h1 := norm_sub_norm_le w (z k)
    have h2 : ‖z k‖ ≤ ∑ k, ‖z k‖ :=
      Finset.single_le_sum (f := fun k => ‖z k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    have h3 : 1 / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    linarith
  · by_cases hik : i = k
    · subst hik
      simp [nodeKT_bump_self]
    · rw [if_neg hik]
      change (nodeKT_bump (z k) N (z i) : ℂ) = 0
      rw [nodeKT_bump_far' (z k) N (hN i k hik), Complex.ofReal_zero]

end GWMemoir

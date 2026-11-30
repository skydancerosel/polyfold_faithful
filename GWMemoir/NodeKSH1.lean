import GWMemoir.NodeDef212
import GWMemoir.NodeSaMfdMob

/-!
# `H¹(α)` for the four-pointed spheres `S(κ)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (pp. 15–16): for a
nodal Riemann surface `α = (S, j, M, D)`, `Γ₀(α)` is the space of smooth sections of `TS → S`
vanishing at `|D| ∪ M`, `Ω^{0,1}(α)` the space of complex anti-linear sections of
`Hom_ℝ(TS, TS)`, `∂̄ : Γ₀(α) → Ω^{0,1}(α)` is represented in holomorphic coordinates by
`∂f/∂z̄ dz̄`, and `H¹(α) = Ω^{0,1}(α)/im ∂̄` (Proposition 2.5).

On the Riemann sphere we read sections through their coefficients in the two holomorphic charts
`z = χ` (the chart `nodeU_chart`, missing `-e₂`) and `w = σ = 1/z` (missing `e₂`):

* a vector field is `f ∂_z = f' ∂_w`; since `∂_z = -w² ∂_w`, the pair `(f, f')` of smooth
  functions satisfies `f'(w) = -w² f(1/w)` for `w ≠ 0` (`nodeKS_VF`);
* an anti-linear section of `Hom_ℝ(TS, TS)` is `g dz̄ ⊗ ∂_z = h dw̄ ⊗ ∂_w`; since
  `dz̄ = -w̄⁻² dw̄`, `h(w) = w² w̄⁻² g(1/w)` (`nodeKS_Om`);
* the complex structure acts on both by multiplication with `i`, so both are `ℂ`-submodules of
  `(ℂ → ℂ) × (ℂ → ℂ)`;
* `∂̄(f, f') = (∂f/∂z̄, ∂f'/∂w̄)` (`nodeKS_dbarL`), with `∂/∂z̄ = ½(∂_x + i ∂_y)` (`dbar`);
* a section vanishes at `y ∈ S²` if `f(χ y) = 0` for `y ≠ -e₂`, and `f'(0) = 0` at `y = -e₂`
  (`nodeKS_vanish`); `Γ₀(P)` (`nodeKS_Gam0`) and `H¹(P) = Ω^{0,1}/∂̄ Γ₀(P)` (`nodeKS_H1`).

Results:

* **`nodeKS_dbar_surjective`**: `∂̄ : Γ → Ω^{0,1}` is onto (sections without vanishing
  conditions), from the Cauchy transform in both charts (`exists_dbar_sphere`), applied to the
  pieces `cutS · g` and `(1 - cutS) · g / z²` of a form;
* **`nodeKS_dbar_ker`**: a vector field with `∂̄ξ = 0` is `(a + b z + c z²) ∂_z` (Liouville);
* **`nodeKS_finrank_H1`**: for the normal form `S(κ)`, `κ ∉ {0, 1}`, with marked points
  `1, ∞, 0, κ` in the chart `χ`, `dim_ℂ H¹ = 1 = 3g + #M - #D - 3`;
* **`memoir_proposition_2_5_sph`**: `∂̄ : Γ₀(S(κ)) → Ω^{0,1}` is complex linear and injective
  and its cokernel has complex dimension `1`;
* **`nodeKS_H1_pts3_subsingleton`**: `H¹ = 0` for the sphere with the special points
  `e₀, e₁, e₂` of each sphere of `twoSpheres`.

`NodeKSSec` identifies these coefficient spaces with the sections of `TS²` and the anti-linear
sections of `Hom_ℝ(TS², TS²)`.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Multiplication by `i` and `∂/∂z̄` on `ℂ` -/

/-- Multiplication by `i` on `ℂ`, as a real-linear map. -/
def nodeKS_J : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ

lemma nodeKS_J_apply (v : ℂ) : nodeKS_J v = Complex.I * v := rfl

lemma nodeKS_J_sq (v : ℂ) : nodeKS_J (nodeKS_J v) = -v := by
  rw [nodeKS_J_apply, nodeKS_J_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

lemma nodeKS_cmulL (c v : ℂ) : cmulL nodeKS_J c v = c * v := by
  rw [cmulL_apply, nodeKS_J_apply, Complex.real_smul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

lemma nodeKS_dbar_apply (F : ℂ → ℂ) (z : ℂ) :
    dbar nodeKS_J F z = (1 / 2 : ℂ) * (fderiv ℝ F z 1 + Complex.I * fderiv ℝ F z Complex.I) := by
  rw [dbar, nodeKS_J_apply, Complex.real_smul]
  push_cast
  ring

/-- `∂/∂z̄` of a smooth function is smooth. -/
lemma nodeKS_contDiff_dbar {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dbar nodeKS_J F) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by simp)
  have e : dbar nodeKS_J F = fun z =>
      (1 / 2 : ℂ) * (fderiv ℝ F z 1 + Complex.I * fderiv ℝ F z Complex.I) :=
    funext (nodeKS_dbar_apply F)
  rw [e]
  exact contDiff_const.mul ((h.clm_apply contDiff_const).add
    (contDiff_const.mul (h.clm_apply contDiff_const)))

/-- `∂/∂z̄ (p F) = p ∂F/∂z̄` for `p` holomorphic. -/
lemma nodeKS_dbar_holo_mul {p F : ℂ → ℂ} {z : ℂ} (hp : DifferentiableAt ℂ p z)
    (hF : DifferentiableAt ℝ F z) :
    dbar nodeKS_J (fun u => p u * F u) z = p z * dbar nodeKS_J F z := by
  have hpR : DifferentiableAt ℝ p z := hp.restrictScalars ℝ
  rw [nodeKS_dbar_apply, nodeKS_dbar_apply, (hpR.hasFDerivAt.fun_mul hF.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    nodeSaMfd_fderiv_apply hp]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `∂/∂z̄ p = 0` for `p` holomorphic. -/
lemma nodeKS_dbar_holo {p : ℂ → ℂ} {z : ℂ} (hp : DifferentiableAt ℂ p z) :
    dbar nodeKS_J p z = 0 := by
  rw [nodeKS_dbar_apply, nodeSaMfd_fderiv_apply hp, nodeSaMfd_fderiv_apply hp]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma nodeKS_dbar_const_mul {F : ℂ → ℂ} {z : ℂ} (c : ℂ) (hF : DifferentiableAt ℝ F z) :
    dbar nodeKS_J (fun u => c * F u) z = c * dbar nodeKS_J F z :=
  nodeKS_dbar_holo_mul (p := fun _ => c) (differentiableAt_const c) hF

/-- **A function with `∂F/∂z̄ = 0` at `z` is complex differentiable at `z`.** -/
lemma nodeKS_differentiableAt_of_dbar {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (h : dbar nodeKS_J F z = 0) : DifferentiableAt ℂ F z := by
  set L := fderiv ℝ F z
  have hI : L Complex.I = Complex.I * L 1 := by
    rw [nodeKS_dbar_apply] at h
    have h' : L 1 + Complex.I * L Complex.I = 0 := by
      have := mul_eq_zero.1 h
      rcases this with h0 | h0
      · norm_num at h0
      · exact h0
    have e : L Complex.I = -Complex.I * (Complex.I * L Complex.I) := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [e, show Complex.I * L Complex.I = -L 1 by linear_combination h']
    ring
  have hL : ∀ v : ℂ, L v = v * L 1 := by
    intro v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hI, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im v]
    ring
  let L' : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L 1)
  have hres : L'.restrictScalars ℝ = L := by
    ext v
    simp only [ContinuousLinearMap.coe_restrictScalars', L', ContinuousLinearMap.smulRight_apply,
      smul_eq_mul]
    rw [hL v]
    rfl
  exact (hasFDerivAt_of_restrictScalars ℝ hF.hasFDerivAt hres).differentiableAt

/-- Two continuous functions on `ℂ` that agree off `0` agree. -/
lemma nodeKS_eq_of_ne_zero {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ w, w ≠ 0 → f w = g w) : f = g :=
  hf.ext_on (dense_compl_singleton 0) hg fun w hw => h w hw

/-- A function smooth off `0` and vanishing near `0` is smooth. -/
lemma nodeKS_contDiff_of_eventually {F : ℂ → ℂ} (h0 : F =ᶠ[𝓝 0] fun _ => 0)
    (hne : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ F w) : ContDiff ℝ ∞ F := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    exact contDiffAt_const.congr_of_eventuallyEq h0
  · exact hne w hw

/-- `w ↦ φ(1/w)` is smooth at `w ≠ 0` for `φ` smooth. -/
lemma nodeKS_contDiffAt_comp_inv {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => φ u⁻¹) w :=
  hφ.contDiffAt.comp w (contDiffAt_inv ℝ hw)

lemma nodeKS_contDiffAt_conj_sq_inv {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : ℂ => ((starRingEnd ℂ) u ^ 2)⁻¹) w := by
  have hc : ContDiff ℝ ∞ (fun u : ℂ => (starRingEnd ℂ) u ^ 2) :=
    (Complex.conjCLE.contDiff (n := ∞)).pow 2
  refine hc.contDiffAt.inv ?_
  exact pow_ne_zero 2 ((map_ne_zero _).2 hw)

/-! ## 2. The cut-off `cutS` -/

lemma nodeKS_cutS_eq_one {z : ℂ} (h : ‖z‖ < 1 / 2) : cutS z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hq : (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) ≤ -1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

lemma nodeKS_cutS_eq_zero {z : ℂ} (h : 2 < ‖z‖) : cutS z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hq : 1 / 2 ≤ (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

lemma nodeKS_cutS_zero : cutS 0 = 1 := nodeKS_cutS_eq_one (by simp)

/-! ## 3. Vector fields and anti-linear forms on the sphere, in the two charts -/

/-- `w ↦ -w²`: the vector field `∂_z` in the chart `w = 1/z` (`∂_z = -w² ∂_w`). -/
lemma nodeKS_inv_sq_mul {w : ℂ} (hw : w ≠ 0) : w ^ 2 * (w⁻¹) ^ 2 = 1 := by
  field_simp

/-- **Smooth vector fields on `S²`** (sections of `TS²`): pairs `(f, f')` of smooth functions,
the coefficients of `f ∂_z = f' ∂_w`, with `f'(w) = -w² f(1/w)` for `w ≠ 0`. -/
def nodeKS_VF : Submodule ℂ ((ℂ → ℂ) × (ℂ → ℂ)) where
  carrier := {X | ContDiff ℝ ∞ X.1 ∧ ContDiff ℝ ∞ X.2 ∧
    ∀ w : ℂ, w ≠ 0 → X.2 w = -(w ^ 2) * X.1 w⁻¹}
  add_mem' := by
    rintro X Y ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨h1.add k1, h2.add k2, fun w hw => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h3 w hw, k3 w hw]
    ring
  zero_mem' := ⟨contDiff_const, contDiff_const, fun w _ => by simp⟩
  smul_mem' := by
    rintro c X ⟨h1, h2, h3⟩
    refine ⟨h1.const_smul c, h2.const_smul c, fun w hw => ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, h3 w hw]
    ring

/-- **Smooth anti-linear sections of `Hom_ℝ(TS², TS²)`**: pairs `(g, h)` of smooth functions,
the coefficients of `g dz̄ ⊗ ∂_z = h dw̄ ⊗ ∂_w`, with `h(w) = w² w̄⁻² g(1/w)` for `w ≠ 0`. -/
def nodeKS_Om : Submodule ℂ ((ℂ → ℂ) × (ℂ → ℂ)) where
  carrier := {η | ContDiff ℝ ∞ η.1 ∧ ContDiff ℝ ∞ η.2 ∧
    ∀ w : ℂ, w ≠ 0 → η.2 w = w ^ 2 * ((starRingEnd ℂ) w ^ 2)⁻¹ * η.1 w⁻¹}
  add_mem' := by
    rintro X Y ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨h1.add k1, h2.add k2, fun w hw => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h3 w hw, k3 w hw]
    ring
  zero_mem' := ⟨contDiff_const, contDiff_const, fun w _ => by simp⟩
  smul_mem' := by
    rintro c X ⟨h1, h2, h3⟩
    refine ⟨h1.const_smul c, h2.const_smul c, fun w hw => ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, h3 w hw]
    ring

/-- `∂̄` on coefficients: `(f, f') ↦ (∂f/∂z̄, ∂f'/∂w̄)`. -/
def nodeKS_dbarFun (X : (ℂ → ℂ) × (ℂ → ℂ)) : (ℂ → ℂ) × (ℂ → ℂ) :=
  (dbar nodeKS_J X.1, dbar nodeKS_J X.2)

/-- `∂̄` maps vector fields to anti-linear forms: the coefficients transform correctly. -/
theorem nodeKS_dbarFun_mem {X : (ℂ → ℂ) × (ℂ → ℂ)} (hX : X ∈ nodeKS_VF) :
    nodeKS_dbarFun X ∈ nodeKS_Om := by
  obtain ⟨h1, h2, h3⟩ := hX
  refine ⟨nodeKS_contDiff_dbar h1, nodeKS_contDiff_dbar h2, fun w hw => ?_⟩
  change dbar nodeKS_J X.2 w = w ^ 2 * ((starRingEnd ℂ) w ^ 2)⁻¹ * dbar nodeKS_J X.1 w⁻¹
  have ev : X.2 =ᶠ[𝓝 w] fun u => -(u ^ 2) * X.1 u⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hw] with u hu
    exact h3 u hu
  have hd1 : DifferentiableAt ℝ X.1 w⁻¹ := (h1.differentiable (by simp)) _
  have hdi : DifferentiableAt ℝ (fun u => X.1 u⁻¹) w :=
    hd1.comp w ((hasFDerivAt_inv_real hw).differentiableAt)
  rw [dbar_congr ev, nodeKS_dbar_holo_mul (p := fun u => -(u ^ 2)) (by fun_prop) hdi,
    dbar_comp_inv nodeKS_J_sq hw hd1, nodeKS_cmulL]
  simp only [map_neg, map_inv₀, map_pow]
  ring

lemma nodeKS_VF_differentiable {X : (ℂ → ℂ) × (ℂ → ℂ)} (hX : X ∈ nodeKS_VF) :
    Differentiable ℝ X.1 ∧ Differentiable ℝ X.2 :=
  ⟨hX.1.differentiable (by simp), hX.2.1.differentiable (by simp)⟩

/-- **The Cauchy–Riemann operator `∂̄ : Γ → Ω^{0,1}`** on all smooth vector fields of `S²`. -/
def nodeKS_dbarL : nodeKS_VF →ₗ[ℂ] nodeKS_Om where
  toFun X := ⟨nodeKS_dbarFun X, nodeKS_dbarFun_mem X.2⟩
  map_add' X Y := by
    have hX := nodeKS_VF_differentiable X.2
    have hY := nodeKS_VF_differentiable Y.2
    apply Subtype.ext
    change nodeKS_dbarFun (X.1 + Y.1) = nodeKS_dbarFun X.1 + nodeKS_dbarFun Y.1
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
    · exact dbar_add (J₀ := nodeKS_J) (hX.1 z) (hY.1 z)
    · exact dbar_add (J₀ := nodeKS_J) (hX.2 z) (hY.2 z)
  map_smul' c X := by
    have hX := nodeKS_VF_differentiable X.2
    apply Subtype.ext
    change nodeKS_dbarFun (c • X.1) = c • nodeKS_dbarFun X.1
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
    · exact nodeKS_dbar_const_mul c (hX.1 z)
    · exact nodeKS_dbar_const_mul c (hX.2 z)

lemma nodeKS_dbarL_apply (X : nodeKS_VF) : (nodeKS_dbarL X : (ℂ → ℂ) × (ℂ → ℂ)) =
    nodeKS_dbarFun X := rfl

/-! ## 4. `∂̄ : Γ → Ω^{0,1}` is onto -/

/-- **`∂̄ξ = η` for vector fields on `S²`** (`H^{0,1}(TS²) = 0`): every smooth anti-linear form is
`∂̄` of a smooth vector field.  The form is split as `cutS · g + (1 - cutS) · g`; the first piece
is a form with values in the trivial bundle, the second is `z²` times one, and both are solved
by the Cauchy transform in the two charts (`exists_dbar_sphere`). -/
theorem nodeKS_dbar_surjective : Surjective nodeKS_dbarL := by
  rintro ⟨η, hg, hh, hr⟩
  set g := η.1
  set h := η.2
  -- the first piece, `cutS · g`, as a form with values in the trivial bundle
  set g₁ : ℂ → ℂ := fun z => (cutS z : ℂ) * g z with hg₁_def
  set h₁ : ℂ → ℂ := fun w => if w = 0 then 0 else -((starRingEnd ℂ) w ^ 2)⁻¹ * g₁ w⁻¹
    with hh₁_def
  have hcut : ContDiff ℝ ∞ (fun z : ℂ => (cutS z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_cutS
  have hg₁ : ContDiff ℝ ∞ g₁ := hcut.mul hg
  have hh₁0 : h₁ =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    by_cases hw0 : w = 0
    · simp [h₁, hw0]
    · have hn : 2 < ‖w⁻¹‖ := by
        rw [norm_inv]
        have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
        rw [mem_ball_zero_iff] at hw
        rw [lt_inv_comm₀ (by norm_num) hpos]
        linarith
      simp [h₁, hw0, g₁, nodeKS_cutS_eq_zero hn]
  have hh₁ : ContDiff ℝ ∞ h₁ := by
    refine nodeKS_contDiff_of_eventually hh₁0 fun w hw => ?_
    have ev : (fun u => -((starRingEnd ℂ) u ^ 2)⁻¹ * g₁ u⁻¹) =ᶠ[𝓝 w] h₁ := by
      filter_upwards [isOpen_ne.mem_nhds hw] with u hu
      simp [h₁, hu]
    exact ((nodeKS_contDiffAt_conj_sq_inv hw).neg.mul
      (nodeKS_contDiffAt_comp_inv hg₁ hw)).congr_of_eventuallyEq ev.symm
  have hr₁ : ∀ w ≠ 0, h₁ w = cmulL nodeKS_J (-((starRingEnd ℂ) w ^ 2)⁻¹) (g₁ w⁻¹) := by
    intro w hw
    rw [nodeKS_cmulL]
    simp [h₁, hw]
  obtain ⟨F₁, F₁', hF₁, hF₁', hdF₁, hdF₁', hFF₁⟩ := exists_dbar_sphere nodeKS_J_sq hg₁ hh₁ hr₁
  -- the second piece, `(1 - cutS) · g = z² G₂`
  set g₂ : ℂ → ℂ := fun z => (1 - (cutS z : ℂ)) * g z with hg₂_def
  set G₂ : ℂ → ℂ := fun z => if z = 0 then 0 else (z ^ 2)⁻¹ * g₂ z with hG₂_def
  set H₂ : ℂ → ℂ := fun w => -((cutS w : ℂ) * h w) with hH₂_def
  have hg₂ : ContDiff ℝ ∞ g₂ := (contDiff_const.sub hcut).mul hg
  have hG₂0 : G₂ =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    rw [mem_ball_zero_iff] at hz
    by_cases hz0 : z = 0
    · simp [G₂, hz0]
    · simp [G₂, hz0, g₂, nodeKS_cutS_eq_one hz]
  have hG₂ : ContDiff ℝ ∞ G₂ := by
    refine nodeKS_contDiff_of_eventually hG₂0 fun w hw => ?_
    have ev : (fun u => (u ^ 2)⁻¹ * g₂ u) =ᶠ[𝓝 w] G₂ := by
      filter_upwards [isOpen_ne.mem_nhds hw] with u hu
      simp [G₂, hu]
    have hp : ContDiffAt ℝ ∞ (fun u : ℂ => (u ^ 2)⁻¹) w :=
      ((contDiff_id.pow 2).contDiffAt).inv (pow_ne_zero 2 hw)
    exact (hp.mul hg₂.contDiffAt).congr_of_eventuallyEq ev.symm
  have hH₂ : ContDiff ℝ ∞ H₂ := (hcut.mul hh).neg
  have hr₂ : ∀ w ≠ 0, H₂ w = cmulL nodeKS_J (-((starRingEnd ℂ) w ^ 2)⁻¹) (G₂ w⁻¹) := by
    intro w hw
    have hc : (cutS w⁻¹ : ℂ) = 1 - cutS w := by
      rw [show cutS w⁻¹ = 1 - cutS w by linarith [cutS_add_inv hw]]; push_cast; ring
    rw [nodeKS_cmulL]
    simp only [H₂, G₂, g₂, inv_eq_zero, hw, if_false, hc, hr w hw]
    have hcw : (starRingEnd ℂ) w ≠ 0 := (map_ne_zero _).2 hw
    field_simp
    ring
  obtain ⟨F₂, F₂', hF₂, hF₂', hdF₂, hdF₂', hFF₂⟩ := exists_dbar_sphere nodeKS_J_sq hG₂ hH₂ hr₂
  -- the vector field
  set X : (ℂ → ℂ) × (ℂ → ℂ) :=
    (fun z => F₁ z + z ^ 2 * F₂ z, fun w => -(w ^ 2) * F₁' w + (-1) * F₂' w) with hX_def
  have hX : X ∈ nodeKS_VF := by
    refine ⟨hF₁.add ((contDiff_id.pow 2).mul hF₂),
      ((contDiff_id.pow 2).neg.mul hF₁').add (contDiff_const.mul hF₂'), fun w hw => ?_⟩
    simp only [X, hFF₁ w hw, hFF₂ w hw]
    have e := nodeKS_inv_sq_mul hw
    linear_combination (F₂ w⁻¹) * e
  refine ⟨⟨X, hX⟩, ?_⟩
  apply Subtype.ext
  rw [nodeKS_dbarL_apply]
  have hd1 : Differentiable ℝ F₁ := hF₁.differentiable (by simp)
  have hd2 : Differentiable ℝ F₂ := hF₂.differentiable (by simp)
  have hd1' : Differentiable ℝ F₁' := hF₁'.differentiable (by simp)
  have hd2' : Differentiable ℝ F₂' := hF₂'.differentiable (by simp)
  refine Prod.ext (funext fun z => ?_) (funext fun w => ?_)
  · change dbar nodeKS_J (fun z => F₁ z + z ^ 2 * F₂ z) z = g z
    rw [dbar_add (F := F₁) (G := fun u => u ^ 2 * F₂ u) (hd1 z) (by fun_prop),
      nodeKS_dbar_holo_mul (p := fun u => u ^ 2) (by fun_prop) (hd2 z), hdF₁, hdF₂]
    by_cases hz : z = 0
    · simp [g₁, G₂, hz, nodeKS_cutS_zero]
    · simp only [g₁, G₂, g₂, hz, if_false]
      field_simp
      ring
  · change dbar nodeKS_J (fun w => -(w ^ 2) * F₁' w + (-1) * F₂' w) w = h w
    rw [dbar_add (F := fun u => -(u ^ 2) * F₁' u) (G := fun u => (-1) * F₂' u) (by fun_prop)
        (by fun_prop),
      nodeKS_dbar_holo_mul (p := fun u => -(u ^ 2)) (by fun_prop) (hd1' w),
      nodeKS_dbar_holo_mul (p := fun _ => (-1 : ℂ)) (by fun_prop) (hd2' w), hdF₁', hdF₂']
    by_cases hw : w = 0
    · simp [h₁, H₂, hw, nodeKS_cutS_zero]
    · have hc : (cutS w⁻¹ : ℂ) = 1 - cutS w := by
        rw [show cutS w⁻¹ = 1 - cutS w by linarith [cutS_add_inv hw]]; push_cast; ring
      simp only [h₁, H₂, g₁, hw, if_false, hc]
      rw [hr w hw]
      have hcw : (starRingEnd ℂ) w ≠ 0 := (map_ne_zero _).2 hw
      field_simp
      ring

/-! ## 5. The holomorphic vector fields -/

/-- The holomorphic vector field `(a + b z + c z²) ∂_z = -(a w² + b w + c) ∂_w`. -/
def nodeKS_quad (a b c : ℂ) : (ℂ → ℂ) × (ℂ → ℂ) :=
  (fun z => a + b * z + c * z ^ 2, fun w => -(a * w ^ 2 + b * w + c))

lemma nodeKS_quad_mem (a b c : ℂ) : nodeKS_quad a b c ∈ nodeKS_VF := by
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · change ContDiff ℝ ∞ fun z : ℂ => a + b * z + c * z ^ 2
    fun_prop
  · change ContDiff ℝ ∞ fun w : ℂ => -(a * w ^ 2 + b * w + c)
    fun_prop
  · simp only [nodeKS_quad]
    field_simp

lemma nodeKS_dbar_quad (a b c : ℂ) : nodeKS_dbarFun (nodeKS_quad a b c) = 0 := by
  refine Prod.ext (funext fun z => ?_) (funext fun w => ?_)
  · exact nodeKS_dbar_holo (p := fun z : ℂ => a + b * z + c * z ^ 2) (by fun_prop)
  · exact nodeKS_dbar_holo (p := fun w : ℂ => -(a * w ^ 2 + b * w + c)) (by fun_prop)

/-- An entire function with `|f(z)| ≤ M |z|²` for `|z| ≥ 1` is a polynomial of degree `≤ 2`
(Liouville's theorem for the third divided difference at `0`). -/
lemma nodeKS_quadratic_of_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ M * ‖z‖ ^ 2) :
    ∃ a b c : ℂ, ∀ z, f z = a + b * z + c * z ^ 2 := by
  have hds : ∀ {φ : ℂ → ℂ}, Differentiable ℂ φ → Differentiable ℂ (dslope φ 0) := fun hφ z =>
    ((Complex.differentiableOn_dslope Filter.univ_mem).2 hφ.differentiableOn).differentiableAt
      Filter.univ_mem
  have hexp : ∀ (φ : ℂ → ℂ) z, φ z = φ 0 + z * dslope φ 0 z := fun φ z => by
    have := sub_smul_dslope φ 0 z
    rw [sub_zero, smul_eq_mul] at this
    rw [this]; ring
  have d₃ : Differentiable ℂ (dslope (dslope (dslope f 0) 0) 0) := hds (hds (hds hf))
  have he : ∀ z, f z = f 0 + dslope f 0 0 * z + dslope (dslope f 0) 0 0 * z ^ 2 +
      z ^ 3 * dslope (dslope (dslope f 0) 0) 0 z := fun z => by
    rw [hexp f z, hexp (dslope f 0) z, hexp (dslope (dslope f 0) 0) z]; ring
  set g₁ := dslope f 0
  set g₂ := dslope g₁ 0
  set g₃ := dslope g₂ 0
  set K := M + ‖f 0‖ + ‖g₁ 0‖ + ‖g₂ 0‖
  have hK : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ * ‖g₃ z‖ ≤ K := by
    intro z hz
    have hz0 : 0 < ‖z‖ := by linarith
    have e : z ^ 3 * g₃ z = f z - f 0 - g₁ 0 * z - g₂ 0 * z ^ 2 := by rw [he z]; ring
    have hn : ‖z‖ ^ 3 * ‖g₃ z‖ ≤ ‖f z‖ + ‖f 0‖ + ‖g₁ 0‖ * ‖z‖ + ‖g₂ 0‖ * ‖z‖ ^ 2 := by
      have := congrArg norm e
      rw [norm_mul, norm_pow] at this
      rw [this]
      calc ‖f z - f 0 - g₁ 0 * z - g₂ 0 * z ^ 2‖
          ≤ ‖f z‖ + ‖f 0‖ + ‖g₁ 0 * z‖ + ‖g₂ 0 * z ^ 2‖ := by
            refine (norm_sub_le _ _).trans ?_
            refine add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
              le_rfl
        _ = _ := by rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
    have hfz := hM z hz
    have hb : ‖z‖ ^ 3 * ‖g₃ z‖ ≤ K * ‖z‖ ^ 2 := by
      have := norm_nonneg (f 0); have := norm_nonneg (g₁ 0)
      nlinarith
    have hz2 : 0 < ‖z‖ ^ 2 := by positivity
    nlinarith
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    d₃.continuous.continuousOn
  have hbd : Bornology.IsBounded (range g₃) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max K B, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ ≤ 1
    · exact (hB z (mem_closedBall_zero_iff.2 hz)).trans (le_max_right _ _)
    · push Not at hz
      have := hK z hz.le
      have hg := norm_nonneg (g₃ z)
      refine le_trans ?_ (le_max_left _ _)
      nlinarith
  have hc : ∀ z, g₃ z = g₃ 0 := fun z => d₃.apply_eq_apply_of_bounded hbd z 0
  have hd : g₃ 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖g₃ 0‖ := norm_pos_iff.2 hne
    set t : ℝ := max 1 (K / ‖g₃ 0‖ + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht2 : K / ‖g₃ 0‖ + 1 ≤ t := le_max_right _ _
    have h := hK (t : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact ht1)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), hc] at h
    have : K < t * ‖g₃ 0‖ := by
      have e : K = K / ‖g₃ 0‖ * ‖g₃ 0‖ := by field_simp
      rw [e]; nlinarith
    linarith
  exact ⟨f 0, g₁ 0, g₂ 0, fun z => by rw [he z, hc z, hd]; ring⟩

/-- **The kernel of `∂̄` on vector fields**: a smooth vector field with `∂̄ξ = 0` is
`(a + b z + c z²) ∂_z`. -/
theorem nodeKS_dbar_ker {X : (ℂ → ℂ) × (ℂ → ℂ)} (hX : X ∈ nodeKS_VF)
    (h0 : nodeKS_dbarFun X = 0) : ∃ a b c : ℂ, X = nodeKS_quad a b c := by
  obtain ⟨h1, h2, h3⟩ := hX
  have hd : Differentiable ℂ X.1 := fun z =>
    nodeKS_differentiableAt_of_dbar ((h1.differentiable (by simp)) z)
      (congrFun (congrArg Prod.fst h0) z)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    h2.continuous.continuousOn
  have hM : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖X.1 z‖ ≤ C * ‖z‖ ^ 2 := by
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
    have e : X.1 z = -(z ^ 2) * X.2 z⁻¹ := by
      rw [h3 z⁻¹ (inv_ne_zero hz0), inv_inv]
      field_simp
    have hw : z⁻¹ ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_inv]; exact inv_le_one_of_one_le₀ hz
    rw [e, norm_mul, norm_neg, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _ hw) (by positivity)
  obtain ⟨a, b, c, habc⟩ := nodeKS_quadratic_of_bound hd hM
  refine ⟨a, b, c, Prod.ext (funext habc) ?_⟩
  refine nodeKS_eq_of_ne_zero h2.continuous (by
    change Continuous fun w : ℂ => -(a * w ^ 2 + b * w + c); fun_prop) fun w hw => ?_
  rw [h3 w hw, habc]
  change _ = -(a * w ^ 2 + b * w + c)
  field_simp

/-! ## 6. Vanishing at the marked points, `Γ₀` and `H¹` -/

/-- A vector field vanishes at `y ∈ S²`: `f(χ y) = 0` for `y ≠ -e₂`, `f'(0) = 0` at `y = -e₂`
(`σ(-e₂) = 0`). -/
def nodeKS_vanish (X : (ℂ → ℂ) × (ℂ → ℂ)) (y : S2) : Prop :=
  (y = -pt 2 → X.2 0 = 0) ∧ (y ≠ -pt 2 → X.1 (nodeU_chart y) = 0)

/-- The vector fields vanishing at the points `P i`. -/
def nodeKS_vanishing {n : ℕ} (P : Fin n → S2) : Submodule ℂ ((ℂ → ℂ) × (ℂ → ℂ)) where
  carrier := {X | ∀ i, nodeKS_vanish X (P i)}
  add_mem' {X Y} hX hY i := ⟨fun h => by simp [(hX i).1 h, (hY i).1 h],
    fun h => by simp [(hX i).2 h, (hY i).2 h]⟩
  zero_mem' _ := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' c X hX i := ⟨fun h => by simp [(hX i).1 h], fun h => by simp [(hX i).2 h]⟩

/-- **`Γ₀(α)`**: smooth vector fields on `S²` vanishing at the marked points `P`. -/
def nodeKS_Gam0 {n : ℕ} (P : Fin n → S2) : Submodule ℂ ((ℂ → ℂ) × (ℂ → ℂ)) :=
  nodeKS_VF ⊓ nodeKS_vanishing P

/-- **`∂̄ : Γ₀(α) → Ω^{0,1}(α)`**. -/
def nodeKS_dbar0 {n : ℕ} (P : Fin n → S2) : nodeKS_Gam0 P →ₗ[ℂ] nodeKS_Om :=
  nodeKS_dbarL ∘ₗ Submodule.inclusion inf_le_left

lemma nodeKS_dbar0_apply {n : ℕ} (P : Fin n → S2) (X : nodeKS_Gam0 P) :
    (nodeKS_dbar0 P X : (ℂ → ℂ) × (ℂ → ℂ)) = nodeKS_dbarFun X := rfl

/-- **`H¹(α) = Ω^{0,1}(α)/im ∂̄`** for the sphere with marked points `P`, a complex vector
space. -/
abbrev nodeKS_H1 {n : ℕ} (P : Fin n → S2) : Type :=
  nodeKS_Om ⧸ LinearMap.range (nodeKS_dbar0 P)

/-- The marked points of `S(κ)` in the charts: `1` (`e₀`), `∞` (`-e₂`, `w = 0`), `0` (`e₂`) and
`κ`. -/
lemma nodeKS_mem_vanishing_pts {κ : ℂ} {X : (ℂ → ℂ) × (ℂ → ℂ)} :
    X ∈ nodeKS_vanishing (nodeDef212_pts κ) ↔
      X.1 1 = 0 ∧ X.2 0 = 0 ∧ X.1 0 = 0 ∧ X.1 κ = 0 := by
  have d0 : pt 0 ≠ -pt 2 := pt_ne_neg 0
  have d2 : pt 2 ≠ -pt 2 := nodeSa_pt2_ne_neg
  have d3 : nodeU_chart.symm κ ≠ -pt 2 := nodeSa_chi_symm_ne κ
  constructor
  · intro h
    have h0 : nodeKS_vanish X (pt 0) := h 0
    have h1 : nodeKS_vanish X (-pt 2) := h 1
    have h2 : nodeKS_vanish X (pt 2) := h 2
    have h3 : nodeKS_vanish X (nodeU_chart.symm κ) := h 3
    refine ⟨?_, h1.1 rfl, ?_, ?_⟩
    · have := h0.2 d0; rwa [nodeU_chart_pt0] at this
    · have := h2.2 d2; rwa [holChart_neg_pt2] at this
    · have := h3.2 d3; rwa [nodeSa_chi_chi_symm] at this
  · rintro ⟨e0, e1, e2, e3⟩ i
    fin_cases i
    · change nodeKS_vanish X (pt 0)
      exact ⟨fun h => absurd h d0, fun _ => by rw [nodeU_chart_pt0]; exact e0⟩
    · change nodeKS_vanish X (-pt 2)
      exact ⟨fun _ => e1, fun h => absurd rfl h⟩
    · change nodeKS_vanish X (pt 2)
      exact ⟨fun h => absurd h d2, fun _ => by rw [holChart_neg_pt2]; exact e2⟩
    · change nodeKS_vanish X (nodeU_chart.symm κ)
      exact ⟨fun h => absurd h d3, fun _ => by rw [nodeSa_chi_chi_symm]; exact e3⟩

/-! ## 7. A bump vector field at the fourth point -/

/-- Half the distance from `κ` to `{0, 1}`. -/
def nodeKS_r (κ : ℂ) : ℝ := min ‖κ‖ ‖κ - 1‖ / 2

lemma nodeKS_r_pos {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) : 0 < nodeKS_r κ := by
  have a := norm_pos_iff.2 h0
  have b := norm_pos_iff.2 (sub_ne_zero.2 h1)
  unfold nodeKS_r
  positivity

/-- A smooth bump at `κ`: `1` on `|z - κ| ≤ r/2`, `0` on `|z - κ| ≥ r`. -/
def nodeKS_bump {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) : ContDiffBump κ where
  rIn := nodeKS_r κ / 2
  rOut := nodeKS_r κ
  rIn_pos := by have := nodeKS_r_pos h0 h1; positivity
  rIn_lt_rOut := by have := nodeKS_r_pos h0 h1; linarith

variable {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1)

lemma nodeKS_bump_self : nodeKS_bump h0 h1 κ = 1 :=
  (nodeKS_bump h0 h1).one_of_mem_closedBall (mem_closedBall_self (by
    have := nodeKS_r_pos h0 h1; change 0 ≤ nodeKS_r κ / 2; positivity))

lemma nodeKS_bump_eq_zero {z : ℂ} (hz : nodeKS_r κ ≤ dist z κ) : nodeKS_bump h0 h1 z = 0 :=
  (nodeKS_bump h0 h1).zero_of_le_dist hz

lemma nodeKS_bump_zero : nodeKS_bump h0 h1 0 = 0 := by
  apply nodeKS_bump_eq_zero
  rw [dist_comm, dist_zero_right]
  have := norm_nonneg κ
  have : min ‖κ‖ ‖κ - 1‖ ≤ ‖κ‖ := min_le_left _ _
  unfold nodeKS_r; linarith

lemma nodeKS_bump_one : nodeKS_bump h0 h1 1 = 0 := by
  apply nodeKS_bump_eq_zero
  rw [dist_comm, dist_eq_norm]
  have := norm_nonneg (κ - 1)
  have : min ‖κ‖ ‖κ - 1‖ ≤ ‖κ - 1‖ := min_le_right _ _
  unfold nodeKS_r; linarith

lemma nodeKS_bump_far {z : ℂ} (hz : ‖κ‖ + nodeKS_r κ ≤ ‖z‖) : nodeKS_bump h0 h1 z = 0 := by
  apply nodeKS_bump_eq_zero
  rw [dist_eq_norm]
  have := norm_sub_norm_le z κ
  linarith

lemma nodeKS_contDiff_bump : ContDiff ℝ ∞ fun z => (nodeKS_bump h0 h1 z : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (nodeKS_bump h0 h1).contDiff

/-- The vector field `β ∂_z`, `β` the bump at `κ`; it vanishes near `∞`. -/
def nodeKS_bumpVF : (ℂ → ℂ) × (ℂ → ℂ) :=
  (fun z => (nodeKS_bump h0 h1 z : ℂ),
    fun w => if w = 0 then 0 else -(w ^ 2) * (nodeKS_bump h0 h1 w⁻¹ : ℂ))

/-- `β ∂_z` vanishes near `∞`. -/
lemma nodeKS_bumpVF_snd_eventually : (nodeKS_bumpVF h0 h1).2 =ᶠ[𝓝 0] fun _ => 0 := by
  have hR : 0 < ‖κ‖ + nodeKS_r κ + 1 := by have := nodeKS_r_pos h0 h1; positivity
  filter_upwards [ball_mem_nhds (0 : ℂ) (inv_pos.2 hR)] with w hw
  rw [mem_ball_zero_iff] at hw
  by_cases hw0 : w = 0
  · simp [nodeKS_bumpVF, hw0]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hn : ‖κ‖ + nodeKS_r κ ≤ ‖w⁻¹‖ := by
      rw [norm_inv]
      have := (lt_inv_comm₀ hpos hR).1 hw
      linarith
    simp [nodeKS_bumpVF, hw0, nodeKS_bump_far h0 h1 hn]

lemma nodeKS_bumpVF_mem : nodeKS_bumpVF h0 h1 ∈ nodeKS_VF := by
  refine ⟨nodeKS_contDiff_bump h0 h1, ?_, fun w hw => by simp [nodeKS_bumpVF, hw]⟩
  refine nodeKS_contDiff_of_eventually (nodeKS_bumpVF_snd_eventually h0 h1) fun w hw => ?_
  have ev : (fun u => -(u ^ 2) * (nodeKS_bump h0 h1 u⁻¹ : ℂ)) =ᶠ[𝓝 w]
      (nodeKS_bumpVF h0 h1).2 := by
    filter_upwards [isOpen_ne.mem_nhds hw] with u hu
    simp [nodeKS_bumpVF, hu]
  have hp : ContDiffAt ℝ ∞ (fun u : ℂ => -(u ^ 2)) w := by fun_prop
  exact (hp.mul (nodeKS_contDiffAt_comp_inv (nodeKS_contDiff_bump h0 h1)
    hw)).congr_of_eventuallyEq ev.symm

/-- The bump vector field as an element of `Γ`. -/
def nodeKS_B : nodeKS_VF := ⟨nodeKS_bumpVF h0 h1, nodeKS_bumpVF_mem h0 h1⟩

/-- The class `[∂̄(β ∂_z)] ∈ H¹(S(κ))`. -/
def nodeKS_e : nodeKS_H1 (nodeDef212_pts κ) :=
  Submodule.Quotient.mk (nodeKS_dbarL (nodeKS_B h0 h1))

/-! ## 8. `dim_ℂ H¹(S(κ)) = 1` -/

/-- **Every class in `H¹(S(κ))` is a multiple of `[∂̄(β ∂_z)]`.**  Write `η = ∂̄ξ`; subtract the
holomorphic field with the values of `ξ` at `0, 1, ∞` and then a multiple of `β ∂_z`, which leaves
a section of `Γ₀`. -/
theorem nodeKS_H1_span (c : nodeKS_H1 (nodeDef212_pts κ)) : ∃ e : ℂ, e • nodeKS_e h0 h1 = c := by
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨X, hX⟩ := nodeKS_dbar_surjective η
  set a := (X : (ℂ → ℂ) × (ℂ → ℂ)).1 0
  set cc := -(X : (ℂ → ℂ) × (ℂ → ℂ)).2 0
  set b := (X : (ℂ → ℂ) × (ℂ → ℂ)).1 1 - a - cc
  set Q : nodeKS_VF := ⟨nodeKS_quad a b cc, nodeKS_quad_mem a b cc⟩
  set Y : nodeKS_VF := X - Q
  set e := (Y : (ℂ → ℂ) × (ℂ → ℂ)).1 κ
  set Z : nodeKS_VF := Y - e • nodeKS_B h0 h1
  have hZv : (Z : (ℂ → ℂ) × (ℂ → ℂ)) ∈ nodeKS_vanishing (nodeDef212_pts κ) := by
    rw [nodeKS_mem_vanishing_pts]
    simp only [Z, Y, Q, nodeKS_B, nodeKS_bumpVF, nodeKS_quad, e, Submodule.coe_sub,
      Submodule.coe_smul, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nodeKS_bump_zero, nodeKS_bump_one,
      nodeKS_bump_self, b, cc, a]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  refine ⟨e, ?_⟩
  have hQ : nodeKS_dbarL Q = 0 := Subtype.ext (nodeKS_dbar_quad a b cc)
  have hmem : η - e • nodeKS_dbarL (nodeKS_B h0 h1) ∈ LinearMap.range
      (nodeKS_dbar0 (nodeDef212_pts κ)) := by
    refine ⟨⟨Z, Z.2, hZv⟩, ?_⟩
    have : nodeKS_dbar0 (nodeDef212_pts κ) ⟨Z, Z.2, hZv⟩ = nodeKS_dbarL Z := rfl
    rw [this]
    simp only [Z, Y, map_sub, map_smul, hX, hQ, sub_zero]
  rw [nodeKS_e, ← Submodule.Quotient.mk_smul]
  exact ((Submodule.Quotient.eq _).2 hmem).symm

/-- A vector field in `Γ₀(S(κ))` with `∂̄ξ = ∂̄(β ∂_z)` does not exist: the difference would be
holomorphic, vanish at `0, 1, ∞`, and take the value `1` at `κ`. -/
theorem nodeKS_e_ne_zero : nodeKS_e h0 h1 ≠ 0 := by
  intro h
  rw [nodeKS_e, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨Z, hZ⟩ := h
  set W : nodeKS_VF := nodeKS_B h0 h1 - Submodule.inclusion inf_le_left Z
  have hW : nodeKS_dbarFun W = 0 := by
    have : nodeKS_dbarL W = 0 := by
      simp only [W, map_sub]
      rw [← hZ]; exact sub_self _
    exact congrArg Subtype.val this
  obtain ⟨a, b, c, habc⟩ := nodeKS_dbar_ker W.2 hW
  have hv := (nodeKS_mem_vanishing_pts.1 Z.2.2)
  have hZc : ((Submodule.inclusion inf_le_left Z : nodeKS_VF) : (ℂ → ℂ) × (ℂ → ℂ)) = Z := rfl
  have e1 := congrFun (congrArg Prod.fst habc) 0
  have e2 := congrFun (congrArg Prod.snd habc) 0
  have e3 := congrFun (congrArg Prod.fst habc) 1
  have e4 := congrFun (congrArg Prod.fst habc) κ
  simp only [W, nodeKS_B, nodeKS_bumpVF, nodeKS_quad, Submodule.coe_sub, Prod.fst_sub,
    Prod.snd_sub, Pi.sub_apply, hZc, nodeKS_bump_zero, nodeKS_bump_one,
    nodeKS_bump_self, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2] at e1 e2 e3 e4
  push_cast at e1 e2 e3 e4
  have ha : a = 0 := by linear_combination -e1
  have hc : c = 0 := by linear_combination e2
  have hb : b = 0 := by linear_combination -e3 - ha - hc
  rw [ha, hb, hc] at e4
  norm_num at e4

include h0 h1 in
/-- **`dim_ℂ H¹(S(κ)) = 1`** (`3g + #M - #D - 3 = 0 + 4 - 0 - 3`). -/
theorem nodeKS_finrank_H1 : Module.finrank ℂ (nodeKS_H1 (nodeDef212_pts κ)) = 1 :=
  finrank_eq_one_iff'.2 ⟨nodeKS_e h0 h1, nodeKS_e_ne_zero h0 h1, nodeKS_H1_span h0 h1⟩

/-- **`∂̄` is injective on `Γ₀(S(κ))`**: a holomorphic vector field vanishing at `0, 1, ∞` is
zero. -/
theorem nodeKS_dbar0_injective : Injective (nodeKS_dbar0 (nodeDef212_pts κ)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Z hZ
  have h0' : nodeKS_dbarFun (Z : (ℂ → ℂ) × (ℂ → ℂ)) = 0 := congrArg Subtype.val hZ
  obtain ⟨a, b, c, habc⟩ := nodeKS_dbar_ker Z.2.1 h0'
  have hv := nodeKS_mem_vanishing_pts.1 Z.2.2
  have e1 := hv.2.2.1; have e2 := hv.2.1; have e3 := hv.1
  rw [habc] at e1 e2 e3
  simp only [nodeKS_quad] at e1 e2 e3
  have ha : a = 0 := by linear_combination e1
  have hc : c = 0 := by linear_combination -e2 - 0 * ha
  have hb : b = 0 := by linear_combination e3 - ha - hc
  apply Subtype.ext
  change (Z : (ℂ → ℂ) × (ℂ → ℂ)) = 0
  rw [habc, ha, hb, hc]
  refine Prod.ext (funext fun z => ?_) (funext fun w => ?_) <;> simp [nodeKS_quad]

include h0 h1 in
/-- **Memoir Proposition 2.5 at the normal forms `S(κ)`**, `κ ∉ {0, 1}` (genus `0`, four marked
points, no nodes): `∂̄ : Γ₀(α) → Ω^{0,1}(α)` is complex linear (a `ℂ`-linear map) and injective,
and `H¹(α) = Ω^{0,1}(α)/im ∂̄` has complex dimension `3g + #M - #D - 3 = 1`, so the index is
`-1`. -/
theorem memoir_proposition_2_5_sph :
    Injective (nodeKS_dbar0 (nodeDef212_pts κ)) ∧
      Module.finrank ℂ (nodeKS_H1 (nodeDef212_pts κ)) = 3 * 0 + 4 - 0 - 3 :=
  ⟨nodeKS_dbar0_injective, nodeKS_finrank_H1 h0 h1⟩

/-! ## 9. The three-pointed sphere -/

/-- The points `e₀, e₁, e₂`; in the chart `χ`, `1, i, 0`.  They are the special points (two
marked points and the nodal point `e₂`) of each sphere of `twoSpheres`. -/
def nodeKS_pts3 : Fin 3 → S2 := ![pt 0, pt 1, pt 2]

lemma nodeKS_mem_vanishing_pts3 {X : (ℂ → ℂ) × (ℂ → ℂ)} :
    X ∈ nodeKS_vanishing nodeKS_pts3 ↔ X.1 1 = 0 ∧ X.1 Complex.I = 0 ∧ X.1 0 = 0 := by
  have d0 : pt 0 ≠ -pt 2 := pt_ne_neg 0
  have d1 : pt 1 ≠ -pt 2 := pt_ne_neg 1
  have d2 : pt 2 ≠ -pt 2 := nodeSa_pt2_ne_neg
  constructor
  · intro h
    have h0 : nodeKS_vanish X (pt 0) := h 0
    have h1 : nodeKS_vanish X (pt 1) := h 1
    have h2 : nodeKS_vanish X (pt 2) := h 2
    refine ⟨?_, ?_, ?_⟩
    · have := h0.2 d0; rwa [nodeU_chart_pt0] at this
    · have := h1.2 d1; rwa [nodeU_chart_pt1] at this
    · have := h2.2 d2; rwa [holChart_neg_pt2] at this
  · rintro ⟨e0, e1, e2⟩ i
    fin_cases i
    · change nodeKS_vanish X (pt 0)
      exact ⟨fun h => absurd h d0, fun _ => by rw [nodeU_chart_pt0]; exact e0⟩
    · change nodeKS_vanish X (pt 1)
      exact ⟨fun h => absurd h d1, fun _ => by rw [nodeU_chart_pt1]; exact e1⟩
    · change nodeKS_vanish X (pt 2)
      exact ⟨fun h => absurd h d2, fun _ => by rw [holChart_neg_pt2]; exact e2⟩

/-- **`H¹ = 0` for the sphere with the three special points `e₀, e₁, e₂`**
(`3g + #M - #D - 3 = 0`): write `η = ∂̄ξ` and subtract the holomorphic field with the values of
`ξ` at `1, i, 0`. -/
theorem nodeKS_H1_pts3_subsingleton : Subsingleton (nodeKS_H1 nodeKS_pts3) := by
  refine ⟨fun c c' => ?_⟩
  suffices h : ∀ c : nodeKS_H1 nodeKS_pts3, c = 0 by rw [h c, h c']
  intro c
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨X, hX⟩ := nodeKS_dbar_surjective η
  set f := (X : (ℂ → ℂ) × (ℂ → ℂ)).1 with hf
  have hI : (1 + Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  set a := f 0
  set b := (f 1 + f Complex.I - 2 * f 0) / (1 + Complex.I)
  set cc := f 1 - f 0 - b
  set Q : nodeKS_VF := ⟨nodeKS_quad a b cc, nodeKS_quad_mem a b cc⟩
  set Y : nodeKS_VF := X - Q
  have hYv : (Y : (ℂ → ℂ) × (ℂ → ℂ)) ∈ nodeKS_vanishing nodeKS_pts3 := by
    rw [nodeKS_mem_vanishing_pts3]
    simp only [Y, Q, nodeKS_quad, Submodule.coe_sub, Prod.fst_sub, Pi.sub_apply, cc, b, a]
    rw [← hf]
    refine ⟨by ring, ?_, by ring⟩
    have hb : (f 1 + f Complex.I - 2 * f 0) / (1 + Complex.I) * (1 + Complex.I) =
        f 1 + f Complex.I - 2 * f 0 := div_mul_cancel₀ _ hI
    linear_combination (-1 : ℂ) * hb - (f 1 - f 0 - (f 1 + f Complex.I - 2 * f 0) /
      (1 + Complex.I)) * Complex.I_sq
  have hQ : nodeKS_dbarL Q = 0 := Subtype.ext (nodeKS_dbar_quad a b cc)
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨Y, Y.2, hYv⟩, ?_⟩
  have : nodeKS_dbar0 nodeKS_pts3 ⟨Y, Y.2, hYv⟩ = nodeKS_dbarL Y := rfl
  rw [this]
  simp only [Y, map_sub, hX, hQ, sub_zero]

end GWMemoir

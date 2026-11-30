import GWMemoir.GwIsoFormHatThm
import GWMemoir.NodeFibInj

/-!
# The forms on `S²` and their readings on `∂_s`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the fibre of `W`,
pp. 6–7), §2.4 (the polar coordinates at a nodal point, p. 51) and §3.1 (the fibre
`H^{2,δ₀}(S, Λ^{0,1} ⊗ u*TQ)` of p. 66, the action of `R(z) = 1/z`, Definition 3.11), at the
sphere with the nodal pair `{e₂, -e₂}` (`sphereNode`), along the constant map `u ≡ 0` into `E`.

The polar coordinate `σ(s, t) = χ⁻¹(e^{-2π(s+it)})` of the chart `χ` at `e₂` (`gwIsoCmp_P`) covers
`S² ∖ {±e₂}`, periodically in `t`.  At `y ≠ ±e₂` the vector `∂_s` (`gwIsoCmp_ds y`) is `∂_s σ` at
any `(s, t)` with `σ(s, t) = y`; it is never `0`, and `j ∂_s = ∂_t`.

* `gwIsoCmp_read ξ`: the reading `y ↦ ξ(y)(∂_s)` of a form, `0` at `±e₂`.
  **`gwIsoCmp_F_read`**: on `ℂ` it is the expression of the memoir in polar coordinates,
  `F(s + it) = ξ(σ(s, t))(∂_s σ(s, t))`.
* `gwIsoCmp_form J f`: the form with `ξ(∂_s) = f`, `ξ(∂_t) = -J(0) f`, anti-linear off the nodes.
* **`gwIsoCmp_readEquiv J`**: the forms on `S²` anti-linear for `J(0)` off the nodal points and
  `0` at them (`gwIsoCmp_forms`) are linearly isomorphic to their readings, the maps `S² → E`
  vanishing at `±e₂` (`gwIsoCmp_vals`).
* **`gwIsoCmp_read_pull`**: the pull-back along `R` reads `f ↦ -(f ∘ R)` (`gwIsoFHG_act`), since
  `R ∘ σ = σ ∘ (-id)` carries `∂_s` to `-∂_s`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The polar coordinate of `χ` -/

section Polar

/-- **The polar coordinate of the chart `χ` at `e₂`**: `σ(s, t) = χ⁻¹(e^{-2π(s+it)})`. -/
def gwIsoCmp_P (p : ℝ × ℝ) : S2 := nodeU_chart.symm (expPolar p)

lemma gwIsoCmp_P_eq (p : ℝ × ℝ) : gwIsoCmp_P p = nodeU_chart.symm (expPolar p) := rfl

lemma gwIsoCmp_P_polar (p : ℝ × ℝ) : gwIsoCmp_P p = sphereNode.polar nodeU_chart p := rfl

lemma gwIsoCmp_P_ne2 (p : ℝ × ℝ) : gwIsoCmp_P p ≠ pt 2 :=
  sobInv_chi_symm_ne_pt2 (expPolar_ne_zero p)

lemma gwIsoCmp_P_neg2 (p : ℝ × ℝ) : gwIsoCmp_P p ≠ -pt 2 := nodeSa_chi_symm_ne _

lemma gwIsoCmp_chi_P (p : ℝ × ℝ) : nodeU_chart (gwIsoCmp_P p) = expPolar p :=
  nodeSa_chi_chi_symm _

lemma gwIsoCmp_P_add_int (s t : ℝ) (n : ℤ) : gwIsoCmp_P (s, t + n) = gwIsoCmp_P (s, t) := by
  simp only [gwIsoCmp_P, expPolar_add_int]

lemma gwIsoCmp_expPolar (ζ : ℂ) : expPolar (ζ.re, ζ.im) = Complex.exp (-2 * Real.pi * ζ) := by
  simp only [expPolar]
  rw [Complex.re_add_im]

lemma gwIsoCmp_expPolar_neg (p : ℝ × ℝ) : expPolar (-p) = (expPolar p)⁻¹ := by
  simp only [expPolar, Prod.fst_neg, Prod.snd_neg, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- **The reading on `ℂ` in the polar coordinate**: `F_f(ζ) = f(σ(Re ζ, Im ζ))`. -/
lemma gwIsoCmp_F_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : S2 → E) (ζ : ℂ) :
    gwIsoFHG_F f ζ = f (gwIsoCmp_P (ζ.re, ζ.im)) := by
  rw [gwIsoCmp_P_eq, gwIsoCmp_expPolar]
  rfl

lemma gwIsoCmp_contMDiff_P : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ gwIsoCmp_P := by
  have hE : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ expPolar := by
    have := contDiff_expPolar_sh 0 0
    simp only [add_zero] at this
    exact this.contMDiff
  exact (contMDiff_holChart_symm (-1) (by norm_num)).comp hE

lemma gwIsoCmp_continuous_P : Continuous gwIsoCmp_P := gwIsoCmp_contMDiff_P.continuous

lemma gwIsoCmp_mdiff_P (p : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P p :=
  (gwIsoCmp_contMDiff_P p).mdifferentiableAt (by simp)

/-- **`∂_s σ(p)`**, in the tangent coordinates of `S²` at `σ(p)`. -/
def gwIsoCmp_D (p : ℝ × ℝ) : E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P p (1, 0)

lemma gwIsoCmp_D_add (q c : ℝ × ℝ) (hc : ∀ y, gwIsoCmp_P (y + c) = gwIsoCmp_P y) :
    gwIsoCmp_D (q + c) = gwIsoCmp_D q := by
  have ht : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => y + c) q :=
    (differentiableAt_id.add_const c).mdifferentiableAt
  have h := mfderiv_comp (f := fun y => y + c) (g := gwIsoCmp_P) q (gwIsoCmp_mdiff_P (q + c)) ht
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id] at h
  have e : (gwIsoCmp_P ∘ fun y => y + c) = gwIsoCmp_P := funext hc
  rw [e] at h
  have h' : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P q : ℝ × ℝ →L[ℝ] E2) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P (q + c)).comp
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := h
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] E2 => L (1, 0)) h').symm

/-- `∂_s σ` is `1`-periodic in `t`. -/
lemma gwIsoCmp_D_int (s t : ℝ) (n : ℤ) : gwIsoCmp_D (s, t + n) = gwIsoCmp_D (s, t) := by
  have := gwIsoCmp_D_add (s, t) (0, (n : ℝ)) fun y => by
    rw [show y + (0, (n : ℝ)) = (y.1, y.2 + n) by ext <;> simp, gwIsoCmp_P_add_int]
  rwa [show ((s, t) : ℝ × ℝ) + (0, (n : ℝ)) = (s, t + n) by ext <;> simp] at this

/-- **The point of `ℝ × ℝ` over `y`**: `-log χ(y) / 2π`. -/
def gwIsoCmp_lg (y : S2) : ℝ × ℝ :=
  ((-(Complex.log (nodeU_chart y)) / (2 * Real.pi)).re,
    (-(Complex.log (nodeU_chart y)) / (2 * Real.pi)).im)

lemma gwIsoCmp_P_lg {y : S2} (h2 : y ≠ pt 2) (hn : y ≠ -pt 2) : gwIsoCmp_P (gwIsoCmp_lg y) = y := by
  have hχ : nodeU_chart y ≠ 0 := fun e => h2 ((nodeSa_chi_eq_zero_iff hn).1 e)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [gwIsoCmp_P_eq, gwIsoCmp_lg, gwIsoCmp_expPolar]
  have e : -2 * (Real.pi : ℂ) * (-(Complex.log (nodeU_chart y)) / (2 * Real.pi)) =
      Complex.log (nodeU_chart y) := by
    field_simp
  rw [e, Complex.exp_log hχ, nodeSa_chi_symm_chi hn]

lemma gwIsoCmp_lg_P (p : ℝ × ℝ) : ∃ n : ℤ, gwIsoCmp_lg (gwIsoCmp_P p) = (p.1, p.2 + n) := by
  have h : Complex.exp (Complex.log (expPolar p)) =
      Complex.exp (-2 * Real.pi * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
    Complex.exp_log (expPolar_ne_zero p)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : -(Complex.log (expPolar p)) / (2 * Real.pi) =
      (p.1 : ℂ) + ((p.2 + ((-n : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    rw [hn]
    push_cast
    field_simp
    ring
  simp only [gwIsoCmp_lg, gwIsoCmp_chi_P, e]
  simp

/-- **The vector `∂_s` at `y`**: `∂_s σ` at the point `-log χ(y) / 2π`. -/
def gwIsoCmp_ds (y : S2) : E2 := gwIsoCmp_D (gwIsoCmp_lg y)

/-- `∂_s` at `σ(p)` is `∂_s σ(p)`. -/
lemma gwIsoCmp_ds_P (p : ℝ × ℝ) : gwIsoCmp_ds (gwIsoCmp_P p) = gwIsoCmp_D p := by
  obtain ⟨n, hn⟩ := gwIsoCmp_lg_P p
  rw [gwIsoCmp_ds, hn, gwIsoCmp_D_int]

/-- **`∂_s σ ≠ 0`**: `dχ(∂_s σ) = -2π e^{-2π(s+it)}`. -/
lemma gwIsoCmp_D_ne (p : ℝ × ℝ) : gwIsoCmp_D p ≠ 0 := by
  intro h0
  have hσ := gwIsoCmp_mdiff_P p
  have hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (gwIsoCmp_P p) :=
    (contMDiffAt_holChart (-1) (by norm_num) (nodeSa_chi_symm_mem _)).mdifferentiableAt
      (by simp)
  have hc := mfderiv_comp p hφ hσ
  have he : (nodeU_chart : S2 → ℂ) ∘ gwIsoCmp_P = expPolar := funext gwIsoCmp_chi_P
  rw [he, mfderiv_eq_fderiv, (nodeFib_hasFDerivAt_expPolar p).fderiv] at hc
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (1, 0)) hc
  have h1 : ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (gwIsoCmp_P p)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P p)) (1, 0) = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (gwIsoCmp_P p) (gwIsoCmp_D p) = 0
    rw [h0]
    exact (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (gwIsoCmp_P p)).map_zero
  have h2 := this.trans h1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [neg_mul, Complex.ofRealCLM_apply, smul_add, neg_smul, smul_neg, add_apply,
    neg_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    Complex.ofReal_one, smul_eq_mul, mul_one, ContinuousLinearMap.coe_snd', Complex.ofReal_zero,
    mul_zero, neg_zero, add_zero] at h2
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero hπ) (neg_eq_zero.1 h2)

lemma gwIsoCmp_ds_ne (y : S2) : gwIsoCmp_ds y ≠ 0 := gwIsoCmp_D_ne _

/-- `R ∘ σ = σ ∘ (-id)`. -/
lemma gwIsoCmp_R_P (p : ℝ × ℝ) : gwIso_R (gwIsoCmp_P p) = gwIsoCmp_P (-p) := by
  rw [show gwIso_R (gwIsoCmp_P p) = sig.symm (expPolar p) from gwIso_R_polar_chi p,
    gwIsoG_sig_symm_eq (expPolar_ne_zero p), gwIsoCmp_P_eq, gwIsoCmp_expPolar_neg]

/-- **`TR(∂_s σ(p)) = -∂_s σ(-p)`.** -/
lemma gwIsoCmp_mfderiv_R (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (gwIsoCmp_P p) (gwIsoCmp_D p) = -gwIsoCmp_D (-p) := by
  have h1 := gwIsoFA_mfderiv_comp gwIsoCmp_P p
  have e : (gwIso_R : S2 → S2) ∘ gwIsoCmp_P = gwIsoCmp_P ∘ fun q => -q :=
    funext gwIsoCmp_R_P
  have hn : HasFDerivAt (fun q : ℝ × ℝ => -q) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).neg
  have h2 := mfderiv_comp p (gwIsoCmp_mdiff_P (-p)) hn.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hn.fderiv] at h2
  rw [e, h2] at h1
  have h3 : ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (gwIsoCmp_P p)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P p) : ℝ × ℝ →L[ℝ] E2) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P (-p)).comp
        (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) := h1.symm
  have h4 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (gwIsoCmp_P p) (gwIsoCmp_D p) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P (-p) (-((1, 0) : ℝ × ℝ)) :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] E2 => L (1, 0)) h3
  rw [h4]
  exact (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P (-p)).map_neg _

end Polar

/-! ## 2. Linear maps on `T_yS²` from their value on one vector -/

section Lin

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {jy : E2 →L[ℝ] E2} (hj : ∀ w, jy (jy w) = -w)

include hj in
lemma gwIsoCmp_li {v : E2} (hv : v ≠ 0) : LinearIndependent ℝ ![v, jy v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h2 : s • jy v - t • v = 0 := by
    have := congrArg jy hst
    rw [map_add, map_smul, map_smul, hj, map_zero] at this
    rw [← this]; simp [sub_eq_add_neg, add_comm]
  have h3 : (s ^ 2 + t ^ 2) • v = 0 := by
    have : (s ^ 2 + t ^ 2) • v = s • (s • v + t • jy v) - t • (s • jy v - t • v) := by
      simp only [smul_add, smul_sub, smul_smul, add_smul, sq]
      rw [mul_comm t s]; abel
    rw [this, hst, h2, smul_zero, smul_zero, sub_zero]
  have h4 : s ^ 2 + t ^ 2 = 0 := (smul_eq_zero.1 h3).resolve_right hv
  constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]

/-- The basis `(v, j v)` of `E2`, `v ≠ 0`. -/
def gwIsoCmp_basis {v : E2} (hv : v ≠ 0) : Module.Basis (Fin 2) ℝ E2 :=
  basisOfLinearIndependentOfCardEqFinrank (gwIsoCmp_li hj hv) (by simp)

lemma gwIsoCmp_basis_zero {v : E2} (hv : v ≠ 0) : gwIsoCmp_basis hj hv 0 = v := by
  simp [gwIsoCmp_basis]

lemma gwIsoCmp_basis_one {v : E2} (hv : v ≠ 0) : gwIsoCmp_basis hj hv 1 = jy v := by
  simp [gwIsoCmp_basis]

/-- **The linear map with `v ↦ e`, `j v ↦ e'`** (`0` if `v = 0`). -/
def gwIsoCmp_lin (v : E2) (e e' : F) : E2 →L[ℝ] F :=
  if hv : v = 0 then 0 else
    LinearMap.toContinuousLinearMap ((gwIsoCmp_basis hj hv).constr ℝ ![e, e'])

lemma gwIsoCmp_lin_v {v : E2} (hv : v ≠ 0) (e e' : F) : gwIsoCmp_lin hj v e e' v = e := by
  have h := Module.Basis.constr_basis (gwIsoCmp_basis hj hv) ℝ ![e, e'] 0
  rw [gwIsoCmp_basis_zero] at h
  rw [gwIsoCmp_lin, dif_neg hv, LinearMap.coe_toContinuousLinearMap', h]
  rfl

lemma gwIsoCmp_lin_jv {v : E2} (hv : v ≠ 0) (e e' : F) :
    gwIsoCmp_lin hj v e e' (jy v) = e' := by
  have h := Module.Basis.constr_basis (gwIsoCmp_basis hj hv) ℝ ![e, e'] 1
  rw [gwIsoCmp_basis_one] at h
  rw [gwIsoCmp_lin, dif_neg hv, LinearMap.coe_toContinuousLinearMap', h]
  rfl

include hj in
/-- Two linear maps agreeing on `v` and on `j v`, `v ≠ 0`, are equal. -/
lemma gwIsoCmp_ext {v : E2} (hv : v ≠ 0) {L L' : E2 →L[ℝ] F} (h0 : L v = L' v)
    (h1 : L (jy v) = L' (jy v)) : L = L' := by
  refine ContinuousLinearMap.coe_injective ((gwIsoCmp_basis hj hv).ext fun i => ?_)
  fin_cases i
  · simpa [gwIsoCmp_basis_zero hj hv] using h0
  · simpa [gwIsoCmp_basis_one hj hv] using h1

end Lin

/-! ## 3. The reading and the form of a reading -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)

lemma gwIsoCmp_jsq (y : S2) (w : E2) : sphereNode.j.J y (sphereNode.j.J y w) = -w := by
  have := congrArg (fun T : E2 →L[ℝ] E2 => T w) (sphereNode.j.sq y)
  simpa using this

lemma gwIsoCmp_Jsq (q : E) (e : E) : J.J q (J.J q e) = -e := by
  have := congrArg (fun T : E →L[ℝ] E => T e) (J.sq q)
  simpa using this

/-- The nodal points: `y ∈ {e₂, -e₂}`. -/
def gwIsoCmp_nd (y : S2) : Prop := y = pt 2 ∨ y = -pt 2

instance (y : S2) : Decidable (gwIsoCmp_nd y) := Classical.dec _

lemma gwIsoCmp_not_nd {y : S2} : ¬ gwIsoCmp_nd y ↔ y ≠ pt 2 ∧ y ≠ -pt 2 := by
  simp [gwIsoCmp_nd, not_or]

lemma gwIsoCmp_offNode {y : S2} (h : ∀ p ∈ sphereNode.nodes, y ∉ p) : ¬ gwIsoCmp_nd y := by
  have hm : s(pt 2, -pt 2) ∈ sphereNode.nodes := rfl
  rintro (rfl | rfl)
  · exact h _ hm (Sym2.mem_mk_left _ _)
  · exact h _ hm (Sym2.mem_mk_right _ _)

lemma gwIsoCmp_offNode' {y : S2} (h : ¬ gwIsoCmp_nd y) : ∀ p ∈ sphereNode.nodes, y ∉ p := by
  intro p hp hy
  rw [show p = s(pt 2, -pt 2) from hp] at hy
  exact h (Sym2.mem_iff.1 hy)

lemma gwIsoCmp_P_not_nd (p : ℝ × ℝ) : ¬ gwIsoCmp_nd (gwIsoCmp_P p) :=
  gwIsoCmp_not_nd.2 ⟨gwIsoCmp_P_ne2 p, gwIsoCmp_P_neg2 p⟩

/-- **The reading on `∂_s`** of a form: `y ↦ ξ(y)(∂_s)`, `0` at the nodal points. -/
def gwIsoCmp_read (ξ : Form E sphereNode) : S2 → E := fun y : S2 =>
  if gwIsoCmp_nd y then 0 else ξ y (gwIsoCmp_ds y)

lemma gwIsoCmp_read_of {ξ : Form E sphereNode} {y : S2} (hy : ¬ gwIsoCmp_nd y) :
    gwIsoCmp_read ξ y = ξ y (gwIsoCmp_ds y) := if_neg hy

lemma gwIsoCmp_read_pt2 (ξ : Form E sphereNode) : gwIsoCmp_read ξ (pt 2) = 0 :=
  if_pos (Or.inl rfl)

lemma gwIsoCmp_read_neg2 (ξ : Form E sphereNode) : gwIsoCmp_read ξ (-pt 2) = 0 :=
  if_pos (Or.inr rfl)

lemma gwIsoCmp_read_add (ξ η : Form E sphereNode) :
    gwIsoCmp_read (ξ + η) = gwIsoCmp_read ξ + gwIsoCmp_read η := by
  funext y
  by_cases hy : gwIsoCmp_nd y
  · simp [gwIsoCmp_read, hy]
  · rw [Pi.add_apply, gwIsoCmp_read_of hy, gwIsoCmp_read_of hy, gwIsoCmp_read_of hy]
    rfl

lemma gwIsoCmp_read_smul (c : ℝ) (ξ : Form E sphereNode) :
    gwIsoCmp_read (c • ξ) = c • gwIsoCmp_read ξ := by
  funext y
  by_cases hy : gwIsoCmp_nd y
  · simp [gwIsoCmp_read, hy]
  · rw [Pi.smul_apply, gwIsoCmp_read_of hy, gwIsoCmp_read_of hy]
    rfl

/-- **The reading in the polar coordinate**: `f(σ(p)) = ξ(σ(p))(∂_s σ(p))`. -/
lemma gwIsoCmp_read_P (ξ : Form E sphereNode) (p : ℝ × ℝ) :
    gwIsoCmp_read ξ (gwIsoCmp_P p) = ξ (gwIsoCmp_P p) (gwIsoCmp_D p) := by
  rw [gwIsoCmp_read_of (gwIsoCmp_P_not_nd p), gwIsoCmp_ds_P]

/-- **The reading on `ℂ` is the memoir's polar expression** `ξ(σ(s, t))(∂_s σ(s, t))`. -/
theorem gwIsoCmp_F_read (ξ : Form E sphereNode) (p : ℝ × ℝ) :
    gwIsoFHG_F (gwIsoCmp_read ξ) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) =
      ξ (gwIsoCmp_P p) (gwIsoCmp_D p) := by
  rw [gwIsoCmp_F_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, mul_one, zero_add]
  exact gwIsoCmp_read_P ξ p

/-- **The form of a reading**: `ξ(∂_s) = f`, `ξ(∂_t) = -J(0) f` off the nodal points. -/
def gwIsoCmp_form (f : S2 → E) : Form E sphereNode := fun y : S2 =>
  if gwIsoCmp_nd y then 0 else
    gwIsoCmp_lin (gwIsoCmp_jsq y) (gwIsoCmp_ds y) (f y) (-(J.J 0 (f y)))

lemma gwIsoCmp_form_ds (f : S2 → E) {y : S2} (hy : ¬ gwIsoCmp_nd y) :
    gwIsoCmp_form J f y (gwIsoCmp_ds y) = f y := by
  simp only [gwIsoCmp_form, if_neg hy]
  exact gwIsoCmp_lin_v _ (gwIsoCmp_ds_ne y) _ _

lemma gwIsoCmp_form_jds (f : S2 → E) {y : S2} (hy : ¬ gwIsoCmp_nd y) :
    gwIsoCmp_form J f y (sphereNode.j.J y (gwIsoCmp_ds y)) = -(J.J 0 (f y)) := by
  simp only [gwIsoCmp_form, if_neg hy]
  exact gwIsoCmp_lin_jv _ (gwIsoCmp_ds_ne y) _ _

/-- An anti-linear map at `y`: `L(j v) = -J(0) L(v)`. -/
lemma gwIsoCmp_anti_j {L : E2 →L[ℝ] E} {y : S2}
    (hL : L ∈ sphereNode.antiLinearForms J (0 : E) y) (v : E2) :
    L (sphereNode.j.J y v) = -(J.J 0 (L v)) := by
  have := (NodalSurface.mem_antiLinearForms J sphereNode).1 hL v
  rw [this, neg_neg]

/-- **The form of a reading is anti-linear for `J(0)`** off the nodal points. -/
theorem gwIsoCmp_form_anti (f : S2 → E) {y : S2} (hy : ¬ gwIsoCmp_nd y) :
    gwIsoCmp_form J f y ∈ sphereNode.antiLinearForms J (0 : E) y := by
  refine (NodalSurface.mem_antiLinearForms J sphereNode).2 ?_
  have hv := gwIsoCmp_ds_ne y
  have hj := gwIsoCmp_jsq y
  have key := gwIsoCmp_ext (F := E) hj hv
    (L := (J.J 0).comp (gwIsoCmp_form J f y))
    (L' := -((gwIsoCmp_form J f y).comp (sphereNode.j.J y))) ?_ ?_
  · intro w
    have := congrArg (fun T : E2 →L[ℝ] E => T w) key
    simpa using this
  · simp only [ContinuousLinearMap.comp_apply, neg_apply,
      gwIsoCmp_form_ds J f hy, gwIsoCmp_form_jds J f hy, neg_neg]
  · simp only [ContinuousLinearMap.comp_apply, neg_apply,
      gwIsoCmp_form_jds J f hy, hj, map_neg, gwIsoCmp_form_ds J f hy, neg_neg]
    rw [gwIsoCmp_Jsq, neg_neg]

lemma gwIsoCmp_isAntiOff_form (f : S2 → E) :
    IsAntiOff J sphereNode (fun _ => (0 : E)) (gwIsoCmp_form J f) := fun _ hx =>
  gwIsoCmp_form_anti J f (gwIsoCmp_offNode hx)

/-- **An anti-linear form is determined by its reading** off the nodal points. -/
theorem gwIsoCmp_eq_of_read {L L' : E2 →L[ℝ] E} {y : S2}
    (hL : L ∈ sphereNode.antiLinearForms J (0 : E) y)
    (hL' : L' ∈ sphereNode.antiLinearForms J (0 : E) y)
    (h : L (gwIsoCmp_ds y) = L' (gwIsoCmp_ds y)) :
    L = L' := by
  have := nodeFib_form_eq_zero J (Submodule.sub_mem _ hL hL') (gwIsoCmp_ds_ne y)
    (by rw [sub_apply, h, sub_self])
  exact sub_eq_zero.1 this

end Read

/-! ## 4. The linear isomorphism -/

section Equiv

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)

/-- **The readings**: the maps `S² → E` vanishing at `±e₂`. -/
def gwIsoCmp_vals : Submodule ℝ (S2 → E) where
  carrier := {f | f (pt 2) = 0 ∧ f (-pt 2) = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    rintro f g ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨by simp [h1, h1'], by simp [h2, h2']⟩
  smul_mem' := by
    rintro c f ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

variable {E}

/-- **The `(0,1)`-forms on `S²`** along `u ≡ 0`: anti-linear for `J(0)` off the nodal points,
`0` at them. -/
def gwIsoCmp_forms : Submodule ℝ (Form E sphereNode) where
  carrier := {ξ | IsAntiOff J sphereNode (fun _ => (0 : E)) ξ ∧ ξ (pt 2) = 0 ∧ ξ (-pt 2) = 0}
  zero_mem' := ⟨isAntiOff_zero J, rfl, rfl⟩
  add_mem' := by
    rintro ξ η ⟨ha, h1, h2⟩ ⟨ha', h1', h2'⟩
    refine ⟨ha.add J ha', ?_, ?_⟩
    · change ξ (pt 2) + η (pt 2) = 0
      rw [h1, h1', add_zero]
    · change ξ (-pt 2) + η (-pt 2) = 0
      rw [h2, h2', add_zero]
  smul_mem' := by
    rintro c ξ ⟨ha, h1, h2⟩
    refine ⟨ha.smul J c, ?_, ?_⟩
    · change c • ξ (pt 2) = 0
      rw [h1, smul_zero]
    · change c • ξ (-pt 2) = 0
      rw [h2, smul_zero]

lemma gwIsoCmp_form_mem (f : S2 → E) : gwIsoCmp_form J f ∈ gwIsoCmp_forms J :=
  ⟨gwIsoCmp_isAntiOff_form J f, if_pos (Or.inl rfl), if_pos (Or.inr rfl)⟩

lemma gwIsoCmp_read_mem (ξ : Form E sphereNode) : gwIsoCmp_read ξ ∈ gwIsoCmp_vals E :=
  ⟨gwIsoCmp_read_pt2 ξ, gwIsoCmp_read_neg2 ξ⟩

/-- `form (read ξ) = ξ` on the forms. -/
theorem gwIsoCmp_form_read {ξ : Form E sphereNode} (hξ : ξ ∈ gwIsoCmp_forms J) :
    gwIsoCmp_form J (gwIsoCmp_read ξ) = ξ := by
  funext y
  by_cases hy : gwIsoCmp_nd y
  · rw [show gwIsoCmp_form J (gwIsoCmp_read ξ) y = 0 from if_pos hy]
    rcases hy with rfl | rfl
    · exact hξ.2.1.symm
    · exact hξ.2.2.symm
  · refine gwIsoCmp_eq_of_read J (gwIsoCmp_form_anti J _ hy)
      (hξ.1 y (gwIsoCmp_offNode' hy)) ?_
    rw [gwIsoCmp_form_ds J _ hy, gwIsoCmp_read_of hy]

/-- `read (form f) = f` on the readings. -/
theorem gwIsoCmp_read_form {f : S2 → E} (hf : f ∈ gwIsoCmp_vals E) :
    gwIsoCmp_read (gwIsoCmp_form J f) = f := by
  funext y
  by_cases hy : gwIsoCmp_nd y
  · rw [show gwIsoCmp_read (gwIsoCmp_form J f) y = 0 from if_pos hy]
    rcases hy with rfl | rfl
    · exact hf.1.symm
    · exact hf.2.symm
  · rw [gwIsoCmp_read_of hy, gwIsoCmp_form_ds J f hy]

/-- **The forms on `S²` and their readings on `∂_s`** (item 4): `ξ ↦ ξ(∂_s)` is a linear
isomorphism from the `(0,1)`-forms anti-linear for `J(0)` off the nodal points (`0` at them) onto
the maps `S² → E` vanishing at `±e₂`; the inverse is `f ↦ gwIsoCmp_form J f`. -/
def gwIsoCmp_readEquiv : gwIsoCmp_forms J ≃ₗ[ℝ] gwIsoCmp_vals E where
  toFun ξ := ⟨gwIsoCmp_read ξ.1, gwIsoCmp_read_mem ξ.1⟩
  map_add' ξ η := Subtype.ext (gwIsoCmp_read_add ξ.1 η.1)
  map_smul' c ξ := Subtype.ext (gwIsoCmp_read_smul c ξ.1)
  invFun f := ⟨gwIsoCmp_form J f.1, gwIsoCmp_form_mem J f.1⟩
  left_inv ξ := Subtype.ext (gwIsoCmp_form_read J ξ.2)
  right_inv f := Subtype.ext (gwIsoCmp_read_form J f.2)

lemma gwIsoCmp_readEquiv_apply (ξ : gwIsoCmp_forms J) :
    (gwIsoCmp_readEquiv J ξ : S2 → E) = gwIsoCmp_read ξ.1 := rfl

lemma gwIsoCmp_readEquiv_symm_apply (f : gwIsoCmp_vals E) :
    ((gwIsoCmp_readEquiv J).symm f : Form E sphereNode) = gwIsoCmp_form J f.1 := rfl

end Equiv

/-! ## 5. The pull-back along `R` -/

section Pull

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma gwIsoCmp_R_nd {y : S2} : gwIsoCmp_nd (gwIso_R y) ↔ gwIsoCmp_nd y := by
  constructor
  · rintro (h | h)
    · right; rw [← gwIso_R_R y, h, gwIso_R_pt2]
    · left; rw [← gwIso_R_R y, h, gwIso_R_neg_pt2]
  · rintro (rfl | rfl)
    · right; exact gwIso_R_pt2
    · left; exact gwIso_R_neg_pt2

/-- **The pull-back along `R` on the readings** is `f ↦ -(f ∘ R)`. -/
theorem gwIsoCmp_read_pull (ξ : Form E sphereNode) :
    gwIsoCmp_read (gwIsoFA_pull ξ) = gwIsoFHG_act (gwIsoCmp_read ξ) := by
  funext y
  by_cases hy : gwIsoCmp_nd y
  · have hR : gwIsoCmp_nd (gwIso_R y) := gwIsoCmp_R_nd.2 hy
    simp only [gwIsoFHG_act, gwIsoCmp_read, if_pos hy, if_pos hR, neg_zero]
  · have hy' := gwIsoCmp_not_nd.1 hy
    obtain ⟨p, rfl⟩ : ∃ p, gwIsoCmp_P p = y := ⟨_, gwIsoCmp_P_lg hy'.1 hy'.2⟩
    rw [gwIsoCmp_read_P, gwIsoFHG_act, gwIsoCmp_R_P, gwIsoCmp_read_P]
    change ξ (gwIso_R (gwIsoCmp_P p)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (gwIsoCmp_P p)
      (gwIsoCmp_D p)) = _
    rw [gwIsoCmp_mfderiv_R, gwIsoCmp_R_P]
    exact (ξ (gwIsoCmp_P (-p))).map_neg _

end Pull

end GWMemoir

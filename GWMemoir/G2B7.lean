import GWMemoir.G2B6
import GWMemoir.G1YE5
import GWMemoir.CauchyTransform

/-!
# `D_τ`: the range, the kernel, `∂̄_J` of the stable map, and the action of `SL₂(ℤ)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 8), §4.1
(pp. 101–121), for the tori `T_τ = ℂ / (iℤ + τℤ)`, `Re τ > 0`, and a constant complex structure
`J₀`.  For `f : S¹ × S¹ → E` the map `D_τ f = g2b_dbar τ J₀ f` is `½ (∂_s + J₀ ∂_t)` in the flat
coordinate `ζ = s + it`, the coefficient of `dζ̄`.

* `g2b_mean f`: the mean value over `S¹ × S¹`; **`g2b_mean_dbar`**: `D_τ f` has mean value `0`.
* **`g2b_mem_range_iff`**: on every level the range of `D_τ : Y → Z` is the space of the maps with
  mean value `0`; **`g2b_cokEquiv`**: `E` is the cokernel, through the constants;
  **`g2b_op_eq_zero_iff`**: the kernel is the space of constants.  `g2b_Dt_mem_range_iff`,
  `g2b_Dt_eq_zero_iff`: the same for `D_τ : K_c → X_c`.
* **`g2b_dbar_surf`**: for `f : T_τ → E` of class `H³` and `J` on `E`, the value of `∂̄_J f` at `x`
  on the tangent vector `v ∈ ℂ` is `conj(v) · D_τ f(x)`, `ℂ` acting on `E` through `J(f(x))`:
  `∂̄_J f = D_τ f · dζ̄`.  **`g2b_dbar_map`**: the same for the stable map `(T_τ, 0, π_Λ ∘ f)` into
  the flat torus `E/Λ` (`GWMemoir.g1ye_map`).
* **`g2b_map_isHolomorphic_iff`**, `g2b_Dt_isHolomorphic_iff`: the stable map is `J₀`-holomorphic
  exactly when `D_τ f = 0`, and exactly when `f` is constant.
* **`g2b_dbar_sl`**, **`g2b_dbar_sl_inv`**: for `A = (p, q; r, s) ∈ SL₂(ℤ)`,
  `D_{Aτ}(f ∘ A⁻¹) = (conj(p + q i τ) · D_τ f) ∘ A⁻¹`; since the multiplier is
  `c(A, τ) = (p + q i τ)⁻¹`, the factor is `conj(c(A, τ))⁻¹`; `g2b_dbar_neg_one`: for `A = -1` it is
  `-1`.  `g2b_Dt_sl`: the same for the readings of `D_τ : K_c → X_c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Manifold ComplexConjugate
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The mean value -/

section Mean

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The Haar measure of `S¹ × S¹`, of total mass `1`. -/
def g2b_haar : Measure G1yaT := AddCircle.haarAddCircle.prod AddCircle.haarAddCircle

instance : IsProbabilityMeasure g2b_haar :=
  inferInstanceAs (IsProbabilityMeasure
    ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle))

lemma g2b_integrable' {X : Type*} [NormedAddCommGroup X] {f : G1yaT → X} (hf : Continuous f) :
    Integrable f g2b_haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The mean value of `f : S¹ × S¹ → E`.** -/
def g2b_mean (f : G1yaT → E) : E := ∫ t, f t ∂g2b_haar

lemma g2b_mean_const (e : E) : g2b_mean (fun _ => e) = e := by
  rw [g2b_mean, integral_const]
  simp

lemma g2b_mean_add {f g : G1yaT → E} (hf : Continuous f) (hg : Continuous g) :
    g2b_mean (fun t => f t + g t) = g2b_mean f + g2b_mean g :=
  integral_add (g2b_integrable' hf) (g2b_integrable' hg)

lemma g2b_mean_clm (T : E →L[ℝ] E) {f : G1yaT → E} (hf : Continuous f) :
    g2b_mean (fun t => T (f t)) = T (g2b_mean f) :=
  T.integral_comp_comm (g2b_integrable' hf)

/-- **A derivative has mean value `0`.** -/
theorem g2b_mean_D {f : G1yaT → E} (hf : G2bC1 f) (v : ℝ × ℝ) : g2b_mean (g2b_D v f) = 0 := by
  refine g2b_sep fun l => ?_
  set T : E →L[ℝ] ℂ := Complex.ofRealCLM.comp l
  have h1 := g2b_co_D (hf.clm T) v 0
  have h2 : g2b_lin 0 v = 0 := by simp [g2b_lin]
  rw [h2, zero_mul] at h1
  have h3 : g2b_co (g2b_D v fun t => T (f t)) 0 = ∫ t, T (g2b_D v f t) ∂g2b_haar := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change g2b_ch (-0) t * g2b_D v (fun t => T (f t)) t = T (g2b_D v f t)
    rw [neg_zero, g2b_ch_zero, one_mul, g2b_D_clm hf]
  rw [h3, T.integral_comp_comm (g2b_integrable' (hf.D_cont v))] at h1
  rw [map_zero]
  exact Complex.ofReal_eq_zero.1 h1

/-- **`D_τ f` has mean value `0`.** -/
theorem g2b_mean_dbar (τ : ℂ) (J : E →L[ℝ] E) {f : G1yaT → E} (hf : G2bC1 f) :
    g2b_mean (g2b_dbar τ J f) = 0 := by
  have c1 := hf.D_cont (1, 0)
  have c2 := hf.D_cont (0, 1)
  have e : g2b_dbar τ J f = fun t =>
      ((1 / 2 * τ.re⁻¹) • ContinuousLinearMap.id ℝ E) (g2b_D (1, 0) f t) +
        ((-(1 / 2 * (τ.im / τ.re))) • ContinuousLinearMap.id ℝ E + (1 / 2 : ℝ) • J)
          (g2b_D (0, 1) f t) := by
    funext t
    simp only [g2b_dbar, add_apply, smul_apply, ContinuousLinearMap.id_apply]
    module
  rw [e, g2b_mean_add (by fun_prop) (by fun_prop), g2b_mean_clm _ c1, g2b_mean_clm _ c2,
    g2b_mean_D hf, g2b_mean_D hf, map_zero, map_zero, add_zero]

end Mean

/-! ## 2. The range and the kernel -/

section Range

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}
  {τ : ℂ} (hτ : 0 < τ.re)
  (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) (J : E →L[ℝ] E) (hJ : ∀ x, J (J x) = -x)

include hτ hJ in
/-- **The range of `D_τ` is the space of the maps with mean value `0`**, on every level. -/
theorem g2b_mem_range_iff (m : ℕ) (z : Z m) :
    z ∈ range (g2b_op hY hZ J τ m) ↔ g2b_mean (S (Z.toBase m z)) = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [g2b_op_rd]
    exact g2b_mean_dbar τ J (hY.c1 le_rfl _)
  · intro h
    obtain ⟨y, v, hv⟩ := g2b_onto hτ hY hZ J hJ m z
    have h1 : g2b_mean (S (Z.toBase m z)) = v := by
      rw [← hv, map_add, map_add, g2b_op_rd, hZ.cst_rd]
      refine (g2b_mean_add ((hY.c1 le_rfl _).dbar_cont τ J) continuous_const).trans ?_
      rw [g2b_mean_dbar τ J (hY.c1 le_rfl _), g2b_mean_const, zero_add]
    refine ⟨y, ?_⟩
    rw [← hv, ← h1, h, map_zero, add_zero]

/-- **The cokernel of `D_τ` on every level is `E`**, through the constant maps. -/
def g2b_cokEquiv (m : ℕ) :
    E ≃ₗ[ℝ] Z m ⧸ LinearMap.range (g2b_op hY hZ J τ m : Y m →ₗ[ℝ] Z m) :=
  (g2b_cok hτ hY hZ J hJ).cokEquiv m

include hτ hJ in
/-- **The kernel of `D_τ` is the space of constants**, on every level. -/
theorem g2b_op_eq_zero_iff (m : ℕ) (y : Y m) :
    g2b_op hY hZ J τ m y = 0 ↔ ∃ e : E, R (Y.toBase m y) = fun _ => e := by
  constructor
  · intro h
    obtain ⟨-, e, he⟩ := g2b_op_ker hτ hY hZ J hJ m (y := y) (v := 0)
      (by rw [h, map_zero, add_zero])
    exact ⟨e, by rw [he, hY.cst_rd]⟩
  · rintro ⟨e, he⟩
    refine hZ.inj_lvl ?_
    rw [g2b_op_rd, he, g2b_dbar_const, map_zero, map_zero]

include hτ hJ in
/-- **`D_τ f = 0` exactly for the constant maps `f`.** -/
theorem g2b_dbar_eq_zero_iff {f : G1yaT → E} (hf : G2bC1 f) :
    (∀ t, g2b_dbar τ J f t = 0) ↔ ∀ s t, f s = f t := by
  constructor
  · intro h
    exact (g2b_ker J hJ hτ hf (v := 0) fun t => by rw [h, add_zero]).2
  · intro h t
    rw [show f = fun _ => f 0 from funext fun t => h t 0, g2b_dbar_const]
    rfl

end Range

/-! ## 3. `∂̄_J` on the surface `T_τ` -/

section Surf

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `T f(E v)` at `π_τ(ζ)` is the derivative of `f ∘ π_τ` at `ζ` on `v`. -/
lemma g2b_mfderiv_pi (τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) (ζ v : ℂ) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y : (g1yb_surf τ).S => f (y : G1yaT)) (g1yb_pi τ ζ)
        (gwIsoT_E v) = fderiv ℝ (fun ζ => f (g1ya_pi τ.1 ζ)) ζ v := by
  have hc : Continuous fun y : (g1yb_surf τ).S => f (y : G1yaT) := g1ya_Hk_continuous hf
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y : (g1yb_surf τ).S => f (y : G1yaT))
      (g1yb_pi τ ζ) :=
    (gwIsoG_contMDiffAt hc ((g1ye_Hk_iff τ f).1 hf _)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (g1yb_pi τ) ζ :=
    ((g1yb_cov τ).smooth ζ).mdifferentiableAt (by simp)
  have h3 := (h1.hasMFDerivAt.comp ζ h2.hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv, (g1yb_cov τ).deriv] at h3
  exact (DFunLike.congr_fun h3 v).symm

/-- **`∂̄_J f = D_τ f · dζ̄` on `T_τ`**: at `x`, on the tangent vector `v ∈ ℂ`, the form `∂̄_J f` is
`conj(v) · D_τ f(x)`, with `ℂ` acting on `E` through `J(f(x))`. -/
theorem g2b_dbar_surf (J : AlmostComplexStructure E E) (τ : G1ybSh) {f : G1yaT → E}
    (hf : f ∈ g1ya_Hk E 3) (x : (g1yb_surf τ).S) (v : ℂ) :
    (g1yb_surf τ).dbar J (fun y : (g1yb_surf τ).S => f (y : G1yaT)) x (gwIsoT_E v) =
      cmulL (J.J (f x)) (conj v) (g2b_dbar τ.1 (J.J (f x)) f x) := by
  obtain ⟨ζ, rfl⟩ := g1yb_pi_surjective τ x
  set J₀ := J.J (f (g1yb_pi τ ζ : G1yaT))
  have hsq : ∀ x, J₀ (J₀ x) = -x := fun x => J.J_J _ x
  set L := fderiv ℝ (fun ζ => f (g1ya_pi τ.1 ζ)) ζ with hL
  have h1 : (g1yb_surf τ).dbar J (fun y : (g1yb_surf τ).S => f (y : G1yaT)) (g1yb_pi τ ζ)
      (gwIsoT_E v) = (1 / 2 : ℝ) • (L v + J₀ (L (Complex.I * v))) := by
    have e1 := g2b_mfderiv_pi τ hf ζ v
    have e2 := g2b_mfderiv_pi τ hf ζ (Complex.I * v)
    have e3 : gwIsoT_Jc (gwIsoT_E v) = gwIsoT_E (Complex.I * v) := by
      rw [gwIsoT_Jc_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← hL] at e1 e2
    rw [← e1, ← e2, ← e3]
    rfl
  have h2 : g2b_dbar τ.1 J₀ f (g1yb_pi τ ζ : G1yaT) = (1 / 2 : ℝ) • (L 1 + J₀ (L Complex.I)) :=
    g2b_dbar_pi τ.1 J₀ (g2b_lift_contDiff_one le_rfl hf) ζ
  have hLv : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h1, h2, hLv v, hLv (Complex.I * v), cmulL_apply]
  simp only [map_add, map_smul, hsq, Complex.conj_re, Complex.conj_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  module

/-- `z · v = 0` for the action of `ℂ` through `J₀` only if `z = 0` or `v = 0`. -/
lemma g2b_cmul_eq_zero {J₀ : E →L[ℝ] E} (hJ : ∀ x, J₀ (J₀ x) = -x) {z : ℂ} (hz : z ≠ 0) {v : E}
    (h : cmulL J₀ z v = 0) : v = 0 := by
  have h1 : cmulL J₀ z⁻¹ (cmulL J₀ z v) = v := by
    rw [← cmulL_mul hJ, inv_mul_cancel₀ hz, cmulL_apply]
    simp
  rw [← h1, h, map_zero]

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (d : ℝ)

include hsq in
lemma g2b_sq' (x : E) : J₀ (J₀ x) = -x := by
  have := DFunLike.congr_fun hsq x
  simpa using this

/-- The constant structure `J₀` on `E`. -/
def g2b_Jc : AlmostComplexStructure E E where
  J _ := J₀
  sq _ := hsq
  smooth x₀ := by
    have e : inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id (fun _ : E => J₀) x₀ = fun _ => J₀ := by
      funext x
      simp [inTangentCoordinates_model_space]
    rw [e]
    exact contMDiffAt_const

/-- **`∂̄_{J₀}` of the stable map `(T_τ, 0, π_Λ ∘ f)`** into the flat torus: its value at `x` on the
tangent vector `v ∈ ℂ` is `conj(v) · D_τ f(x)`. -/
theorem g2b_dbar_map (τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) (x : (g1yb_surf τ).S)
    (v : ℂ) :
    (g1ye_map L hsq hskew d τ f hf).dbar (torusJ L J₀ hsq) x (gwIsoT_E v) =
      cmulL J₀ (conj v) (g2b_dbar τ.1 J₀ f x) := by
  refine Eq.trans ?_ (g2b_dbar_surf (g2b_Jc hsq) τ hf x v)
  have hc : Continuous fun y : (g1yb_surf τ).S => f (y : G1yaT) := g1ya_Hk_continuous hf
  have h1 := torus_mfderiv_comp L (X := g1yb_surf τ) (f := fun y => f (y : G1yaT)) (y := x)
    ((gwIsoG_contMDiffAt hc ((g1ye_Hk_iff τ f).1 hf _)).mdifferentiableAt (by simp))
  have h2 : (g1yb_surf τ).Tu (Q := TorusQ L)
      (fun y : (g1yb_surf τ).S => torusPi L (f (y : G1yaT))) x =
      (g1yb_surf τ).Tu (Q := E) (fun y : (g1yb_surf τ).S => f (y : G1yaT)) x := h1
  have h3 : (g1yb_surf τ).dbar (torusJ L J₀ hsq)
      (fun y : (g1yb_surf τ).S => torusPi L (f (y : G1yaT))) x =
      (g1yb_surf τ).dbar (g2b_Jc hsq) (fun y : (g1yb_surf τ).S => f (y : G1yaT)) x := by
    unfold NodalSurface.dbar
    rw [h2]
    rfl
  exact DFunLike.congr_fun h3 _

/-- **The stable map `(T_τ, 0, π_Λ ∘ f)` is `J₀`-holomorphic exactly when `D_τ f = 0`.** -/
theorem g2b_map_isHolomorphic_iff_dbar (τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) :
    (g1ye_map L hsq hskew d τ f hf).IsHolomorphic (torusJ L J₀ hsq) ↔
      ∀ t, g2b_dbar τ.1 J₀ f t = 0 := by
  constructor
  · intro h t
    have h1 := g2b_dbar_map L hsq hskew d τ hf t 1
    have h2 : (g1ye_map L hsq hskew d τ f hf).dbar (torusJ L J₀ hsq) t (gwIsoT_E 1) = 0 :=
      DFunLike.congr_fun (h t) _
    have h3 := h1.symm.trans h2
    rw [Complex.conj_eq_iff_im.2 Complex.one_im, cmulL_apply] at h3
    simpa using h3
  · intro h x
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := gwIsoT_E.surjective w
    refine (g2b_dbar_map L hsq hskew d τ hf x v).trans ?_
    exact (congrArg (cmulL J₀ (conj v)) (h x)).trans (map_zero _)

/-- **The stable map `(T_τ, 0, π_Λ ∘ f)` is `J₀`-holomorphic exactly when `f` is constant.** -/
theorem g2b_map_isHolomorphic_iff (τ : G1ybSh) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) :
    (g1ye_map L hsq hskew d τ f hf).IsHolomorphic (torusJ L J₀ hsq) ↔ ∀ s t, f s = f t :=
  (g2b_map_isHolomorphic_iff_dbar L hsq hskew d τ hf).trans
    (g2b_dbar_eq_zero_iff τ.2 J₀ (g2b_sq' hsq) (g2b_lift_contDiff_one le_rfl hf))

end Surf

/-! ## 4. The action of `SL₂(ℤ)` -/

section Act

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J₀ : E →L[ℝ] E} (hJ : ∀ x, J₀ (J₀ x) = -x)

include hJ in
/-- **`D_{Aτ} f' ∘ A = conj(p + q i τ) · D_τ f`** for `f' ∘ A = f` and `A = (p, q; r, s)`: the
factor is `conj(c)⁻¹`, `c = c(A, τ) = (p + q i τ)⁻¹` the multiplier. -/
theorem g2b_dbar_sl (A : SL2) (τ : G1ybSh) {f f' : G1yaT → E} (hf : G2bC1 f) (hf' : G2bC1 f')
    (h : ∀ t, f' (g1yb_sl A t) = f t) (t : G1yaT) :
    g2b_dbar (A • τ).1 J₀ f' (g1yb_sl A t) =
      cmulL J₀ (conj (g1yb_c A τ))⁻¹ (g2b_dbar τ.1 J₀ f t) := by
  obtain ⟨ζ, rfl⟩ := g1yb_pi_surjective τ t
  have hc := g1yb_c_ne A τ
  set c := g1yb_c A τ
  have e1 : g1yb_sl A (g1yb_pi τ ζ) = g1ya_pi (A • τ).1 (c * ζ) := g1yb_sl_pi A rfl ζ
  have e2 : (fun ξ => f' (g1ya_pi (A • τ).1 ξ)) =
      (fun ξ => f (g1ya_pi τ.1 ξ)) ∘ fun ξ => c⁻¹ * ξ := by
    funext ξ
    have h1 : g1yb_sl A (g1yb_pi τ (c⁻¹ * ξ)) = g1ya_pi (A • τ).1 (c * (c⁻¹ * ξ)) :=
      g1yb_sl_pi A rfl _
    rw [mul_inv_cancel_left₀ hc] at h1
    rw [← h1]
    exact h _
  set L := fderiv ℝ (fun ξ => f (g1ya_pi τ.1 ξ)) ζ with hL
  have h3 : ∀ v : ℂ, fderiv ℝ (fun ξ => f' (g1ya_pi (A • τ).1 ξ)) (c * ζ) v = L (c⁻¹ * v) := by
    intro v
    have hm : HasFDerivAt (fun ξ : ℂ => c⁻¹ * ξ) (ContinuousLinearMap.mul ℝ ℂ c⁻¹) (c * ζ) :=
      (ContinuousLinearMap.mul ℝ ℂ c⁻¹).hasFDerivAt
    have hd := (g2b_hasFDerivAt_pi τ.1 hf (c⁻¹ * (c * ζ))).comp (c * ζ) hm
    have hd' := g2b_hasFDerivAt_pi τ.1 hf (c⁻¹ * (c * ζ))
    rw [e2, hd.fderiv, hL]
    have : c⁻¹ * (c * ζ) = ζ := inv_mul_cancel_left₀ hc ζ
    rw [ContinuousLinearMap.comp_apply, ← hd'.fderiv, this]
    rfl
  have h4 : g2b_dbar τ.1 J₀ f (g1yb_pi τ ζ : G1yaT) = (1 / 2 : ℝ) • (L 1 + J₀ (L Complex.I)) :=
    g2b_dbar_pi τ.1 J₀ hf ζ
  have hLv : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [e1, g2b_dbar_pi _ J₀ hf', h3, h3, h4, hLv (c⁻¹ * 1), hLv (c⁻¹ * Complex.I), cmulL_apply,
    ← map_inv₀, mul_one]
  simp only [map_add, map_smul, hJ, Complex.conj_re, Complex.conj_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  module

/-- `conj(c(A, τ))⁻¹ = conj(p + q i τ)`. -/
lemma g2b_factor (A : SL2) (τ : G1ybSh) : (conj (g1yb_c A τ))⁻¹ = conj (g1yb_den A τ.1) := by
  rw [g1yb_c, map_inv₀, inv_inv]

/-- Composition with a matrix keeps the maps with `C¹` lift. -/
lemma g2b_c1_sl (A : SL2) {f : G1yaT → E} (hf : G2bC1 f) : G2bC1 (f ∘ g1yb_sl A) := by
  have e : (fun q => (f ∘ g1yb_sl A) (g1ya_mk q)) = (fun q => f (g1ya_mk q)) ∘ fun q : ℝ × ℝ =>
      ((A.1 0 0 * q.1 + A.1 0 1 * q.2, A.1 1 0 * q.1 + A.1 1 1 * q.2) : ℝ × ℝ) :=
    funext fun q => congrArg f (g1yb_sl_mk A ⟨1, by simp⟩ ⟨1, by simp⟩ q.1 q.2)
  unfold G2bC1
  rw [e]
  exact ContDiff.comp hf (by fun_prop)

include hJ in
/-- **The equivariance of `D`**: `D_{Aτ}(f ∘ A⁻¹) = (conj(p + q i τ) · D_τ f) ∘ A⁻¹` for
`A = (p, q; r, s) ∈ SL₂(ℤ)`. -/
theorem g2b_dbar_sl_inv (A : SL2) (τ : G1ybSh) {f : G1yaT → E} (hf : G2bC1 f) (t : G1yaT) :
    g2b_dbar (A • τ).1 J₀ (f ∘ g1yb_sl A⁻¹) t =
      cmulL J₀ (conj (g1yb_den A τ.1)) (g2b_dbar τ.1 J₀ f (g1yb_sl A⁻¹ t)) := by
  have h1 : ∀ t, g1yb_sl A (g1yb_sl A⁻¹ t) = t := fun t => by
    rw [← g1yb_sl_mul, mul_inv_cancel, g1yb_sl_one]
  have h2 : ∀ t, g1yb_sl A⁻¹ (g1yb_sl A t) = t := fun t => by
    rw [← g1yb_sl_mul, inv_mul_cancel, g1yb_sl_one]
  have h := g2b_dbar_sl hJ A τ hf (g2b_c1_sl A⁻¹ hf) (fun t => congrArg f (h2 t)) (g1yb_sl A⁻¹ t)
  rwa [h1, g2b_factor] at h

/-- **For `A = -1`**: `D_τ(f ∘ (-1)) = -(D_τ f) ∘ (-1)`. -/
theorem g2b_dbar_neg_one (τ : G1ybSh) {f : G1yaT → E} (hf : G2bC1 f) (hJ : ∀ x, J₀ (J₀ x) = -x)
    (t : G1yaT) : g2b_dbar τ.1 J₀ (fun t => f (-t)) t = -g2b_dbar τ.1 J₀ f (-t) := by
  have e : ∀ t : G1yaT, g1yb_sl (-1)⁻¹ t = -t := fun t => by
    rw [inv_neg, inv_one]; exact Prod.ext (by simp [g1yb_sl]) (by simp [g1yb_sl])
  have h := g2b_dbar_sl_inv hJ (-1) τ hf t
  rw [g1yb_neg_one_smul, e] at h
  have e' : f ∘ g1yb_sl (-1)⁻¹ = fun t => f (-t) := funext fun t => congrArg f (e t)
  rw [e'] at h
  rw [h, cmulL_apply]
  simp [g1yb_den]

end Act

/-! ## 5. The operator `D_τ : K_c → X_c` -/

section KX

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "KK" => g1ya_K S j hD hS hF hδ0 hβ hc0 hc1
local notation "XK" => g1za_XK J S j h0 hmono hS hF hβ hc1
local notation "RK" => g2b_rdK S j hD hS hF hδ0 hβ hc0 hc1
local notation "RX" => g2b_rdX J S j F hS hF hβ hc0 hc1
local notation "GK" => g2b_GK S j hD hS hF hδ0 hβ hc0 hc1
local notation "HX" => g2b_HX J S j F hS hF hβ hc0 hc1
local notation "DD" => g2b_Dt J S j F hD hS hF hδ0 hβ hc0 hc1

/-- **The range of `D_τ : K_c → X_c`** on every level is the space of the forms whose coefficient
has mean value `0`. -/
theorem g2b_Dt_mem_range_iff {τ : ℂ} (hτ : 0 < τ.re) (m : ℕ) (x : (XK) m) :
    x ∈ range ((DD) τ m) ↔ g2b_mean ((HX) ((XK).toBase m x)) = 0 :=
  g2b_mem_range_iff hτ (RK) (RX) (J.J 0) (g2b_sq 0) m x

/-- **The cokernel of `D_τ : K_c → X_c` is `E`**, on every level. -/
def g2b_Dt_cokEquiv {τ : ℂ} (hτ : 0 < τ.re) (m : ℕ) :
    E ≃ₗ[ℝ] (XK) m ⧸ LinearMap.range ((DD) τ m : (KK) m →ₗ[ℝ] (XK) m) :=
  g2b_cokEquiv hτ (RK) (RX) (J.J 0) (g2b_sq 0) m

/-- **The kernel of `D_τ : K_c → X_c`** on every level is the space of the `w` for which
`⊕_c η_w` is constant. -/
theorem g2b_Dt_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.re) (m : ℕ) (w : (KK) m) :
    (DD) τ m w = 0 ↔ ∃ e : E, (GK) ((KK).toBase m w) = fun _ => e :=
  g2b_op_eq_zero_iff hτ (RK) (RX) (J.J 0) (g2b_sq 0) m w

/-- `⊕_c η_w` is of class `H³`. -/
lemma g2b_GK_mem (w : (KK) 0) : (GK) w ∈ g1ya_Hk E 3 := (RK).lvl 0 w

/-- **`D_τ w` represents `∂̄_{J₀}` of the stable map `(T_τ, 0, π_Λ ∘ ⊕_c η_w)`**, `J₀ = J(0)`: the
value of the form at `x` on the tangent vector `v ∈ ℂ` is `conj(v)` times the coefficient of
`D_τ w`. -/
theorem g2b_Dt_dbar_map (L : TorusLattice E)
    (hskew : ∀ v w, inner ℝ (J.J 0 v) w = -inner ℝ v (J.J 0 w)) (d : ℝ) (τ : G1ybSh)
    (w : (KK) 0) (x : (g1yb_surf τ).S) (v : ℂ) :
    (g1ye_map L (J.sq 0) hskew d τ ((GK) w)
        (g2b_GK_mem S j hD hS hF hδ0 hβ hc0 hc1 w)).dbar (torusJ L (J.J 0) (J.sq 0)) x
        (gwIsoT_E v) = cmulL (J.J 0) (conj v) ((HX) ((DD) τ.1 0 w) x) := by
  rw [g2b_dbar_map]
  congr 1
  exact (congrFun (g2b_Dt_rd J S j F hD hS hF hδ0 hβ hc0 hc1 τ.1 0 w) x).symm

/-- **`D_τ w = 0` exactly when the stable map `(T_τ, 0, π_Λ ∘ ⊕_c η_w)` is `J₀`-holomorphic.** -/
theorem g2b_Dt_isHolomorphic_iff (L : TorusLattice E)
    (hskew : ∀ v w, inner ℝ (J.J 0 v) w = -inner ℝ v (J.J 0 w)) (d : ℝ) (τ : G1ybSh)
    (w : (KK) 0) :
    (g1ye_map L (J.sq 0) hskew d τ ((GK) w)
        (g2b_GK_mem S j hD hS hF hδ0 hβ hc0 hc1 w)).IsHolomorphic (torusJ L (J.J 0) (J.sq 0)) ↔
      (DD) τ.1 0 w = 0 := by
  rw [g2b_map_isHolomorphic_iff_dbar]
  have h := g2b_Dt_rd J S j F hD hS hF hδ0 hβ hc0 hc1 τ.1 0 w
  change (HX) ((DD) τ.1 0 w) = g2b_dbar τ.1 (J.J 0) ((GK) w) at h
  constructor
  · intro h1
    refine (RX).inj ?_
    rw [h, map_zero]
    exact funext h1
  · intro h1 t
    rw [← h, h1, map_zero]
    rfl

/-- **The equivariance for the readings**: if `⊕_c η_{w'} ∘ B = ⊕_c η_w`, `B ∈ SL₂(ℤ)`, then the
coefficient of `D_{Bτ} w'` at `B t` is `conj(c(B, τ))⁻¹` times that of `D_τ w` at `t`. -/
theorem g2b_Dt_sl (B : SL2) (τ : G1ybSh) {w w' : (KK) 0}
    (h : ∀ t, (GK) w' (g1yb_sl B t) = (GK) w t) (t : G1yaT) :
    (HX) ((DD) (B • τ).1 0 w') (g1yb_sl B t) =
      cmulL (J.J 0) (conj (g1yb_c B τ))⁻¹ ((HX) ((DD) τ.1 0 w) t) := by
  have h1 := g2b_Dt_rd J S j F hD hS hF hδ0 hβ hc0 hc1 τ.1 0 w
  have h2 := g2b_Dt_rd J S j F hD hS hF hδ0 hβ hc0 hc1 (B • τ).1 0 w'
  change (HX) ((DD) τ.1 0 w) = g2b_dbar τ.1 (J.J 0) ((GK) w) at h1
  change (HX) ((DD) (B • τ).1 0 w') = g2b_dbar (B • τ).1 (J.J 0) ((GK) w') at h2
  rw [h1, h2]
  exact g2b_dbar_sl (g2b_sq 0) B τ ((RK).c1 le_rfl w) ((RK).c1 le_rfl w') h t

end KX

end GWMemoir

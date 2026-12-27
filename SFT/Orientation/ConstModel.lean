import SFT.Orientation.ConstLoops
import SFT.Orientation.NeckTransport

/-!
# The model of a neck with asymptotic constants

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.3 (Propositions 4.12 and 4.15) and §4.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3.

`A = -J ∂_t - S(t)`, `0` is the only possible point of `σ(A)` in `[-δ, δ]`, `δ > 0`, `𝒦 = ker A`. `D = ∂_s + J ∂_t + S(t)`.

* `NeckMatrix ρ θ`: the matrix of cut-off functions `e^ρ` · (rotation by `θ`), `0 ≤ θ ≤ π/2`, `θ = 0` for `s ≤ -1`, `θ = π/2` for `s ≥ 1`, `ρ = 0` for `|s| ≥ 1`.
* `IsAverage λ`: `λ(u) ∈ 𝒦` is a mean value of `u` over loops with `|s| ≤ 1`.
* `nN`: the operator `N(y₁, y₂) = (ρ' y₁' + θ' y₂', -θ' y₁' + ρ' y₂')`, `y_i' = y_i - ½ λ(y₁ + y₂)`; `M⁻¹ M' = ρ' + θ' (0, 1; -1, 0)` is the change of the operator under the gluing with the average.
* `cModel`: the operator `T₀(ξ₁, ξ₂, a, b) = (D(ξ₁ + β a), D(ξ₂ + β b))`; `(ξ₁, ξ₂, a, b)` stands for the pair `u₁ = ξ₁ + β a + b`, `u₂ = ξ₂ + β b` with a common constant `b` at the neck.
* **`isIso_cModel`**: `T₀ + τ N` is an isomorphism for `0 ≤ τ ≤ 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

universe v

/-! ## 1. The cut-off functions -/

/-- **A matrix of cut-off functions** `e^ρ (cos θ, sin θ; -sin θ, cos θ)`. -/
structure NeckMatrix (ρ θ : ℝ → ℝ) : Prop where
  smooth_ρ : ContDiff ℝ ∞ ρ
  smooth_θ : ContDiff ℝ ∞ θ
  ρ_zero : ∀ s, 1 ≤ |s| → ρ s = 0
  left : ∀ s, s ≤ -1 → θ s = 0
  right : ∀ s, 1 ≤ s → θ s = Real.pi / 2
  nonneg : ∀ s, 0 ≤ θ s
  le : ∀ s, θ s ≤ Real.pi / 2

/-- `e^{τρ} cos τθ`. -/
def mC (ρ θ : ℝ → ℝ) (τ s : ℝ) : ℝ := Real.exp (τ * ρ s) * Real.cos (τ * θ s)

/-- `e^{τρ} sin τθ`. -/
def mS (ρ θ : ℝ → ℝ) (τ s : ℝ) : ℝ := Real.exp (τ * ρ s) * Real.sin (τ * θ s)

namespace NeckMatrix

variable {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ)
include h

theorem deriv_ρ {s : ℝ} (hs : 1 < |s|) : deriv ρ s = 0 := by
  have : ρ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with x hx using h.ρ_zero x (le_of_lt hx)
  rw [this.deriv_eq, deriv_const]

theorem deriv_θ {s : ℝ} (hs : 1 < |s|) : deriv θ s = 0 := by
  rcases lt_abs.1 hs with h' | h'
  · have : θ =ᶠ[𝓝 s] fun _ => Real.pi / 2 := by
      filter_upwards [Ioi_mem_nhds h'] with x hx using h.right x (le_of_lt hx)
    rw [this.deriv_eq, deriv_const]
  · have : θ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (by linarith : s < -1)] with x hx using h.left x (le_of_lt hx)
    rw [this.deriv_eq, deriv_const]

theorem test_ρ : IsTest1 (deriv ρ) := isTest1_of (contDiff_infty_iff_deriv.1 h.smooth_ρ).2 fun _ => h.deriv_ρ
theorem test_θ : IsTest1 (deriv θ) := isTest1_of (contDiff_infty_iff_deriv.1 h.smooth_θ).2 fun _ => h.deriv_θ

theorem smooth_mC (τ : ℝ) : ContDiff ℝ ∞ (mC ρ θ τ) := (contDiff_const.mul h.smooth_ρ).exp.mul (Real.contDiff_cos.comp (contDiff_const.mul h.smooth_θ))
theorem smooth_mS (τ : ℝ) : ContDiff ℝ ∞ (mS ρ θ τ) := (contDiff_const.mul h.smooth_ρ).exp.mul (Real.contDiff_sin.comp (contDiff_const.mul h.smooth_θ))

theorem mC_left (τ : ℝ) {s : ℝ} (hs : s ≤ -1) : mC ρ θ τ s = 1 := by rw [mC, h.left s hs, h.ρ_zero s (le_abs.2 (Or.inr (by linarith)))]; simp
theorem mS_left (τ : ℝ) {s : ℝ} (hs : s ≤ -1) : mS ρ θ τ s = 0 := by rw [mS, h.left s hs]; simp
theorem mC_right (τ : ℝ) {s : ℝ} (hs : 1 ≤ s) : mC ρ θ τ s = Real.cos (τ * (Real.pi / 2)) := by rw [mC, h.right s hs, h.ρ_zero s (le_abs.2 (Or.inl hs))]; simp
theorem mS_right (τ : ℝ) {s : ℝ} (hs : 1 ≤ s) : mS ρ θ τ s = Real.sin (τ * (Real.pi / 2)) := by rw [mS, h.right s hs, h.ρ_zero s (le_abs.2 (Or.inl hs))]; simp

theorem mult_mC (τ : ℝ) (l : ℕ) : Mult l (mC ρ θ τ) := ExpEnds.mult (Am := 1) (Ap := Real.cos (τ * (Real.pi / 2))) ⟨h.smooth_mC τ, fun s hs => by rw [h.mC_right τ hs.le]; simp, fun s hs => by rw [h.mC_left τ hs.le]; simp⟩ l
theorem mult_mS (τ : ℝ) (l : ℕ) : Mult l (mS ρ θ τ) := ExpEnds.mult (Am := 0) (Ap := Real.sin (τ * (Real.pi / 2))) ⟨h.smooth_mS τ, fun s hs => by rw [h.mS_right τ hs.le]; simp, fun s hs => by rw [h.mS_left τ hs.le]; simp⟩ l

theorem hasDerivAt_mC (τ s : ℝ) : HasDerivAt (mC ρ θ τ) (τ * (deriv ρ s * mC ρ θ τ s - deriv θ s * mS ρ θ τ s)) s := by
  have d1 := ((h.smooth_ρ.differentiable (by simp) s).hasDerivAt.const_mul τ).exp
  have d2 := ((h.smooth_θ.differentiable (by simp) s).hasDerivAt.const_mul τ).cos
  exact (d1.mul d2).congr_deriv (by simp only [mC, mS]; ring)

theorem hasDerivAt_mS (τ s : ℝ) : HasDerivAt (mS ρ θ τ) (τ * (deriv ρ s * mS ρ θ τ s + deriv θ s * mC ρ θ τ s)) s := by
  have d1 := ((h.smooth_ρ.differentiable (by simp) s).hasDerivAt.const_mul τ).exp
  have d2 := ((h.smooth_θ.differentiable (by simp) s).hasDerivAt.const_mul τ).sin
  exact (d1.mul d2).congr_deriv (by simp only [mC, mS]; ring)

end NeckMatrix

theorem mC_sq (ρ θ : ℝ → ℝ) (τ s : ℝ) : mC ρ θ τ s * mC ρ θ τ s + mS ρ θ τ s * mS ρ θ τ s = Real.exp (τ * ρ s) * Real.exp (τ * ρ s) := by
  simp only [mC, mS]; linear_combination (Real.exp (τ * ρ s) * Real.exp (τ * ρ s)) * Real.sin_sq_add_cos_sq (τ * θ s)

/-- **An example**: `ρ = 0`, the rotations. -/
theorem neckMatrix_rot : NeckMatrix (fun _ => 0) rotAng where
  smooth_ρ := contDiff_const
  smooth_θ := contDiff_rotAng
  ρ_zero _ _ := rfl
  left _ := rotAng_left
  right _ := rotAng_right
  nonneg s := mul_nonneg (by positivity) (isCutoff_stdCutoff.mem _).1
  le s := by
    have := (isCutoff_stdCutoff.mem (-s)).2
    have h2 : 0 ≤ Real.pi / 2 := by positivity
    rw [rotAng]; nlinarith

/-- **The matrix `(β, 1 - β; -(1 - β), β)`** of HWZ, *Applications of Polyfold Theory I*, §2.4: `e^{2ρ} = β² + (1 - β)²`, `tan(θ - π/4) = 1 - 2β`. -/
theorem neckMatrix_cut {β : ℝ → ℝ} (hβ : IsCutoff β) : NeckMatrix (fun s => Real.log (β s * β s + (1 - β s) * (1 - β s)) / 2) (fun s => Real.pi / 4 + Real.arctan (1 - 2 * β s)) where
  smooth_ρ := ((((hβ.smooth.mul hβ.smooth).add ((contDiff_const.sub hβ.smooth).mul (contDiff_const.sub hβ.smooth))).log fun s => by nlinarith [sq_nonneg (β s), sq_nonneg (1 - β s), sq_nonneg (1 - 2 * β s)]).div_const 2)
  smooth_θ := contDiff_const.add (Real.contDiff_arctan.comp (contDiff_const.sub (contDiff_const.mul hβ.smooth)))
  ρ_zero s hs := by
    rcases le_abs.1 hs with h | h
    · rw [hβ.zero_of_ge h]; norm_num
    · rw [hβ.one_of_le s (by linarith)]; norm_num
  left s hs := by rw [hβ.one_of_le s hs]; norm_num [Real.arctan_neg, Real.arctan_one]
  right s hs := by rw [hβ.zero_of_ge hs]; norm_num [Real.arctan_one]; ring
  nonneg s := by
    have h1 : Real.arctan (-1) ≤ Real.arctan (1 - 2 * β s) := Real.arctan_strictMono.monotone (by linarith [(hβ.mem s).2])
    rw [Real.arctan_neg, Real.arctan_one] at h1; linarith
  le s := by
    have h1 : Real.arctan (1 - 2 * β s) ≤ Real.arctan 1 := Real.arctan_strictMono.monotone (by linarith [(hβ.mem s).1])
    rw [Real.arctan_one] at h1; linarith

theorem mC_mS_cut {β : ℝ → ℝ} (s : ℝ) :
    mC (fun s => Real.log (β s * β s + (1 - β s) * (1 - β s)) / 2) (fun s => Real.pi / 4 + Real.arctan (1 - 2 * β s)) 1 s = β s ∧ mS (fun s => Real.log (β s * β s + (1 - β s) * (1 - β s)) / 2) (fun s => Real.pi / 4 + Real.arctan (1 - 2 * β s)) 1 s = 1 - β s := by
  have h0 : 0 < β s * β s + (1 - β s) * (1 - β s) := by nlinarith [sq_nonneg (1 - 2 * β s)]
  have h1 : Real.exp (Real.log (β s * β s + (1 - β s) * (1 - β s)) / 2) = √(β s * β s + (1 - β s) * (1 - β s)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h0]; ring_nf
  have h2 : √(β s * β s + (1 - β s) * (1 - β s)) = √(1 + (1 - 2 * β s) ^ 2) / √2 := by
    rw [← Real.sqrt_div (by positivity)]; congr 1; ring
  have h3 : √(1 + (1 - 2 * β s) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h4 : √2 ≠ 0 := by positivity
  simp only [mC, mS, one_mul, h1, h2, Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan, Real.cos_pi_div_four, Real.sin_pi_div_four]
  constructor <;> field_simp <;> ring

/-! ## 2. Values almost everywhere -/

section Values

variable {n m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- The value of the `i`-th component at `x`. -/
def ev (u : Fin n → H m hδ) (i : Fin n) (x : ℝ × ℝ) : ℝ := valCLM m hδ (u i) x

theorem ext_ev {u v : Fin n → H m hδ} (h : ∀ i, ∀ᵐ x ∂cyl, ev u i x = ev v i x) : u = v := funext fun i => H.ext_ae (h i)

theorem ev_add (u v : Fin n → H m hδ) (i : Fin n) : ∀ᵐ x ∂cyl, ev (u + v) i x = ev u i x + ev v i x := by
  have := Lp.coeFn_add (valCLM m hδ (u i)) (valCLM m hδ (v i))
  filter_upwards [this] with x hx
  rw [ev, Pi.add_apply, map_add, hx]; rfl

theorem ev_sub (u v : Fin n → H m hδ) (i : Fin n) : ∀ᵐ x ∂cyl, ev (u - v) i x = ev u i x - ev v i x := by
  have := Lp.coeFn_sub (valCLM m hδ (u i)) (valCLM m hδ (v i))
  filter_upwards [this] with x hx
  rw [ev, Pi.sub_apply, map_sub, hx]; rfl

theorem ev_neg (u : Fin n → H m hδ) (i : Fin n) : ∀ᵐ x ∂cyl, ev (-u) i x = -ev u i x := by
  have := Lp.coeFn_neg (valCLM m hδ (u i))
  filter_upwards [this] with x hx
  rw [ev, Pi.neg_apply, map_neg, hx]; rfl

theorem ev_smul (c : ℝ) (u : Fin n → H m hδ) (i : Fin n) : ∀ᵐ x ∂cyl, ev (c • u) i x = c * ev u i x := by
  have := Lp.coeFn_smul c (valCLM m hδ (u i))
  filter_upwards [this] with x hx
  rw [ev, Pi.smul_apply, map_smul, hx]; rfl

theorem ev_zero (i : Fin n) : ∀ᵐ x ∂cyl, ev (0 : Fin n → H m hδ) i x = 0 := by
  filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x hx
  rw [ev, Pi.zero_apply, map_zero, hx]; rfl

theorem ev_cutN {f : ℝ → ℝ} (hf : ∀ l, Mult l f) (u : Fin n → H m hδ) (i : Fin n) : ∀ᵐ x ∂cyl, ev (cutN n m hδ f hf u) i x = f x.1 * ev u i x := val_mulF (isCoef_of_s hf) (u i)

theorem ev_lowN (u : Fin n → H (m + 1) hδ) (i : Fin n) (x : ℝ × ℝ) : ev (lowN n m hδ u) i x = ev u i x := rfl

end Values

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}
variable {k m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- The components of a loop. -/
def lp (b : OrthonormalBasis (Fin n) ℝ V) (a : kerLoops J S) (i : Fin n) (x : ℝ × ℝ) : ℝ := ⟪b i, a.1 (x.2 : S¹)⟫

theorem ev_cutL (hs : IsLoopSmooth S) {χ : ℝ → ℝ} (hχ : IsTest1 χ) (a : kerLoops J S) (i : Fin n) : ∀ᵐ x ∂cyl, ev (cutL b J m hδ hs hχ a) i x = χ x.1 * lp b a i x := val_cutL hs hχ a i

theorem lp_add (a a' : kerLoops J S) (i : Fin n) (x : ℝ × ℝ) : lp b (a + a') i x = lp b a i x + lp b a' i x := by
  simp only [lp, Submodule.coe_add, ContinuousMap.add_apply, inner_add_right]

theorem lp_sub (a a' : kerLoops J S) (i : Fin n) (x : ℝ × ℝ) : lp b (a - a') i x = lp b a i x - lp b a' i x := by
  simp only [lp, Submodule.coe_sub, ContinuousMap.sub_apply, inner_sub_right]

theorem lp_smul (c : ℝ) (a : kerLoops J S) (i : Fin n) (x : ℝ × ℝ) : lp b (c • a) i x = c * lp b a i x := by
  simp only [lp, Submodule.coe_smul, ContinuousMap.smul_apply, real_inner_smul_right]

/-- An injective compact perturbation of an isomorphism is an isomorphism (the Fredholm alternative). -/
theorem bijective_of_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T K : E →L[ℝ] F} (hF : T.IsFredholm) (hT : Function.Bijective T) (hK : IsCompactOperator K) (hi : Function.Injective (T + K)) : Function.Bijective (T + K) := by
  have h1 := isFredholm_add_isCompactOperator hF hK
  have h2 : fredholmIndex (T + K) = 0 := (fredholmIndex_add_isCompactOperator hF hK).trans (linIndex_equiv (LinearEquiv.ofBijective (T : E →ₗ[ℝ] F) hT))
  have := (Polyfold.IsFredholm.hasFiniteIndex h1).finite_coker
  have h3 : finrank ℝ (LinearMap.ker ((T + K : E →L[ℝ] F) : E →ₗ[ℝ] F)) = 0 := by rw [LinearMap.ker_eq_bot.2 hi]; exact finrank_bot ℝ E
  have h4 : finrank ℝ (F ⧸ LinearMap.range ((T + K : E →L[ℝ] F) : E →ₗ[ℝ] F)) = 0 := by
    have h5 : (finrank ℝ (LinearMap.ker ((T + K : E →L[ℝ] F) : E →ₗ[ℝ] F)) : ℤ) - finrank ℝ (F ⧸ LinearMap.range ((T + K : E →L[ℝ] F) : E →ₗ[ℝ] F)) = 0 := h2
    omega
  exact ⟨hi, LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 (finrank_zero_iff.1 h4))⟩

/-! ## 3. Combinations of two maps with asymptotic constants -/

/-- `f = l` for `s ≤ -1`, `f = r` for `s ≥ 1`, with derivative `f'`. -/
structure Lims (f f' : ℝ → ℝ) (l r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  hasDeriv : ∀ s, HasDerivAt f (f' s) s
  left : ∀ s, s ≤ -1 → f s = l
  right : ∀ s, 1 ≤ s → f s = r

namespace Lims

variable {f f' : ℝ → ℝ} {l r : ℝ} (h : Lims f f' l r)
include h

theorem mult (j : ℕ) : Mult j f := ExpEnds.mult (Am := l) (Ap := r) ⟨h.smooth, fun s hs => by rw [h.right s hs.le]; simp, fun s hs => by rw [h.left s hs.le]; simp⟩ j

theorem deriv_eq : f' = deriv f := funext fun s => (h.hasDeriv s).deriv.symm

theorem deriv_zero {s : ℝ} (hs : 1 < |s|) : f' s = 0 := by
  rcases lt_abs.1 hs with h' | h'
  · refine (h.hasDeriv s).unique ((hasDerivAt_const s r).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds h'] with x hx using h.right x (le_of_lt hx)
  · refine (h.hasDeriv s).unique ((hasDerivAt_const s l).congr_of_eventuallyEq ?_)
    filter_upwards [Iio_mem_nhds (by linarith : s < -1)] with x hx using h.left x (le_of_lt hx)

theorem test_deriv : IsTest1 f' := isTest1_of (by rw [h.deriv_eq]; exact (contDiff_infty_iff_deriv.1 h.smooth).2) fun _ => h.deriv_zero

end Lims

/-- `β` for the calculations. -/
local notation "β₀" => stdCutoff

theorem hasDerivAt_cut (s : ℝ) : HasDerivAt β₀ (deriv β₀ s) s := (isCutoff_stdCutoff.smooth.differentiable (by simp) s).hasDerivAt

/-- A smooth function which vanishes for `|s| > 1`, and its derivative. -/
theorem test_pair {F F' : ℝ → ℝ} (h : ContDiff ℝ ∞ F) (hd : ∀ s, HasDerivAt F (F' s) s) (h0 : ∀ s, 1 < |s| → F s = 0) : IsTest1 F ∧ IsTest1 F' := by
  have h1 : IsTest1 F := isTest1_of h h0
  have : F' = deriv F := funext fun s => (hd s).deriv.symm
  exact ⟨h1, this ▸ h1.deriv⟩

section Comb

variable {f f' g g' : ℝ → ℝ} {l r l' r' : ℝ} (hf : Lims f f' l r) (hg : Lims g g' l' r')
include hf in
theorem test_F1 : IsTest1 (fun s => f s * β₀ s - l * β₀ s) ∧ IsTest1 fun s => f' s * β₀ s + f s * deriv β₀ s - l * deriv β₀ s := by
  refine test_pair ((hf.smooth.mul isCutoff_stdCutoff.smooth).sub (contDiff_const.mul isCutoff_stdCutoff.smooth)) (fun s => ((hf.hasDeriv s).mul (hasDerivAt_cut s)).sub ((hasDerivAt_cut s).const_mul l)) fun s hs => ?_
  rcases lt_abs.1 hs with h | h
  · rw [isCutoff_stdCutoff.zero_of_ge h.le]; ring
  · rw [hf.left s (by linarith)]; ring

include hf in
theorem test_F2 : IsTest1 (fun s => f s - l * β₀ s - r * (1 - β₀ s)) ∧ IsTest1 fun s => f' s - l * deriv β₀ s - r * (0 - deriv β₀ s) := by
  refine test_pair ((hf.smooth.sub (contDiff_const.mul isCutoff_stdCutoff.smooth)).sub (contDiff_const.mul (contDiff_const.sub isCutoff_stdCutoff.smooth))) (fun s => ((hf.hasDeriv s).sub ((hasDerivAt_cut s).const_mul l)).sub (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_cut s)).const_mul r)) fun s hs => ?_
  rcases lt_abs.1 hs with h | h
  · rw [isCutoff_stdCutoff.zero_of_ge h.le, hf.right s h.le]; ring
  · rw [isCutoff_stdCutoff.one_of_le s (by linarith), hf.left s (by linarith)]; ring

include hf hg in
/-- **A combination `v = f u₁ + g u₂` with `D v = 0` is constant in `s`.** Here `u_i = ξ_i + β a_i + c_i`. -/
theorem comb_eq_const (hδ0 : 0 < δ) (hS : IsSymm S) (hs : IsLoopSmooth S) (ξ₁ ξ₂ : Fin n → H (k + 1) hδ) (a₁ c₁ a₂ c₂ : kerLoops J S)
    (h : ∀ i, ∀ᵐ x ∂cyl, f x.1 * (ev (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₁) i x + deriv β₀ x.1 * lp b a₁ i x) + f' x.1 * (ev ξ₁ i x + β₀ x.1 * lp b a₁ i x + lp b c₁ i x) +
      (g x.1 * (ev (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₂) i x + deriv β₀ x.1 * lp b a₂ i x) + g' x.1 * (ev ξ₂ i x + β₀ x.1 * lp b a₂ i x + lp b c₂ i x)) = 0) :
    l • (a₁ + c₁) + l' • (a₂ + c₂) = r • c₁ + r' • c₂ ∧
      ∀ i, ∀ᵐ x ∂cyl, f x.1 * (ev ξ₁ i x + β₀ x.1 * lp b a₁ i x + lp b c₁ i x) + g x.1 * (ev ξ₂ i x + β₀ x.1 * lp b a₂ i x + lp b c₂ i x) = lp b (r • c₁ + r' • c₂) i x := by
  obtain ⟨tf1, tf1'⟩ := test_F1 hf
  obtain ⟨tf2, tf2'⟩ := test_F2 hf
  obtain ⟨tg1, tg1'⟩ := test_F1 hg
  obtain ⟨tg2, tg2'⟩ := test_F2 hg
  let v := cutN n (k + 1) hδ f hf.mult ξ₁ + cutN n (k + 1) hδ g hg.mult ξ₂ + (cutL b J (k + 1) hδ hs tf1 a₁ + cutL b J (k + 1) hδ hs tf2 c₁) + (cutL b J (k + 1) hδ hs tg1 a₂ + cutL b J (k + 1) hδ hs tg2 c₂)
  have hm : ∀ {h h' : ℝ → ℝ} {p q : ℝ} (hh : Lims h h' p q) (u : Fin n → H (k + 1) hδ), dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) (cutN n (k + 1) hδ h hh.mult u) =
      cutN n k hδ h hh.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) u) + cutN n k hδ h' (mult_of_isTest1 hh.test_deriv) (lowN n k hδ u) := fun hh u =>
    dOp_cut hh.mult _ hh.hasDeriv _ _ (fun _ _ _ => by rw [sub_self, mul_zero]) u
  have dF1 := dOp_cutL (b := b) (J := J) (m := k) (hδ := hδ) hs tf1 tf1' hS (fun s => ((hf.hasDeriv s).mul (hasDerivAt_cut s)).sub ((hasDerivAt_cut s).const_mul l)) a₁
  have dG1 := dOp_cutL (b := b) (J := J) (m := k) (hδ := hδ) hs tg1 tg1' hS (fun s => ((hg.hasDeriv s).mul (hasDerivAt_cut s)).sub ((hasDerivAt_cut s).const_mul l')) a₂
  have dF2 := dOp_cutL (b := b) (J := J) (m := k) (hδ := hδ) hs tf2 tf2' hS (fun s => ((hf.hasDeriv s).sub ((hasDerivAt_cut s).const_mul l)).sub (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_cut s)).const_mul r)) c₁
  have dG2 := dOp_cutL (b := b) (J := J) (m := k) (hδ := hδ) hs tg2 tg2' hS (fun s => ((hg.hasDeriv s).sub ((hasDerivAt_cut s).const_mul l')).sub (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_cut s)).const_mul r')) c₂
  set e₁ := l • (a₁ + c₁) + l' • (a₂ + c₂) with he₁
  set e₂ := r • c₁ + r' • c₂ with he₂
  have key : dConst b J k hδ hS hs isCutoff_stdCutoff (v, e₁, e₂) = 0 := by
    rw [dConst_apply, dOpC_apply]
    change dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) v + cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) (e₁ - e₂) = 0
    simp only [v, map_add]
    rw [hm hf, hm hg, dF1, dF2, dG1, dG2]
    refine ext_ev fun i => ?_
    filter_upwards [h i, ev_zero (m := k) (hδ := hδ) i,
      ev_add (cutN n k hδ f hf.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₁) + cutN n k hδ f' (mult_of_isTest1 hf.test_deriv) (lowN n k hδ ξ₁) + (cutN n k hδ g hg.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₂) + cutN n k hδ g' (mult_of_isTest1 hg.test_deriv) (lowN n k hδ ξ₂)) +
        (cutL b J k hδ hs tf1' a₁ + cutL b J k hδ hs tf2' c₁) + (cutL b J k hδ hs tg1' a₂ + cutL b J k hδ hs tg2' c₂)) (cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) (e₁ - e₂)) i,
      ev_add (cutN n k hδ f hf.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₁) + cutN n k hδ f' (mult_of_isTest1 hf.test_deriv) (lowN n k hδ ξ₁) + (cutN n k hδ g hg.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₂) + cutN n k hδ g' (mult_of_isTest1 hg.test_deriv) (lowN n k hδ ξ₂)) +
        (cutL b J k hδ hs tf1' a₁ + cutL b J k hδ hs tf2' c₁)) (cutL b J k hδ hs tg1' a₂ + cutL b J k hδ hs tg2' c₂) i,
      ev_add (cutN n k hδ f hf.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₁) + cutN n k hδ f' (mult_of_isTest1 hf.test_deriv) (lowN n k hδ ξ₁) + (cutN n k hδ g hg.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₂) + cutN n k hδ g' (mult_of_isTest1 hg.test_deriv) (lowN n k hδ ξ₂)))
        (cutL b J k hδ hs tf1' a₁ + cutL b J k hδ hs tf2' c₁) i,
      ev_add (cutN n k hδ f hf.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₁) + cutN n k hδ f' (mult_of_isTest1 hf.test_deriv) (lowN n k hδ ξ₁)) (cutN n k hδ g hg.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₂) + cutN n k hδ g' (mult_of_isTest1 hg.test_deriv) (lowN n k hδ ξ₂)) i,
      ev_add (cutN n k hδ f hf.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₁)) (cutN n k hδ f' (mult_of_isTest1 hf.test_deriv) (lowN n k hδ ξ₁)) i,
      ev_add (cutN n k hδ g hg.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₂)) (cutN n k hδ g' (mult_of_isTest1 hg.test_deriv) (lowN n k hδ ξ₂)) i,
      ev_add (cutL b J k hδ hs tf1' a₁) (cutL b J k hδ hs tf2' c₁) i, ev_add (cutL b J k hδ hs tg1' a₂) (cutL b J k hδ hs tg2' c₂) i,
      ev_cutN hf.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₁) i, ev_cutN (mult_of_isTest1 hf.test_deriv) (lowN n k hδ ξ₁) i, ev_cutN hg.mult (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ξ₂) i, ev_cutN (mult_of_isTest1 hg.test_deriv) (lowN n k hδ ξ₂) i,
      ev_cutL (b := b) (m := k) (hδ := hδ) hs tf1' a₁ i, ev_cutL (b := b) (m := k) (hδ := hδ) hs tf2' c₁ i, ev_cutL (b := b) (m := k) (hδ := hδ) hs tg1' a₂ i, ev_cutL (b := b) (m := k) (hδ := hδ) hs tg2' c₂ i, ev_cutL (b := b) (m := k) (hδ := hδ) hs (isTest1_deriv_cut isCutoff_stdCutoff) (e₁ - e₂) i]
      with x h0 z0 z1 z2 z3 z4 z5 z6 z7 z8 y1 y2 y3 y4 w1 w2 w3 w4 w5
    rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, y1, y2, y3, y4, w1, w2, w3, w4, w5, ev_lowN, ev_lowN, he₁, he₂]
    simp only [lp_sub, lp_add, lp_smul]
    linear_combination h0
  obtain ⟨hv, he⟩ := (dConst_eq_zero_iff hδ0 hS hs isCutoff_stdCutoff _).1 key
  have hv : v = 0 := hv
  have he : e₁ = e₂ := he
  refine ⟨he, fun i => ?_⟩
  have h1 : ∀ᵐ x ∂cyl, ev v i x = 0 := by rw [hv]; exact ev_zero i
  filter_upwards [h1, ev_add (cutN n (k + 1) hδ f hf.mult ξ₁ + cutN n (k + 1) hδ g hg.mult ξ₂ + (cutL b J (k + 1) hδ hs tf1 a₁ + cutL b J (k + 1) hδ hs tf2 c₁)) (cutL b J (k + 1) hδ hs tg1 a₂ + cutL b J (k + 1) hδ hs tg2 c₂) i,
    ev_add (cutN n (k + 1) hδ f hf.mult ξ₁ + cutN n (k + 1) hδ g hg.mult ξ₂) (cutL b J (k + 1) hδ hs tf1 a₁ + cutL b J (k + 1) hδ hs tf2 c₁) i, ev_add (cutN n (k + 1) hδ f hf.mult ξ₁) (cutN n (k + 1) hδ g hg.mult ξ₂) i,
    ev_add (cutL b J (k + 1) hδ hs tf1 a₁) (cutL b J (k + 1) hδ hs tf2 c₁) i, ev_add (cutL b J (k + 1) hδ hs tg1 a₂) (cutL b J (k + 1) hδ hs tg2 c₂) i, ev_cutN hf.mult ξ₁ i, ev_cutN hg.mult ξ₂ i,
    ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs tf1 a₁ i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs tf2 c₁ i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs tg1 a₂ i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs tg2 c₂ i]
    with x h0 z1 z2 z3 z4 z5 y1 y2 w1 w2 w3 w4
  have h0' := z1.symm.trans h0
  rw [z2, z3, z4, z5, y1, y2, w1, w2, w3, w4] at h0'
  have h2 : lp b e₁ i x = lp b e₂ i x := by rw [he]
  rw [he₁, he₂] at h2
  rw [he₂]
  simp only [lp_add, lp_smul] at h2 ⊢
  linear_combination h0' + β₀ x.1 * h2

end Comb

/-! ## 4. The operators -/

theorem isTest1_theta (L : ℝ) : IsTest1 (SFT.Fredholm.theta stdCutoff L) := isTest1_of (L := L + 2) (contDiff_theta isCutoff_stdCutoff L) fun _ h => theta_eq_zero isCutoff_stdCutoff L h.le

/-- `1` for `|s| ≤ 3`, `0` for `|s| ≥ 5`. -/
def Psi : ℝ → ℝ := SFT.Fredholm.theta stdCutoff 3

theorem test_Psi : IsTest1 Psi := isTest1_theta 3
theorem Psi_one {s : ℝ} (h : |s| ≤ 3) : Psi s = 1 := theta_eq_one isCutoff_stdCutoff 3 h
theorem test_psi : IsTest1 psi := isTest1_theta 1

variable (hs : IsLoopSmooth S)

/-- **A mean value over loops with `|s| ≤ 1`**, with values in `ker A`. -/
structure IsAverage (hs : IsLoopSmooth S) (lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S) (μ : (ℝ → ℝ) → ℝ) : Prop where
  cut : ∀ {χ : ℝ → ℝ} (hχ : IsTest1 χ) (a : kerLoops J S), lam (cutL b J m hδ hs hχ a) = μ χ • a
  pos : ∀ {χ : ℝ → ℝ}, IsTest1 χ → (∀ s, |s| ≤ 1 → 0 < χ s) → 0 < μ χ
  one : ∀ {χ : ℝ → ℝ}, IsTest1 χ → (∀ s, |s| ≤ 1 → χ s = 1) → μ χ = 1
  loc : ∀ {f : ℝ → ℝ} (hf : ∀ l, Mult l f), (∀ s, |s| ≤ 1 → f s = 1) → ∀ u, lam (cutN n m hδ f hf u) = lam u

variable {lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S} {μ : (ℝ → ℝ) → ℝ}

/-- The mean value of a pair, `½ λ(y₁ + y₂)`. -/
def avP (lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S) (y : P n m hδ) : kerLoops J S := (1 / 2 : ℝ) • lam (y.1 + y.2)

/-- `(y₁, y₂) ↦ (q₁ y₁ + q₂ y₂, -q₂ y₁ + q₁ y₂)`, `q₁ = ρ'`, `q₂ = θ'`. -/
def rotL {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) : P n (k + 1) hδ →L[ℝ] P n k hδ :=
  let q₁ := cutN n k hδ _ (mult_of_isTest1 h.test_ρ) ∘L lowN n k hδ
  let q₂ := cutN n k hδ _ (mult_of_isTest1 h.test_θ) ∘L lowN n k hδ
  let p₁ := ContinuousLinearMap.fst ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ)
  let p₂ := ContinuousLinearMap.snd ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ)
  (q₁ ∘L p₁ + q₂ ∘L p₂).prod (q₁ ∘L p₂ - q₂ ∘L p₁)

theorem rotL_apply {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) (y : P n (k + 1) hδ) : rotL h y = (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ y.1) + cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ y.2),
    cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ y.2) - cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ y.1)) := rfl

theorem isCompact_rotL {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) : IsCompactOperator (rotL (n := n) (k := k) (hδ := hδ) h) := by
  have a1 := isCompact_cutN_low (n := n) (k := k) (hδ := hδ) (mult_of_isTest1 h.test_ρ) (L := 1) fun s hs => h.deriv_ρ hs
  have a2 := isCompact_cutN_low (n := n) (k := k) (hδ := hδ) (mult_of_isTest1 h.test_θ) (L := 1) fun s hs => h.deriv_θ hs
  have f := fun {T : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ)} (hT : IsCompactOperator T) => hT.comp_clm (ContinuousLinearMap.fst ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ))
  have g := fun {T : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ)} (hT : IsCompactOperator T) => hT.comp_clm (ContinuousLinearMap.snd ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ))
  obtain ⟨C, hC, hC'⟩ := (f a1).add (g a2)
  obtain ⟨C', hD, hD'⟩ := (g a1).sub (f a2)
  exact ⟨C ×ˢ C', hC.prod hD, by filter_upwards [hC', hD'] with x h1 h2 using ⟨h1, h2⟩⟩

section Finite

variable [FiniteDimensional ℝ (kerLoops J S)]

variable (b J m hδ) in
/-- `cutL` as a continuous map. -/
def cutC (hs : IsLoopSmooth S) {χ : ℝ → ℝ} (hχ : IsTest1 χ) : kerLoops J S →L[ℝ] (Fin n → H m hδ) := LinearMap.toContinuousLinearMap (cutL b J m hδ hs hχ)

theorem cutC_apply (hs : IsLoopSmooth S) {χ : ℝ → ℝ} (hχ : IsTest1 χ) (a : kerLoops J S) : cutC b J m hδ hs hχ a = cutL b J m hδ hs hχ a := rfl

/-- **Subtraction of the mean value**: `(y₁ - Ψ l, y₂ - Ψ l)`, `l = ½ λ(y₁ + y₂)`. -/
def redL (b : OrthonormalBasis (Fin n) ℝ V) (hs : IsLoopSmooth S) (lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S) : P n m hδ →L[ℝ] P n m hδ :=
  let p₁ := ContinuousLinearMap.fst ℝ (Fin n → H m hδ) (Fin n → H m hδ)
  let p₂ := ContinuousLinearMap.snd ℝ (Fin n → H m hδ) (Fin n → H m hδ)
  let l := cutC b J m hδ hs test_Psi ∘L ((1 / 2 : ℝ) • (lam ∘L (p₁ + p₂)))
  (p₁ - l).prod (p₂ - l)

theorem redL_apply (y : P n m hδ) : redL b hs lam y = (y.1 - cutL b J m hδ hs test_Psi (avP lam y), y.2 - cutL b J m hδ hs test_Psi (avP lam y)) := rfl

/-- **The operator `N` in the neck.** -/
def nN {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) (b : OrthonormalBasis (Fin n) ℝ V) (hs : IsLoopSmooth S) (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) : P n (k + 1) hδ →L[ℝ] P n k hδ := rotL h ∘L redL b hs lam

theorem isCompact_nN {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) : IsCompactOperator (nN h b hs lam) := (isCompact_rotL h).comp_clm _

/-- The space `(ξ₁, ξ₂, a, b)`. -/
abbrev CSp (hδ : 0 ≤ δ) (n : ℕ) (J : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) (m : ℕ) := P n m hδ × (kerLoops J S × kerLoops J S)

/-- `(ξ₁ + Ψβ a + Ψ b, ξ₂ + Ψβ b)`: the pair `u₁`, `u₂` with a cut-off function. -/
def extL (b : OrthonormalBasis (Fin n) ℝ V) (hs : IsLoopSmooth S) : CSp hδ n J S m →L[ℝ] P n m hδ :=
  let x := ContinuousLinearMap.fst ℝ (P n m hδ) (kerLoops J S × kerLoops J S)
  let y := ContinuousLinearMap.snd ℝ (P n m hδ) (kerLoops J S × kerLoops J S)
  let a := ContinuousLinearMap.fst ℝ (kerLoops J S) (kerLoops J S) ∘L y
  let c := ContinuousLinearMap.snd ℝ (kerLoops J S) (kerLoops J S) ∘L y
  let B := cutC b J m hδ hs (isTest1_mul test_Psi isCutoff_stdCutoff.smooth)
  (ContinuousLinearMap.fst ℝ (Fin n → H m hδ) (Fin n → H m hδ) ∘L x + B ∘L a + cutC b J m hδ hs test_Psi ∘L c).prod (ContinuousLinearMap.snd ℝ (Fin n → H m hδ) (Fin n → H m hδ) ∘L x + B ∘L c)

theorem extL_apply (x : CSp hδ n J S m) : extL b hs x = (x.1.1 + cutL b J m hδ hs (isTest1_mul test_Psi isCutoff_stdCutoff.smooth) x.2.1 + cutL b J m hδ hs test_Psi x.2.2, x.1.2 + cutL b J m hδ hs (isTest1_mul test_Psi isCutoff_stdCutoff.smooth) x.2.2) := rfl

/-- **The model** `(ξ₁, ξ₂, a, b) ↦ (D(ξ₁ + β a), D(ξ₂ + β b))`. -/
def modL (b : OrthonormalBasis (Fin n) ℝ V) (k : ℕ) (hδ : 0 ≤ δ) (hS : IsSymm S) (hs : IsLoopSmooth S) : CSp hδ n J S (k + 1) →L[ℝ] P n k hδ :=
  let D := dOpC b J k hδ hS hs isCutoff_stdCutoff
  (D.prodMap D) ∘L (((ContinuousLinearMap.fst ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ)).prodMap (ContinuousLinearMap.fst ℝ (kerLoops J S) (kerLoops J S))).prod
    ((ContinuousLinearMap.snd ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ)).prodMap (ContinuousLinearMap.snd ℝ (kerLoops J S) (kerLoops J S))))

theorem modL_apply (hS : IsSymm S) (x : CSp hδ n J S (k + 1)) : modL b k hδ hS hs x = (dOpC b J k hδ hS hs isCutoff_stdCutoff (x.1.1, x.2.1), dOpC b J k hδ hS hs isCutoff_stdCutoff (x.1.2, x.2.2)) := rfl

theorem modL_bijective (hδ0 : 0 < δ) (h0 : ∀ μ ∈ specSet (asymOp J S), |μ| ≤ δ → μ = 0) (hS : IsSymm S) : Function.Bijective (modL (J := J) b k hδ hS hs) := by
  have i := dOpC_injective (m := k) (hδ := hδ) (b := b) (J := J) hδ0 hS hs isCutoff_stdCutoff
  have j := dOpC_surjective (m := k) (hδ := hδ) (b := b) hδ0 h0 hS hs isCutoff_stdCutoff
  constructor
  · intro x y h
    rw [modL_apply, modL_apply] at h
    have h1 := i (Prod.ext_iff.1 h).1
    have h2 := i (Prod.ext_iff.1 h).2
    exact Prod.ext (Prod.ext (Prod.ext_iff.1 h1).1 (Prod.ext_iff.1 h2).1) (Prod.ext (Prod.ext_iff.1 h1).2 (Prod.ext_iff.1 h2).2)
  · intro f
    obtain ⟨p, hp⟩ := j f.1
    obtain ⟨q, hq⟩ := j f.2
    exact ⟨((p.1, q.1), (p.2, q.2)), Prod.ext hp hq⟩

/-! ## 5. The model is an isomorphism for every angle -/

variable {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ)

include h in
theorem lims_mC (τ : ℝ) : Lims (mC ρ θ τ) (fun s => τ * (deriv ρ s * mC ρ θ τ s - deriv θ s * mS ρ θ τ s)) 1 (Real.cos (τ * (Real.pi / 2))) := ⟨h.smooth_mC τ, h.hasDerivAt_mC τ, fun _ => h.mC_left τ, fun _ => h.mC_right τ⟩

include h in
theorem lims_mS (τ : ℝ) : Lims (mS ρ θ τ) (fun s => τ * (deriv ρ s * mS ρ θ τ s + deriv θ s * mC ρ θ τ s)) 0 (Real.sin (τ * (Real.pi / 2))) := ⟨h.smooth_mS τ, h.hasDerivAt_mS τ, fun _ => h.mS_left τ, fun _ => h.mS_right τ⟩

include h in
theorem lims_neg_mS (τ : ℝ) : Lims (fun s => -mS ρ θ τ s) (fun s => -(τ * (deriv ρ s * mS ρ θ τ s + deriv θ s * mC ρ θ τ s))) 0 (-Real.sin (τ * (Real.pi / 2))) :=
  ⟨(h.smooth_mS τ).neg, fun s => (h.hasDerivAt_mS τ s).neg, fun _ hs => by rw [h.mS_left τ hs, neg_zero], fun _ hs => by rw [h.mS_right τ hs]⟩

theorem psi_mul_Psi (s : ℝ) : psi s * Psi s = psi s := by
  rcases le_or_gt |s| 3 with h | h
  · rw [Psi_one h, mul_one]
  · rw [show psi s = 0 from theta_eq_zero isCutoff_stdCutoff 1 (by linarith), zero_mul]

/-- If `q` vanishes for `|s| > 1` then `q Ψ = q`. -/
theorem mul_Psi {q : ℝ → ℝ} (hq : ∀ s, 1 < |s| → q s = 0) (s : ℝ) : q s * Psi s = q s := by
  rcases le_or_gt |s| 1 with h | h
  · rw [Psi_one (by linarith), mul_one]
  · rw [hq s h, zero_mul]

/-- The values of `u_i - ½ λ(u₁ + u₂)` where `Ψ = 1`. -/
theorem ev_red {q : ℝ → ℝ} (hq : ∀ s, q s * Psi s = q s) (x : CSp hδ n J S m) (l : kerLoops J S) (i : Fin n) : ∀ᵐ y ∂cyl,
    q y.1 * ev ((extL b hs x).1 - cutL b J m hδ hs test_Psi l) i y = q y.1 * (ev x.1.1 i y + β₀ y.1 * lp b x.2.1 i y + lp b (x.2.2 - l) i y) ∧
    q y.1 * ev ((extL b hs x).2 - cutL b J m hδ hs test_Psi l) i y = q y.1 * (ev x.1.2 i y + β₀ y.1 * lp b x.2.2 i y + lp b (-l) i y) := by
  have T := isTest1_mul test_Psi isCutoff_stdCutoff.smooth
  filter_upwards [ev_sub (extL b hs x).1 (cutL b J m hδ hs test_Psi l) i, ev_sub (extL b hs x).2 (cutL b J m hδ hs test_Psi l) i,
    ev_add (x.1.1 + cutL b J m hδ hs T x.2.1) (cutL b J m hδ hs test_Psi x.2.2) i, ev_add x.1.1 (cutL b J m hδ hs T x.2.1) i, ev_add x.1.2 (cutL b J m hδ hs T x.2.2) i,
    ev_cutL (b := b) (m := m) (hδ := hδ) hs test_Psi l i, ev_cutL (b := b) (m := m) (hδ := hδ) hs test_Psi x.2.2 i, ev_cutL (b := b) (m := m) (hδ := hδ) hs T x.2.1 i, ev_cutL (b := b) (m := m) (hδ := hδ) hs T x.2.2 i] with y z1 z2 z3 z4 z5 w1 w2 w3 w4
  have hP := hq y.1
  rw [z1, z2, extL_apply, z3, z4, z5, w1, w2, w3, w4]
  have hn : lp b (-l) i y = -lp b l i y := by simp only [lp, Submodule.coe_neg, ContinuousMap.neg_apply, inner_neg_right]
  rw [lp_sub, hn]
  constructor
  · linear_combination (β₀ y.1 * lp b x.2.1 i y + lp b x.2.2 i y - lp b l i y) * hP
  · linear_combination (β₀ y.1 * lp b x.2.2 i y - lp b l i y) * hP

/-- **The equations** for an element of the kernel of `T₀ + τ N`. -/
theorem kernel_eq (hS : IsSymm S) (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (τ : ℝ) (x : CSp hδ n J S (k + 1)) (h0 : modL b k hδ hS hs x + τ • nN h b hs lam (extL b hs x) = 0) (i : Fin n) : ∀ᵐ y ∂cyl,
    ev (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) x.1.1) i y + deriv β₀ y.1 * lp b x.2.1 i y + τ * (deriv ρ y.1 * (ev x.1.1 i y + β₀ y.1 * lp b x.2.1 i y + lp b (x.2.2 - avP lam (extL b hs x)) i y) + deriv θ y.1 * (ev x.1.2 i y + β₀ y.1 * lp b x.2.2 i y + lp b (-avP lam (extL b hs x)) i y)) = 0 ∧
    ev (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) x.1.2) i y + deriv β₀ y.1 * lp b x.2.2 i y + τ * (deriv ρ y.1 * (ev x.1.2 i y + β₀ y.1 * lp b x.2.2 i y + lp b (-avP lam (extL b hs x)) i y) - deriv θ y.1 * (ev x.1.1 i y + β₀ y.1 * lp b x.2.1 i y + lp b (x.2.2 - avP lam (extL b hs x)) i y)) = 0 := by
  set l := avP lam (extL b hs x)
  set r₁ := (extL b hs x).1 - cutL b J (k + 1) hδ hs test_Psi l
  set r₂ := (extL b hs x).2 - cutL b J (k + 1) hδ hs test_Psi l
  have e1 : dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) x.1.1 + cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) x.2.1 + τ • (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₁) + cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₂)) = 0 := (Prod.ext_iff.1 h0).1
  have e2 : dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) x.1.2 + cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) x.2.2 + τ • (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₂) - cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₁)) = 0 := (Prod.ext_iff.1 h0).2
  have f1 := ev_zero (m := k) (hδ := hδ) i
  have f2 := f1
  rw [← e1] at f1
  rw [← e2] at f2
  filter_upwards [f1, f2, ev_red (b := b) hs (mul_Psi fun s hs => h.deriv_ρ hs) x l i, ev_red (b := b) hs (mul_Psi fun s hs => h.deriv_θ hs) x l i,
    ev_add (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) x.1.1 + cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) x.2.1) (τ • (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₁) + cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₂))) i,
    ev_add (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) x.1.2 + cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) x.2.2) (τ • (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₂) - cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₁))) i,
    ev_add (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) x.1.1) (cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) x.2.1) i, ev_add (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) x.1.2) (cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) x.2.2) i,
    ev_smul τ (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₁) + cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₂)) i, ev_smul τ (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₂) - cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₁)) i,
    ev_add (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₁)) (cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₂)) i, ev_sub (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₂)) (cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₁)) i,
    ev_cutN (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₁) i, ev_cutN (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₂) i, ev_cutN (mult_of_isTest1 h.test_θ) (lowN n k hδ r₁) i, ev_cutN (mult_of_isTest1 h.test_θ) (lowN n k hδ r₂) i,
    ev_cutL (b := b) (m := k) (hδ := hδ) hs (isTest1_deriv_cut isCutoff_stdCutoff) x.2.1 i, ev_cutL (b := b) (m := k) (hδ := hδ) hs (isTest1_deriv_cut isCutoff_stdCutoff) x.2.2 i] with y a1 a2 g1 g2 z1 z2 z3 z4 z5 z6 z7 z8 w1 w2 w3 w4 v1 v2
  rw [z1, z3, z5, z7, w1, w4, v1, ev_lowN, ev_lowN, g1.1, g2.2] at a1
  rw [z2, z4, z6, z8, w2, w3, v2, ev_lowN, ev_lowN, g1.2, g2.1] at a2
  exact ⟨a1, a2⟩

/-- `λ(χ(s) a(t)) = 0` with `χ > 0` on `[-1, 1]` only for `a = 0`. -/
theorem IsAverage.eq_zero (hl : IsAverage (b := b) hs lam μ) {χ : ℝ → ℝ} (hχ : IsTest1 χ) (hp : ∀ s, |s| ≤ 1 → 0 < χ s) {a : kerLoops J S} (e : lam (cutL b J m hδ hs hχ a) = 0) : a = 0 := by
  rw [hl.cut] at e
  exact (smul_eq_zero.1 e).resolve_left (hl.pos hχ hp).ne'

theorem neckMatrix_pos {τ s : ℝ} (h : NeckMatrix ρ θ) (hτ : τ ∈ Icc (0 : ℝ) 1) : 0 ≤ mS ρ θ τ s ∧ 0 < mC ρ θ τ s + mS ρ θ τ s ∧ (0 < Real.cos (τ * (Real.pi / 2)) → 0 < mC ρ θ τ s) := by
  have hp := Real.pi_pos
  have a0 : 0 ≤ τ * θ s := mul_nonneg hτ.1 (h.nonneg s)
  have a1 : τ * θ s ≤ Real.pi / 2 := (mul_le_mul hτ.2 (h.le s) (h.nonneg s) zero_le_one).trans (one_mul _).le
  have he := Real.exp_pos (τ * ρ s)
  have s0 : 0 ≤ Real.sin (τ * θ s) := Real.sin_nonneg_of_nonneg_of_le_pi a0 (by linarith)
  have c0 : 0 ≤ Real.cos (τ * θ s) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, a1⟩
  have hsum : 0 < Real.cos (τ * θ s) + Real.sin (τ * θ s) := by nlinarith [Real.sin_sq_add_cos_sq (τ * θ s)]
  refine ⟨mul_nonneg he.le s0, by simp only [mC, mS]; rw [← mul_add]; exact mul_pos he hsum, fun hc => mul_pos he ?_⟩
  refine hc.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi a0 ?_ (mul_le_mul_of_nonneg_left (h.le s) hτ.1))
  nlinarith [hτ.2]

/-- The linear algebra of the two constants. -/
theorem neck_algebra {M : Type*} [AddCommGroup M] [Module ℝ M] {C s₀ : ℝ} {r p l : M} (hsq : s₀ ^ 2 + C ^ 2 = 1) (hs1 : 0 ≤ s₀) (hC1 : 0 ≤ C) (hr : r = C • p + s₀ • -l) (hp : p = -s₀ • p + C • -l) :
    (0 < C ∧ ∃ t : ℝ, 1 ≤ t ∧ r = t • p ∧ (p = 0 → l = 0)) ∨ (p = 0 ∧ r = -l) := by
  have pl : C • l = -((1 + s₀) • p) := by
    have h1 : p - (-s₀ • p + C • -l) = 0 := sub_eq_zero.2 hp
    calc C • l = (p - (-s₀ • p + C • -l)) - (1 + s₀) • p := by module
      _ = _ := by rw [h1, zero_sub]
  rcases hC1.lt_or_eq with hc | hc
  · have hl2 : l = -((C⁻¹ * (1 + s₀)) • p) := by
      calc l = C⁻¹ • (C • l) := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
        _ = _ := by rw [pl, smul_neg, smul_smul]
    refine Or.inl ⟨hc, C⁻¹ * (1 + s₀), ?_, ?_, fun h0 => by rw [hl2, h0, smul_zero, neg_zero]⟩
    · rw [inv_mul_eq_div, le_div_iff₀ hc]; nlinarith
    · rw [hr, hl2, neg_neg, smul_smul, ← add_smul]
      congr 1; field_simp; linear_combination hsq
  · have hs2 : s₀ = 1 := by nlinarith
    rw [← hc, hs2, zero_smul] at pl
    refine Or.inr ⟨(smul_eq_zero.1 (neg_eq_zero.1 pl.symm)).resolve_left (by norm_num), ?_⟩
    rw [hr, ← hc, hs2, zero_smul, zero_add, one_smul]

set_option maxHeartbeats 800000 in
-- the values of the components at a point are long expressions
include h in
/-- **`T₀ + τ N` is injective** for `0 ≤ τ ≤ 1`. -/
theorem modL_injective (hδ0 : 0 < δ) (hS : IsSymm S) {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Function.Injective ((modL b k hδ hS hs + τ • (nN h b hs lam ∘L extL b hs) : CSp hδ n J S (k + 1) →L[ℝ] P n k hδ)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : modL b k hδ hS hs x + τ • nN h b hs lam (extL b hs x) = 0 := hx
  have ke := kernel_eq hs h hS lam τ x hx'
  set l := avP lam (extL b hs x) with hl0
  -- the two combinations are constant in `s`
  obtain ⟨p1, p2⟩ := comb_eq_const (b := b) (lims_mC h τ) (lims_mS h τ) hδ0 hS hs x.1.1 x.1.2 x.2.1 (x.2.2 - l) x.2.2 (-l) fun i => by
    filter_upwards [ke i] with y hy
    linear_combination mC ρ θ τ y.1 * hy.1 + mS ρ θ τ y.1 * hy.2
  obtain ⟨q1, q2⟩ := comb_eq_const (b := b) (lims_neg_mS h τ) (lims_mC h τ) hδ0 hS hs x.1.1 x.1.2 x.2.1 (x.2.2 - l) x.2.2 (-l) fun i => by
    filter_upwards [ke i] with y hy
    linear_combination -mS ρ θ τ y.1 * hy.1 + mC ρ θ τ y.1 * hy.2
  set C := Real.cos (τ * (Real.pi / 2)) with hC
  set s₀ := Real.sin (τ * (Real.pi / 2)) with hs₀
  set r := C • (x.2.2 - l) + s₀ • -l with hr0
  set p := -s₀ • (x.2.2 - l) + C • -l with hp0
  have hr : r = x.2.1 + x.2.2 - l := by rw [← p1]; module
  have hp : p = x.2.2 - l := by rw [← q1]; module
  have hE : ∀ s, (mC ρ θ τ s * mC ρ θ τ s + mS ρ θ τ s * mS ρ θ τ s) * (Real.exp (-(τ * ρ s)) * Real.exp (-(τ * ρ s))) = 1 := fun s => by
    rw [mC_sq, mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  -- the mean value of the rest is zero
  have main : ∀ (α γ : ℝ) (e : kerLoops J S), r = α • e → p = γ • e → (∀ s, 0 < (mC ρ θ τ s + mS ρ θ τ s) * α + (mC ρ θ τ s - mS ρ θ τ s) * γ) → e = 0 := by
    intro α γ e e1 e2 hpos
    have T : IsTest1 fun s => (((mC ρ θ τ s + mS ρ θ τ s) * α + (mC ρ θ τ s - mS ρ θ τ s) * γ) * (Real.exp (-(τ * ρ s)) * Real.exp (-(τ * ρ s)))) * psi s := by
      have d1 : ContDiff ℝ ∞ fun s => Real.exp (-(τ * ρ s)) := (contDiff_const.mul h.smooth_ρ).neg.exp
      exact isTest1_mul test_psi (((((h.smooth_mC τ).add (h.smooth_mS τ)).mul contDiff_const).add (((h.smooth_mC τ).sub (h.smooth_mS τ)).mul contDiff_const)).mul (d1.mul d1))
    refine hl.eq_zero hs T (fun s hs' => ?_) (a := e) ?_
    · rw [show psi s = 1 from theta_eq_one isCutoff_stdCutoff 1 hs', mul_one]
      exact mul_pos (hpos s) (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    have hcut : cutL b J (k + 1) hδ hs T e = cutN n (k + 1) hδ psi (mult_of_isTest1 test_psi) (((extL b hs x).1 - cutL b J (k + 1) hδ hs test_Psi l) + ((extL b hs x).2 - cutL b J (k + 1) hδ hs test_Psi l)) := by
      refine ext_ev fun i => ?_
      filter_upwards [ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs T e i, ev_cutN (mult_of_isTest1 test_psi) (((extL b hs x).1 - cutL b J (k + 1) hδ hs test_Psi l) + ((extL b hs x).2 - cutL b J (k + 1) hδ hs test_Psi l)) i,
        ev_add ((extL b hs x).1 - cutL b J (k + 1) hδ hs test_Psi l) ((extL b hs x).2 - cutL b J (k + 1) hδ hs test_Psi l) i, ev_red (b := b) hs psi_mul_Psi x l i, p2 i, q2 i] with y w1 w2 w3 w4 w5 w6
      rw [w1, w2, w3, mul_add, w4.1, w4.2]
      rw [e1, lp_smul] at w5
      rw [e2, lp_smul] at w6
      linear_combination -psi y.1 * (Real.exp (-(τ * ρ y.1)) * Real.exp (-(τ * ρ y.1))) * ((mC ρ θ τ y.1 + mS ρ θ τ y.1) * w5 + (mC ρ θ τ y.1 - mS ρ θ τ y.1) * w6) + psi y.1 * ((ev x.1.1 i y + β₀ y.1 * lp b x.2.1 i y + lp b (x.2.2 - l) i y) + (ev x.1.2 i y + β₀ y.1 * lp b x.2.2 i y + lp b (-l) i y)) * hE y.1
    rw [hcut, hl.loc (mult_of_isTest1 test_psi) fun s hs' => theta_eq_one isCutoff_stdCutoff 1 hs', map_add, map_sub, map_sub, hl.cut, hl.one test_Psi fun s hs' => Psi_one (by linarith), hl0, avP, map_add]
    module
  have fin : x.2.1 = 0 ∧ x.2.2 = 0 ∧ l = 0 := by
    have hsq : s₀ ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hs1 : 0 ≤ s₀ := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hτ.1 (by positivity)) (by nlinarith [hτ.2, Real.pi_pos])
    have hC1 : 0 ≤ C := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hτ.1, Real.pi_pos], by nlinarith [hτ.2, Real.pi_pos]⟩
    have hr0' : r = C • p + s₀ • -l := by rw [hp]
    have hp0' : p = -s₀ • p + C • -l := by conv_lhs => rw [hp0, ← hp]
    rcases neck_algebra hsq hs1 hC1 hr0' hp0' with ⟨hc, t, ht, hrp, hl2⟩ | ⟨p0, hrl⟩
    · have p0 := main t 1 p hrp (one_smul _ _).symm fun s => by
        have := neckMatrix_pos (s := s) h hτ
        nlinarith [this.2.1, this.2.2 hc, mul_le_mul_of_nonneg_left ht this.2.1.le]
      have l0 : l = 0 := hl2 p0
      have r0 : r = 0 := by rw [hrp, p0, smul_zero]
      have b0 : x.2.2 = 0 := by rw [p0, l0, sub_zero] at hp; exact hp.symm
      rw [r0, b0, l0, add_zero, sub_zero] at hr
      exact ⟨hr.symm, b0, l0⟩
    · have r0 := main 1 0 r (one_smul _ _).symm (by rw [p0, zero_smul]) fun s => by
        have := (neckMatrix_pos (s := s) h hτ).2.1
        linarith
      have l0 : l = 0 := by rw [r0] at hrl; exact neg_eq_zero.1 hrl.symm
      have b0 : x.2.2 = 0 := by rw [p0, l0, sub_zero] at hp; exact hp.symm
      rw [r0, b0, l0, add_zero, sub_zero] at hr
      exact ⟨hr.symm, b0, l0⟩
  obtain ⟨a0, b0, l0⟩ := fin
  have lp0 : ∀ (i : Fin n) (y : ℝ × ℝ), lp b (0 : kerLoops J S) i y = 0 := fun i y => by simp only [lp, Submodule.coe_zero, ContinuousMap.zero_apply, inner_zero_right]
  have r0 : r = 0 := by rw [hr, a0, b0, l0, add_zero, sub_zero]
  have p0 : p = 0 := by rw [hp, b0, l0, sub_zero]
  have v0 : ∀ i, ∀ᵐ y ∂cyl, ev x.1.1 i y = 0 ∧ ev x.1.2 i y = 0 := fun i => by
    filter_upwards [p2 i, q2 i] with y w5 w6
    rw [r0, a0, b0, l0] at w5
    rw [p0, a0, b0, l0] at w6
    simp only [sub_zero, neg_zero, add_zero, lp0, mul_zero] at w5 w6
    constructor
    · linear_combination (Real.exp (-(τ * ρ y.1)) * Real.exp (-(τ * ρ y.1))) * (mC ρ θ τ y.1 * w5 - mS ρ θ τ y.1 * w6) - ev x.1.1 i y * hE y.1
    · linear_combination (Real.exp (-(τ * ρ y.1)) * Real.exp (-(τ * ρ y.1))) * (mS ρ θ τ y.1 * w5 + mC ρ θ τ y.1 * w6) - ev x.1.2 i y * hE y.1
  have x1 : x.1.1 = 0 := ext_ev fun i => by filter_upwards [v0 i, ev_zero (m := k + 1) (hδ := hδ) i] with y h1 h2; rw [h1.1, h2]
  have x2 : x.1.2 = 0 := ext_ev fun i => by filter_upwards [v0 i, ev_zero (m := k + 1) (hδ := hδ) i] with y h1 h2; rw [h1.2, h2]
  exact Prod.ext (Prod.ext x1 x2) (Prod.ext a0 b0)

include h in
/-- **`T₀ + τ N` is an isomorphism** for `0 ≤ τ ≤ 1`: it is injective, and a compact perturbation of the isomorphism `T₀`. -/
theorem isIso_cModel (hδ0 : 0 < δ) (h0 : ∀ μ ∈ specSet (asymOp J S), |μ| ≤ δ → μ = 0) (hS : IsSymm S) {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Function.Bijective ((modL b k hδ hS hs + τ • (nN h b hs lam ∘L extL b hs) : CSp hδ n J S (k + 1) →L[ℝ] P n k hδ)) := by
  have hi := modL_injective hs h hδ0 hS hl hτ
  have hb := modL_bijective (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS
  have hK : IsCompactOperator (τ • (nN h b hs lam ∘L extL b hs) : CSp hδ n J S (k + 1) →L[ℝ] P n k hδ) := ((isCompact_nN hs h lam).comp_clm (extL b hs)).smul τ
  have hF : (modL (J := J) b k hδ hS hs).IsFredholm := isFredholm_of_surjective_of_finite_ker hb.2 (by rw [LinearMap.ker_eq_bot.2 hb.1]; infer_instance)
  exact bijective_of_compact hF hb hK hi

end Finite

end SFT.Orientation

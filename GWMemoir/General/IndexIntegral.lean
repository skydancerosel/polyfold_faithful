import GWMemoir.General.IndexElementary
import GWMemoir.General.GenusForms

/-!
# The canonical bundle and the integral of `(1,1)`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
integral on the closed surface used in the index formula.

* `areaMD_eq`: the chain rule for the coordinates `ctr y`.
* `canSys X`: the canonical bundle, the bundle of the forms `a dw`; the `(0,1)`-forms with values in
  it are the `(1,1)`-forms `ρ d\bar w ∧ dw`.
* `areaCtr y`: the area form of the coordinate `ctr y`; `partForm`: the real `2`-forms given by the
  real and imaginary part of a `(1,1)`-form.
* `surfInt : (canSys X).frm → ℂ`: the integral; **`surfInt_D`**: Stokes' theorem;
  **`surfInt_pos`**: positivity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. The chain rule -/

/-- **The chain rule in a holomorphic chart.** -/
lemma areaMD_comp_chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {g : X.S → F} {z : X.S}
    (hz : z ∈ κ.source) (hg : DifferentiableAt ℝ (fun w => g (κ.symm w)) (κ z)) :
    X.areaMD g z = (fderiv ℝ (fun w => g (κ.symm w)) (κ z)).comp (X.areaMD κ z) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (fun w => g (κ.symm w)) (κ z)
      (fderiv ℝ (fun w => g (κ.symm w)) (κ z)) := hg.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) κ z (X.areaMD κ z) :=
    ((hκ.smooth z hz).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := HasMFDerivAt.comp z h1 h2
  refine (h3.congr_of_eventuallyEq ?_).mfderiv
  filter_upwards [κ.open_source.mem_nhds hz] with x hx
  exact congrArg g (κ.left_inv hx).symm

/-- The differential of the coordinate `ctr y` is `coDeriv` times that of `ctr z`. -/
lemma areaMD_eq {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {z : X.S}
    (hz : z ∈ κ.source) (v : E2) :
    X.areaMD κ z v = coDeriv κ z * X.areaMD (ctr z) z v := by
  have h1 := analyticAt_trans hκ (ctr_hol z) hz (mem_ctr z)
  have h2 := h1.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h3 := areaMD_comp_chart (ctr_hol z) (g := κ) (mem_ctr z) h2.differentiableAt
  rw [h3, h2.fderiv, coDeriv, ctr_self]
  exact mul_comm (X.areaMD (ctr z) z v) _

lemma coDeriv_self (z : X.S) : coDeriv (ctr z) z = 1 := by
  have h : (fun w => ctr z ((ctr z).symm w)) =ᶠ[𝓝 0] id := by
    filter_upwards [(ctr z).open_target.mem_nhds (zero_mem_ctr z)] with w hw
    exact (ctr z).right_inv hw
  rw [coDeriv, h.deriv_eq, deriv_id]

lemma cf_self (z : X.S) : cf z z = 1 := by rw [cf, coDeriv_self, map_one]

lemma areaMD_ctr_ne_zero (z : X.S) {v : E2} (hv : v ≠ 0) : X.areaMD (ctr z) z v ≠ 0 := by
  have h := (ctr_hol z).Dsymm_D ((ctr z).map_source (mem_ctr z)) v
  rw [(ctr z).left_inv (mem_ctr z)] at h
  intro h0
  rw [h0, map_zero] at h
  exact hv h.symm

/-! ## 2. The canonical bundle -/

/-- Near `z` the quotient of the coordinate derivatives is the derivative of the transition. -/
lemma holAtW_coDeriv_ratio {y z : X.S} (h : z ∈ (ctr y).source) :
    HolAtW (fun x => (coDeriv (ctr z) x)⁻¹ * coDeriv (ctr y) x) z := by
  have h10 := (analyticAt_trans (ctr_hol y) (ctr_hol z) h (mem_ctr z)).deriv
  have h11 : HolAtW (fun x => deriv (fun w => ctr y ((ctr z).symm w)) (ctr z x)) z := by
    refine (holAtW_iff (ctr_hol z) (mem_ctr z)).2 (h10.congr ?_)
    filter_upwards [(ctr z).open_target.mem_nhds ((ctr z).map_source (mem_ctr z))] with w hw
    rw [(ctr z).right_inv hw]
  refine h11.congr ?_
  filter_upwards [(ctr y).open_source.mem_nhds h, eventually_mem_ctr z] with x h1 h2
  have h3 := coDeriv_ne_zero (ctr_hol z) h2
  rw [coDeriv_eq (ctr_hol y) (ctr_hol z) h1 h2]
  field_simp

variable (X) in
/-- **The canonical bundle** of the forms `a dw`; the value at `z` is the coefficient of `dw`,
`w = ctr z`. -/
def canSys : FrameSystem X ℂ where
  T := ∅
  g y z := coDeriv (ctr y) z • (1 : ℂ →L[ℂ] ℂ)
  unit y := by
    filter_upwards [eventually_mem_ctr y] with z hz _
    exact isUnit_one.smul (Units.mk0 _ (coDeriv_ne_zero (ctr_hol y) hz))
  hol y := by
    filter_upwards [eventually_mem_ctr y] with z hz _
    refine ((holAtW_coDeriv_ratio hz).smul (HolAtW.const (1 : ℂ →L[ℂ] ℂ))).congr ?_
    filter_upwards [eventually_mem_ctr z] with x hx
    have h1 := coDeriv_ne_zero (ctr_hol z) hx
    have h2 : Ring.inverse (coDeriv (ctr z) x • (1 : ℂ →L[ℂ] ℂ)) =
        (coDeriv (ctr z) x)⁻¹ • (1 : ℂ →L[ℂ] ℂ) :=
      Ring.inverse_unit (⟨coDeriv (ctr z) x • (1 : ℂ →L[ℂ] ℂ), (coDeriv (ctr z) x)⁻¹ • 1,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ h1, one_mul, one_smul],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ h1, one_mul, one_smul]⟩ : (ℂ →L[ℂ] ℂ)ˣ)
    rw [h2, smul_mul_smul_comm, one_mul]

lemma canSys_g (y z : X.S) (v : ℂ) : (canSys X).g y z v = coDeriv (ctr y) z * v := rfl

lemma canSys_T : (canSys X).T = ∅ := rfl

/-- A `(1,1)`-form near `y`. -/
lemma canSys_frm_near {θ : X.S → ℂ} (h : θ ∈ (canSys X).frm) (y : X.S) :
    ∃ s : X.S → ℂ, SmoothNear s y ∧
      ∀ᶠ z in 𝓝 y, θ z = (Complex.normSq (coDeriv (ctr y) z) : ℂ) * s z := by
  obtain ⟨s, hs, h1⟩ := h.2 y
  refine ⟨s, hs, h1.mono fun z h2 => ?_⟩
  rw [h2 (Finset.notMem_empty z), canSys_g, smul_eq_mul, cf, ← mul_assoc,
    Complex.normSq_eq_conj_mul_self]

/-! ## 3. The area forms -/

/-- The area form of the coordinate `ctr y`. -/
def areaCtr (y z : X.S) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  wedge (Complex.reCLM.comp (X.areaMD (ctr y) z)) (Complex.imCLM.comp (X.areaMD (ctr y) z))

lemma areaCtr_apply (y z : X.S) (v w : E2) : areaCtr y z v w =
    (X.areaMD (ctr y) z v).re * (X.areaMD (ctr y) z w).im -
      (X.areaMD (ctr y) z w).re * (X.areaMD (ctr y) z v).im := by
  rw [areaCtr, wedge_apply]; rfl

lemma areaCtr_eq {y z : X.S} (hz : z ∈ (ctr y).source) :
    areaCtr y z = Complex.normSq (coDeriv (ctr y) z) • areaCtr z z := by
  ext v w
  rw [_root_.smul_apply, _root_.smul_apply, areaCtr_apply, areaCtr_apply, areaMD_eq (ctr_hol y) hz,
    areaMD_eq (ctr_hol y) hz, Complex.normSq_apply, smul_eq_mul]
  simp only [Complex.mul_re, Complex.mul_im]; ring

lemma areaCtr_antisymm (y z : X.S) (v w : E2) : areaCtr y z v w = -areaCtr y z w v := by
  rw [areaCtr_apply, areaCtr_apply]; ring

/-- A real function `T ∘ f` of a smooth function is smooth. -/
lemma contMDiffAt_part {f : X.S → ℂ} {y : X.S} (h : SmoothNear f y) (T : ℂ →L[ℝ] ℝ) :
    ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun x => T (f x)) z :=
  h.comp_contDiff T.contDiff

lemma smoothNear_chart {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {y : X.S}
    (hy : y ∈ κ.source) : SmoothNear κ y := (holAtW_chart hκ hy).smoothNear

lemma differential_part {f : X.S → ℂ} {z : X.S} (h : SmoothNear f z) (T : ℂ →L[ℝ] ℝ) :
    differential (fun x => T (f x)) z = T.comp (X.areaMD f z) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) f z :=
    (h.self_of_nhds).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) T (f z) T := T.hasFDerivAt.hasMFDerivAt
  exact (HasMFDerivAt.comp z h2 h1.hasMFDerivAt).mfderiv

lemma twoSmoothAt_areaCtr (y : X.S) : TwoSmoothAt (areaCtr y) y := by
  have h := smoothNear_chart (ctr_hol y) (mem_ctr y)
  have h1 := (primAt_differential (contMDiffAt_part h Complex.reCLM).self_of_nhds).smooth
  have h2 := (primAt_differential (contMDiffAt_part h Complex.imCLM).self_of_nhds).smooth
  refine (twoSmoothAt_wedge h1 h2).congr ?_
  filter_upwards [h.eventually_near] with z hz
  rw [areaCtr, differential_part hz, differential_part hz]

/-- The real `2`-form of a `(1,1)`-form, for the real linear function `T` on `ℂ`. -/
def partForm (T : ℂ →L[ℝ] ℝ) (θ : (canSys X).frm) : closedTwoForms E2 X.S :=
  twoForm (fun z => T (θ.1 z) • areaCtr z z)
    (fun x v w => by
      rw [_root_.smul_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply,
        areaCtr_antisymm, smul_neg])
    fun y => by
      obtain ⟨s, hs, h1⟩ := canSys_frm_near θ.2 y
      refine ((twoSmoothAt_areaCtr y).smul_fun (contMDiffAt_part hs T).self_of_nhds).congr ?_
      filter_upwards [h1, eventually_mem_ctr y] with z h2 h3
      rw [h2, areaCtr_eq h3, ← Complex.real_smul, map_smul, smul_eq_mul, smul_smul, mul_comm]

lemma partForm_coe (T : ℂ →L[ℝ] ℝ) (θ : (canSys X).frm) :
    (partForm T θ).1 = fun z => T (θ.1 z) • areaCtr z z := rfl

variable (X) in
/-- The integral of a part of a `(1,1)`-form. -/
def partInt (T : ℂ →L[ℝ] ℝ) : (canSys X).frm →ₗ[ℝ] ℝ where
  toFun θ := integral₂ (partForm T θ)
  map_add' θ θ' := by
    rw [← map_add]
    refine congrArg _ (Subtype.ext (funext fun z => ?_))
    change T (θ.1 z + θ'.1 z) • areaCtr z z = T (θ.1 z) • areaCtr z z + T (θ'.1 z) • areaCtr z z
    rw [map_add, add_smul]
  map_smul' c θ := by
    rw [RingHom.id_apply, ← map_smul]
    refine congrArg _ (Subtype.ext (funext fun z => ?_))
    change T ((c : ℂ) * θ.1 z) • areaCtr z z = c • T (θ.1 z) • areaCtr z z
    rw [← Complex.real_smul, map_smul, smul_eq_mul, mul_smul]

lemma partInt_comb (T T' S : ℂ →L[ℝ] ℝ) (θ θ' : (canSys X).frm)
    (h : ∀ z, S (θ'.1 z) = T (θ.1 z) + T' (θ.1 z)) : partInt X S θ' = partInt X T θ + partInt X T' θ := by
  change integral₂ _ = integral₂ _ + integral₂ _
  rw [← map_add]
  refine congrArg _ (Subtype.ext (funext fun z => ?_))
  change S (θ'.1 z) • areaCtr z z = T (θ.1 z) • areaCtr z z + T' (θ.1 z) • areaCtr z z
  rw [h, add_smul]

variable (X) in
/-- **The integral of a `(1,1)`-form over the closed surface.** -/
def surfInt : (canSys X).frm →ₗ[ℂ] ℂ where
  toFun θ := (partInt X Complex.reCLM θ : ℂ) + partInt X Complex.imCLM θ * Complex.I
  map_add' θ θ' := by rw [map_add, map_add]; push_cast; ring
  map_smul' c θ := by
    have hs : ∀ (r : ℝ) (T : ℂ →L[ℝ] ℝ), partInt X (r • T) θ = r * partInt X T θ := fun r T => by
      rw [← smul_eq_mul, ← map_smul]
      change integral₂ _ = integral₂ _
      refine congrArg _ (Subtype.ext (funext fun z => ?_))
      change (r * T (θ.1 z)) • areaCtr z z = T ((r : ℂ) * θ.1 z) • areaCtr z z
      rw [← Complex.real_smul, map_smul, smul_eq_mul]
    have h1 := partInt_comb (c.re • Complex.reCLM) ((-c.im) • Complex.imCLM) Complex.reCLM θ (c • θ)
      fun z => by
        change (c * θ.1 z).re = c.re * (θ.1 z).re + -c.im * (θ.1 z).im
        rw [Complex.mul_re]; ring
    have h2 := partInt_comb (c.re • Complex.imCLM) (c.im • Complex.reCLM) Complex.imCLM θ (c • θ)
      fun z => by
        change (c * θ.1 z).im = c.re * (θ.1 z).im + c.im * (θ.1 z).re
        rw [Complex.mul_im]
    rw [h1, h2, hs, hs, hs, hs, RingHom.id_apply, smul_eq_mul]
    apply Complex.ext
    · simp; ring
    · simp

/-! ## 4. Stokes' theorem -/

/-- The real `1`-form `Re (a dw)`. -/
def reForm (a : X.S → ℂ) (z : X.S) : E2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((a z • ContinuousLinearMap.id ℝ ℂ).comp (X.areaMD (ctr z) z))

lemma reForm_apply (a : X.S → ℂ) (z : X.S) (v : E2) :
    reForm a z v = (a z * X.areaMD (ctr z) z v).re := rfl

/-- **`d Re(a dw) = -2 Im(∂̄a) dx ∧ dy`.** -/
lemma primAt_reForm {a : X.S → ℂ} (ha : a ∈ (canSys X).sec) (x : X.S) :
    PrimAt (reForm a) (fun z => (-2 * ((canSys X).dfun a z).im) • areaCtr z z) x := by
  obtain ⟨s, hs, h1⟩ := ha.2 x
  have hκ := smoothNear_chart (ctr_hol x) (mem_ctr x)
  have h2 := (contMDiffAt_part hs Complex.reCLM).self_of_nhds
  have h3 := (contMDiffAt_part hs Complex.imCLM).self_of_nhds
  have h4 := (primAt_differential (contMDiffAt_part hκ Complex.reCLM).self_of_nhds).smul_fun h2
  have h5 := (primAt_differential (contMDiffAt_part hκ Complex.imCLM).self_of_nhds).smul_fun
    (f := fun z => (-1 : ℝ) * Complex.imCLM (s z)) (contMDiffAt_const.mul h3)
  refine (h4.add h5).congr ?_ ?_
  · filter_upwards [h1, eventually_mem_ctr x, hκ.eventually_near] with z h6 h7 h8
    ext v
    rw [reForm_apply, h6 (Finset.notMem_empty z), canSys_g, differential_part h8,
      differential_part h8]
    have h9 := areaMD_eq (ctr_hol x) h7 v
    change _ = (s z).re * (X.areaMD (ctr x) z v).re + (-1 * (s z).im) * (X.areaMD (ctr x) z v).im
    rw [h9]
    simp only [Complex.mul_re, Complex.mul_im]; ring
  · have hsd := hs.differentiableAt (ctr_hol x) (mem_ctr x)
    have h6 := areaMD_comp_chart (ctr_hol x) (mem_ctr x) hsd
    have h7 := (FrameSystem.dfun_eq hs h1).self_of_nhds (Finset.notMem_empty x)
    have h8 : differential (fun z => (-1 : ℝ) * Complex.imCLM (s z)) x =
        -(Complex.imCLM.comp (X.areaMD s x)) := by
      have e : (fun z => (-1 : ℝ) * Complex.imCLM (s z)) = fun z => (-Complex.imCLM) (s z) := by
        funext z; change -1 * (s z).im = -(s z).im; ring
      rw [e, differential_part hs]; rfl
    rw [cf_self, one_smul, canSys_g, coDeriv_self, one_mul, surfaceDbar, dbarW_eq] at h7
    rw [h7, differential_part hs, h8, differential_part hκ, differential_part hκ]
    set S := fderiv ℝ (fun w => s ((ctr x).symm w)) (ctr x x)
    have hS : ∀ u : ℂ, S u = u.re • S 1 + u.im • S Complex.I := fun u => by
      conv_lhs => rw [← Complex.re_add_im u]
      rw [map_add]
      congr 1
      · have : ((u.re : ℝ) : ℂ) = u.re • (1 : ℂ) := by simp
        rw [this, map_smul]
      · have : ((u.im : ℝ) : ℂ) * Complex.I = u.im • Complex.I := by simp
        rw [this, map_smul]
    ext v w
    rw [_root_.smul_apply, _root_.smul_apply, areaCtr_apply]
    have e1 : ∀ (A B C D : E2 →L[ℝ] ℝ), (wedge A C + Complex.reCLM (s x) •
        (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ) + (wedge B D + (-1 * Complex.imCLM (s x)) •
          (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ))) v w = A v * C w - A w * C v + (B v * D w - B w * D v) := by
      intro A B C D
      rw [smul_zero, smul_zero, add_zero, add_zero, _root_.add_apply, _root_.add_apply, wedge_apply,
        wedge_apply]
    refine Eq.trans ?_ (e1 _ _ _ _).symm
    change _ = (X.areaMD s x v).re * (X.areaMD (ctr x) x w).re -
      (X.areaMD s x w).re * (X.areaMD (ctr x) x v).re +
        (-(X.areaMD s x v).im * (X.areaMD (ctr x) x w).im -
          -(X.areaMD s x w).im * (X.areaMD (ctr x) x v).im)
    rw [h6]
    change _ = (S (X.areaMD (ctr x) x v)).re * _ - (S (X.areaMD (ctr x) x w)).re * _ +
      (-(S (X.areaMD (ctr x) x v)).im * _ - -(S (X.areaMD (ctr x) x w)).im * _)
    rw [hS (X.areaMD (ctr x) x v), hS (X.areaMD (ctr x) x w)]
    simp only [smul_eq_mul, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring

/-- **Stokes' theorem**: the integral of `∂̄(a dw)` is zero. -/
theorem surfInt_D (a : (canSys X).sec) : surfInt X ((canSys X).D a) = 0 := by
  have him : ∀ a : (canSys X).sec, partInt X Complex.imCLM ((canSys X).D a) = 0 := by
    intro a
    have h1 : IsPrimitive (reForm a.1) (((-2 : ℝ) • partForm Complex.imCLM ((canSys X).D a)).1) := by
      rw [isPrimitive_iff]
      intro x
      refine (primAt_reForm a.2 x).congr (EventuallyEq.refl _ _) ?_
      change (-2 : ℝ) • (((canSys X).dfun a.1 x).im • areaCtr x x) = _
      rw [smul_smul]
    have h2 := integral₂_eq_zero h1
    rw [map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  have hre : partInt X Complex.reCLM ((canSys X).D a) = 0 := by
    have h1 := him (Complex.I • a)
    rw [map_smul] at h1
    rw [← h1]
    change integral₂ _ = integral₂ _
    refine congrArg _ (Subtype.ext (funext fun z => ?_))
    change (((canSys X).dfun a.1 z).re) • areaCtr z z =
      (Complex.I * (canSys X).dfun a.1 z).im • areaCtr z z
    rw [Complex.I_mul_im]
  change ((partInt X Complex.reCLM _ : ℝ) : ℂ) + (partInt X Complex.imCLM _ : ℝ) * Complex.I = 0
  rw [him, hre]; simp

/-- **Positivity**: a `(1,1)`-form with values `≥ 0` which is not zero has a positive integral. -/
theorem surfInt_pos (θ : (canSys X).frm) (h : ∀ z, 0 ≤ (θ.1 z).re) {z₀ : X.S}
    (h0 : 0 < (θ.1 z₀).re) : 0 < (surfInt X θ).re := by
  have e : (surfInt X θ).re = integral₂ (partForm Complex.reCLM θ) := by
    change ((partInt X Complex.reCLM θ : ℂ) + partInt X Complex.imCLM θ * Complex.I).re = _
    simp; rfl
  have h1 : ∀ z v, (partForm Complex.reCLM θ).1 z v (X.j.J z v) =
      (θ.1 z).re * Complex.normSq (X.areaMD (ctr z) z v) := fun z v => by
    change (θ.1 z).re * areaCtr z z v (X.j.J z v) = _
    rw [areaCtr_apply, (ctr_hol z).holo z (mem_ctr z) v, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  rw [e]
  refine integral₂_pos _ (fun z v => ?_) (z₀ := z₀) fun v hv => ?_
  · rw [h1]; exact mul_nonneg (h z) (Complex.normSq_nonneg _)
  · rw [h1]; exact mul_pos h0 (Complex.normSq_pos.2 (areaMD_ctr_ne_zero z₀ hv))

end GWMemoir.General

import GWMemoir.G1ZA5
import GWMemoir.G1YE1
import GWMemoir.G1YB2

/-!
# The fibre of the forms over the torus chart, and the factor of the pull-back

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the fibre of `W` and its
morphisms `ξ' ↦ ξ' ∘ Tφ`, pp. 6–8) and §3.1, for tori `T_τ = ℂ/(iℤ + τℤ)`; read through the 2021
book, Definitions 2.6.1 and 17.7.1.

`X` is the fibre of the forms of `GWMemoir.G1ZA2` (levels `H^{2+m,δ_m}`), `X_c = Π_c(X)`, and
`x ↦ H(x) = ⊕̂_c f(x)` its reading on `S¹ × S¹` (`g1za_H`).

* `g2d_mul J₀ z = Re z + Im z J₀`: the complex numbers acting on `E`.
* `g2d_H_lvl`: `H(x) ∈ H^{2+m}(S¹ × S¹)` for `x` of level `m`; **`g2d_H_exists`**: every map in
  `H^{2+m}(S¹ × S¹)` is `H(x)` for a vector of `X_c` of level `m`; `g2d_H_ext`: only one.
* **`g2d_op`**: for a linear map `M` of `E` and a smooth local diffeomorphism `Φ` of `S¹ × S¹`, the
  sc-operator `X → X` with values in `X_c` and **`H_c(op x) = M ∘ H_a(x) ∘ Φ`** (`g2d_op_H`);
  `g2d_op_eq`: it is determined by this equation.
* `g2d_ofVal`, `g2d_ofVal_anti`, `g2d_eq_ofVal`: the `(0,1)`-forms on `T_τ` are their values on
  `∂_s`.  **`g2d_pull_e0`**, **`g2d_pull_ofVal`**: for `A τ = τ'` the isomorphism `T_τ → T_{τ'}`
  is `ζ ↦ c ζ` on the lifts, `c = c(A, τ)`, and **the pull-back of the form with value `w` on
  `∂_s` is the form with value `c̄ · (w ∘ A)`**.  So the push-forward has value
  `c̄⁻¹ · (w ∘ A⁻¹)`; for `A = -1` the factor is `-1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. The complex numbers acting on `E` -/

section Mul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **`z ↦ Re z + Im z J₀`**, the complex number `z` acting on `(E, J₀)`. -/
def g2d_mul (J₀ : E →L[ℝ] E) (z : ℂ) : E →L[ℝ] E :=
  z.re • ContinuousLinearMap.id ℝ E + z.im • J₀

lemma g2d_mul_apply (J₀ : E →L[ℝ] E) (z : ℂ) (e : E) :
    g2d_mul J₀ z e = z.re • e + z.im • J₀ e := by simp [g2d_mul]

@[simp] lemma g2d_mul_one (J₀ : E →L[ℝ] E) (e : E) : g2d_mul J₀ 1 e = e := by
  simp [g2d_mul_apply]

@[simp] lemma g2d_mul_neg_one (J₀ : E →L[ℝ] E) (e : E) : g2d_mul J₀ (-1) e = -e := by
  simp [g2d_mul_apply]

variable {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

include hsq in
lemma g2d_sq (e : E) : J₀ (J₀ e) = -e := by
  have := congrArg (fun L : E →L[ℝ] E => L e) hsq
  simpa using this

include hsq in
/-- **`(z w) e = z (w e)`.** -/
theorem g2d_mul_mul (z w : ℂ) (e : E) :
    g2d_mul J₀ (z * w) e = g2d_mul J₀ z (g2d_mul J₀ w e) := by
  simp only [g2d_mul_apply, Complex.mul_re, Complex.mul_im, map_add, map_smul, g2d_sq hsq]
  module

include hsq in
lemma g2d_mul_inv {z : ℂ} (hz : z ≠ 0) (e : E) : g2d_mul J₀ z⁻¹ (g2d_mul J₀ z e) = e := by
  rw [← g2d_mul_mul hsq, inv_mul_cancel₀ hz, g2d_mul_one]

include hsq in
lemma g2d_mul_inv' {z : ℂ} (hz : z ≠ 0) (e : E) : g2d_mul J₀ z (g2d_mul J₀ z⁻¹ e) = e := by
  rw [← g2d_mul_mul hsq, mul_inv_cancel₀ hz, g2d_mul_one]

/-- `z ↦ z ·` is linear in `z`. -/
lemma g2d_mul_eq (J₀ : E →L[ℝ] E) (z : ℂ) :
    g2d_mul J₀ z = z.re • g2d_mul J₀ 1 + z.im • g2d_mul J₀ Complex.I := by
  ext e; simp [g2d_mul_apply]

end Mul

/-! ## 2. The reading on `S¹ × S¹` and the operators `x ↦ M ∘ H(x) ∘ Φ` -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
  {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 2)

local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "HH" => g1za_H J F hS hF β ha0 ha

/-- The core `X_c` is a linear subspace. -/
lemma g2d_core_add {a : ℂ} {x y : (XX) 0} (hx : G1zaCore J F hS hF β a x)
    (hy : G1zaCore J F hS hF β a y) : G1zaCore J F hS hF β a (x + y) := by
  have h := (gwIsoFHG_dom (E := E) β a 2).add_mem (g1za_core_dom J F hS hF hx)
    (g1za_core_dom J F hS hF hy)
  have e : g1za_f J F hS hF (x + y) = g1za_f J F hS hF x + g1za_f J F hS hF y :=
    (g1za_fL J F hS hF).map_add x y
  rw [← e] at h
  exact h.2.2.2

lemma g2d_core_smul {a : ℂ} (r : ℝ) {x : (XX) 0} (hx : G1zaCore J F hS hF β a x) :
    G1zaCore J F hS hF β a (r • x) := by
  have h := (gwIsoFHG_dom (E := E) β a 2).smul_mem r (g1za_core_dom J F hS hF hx)
  have e : g1za_f J F hS hF (r • x) = r • g1za_f J F hS hF x :=
    (g1za_fL J F hS hF).map_smul r x
  rw [← e] at h
  exact h.2.2.2

lemma g2d_H_add (x y : (XX) 0) : HH (x + y) = HH x + HH y := by
  funext t
  obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P a) t
  exact congrFun ((g1za_L J F hS hF β ha0 ha).map_add x y) ζ

lemma g2d_H_smul (r : ℝ) (x : (XX) 0) : HH (r • x) = r • HH x := by
  funext t
  obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P a) t
  exact congrFun ((g1za_L J F hS hF β ha0 ha).map_smul r x) ζ

include hβ in
/-- `x ↦ H(x)(t)` is continuous. -/
lemma g2d_H_cont (t : G1yaT) : Continuous fun x : (XX) 0 => HH x t := by
  obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P a) t
  exact (g1za_per_lift J F hS hF hβ ha0 ha).cont ζ

include hβ in
/-- **`H(x) ∈ H^{2+m}(S¹ × S¹)` for `x` of level `m`.** -/
theorem g2d_H_lvl (m : ℕ) (x : (XX) m) : HH ((XX).toBase m x) ∈ g1ya_Hk E (2 + m) :=
  (g1ya_Hk_iff_pi (gwIsoT_P a) _).2 fun ζ => (g1za_per_lift J F hS hF hβ ha0 ha).lvl m x ζ

include hβ in
lemma g2d_H_mem (x : (XX) 0) : HH x ∈ g1ya_Hk E 2 := g2d_H_lvl J F hS hF hβ ha0 ha 0 x

include hβ in
/-- **A vector of the hat core is determined by `H(x)`.** -/
theorem g2d_H_ext {x y : (XX) 0} (hx : G1zaCore J F hS hF β a x) (hy : G1zaCore J F hS hF β a y)
    (h : HH x = HH y) : x = y :=
  g1za_core_ext J F hS hF hβ ha0 ha hx hy (funext fun ζ => congrFun h (gwIsoT_pi (gwIsoT_P a) ζ))

/-- The lift of `M ∘ H(x) ∘ Φ`. -/
def g2d_G (c : ℂ) (Φ : G1yaT → G1yaT) (M : E →L[ℝ] E) : (XX) 0 →ₗ[ℝ] (ℂ → E) where
  toFun x ζ := M (HH x (Φ (g1ya_pi (g1ya_shape c) ζ)))
  map_add' x y := by
    funext ζ
    rw [g2d_H_add]
    exact map_add M _ _
  map_smul' r x := by
    funext ζ
    rw [g2d_H_smul]
    exact map_smul M _ _

variable {Φ : G1yaT → G1yaT} (hΦ : G1yaLoc Φ) (M : E →L[ℝ] E)

include hβ hΦ in
lemma g2d_G_per : G1zaPer (g2d_G J F hS hF (β := β) ha0 ha c Φ M
    (δ := δ) (h0 := h0) (hmono := hmono)) where
  per x ζ n := by
    have e : g1ya_pi (g1ya_shape c) (ζ + n * Complex.I) = g1ya_pi (g1ya_shape c) ζ := by
      change gwIsoT_pi (gwIsoT_P c) _ = gwIsoT_pi (gwIsoT_P c) _
      rw [map_add, gwIsoIS_pi_intI, add_zero]
    change M (HH x (Φ (g1ya_pi (g1ya_shape c) (ζ + n * Complex.I)))) = _
    rw [e]
    rfl
  lvl m x ζ := gwIsoIR_sobInvAt_clm ((g1ya_Hk_iff_pi (gwIsoT_P c) _).1
    (g1ya_Hk_comp hΦ (g2d_H_lvl J F hS hF hβ ha0 ha m x)) ζ) M
  cont ζ := M.continuous.comp (g2d_H_cont J F hS hF hβ ha0 ha _)

/-- **The sc-operator `X → X` with `H_c(op x) = M ∘ H_a(x) ∘ Φ`** and values in the hat core
over `c`. -/
def g2d_op : ScOperator XX XX :=
  g1za_Out J F hS hF (g2d_G_per J F hS hF hβ ha0 ha (c := c) hΦ M)
    (g1za_m_contDiff hβ (glLength c))
    (fun _ hx => gwIsoQR_m_zero hβ (g1za_len_nonneg hc0 hc) hx)

local notation "OP" => g2d_op J F hS hF hβ ha0 ha hc0 hc hΦ M

lemma g2d_op_aux (x : (XX) 0) :
    G1zaCore J F hS hF β c ((OP : ScOperator XX XX) 0 x) ∧
      g1za_L J F hS hF β hc0 hc ((OP : ScOperator XX XX) 0 x) =
        fun ζ => M (HH x (Φ (g1ya_pi (g1ya_shape c) ζ))) :=
  g1za_spl_lift J F hS hF hβ hc0 hc
    (fun ζ d hd => by
      change M (HH x (Φ (gwIsoT_pi (gwIsoT_P c) (ζ + d)))) = _
      rw [map_add, hd, add_zero]
      rfl)
    (g1za_Out_f J F hS hF (g2d_G_per J F hS hF hβ ha0 ha (c := c) hΦ M) _ _ x)

/-- `op x` lies in the hat core over `c`. -/
theorem g2d_op_core (x : (XX) 0) : G1zaCore J F hS hF β c ((OP : ScOperator XX XX) 0 x) :=
  (g2d_op_aux J F hS hF hβ ha0 ha hc0 hc hΦ M x).1

/-- **`H_c(op x) = M ∘ H_a(x) ∘ Φ`.** -/
theorem g2d_op_H (x : (XX) 0) (t : G1yaT) :
    g1za_H J F hS hF β hc0 hc ((OP : ScOperator XX XX) 0 x) t = M (HH x (Φ t)) := by
  obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P c) t
  exact congrFun (g2d_op_aux J F hS hF hβ ha0 ha hc0 hc hΦ M x).2 ζ

/-- `op x = y` for `y` in the hat core with the right reading. -/
theorem g2d_op_eq {x y : (XX) 0} (hy : G1zaCore J F hS hF β c y)
    (h : ∀ t, g1za_H J F hS hF β hc0 hc y t = M (HH x (Φ t))) :
    (OP : ScOperator XX XX) 0 x = y :=
  g2d_H_ext J F hS hF hβ hc0 hc (g2d_op_core J F hS hF hβ ha0 ha hc0 hc hΦ M x) hy
    (funext fun t => (g2d_op_H J F hS hF hβ ha0 ha hc0 hc hΦ M x t).trans (h t).symm)

include hβ in
/-- **Every map in `H^{2+m}(S¹ × S¹)` is `H(x)` for a vector `x` of level `m` in the hat core.** -/
theorem g2d_H_exists {m : ℕ} {f : G1yaT → E} (hf : f ∈ g1ya_Hk E (2 + m)) :
    ∃ x : (XX) m, G1zaCore J F hS hF β a ((XX).toBase m x) ∧ HH ((XX).toBase m x) = f := by
  -- the reading `m_a(Re ζ) f(π_a ζ)`
  set K : ℂ → E := fun ζ => f (g1ya_pi (g1ya_shape a) ζ) with hK
  have hper : ∀ ζ d, gwIsoT_pi (gwIsoT_P a) d = 0 → K (ζ + d) = K ζ := fun ζ d hd => by
    change f (gwIsoT_pi (gwIsoT_P a) (ζ + d)) = _
    rw [map_add, hd, add_zero]
    rfl
  obtain ⟨R, hR⟩ : ∃ R, ∀ x, R ≤ |x| → gwIsoIS_m β (glLength a) x = 0 :=
    ⟨_, fun _ hx => gwIsoQR_m_zero hβ (g1za_len_nonneg ha0 ha) hx⟩
  have hreg : ∀ ζ, SobInvAt sobInv_Lℂ (2 + m) K ζ := (g1ya_Hk_iff_pi (gwIsoT_P a) f).1 hf
  have hmem : g1za_spl (g1za_cut (fun x => gwIsoIS_m β (glLength a) x) K) ∈ g1za_cdom R (2 + m) :=
    g1za_spl_mem (fun ζ n => g1za_cut_per (fun ζ n => hper ζ _ (gwIsoIS_pi_intI n)) ζ n)
      (fun ζ => (hreg ζ).smul (h := fun ζ : ℂ => gwIsoIS_m β (glLength a) ζ.re)
        (Eventually.of_forall fun _ =>
          ((g1za_m_contDiff hβ (glLength a)).comp Complex.reCLM.contDiff).contDiffAt))
      fun ζ hζ => by
        change gwIsoIS_m β (glLength a) ζ.re • K ζ = 0
        rw [hR _ hζ, zero_smul]
  obtain ⟨x, hx⟩ := g1za_f_exists J F hS hF (δ := δ) (h0 := h0) (hmono := hmono) hmem
  obtain ⟨h1, h2⟩ := g1za_spl_lift J F hS hF hβ ha0 ha hper hx
  refine ⟨x, h1, funext fun t => ?_⟩
  obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P a) t
  exact congrFun h2 ζ

end Op

/-! ## 3. The `(0,1)`-forms on `T_τ` and their pull-backs -/

section Forms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J₀ : E →L[ℝ] E)

/-- **The form with value `w` on `∂_s`** on a surface: `v ↦ v̄ w = v₀ w - v₁ J₀ w`. -/
def g2d_ofVal {m : ℕ} (X : NodalSurface m) (w : X.S → E) : Form E X := fun y =>
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (w y) +
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (-(J₀ (w y)))

variable {J₀}

lemma g2d_ofVal_apply {m : ℕ} (X : NodalSurface m) (w : X.S → E) (y : X.S) (v : E2) :
    g2d_ofVal J₀ X w y v = g2d_mul J₀ (conj (gwIsoT_E.symm v)) (w y) := by
  have e0 : (gwIsoT_E.symm v).re = v 0 := by
    obtain ⟨z, rfl⟩ := gwIsoT_E.surjective v
    simp [gwIsoT_E, Complex.orthonormalBasisOneI_repr_apply]
  have e1 : (gwIsoT_E.symm v).im = v 1 := by
    obtain ⟨z, rfl⟩ := gwIsoT_E.surjective v
    simp [gwIsoT_E, Complex.orthonormalBasisOneI_repr_apply]
  simp [g2d_ofVal, g2d_mul_apply, e0, e1]

lemma g2d_symm_e0 : gwIsoT_E.symm gwIsoFHS_e0 = 1 := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i; fin_cases i <;> simp [gwIsoT_E, gwIsoFHS_e0]

lemma g2d_ofVal_e0 {m : ℕ} (X : NodalSurface m) (w : X.S → E) (y : X.S) :
    g2d_ofVal J₀ X w y gwIsoFHS_e0 = w y := by
  rw [g2d_ofVal_apply, g2d_symm_e0, map_one, g2d_mul_one]

/-- The form is determined by its value on `∂_s`. -/
lemma g2d_ofVal_injective {m : ℕ} (X : NodalSurface m) :
    Injective (g2d_ofVal (E := E) J₀ X) := fun w w' h => funext fun y => by
  rw [← g2d_ofVal_e0 (J₀ := J₀) X w y, h, g2d_ofVal_e0]

variable (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

include hsq in
/-- **`v ↦ v̄ w` is anti-linear**, on a surface with the constant structure `i` in the frame
`∂_s, ∂_t`, for a target structure which is `J₀` at the point. -/
theorem g2d_ofVal_anti {m : ℕ} {X : NodalSurface m} (hj : ∀ x, X.j.J x = gwIsoT_Jc)
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    (J : AlmostComplexStructure E Q) {q : Q} (hq : J.J q = J₀) (w : X.S → E) (y : X.S) :
    g2d_ofVal J₀ X w y ∈ X.antiLinearForms J q y := by
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  rw [hq, hj, g2d_ofVal_apply, g2d_ofVal_apply, gwIsoT_Jc_apply,
    LinearIsometryEquiv.symm_apply_apply, map_mul, g2d_mul_mul hsq]
  simp only [g2d_mul_apply, map_add, map_smul, Complex.conj_I, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, g2d_sq hsq]
  module

include hsq in
/-- **Every anti-linear form is given by its value on `∂_s`.** -/
theorem g2d_eq_ofVal {m : ℕ} {X : NodalSurface m} (hj : ∀ x, X.j.J x = gwIsoT_Jc)
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    (J : AlmostComplexStructure E Q) {u : X.S → Q} (hu : ∀ y, J.J (u y) = J₀) {ξ : Form E X}
    (hξ : ∀ y, ξ y ∈ X.antiLinearForms J (u y) y) :
    ξ = g2d_ofVal J₀ X fun y => ξ y gwIsoFHS_e0 := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  have h := (NodalSurface.mem_antiLinearForms J X).1 (hξ y) gwIsoFHS_e0
  rw [hu, hj] at h
  have hv : v = (v 0) • gwIsoFHS_e0 + (v 1) • gwIsoT_Jc gwIsoFHS_e0 := by
    rw [gwIsoT_Jc_apply, g2d_symm_e0]
    ext i; fin_cases i <;> simp [gwIsoT_E, gwIsoFHS_e0]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, show ξ y (gwIsoT_Jc gwIsoFHS_e0) = -(J₀ (ξ y gwIsoFHS_e0)) by
    rw [h, neg_neg]]
  simp [g2d_ofVal]

include hsq in
/-- **The pull-back along an isomorphism whose derivative is the multiplication by `c`**:
`(f^* ξ')(∂_s) = c̄ · ξ'(∂_s) ∘ f`. -/
theorem g2d_pull_of {m : ℕ} {X X' : NodalSurface m} (f : X.Iso X') {c : ℂ}
    (hc : ∀ x, f.T x = gwIsoT_mulL c) (w : X'.S → E) :
    f.pullbackForm (g2d_ofVal J₀ X' w) =
      g2d_ofVal J₀ X fun x => g2d_mul J₀ (conj c) (w (f.φ x)) := by
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  change g2d_ofVal J₀ X' w (f.φ x) (f.T x v) = _
  rw [hc, g2d_ofVal_apply, g2d_ofVal_apply, gwIsoT_mulL_apply,
    LinearIsometryEquiv.symm_apply_apply, map_mul, mul_comm, g2d_mul_mul hsq]

/-- The derivative of `A : T_τ → T_{τ'}` is the multiplication by `c(A, τ)`. -/
lemma g2d_iso_T (A : SL2) {τ τ' : G1ybSh} (h : A • τ = τ') (x : G1ybTor τ) :
    (g1yb_iso A h).T x = gwIsoT_mulL (g1yb_c A τ) := g1yb_diffeo_mfderiv A h x

include hsq in
/-- **The pull-back of a form along `A : T_τ → T_{τ'}`, `τ' = A τ`**: the form with value `w` on
`∂_s` goes to the form with value `c̄ · (w ∘ A)`, `c = c(A, τ)`. -/
theorem g2d_pull_ofVal (A : SL2) {τ τ' : G1ybSh} (h : A • τ = τ') (w : G1ybTor τ' → E) :
    (g1yb_iso A h).pullbackForm (g2d_ofVal J₀ (g1yb_surf τ') w) =
      g2d_ofVal J₀ (g1yb_surf τ) fun x => g2d_mul J₀ (conj (g1yb_c A τ)) (w (g1yb_sl A x)) :=
  g2d_pull_of hsq (g1yb_iso A h) (g2d_iso_T A h) w

/-- **On `∂_s`**: `(A^* ξ')(∂_s) = c̄ · ξ'(∂_s) ∘ A` for every anti-linear `ξ'`; stated for a
form given by its value. -/
theorem g2d_pull_e0 (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (A : SL2) {τ τ' : G1ybSh}
    (h : A • τ = τ') (w : G1ybTor τ' → E) (x : G1ybTor τ) :
    (g1yb_iso A h).pullbackForm (g2d_ofVal J₀ (g1yb_surf τ') w) x gwIsoFHS_e0 =
      g2d_mul J₀ (conj (g1yb_c A τ)) (w (g1yb_sl A x)) := by
  rw [g2d_pull_ofVal hsq]
  exact g2d_ofVal_e0 (g1yb_surf τ) _ x

/-- **For `A = -1` the factor is `-1`**: `(ξ' ↦ -(w ∘ (-1)))`. -/
theorem g2d_pull_neg_one (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (τ : G1ybSh)
    (w : G1ybTor τ → E) (x : G1ybTor τ) :
    (g1yb_iso (-1) (g1yb_neg_one_smul τ)).pullbackForm (g2d_ofVal J₀ (g1yb_surf τ) w) x
      gwIsoFHS_e0 = -(w (g1yb_sl (-1) x)) := by
  rw [g2d_pull_e0 hsq, g1yb_c_neg_one]
  simp

end Forms

/-! ## 4. The normalization `ν(τ) = τ + τ̄₀` -/

section Nu

/-- **`ν(τ) = τ + τ̄₀`.** -/
def g2d_nu (τ₀ τ : G1ybSh) : ℂ := τ.1 + conj τ₀.1

lemma g2d_nu_ne (τ₀ τ : G1ybSh) : g2d_nu τ₀ τ ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp only [g2d_nu, Complex.add_re, Complex.conj_re, Complex.zero_re] at this
  linarith [τ.2, τ₀.2]

/-- **`ν_{Aτ₀}(Aτ) = c(A, τ) · c̄(A, τ₀) · ν_{τ₀}(τ)`.** -/
theorem g2d_nu_smul (A : SL2) (τ₀ τ : G1ybSh) :
    g2d_nu (A • τ₀) (A • τ) = g1yb_c A τ * conj (g1yb_c A τ₀) * g2d_nu τ₀ τ := by
  have h := g1yb_den_ne A τ
  have h0 := g1yb_den_ne A τ₀
  have h0' : conj (g1yb_den A τ₀.1) ≠ 0 := (map_ne_zero _).2 h0
  have hd := g1yb_detC A
  rw [g2d_nu, g2d_nu, g1yb_act_val, g1yb_act_val, g1yb_c, g1yb_c, g1yb_actC, g1yb_actC, map_div₀,
    map_inv₀]
  field_simp
  simp only [g1yb_den, map_add, map_mul, map_sub, Complex.conj_I, map_intCast]
  linear_combination (τ.1 + conj τ₀.1) * hd +
    ((A.1 1 0 : ℂ) * (A.1 0 1 : ℂ) * (τ.1 + conj τ₀.1)) * Complex.I_sq

/-- For `A τ₀ = τ₀` the multiplier `c(A, τ₀)` has absolute value `1`. -/
lemma g2d_c_norm {A : SL2} {τ₀ : G1ybSh} (h : A • τ₀ = τ₀) :
    g1yb_c A τ₀ * conj (g1yb_c A τ₀) = 1 := by
  have h1 := g2d_nu_smul A τ₀ τ₀
  rw [h] at h1
  exact (mul_right_cancel₀ (g2d_nu_ne τ₀ τ₀) ((one_mul _).trans h1)).symm

/-- **The factor in the normalized coefficient is constant**: for `A τ₀ = τ₀`,
`ν̄(Aτ) · c̄(A,τ)⁻¹ = c(A, τ₀) · ν̄(τ)`. -/
theorem g2d_nu_factor {A : SL2} {τ₀ : G1ybSh} (h : A • τ₀ = τ₀) (τ : G1ybSh) :
    conj (g2d_nu τ₀ (A • τ)) = conj (g1yb_c A τ) * (g1yb_c A τ₀ * conj (g2d_nu τ₀ τ)) := by
  have h1 := g2d_nu_smul A τ₀ τ
  rw [h] at h1
  rw [h1, map_mul, map_mul, Complex.conj_conj, mul_assoc]

end Nu

end GWMemoir

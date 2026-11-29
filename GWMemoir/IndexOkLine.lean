import GWMemoir.IndexOkProj

/-!
# The line bundles `O(k)` over the sphere: the model in the plane

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101).
Complex analysis in one chart for the line bundles of `GWMemoir.IndexOkSphere`.

On `ℂ²` (`C2`) and for `k : ℕ`:

* `prj e`: the orthogonal projection onto the complex line `ℂ e`, `prj e x = ⟪e, x⟫ e / ‖e‖²`;
  `prj (c e) = prj e` for `c ≠ 0` (`prj_smul_left`);
* `eP k z = (1, zᵏ)` and `eM k w = (wᵏ, 1)`: the two holomorphic frames of the line
  `ℓ_k = ℂ (1, zᵏ)`, with `eM k z⁻¹ = z⁻ᵏ eP k z` (`eM_inv`): the transition function of `ℓ_k` is
  `z ↦ z⁻ᵏ`, so `ℓ_k` is the line bundle `O(−k)`;
* `piP k z x = x₁ − zᵏ x₀`, the quotient map `ℂ² → ℂ²/ℓ_k` in the frame at `0`; its kernel is
  `ℓ_k`, and it is injective on `ℓ_k^⊥` (`eq_of_prj_piP`).  In the frame at `∞` the quotient map
  is `x ↦ wᵏ x₁ − x₀` and `piP k z x = zᵏ (z⁻ᵏ x₁ − x₀)` (`piP_clutch`): the transition function
  of `ℂ²/ℓ_k ≅ ℓ_k^⊥` is `zᵏ`, so this is `O(k)`;
* **`prj_holo`**: for a holomorphic nowhere vanishing `e`, the anti-linear part of
  `d(prj e)` takes values in `ℂ e` (the projection onto a holomorphic line is holomorphic);
* **`quot_holo`**: for holomorphic `g`, the anti-linear part of `d((1 − prj e) g)` takes values in
  `ℂ e`;
* **`liouville_poly`**: an entire function with `|h(z)| ≤ M (1 + |z|ᵏ)` is a polynomial of degree
  at most `k` (`hp c`).
-/

set_option linter.unusedSectionVars false

open scoped ComplexConjugate Topology ContDiff
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. `ℂ²` -/

/-- `ℂ²`, a complex inner-product space, as a real inner-product space. -/
abbrev C2 := EuclideanSpace ℂ (Fin 2)

/-- The vector `(a, b) ∈ ℂ²`. -/
def vec2 (a b : ℂ) : C2 := WithLp.toLp 2 ![a, b]

@[simp] lemma vec2_apply_zero (a b : ℂ) : vec2 a b 0 = a := rfl
@[simp] lemma vec2_apply_one (a b : ℂ) : vec2 a b 1 = b := rfl

lemma C2_ext {x y : C2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma inner_C2 (x y : C2) : inner ℂ x y = conj (x 0) * y 0 + conj (x 1) * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma vec2_eq (a b : ℂ) :
    vec2 a b = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 :=
  C2_ext (by simp) (by simp)

lemma contDiff_vec2 {a b : ℂ → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun z => vec2 (a z) (b z) := by
  simp_rw [vec2_eq]
  exact (ha.smul contDiff_const).add (hb.smul contDiff_const)

lemma differentiable_vec2 {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) :
    Differentiable ℂ fun z => vec2 (a z) (b z) := by
  simp_rw [vec2_eq]
  exact (ha.smul_const _).add (hb.smul_const _)

/-! ## 2. Orthogonal projection onto a complex line -/

/-- **The orthogonal projection onto `ℂ e`**: `prj e x = ⟪e, x⟫ e / ‖e‖²`. -/
def prj (e : C2) : C2 →L[ℝ] C2 :=
  ((((‖e‖ ^ 2 : ℝ) : ℂ))⁻¹ • (innerSL ℂ e).smulRight e).restrictScalars ℝ

lemma prj_apply (e x : C2) : prj e x = ((((‖e‖ ^ 2 : ℝ) : ℂ))⁻¹ * inner ℂ e x) • e := by
  simp [prj, smul_smul]

lemma inner_self_C2 (e : C2) : inner ℂ e e = (((‖e‖ ^ 2 : ℝ)) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

lemma norm_sq_ne_zero {e : C2} (he : e ≠ 0) : (((‖e‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := by
  have : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  exact_mod_cast pow_ne_zero 2 this

lemma prj_smul_self {e : C2} (he : e ≠ 0) (a : ℂ) : prj e (a • e) = a • e := by
  rw [prj_apply, inner_smul_right, inner_self_C2]
  congr 1
  have := norm_sq_ne_zero he
  field_simp

lemma prj_self {e : C2} (he : e ≠ 0) : prj e e = e := by
  simpa using prj_smul_self he 1

lemma prj_smul (e : C2) (a : ℂ) (x : C2) : prj e (a • x) = a • prj e x := by
  rw [prj_apply, prj_apply, inner_smul_right, smul_smul]
  ring_nf

lemma prj_idem {e : C2} (he : e ≠ 0) (x : C2) : prj e (prj e x) = prj e x := by
  rw [prj_apply e x, prj_smul_self he]

lemma prj_smul_left (e : C2) {c : ℂ} (hc : c ≠ 0) : prj (c • e) = prj e := by
  ext1 x
  rw [prj_apply, prj_apply, inner_smul_left, norm_smul, smul_smul]
  congr 1
  have h1 : conj c * c = (((‖c‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  by_cases he : e = 0
  · subst he; simp
  have h2 := norm_sq_ne_zero he
  have h3 : (((‖c‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    have : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    exact_mod_cast pow_ne_zero 2 this
  rw [mul_pow]
  push_cast
  push_cast at h1 h2 h3
  calc _ = ((‖c‖ : ℂ) ^ 2 * (‖e‖ : ℂ) ^ 2)⁻¹ * inner ℂ e x * (conj c * c) := by ring
    _ = _ := by
      have h4 : ((‖c‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
      have h5 : ((‖e‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 he
      rw [h1]; field_simp

lemma prj_sub_smul_self {e : C2} (he : e ≠ 0) (a : ℂ) : a • e - prj e (a • e) = 0 := by
  rw [prj_smul_self he, sub_self]

lemma prj_eq_smul (e x : C2) : ∃ a : ℂ, prj e x = a • e := ⟨_, prj_apply e x⟩

/-! ## 3. The frames `eP`, `eM` and the quotient map `piP` -/

variable (k : ℕ)

/-- The holomorphic frame `(1, zᵏ)` of `ℓ_k` at `0`. -/
def eP (z : ℂ) : C2 := vec2 1 (z ^ k)

/-- The holomorphic frame `(wᵏ, 1)` of `ℓ_k` at `∞`. -/
def eM (w : ℂ) : C2 := vec2 (w ^ k) 1

lemma eP_ne_zero (z : ℂ) : eP k z ≠ 0 := fun h => by
  have := congrArg (fun x : C2 => x 0) h
  simp [eP] at this

lemma eM_ne_zero (w : ℂ) : eM k w ≠ 0 := fun h => by
  have := congrArg (fun x : C2 => x 1) h
  simp [eM] at this

/-- **The transition function of `ℓ_k`**: `eM k z⁻¹ = z⁻ᵏ eP k z`. -/
lemma eM_inv {z : ℂ} (hz : z ≠ 0) : eM k z⁻¹ = (z⁻¹) ^ k • eP k z := by
  refine C2_ext (by simp [eM, eP]) ?_
  simp only [eM, eP, vec2_apply_one, PiLp.smul_apply, smul_eq_mul]
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero k hz)]

lemma differentiable_eP : Differentiable ℂ (eP k) :=
  differentiable_vec2 (differentiable_const _) (differentiable_id.pow k)

lemma differentiable_eM : Differentiable ℂ (eM k) :=
  differentiable_vec2 (differentiable_id.pow k) (differentiable_const _)

/-- The quotient map `ℂ² → ℂ²/ℓ_k`, `x ↦ x₁ − zᵏ x₀`, in the frame at `0`. -/
def piP (z : ℂ) (x : C2) : ℂ := x 1 - z ^ k * x 0

lemma piP_smul (z a : ℂ) (x : C2) : piP k z (a • x) = a * piP k z x := by
  simp [piP]; ring

lemma piP_sub (z : ℂ) (x y : C2) : piP k z (x - y) = piP k z x - piP k z y := by
  simp [piP]; ring

lemma piP_eP (z : ℂ) : piP k z (eP k z) = 0 := by simp [piP, eP]

lemma piP_prj (z : ℂ) (x : C2) : piP k z (prj (eP k z) x) = 0 := by
  obtain ⟨a, ha⟩ := prj_eq_smul (eP k z) x
  rw [ha, piP_smul, piP_eP, mul_zero]

/-- **The clutching function `zᵏ`**: `x₁ − zᵏ x₀ = zᵏ (z⁻ᵏ x₁ − x₀)`; the second factor is the
quotient map in the frame at `∞`, `x ↦ wᵏ x₁ − x₀` at `w = z⁻¹`. -/
lemma piP_clutch {z : ℂ} (hz : z ≠ 0) (x : C2) :
    piP k z x = z ^ k * ((z⁻¹) ^ k * x 1 - x 0) := by
  simp only [piP]
  rw [mul_sub, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero k hz), one_mul]

/-- `piP k z` is injective on `ℓ_k^⊥ = ker (prj (eP k z))`. -/
lemma eq_of_prj_piP {z : ℂ} {a b : C2} (ha : prj (eP k z) a = 0) (hb : prj (eP k z) b = 0)
    (h : piP k z a = piP k z b) : a = b := by
  have hin : ∀ x, prj (eP k z) x = 0 → inner ℂ (eP k z) x = 0 := fun x hx => by
    rw [prj_apply] at hx
    rcases smul_eq_zero.1 hx with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd (inv_eq_zero.1 h2) (norm_sq_ne_zero (eP_ne_zero k z))
      · exact h2
    · exact absurd h1 (eP_ne_zero k z)
  have h0 := hin a ha
  have h1 := hin b hb
  rw [inner_C2] at h0 h1
  simp only [eP, vec2_apply_zero, vec2_apply_one, map_one, one_mul] at h0 h1
  simp only [piP] at h
  have hd1 : a 1 - b 1 = z ^ k * (a 0 - b 0) := by linear_combination h
  have hd0 : (a 0 - b 0) + conj (z ^ k) * (a 1 - b 1) = 0 := by linear_combination h0 - h1
  rw [hd1, ← mul_assoc, Complex.conj_mul'] at hd0
  have hpos : (1 + ((‖z ^ k‖ : ℂ)) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + ‖z ^ k‖ ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hz0 : a 0 - b 0 = 0 := by
    have : (1 + ((‖z ^ k‖ : ℂ)) ^ 2) * (a 0 - b 0) = 0 := by linear_combination hd0
    exact (mul_eq_zero.1 this).resolve_left hpos
  refine C2_ext (sub_eq_zero.1 hz0) ?_
  rw [hz0, mul_zero] at hd1
  exact sub_eq_zero.1 hd1

/-! ## 4. Smoothness of `z ↦ prj (e z)` -/

lemma contDiff_prj {e : ℂ → C2} (he : ContDiff ℝ ∞ e) (hne : ∀ z, e z ≠ 0) :
    ContDiff ℝ ∞ fun z => prj (e z) := by
  refine contDiff_clm_apply_iff.2 fun x => ?_
  simp_rw [prj_apply]
  have hn : ContDiff ℝ ∞ fun z => (((‖e z‖ ^ 2 : ℝ)) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (he.norm_sq ℂ)
  exact ((hn.inv fun z => norm_sq_ne_zero (hne z)).mul (he.inner ℂ contDiff_const)).smul he

lemma contDiff_of_differentiable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {g : ℂ → F} (hg : Differentiable ℂ g) : ContDiff ℝ ∞ g :=
  (hg.contDiff (n := ∞)).restrict_scalars ℝ

/-! ## 5. Anti-linear parts of derivatives -/

/-- For `e` holomorphic, the anti-linear part of `d(a e)` is a multiple of `e`. -/
lemma dbar_smul_frame {a : ℂ → ℂ} {e : ℂ → C2} {z : ℂ} (ha : DifferentiableAt ℝ a z)
    (he : DifferentiableAt ℂ e z) (c : ℂ) :
    fderiv ℝ (fun z' => a z' • e z') z c +
        Complex.I • fderiv ℝ (fun z' => a z' • e z') z (Complex.I * c) =
      (fderiv ℝ a z c + Complex.I * fderiv ℝ a z (Complex.I * c)) • e z := by
  have hd := ha.hasFDerivAt.smul (he.restrictScalars ℝ).hasFDerivAt
  rw [show (fun z' => a z' • e z') = a • e from rfl, hd.fderiv]
  have hI : fderiv ℝ e z (Complex.I * c) = Complex.I • fderiv ℝ e z c := by
    rw [he.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', ← smul_eq_mul,
      map_smul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hI]
  linear_combination (norm := module) (a z • Complex.I_mul_I) • fderiv ℝ e z c

/-- For `e` holomorphic and nowhere `0`, the anti-linear part of `d(prj e g)` is a multiple
of `e`. -/
lemma dbar_prj {e g : ℂ → C2} (he : Differentiable ℂ e) (hne : ∀ z, e z ≠ 0)
    (hg : ContDiff ℝ ∞ g) (z c : ℂ) :
    ∃ b : ℂ, fderiv ℝ (fun z' => prj (e z') (g z')) z c +
        Complex.I • fderiv ℝ (fun z' => prj (e z') (g z')) z (Complex.I * c) = b • e z := by
  have he' : ContDiff ℝ ∞ e := contDiff_of_differentiable he
  have hn : ContDiff ℝ ∞ fun z => (((‖e z‖ ^ 2 : ℝ)) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (he'.norm_sq ℂ)
  have ha : ContDiff ℝ ∞ fun z' => (((‖e z'‖ ^ 2 : ℝ)) : ℂ)⁻¹ * inner ℂ (e z') (g z') :=
    (hn.inv fun z => norm_sq_ne_zero (hne z)).mul (he'.inner ℂ hg)
  simp_rw [prj_apply]
  exact ⟨_, dbar_smul_frame (ha.differentiable (by simp) z) (he z) c⟩

/-- **The projection onto a holomorphic line is holomorphic**: the anti-linear part of
`d(prj e) x` lies in `ℂ e`. -/
lemma prj_holo {e : ℂ → C2} (he : Differentiable ℂ e) (hne : ∀ z, e z ≠ 0) (x : C2) (z c : ℂ) :
    prj (e z) (fderiv ℝ (fun z' => prj (e z') x) z c +
        Complex.I • fderiv ℝ (fun z' => prj (e z') x) z (Complex.I * c)) =
      fderiv ℝ (fun z' => prj (e z') x) z c +
        Complex.I • fderiv ℝ (fun z' => prj (e z') x) z (Complex.I * c) := by
  obtain ⟨b, hb⟩ := dbar_prj he hne (contDiff_const (c := x)) z c
  rw [hb, prj_smul_self (hne z)]

/-- **Holomorphic sections of the quotient**: for `g` holomorphic, the anti-linear part of
`d((1 − prj e) g)` lies in `ℂ e`. -/
lemma quot_holo {e g : ℂ → C2} (he : Differentiable ℂ e) (hne : ∀ z, e z ≠ 0)
    (hg : Differentiable ℂ g) (z c : ℂ) :
    (fderiv ℝ (fun z' => g z' - prj (e z') (g z')) z c +
        Complex.I • fderiv ℝ (fun z' => g z' - prj (e z') (g z')) z (Complex.I * c)) -
      prj (e z) (fderiv ℝ (fun z' => g z' - prj (e z') (g z')) z c +
        Complex.I • fderiv ℝ (fun z' => g z' - prj (e z') (g z')) z (Complex.I * c)) = 0 := by
  have hg' : ContDiff ℝ ∞ g := contDiff_of_differentiable hg
  have he' : ContDiff ℝ ∞ e := contDiff_of_differentiable he
  have hP : ContDiff ℝ ∞ fun z' => prj (e z') (g z') := (contDiff_prj he' hne).clm_apply hg'
  obtain ⟨b, hb⟩ := dbar_prj he hne hg' z c
  have hsub : fderiv ℝ (fun z' => g z' - prj (e z') (g z')) z =
      fderiv ℝ g z - fderiv ℝ (fun z' => prj (e z') (g z')) z :=
    fderiv_sub (hg'.differentiable (by simp) z) (hP.differentiable (by simp) z)
  have hI : fderiv ℝ g z (Complex.I * c) = Complex.I • fderiv ℝ g z c := by
    rw [(hg z).fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', ← smul_eq_mul,
      map_smul]
  have hcomb : fderiv ℝ (fun z' => g z' - prj (e z') (g z')) z c +
      Complex.I • fderiv ℝ (fun z' => g z' - prj (e z') (g z')) z (Complex.I * c) =
        (-b) • e z := by
    rw [hsub, sub_apply, sub_apply, hI, neg_smul, ← hb]
    linear_combination (norm := module) Complex.I_mul_I • fderiv ℝ g z c
  rw [hcomb, prj_smul_self (hne z), sub_self]

/-! ## 6. Real derivatives satisfying the Cauchy–Riemann equation -/

lemma differentiableAt_of_CR {h : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (hd : HasFDerivAt h L z)
    (hI : L Complex.I = Complex.I * L 1) : DifferentiableAt ℂ h z := by
  refine (hasFDerivAt_of_restrictScalars ℝ hd
    (f' := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L 1)) ?_).differentiableAt
  refine ContinuousLinearMap.ext fun v => ?_
  change v • L 1 = L v
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul, hI]
  simp only [smul_eq_mul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im v]
  ring

/-- The coordinate `x ↦ x i` of `ℂ²`, as a real linear map. -/
def crdC (i : Fin 2) : C2 →L[ℝ] ℂ := ((EuclideanSpace.proj i : C2 →L[ℂ] ℂ)).restrictScalars ℝ

@[simp] lemma crdC_apply (i : Fin 2) (x : C2) : crdC i x = x i := rfl

/-- **The quotient coordinate of a section with holomorphic quotient part is holomorphic**: if
`π_z(∂̄ f) = 0`, then `z ↦ π_z (f z)` is holomorphic. -/
lemma differentiable_piP {f : ℂ → C2} (hf : Differentiable ℝ f)
    (hcr : ∀ z c, piP k z (fderiv ℝ f z c + Complex.I • fderiv ℝ f z (Complex.I * c)) = 0) :
    Differentiable ℂ fun z => piP k z (f z) := by
  intro z
  have hf0 : HasFDerivAt (fun z => f z 0) ((crdC 0).comp (fderiv ℝ f z)) z :=
    (crdC 0).hasFDerivAt.comp z (hf z).hasFDerivAt
  have hf1 : HasFDerivAt (fun z => f z 1) ((crdC 1).comp (fderiv ℝ f z)) z :=
    (crdC 1).hasFDerivAt.comp z (hf z).hasFDerivAt
  have hpow := ((hasDerivAt_pow k z).hasFDerivAt).restrictScalars ℝ
  have hd := hf1.sub (hpow.mul hf0)
  refine differentiableAt_of_CR hd ?_
  have h1 := hcr z 1
  simp only [piP, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one] at h1
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, crdC_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  linear_combination (-Complex.I) * h1 +
    (fderiv ℝ f z Complex.I 1 - z ^ k * fderiv ℝ f z Complex.I 0) * Complex.I_sq

/-! ## 7. Polynomials and Liouville -/

/-- The polynomial `∑ⱼ cⱼ zʲ`, `j ≤ k`. -/
def hp (c : Fin (k + 1) → ℂ) (z : ℂ) : ℂ := ∑ j, c j * z ^ (j : ℕ)

/-- The polynomial `∑ⱼ cⱼ w^(k−j)`: `hp` in the coordinate `w = 1/z`, times `wᵏ`. -/
def hq (c : Fin (k + 1) → ℂ) (w : ℂ) : ℂ := ∑ j, c j * w ^ (k - j : ℕ)

lemma hp_deg_zero (c : Fin (0 + 1) → ℂ) (z : ℂ) : hp 0 c z = c 0 := by
  rw [hp, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp

lemma hp_succ (c : Fin (k + 2) → ℂ) (z : ℂ) : hp (k + 1) c z = c 0 + z * hp k (Fin.tail c) z := by
  rw [hp, hp, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.tail]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma differentiable_hp (c : Fin (k + 1) → ℂ) : Differentiable ℂ (hp k c) := by
  unfold hp
  exact Differentiable.fun_sum fun j _ => (differentiable_const _).mul (differentiable_pow _)

lemma differentiable_hq (c : Fin (k + 1) → ℂ) : Differentiable ℂ (hq k c) := by
  unfold hq
  exact Differentiable.fun_sum fun j _ => (differentiable_const _).mul (differentiable_pow _)

/-- `hp c (1/w) = w⁻ᵏ hq c w`. -/
lemma hp_inv (c : Fin (k + 1) → ℂ) {w : ℂ} (hw : w ≠ 0) :
    hp k c w⁻¹ = (w⁻¹) ^ k * hq k c w := by
  simp only [hp, hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.2
  rw [pow_sub₀ _ hw hj, inv_pow, inv_pow]
  have : w ^ k ≠ 0 := pow_ne_zero _ hw
  field_simp

lemma hp_add (c c' : Fin (k + 1) → ℂ) (z : ℂ) : hp k (c + c') z = hp k c z + hp k c' z := by
  simp only [hp, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma hp_smul (r : ℝ) (c : Fin (k + 1) → ℂ) (z : ℂ) : hp k (r • c) z = r * hp k c z := by
  simp only [hp, Pi.smul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]

lemma hq_add (c c' : Fin (k + 1) → ℂ) (w : ℂ) : hq k (c + c') w = hq k c w + hq k c' w := by
  simp only [hq, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma hq_smul (r : ℝ) (c : Fin (k + 1) → ℂ) (w : ℂ) : hq k (r • c) w = r * hq k c w := by
  simp only [hq, Pi.smul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]

/-- **The coefficients of a polynomial function are determined by it.** -/
theorem hp_eq_zero : ∀ {k : ℕ} {c : Fin (k + 1) → ℂ}, (∀ z, hp k c z = 0) → c = 0
  | 0, c, h => by
    funext j
    have := h 0
    rw [hp_deg_zero] at this
    rw [Subsingleton.elim (α := Fin 1) j 0, this]; rfl
  | k + 1, c, h => by
    have h0 : c 0 = 0 := by simpa [hp_succ] using h 0
    have ht : ∀ z, hp k (Fin.tail c) z = 0 := by
      have hne : ∀ z, z ≠ 0 → hp k (Fin.tail c) z = 0 := fun z hz => by
        have := h z
        rw [hp_succ, h0, zero_add] at this
        exact (mul_eq_zero.1 this).resolve_left hz
      have hc : Continuous (hp k (Fin.tail c)) := (differentiable_hp k _).continuous
      have := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hc continuous_const
        (fun z hz => hne z hz)
      exact fun z => congrFun this z
    have := hp_eq_zero ht
    rw [← Fin.cons_self_tail c, this, h0]
    funext j
    refine Fin.cases rfl (fun j => rfl) j

/-- **Liouville for polynomial growth**: an entire function with `|h(z)| ≤ M (1 + |z|ᵏ)` is a
polynomial of degree at most `k`. -/
theorem liouville_poly : ∀ {k : ℕ} {h : ℂ → ℂ}, Differentiable ℂ h → ∀ {M : ℝ},
    (∀ z, ‖h z‖ ≤ M * (1 + ‖z‖ ^ k)) → ∃ c : Fin (k + 1) → ℂ, h = hp k c
  | 0, h, hd, M, hb => by
    have hbd : Bornology.IsBounded (range h) := by
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨M * 2, ?_⟩
      rintro _ ⟨z, rfl⟩
      simpa [one_add_one_eq_two] using hb z
    refine ⟨fun _ => h 0, funext fun z => ?_⟩
    rw [hp_deg_zero]
    exact hd.apply_eq_apply_of_bounded hbd z 0
  | k + 1, h, hd, M, hb => by
    have hM : 0 ≤ M := by
      have := (norm_nonneg _).trans (hb 0)
      simp at this
      linarith
    set h' := dslope h 0
    have hd' : Differentiable ℂ h' := by
      have := (Complex.differentiableOn_dslope (c := 0) (s := univ) Filter.univ_mem).2
        hd.differentiableOn
      exact differentiableOn_univ.1 this
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hd'.continuous.continuousOn
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self zero_le_one))
    have hrel : ∀ z, z * h' z = h z - h 0 := fun z => by
      have := sub_smul_dslope h 0 z
      simpa using this
    have hb' : ∀ z, ‖h' z‖ ≤ (B + M + ‖h 0‖) * (1 + ‖z‖ ^ k) := by
      intro z
      have hpk : 0 ≤ ‖z‖ ^ k := by positivity
      by_cases hz : ‖z‖ ≤ 1
      · have := hB z (by simpa using hz)
        nlinarith [norm_nonneg (h 0)]
      · rw [not_le] at hz
        have h1 : ‖z‖ * ‖h' z‖ ≤ M * (1 + ‖z‖ ^ (k + 1)) + ‖h 0‖ := by
          rw [← norm_mul, hrel]
          exact (norm_sub_le _ _).trans (by linarith [hb z])
        have h2 : ‖z‖ * ‖h' z‖ ≤ ‖z‖ * ((B + M + ‖h 0‖) * (1 + ‖z‖ ^ k)) := by
          rw [pow_succ] at h1
          have e1 : 0 ≤ (‖z‖ - 1) * (M + ‖h 0‖) :=
            mul_nonneg (by linarith) (by linarith [norm_nonneg (h 0)])
          have e2 : 0 ≤ ‖z‖ * B := mul_nonneg (norm_nonneg z) hB0
          have e3 : 0 ≤ ‖z‖ * ‖z‖ ^ k * (B + ‖h 0‖) :=
            mul_nonneg (mul_nonneg (norm_nonneg z) hpk) (by linarith [norm_nonneg (h 0)])
          nlinarith
        exact le_of_mul_le_mul_left h2 (by linarith)
    obtain ⟨c', hc'⟩ := liouville_poly hd' hb'
    refine ⟨Fin.cons (h 0) c', funext fun z => ?_⟩
    rw [hp_succ, Fin.cons_zero, Fin.tail_cons, ← hc']
    linear_combination (hrel z).symm

end GWMemoir

import GWMemoir.ScSmoothHatTwo

/-!
# Coefficient functions of polynomial growth in `e^{1/|a|}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 51–52.

The iterated derivatives of `a ↦ π̂_a` contain the derivatives of the gluing parameters
`a ↦ (R, ϑ) = (e^{1/|a|} - e, -arg(a)/2π)` as coefficients.  This file describes a class of such
coefficients which is closed under taking derivatives.  A parameter space is a normed space `P`
with a linear map `π : P → ℂ` (the gluing parameter `a = π p`; the other coordinates are the
directions of the earlier derivatives).  On `Ω = {p | 0 < |π p| < 1/2}`:

* `CoefB π g`: `g` is continuous on `Ω` and `|g p| ≤ C ((1 + ‖p‖) e^{1/|π p|})^N`;
* `Coef n π g`: `CoefB` for `n = 0`; for `n + 1`, also `g` is differentiable on `Ω` and
  `(p, p') ↦ dg(p) p'` is in `Coef n` on `P × P` (with `π ∘ fst`).

Closure: constants, sums, products, linear functionals, pull-backs along linear maps
(`Coef.const`, `Coef.add`, `Coef.mul`, `Coef.clm`, `Coef.comp_clm`).  The functions
`1/|π p|` and `e^{1/|π p|}` are in the class for every `n` (`coef_rinv`, `coef_lam`), hence so
are the coefficients `glLengthD (π p) (π p')` and `glTwistD (π p) (π p')` of the derivatives of
`R` and `ϑ` (`coef_glLengthD`, `coef_glTwistD`).
-/

open Set Filter Topology Polyfold ContinuousLinearMap

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

section Def

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `Ω = {p | 0 < |π p| < 1/2}`. -/
def omg (π : P →L[ℝ] ℂ) : Set P := {p | π p ≠ 0 ∧ ‖π p‖ < 1 / 2}

lemma isOpen_omg (π : P →L[ℝ] ℂ) : IsOpen (omg π) :=
  (isOpen_ne.preimage π.continuous).inter
    (isOpen_lt (continuous_norm.comp π.continuous) continuous_const)

/-- The weight `(1 + ‖p‖) e^{1/|π p|}`. -/
def cwt (π : P →L[ℝ] ℂ) (p : P) : ℝ := (1 + ‖p‖) * Real.exp ‖π p‖⁻¹

lemma one_le_cwt (π : P →L[ℝ] ℂ) (p : P) : 1 ≤ cwt π p := by
  unfold cwt
  have h1 : 1 ≤ 1 + ‖p‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h2 : 1 ≤ Real.exp ‖π p‖⁻¹ := Real.one_le_exp (by positivity)
  nlinarith

/-- Continuity on `Ω` and polynomial growth in the weight. -/
def CoefB (π : P →L[ℝ] ℂ) (g : P → ℝ) : Prop :=
  ContinuousOn g (omg π) ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ p ∈ omg π, |g p| ≤ C * cwt π p ^ N

end Def

/-- **The coefficient class** of order `n`. -/
def Coef : ℕ → (P : Type) → [NormedAddCommGroup P] → [NormedSpace ℝ P] → (P →L[ℝ] ℂ) →
    (P → ℝ) → Prop
  | 0, _, _, _, π, g => CoefB π g
  | n + 1, P, _, _, π, g => CoefB π g ∧ (∀ p ∈ omg π, DifferentiableAt ℝ g p) ∧
      Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P)) (fun q => fderiv ℝ g q.1 q.2)

section Closure

variable {P P₂ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂]

lemma Coef.coefB {n : ℕ} {π : P →L[ℝ] ℂ} {g : P → ℝ} (h : Coef n P π g) : CoefB π g := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Coef.of_succ : ∀ {n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {π : P →L[ℝ] ℂ} {g : P → ℝ}, Coef (n + 1) P π g → Coef n P π g
  | 0, _, _, _, _, _, h => h.1
  | _ + 1, _, _, _, _, _, h => ⟨h.1, h.2.1, Coef.of_succ h.2.2⟩

lemma Coef.of_le {n k : ℕ} (hk : k ≤ n) {π : P →L[ℝ] ℂ} {g : P → ℝ} (h : Coef n P π g) :
    Coef k P π g := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

lemma mem_omg_fst {π : P →L[ℝ] ℂ} {q : P × P} :
    q ∈ omg (π.comp (ContinuousLinearMap.fst ℝ P P)) ↔ q.1 ∈ omg π := Iff.rfl

/-- The class depends only on the values on `Ω`. -/
theorem Coef.congr {n : ℕ} {π : P →L[ℝ] ℂ} {f g : P → ℝ} (h : Coef n P π f)
    (hfg : ∀ p ∈ omg π, f p = g p) : Coef n P π g := by
  induction n generalizing P π f g with
  | zero =>
    obtain ⟨hc, C, N, hb⟩ := h
    exact ⟨hc.congr fun p hp => (hfg p hp).symm, C, N, fun p hp => hfg p hp ▸ hb p hp⟩
  | succ n ih =>
    obtain ⟨⟨hc, C, N, hb⟩, hd, h'⟩ := h
    have hev : ∀ p ∈ omg π, f =ᶠ[𝓝 p] g := fun p hp => by
      filter_upwards [(isOpen_omg π).mem_nhds hp] with x hx using hfg x hx
    refine ⟨⟨hc.congr fun p hp => (hfg p hp).symm, C, N, fun p hp => hfg p hp ▸ hb p hp⟩,
      fun p hp => (hd p hp).congr_of_eventuallyEq (hev p hp).symm, ih h' fun q hq => ?_⟩
    rw [(hev q.1 hq).fderiv_eq]

/-- Constants. -/
theorem Coef.const (n : ℕ) (π : P →L[ℝ] ℂ) (c : ℝ) : Coef n P π (fun _ => c) := by
  induction n generalizing P c with
  | zero => exact ⟨continuousOn_const, |c|, 0, fun p _ => by simp⟩
  | succ n ih =>
    refine ⟨(ih π c).coefB, fun p _ => differentiableAt_const _, ?_⟩
    exact (ih _ 0).congr fun q _ => by simp

/-- Sums. -/
theorem Coef.add {n : ℕ} {π : P →L[ℝ] ℂ} {f g : P → ℝ} (hf : Coef n P π f) (hg : Coef n P π g) :
    Coef n P π (fun p => f p + g p) := by
  have hB : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {f g : P → ℝ},
      CoefB π f → CoefB π g → CoefB π (fun p => f p + g p) := by
    intro P _ _ π f g ⟨hcf, C₁, N₁, hb₁⟩ ⟨hcg, C₂, N₂, hb₂⟩
    refine ⟨hcf.add hcg, |C₁| + |C₂|, N₁ + N₂, fun p hp => ?_⟩
    have h1 := one_le_cwt π p
    have e1 : cwt π p ^ N₁ ≤ cwt π p ^ (N₁ + N₂) := pow_le_pow_right₀ h1 (by omega)
    have e2 : cwt π p ^ N₂ ≤ cwt π p ^ (N₁ + N₂) := pow_le_pow_right₀ h1 (by omega)
    have hp0 : 0 ≤ cwt π p ^ (N₁ + N₂) := by positivity
    calc |f p + g p| ≤ |f p| + |g p| := abs_add_le _ _
      _ ≤ |C₁| * cwt π p ^ (N₁ + N₂) + |C₂| * cwt π p ^ (N₁ + N₂) := by
          have := hb₁ p hp; have := hb₂ p hp
          have a1 : C₁ * cwt π p ^ N₁ ≤ |C₁| * cwt π p ^ (N₁ + N₂) :=
            mul_le_mul (le_abs_self _) e1 (by positivity) (abs_nonneg _)
          have a2 : C₂ * cwt π p ^ N₂ ≤ |C₂| * cwt π p ^ (N₁ + N₂) :=
            mul_le_mul (le_abs_self _) e2 (by positivity) (abs_nonneg _)
          linarith
      _ = _ := by ring
  induction n generalizing P π f g with
  | zero => exact hB hf hg
  | succ n ih =>
    obtain ⟨hf0, hfd, hf'⟩ := hf
    obtain ⟨hg0, hgd, hg'⟩ := hg
    refine ⟨hB hf0 hg0, fun p hp => (hfd p hp).add (hgd p hp), (ih hf' hg').congr fun q hq => ?_⟩
    change _ = fderiv ℝ (f + g) q.1 q.2
    rw [fderiv_add (hfd q.1 hq) (hgd q.1 hq)]
    rfl

/-- Pull-back along a linear map of the parameters. -/
theorem Coef.comp_clm {n : ℕ} {π : P →L[ℝ] ℂ} {g : P → ℝ} (h : Coef n P π g) (L : P₂ →L[ℝ] P)
    {π₂ : P₂ →L[ℝ] ℂ} (hπ : π₂ = π.comp L) : Coef n P₂ π₂ (fun p => g (L p)) := by
  have hB : ∀ {P P₂ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P₂]
      [NormedSpace ℝ P₂] {π : P →L[ℝ] ℂ} {g : P → ℝ} (L : P₂ →L[ℝ] P) {π₂ : P₂ →L[ℝ] ℂ},
      π₂ = π.comp L → CoefB π g → CoefB π₂ (fun p => g (L p)) := by
    intro P P₂ _ _ _ _ π g L π₂ hπ ⟨hc, C, N, hb⟩
    subst hπ
    refine ⟨hc.comp L.continuous.continuousOn fun p hp => hp, |C| * (1 + ‖L‖) ^ N, N,
      fun p hp => ?_⟩
    have h1 := hb (L p) hp
    have hw : cwt π (L p) ≤ (1 + ‖L‖) * cwt (π.comp L) p := by
      unfold cwt
      rw [ContinuousLinearMap.comp_apply]
      have : 1 + ‖L p‖ ≤ (1 + ‖L‖) * (1 + ‖p‖) := by
        have := L.le_opNorm p
        nlinarith [norm_nonneg L, norm_nonneg p]
      have hE := Real.exp_pos ‖π (L p)‖⁻¹
      nlinarith
    have hw0 : 0 ≤ cwt π (L p) := (zero_le_one.trans (one_le_cwt π _))
    calc |g (L p)| ≤ C * cwt π (L p) ^ N := h1
      _ ≤ |C| * ((1 + ‖L‖) * cwt (π.comp L) p) ^ N :=
          mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hw0 hw N) (by positivity) (abs_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  induction n generalizing P P₂ π g L π₂ with
  | zero => exact hB L hπ h
  | succ n ih =>
    obtain ⟨h0, hd, h'⟩ := h
    have hmem : ∀ p ∈ omg π₂, L p ∈ omg π := fun p hp => by subst hπ; exact hp
    refine ⟨hB L hπ h0, fun p hp => (hd (L p) (hmem p hp)).comp p L.differentiableAt, ?_⟩
    have hπ' : π₂.comp (ContinuousLinearMap.fst ℝ P₂ P₂) =
        (π.comp (ContinuousLinearMap.fst ℝ P P)).comp (L.prodMap L) := by
      subst hπ; ext <;> rfl
    refine (ih h' (L.prodMap L) hπ').congr fun q hq => ?_
    have := fderiv_comp q.1 (hd (L q.1) (hmem q.1 hq)) L.differentiableAt
    change fderiv ℝ g (L q.1) (L q.2) = fderiv ℝ (fun p => g (L p)) q.1 q.2
    rw [show (fun p => g (L p)) = g ∘ L from rfl, this, L.fderiv]
    rfl

/-- Products. -/
theorem Coef.mul {n : ℕ} {π : P →L[ℝ] ℂ} {f g : P → ℝ} (hf : Coef n P π f) (hg : Coef n P π g) :
    Coef n P π (fun p => f p * g p) := by
  have hB : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {f g : P → ℝ},
      CoefB π f → CoefB π g → CoefB π (fun p => f p * g p) := by
    intro P _ _ π f g ⟨hcf, C₁, N₁, hb₁⟩ ⟨hcg, C₂, N₂, hb₂⟩
    refine ⟨hcf.mul hcg, |C₁| * |C₂|, N₁ + N₂, fun p hp => ?_⟩
    have a1 : |f p| ≤ |C₁| * cwt π p ^ N₁ :=
      (hb₁ p hp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by
        have := one_le_cwt π p; positivity))
    have a2 : |g p| ≤ |C₂| * cwt π p ^ N₂ :=
      (hb₂ p hp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by
        have := one_le_cwt π p; positivity))
    rw [abs_mul]
    calc |f p| * |g p| ≤ (|C₁| * cwt π p ^ N₁) * (|C₂| * cwt π p ^ N₂) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by have := one_le_cwt π p; positivity)
      _ = _ := by rw [pow_add]; ring
  induction n generalizing P π f g with
  | zero => exact hB hf hg
  | succ n ih =>
    have hf1 := hf
    have hg1 := hg
    obtain ⟨hf0, hfd, hf'⟩ := hf
    obtain ⟨hg0, hgd, hg'⟩ := hg
    have hπ : π.comp (ContinuousLinearMap.fst ℝ P P) = π.comp (ContinuousLinearMap.fst ℝ P P) :=
      rfl
    have hF := hf1.of_succ.comp_clm (ContinuousLinearMap.fst ℝ P P) hπ
    have hG := hg1.of_succ.comp_clm (ContinuousLinearMap.fst ℝ P P) hπ
    refine ⟨hB hf0 hg0, fun p hp => (hfd p hp).mul (hgd p hp),
      ((ih hF hg').add (ih hG hf')).congr fun q hq => ?_⟩
    rw [show (fun p => f p * g p) = f * g from rfl, fderiv_mul (hfd q.1 hq) (hgd q.1 hq)]
    simp [smul_eq_mul]

/-- Linear functionals. -/
theorem Coef.clm (n : ℕ) (π : P →L[ℝ] ℂ) (ℓ : P →L[ℝ] ℝ) : Coef n P π (fun p => ℓ p) := by
  induction n generalizing P with
  | zero =>
    refine ⟨ℓ.continuous.continuousOn, ‖ℓ‖, 1, fun p _ => ?_⟩
    rw [pow_one, ← Real.norm_eq_abs]
    refine (ℓ.le_opNorm p).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    unfold cwt
    have h2 : 1 ≤ Real.exp ‖π p‖⁻¹ := Real.one_le_exp (by positivity)
    nlinarith [norm_nonneg p]
  | succ n ih =>
    refine ⟨(ih π ℓ).coefB, fun p _ => ℓ.differentiableAt,
      (ih _ (ℓ.comp (ContinuousLinearMap.snd ℝ P P))).congr fun q _ => ?_⟩
    rw [ℓ.fderiv]; rfl

lemma Coef.neg {n : ℕ} {π : P →L[ℝ] ℂ} {g : P → ℝ} (h : Coef n P π g) :
    Coef n P π (fun p => -g p) :=
  ((Coef.const n π (-1)).mul h).congr fun p _ => by ring

lemma Coef.smul {n : ℕ} {π : P →L[ℝ] ℂ} {g : P → ℝ} (c : ℝ) (h : Coef n P π g) :
    Coef n P π (fun p => c * g p) := (Coef.const n π c).mul h

end Closure

/-! ## The base functions -/

section Base

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative of the norm on `ℂ` at `a ≠ 0`: `h ↦ ⟨a, h⟩ / |a|`. -/
lemma fderiv_norm_complex {a : ℂ} (ha : a ≠ 0) (h : ℂ) :
    fderiv ℝ (fun z : ℂ => ‖z‖) a h = ‖a‖⁻¹ * (a.re * h.re + a.im * h.im) := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 := (hasStrictFDerivAt_norm_sq a).hasFDerivAt
  have h2 := h1.sqrt (by positivity)
  have e : (fun z : ℂ => Real.sqrt (‖z‖ ^ 2)) = fun z => ‖z‖ := by
    funext z; exact Real.sqrt_sq (norm_nonneg z)
  rw [e] at h2
  rw [h2.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    Real.sqrt_sq (norm_nonneg a), Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, nsmul_eq_mul]
  field_simp
  ring

lemma hasFDerivAt_norm_complex {a : ℂ} (ha : a ≠ 0) :
    HasFDerivAt (fun z : ℂ => ‖z‖) (fderiv ℝ (fun z : ℂ => ‖z‖) a) a :=
  ((contDiffAt_norm ℝ ha (n := 1)).differentiableAt one_ne_zero).hasFDerivAt

/-- `re ∘ π` and `im ∘ π` as linear functionals. -/
abbrev reL (π : P →L[ℝ] ℂ) : P →L[ℝ] ℝ := Complex.reCLM.comp π
abbrev imL (π : P →L[ℝ] ℂ) : P →L[ℝ] ℝ := Complex.imCLM.comp π

/-- `p ↦ 1/|π p|` is in the class of every order. -/
theorem coef_rinv (n : ℕ) (π : P →L[ℝ] ℂ) : Coef n P π (fun p => ‖π p‖⁻¹) := by
  have hB : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (π : P →L[ℝ] ℂ),
      CoefB π (fun p => ‖π p‖⁻¹) := by
    intro P _ _ π
    refine ⟨fun p hp => ((continuous_norm.comp π.continuous).continuousAt.inv₀
      (norm_ne_zero_iff.2 hp.1)).continuousWithinAt, 1, 1, fun p _ => ?_⟩
    rw [pow_one, one_mul, abs_of_nonneg (by positivity)]
    unfold cwt
    have h1 : ‖π p‖⁻¹ ≤ Real.exp ‖π p‖⁻¹ := by
      linarith [Real.add_one_le_exp ‖π p‖⁻¹]
    nlinarith [norm_nonneg p, Real.exp_pos ‖π p‖⁻¹]
  induction n generalizing P with
  | zero => exact hB π
  | succ n ih =>
    have hd : ∀ p ∈ omg π, HasFDerivAt (fun p => ‖π p‖⁻¹)
        (-((‖π p‖ ^ 2)⁻¹ • (fderiv ℝ (fun z : ℂ => ‖z‖) (π p)).comp π)) p := by
      intro p hp
      have h1 := (hasFDerivAt_norm_complex hp.1).comp p π.hasFDerivAt
      have := (hasDerivAt_inv (norm_ne_zero_iff.2 hp.1)).comp_hasFDerivAt p h1
      simp only [neg_smul] at this ⊢; exact this
    refine ⟨hB π, fun p hp => (hd p hp).differentiableAt, ?_⟩
    set π' := π.comp (ContinuousLinearMap.fst ℝ P P)
    have h3 := ((ih π').mul ((ih π').mul (ih π'))).neg
    have hlin := ((Coef.clm n π' (reL π')).mul (Coef.clm n π' (reL (π.comp
      (ContinuousLinearMap.snd ℝ P P))))).add ((Coef.clm n π' (imL π')).mul
      (Coef.clm n π' (imL (π.comp (ContinuousLinearMap.snd ℝ P P)))))
    refine (h3.mul hlin).congr fun q hq => ?_
    have hq0 : π q.1 ≠ 0 := hq.1
    have hn : 0 < ‖π q.1‖ := norm_pos_iff.2 hq0
    rw [(hd q.1 hq).fderiv]
    simp only [neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, fderiv_norm_complex hq0, π', ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Complex.reCLM_apply, Complex.imCLM_apply]
    field_simp

/-- `p ↦ e^{1/|π p|}` is in the class of every order. -/
theorem coef_lam (n : ℕ) (π : P →L[ℝ] ℂ) : Coef n P π (fun p => Real.exp ‖π p‖⁻¹) := by
  have hB : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (π : P →L[ℝ] ℂ),
      CoefB π (fun p => Real.exp ‖π p‖⁻¹) := by
    intro P _ _ π
    refine ⟨fun p hp => (((continuous_norm.comp π.continuous).continuousAt.inv₀
      (norm_ne_zero_iff.2 hp.1)).rexp).continuousWithinAt, 1, 1, fun p _ => ?_⟩
    rw [pow_one, one_mul, abs_of_pos (Real.exp_pos _)]
    unfold cwt
    nlinarith [norm_nonneg p, Real.exp_pos ‖π p‖⁻¹]
  induction n generalizing P with
  | zero => exact hB π
  | succ n ih =>
    have hr := coef_rinv (n + 1) π
    obtain ⟨-, hrd, hr'⟩ := hr
    have hd : ∀ p ∈ omg π, HasFDerivAt (fun p => Real.exp ‖π p‖⁻¹)
        (Real.exp ‖π p‖⁻¹ • fderiv ℝ (fun p => ‖π p‖⁻¹) p) p := fun p hp =>
      (Real.hasDerivAt_exp _).comp_hasFDerivAt p (hrd p hp).hasFDerivAt
    refine ⟨hB π, fun p hp => (hd p hp).differentiableAt,
      ((ih _).mul hr').congr fun q hq => ?_⟩
    rw [(hd q.1 hq).fderiv]
    rfl

/-- The coefficient `glLengthD (π p) (π p')` of the derivative of `R = φ(|a|)`. -/
theorem coef_glLengthD (n : ℕ) (π : P →L[ℝ] ℂ) :
    Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P))
      (fun q => glLengthD (π q.1) (π q.2)) := by
  set π' := π.comp (ContinuousLinearMap.fst ℝ P P)
  have h := ((((coef_lam n π').mul (coef_rinv n π')).mul ((coef_rinv n π').mul
    (coef_rinv n π'))).neg).mul (((Coef.clm n π' (reL π')).mul (Coef.clm n π' (reL (π.comp
      (ContinuousLinearMap.snd ℝ P P))))).add ((Coef.clm n π' (imL π')).mul
      (Coef.clm n π' (imL (π.comp (ContinuousLinearMap.snd ℝ P P))))))
  refine h.congr fun q hq => ?_
  have hq0 : π q.1 ≠ 0 := hq.1
  have hn : 0 < ‖π q.1‖ := norm_pos_iff.2 hq0
  simp only [glLengthD, smul_apply, smul_eq_mul, fderiv_norm_complex hq0,
    π', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.imCLM_apply]
  field_simp

/-- The coefficient `glTwistD (π p) (π p')` of the derivative of `ϑ = -arg(a)/2π`. -/
theorem coef_glTwistD (n : ℕ) (π : P →L[ℝ] ℂ) :
    Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P))
      (fun q => glTwistD (π q.1) (π q.2)) := by
  set π' := π.comp (ContinuousLinearMap.fst ℝ P P)
  have h := (((coef_rinv n π').mul (coef_rinv n π')).smul (-(2 * Real.pi)⁻¹)).mul
    (((Coef.clm n π' (reL π')).mul (Coef.clm n π' (imL (π.comp
      (ContinuousLinearMap.snd ℝ P P))))).add (((Coef.clm n π' (imL π')).mul
      (Coef.clm n π' (reL (π.comp (ContinuousLinearMap.snd ℝ P P))))).neg))
  refine h.congr fun q hq => ?_
  have hq0 : π q.1 ≠ 0 := hq.1
  have hn : 0 < ‖π q.1‖ := norm_pos_iff.2 hq0
  have hsq : (π q.1).re ^ 2 + (π q.1).im ^ 2 = ‖π q.1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [glTwistD, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, ContinuousLinearMap.mul_apply', Complex.imCLM_apply, Complex.reCLM_apply,
    π', ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
  field_simp

end Base

end GWMemoir.Neck

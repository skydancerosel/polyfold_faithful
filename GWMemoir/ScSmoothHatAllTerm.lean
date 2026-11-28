import GWMemoir.ScSmoothHatAllFam
import GWMemoir.ScSmoothHatAllCoef

/-!
# The terms of the iterated derivatives of `a ↦ π̂_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, Theorem 2.50,
p. 52.

On representatives, `π̂_a ξ - ξ` is a sum of four terms `τ_{α c} ∘ F(β) ∘ τ_{γ c}` with
`c = (R, ϑ)` the gluing parameters of `a` (`repHat_eq_add`).  Each derivative in `a` produces
derivatives `∂_s, ∂_t` before or after such a term, and coefficients built from the derivatives of
`(R, ϑ)`.  This file sets up the class of such terms as families of sc-operators.

* The scales `Zs k` (levels `H^{k+m, δ_m}`) and `Ws k` (levels `H^{k+m, δ_{m+1}}`), and the
  sc-operators `jSc` (weight inclusion), `dsZ`, `dtZ`, `dsW`, `dtW` (derivatives), `cstSc`.
* `stSc s k c`: the term `τ_{α c} ∘ F(β) ∘ τ_{γ c}` on `Zs k`, for data `s : StD`.
* `termFam π g t`: for parameters `p` with `0 < |π p| < 1/2`, `g(p) · L ∘ S(c(π p)) ∘ J ∘ R`, and
  `0` otherwise; `L`, `R` are arbitrary sc-operators.
* `termFam_bound`: the decay of the terms beats the growth of the coefficients:
  `‖termFam π g t p‖ ≤ C (1 + ‖p‖)^N |π p|²` from level `m` to level `m`.
* `termFam_famC`: continuity of `(p, x) ↦ termFam π g t p x` on every level.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. Scalar multiples, inclusions, values -/

section Ops

variable {X Y : ScBanach}

/-- `c • T` as an sc-operator. -/
def smulSc (c : ℝ) (T : ScOperator X Y) : ScOperator X Y where
  lvl m := c • T m
  incl_comm m x := by
    simp only [smul_apply, map_smul, T.incl_comm]

/-- The inclusion `X¹ → X` as an sc-operator. -/
def inclSc (X : ScBanach) : ScOperator X.shift X where
  lvl m := X.incl m
  incl_comm _ _ := rfl

end Ops

section Vals

variable {n n' : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'}

lemma val_shH_eq (a b : ℝ) (u : H n hd) (u' : H n' hd')
    (h : valCLM n hd u = valCLM n' hd' u') :
    valCLM n hd (shH a b u) = valCLM n' hd' (shH a b u') := by
  change shLp a b (valCLM n hd u) = shLp a b (valCLM n' hd' u')
  rw [h]

lemma val_mulHL_eq (χ : ℝ → ℝ) (h₁ : Mult n χ) (h₂ : Mult n' χ) (u : H n hd) (u' : H n' hd')
    (h : valCLM n hd u = valCLM n' hd' u') :
    valCLM n hd (mulHL χ h₁ u) = valCLM n' hd' (mulHL χ h₂ u') := by
  apply Lp.ext
  filter_upwards [val_mulHL χ h₁ u, val_mulHL χ h₂ u'] with x e1 e2
  rw [e1, e2, h]

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma val_stH_eq {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ)
    (u : H n hd) (u' : H n' hd') (h : valCLM n hd u = valCLM n' hd' u') :
    valCLM n hd (stH hβ hF α γ n hd c u) = valCLM n' hd' (stH hβ hF α γ n' hd' c u') := by
  simp only [stH, ContinuousLinearMap.comp_apply]
  exact val_shH_eq _ _ _ _ (val_mulHL_eq _ _ _ _ _ (val_shH_eq _ _ _ _ h))

/-- The terms are jointly continuous in `(c, u)`. -/
lemma continuous_stH_joint {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    Continuous fun q : (ℝ × ℝ) × H n hd => stH hβ hF α γ n hd q.1 q.2 := by
  have hc1 : Continuous fun q : (ℝ × ℝ) × H n hd => ((γ q.1, q.2) : (ℝ × ℝ) × H n hd) :=
    (γ.continuous.comp continuous_fst).prodMk continuous_snd
  have h1 : Continuous fun q : (ℝ × ℝ) × H n hd => shH (γ q.1).1 (γ q.1).2 q.2 := by
    have := (continuous_shH_joint (k := n) (hd := hd)).comp hc1
    exact this
  have h2 : Continuous fun q : (ℝ × ℝ) × H n hd =>
      mulHL (hδ := hd) (fun s => F (βa β 0 s)) (multβ hβ 0 hF n) (shH (γ q.1).1 (γ q.1).2 q.2) :=
    (mulHL (hδ := hd) (fun s => F (βa β 0 s)) (multβ hβ 0 hF n)).continuous.comp h1
  have hc2 : Continuous fun q : (ℝ × ℝ) × H n hd => ((α q.1,
      mulHL (hδ := hd) (fun s => F (βa β 0 s)) (multβ hβ 0 hF n)
        (shH (γ q.1).1 (γ q.1).2 q.2)) : (ℝ × ℝ) × H n hd) :=
    (α.continuous.comp continuous_fst).prodMk h2
  have := (continuous_shH_joint (k := n) (hd := hd)).comp hc2
  exact this

end Vals

/-! ## 2. The scales `Zs k`, `Ws k` -/

section Scales

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The weights `m ↦ δ_{m+1}`. -/
abbrev δup : ℕ → ℝ := fun m => δ (m + 1)

include h0 hmono in
lemma δup_zero : 0 ≤ δup δ 0 := δ_nonneg δ h0 hmono 1

include hmono in
lemma δup_mono : StrictMono (δup δ) := fun _ _ h => hmono (by omega)

/-- `(Zs k)_m = H^{k+m, δ_m}`. -/
abbrev Zs (k : ℕ) : ScBanach := scCylOff k δ h0 hmono

/-- `(Ws k)_m = H^{k+m, δ_{m+1}}`. -/
abbrev Ws (k : ℕ) : ScBanach :=
  scCylOff k (δup δ) (δup_zero δ h0 hmono) (δup_mono δ hmono)

variable {δ h0 hmono}

/-- A sc-operator between two scales of type `scCylOff`, from level maps compatible with the
values. -/
def ofValSc {ℓ₁ ℓ₂ : ℕ} {δ₁ δ₂ : ℕ → ℝ} {h₁ : 0 ≤ δ₁ 0} {h₂ : 0 ≤ δ₂ 0} {hm₁ : StrictMono δ₁}
    {hm₂ : StrictMono δ₂}
    (T : ∀ m, H (ℓ₁ + m) (δ_nonneg δ₁ h₁ hm₁ m) →L[ℝ] H (ℓ₂ + m) (δ_nonneg δ₂ h₂ hm₂ m))
    (hT : ∀ m (x : H (ℓ₁ + (m + 1)) (δ_nonneg δ₁ h₁ hm₁ (m + 1)))
      (y : H (ℓ₁ + m) (δ_nonneg δ₁ h₁ hm₁ m)), valCLM _ _ x = valCLM _ _ y →
        valCLM _ _ (T (m + 1) x) = valCLM _ _ (T m y)) :
    ScOperator (scCylOff ℓ₁ δ₁ h₁ hm₁) (scCylOff ℓ₂ δ₂ h₂ hm₂) where
  lvl := T
  incl_comm m x := valCLM_injective (hT m x _ rfl)

/-- The same from the shift of a scale of type `scCylOff`. -/
def ofValShSc {ℓ₁ ℓ₂ : ℕ} {δ₁ δ₂ : ℕ → ℝ} {h₁ : 0 ≤ δ₁ 0} {h₂ : 0 ≤ δ₂ 0} {hm₁ : StrictMono δ₁}
    {hm₂ : StrictMono δ₂}
    (T : ∀ m, H (ℓ₁ + (m + 1)) (δ_nonneg δ₁ h₁ hm₁ (m + 1)) →L[ℝ]
      H (ℓ₂ + m) (δ_nonneg δ₂ h₂ hm₂ m))
    (hT : ∀ m (x : H (ℓ₁ + (m + 1 + 1)) (δ_nonneg δ₁ h₁ hm₁ (m + 1 + 1)))
      (y : H (ℓ₁ + (m + 1)) (δ_nonneg δ₁ h₁ hm₁ (m + 1))), valCLM _ _ x = valCLM _ _ y →
        valCLM _ _ (T (m + 1) x) = valCLM _ _ (T m y)) :
    ScOperator (scCylOff ℓ₁ δ₁ h₁ hm₁).shift (scCylOff ℓ₂ δ₂ h₂ hm₂) where
  lvl := T
  incl_comm m x := valCLM_injective (hT m x _ rfl)

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "hdu" m => δ_nonneg (δup δ) (δup_zero δ h0 hmono) (δup_mono δ hmono) m

variable (δ h0 hmono)

/-- The weight inclusion `H^{k+m, δ_{m+1}} → H^{k+m, δ_m}`. -/
def jSc (k : ℕ) : ScOperator (Ws δ h0 hmono k) (Zs δ h0 hmono k) :=
  ofValSc (fun m => inclH (hdm m) (hdu m) le_rfl (hmono.monotone (Nat.le_succ m)))
    fun _ _ _ h => h

/-- `∂_s : H^{k+1+m, δ_m} → H^{k+m, δ_m}`. -/
def dsZ (k : ℕ) : ScOperator (Zs δ h0 hmono (k + 1)) (Zs δ h0 hmono k) :=
  ofValSc (fun m => (dsH (k + m) (hdm m)).comp
      (inclH (hdm m) (hdm m) (le_of_eq (by omega)) le_rfl))
    fun _ x y h => val_dsH_eq (inclH _ _ _ le_rfl x) (inclH _ _ _ le_rfl y) h

/-- `∂_t : H^{k+1+m, δ_m} → H^{k+m, δ_m}`. -/
def dtZ (k : ℕ) : ScOperator (Zs δ h0 hmono (k + 1)) (Zs δ h0 hmono k) :=
  ofValSc (fun m => (dtH (k + m) (hdm m)).comp
      (inclH (hdm m) (hdm m) (le_of_eq (by omega)) le_rfl))
    fun _ x y h => val_dtH_eq (inclH _ _ _ le_rfl x) (inclH _ _ _ le_rfl y) h

/-- `∂_s : H^{k+m+1, δ_{m+1}} → H^{k+m, δ_{m+1}}`. -/
def dsW (k : ℕ) : ScOperator (Zs δ h0 hmono k).shift (Ws δ h0 hmono k) :=
  ofValShSc (fun m => dsH (k + m) (hdm (m + 1)))
    fun _ x y h => val_dsH_eq x y h

/-- `∂_t : H^{k+m+1, δ_{m+1}} → H^{k+m, δ_{m+1}}`. -/
def dtW (k : ℕ) : ScOperator (Zs δ h0 hmono k).shift (Ws δ h0 hmono k) :=
  ofValShSc (fun m => dtH (k + m) (hdm (m + 1)))
    fun _ x y h => val_dtH_eq x y h

/-- The identification `H^{k+(m+1), δ_{m+1}} = H^{k+1+m, δ_{m+1}}`. -/
def cstSc (k : ℕ) : ScOperator (Zs δ h0 hmono k).shift (Ws δ h0 hmono (k + 1)) :=
  ofValShSc (fun m => inclH (hdu m) (hdm (m + 1)) (le_of_eq (by omega)) le_rfl)
    fun _ _ _ h => h

end Scales

/-! ## 3. The terms `τ_{α c} ∘ F(β) ∘ τ_{γ c}` as sc-operators -/

/-- The data of a term: a smooth `F` and the linear maps `α, γ`. -/
structure StD where
  F : ℝ → ℝ
  hF : ContDiff ℝ ∞ F
  α : ℝ × ℝ →L[ℝ] ℝ × ℝ
  γ : ℝ × ℝ →L[ℝ] ℝ × ℝ

section Terms

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The decay of a term from the weight `δ_{m+1}` to `δ_m` (Sobolev order fixed). -/
def StD.Dec (s : StD) : Prop :=
  ∀ m k, ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ (x : H k (hdm m)) (x' : H k (hdm (m + 1))),
    valCLM k _ x = valCLM k _ x' → ‖stH hβ s.hF s.α s.γ k (hdm m) c x‖ ≤ K * decayB δ m c.1 * ‖x'‖

/-- A term depends on the twist only modulo `1`. -/
def StD.Per (s : StD) : Prop :=
  ∀ (c : ℝ × ℝ) (j : ℤ) (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (x : H n hd),
    stH hβ s.hF s.α s.γ n hd (c.1, c.2 + j) x = stH hβ s.hF s.α s.γ n hd c x

/-- The term on `Zs k`. -/
def stSc (s : StD) (k : ℕ) (c : ℝ × ℝ) : ScOperator (Zs δ h0 hmono k) (Zs δ h0 hmono k) :=
  ofValSc (fun m => stH hβ s.hF s.α s.γ (k + m) (hdm m) c)
    fun _ x y h => val_stH_eq hβ s.hF s.α s.γ c x y h

/-- **A term** `L ∘ S ∘ J ∘ R` with arbitrary sc-operators `L`, `R`. -/
structure TermD (X Y : ScBanach) where
  s : StD
  hdec : s.Dec δ h0 hmono hβ
  hper : s.Per hβ
  k : ℕ
  L : ScOperator (Zs δ h0 hmono k) Y
  R : ScOperator X (Ws δ h0 hmono k)

variable {δ h0 hmono hβ}

/-- The sc-operator of a term at the gluing parameters `c`. -/
def TermD.op {X Y : ScBanach} (t : TermD δ h0 hmono hβ X Y) (c : ℝ × ℝ) : ScOperator X Y :=
  t.L.comp ((stSc δ h0 hmono hβ t.s t.k c).comp ((jSc δ h0 hmono t.k).comp t.R))

/-- The gluing parameters `c(a) = (R, ϑ)`. -/
def cc (a : ℂ) : ℝ × ℝ := (glLength a, glTwist a)

/-- `{p | |π p| < 1/2}`. -/
def ballπ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (π : P →L[ℝ] ℂ) : Set P :=
  {p | ‖π p‖ < 1 / 2}

lemma isOpen_ballπ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (π : P →L[ℝ] ℂ) :
    IsOpen (ballπ π) := isOpen_lt (continuous_norm.comp π.continuous) continuous_const

lemma ballπ_fst {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (π : P →L[ℝ] ℂ) :
    ballπ (π.comp (ContinuousLinearMap.fst ℝ P P)) = ballπ π ×ˢ univ := by
  ext q; simp [ballπ]

open scoped Classical in
/-- **The term family**: `g(p) · t(c(π p))` for `0 < |π p| < 1/2`, and `0` otherwise. -/
def termFam {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (π : P →L[ℝ] ℂ) (g : P → ℝ)
    {X Y : ScBanach} (t : TermD δ h0 hmono hβ X Y) (p : P) : ScOperator X Y :=
  if p ∈ omg π then smulSc (g p) (t.op (cc (π p))) else ScOperator.zeroOp X Y

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  {X Y : ScBanach} (t : TermD δ h0 hmono hβ X Y)

lemma termFam_of_mem {p : P} (hp : p ∈ omg π) (m : ℕ) (x : X m) :
    termFam π g t p m x = g p • t.L m (stH hβ t.s.hF t.s.α t.s.γ (t.k + m) (hdm m)
      (cc (π p)) (jSc δ h0 hmono t.k m (t.R m x))) := by
  simp only [termFam, if_pos hp]; rfl

lemma termFam_of_not {p : P} (hp : p ∉ omg π) (m : ℕ) (x : X m) :
    termFam π g t p m x = 0 := by
  simp only [termFam, if_neg hp]; rfl

/-- `π p ∉ Ω` inside the ball means `π p = 0`. -/
lemma eq_zero_of_not_omg {p : P} (hp : p ∈ ballπ π) (hp' : p ∉ omg π) : π p = 0 := by
  by_contra h; exact hp' ⟨h, hp⟩

end Terms

/-! ## 4. The decay against the coefficients -/

/-- `(e^{1/|a|})^N · e^{2δ_m} e^{-(δ_{m+1}-δ_m)(R/2-1)} ≤ C |a|²` for `R = e^{1/|a|} - e`. -/
lemma decayB_exp_le (δ : ℕ → ℝ) (hmono : StrictMono δ) (m N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a : ℂ, a ≠ 0 →
      Real.exp ‖a‖⁻¹ ^ N * decayB δ m (glLength a) ≤ C * ‖a‖ ^ 2 := by
  set Δ := δ (m + 1) - δ m
  have hΔ : 0 < Δ := sub_pos.2 (hmono (Nat.lt_succ_self m))
  set E := Real.exp (2 * δ m) * Real.exp (Δ * (Real.exp 1 / 2 + 1))
  refine ⟨E * (2 / Δ) ^ (N + 2) * (N + 2).factorial, by positivity, fun a ha => ?_⟩
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
  set t := ‖a‖⁻¹
  have ht : 0 < t := inv_pos.2 hpos
  set x := Real.exp t
  have hx : 0 < x := Real.exp_pos t
  set y := Δ * x / 2
  have hy : 0 < y := by positivity
  have e1 : decayB δ m (glLength a) = E * Real.exp (-y) := by
    unfold decayB glLength expProfile
    simp only [E, y, x, t, Δ, ← Real.exp_add]
    congr 1; ring
  have hfac := Real.pow_div_factorial_le_exp y hy.le (N + 2)
  have hey : y ^ (N + 2) * Real.exp (-y) ≤ (N + 2).factorial := by
    rw [div_le_iff₀ (by positivity)] at hfac
    have := Real.exp_pos y
    calc y ^ (N + 2) * Real.exp (-y) ≤ (Real.exp y * (N + 2).factorial) * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
      _ = (N + 2).factorial := by rw [mul_comm (Real.exp y), mul_assoc, ← Real.exp_add]; simp
  have hxy : x = (2 / Δ) * y := by simp only [y]; field_simp
  have htx : t ≤ x := by linarith [Real.add_one_le_exp t]
  have ht2 : 1 ≤ x ^ 2 * ‖a‖ ^ 2 := by
    have : t * ‖a‖ = 1 := inv_mul_cancel₀ hpos.ne'
    have h1 : 1 = (t * ‖a‖) ^ 2 := by rw [this]; ring
    rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le htx 2) (by positivity)
  rw [e1]
  calc x ^ N * (E * Real.exp (-y)) ≤ x ^ N * (E * Real.exp (-y)) * (x ^ 2 * ‖a‖ ^ 2) :=
        le_mul_of_one_le_right (by positivity) ht2
    _ = E * (x ^ (N + 2) * Real.exp (-y)) * ‖a‖ ^ 2 := by ring
    _ = E * ((2 / Δ) ^ (N + 2) * (y ^ (N + 2) * Real.exp (-y))) * ‖a‖ ^ 2 := by
        rw [hxy, mul_pow]; ring
    _ ≤ E * ((2 / Δ) ^ (N + 2) * (N + 2).factorial) * ‖a‖ ^ 2 := by gcongr
    _ = _ := by ring

section Bound

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} {hβ : IsCutoff β}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  {X Y : ScBanach} (t : TermD δ h0 hmono hβ X Y)

/-- **The decay of a term beats the growth of its coefficient.** -/
theorem termFam_bound (hg : CoefB π g) (m : ℕ) : ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ p (x : X m),
    ‖termFam π g t p m x‖ ≤ C * (1 + ‖p‖) ^ N * ‖π p‖ ^ 2 * ‖x‖ := by
  obtain ⟨-, Cg, N, hgb⟩ := hg
  obtain ⟨K, hK, hdec⟩ := t.hdec m (t.k + m)
  obtain ⟨C₁, hC₁, hdB⟩ := decayB_exp_le δ hmono m N
  refine ⟨|Cg| * ‖t.L m‖ * K * ‖t.R m‖ * C₁, N, by positivity, fun p x => ?_⟩
  by_cases hp : p ∈ omg π
  · rw [termFam_of_mem t hp, norm_smul]
    have ha := hp.1
    have hR : 2 ≤ (cc (π p)).1 := two_le_glLength hp.1 hp.2
    have h1 := hdec (cc (π p)) hR (jSc δ h0 hmono t.k m (t.R m x)) (t.R m x) rfl
    have h2 : ‖t.L m (stH hβ t.s.hF t.s.α t.s.γ (t.k + m) (δ_nonneg δ h0 hmono m)
        (cc (π p)) (jSc δ h0 hmono t.k m (t.R m x)))‖ ≤
        ‖t.L m‖ * (K * decayB δ m (glLength (π p)) * (‖t.R m‖ * ‖x‖)) :=
      (t.L m).le_opNorm_of_le (h1.trans (mul_le_mul_of_nonneg_left ((t.R m).le_opNorm x)
        (by have := decayB_pos δ m (glLength (π p)); positivity)))
    have h3 : ‖g p‖ ≤ |Cg| * (1 + ‖p‖) ^ N * Real.exp ‖π p‖⁻¹ ^ N := by
      rw [Real.norm_eq_abs]
      refine (hgb p hp).trans ?_
      unfold cwt
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity)) (by positivity)
    have h4 := hdB (π p) ha
    calc ‖g p‖ * ‖_‖ ≤ (|Cg| * (1 + ‖p‖) ^ N * Real.exp ‖π p‖⁻¹ ^ N) *
          (‖t.L m‖ * (K * decayB δ m (glLength (π p)) * (‖t.R m‖ * ‖x‖))) :=
          mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      _ = |Cg| * ‖t.L m‖ * K * ‖t.R m‖ * (1 + ‖p‖) ^ N * ‖x‖ *
          (Real.exp ‖π p‖⁻¹ ^ N * decayB δ m (glLength (π p))) := by ring
      _ ≤ |Cg| * ‖t.L m‖ * K * ‖t.R m‖ * (1 + ‖p‖) ^ N * ‖x‖ * (C₁ * ‖π p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  · rw [termFam_of_not t hp, norm_zero]; positivity

end Bound

/-! ## 5. Continuity -/

section Cont

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} {hβ : IsCutoff β}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  {X Y : ScBanach} (t : TermD δ h0 hmono hβ X Y)

/-- Near `p ∈ Ω`, the twist can be replaced by a continuous local lift. -/
lemma termFam_eventually_lift {p : P} (hp : p ∈ omg π) {θ : ℂ → ℝ}
    (hθk : ∀ a : ℂ, a ≠ 0 → ∃ k : ℤ, glTwist a = θ a + k) (m : ℕ) :
    ∀ᶠ p' in 𝓝 p, ∀ x : X m, termFam π g t p' m x =
      g p' • t.L m (stH hβ t.s.hF t.s.α t.s.γ (t.k + m) (δ_nonneg δ h0 hmono m)
        (glLength (π p'), θ (π p')) (jSc δ h0 hmono t.k m (t.R m x))) := by
  filter_upwards [(isOpen_omg π).mem_nhds hp] with p' hp' x
  rw [termFam_of_mem t hp']
  obtain ⟨j, hj⟩ := hθk (π p') hp'.1
  have := t.hper (glLength (π p'), θ (π p')) j (t.k + m) _ (δ_nonneg δ h0 hmono m)
    (jSc δ h0 hmono t.k m (t.R m x))
  simp only at this
  rw [cc, hj, this]

/-- **Continuity of the term families** on every level. -/
theorem termFam_famC (hg : CoefB π g) : FamC (ballπ π) (termFam π g t) := by
  intro m
  rintro ⟨p, x⟩ ⟨hp, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hΩ : p ∈ omg π
  · obtain ⟨θ, hθk, hθ⟩ := exists_twist_lift_deriv hΩ.1
    have hθc : ContinuousAt θ (π p) := hθ.self_of_nhds.continuousAt
    have hev := termFam_eventually_lift t hΩ hθk (g := g) m
    have hev' : (fun q : P × X m => termFam π g t q.1 m q.2) =ᶠ[𝓝 (p, x)]
        fun q => g q.1 • t.L m (stH hβ t.s.hF t.s.α t.s.γ (t.k + m) (δ_nonneg δ h0 hmono m)
          (glLength (π q.1), θ (π q.1)) (jSc δ h0 hmono t.k m (t.R m q.2))) := by
      filter_upwards [continuousAt_fst.eventually hev] with q hq using hq q.2
    refine ContinuousAt.congr ?_ hev'.symm
    have hgc : ContinuousAt g p := hg.1.continuousAt ((isOpen_omg π).mem_nhds hΩ)
    have hc : ContinuousAt (fun p' : P => (glLength (π p'), θ (π p'))) p :=
      ((continuousAt_glLength hΩ.1).comp π.continuous.continuousAt).prodMk
        (hθc.comp π.continuous.continuousAt)
    have hJR : Continuous fun q : P × X m =>
        (jSc δ h0 hmono t.k m (t.R m q.2) : H (t.k + m) (δ_nonneg δ h0 hmono m)) :=
      (jSc δ h0 hmono t.k m).continuous.comp ((t.R m).continuous.comp continuous_snd)
    have hpair : ContinuousAt (fun q : P × X m => (((glLength (π q.1), θ (π q.1)),
        jSc δ h0 hmono t.k m (t.R m q.2)) : (ℝ × ℝ) × H (t.k + m) (δ_nonneg δ h0 hmono m)))
        (p, x) :=
      (ContinuousAt.comp (x := (p, x)) (g := fun p' : P => (glLength (π p'), θ (π p'))) hc
        continuousAt_fst).prodMk hJR.continuousAt
    have hS := (continuous_stH_joint (n := t.k + m) (hd := δ_nonneg δ h0 hmono m) hβ t.s.hF
      t.s.α t.s.γ).continuousAt.comp hpair
    have hL := (t.L m).continuous.continuousAt.comp hS
    exact (hgc.comp continuousAt_fst).smul hL
  · have h0p : π p = 0 := eq_zero_of_not_omg hp hΩ
    obtain ⟨C, N, hC, hb⟩ := termFam_bound t hg m
    rw [ContinuousAt, termFam_of_not t hΩ]
    refine squeeze_zero_norm (fun q => hb q.1 q.2) ?_
    have hc : Continuous fun q : P × X m => C * (1 + ‖q.1‖) ^ N * ‖π q.1‖ ^ 2 * ‖q.2‖ := by
      fun_prop
    have := hc.tendsto (p, x)
    simp only [h0p, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul] at this
    exact this

end Cont

end GWMemoir.Neck

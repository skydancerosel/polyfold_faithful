import GWMemoir.ScSmoothGlue249Trace

/-!
# Theorem 2.49(2): the rank-one families and their derivatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, Theorem 2.49, p. 50.

The derivatives in `a` of the rank-one part `r ↦ [r]_a e_a` of `π_a` are sums of rank-one terms
`g(p) · [R x]_{±R/2} · L(v_R)`: a coefficient `g` of polynomial growth in `e^{1/|a|}`
(`GWMemoir.Neck.Coef`), the circle average at `s = ±R/2` of `R x` in a weight `δ_{m+1}`, and a
vector `v_R` (the constant `1`, a plateau, or a shifted bump) of size `≤ K e^{δ_m R/2}` in the
weight `δ_m`.  The circle average decays like `e^{-δ_{m+1} R/2}`, so a term is `O(|a|²)`.

* `VecD`: the vectors; `vecL v k R`, compatible elements of `ℝ ⊕ H^{k+m,δ_m}`; their derivative in
  `R` is `v.dc • vecL v.der k R` (`hasDerivAt_vecL`).
* `RkD`, `rkOp`, `rkFam π g t`: the rank-one terms and their families.
* `rkFam_bound`, `rkFam_famC`, `rkFam_famD`, and `isScFam_rkFam`: the families are in the class
  `IsScFam n` when the coefficient is in `Coef n` (here `δ_0 > 0`).
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Glue249

/-! ## 1. The vectors -/

/-- The vectors of the rank-one terms: the constant `1 ∈ ℝ`, a plateau, or a shifted bump
`τ_{ρR} φ` with `|ρ| ≤ 1/2`. -/
inductive VecD (β : ℝ → ℝ) : Type
  | one : VecD β
  | plat (F : ℝ → ℝ) (ε : ℝ) (h : PlatD β F ε) : VecD β
  | bump (φ : ℝ × ℝ → ℝ) (hφ : IsTest φ) (ρ : ℝ) (hρ : |ρ| ≤ 1 / 2) : VecD β

namespace VecD

variable {β : ℝ → ℝ}

/-- The real part of the vector. -/
def c0 : VecD β → ℝ
  | one => 1
  | plat .. => 0
  | bump .. => 0

/-- The coefficient of the derivative in `R`. -/
def dc : VecD β → ℝ
  | one => 0
  | plat _ ε _ => -(ε / 2)
  | bump _ _ ρ _ => -ρ

lemma abs_half {ε : ℝ} (h : |ε| = 1) : |ε / 2| ≤ 1 / 2 := by
  rw [abs_div, h]; norm_num

variable (hβ : IsCutoff β)

/-- The vector of the derivative in `R`. -/
def der : VecD β → VecD β
  | one => one
  | plat _ ε h => bump _ (isTest_dG hβ h) (ε / 2) (abs_half h.abs)
  | bump _ hφ ρ hρ => bump _ hφ.ds ρ hρ

/-- The part in `H^{n,d}`. -/
def vval (n : ℕ) {d : ℝ} (hd : 0 ≤ d) : VecD β → ℝ → H n hd
  | one => fun _ => 0
  | plat _ _ h => fun R => toH n hd (isTest_plat hβ h R)
  | bump _ hφ ρ _ => fun R => Glue249.bump n hd hφ ρ R

lemma dc_c0 (v : VecD β) : v.dc * (v.der hβ).c0 = 0 := by
  cases v <;> simp [dc, der, c0]

variable {n : ℕ} {d : ℝ} {hd : 0 ≤ d}

lemma val_vval {n' : ℕ} {d' : ℝ} {hd' : 0 ≤ d'} (v : VecD β) (R : ℝ) :
    valCLM n hd (v.vval hβ n hd R) = valCLM n' hd' (v.vval hβ n' hd' R) := by
  cases v with
  | one => simp [vval]
  | plat F ε h => rfl
  | bump φ hφ ρ hρ => rfl

/-- `‖v_R‖ ≤ K e^{dR/2}` for `d > 0`, `R ≥ 0`. -/
lemma vval_bound (v : VecD β) (hd0 : 0 < d) :
    ∃ K, 0 ≤ K ∧ ∀ R, 0 ≤ R → ‖v.vval hβ n hd R‖ ≤ K * Real.exp (d * R / 2) := by
  cases v with
  | one => exact ⟨0, le_rfl, fun R _ => by simp [vval]⟩
  | plat F ε h => exact plat_bound hβ h n hd0
  | bump φ hφ ρ hρ =>
    refine ⟨Fintype.card (CylinderSobolev.idx n) * ‖toH n hd hφ‖, by positivity, fun R hR => ?_⟩
    refine (norm_bump_le hφ ρ R).trans ?_
    have h1 : Real.exp (d * |ρ * R|) ≤ Real.exp (d * R / 2) := by
      refine Real.exp_le_exp.2 ?_
      rw [abs_mul, abs_of_nonneg hR]
      have := mul_le_mul_of_nonneg_right hρ hR
      nlinarith
    calc (Fintype.card (CylinderSobolev.idx n) : ℝ) * Real.exp (d * |ρ * R|) * ‖toH n hd hφ‖
        ≤ (Fintype.card (CylinderSobolev.idx n) : ℝ) * Real.exp (d * R / 2) * ‖toH n hd hφ‖ := by
          gcongr
      _ = _ := by ring

/-- The derivative in `R`, for `R₀ > 2`. -/
lemma hasDerivAt_vval (v : VecD β) {R₀ : ℝ} (hR₀ : 2 < R₀) :
    HasDerivAt (fun R => v.vval hβ n hd R) (v.dc • (v.der hβ).vval hβ n hd R₀) R₀ := by
  cases v with
  | one => simpa [vval, dc] using hasDerivAt_const R₀ (0 : H n hd)
  | plat F ε h => exact hasDerivAt_plat hβ h hR₀
  | bump φ hφ ρ hρ => exact hasDerivAt_bump hφ ρ R₀

end VecD

/-! ## 2. The vectors as compatible elements of `ℝ ⊕ H^{k+m,δ_m}` -/

section VSc

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `ℝ ⊕ Zs k`. -/
abbrev VSc (k : ℕ) : ScBanach := (ScBanach.const ℝ).prod (Zs δ h0 hmono k)

variable {δ h0 hmono} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The vector `(c₀, v_R)` on level `m`. -/
def vecL (v : VecD β) (k : ℕ) (R : ℝ) (m : ℕ) : (VSc δ h0 hmono k) m :=
  (v.c0, v.vval hβ (k + m) (δ_nonneg δ h0 hmono m) R)

lemma vecL_incl (v : VecD β) (k : ℕ) (R : ℝ) (m : ℕ) :
    (VSc δ h0 hmono k).incl m (vecL hβ v k R (m + 1)) = vecL hβ v k R m :=
  Prod.ext rfl (valCLM_injective (VecD.val_vval hβ v R (n := k + m) (hd := δ_nonneg δ h0 hmono m)
    (n' := k + (m + 1)) (hd' := δ_nonneg δ h0 hmono (m + 1))).symm)

lemma hasDerivAt_vecL (v : VecD β) (k : ℕ) {R₀ : ℝ} (hR₀ : 2 < R₀) (m : ℕ) :
    HasDerivAt (fun R => vecL (h0 := h0) (hmono := hmono) hβ v k R m)
      (v.dc • vecL (h0 := h0) (hmono := hmono) hβ (v.der hβ) k R₀ m) R₀ := by
  have h1 := (hasDerivAt_const R₀ v.c0).prodMk (v.hasDerivAt_vval hβ
    (n := k + m) (hd := δ_nonneg δ h0 hmono m) hR₀)
  refine h1.congr_deriv (Prod.ext ?_ rfl)
  change (0 : ℝ) = v.dc * (v.der hβ).c0
  rw [v.dc_c0]

lemma continuousAt_vecL (v : VecD β) (k : ℕ) {R₀ : ℝ} (hR₀ : 2 < R₀) (m : ℕ) :
    ContinuousAt (fun R => vecL (h0 := h0) (hmono := hmono) hβ v k R m) R₀ :=
  (hasDerivAt_vecL hβ v k hR₀ m).continuousAt

lemma vecL_bound (hδ : 0 < δ 0) (v : VecD β) (k m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ R, 0 ≤ R →
      ‖vecL (h0 := h0) (hmono := hmono) hβ v k R m‖ ≤ K * Real.exp (δ m * R / 2) := by
  have hdm : 0 < δ m := lt_of_lt_of_le hδ (hmono.monotone (Nat.zero_le m))
  obtain ⟨K, hK, hb⟩ := v.vval_bound hβ (n := k + m) (hd := δ_nonneg δ h0 hmono m) hdm
  refine ⟨|v.c0| + K, by positivity, fun R hR => ?_⟩
  have h1 : 1 ≤ Real.exp (δ m * R / 2) := Real.one_le_exp (by positivity)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖v.c0‖ ≤ _
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg v.c0]
  · refine (hb R hR).trans ?_
    nlinarith [abs_nonneg v.c0, Real.exp_pos (δ m * R / 2)]

end VSc

/-! ## 3. The rank-one terms -/

section Terms

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "hdu" m => δ_nonneg (δup δ) (δup_zero δ h0 hmono) (δup_mono δ hmono) m

/-- `∂_s : H^{k+m+1,δ_{m+2}} → H^{k+m,δ_{m+1}}` (with the weight inclusion). -/
def dsWW (k : ℕ) : ScOperator (Ws δ h0 hmono k).shift (Ws δ h0 hmono k) :=
  ofValShSc (fun m => (dsH (k + m) (hdu m)).comp
      (inclH (hdu m) (hdu (m + 1)) le_rfl (hmono.monotone (by omega))))
    fun _ x y h => val_dsH_eq (inclH _ _ le_rfl _ x) (inclH _ _ le_rfl _ y) h

/-- **A rank-one term** `x ↦ [R x]_{ε R/2} · L(v_R)`, with `R x` in the weight `δ_{m+1}`. -/
structure RkD (X Y : ScBanach) where
  ε : ℝ
  hε : |ε| = 1
  k : ℕ
  hk : 1 ≤ k
  R : ScOperator X (Ws δ h0 hmono k)
  v : VecD β
  k' : ℕ
  L : ScOperator (VSc δ h0 hmono k') Y

variable {δ h0 hmono}

lemma hk_m {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : 1 ≤ k + m := le_trans hk (Nat.le_add_right k m)

variable {X Y : ScBanach}

/-- The trace functional `x ↦ [R x]_σ` on level `m`. -/
def RkD.tr (t : RkD δ h0 hmono (β := β) X Y) (σ : ℝ) (m : ℕ) : X m →L[ℝ] ℝ :=
  (trH (hk_m t.hk m) σ).comp (t.R m)

lemma RkD.tr_incl (t : RkD δ h0 hmono (β := β) X Y) (σ : ℝ) (m : ℕ) (x : X (m + 1)) :
    t.tr σ (m + 1) x = t.tr σ m (X.incl m x) := by
  change trH _ σ (t.R (m + 1) x) = trH _ σ (t.R m (X.incl m x))
  rw [← t.R.incl_comm]
  exact trH_eq_of_val _ _ σ rfl

/-- The sc-operator of a rank-one term at the length `R`. -/
def RkD.op (t : RkD δ h0 hmono (β := β) X Y) (R : ℝ) : ScOperator X Y where
  lvl m := (t.tr (t.ε * R / 2) m).smulRight (t.L m (vecL hβ t.v t.k' R m))
  incl_comm m x := by
    change Y.incl m (t.tr (t.ε * R / 2) (m + 1) x • t.L (m + 1) (vecL hβ t.v t.k' R (m + 1))) =
      t.tr (t.ε * R / 2) m (X.incl m x) • t.L m (vecL hβ t.v t.k' R m)
    rw [map_smul, t.L.incl_comm, vecL_incl, t.tr_incl]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open scoped Classical in
/-- **The rank-one family**: `g(p) · t(R(π p))` for `0 < |π p| < 1/2`, and `0` otherwise. -/
def rkFam (π : P →L[ℝ] ℂ) (g : P → ℝ) (t : RkD δ h0 hmono (β := β) X Y) (p : P) :
    ScOperator X Y :=
  if p ∈ omg π then smulSc (g p) (t.op hβ (glLength (π p))) else ScOperator.zeroOp X Y

variable {π : P →L[ℝ] ℂ} {g : P → ℝ} (t : RkD δ h0 hmono (β := β) X Y)

lemma rkFam_of_mem {p : P} (hp : p ∈ omg π) (m : ℕ) (x : X m) :
    rkFam hβ π g t p m x = g p • (t.tr (t.ε * glLength (π p) / 2) m x •
      t.L m (vecL hβ t.v t.k' (glLength (π p)) m)) := by
  simp only [rkFam, if_pos hp]; rfl

lemma rkFam_of_not {p : P} (hp : p ∉ omg π) (m : ℕ) (x : X m) :
    rkFam hβ π g t p m x = 0 := by
  simp only [rkFam, if_neg hp]; rfl

end Terms

/-! ## 4. The bound -/

section Bound

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} (hβ : IsCutoff β) (hδ : 0 < δ 0)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  {X Y : ScBanach} (t : RkD δ h0 hmono (β := β) X Y)
include hδ

/-- The trace against the vector: `|[R x]_{±R/2}| ‖L v_R‖ ≤ K decayB(R) ‖x‖`. -/
lemma rk_core_bound (m : ℕ) : ∃ K, 0 ≤ K ∧ ∀ R, 2 ≤ R → ∀ x : X m,
    ‖t.tr (t.ε * R / 2) m x • t.L m (vecL hβ t.v t.k' R m)‖ ≤ K * decayB δ m R * ‖x‖ := by
  obtain ⟨K₁, hK₁, htr⟩ := trH_abs_le (k := t.k + m)
    (hd := δ_nonneg (δup δ) (δup_zero δ h0 hmono) (δup_mono δ hmono) m) (hk_m t.hk m)
  obtain ⟨K₂, hK₂, hv⟩ := vecL_bound (h0 := h0) (hmono := hmono) hβ hδ t.v t.k' m
  have hΔ : 0 < δ (m + 1) - δ m := sub_pos.2 (hmono (Nat.lt_succ_self m))
  have hdm : 0 ≤ δ m := δ_nonneg δ h0 hmono m
  refine ⟨K₁ * ‖t.R m‖ * (‖t.L m‖ * K₂) * Real.exp (δ (m + 1)), by positivity,
    fun R hR x => ?_⟩
  have hσ : |t.ε * R / 2| = R / 2 := by
    rw [abs_div, abs_mul, t.hε, one_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ R)]; norm_num
  have h1 : |t.tr (t.ε * R / 2) m x| ≤
      K₁ * Real.exp (-(δ (m + 1) * (R / 2 - 1))) * (‖t.R m‖ * ‖x‖) := by
    refine (htr _ _).trans ?_
    rw [hσ]
    exact mul_le_mul_of_nonneg_left ((t.R m).le_opNorm x) (by positivity)
  have h2 : ‖t.L m (vecL hβ t.v t.k' R m)‖ ≤ ‖t.L m‖ * (K₂ * Real.exp (δ m * R / 2)) :=
    (t.L m).le_opNorm_of_le (hv R (by linarith))
  have h3 : Real.exp (-(δ (m + 1) * (R / 2 - 1))) * Real.exp (δ m * R / 2) ≤
      Real.exp (δ (m + 1)) * decayB δ m R := by
    unfold decayB
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  rw [norm_smul, Real.norm_eq_abs]
  calc |t.tr (t.ε * R / 2) m x| * ‖t.L m (vecL hβ t.v t.k' R m)‖
      ≤ (K₁ * Real.exp (-(δ (m + 1) * (R / 2 - 1))) * (‖t.R m‖ * ‖x‖)) *
          (‖t.L m‖ * (K₂ * Real.exp (δ m * R / 2))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = K₁ * ‖t.R m‖ * (‖t.L m‖ * K₂) * ‖x‖ *
          (Real.exp (-(δ (m + 1) * (R / 2 - 1))) * Real.exp (δ m * R / 2)) := by ring
    _ ≤ K₁ * ‖t.R m‖ * (‖t.L m‖ * K₂) * ‖x‖ * (Real.exp (δ (m + 1)) * decayB δ m R) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- **The decay of a rank-one term beats the growth of its coefficient.** -/
theorem rkFam_bound (hg : CoefB π g) (m : ℕ) : ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ p (x : X m),
    ‖rkFam hβ π g t p m x‖ ≤ C * (1 + ‖p‖) ^ N * ‖π p‖ ^ 2 * ‖x‖ := by
  obtain ⟨-, Cg, N, hgb⟩ := hg
  obtain ⟨K, hK, hcore⟩ := rk_core_bound hβ hδ t m
  obtain ⟨C₁, hC₁, hdB⟩ := decayB_exp_le δ hmono m N
  refine ⟨|Cg| * K * C₁, N, by positivity, fun p x => ?_⟩
  by_cases hp : p ∈ omg π
  · rw [rkFam_of_mem hβ t hp, norm_smul]
    have hR : 2 ≤ glLength (π p) := two_le_glLength hp.1 hp.2
    have h2 := hcore _ hR x
    have h3 : ‖g p‖ ≤ |Cg| * (1 + ‖p‖) ^ N * Real.exp ‖π p‖⁻¹ ^ N := by
      rw [Real.norm_eq_abs]
      refine (hgb p hp).trans ?_
      unfold cwt
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity)) (by positivity)
    have h4 := hdB (π p) hp.1
    calc ‖g p‖ * ‖_‖ ≤ (|Cg| * (1 + ‖p‖) ^ N * Real.exp ‖π p‖⁻¹ ^ N) *
          (K * decayB δ m (glLength (π p)) * ‖x‖) :=
          mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      _ = |Cg| * K * (1 + ‖p‖) ^ N * ‖x‖ *
          (Real.exp ‖π p‖⁻¹ ^ N * decayB δ m (glLength (π p))) := by ring
      _ ≤ |Cg| * K * (1 + ‖p‖) ^ N * ‖x‖ * (C₁ * ‖π p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  · rw [rkFam_of_not hβ t hp, norm_zero]; positivity

end Bound

/-! ## 5. Continuity -/

section Cont

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} (hβ : IsCutoff β) (hδ : 0 < δ 0)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  {X Y : ScBanach} (t : RkD δ h0 hmono (β := β) X Y)
include hδ

/-- **Continuity of the rank-one families** on every level. -/
theorem rkFam_famC (hg : CoefB π g) : FamC (ballπ π) (rkFam hβ π g t) := by
  intro m
  rintro ⟨p, x⟩ ⟨hp, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hΩ : p ∈ omg π
  · have hev : (fun q : P × X m => rkFam hβ π g t q.1 m q.2) =ᶠ[𝓝 (p, x)]
        fun q => g q.1 • (t.tr (t.ε * glLength (π q.1) / 2) m q.2 •
          t.L m (vecL hβ t.v t.k' (glLength (π q.1)) m)) := by
      filter_upwards [continuousAt_fst.eventually ((isOpen_omg π).mem_nhds hΩ)] with q hq
      exact rkFam_of_mem hβ t hq m q.2
    refine ContinuousAt.congr ?_ hev.symm
    have hgc : ContinuousAt g p := hg.1.continuousAt ((isOpen_omg π).mem_nhds hΩ)
    have hR : ContinuousAt (fun p' : P => glLength (π p')) p :=
      (continuousAt_glLength hΩ.1).comp π.continuous.continuousAt
    have hR4 : 2 < glLength (π p) := by linarith [four_lt_glLength hΩ.1 hΩ.2]
    have hR' : ContinuousAt (fun q : P × X m => glLength (π q.1)) (p, x) :=
      ContinuousAt.comp (x := (p, x)) (g := fun p' : P => glLength (π p')) hR continuousAt_fst
    have hv : ContinuousAt (fun q : P × X m => vecL hβ t.v t.k' (glLength (π q.1)) m) (p, x) :=
      ContinuousAt.comp (g := fun R => vecL (h0 := h0) (hmono := hmono) hβ t.v t.k' R m)
        (continuousAt_vecL hβ t.v t.k' hR4 m) hR'
    have hpair : ContinuousAt (fun q : P × X m =>
        ((t.ε * glLength (π q.1) / 2, t.R m q.2) :
          ℝ × H (t.k + m) (δ_nonneg (δup δ) (δup_zero δ h0 hmono) (δup_mono δ hmono) m))) (p, x) :=
      ((continuousAt_const.mul hR').div_const 2).prodMk
        ((t.R m).continuous.comp continuous_snd).continuousAt
    have htr := (continuous_trH_joint (hk_m t.hk m)).continuousAt.comp hpair
    have hL := (t.L m).continuous.continuousAt.comp hv
    exact (hgc.comp continuousAt_fst).smul (htr.smul hL)
  · have h0p : π p = 0 := eq_zero_of_not_omg hp hΩ
    obtain ⟨C, N, hC, hb⟩ := rkFam_bound hβ hδ t hg m
    rw [ContinuousAt, rkFam_of_not hβ t hΩ]
    refine squeeze_zero_norm (fun q => hb q.1 q.2) ?_
    have hc : Continuous fun q : P × X m => C * (1 + ‖q.1‖) ^ N * ‖π q.1‖ ^ 2 * ‖q.2‖ := by
      fun_prop
    have := hc.tendsto (p, x)
    simp only [h0p, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul] at this
    exact this

end Cont

/-! ## 6. The derivative family -/

section DerTerms

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {X Y : ScBanach}

/-- `[R ∘ incl x]_σ · L v_R`. -/
def RkD.t0 (t : RkD δ h0 hmono (β := β) X Y) : RkD δ h0 hmono (β := β) X.shift Y :=
  ⟨t.ε, t.hε, t.k, t.hk, t.R.comp (inclSc X), t.v, t.k', t.L⟩

/-- `[∂_s R x]_σ · L v_R`. -/
def RkD.tT (t : RkD δ h0 hmono (β := β) X Y) : RkD δ h0 hmono (β := β) X.shift Y :=
  ⟨t.ε, t.hε, t.k, t.hk, (dsWW δ h0 hmono t.k).comp t.R.shift, t.v, t.k', t.L⟩

/-- `[R ∘ incl x]_σ · L v'_R`. -/
def RkD.tV (t : RkD δ h0 hmono (β := β) X Y) : RkD δ h0 hmono (β := β) X.shift Y :=
  ⟨t.ε, t.hε, t.k, t.hk, t.R.comp (inclSc X), t.v.der hβ, t.k', t.L⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The coefficient `g(q₁) · c · dR(π q₁)(π q₂)`. -/
def cfR (π : P →L[ℝ] ℂ) (g : P → ℝ) (c : ℝ) (q : P × P) : ℝ :=
  g q.1 * (c * glLengthD (π q.1) (π q.2))

/-- **The derivative family** of a rank-one family: three terms one level down. -/
def rkDer (π : P →L[ℝ] ℂ) (g : P → ℝ) (t : RkD δ h0 hmono (β := β) X Y) (q : P × P) :
    ScOperator X.shift Y :=
  let π' := π.comp (ContinuousLinearMap.fst ℝ P P)
  rkFam hβ π' (fun q => fderiv ℝ g q.1 q.2) t.t0 q + rkFam hβ π' (cfR π g (t.ε / 2)) t.tT q +
    rkFam hβ π' (cfR π g t.v.dc) (t.tV hβ) q

end DerTerms

/-! ## 7. The derivative of a rank-one family -/

section Deriv

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} (hβ : IsCutoff β) (hδ : 0 < δ 0)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  {X Y : ScBanach} (t : RkD δ h0 hmono (β := β) X Y)

local notation "hdu" m => δ_nonneg (δup δ) (δup_zero δ h0 hmono) (δup_mono δ hmono) m

lemma rkDer_of_not {q : P × P} (hq : q.1 ∉ omg π) (m : ℕ) (x : X.shift m) :
    rkDer hβ π g t q m x = 0 := by
  have hq' : q ∉ omg (π.comp (ContinuousLinearMap.fst ℝ P P)) := hq
  simp only [rkDer, ScOperator.add_apply, rkFam_of_not _ _ hq', add_zero]

include hδ in
/-- At `π p = 0` the derivative is `0`. -/
lemma rkFam_hasFDerivAt_zero (hg : CoefB π g) {p : P} (hp0 : π p = 0) (m : ℕ)
    (x : X m) : HasFDerivAt (fun p' => rkFam hβ π g t p' m x) (0 : P →L[ℝ] Y m) p := by
  obtain ⟨C, N, hC, hb⟩ := rkFam_bound hβ hδ t hg m
  have hp : p ∉ omg π := fun h => h.1 hp0
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [rkFam_of_not hβ t hp, sub_zero, zero_apply]
  refine IsBigO.trans_isLittleO (g := fun h : P => ‖h‖ ^ 2) ?_ (isLittleO_norm_pow_id one_lt_two)
  refine IsBigO.of_bound (C * (2 + ‖p‖) ^ N * ‖π‖ ^ 2 * ‖x‖) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : P) one_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have e : π (p + h) = π h := by rw [map_add, hp0, zero_add]
  refine (hb (p + h) x).trans ?_
  rw [e, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (1 + ‖p + h‖) ^ N ≤ (2 + ‖p‖) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith [norm_add_le p h]) N
  have h2 : ‖π h‖ ^ 2 ≤ ‖π‖ ^ 2 * ‖h‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (π.le_opNorm h) 2
  calc C * (1 + ‖p + h‖) ^ N * ‖π h‖ ^ 2 * ‖x‖ ≤ C * (2 + ‖p‖) ^ N * (‖π‖ ^ 2 * ‖h‖ ^ 2) * ‖x‖ := by
        gcongr
    _ = _ := by ring

/-- **The derivative in `R`** of `R ↦ [W]_{εR/2} · L(v_R)`, for `R₀ > 2`. -/
lemma hasDerivAt_rk_core (m : ℕ) (W : H (t.k + m + 1) (hdu m)) {R₀ : ℝ} (hR₀ : 2 < R₀) :
    HasDerivAt (fun R => trH (hk_m t.hk m) (t.ε * R / 2)
        (inclH (hdu m) (hdu m) (Nat.le_succ _) le_rfl W) • t.L m (vecL hβ t.v t.k' R m))
      ((t.ε / 2 * trH (hk_m t.hk m) (t.ε * R₀ / 2) (GWMemoir.dsH (t.k + m) (hdu m) W)) •
          t.L m (vecL hβ t.v t.k' R₀ m) +
        trH (hk_m t.hk m) (t.ε * R₀ / 2) (inclH (hdu m) (hdu m) (Nat.le_succ _) le_rfl W) •
          t.L m (t.v.dc • vecL hβ (t.v.der hβ) t.k' R₀ m)) R₀ := by
  have hσ : HasDerivAt (fun R : ℝ => t.ε * R / 2) (t.ε / 2) R₀ := by
    simpa using ((hasDerivAt_id R₀).const_mul t.ε).div_const 2
  have htr := (hasDerivAt_trH (hk_m t.hk m) W (t.ε * R₀ / 2)).comp R₀ hσ
  have hv := (t.L m).hasFDerivAt.comp_hasDerivAt R₀ (hasDerivAt_vecL hβ t.v t.k' hR₀ m)
  refine (htr.smul hv).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [add_comm]
  congr 1
  rw [mul_comm]

/-- **The derivative at a point of `Ω`**, for `x` whose image `R x` lifts to `W` one Sobolev
order up. -/
lemma rk_hasFDerivAt_mem {p : P} (hΩ : p ∈ omg π) (hgd : DifferentiableAt ℝ g p) (m : ℕ)
    (x : X m) (W : H (t.k + m + 1) (hdu m))
    (hJ : t.R m x = inclH (hdu m) (hdu m) (Nat.le_succ _) le_rfl W) :
    ∃ L : P →L[ℝ] Y m, HasFDerivAt (fun p' => rkFam hβ π g t p' m x) L p ∧ ∀ b, L b =
      fderiv ℝ g p b • (trH (hk_m t.hk m) (t.ε * glLength (π p) / 2)
          (inclH (hdu m) (hdu m) (Nat.le_succ _) le_rfl W) •
            t.L m (vecL hβ t.v t.k' (glLength (π p)) m)) +
        (g p * (t.ε / 2 * glLengthD (π p) (π b))) • (trH (hk_m t.hk m)
          (t.ε * glLength (π p) / 2) (GWMemoir.dsH (t.k + m) (hdu m) W) •
            t.L m (vecL hβ t.v t.k' (glLength (π p)) m)) +
        (g p * (t.v.dc * glLengthD (π p) (π b))) • (trH (hk_m t.hk m)
          (t.ε * glLength (π p) / 2) (inclH (hdu m) (hdu m) (Nat.le_succ _) le_rfl W) •
            t.L m (vecL hβ (t.v.der hβ) t.k' (glLength (π p)) m)) := by
  have hR4 : 2 < glLength (π p) := by linarith [four_lt_glLength hΩ.1 hΩ.2]
  have hev : (fun p' => rkFam hβ π g t p' m x) =ᶠ[𝓝 p]
      fun p' => g p' • ((fun R => trH (hk_m t.hk m) (t.ε * R / 2)
        (inclH (hdu m) (hdu m) (Nat.le_succ _) le_rfl W) • t.L m (vecL hβ t.v t.k' R m))
          (glLength (π p'))) := by
    filter_upwards [(isOpen_omg π).mem_nhds hΩ] with p' hp'
    rw [rkFam_of_mem hβ t hp', ← hJ]; rfl
  have hR : HasFDerivAt (fun p' => glLength (π p')) ((glLengthD (π p)).comp π) p :=
    (hasFDerivAt_glLength hΩ.1).comp p π.hasFDerivAt
  have hcore := (hasDerivAt_rk_core hβ t m W hR4).hasFDerivAt.comp p hR
  have hG := hgd.hasFDerivAt.smul hcore
  refine ⟨_, hG.congr_of_eventuallyEq hev, fun b => ?_⟩
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  rw [map_smul]
  module

include hδ in
/-- **The derivative of a rank-one family** is `rkDer`. -/
theorem rkFam_famD (hg : CoefB π g) (hgd : ∀ p ∈ omg π, DifferentiableAt ℝ g p) :
    FamD (ballπ π) (rkFam hβ π g t) (rkDer hβ π g t) := by
  intro m ξ p hp
  by_cases hΩ : p ∈ omg π
  swap
  · refine ⟨0, rkFam_hasFDerivAt_zero hβ hδ t hg (eq_zero_of_not_omg hp hΩ) m _, fun b => ?_⟩
    rw [rkDer_of_not hβ t (q := (p, b)) hΩ]; rfl
  set W : H (t.k + m + 1) (hdu m) := inclH (hdu m) (hdu (m + 1)) le_rfl
    (hmono.monotone (by omega)) (t.R (m + 1) ξ)
  have hJ : t.R m (X.incl m ξ) = inclH (hdu m) (hdu m) (Nat.le_succ _) le_rfl W := by
    apply valCLM_injective
    rw [← t.R.incl_comm]; rfl
  obtain ⟨L, hL, hLb⟩ := rk_hasFDerivAt_mem hβ t hΩ (hgd p hΩ) m _ W hJ
  refine ⟨L, hL, fun b => ?_⟩
  have hq : ((p, b) : P × P) ∈ omg (π.comp (ContinuousLinearMap.fst ℝ P P)) := hΩ
  rw [hLb]
  simp only [rkDer, ScOperator.add_apply, rkFam_of_mem hβ _ hq]
  have e0 : t.t0.tr (t.t0.ε * glLength (π p) / 2) m ξ =
      trH (hk_m t.hk m) (t.ε * glLength (π p) / 2)
        (inclH (hdu m) (hdu m) (Nat.le_succ _) le_rfl W) := by
    change trH _ _ (t.R m (X.incl m ξ)) = _
    rw [hJ]; rfl
  have eT : t.tT.tr (t.tT.ε * glLength (π p) / 2) m ξ =
      trH (hk_m t.hk m) (t.ε * glLength (π p) / 2) (GWMemoir.dsH (t.k + m) (hdu m) W) := rfl
  have eV : (t.tV hβ).tr ((t.tV hβ).ε * glLength (π p) / 2) m ξ =
      trH (hk_m t.hk m) (t.ε * glLength (π p) / 2)
        (inclH (hdu m) (hdu m) (Nat.le_succ _) le_rfl W) := by
    change trH _ _ (t.R m (X.incl m ξ)) = _
    rw [hJ]; rfl
  change _ = fderiv ℝ g p b • (t.t0.tr (t.t0.ε * glLength (π p) / 2) m ξ •
      t.L m (vecL hβ t.v t.k' (glLength (π p)) m)) +
    (g p * (t.ε / 2 * glLengthD (π p) (π b))) • (t.tT.tr (t.tT.ε * glLength (π p) / 2) m ξ •
      t.L m (vecL hβ t.v t.k' (glLength (π p)) m)) +
    (g p * (t.v.dc * glLengthD (π p) (π b))) •
      ((t.tV hβ).tr ((t.tV hβ).ε * glLength (π p) / 2) m ξ •
        t.L m (vecL hβ (t.v.der hβ) t.k' (glLength (π p)) m))
  rw [e0, eT, eV]

/-! ### Terms whose trace already loses one Sobolev order -/

/-- The same term with `R` replaced by `R'`. -/
def RkD.withR (R' : ScOperator X (Ws δ h0 hmono t.k)) : RkD δ h0 hmono (β := β) X Y :=
  ⟨t.ε, t.hε, t.k, t.hk, R', t.v, t.k', t.L⟩

/-- The same term with the vector `v'`. -/
def RkD.withV : RkD δ h0 hmono (β := β) X Y :=
  ⟨t.ε, t.hε, t.k, t.hk, t.R, t.v.der hβ, t.k', t.L⟩

/-- The derivative family of a rank-one family on the same level, when `R x` lifts to `W` with
`R' x = ∂_s W`. -/
def rkDerL (π : P →L[ℝ] ℂ) (g : P → ℝ) (R' : ScOperator X (Ws δ h0 hmono t.k)) (q : P × P) :
    ScOperator X Y :=
  let π' := π.comp (ContinuousLinearMap.fst ℝ P P)
  rkFam hβ π' (fun q => fderiv ℝ g q.1 q.2) t q + rkFam hβ π' (cfR π g (t.ε / 2)) (t.withR R') q +
    rkFam hβ π' (cfR π g t.v.dc) (t.withV hβ) q

include hδ in
/-- **The derivative of a rank-one family on the same level.** -/
theorem rkFam_hasFDerivAt_lossy (hg : CoefB π g) (hgd : ∀ p ∈ omg π, DifferentiableAt ℝ g p)
    (R' : ScOperator X (Ws δ h0 hmono t.k)) {p : P} (hp : p ∈ ballπ π) (m : ℕ) (x : X m)
    (W : H (t.k + m + 1) (hdu m))
    (hJ : t.R m x = inclH (hdu m) (hdu m) (Nat.le_succ _) le_rfl W)
    (hT : R' m x = GWMemoir.dsH (t.k + m) (hdu m) W) :
    ∃ L : P →L[ℝ] Y m, HasFDerivAt (fun p' => rkFam hβ π g t p' m x) L p ∧
      ∀ b, L b = rkDerL hβ t π g R' (p, b) m x := by
  by_cases hΩ : p ∈ omg π
  swap
  · refine ⟨0, rkFam_hasFDerivAt_zero hβ hδ t hg (eq_zero_of_not_omg hp hΩ) m _, fun b => ?_⟩
    have hq' : ((p, b) : P × P) ∉ omg (π.comp (ContinuousLinearMap.fst ℝ P P)) := hΩ
    simp only [rkDerL, ScOperator.add_apply, rkFam_of_not _ _ hq', add_zero]; rfl
  obtain ⟨L, hL, hLb⟩ := rk_hasFDerivAt_mem hβ t hΩ (hgd p hΩ) m x W hJ
  refine ⟨L, hL, fun b => ?_⟩
  have hq : ((p, b) : P × P) ∈ omg (π.comp (ContinuousLinearMap.fst ℝ P P)) := hΩ
  rw [hLb]
  simp only [rkDerL, ScOperator.add_apply, rkFam_of_mem hβ _ hq]
  change _ = fderiv ℝ g p b • (trH (hk_m t.hk m) (t.ε * glLength (π p) / 2) (t.R m x) •
      t.L m (vecL hβ t.v t.k' (glLength (π p)) m)) +
    (g p * (t.ε / 2 * glLengthD (π p) (π b))) • (trH (hk_m t.hk m) (t.ε * glLength (π p) / 2)
      (R' m x) • t.L m (vecL hβ t.v t.k' (glLength (π p)) m)) +
    (g p * (t.v.dc * glLengthD (π p) (π b))) • (trH (hk_m t.hk m) (t.ε * glLength (π p) / 2)
      (t.R m x) • t.L m (vecL hβ (t.v.der hβ) t.k' (glLength (π p)) m))
  rw [hJ, hT]

end Deriv

/-! ## 8. The induction -/

section Ind

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} (hβ : IsCutoff β) (hδ : 0 < δ 0) {Y : ScBanach}

include hδ in
/-- **The rank-one families are in the class `IsScFam n`** when the coefficient is in `Coef n`. -/
theorem isScFam_rkFam (n : ℕ) : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (π : P →L[ℝ] ℂ) {X : ScBanach} (t : RkD δ h0 hmono (β := β) X Y) {g : P → ℝ},
    Coef n P π g → IsScFam n P X Y (ballπ π) (rkFam hβ π g t) := by
  induction n with
  | zero => intro P _ _ π X t g hg; exact rkFam_famC hβ hδ t hg
  | succ n ih =>
    intro P _ _ π X t g hg
    refine ⟨rkFam_famC hβ hδ t hg.coefB, rkDer hβ π g t, rkFam_famD hβ hδ t hg.coefB hg.2.1, ?_⟩
    rw [← ballπ_fst]
    have hg1 : Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P)) (fun q => g q.1) :=
      hg.of_succ.comp_clm (ContinuousLinearMap.fst ℝ P P) rfl
    have hc : ∀ c : ℝ,
        Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P)) (cfR π g c) := fun c =>
      hg1.mul ((Coef.const n _ c).mul (coef_glLengthD n π))
    exact ((ih _ t.t0 hg.2.2).add (ih _ t.tT (hc _))).add (ih _ (t.tV hβ) (hc _))

lemma coef_cfR {n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ}
    {g : P → ℝ} (hg : Coef (n + 1) P π g) (c : ℝ) :
    Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P)) (cfR π g c) :=
  (hg.of_succ.comp_clm (ContinuousLinearMap.fst ℝ P P) rfl).mul
    ((Coef.const n _ c).mul (coef_glLengthD n π))

include hδ in
/-- The same-level derivative families are in the class. -/
theorem isScFam_rkDerL {n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {π : P →L[ℝ] ℂ} {X : ScBanach} (t : RkD δ h0 hmono (β := β) X Y) {g : P → ℝ}
    (hg : Coef (n + 1) P π g) (R' : ScOperator X (Ws δ h0 hmono t.k)) :
    IsScFam n (P × P) X Y (ballπ (π.comp (ContinuousLinearMap.fst ℝ P P))) (rkDerL hβ t π g R') :=
  ((isScFam_rkFam hβ hδ n _ t hg.2.2).add (isScFam_rkFam hβ hδ n _ (t.withR R')
    (coef_cfR hg _))).add (isScFam_rkFam hβ hδ n _ (t.withV hβ) (coef_cfR hg _))

end Ind

end Glue249

end GWMemoir.Neck

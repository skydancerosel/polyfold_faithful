import GWMemoir.SaQFredJVGRows

/-!
# The hat gluing `f(a, η) = (β_a/γ_a) ⊕̂_a η` on the half-cylinder spaces, across `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map `Â(a, u, η)`
(p. 106), (5.61), (5.62) and the proof of Prop 4.12 (pp. 165–168).

The memoir solves (5.61) by `ξ⁺ = A(g(a, u)) · f(a, η)` with
`f(a, η) = (β_a/γ_a) ⊕̂_a η`, `γ_a = β_a² + (1 - β_a)²`, and `f(0, η) = η⁺` (5.62).  With the
total hat gluing `⊕̂_a η = β_a η⁺ + (1 - β_a) η⁻(R - s, ϑ - t)` (the `y` half read in the `y`
coordinates `(R - s, ϑ - t)`, as in `GWMemoir.Neck.reflH`) this is

    f(a, η) = φ(s - R/2) η⁺ + ψ(s - R/2) η⁻(R - s, ϑ - t),

with `φ = F ∘ β`, `ψ = G ∘ β`, `F(y) = y² / (y² + (1 - y)²)`, `G(y) = y (1 - y) / (y² + (1 - y)²)`.
The `y` half `(1 - β_a)/γ_a ⊕̂_a η`, read in the `y` coordinates, is the same formula with the
two halves exchanged, since `φ(-x) = 1 - φ(x)` and `ψ(-x) = ψ(x)`.

* `φ` satisfies the conditions (2.1) on a cut-off (`saQJVH_isCutoff_φ`), so the far family
  `[(1 - φ_R) ·]` of `SaQFredJVCZero.lean` applies to it; `ψ` is carried by `|x| ≤ 1`
  (`saQJVH_ψ_zero`), so `ψ(s - R/2) η⁻(R - s, ϑ - t)` is an order-zero term (`saQJVH_tX`).
* `saQJVH_hatX`, `saQJVH_hatY`: the hat gluing of one coordinate, on `H^{ℓ+m,δ_m} ⊕ H^{ℓ+m,δ_m}`,
  extended by `η⁺` (resp. `η⁻`) at `a = 0`; in the class `IsScFam n` on the disk for every `n`
  (`saQJVH_isScFam_hatX`, `saQJVH_isScFam_hatY`), with the formula above for `0 < |a| < 1/2`
  (`saQJVH_hatX_of_mem`, `saQJVH_hatY_of_mem`) and bounded uniformly in `a`
  (`saQJVH_hatX_unif`, `saQJVH_hatY_unif`).
* `saQJVH_piOp`, `saQJVH_isScFam_pi`: families into a finite product, coordinate by coordinate.
* **`saQJVH_fX`, `saQJVH_fY`**: the hat gluing on `F ⊕ F`, `F = (H^{2+m,δ_m})^{n ⊕ n}`, and
  `saQJVH_fX1`, `saQJVH_fY1` on `F¹ ⊕ F¹`; in the class `IsScFam n` on the disk, `η⁺`
  (resp. `η⁻`) at `a = 0`, bounded uniformly in `a` on every level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The coefficients `β²/γ` and `β (1 - β)/γ` -/

section Coef

/-- `D(y) = y² + (1 - y)²`, so that `γ = D(β)`. -/
def saQJVH_den (y : ℝ) : ℝ := y ^ 2 + (1 - y) ^ 2

lemma saQJVH_den_pos (y : ℝ) : 0 < saQJVH_den y := by
  unfold saQJVH_den; nlinarith [sq_nonneg (2 * y - 1)]

lemma saQJVH_den_one_sub (y : ℝ) : saQJVH_den (1 - y) = saQJVH_den y := by
  unfold saQJVH_den; ring

/-- `F(y) = y² / D(y)`, so that `F(β) = β²/γ`. -/
def saQJVH_F (y : ℝ) : ℝ := y ^ 2 / saQJVH_den y

/-- `G(y) = y (1 - y) / D(y)`, so that `G(β) = β (1 - β)/γ`. -/
def saQJVH_G (y : ℝ) : ℝ := y * (1 - y) / saQJVH_den y

lemma saQJVH_contDiff_den : ContDiff ℝ ∞ saQJVH_den := by
  unfold saQJVH_den; fun_prop

lemma saQJVH_contDiff_F : ContDiff ℝ ∞ saQJVH_F :=
  ContDiff.div (by fun_prop) saQJVH_contDiff_den fun y => (saQJVH_den_pos y).ne'

lemma saQJVH_contDiff_G : ContDiff ℝ ∞ saQJVH_G :=
  ContDiff.div (by fun_prop) saQJVH_contDiff_den fun y => (saQJVH_den_pos y).ne'

lemma saQJVH_F_one_sub (y : ℝ) : saQJVH_F (1 - y) + saQJVH_F y = 1 := by
  unfold saQJVH_F
  rw [saQJVH_den_one_sub, ← add_div, div_eq_one_iff_eq (saQJVH_den_pos y).ne']
  unfold saQJVH_den; ring

lemma saQJVH_G_one_sub (y : ℝ) : saQJVH_G (1 - y) = saQJVH_G y := by
  unfold saQJVH_G
  rw [saQJVH_den_one_sub]; ring

lemma saQJVH_F_one : saQJVH_F 1 = 1 := by
  unfold saQJVH_F saQJVH_den; norm_num

lemma saQJVH_G_zero : saQJVH_G 0 = 0 := by
  unfold saQJVH_G; simp

lemma saQJVH_G_one : saQJVH_G 1 = 0 := by
  unfold saQJVH_G; simp

lemma saQJVH_F_nonneg (y : ℝ) : 0 ≤ saQJVH_F y :=
  div_nonneg (sq_nonneg _) (saQJVH_den_pos y).le

lemma saQJVH_F_le_one (y : ℝ) : saQJVH_F y ≤ 1 := by
  unfold saQJVH_F
  rw [div_le_one (saQJVH_den_pos y)]
  unfold saQJVH_den; nlinarith [sq_nonneg (1 - y)]

/-- `F' = 2 y (1 - y) / D²`. -/
lemma saQJVH_hasDerivAt_F (y : ℝ) :
    HasDerivAt saQJVH_F (2 * y * (1 - y) / saQJVH_den y ^ 2) y := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have e : saQJVH_den = fun y => 2 * (y * y) - 2 * y + 1 := by
    funext y; unfold saQJVH_den; ring
  have h2 : HasDerivAt saQJVH_den (4 * y - 2) y := by
    have := ((((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_mul 2).sub
      ((hasDerivAt_id' y).const_mul 2)).add_const 1
    rw [e]
    exact this.congr_deriv (by ring)
  have hD := saQJVH_den_pos y
  have := h1.div h2 hD.ne'
  refine this.congr_deriv ?_
  have e' : saQJVH_den y = 2 * (y * y) - 2 * y + 1 := by rw [e]
  rw [e']
  rw [e'] at hD
  field_simp
  ring

/-- The coefficient `φ = β²/γ` of `η⁺` in `f(a, η)`, before the translation by `R/2`. -/
def saQJVH_φ (β : ℝ → ℝ) (s : ℝ) : ℝ := saQJVH_F (β s)

/-- The coefficient `ψ = β (1 - β)/γ` of the twisted term of `f(a, η)`. -/
def saQJVH_ψ (β : ℝ → ℝ) (s : ℝ) : ℝ := saQJVH_G (β s)

variable {β : ℝ → ℝ} (hβ : IsCutoff β)
include hβ

/-- On `(-1, 1)` the cut-off takes its values in `(0, 1)`. -/
lemma saQJVH_β_mem {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : β s ∈ Ioo (0 : ℝ) 1 := by
  have hanti : StrictAntiOn β (Icc (-1 : ℝ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hβ.continuous.continuousOn
      fun x hx => by rw [interior_Icc] at hx; exact hβ.deriv_neg x hx
  have hm : s ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hs
  have h1 := hanti ⟨le_rfl, by norm_num⟩ hm hs.1
  have h2 := hanti hm ⟨by norm_num, le_rfl⟩ hs.2
  rw [hβ.one_of_le (-1) le_rfl] at h1
  rw [hβ.zero_of_ge le_rfl] at h2
  exact ⟨h2, h1⟩

/-- **`φ = β²/γ` is a cut-off in the sense of (2.1).** -/
theorem saQJVH_isCutoff_φ : IsCutoff (saQJVH_φ β) where
  smooth := saQJVH_contDiff_F.comp hβ.smooth
  mem s := ⟨saQJVH_F_nonneg _, saQJVH_F_le_one _⟩
  symm s := by
    have e : β (-s) = 1 - β s := by linarith [hβ.symm s]
    simp only [saQJVH_φ, e, saQJVH_F_one_sub]
  one_of_le s hs := by simp only [saQJVH_φ, hβ.one_of_le s hs, saQJVH_F_one]
  deriv_neg s hs := by
    have hb := saQJVH_β_mem hβ hs
    have hd : HasDerivAt β (deriv β s) s :=
      (hβ.smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have h := (saQJVH_hasDerivAt_F (β s)).comp s hd
    have e : deriv (saQJVH_φ β) s =
        2 * β s * (1 - β s) / saQJVH_den (β s) ^ 2 * deriv β s := h.deriv
    rw [e]
    have hpos : 0 < 2 * β s * (1 - β s) / saQJVH_den (β s) ^ 2 := by
      have h1 : 0 < 1 - β s := by linarith [hb.2]
      exact div_pos (mul_pos (mul_pos two_pos hb.1) h1) (pow_pos (saQJVH_den_pos _) 2)
    exact mul_neg_of_pos_of_neg hpos (hβ.deriv_neg s hs)

/-- `ψ` has all derivatives bounded. -/
lemma saQJVH_cbdd_ψ : saQJVA_CBdd (saQJVH_ψ β) :=
  saQJVA_cbdd_Fβ (F := saQJVH_G) hβ saQJVH_contDiff_G

/-- **`ψ` is carried by `|x| < 1`.** -/
lemma saQJVH_ψ_zero {x : ℝ} (hx : 1 ≤ |x|) : saQJVH_ψ β x = 0 := by
  unfold saQJVH_ψ
  rcases le_abs'.1 hx with h | h
  · rw [hβ.one_of_le x h, saQJVH_G_one]
  · rw [hβ.zero_of_ge h, saQJVH_G_zero]

lemma saQJVH_ψ_zero3 {x : ℝ} (hx : 3 ≤ |x|) : saQJVH_ψ β x = 0 :=
  saQJVH_ψ_zero hβ (by linarith)

/-- `ψ(-x) = ψ(x)`. -/
lemma saQJVH_ψ_neg (x : ℝ) : saQJVH_ψ β (-x) = saQJVH_ψ β x := by
  have e : β (-x) = 1 - β x := by linarith [hβ.symm x]
  simp only [saQJVH_ψ, e, saQJVH_G_one_sub]

/-- `φ(-x) = 1 - φ(x)`. -/
lemma saQJVH_φ_neg (x : ℝ) : saQJVH_φ β (-x) = 1 - saQJVH_φ β x := by
  have := (saQJVH_isCutoff_φ hβ).symm x
  linarith

/-- The pointwise identities behind (5.61): `β φ + (1 - β) ψ = β` and
`β ψ + (1 - β) φ(-·) = 1 - β`, `-(1 - β) φ + β ψ = 0`, `-(1 - β) ψ + β φ(-·) = 0`. -/
lemma saQJVH_glue_x (x : ℝ) :
    β x * saQJVH_φ β x + (1 - β x) * saQJVH_ψ β (-x) = β x := by
  rw [saQJVH_ψ_neg hβ]
  unfold saQJVH_φ saQJVH_ψ saQJVH_F saQJVH_G
  have := (saQJVH_den_pos (β x)).ne'
  field_simp
  unfold saQJVH_den; ring

lemma saQJVH_glue_y (x : ℝ) :
    β x * saQJVH_ψ β x + (1 - β x) * saQJVH_φ β (-x) = 1 - β x := by
  rw [saQJVH_φ_neg hβ]
  unfold saQJVH_φ saQJVH_ψ saQJVH_F saQJVH_G
  have := (saQJVH_den_pos (β x)).ne'
  field_simp
  unfold saQJVH_den; ring

lemma saQJVH_anti_x (x : ℝ) :
    -(1 - β x) * saQJVH_φ β x + β x * saQJVH_ψ β (-x) = 0 := by
  rw [saQJVH_ψ_neg hβ]
  unfold saQJVH_φ saQJVH_ψ saQJVH_F saQJVH_G
  have := (saQJVH_den_pos (β x)).ne'
  field_simp
  ring

lemma saQJVH_anti_y (x : ℝ) :
    -(1 - β x) * saQJVH_ψ β x + β x * saQJVH_φ β (-x) = 0 := by
  rw [saQJVH_φ_neg hβ]
  unfold saQJVH_φ saQJVH_ψ saQJVH_F saQJVH_G
  have := (saQJVH_den_pos (β x)).ne'
  field_simp
  unfold saQJVH_den; ring

end Coef

/-! ## 2. The hat gluing of one coordinate, across `a = 0` -/

section One

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (ℓ : ℕ)

local notation "ZZ" => Zs δ h0 hmono ℓ

/-- The twisted term `ψ(s - R/2) η⁻(R - s, ϑ - t)` of the `x` half, an order-zero term. -/
def saQJVH_tX : Term0K δ h0 hmono ((ZZ).prod ZZ) ZZ :=
  ⟨⟨mulMidK (saQJVH_ψ β) fun n => (saQJVH_cbdd_ψ hβ).mult n, lA, lC⟩,
    dec_of_loc δ h0 hmono (loc_mulMidK _ fun _ hs => saQJVH_ψ_zero3 hβ hs) halfShift_AC,
    unif_of_loc δ h0 hmono (loc_mulMidK _ fun _ hs => saQJVH_ψ_zero3 hβ hs) halfShift_AC,
    per_AC _, ℓ, ScOperator.id _,
    (saQJVA_reflSc ℓ δ h0 hmono (0, 0)).comp (sndSc ZZ ZZ)⟩

/-- The twisted term `ψ(s - R/2) η⁺(R - s, ϑ - t)` of the `y` half, in the `y` coordinates. -/
def saQJVH_tY : Term0K δ h0 hmono ((ZZ).prod ZZ) ZZ :=
  ⟨⟨mulMidK (saQJVH_ψ β) fun n => (saQJVH_cbdd_ψ hβ).mult n, lA, lC⟩,
    dec_of_loc δ h0 hmono (loc_mulMidK _ fun _ hs => saQJVH_ψ_zero3 hβ hs) halfShift_AC,
    unif_of_loc δ h0 hmono (loc_mulMidK _ fun _ hs => saQJVH_ψ_zero3 hβ hs) halfShift_AC,
    per_AC _, ℓ, ScOperator.id _,
    (saQJVA_reflSc ℓ δ h0 hmono (0, 0)).comp (fstSc ZZ ZZ)⟩

/-- `-1` on `H^{ℓ+m,δ_m}`. -/
abbrev saQJVH_neg : ScOperator ZZ ZZ := smulSc (-1) (ScOperator.id _)

/-- **The hat gluing, `x` half, one coordinate**:
`(η⁺, η⁻) ↦ η⁺ - [(1 - φ_R) η⁺] + ψ(s - R/2) η⁻(R - s, ϑ - t)` for `0 < |a| < 1/2`, which is
`(β_a/γ_a) ⊕̂_a η`, and `η⁺` at `a = 0`. -/
def saQJVH_hatX (a : ℂ) : ScOperator ((ZZ).prod ZZ) ZZ :=
  fstSc ZZ ZZ +
      (saQJVH_neg δ h0 hmono ℓ).comp
        ((saQJVCZ_N δ h0 hmono (saQJVH_isCutoff_φ hβ) ℓ a).comp (fstSc ZZ ZZ)) +
    fam0K (saQJVH_tX δ h0 hmono hβ ℓ) a

/-- **The hat gluing, `y` half, one coordinate, in the `y` coordinates**:
`(η⁺, η⁻) ↦ η⁻ - [(1 - φ_R) η⁻] + ψ(s - R/2) η⁺(R - s, ϑ - t)` for `0 < |a| < 1/2`, and `η⁻` at
`a = 0`. -/
def saQJVH_hatY (a : ℂ) : ScOperator ((ZZ).prod ZZ) ZZ :=
  sndSc ZZ ZZ +
      (saQJVH_neg δ h0 hmono ℓ).comp
        ((saQJVCZ_N δ h0 hmono (saQJVH_isCutoff_φ hβ) ℓ a).comp (sndSc ZZ ZZ)) +
    fam0K (saQJVH_tY δ h0 hmono hβ ℓ) a

/-- **The `x` hat gluing is in the class `IsScFam n`** on the disk, for every `n`. -/
theorem saQJVH_isScFam_hatX (n : ℕ) :
    IsScFam n ℂ ((ZZ).prod ZZ) ZZ (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (saQJVH_hatX δ h0 hmono hβ ℓ) :=
  ((isScFam_const n _ _).add ((saQJVCZ_isScFam_N n).sandwich _ _)).add
    (isScFam_fam0K (saQJVH_tX δ h0 hmono hβ ℓ) n)

/-- **The `y` hat gluing is in the class `IsScFam n`** on the disk, for every `n`. -/
theorem saQJVH_isScFam_hatY (n : ℕ) :
    IsScFam n ℂ ((ZZ).prod ZZ) ZZ (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (saQJVH_hatY δ h0 hmono hβ ℓ) :=
  ((isScFam_const n _ _).add ((saQJVCZ_isScFam_N n).sandwich _ _)).add
    (isScFam_fam0K (saQJVH_tY δ h0 hmono hβ ℓ) n)

variable {δ h0 hmono hβ ℓ}

/-- At `a = 0` (and outside the disk) the `x` hat gluing is `η⁺`. -/
theorem saQJVH_hatX_of_not {a : ℂ} (ha : a ∉ omgA) (m : ℕ) (x : ((ZZ).prod ZZ) m) :
    saQJVH_hatX δ h0 hmono hβ ℓ a m x = x.1 := by
  rw [saQJVH_hatX, ScOperator.add_apply, ScOperator.add_apply, fam0K_of_not _ ha]
  erw [ScOperator.comp_apply, ScOperator.comp_apply, saQJVCZ_N_of_not ha, map_zero, add_zero,
    add_zero]
  rfl

/-- At `a = 0` (and outside the disk) the `y` hat gluing is `η⁻`. -/
theorem saQJVH_hatY_of_not {a : ℂ} (ha : a ∉ omgA) (m : ℕ) (x : ((ZZ).prod ZZ) m) :
    saQJVH_hatY δ h0 hmono hβ ℓ a m x = x.2 := by
  rw [saQJVH_hatY, ScOperator.add_apply, ScOperator.add_apply, fam0K_of_not _ ha]
  erw [ScOperator.comp_apply, ScOperator.comp_apply, saQJVCZ_N_of_not ha, map_zero, add_zero,
    add_zero]
  rfl

lemma saQJVH_hatX_zero (m : ℕ) (x : ((ZZ).prod ZZ) m) :
    saQJVH_hatX δ h0 hmono hβ ℓ 0 m x = x.1 :=
  saQJVH_hatX_of_not (fun h => h.1 rfl) m x

lemma saQJVH_hatY_zero (m : ℕ) (x : ((ZZ).prod ZZ) m) :
    saQJVH_hatY δ h0 hmono hβ ℓ 0 m x = x.2 :=
  saQJVH_hatY_of_not (fun h => h.1 rfl) m x

/-- **The `x` hat gluing for `0 < |a| < 1/2`**: `φ(s - R/2) η⁺ + ψ(s - R/2) η⁻(R - s, ϑ - t)`,
`(R, ϑ) = (R(a), ϑ(a))`. -/
theorem saQJVH_hatX_of_mem {a : ℂ} (ha : a ∈ omgA) (m : ℕ) (x : ((ZZ).prod ZZ) m) :
    saQJVH_hatX δ h0 hmono hβ ℓ a m x =
      mulHL (fun s => saQJVH_φ β (s - glLength a / 2))
          (((saQJVA_cbdd_β (saQJVH_isCutoff_φ hβ)).shift (glLength a / 2)).mult (ℓ + m)) x.1 +
        mulHL (fun s => saQJVH_ψ β (s - glLength a / 2))
          (((saQJVH_cbdd_ψ hβ).shift (glLength a / 2)).mult (ℓ + m))
          (reflH (glLength a) (glTwist a) x.2) := by
  have e0 : (saQJVH_hatX δ h0 hmono hβ ℓ a m x : H (ℓ + m) (δ_nonneg δ h0 hmono m)) =
      @id (H (ℓ + m) (δ_nonneg δ h0 hmono m)) x.1 + (-1 : ℝ) •
          mulHL (fun s => 1 - saQJVH_φ β (s - glLength a / 2))
            (((saQJVA_cbdd_1β (saQJVH_isCutoff_φ hβ)).shift (glLength a / 2)).mult (ℓ + m)) x.1 +
        stK (mulMidK (saQJVH_ψ β) fun n => (saQJVH_cbdd_ψ hβ).mult n) lA lC (ℓ + m)
          (δ_nonneg δ h0 hmono m) (glLength a, glTwist a) (reflH 0 0 x.2) := by
    rw [saQJVH_hatX, ScOperator.add_apply, ScOperator.add_apply, fam0K_of_mem _ ha]
    erw [ScOperator.comp_apply, ScOperator.comp_apply, saQJVCZ_N_of_mem ha]
    rfl
  have e1 := saQJVCZ_mulHL_one_sub (fun s => saQJVH_φ β (s - glLength a / 2))
    (((saQJVA_cbdd_β (saQJVH_isCutoff_φ hβ)).shift (glLength a / 2)).mult (ℓ + m))
    (((saQJVA_cbdd_1β (saQJVH_isCutoff_φ hβ)).shift (glLength a / 2)).mult (ℓ + m)) x.1
  have e2 := saQJVCZ_twist (saQJVH_ψ β) (fun n => (saQJVH_cbdd_ψ hβ).mult n) (glLength a)
    (glTwist a) (((saQJVH_cbdd_ψ hβ).shift (glLength a / 2)).mult (ℓ + m)) x.2
  rw [e0, e1, e2, neg_one_smul, ← sub_eq_add_neg]
  rfl

/-- **The `y` hat gluing for `0 < |a| < 1/2`**, in the `y` coordinates:
`φ(s - R/2) η⁻ + ψ(s - R/2) η⁺(R - s, ϑ - t)`. -/
theorem saQJVH_hatY_of_mem {a : ℂ} (ha : a ∈ omgA) (m : ℕ) (x : ((ZZ).prod ZZ) m) :
    saQJVH_hatY δ h0 hmono hβ ℓ a m x =
      mulHL (fun s => saQJVH_φ β (s - glLength a / 2))
          (((saQJVA_cbdd_β (saQJVH_isCutoff_φ hβ)).shift (glLength a / 2)).mult (ℓ + m)) x.2 +
        mulHL (fun s => saQJVH_ψ β (s - glLength a / 2))
          (((saQJVH_cbdd_ψ hβ).shift (glLength a / 2)).mult (ℓ + m))
          (reflH (glLength a) (glTwist a) x.1) := by
  have e0 : (saQJVH_hatY δ h0 hmono hβ ℓ a m x : H (ℓ + m) (δ_nonneg δ h0 hmono m)) =
      @id (H (ℓ + m) (δ_nonneg δ h0 hmono m)) x.2 + (-1 : ℝ) •
          mulHL (fun s => 1 - saQJVH_φ β (s - glLength a / 2))
            (((saQJVA_cbdd_1β (saQJVH_isCutoff_φ hβ)).shift (glLength a / 2)).mult (ℓ + m)) x.2 +
        stK (mulMidK (saQJVH_ψ β) fun n => (saQJVH_cbdd_ψ hβ).mult n) lA lC (ℓ + m)
          (δ_nonneg δ h0 hmono m) (glLength a, glTwist a) (reflH 0 0 x.1) := by
    rw [saQJVH_hatY, ScOperator.add_apply, ScOperator.add_apply, fam0K_of_mem _ ha]
    erw [ScOperator.comp_apply, ScOperator.comp_apply, saQJVCZ_N_of_mem ha]
    rfl
  have e1 := saQJVCZ_mulHL_one_sub (fun s => saQJVH_φ β (s - glLength a / 2))
    (((saQJVA_cbdd_β (saQJVH_isCutoff_φ hβ)).shift (glLength a / 2)).mult (ℓ + m))
    (((saQJVA_cbdd_1β (saQJVH_isCutoff_φ hβ)).shift (glLength a / 2)).mult (ℓ + m)) x.2
  have e2 := saQJVCZ_twist (saQJVH_ψ β) (fun n => (saQJVH_cbdd_ψ hβ).mult n) (glLength a)
    (glTwist a) (((saQJVH_cbdd_ψ hβ).shift (glLength a / 2)).mult (ℓ + m)) x.1
  rw [e0, e1, e2, neg_one_smul, ← sub_eq_add_neg]
  rfl

/-- **The `x` hat gluing is bounded uniformly in `a`** on every level. -/
theorem saQJVH_hatX_unif (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a (x : ((ZZ).prod ZZ) m),
    ‖saQJVH_hatX δ h0 hmono hβ ℓ a m x‖ ≤ C * ‖x‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := saQJVCZ_N_unif (δ := δ) (h0 := h0) (hmono := hmono)
    (hβ := saQJVH_isCutoff_φ hβ) (ℓ := ℓ) m
  obtain ⟨C₂, hC₂, h2⟩ := fam0K_unif (saQJVH_tX δ h0 hmono hβ ℓ) m
  refine ⟨1 + C₁ + C₂, by positivity, fun a x => ?_⟩
  have hx1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  rw [saQJVH_hatX, ScOperator.add_apply, ScOperator.add_apply]
  simp only [smulSc, ScOperator.id, neg_one_smul]
  calc ‖fstSc ZZ ZZ m x + -(saQJVCZ_N δ h0 hmono (saQJVH_isCutoff_φ hβ) ℓ a m
          (fstSc ZZ ZZ m x)) + fam0K (saQJVH_tX δ h0 hmono hβ ℓ) a m x‖
      ≤ ‖x.1‖ + C₁ * ‖x.1‖ + C₂ * ‖x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add le_rfl ?_)) (h2 a x))
        rw [norm_neg]; exact h1 a _
    _ ≤ ‖x‖ + C₁ * ‖x‖ + C₂ * ‖x‖ := by gcongr
    _ = (1 + C₁ + C₂) * ‖x‖ := by ring

/-- **The `y` hat gluing is bounded uniformly in `a`** on every level. -/
theorem saQJVH_hatY_unif (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a (x : ((ZZ).prod ZZ) m),
    ‖saQJVH_hatY δ h0 hmono hβ ℓ a m x‖ ≤ C * ‖x‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := saQJVCZ_N_unif (δ := δ) (h0 := h0) (hmono := hmono)
    (hβ := saQJVH_isCutoff_φ hβ) (ℓ := ℓ) m
  obtain ⟨C₂, hC₂, h2⟩ := fam0K_unif (saQJVH_tY δ h0 hmono hβ ℓ) m
  refine ⟨1 + C₁ + C₂, by positivity, fun a x => ?_⟩
  have hx2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
  rw [saQJVH_hatY, ScOperator.add_apply, ScOperator.add_apply]
  simp only [smulSc, ScOperator.id, neg_one_smul]
  calc ‖sndSc ZZ ZZ m x + -(saQJVCZ_N δ h0 hmono (saQJVH_isCutoff_φ hβ) ℓ a m
          (sndSc ZZ ZZ m x)) + fam0K (saQJVH_tY δ h0 hmono hβ ℓ) a m x‖
      ≤ ‖x.2‖ + C₁ * ‖x.2‖ + C₂ * ‖x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add le_rfl ?_)) (h2 a x))
        rw [norm_neg]; exact h1 a _
    _ ≤ ‖x‖ + C₁ * ‖x‖ + C₂ * ‖x‖ := by gcongr
    _ = (1 + C₁ + C₂) * ‖x‖ := by ring

end One

/-! ## 3. Families into a finite product -/

section Pi

variable {ι : Type} [Fintype ι] {F : ι → ScBanach}

/-- `x ↦ (T_i x)_i` as an sc-operator into `∏ F_i`. -/
def saQJVH_piOp {X : ScBanach} (T : ∀ i, ScOperator X (F i)) : ScOperator X (finPiSc F) where
  lvl m := ContinuousLinearMap.pi fun i => T i m
  incl_comm m x := funext fun i => (T i).incl_comm m x

lemma saQJVH_piOp_apply {X : ScBanach} (T : ∀ i, ScOperator X (F i)) (m : ℕ) (x : X m)
    (i : ι) : saQJVH_piOp T m x i = T i m x := rfl

/-- **Families into a finite product**: if every coordinate is in the class `IsScFam n`, so is
`a ↦ (x ↦ (T_i(a) x)_i)`. -/
theorem saQJVH_isScFam_pi {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : ScBanach} {B : Set W} {T : ∀ i, W → ScOperator X (F i)}
    (h : ∀ i, IsScFam n W X (F i) B (T i)) :
    IsScFam n W X (finPiSc F) B (fun a => saQJVH_piOp fun i => T i a) := by
  induction n generalizing W X B T with
  | zero =>
    intro m
    exact continuousOn_pi.2 fun i => h i m
  | succ n ih =>
    have h' := fun i => isScFam_succ_iff.1 (h i)
    choose hC T' hD hT' using h'
    refine ⟨fun m => continuousOn_pi.2 fun i => hC i m,
      fun q => saQJVH_piOp fun i => T' i q, fun m ξ a ha => ?_, ih hT'⟩
    choose L hL hLv using fun i => hD i m ξ a ha
    exact ⟨ContinuousLinearMap.pi L, hasFDerivAt_pi.2 hL, fun b => funext fun i => hLv i b⟩

/-- `(η⁺, η⁻) ↦ (η⁺_i, η⁻_i)`. -/
def saQJVH_pp {Z : ScBanach} (i : ι) :
    ScOperator ((finPiSc fun _ : ι => Z).prod (finPiSc fun _ : ι => Z)) (Z.prod Z) where
  lvl _ := (ContinuousLinearMap.proj i).prodMap (ContinuousLinearMap.proj i)
  incl_comm _ _ := rfl

lemma saQJVH_norm_pp_le {Z : ScBanach} (i : ι) (m : ℕ)
    (x : ((finPiSc fun _ : ι => Z).prod (finPiSc fun _ : ι => Z)) m) :
    ‖saQJVH_pp (Z := Z) i m x‖ ≤ ‖x‖ := by
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · exact (norm_le_pi_norm (x.1 : ∀ _ : ι, Z m) i).trans (norm_fst_le x)
  · exact (norm_le_pi_norm (x.2 : ∀ _ : ι, Z m) i).trans (norm_snd_le x)

/-- `(η⁺, η⁻) ↦ (η⁺_i, η⁻_i)` on the shifted scales. -/
def saQJVH_pp1 {Z : ScBanach} (i : ι) :
    ScOperator ((finPiSc fun _ : ι => Z.shift).prod (finPiSc fun _ : ι => Z.shift))
      (Z.prod Z).shift where
  lvl _ := (ContinuousLinearMap.proj i).prodMap (ContinuousLinearMap.proj i)
  incl_comm _ _ := rfl

lemma saQJVH_norm_pp1_le {Z : ScBanach} (i : ι) (m : ℕ)
    (x : ((finPiSc fun _ : ι => Z.shift).prod (finPiSc fun _ : ι => Z.shift)) m) :
    ‖saQJVH_pp1 (Z := Z) i m x‖ ≤ ‖x‖ := by
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · exact (norm_le_pi_norm (x.1 : ∀ _ : ι, Z (m + 1)) i).trans (norm_fst_le x)
  · exact (norm_le_pi_norm (x.2 : ∀ _ : ι, Z (m + 1)) i).trans (norm_snd_le x)

end Pi

/-! ## 4. The hat gluing on `F ⊕ F` and on `F¹ ⊕ F¹` -/

section HatGS

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "GS" => saQJVB_GS δ h0 hmono E
local notation "GS1" => saQJVF_GS1 δ h0 hmono E
local notation "Z2" => Zs δ h0 hmono 2
local notation "ιE" => Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E)

/-- **The hat gluing `f(a, η) = (β_a/γ_a) ⊕̂_a η` on `F ⊕ F`**, `F = (H^{2+m,δ_m})^{n ⊕ n}`,
coordinate by coordinate; `η⁺` at `a = 0`. -/
def saQJVH_fX (a : ℂ) : ScOperator ((GS).prod GS) GS :=
  saQJVH_piOp fun i =>
    (ScOperator.id Z2).comp ((saQJVH_hatX δ h0 hmono hβ 2 a).comp (saQJVH_pp (Z := Z2) i))

/-- **The `y` half `((1 - β_a)/γ_a) ⊕̂_a η` on `F ⊕ F`**, in the `y` coordinates; `η⁻` at
`a = 0`. -/
def saQJVH_fY (a : ℂ) : ScOperator ((GS).prod GS) GS :=
  saQJVH_piOp fun i =>
    (ScOperator.id Z2).comp ((saQJVH_hatY δ h0 hmono hβ 2 a).comp (saQJVH_pp (Z := Z2) i))

/-- The hat gluing on `F¹ ⊕ F¹`, `x` half. -/
def saQJVH_fX1 (a : ℂ) : ScOperator ((GS1).prod GS1) GS1 :=
  saQJVH_piOp fun i =>
    (ScOperator.id (Z2).shift).comp
      ((saQJVH_hatX δ h0 hmono hβ 2 a).shift.comp (saQJVH_pp1 (Z := Z2) i))

/-- The hat gluing on `F¹ ⊕ F¹`, `y` half. -/
def saQJVH_fY1 (a : ℂ) : ScOperator ((GS1).prod GS1) GS1 :=
  saQJVH_piOp fun i =>
    (ScOperator.id (Z2).shift).comp
      ((saQJVH_hatY δ h0 hmono hβ 2 a).shift.comp (saQJVH_pp1 (Z := Z2) i))

theorem saQJVH_isScFam_fX (n : ℕ) :
    IsScFam n ℂ ((GS).prod GS) GS (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (saQJVH_fX δ h0 hmono hβ) :=
  saQJVH_isScFam_pi fun _ => (saQJVH_isScFam_hatX δ h0 hmono hβ 2 n).sandwich _ _

theorem saQJVH_isScFam_fY (n : ℕ) :
    IsScFam n ℂ ((GS).prod GS) GS (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (saQJVH_fY δ h0 hmono hβ) :=
  saQJVH_isScFam_pi fun _ => (saQJVH_isScFam_hatY δ h0 hmono hβ 2 n).sandwich _ _

theorem saQJVH_isScFam_fX1 (n : ℕ) :
    IsScFam n ℂ ((GS1).prod GS1) GS1 (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (saQJVH_fX1 δ h0 hmono hβ) :=
  saQJVH_isScFam_pi fun _ => (saQJVH_isScFam_hatX δ h0 hmono hβ 2 n).shift.sandwich _ _

theorem saQJVH_isScFam_fY1 (n : ℕ) :
    IsScFam n ℂ ((GS1).prod GS1) GS1 (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (saQJVH_fY1 δ h0 hmono hβ) :=
  saQJVH_isScFam_pi fun _ => (saQJVH_isScFam_hatY δ h0 hmono hβ 2 n).shift.sandwich _ _

variable {δ h0 hmono hβ}

lemma saQJVH_fX_apply (a : ℂ) (m : ℕ) (x : ((GS).prod GS) m) (i : ιE) :
    saQJVH_fX δ h0 hmono hβ a m x i =
      saQJVH_hatX δ h0 hmono hβ 2 a m ((x.1 i, x.2 i) : ((Z2).prod Z2) m) := rfl

lemma saQJVH_fY_apply (a : ℂ) (m : ℕ) (x : ((GS).prod GS) m) (i : ιE) :
    saQJVH_fY δ h0 hmono hβ a m x i =
      saQJVH_hatY δ h0 hmono hβ 2 a m ((x.1 i, x.2 i) : ((Z2).prod Z2) m) := rfl

lemma saQJVH_fX1_apply (a : ℂ) (m : ℕ) (x : ((GS1).prod GS1) m) (i : ιE) :
    saQJVH_fX1 δ h0 hmono hβ a m x i =
      saQJVH_hatX δ h0 hmono hβ 2 a (m + 1) ((x.1 i, x.2 i) : ((Z2).prod Z2) (m + 1)) := rfl

lemma saQJVH_fY1_apply (a : ℂ) (m : ℕ) (x : ((GS1).prod GS1) m) (i : ιE) :
    saQJVH_fY1 δ h0 hmono hβ a m x i =
      saQJVH_hatY δ h0 hmono hβ 2 a (m + 1) ((x.1 i, x.2 i) : ((Z2).prod Z2) (m + 1)) := rfl

/-- At `a = 0`, `f(0, η) = η⁺` (5.62). -/
theorem saQJVH_fX_zero (m : ℕ) (x : ((GS).prod GS) m) : saQJVH_fX δ h0 hmono hβ 0 m x = x.1 :=
  funext fun _ => saQJVH_hatX_zero m _

theorem saQJVH_fY_zero (m : ℕ) (x : ((GS).prod GS) m) : saQJVH_fY δ h0 hmono hβ 0 m x = x.2 :=
  funext fun _ => saQJVH_hatY_zero m _

theorem saQJVH_fX1_zero (m : ℕ) (x : ((GS1).prod GS1) m) :
    saQJVH_fX1 δ h0 hmono hβ 0 m x = x.1 :=
  funext fun _ => saQJVH_hatX_zero (m + 1) _

theorem saQJVH_fY1_zero (m : ℕ) (x : ((GS1).prod GS1) m) :
    saQJVH_fY1 δ h0 hmono hβ 0 m x = x.2 :=
  funext fun _ => saQJVH_hatY_zero (m + 1) _

/-- **The hat gluing on `F ⊕ F` is bounded uniformly in `a`** on every level (5.64). -/
theorem saQJVH_f_unif (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a (x : ((GS).prod GS) m),
    ‖saQJVH_fX δ h0 hmono hβ a m x‖ ≤ C * ‖x‖ ∧ ‖saQJVH_fY δ h0 hmono hβ a m x‖ ≤ C * ‖x‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := saQJVH_hatX_unif (δ := δ) (h0 := h0) (hmono := hmono) (hβ := hβ)
    (ℓ := 2) m
  obtain ⟨C₂, hC₂, h2⟩ := saQJVH_hatY_unif (δ := δ) (h0 := h0) (hmono := hmono) (hβ := hβ)
    (ℓ := 2) m
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun a x => ⟨?_, ?_⟩⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [saQJVH_fX_apply]
    refine (h1 a _).trans (mul_le_mul (le_max_left _ _) (saQJVH_norm_pp_le (Z := Z2) i m x)
      (norm_nonneg _) (le_max_of_le_left hC₁))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [saQJVH_fY_apply]
    refine (h2 a _).trans (mul_le_mul (le_max_right _ _) (saQJVH_norm_pp_le (Z := Z2) i m x)
      (norm_nonneg _) (le_max_of_le_left hC₁))

/-- **The hat gluing on `F¹ ⊕ F¹` is bounded uniformly in `a`** on every level. -/
theorem saQJVH_f1_unif (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a (x : ((GS1).prod GS1) m),
    ‖saQJVH_fX1 δ h0 hmono hβ a m x‖ ≤ C * ‖x‖ ∧
      ‖saQJVH_fY1 δ h0 hmono hβ a m x‖ ≤ C * ‖x‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := saQJVH_hatX_unif (δ := δ) (h0 := h0) (hmono := hmono) (hβ := hβ)
    (ℓ := 2) (m + 1)
  obtain ⟨C₂, hC₂, h2⟩ := saQJVH_hatY_unif (δ := δ) (h0 := h0) (hmono := hmono) (hβ := hβ)
    (ℓ := 2) (m + 1)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun a x => ⟨?_, ?_⟩⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [saQJVH_fX1_apply]
    refine (h1 a _).trans (mul_le_mul (le_max_left _ _) (saQJVH_norm_pp1_le (Z := Z2) i m x)
      (norm_nonneg _) (le_max_of_le_left hC₁))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [saQJVH_fY1_apply]
    refine (h2 a _).trans (mul_le_mul (le_max_right _ _) (saQJVH_norm_pp1_le (Z := Z2) i m x)
      (norm_nonneg _) (le_max_of_le_left hC₁))

end HatGS

end GWMemoir

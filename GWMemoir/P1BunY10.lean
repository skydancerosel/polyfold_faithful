import GWMemoir.P1BunY9
import GWMemoir.Wide257Mult
import GWMemoir.Comp51

/-!
# The hat gluing across a change of the neck, in every Sobolev order

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing
`⊕̂_a`, Theorem 2.50, pp. 49–52), §2.6 (Theorem 2.57, pp. 57–58) and Appendix 5.1 (the maps (M3),
(M4) and Theorem 5.1, pp. 135–147), for the `(0,1)`-forms on the necks.

Theorem 2.57 treats sections, on `H^{3+m,δ_m}` with asymptotic constants.  For the fibres of the
strong bundles the same change of the neck acts on forms: with `⊕̂_b(u, v) = β_b u + (1 - β_b) τ_b v`
the hat gluing, a neck map `φ` acts by `g ↦ (g ∘ φ) · dφ`.  The forms are read on `∂_s`, on
`Z = H^{ℓ+m,δ_m}(ℝ × S¹)` (`ℓ = 2` for the fibres), without asymptotic constants.  This file
gives the two one-sided pieces of the pulled back form as families in the parameters:

  `ω⁺ = ∂_sφ⁺ · (η⁺ ∘ φ⁺)`,  `ω⁻ = ∂_sφ⁻ · (η⁻ ∘ φ⁻)`,

with `η⁺ = ⊕̂_b(u, v)` for `s ≤ R(b)/2 + N` and `η⁻ = τ_b⁻¹ ⊕̂_b(u, v)` for `s ≥ R(b)/2 - N`, for a
number `N` which bounds the displacement of the middle of the neck.  For every cut-off of the
target neck with transition inside both windows, `⊕̂(ω⁺, ω⁻)` is the pull-back of `⊕̂_b(u, v)`.

## Main results

* `p1byW`, `p1byW_isScFam`, `p1byW_val`: the multiplication by `G(s - R/2)` with a shift, on
  `Z`, of any order `ℓ`, as a family in the class `IsScFam n` for every `n`;
* `p1byWP`, `p1byWM`: the one-sided windows `η^±`; **`p1byWP_isScFam`**, **`p1byWM_isScFam`**;
  **`p1byWP_val`**, **`p1byWM_val`**: their values;
* `p1byDs`, `p1byPl`: the pull-back `g ↦ ∂_sφ_i · (g ∘ φ)`, **`p1byPl_isScFam`**, `p1byPl_val`;
* **`p1by_fib_par`**: a family in the class `IsScFam n` for all `n`, at an sc-smooth parameter with
  values in a finite-dimensional space, is a family `P1BvFib`;
* **`p1byNeckP_fib`**, **`p1byNeckM_fib`**: the pieces `ω^±` at an sc-smooth parameter.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Neck.Trans257 GWMemoir.Comp51

noncomputable section

namespace GWMemoir

/-! ## 1. The multiplication-and-shift of order `ℓ` -/

section Wide

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (N : ℕ)

local notation "ZZ" => Zs δ h0 hmono ℓ
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

/-- The order-zero term of the piece `j`. -/
def p1byWT (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hαγ : HalfShift α γ)
    (hper : ∀ M : MidK, StK.Per ⟨M, α, γ⟩) (j : ℕ) : Term0K δ h0 hmono ZZ ZZ :=
  cc257_mkT0 δ h0 hmono (wide257_M hβ hG N j) (wide257_loc_M hβ hG N j) α γ hαγ (hper _) ℓ
    (wide257_T δ h0 hmono ℓ (wide257_ctr N j)) (wide257_T δ h0 hmono ℓ (-wide257_ctr N j))

/-- **`a ↦ (u ↦ G(s - (α c)₁) u(shift))`**, `c = (R(a), ϑ(a))`, on `H^{ℓ+m,δ_m}(ℝ × S¹)`; `0` for
`a = 0`. -/
def p1byW (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hαγ : HalfShift α γ)
    (hper : ∀ M : MidK, StK.Per ⟨M, α, γ⟩) (a : ℂ) : ScOperator ZZ ZZ :=
  wide257_sum (fun j => fam0K (p1byWT ℓ δ h0 hmono hβ hG N α γ hαγ hper j) a) (2 * N + 1)

theorem p1byW_isScFam (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hαγ : HalfShift α γ)
    (hper : ∀ M : MidK, StK.Per ⟨M, α, γ⟩) (n : ℕ) :
    IsScFam n ℂ ZZ ZZ B2 (p1byW ℓ δ h0 hmono hβ hG N α γ hαγ hper) :=
  wide257_isScFam_sum _ (fun _ => isScFam_fam0K _ n) _

lemma p1byW_of_not (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hαγ : HalfShift α γ)
    (hper : ∀ M : MidK, StK.Per ⟨M, α, γ⟩) {a : ℂ} (ha : a ∉ omgA) (m : ℕ) (u : ZZ m) :
    p1byW ℓ δ h0 hmono hβ hG N α γ hαγ hper a m u = 0 := by
  rw [p1byW, wide257_sum_apply]
  simp only [fam0K_of_not _ ha, Finset.sum_const_zero]

/-- **The values** for `0 < |a| < 1/2`. -/
lemma p1byW_val (hG0 : ∀ y, (N : ℝ) ≤ |y| → G y = 0) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hαγ : HalfShift α γ) (hper : ∀ M : MidK, StK.Per ⟨M, α, γ⟩) {a : ℂ} (ha : a ∈ omgA) (m : ℕ)
    (u : H (ℓ + m) (hdm m)) :
    valCLM (ℓ + m) (hdm m) (p1byW ℓ δ h0 hmono hβ hG N α γ hαγ hper a m u) =ᵐ[cyl] fun x =>
      G (x.1 - (α (cc a)).1) * valCLM (ℓ + m) (hdm m) u
        (Neck.shT ((α (cc a)).1 + (γ (cc a)).1) ((α (cc a)).2 + (γ (cc a)).2) x) := by
  have e : p1byW ℓ δ h0 hmono hβ hG N α γ hαγ hper a m u =
      wide257_stK hβ hG N α γ (ℓ + m) (hdm m) (cc a) u := by
    have h1 := wide257_sum_apply
      (fun j => fam0K (p1byWT ℓ δ h0 hmono hβ hG N α γ hαγ hper j) a) (2 * N + 1) m u
    have h2 := wide257_stK_apply hβ hG N α γ (ℓ + m) (hdm m) (cc a) u
    have h3 := Finset.sum_congr (rfl : Finset.range (2 * N + 1) = _) fun j _ =>
      fam0K_of_mem (p1byWT ℓ δ h0 hmono hβ hG N α γ hαγ hper j) ha m u
    exact h1.trans (h3.trans h2.symm)
  rw [e]
  exact wide257_val_stK hβ hG N hG0 α γ (cc a) u

end Wide

/-! ## 2. The windows of the hat gluing -/

section Window

variable (β : ℝ → ℝ) (N : ℕ)

/-- `(1 - β(x)) β(x - N - 1)`: `1 - β(x)` for `x ≤ N`, `0` for `x ≥ N + 2`. -/
def p1byGp (x : ℝ) : ℝ := (1 - β x) * β (x - N - 1)

/-- `β(x) (1 - β(x + N + 1))`: `β(x)` for `x ≥ -N`, `0` for `x ≤ -N - 2`. -/
def p1byGm (x : ℝ) : ℝ := β x * (1 - β (x + N + 1))

variable {β} (hβ : IsCutoff β)

include hβ in
lemma contDiff_p1byGp : ContDiff ℝ ∞ (p1byGp β N) :=
  (contDiff_const.sub hβ.smooth).mul
    (hβ.smooth.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))

include hβ in
lemma contDiff_p1byGm : ContDiff ℝ ∞ (p1byGm β N) :=
  hβ.smooth.mul (contDiff_const.sub
    (hβ.smooth.comp ((contDiff_id.add contDiff_const).add contDiff_const)))

include hβ in
lemma p1byGp_of_le {x : ℝ} (hx : x ≤ N) : p1byGp β N x = 1 - β x := by
  rw [p1byGp, hβ.one_of_le (x - N - 1) (by linarith), mul_one]

include hβ in
lemma p1byGm_of_ge {x : ℝ} (hx : -(N : ℝ) ≤ x) : p1byGm β N x = β x := by
  rw [p1byGm, hβ.zero_of_ge (s := x + N + 1) (by linarith), sub_zero, mul_one]

include hβ in
lemma p1byGp_zero (x : ℝ) (hx : ((N + 2 : ℕ) : ℝ) ≤ |x|) : p1byGp β N x = 0 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  push_cast at hx
  rcases le_abs'.1 hx with h | h
  · rw [p1byGp, hβ.one_of_le x (by linarith), sub_self, zero_mul]
  · rw [p1byGp, hβ.zero_of_ge (s := x - N - 1) (by linarith), mul_zero]

include hβ in
lemma p1byGm_zero (x : ℝ) (hx : ((N + 2 : ℕ) : ℝ) ≤ |x|) : p1byGm β N x = 0 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  push_cast at hx
  rcases le_abs'.1 hx with h | h
  · rw [p1byGm, hβ.one_of_le (x + N + 1) (by linarith), sub_self, mul_zero]
  · rw [p1byGm, hβ.zero_of_ge (s := x) (by linarith), zero_mul]

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "ZZ" => Zs δ h0 hmono ℓ
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

/-- The multiplication by `G⁺(s - R/2)`. -/
abbrev p1byP1 (a : ℂ) : ScOperator ZZ ZZ :=
  p1byW ℓ δ h0 hmono hβ (contDiff_p1byGp N hβ) (N + 2) lA lB halfShift_AB per_AB a

/-- `v ↦ G⁺(s - R/2) v(s - R, t - ϑ)`. -/
abbrev p1byP2 (a : ℂ) : ScOperator ZZ ZZ :=
  p1byW ℓ δ h0 hmono hβ (contDiff_p1byGp N hβ) (N + 2) lA lC halfShift_AC per_AC a

/-- The multiplication by `G⁻(s + R/2)`. -/
abbrev p1byM1 (a : ℂ) : ScOperator ZZ ZZ :=
  p1byW ℓ δ h0 hmono hβ (contDiff_p1byGm N hβ) (N + 2) lD lC halfShift_DC per_DC a

/-- `u ↦ G⁻(s + R/2) u(s + R, t + ϑ)`. -/
abbrev p1byM2 (a : ℂ) : ScOperator ZZ ZZ :=
  p1byW ℓ δ h0 hmono hβ (contDiff_p1byGm N hβ) (N + 2) lD lB halfShift_DB per_DB a

/-- **The `+` window `η⁺ = u - G⁺(s - R/2) u + G⁺(s - R/2) v(s - R, t - ϑ)`**. -/
def p1byWP (a : ℂ) : ScOperator ((ZZ).prod ZZ) ZZ :=
  ((ZZ).prodFstOp ZZ + (smulSc (-1) (ScOperator.id ZZ)).comp
    ((p1byP1 N hβ ℓ δ h0 hmono a).comp ((ZZ).prodFstOp ZZ))) +
    (ScOperator.id ZZ).comp ((p1byP2 N hβ ℓ δ h0 hmono a).comp ((ZZ).prodSndOp ZZ))

/-- **The `-` window `η⁻ = v - G⁻(s + R/2) v + G⁻(s + R/2) u(s + R, t + ϑ)`**. -/
def p1byWM (a : ℂ) : ScOperator ((ZZ).prod ZZ) ZZ :=
  ((ZZ).prodSndOp ZZ + (smulSc (-1) (ScOperator.id ZZ)).comp
    ((p1byM1 N hβ ℓ δ h0 hmono a).comp ((ZZ).prodSndOp ZZ))) +
    (ScOperator.id ZZ).comp ((p1byM2 N hβ ℓ δ h0 hmono a).comp ((ZZ).prodFstOp ZZ))

theorem p1byWP_isScFam (n : ℕ) : IsScFam n ℂ ((ZZ).prod ZZ) ZZ B2 (p1byWP N hβ ℓ δ h0 hmono) :=
  ((isScFam_const n B2 ((ZZ).prodFstOp ZZ)).add
    ((p1byW_isScFam ℓ δ h0 hmono hβ _ _ _ _ _ _ n).sandwich _ _)).add
    ((p1byW_isScFam ℓ δ h0 hmono hβ _ _ _ _ _ _ n).sandwich _ _)

theorem p1byWM_isScFam (n : ℕ) : IsScFam n ℂ ((ZZ).prod ZZ) ZZ B2 (p1byWM N hβ ℓ δ h0 hmono) :=
  ((isScFam_const n B2 ((ZZ).prodSndOp ZZ)).add
    ((p1byW_isScFam ℓ δ h0 hmono hβ _ _ _ _ _ _ n).sandwich _ _)).add
    ((p1byW_isScFam ℓ δ h0 hmono hβ _ _ _ _ _ _ n).sandwich _ _)

lemma p1byWP_apply (a : ℂ) (m : ℕ) (u v : (ZZ) m) :
    p1byWP N hβ ℓ δ h0 hmono a m (u, v) = (u + (-1 : ℝ) • p1byP1 N hβ ℓ δ h0 hmono a m u) +
      p1byP2 N hβ ℓ δ h0 hmono a m v := rfl

lemma p1byWM_apply (a : ℂ) (m : ℕ) (u v : (ZZ) m) :
    p1byWM N hβ ℓ δ h0 hmono a m (u, v) = (v + (-1 : ℝ) • p1byM1 N hβ ℓ δ h0 hmono a m v) +
      p1byM2 N hβ ℓ δ h0 hmono a m u := rfl

lemma p1by_zero_notMem : (0 : ℂ) ∉ omgA := fun h => h.1 rfl

/-- Over `a = 0` the windows are the two components. -/
lemma p1byWP_zero (m : ℕ) (u v : (ZZ) m) :
    p1byWP N hβ ℓ δ h0 hmono 0 m (u, v) = u := by
  rw [p1byWP_apply, p1byP1, p1byP2, p1byW_of_not _ _ _ _ _ _ _ _ _ _ _ p1by_zero_notMem,
    p1byW_of_not _ _ _ _ _ _ _ _ _ _ _ p1by_zero_notMem]
  exact (add_zero _).trans ((congrArg (u + ·) (smul_zero (-1 : ℝ))).trans (add_zero u))

lemma p1byWM_zero (m : ℕ) (u v : (ZZ) m) :
    p1byWM N hβ ℓ δ h0 hmono 0 m (u, v) = v := by
  rw [p1byWM_apply, p1byM1, p1byM2, p1byW_of_not _ _ _ _ _ _ _ _ _ _ _ p1by_zero_notMem,
    p1byW_of_not _ _ _ _ _ _ _ _ _ _ _ p1by_zero_notMem]
  exact (add_zero _).trans ((congrArg (v + ·) (smul_zero (-1 : ℝ))).trans (add_zero v))

lemma p1by_val_add3 {m : ℕ} (u p q : (ZZ) m) :
    valCLM (ℓ + m) (hdm m) ((u + (-1 : ℝ) • p) + q) =ᵐ[cyl] fun x =>
      valCLM (ℓ + m) (hdm m) u x - valCLM (ℓ + m) (hdm m) p x + valCLM (ℓ + m) (hdm m) q x := by
  have e : valCLM (ℓ + m) (hdm m) ((u + (-1 : ℝ) • p) + q) =
      (valCLM (ℓ + m) (hdm m) u - valCLM (ℓ + m) (hdm m) p) + valCLM (ℓ + m) (hdm m) q := by
    have key : ∀ u p q : H (ℓ + m) (hdm m), valCLM (ℓ + m) (hdm m) ((u + (-1 : ℝ) • p) + q) =
        (valCLM (ℓ + m) (hdm m) u - valCLM (ℓ + m) (hdm m) p) + valCLM (ℓ + m) (hdm m) q :=
      fun u p q => by rw [map_add, map_add, map_smul, neg_one_smul, sub_eq_add_neg]
    exact key u p q
  rw [e]
  filter_upwards [Lp.coeFn_add (valCLM (ℓ + m) (hdm m) u - valCLM (ℓ + m) (hdm m) p)
    (valCLM (ℓ + m) (hdm m) q), Lp.coeFn_sub (valCLM (ℓ + m) (hdm m) u)
    (valCLM (ℓ + m) (hdm m) p)] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.sub_apply]

/-- **The `+` window is the hat gluing for `s ≤ R/2 + N`.** -/
theorem p1byWP_val {a : ℂ} (ha : a ∈ omgA) (m : ℕ) (u v : (ZZ) m) :
    ∀ᵐ x ∂cyl, x.1 ≤ glLength a / 2 + N →
      valCLM (ℓ + m) (hdm m) (p1byWP N hβ ℓ δ h0 hmono a m (u, v)) x =
        β (x.1 - glLength a / 2) * valCLM (ℓ + m) (hdm m) u x +
          (1 - β (x.1 - glLength a / 2)) *
            valCLM (ℓ + m) (hdm m) v (Neck.shT (glLength a) (glTwist a) x) := by
  rw [p1byWP_apply]
  filter_upwards [p1by_val_add3 ℓ δ h0 hmono u (p1byP1 N hβ ℓ δ h0 hmono a m u)
      (p1byP2 N hβ ℓ δ h0 hmono a m v),
    p1byW_val ℓ δ h0 hmono hβ (contDiff_p1byGp N hβ) (N + 2) (p1byGp_zero N hβ) lA lB
      halfShift_AB per_AB ha m u,
    p1byW_val ℓ δ h0 hmono hβ (contDiff_p1byGp N hβ) (N + 2) (p1byGp_zero N hβ) lA lC
      halfShift_AC per_AC ha m v, ae_snd_mem] with x h1 h2 h3 h4 hx
  refine h1.trans ?_
  rw [h2, h3]
  simp only [lA_apply, lB_apply, lC_apply, cc, add_neg_cancel, add_zero, zero_add, add_halves]
  rw [cc257_shT_zero h4, p1byGp_of_le N hβ (by linarith)]
  ring

/-- **The `-` window is the hat gluing for `s ≥ R/2 - N`**, in the coordinates `s' = s - R`. -/
theorem p1byWM_val {a : ℂ} (ha : a ∈ omgA) (m : ℕ) (u v : (ZZ) m) :
    ∀ᵐ x ∂cyl, -(glLength a / 2 + N) ≤ x.1 →
      valCLM (ℓ + m) (hdm m) (p1byWM N hβ ℓ δ h0 hmono a m (u, v)) x =
        β (x.1 + glLength a / 2) *
            valCLM (ℓ + m) (hdm m) u (Neck.shT (-glLength a) (-glTwist a) x) +
          (1 - β (x.1 + glLength a / 2)) * valCLM (ℓ + m) (hdm m) v x := by
  rw [p1byWM_apply]
  filter_upwards [p1by_val_add3 ℓ δ h0 hmono v (p1byM1 N hβ ℓ δ h0 hmono a m v)
      (p1byM2 N hβ ℓ δ h0 hmono a m u),
    p1byW_val ℓ δ h0 hmono hβ (contDiff_p1byGm N hβ) (N + 2) (p1byGm_zero N hβ) lD lC
      halfShift_DC per_DC ha m v,
    p1byW_val ℓ δ h0 hmono hβ (contDiff_p1byGm N hβ) (N + 2) (p1byGm_zero N hβ) lD lB
      halfShift_DB per_DB ha m u, ae_snd_mem] with x h1 h2 h3 h4 hx
  refine h1.trans ?_
  rw [h2, h3]
  simp only [lD_apply, lB_apply, lC_apply, cc, neg_add_cancel, add_zero, sub_neg_eq_add]
  rw [cc257_shT_zero h4, p1byGm_of_ge N hβ (by linarith),
    show -(glLength a / 2) + -(glLength a / 2) = -glLength a by ring]
  ring

end Window

/-! ## 3. The pull-back of a form by a family of neck maps -/

section Pull

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {B : Set P}
  {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

/-- **The components of `∂_sψ`**: `∂_sψ₁` for `i = 0`, `∂_sψ₂` for `i = 1`. -/
def p1byDs (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (i : Fin 2) (z : P × (ℝ × ℝ)) : ℝ :=
  (if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
    (_root_.fderiv ℝ (fun y => Ψ (z.1, y)) z.2 (1, 0))

lemma contDiff_p1byDs (hΨ : ContDiff ℝ ∞ Ψ) (i : Fin 2) : ContDiff ℝ ∞ (p1byDs Ψ i) := by
  have e : p1byDs Ψ i = fun z => (if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else
      ContinuousLinearMap.snd ℝ ℝ ℝ) (_root_.fderiv ℝ Ψ z (0, (1, 0))) :=
    funext fun z => by rw [p1byDs, c51_fderiv_slice hΨ z]
  rw [e]
  exact (ContinuousLinearMap.contDiff _).comp
    ((hΨ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

lemma p1byDs_per (hΨ : ∀ p s t, Ψ (p, (s, t + 1)) = Ψ (p, (s, t)) + (0, 1)) (i : Fin 2) (p : P)
    (s t : ℝ) : p1byDs Ψ i (p, (s, t + 1)) = p1byDs Ψ i (p, (s, t)) := by
  have e : (fun y : ℝ × ℝ => Ψ (p, y + (0, 1))) = fun y => Ψ (p, y) + (0, 1) := by
    funext y
    have h := hΨ p y.1 y.2
    rwa [show (y.1, y.2 + 1) = y + ((0 : ℝ), (1 : ℝ)) from Prod.ext (add_zero _).symm rfl] at h
  have h1 : _root_.fderiv ℝ (fun y : ℝ × ℝ => Ψ (p, y)) (s, t + 1) =
      _root_.fderiv ℝ (fun y : ℝ × ℝ => Ψ (p, y)) (s, t) := by
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : ℝ × ℝ => Ψ (p, y)) (x := (s, t))
      ((0 : ℝ), (1 : ℝ))
    rw [e, fderiv_add_const] at h2
    rw [h2]
    congr 1
    exact Prod.ext (add_zero _).symm rfl
  simp only [p1byDs]
  rw [h1]

/-- The conditions of Theorem 5.1 for the coefficient `∂_sψ_i`. -/
lemma p1by_hyp (h : c51_MapHyp B Ψ) (i : Fin 2) : c51_Hyp B (p1byDs Ψ i) Ψ where
  isOpen := h.isOpen
  smooth_b := contDiff_p1byDs h.smooth i
  smooth_Ψ := h.smooth
  per_b := p1byDs_per h.per i
  per_Ψ := h.per
  inj := h.inj
  bdd_b := h.bdd.dirX_vec h.smooth (1, 0) _
  bdd_Ψ := h.bdd
  det := h.det
  disp := h.disp

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "ZZ" => Zs δ h0 hmono ℓ
local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- **`g ↦ ∂_sψ_i · (g ∘ ψ̄)`** on `H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
def p1byPl (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (i : Fin 2) (p : P) : ScOperator ZZ ZZ :=
  c51_core ℓ δ h0 hmono (p1byDs Ψ i) Ψ p

theorem p1byPl_isScFam [FiniteDimensional ℝ P] (h : c51_MapHyp B Ψ) (i : Fin 2) (n : ℕ) :
    IsScFam n P ZZ ZZ B (p1byPl ℓ δ h0 hmono Ψ i) :=
  c51_isScFam ℓ δ h0 hmono n (p1by_hyp h i)

lemma p1byPl_val (h : c51_MapHyp B Ψ) (i : Fin 2) {p : P} (hp : p ∈ B) (m : ℕ)
    (g : H (ℓ + m) (hdm m)) :
    valCLM (ℓ + m) (hdm m) (p1byPl ℓ δ h0 hmono Ψ i p m g) =ᵐ[cyl] fun x =>
      p1byDs Ψ i (p, x) * valCLM (ℓ + m) (hdm m) g (c51_bar (fun y => Ψ (p, y)) x) :=
  c51_coeFn_opH ((p1by_hyp h i).ok hp) g

/-- `ψ̄` preserves the null sets. -/
lemma p1by_quasi (h : c51_MapHyp B Ψ) {p : P} (hp : p ∈ B) :
    Measure.QuasiMeasurePreserving (c51_bar fun y => Ψ (p, y)) cyl cyl := by
  obtain ⟨c, M, hψ⟩ := (p1by_hyp h 0).cond hp
  exact c51_quasi hψ

end Pull

/-! ## 4. Families at an sc-smooth parameter -/

section Par

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W X Y : ScBanach} {G : Set ((parDom V W) 0)}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **A family in the class `IsScFam n` for all `n` at an sc-smooth parameter** is a family of
fibre maps, sc-smooth with its `[1]`-part. -/
theorem p1by_fib_par (hG : IsOpen G) {B : Set P} (hB : IsOpen B) {T : P → ScOperator X Y}
    (hT : ∀ n, IsScFam n P X Y B T) {κ : (parDom V W) 0 → P}
    (hκ : IsScSmooth (F := ScBanach.const P) G κ) (hm : MapsTo κ G B) :
    P1BvFib G fun q => (T (κ q) 0 : X 0 →L[ℝ] Y 0) := by
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  have hf : IsScSmooth (E := parDom V W) (F := parDom P W) G fun q => (κ q, q.2) :=
    hκ.scPair hGd (((ScBanach.const V).prodSndOp W).isScSmooth hGd)
  have hB' : IsOpen {p : (parDom P W) 0 | p.1 ∈ B} := hB.preimage continuous_fst
  exact p1by_fib_pre hG hB' hf (fun q hq => hm hq)
    (P1BvFib.fam (W := W) hB' hB hT fun u hu => hu)

variable (N : ℕ) {β : ℝ → ℝ} (hβ : IsCutoff β) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

local notation "ZZ" => Zs δ h0 hmono ℓ

/-- **The `+` piece `ω⁺ = ∂_sψ_i · (η⁺ ∘ ψ̄)`** at the source gluing parameter `b` and the neck
parameter `κ`. -/
def p1byNeckP (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (i : Fin 2) (b : ℂ) (κ : P) :
    ((ZZ).prod ZZ) 0 →L[ℝ] (ZZ) 0 :=
  (p1byPl ℓ δ h0 hmono Ψ i κ 0).comp (p1byWP N hβ ℓ δ h0 hmono b 0)

/-- **The `-` piece `ω⁻ = ∂_sψ_i · (η⁻ ∘ ψ̄)`**. -/
def p1byNeckM (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (i : Fin 2) (b : ℂ) (κ : P) :
    ((ZZ).prod ZZ) 0 →L[ℝ] (ZZ) 0 :=
  (p1byPl ℓ δ h0 hmono Ψ i κ 0).comp (p1byWM N hβ ℓ δ h0 hmono b 0)

/-- **The `+` piece is sc-smooth with its `[1]`-part**, across `b = 0`. -/
theorem p1byNeckP_fib (hG : IsOpen G) (h : c51_MapHyp B Ψ) (i : Fin 2)
    {b : (parDom V W) 0 → ℂ} (hb : IsScSmooth (F := ScBanach.const ℂ) G b)
    (hb2 : ∀ q ∈ G, ‖b q‖ < 1 / 2) {κ : (parDom V W) 0 → P}
    (hκ : IsScSmooth (F := ScBanach.const P) G κ) (hm : MapsTo κ G B) :
    P1BvFib (X := (ZZ).prod ZZ) (Y := ZZ) G fun q => p1byNeckP N hβ ℓ δ h0 hmono Ψ i (b q) (κ q) :=
  (p1by_fib_par hG h.isOpen (p1byPl_isScFam ℓ δ h0 hmono h i) hκ hm).comp hG
    (p1by_fib_par hG (isOpen_ballπ _) (p1byWP_isScFam N hβ ℓ δ h0 hmono) hb hb2)

/-- **The `-` piece is sc-smooth with its `[1]`-part**, across `b = 0`. -/
theorem p1byNeckM_fib (hG : IsOpen G) (h : c51_MapHyp B Ψ) (i : Fin 2)
    {b : (parDom V W) 0 → ℂ} (hb : IsScSmooth (F := ScBanach.const ℂ) G b)
    (hb2 : ∀ q ∈ G, ‖b q‖ < 1 / 2) {κ : (parDom V W) 0 → P}
    (hκ : IsScSmooth (F := ScBanach.const P) G κ) (hm : MapsTo κ G B) :
    P1BvFib (X := (ZZ).prod ZZ) (Y := ZZ) G fun q => p1byNeckM N hβ ℓ δ h0 hmono Ψ i (b q) (κ q) :=
  (p1by_fib_par hG h.isOpen (p1byPl_isScFam ℓ δ h0 hmono h i) hκ hm).comp hG
    (p1by_fib_par hG (isOpen_ballπ _) (p1byWM_isScFam N hβ ℓ δ h0 hmono) hb hb2)

/-- **The values of the `+` piece** for `b ≠ 0`: the pull-back of the hat gluing, where `ψ` maps
into `s ≤ R(b)/2 + N`. -/
theorem p1byNeckP_val (h : c51_MapHyp B Ψ) (i : Fin 2) {b : ℂ} (hb : b ∈ omgA) {κ : P}
    (hκ : κ ∈ B) (u v : (ZZ) 0) :
    ∀ᵐ x ∂cyl, (c51_bar (fun y => Ψ (κ, y)) x).1 ≤ glLength b / 2 + N →
      valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) (p1byNeckP N hβ ℓ δ h0 hmono Ψ i b κ (u, v)) x =
        p1byDs Ψ i (κ, x) *
          (β ((c51_bar (fun y => Ψ (κ, y)) x).1 - glLength b / 2) *
              valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) u (c51_bar (fun y => Ψ (κ, y)) x) +
            (1 - β ((c51_bar (fun y => Ψ (κ, y)) x).1 - glLength b / 2)) *
              valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) v
                (Neck.shT (glLength b) (glTwist b) (c51_bar (fun y => Ψ (κ, y)) x))) := by
  filter_upwards [p1byPl_val ℓ δ h0 hmono h i hκ 0 (p1byWP N hβ ℓ δ h0 hmono b 0 (u, v)),
    (p1by_quasi h hκ).ae (p1byWP_val N hβ ℓ δ h0 hmono hb 0 u v)] with x h1 h2 hx
  refine h1.trans ?_
  rw [h2 hx]

/-- **The values of the `-` piece** for `b ≠ 0`, where `ψ` maps into `s' ≥ -(R(b)/2 + N)`. -/
theorem p1byNeckM_val (h : c51_MapHyp B Ψ) (i : Fin 2) {b : ℂ} (hb : b ∈ omgA) {κ : P}
    (hκ : κ ∈ B) (u v : (ZZ) 0) :
    ∀ᵐ x ∂cyl, -(glLength b / 2 + N) ≤ (c51_bar (fun y => Ψ (κ, y)) x).1 →
      valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) (p1byNeckM N hβ ℓ δ h0 hmono Ψ i b κ (u, v)) x =
        p1byDs Ψ i (κ, x) *
          (β ((c51_bar (fun y => Ψ (κ, y)) x).1 + glLength b / 2) *
              valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) u
                (Neck.shT (-glLength b) (-glTwist b) (c51_bar (fun y => Ψ (κ, y)) x)) +
            (1 - β ((c51_bar (fun y => Ψ (κ, y)) x).1 + glLength b / 2)) *
              valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) v (c51_bar (fun y => Ψ (κ, y)) x)) := by
  filter_upwards [p1byPl_val ℓ δ h0 hmono h i hκ 0 (p1byWM N hβ ℓ δ h0 hmono b 0 (u, v)),
    (p1by_quasi h hκ).ae (p1byWM_val N hβ ℓ δ h0 hmono hb 0 u v)] with x h1 h2 hx
  refine h1.trans ?_
  rw [h2 hx]

/-- **The values over `b = 0`**: `ω⁺ = ∂_sψ · (u ∘ ψ̄)`. -/
theorem p1byNeckP_val_zero (h : c51_MapHyp B Ψ) (i : Fin 2) {κ : P} (hκ : κ ∈ B)
    (u v : (ZZ) 0) :
    valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) (p1byNeckP N hβ ℓ δ h0 hmono Ψ i 0 κ (u, v)) =ᵐ[cyl]
      fun x => p1byDs Ψ i (κ, x) *
        valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) u (c51_bar (fun y => Ψ (κ, y)) x) := by
  have e : p1byNeckP N hβ ℓ δ h0 hmono Ψ i 0 κ (u, v) = p1byPl ℓ δ h0 hmono Ψ i κ 0 u :=
    congrArg (p1byPl ℓ δ h0 hmono Ψ i κ 0) (p1byWP_zero N hβ ℓ δ h0 hmono 0 u v)
  rw [e]
  exact p1byPl_val ℓ δ h0 hmono h i hκ 0 u

/-- **The values over `b = 0`**: `ω⁻ = ∂_sψ · (v ∘ ψ̄)`. -/
theorem p1byNeckM_val_zero (h : c51_MapHyp B Ψ) (i : Fin 2) {κ : P} (hκ : κ ∈ B)
    (u v : (ZZ) 0) :
    valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) (p1byNeckM N hβ ℓ δ h0 hmono Ψ i 0 κ (u, v)) =ᵐ[cyl]
      fun x => p1byDs Ψ i (κ, x) *
        valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) v (c51_bar (fun y => Ψ (κ, y)) x) := by
  have e : p1byNeckM N hβ ℓ δ h0 hmono Ψ i 0 κ (u, v) = p1byPl ℓ δ h0 hmono Ψ i κ 0 v :=
    congrArg (p1byPl ℓ δ h0 hmono Ψ i κ 0) (p1byWM_zero N hβ ℓ δ h0 hmono 0 u v)
  rw [e]
  exact p1byPl_val ℓ δ h0 hmono h i hκ 0 v

end Par

end GWMemoir

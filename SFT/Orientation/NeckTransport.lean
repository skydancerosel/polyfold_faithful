import SFT.Orientation.CylinderRotation
import SFT.Orientation.StabNeck

/-!
# Three loops on the cylinder: the transport of orientations when the neck becomes long

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5, and *Polyfold and Fredholm Theory*, §6.4–6.6; the gluing of orientations is that of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, and Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*.

`D_Z = ∂_s + J ∂_t + Z(s,t)` from `H^{k+1,δ}(ℝ × S¹, ℝⁿ)` to `H^{k,δ}`, `δ > 0`. `Z₁ = Z₀` for `s ≥ 1`, `Z₂ = Z₀` for `s ≤ -1`, `Z₀` does not depend on `s`, and `D_{Z₀}` is an isomorphism: a trajectory of `Z₁` from the first loop to the second one, a
trajectory of `Z₂` from the second loop to the third one. `glZ R` is the glued coefficient on the cylinder with a neck of length `2R`: `Z₁(s + R, t)` for `s ≤ 0`, `Z₂(s - R, t)` for `s ≥ 0`.

The operator `fillOp R` on the fixed space is the conjugate of `D_{glZ R} ⊕ D_{Z₀}` by the total gluing map `(u₁, u₂) ↦ (⊕_R u, ⊖_R u)`; for `R = ∞` it is `D_{Z₁} ⊕ D_{Z₂}`. This is the filled operator of polyfold theory. It converges only strongly.

* `fillOp_apply`: `fillOp R = D_{Z₁} ⊕ D_{Z₂} + κ_R`, `κ_R (u₁, u₂) = (θ'(s - R) u₂(s - 2R), -θ'(s + R) u₁(s + 2R))`.
* **`neck_transport`**: for every stabilization of `D_{Z₁} ⊕ D_{Z₂}` and all large `R`: the operator `fillOp R` is stabilized by the same data, and the transport of `r₁ ⊕ r₂` along `R → ∞` is `glueOr r₁ r₂ ⊕ (1 ⊗ 1*)`. There is no sign.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {n k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-! ## 1. The coefficients -/

/-- **Two operators which agree with the same operator `Z₀`, independent of `s`, on the two sides of a neck.** -/
structure NeckCoef (Z₁ Z₂ Z₀ : Fin n → Fin n → ℝ × ℝ → ℝ) : Prop where
  h₁ : IsCoefMat Z₁
  h₂ : IsCoefMat Z₂
  h₀ : IsCoefMat Z₀
  right : ∀ i l x, 1 ≤ x.1 → Z₁ i l x = Z₀ i l x
  left : ∀ i l x, x.1 ≤ -1 → Z₂ i l x = Z₀ i l x
  const : ∀ i l s s' t, Z₀ i l (s, t) = Z₀ i l (s', t)

variable {Z₁ Z₂ Z₀ : Fin n → Fin n → ℝ × ℝ → ℝ}

/-- **The glued coefficient** `Z₁(s + R, t) + Z₂(s - R, t) - Z₀(t)`. -/
def glZ (Z₁ Z₂ Z₀ : Fin n → Fin n → ℝ × ℝ → ℝ) (R : ℝ) (i l : Fin n) (x : ℝ × ℝ) : ℝ := shZ (-R) Z₁ i l x + shZ R Z₂ i l x + -1 * Z₀ i l x

namespace NeckCoef

variable (c : NeckCoef Z₁ Z₂ Z₀)
include c

theorem shZ_const (a : ℝ) : shZ a Z₀ = Z₀ := funext fun i => funext fun l => funext fun _ => c.const i l _ _ _

theorem isCoef_glZ (R : ℝ) : IsCoefMat (glZ Z₁ Z₂ Z₀ R) := fun i l => ((isCoef_shZ (-R) c.h₁ i l).add (isCoef_shZ R c.h₂ i l)).add ((IsCoef.const (-1)).mul (c.h₀ i l))

theorem shZ₁ {R : ℝ} (i l : Fin n) {x : ℝ × ℝ} (h : 1 ≤ x.1 + R) : shZ (-R) Z₁ i l x = Z₀ i l x := by
  rw [shZ, c.right i l _ (by change 1 ≤ x.1 - -R; linarith)]; exact c.const i l _ _ _

theorem shZ₂ {R : ℝ} (i l : Fin n) {x : ℝ × ℝ} (h : x.1 - R ≤ -1) : shZ R Z₂ i l x = Z₀ i l x := by
  rw [shZ, c.left i l _ h]; exact c.const i l _ _ _

/-- The glued coefficient on the left part. -/
theorem glZ_left {R : ℝ} (i l : Fin n) {x : ℝ × ℝ} (h : x.1 - R ≤ -1) : glZ Z₁ Z₂ Z₀ R i l x = shZ (-R) Z₁ i l x := by rw [glZ, c.shZ₂ i l h]; ring

/-- The glued coefficient on the right part. -/
theorem glZ_right {R : ℝ} (i l : Fin n) {x : ℝ × ℝ} (h : 1 ≤ x.1 + R) : glZ Z₁ Z₂ Z₀ R i l x = shZ R Z₂ i l x := by rw [glZ, c.shZ₁ i l h]; ring

theorem isMatch {R : ℝ} (hR : 2 ≤ R) : Match 1 (shZ (-R) Z₁) (shZ R Z₂) (glZ Z₁ Z₂ Z₀ R) Z₀ where
  c₁ i l x := by
    rcases le_total 1 x.1 with h | h
    · rw [csA_one_right h, zero_mul]
    · rw [c.glZ_left i l (by linarith), sub_self, mul_zero]
  s₁ i l x := by
    rcases le_total x.1 (-1) with h | h
    · rw [snA_one_left 1 h, zero_mul]
    · rw [c.shZ₁ i l (by linarith), sub_self, mul_zero]
  s₂ i l x := by
    rcases le_total x.1 (-1) with h | h
    · rw [snA_one_left 1 h, zero_mul]
    · rw [c.glZ_right i l (by linarith), sub_self, mul_zero]
  c₂ i l x := by
    rcases le_total 1 x.1 with h | h
    · rw [csA_one_right h, zero_mul]
    · rw [c.shZ₂ i l (by linarith), sub_self, mul_zero]

end NeckCoef

theorem match_self (τ : ℝ) (Z₀ : Fin n → Fin n → ℝ × ℝ → ℝ) : Match τ Z₀ Z₀ Z₀ Z₀ := by constructor <;> intros <;> rw [sub_self, mul_zero]

/-! ## 2. The cut-off maps and the operators -/

theorem cut_compact {J' : Fin n → Fin n → ℝ} {χ q : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (hq : ∀ l, Mult l q) (hd : ∀ s, HasDerivAt χ (q s) s) (hq0 : ∀ s, 1 < |s| → q s = 0) {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} (h : IsCoefMat Z) (h' : IsCoefMat Z') (a : ℝ)
    (e : ∀ i l x, χ x.1 * (Z i l x - shZ a Z' i l x) = 0) :
    IsCompactOperator ((dOp k hδ J' Z h).comp (cutN n (k + 1) hδ χ hχ ∘L (shN n (k + 1) hδ a : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H (k + 1) hδ))) - (cutN n k hδ χ hχ ∘L (shN n k hδ a : (Fin n → H k hδ) →L[ℝ] (Fin n → H k hδ))).comp (dOp k hδ J' Z' h')) := by
  have h1 : IsCompactOperator ((cutN n k hδ q hq ∘L lowN n k hδ) ∘L (shN n (k + 1) hδ a : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H (k + 1) hδ))) := (isCompact_cutN_low (n := n) (k := k) (hδ := hδ) hq hq0).comp_clm _
  refine cast (congrArg (fun K : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ) => IsCompactOperator K) (ContinuousLinearMap.ext fun u => ?_)) h1
  change cutN n k hδ q hq (lowN n k hδ (shN n (k + 1) hδ a u)) = dOp k hδ J' Z h (cutN n (k + 1) hδ χ hχ (shN n (k + 1) hδ a u)) - cutN n k hδ χ hχ (shN n k hδ a (dOp k hδ J' Z' h' u))
  rw [dOp_cut hχ hq hd h (isCoef_shZ a h') e, shN_dOp, add_sub_cancel_left]

section Main

variable {J' : Fin n → Fin n → ℝ} (c : NeckCoef Z₁ Z₂ Z₀)

/-- **The cut-off maps agree with the operators up to compact operators.** -/
theorem spliceCpt_neck {R : ℝ} (hR : 2 ≤ R) (F₁ : (dOp k hδ J' Z₁ c.h₁).IsFredholm) (F₂ : (dOp k hδ J' Z₂ c.h₂).IsFredholm) (F₃ : (dOp k hδ J' (glZ Z₁ Z₂ Z₀ R) (c.isCoef_glZ R)).IsFredholm) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) :
    SpliceCpt (neckS n (k + 1) hδ 1 R) (neckS n k hδ 1 R) ⟨_, F₁⟩ ⟨_, F₂⟩ ⟨_, F₃⟩ ⟨_, F₀⟩ := by
  have m := c.isMatch hR
  have z1 : ∀ s, 1 < |s| → -(1 * dAng s * snA 1 s) = 0 := fun s hs => by rw [dAng_zero hs]; ring
  have z2 : ∀ s, 1 < |s| → 1 * dAng s * csA 1 s = 0 := fun s hs => by rw [dAng_zero hs]; ring
  have neg : ∀ {a b c : ℝ}, a * (b - c) = 0 → a * (c - b) = 0 := fun h => by linear_combination -h
  exact ⟨cut_compact (mult_csA 1) (mult_dcsA 1) (hasDerivAt_csA 1) z1 _ _ (-R) fun i l x => neg (m.c₁ i l x), cut_compact (mult_snA 1) (mult_dsnA 1) (hasDerivAt_snA 1) z2 _ _ R fun i l x => neg (m.s₂ i l x),
    cut_compact (mult_snA 1) (mult_dsnA 1) (hasDerivAt_snA 1) z2 _ _ (-R) fun i l x => neg (m.s₁ i l x), cut_compact (mult_csA 1) (mult_dcsA 1) (hasDerivAt_csA 1) z1 _ _ R fun i l x => neg (m.c₂ i l x)⟩

/-- **The filled operator** on the fixed space: `D_{glZ R} ⊕ D_{Z₀}` conjugated by the total gluing maps. -/
def fillOp (R : ℝ) (F₃ : (dOp k hδ J' (glZ Z₁ Z₂ Z₀ R) (c.isCoef_glZ R)).IsFredholm) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) : FredholmOp (P n (k + 1) hδ) (P n k hδ) :=
  conjOp (neckS n (k + 1) hδ 1 R).hat.symm (neckS n k hδ 1 R).hat.symm (prodOp ⟨_, F₃⟩ ⟨_, F₀⟩)

theorem fillOp_hat (R : ℝ) (F₃ : (dOp k hδ J' (glZ Z₁ Z₂ Z₀ R) (c.isCoef_glZ R)).IsFredholm) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) (u : P n (k + 1) hδ) :
    (prodOp (⟨_, F₃⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 ((neckS n (k + 1) hδ 1 R).hat u) = (neckS n k hδ 1 R).hat ((fillOp c R F₃ F₀).1 u) := by
  have h := conjOp_spec (neckS n (k + 1) hδ 1 R).hat.symm (neckS n k hδ 1 R).hat.symm (prodOp (⟨_, F₃⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)) ((neckS n (k + 1) hδ 1 R).hat u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact ((neckS n k hδ 1 R).hat.apply_symm_apply _).symm.trans (congrArg _ h.symm)

/-- The pair of operators under the shift to the middle of the neck. -/
theorem pair_B (R : ℝ) {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} (h : IsCoefMat Z) (h' : IsCoefMat Z') (u : P n (k + 1) hδ) :
    B n k hδ R (dOp k hδ J' Z h u.1, dOp k hδ J' Z' h' u.2) = (dOp k hδ J' (shZ (-R) Z) (isCoef_shZ (-R) h) (B n (k + 1) hδ R u).1, dOp k hδ J' (shZ R Z') (isCoef_shZ R h') (B n (k + 1) hδ R u).2) :=
  Prod.ext (shN_dOp (-R) h u.1) (shN_dOp R h' u.2)

/-- **The filled operator is `D_{Z₁} ⊕ D_{Z₂} + κ_R`.** -/
theorem fillOp_apply {R : ℝ} (hR : 2 ≤ R) (F₁ : (dOp k hδ J' Z₁ c.h₁).IsFredholm) (F₂ : (dOp k hδ J' Z₂ c.h₂).IsFredholm) (F₃ : (dOp k hδ J' (glZ Z₁ Z₂ Z₀ R) (c.isCoef_glZ R)).IsFredholm) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm)
    (u : P n (k + 1) hδ) : (fillOp c R F₃ F₀).1 u = (prodOp (⟨_, F₁⟩ : FredholmOp _ _) (⟨_, F₂⟩ : FredholmOp _ _)).1 u + loc R (kap₀ n k hδ) u := by
  obtain ⟨w, rfl⟩ := (neckS n (k + 1) hδ 1 R).hat.symm.surjective u
  have h1 : (fillOp c R F₃ F₀).1 ((neckS n (k + 1) hδ 1 R).hat.symm w) = (neckS n k hδ 1 R).hat.symm (dOp k hδ J' (glZ Z₁ Z₂ Z₀ R) (c.isCoef_glZ R) w.1, dOp k hδ J' Z₀ c.h₀ w.2) := conjOp_spec _ _ _ w
  have h2 : B n (k + 1) hδ R ((neckS n (k + 1) hδ 1 R).hat.symm w) = rotT n (k + 1) hδ 1 w := by rw [neckS_hat_symm, ContinuousLinearEquiv.apply_symm_apply]
  have h3 := pair_B (J' := J') R c.h₁ c.h₂ ((neckS n (k + 1) hδ 1 R).hat.symm w)
  have h4 := rotT_intertwines 1 (J' := J') (isCoef_shZ (-R) c.h₁) (isCoef_shZ R c.h₂) (c.isCoef_glZ R) c.h₀ (c.isMatch hR) w
  rw [h1, neckS_hat_symm, ← h4, ← h2, ← h3, one_smul, map_add, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-! ## 3. The model `D_{Z₀} ⊕ D_{Z₀}` -/

/-- `D_{Z₀} ⊕ D_{Z₀} + τ κ₀`. -/
def modelOp (h₀ : IsCoefMat Z₀) (F₀ : (dOp k hδ J' Z₀ h₀).IsFredholm) (τ : ℝ) : FredholmOp (P n (k + 1) hδ) (P n k hδ) :=
  ⟨(prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 + τ • kap₀ n k hδ, isFredholm_add_isCompactOperator (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).2 (isCompact_kap₀.smul τ)⟩

theorem rotT_bijective (τ : ℝ) : Function.Bijective (rotT n k hδ τ) := by
  have : rotT n k hδ τ = B n k hδ 0 ∘ (neckS n k hδ τ 0).hat.symm := funext fun w => by
    rw [comp_apply, neckS_hat_symm, ContinuousLinearEquiv.apply_symm_apply]
  rw [this]; exact (B n k hδ 0).bijective.comp (neckS n k hδ τ 0).hat.symm.bijective

/-- **The model is an isomorphism for every angle.** -/
theorem isIso_modelOp (h₀ : IsCoefMat Z₀) (F₀ : (dOp k hδ J' Z₀ h₀).IsFredholm) (i₀ : IsIso (⟨_, F₀⟩ : FredholmOp _ _)) (τ : ℝ) : IsIso (modelOp h₀ F₀ τ) := by
  have h : (modelOp h₀ F₀ τ).1 ∘ rotT n (k + 1) hδ τ = rotT n k hδ τ ∘ (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 := funext fun w => rotT_intertwines τ h₀ h₀ h₀ h₀ (match_self τ Z₀) w
  have h1 := (rotT_bijective τ).comp (i₀.sum i₀)
  rw [← h] at h1
  exact (Function.Bijective.of_comp_iff _ (rotT_bijective τ)).1 h1

/-- **The model along the path of angles**: the transport takes `1 ⊗ 1*` to `1 ⊗ 1*`. -/
theorem unitTr_modelOp (h₀ : IsCoefMat Z₀) (F₀ : (dOp k hδ J' Z₀ h₀).IsFredholm) (i₀ : IsIso (⟨_, F₀⟩ : FredholmOp _ _)) :
    UnitTr (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)) (modelOp h₀ F₀ 1) := by
  have hc : Continuous fun τ : I => modelOp h₀ F₀ (τ : ℝ) := Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.smul continuous_const)) _
  have h := UnitTr.of_path (fun τ : I => modelOp h₀ F₀ (τ : ℝ)) hc (fun τ => isIso_modelOp h₀ F₀ i₀ τ) (fun τ => by
    change IsCompactOperator (((prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 + (τ : ℝ) • kap₀ n k hδ) - ((prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 + ((0 : I) : ℝ) • kap₀ n k hδ))
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    exact isCompact_kap₀.smul ((τ : ℝ) - ((0 : I) : ℝ)))
  have e : modelOp h₀ F₀ ((0 : I) : ℝ) = prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _) := Subtype.ext (by
    change (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 + (0 : ℝ) • kap₀ n k hδ = _; rw [zero_smul, add_zero])
  rwa [e] at h

/-! ## 4. The estimates -/

/-- `1` for `|s| ≤ 1`, `0` for `|s| ≥ 3`. -/
def psi : ℝ → ℝ := SFT.Fredholm.theta stdCutoff 1

theorem mult_psi (l : ℕ) : Mult l psi := mult_theta isCutoff_stdCutoff 1 l
theorem psi_one {s : ℝ} (h : |s| ≤ 1) : psi s = 1 := theta_eq_one isCutoff_stdCutoff 1 h
theorem psi_zero (s : ℝ) (h : 3 < |s|) : psi s = 0 := theta_eq_zero isCutoff_stdCutoff 1 (by linarith)

theorem psi_dAng (s : ℝ) : psi s * dAng s = dAng s := by
  rcases le_or_gt |s| 1 with h | h
  · rw [psi_one h, one_mul]
  · rw [dAng_zero h, mul_zero]

variable (n k hδ) in
/-- `ψ ⊕ ψ`. -/
def psi₂ : P n k hδ →L[ℝ] P n k hδ := cut₂ n k hδ psi psi mult_psi mult_psi

theorem kap₀_psi (u : P n (k + 1) hδ) : kap₀ n k hδ (psi₂ n (k + 1) hδ u) = kap₀ n k hδ u := by
  have h : ∀ v : Fin n → H (k + 1) hδ, dK n k hδ (cutN n (k + 1) hδ psi mult_psi v) = dK n k hδ v := fun v => cutN_cutN mult_dAng mult_psi mult_dAng (fun s => by rw [mul_comm]; exact psi_dAng s) (lowN n k hδ v)
  exact Prod.ext (h u.2) (congrArg (fun z => -z) (h u.1))

theorem psi_kap₀ (u : P n (k + 1) hδ) : psi₂ n k hδ (kap₀ n k hδ u) = kap₀ n k hδ u := by
  have h : ∀ v : Fin n → H (k + 1) hδ, cutN n k hδ psi mult_psi (dK n k hδ v) = dK n k hδ v := fun v => cutN_cutN mult_psi mult_dAng mult_dAng psi_dAng (lowN n k hδ v)
  exact Prod.ext (h u.2) ((map_neg _ _).trans (congrArg (fun z => -z) (h u.1)))

/-- **Outside of the neck** the operators `D_{Z₀}` and `D_Z` differ only on one side. -/
theorem dOp_sub_cut {Z Z₀ : Fin n → Fin n → ℝ × ℝ → ℝ} (h : IsCoefMat Z) (h₀ : IsCoefMat Z₀) {χ : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (e : ∀ i l x, Z₀ i l x ≠ Z i l x → χ x.1 = 1) (u : Fin n → H (k + 1) hδ) :
    dOp k hδ J' Z₀ h₀ (cutN n (k + 1) hδ χ hχ u) - dOp k hδ J' Z h (cutN n (k + 1) hδ χ hχ u) = dOp k hδ J' Z₀ h₀ u - dOp k hδ J' Z h u := by
  have hB : IsCoefMat fun i l x => Z₀ i l x + -1 * Z i l x := fun i l => (h₀ i l).add ((IsCoef.const (-1)).mul (h i l))
  have h1 := fun v => dOp_sub_dOp (m := k) (hδ := hδ) (J' := J') h₀ h hB (fun i l x => by ring) v
  funext i
  rw [Pi.sub_apply, Pi.sub_apply, h1, h1 u, add_sub_cancel_left, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun l _ => H.ext_ae ?_
  change valCLM k hδ (mulF k hδ _ (hB i l) (mulF k hδ _ (isCoef_of_s hχ) (lowH k hδ (u l)))) =ᵐ[cyl] _
  filter_upwards [val_mulF (hB i l) (mulF k hδ _ (isCoef_of_s hχ) (lowH k hδ (u l))), val_mulF (isCoef_of_s hχ) (lowH k hδ (u l)), val_mulF (hB i l) (lowH k hδ (u l))] with x a1 a2 a3
  rw [a1, a2, a3]
  by_cases hx : Z₀ i l x = Z i l x
  · rw [hx]; ring
  · rw [e i l x hx, one_mul]

variable (n k hδ) in
/-- The cut-off functions of the two half-cylinders: `(β(s - 2), β(-s - 2))`, `1` for `s ≤ 1` and for `s ≥ -1`. -/
def eta₂ : P n k hδ →L[ℝ] P n k hδ := cut₂ n k hδ _ _ (mult_cutM isCutoff_stdCutoff (-2)) (mult_cutP isCutoff_stdCutoff (-2))

/-- `(D_{Z₀} ⊕ D_{Z₀}) - (D_{Z₁} ⊕ D_{Z₂})` sees only the two half-cylinders. -/
theorem diff_eta (F₁ : (dOp k hδ J' Z₁ c.h₁).IsFredholm) (F₂ : (dOp k hδ J' Z₂ c.h₂).IsFredholm) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) (u : P n (k + 1) hδ) :
    ((prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 - (prodOp (⟨_, F₁⟩ : FredholmOp _ _) (⟨_, F₂⟩ : FredholmOp _ _)).1) (eta₂ n (k + 1) hδ u) =
      ((prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 - (prodOp (⟨_, F₁⟩ : FredholmOp _ _) (⟨_, F₂⟩ : FredholmOp _ _)).1) u := by
  refine Prod.ext ?_ ?_
  · refine dOp_sub_cut (J' := J') c.h₁ c.h₀ (mult_cutM isCutoff_stdCutoff (-2)) (fun i l x hx => ?_) u.1
    have : x.1 < 1 := not_le.1 fun h => hx (c.right i l x h).symm
    exact isCutoff_stdCutoff.one_of_le _ (by linarith)
  · refine dOp_sub_cut (J' := J') c.h₂ c.h₀ (mult_cutP isCutoff_stdCutoff (-2)) (fun i l x hx => ?_) u.2
    have : -1 < x.1 := not_le.1 fun h => hx (c.left i l x h).symm
    exact isCutoff_stdCutoff.one_of_le _ (by linarith)

/-- The model commutes with the shifts. -/
theorem model_B (R : ℝ) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) (u : P n (k + 1) hδ) :
    (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 (B n (k + 1) hδ R u) = B n k hδ R ((prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 u) := by
  have h := pair_B (J' := J') R c.h₀ c.h₀ u
  have e : ∀ (a : ℝ) (v : Fin n → H (k + 1) hδ), dOp k hδ J' (shZ a Z₀) (isCoef_shZ a c.h₀) v = dOp k hδ J' Z₀ c.h₀ v := fun a v => by
    have : ∀ {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) (_ : Z = Z₀), dOp k hδ J' Z hZ v = dOp k hδ J' Z₀ c.h₀ v := fun hZ e => by subst e; rfl
    exact this _ (c.shZ_const a)
  rw [e, e] at h
  exact h.symm

/-- The inverse of an isomorphism. -/
def isoInv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {T : FredholmOp E F} (h : IsIso T) : F →L[ℝ] E :=
  ((ContinuousLinearEquiv.ofBijective T.1 (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)).symm : F →L[ℝ] E)

theorem isoInv_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {T : FredholmOp E F} (h : IsIso T) (e : E) : isoInv h (T.1 e) = e :=
  (ContinuousLinearEquiv.ofBijective T.1 (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)).symm_apply_apply e

theorem isoInv_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {T : FredholmOp E F} (h : IsIso T) (f : F) : T.1 (isoInv h f) = f :=
  (ContinuousLinearEquiv.ofBijective T.1 (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)).apply_symm_apply f

theorem isCompact_loc_kap₀ (R : ℝ) : IsCompactOperator (loc R (kap₀ n k hδ)) := by
  have h1 : IsCompactOperator (kap₀ n k hδ ∘L (B n (k + 1) hδ R : P n (k + 1) hδ →L[ℝ] P n (k + 1) hδ)) := isCompact_kap₀.comp_clm _
  exact h1.clm_comp ((B n k hδ R).symm : P n k hδ →L[ℝ] P n k hδ)

theorem model_B_symm (R : ℝ) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) (v : P n (k + 1) hδ) :
    (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 ((B n (k + 1) hδ R).symm v) = (B n k hδ R).symm ((prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 v) := by
  have := model_B c R F₀ ((B n (k + 1) hδ R).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at this
  rw [this, ContinuousLinearEquiv.symm_apply_apply]

variable (n k hδ) in
/-- The model in the middle of the neck, `B_R⁻¹ (D_{Z₀} ⊕ D_{Z₀} + κ₀) B_R`. -/
def modelR (R : ℝ) (S : FredholmOp (P n (k + 1) hδ) (P n k hδ)) : FredholmOp (P n (k + 1) hδ) (P n k hδ) := conjOp (B n (k + 1) hδ R).symm (B n k hδ R).symm S

theorem modelR_apply (R : ℝ) (S : FredholmOp (P n (k + 1) hδ) (P n k hδ)) (e : P n (k + 1) hδ) : (modelR n k hδ R S).1 e = (B n k hδ R).symm (S.1 (B n (k + 1) hδ R e)) := by
  have := conjOp_spec (B n (k + 1) hδ R).symm (B n k hδ R).symm S (B n (k + 1) hδ R e)
  rwa [ContinuousLinearEquiv.symm_apply_apply] at this

theorem modelR_eq (R : ℝ) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) (e : P n (k + 1) hδ) :
    (modelR n k hδ R (modelOp c.h₀ F₀ 1)).1 e = (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 e + loc R (kap₀ n k hδ) e := by
  rw [modelR_apply]
  change (B n k hδ R).symm ((prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 (B n (k + 1) hδ R e) + (1 : ℝ) • kap₀ n k hδ (B n (k + 1) hδ R e)) = _
  rw [one_smul, map_add, ← model_B_symm c R F₀, ContinuousLinearEquiv.symm_apply_apply]; rfl

theorem unitTr_modelR (R : ℝ) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) (i₀ : IsIso (⟨_, F₀⟩ : FredholmOp _ _)) :
    UnitTr (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)) (modelR n k hδ R (modelOp c.h₀ F₀ 1)) :=
  (unitTr_modelOp c.h₀ F₀ i₀).conj (model_B_symm c R F₀) (conjOp_spec (B n (k + 1) hδ R).symm (B n k hδ R).symm (modelOp c.h₀ F₀ 1))

theorem loc_inv (R : ℝ) {S : FredholmOp (P n (k + 1) hδ) (P n k hδ)} (h : IsIso S) : (∀ f, (modelR n k hδ R S).1 (loc R (isoInv h) f) = f) ∧ ∀ e, loc R (isoInv h) ((modelR n k hδ R S).1 e) = e := by
  refine ⟨fun f => ?_, fun e => ?_⟩
  · rw [modelR_apply, loc_apply, ContinuousLinearEquiv.apply_symm_apply, isoInv_right, ContinuousLinearEquiv.symm_apply_apply]
  · rw [modelR_apply, loc_apply, ContinuousLinearEquiv.apply_symm_apply, isoInv_left, ContinuousLinearEquiv.symm_apply_apply]

variable (n k hδ) in
theorem norm_loc_psi (k' : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N : P n k hδ →L[ℝ] P n k' hδ) (R : ℝ), 0 ≤ R → ‖loc R (N ∘L psi₂ n k hδ)‖ ≤ D * ‖N‖ := by
  obtain ⟨D, hD, hD'⟩ := norm_loc_le n k hδ mult_psi mult_psi (fun s hs => psi_zero s (lt_abs.2 (Or.inr (by linarith)))) fun s hs => psi_zero s (hs.trans_le (le_abs_self s))
  exact ⟨D * Fintype.card (idx k'), mul_nonneg hD (Nat.cast_nonneg _), fun N R hR => hD' k' N R hR⟩

theorem le_three {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c) : x ≤ a + b + c ∧ y ≤ a + b + c ∧ z ≤ a + b + c := ⟨by linarith, by linarith, by linarith⟩

variable (n k hδ) in
/-- The bounds for the operators in the neck. -/
theorem exists_bound (W : P n k hδ →L[ℝ] P n (k + 1) hδ) : ∃ M : ℝ, ∀ R, 0 ≤ R → ‖loc R (kap₀ n k hδ)‖ ≤ M ∧ ‖loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)‖ ≤ M ∧
    ‖(loc R (kap₀ n k hδ) ∘L loc R W) ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)‖ ≤ M := by
  obtain ⟨C, hC, hC'⟩ := norm_loc_psi n (k + 1) hδ k
  obtain ⟨D, hD, hD'⟩ := norm_loc_psi n k hδ k
  refine ⟨C * ‖kap₀ n k hδ‖ + D * ‖ContinuousLinearMap.id ℝ (P n k hδ)‖ + D * ‖kap₀ n k hδ ∘L W‖, fun R hR => ?_⟩
  refine le_three (mul_nonneg hC (norm_nonneg _)) (mul_nonneg hD (norm_nonneg _)) (mul_nonneg hD (norm_nonneg _)) ?_ (hD' _ R hR) ?_
  · have e : kap₀ n k hδ ∘L psi₂ n (k + 1) hδ = kap₀ n k hδ := ContinuousLinearMap.ext kap₀_psi
    have := hC' (kap₀ n k hδ) R hR
    rwa [e] at this
  · rw [loc_comp, loc_comp, ContinuousLinearMap.id_comp]
    exact hD' _ R hR

/-- **The operator `κ_R` satisfies the conditions of `NeckPert`**, with a bound which does not depend on `R`. -/
theorem exists_neckPert (F₁ : (dOp k hδ J' Z₁ c.h₁).IsFredholm) (F₂ : (dOp k hδ J' Z₂ c.h₂).IsFredholm) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) (i₀ : IsIso (⟨_, F₀⟩ : FredholmOp _ _)) :
    ∃ M : ℝ, ∀ R, 2 ≤ R → ∀ F₃ : (dOp k hδ J' (glZ Z₁ Z₂ Z₀ R) (c.isCoef_glZ R)).IsFredholm,
      NeckPert (prodOp (⟨_, F₁⟩ : FredholmOp _ _) (⟨_, F₂⟩ : FredholmOp _ _)) (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)) (isoInv (i₀.sum i₀)) M (loc R (kap₀ n k hδ))
        (loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n (k + 1) hδ)) (loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)) (fillOp c R F₃ F₀) := by
  have i₁ := isIso_modelOp c.h₀ F₀ i₀ 1
  obtain ⟨M, hM⟩ := exists_bound n k hδ (isoInv i₁)
  refine ⟨M, fun R hR F₃ => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hM R (by linarith)
  have eκ : loc R (kap₀ n k hδ) ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n (k + 1) hδ) = loc R (kap₀ n k hδ) := by
    rw [loc_comp, ContinuousLinearMap.id_comp]; exact congrArg _ (ContinuousLinearMap.ext kap₀_psi)
  have eκ' : loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ) ∘L loc R (kap₀ n k hδ) = loc R (kap₀ n k hδ) := by
    rw [loc_comp, ContinuousLinearMap.id_comp]; exact congrArg _ (ContinuousLinearMap.ext psi_kap₀)
  exact ⟨isCompact_loc_kap₀ R, fillOp_apply c hR F₁ F₂ F₃ F₀, eκ, eκ', b1, b2, modelR n k hδ R (modelOp c.h₀ F₀ 1), modelR_eq c R F₀, unitTr_modelR c R F₀ i₀, loc R (isoInv i₁), (loc_inv R i₁).1, (loc_inv R i₁).2, b3⟩

/-- **`‖((D_{Z₀} ⊕ D_{Z₀}) - (D_{Z₁} ⊕ D_{Z₂})) (D_{Z₀} ⊕ D_{Z₀})⁻¹ χ'_R‖ ≤ C e^{-2δR}`**: what happens in the middle of the neck reaches the ends with a factor `e^{-2δR}`. -/
theorem tendsto_diff (hδ' : 0 < δ) (F₁ : (dOp k hδ J' Z₁ c.h₁).IsFredholm) (F₂ : (dOp k hδ J' Z₂ c.h₂).IsFredholm) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) (i₀ : IsIso (⟨_, F₀⟩ : FredholmOp _ _)) :
    Tendsto (fun R => ‖((prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 - (prodOp (⟨_, F₁⟩ : FredholmOp _ _) (⟨_, F₂⟩ : FredholmOp _ _)).1) ∘L isoInv (i₀.sum i₀) ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)‖) atTop (𝓝 0) := by
  set m := (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 - (prodOp (⟨_, F₁⟩ : FredholmOp _ _) (⟨_, F₂⟩ : FredholmOp _ _)).1
  set Q := isoInv (i₀.sum i₀)
  obtain ⟨C, hC, hC'⟩ := norm_cut₂_B_symm_le n (k + 1) hδ (mult_cutM isCutoff_stdCutoff (-2)) (mult_cutP isCutoff_stdCutoff (-2)) (fun s hs => isCutoff_stdCutoff.zero_of_ge (by linarith)) fun s hs => isCutoff_stdCutoff.zero_of_ge (by linarith)
  obtain ⟨D, hD, hD'⟩ := norm_cut₂_B_le n k hδ mult_psi mult_psi (fun s hs => psi_zero s (lt_abs.2 (Or.inr (by linarith)))) fun s hs => psi_zero s (hs.trans_le (le_abs_self s))
  have eQ : ∀ R v, Q ((B n k hδ R).symm v) = (B n (k + 1) hδ R).symm (Q v) := fun R v => by
    refine (i₀.sum i₀).1 ?_
    have h1 : (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 (Q ((B n k hδ R).symm v)) = (B n k hδ R).symm v := isoInv_right _ _
    have h2 : (prodOp (⟨_, F₀⟩ : FredholmOp _ _) (⟨_, F₀⟩ : FredholmOp _ _)).1 (Q v) = v := isoInv_right _ _
    exact h1.trans ((congrArg _ h2).symm.trans (model_B_symm c R F₀ (Q v)).symm)
  have key : ∀ R, 0 ≤ R → ‖m ∘L Q ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)‖ ≤ ‖m‖ * ((C * Real.exp (-(δ * R))) * (‖Q‖ * (D * Real.exp (-(δ * R))))) := fun R hR => by
    have e : m ∘L Q ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ) = m ∘L ((eta₂ n (k + 1) hδ ∘L ((B n (k + 1) hδ R).symm : P n (k + 1) hδ →L[ℝ] P n (k + 1) hδ)) ∘L (Q ∘L (psi₂ n k hδ ∘L (B n k hδ R : P n k hδ →L[ℝ] P n k hδ)))) := ContinuousLinearMap.ext fun u => by
      change m (Q ((B n k hδ R).symm (psi₂ n k hδ (B n k hδ R u)))) = m (eta₂ n (k + 1) hδ ((B n (k + 1) hδ R).symm (Q (psi₂ n k hδ (B n k hδ R u)))))
      rw [eQ]; exact (diff_eta c F₁ F₂ F₀ _).symm
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC' R hR) ?_ (norm_nonneg _) (by positivity))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hD' R hR) (norm_nonneg _))
  have hexp : Tendsto (fun R : ℝ => Real.exp (-(δ * R))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ')
  have hlim : Tendsto (fun R => ‖m‖ * ((C * Real.exp (-(δ * R))) * (‖Q‖ * (D * Real.exp (-(δ * R)))))) atTop (𝓝 0) := by
    have := ((hexp.const_mul C).mul ((hexp.const_mul D).const_mul ‖Q‖)).const_mul ‖m‖
    simpa using this
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using key R hR) hlim

/-! ## 5. The theorem -/

/-- **The transport of orientations when the length of the neck goes to infinity.** For every stabilization of `D_{Z₁} ⊕ D_{Z₂}` and every large `R`, the filled operator is stabilized by the same data; the orientation which comes from `r₁ ⊕ r₂` by the transport
through the stabilized operators is, after the total gluing maps, the sum of the glued orientation `glueOr r₁ r₂` of `D_{glZ R}` and of the orientation `1 ⊗ 1*` of the isomorphism `D_{Z₀}`. -/
theorem neck_transport (hδ' : 0 < δ) (F₁ : (dOp k hδ J' Z₁ c.h₁).IsFredholm) (F₂ : (dOp k hδ J' Z₂ c.h₂).IsFredholm) (F₀ : (dOp k hδ J' Z₀ c.h₀).IsFredholm) (i₀ : IsIso (⟨_, F₀⟩ : FredholmOp _ _))
    {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (𝒮 : Stab (P n (k + 1) hδ) (P n k hδ) C K)
    (h : 𝒮.Good (prodOp (⟨_, F₁⟩ : FredholmOp _ _) (⟨_, F₂⟩ : FredholmOp _ _))) :
    ∀ᶠ R in atTop, ∀ F₃ : (dOp k hδ J' (glZ Z₁ Z₂ Z₀ R) (c.isCoef_glZ R)).IsFredholm,
      ∃ (hs : SpliceCpt (neckS n (k + 1) hδ 1 R) (neckS n k hδ 1 R) ⟨_, F₁⟩ ⟨_, F₂⟩ ⟨_, F₃⟩ ⟨_, F₀⟩) (h' : 𝒮.Good (fillOp c R F₃ F₀)), ∀ (r₁ : Or (⟨_, F₁⟩ : FredholmOp _ _)) (r₂ : Or (⟨_, F₂⟩ : FredholmOp _ _)),
        conjOr (neckS n (k + 1) hδ 1 R).hat (neckS n k hδ 1 R).hat (fillOp_hat c R F₃ F₀) (Stab.move h h' (sumRay r₁ r₂)) = sumRay (glueOr hs i₀ r₁ r₂) (unitOr i₀) := by
  obtain ⟨M, hM⟩ := exists_neckPert c F₁ F₂ F₀ i₀
  let ι := {R : ℝ // (dOp k hδ J' (glZ Z₁ Z₂ Z₀ R) (c.isCoef_glZ R)).IsFredholm}
  let l : Filter ι := comap Subtype.val atTop
  have hl : Tendsto (Subtype.val : ι → ℝ) l atTop := tendsto_comap
  have e1 := NeckPert.eventually_move_eq_tr 𝒮 h (Q := isoInv (i₀.sum i₀)) (isoInv_left _) (isoInv_right _) (l := l) (S := fun R : ι => fillOp c R.1 R.2 F₀) (hl.eventually ((eventually_ge_atTop (2 : ℝ)).mono fun R hR => hM R hR) |>.mono fun R hR => hR R.2)
    (fun e => (tendsto_loc mult_psi mult_psi psi_zero psi_zero (ContinuousLinearMap.id ℝ _) e).comp hl) ((tendsto_diff c hδ' F₁ F₂ F₀ i₀).comp hl)
  rw [eventually_comap] at e1
  filter_upwards [e1, eventually_ge_atTop (2 : ℝ)] with R h1 hR F₃
  obtain ⟨h', k0, h2⟩ := h1 ⟨R, F₃⟩ rfl
  have hs := spliceCpt_neck (hδ := hδ) (k := k) c hR F₁ F₂ F₃ F₀
  refine ⟨hs, h', fun r₁ r₂ => ?_⟩
  rw [h2, ← glue_hat hs i₀ r₁ r₂]
  exact (tr_conj _ _ (conjOp_spec _ _ _) (fillOp_hat c R F₃ F₀) k0 hs.near_hat (sumRay r₁ r₂)).symm

end Main

end SFT.Orientation

import GWMemoir.Prop411Base

/-!
# Proposition 4.11: the maps `D^a_s, D^a_t, C^a_s, C^a_t`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 105:

> Now we define for `a ≠ 0` the maps `D^a_t, D^a_s : E → F` by
> `D^a_t(η⁺, η⁻) = Φ̂_a⁻¹(∂_t(⊕_a(η⁺, η⁻)), 0)`, `D^a_s(η⁺, η⁻) = Φ̂_a⁻¹(∂_s(⊕_a(η⁺, η⁻)), 0)`.
> Correspondingly we set, for `a = 0`, `D^0_t(η⁺, η⁻) = ∂_t(η⁺, η⁻)`, `D^0_s(η⁺, η⁻) = ∂_s(η⁺, η⁻)`.
> Similarly, the maps `C^a_t, C^a_s : E → F` are defined, for `a ≠ 0` belonging to `B_{1/2}`, by
> `C^a_t(η⁺, η⁻) = Φ̂_a⁻¹(0, ∂_t(⊖_a(η⁺, η⁻)))`, `C^a_s(η⁺, η⁻) = Φ̂_a⁻¹(0, ∂_s(⊖_a(η⁺, η⁻)))`
> and, if `a = 0`, by `C^0_s(η⁺, η⁻) = 0 = C^0_t(η⁺, η⁻)`.

Here, as in `GWMemoir.GluingLevels` and `GWMemoir.Scales`:
* `E_m = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)` (`scPair`, `η^± = c + r^±`) and
  `F_m = H^{2+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{2+m,δ_m}(ℝ⁻ × S¹)` (`scFHat 2`), real-valued (the
  `ℝ²ⁿ`-valued spaces are `2n`-fold products, on which everything acts componentwise);
* `⊕_a η ∈ H^{3+m}(Z_a)` and `⊖_a η = (1 - 2β_a) c' + w ∈ H^{3+m,δ_m}_c(C_a)` are the two
  components of the total gluing `Phi m` (Theorem 2.49 (1));
* `Φ̂_a⁻¹` is the inverse of the total hat gluing `hatGluingScIso` (Theorem 2.50 (1)), level `m`;
* `∂_s`, `∂_t` on `H^{3+m}(Z_a)` and on `E` are `p411_dFin`, `p411_dE`
  (`GWMemoir.Prop411Base`); on `H^{3+m,δ_m}_c(C_a)` they are `p411_dCylC`:
  `∂_s((1 - 2β_a) c' + w) = -2 c' β_a' + ∂_s w` and `∂_t((1 - 2β_a) c' + w) = ∂_t w`.

The parameter is `a = |a| e^{-2πiϑ}`, `R = φ(|a|)` (exponential gluing profile).  On level `m`,
`p411_DLvl hβ b a m` is `D^a_s` (`b = false`) or `D^a_t` (`b = true`), and `p411_CLvl hβ b a m`
is `C^a_s` or `C^a_t`; for `a = 0` (and, outside `B_{1/2}`, for `|a| ≥ 1/2`) they are `∂` and `0`.
-/

open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

section Def

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "hdm" m => δ_nonneg δ h0 hmono m

include hβ in
/-- `β_a'` is a test function. -/
lemma p411_isTest_dβa (R : ℝ) : IsTest fun x : ℝ × ℝ => dβa β R x.1 :=
  isTest_of_s (contDiff_dβa hβ) (R := |R / 2| + 3) fun s hs => dβa_eq_zero hβ fun h => by
    have h1 := neg_abs_le (R / 2)
    have h2 := le_abs_self (R / 2)
    have : |s| ≤ |R / 2| + 2 := abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    linarith

/-- `β_a'` in `H^{2+m,δ_m}(ℝ × S¹)`. -/
def p411_dβH (R : ℝ) (m : ℕ) : (scCylOff 2 δ h0 hmono) m :=
  toH (2 + m) (hdm m) (p411_isTest_dβa hβ R)

/-- **`∂_s`, `∂_t` on `H^{3+m,δ_m}_c(C_a)`**, in the coordinates `(c', w)` of
`(1 - 2β_a) c' + w` (Memoir p. 50): `∂_s` is `(c', w) ↦ -2 c' β_a' + ∂_s w` (`b = false`), `∂_t`
is `(c', w) ↦ ∂_t w` (`b = true`), into `H^{2+m,δ_m}(C_a)`. -/
def p411_dCylC (R : ℝ) : Bool → ∀ m : ℕ, (scCylC δ h0 hmono) m →L[ℝ] (scCylOff 2 δ h0 hmono) m
  | false, m => ((ContinuousLinearMap.fst ℝ ℝ ((scCyl δ h0 hmono) m)).smulRight
      ((-2 : ℝ) • p411_dβH δ h0 hmono hβ R m)) +
      (dsZ δ h0 hmono 2 m).comp (ContinuousLinearMap.snd ℝ ℝ ((scCyl δ h0 hmono) m))
  | true, m => (dtZ δ h0 hmono 2 m).comp (ContinuousLinearMap.snd ℝ ℝ ((scCyl δ h0 hmono) m))

/-- `0 < |a| < 1/2`. -/
abbrev P411Par (a : ℂ) : Prop := a ≠ 0 ∧ ‖a‖ < 1 / 2

/-- The total hat gluing `Φ̂_a` of Theorem 2.50 (1), at a parameter `0 < |a| < 1/2`. -/
abbrev p411_PhiHat {a : ℂ} (h : P411Par a) :
    ScIso (scFHat 2 δ h0 hmono) (scGHat 2 δ h0 hmono (glLength a)) :=
  hatGluingScIso 2 δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a)

/-- The total gluing `Φ_a = (⊕_a, ⊖_a)` of Theorem 2.49 (1), level `m`. -/
abbrev p411_Phi {a : ℂ} (h : P411Par a) (m : ℕ) :
    (scPair δ h0 hmono) m →L[ℝ] (scG δ h0 hmono (glLength a)) m :=
  Phi δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m

open scoped Classical in
/-- **The maps `D^a_s` (`b = false`) and `D^a_t` (`b = true`)** of Proposition 4.11, level `m`:
`D^a η = Φ̂_a⁻¹(∂(⊕_a η), 0)` for `0 < |a| < 1/2`, and `D^0 η = ∂η` (also for `|a| ≥ 1/2`). -/
def p411_DLvl (b : Bool) (a : ℂ) (m : ℕ) : (scPair δ h0 hmono) m →L[ℝ] (scFHat 2 δ h0 hmono) m :=
  if h : P411Par a then
    ((p411_PhiHat δ h0 hmono hβ h m).symm : (scGHat 2 δ h0 hmono (glLength a)) m →L[ℝ] _).comp
      ((gInHat 2 δ h0 hmono m).comp ((p411_dFin δ h0 hmono 2 (glLength a) b m).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (p411_Phi δ h0 hmono hβ h m))))
  else p411_dE δ h0 hmono b m

open scoped Classical in
/-- **The maps `C^a_s` (`b = false`) and `C^a_t` (`b = true`)** of Proposition 4.11, level `m`:
`C^a η = Φ̂_a⁻¹(0, ∂(⊖_a η))` for `0 < |a| < 1/2`, and `C^0 = 0` (also for `|a| ≥ 1/2`). -/
def p411_CLvl (b : Bool) (a : ℂ) (m : ℕ) : (scPair δ h0 hmono) m →L[ℝ] (scFHat 2 δ h0 hmono) m :=
  if h : P411Par a then
    ((p411_PhiHat δ h0 hmono hβ h m).symm : (scGHat 2 δ h0 hmono (glLength a)) m →L[ℝ] _).comp
      ((ContinuousLinearMap.inr ℝ _ _).comp ((p411_dCylC δ h0 hmono hβ (glLength a) b m).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (p411_Phi δ h0 hmono hβ h m))))
  else 0

/-- `(a, η) ↦ D^a_s η` on `B_{1/2} ⊕ E`, level `0`. -/
def p411_Ds (p : ((ScBanach.const ℂ).prod (scPair δ h0 hmono)) 0) : (scFHat 2 δ h0 hmono) 0 :=
  p411_DLvl δ h0 hmono hβ false p.1 0 p.2

/-- `(a, η) ↦ D^a_t η` on `B_{1/2} ⊕ E`, level `0`. -/
def p411_Dt (p : ((ScBanach.const ℂ).prod (scPair δ h0 hmono)) 0) : (scFHat 2 δ h0 hmono) 0 :=
  p411_DLvl δ h0 hmono hβ true p.1 0 p.2

/-- `(a, η) ↦ C^a_s η` on `B_{1/2} ⊕ E`, level `0`. -/
def p411_Cs (p : ((ScBanach.const ℂ).prod (scPair δ h0 hmono)) 0) : (scFHat 2 δ h0 hmono) 0 :=
  p411_CLvl δ h0 hmono hβ false p.1 0 p.2

/-- `(a, η) ↦ C^a_t η` on `B_{1/2} ⊕ E`, level `0`. -/
def p411_Ct (p : ((ScBanach.const ℂ).prod (scPair δ h0 hmono)) 0) : (scFHat 2 δ h0 hmono) 0 :=
  p411_CLvl δ h0 hmono hβ true p.1 0 p.2

lemma p411_DLvl_of {b : Bool} {a : ℂ} (h : P411Par a) (m : ℕ) (η : (scPair δ h0 hmono) m) :
    p411_DLvl δ h0 hmono hβ b a m η = PsiHat 2 δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m
      (p411_dFin δ h0 hmono 2 (glLength a) b m (p411_Phi δ h0 hmono hβ h m η).1, 0) := by
  simp only [p411_DLvl, dif_pos h]; rfl

lemma p411_CLvl_of {b : Bool} {a : ℂ} (h : P411Par a) (m : ℕ) (η : (scPair δ h0 hmono) m) :
    p411_CLvl δ h0 hmono hβ b a m η = PsiHat 2 δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m
      (0, p411_dCylC δ h0 hmono hβ (glLength a) b m (p411_Phi δ h0 hmono hβ h m η).2) := by
  simp only [p411_CLvl, dif_pos h]; rfl

lemma p411_DLvl_not {b : Bool} {a : ℂ} (h : ¬ P411Par a) (m : ℕ) :
    p411_DLvl δ h0 hmono hβ b a m = p411_dE δ h0 hmono b m := by
  simp only [p411_DLvl, dif_neg h]

lemma p411_CLvl_not {b : Bool} {a : ℂ} (h : ¬ P411Par a) (m : ℕ) :
    p411_CLvl δ h0 hmono hβ b a m = 0 := by
  simp only [p411_CLvl, dif_neg h]

/-- `D^0 = ∂`. -/
lemma p411_DLvl_zero (b : Bool) (m : ℕ) : p411_DLvl δ h0 hmono hβ b 0 m = p411_dE δ h0 hmono b m :=
  p411_DLvl_not δ h0 hmono hβ (fun h => h.1 rfl) m

/-- `C^0 = 0`. -/
lemma p411_CLvl_zero (b : Bool) (m : ℕ) : p411_CLvl δ h0 hmono hβ b 0 m = 0 :=
  p411_CLvl_not δ h0 hmono hβ (fun h => h.1 rfl) m

end Def

end GWMemoir.Neck

import GWMemoir.Prop411Match

/-!
# Proposition 4.11: the four families on representatives, and their descent

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.11 (p. 106),
Appendix 5.5 (pp. 160–164).

On representatives `Erep = ℝ ⊕ H^{3+m,δ_m} ⊕ H^{3+m,δ_m}` (`Glue249.Qrep : Erep → E`), for every
`a ∈ ℂ` and level `m`:
* `D^a_t ∘ Q = π̂_a ∘ ∂_t ∘ Q` (`p411_Dt_rep`);
* `D^a_s ∘ Q = π̂_a ∘ ∂_s ∘ Q + ξ₁(a)` with the four order-zero terms `p411_XDs` (`p411_Ds_rep`);
* `C^a_t ∘ Q = (1 - π̂_a) ∘ ∂_t ∘ Q` (`p411_Ct_rep`);
* `C^a_s ∘ Q = (1 - π̂_a) ∘ ∂_s ∘ Q + ξ₂(a)` with the twelve order-zero terms `p411_XCs`
  (`p411_Cs_rep`).
The right sides are families in the class `IsScFam n` (Theorem 2.50(2) for `π̂`, the order-zero
families of `GWMemoir.Neck.Term0K`), with bounds uniform in `a`.  Since `Q` is level-wise
surjective, the four maps are sc-operators for each `a` (`p411_DsOp`, …) and their families are in
the class (`IsScFam.descend`).
-/

open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

section Rep

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Er" => Glue249.Erep δ h0 hmono
local notation "Fh" => scFHat 2 δ h0 hmono
local notation "Ep" => scPair δ h0 hmono
local notation "Q" => Glue249.Qrep δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- `a ↦ π̂_a ∘ ∂ ∘ Q` (`b = false`: `∂_s`, `b = true`: `∂_t`). -/
def p411_SP (b : Bool) (a : ℂ) : ScOperator Er Fh :=
  (ScOperator.id Fh).comp ((piHatOp 2 δ h0 hmono hβ a).comp ((p411_dE δ h0 hmono b).comp Q))

/-- `a ↦ -π̂_a ∘ ∂ ∘ Q`. -/
def p411_SM (b : Bool) (a : ℂ) : ScOperator Er Fh :=
  (smulSc (-1) (ScOperator.id Fh)).comp
    ((piHatOp 2 δ h0 hmono hβ a).comp ((p411_dE δ h0 hmono b).comp Q))

/-- The family of `D_t` on representatives. -/
abbrev p411_SDt (a : ℂ) : ScOperator Er Fh := p411_SP δ h0 hmono hβ true a

/-- The family of `D_s` on representatives. -/
def p411_SDs (a : ℂ) : ScOperator Er Fh := p411_SP δ h0 hmono hβ false a + p411_XDs δ h0 hmono hβ a

/-- The family of `C_t` on representatives. -/
def p411_SCt (a : ℂ) : ScOperator Er Fh :=
  (p411_dE δ h0 hmono true).comp Q + p411_SM δ h0 hmono hβ true a

/-- The family of `C_s` on representatives. -/
def p411_SCs (a : ℂ) : ScOperator Er Fh :=
  ((p411_dE δ h0 hmono false).comp Q + p411_SM δ h0 hmono hβ false a) + p411_XCs δ h0 hmono hβ a

lemma p411_SP_apply (b : Bool) (a : ℂ) (m : ℕ) (y : Er m) :
    p411_SP δ h0 hmono hβ b a m y = piHatT 2 δ h0 hmono hβ m a (p411_dE δ h0 hmono b m (Q m y)) :=
  rfl

lemma p411_SM_apply (b : Bool) (a : ℂ) (m : ℕ) (y : Er m) :
    p411_SM δ h0 hmono hβ b a m y =
      (-1 : ℝ) • piHatT 2 δ h0 hmono hβ m a (p411_dE δ h0 hmono b m (Q m y)) := rfl

/-! ### The families are in the class -/

lemma isScFam_p411_SP (b : Bool) (n : ℕ) :
    IsScFam n ℂ Er Fh (ballπ (ContinuousLinearMap.id ℝ ℂ)) (p411_SP δ h0 hmono hβ b) :=
  (isScFam_piHatOp 2 δ h0 hmono hβ n).sandwich _ _

lemma isScFam_p411_SM (b : Bool) (n : ℕ) :
    IsScFam n ℂ Er Fh (ballπ (ContinuousLinearMap.id ℝ ℂ)) (p411_SM δ h0 hmono hβ b) :=
  (isScFam_piHatOp 2 δ h0 hmono hβ n).sandwich _ _

lemma isScFam_p411_SDt (n : ℕ) :
    IsScFam n ℂ Er Fh (ballπ (ContinuousLinearMap.id ℝ ℂ)) (p411_SDt δ h0 hmono hβ) :=
  isScFam_p411_SP δ h0 hmono hβ true n

lemma isScFam_p411_SDs (n : ℕ) :
    IsScFam n ℂ Er Fh (ballπ (ContinuousLinearMap.id ℝ ℂ)) (p411_SDs δ h0 hmono hβ) :=
  (isScFam_p411_SP δ h0 hmono hβ false n).add (isScFam_p411_sum4 _ _ _ _ n)

lemma isScFam_p411_SCt (n : ℕ) :
    IsScFam n ℂ Er Fh (ballπ (ContinuousLinearMap.id ℝ ℂ)) (p411_SCt δ h0 hmono hβ) :=
  (isScFam_const n _ _).add (isScFam_p411_SM δ h0 hmono hβ true n)

lemma isScFam_p411_XCs (n : ℕ) :
    IsScFam n ℂ Er Fh (ballπ (ContinuousLinearMap.id ℝ ℂ)) (p411_XCs δ h0 hmono hβ) :=
  ((isScFam_p411_sum4 _ _ _ _ n).add (isScFam_p411_sum4 _ _ _ _ n)).add
    (isScFam_p411_sum4 _ _ _ _ n)

lemma isScFam_p411_SCs (n : ℕ) :
    IsScFam n ℂ Er Fh (ballπ (ContinuousLinearMap.id ℝ ℂ)) (p411_SCs δ h0 hmono hβ) :=
  ((isScFam_const n _ _).add (isScFam_p411_SM δ h0 hmono hβ false n)).add
    (isScFam_p411_XCs δ h0 hmono hβ n)

/-! ### The identities on representatives -/

lemma p411_Q_apply (m : ℕ) (c : (ScBanach.const ℝ) m) (u v : (scCylOff 3 δ h0 hmono) m) :
    Q m (c, (u, v)) = (c, qP δ h0 hmono m u, qN δ h0 hmono m v) :=
  Glue249.Qrep_apply δ h0 hmono m c (u, v)

section Psi

variable {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (m : ℕ)

/-- `w ↦ (0, w)` into `Ĝ^a_m`. -/
def p411_gIn2 : (scCylOff 2 δ h0 hmono) m →L[ℝ] (scGHat 2 δ h0 hmono R) m :=
  (0 : (scCylOff 2 δ h0 hmono) m →L[ℝ] (scFinOff 2 δ h0 hmono R) m).prod
    (ContinuousLinearMap.id ℝ _)

lemma p411_psi_add_inl (x y : (scFinOff 2 δ h0 hmono R) m) :
    PsiHat 2 δ h0 hmono hβ hR2 ϑ m (x + y, 0) =
      PsiHat 2 δ h0 hmono hβ hR2 ϑ m (x, 0) + PsiHat 2 δ h0 hmono hβ hR2 ϑ m (y, 0) := by
  have h := map_add (PsiHat 2 δ h0 hmono hβ hR2 ϑ m) (gInHat 2 δ h0 hmono m x)
    (gInHat 2 δ h0 hmono m y)
  rw [← map_add] at h
  exact h

lemma p411_psi_add_inr (x y : (scCylOff 2 δ h0 hmono) m) :
    PsiHat 2 δ h0 hmono hβ hR2 ϑ m (0, x + y) =
      PsiHat 2 δ h0 hmono hβ hR2 ϑ m (0, x) + PsiHat 2 δ h0 hmono hβ hR2 ϑ m (0, y) := by
  have h := map_add (PsiHat 2 δ h0 hmono hβ hR2 ϑ m) (p411_gIn2 δ h0 hmono (R := R) m x)
    (p411_gIn2 δ h0 hmono (R := R) m y)
  rw [← map_add] at h
  exact h

/-- `Φ̂_a⁻¹(0, ⊖̂_a ξ) = ξ - π̂_a ξ`. -/
lemma p411_psi_inr_eq (ξ : Fh m) :
    PsiHat 2 δ h0 hmono hβ hR2 ϑ m (0, (PhiHat 2 δ h0 hmono hβ hR2 ϑ m ξ).2) =
      ξ - piHatLvl 2 δ h0 hmono hβ hR2 ϑ m ξ := by
  have e : PhiHat 2 δ h0 hmono hβ hR2 ϑ m ξ -
      gInHat 2 δ h0 hmono m (PhiHat 2 δ h0 hmono hβ hR2 ϑ m ξ).1 =
      p411_gIn2 δ h0 hmono (R := R) m (PhiHat 2 δ h0 hmono hβ hR2 ϑ m ξ).2 :=
    Prod.ext (sub_self _) (sub_zero _)
  have h := congrArg (PsiHat 2 δ h0 hmono hβ hR2 ϑ m) e
  rw [map_sub, psiHat_phiHat] at h
  exact h.symm

end Psi

lemma p411_piHatT_of {a : ℂ} (h : P411Par a) (m : ℕ) :
    piHatT 2 δ h0 hmono hβ m a = piHatLvl 2 δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m := by
  simp only [piHatT, dif_pos h]

lemma p411_piHatT_not {a : ℂ} (h : ¬ P411Par a) (m : ℕ) :
    piHatT 2 δ h0 hmono hβ m a = ContinuousLinearMap.id ℝ _ := by
  simp only [piHatT, dif_neg h]

section Prim


lemma p411_Dt_rep' (a : ℂ) (m : ℕ) (c : ℝ) (u v : H (3 + m) (δ_nonneg δ h0 hmono m)) : p411_DLvl δ h0 hmono hβ true a m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) =
    piHatT 2 δ h0 hmono hβ m a (p411_dE δ h0 hmono true m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)) := by
  by_cases h : P411Par a
  · rw [p411_DLvl_of _ _ _ _ h m (c, qP δ h0 hmono m u, qN δ h0 hmono m v), p411_glue_dt δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m c u v,
      p411_piHatT_of _ _ _ _ h]
    rfl
  · rw [p411_DLvl_not _ _ _ _ h, p411_piHatT_not _ _ _ _ h]
    rfl

lemma p411_Ds_rep' (a : ℂ) (m : ℕ) (c : ℝ) (u v : H (3 + m) (δ_nonneg δ h0 hmono m)) : p411_DLvl δ h0 hmono hβ false a m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) =
    piHatT 2 δ h0 hmono hβ m a (p411_dE δ h0 hmono false m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)) +
      p411_XDs δ h0 hmono hβ a m ((c, (u, v)) : Er m) := by
  by_cases h : P411Par a
  · rw [p411_DLvl_of _ _ _ _ h m (c, qP δ h0 hmono m u, qN δ h0 hmono m v),
      p411_glue_ds δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m c u v,
      p411_psi_add_inl, p411_XDs_eq δ h0 hmono hβ h m c u v, p411_piHatT_of _ _ _ _ h]
    rfl
  · have h' : a ∉ omgA := h
    rw [p411_DLvl_not _ _ _ _ h, p411_piHatT_not _ _ _ _ h, p411_sum4_of_not _ _ _ _ h', add_zero]
    rfl

lemma p411_Ct_rep' (a : ℂ) (m : ℕ) (c : ℝ) (u v : H (3 + m) (δ_nonneg δ h0 hmono m)) : p411_CLvl δ h0 hmono hβ true a m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) =
    p411_dE δ h0 hmono true m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) +
      (-1 : ℝ) • piHatT 2 δ h0 hmono hβ m a (p411_dE δ h0 hmono true m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)) := by
  by_cases h : P411Par a
  · rw [p411_CLvl_of _ _ _ _ h m (c, qP δ h0 hmono m u, qN δ h0 hmono m v),
      p411_anti_dt δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m c u v,
      p411_psi_inr_eq, p411_piHatT_of _ _ _ _ h, sub_eq_add_neg, neg_one_smul]
  · rw [p411_CLvl_not _ _ _ _ h, p411_piHatT_not _ _ _ _ h]
    change (0 : Fh m) = _
    rw [ContinuousLinearMap.id_apply, neg_one_smul, add_neg_cancel]

lemma p411_Cs_rep' (a : ℂ) (m : ℕ) (c : ℝ) (u v : H (3 + m) (δ_nonneg δ h0 hmono m)) : p411_CLvl δ h0 hmono hβ false a m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) =
    (p411_dE δ h0 hmono false m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) +
      (-1 : ℝ) • piHatT 2 δ h0 hmono hβ m a (p411_dE δ h0 hmono false m (c, qP δ h0 hmono m u, qN δ h0 hmono m v))) +
      p411_XCs δ h0 hmono hβ a m ((c, (u, v)) : Er m) := by
  by_cases h : P411Par a
  · rw [p411_CLvl_of _ _ _ _ h m (c, qP δ h0 hmono m u, qN δ h0 hmono m v),
      p411_anti_ds δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m c u v,
      p411_psi_add_inr, p411_psi_inr_eq, p411_XCs_eq δ h0 hmono hβ h m c u v,
      p411_piHatT_of _ _ _ _ h, sub_eq_add_neg, neg_one_smul]
  · have h' : a ∉ omgA := h
    rw [p411_CLvl_not _ _ _ _ h, p411_piHatT_not _ _ _ _ h]
    change (0 : Fh m) = _
    rw [ContinuousLinearMap.id_apply, neg_one_smul, add_neg_cancel, p411_XCs,
      Polyfold.ScOperator.add_apply, Polyfold.ScOperator.add_apply, p411_sum4_of_not _ _ _ _ h',
      p411_sum4_of_not _ _ _ _ h', p411_sum4_of_not _ _ _ _ h', add_zero, add_zero, zero_add]

end Prim

/-- **`D^a_t = π̂_a ∘ ∂_t`** on representatives. -/
theorem p411_Dt_rep (a : ℂ) (m : ℕ) (y : Er m) :
    p411_DLvl δ h0 hmono hβ true a m (Q m y) = p411_SDt δ h0 hmono hβ a m y := by
  obtain ⟨c, u, v⟩ := y
  rw [p411_SP_apply, Glue249.Qrep_apply]
  exact p411_Dt_rep' δ h0 hmono hβ a m c u v

/-- **`D^a_s = π̂_a ∘ ∂_s + ξ₁(a)`** on representatives. -/
theorem p411_Ds_rep (a : ℂ) (m : ℕ) (y : Er m) :
    p411_DLvl δ h0 hmono hβ false a m (Q m y) = p411_SDs δ h0 hmono hβ a m y := by
  obtain ⟨c, u, v⟩ := y
  rw [p411_SDs, Polyfold.ScOperator.add_apply, p411_SP_apply, Glue249.Qrep_apply]
  exact p411_Ds_rep' δ h0 hmono hβ a m c u v

/-- **`C^a_t = (1 - π̂_a) ∘ ∂_t`** on representatives. -/
theorem p411_Ct_rep (a : ℂ) (m : ℕ) (y : Er m) :
    p411_CLvl δ h0 hmono hβ true a m (Q m y) = p411_SCt δ h0 hmono hβ a m y := by
  obtain ⟨c, u, v⟩ := y
  rw [p411_SCt, Polyfold.ScOperator.add_apply, p411_SM_apply, ScOperator.comp_apply,
    Glue249.Qrep_apply]
  exact p411_Ct_rep' δ h0 hmono hβ a m c u v

/-- **`C^a_s = (1 - π̂_a) ∘ ∂_s + ξ₂(a)`** on representatives. -/
theorem p411_Cs_rep (a : ℂ) (m : ℕ) (y : Er m) :
    p411_CLvl δ h0 hmono hβ false a m (Q m y) = p411_SCs δ h0 hmono hβ a m y := by
  obtain ⟨c, u, v⟩ := y
  rw [p411_SCs, Polyfold.ScOperator.add_apply, Polyfold.ScOperator.add_apply, p411_SM_apply,
    ScOperator.comp_apply, Glue249.Qrep_apply]
  exact p411_Cs_rep' δ h0 hmono hβ a m c u v

end Rep

end GWMemoir.Neck

import GWMemoir.Prop411Fam
import GWMemoir.Splicing249

/-!
# Proposition 4.11

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.11 (p. 106),
proof in Appendix 5.5 (pp. 160–164).

For `0 < |a| < 1/2` and `η ∈ E`,
`D^a_t η = Φ̂_a⁻¹(∂_t(⊕_a η), 0)`, `D^a_s η = Φ̂_a⁻¹(∂_s(⊕_a η), 0)`,
`C^a_t η = Φ̂_a⁻¹(0, ∂_t(⊖_a η))`, `C^a_s η = Φ̂_a⁻¹(0, ∂_s(⊖_a η))`,
with `Φ̂_a` the total hat gluing (`hatGluingScIso`), and `D^0 = ∂`, `C^0 = 0`
(`GWMemoir.Neck.p411_DLvl`, `GWMemoir.Neck.p411_CLvl`).

**Proposition 4.11.** The maps `B_{1/2} ⊕ E → F`, `(a, η) ↦ D^a_s η, D^a_t η, C^a_s η, C^a_t η`,
are sc-smooth, and for every `m` there is `C_m > 0`, independent of `a`, with
`‖D^a η‖_{F_m}, ‖C^a η‖_{F_m} ≤ C_m ‖η‖_{E_m}`.

* `p411_DsOp`, …: for each `a` the four maps are sc-operators `E → F`.
* `isScFam_p411_DsOp`, …: the four families are in the class `IsScFam n` for every `n` (descent
  along `Glue249.Qrep` of the families `p411_SDs`, …).
* `memoir_proposition_4_11`: the statement `MemoirProposition411`, for every strictly increasing
  `δ` with `δ_0 ≥ 0` and every cut-off `β`.
* `memoir_proposition_4_11_witness`: the weights `δ_m = (m + 1) c`, `c > 0`, and the standard
  cut-off.

As in the rest of `GWMemoir`, the maps are real-valued (the `ℝ^{2n}`-valued maps are their
`2n`-fold products), and the level norms are the product norms, equivalent to the Hilbert norms
of the memoir.
-/

open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

section Main

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Er" => Glue249.Erep δ h0 hmono
local notation "Fh" => scFHat 2 δ h0 hmono
local notation "Ep" => scPair δ h0 hmono
local notation "Q" => Glue249.Qrep δ h0 hmono
local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

/-! ## 1. The sc-operators -/

/-- Level maps on `E` agreeing with an sc-operator on representatives form an sc-operator. -/
def p411_ofRep (T : ∀ m, Ep m →L[ℝ] Fh m) (S : ScOperator Er Fh)
    (hTS : ∀ m y, T m (Q m y) = S m y) : ScOperator Ep Fh where
  lvl := T
  incl_comm m x := by
    obtain ⟨y, rfl⟩ := Glue249.Qrep_surjective δ h0 hmono (m + 1) x
    rw [hTS, (Glue249.Qrep δ h0 hmono).incl_comm, hTS]
    exact S.incl_comm m y

/-- `D^a_s` as an sc-operator `E → F`. -/
def p411_DsOp (a : ℂ) : ScOperator Ep Fh :=
  p411_ofRep δ h0 hmono (p411_DLvl δ h0 hmono hβ false a) (p411_SDs δ h0 hmono hβ a)
    (p411_Ds_rep δ h0 hmono hβ a)

/-- `D^a_t` as an sc-operator `E → F`. -/
def p411_DtOp (a : ℂ) : ScOperator Ep Fh :=
  p411_ofRep δ h0 hmono (p411_DLvl δ h0 hmono hβ true a) (p411_SDt δ h0 hmono hβ a)
    (p411_Dt_rep δ h0 hmono hβ a)

/-- `C^a_s` as an sc-operator `E → F`. -/
def p411_CsOp (a : ℂ) : ScOperator Ep Fh :=
  p411_ofRep δ h0 hmono (p411_CLvl δ h0 hmono hβ false a) (p411_SCs δ h0 hmono hβ a)
    (p411_Cs_rep δ h0 hmono hβ a)

/-- `C^a_t` as an sc-operator `E → F`. -/
def p411_CtOp (a : ℂ) : ScOperator Ep Fh :=
  p411_ofRep δ h0 hmono (p411_CLvl δ h0 hmono hβ true a) (p411_SCt δ h0 hmono hβ a)
    (p411_Ct_rep δ h0 hmono hβ a)

/-! ## 2. The families are in the class -/

theorem isScFam_p411_DsOp (n : ℕ) : IsScFam n ℂ Ep Fh B2 (p411_DsOp δ h0 hmono hβ) :=
  IsScFam.descend (isOpen_ballπ _) Q (Glue249.Qrep_surjective δ h0 hmono)
    (fun a _ m y => p411_Ds_rep δ h0 hmono hβ a m y) (isScFam_p411_SDs δ h0 hmono hβ n)

theorem isScFam_p411_DtOp (n : ℕ) : IsScFam n ℂ Ep Fh B2 (p411_DtOp δ h0 hmono hβ) :=
  IsScFam.descend (isOpen_ballπ _) Q (Glue249.Qrep_surjective δ h0 hmono)
    (fun a _ m y => p411_Dt_rep δ h0 hmono hβ a m y) (isScFam_p411_SDt δ h0 hmono hβ n)

theorem isScFam_p411_CsOp (n : ℕ) : IsScFam n ℂ Ep Fh B2 (p411_CsOp δ h0 hmono hβ) :=
  IsScFam.descend (isOpen_ballπ _) Q (Glue249.Qrep_surjective δ h0 hmono)
    (fun a _ m y => p411_Cs_rep δ h0 hmono hβ a m y) (isScFam_p411_SCs δ h0 hmono hβ n)

theorem isScFam_p411_CtOp (n : ℕ) : IsScFam n ℂ Ep Fh B2 (p411_CtOp δ h0 hmono hβ) :=
  IsScFam.descend (isOpen_ballπ _) Q (Glue249.Qrep_surjective δ h0 hmono)
    (fun a _ m y => p411_Ct_rep δ h0 hmono hβ a m y) (isScFam_p411_SCt δ h0 hmono hβ n)

/-! ## 3. Sc-smoothness -/

theorem p411_isScSmooth_Ds :
    IsScSmooth (E := (ScBanach.const ℂ).prod Ep) (F := Fh) {p | ‖p.1‖ < 1 / 2}
      (p411_Ds δ h0 hmono hβ) := fun n =>
  (isScFam_p411_DsOp δ h0 hmono hβ n).isSck (isOpen_ballπ _)

theorem p411_isScSmooth_Dt :
    IsScSmooth (E := (ScBanach.const ℂ).prod Ep) (F := Fh) {p | ‖p.1‖ < 1 / 2}
      (p411_Dt δ h0 hmono hβ) := fun n =>
  (isScFam_p411_DtOp δ h0 hmono hβ n).isSck (isOpen_ballπ _)

theorem p411_isScSmooth_Cs :
    IsScSmooth (E := (ScBanach.const ℂ).prod Ep) (F := Fh) {p | ‖p.1‖ < 1 / 2}
      (p411_Cs δ h0 hmono hβ) := fun n =>
  (isScFam_p411_CsOp δ h0 hmono hβ n).isSck (isOpen_ballπ _)

theorem p411_isScSmooth_Ct :
    IsScSmooth (E := (ScBanach.const ℂ).prod Ep) (F := Fh) {p | ‖p.1‖ < 1 / 2}
      (p411_Ct δ h0 hmono hβ) := fun n =>
  (isScFam_p411_CtOp δ h0 hmono hβ n).isSck (isOpen_ballπ _)

/-! ## 4. The bounds, uniform in `a` -/

/-- A family of sc-operators bounded on every level uniformly in `a`. -/
def P411Unif {X : ScBanach} (S : ℂ → ScOperator X Fh) : Prop :=
  ∀ m, ∃ C, 0 ≤ C ∧ ∀ a (y : X m), ‖S a m y‖ ≤ C * ‖y‖

lemma p411_unif_add {X : ScBanach} {S₁ S₂ : ℂ → ScOperator X Fh} (h₁ : P411Unif δ h0 hmono S₁)
    (h₂ : P411Unif δ h0 hmono S₂) : P411Unif δ h0 hmono (fun a => S₁ a + S₂ a) := fun m => by
  obtain ⟨C₁, hC₁, b₁⟩ := h₁ m
  obtain ⟨C₂, hC₂, b₂⟩ := h₂ m
  refine ⟨C₁ + C₂, by positivity, fun a y => ?_⟩
  rw [Polyfold.ScOperator.add_apply]
  calc _ ≤ ‖S₁ a m y‖ + ‖S₂ a m y‖ := norm_add_le _ _
    _ ≤ C₁ * ‖y‖ + C₂ * ‖y‖ := add_le_add (b₁ a y) (b₂ a y)
    _ = _ := by ring

lemma p411_unif_const {X : ScBanach} (S : ScOperator X Fh) :
    P411Unif δ h0 hmono (fun _ => S) := fun m =>
  ⟨‖S m‖, norm_nonneg _, fun _ y => (S m).le_opNorm y⟩

lemma p411_unif_sum4 {X : ScBanach} (t₁ t₂ t₃ t₄ : Term0K δ h0 hmono X Fh) :
    P411Unif δ h0 hmono (p411_sum4 t₁ t₂ t₃ t₄) := fun m => p411_sum4_unif t₁ t₂ t₃ t₄ m

lemma p411_unif_SP (b : Bool) : P411Unif δ h0 hmono (p411_SP δ h0 hmono hβ b) := fun m => by
  obtain ⟨C, hC, hb⟩ := piHatT_bound 2 δ h0 hmono hβ m
  refine ⟨C * (‖p411_dE δ h0 hmono b m‖ * ‖Q m‖), by positivity, fun a y => ?_⟩
  rw [p411_SP_apply]
  calc _ ≤ ‖piHatT 2 δ h0 hmono hβ m a‖ * ‖p411_dE δ h0 hmono b m (Q m y)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (‖p411_dE δ h0 hmono b m‖ * (‖Q m‖ * ‖y‖)) := by
        gcongr
        · exact hb a
        · exact ((p411_dE δ h0 hmono b m).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((Q m).le_opNorm y) (norm_nonneg _))
    _ = _ := by ring

lemma p411_unif_SM (b : Bool) : P411Unif δ h0 hmono (p411_SM δ h0 hmono hβ b) := fun m => by
  obtain ⟨C, hC, hb⟩ := p411_unif_SP δ h0 hmono hβ b m
  refine ⟨C, hC, fun a y => ?_⟩
  rw [p411_SM_apply, norm_smul, norm_neg, norm_one, one_mul, ← p411_SP_apply]
  exact hb a y

lemma p411_unif_SDs : P411Unif δ h0 hmono (p411_SDs δ h0 hmono hβ) :=
  p411_unif_add δ h0 hmono (p411_unif_SP δ h0 hmono hβ false) (p411_unif_sum4 δ h0 hmono _ _ _ _)

lemma p411_unif_SCt : P411Unif δ h0 hmono (p411_SCt δ h0 hmono hβ) :=
  p411_unif_add δ h0 hmono (p411_unif_const δ h0 hmono _) (p411_unif_SM δ h0 hmono hβ true)

lemma p411_unif_SCs : P411Unif δ h0 hmono (p411_SCs δ h0 hmono hβ) :=
  p411_unif_add δ h0 hmono (p411_unif_add δ h0 hmono (p411_unif_const δ h0 hmono _)
      (p411_unif_SM δ h0 hmono hβ false))
    (p411_unif_add δ h0 hmono (p411_unif_add δ h0 hmono (p411_unif_sum4 δ h0 hmono _ _ _ _)
      (p411_unif_sum4 δ h0 hmono _ _ _ _)) (p411_unif_sum4 δ h0 hmono _ _ _ _))

/-- The bound on `E` from the bound on representatives (open mapping for `Q`). -/
theorem p411_bound_of_rep (T : ℂ → ∀ m, Ep m →L[ℝ] Fh m) (S : ℂ → ScOperator Er Fh)
    (hS : P411Unif δ h0 hmono S) (hTS : ∀ a m y, T a m (Q m y) = S a m y) (m : ℕ) :
    ∃ C, 0 < C ∧ ∀ a (η : Ep m), ‖T a m η‖ ≤ C * ‖η‖ := by
  obtain ⟨C, hC, hb⟩ := hS m
  obtain ⟨K, hK, hpre⟩ := (Q m).exists_preimage_norm_le (Glue249.Qrep_surjective δ h0 hmono m)
  refine ⟨C * K + 1, by positivity, fun a η => ?_⟩
  obtain ⟨y, rfl, hy⟩ := hpre η
  rw [hTS]
  calc _ ≤ C * ‖y‖ := hb a y
    _ ≤ C * (K * ‖Q m y‖) := mul_le_mul_of_nonneg_left hy hC
    _ ≤ (C * K + 1) * ‖Q m y‖ := by nlinarith [norm_nonneg (Q m y)]

end Main

/-! ## 5. The statement -/

/-- **Proposition 4.11** (Memoir p. 106): the maps `B_{1/2} ⊕ E → F`,
`(a, η) ↦ D^a_s η, D^a_t η, C^a_s η, C^a_t η`, are sc-smooth; for every `a` they are
sc-operators `E → F`; for every `m` there is `C_m > 0`, independent of `a`, bounding all four on
level `m`; and `D^0 = ∂`, `C^0 = 0`. -/
def MemoirProposition411 (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ}
    (hβ : IsCutoff β) : Prop :=
  IsScSmooth (E := (ScBanach.const ℂ).prod (scPair δ h0 hmono)) (F := scFHat 2 δ h0 hmono)
      {p | ‖p.1‖ < 1 / 2} (p411_Ds δ h0 hmono hβ) ∧
    IsScSmooth (E := (ScBanach.const ℂ).prod (scPair δ h0 hmono)) (F := scFHat 2 δ h0 hmono)
      {p | ‖p.1‖ < 1 / 2} (p411_Dt δ h0 hmono hβ) ∧
    IsScSmooth (E := (ScBanach.const ℂ).prod (scPair δ h0 hmono)) (F := scFHat 2 δ h0 hmono)
      {p | ‖p.1‖ < 1 / 2} (p411_Cs δ h0 hmono hβ) ∧
    IsScSmooth (E := (ScBanach.const ℂ).prod (scPair δ h0 hmono)) (F := scFHat 2 δ h0 hmono)
      {p | ‖p.1‖ < 1 / 2} (p411_Ct δ h0 hmono hβ) ∧
    (∀ (b : Bool) (a : ℂ), (∃ T : ScOperator (scPair δ h0 hmono) (scFHat 2 δ h0 hmono),
        ∀ m, T m = p411_DLvl δ h0 hmono hβ b a m) ∧
      ∃ T : ScOperator (scPair δ h0 hmono) (scFHat 2 δ h0 hmono),
        ∀ m, T m = p411_CLvl δ h0 hmono hβ b a m) ∧
    (∀ m, ∃ C, 0 < C ∧ ∀ (a : ℂ), ‖a‖ < 1 / 2 → ∀ η : (scPair δ h0 hmono) m,
      ‖p411_DLvl δ h0 hmono hβ false a m η‖ ≤ C * ‖η‖ ∧
      ‖p411_DLvl δ h0 hmono hβ true a m η‖ ≤ C * ‖η‖ ∧
      ‖p411_CLvl δ h0 hmono hβ false a m η‖ ≤ C * ‖η‖ ∧
      ‖p411_CLvl δ h0 hmono hβ true a m η‖ ≤ C * ‖η‖) ∧
    (∀ (b : Bool) m, p411_DLvl δ h0 hmono hβ b 0 m = p411_dE δ h0 hmono b m ∧
      p411_CLvl δ h0 hmono hβ b 0 m = 0)

/-- **Proposition 4.11** (Memoir p. 106, proof in Appendix 5.5), for every strictly increasing
`δ` with `δ_0 ≥ 0` and every cut-off `β`. -/
theorem memoir_proposition_4_11 (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ}
    (hβ : IsCutoff β) : MemoirProposition411 δ h0 hmono hβ := by
  refine ⟨p411_isScSmooth_Ds δ h0 hmono hβ, p411_isScSmooth_Dt δ h0 hmono hβ,
    p411_isScSmooth_Cs δ h0 hmono hβ, p411_isScSmooth_Ct δ h0 hmono hβ, ?_, ?_,
    fun b m => ⟨p411_DLvl_zero δ h0 hmono hβ b m, p411_CLvl_zero δ h0 hmono hβ b m⟩⟩
  · intro b a
    cases b
    · exact ⟨⟨p411_DsOp δ h0 hmono hβ a, fun _ => rfl⟩, ⟨p411_CsOp δ h0 hmono hβ a, fun _ => rfl⟩⟩
    · exact ⟨⟨p411_DtOp δ h0 hmono hβ a, fun _ => rfl⟩, ⟨p411_CtOp δ h0 hmono hβ a, fun _ => rfl⟩⟩
  · intro m
    obtain ⟨C₁, hC₁, b₁⟩ := p411_bound_of_rep δ h0 hmono _ _ (p411_unif_SDs δ h0 hmono hβ)
      (p411_Ds_rep δ h0 hmono hβ) m
    obtain ⟨C₂, hC₂, b₂⟩ := p411_bound_of_rep δ h0 hmono _ _ (p411_unif_SP δ h0 hmono hβ true)
      (p411_Dt_rep δ h0 hmono hβ) m
    obtain ⟨C₃, hC₃, b₃⟩ := p411_bound_of_rep δ h0 hmono _ _ (p411_unif_SCs δ h0 hmono hβ)
      (p411_Cs_rep δ h0 hmono hβ) m
    obtain ⟨C₄, hC₄, b₄⟩ := p411_bound_of_rep δ h0 hmono _ _ (p411_unif_SCt δ h0 hmono hβ)
      (p411_Ct_rep δ h0 hmono hβ) m
    refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun a _ η => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (b₁ a η).trans (by gcongr; linarith)
    · exact (b₂ a η).trans (by gcongr; linarith)
    · exact (b₃ a η).trans (by gcongr; linarith)
    · exact (b₄ a η).trans (by gcongr; linarith)

/-- **Witness**: for the weights `δ_m = (m + 1) c`, `c > 0`, and the standard cut-off, the
hypotheses hold and Proposition 4.11 holds. -/
theorem memoir_proposition_4_11_witness {c : ℝ} (hc : 0 < c) :
    ∃ (h0 : 0 ≤ spl249_δ c 0) (hmono : StrictMono (spl249_δ c)),
      MemoirProposition411 (spl249_δ c) h0 hmono isCutoff_stdCutoff :=
  ⟨(spl249_δ_pos hc).le, spl249_δ_mono hc, memoir_proposition_4_11 _ _ _ _⟩

end GWMemoir.Neck

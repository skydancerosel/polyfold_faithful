import GWMemoir.P1CornerSig
import GWMemoir.P1CornerInj
import GWMemoir.P1CornerCR
import GWMemoir.SaUnifFam

/-!
# The set `O_C` of the corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69)
and Definition 3.9 (p. 70), for the corner strata of `M̄₀,₃(ℙ¹, 1)` on the chain `chain3`.
The gluing parameters are `(a₁, a₂) ∈ ℂ × ℂ`, read in `ℂ^{chain3.k}` through the isometry
`p1ccrPar` (`GWMemoir.P1CornerCR`).  The set of the chart is the splicing core read in these
coordinates and cut to `‖(a₁, a₂)‖ < ρ_C = min(1/2, ntA0 C)`:
`O_C = {((a₁, a₂), x) | (![a₁, a₂], x) ∈ ntO C β r, ‖(a₁, a₂)‖ < ρ_C}`.

## What is formalized

* `p1cuRetr`: an sc-smooth retraction of `ℂ^{chain3.k} ⊕ E` read through `p1ccrRe p1ccrPar`;
  **`p1cu_isScRetract_pre`**: the preimage of an sc-smooth retract under `p1ccrRe p1ccrPar` is
  an sc-smooth retract of `(ℂ × ℂ) ⊕ E`;
* `p1cuRho C = min(1/2, ntA0 C)`, `p1cuO C β r`, **`p1cu_isScRetract`**, `p1cuO0`,
  **`p1cuPoly`**: `O_C` as an M-polyfold;
* `p1cuO_mem_iff`, `p1cuPt` (the point of `p1coO C r`), `p1cu_lt_spA1`, `p1cu_core`: the
  hypotheses of `GWMemoir.p1c_inj` on `O_C`;
* `p1cuO_sub_cr`: `O_C ⊆ p1ccrDom C hcap` for `r ≤ ntIdxRad C hcap`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. A retract read through `p1ccrRe` -/

section Re

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {E : ScBanach} (L : V' ≃ₗᵢ[ℝ] V)

lemma p1cu_univ_quadrant : IsPartialQuadrant (parDom V' E) (univ ×ˢ univ) := by
  rw [univ_prod_univ]; exact isPartialQuadrant_univ _

/-- **A retraction read through `L × id`**: `z ↦ (L⁻¹ × id) R ((L × id) z)` on the preimage of
`U_R`. -/
def p1cuRetr (R : ScRetraction (parDom V E) (univ ×ˢ univ)) :
    ScRetraction (parDom V' E) (univ ×ˢ univ) where
  U := (p1ccrRe L E 0) ⁻¹' R.U
  toFun z := p1ccrRe L.symm E 0 (R (p1ccrRe L E 0 z))
  relOpen := by
    obtain ⟨W, hW, hU⟩ := R.relOpen.relOpen
    refine ⟨p1cu_univ_quadrant, (p1ccrRe L E 0) ⁻¹' W,
      hW.preimage (p1ccrRe L E 0).continuous, ?_⟩
    rw [hU, univ_prod_univ, inter_univ, univ_prod_univ, inter_univ]
  mapsTo z hz := by
    change p1ccrRe L E 0 (p1ccrRe L.symm E 0 (R (p1ccrRe L E 0 z))) ∈ R.U
    rw [p1ccrRe_apply_symm]
    exact R.mapsTo hz
  isScSmooth := by
    have hUo : IsOpen ((p1ccrRe L E 0) ⁻¹' R.U) := by
      obtain ⟨W, hW, hU⟩ := R.relOpen.relOpen
      rw [hU, univ_prod_univ, inter_univ]
      exact hW.preimage (p1ccrRe L E 0).continuous
    have hD := (relOpen_of_isOpen hUo).isScDomain
    have h1 : IsScSmooth ((p1ccrRe L E 0) ⁻¹' R.U) (R ∘ p1ccrRe L E 0) :=
      R.isScSmooth.comp hD R.isScDomain ((p1ccrRe L E).isScSmooth hD) fun _ hx => hx
    exact ((p1ccrRe L.symm E).isScSmooth (isScDomain_univ _)).comp hD (isScDomain_univ _) h1
      (mapsTo_univ _ _)
  idem z hz := by
    rw [p1ccrRe_apply_symm, R.idem _ hz]

lemma p1cuRetr_retract (R : ScRetraction (parDom V E) (univ ×ˢ univ)) :
    (p1cuRetr L R).retract = (p1ccrRe L E 0) ⁻¹' R.retract := by
  ext z
  rw [ScRetraction.mem_retract_iff, mem_preimage, ScRetraction.mem_retract_iff]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · have e := congrArg (p1ccrRe L E 0) h
    change p1ccrRe L E 0 (p1ccrRe L.symm E 0 (R (p1ccrRe L E 0 z))) = _ at e
    rwa [p1ccrRe_apply_symm] at e
  · change p1ccrRe L.symm E 0 (R (p1ccrRe L E 0 z)) = z
    rw [h, p1ccrRe_symm_apply]

/-- **The preimage of a retract under `L × id`** is an sc-smooth retract of `V' ⊕ E`. -/
theorem p1cu_isScRetract_pre {O : Set ((parDom V E) 0)}
    (hO : IsScRetract (parDom V E) (univ ×ˢ univ) O) :
    IsScRetract (parDom V' E) (univ ×ˢ univ) ((p1ccrRe L E 0) ⁻¹' O) := by
  obtain ⟨R, rfl⟩ := hO
  exact ⟨p1cuRetr L R, p1cuRetr_retract L R⟩

end Re

/-! ## 2. The set `O_C` -/

section Set

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The cut in the gluing parameters: `ρ_C = min(1/2, ntA0 C)`. -/
def p1cuRho : ℝ := min (1 / 2) (ntA0 C)

lemma p1cuRho_pos : 0 < p1cuRho C := lt_min (by norm_num) (ntA0_pos C)

lemma p1cuRho_le_half : p1cuRho C ≤ 1 / 2 := min_le_left _ _

lemma p1cuRho_le_A0 : p1cuRho C ≤ ntA0 C := min_le_right _ _

/-- **The set `O_C` of the corner chart**: the points `((a₁, a₂), x)` of `(ℂ × ℂ) ⊕ E_c` with
`(![a₁, a₂], x) ∈ ntO C β r` and `‖(a₁, a₂)‖ < ρ_C`. -/
def p1cuO (r : ℝ) : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0) :=
  (p1ccrRe p1ccrPar (ntEuSc C) 0) ⁻¹' ntO C hβ r ∩ {q | ‖q.1‖ < p1cuRho C}

lemma p1cuO_mem_iff {r : ℝ} {q : (parDom (ℂ × ℂ) (ntEuSc C)) 0} :
    q ∈ p1cuO C hβ r ↔ ‖q.1‖ < ntSpA1 C ∧ ntProj C hβ (p1ccrPar q.1) q.2 = q.2 ∧ ‖q.2‖ < r ∧
      ‖q.1‖ < p1cuRho C := by
  change (p1ccrPar q.1, q.2) ∈ ntO C hβ r ∧ _ ↔ _
  rw [ntO_mem_iff, LinearIsometryEquiv.norm_map, and_assoc, and_assoc]
  exact Iff.rfl

/-- **`O_C` is an sc-smooth retract** of `(ℂ × ℂ) ⊕ E_c`: an open subset of the splicing core,
read through `p1ccrPar`. -/
theorem p1cu_isScRetract (r : ℝ) :
    IsScRetract (parDom (ℂ × ℂ) (ntEuSc C)) (univ ×ˢ univ) (p1cuO C hβ r) :=
  proposition_2_3_1_one (p1cu_isScRetract_pre p1ccrPar (nt_isScRetract C hβ r))
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

/-- **The centre `0` of `O_C`**, for `r > 0`. -/
def p1cuO0 {r : ℝ} (hr : 0 < r) : p1cuO C hβ r :=
  ⟨0, (p1cuO_mem_iff C hβ).2 ⟨by rw [Prod.fst_zero, norm_zero]; exact ntSpA1_pos C,
    by rw [Prod.snd_zero, map_zero], by rw [Prod.snd_zero, norm_zero]; exact hr,
    by rw [Prod.fst_zero, norm_zero]; exact p1cuRho_pos C⟩⟩

/-- **`O_C` as an M-polyfold**: the sc-smooth retract with its single chart, on `ULift O_C`. -/
abbrev p1cuPoly {r : ℝ} (hr : 0 < r) : MPolyfold (ULift.{1} (p1cuO C hβ r)) :=
  saUPolyR (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hr)

/-- **`O_C` lies in the domain of the Cauchy–Riemann conclusions** for `r ≤ ntIdxRad C hcap`. -/
lemma p1cuO_sub_cr (hcap : NTNodeDiscs ntCentre3) {r : ℝ} (hr : r ≤ ntIdxRad C hcap) :
    p1cuO C hβ r ⊆ p1ccrDom C hcap := fun q hq => by
  obtain ⟨-, -, hx, ha⟩ := (p1cuO_mem_iff C hβ).1 hq
  exact ⟨lt_of_lt_of_le ha (p1cuRho_le_A0 C), lt_of_lt_of_le hx hr⟩

variable {C hβ} {r : ℝ}

lemma p1cu_lt_spA1 (q : p1cuO C hβ r) : ‖q.1.1‖ < ntSpA1 C :=
  ((p1cuO_mem_iff C hβ).1 q.2).1

lemma p1cu_core (q : p1cuO C hβ r) : ntProj C hβ (p1ccrPar q.1.1) q.1.2 = q.1.2 :=
  ((p1cuO_mem_iff C hβ).1 q.2).2.1

lemma p1cu_lt_r (q : p1cuO C hβ r) : ‖q.1.2‖ < r :=
  ((p1cuO_mem_iff C hβ).1 q.2).2.2.1

lemma p1cu_lt_rho (q : p1cuO C hβ r) : ‖q.1.1‖ < p1cuRho C :=
  ((p1cuO_mem_iff C hβ).1 q.2).2.2.2

/-- **`O_C ⊆ p1coO C r`**: `‖a₁‖, ‖a₂‖ ≤ ‖(a₁, a₂)‖ < 1/2`. -/
lemma p1cu_mem_coO (q : p1cuO C hβ r) : q.1 ∈ p1coO C r := by
  have h := lt_of_lt_of_le (p1cu_lt_rho q) (p1cuRho_le_half C)
  rw [Prod.norm_def, max_lt_iff] at h
  exact ⟨h.1, h.2, p1cu_lt_r q⟩

/-- The point of `p1coO C r` of a point of `O_C`. -/
def p1cuPt (q : p1cuO C hβ r) : p1coO C r := ⟨q.1, p1cu_mem_coO q⟩

lemma p1cuPt_val (q : p1cuO C hβ r) : (p1cuPt q).1 = q.1 := rfl

lemma p1cuPt_injective : Injective (p1cuPt (C := C) (hβ := hβ) (r := r)) := fun _ _ e => by
  have e' := congrArg Subtype.val e
  exact Subtype.ext e'

lemma p1cuPt_O0 (hr : 0 < r) : p1cuPt (p1cuO0 C hβ hr) = p1coO0 hr := rfl

end Set

end GWMemoir

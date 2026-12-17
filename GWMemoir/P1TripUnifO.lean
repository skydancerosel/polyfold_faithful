import GWMemoir.P1TripP312NT

/-!
# The set `O_T` of the chart at the triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69)
and Definition 3.9 (p. 70), for the stratum `D₁₂₃` of `M̄₀,₃(ℙ¹, 1)`.  The set of the chart is
`O_T = Λ₀ × {(a, η) ∈ ntO C β r | ‖a‖ < a₁}`, read in the coordinates `(λ, a, η)` of
`(Λ × V) ⊕ E` with `κ = κ₀ + λ`, the order of `GWMemoir.P1TripCR` (`p1trcDom`, `parPr`).

## What is formalized

* `p1tuLift`, `p1tuFst`: the sc-operators `(a, η) ↦ (0, a, η)` and `(λ, a, η) ↦ (λ, 0, 0)`;
* `p1tuRetr`: an sc-smooth retraction `R` of `V ⊕ E` lifts to `(λ, a, η) ↦ (λ, R(a, η))`;
  **`p1tu_isScRetract_pr`**: the preimage under `parPr` of an sc-smooth retract of `V ⊕ E` is an
  sc-smooth retract of `(Λ × V) ⊕ E`;
* `p1tuCore C β r = {(a, η) ∈ ntO C β r | ‖a‖ < a₁}`, `p1tuO Λ₀ κ₀ = p1trcDom Λ₀ κ₀ p1tuCore`;
  **`p1tu_isScRetract`**: `O_T` is an sc-smooth retract, for `Λ₀` open;
* `p1tuO0`: the centre `(0, 0, 0)`; **`p1tuPoly`**: `O_T` as an M-polyfold;
* `p1tuPt`, `p1tuLam`: the point `(a, η)` of `ntO` and `κ₀ + λ ∈ Λ_λ` of a point of `O_T`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Lifting a retract along the projection `parPr` -/

section Lift

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {E : ScBanach}

variable (Λ V E) in
/-- The lift `(a, η) ↦ (0, a, η)` as an sc-operator. -/
def p1tuLift : ScOperator (parDom V E) (parDom (Λ × V) E) where
  lvl m := parLift Λ m
  incl_comm _ _ := rfl

variable (Λ V E) in
/-- The sc-operator `(λ, a, η) ↦ (λ, 0, 0)`. -/
def p1tuFst : ScOperator (parDom (Λ × V) E) (parDom (Λ × V) E) where
  lvl m := ((ContinuousLinearMap.inl ℝ Λ V).comp ((ContinuousLinearMap.fst ℝ Λ V).comp
    (ContinuousLinearMap.fst ℝ (Λ × V) (E m)))).prod 0
  incl_comm m _ := Prod.ext rfl (map_zero (E.incl m))

lemma p1tuLift_apply (w : (parDom V E) 0) : p1tuLift Λ V E 0 w = ((0, w.1), w.2) := rfl

lemma p1tuFst_apply (z : (parDom (Λ × V) E) 0) : p1tuFst Λ V E 0 z = ((z.1.1, 0), 0) := rfl

lemma p1tu_pr_lift (w : (parDom V E) 0) : parPr Λ V E 0 (p1tuLift Λ V E 0 w) = w := rfl

lemma p1tu_pr_fst (z : (parDom (Λ × V) E) 0) : parPr Λ V E 0 (p1tuFst Λ V E 0 z) = 0 := rfl

lemma p1tu_fst_lift (w : (parDom V E) 0) : p1tuFst Λ V E 0 (p1tuLift Λ V E 0 w) = 0 := rfl

lemma p1tu_fst_fst (z : (parDom (Λ × V) E) 0) :
    p1tuFst Λ V E 0 (p1tuFst Λ V E 0 z) = p1tuFst Λ V E 0 z := rfl

lemma p1tu_decomp (z : (parDom (Λ × V) E) 0) :
    p1tuFst Λ V E 0 z + p1tuLift Λ V E 0 (parPr Λ V E 0 z) = z := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change z.1.1 + 0 = z.1.1; rw [add_zero]
  · change 0 + z.1.2 = z.1.2; rw [zero_add]
  · change 0 + z.2 = z.2; rw [zero_add]

lemma p1tu_univ_quadrant :
    IsPartialQuadrant (parDom (Λ × V) E) (univ ×ˢ univ) := by
  rw [univ_prod_univ]; exact isPartialQuadrant_univ _

/-- **The lift of a retraction**: `(λ, a, η) ↦ (λ, R(a, η))` on `{(a, η) ∈ U_R}`. -/
def p1tuRetr (R : ScRetraction (parDom V E) (univ ×ˢ univ)) :
    ScRetraction (parDom (Λ × V) E) (univ ×ˢ univ) where
  U := (parPr Λ V E 0) ⁻¹' R.U
  toFun z := p1tuFst Λ V E 0 z + p1tuLift Λ V E 0 (R (parPr Λ V E 0 z))
  relOpen := by
    obtain ⟨W, hW, hU⟩ := R.relOpen.relOpen
    refine ⟨p1tu_univ_quadrant, (parPr Λ V E 0) ⁻¹' W, hW.preimage (parPr Λ V E 0).continuous,
      ?_⟩
    rw [hU, univ_prod_univ, inter_univ, univ_prod_univ, inter_univ]
  mapsTo z hz := by
    change parPr Λ V E 0 (p1tuFst Λ V E 0 z + p1tuLift Λ V E 0 (R (parPr Λ V E 0 z))) ∈ R.U
    rw [map_add, p1tu_pr_fst, p1tu_pr_lift, zero_add]
    exact R.mapsTo hz
  isScSmooth := by
    have hUo : IsOpen ((parPr Λ V E 0) ⁻¹' R.U) := by
      obtain ⟨W, hW, hU⟩ := R.relOpen.relOpen
      rw [hU, univ_prod_univ, inter_univ]
      exact hW.preimage (parPr Λ V E 0).continuous
    have hD := (relOpen_of_isOpen hUo).isScDomain
    refine IsScSmooth.add hD ((p1tuFst Λ V E).isScSmooth hD) ?_
    have h1 : IsScSmooth ((parPr Λ V E 0) ⁻¹' R.U) (R ∘ parPr Λ V E 0) :=
      R.isScSmooth.comp hD R.isScDomain ((parPr Λ V E).isScSmooth hD) fun _ hx => hx
    exact ((p1tuLift Λ V E).isScSmooth (isScDomain_univ _)).comp hD (isScDomain_univ _) h1
      (mapsTo_univ _ _)
  idem z hz := by
    have e : parPr Λ V E 0 (p1tuFst Λ V E 0 z + p1tuLift Λ V E 0 (R (parPr Λ V E 0 z))) =
        R (parPr Λ V E 0 z) := by
      rw [map_add, p1tu_pr_fst, p1tu_pr_lift, zero_add]
    have e2 : p1tuFst Λ V E 0 (p1tuFst Λ V E 0 z + p1tuLift Λ V E 0 (R (parPr Λ V E 0 z))) =
        p1tuFst Λ V E 0 z := by
      rw [map_add, p1tu_fst_fst, p1tu_fst_lift, add_zero]
    change p1tuFst Λ V E 0 (p1tuFst Λ V E 0 z + p1tuLift Λ V E 0 (R (parPr Λ V E 0 z))) +
        p1tuLift Λ V E 0 (R (parPr Λ V E 0 (p1tuFst Λ V E 0 z +
          p1tuLift Λ V E 0 (R (parPr Λ V E 0 z))))) = _
    rw [e, e2, R.idem _ hz]

lemma p1tuRetr_retract (R : ScRetraction (parDom V E) (univ ×ˢ univ)) :
    (p1tuRetr (Λ := Λ) R).retract = (parPr Λ V E 0) ⁻¹' R.retract := by
  ext z
  rw [ScRetraction.mem_retract_iff, mem_preimage, ScRetraction.mem_retract_iff]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (parPr Λ V E 0) h
    change parPr Λ V E 0 (p1tuFst Λ V E 0 z + p1tuLift Λ V E 0 (R (parPr Λ V E 0 z))) = _ at this
    rwa [map_add, p1tu_pr_fst, p1tu_pr_lift, zero_add] at this
  · change p1tuFst Λ V E 0 z + p1tuLift Λ V E 0 (R (parPr Λ V E 0 z)) = z
    rw [h]
    exact p1tu_decomp z

/-- **The preimage of a retract under `parPr`**: if `O` is an sc-smooth retract of `V ⊕ E`, then
`{(λ, a, η) | (a, η) ∈ O}` is an sc-smooth retract of `(Λ × V) ⊕ E`. -/
theorem p1tu_isScRetract_pr {O : Set ((parDom V E) 0)}
    (hO : IsScRetract (parDom V E) (univ ×ˢ univ) O) :
    IsScRetract (parDom (Λ × V) E) (univ ×ˢ univ) ((parPr Λ V E 0) ⁻¹' O) := by
  obtain ⟨R, rfl⟩ := hO
  exact ⟨p1tuRetr R, p1tuRetr_retract R⟩

/-- **`p1trcDom Λ₀ κ₀ O` is an sc-smooth retract** for an sc-smooth retract `O` and `Λ₀` open. -/
theorem p1tu_isScRetract_dom {O : Set ((parDom V E) 0)}
    (hO : IsScRetract (parDom V E) (univ ×ˢ univ) O) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ) :
    IsScRetract (parDom (Λ × V) E) (univ ×ˢ univ) (p1trcDom Λ₀ κ₀ O) := by
  have h := proposition_2_3_1_one (p1tu_isScRetract_pr (Λ := Λ) hO)
    (hΛ.preimage (continuous_const.add (continuous_fst.comp continuous_fst)) :
      IsOpen {z : (parDom (Λ × V) E) 0 | κ₀ + z.1.1 ∈ Λ₀})
  rwa [inter_comm] at h

end Lift

/-! ## 2. The set `O_T` -/

section Set

variable (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The splicing core cut to `|a| < a₁`**: `{(a, η) ∈ ntO C β r | ‖a‖ < a₁}`. -/
def p1tuCore (r : ℝ) : Set ((parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0) :=
  ntO C hβ r ∩ {x | ‖x.1‖ < saA1 (p1nb_glueCharts C)}

/-- **The set `O_T` of the chart at `D₁₂₃`**: the points `(λ, a, η)` of `(ℂ × ℂ^1) ⊕ E_c` with
`κ₀ + λ ∈ Λ₀` and `(a, η) ∈ ntO C β r`, `‖a‖ < a₁`. -/
def p1tuO (Λ₀ : Set ℂ) (κ₀ : ℂ) (r : ℝ) :
    Set ((parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :=
  p1trcDom Λ₀ κ₀ (p1tuCore C hβ r)

theorem p1tu_isScRetract_core (r : ℝ) :
    IsScRetract (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) (univ ×ˢ univ) (p1tuCore C hβ r) :=
  proposition_2_3_1_one (nt_isScRetract C hβ r)
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

/-- **`O_T` is an sc-smooth retract** of `(ℂ × ℂ^1) ⊕ E_c`, for `Λ₀` open: the product of `Λ₀`
and an open subset of the splicing core. -/
theorem p1tu_isScRetract {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) (κ₀ : ℂ) (r : ℝ) :
    IsScRetract (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) (univ ×ˢ univ)
      (p1tuO C hβ Λ₀ κ₀ r) :=
  p1tu_isScRetract_dom (p1tu_isScRetract_core C hβ r) hΛ κ₀

lemma p1tuO_mem_iff {Λ₀ : Set ℂ} {κ₀ : ℂ} {r : ℝ}
    {z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0} :
    z ∈ p1tuO C hβ Λ₀ κ₀ r ↔ κ₀ + z.1.1 ∈ Λ₀ ∧ (z.1.2, z.2) ∈ ntO C hβ r ∧
      ‖z.1.2‖ < saA1 (p1nb_glueCharts C) :=
  Iff.rfl

/-- **The centre `(0, 0, 0)` of `O_T`**, for `κ₀ ∈ Λ₀` and `r > 0`. -/
def p1tuO0 {Λ₀ : Set ℂ} {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀) {r : ℝ} (hr : 0 < r) : p1tuO C hβ Λ₀ κ₀ r :=
  ⟨0, (p1tuO_mem_iff C hβ).2 ⟨by rw [Prod.fst_zero, Prod.fst_zero, add_zero]; exact hκ,
    (ntO0 C hβ hr).2, by
      rw [Prod.fst_zero, Prod.snd_zero, norm_zero]; exact saA1_pos _⟩⟩

/-- **`O_T` as an M-polyfold**: the sc-smooth retract with its single chart, on `ULift O_T`. -/
abbrev p1tuPoly {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀) {r : ℝ} (hr : 0 < r) :
    MPolyfold (ULift.{1} (p1tuO C hβ Λ₀ κ₀ r)) :=
  saUPolyR (p1tu_isScRetract C hβ hΛ κ₀ r) (p1tuO0 C hβ hκ hr)

variable {C hβ} {Λ₀ : Set ℂ} {κ₀ : ℂ} {r : ℝ}

/-- The point `(a, η)` of `ntO C β r` of a point `(λ, a, η)` of `O_T`. -/
def p1tuPt (z : p1tuO C hβ Λ₀ κ₀ r) : ntO C hβ r :=
  ⟨parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 0 z.1, z.2.2.1⟩

lemma p1tuPt_val (z : p1tuO C hβ Λ₀ κ₀ r) : (p1tuPt z).1 = (z.1.1.2, z.1.2) := rfl

lemma p1tuPt_lt (z : p1tuO C hβ Λ₀ κ₀ r) : ‖(p1tuPt z).1.1‖ < saA1 (p1nb_glueCharts C) :=
  z.2.2.2

/-- The cross-ratio `κ₀ + λ ∈ Λ_l` of a point of `O_T`, for `Λ₀ ⊆ Λ_l`. -/
lemma p1tuLam {l : ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (z : p1tuO C hβ Λ₀ κ₀ r) :
    P1TripLam l (κ₀ + z.1.1.1) :=
  hΛ z.2.1

/-- **A point of `O_T` is determined by `κ₀ + λ` and `(a, η)`.** -/
lemma p1tu_ext {z z' : p1tuO C hβ Λ₀ κ₀ r} (hk : κ₀ + z.1.1.1 = κ₀ + z'.1.1.1)
    (hx : p1tuPt z = p1tuPt z') : z = z' := by
  have e := congrArg Subtype.val hx
  rw [p1tuPt_val, p1tuPt_val] at e
  have e1 : z.1.1.2 = z'.1.1.2 := (Prod.ext_iff.1 e).1
  have e2 : z.1.2 = z'.1.2 := (Prod.ext_iff.1 e).2
  exact Subtype.ext (Prod.ext (Prod.ext (add_left_cancel hk) e1) e2)

lemma p1tuPt_O0 (hκ : κ₀ ∈ Λ₀) (hr : 0 < r) : p1tuPt (p1tuO0 C hβ hκ hr) = ntO0 C hβ hr :=
  Subtype.ext (map_zero _)

end Set

end GWMemoir

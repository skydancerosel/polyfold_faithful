import GWMemoir.P1BunN4
import GWMemoir.P1TripCRAbs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A factor of moduli which does not enter the section: the strong bundle over a splicing core
with an extra parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (the bundle of
`(0,1)`-forms over a chart and the filled Cauchy–Riemann section, Propositions 4.7, 4.23, 4.25,
pp. 101–121), for a chart whose parameters are `(λ, a) ∈ Λ × V`, where `λ` moves a marked point of a ghost component and does
not enter the section (the charts `T_j` at `D₁₂₃`).

Let `S = (π, X, V_S)` be a splicing with parameters in `V`, `Φ` a family of sc-projections `P_a`
of radius `Φ.r` (the forms along the glued map, defined for `‖a‖ < Φ.r`), and `g` a map into the
forms.  On `(Λ × V) ⊕ X`:

* `p1bcSpl`: the splicing `(λ, a) ↦ π_a` on `{κ₀ + λ ∈ Λ₀, a ∈ W'}` (`W' ⊆ V_S` open);
* `p1bcχ`: a smooth map `V → V` equal to the identity on `‖a‖ ≤ ρ₁` and with values in
  `‖a‖ < ρ₂` (from a bump function, `ContDiffBump`);
* `p1bcFam`: the family `(λ, a) ↦ P_{χ(a)}` of radius `R`, for any `R > 0` and `ρ₁ < Φ.r`.  The
  parameter `λ` ranges over a set given by the chart (for `T_j`, `‖λ‖ < 1/2`), while `Φ` is only
  defined for `‖a‖ < Φ.r`; `χ` gives a family of the form `P1FibFam` whose radius bounds `λ`, and
  which is `P_a` wherever `‖a‖ ≤ ρ₁` (`p1bcFam_P`), so on the whole domain of the base retraction
  when `W' ⊆ {‖a‖ ≤ ρ₁}`.

## Main results

* **`p1bc_hgK`**: the fibre condition for `g ∘ pr` from the one for `g`;
* **`p1bc_scDeriv`**: the linearization of `v ↦ g(pr(v + e'))` is that of `v ↦ g(v + pr e')`
  composed with `pr`;
* **`p1bc_filler`**: the filler `P1B3Filler` at `e'` from the filler at `pr e'`;
* **`p1bc_inputs`**: the named inputs `P1B3Inputs` (`GWMemoir.P1BunN3Pt`) for `g ∘ pr` from those
  for `g`, the field `coord` being supplied at the points of the new core.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Function Filter Topology Metric
open Polyfold

noncomputable section

namespace GWMemoir

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-! ## 1. The smooth cut of the parameter -/

section Bump

variable {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂)

/-- A smooth bump function, `1` on `‖a‖ ≤ ρ₁`, `0` on `‖a‖ ≥ ρ₂`. -/
def p1bcBump : ContDiffBump (0 : V) := ⟨ρ₁, ρ₂, h₁, h₁₂⟩

/-- **The smooth cut** `χ(a) = φ(a) a`, `φ` the bump function `p1bcBump`. -/
def p1bcχ (a : V) : V := (p1bcBump (V := V) h₁ h₁₂ a) • a

lemma p1bcχ_of_le {a : V} (ha : ‖a‖ ≤ ρ₁) : p1bcχ h₁ h₁₂ a = a := by
  unfold p1bcχ
  rw [(p1bcBump (V := V) h₁ h₁₂).one_of_mem_closedBall
    (by rw [mem_closedBall, dist_zero_right]; exact ha),
    one_smul]

lemma p1bcχ_norm_lt (a : V) : ‖p1bcχ h₁ h₁₂ a‖ < ρ₂ := by
  unfold p1bcχ
  by_cases ha : ‖a‖ < ρ₂
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p1bcBump (V := V) h₁ h₁₂).nonneg]
    calc (p1bcBump (V := V) h₁ h₁₂ a) * ‖a‖ ≤ 1 * ‖a‖ :=
          mul_le_mul_of_nonneg_right (p1bcBump (V := V) h₁ h₁₂).le_one (norm_nonneg _)
      _ < ρ₂ := by rw [one_mul]; exact ha
  · rw [(p1bcBump (V := V) h₁ h₁₂).zero_of_le_dist
      (by rw [dist_zero_right]; exact not_lt.1 ha), zero_smul,
      norm_zero]
    exact h₁.trans h₁₂

lemma p1bcχ_zero : p1bcχ h₁ h₁₂ (0 : V) = 0 := smul_zero _

lemma p1bcχ_contDiff : ContDiff ℝ ∞ (p1bcχ h₁ h₁₂ : V → V) :=
  ((p1bcBump (V := V) h₁ h₁₂).contDiff (n := ⊤)).smul contDiff_id

end Bump

/-! ## 2. The family `(λ, a) ↦ P_{χ(a)}` -/

section Fam

variable (Λ) (Φ : P1FibFam V) {ρ₁ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ < Φ.r) {R : ℝ} (hR : 0 < R)

/-- `(λ, a, ξ) ↦ (χ(a), ξ)` is sc-smooth. -/
lemma p1bc_isScSmooth_cut (X : ScBanach) :
    IsScSmooth (E := parDom (Λ × V) X) (F := parDom V X) univ
      (scPair (fun p : (parDom (Λ × V) X) 0 => p1bcχ h₁ h₁₂ p.1.2) fun p => p.2) := by
  refine IsScSmooth.scPair (isScDomain_univ _) ?_ ?_
  · refine IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) ?_
    exact ((p1bcχ_contDiff h₁ h₁₂).comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  · exact ((ScBanach.const (Λ × V)).prodSndOp X).isScSmooth (isScDomain_univ _)

/-- **The family `(λ, a) ↦ P_{χ(a)}` on `Λ × V`, of radius `R`.** -/
def p1bcFam : P1FibFam (Λ × V) where
  X := Φ.X
  r := R
  r_pos := hR
  P q := Φ.P (p1bcχ h₁ h₁₂ q.2)
  smooth := by
    have h := IsScSmooth.comp (isScDomain_parU (r := R)) isScDomain_parU Φ.smooth
      ((p1bc_isScSmooth_cut Λ Φ h₁ h₁₂ Φ.X).of_subset isScDomain_parU (subset_univ _))
      fun p _ => (p1bcχ_norm_lt h₁ h₁₂ p.1.2 : ‖p1bcχ h₁ h₁₂ p.1.2‖ < Φ.r)
    exact h
  idem q _ x := Φ.idem _ (p1bcχ_norm_lt h₁ h₁₂ q.2) x
  zero x := by
    change Φ.P (p1bcχ h₁ h₁₂ 0) 0 x = x
    rw [p1bcχ_zero]; exact Φ.zero x

lemma p1bcFam_r : (p1bcFam Λ Φ h₁ h₁₂ hR).r = R := rfl

lemma p1bcFam_X : (p1bcFam Λ Φ h₁ h₁₂ hR).X = Φ.X := rfl

/-- **The family is `P_a` at `(λ, a)` with `‖a‖ ≤ ρ₁`.** -/
lemma p1bcFam_P {q : Λ × V} (hq : ‖q.2‖ ≤ ρ₁) : (p1bcFam Λ Φ h₁ h₁₂ hR).P q = Φ.P q.2 := by
  change Φ.P (p1bcχ h₁ h₁₂ q.2) = Φ.P q.2
  rw [p1bcχ_of_le h₁ h₁₂ hq]

end Fam

/-! ## 3. The splicing with the factor `Λ₀` -/

section Spl

variable {X : ScBanach} (S : ScSplicing (ScBanach.const V) X univ) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀)
  (κ₀ : Λ) {W' : Set V} (hW : IsOpen W') (hWS : W' ⊆ S.V)

include hΛ hW in
lemma p1bcSplV_isOpen :
    IsOpen {q : (ScBanach.const (Λ × V)) 0 | κ₀ + q.1 ∈ Λ₀ ∧ q.2 ∈ W'} :=
  (hΛ.preimage (continuous_const.add continuous_fst)).inter (hW.preimage continuous_snd)

/-- **The splicing `(λ, a) ↦ π_a`** on `{κ₀ + λ ∈ Λ₀, a ∈ W'}`. -/
def p1bcSpl : ScSplicing (ScBanach.const (Λ × V)) X univ where
  V := {q | κ₀ + q.1 ∈ Λ₀ ∧ q.2 ∈ W'}
  proj q := S.proj q.2
  relOpen := ⟨isPartialQuadrant_univ _, _, p1bcSplV_isOpen hΛ κ₀ hW, (inter_univ _).symm⟩
  idem q hq := S.idem q.2 (hWS hq.2)
  isScSmooth := by
    have hD : IsScDomain (parDom (Λ × V) X)
        ({q : (ScBanach.const (Λ × V)) 0 | κ₀ + q.1 ∈ Λ₀ ∧ q.2 ∈ W'} ×ˢ (univ : Set (X 0))) :=
      (relOpen_of_isOpen ((p1bcSplV_isOpen hΛ κ₀ hW).prod isOpen_univ)).isScDomain
    have h := IsScSmooth.comp hD S.relOpen_prod.isScDomain S.isScSmooth
      ((parPr Λ V X).isScSmooth hD) fun p hp => ⟨hWS hp.1.2, mem_univ _⟩
    exact h

lemma p1bcSpl_proj (q : Λ × V) : (p1bcSpl S hΛ κ₀ hW hWS).proj q = S.proj q.2 := rfl

lemma p1bcSpl_mem_core {p : (parDom (Λ × V) X) 0} :
    p ∈ (p1bcSpl S hΛ κ₀ hW hWS).core ↔
      κ₀ + p.1.1 ∈ Λ₀ ∧ p.1.2 ∈ W' ∧ S.proj p.1.2 p.2 = p.2 := by
  change (κ₀ + p.1.1 ∈ Λ₀ ∧ p.1.2 ∈ W') ∧ S.proj p.1.2 p.2 = p.2 ↔ _
  exact and_assoc

lemma p1bcSpl_proj_zero (hS0 : ∀ η, S.proj 0 η = η) (η : X 0) :
    (p1bcSpl S hΛ κ₀ hW hWS).proj 0 η = η := hS0 η

end Spl

/-! ## 4. The named inputs for `g ∘ pr` -/

section Inputs

variable {X : ScBanach} {S : ScSplicing (ScBanach.const V) X univ} {Λ₀ : Set Λ} {hΛ : IsOpen Λ₀}
  {κ₀ : Λ} {W' : Set V} {hW : IsOpen W'} {hWS : W' ⊆ S.V}
  {ρ ρ' : ℝ} (hρ : ρ ≤ ρ') {O : Set ((parDom V X) 0)} (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ)
  {Φ : P1FibFam V} (hSr : ∀ a, a ∈ S.V → ‖a‖ < Φ.r)
  {ρ₁ : ℝ} {h₁ : 0 < ρ₁} {h₁₂ : ρ₁ < Φ.r} (hW₁ : ∀ a ∈ W', ‖a‖ ≤ ρ₁) {R : ℝ} {hR : 0 < R}
  {O' : Set ((parDom (Λ × V) X) 0)}
  (hO' : ∀ x, x ∈ O' ↔ x ∈ (p1bcSpl S hΛ κ₀ hW hWS).core ∧ ‖x.2‖ < ρ)
  (hSr' : ∀ q, q ∈ (p1bcSpl S hΛ κ₀ hW hWS).V → ‖q‖ < (p1bcFam Λ Φ h₁ h₁₂ hR).r)

set_option hygiene false in
local notation "PR" => parPr Λ V X
set_option hygiene false in
local notation "DD" => p1b3Base hρ hO hSr
set_option hygiene false in
local notation "DD'" => p1b3Base (Φ := p1bcFam Λ Φ h₁ h₁₂ hR) hρ hO' hSr'

include hO hO' in
/-- **A point of the new core lies over a point of the old one.** -/
lemma p1bc_mem_O {x : (parDom (Λ × V) X) 0} (hx : x ∈ O') : PR 0 x ∈ O := by
  obtain ⟨hc, hn⟩ := (hO' x).1 hx
  obtain ⟨-, hW', hp⟩ := (p1bcSpl_mem_core S hΛ κ₀ hW hWS).1 hc
  exact (hO _).2 ⟨⟨hWS hW', hp⟩, hn⟩

/-- **The domain of the new base retraction lies over the old one.** -/
lemma p1bc_U_sub {y : (parDom (Λ × V) X) 0} (hy : y ∈ (DD').r.U) : PR 0 y ∈ (DD).r.U :=
  ⟨hWS hy.1.2, hy.2.1, hy.2.2⟩

include hO' hW₁ in
lemma p1bc_P_O {x : (parDom (Λ × V) X) 0} (hx : x ∈ O') :
    (p1bcFam Λ Φ h₁ h₁₂ hR).P x.1 = Φ.P x.1.2 :=
  p1bcFam_P Λ Φ h₁ h₁₂ hR
    (hW₁ _ ((p1bcSpl_mem_core S hΛ κ₀ hW hWS).1 ((hO' x).1 hx).1).2.1)

include hO hO' hW₁ in
/-- **The fibre condition for `g ∘ pr`.** -/
theorem p1bc_hgK {g : (parDom V X) 0 → Φ.X 0} (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x) :
    ∀ x ∈ O', (p1bcFam Λ Φ h₁ h₁₂ hR).P x.1 0 ((g ∘ PR 0) x) = (g ∘ PR 0) x := by
  intro x hx
  rw [p1bc_P_O hW₁ hO' hx]
  exact hgK _ (p1bc_mem_O hO hO' hx)

/-- **The linearization of `v ↦ g(pr(v + e'))`** at `0` is that of `v ↦ g(v + pr e')` at `0`
composed with `pr`. -/
theorem p1bc_scDeriv {F : ScBanach} {U : Set ((parDom V X) 0)} (hU : IsOpen U)
    {U' : Set ((parDom (Λ × V) X) 0)} (hU' : IsOpen U') (hsubU : ∀ y ∈ U', PR 0 y ∈ U)
    {g : (parDom V X) 0 → F 0} (hg : IsScSmooth U g) {e' : (parDom (Λ × V) X) 0}
    (he' : e' ∈ (parDom (Λ × V) X).smooth) (heU : e' ∈ U') (w : (parDom (Λ × V) X) 0) :
    scDeriv ((fun v => v + e') ⁻¹' U') (fun v => (g ∘ PR 0) (v + e')) 0 w =
      scDeriv ((fun v => v + PR 0 e') ⁻¹' U) (fun v => g (v + PR 0 e')) 0 (PR 0 w) := by
  have he : PR 0 e' ∈ (parDom V X).smooth := (parPr Λ V X).map_smooth he'
  set e := PR 0 e' with hedef
  have hUe : IsOpen ((fun v => v + e) ⁻¹' U) := hU.preimage (continuous_id.add continuous_const)
  have hfe : IsScSmooth ((fun v => v + e) ⁻¹' U) (fun v => g (v + e)) :=
    p1b4_isScSmooth_transl hU he hg
  have hfe' := nt_isScSmooth_pr (Λ := Λ) hUe hfe
  have heq : (fun v => (g ∘ PR 0) (v + e')) = (fun v => g (v + e)) ∘ PR 0 :=
    funext fun v => by
      simp only [Function.comp_apply, map_add, hedef]
  have hsub : (fun v => v + e') ⁻¹' U' ⊆ PR 0 ⁻¹' ((fun v => v + e) ⁻¹' U) := fun v hv => by
    change PR 0 v + e ∈ U
    rw [hedef, ← map_add]
    exact hsubU _ hv
  have hD' : IsScDomain (parDom (Λ × V) X) ((fun v => v + e') ⁻¹' U') :=
    (relOpen_of_isOpen (hU'.preimage (continuous_id.add continuous_const))).isScDomain
  have h0 : (0 : (parDom (Λ × V) X) 1) ∈
      (parDom (Λ × V) X).lvlSet ((fun v => v + e') ⁻¹' U') 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    change 0 + e' ∈ U'
    rw [zero_add]; exact heU
  rw [heq, scDeriv_eqOn_of_subset hD' hsub hfe'.isSc1 h0,
    nt_scDeriv_pr hUe hfe' hfe ((parDom (Λ × V) X).lvlSet_mono hsub 1 h0)]
  change (scDeriv ((fun v => v + e) ⁻¹' U) (fun v => g (v + e)) (PR 1 0)) (PR 0 w) = _
  rw [map_zero]

include hO' hW₁ in
/-- **The filler at `e'` from the filler at `pr e'`**: the kernels are those of `π_{a}` and
`P_{a}`, `a = e'₁₂`, and the linearizations agree on `(0, w)`. -/
theorem p1bc_filler {g : (parDom V X) 0 → Φ.X 0} (hg : IsScSmooth (DD).r.U g)
    {e' : (parDom (Λ × V) X) 0} (heO : e' ∈ O') (he' : e' ∈ (parDom (Λ × V) X).smooth)
    (hF : P1B3Filler S Φ (DD).r.U g (PR 0 e')) :
    P1B3Filler (p1bcSpl S hΛ κ₀ hW hWS) (p1bcFam Λ Φ h₁ h₁₂ hR) (DD').r.U (g ∘ PR 0) e' := by
  obtain ⟨Λf, hΛf⟩ := hF
  have hχ : p1bcχ h₁ h₁₂ e'.1.2 = e'.1.2 :=
    p1bcχ_of_le h₁ h₁₂ (hW₁ _ ((p1bcSpl_mem_core S hΛ κ₀ hW hWS).1 ((hO' e').1 heO).1).2.1)
  have heU : e' ∈ (DD').r.U := by
    have : e' ∈ (DD').r.retract := by rw [(DD').retract_eq]; exact heO
    exact (DD').r.retract_subset this
  have hD : ∀ w : X 0, scDeriv ((fun v => v + e') ⁻¹' (DD').r.U)
      (fun v => (g ∘ PR 0) (v + e')) 0 (((0 : Λ × V), w) : (parDom (Λ × V) X) 0) =
      scDeriv ((fun v => v + PR 0 e') ⁻¹' (DD).r.U) (fun v => g (v + PR 0 e')) 0
        (((0 : V), w) : (parDom V X) 0) := fun w =>
    p1bc_scDeriv (DD).isOpen (DD').isOpen (fun _ hy => p1bc_U_sub hρ hO hSr hO' hSr' hy) hg he'
      heU _
  show ∃ L : LinearMap.ker ((S.proj e'.1.2 : X 0 →L[ℝ] X 0) : X 0 →ₗ[ℝ] X 0) ≃L[ℝ]
      LinearMap.ker ((Φ.P (p1bcχ h₁ h₁₂ e'.1.2) 0 : Φ.X 0 →L[ℝ] Φ.X 0) : Φ.X 0 →ₗ[ℝ] Φ.X 0),
    ∀ w, (L w : Φ.X 0) = p1b3Co Φ (p1bcχ h₁ h₁₂ e'.1.2) 0
      (scDeriv ((fun v => v + e') ⁻¹' (DD').r.U) (fun v => (g ∘ PR 0) (v + e')) 0
        (((0 : Λ × V), (w : X 0)) : (parDom (Λ × V) X) 0))
  rw [hχ]
  refine ⟨Λf, fun w => (hΛf w).trans ?_⟩
  rw [hD]
  rfl

include hO' hW₁ in
/-- **The named inputs for `g ∘ pr`** from those for `g`: the fields `fixed` and `filler` pass
from `g` (on the stratum `pr e' ₁ = 0` the filler holds by `p1b3_filler_of_fst_eq_zero`), the
field `coord` is supplied at the smooth points of `O'`. -/
theorem p1bc_inputs (hS0 : ∀ η, S.proj 0 η = η) {g : (parDom V X) 0 → Φ.X 0}
    (hg : IsScSmooth (DD).r.U g) (hin : P1B3Inputs hρ hO hSr g)
    (hcoord : ∀ e ∈ O', e ∈ (parDom (Λ × V) X).smooth →
      P1B3Coord (p1bcFam Λ Φ h₁ h₁₂ hR) (DD').r.U (g ∘ PR 0) e) :
    P1B3Inputs hρ hO' hSr' (g ∘ PR 0) where
  fixed y hy hP := by
    have hq : ‖y.1.2‖ ≤ ρ₁ := hW₁ _ hy.1.2
    rw [p1bcFam_P Λ Φ h₁ h₁₂ hR hq] at hP
    exact hin.fixed (PR 0 y) (p1bc_U_sub hρ hO hSr hO' hSr' hy) hP
  filler e heO he _ := by
    have heO' : PR 0 e ∈ O := p1bc_mem_O hO hO' heO
    have hes : PR 0 e ∈ (parDom V X).smooth := (parPr Λ V X).map_smooth he
    refine p1bc_filler hρ hO hSr hW₁ hO' hSr' hg heO he ?_
    by_cases h1 : (PR 0 e).1 = 0
    · exact p1b3_filler_of_fst_eq_zero _ hS0 h1
    · exact hin.filler _ heO' hes h1
  coord := hcoord

end Inputs

end GWMemoir

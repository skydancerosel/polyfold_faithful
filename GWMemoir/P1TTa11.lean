import GWMemoir.P1TTa10
import GWMemoir.P1Fin7

/-!
# The nodal part of the transitions between the charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps), Theorem 1.12.

* `P1ttRadD`, **`p1tt_exists_rhoT`**: one radius function for all families on the tree chart
  `p1mob8CT`;
* **`p1tt_TTZero`**: `P1g2TTZero D j j'` for `r_{T,j} ≤ R(c_j)`;
* **`p1tt_small_TT`**: this property is small on the covering families;
  `p1tt_exists_fam`: families with this property below all sizes;
* `p1tt_tau_eq`, **`p1tt_transition_TT`**: the transition near a point over `a = 0` is the ambient
  map of a lift: `(κ, a, η) ↦ (κ′, a′, η′)`, `(a′, η′) = F(a, η)`,
  `κ′ = κ + (κ - 1) τ c_{a′} / λ′`, with the relations of `P1ttLift`:
  `rel_ne` (`⊕_{a′} exp(η′) = g ∘ ⊕_a exp(η) ∘ D` for `a ≠ 0`), `rel_zero_main` and
  `rel_zero_ghost` (`exp(η′) = g ∘ exp(η) ∘ (D ⊔ C)` for `a = 0`), `conj` (`D` and `C` correspond
  under the gluing), `par_eq` (the gluing parameters), `P1ttLift.marks` (`C` maps the marked points
  of the ghost sphere to the marked points), `par_smooth` and `smooth`; here
  `g = M_{c′}⁻¹ ∘ M_c` is `p1ng1Tg c c'`, `D = p1ttD P`, `C = p1ttC λ λ′ P`,
  `P = p1ttPar (p1ttA λ λ′) v`;
* `p1tt_tau_kappa`, `p1tt_tau_pt`: the two components of the transition;
* witnesses: `p1tt_rel0_self`, `p1tt_transition_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The nodal part of the transitions -/

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

set_option hygiene false in
local notation "EUT" =>
  p1NEuSc (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
set_option hygiene false in
local notation "ETT" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)

/-- `R` is a radius function for the lifts between the charts at `D₁₂₃` of the family. -/
def P1ttRadD (R : p1Conf3 → ℝ) : Prop :=
  P1ttRad (p1nb_isStdNeck D.CT) (p1nb_dense D.CT) (p1nb_glueCharts D.CT) (p1nb_sigDisc D.CT)
    isCutoff_stdCutoff R

/-- **The nodal part of the transitions between two charts at `D₁₂₃`.** -/
theorem p1tt_TTZero {R : p1Conf3 → ℝ} (hR : P1ttRadD D R) (hr : ∀ j, D.rT j ≤ R (D.cT j))
    (j j' : Fin nT) : P1g2TTZero D j j' := by
  intro q hq ha
  exact p1tt_scLocAt (D.hΛT j) (D.hΛT j') (D.hRT j) (D.hST j) (D.hRT j') (D.hST j') D.hE D.hEc
    D.hT1 (D.hΛo j) (D.hκT j) (D.hρT j) (D.hΛo j') (D.hκT j') (D.hρT j') _ _ hR (hr j) (hr j')
    hq ha

/-! ## 2. The transition with its geometric form -/

/-- The point `(a, η)` of a point of `T_j`. -/
abbrev p1ttX (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : ((ScBanach.const ℂ).prod EUT) 0 :=
  p1ttJ D.CT D.hle q.down.1

/-- The cross-ratio `κ` of a point of `T_j`. -/
abbrev p1ttK (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : ℂ := D.κT j + q.down.1.1.1

variable {D} {j j' : Fin nT} {x₀ x₀' : EUT 0} {v : EUT 0 → ℂ × ℂ} {M : ℝ} {Vw : Set (ℂ × ℂ)}
  {N : Set (ℂ × ℂ × ℂ)} {V : Set (((ScBanach.const ℂ).prod EUT) 0)}
  {F : ((ScBanach.const ℂ).prod EUT) 0 → ((ScBanach.const ℂ).prod EUT) 0}
  (L : P1ttLift (p1nb_isStdNeck D.CT) (p1nb_dense D.CT) (p1nb_glueCharts D.CT)
    (p1nb_sigDisc D.CT) isCutoff_stdCutoff (D.lT j) (D.lT j') (D.cT j) (D.cT j')
    {x | ‖x‖ < D.rT j'} x₀ x₀' v M Vw N V F)

variable (D j j') in
/-- The domain in `T_j` of the ambient map of a lift. -/
def p1ttUD (v : EUT 0 → ℂ × ℂ) (V : Set (((ScBanach.const ℂ).prod EUT) 0))
    (F : ((ScBanach.const ℂ).prod EUT) 0 → ((ScBanach.const ℂ).prod EUT) 0) : Set (ETT 0) :=
  p1ttDomU D.CT D.hle (D.lT j) (D.lT j') (D.κT j) (D.κT j') (D.ΛT j') (D.ρT j') v V F

include L in
/-- **The transition is the ambient map of the lift** on its domain. -/
theorem p1tt_tau_eq {q : (p1g2Psi D (.T j)).O} (hq : q.down.1 ∈ p1ttUD D j j' v V F) :
    q ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) ∧
      (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) q).down.1 =
        p1ttFL D.CT D.hle (D.lT j) (D.lT j') (D.κT j) (D.κT j') v F q.down.1 := by
  haveI := p1g2_hG D (.T j')
  have hO := p1tt_mem_O D.hEc L hq
  set q' : (p1g2Psi D (.T j')).O := ULift.up ⟨_, hO⟩ with hq'
  have hiso : Nonempty (StableMap.Iso ((p1g2Psi D (.T j)).obj q).1
      ((p1g2Psi D (.T j')).obj q').1) :=
    p1tt_iso_of_lift (D.hΛT j) (D.hΛT j') (D.hRT j) (D.hST j) (D.hRT j') (D.hST j') D.hE D.hEc
      D.hT1 (D.hΛo j) (D.hκT j) (D.hρT j) (D.hΛo j') (D.hκT j') (D.hρT j') _ _ L hq rfl
  obtain ⟨f⟩ := id hiso
  refine ⟨⟨q', hiso⟩, ?_⟩
  have e : q' = p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) q := p1nstTau_eq_of_iso f
  rw [← e]

include L in
/-- **The cross-ratio of the transition**: `κ′ = κ + (κ - 1) τ c_{a′} / λ′`. -/
theorem p1tt_tau_kappa {q : (p1g2Psi D (.T j)).O} (hq : q.down.1 ∈ p1ttUD D j j' v V F) :
    p1ttK D j' (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) q) =
      p1ttKp (D.lT j') (p1ttPar (p1ttA (D.lT j) (D.lT j')) v (p1ttX D j q)) (p1ttK D j q) := by
  rw [p1ttK, (p1tt_tau_eq L hq).2, p1ttFm_par]
  exact add_sub_cancel _ _

include L in
/-- **The point `(a′, η′) = F(a, η)` of the transition.** -/
theorem p1tt_tau_pt {q : (p1g2Psi D (.T j)).O} (hq : q.down.1 ∈ p1ttUD D j j' v V F) :
    p1ttX D j' (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) q) = F (p1ttX D j q) := by
  rw [p1ttX, (p1tt_tau_eq L hq).2]
  exact p1ttJ_Fm (p1tt_mem_ntEu D.hEc L hq.1)

/-- **The transition near a point over `a = 0`, with the lift.**  At every point `q₀` over `a = 0`
of the overlap of `T_j` and `T_{j'}` there is a lift `F` with the parameters `v = (σ, τ)`; `q₀`
lies in its open domain, `τ(q₀)` lies over `a′ = 0` with the same cross-ratio, and the transition is
the ambient map of `F` there. -/
theorem p1tt_transition_TT {R : p1Conf3 → ℝ} (hR : P1ttRadD D R)
    (hr : ∀ j, D.rT j ≤ R (D.cT j)) {q₀ : (p1g2Psi D (.T j)).O}
    (hq₀ : q₀ ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.T j'))) (ha : p1g2A D j q₀ = 0) :
    ∃ (q₀' : (p1g2Psi D (.T j')).O) (e : p1Conf3) (v : EUT 0 → ℂ × ℂ) (M : ℝ) (Vw : Set (ℂ × ℂ))
      (N : Set (ℂ × ℂ × ℂ)) (V : Set (((ScBanach.const ℂ).prod EUT) 0))
      (F : ((ScBanach.const ℂ).prod EUT) 0 → ((ScBanach.const ℂ).prod EUT) 0),
      p1g2A D j' q₀' = 0 ∧ p1ttK D j q₀ = p1ttK D j' q₀' ∧
      P1ttRel0 (p1nb_isStdNeck D.CT) (p1nb_dense D.CT) (D.lT j) (D.lT j') (D.cT j) (D.cT j')
        (p1ttX D j q₀).2 (p1ttX D j' q₀').2 e ∧
      P1ttLift (p1nb_isStdNeck D.CT) (p1nb_dense D.CT) (p1nb_glueCharts D.CT)
        (p1nb_sigDisc D.CT) isCutoff_stdCutoff (D.lT j) (D.lT j') (D.cT j) (D.cT j')
        {x | ‖x‖ < D.rT j'} (p1ttX D j q₀).2 (p1ttX D j' q₀').2 v M Vw N V F ∧
      (∀ a y, p1ttD (a, v (p1ttX D j q₀).2) y = p1Mob e y) ∧
      IsOpen (p1ttUD D j j' v V F) ∧
      IsScSmooth (E := ETT) (F := ETT) (p1ttUD D j j' v V F)
        (p1ttFL D.CT D.hle (D.lT j) (D.lT j') (D.κT j) (D.κT j') v F) ∧
      q₀.down.1 ∈ p1ttUD D j j' v V F ∧
      ∀ q : (p1g2Psi D (.T j)).O, q.down.1 ∈ p1ttUD D j j' v V F →
        q ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) ∧
        (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) q).down.1 =
          p1ttFL D.CT D.hle (D.lT j) (D.lT j') (D.κT j) (D.κT j') v F q.down.1 := by
  obtain ⟨q₀', hiso⟩ := hq₀
  obtain ⟨ha', hk, e, v, M, Vw, N, V, F, hrel, L, hD, hU⟩ :=
    p1tt_exists_lift (D.hΛT j) (D.hΛT j') (D.hRT j) (D.hST j) (D.hRT j') (D.hST j') D.hE D.hEc
      D.hT1 (D.hΛo j) (D.hκT j) (D.hρT j) (D.hΛo j') (D.hκT j') (D.hρT j') _ _ hR (hr j) (hr j')
      ha hiso
  obtain ⟨hUo, hUs⟩ := p1tt_domU_smooth (hle := D.hle) (κ₀ := D.κT j) (κ₁ := D.κT j')
    (ρ' := D.ρT j') D.hEc (D.hΛo j') L
  exact ⟨q₀', e, v, M, Vw, N, V, F, ha', hk, hrel, L, hD, hUo, hUs, hU,
    fun q hq => p1tt_tau_eq L hq⟩

/-- **Witness for `P1ttRel0`**: a point is related to itself, with the domain map `id`. -/
theorem p1tt_rel0_self {l : ℂ} (hl : l ≠ 0) (c : p1Conf3) (x : EUT 0) :
    P1ttRel0 (p1nb_isStdNeck D.CT) (p1nb_dense D.CT) l l c c x x p1Std :=
  ⟨p1Mob_std _, fun y => by rw [p1Mob_std], fun z => by rw [div_self hl, one_mul]⟩

variable (D) in
/-- **Witness for `p1tt_transition_TT`**: the centre of `T_j` is a point over `a = 0` of the overlap
of `T_j` with itself; so for a radius function `R` with `r_{T,j} ≤ R(c_j)` (`p1tt_exists_fam`) there
is a lift at it. -/
theorem p1tt_transition_witness (j : Fin nT) :
    ∃ q₀ : (p1g2Psi D (.T j)).O, q₀ ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.T j)) ∧
      p1g2A D j q₀ = 0 :=
  ⟨ULift.up (p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j)),
    ⟨_, ⟨StableMap.Iso.refl _⟩⟩, rfl⟩

end Zero

/-! ## 3. The radius function on the chosen charts -/

/-- **One radius function for all families on the tree chart `p1mob8CT`.** -/
theorem p1tt_exists_rhoT : ∃ R : p1Conf3 → ℝ, (∀ c, 0 < R c) ∧
    ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC), D.CT = p1mob8CT → P1ttRadD D R := by
  have hδ : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1
  have hs1 : ∀ j, (ntA2 p1mob8CT).s0 j = 1 := p1nb_D123.choose_spec.1
  have hW : ∃ κw Dw, P1ndtWt p1mob8CT.δ κw Dw := ⟨_, _, by rw [hδ]; exact p1ndtWt_nodeWeights⟩
  obtain ⟨κw, Dw, hW⟩ := hW
  have hδ2 : ∀ m, p1mob8CT.δ m < 2 * Real.pi := by rw [hδ]; exact nodeWeights_spec.2.2
  obtain ⟨R, hR⟩ := p1tt_exists_rad (p1nb_isStdNeck p1mob8CT) (p1nb_dense p1mob8CT)
    (p1nb_glueCharts p1mob8CT) (p1nb_sigDisc p1mob8CT) isCutoff_stdCutoff p1mob8CT.hδ0 hδ2 hW hs1
  have key : ∀ CT : NTChart sphTree2 ntCentre2, CT = p1mob8CT →
      P1ttRad (p1nb_isStdNeck CT) (p1nb_dense CT) (p1nb_glueCharts CT) (p1nb_sigDisc CT)
        isCutoff_stdCutoff R := by
    rintro _ rfl
    exact hR
  exact ⟨R, hR.1, fun D hD => key D.CT hD⟩

/-! ## 4. The property on the covering families -/

/-- **The radius condition of `p1tt_TTZero` is small.** -/
theorem p1tt_small_rad : P1faSmall fun F => ∃ R : p1Conf3 → ℝ, P1ttRadD F.D R ∧
    ∀ j, F.D.rT j ≤ R (F.D.cT j) := by
  obtain ⟨R, hR0, hR⟩ := p1tt_exists_rhoT
  exact ⟨{ p1faOne with T := fun _ c => R c, hT := fun _ c _ _ => hR0 c },
    fun F hF => ⟨R, hR F.D hF.CT, hF.rT⟩⟩

/-- **The nodal part of the transitions between two charts at `D₁₂₃` is small**, for all pairs of
charts. -/
theorem p1tt_small_TT_all : P1faSmall fun F => ∀ j j', P1g2TTZero F.D j j' :=
  p1tt_small_rad.mono fun F ⟨_, hR, hr⟩ => p1tt_TTZero F.D hR hr

/-- **The nodal part of the transitions between two charts at `D₁₂₃` is small.** -/
theorem p1tt_small_TT : P1faSmall fun F => ∀ j j', j < j' → P1g2TTZero F.D j j' :=
  p1tt_small_TT_all.mono fun _ h j j' _ => h j j'

/-- **Families with this property exist below all sizes.** -/
theorem p1tt_exists_fam (ρ : P1faSize) : ∃ F : P1FinFam, P1faFit ρ F ∧
    (∃ R : p1Conf3 → ℝ, P1ttRadD F.D R ∧ ∀ j, F.D.rT j ≤ R (F.D.cT j)) ∧
    ∀ j j', P1g2TTZero F.D j j' :=
  (p1tt_small_rad.and p1tt_small_TT_all).exists_fit ρ

end GWMemoir

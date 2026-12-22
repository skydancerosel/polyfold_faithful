import GWMemoir.P1CCa22
import GWMemoir.P1CSmFin1
import GWMemoir.P1Fin7

/-!
# The nodal part of the transitions between the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps), Theorem 1.12.

* `P1ccRadD`, **`p1cc_exists_rhoC`**: one radius function for all families on the chart
  `p1mob8CC` of the chain;
* `P1ccTwo`: the local form at the overlap points with two nodes (`a₁ = a₂ = 0`);
  `P1ccOne`: at the overlap points with exactly one vanishing parameter;
  `p1cc_CCZero`, `p1cc_one_of_CCZero`: together they are `P1g10CCZero`;
* **`p1cc_two`**: `P1ccTwo D s j s' j'` for `r_{C} ≤ R(κ)`, for all pairs of corner charts;
* **`p1cc_small_two`**, **`p1cc_small_CC`**: this property is small on the covering families, and
  `P1g10CCZero` is small if `P1ccOne` is;
* `p1cc_tau_eq`, **`p1cc_transition`**: the transition near a point over `a₁ = a₂ = 0` is
  `(a, x) ↦ (a', π_{a'} X(a, x))`, `a' = (q₁, q₂)(a, x)`, with the data `P1ccAmb`: the relation
  `P1ccAmb.rel` of the maps with the four domain maps `D_A`, `D_B`, `D_C`, `E`; the relation of
  the gluing parameters (`P1ccLoc.cz₁`, `cz₂`), the neck coefficients (`P1ccLoc.nd`), the marked
  points (`P1ccNd.mark_E`, `mark_C`, `P1ccLoc.mark`) and the smoothness of `q`, `X`;
* witnesses: `p1cc_one_self`, `p1cc_rel0_self`, `p1cc_transition_witness`, `p1cc_exists_fam`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The two parts -/

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- `R` is a radius function for the transitions between the corner charts of the family. -/
def P1ccRadD (R : p1Conf3 → ℝ) : Prop := P1ccRadF D.CC stdCutoff R

/-- The gluing parameters `(a₁, a₂)` of a point of the corner chart `C_{s,j}`. -/
abbrev p1ccPr (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O) : ℂ × ℂ := q.down.1.1

/-- **The part of `P1g10CCZero` at the points with two nodes**, `a₁ = a₂ = 0`. -/
def P1ccTwo (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')), p1ccPr D s j q = 0 →
    P1g2LocAt D (.C s j) (.C s' j') q

/-- **The part of `P1g10CCZero` at the points with one node**: exactly one of `a₁`, `a₂` is
zero. -/
def P1ccOne (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')), q ∉ p1g2V D (.C s j) →
    ((p1ccPr D s j q).1 = 0 ∧ (p1ccPr D s j q).2 ≠ 0 ∨
      (p1ccPr D s j q).1 ≠ 0 ∧ (p1ccPr D s j q).2 = 0) →
    P1g2LocAt D (.C s j) (.C s' j') q

variable {D}

/-- **`P1g10CCZero` from its two parts.** -/
theorem p1cc_CCZero {s : Fin 3} {j : Fin nC} {s' : Fin 3} {j' : Fin nC}
    (h2 : P1ccTwo D s j s' j') (h1 : P1ccOne D s j s' j') : P1g10CCZero D s j s' j' := by
  intro q hq hV hG
  by_cases h₁ : (p1ccPr D s j q).1 = 0
  · by_cases h₂ : (p1ccPr D s j q).2 = 0
    · exact h2 q hq (Prod.ext h₁ h₂)
    · exact h1 q hq hV (Or.inl ⟨h₁, h₂⟩)
  · by_cases h₂ : (p1ccPr D s j q).2 = 0
    · exact h1 q hq hV (Or.inr ⟨h₁, h₂⟩)
    · exact absurd ⟨h₁, h₂⟩ hG

/-- `P1ccOne` follows from `P1g10CCZero`. -/
theorem p1cc_one_of_CCZero {s : Fin 3} {j : Fin nC} {s' : Fin 3} {j' : Fin nC}
    (h : P1g10CCZero D s j s' j') : P1ccOne D s j s' j' := fun q hq hV hz =>
  h q hq hV fun hG => hz.elim (fun h => hG.1 h.1) fun h => hG.2 h.2

/-- **Witness for `P1ccOne`**: it holds for a chart and itself, where the transition is the
identity. -/
theorem p1cc_one_self (s : Fin 3) (j : Fin nC) : P1ccOne D s j s j := by
  intro q hq _ _
  have := p1g2_hG D (.C s j)
  have e : q = p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s j)) q :=
    p1nstTau_eq_of_iso (StableMap.Iso.refl _)
  have h := p1nl_isoLift_self q
  refine p1nl_scLocAt_of_isoLift h (e ▸ h)

/-- **An overlap point with two nodes**: the corners of the two charts agree. -/
theorem p1cc_corner {s : Fin 3} {j : Fin nC} {s' : Fin 3} {j' : Fin nC}
    {q : (p1g2Psi D (.C s j)).O}
    (hq : q ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j'))) (ha : p1ccPr D s j q = 0) :
    s = s' := by
  obtain ⟨q', ⟨f⟩⟩ := hq
  exact (p1cc_iso_zero (D.hRC s j) (D.hRC s' j') isCutoff_stdCutoff (p1cuPt q.down)
    (p1cuPt q'.down) (congrArg Prod.fst ha) (congrArg Prod.snd ha) f).1

/-- **The transitions between the corner charts at the points with two nodes**, for all pairs of
corner charts with `r_{C} ≤ R(κ)`. -/
theorem p1cc_two {R : p1Conf3 → ℝ} (hR : P1ccRadD D R) (hr : ∀ s j, D.rC s j ≤ R (D.κC s j))
    (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) : P1ccTwo D s j s' j' := by
  intro q hq ha
  have hs := p1cc_corner hq ha
  subst hs
  exact p1cc_scLocAt D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j) (D.hRC s j')
    (D.hDC s j') s _ _ hR (hr s j) (hr s j') hq ha

/-! ## 2. The transition with its geometric form -/

section Form

variable {s : Fin 3} {j j' : Fin nC} {A : HolAutS2}
  {z₀ : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0} {x₀' : (ntEuSc D.CC) 0}
  {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  {V : Set ((parDom (ℂ × ℂ) (ntEuSc D.CC)) 0)} {w : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → ℂ × ℂ}
  {q : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → ℂ × p1ccPar}
  {X : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → (ntEuSc D.CC) 0}
  {W : Set ((parDom (ℂ × ℂ) (ntEuSc D.CC)) 0)}

/-- **The transition is `(a, x) ↦ (a', π_{a'} X)`** on the domain `W` of the transition data. -/
theorem p1cc_tau_eq (H : P1ccAmb D.CC isCutoff_stdCutoff (D.κC s j) (D.κC s j') (D.rC s j') A z₀ x₀'
      AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X W)
    {y : (p1g2Psi D (.C s j)).O} (hy : y.down.1 ∈ W) :
    y ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s j')) ∧
      (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s j')) y).down.1 =
        p1ccPrj D.CC isCutoff_stdCutoff (q y.down.1) (X y.down.1) := by
  have := p1g2_hG D (.C s j')
  set y' : (p1g2Psi D (.C s j')).O := ULift.up ⟨_, H.mem_O _ hy⟩ with hy'
  have hiso : Nonempty (StableMap.Iso ((p1g2Psi D (.C s j)).obj y).1
      ((p1g2Psi D (.C s j')).obj y').1) :=
    H.iso D.hL D.hC1 (D.hRC s j) (D.hRC s j') (p1cuPt y.down) (p1cuPt y'.down) hy rfl s
  obtain ⟨f⟩ := id hiso
  refine ⟨⟨y', hiso⟩, ?_⟩
  have e : y' = p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s j')) y := p1nstTau_eq_of_iso f
  rw [← e]

/-- **The transition near a point with two nodes.**  Let `y₀` be a point over `a₁ = a₂ = 0` of
the overlap of `C_{s,j}` and `C_{s,j'}` (the corners agree by `p1cc_corner`).  The image `y₀'` lies
over `a' = 0`, the two sections are related by an automorphism `A` of the main sphere, and there are
transition data `P1ccAmb` on an open set `W` containing `y₀`, on which the transition is
`(a, x) ↦ (a', π_{a'} X)`. -/
theorem p1cc_transition {R : p1Conf3 → ℝ} (hR : P1ccRadD D R)
    (hr : ∀ s j, D.rC s j ≤ R (D.κC s j)) {y₀ : (p1g2Psi D (.C s j)).O}
    (hy₀ : y₀ ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s j'))) (ha : p1ccPr D s j y₀ = 0) :
    ∃ y₀' : (p1g2Psi D (.C s j')).O, p1ccPr D s j' y₀' = 0 ∧
      ∃ A, P1ccRel0 D.CC (D.κC s j) (D.κC s j') y₀.down.1.2 y₀'.down.1.2 A ∧
      ∃ AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X W,
        P1ccAmb D.CC isCutoff_stdCutoff (D.κC s j) (D.κC s j') (D.rC s j') A y₀.down.1
          y₀'.down.1.2 AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X W ∧
        ∀ y : (p1g2Psi D (.C s j)).O, y.down.1 ∈ W →
          y ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s j')) ∧
          (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s j')) y).down.1 =
            p1ccPrj D.CC isCutoff_stdCutoff (q y.down.1) (X y.down.1) := by
  obtain ⟨y₀', hiso⟩ := hy₀
  obtain ⟨ha', A, hrel, AB, K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, V, w, q, X, W, H⟩ :=
    p1cc_exists_lift D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j) (D.hRC s j')
      (D.hDC s j') s _ _ hR (hr s j) (hr s j') y₀ y₀' ha hiso
  exact ⟨y₀', ha', A, hrel, AB, K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, V, w, q, X, W,
    H, fun y hy => p1cc_tau_eq H hy⟩

end Form

/-- The identity of the main sphere. -/
def p1ccIdA : HolAutS2 := p1MobAut p1Std

/-- **Witness for `P1ccRel0`**: a point is related to itself by the identity. -/
theorem p1cc_rel0_self (κ : p1Conf3) (x : (ntEuSc D.CC) 0) :
    P1ccRel0 D.CC κ κ x x p1ccIdA :=
  ⟨p1Mob_std _, fun z => by
    rw [show p1ccIdA.φ z = z from p1Mob_std z], fun _ => rfl, fun _ => rfl⟩

variable (D) in
/-- **Witness for `p1cc_transition`**: the centre of `C_{s,j}` is a point over `a₁ = a₂ = 0` of the
overlap of `C_{s,j}` with itself. -/
theorem p1cc_transition_witness (s : Fin 3) (j : Fin nC) :
    ∃ q₀ : (p1g2Psi D (.C s j)).O, q₀ ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s j)) ∧
      p1ccPr D s j q₀ = 0 :=
  ⟨ULift.up (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos), ⟨_, ⟨StableMap.Iso.refl _⟩⟩, rfl⟩

end Zero

/-! ## 3. The radius function on the chosen charts -/

/-- **One radius function for all families on the chart `p1mob8CC`.** -/
theorem p1cc_exists_rhoC : ∃ R : p1Conf3 → ℝ, (∀ c, 0 < R c) ∧
    ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC), D.CT = p1mob8CT → D.CC₀ = p1mob8CC →
      P1ccRadD D R := by
  obtain ⟨hs1, hL, -, -, -, hσ, -⟩ := p1corner_exists_chart.choose_spec
  have hδ : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1
  have hW : ∃ κw Dw, P1ndtWt (p1gCC p1mob8CC p1mob8CT).δ κw Dw :=
    ⟨_, _, by change P1ndtWt p1mob8CT.δ _ _; rw [hδ]; exact p1ndtWt_nodeWeights⟩
  obtain ⟨κw, Dw, hW⟩ := hW
  obtain ⟨R, hR⟩ := p1cc_exists_loc (C := p1gCC p1mob8CC p1mob8CT) hL hσ hs1 hW isCutoff_stdCutoff
  have key : ∀ CC : NTChart chain3 ntCentre3, CC = p1gCC p1mob8CC p1mob8CT →
      P1ccRadF CC stdCutoff R := by
    rintro _ rfl
    exact hR
  exact ⟨R, hR.1, fun D hD hD' => key D.CC (by change p1gCC D.CC₀ D.CT = _; rw [hD, hD'])⟩

/-! ## 4. The property on the covering families -/

/-- **The radius condition of `p1cc_two` is small.** -/
theorem p1cc_small_rad : P1faSmall fun F => ∃ R : p1Conf3 → ℝ, P1ccRadD F.D R ∧
    ∀ s j, F.D.rC s j ≤ R (F.D.κC s j) := by
  obtain ⟨R, hR0, hR⟩ := p1cc_exists_rhoC
  exact ⟨{ p1faOne with C := fun _ c => R c, hC := fun _ c => hR0 c },
    fun F hF => ⟨R, hR F.D hF.CT hF.CC₀, hF.rC⟩⟩

/-- **The transitions between the corner charts at the points with two nodes are small**, for all
pairs of corner charts. -/
theorem p1cc_small_two : P1faSmall fun F => ∀ s j s' j', P1ccTwo F.D s j s' j' :=
  p1cc_small_rad.mono fun _ ⟨_, hR, hr⟩ => p1cc_two hR hr

/-- **The nodal part of the transitions between the corner charts is small**, if its part at the
points with exactly one vanishing gluing parameter is. -/
theorem p1cc_small_CC
    (hOne : P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1ccOne F.D s j s' j') :
    P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j' :=
  (p1cc_small_two.and hOne).mono fun _ ⟨h2, h1⟩ s j s' j' h =>
    p1cc_CCZero (h2 s j s' j') (h1 s j s' j' h)

/-- **Families with the property at the two-node points exist below all sizes.** -/
theorem p1cc_exists_fam (ρ : P1faSize) : ∃ F : P1FinFam, P1faFit ρ F ∧
    (∃ R : p1Conf3 → ℝ, P1ccRadD F.D R ∧ ∀ s j, F.D.rC s j ≤ R (F.D.κC s j)) ∧
    ∀ s j s' j', P1ccTwo F.D s j s' j' :=
  (p1cc_small_rad.and p1cc_small_two).exists_fit ρ

end GWMemoir

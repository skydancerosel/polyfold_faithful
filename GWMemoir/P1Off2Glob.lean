import GWMemoir.P1Off2TT

/-!
# The fields `offTT` and `offTC` of `P1G2TransIn`: the part over `a = 0` and the glued part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), for the family `P1GData2`
(`GWMemoir.P1Glob2Data`) and its transition inputs `P1G2TransIn` (`GWMemoir.P1Glob2Trans`).

The field `offTT j j'` (resp. `offTC j s j'`) asks the local form of the transition `τ` at every
point of the overlap of `T_j` with `T_{j'}` (resp. with `C_{s,j'}`) that is not in the overlap
`V_j` of `T_j` with `Ψ_sm`.  The points over `a = 0` are never in `V_j` (`p1tst_V_ne_zero`), so
the field splits into (**`p1g2_offTT_iff`**, **`p1g2_offTC_iff`**):

* the local form at all overlap points over `a = 0` (`P1g2TTZero`, `P1g2TCZero`), where `τ` is
  described by `p1g2_TT_zero` (the domain map `M_{(q₀, q₁, e₂)} ⊔ S_{λ'/λ}⁻¹`, the target
  composition by `M_{c'}⁻¹ M_c`) and by `p1g2_TC_overlap` (the partner is of corner type `01`,
  with `κ/(κ - 1) = K_s(c(a₂), 0)`);
* the local form at the overlap points over `a ≠ 0` outside `V_j` (`P1g2TTGl`, `P1g2TCGl`):
  glued objects (for `(T, C)`: against corner type `11`) whose glued maps are not isomorphic to
  objects of `Ψ_sm`.  These points are not confined to small `|a|`: the overlap with `Ψ_sm` asks
  the glued map to be close to a Möbius map in the norm of the smooth chart, which the chart
  points with a constant ghost part do not satisfy; so the local form there is a transition
  between two gluing charts at glued points (inverse gluing for the second chart), as in the
  step "points with `a ≠ 0`" of the ghost-bubble pairs (`GWMemoir.P1NN3`, `P1NNScLocNear`).

With `λ_j = λ_{j'}` the ghost part of the domain map over `a = 0` is the identity
(**`p1g2_TT_zero_ghost_same`**): the transition over `a = 0` then has the ghost side of the pairs
`(N_s(c), N_s(c'))` (`p1nn_tau_zero_spec`, `GWMemoir.P1NN27`–`P1NN29`), and differs on the main
sphere only by the second moved point `q₀` (the constraint `η(inl e₀) = 0` of `T`).

If the parameter region of `T_j` satisfies `P1crsGhostFar`, the part over `a = 0` of `offTC`
holds trivially (**`p1g2_TCZero_of_ghostFar`**).  `P1GData2` does not assume `P1crsGhostFar`,
and a family whose charts reach all of `D₁₂₃` does not satisfy it on all charts `T`
(`p1off2_gap`, `p1off2_gap_not_C01`); then `P1g2TCZero` is a one-node transition at `D₁₂₃`
between `T` over `a = 0` and the corner objects of type `01`, with the ghost parameter
`κ₀ + λ` matched to the gluing parameter `a₂` by `κ/(κ - 1) = K_s(c(a₂), 0)`.

## Main results

* `P1g2LocAt`, `P1g2TTZero`, `P1g2TTGl`, `P1g2TCZero`, `P1g2TCGl`;
* **`p1g2_offTT_iff`**, **`p1g2_offTC_iff`**;
* **`p1g2_TT_zero_ghost_same`**, **`p1g2_TCZero_of_ghostFar`**;
* witnesses: `p1off2_TTRel_one_ghost` (the ghost identity of `P1off2TTRel` at `μ = 1`, at the
  witness `p1off2_TT_zero_self`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The relation at `μ = 1` -/

section One

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA' : IsStdNeck A'}
  {hD' : P1NDense hA' δ h0 hmono} {c c' : p1Conf3}

/-- **At `μ = 1` the ghost part of the domain map is the identity**: under `P1off2TTRel` with
`μ = 1`, `u_{x'} = u_x` on the ghost. -/
theorem p1off2_TTRel_one_ghost {v : (p1NEuSc hA δ h0 hmono hD) 0}
    {v' : (p1NEuSc hA' δ h0 hmono hD') 0} {μ₀ : ℂ} {hμ₀ : μ₀ ≠ 0}
    (H : P1off2TTRel hD hD' c c' v v' hμ₀) (e : μ₀ = 1) (y : S2) :
    p1off2U hD' c' v' (Sum.inr y) = p1off2U hD c v (Sum.inr y) := by
  subst e
  obtain ⟨-, -, -, -, -, -, hgh, -, -⟩ := H
  have := hgh y
  rwa [p1off2Sc_one y] at this

/-- **Witness**: the relation of a point with itself has `μ = 1`, and the ghost identity. -/
theorem p1off2_TTRel_one_ghost_self (v : (p1NEuSc hA δ h0 hmono hD) 0) (y : S2) :
    p1off2U hD c v (Sum.inr y) = p1off2U hD c v (Sum.inr y) :=
  p1off2_TTRel_one_ghost (p1off2_TT_zero_self v) rfl y

end One

/-! ## 2. The two parts of the fields -/

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The gluing parameter of a point of `T_j`. -/
abbrev p1g2A (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : ℂ :=
  (p1off2Pt D.CT D.hle Neck.isCutoff_stdCutoff q.down).1.1

/-- **The local form of the transition at one point**: `τ` is an sc-diffeomorphism of a
neighbourhood of `q` in the overlap onto its image. -/
def P1g2LocAt (i i' : P1GIdx nN nT nC) (q : (p1g2Psi D i).O) : Prop :=
  ∃ (W : Set (p1g2Psi D i).O) (g : (p1g2Psi D i').O → (p1g2Psi D i).O), q ∈ W ∧
    W ⊆ p1nstV (p1g2Psi D i) (p1g2Psi D i') ∧
    (p1g2Psi D i).P.IsScDiffeoOn (p1g2Psi D i').P (p1nstTau (p1g2Psi D i) (p1g2Psi D i')) g W
      (p1nstTau (p1g2Psi D i) (p1g2Psi D i') '' W)

/-- The part of `offTT j j'` over `a = 0`. -/
def P1g2TTZero (j j' : Fin nT) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.T j')), p1g2A D j q = 0 →
    P1g2LocAt D (.T j) (.T j') q

/-- The glued part of `offTT j j'`: over `a ≠ 0`, off the overlap with `Ψ_sm`. -/
def P1g2TTGl (j j' : Fin nT) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.T j')), p1g2A D j q ≠ 0 →
    q ∉ p1g2V D (.T j) → P1g2LocAt D (.T j) (.T j') q

/-- The part of `offTC j s j'` over `a = 0` (against the corner type `01`). -/
def P1g2TCZero (j : Fin nT) (s : Fin 3) (j' : Fin nC) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')), p1g2A D j q = 0 →
    P1g2LocAt D (.T j) (.C s j') q

/-- The glued part of `offTC j s j'` (against the corner type `11`), off the overlap with
`Ψ_sm`. -/
def P1g2TCGl (j : Fin nT) (s : Fin 3) (j' : Fin nC) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')), p1g2A D j q ≠ 0 →
    q ∉ p1g2V D (.T j) → P1g2LocAt D (.T j) (.C s j') q

/-- A point of `T_j` over `a = 0` is not in the overlap with `Ψ_sm`. -/
theorem p1g2_T_zero_not_V (j : Fin nT) {q : (p1g2Psi D (.T j)).O} (ha : p1g2A D j q = 0) :
    q ∉ p1g2V D (.T j) := fun hq =>
  p1tst_V_ne_zero (hT := p1g2Sub D (.T j)) (haut := p1g2_haut D) D.rSm_pos D.rSm_le
    (p1g2Sub D .sm) hq ha

/-- **`offTT j j'` is its part over `a = 0` and its glued part.** -/
theorem p1g2_offTT_iff (j j' : Fin nT) :
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j)) ↔
      P1g2TTZero D j j' ∧ P1g2TTGl D j j' := by
  constructor
  · intro H
    exact ⟨fun q hq ha => H q hq (p1g2_T_zero_not_V D j ha), fun q hq _ hV => H q hq hV⟩
  · rintro ⟨H0, H1⟩ q hq hV
    by_cases ha : p1g2A D j q = 0
    · exact H0 q hq ha
    · exact H1 q hq ha hV

/-- **`offTC j s j'` is its part over `a = 0` and its glued part.** -/
theorem p1g2_offTC_iff (j : Fin nT) (s : Fin 3) (j' : Fin nC) :
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j)) ↔
      P1g2TCZero D j s j' ∧ P1g2TCGl D j s j' := by
  constructor
  · intro H
    exact ⟨fun q hq ha => H q hq (p1g2_T_zero_not_V D j ha), fun q hq _ hV => H q hq hV⟩
  · rintro ⟨H0, H1⟩ q hq hV
    by_cases ha : p1g2A D j q = 0
    · exact H0 q hq ha
    · exact H1 q hq ha hV

/-- **Witness for `P1g2TTZero`, `P1g2TTGl`**: they hold whenever the whole field does, e.g. for
a chart with itself (`p1g_scLocOff_self`); here in the form: the field gives both parts. -/
theorem p1g2_TT_parts_of_off {j j' : Fin nT}
    (H : P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j))) :
    P1g2TTZero D j j' ∧ P1g2TTGl D j j' :=
  (p1g2_offTT_iff D j j').1 H

/-- **Witness**: for `j' = j` the two parts hold (`τ = id`, `p1g_scLocOff_self`). -/
theorem p1g2_TT_parts_self (j : Fin nT) : P1g2TTZero D j j ∧ P1g2TTGl D j j :=
  p1g2_TT_parts_of_off D (p1g_scLocOff_self _)

/-- **`(T_j, T_{j'})` over `a = 0` with `λ_j = λ_{j'}`**: the partner of an overlap point over
`a = 0` has the same map on the ghost, `u_{τ q} = u_q` on `inr`. -/
theorem p1g2_TT_zero_ghost_same {j j' : Fin nT} (hl : D.lT j = D.lT j')
    {q : (p1g2Psi D (.T j)).O} (hq : q ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.T j')))
    (ha : p1g2A D j q = 0) (y : S2) :
    p1off2U (p1nb_dense D.CT) (D.cT j')
        (p1off2Pt D.CT D.hle Neck.isCutoff_stdCutoff
          (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) q).down).1.2 (Sum.inr y) =
      p1off2U (p1nb_dense D.CT) (D.cT j)
        (p1off2Pt D.CT D.hle Neck.isCutoff_stdCutoff q.down).1.2 (Sum.inr y) := by
  obtain ⟨-, -, H⟩ := p1g2_TT_zero j j' hq ha
  refine p1off2_TTRel_one_ghost H ?_ y
  rw [← hl]
  exact div_self (p1tco_lam_ne_zero (p1tuLam (D.hΛT j) (p1t1In q.down)))

/-- **Under `P1crsGhostFar` on the parameter region of `T_j` the part of `offTC` over `a = 0`
holds trivially**: the overlap has no point over `a = 0` (`p1g2_TC_overlap`, `p1crsK_reg`,
`p1crs_not_reg`).  This uses `P1crsGhostFar`, which `P1GData2` does not assume. -/
theorem p1g2_TCZero_of_ghostFar {j : Fin nT} (hK : ∀ κ ∈ D.ΛT j, P1crsGhostFar κ) (s : Fin 3)
    (j' : Fin nC) : P1g2TCZero D j s j' := by
  intro q hq ha
  exfalso
  obtain ⟨h₂, -, hcr⟩ := p1g2_TC_overlap j s j' hq
  have hX := hcr ha
  set a₂ := (p1cuPt (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) q).down).1.1.2
  have hhalf : ‖a₂‖ < 1 / 2 :=
    p1co_half₂ (p1cuPt (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) q).down)
  have hc := p1cdPar_c h₂ hhalf
  have h00 : ‖(0 : ℂ)‖ ≤ 1 / 8 := by rw [norm_zero]; norm_num
  have r := p1crsK_reg hc.ne0 (p1crs_norm_c_le h₂ hhalf) h00 s
  rw [← hX] at r
  exact p1crs_not_reg (hK _ (p1t1In q.down).2.1) (by
    convert (show ‖(0 : ℂ)‖ < 1 / 12 by norm_num) using 2
    exact sub_self _) s r

end Glob

end GWMemoir

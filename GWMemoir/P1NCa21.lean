import GWMemoir.P1NCa20
import GWMemoir.P1NN117

/-!
# Transitions between two corner charts at the points with one node, and the covering families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73),
Proposition 3.39 and Theorem 3.13, for the charts `N_{s,j}` and `C_{s,j}` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* **`P1nc1AmbCC`**, **`p1nc1_transition_CC`**: the transition between two corner charts near a point
  with `a₁ ≠ 0`, `a₂ = 0`, with its data in geometric form;
* **`p1nc1_CC10`**: the local form `P1tcCC10` at these points;
* `p1nc1_exists_rho`, `p1nc1_small_rad`: the radius functions on the chosen charts;
* **`p1nc1_small_NC`**: `P1g10NCZero` for all pairs of charts is small;
* **`p1nc1_small_CC10`**, **`p1nc1_small_CC`**: `P1tcCC10` and `P1g10CCZero` are small;
* `p1nc1_exists_fam`, `p1nc1_transition_CC_witness`: witnesses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff stdCutoff)

noncomputable section

namespace GWMemoir

section Zero

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC}

set_option hygiene false in
local notation "ECC" => parDom (ℂ × ℂ) (ntEuSc D.CC)

/-! ## 1. Two corner charts -/

variable (D) in
/-- **The data of the transition from `C_{s,j}` to `C_{s',j'}` near `y₀`** (`a₁ ≠ 0`, `a₂ = 0`),
with
image `y₀'` (`a₁′ ≠ 0`, `a₂′ = 0`): `P = (a₂′, (κ₁, κ₂, d₊, d₋))` are the parameters of the domain
maps and `Q = ((a₁′, a₂′), ξ′)` is the ambient map. -/
structure P1nc1AmbCC (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) (y₀ y₀' : ECC 0)
    (e f : p1Conf3) (W : Set (ECC 0)) (P : ECC 0 → ℂ × P1tcW) (Q : ECC 0 → ECC 0) : Prop where
  lab : P1ncLab f (p1cdTau s) (p1cdTau s')
  lift : P1ncLiftC (S := ECC) D.CC (D.κC s j) (D.κC s' j') (D.rC s' j') W y₀ (fun q => q.1.2)
    (fun q => sdnl_cZ q.1.1) (fun q => p1nc1V q.1.1 q.2) (fun q => p1nc1U q.2) e f y₀' P Q
  src : ∀ q ∈ W, q.1.1 ≠ 0

variable {s s' : Fin 3} {j j' : Fin nC} {R R' : p1Conf3 → ℝ}

/-- **Isomorphisms keep `a₁ ≠ 0` for the points with `a₂ = 0`.** -/
theorem p1nc1_CC_ne {q : (p1g2Psi D (.C s j)).O} {q' : (p1g2Psi D (.C s' j')).O}
    (h₁ : q.down.1.1.1 ≠ 0) (h₂ : q.down.1.1.2 = 0)
    (g : StableMap.Iso ((p1g2Psi D (.C s j)).obj q).1 ((p1g2Psi D (.C s' j')).obj q').1) :
    q'.down.1.1.1 ≠ 0 := by
  have hn := (p1cd_nodes_ncard g.φ).symm.trans ((p1nc1_nf_psiC s j q h₁).nodes_one h₂)
  rcases p1mx_nodes_one (D.hRC s' j') isCutoff_stdCutoff (p1cuPt q'.down) (p1cdTau s') hn
    with h | h
  · exact absurd h₂ (p1tc1_CC_type (D.hRC s' j') (D.hRC s j) isCutoff_stdCutoff isCutoff_stdCutoff
      (p1cuPt q'.down) (p1cuPt q.down) h.1 h.2 g.symm.φ)
  · exact h.1

theorem p1nc1_exists_CC (H : P1nc1RadD D R R') (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j))
    (y₀ : (p1g2Psi D (.C s j)).O) (y₀' : (p1g2Psi D (.C s' j')).O) (h₁ : y₀.down.1.1.1 ≠ 0)
    (h₂ : y₀.down.1.1.2 = 0)
    (hiso : Nonempty (StableMap.Iso ((p1g2Psi D (.C s j)).obj y₀).1
      ((p1g2Psi D (.C s' j')).obj y₀').1)) :
    y₀'.down.1.1.1 ≠ 0 ∧ y₀'.down.1.1.2 = 0 ∧ ∃ e f W P Q,
      P1nc1AmbCC D s j s' j' y₀.down.1 y₀'.down.1 e f W P Q := by
  obtain ⟨κw, Dw, hW⟩ := H.wt
  obtain ⟨g⟩ := id hiso
  have h₁' := p1nc1_CC_ne h₁ h₂ g
  have HS := p1nc1_srcC D.hC1 H.sig H.radC (D.κC s j) (q₀ := y₀.down.1) (p1nc1_a1 s j y₀ h₁) h₂
    (lt_of_lt_of_le (p1co_lt (p1cuPt y₀.down)) (hrC s j))
  obtain ⟨h₂', e, f, W, P, Q, hWU, hl, L⟩ := p1nc1_to_C (C := D.CC) (S := ECC)
    (p1csA2_glueCharts D.CC) (p1cc_s0A2 D.hC1) D.hC1 H.sig D.hL hW H.radC HS
    (u := fun q => p1nc1U q.2) (fun q y => p1nc1_U_eq _ _)
    (κ := D.κC s j) (κ' := D.κC s' j') (l := p1cdTau s) (τ := p1cdTau s') (r' := D.rC s' j')
    (q₀' := y₀'.down.1) y₀'.down.2 h₁' (lt_of_lt_of_le (p1co_lt (p1cuPt y₀'.down)) (hrC s' j'))
    ((p1nc1_nf_psiC s j y₀ h₁).congr rfl (by rw [sdnl_cZ_eq h₁])) (p1nc1_nf_psiC s' j' y₀' h₁')
    hiso
  exact ⟨h₁', h₂', e, f, W, P, Q, hl, L, fun q hq => (hWU hq).1.1⟩

section CC

variable {y₀ y₀' : ECC 0} {e f : p1Conf3} {W : Set (ECC 0)} {P : ECC 0 → ℂ × P1tcW}
  {Q : ECC 0 → ECC 0}

theorem P1nc1AmbCC.isOpen (H : P1nc1AmbCC D s j s' j' y₀ y₀' e f W P Q) :
    IsOpen W ∧ y₀ ∈ W := by
  obtain ⟨w, h⟩ := H.lift.lift.dom
  exact ⟨h.isOpen, h.mem⟩

theorem P1nc1AmbCC.iso (H : P1nc1AmbCC D s j s' j' y₀ y₀' e f W P Q)
    (y : (p1g2Psi D (.C s j)).O) (y' : (p1g2Psi D (.C s' j')).O) (hy : y.down.1 ∈ W)
    (h : y'.down.1 = Q y.down.1) :
    Nonempty (StableMap.Iso ((p1g2Psi D (.C s j)).obj y).1
      ((p1g2Psi D (.C s' j')).obj y').1) := by
  have h₁ := H.src _ hy
  have hn := p1nc1_nf_psiC s' j' y' (by rw [h]; exact H.lift.fst_ne _ hy)
  rw [h] at hn
  exact H.lift.lift.iso hy H.lab ((p1nc1_nf_psiC s j y h₁).congr rfl (by rw [sdnl_cZ_eq h₁]))
    (hn.congr (H.lift.snd _ hy) rfl)

/-- **The transition `C_{s,j} → C_{s',j'}` is the ambient map `Q`** on the domain `W` of the
data. -/
theorem P1nc1AmbCC.tau (H : P1nc1AmbCC D s j s' j' y₀ y₀' e f W P Q)
    {y : (p1g2Psi D (.C s j)).O} (hy : y.down.1 ∈ W) :
    y ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) ∧
      (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) y).down.1 = Q y.down.1 := by
  have := p1g2_hG D (.C s' j')
  set y' : (p1g2Psi D (.C s' j')).O := ULift.up ⟨_, H.lift.mem_O _ hy⟩ with hy'
  have hiso := H.iso y y' hy rfl
  obtain ⟨g⟩ := id hiso
  refine ⟨⟨y', hiso⟩, ?_⟩
  have h : y' = p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) y := p1nstTau_eq_of_iso g
  rw [← h]

theorem P1nc1AmbCC.isoLift {q₀ : (p1g2Psi D (.C s j)).O} (q₀' : (p1g2Psi D (.C s' j')).O)
    (H : P1nc1AmbCC D s j s' j' q₀.down.1 y₀' e f W P Q) :
    P1nlIsoLift (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) q₀ := by
  obtain ⟨hWo, hW0⟩ := H.isOpen
  refine ⟨{q | q.down.1 ∈ W}, hWo.preimage
    (continuous_subtype_val.comp continuous_uliftDown), hW0, p1tc1Gm q₀'.down Q, ?_,
    fun q hq => H.iso q _ hq (p1tc1Gm_val (H.lift.mem_O _ hq))⟩
  exact p1tc1Gm_smooth (by simp) (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos)
    (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s' j'))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s' j').pos) q₀'.down hWo H.lift.smooth H.lift.mem_O

end CC

/-- **The transition `C_{s,j} → C_{s',j'}` near a point with `a₁ ≠ 0`, `a₂ = 0`**: the image has
`a₁′ ≠ 0`, `a₂′ = 0`, and there are data `P1nc1AmbCC` on an open set `W` containing the point, on
which the transition is the ambient map `Q`. -/
theorem p1nc1_transition_CC (H : P1nc1RadD D R R') (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j))
    {y₀ : (p1g2Psi D (.C s j)).O}
    (hy₀ : y₀ ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j'))) (h₁ : y₀.down.1.1.1 ≠ 0)
    (h₂ : y₀.down.1.1.2 = 0) :
    ∃ y₀' : (p1g2Psi D (.C s' j')).O, y₀'.down.1.1.1 ≠ 0 ∧ y₀'.down.1.1.2 = 0 ∧
      ∃ e f W P Q, P1nc1AmbCC D s j s' j' y₀.down.1 y₀'.down.1 e f W P Q ∧
        ∀ y : (p1g2Psi D (.C s j)).O, y.down.1 ∈ W →
          y ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) ∧
          (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) y).down.1 = Q y.down.1 := by
  obtain ⟨y₀', hiso⟩ := hy₀
  obtain ⟨h₁', h₂', e, f, W, P, Q, A⟩ := p1nc1_exists_CC H hrC y₀ y₀' h₁ h₂ hiso
  exact ⟨y₀', h₁', h₂', e, f, W, P, Q, A, fun y hy => A.tau hy⟩

/-- **The transitions between the corner charts at the points with `a₁ ≠ 0`, `a₂ = 0`.** -/
theorem p1nc1_CC10 (H : P1nc1RadD D R R') (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j))
    (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) : P1tcCC10 D s j s' j' := by
  intro q hq _ h₁ h₂
  have := p1g2_hG D (.C s j)
  have := p1g2_hG D (.C s' j')
  obtain ⟨y, hy, ⟨g⟩⟩ : ∃ y : (p1g2Psi D (.C s' j')).O,
      p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) q = y ∧
        Nonempty (StableMap.Iso ((p1g2Psi D (.C s j)).obj q).1
          ((p1g2Psi D (.C s' j')).obj y).1) := ⟨_, rfl, p1nstTau_iso hq⟩
  obtain ⟨h₁', h₂', _, _, _, _, _, A⟩ := p1nc1_exists_CC H hrC q y h₁ h₂ ⟨g⟩
  obtain ⟨-, -, _, _, _, _, _, B⟩ := p1nc1_exists_CC H hrC y q h₁' h₂' ⟨g.symm⟩
  have h := B.isoLift q
  rw [← hy] at h
  exact p1nl_scLocAt_of_isoLift (A.isoLift y) h

variable (D) in
/-- **Witness for `p1nc1_transition_CC`**: `C_{s,j}` has a point with `a₁ ≠ 0`, `a₂ = 0`, namely
`((a₁, 0), 0)` for small `a₁`, in its overlap with itself. -/
theorem p1nc1_transition_CC_witness (s : Fin 3) (j : Fin nC) :
    ∃ q₀ : (p1g2Psi D (.C s j)).O, q₀ ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s j)) ∧
      q₀.down.1.1.1 ≠ 0 ∧ q₀.down.1.1.2 = 0 := by
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min (ntSpA1_pos D.CC) (p1cuRho_pos D.CC))
  have hn : ‖((t : ℂ), (0 : ℂ))‖ = t := by
    rw [Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      max_eq_left ht0.le]
  refine ⟨ULift.up ⟨(((t : ℂ), (0 : ℂ)), 0), (p1cuO_mem_iff D.CC isCutoff_stdCutoff).2
    ⟨?_, map_zero _, ?_, ?_⟩⟩, ⟨_, ⟨StableMap.Iso.refl _⟩⟩, ?_, rfl⟩
  · exact lt_of_eq_of_lt hn (ht.trans_le (min_le_left _ _))
  · exact lt_of_eq_of_lt norm_zero (D.hRC s j).pos
  · exact lt_of_eq_of_lt hn (ht.trans_le (min_le_right _ _))
  · exact Complex.ofReal_ne_zero.2 ht0.ne'

end Zero

/-! ## 2. The radius functions on the chosen charts -/

/-- **One pair of radius functions for all families on the chosen charts.** -/
theorem p1nc1_exists_rho : ∃ R R' : p1Conf3 → ℝ, (∀ c, 0 < R c) ∧ (∀ c, 0 < R' c) ∧
    ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (NF : P1GBNFit D), D.CT = p1mob8CT →
      D.CC₀ = p1mob8CC → NF.C = p1mob8CN → P1nc1RadD D R R' := by
  obtain ⟨hs1, hL, -, -, -, hσ, -⟩ := p1corner_exists_chart.choose_spec
  have hδ : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1
  have hN1 : ∀ j, (ntA2 p1mob8CN).s0 j = 1 := p1gb10_chart.choose_spec.2.1
  have hσ' : ∃ e : (p1gCC p1mob8CC p1mob8CT).s = 2,
      (p1gCC p1mob8CC p1mob8CT).σ = ntSig3 ∘ Fin.cast e := hσ
  have hW : ∃ κw Dw, P1ndtWt p1mob8CT.δ κw Dw := ⟨_, _, by rw [hδ]; exact p1ndtWt_nodeWeights⟩
  have hδ2 : ∀ m, p1mob8CT.δ m < 2 * Real.pi := by rw [hδ]; exact nodeWeights_spec.2.2
  obtain ⟨R', hR'⟩ := p1nc1_exists_radC (p1gCC p1mob8CC p1mob8CT) hs1 hσ'
  by_cases hGN : GlueCharts (ntA2 p1mob8CN)
  · obtain ⟨R, hR⟩ := p1nc1_exists_radN p1mob9_hA p1mob9_hDN hGN hN1
    refine ⟨R, R', hR.1, hR'.1, fun {nN nT nC} D NF hD hD' hNC => ?_⟩
    have kN : ∀ {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
        {CT : NTChart sphTree2 ntCentre2} (hA : IsStdNeck A) (hD : P1NDense hA CT.δ CT.h0 CT.hmono),
        A = ntA2 p1mob8CN → CT = p1mob8CT → (∀ m, CT.δ m < 2 * Real.pi) ∧
          (∃ κw Dw, P1ndtWt CT.δ κw Dw) ∧ P1ncRadN hA hD R := by
      rintro _ _ hA hD rfl rfl
      exact ⟨hδ2, hW, hR⟩
    have kC : ∀ (CC : NTChart chain3 ntCentre3) (h1 : ∀ j, CC.A.s0 j = 1),
        CC = p1gCC p1mob8CC p1mob8CT →
        ∃ h : (∃ e : CC.s = 2, CC.σ = ntSig3 ∘ Fin.cast e), P1ncRadC CC h1 h R' := by
      rintro _ _ rfl
      exact ⟨hσ', hR'⟩
    have hN := kN D.hA D.hDN (p1mob9_A_eq NF hNC) hD
    obtain ⟨h, hC⟩ := kC D.CC D.hC1 (by change p1gCC D.CC₀ D.CT = _; rw [hD, hD'])
    exact ⟨h, hN.1, hN.2.1, hN.2.2, hC⟩
  · exact ⟨fun _ => 1, R', fun _ => one_pos, hR'.1, fun D NF _ _ hNC =>
      absurd (p1mob9_A_eq NF hNC ▸ D.hG) hGN⟩

/-! ## 3. The properties on the covering families -/

/-- **The radius conditions are small.** -/
theorem p1nc1_small_rad : P1faSmall fun F => ∃ R R' : p1Conf3 → ℝ, P1nc1RadD F.D R R' ∧
    (∀ s j, F.D.rN s j ≤ R (F.D.cN s j)) ∧ ∀ s j, F.D.rC s j ≤ R' (F.D.κC s j) := by
  obtain ⟨R, R', hR0, hR0', hR⟩ := p1nc1_exists_rho
  exact ⟨{ p1faOne with
      N := fun _ c => R c, hN := fun _ c => hR0 c, C := fun _ c => R' c,
      hC := fun _ c => hR0' c },
    fun F hF => ⟨R, R', hR F.D F.NF hF.CT hF.CC₀ hF.CN, hF.rN, hF.rC⟩⟩

/-- **The nodal part of the transitions between the charts with one node and the corner charts is
small.** -/
theorem p1nc1_small_NC : P1faSmall fun F => ∀ s j s' j', P1g10NCZero F.D s j s' j' :=
  p1nc1_small_rad.mono fun _ ⟨_, _, H, hN, hC⟩ => p1nc1_NCZero H hN hC

/-- **The transitions between the corner charts at the points with `a₁ ≠ 0`, `a₂ = 0` are
small**, for all pairs of corner charts. -/
theorem p1nc1_small_CC10 :
    P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1tcCC10 F.D s j s' j' :=
  p1nc1_small_rad.mono fun _ ⟨_, _, H, _, hC⟩ s j s' j' _ => p1nc1_CC10 H hC s j s' j'

/-- **The nodal part of the transitions between the corner charts is small.** -/
theorem p1nc1_small_CC :
    P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j' :=
  p1tc1_small_CC p1nc1_small_CC10

/-- **Families with these properties exist below all sizes**: witness for the hypotheses of
`p1nc1_NCZero` and `p1nc1_CC10`. -/
theorem p1nc1_exists_fam (ρ : P1faSize) : ∃ F : P1FinFam, P1faFit ρ F ∧
    (∃ R R' : p1Conf3 → ℝ, P1nc1RadD F.D R R' ∧ (∀ s j, F.D.rN s j ≤ R (F.D.cN s j)) ∧
      ∀ s j, F.D.rC s j ≤ R' (F.D.κC s j)) ∧
    (∀ s j s' j', P1g10NCZero F.D s j s' j') ∧
    ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j' :=
  (p1nc1_small_rad.and (p1nc1_small_NC.and p1nc1_small_CC)).exists_fit ρ

end GWMemoir

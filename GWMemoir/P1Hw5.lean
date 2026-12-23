import GWMemoir.P1Hw4
import GWMemoir.P1Hu4

/-!
# The local comparison of the charts at twisted triple points and on the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 and
Propositions 3.12, 3.39 (pp. 73, 94).  An object with `a₁ = 0 ≠ a₂` of a chart on the chain
`A – B – C` has two spheres, and the ghost sphere carries the three marked points; it can be
isomorphic to an object over `a = 0` of a chart at a twisted triple point.

* **`p1hw_type_T`**: an object of a chart on the chain which is isomorphic to an object over `a = 0`
  of a chart at a triple point has `a₁ = 0 ≠ a₂`; one which is isomorphic to an object over `a ≠ 0`
  has `a₁, a₂ ≠ 0`;
* **`p1hw_isoLift_CT`**, **`p1hw_isoLift_TC`**: the sc-smooth lifts of the isomorphisms;
* **`p1hw_locAt_CT`**, **`p1hw_locAt_TC`**: the local comparison of the two charts at every pair of
  isomorphic objects with a node.  Besides the conditions of the two charts the radii are bounded by
  numbers which depend only on the atlases (`GWMemoir.p1hw_exists_nkC`,
  `GWMemoir.p1hk5_exists_neck`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The types -/

/-- The image of a sphere under a continuous map lies in one sphere. -/
lemma p1hw_side {g : S22 → S22} (hg : Continuous g) {p p' q q' : S2} (h : g (Sum.inr p) = Sum.inl q)
    (h' : g (Sum.inr p') = Sum.inr q') : False := by
  have hc : IsPreconnected (g '' range (Sum.inr : S2 → S22)) :=
    (isConnected_range continuous_inr).isPreconnected.image _ hg.continuousOn
  have hsub := hc.subset_connectedComponent (x := Sum.inl q) ⟨_, ⟨p, rfl⟩, h⟩
  rw [connectedComponent_inl] at hsub
  obtain ⟨y, hy⟩ := hsub ⟨_, ⟨p', rfl⟩, rfl⟩
  exact Sum.inl_ne_inr (hy.trans h')

/-- **The three marked points of type `10` are not on one sphere.** -/
lemma p1hw_not_iso_10 {w : Fin 3 → S2} {hz : P1NMarkAdm fun i => (Sum.inr (w i) : S22)}
    {τ : Equiv.Perm (Fin 3)} {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    (f : (p1NDomM _ hz).Iso (p1CDom10F τ a ha0 ha)) : False := by
  have key : ∀ l, f.φ (Sum.inr (w (τ.symm l)) : S22) = p1cdZ10 (nodeSa_c a) (chain3Lab l) :=
    fun l => by
      have e := f.marked (τ.symm l)
      change f.φ (Sum.inr (w (τ.symm l)) : S22) =
        p1cdZ10 (nodeSa_c a) (chain3Lab (τ (τ.symm l))) at e
      rwa [τ.apply_symm_apply] at e
  exact p1hw_side (g := f.φ) f.φ.continuous (key 2) (key 0)

section Pair

variable {CT : NTChart sphTree2 ntCentre2} {C₀ : NTChart chain3 ntCentre3} {hle : P1NBLe CT}
  {hE : P1TripObjE0 CT} {hT1 : ∀ j, (ntA2 CT).s0 j = 1}

set_option hygiene false in
local notation "CC" => p1gCC C₀ CT

variable {hs1 : ∀ j, (CC).A.s0 j = 1} {hL : (CC).L = p1NLoc} {D : P1hhDat} (h : P1hhOK CC D)
  {D' : P1hgDat}
  (h' : P1hgOK (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D')

/-- **The types of isomorphic objects** of a chart on the chain and of a chart at a triple point. -/
theorem p1hw_type_T (q : p1hhO CC isCutoff_stdCutoff D) (z : p1hgO CT isCutoff_stdCutoff D')
    (f : (p1hhObj h q).Iso (p1hgObj h' (p1hgParC hle hE z))) :
    (q.1.1.1 = 0 ∧ q.1.1.2 ≠ 0 ∧ (p1ttJ CT hle z.1).1 = 0) ∨
      (q.1.1.1 ≠ 0 ∧ q.1.1.2 ≠ 0 ∧ (p1ttJ CT hle z.1).1 ≠ 0) := by
  set p := p1hgParC hle hE z with hp
  have hJ : p.x.1.1 = (p1ttJ CT hle z.1).1 := rfl
  have hn := p1cd_nodes_ncard f.φ
  rw [p1hhObj_ncard] at hn
  rw [← hJ]
  by_cases ha : p.x.1.1 = 0
  · obtain ⟨hz, g, -⟩ := (p1hw_nf_T h' p).1 ha
    have n1 : (p1hgObj h' p).dom.nodes.ncard = 1 := by
      rw [← p1cd_nodes_ncard g]; exact Set.ncard_singleton _
    rw [n1] at hn
    by_cases h₁ : q.1.1.1 = 0
    · by_cases h₂ : q.1.1.2 = 0
      · simp [h₁, h₂] at hn
      · exact Or.inl ⟨h₁, h₂, ha⟩
    · by_cases h₂ : q.1.1.2 = 0
      · exfalso
        have k : ∀ X : NodalSurface 3, X = p1CDom10F D.lab q.1.1.1 h₁ (p1hh_half₁ q) →
            (p1NDomM _ hz).Iso X → False := by
          rintro _ rfl g'
          exact p1hw_not_iso_10 g'
        exact k _ (p1hhObj_dom_u_10 h q h₁ h₂).1 (g.trans f.φ.symm)
      · simp [h₁, h₂] at hn
  · obtain ⟨hQ, g, -⟩ := (p1hw_nf_T h' p).2 ha
    have n1 : (p1hgObj h' p).dom.nodes.ncard = 0 := by
      rw [← p1cd_nodes_ncard g]; exact Set.ncard_empty _
    rw [n1] at hn
    by_cases h₁ : q.1.1.1 = 0 <;> by_cases h₂ : q.1.1.2 = 0 <;> simp [h₁, h₂] at hn
    exact Or.inr ⟨h₁, h₂, ha⟩

/-! ## 2. The lifts -/

variable (hEc : P1TripEc CT) (hσ : ∃ e : (CC).s = 2, (CC).σ = ntSig3 ∘ Fin.cast e)
  (hδ : ∀ m, CT.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt CT.δ κw Dw)
  (hN : P1hwNkC CC D.r)
  (hN' : P1hkNeck (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D'.r)

set_option hygiene false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc CC)
set_option hygiene false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc CT)

/-- The normal form of the objects of a chart at a triple point, with named data. -/
lemma p1hw_nf_T' (y : p1hgO CT isCutoff_stdCutoff D') {a k : ℂ}
    {v : (p1NEuSc (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT)) 0}
    (h1 : (p1ttJ CT hle y.1).1 = a) (h2 : D'.κ₀ + y.1.1.1 = k) (h3 : (p1ttJ CT hle y.1).2 = v) :
    P1hwNF (p1hfMap0 D'.A (p1NEta (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) v))
      (p1hfGl D'.A stdCutoff a (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
        (p1nb_dense CT) v))) a (p1tcMT D'.l k) (p1hgObj h' (p1hgParC hle hE y)) := by
  subst h1 h2 h3
  exact p1hw_nf_T h' (p1hgParC hle hE y)

include h in
/-- The twists over `a₁ = 0 ≠ a₂` of a chart on the chain. -/
lemma p1hw_OK_tw : ∃ (hA : P1hhFlat D.A (p1hfRho D.s₁)),
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → Real.exp (-Real.pi * glLength a) ≤ p1hfRho D.s₁) ∧
      p1hfRho D.s₁ ≤ 1 ∧ P1hwTw (p1hwT01 hA) (p1hwL D.s) (p1hfRho D.s₁) := by
  obtain ⟨κ, e, ε, hR⟩ := h
  exact ⟨hR.flat, fun a h1 h2 => hR.exp_le h1 h2, hR.rho_le,
    p1hw_tw01 _ (fun a h1 h2 => hR.exp_le h1 h2) hR.rho_le⟩

set_option maxHeartbeats 1000000 in
-- the assembly of the source, the lift and the target
include hT1 hs1 hL hEc hσ hδ hW hN in
/-- **The lift of the isomorphisms from a chart on the chain to a chart at a triple point**, near a
point with `a₁ = 0 ≠ a₂`. -/
theorem p1hw_isoLift_CT (q : p1hhO CC isCutoff_stdCutoff D) (z : p1hgO CT isCutoff_stdCutoff D')
    (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0)
    (hN' : P1hkNeck (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D'.r)
    (hi : Nonempty ((p1hhObj h q).Iso (p1hgObj h' (p1hgParC hle hE z)))) :
    ∃ (U : Set ((DC) 0)) (G : (DC) 0 → (ET) 0), IsOpen U ∧ q.1 ∈ U ∧
      IsScSmooth (E := DC) (F := ET) U G ∧ G q.1 = z.1 ∧
      (∀ y ∈ U, y ∈ p1hhO CC isCutoff_stdCutoff D → G y ∈ p1hgO CT isCutoff_stdCutoff D') ∧
      ∀ (y : p1hhO CC isCutoff_stdCutoff D) (y' : p1hgO CT isCutoff_stdCutoff D'), y.1 ∈ U →
        y'.1 = G y.1 → Nonempty ((p1hhObj h y).Iso (p1hgObj h' (p1hgParC hle hE y'))) := by
  obtain ⟨hA, hthin, hρ1, HT⟩ := p1hw_OK_tw h
  obtain ⟨_, _, _, hR'⟩ := id h'
  set p := p1hgParC hle hE z with hp
  have hl := p1tco_lam_ne_zero (p1hgOK_lam h' p)
  have hκ : D'.κ₀ + z.1.1.1 ≠ 0 := (p1hgOK_lam h' p).1
  obtain ⟨Us, x, hUo, hUq, ha, ha₂, hx, hw, HU⟩ :=
    p1hw_src_C CC hσ hs1 D.lab hN (q₀ := q.1) ⟨h₂, p1hh_half₂ q⟩ (p1hh_norm_lt q)
  set U' : Set ((DC) 0) := Us ∩ {q | ‖q.1.2‖ < D.s} with hU'
  have hU'o : IsOpen U' := hUo.inter
    (isOpen_lt (continuous_snd.comp continuous_fst).norm continuous_const)
  have hU'd := p1nsi_isScDomain hU'o
  have hsub : U' ⊆ Us := inter_subset_left
  have NF : ∀ y : p1hhO CC isCutoff_stdCutoff D, y.1 ∈ U' →
      P1hwNF (p1hfMap0 (p1hwT01 hA y.1.1.2) (p1ccEt1 CC (x y.1)))
        (p1hfGl (p1hwT01 hA y.1.1.2) stdCutoff y.1.1.1 (p1NPre p1NLoc (p1ccEt1 CC (x y.1))))
        y.1.1.1 (p1tcMC D.lab (sdnl_cZ y.1.1.2)) (p1hhObj h y) := fun y hy => by
    have h2 := (HU y.1 hy.1).1.1
    rw [(HU y.1 hy.1).2.2, sdnl_cZ_eq h2]
    exact p1hw_nf_C01 hL h hA y h2 hρ1 hthin
  obtain ⟨h₁', N₂, V, P, K, X, hV, L⟩ := p1hw_exists_lift (S := DC) (p1csA1_isStdNeck CC)
    (p1ccD1 CC) (p1csA1_glueCharts CC) (p1cc_s0A1 hs1) (p1nb_isStdNeck CT) (p1nb_dense CT)
    (p1nb_glueCharts CT) (p1nb_sigDisc CT) hT1 CT.hδ0 hδ hW isCutoff_stdCutoff (p1tcMk_T hl) HT
    (P1hwTw.const (Q := ℂ) hR'.flat) (p1hhCmp_smooth D.A 0) (p1hf_smooth_inl D'.A)
    (fun κ hκ y => by rw [p1hwT01_eq hA (p1hw_thin_L hthin hκ)]; rfl) (fun _ _ _ => rfl)
    hU'o (ha.of_subset hU'd hsub) (l := fun q => q.1.2) (ha₂.of_subset hU'd hsub)
    (fun s hs => ⟨(HU s hs.1).1, hs.2⟩) (hx.of_subset hU'd hsub) (hw.of_subset hU'd hsub)
    (fun s hs => (HU s hs.1).2.1) (s₀ := q.1) ⟨hUq, p1hh_lt₂ q⟩ h₁ (x₀' := p.x.1.2)
    (hN' _ (p1hg_norm_lt p)) p.zero
    (fun s hs => h'.nondeg (p1nb_glueCharts CT) hT1 (p1hg_norm_lt p) p.zero hs)
    (K₀ := D'.κ₀ + z.1.1.1) hκ (mem_univ _) (NF q ⟨hUq, p1hh_lt₂ q⟩) (p1hw_nf_T h' p) hi
  obtain ⟨W, G, w1, w2, w3, w4, w5, w6⟩ := p1hw_tgt_T CT hle hEc isOpen_ball
    (Λ₀ := ball D'.κ₀ D'.t) (κ₀ := D'.κ₀) (r' := D'.r) (ρ' := D'.s) (z₀' := z.1) z.2
    (p1hg_norm_lt p) h₁' (x₀' := p.x.1.2) rfl L.toP1hwTgt
  refine ⟨W, G, w1, w2, w4, w5, fun y hy _ => (w6 y hy).1, fun y y' hy hy' => ?_⟩
  obtain ⟨-, v1, v2, v3⟩ := w6 y.1 hy
  have hyV := w3 hy
  refine L.iso _ _ _ _ _ _ _ hyV (NF y (hV hyV)) ?_
  rw [← hy'] at v1 v2 v3
  exact p1hw_nf_T' h' y' v1 v2 v3

set_option maxHeartbeats 1000000 in
-- the assembly of the source, the lift and the target
include hT1 hs1 hL hσ hδ hW hN in
/-- **The lift of the isomorphisms from a chart at a triple point to a chart on the chain**, near a
point with `a = 0`. -/
theorem p1hw_isoLift_TC (q : p1hhO CC isCutoff_stdCutoff D) (z : p1hgO CT isCutoff_stdCutoff D')
    (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0) (hz : (p1ttJ CT hle z.1).1 = 0)
    (hN' : P1hkNeck (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D'.r)
    (hi : Nonempty ((p1hgObj h' (p1hgParC hle hE z)).Iso (p1hhObj h q))) :
    ∃ (U : Set ((ET) 0)) (G : (ET) 0 → (DC) 0), IsOpen U ∧ z.1 ∈ U ∧
      IsScSmooth (E := ET) (F := DC) U G ∧ G z.1 = q.1 ∧
      (∀ y ∈ U, y ∈ p1hgO CT isCutoff_stdCutoff D' → G y ∈ p1hhO CC isCutoff_stdCutoff D) ∧
      ∀ (y : p1hgO CT isCutoff_stdCutoff D') (y' : p1hhO CC isCutoff_stdCutoff D), y.1 ∈ U →
        y'.1 = G y.1 → Nonempty ((p1hgObj h' (p1hgParC hle hE y)).Iso (p1hhObj h y')) := by
  obtain ⟨hA, hthin, hρ1, HT⟩ := p1hw_OK_tw h
  obtain ⟨_, _, _, hR'⟩ := id h'
  set p := p1hgParC hle hE z with hp
  have hl := p1tco_lam_ne_zero (p1hgOK_lam h' p)
  have hκ : D'.κ₀ + z.1.1.1 ≠ 0 := (p1hgOK_lam h' p).1
  obtain ⟨Us, hUo, hUq, ha, hx, hw, HU⟩ :=
    p1hw_src_T CT hle (κ₀ := D'.κ₀) hl hN' (z₀ := z.1) hκ (p1hg_norm_lt p)
  -- the base point of the chain
  set b : ℂ := q.1.1.2 with hb
  have hbA : ‖b‖ < ntSpA1 CC :=
    lt_of_le_of_lt (norm_snd_le q.1.1) ((p1cuO_mem_iff CC isCutoff_stdCutoff).1 q.2.1).1
  have hbη := p1tc1_cZ_small CC hs1 h₂ hbA
  have hb0 : sdnl_cZ b ≠ 0 := fun h => h₂ (p1pm_cZ_eq_zero.1 h)
  obtain ⟨B, -, haB, -, G₀, -, hG₀⟩ := p1tc1_exists_glue CC hσ hs1 (a₀ := b) ⟨h₂, p1hh_half₂ q⟩
  have hx₀' := hG₀ (b, q.1.2) haB
  -- the twist as a function of `K = c(a₂)`
  set O : Set ℂ := {k | (k / sdnl_cZ b, b) ∈ p1pmDom} with hO
  have hιs : ContDiff ℝ ∞ fun k : ℂ => (k / sdnl_cZ b, b) :=
    (contDiff_id.div_const _).prodMk contDiff_const
  have hOo : IsOpen O := p1pm_isOpen_dom.preimage hιs.continuous
  have hpm : ContDiffOn ℝ ∞ (fun k : ℂ => p1pm (k / sdnl_cZ b) b) O :=
    p1pm_contDiffOn.comp (g := fun p : ℂ × ℂ => p1pm p.1 p.2) hιs.contDiffOn fun k hk => hk
  have h0O : sdnl_cZ b ∈ O := by
    refine ⟨by rw [div_self hb0]; exact one_ne_zero, ?_⟩
    simp only
    rw [div_self hb0, one_mul]; exact hbη
  have hpb : p1pm (sdnl_cZ b / sdnl_cZ b) b = b := by rw [div_self hb0, p1pm_one]
  have HT' := HT.comp_on hOo hpm
  have hU1 : p1hk1U (p1csA1_isStdNeck CC) (CC).δ (CC).h0 (CC).hmono (p1ccD1 CC) (p1hhCmp D.A 0)
      (G₀ (b, q.1.2)) = p1hk1U (p1csA1_isStdNeck CC) (CC).δ (CC).h0 (CC).hmono (p1ccD1 CC)
        (p1hhCmp D.A 0) (p1ccOA hσ 0 q.1.2) := funext fun y => by
    have e : p1ccEt1 CC (G₀ (b, q.1.2)) (Sum.inl y) =
        p1ccEt1 CC (p1ccOA hσ 0 q.1.2) (Sum.inl y) := by
      rw [hx₀', p1ccOA_eta]; rfl
    exact congrArg (fun v : E2 => p1Mob (p1hhCmp D.A 0 y) (p1NLoc.ex ⟨y, v⟩)) e
  have NF : ∀ (y : p1hhO CC isCutoff_stdCutoff D) (k a : ℂ) (v : (p1ccE1 CC) 0), y.1.1.2 ≠ 0 →
      y.1.1.2 = p1pm (k / sdnl_cZ b) b → sdnl_cZ y.1.1.2 = k → y.1.1.1 = a →
      p1tcGs y.1.1.2 (ntocEta CC y.1.2) = p1ccEt1 CC v →
      P1hwNF (p1hfMap0 (p1hwT01 hA (p1pm (k / sdnl_cZ b) b)) (p1ccEt1 CC v))
        (p1hfGl (p1hwT01 hA (p1pm (k / sdnl_cZ b) b)) stdCutoff a
          (p1NPre p1NLoc (p1ccEt1 CC v))) a (p1tcMC D.lab k) (p1hhObj h y) := by
    rintro y k a v h2 e1 rfl rfl e2
    rw [← e1, ← e2, sdnl_cZ_eq h2]
    exact p1hw_nf_C01 hL h hA y h2 hρ1 hthin
  obtain ⟨-, N₂, V, P, K, X, hV, L⟩ := p1hw_exists_lift (S := ET) (p1nb_isStdNeck CT)
    (p1nb_dense CT) (p1nb_glueCharts CT) hT1 (p1csA1_isStdNeck CC) (p1ccD1 CC)
    (p1csA1_glueCharts CC) (p1n_sigDisc_of_one (p1csA1_isStdNeck CC) (p1cc_s0A1 hs1))
    (p1cc_s0A1 hs1) CT.hδ0 hδ hW isCutoff_stdCutoff (p1tcMk_C D.lab)
    (P1hwTw.const (Q := ℂ) hR'.flat) HT' (p1hf_smooth_inl D'.A) (p1hhCmp_smooth D.A 0)
    (fun _ _ _ => rfl) (fun κ hκ y => by
      rw [p1hwT01_eq hA (p1hw_thin_L hthin hκ.2)]; rfl)
    hUo ha (l := fun z => (p1ttJ CT hle z).1) ha (fun _ _ => mem_univ _) hx hw HU (s₀ := z.1) hUq
    hz (x₀' := G₀ (b, q.1.2)) (hN _ _ _ (p1hh_norm_lt q) hx₀')
    ((congrFun hx₀' _).trans (p1cc_eta_sig hσ q.1.2).1)
    (fun s hs => by rw [hU1]; exact h.nondeg hσ hs1 hL (p1hh_norm_lt q) hs)
    (K₀ := sdnl_cZ b) hb0
    ⟨h0O, by
      change p1pm (sdnl_cZ b / sdnl_cZ b) b ∈ p1hwL D.s
      rw [hpb]; exact ⟨⟨h₂, p1hh_half₂ q⟩, p1hh_lt₂ q⟩⟩
    (p1hw_nf_T h' p) (NF q _ _ _ h₂ hpb.symm rfl rfl hx₀'.symm) hi
  obtain ⟨W, G, w1, w2, w3, w4, w5, w6⟩ := p1hw_tgt_C CC hσ hs1 hL (r' := D.r) (q₀' := q.1)
    q.2.1 h₁ h₂ hx₀' L.toP1hwTgt
  have hGc : ContinuousOn G W := (w4 0).continuousOn_base
  set W' : Set ((ET) 0) := W ∩ G ⁻¹' {q | ‖q.1‖ < D.s} with hW'
  have hW'o : IsOpen W' :=
    hGc.isOpen_inter_preimage w1 (isOpen_lt continuous_fst.norm continuous_const)
  refine ⟨W', G, hW'o, ⟨w2, by change ‖(G z.1).1‖ < D.s; rw [w5]; exact q.2.2⟩,
    w4.of_subset (p1nsi_isScDomain hW'o) inter_subset_left, w5,
    fun y hy _ => ⟨(w6 y hy.1).1, hy.2⟩, fun y y' hy hy' => ?_⟩
  obtain ⟨-, v1, v2, v3, v4, v5⟩ := w6 y.1 hy.1
  refine L.iso _ _ _ _ _ _ _ (w3 hy.1) (p1hw_nf_T h' (p1hgParC hle hE y)) ?_
  rw [← hy'] at v1 v2 v3 v4 v5
  exact NF y' _ _ _ v2 v5 v3 v1 v4

/-! ## 3. The local comparison -/

include hT1 hs1 hL hEc hσ hδ hW hN hN' in
/-- **A chart on the chain and a chart at a twisted triple point are locally comparable** at every
pair of isomorphic objects with a node. -/
theorem p1hw_locAt_CT
    (q : (p1hhUnif CC isCutoff_stdCutoff h hs1 hL).O)
    (z : (p1hgUnif CT hle hE hT1 isCutoff_stdCutoff h').O)
    (hq : q.down.1.1.1 = 0 ∨ q.down.1.1.2 = 0)
    (hi : Nonempty (StableMap.Iso ((p1hhUnif CC isCutoff_stdCutoff h hs1 hL).obj q).1
      ((p1hgUnif CT hle hE hT1 isCutoff_stdCutoff h').obj z).1)) :
    P1zfLocAt (p1hhUnif CC isCutoff_stdCutoff h hs1 hL).P
      (fun q => ((p1hhUnif CC isCutoff_stdCutoff h hs1 hL).obj q).1)
      (p1hgUnif CT hle hE hT1 isCutoff_stdCutoff h').P
      (fun z => ((p1hgUnif CT hle hE hT1 isCutoff_stdCutoff h').obj z).1) q z := by
  obtain ⟨f⟩ := id hi
  rcases p1hw_type_T h h' q.down z.down f with ⟨h₁, h₂, hz⟩ | ⟨h₁, h₂, -⟩
  swap
  · exact absurd hq (not_or.2 ⟨h₁, h₂⟩)
  obtain ⟨U, F, k1, k2, k3, k4, k5, k6⟩ := p1hw_isoLift_CT (hT1 := hT1) (hs1 := hs1) (hL := hL)
    h h' hEc hσ hδ hW hN q.down z.down h₁ h₂ hN' hi
  obtain ⟨U', G, m1, m2, m3, m4, m5, m6⟩ := p1hw_isoLift_TC (hT1 := hT1) (hs1 := hs1) (hL := hL)
    h h' hσ hδ hW hN q.down z.down h₁ h₂ hz hN' (hi.map fun f => f.symm)
  exact p1hk4_locAt (p1hh_isScRetract CC isCutoff_stdCutoff D) _
    (p1hg_isScRetract CT isCutoff_stdCutoff D') _
    (ob₁ := fun q => p1hhObj h q.down) (ob₂ := fun q => p1hgObj h' (p1hgParC hle hE q.down))
    univ_prod_univ univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hh_iso_iff h hs1 hL _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hg_iso_iff CT hle hE hT1 isCutoff_stdCutoff h' _ _).1 hx))
    k1 k2 k3 k4 k5 (fun x x' hx hx' => k6 x.down x'.down hx hx') m1 m2 m3 m5
    fun x x' hx hx' => m6 x.down x'.down hx hx'

include hT1 hs1 hL hEc hσ hδ hW hN hN' in
/-- **A chart at a twisted triple point and a chart on the chain are locally comparable** at every
pair of isomorphic objects with a node. -/
theorem p1hw_locAt_TC
    (q : (p1hhUnif CC isCutoff_stdCutoff h hs1 hL).O)
    (z : (p1hgUnif CT hle hE hT1 isCutoff_stdCutoff h').O) (hz : z.down.1.1.2 = 0)
    (hi : Nonempty (StableMap.Iso ((p1hgUnif CT hle hE hT1 isCutoff_stdCutoff h').obj z).1
      ((p1hhUnif CC isCutoff_stdCutoff h hs1 hL).obj q).1)) :
    P1zfLocAt (p1hgUnif CT hle hE hT1 isCutoff_stdCutoff h').P
      (fun z => ((p1hgUnif CT hle hE hT1 isCutoff_stdCutoff h').obj z).1)
      (p1hhUnif CC isCutoff_stdCutoff h hs1 hL).P
      (fun q => ((p1hhUnif CC isCutoff_stdCutoff h hs1 hL).obj q).1) z q := by
  obtain ⟨f⟩ := id hi
  have hz' : (p1ttJ CT hle z.down.1).1 = 0 := congrFun hz p1nbJ
  rcases p1hw_type_T h h' q.down z.down f.symm with ⟨h₁, h₂, -⟩ | ⟨-, -, h3⟩
  swap
  · exact absurd hz' h3
  obtain ⟨U, F, k1, k2, k3, k4, k5, k6⟩ := p1hw_isoLift_CT (hT1 := hT1) (hs1 := hs1) (hL := hL)
    h h' hEc hσ hδ hW hN q.down z.down h₁ h₂ hN' (hi.map fun f => f.symm)
  obtain ⟨U', G, m1, m2, m3, m4, m5, m6⟩ := p1hw_isoLift_TC (hT1 := hT1) (hs1 := hs1) (hL := hL)
    h h' hσ hδ hW hN q.down z.down h₁ h₂ hz' hN' hi
  exact p1hk4_locAt (p1hg_isScRetract CT isCutoff_stdCutoff D') _
    (p1hh_isScRetract CC isCutoff_stdCutoff D) _
    (ob₁ := fun q => p1hgObj h' (p1hgParC hle hE q.down)) (ob₂ := fun q => p1hhObj h q.down)
    univ_prod_univ univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hg_iso_iff CT hle hE hT1 isCutoff_stdCutoff h' _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hh_iso_iff h hs1 hL _ _).1 hx))
    m1 m2 m3 m4 m5 (fun x x' hx hx' => m6 x.down x'.down hx hx') k1 k2 k3 k5
    fun x x' hx hx' => k6 x.down x'.down hx hx'

end Pair

end GWMemoir

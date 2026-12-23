import GWMemoir.P1Kd8

/-!
# Charts on the chain and charts at triple points: the fibre maps at one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §2.6 and Theorem 3.13 (p. 72).

* `P1BvFib.famAlong`: a family of operators along an sc-smooth map into the parameters;
* **`p1kd9_formsCT`**: near a point with `a₁ = 0 ≠ a₂` of a chart on the chain there are fibre maps
  to a chart at a triple point which are the pull-back of the represented forms;
* **`p1kd9_formsTC`**: the converse direction.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Families along a map -/

section Fam

variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {W X Y : ScBanach}

/-- **A family in the class `IsScFam n` for all `n`** along an sc-smooth map into the
parameters. -/
theorem P1BvFib.famAlong {G : Set ((parDom V W) 0)} (hG : IsOpen G) {B : Set V'} (hB : IsOpen B)
    {T : V' → ScOperator X Y} (hT : ∀ n, IsScFam n V' X Y B T) {b : (parDom V W) 0 → V'}
    (hb : IsScSmooth (F := ScBanach.const V') G b) (hGB : ∀ u ∈ G, b u ∈ B) :
    P1BvFib (X := X) (Y := Y) G fun u : (parDom V W) 0 => (T (b u) 0 : X 0 →L[ℝ] Y 0) := by
  have key : ∀ {X' Y' : ScBanach} {T' : V' → ScOperator X' Y'},
      (∀ n, IsScFam n V' X' Y' B T') →
      IsScSmooth (E := (parDom V W).prod X') (F := Y') (G ×ˢ univ)
        (fun p => T' (b p.1) 0 p.2) := by
    intro X' Y' T' hT'
    have hdG := P1BvFib.dom (V := V) (W := W) (X := X') hG
    have h1 : IsScSmooth (famDom X' B) (famMap T') := fun n => (hT' n).isSck hB
    have hd : IsScDomain ((ScBanach.const V').prod X') (famDom X' B) := by
      have : IsOpen (famDom X' B) := hB.preimage continuous_fst
      exact (relOpen_of_isOpen this).isScDomain
    have h0 : IsScSmooth (E := (parDom V W).prod X') (F := ScBanach.const V') (G ×ˢ univ)
        fun p => b p.1 :=
      IsScSmooth.comp hdG (relOpen_of_isOpen hG).isScDomain hb
        (((parDom V W).prodFstOp X').isScSmooth hdG) fun p hp => hp.1
    exact IsScSmooth.comp hdG hd h1
      (h0.scPair hdG (((parDom V W).prodSndOp X').isScSmooth hdG)) fun p hp => hGB _ hp.1
  refine ⟨key hT, fun p => T (b p.1) 1 p.2, key fun n => (hT n).shift, fun u _ ζ => ?_⟩
  exact (T (b u)).toBase_comm 1 ζ

end Fam

/-! ## 2. From the chain to a triple point -/

section Pair

variable {CT : NTChart sphTree2 ntCentre2} {C₀ : NTChart chain3 ntCentre3} {hle : P1NBLe CT}
  {hE : P1TripObjE0 CT} (hT1 : ∀ j, (ntA2 CT).s0 j = 1) (hC1 : ∀ o, CT.A.s0 o = 1)

set_option hygiene false in
local notation "CC" => p1gCC C₀ CT

variable (hs1 : ∀ j, (CC).A.s0 j = 1) (hL : (CC).L = p1NLoc) {D : P1hhDat} (h : P1hhOK CC D)
  {D' : P1hgDat}
  (h' : P1hgOK (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D')
  (hEc : P1TripEc CT) (hσ : ∃ e : (CC).s = 2, (CC).σ = ntSig3 ∘ Fin.cast e)
  (hδ : ∀ m, CT.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt CT.δ κw Dw)
  (hN : P1hwNkC CC D.r)
  (hN' : P1hkNeck (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D'.r)
  (hR : P1kdRg CT C₀ D.r) (hR' : P1kdRg CT C₀ D'.r)

set_option hygiene false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc CC)
set_option hygiene false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc CT)
set_option hygiene false in
local notation "OC" => p1hhO CC isCutoff_stdCutoff D
set_option hygiene false in
local notation "OT" => p1hgO CT isCutoff_stdCutoff D'
set_option hygiene false in
local notation "OBC" => p1hhObj h
set_option hygiene false in
local notation "OBT" => fun z => p1hgObj h' (p1hgParC hle hE z)

include h' hle hE in
/-- The marked points of a chart at a triple point in the two forms. -/
lemma p1kd9_marksT (z : OT) {a : ℂ} :
    (fun i => (Sum.inr (p1ttU (p1tcMT D'.l (D'.κ₀ + z.1.1.1) i)) : S22)) =
      p1kbZ D'.l (p1kbK D' z.1) ∧
    (fun i => p1ng1Inv (nodeSa_c a) (p1ttU (p1tcMT D'.l (D'.κ₀ + z.1.1.1) i))) =
      p1kbQ a D'.l (p1kbK D' z.1) := by
  have hl := p1hgOK_lam h' (p1hgParC hle hE z)
  have k := p1kd8_marksT (p1tco_lam_ne_zero hl) (κ := D'.κ₀ + z.1.1.1) hl.1
  exact ⟨funext fun i => congrArg Sum.inr (k i), funext fun i => congrArg _ (k i)⟩

include hT1 hC1 hs1 hL hEc hσ hδ hW hN hN' hR hR' in
set_option maxHeartbeats 1600000 in
-- the source, the lift, the target and the fibre maps are combined
/-- **The fibre maps from a chart on the chain to a chart at a triple point** near a point with
`a₁ = 0 ≠ a₂`, and the pull-back of forms. -/
theorem p1kd9_formsCT (q : OC) (z : OT) (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0)
    (hi : Nonempty ((OBC q).Iso ((OBT) z))) :
    ∃ (G : Set ((DC) 0)) (b : (DC) 0 → ℂ × (Fin sphTree2.k → ℂ))
      (Tf : (DC) 0 → (ntFib CC) 0 →L[ℝ] (ntFib CT) 0), IsOpen G ∧ q.1 ∈ G ∧
      IsScSmooth (E := DC) (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) G b ∧
      b q.1 = z.1.1 ∧
      P1BvFib (V := ℂ × ℂ) (W := ntEuSc CC) (X := ntFib CC) (Y := ntFib CT) G Tf ∧
      ∀ (y : OC) (y' : OT), y.1 ∈ G → Nonempty ((OBC y).Iso ((OBT) y')) →
        y'.1.1 = b y.1 ∧
        ∀ (g : (OBC y).Iso ((OBT) y')) (w : (ntFib CC) 0) (ζ : Form E2 (OBC y).dom),
          P1kdOut CC D.A D.lab y.1.1 (ntKEta CC y.1.2) w (OBC y) ζ →
          P1kbInt CT D'.A (p1kbZ D'.l (p1kbK D' y'.1)) (p1kbQ (y'.1.1.2 p1nbJ) D'.l (p1kbK D' y'.1))
            (y'.1.1.2 p1nbJ) (ntKEta CT y'.1.2) (Tf y.1 w) ((OBT) y')
            (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨hA, hthin, hρ1, HT⟩ := p1hw_OK_tw h
  obtain ⟨_, _, _, hR₀⟩ := id h'
  obtain ⟨As, rb, hAs, hrb, k1, k2⟩ := hR.pair hR'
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
  have hqU : q.1 ∈ U' := ⟨hUq, p1hh_lt₂ q⟩
  have NF : ∀ y : OC, y.1 ∈ U' →
      P1hwNF (p1hfMap0 (p1hwT01 hA y.1.1.2) (p1ccEt1 CC (x y.1)))
        (p1hfGl (p1hwT01 hA y.1.1.2) stdCutoff y.1.1.1 (p1NPre p1NLoc (p1ccEt1 CC (x y.1))))
        y.1.1.1 (p1tcMC D.lab (sdnl_cZ y.1.1.2)) (p1hhObj h y) := fun y hy => by
    have h2 := (HU y.1 hy.1).1.1
    rw [(HU y.1 hy.1).2.2, sdnl_cZ_eq h2]
    exact p1hw_nf_C01 hL h hA y h2 hρ1 hthin
  obtain ⟨h₁', N₂, V, P, K, X, hV, L⟩ := p1hw_exists_lift (S := DC) (p1csA1_isStdNeck CC)
    (p1ccD1 CC) (p1csA1_glueCharts CC) (p1cc_s0A1 hs1) (p1nb_isStdNeck CT) (p1nb_dense CT)
    (p1nb_glueCharts CT) (p1nb_sigDisc CT) hT1 CT.hδ0 hδ hW isCutoff_stdCutoff (p1tcMk_T hl) HT
    (P1hwTw.const (Q := ℂ) hR₀.flat) (p1hhCmp_smooth D.A 0) (p1hf_smooth_inl D'.A)
    (fun κ hκ y => by rw [p1hwT01_eq hA (p1hw_thin_L hthin hκ)]; rfl) (fun _ _ _ => rfl)
    hU'o (ha.of_subset hU'd hsub) (l := fun q => q.1.2) (ha₂.of_subset hU'd hsub)
    (fun s hs => ⟨(HU s hs.1).1, hs.2⟩) (hx.of_subset hU'd hsub) (hw.of_subset hU'd hsub)
    (fun s hs => (HU s hs.1).2.1) (s₀ := q.1) hqU h₁ (x₀' := p.x.1.2)
    (hN' _ (p1hg_norm_lt p)) p.zero
    (fun s hs => h'.nondeg (p1nb_glueCharts CT) hT1 (p1hg_norm_lt p) p.zero hs)
    (K₀ := D'.κ₀ + z.1.1.1) hκ (mem_univ _) (NF q hqU) (p1hw_nf_T h' p) hi
  obtain ⟨W, G, w1, w2, w3, w4, w5, w6⟩ := p1hw_tgt_T CT hle hEc isOpen_ball
    (Λ₀ := ball D'.κ₀ D'.t) (κ₀ := D'.κ₀) (r' := D'.r) (ρ' := D'.s) (z₀' := z.1) z.2
    (p1hg_norm_lt p) h₁' (x₀' := p.x.1.2) rfl L.toP1hwTgt
  have hVd : IsScDomain (DC) V := p1nsi_isScDomain L.isOpen
  -- the fibre maps along the lift
  have hqx := k1.glued q.1.2 q.1.1.2 (x q.1) (p1hh_norm_lt q) (HU q.1 hUq).2.2
  obtain ⟨G₁, T₁, g1, g2, g3, g4, g5⟩ := p1kd8_lift CT hC1 (p1csA1_glueCharts CC)
    (p1cc_s0A1 hs1) hT1 hδ HT (P1hwTw.const (Q := ℂ) hR₀.flat) L
    ((ha.of_subset hU'd hsub).of_subset hVd hV) (l := fun q => q.1.2)
    ((ha₂.of_subset hU'd hsub).of_subset hVd hV) (fun s hs => ⟨(HU s (hV hs).1).1, (hV hs).2⟩)
    ((hx.of_subset hU'd hsub).of_subset hVd hV) hAs hrb hqx.1
    (k2.tree _ (p1hg_norm_lt p))
    (p1bwt_smN_near (p1csA1_isStdNeck CC) CT.δ CT.h0 CT.hmono (p1ccD1 CC)
      (fun j => (p1cc_s0A1 hs1 j).ge) hqx.2)
  -- the gluing at the second node
  obtain ⟨B, hBo, hB₀, hBΛ, Td, hTd, HTd⟩ := p1bwt_exists_dnFam C₀ CT As hs1 hC1
    (v₀ := q.1.1) ⟨h₂, p1hh_half₂ q⟩
  set G₂ : Set ((DC) 0) := (W ∩ G₁) ∩ {y | y.1 ∈ B} with hG₂
  have hG₂o : IsOpen G₂ := (w1.inter g1).inter (hBo.preimage continuous_fst)
  have hG₂d : IsScDomain (DC) G₂ := p1nsi_isScDomain hG₂o
  have hu : IsScDomain (ET) univ := isScDomain_univ _
  refine ⟨G₂, fun y => (G y).1, fun y => (T₁ y).comp (Td y.1 0), hG₂o, ⟨⟨w2, g2⟩, hB₀⟩, ?_,
    congrArg Prod.fst w5, P1BvFib.comp hG₂o (g4.mono hG₂o fun y hy => hy.1.2)
      (P1BvFib.fam hG₂o hBo hTd fun y hy => hy.2), fun y y' hy hyy => ?_⟩
  · exact IsScSmooth.comp hG₂d hu
      ((ScBanach.prodFstOp (ScBanach.const _) (ntEuSc CT)).isScSmooth hu)
      (w4.of_subset hG₂d fun y hy => hy.1.1) fun _ _ => mem_univ _
  obtain ⟨v0, v1, v2, v3⟩ := w6 y.1 hy.1.1
  have hyV := w3 hy.1.1
  have hyU := hV hyV
  let y₂ : OT := ⟨G y.1, v0⟩
  have hiso : Nonempty ((OBC y).Iso ((OBT) y₂)) :=
    L.iso _ _ _ _ _ _ _ hyV (NF y hyU) (p1hw_nf_T' h' y₂ v1 v2 v3)
  obtain rfl : y₂ = y' := by
    obtain ⟨i1⟩ := hiso
    obtain ⟨i2⟩ := hyy
    exact (p1hg_iso_iff CT hle hE hT1 isCutoff_stdCutoff h' _ _).1 ⟨i1.symm.trans i2⟩
  refine ⟨rfl, fun g w ζ hζ => ?_⟩
  obtain ⟨n1, n2, H⟩ := g5 y.1 hy.1.2
  have h2 := (HU y.1 hyU.1).1
  have hout := p1kd7_out hA hρ1 (CT := CT) h2 (p1hh_half₁ y) (fun h0 => hthin _ h0 (p1hh_lt₁ y))
    (hthin _ h2.1 (p1hh_lt₂ y)) (w' := Td y.1.1 0 w) (fun F F1 F2 => HTd _ hy.2 F w F1 F2) hζ
  have eη : p1bvcEta y.1.1.2 (ntKEta CC y.1.2) = p1ccEt1 CC (x y.1) :=
    (p1bwt_eta_Gs CC _ _).trans (HU y.1 hyU.1).2.2.symm
  have ec : nodeSa_c y.1.1.2 = sdnl_cZ y.1.1.2 := (sdnl_cZ_eq h2.1).symm
  have ea : y₂.1.1.2 p1nbJ = (P y.1).1 := v1
  have eK : D'.κ₀ + y₂.1.1.1 = K y.1 := v2
  have hm := p1kd9_marksT (hle := hle) (hE := hE) h' y₂ (a := (P y.1).1)
  have hadm := p1kbZ_adm (p1hgOK_lam h' (p1hgParC hle hE y₂))
  have hinj := fun k => p1kbQ_inj (a := y₂.1.1.2 p1nbJ) k (p1hg_a_half (p1hgParC hle hE y₂))
    (p1hgOK_lam h' (p1hgParC hle hE y₂))
  have hm1 : (fun i => (Sum.inr (p1ttU (p1tcMT D'.l (K y.1) i)) : S22)) =
      p1kbZ D'.l (p1kbK D' y₂.1) := by rw [← eK]; exact hm.1
  have hm2 : (fun i => p1ng1Inv (nodeSa_c (P y.1).1) (p1ttU (p1tcMT D'.l (K y.1) i))) =
      p1kbQ (P y.1).1 D'.l (p1kbK D' y₂.1) := by rw [← eK]; exact hm.2
  have hη' : ntKEta CT y₂.1.2 =
      p1NEta (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) (X y.1) := by
    rw [← p1bw_kEta CT hle, ← v3]; rfl
  have K1 := H (p1kd5_uniq h y) (by rw [hm1]; exact hadm)
    (fun k => by rw [hm2]; exact ea ▸ hinj (by rw [ea]; exact k)) g (Td y.1.1 0 w) ζ (by
      rw [eη] at hout
      exact hout.marks (congrArg (fun c i => (Sum.inr (p1ttU (p1tcMC D.lab c i)) : S22)) ec)
        (congrArg (fun c i => p1ng1Inv (nodeSa_c y.1.1.1) (p1ttU (p1tcMC D.lab c i))) ec))
  rw [hη', ea]
  exact K1.marks hm1 hm2

/-! ## 3. From a triple point to the chain -/

/-- The gluing parameter of the first node of the chain as a parameter at the triple point. -/
lemma p1kd9_smooth_par {G : Set ((ET) 0)} (hG : IsOpen G) {f : (ET) 0 → (DC) 0}
    (hf : IsScSmooth (E := ET) (F := DC) G f) :
    IsScSmooth (E := ET) (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) G
      fun y => ((0 : ℂ), fun _ => (f y).1.1) := by
  have hGd : IsScDomain (ET) G := p1nsi_isScDomain hG
  have hu : IsScDomain (DC) univ := isScDomain_univ _
  have h1 : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × ℂ)) G fun y => (f y).1 :=
    IsScSmooth.comp hGd hu ((ScBanach.prodFstOp (ScBanach.const (ℂ × ℂ)) (ntEuSc CC)).isScSmooth hu)
      hf fun _ _ => mem_univ _
  have h2 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => ((0 : ℂ), fun _ : Fin sphTree2.k => p.1)) univ :=
    (contDiff_const.prodMk (contDiff_pi.2 fun _ => contDiff_fst)).contDiffOn
  exact (IsScSmooth.of_contDiffOn_finiteDimensional (E := ScBanach.const (ℂ × ℂ))
    (isScDomain_univ _) h2).comp hGd (isScDomain_univ _) h1 fun _ _ => mem_univ _

include hT1 hC1 hs1 hL hEc hσ hδ hW hN hN' hR hR' in
set_option maxHeartbeats 1600000 in
-- the source, the lift, the target and the fibre maps are combined
/-- **The fibre maps from a chart at a triple point to a chart on the chain** near a point with
`a = 0`, and the pull-back of forms. -/
theorem p1kd9_formsTC (hLT : CT.L = p1NLoc) (z : OT) (q : OC) (h₁ : q.1.1.1 = 0)
    (h₂ : q.1.1.2 ≠ 0) (hz : (p1ttJ CT hle z.1).1 = 0)
    (hi : Nonempty (((OBT) z).Iso (OBC q))) :
    ∃ (G : Set ((ET) 0)) (b : (ET) 0 → ℂ × ℂ)
      (Tf : (ET) 0 → (ntFib CT) 0 →L[ℝ] (ntFib CC) 0), IsOpen G ∧ z.1 ∈ G ∧
      IsScSmooth (E := ET) (F := ScBanach.const (ℂ × ℂ)) G b ∧ b z.1 = q.1.1 ∧
      P1BvFib (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc CT) (X := ntFib CT) (Y := ntFib CC)
        G Tf ∧
      ∀ (y : OT) (y' : OC), y.1 ∈ G → Nonempty (((OBT) y).Iso (OBC y')) →
        y'.1.1 = b y.1 ∧
        ∀ (g : ((OBT) y).Iso (OBC y')) (w : (ntFib CT) 0) (ζ : Form E2 ((OBT) y).dom),
          (∀ x, ζ x ∈ ((OBT) y).dom.antiLinearForms jStd (((OBT) y).u x) x) →
          P1kbOut CT D'.A (p1kbZ D'.l (p1kbK D' y.1)) (p1kbQ (y.1.1.2 p1nbJ) D'.l (p1kbK D' y.1))
            (y.1.1.2 p1nbJ) (ntKEta CT y.1.2) w ((OBT) y) ζ →
          P1kdInt CC D.A D.lab y'.1.1 (ntKEta CC y'.1.2) (Tf y.1 w) (OBC y')
            (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨hA, hthin, hρ1, HT⟩ := p1hw_OK_tw h
  obtain ⟨_, _, _, hR₀⟩ := id h'
  obtain ⟨As, rb, hAs, hrb, k1, k2⟩ := hR.pair hR'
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
  obtain ⟨B₀, -, haB, -, G₀, -, hG₀⟩ :=
    p1tc1_exists_glue CC hσ hs1 (a₀ := b) ⟨h₂, p1hh_half₂ q⟩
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
  have NF : ∀ (y : OC) (k a : ℂ) (v : (p1ccE1 CC) 0), y.1.1.2 ≠ 0 →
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
    (P1hwTw.const (Q := ℂ) hR₀.flat) HT' (p1hf_smooth_inl D'.A) (p1hhCmp_smooth D.A 0)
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
  have hVd : IsScDomain (ET) V := p1nsi_isScDomain L.isOpen
  -- the fibre maps along the lift
  have hsm : ∀ᶠ y in 𝓝 (p1ttJ CT hle z.1).2,
      P1bxSmN CT.δ CT.h0 CT.hmono (p1nb_isStdNeck CT) (p1nb_dense CT) y := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (p1hg_norm_lt p)]
      with y hy
    obtain ⟨ζ, e1, e2⟩ := hN' y hy
    exact ⟨ζ, _, e1, e2⟩
  obtain ⟨G₁, T₁, g1, g2, g3, g4, g5⟩ := p1kd8_lift CT hC1 (p1nb_glueCharts CT) hT1
    (p1cc_s0A1 hs1) hδ (P1hwTw.const (Q := ℂ) hR₀.flat) HT' L (ha.of_subset hVd hV)
    (l := fun z => (p1ttJ CT hle z).1) (ha.of_subset hVd hV) (fun _ _ => mem_univ _)
    (hx.of_subset hVd hV) hAs hrb (k2.tree _ (p1hg_norm_lt p))
    (k1.glued q.1.2 b (G₀ (b, q.1.2)) (p1hh_norm_lt q) hx₀').1
    hsm
  -- the splitting at the second node
  obtain ⟨B, hBo, hB₀, hBΛ, Tu, hTu, HTu⟩ := p1bwt_exists_upFam C₀ CT As hs1 hC1
    (v₀ := q.1.1) ⟨h₂, p1hh_half₂ q⟩
  -- the neighbourhood
  set b' : (ET) 0 → ℂ × (Fin sphTree2.k → ℂ) := fun y => ((0 : ℂ), fun _ => (G y).1.1) with hb'
  set N : Set ((DC) 0) := {q | ‖q.1‖ < D.s} ∩ ({q | q.1 ∈ B} ∩
    {q | ‖q.1.1‖ < min (ntSpA1 CT) 1}) with hNdef
  have hNo : IsOpen N := (isOpen_lt continuous_fst.norm continuous_const).inter
    ((hBo.preimage continuous_fst).inter
      (isOpen_lt (continuous_fst.comp continuous_fst).norm continuous_const))
  have hqN : q.1 ∈ N := ⟨q.2.2, hB₀, by
    change ‖q.1.1.1‖ < _
    rw [h₁, norm_zero]; exact lt_min (ntSpA1_pos CT) one_pos⟩
  set W' : Set ((ET) 0) := (W ∩ G ⁻¹' N) ∩ G₁ with hW'
  have hW'o : IsOpen W' := (hGc.isOpen_inter_preimage w1 hNo).inter g1
  have hW'd : IsScDomain (ET) W' := p1nsi_isScDomain hW'o
  have hGs : IsScSmooth (E := ET) (F := DC) W' G := w4.of_subset hW'd fun y hy => hy.1.1
  have hu : IsScDomain (DC) univ := isScDomain_univ _
  have hbs : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × ℂ)) W' fun y => (G y).1 :=
    IsScSmooth.comp hW'd hu ((ScBanach.prodFstOp (ScBanach.const (ℂ × ℂ)) (ntEuSc CC)).isScSmooth hu)
      hGs fun _ _ => mem_univ _
  have hbn : ∀ y ∈ W', ‖(b' y).2‖ < min (ntSpA1 CT) 1 := fun y hy =>
    (pi_norm_const_le _).trans_lt hy.1.2.2.2
  have hP := p1by_fib_P (V' := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc CT) (p1bcTFam CT) hW'o
    (p1kd9_smooth_par (C₀ := C₀) hW'o hGs) fun y hy => by
      change ‖b' y‖ < 1
      rw [Prod.norm_def]
      exact max_lt (by change ‖(0 : ℂ)‖ < 1; rw [norm_zero]; exact one_pos)
        ((hbn y hy).trans_le (min_le_right _ _))
  refine ⟨W', fun y => (G y).1, fun y => (Tu (G y).1 0).comp
      (((p1bcTFam CT).P (b' y) 0 : (ntFib CT) 0 →L[ℝ] (ntFib CT) 0).comp (T₁ y)), hW'o,
    ⟨⟨w2, by change G z.1 ∈ N; rw [w5]; exact hqN⟩, g2⟩, hbs, congrArg Prod.fst w5,
    P1BvFib.comp hW'o (P1BvFib.famAlong hW'o hBo hTu hbs fun y hy => hy.1.2.2.1)
      (P1BvFib.comp hW'o hP (g4.mono hW'o fun y hy => hy.2)), fun y y' hy hyy => ?_⟩
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := w6 y.1 hy.1.1
  have hyV := w3 hy.1.1
  let y₂ : OC := ⟨G y.1, v0, hy.1.2.1⟩
  have hNF := NF y₂ _ _ _ v2 v5 v3 v1 v4
  have hiso : Nonempty (((OBT) y).Iso (OBC y₂)) :=
    L.iso _ _ _ _ _ _ _ hyV (p1hw_nf_T h' (p1hgParC hle hE y)) hNF
  obtain rfl : y₂ = y' := by
    obtain ⟨i1⟩ := hiso
    obtain ⟨i2⟩ := hyy
    exact (p1hh_iso_iff h hs1 hL _ _).1 ⟨i1.symm.trans i2⟩
  refine ⟨rfl, fun g w ζ hanti hζ => ?_⟩
  obtain ⟨n1, n2, H⟩ := g5 y.1 hy.2
  have h2 : y₂.1.1.2 ∈ t4kΛ := ⟨v2, p1hh_half₂ y₂⟩
  have ha1 : y₂.1.1.1 = (P y.1).1 := v1
  have eK : K y.1 = nodeSa_c y₂.1.1.2 := v3.symm.trans (sdnl_cZ_eq h2.1)
  have eT : p1pm (K y.1 / sdnl_cZ b) b = y₂.1.1.2 := v5.symm
  have eη : p1NEta (p1csA1_isStdNeck CC) CT.δ CT.h0 CT.hmono (p1ccD1 CC) (X y.1) =
      p1bvcEta y₂.1.1.2 (ntKEta CC y₂.1.2) := v4.symm.trans (p1bwt_eta_Gs CC _ _).symm
  have hm := p1kd9_marksT (hle := hle) (hE := hE) h' y (a := y.1.1.2 p1nbJ)
  have hηT : ntKEta CT y.1.2 = p1NEta (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT)
      (p1ttJ CT hle y.1).2 := (p1bw_kEta CT hle _).symm
  rw [hηT] at hζ
  have eZ : (fun i => (Sum.inr (p1ttU (p1tcMC D.lab (K y.1) i)) : S22)) =
      p1kdZ D.lab y₂.1.1.2 := by rw [eK]
  have eQ : (fun i => p1ng1Inv (nodeSa_c (P y.1).1) (p1ttU (p1tcMC D.lab (K y.1) i))) =
      p1kdQ D.lab y₂.1.1.1 y₂.1.1.2 := by rw [eK, ← ha1]
  -- the normal form of the target
  have K1 := H (p1kb7_uniq hT1 h' y) (by rw [eZ]; exact p1kd7_admZ D.lab h2)
    (fun k => (hNF.2 k).1) g w ζ (hζ.marks hm.1.symm hm.2.symm)
  have K2 := K1.marks eZ eQ
  have hanti' : ∀ x, g.symm.φ.pullbackForm ζ x ∈
      (OBC y₂).dom.antiLinearForms jStd ((OBC y₂).u x) x := fun x => by
    have k := NodalSurface.Iso.pullbackForm_mem jStd g.symm.φ (x := x) (hanti _)
    have e : ((OBT) y).u (g.symm.φ.φ x) = (OBC y₂).u x := g.symm.comm x
    rw [e] at k
    exact k
  have K3 := p1kd7_anti hLT hC1 n2
    (by rw [← ha1]; exact hy.1.2.2.2.trans_le (min_le_left _ _))
    (fun k => by
      obtain ⟨hz', f, hf⟩ := hNF.1 k
      revert hz' f
      rw [eZ]
      exact fun hz' f hf => ⟨hz', f, hf⟩)
    (fun k => by
      obtain ⟨hz', f, hf⟩ := hNF.2 k
      revert hz' f
      rw [eQ]
      exact fun hz' f hf => ⟨hz', f, hf⟩) hanti' K2
  have eP : (p1bcTFam CT).P (b' y.1) 0 (T₁ y.1 w) =
      p1b3Rho CT (fun _ => (P y.1).1) 0 (T₁ y.1 w) := by
    rw [p1hy_P ((hbn y.1 hy).trans_le (min_le_left _ _)).le]
    exact congrArg (fun a => p1b3Rho CT a 0 (T₁ y.1 w)) (funext fun _ => ha1)
  rw [← eP, eT, eη, ← ha1] at K3
  exact (p1kd7_back hA hρ1 h2 (p1hh_half₁ y₂) (fun h0 => hthin _ h0 (p1hh_lt₁ y₂))
    (hthin _ h2.1 (p1hh_lt₂ y₂)) (fun ν F1 F2 => HTu _ hy.1.2.2.1 ν _ F1 F2) K3).int
      (p1kd5_uniq h y₂)

end Pair

end GWMemoir

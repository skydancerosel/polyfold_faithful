import GWMemoir.P1Prop7
import GWMemoir.P1CSmFin1
import GWMemoir.P1BunG4

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the polyfold from a covering family of charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), with
Theorem 3.13 / Lemma 3.17 (the transitions) and Theorem 3.22 (the chart family is Hausdorff and
proper), for the families `P1GData2`.

The covering family of `GWMemoir.P1Prop7` is built on the corner chart of
`p1corner_exists_chart`, whose stabilization constraints sit at `σ = (A e₀, A e₁)`.  Keeping this
property of the corner chart, the input `csmInv` of `P1G2TransIn` holds (`p1g2_csmInv`), and the
field `ends` of `P1G2Proper` holds (`p1prop7_ends`).

## Main results

* **`p1g2fin_exists_cover`**: for every `nT` a family `D : P1GData2 nN nT nC` with
  `P1G2Cover D`, `εN < d(c₁, c₀)` at every ghost-bubble centre, the field `ends` of
  `P1G2Proper`, and the constraints of `D.CC₀` at `σ = (A e₀, A e₁)`;
* `p1g2fin_transIn`: `P1G2TransIn D` from the fields `offNN`, `offNC`, `offTT`, `offTC`, `offCC`
  (with `csmInv` from `p1g2_csmInv`);
* `p1g2fin_proper`: `P1G2Proper D` from the fields `smAt` and `nodal` (with `ends` from
  `p1prop7_ends`);
* **`memoir_theorem_1_12_p1_fin`**: Theorem 1.12 with the value `1` on the polyfold of such a
  family, from the remaining inputs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The covering family -/

/-- **A covering family of charts with the field `ends` and the corner constraints at
`σ = (A e₀, A e₁)`**: for every `nT` there are `nN`, `nC` and `D : P1GData2 nN nT nC` with
`P1G2Cover D`, `εN < d(c₁, c₀)` at every ghost-bubble centre, the field `ends` of `P1G2Proper`,
and `D.CC₀.σ = (A e₀, A e₁)` (the construction of `p1prop7_exists_cover`, keeping the property of
the corner chart of `p1corner_exists_chart`). -/
theorem p1g2fin_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨CT, hT1, -, -, -, hδT, -, hle, hiff, -, -⟩ := p1nb_D123
  have hE : P1TripObjE0 CT := fun v hv => ((hiff v).1 hv).2
  have hEc : P1TripEc CT := fun v hv hη => (hiff v).2 ⟨hv, hη⟩
  have hs1T : ∀ j, 1 ≤ (ntA2 CT).s0 j := fun j => (hT1 j).ge
  -- the corner chart and the corner centres
  obtain ⟨CC₀, hC1, hL, -, -, hδC, ⟨e, hσe⟩, -, -, HC⟩ := p1corner_exists_chart
  have hCC : p1gCC CC₀ CT = CC₀ := p1gCC_eq (hδC.trans hδT.symm)
  have hσC : P1gcSig (p1gCC CC₀ CT) := by rw [hCC]; exact p1gc_sig_of_eq e hσe
  have hC1' : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1 := by rw [hCC]; exact hC1
  have hL' : (p1gCC CC₀ CT).L = p1NLoc := by rw [hCC]; exact hL
  have HC' : ∀ y : S2, ∃ r, ∃ (_ : P1coRad (p1gCC CC₀ CT) (p1g2CentreD y) r),
      P1csgRad (p1gCC CC₀ CT) r := fun y => by
    obtain ⟨r, -, hR, hD, -⟩ := HC (p1g2CentreD y) isCutoff_stdCutoff
    rw [hCC]
    exact ⟨r, hR, hD⟩
  choose rC hRC hDC using HC'
  obtain ⟨tC, d₀, hd₀, Hcor⟩ := p1g2_C_cover (p1gCC CC₀ CT) hσC hC1' hL' isCutoff_stdCutoff
    rC hRC hDC
  have hε : (0 : ℝ) < d₀ / 4 := by positivity
  -- the charts at `D₁₂₃`
  obtain ⟨r₁, hR₁, hS₁⟩ := p1trip_exists_rad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨ρ', hρ', hET⟩ := p1es_exists_tRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T p1Std hε
  have hrT : 0 < min r₁ ρ' := lt_min hR₁.pos hρ'
  have hRT := hR₁.rad.mono hrT (min_le_left _ _)
  have hST := p1es_sgSig_mono hS₁ (min_le_left r₁ ρ')
  have hET' := hET.mono (min_le_right r₁ ρ')
  -- the ghost-bubble charts
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  have hDN : P1NDense hA CT.δ CT.h0 CT.hmono := p1n_dense hA CT.δ CT.h0 CT.hmono hG CT.hδ CT.hδ0
  have hs1 : ∀ j, 1 ≤ A.s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ A.s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA CT.δ CT.h0 CT.hmono hDN hs0
  have HN : ∀ q : P1g2K d₀, ∃ r, P1NFRad hA CT.δ CT.h0 CT.hmono hDN (p1prop7CK hd₀ q) r ∧
      P1NPSig hA CT.δ CT.h0 CT.hmono hDN r ∧
      P1esNRad hA CT.δ CT.h0 CT.hmono hDN (p1prop7CK hd₀ q) r (d₀ / 4) := fun q => by
    obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA CT.δ CT.h0 CT.hmono hDN hs1 CT.hδ0 (CT.hδ 0)
      (p1prop7CK hd₀ q)
    obtain ⟨ρ, hρ, hEN⟩ := p1es_exists_nRad hA CT.δ CT.h0 CT.hmono hDN hs0 (p1prop7CK hd₀ q) hε
    have hr : 0 < min r₀ (min r₂ ρ) := lt_min hR₀.pos (lt_min hr₂ hρ)
    exact ⟨min r₀ (min r₂ ρ), hR₀.mono hr (min_le_left _ _),
      hS₂.mono ((min_le_right _ _).trans (min_le_left _ _)),
      hEN.mono ((min_le_right _ _).trans (min_le_right _ _))⟩
  choose rN hRN hSN hEN using HN
  obtain ⟨tN, Hnod⟩ := p1prop7_N_cover hA CT.δ CT.h0 CT.hmono hDN hG hσ CT.hδ0 isCutoff_stdCutoff h1
    (CT.hδ 0) hd₀ rN hRN hSN
  have hmid : ∀ q : P1g2K d₀, d₀ / 4 < dist (p1Pt (p1prop7CK hd₀ q) 1) (p1Pt (p1prop7CK hd₀ q) 0) :=
    fun q => p1prop7CK_mid hd₀ q
  -- the indices
  set fC : Fin tC.card → S2 := fun j => (tC.equivFin.symm j).1 with hfC
  set fN : Fin tN.card → P1g2K d₀ := fun j => (tN.equivFin.symm j).1 with hfN
  have hdN : ∀ j, 2 * (d₀ / 4) + 2 * (d₀ / 4) ≤
      dist (p1Pt (p1prop7CK hd₀ (fN j)) 0) (p1Pt (p1prop7CK hd₀ (fN j)) 2) := fun j => by
    have := (fN j).2
    change d₀ ≤ dist (fN j).1.1 (fN j).1.2 at this
    change _ ≤ dist (fN j).1.1 (fN j).1.2
    linarith
  let D : P1GData2 tN.card nT tC.card := {
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hEc := hEc,
    hT1 := hT1, A := A, hA := hA, hDN := hDN, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ j => p1prop7CK hd₀ (fN j), rN := fun _ j => rN (fN j),
    hRN := fun _ j => hRN (fN j), hSN := fun _ j => hSN (fN j),
    lT := fun _ => 1, ΛT := fun _ => (p1trcLam : Set ℂ),
    hΛT := fun _ => p1tu_lam_sub, κT := fun _ => -1, cT := fun _ => p1Std,
    rT := fun _ => min r₁ ρ', ρT := fun _ => 1, hRT := fun _ => hRT, hST := fun _ => hST,
    hΛo := fun _ => p1trcLam.isOpen, hκT := fun _ => p1trcLam_mem, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1', hL := hL', κC := fun _ j => p1g2CentreD (fC j),
    rC := fun _ j => rC (fC j), hRC := fun _ j => hRC (fC j), hDC := fun _ j => hDC (fC j),
    εN := d₀ / 4, εT := d₀ / 4, hEN := fun _ j => hEN (fN j), hET := fun _ => hET',
    hdNN := fun _ j => hdN j, hdNT := fun _ j => hdN j }
  refine ⟨tN.card, tC.card, D, (p1g2_cover_iff D).2 fun p hp => ?_, fun _ j => hmid (fN j),
    p1prop7_ends D fun _ j => hmid (fN j), e, hσe⟩
  obtain ⟨m, X, Y, rfl⟩ := p1g2_eq_cfg_of_not_conf hp
  by_cases hXY : dist X Y < d₀
  · -- a corner chart
    obtain ⟨y, hy, H⟩ := Hcor X Y hXY
    obtain ⟨j, hfj⟩ : ∃ j, fC j = y :=
      ⟨tC.equivFin ⟨y, hy⟩, by
        change (tC.equivFin.symm (tC.equivFin ⟨y, hy⟩)).1 = y
        rw [Equiv.symm_apply_apply]⟩
    subst hfj
    obtain ⟨z, hz⟩ := H m
    exact ⟨.C m j, by simp, z, p1g2_objEv_of hz⟩
  · -- a ghost-bubble chart
    obtain ⟨q, hq, H⟩ := Hnod X Y (not_lt.1 hXY)
    obtain ⟨j, hfj⟩ : ∃ j, fN j = q :=
      ⟨tN.equivFin ⟨q, hq⟩, by
        change (tN.equivFin.symm (tN.equivFin ⟨q, hq⟩)).1 = q
        rw [Equiv.symm_apply_apply]⟩
    subst hfj
    obtain ⟨s, hs⟩ := p1g2_main_surj m
    subst hs
    obtain ⟨z, hz⟩ := H s
    exact ⟨.N s j, by simp, z, p1g2_objEv_of hz⟩

/-! ## 2. The transition inputs and properness from the remaining fields -/

section Inputs

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **`P1G2TransIn` from the local forms off the smooth chart**, the field `csmInv` being
`p1g2_csmInv` for a corner chart with its constraints at `σ = (A e₀, A e₁)`. -/
theorem p1g2fin_transIn (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e)
    (offNN : ∀ s j j', j < j' →
      P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)))
    (offNC : ∀ s j s' j',
      P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.N s j)))
    (offTT : ∀ j j', j < j' →
      P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j)))
    (offTC : ∀ j s j', P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j)))
    (offCC : ∀ s j s' j', P1g2CLt s j s' j' →
      P1gScLocOff (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.C s j))) :
    P1G2TransIn D :=
  ⟨p1g2_csmInv D hσ, offNN, offNC, offTT, offTC, offCC⟩

/-- **`P1G2Proper` from the fields `smAt` and `nodal`**, the field `ends` being `p1prop7_ends`
for a family with `εN < d(c₁, c₀)` at every ghost-bubble centre. -/
theorem p1g2fin_proper (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (smAt : ∀ i, i ≠ .sm → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ∃ U : Set (p1g2Psi D i).O,
      IsOpen U ∧ o ∈ U ∧ T4gClosedAt (p1g2Psi D i) (p1g2Psi D .sm) U)
    (nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
      ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
        T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U) :
    P1G2Proper D :=
  ⟨p1prop7_ends D hmid, smAt, nodal⟩

end Inputs

/-! ## 3. Theorem 1.12 -/

section Final

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
  (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e)
  (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
  (offNN : ∀ s j j', j < j' →
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)))
  (offNC : ∀ s j s' j',
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.N s j)))
  (offTT : ∀ j j', j < j' →
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j)))
  (offTC : ∀ j s j', P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j)))
  (offCC : ∀ s j s' j', P1g2CLt s j s' j' →
    P1gScLocOff (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.C s j)))
  (smAt : ∀ i, i ≠ .sm → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ∃ U : Set (p1g2Psi D i).O,
    IsOpen U ∧ o ∈ U ∧ T4gClosedAt (p1g2Psi D i) (p1g2Psi D .sm) U)
  (nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U)

local notation "IN" => p1g2fin_transIn D hσ offNN offNC offTT offTC offCC
local notation "H322" => p1g2_theorem_3_22 D (IN) (p1g2fin_proper D hmid smAt nodal)

variable
  (N : P1GBNodal D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
    (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2fin_proper D hmid smAt nodal)))
  (hT : P1GBTrans D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
    (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2fin_proper D hmid smAt nodal)) (p1gbAllB N) (p1gbAllG N))
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 D (IN) (H322) hT
local notation "IV" => p1gbFibRep D (IN) (H322) hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D (IN) (H322) hT (C0) k' δ'
local notation "CV" => p1gbCover D (IN) (H322) hT
local notation "CR" => p1gb_crProps D (IN) (H322) hT (C0) k' δ'

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of a family `D : P1GData2` whose corner chart has its constraints at
`σ = (A e₀, A e₁)` (`hσ`) and whose ghost-bubble centres have `εN < d(c₁, c₀)` (`hmid`); such a
covering family exists for every `nT` (`p1g2fin_exists_cover`).  The inputs `csmInv` and `ends`
are proved; the remaining inputs are the local forms off the smooth chart (`offNN`, `offNC`,
`offTT`, `offTC`, `offCC`), the closure conditions `smAt` and `nodal`, the data on the nodal
charts `N : P1GBNodal`, the bundle transitions `hT : P1GBTrans`, and the inputs of
`memoir_theorem_1_12_p1_of_nodal` (`hcs`, `o`, `ho`, `hev`, `htr`, `hgp`, `obj`, `ha`, `hb`,
`hcar`). -/
theorem memoir_theorem_1_12_p1_fin (τD : P1DiscData)
    (hcs : GromovCompactness (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR))
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)) rfl _
      (dbarFunctor_mem_fredholm (CR)).1)
    (hev : Evaluation_ScSmooth E2 S2 (p1g2_hasClassUniformizers D) (p1g2_theorem_3_13 D (IN))
      t4g_csClosed t4g_pointFinite (H322) (p1g2_theorem_1_6_sc D _) (p1gbLabel D))
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A)
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (obj : (Fin 3 → E2) → (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A.Obj)
    (ha : P1SmFamily (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV) hev obj)
    (hb : P1SolCover (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV) obj)
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg (CR) o obj) :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) o (gwEv hev (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_of_nodal D (IN) (H322) N hT k' δ' τD hcs o ho hev htr hgp obj ha hb
    hcar

end Final

end GWMemoir

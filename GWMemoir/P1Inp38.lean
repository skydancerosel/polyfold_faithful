import GWMemoir.P1Inp37
import GWMemoir.P1Inp34
import GWMemoir.P1CptEtaCObj

/-!
# Zeros in the corner charts with prescribed gluing parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (three marked
points, degree 1: compactness near the small diagonal), with §2.4, §3.1, Lemmas 3.14–3.17.

For parameters `(w, a)` in the range `P1ijSm`, `a = (a₁, a₂)`, the point `(a, π_a V(w, a))` of a
corner chart `C_{s,j}` has the object with the map `M_κ ∘ g_w ∘ M_{c(a₁)}` on the main sphere:

* `p1ij_dbar10`, `p1ij_dbar11`: these maps are holomorphic;
* `p1ijCPt`: the point of the chart; **`p1ij_C_zero`**: for `a₁ ≠ 0` it is a zero with the
  marked values `(M_b(χ⁻¹ c₁), M_b(χ⁻¹(c₁c₂)), M_b(χ⁻¹(-i c₁c₂)))` in the order `p1cptCP s`,
  `b = M_κ(P'(w))`;
* **`p1ij_C_zero0`**: for `a₁ = 0` it is a zero in the corner normal form `P1ClsC0NF s a₂` at `b`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

/-! ## 1. The maps are holomorphic -/

/-- The map `M_b ∘ M_{c(a)}` as a holomorphic automorphism. -/
def p1ijAut (b : p1Conf3) (a : ℂ) : HolAutS2 :=
  p1MAutComp (p1propScAut (nodeSa_c a) (nodeSa_c_ne_zero a)) (p1MobAut b)

lemma p1ijAut_φ (b : p1Conf3) (a : ℂ) (y : S2) :
    (p1ijAut b a).φ y = p1Mob b (p1cgSc a y) := rfl

/-- `∂̄ = 0` for the map of type `10`. -/
lemma p1ij_dbar10 (b : p1Conf3) (a : ℂ) {u : twoSpheres.S → S2}
    (h1 : ∀ y, u (Sum.inl y) = p1Mob b (p1cgSc a y)) (h2 : ∀ y, u (Sum.inr y) = p1Pt b 2)
    (x : twoSpheres.S) : twoSpheres.dbar jStd u x = 0 := by
  rcases x with y | y
  · refine (p1nc_dbar_inl _ y).trans ?_
    have e : (u ∘ Sum.inl : sphere3.S → S2) = (p1ijAut b a).φ := funext h1
    exact (congrArg (fun g : S2 → S2 => sphere3.dbar jStd g y) e).trans
      (congrFun (p1ijAut b a).dbar_eq_zero y)
  · refine (p1nc_dbar_inr _ y).trans ?_
    have e : (u ∘ Sum.inr : sphere3.S → S2) = fun _ : sphere3.S => p1Pt b 2 := funext h2
    exact (congrArg (fun g : S2 → S2 => sphere3.dbar jStd g y) e).trans
      (congrFun (p1cls_dbar_const (p1Pt b 2)) y)

/-- `∂̄ = 0` for the map of type `11`. -/
lemma p1ij_dbar11 (b : p1Conf3) (a : ℂ) {n : ℕ} {z : Fin n → S2} (hz : Injective z) {u : S2 → S2}
    (h1 : ∀ y, u y = p1Mob b (p1cgSc a y)) (x : S2) :
    (p1nmSph z hz).dbar jStd u x = 0 := by
  obtain rfl : u = (p1ijAut b a).φ := funext h1
  exact congrFun (p1ijAut b a).dbar_eq_zero x

/-! ## 2. The values at the marked points -/

section Val

variable (C : NTChart chain3 ntCentre3) (hσ : P1gcSig C) {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ}
  (hR : P1cecRad C.A m₁) {w : Fin 4 → ℝ} {a : ℂ × ℂ} (h : P1ijSm C hβ hR w a)

include hσ h

/-- **The values at the marked points of `chain3`** before `M_κ`: `g_w(χ⁻¹(p1cecTgt c₁ c₂ t))`. -/
theorem p1ij_val (t : Fin 3) :
    p1NLoc.ex ⟨ntCentre3.fold (chain3.X.marked (chain3Lab t)),
        p1teSec C (ntProj C hβ (p1ccrPar a) (p1ijVW C hβ hR w a))
          (chain3.X.marked (chain3Lab t))⟩ =
      p1Mob (p1inuPT w)
        (nodeU_chart.symm (p1cecTgt (nodeDef212_cc a.1) (nodeDef212_cc a.2) t)) := by
  have hm := hR.two_le
  have hc₁ := p1cpt_norm_cc_lt h.h₁
  have hc₂ := p1cpt_norm_cc_lt h.h₂
  have h2 := p1cec_two_norm hc₁ hc₂ t
  have hsec : ∀ (v : Fin (chain3.k + 1)) (z : Fin 3), z ≠ 2 →
      p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k v (pt z)),
        p1teSec C (ntProj C hβ (p1ccrPar a) (p1ijVW C hβ hR w a)) (NTSph.comp chain3.k v (pt z))⟩ =
        p1Mob (p1inuPT w) (p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k v (pt z)),
          p1ijW β m₁ (nodeDef212_cc a.1) (nodeDef212_cc a.2) (NTSph.comp chain3.k v (pt z))⟩) :=
    fun v z hz => by
    have hn : ‖nodeU_chart (pt z)‖ = 1 := by
      fin_cases z
      · exact p1ce_norm_chi_pt0
      · exact p1ce_norm_chi_pt1
      · exact absurd rfl hz
    obtain ⟨i, hi⟩ := p1cec_inDisc C v (nt_pt_coe2 hz) hn
    rw [p1cec_proj_disc C hβ _ _ i hi, ← p1ij_eta_eq]
    exact (p1ijVW_ex C hσ hβ hR h _).1
  have hcut : ∀ {c : ℂ}, ‖c‖ < 1 / 4 → ∀ {z : ℂ}, ‖z‖ = 1 → etaCw β (ntM m₁ c) z = 1 :=
    fun {c} hc {z} hz => etaCw_eq_one hβ (by
      rw [hz, Real.log_one, zero_div]
      linarith [ntM_ge (m₁ := m₁) (c := c) (by linarith)])
  have s0 : ‖sig (pt 0)‖ = 1 := by rw [nodeSa_sig_pt0, norm_one]
  have s1 : ‖sig (pt 1)‖ = 1 := by rw [nodeSa_sig_pt1, norm_neg, Complex.norm_I]
  have n0 : (pt 0 : S2) ≠ pt 2 := p1cec_pt_ne (by decide) true
  have n1 : (pt 1 : S2) ≠ pt 2 := p1cec_pt_ne (by decide) true
  fin_cases t
  · change p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 2 (pt 0)), _⟩ = _
    refine (hsec 2 0 (by decide)).trans (congrArg _ ?_)
    have e : nodeDef212_cc a.1 * (nodeDef212_cc a.2 * sig (pt 0)) =
        p1cecTgt (nodeDef212_cc a.1) (nodeDef212_cc a.2) 0 := by
      rw [nodeSa_sig_pt0, mul_one]; rfl
    rw [p1ij_exW_C n0 (hcut hc₂ s0) (by rw [e]; exact h2), e]
    rfl
  · change p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 2 (pt 1)), _⟩ = _
    refine (hsec 2 1 (by decide)).trans (congrArg _ ?_)
    have e : nodeDef212_cc a.1 * (nodeDef212_cc a.2 * sig (pt 1)) =
        p1cecTgt (nodeDef212_cc a.1) (nodeDef212_cc a.2) 1 := by
      rw [nodeSa_sig_pt1]
      change _ = -Complex.I * (nodeDef212_cc a.1 * nodeDef212_cc a.2); ring
    rw [p1ij_exW_C n1 (hcut hc₂ s1) (by rw [e]; exact h2), e]
    rfl
  · change p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 1 (pt 0)), _⟩ = _
    refine (hsec 1 0 (by decide)).trans (congrArg _ ?_)
    have e : nodeDef212_cc a.1 * sig (pt 0) =
        p1cecTgt (nodeDef212_cc a.1) (nodeDef212_cc a.2) 2 := by
      rw [nodeSa_sig_pt0, mul_one]; rfl
    rw [p1ij_exW_B n0 (hcut hc₁ s0) (by rw [e]; exact h2), e]
    rfl

end Val

/-! ## 3. The points of the charts -/

section DC

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {m₁ : ℝ} (hR : P1cecRad D.CC.A m₁)

/-- The point `(a, π_a V(w, a))`. -/
def p1ijX (w : Fin 4 → ℝ) (a : ℂ × ℂ) : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 :=
  (a, ntProj D.CC isCutoff_stdCutoff (p1ccrPar a) (p1ijVW D.CC isCutoff_stdCutoff hR w a))

lemma p1ijX_mem {w : Fin 4 → ℝ} {a : ℂ × ℂ} {r : ℝ} (ha : ‖a‖ < p1invRa D.CC)
    (hz : ‖(p1ijX hR w a).2‖ < r) : p1ijX hR w a ∈ p1cuO D.CC isCutoff_stdCutoff r := by
  have hA : ‖p1ccrPar a‖ < ntSpA1 D.CC := by
    rw [LinearIsometryEquiv.norm_map]; exact ha.trans_le (min_le_left _ _)
  have hi := DFunLike.congr_fun (ntProj_idem D.CC isCutoff_stdCutoff hA)
    (p1ijVW D.CC isCutoff_stdCutoff hR w a)
  rw [ContinuousLinearMap.comp_apply] at hi
  exact (p1cuO_mem_iff D.CC isCutoff_stdCutoff).2
    ⟨ha.trans_le (min_le_left _ _), hi, hz, ha.trans_le (min_le_right _ _)⟩

/-- **The point `(a, π_a V(w, a))` of the corner chart `C_{s,j}`.** -/
def p1ijCPt (s : Fin 3) (j : Fin nC) {w : Fin 4 → ℝ} {a : ℂ × ℂ}
    (h : p1ijX hR w a ∈ p1cuO D.CC isCutoff_stdCutoff (D.rC s j)) : (p1g2Psi D (.C s j)).O :=
  ULift.up ⟨p1ijX hR w a, h⟩

end DC

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  (hσ : P1gcSig D.CC) {m₁ : ℝ} (hR : P1cecRad D.CC.A m₁)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

include hσ in
/-- **The object of `(a, π_a V(w, a))`, `a₁ ≠ 0`, in `C_{s,j}` is a zero with the marked values
`(M_b(χ⁻¹ c₁), M_b(χ⁻¹(c₁c₂)), M_b(χ⁻¹(-i c₁c₂)))`**, `b = M_{κ_{s,j}}(P'(w))`. -/
theorem p1ij_C_zero (s : Fin 3) (j : Fin nC) {w : Fin 4 → ℝ} {a : ℂ × ℂ}
    (h : P1ijSm D.CC isCutoff_stdCutoff hR w a) (ha₁ : a.1 ≠ 0)
    (hX : p1ijX hR w a ∈ p1cuO D.CC isCutoff_stdCutoff (D.rC s j)) :
    (⟨ULift.up (.C s j), p1ijCPt hR s j hX⟩ : (SA).Obj) ∈ ZS ∧
      p1cptCP s (EVc ⟨ULift.up (.C s j), p1ijCPt hR s j hX⟩) =
        (p1Mob (p1intQ (D.κC s j) (p1inuPT w)) (nodeU_chart.symm (nodeDef212_cc a.1)),
          p1Mob (p1intQ (D.κC s j) (p1inuPT w))
            (nodeU_chart.symm (nodeDef212_cc a.1 * nodeDef212_cc a.2)),
          p1Mob (p1intQ (D.κC s j) (p1inuPT w))
            (nodeU_chart.symm (-Complex.I * (nodeDef212_cc a.1 * nodeDef212_cc a.2)))) := by
  set y := p1ijCPt hR s j hX with hy
  set b := p1intQ (D.κC s j) (p1inuPT w) with hb
  have hA : ‖a‖ < ntSpA1 D.CC := ((p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 hX).1
  have hmob : ∀ z, p1Mob (D.κC s j) (p1Mob (p1inuPT w) z) = p1Mob b z := fun z => by
    rw [hb, p1intQ_mob]; rfl
  constructor
  · have hdb : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj y)).dbar jStd = 0 := by
      change (p1CObj (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down)).dbar jStd = 0
      have h₁ : (p1cuPt y.down).1.1.1 ≠ 0 := ha₁
      by_cases h₂ : a.2 = 0
      · have h₂' : (p1cuPt y.down).1.1.2 = 0 := h₂
        rw [p1CObj_of_10 (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) h₁ h₂']
        funext z
        refine p1ij_dbar10 b a.1 (u := p1CMap10 D.CC.L (D.κC s j) stdCutoff a.1
          (ntocEta D.CC (p1ijX hR w a).2)) (fun x => ?_) (fun x => ?_) z
        · change p1Mob (D.κC s j) (p1cgGl10 _ _ _ _) = _
          rw [D.hL]
          exact (congrArg (p1Mob (D.κC s j)) ((p1ij_gl10_proj D.CC D.hC1 isCutoff_stdCutoff hA ha₁
            _ h₂ _).trans (p1ij_gl10_inl D.CC hσ isCutoff_stdCutoff hR h ha₁ x))).trans (hmob _)
        · change p1Mob (D.κC s j) (p1cgGl10 _ _ _ _) = _
          rw [D.hL]
          exact ((congrArg (p1Mob (D.κC s j)) ((p1ij_gl10_proj D.CC D.hC1 isCutoff_stdCutoff hA
            ha₁ _ h₂ _).trans (p1ij_gl10_inr D.CC hσ isCutoff_stdCutoff hR h ha₁ h₂ x))).trans
              (hmob _)).trans (p1Mob_eval _ _)
      · have h₂' : (p1cuPt y.down).1.1.2 ≠ 0 := h₂
        rw [p1CObj_of_11 (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) h₁ h₂']
        funext z
        refine p1ij_dbar11 b a.1 _ (u := p1CMap11 D.CC.L (D.κC s j) stdCutoff a.1 a.2
          (ntocEta D.CC (p1ijX hR w a).2)) (fun x => ?_) z
        change p1Mob (D.κC s j) (p1cgGl11 _ _ _ _ _) = _
        rw [D.hL, p1ijX, p1ij_gl11_proj D.CC D.hC1 isCutoff_stdCutoff hA ha₁ _ h₂,
          p1ij_gl11 D.CC hσ isCutoff_stdCutoff hR h ha₁ h₂, hmob]
    exact (p1inp_zero_iff D In h322 N hT k' δ' _).2 (N.hz0 (.C s j) (by simp) _ hdb)
  · have hev : ∀ i, p1cptV (EVc ⟨ULift.up (.C s j), y⟩) i =
        p1Mob b (nodeU_chart.symm (p1cecTgt (nodeDef212_cc a.1) (nodeDef212_cc a.2)
          (p1cdTau s i))) := fun i => by
      have e := congrFun (congrArg ULift.down (p1CornerUnif_ev D.CC D.hC1 D.hL isCutoff_stdCutoff
        (D.hRC s j) (D.hDC s j) (p1cdTau s) y)) i
      have e' : p1cptV (EVc ⟨ULift.up (.C s j), y⟩) i =
          p1cEv D.CC (D.κC s j) (p1cdTau s) (p1ijX hR w a) i := by
        refine Eq.trans ?_ e
        fin_cases i <;> rfl
      rw [e', p1cEv_apply, ← hmob]
      exact congrArg (p1Mob (D.κC s j)) (p1ij_val D.CC hσ isCutoff_stdCutoff hR h (p1cdTau s i))
    rw [p1cptCP, hev, hev, hev, p1cdTau_self, p1cdTau, Equiv.swap_apply_self,
      Equiv.swap_apply_self]
    rfl

include hσ in
/-- **The object of `((0, a₂), π V)` in `C_{s,j}` is a zero in the corner normal form
`P1ClsC0NF s a₂`** at `b = M_{κ_{s,j}}(P'(w))`. -/
theorem p1ij_C_zero0 (s : Fin 3) (j : Fin nC) {w : Fin 4 → ℝ} {a₂ : ℂ}
    (h : P1ijSm D.CC isCutoff_stdCutoff hR w (0, a₂))
    (hX : p1ijX hR w (0, a₂) ∈ p1cuO D.CC isCutoff_stdCutoff (D.rC s j)) :
    (⟨ULift.up (.C s j), p1ijCPt hR s j hX⟩ : (SA).Obj) ∈ ZS ∧
      P1ClsC0NF (LB ⟨ULift.up (.C s j), p1ijCPt hR s j hX⟩) s a₂
        (p1intQ (D.κC s j) (p1inuPT w)) := by
  obtain ⟨m1, -, m3, m4⟩ := (p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 hX
  change ‖((0 : ℂ), a₂)‖ < _ at m1 m4
  have ha : ‖a₂‖ < p1invRa D.CC := by rw [← p1inv_norm_pair]; exact lt_min m1 m4
  have e2 : (p1ijX hR w (0, a₂)).2 = p1invEtaC D.CC hσ h.w := by
    rw [p1ijX, p1ijVW_zero D.CC hσ isCutoff_stdCutoff hR h]
    exact p1invZC_core D.CC hσ h.w isCutoff_stdCutoff
      (by rw [LinearIsometryEquiv.norm_map]; exact m1)
  have hz : ‖p1invZC D.CC w‖ < D.rC s j := by
    have : ‖(p1ijX hR w (0, a₂)).2‖ < D.rC s j := m3
    rw [e2] at this; exact this
  have e : p1ijCPt hR s j hX = p1invCPt hσ s j ha h.w hz :=
    congrArg ULift.up (Subtype.ext (Prod.ext rfl e2))
  rw [e]
  exact p1inv_C_obj D In h322 N hT k' δ' hσ s j ha h.w hz

end Zero

end GWMemoir

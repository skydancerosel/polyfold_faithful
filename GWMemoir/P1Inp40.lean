import GWMemoir.P1Inp39
import GWMemoir.P1Inp19

/-!
# The classes of the corner charts near the small diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (corner charts) and
Theorem 1.12 (three marked points, degree 1: compactness near the small diagonal).

For the corner chart `C_{m,j}`, a node value `q₀ ∈ p1invUC D.CC κ_{m,j} r_{m,j}` and `s₀ ∈ ℂ³`
with `|c⁻¹(R₀(s₀))| < p1invRa D.CC`, the parameters `p1ijPar` of `GWMemoir.P1Inp39` give points
of `C_{m,j}` near `(q₀, 0, s₀)`, and their classes depend continuously on `(q, t, s)`:

* `p1ij_continuousAt_X`, `p1ij_eventually_mem`: the points `(a, π_a V(w, a))` are continuous at
  `(w₀, (0, a₂))` and lie in the chart near it;
* **`p1ij_univ`**: a map `cl` into the orbit space, continuous at `(q₀, 0, s₀)`, whose values near
  it are classes of zeros: for `t ≠ 0` with the marked values
  `(M_Q(χ⁻¹(t s_k)), M_Q(χ⁻¹(t s_i)), M_Q(χ⁻¹(t s_j)))`, `Q = (e_i, e_j, q)`, in the order of
  `τ_m`; for `t = 0` in the normal form `P1ClsC0NF m (c⁻¹(R₀(s)))` at some `b` with `b₂ = q`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

/-! ## 1. The points -/

section Pts

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (hσ : P1gcSig D.CC) {m₁ : ℝ}
  (hR : P1cecRad D.CC.A m₁) {w₀ : Fin 4 → ℝ} {a₂ : ℂ}

include hσ in
theorem p1ij_continuousAt_X (ha : ‖a₂‖ < p1invRa D.CC) (hw : ‖w₀‖ < mmRad D.CC p1inuFamT) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => p1ijX hR p.1 p.2) (w₀, ((0 : ℂ), a₂)) := by
  have h₂ : ‖a₂‖ < 1 / 2 := ha.trans_le (p1invRa_le_half D.CC)
  have hV := continuousAt_p1ijVW D.CC hσ isCutoff_stdCutoff hR h₂ hw
  have hmem : ((p1ccrPar ((0 : ℂ), a₂), p1ijVW D.CC isCutoff_stdCutoff hR w₀ (0, a₂)) :
      (parDom (Fin chain3.k → ℂ) (ntEuSc D.CC)) 0) ∈
      parU (Fin chain3.k → ℂ) (ntEuSc D.CC) (ntSpA1 D.CC) := by
    change ‖p1ccrPar ((0 : ℂ), a₂)‖ < ntSpA1 D.CC
    rw [LinearIsometryEquiv.norm_map, p1inv_norm_pair]
    exact ha.trans_le (min_le_left _ _)
  have hP : ContinuousAt (fun p : (parDom (Fin chain3.k → ℂ) (ntEuSc D.CC)) 0 =>
      ntProj D.CC isCutoff_stdCutoff p.1 p.2)
      (p1ccrPar ((0 : ℂ), a₂), p1ijVW D.CC isCutoff_stdCutoff hR w₀ (0, a₂)) :=
    ((ntProj_isScSmooth D.CC isCutoff_stdCutoff 0).isSc0.continuousOn_base).continuousAt
      (isOpen_parU.mem_nhds hmem)
  have hf : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) =>
      ((p1ccrPar p.2, p1ijVW D.CC isCutoff_stdCutoff hR p.1 p.2) :
        (parDom (Fin chain3.k → ℂ) (ntEuSc D.CC)) 0)) (w₀, ((0 : ℂ), a₂)) :=
    (p1ccrPar.continuous.comp continuous_snd).continuousAt.prodMk hV
  have h2 : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => ntProj D.CC isCutoff_stdCutoff
      (p1ccrPar p.2) (p1ijVW D.CC isCutoff_stdCutoff hR p.1 p.2)) (w₀, ((0 : ℂ), a₂)) :=
    ContinuousAt.comp (g := fun p : (parDom (Fin chain3.k → ℂ) (ntEuSc D.CC)) 0 =>
        ntProj D.CC isCutoff_stdCutoff p.1 p.2)
      (f := fun p : (Fin 4 → ℝ) × (ℂ × ℂ) =>
        ((p1ccrPar p.2, p1ijVW D.CC isCutoff_stdCutoff hR p.1 p.2) :
          (parDom (Fin chain3.k → ℂ) (ntEuSc D.CC)) 0)) hP hf
  exact continuousAt_snd.prodMk h2

include hσ in
/-- Near `(w₀, (0, a₂))` the points lie in the chart of radius `r`. -/
theorem p1ij_eventually_mem (ha : ‖a₂‖ < p1invRa D.CC) (hw : ‖w₀‖ < mmRad D.CC p1inuFamT)
    {r : ℝ} (hz : ‖p1invZC D.CC w₀‖ < r) :
    ∀ᶠ p in 𝓝 (w₀, ((0 : ℂ), a₂)), P1ijSm D.CC isCutoff_stdCutoff hR p.1 p.2 ∧
      p1ijX hR p.1 p.2 ∈ p1cuO D.CC isCutoff_stdCutoff r := by
  have h₂ : ‖a₂‖ < 1 / 2 := ha.trans_le (p1invRa_le_half D.CC)
  have hS := p1ij_eventually_sm D.CC isCutoff_stdCutoff hR h₂ hw
  have e2 : (p1ijX hR w₀ (0, a₂)).2 = p1invEtaC D.CC hσ hw := by
    rw [p1ijX, p1ijVW_zero D.CC hσ isCutoff_stdCutoff hR hS.self_of_nhds]
    exact p1invZC_core D.CC hσ hw isCutoff_stdCutoff
      (by rw [LinearIsometryEquiv.norm_map, p1inv_norm_pair]; exact ha.trans_le (min_le_left _ _))
  have hn : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => ‖(p1ijX hR p.1 p.2).2‖)
      (w₀, ((0 : ℂ), a₂)) :=
    (continuousAt_snd.comp (f := fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => p1ijX hR p.1 p.2)
      (p1ij_continuousAt_X hσ hR ha hw)).norm
  have hn1 : ∀ᶠ p in 𝓝 (w₀, ((0 : ℂ), a₂)), ‖(p1ijX hR p.1 p.2).2‖ < r :=
    hn.eventually_lt_const (by
      change ‖(p1ijX hR w₀ (0, a₂)).2‖ < r
      rw [e2]; exact hz)
  have hn2 : ∀ᶠ p : (Fin 4 → ℝ) × (ℂ × ℂ) in 𝓝 (w₀, ((0 : ℂ), a₂)), ‖p.2‖ < p1invRa D.CC :=
    continuousAt_snd.norm.eventually_lt_const (by
      change ‖((0 : ℂ), a₂)‖ < _
      rw [p1inv_norm_pair]; exact ha)
  filter_upwards [hS, hn1, hn2] with p h1 h2 h3
  exact ⟨h1, p1ijX_mem hR h3 h2⟩

end Pts

/-! ## 2. The classes -/

section Univ

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  (hσ : P1gcSig D.CC)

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
/-- **The classes of `C_{m,j}` near the small diagonal.**  For `q₀ ∈ p1invUC D.CC κ_{m,j} r_{m,j}`
with `(e_i, e_j, q₀) ∈ Conf₃` and `s₀` with `c̃₁(0, s₀) ≠ 0`, `|R₀(s₀)| < r₀` and
`|c⁻¹(R₀(s₀))| < p1invRa D.CC` there is a map `cl` into the orbit space, continuous at
`(q₀, 0, s₀)`, whose values near it are classes of zeros `x`: for `t ≠ 0` with
`p1cptCP m (ev x) = p1ijCf i j (q, t, s)`, for `t = 0` in the normal form
`P1ClsC0NF m (c⁻¹(R₀(s)))` at some `b` with `b₂ = q`. -/
theorem p1ij_univ (m : Fin 3) (jC : Fin nC) (i j : Fin 3) {q₀ : S2} {s₀ : ℂ × ℂ × ℂ}
    (hq : q₀ ∈ p1invUC D.CC (D.κC m jC) (D.rC m jC)) (hQ : (pt i, pt j, q₀) ∈ p1Conf3)
    (hC0 : p1ccnC 0 s₀ ≠ 0) (hR0 : ‖p1ijR0 s₀‖ < nodeDef212_r0)
    (hRa : ‖nodeDef212_ccInv (p1ijR0 s₀)‖ < p1invRa D.CC) :
    ∃ cl : S2 × ℂ × (ℂ × ℂ × ℂ) → (SA).X.OrbitSpace, ContinuousAt cl (q₀, 0, s₀) ∧
      ∀ᶠ y in 𝓝 (q₀, (0 : ℂ), s₀), ∃ x ∈ ZS, cl y = (SA).X.π x ∧
        (y.2.1 ≠ 0 → p1cptCP m (EVc x) = p1ijCf i j y) ∧
        (y.2.1 = 0 → ∃ b : p1Conf3, p1Pt b 2 = y.1 ∧
          P1ClsC0NF (LB x) m (nodeDef212_ccInv (p1ijR0 y.2.2)) b) := by
  classical
  obtain ⟨m₁, hR⟩ := exists_p1cecRad D.CC.hG
  obtain ⟨e, hFc, hE⟩ := p1ij_par (p1ij_hitDom_of_mem hq) hQ hC0 hR0
  set F := p1ijPar (D.κC m jC) i j e with hF
  set w₀ := p1intHit (D.κC m jC) (p1Pt (D.κC m jC) 0, q₀) with hw₀
  set a₂ := nodeDef212_ccInv (p1ijR0 s₀) with ha₂
  have hF0 : F (q₀, 0, s₀) = (w₀, (0, a₂)) := (hE.self_of_nhds.2.1 rfl).1
  have hFt : Tendsto F (𝓝 (q₀, 0, s₀)) (𝓝 (w₀, ((0 : ℂ), a₂))) := by
    have h := hFc.tendsto; rwa [hF0] at h
  have hM := hFt.eventually (p1ij_eventually_mem hσ hR hRa hq.1 hq.2.1)
  set O := p1cuO D.CC isCutoff_stdCutoff (D.rC m jC) with hO
  set X : S2 × ℂ × (ℂ × ℂ × ℂ) → (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 :=
    fun y => p1ijX hR (F y).1 (F y).2 with hX
  have hX0 : X (q₀, 0, s₀) ∈ O := hM.self_of_nhds.2
  set cls : _ → (SA).X.OrbitSpace := fun v => if h : v ∈ O then
    (SA).X.π ⟨ULift.up (.C m jC), ULift.up ⟨v, h⟩⟩
    else (SA).X.π ⟨ULift.up (.C m jC), ULift.up ⟨_, hX0⟩⟩ with hcls
  have hcO : ContinuousOn cls O := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hup : Continuous fun v : O => (ULift.up v : (p1g2Psi D (.C m jC)).O) := by
      exact continuous_uliftUp
    have hmk : Continuous fun v : O =>
        (⟨ULift.up (.C m jC), (ULift.up v : (p1g2Psi D (.C m jC)).O)⟩ : (SA).Obj) :=
      continuous_sigmaMk.comp hup
    refine ((SA).X.continuous_π.comp hmk).congr ?_
    intro v
    change _ = cls v.1
    rw [hcls]
    dsimp only [Function.comp_apply]
    rw [dif_pos v.2]
    rfl
  have hXc : ContinuousAt X (q₀, 0, s₀) :=
    ContinuousAt.comp (g := fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => p1ijX hR p.1 p.2) (f := F)
      (by rw [hF0]; exact p1ij_continuousAt_X hσ hR hRa hq.1) hFc
  refine ⟨fun y => cls (X y), ?_, ?_⟩
  · have h1 : Tendsto X (𝓝 (q₀, 0, s₀)) (𝓝[O] (X (q₀, 0, s₀))) :=
      tendsto_nhdsWithin_iff.2 ⟨hXc.tendsto, hM.mono fun y h => h.2⟩
    exact (hcO _ hX0).tendsto.comp h1
  · filter_upwards [hM, hE] with y ⟨hsm, hXy⟩ ⟨hHD, h0, h1⟩
    have hc : cls (X y) = (SA).X.π ⟨ULift.up (.C m jC), p1ijCPt hR m jC hXy⟩ := by
      rw [hcls]; exact dif_pos hXy
    by_cases ht : y.2.1 = 0
    · obtain ⟨e1, e2⟩ := h0 ht
      have key : ∀ (p : (Fin 4 → ℝ) × (ℂ × ℂ)), p = (p1intHit (D.κC m jC)
            (p1Pt (D.κC m jC) 0, y.1), (0, nodeDef212_ccInv (p1ijR0 y.2.2))) →
          ∀ (hs : P1ijSm D.CC isCutoff_stdCutoff hR p.1 p.2) (hp : p1ijX hR p.1 p.2 ∈ O),
          (⟨ULift.up (.C m jC), p1ijCPt hR m jC hp⟩ : (SA).Obj) ∈ ZS ∧
          P1ClsC0NF (LB ⟨ULift.up (.C m jC), p1ijCPt hR m jC hp⟩) m
            (nodeDef212_ccInv (p1ijR0 y.2.2)) (p1intQ (D.κC m jC) (p1inuPT p.1)) := by
        rintro _ rfl hs hp
        exact p1ij_C_zero0 D In h322 N hT k' δ' hσ hR m jC hs hp
      obtain ⟨hz, hnf⟩ := key _ e1 hsm hXy
      refine ⟨_, hz, hc, fun h => absurd ht h, fun _ => ⟨_, ?_, hnf⟩⟩
      change (p1intQ (D.κC m jC) (p1inuPT (F y).1)).1.2.2 = y.1
      rw [e1]
      rw [e2] at hHD
      change (p1intQ (D.κC m jC) (p1inuPT (p1intHit (D.κC m jC)
        (p1Pt (D.κC m jC) 0, y.1)))).1.2.2 = y.1
      rw [p1iny_intQ hHD]
      rfl
    · obtain ⟨hA0, hv, -⟩ := h1 ht
      obtain ⟨hz, hev⟩ := p1ij_C_zero D In h322 N hT k' δ' hσ hR m jC hsm hA0 hXy
      exact ⟨_, hz, hc, fun _ => hev.trans hv, fun h => absurd h ht⟩

end Univ

end GWMemoir

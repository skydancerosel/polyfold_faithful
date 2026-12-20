import GWMemoir.P1Inp4

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the normal forms of the zeros, summand by
summand

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Remark 4.10 (compactness), for the polyfold of a family `D : P1GData2` with `P1GBNodal` and
`P1GBTrans` (`GWMemoir.P1Inp2`).

The hypothesis `P1InpNF` (every zero of `∂̄_J` in the model `X_Ψ = Σ_i O_i` is in a normal form)
splits along the summands:

* on the smooth summand `O_sm = Conf₃ × B_{rSm}` it is equivalent to `P1InqSmNear`: every zero
  `(sm, (p, ξ))` has `‖ξ‖ < p1SecRad`, i.e. (`p1inq_smNear_iff`) every zero of `O_sm` is a point
  `(p, 0)`.  Lemma A (`p1cls_sm_chart`) gives the normal form below `p1SecRad`; the radius `rSm`
  of the smooth chart of `P1GData2` is `min (p1nstRad, s2RegRad)`, and the zeros with
  `p1SecRad ≤ ‖ξ‖ < rSm` are not reached by it.  `P1InqSmNear` holds when `rSm ≤ p1SecRad`
  (`p1inq_smNear_of_le`);
* on the nodal summands `N_{s,j}`, `T_j`, `C_{s,j}` it is `P1InqNodalNF`.  At a zero with
  continuous `∂̄_J` (the hypothesis of the field `hz1` of `P1GBNodal`) and small chart norm it
  holds (`p1inq_nf_N`, `p1inq_nf_T`, `p1inq_nf_C`, from `p1c8_N_nf_all`, `p1c8_T_nf_all`,
  `p1c8_C_nf_all`); zeros of larger chart norm are not reached by these.

## Main results

* `P1InqSmNear`, **`p1inq_smNear_iff`**, `p1inq_smNear_of_le`, `p1inq_smNear_obj`;
* `P1InqNodalNF`, `p1inq_nodalNF_nil` (it holds for the family with the smooth chart alone);
* **`p1inq_nf_iff`**: `P1InpNF ↔ P1InqSmNear ∧ P1InqNodalNF`;
* **`p1inq_nf_N`**, **`p1inq_nf_T`**, **`p1inq_nf_C`**: the condition of `P1InqNodalNF` at the
  zeros of small chart norm with continuous `∂̄_J` (`p1inq_hol`), with the witness at the centres
  of the ghost-bubble summands `p1inq_nf_N_centre`;
* **`memoir_theorem_1_12_p1_inq`**: `memoir_theorem_1_12_p1_inp` with the hypothesis `hnf`
  replaced by `P1InqSmNear` and `P1InqNodalNF`.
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

/-! ## 1. The splitting of `P1InpNF` -/

section Split

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)

/-- **The zeros of the smooth summand lie in the ball of Lemma A**: every zero `(sm, (p, ξ))` of
`∂̄_J` in the model has `‖ξ‖ < p1SecRad`. -/
def P1InqSmNear : Prop :=
  ∀ z : (p1g2Psi D .sm).O, (⟨ULift.up .sm, z⟩ : (SA).Obj) ∈ ZS → ‖z.2.down.1‖ < p1SecRad D.As

/-- **The normal forms of the zeros on the nodal summands** `N_{s,j}`, `T_j`, `C_{s,j}`. -/
def P1InqNodalNF : Prop :=
  ∀ x ∈ ZS, x.1.down ≠ .sm → P1ClsNF (LB x) ∨ P1ClsDNF (LB x)

/-- **`P1InqSmNear` says that the zeros of the smooth summand are the points `(p, 0)`.** -/
theorem p1inq_smNear_iff :
    P1InqSmNear D In h322 N hT k' δ' ↔
      ∀ z : (p1g2Psi D .sm).O, (⟨ULift.up .sm, z⟩ : (SA).Obj) ∈ ZS → z = p1inpSm D z.1 := by
  refine ⟨fun H z hz => p1inp_zero_sm_eq D In h322 N hT k' δ' z hz (H z hz), fun H z hz => ?_⟩
  rw [H z hz]
  change ‖(0 : (p1H0 D.hAs D.δs D.h0s D.hmonos) 0)‖ < _
  rw [norm_zero]; exact p1SecRad_pos D.As

/-- **`P1InqSmNear` holds when the radius of the smooth chart is at most `p1SecRad`.** -/
theorem p1inq_smNear_of_le (h : D.rSm ≤ p1SecRad D.As) : P1InqSmNear D In h322 N hT k' δ' :=
  fun z _ => lt_of_lt_of_le (mem_ball_zero_iff.1 z.2.down.2) h

/-- **The condition of `P1InqSmNear` holds at the zeros `obj y`.** -/
theorem p1inq_smNear_obj (y : Fin 3 → E2) :
    ‖(p1inpSm D (p1inpConf y)).2.down.1‖ < p1SecRad D.As := by
  change ‖(0 : (p1H0 D.hAs D.δs D.h0s D.hmonos) 0)‖ < _
  rw [norm_zero]; exact p1SecRad_pos D.As

/-- **`P1InqNodalNF` holds for the family with the smooth chart alone** (there is no nodal
summand). -/
theorem p1inq_nodalNF_nil (D : P1GData2 0 0 0) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
    (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ) :
    P1InqNodalNF D In h322 N hT k' δ' := by
  rintro ⟨⟨i⟩, z⟩ _ hi
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact j.elim0
  | T j => exact j.elim0
  | C s j => exact j.elim0

/-- **`P1InpNF` splits along the summands**: it holds exactly when the zeros of the smooth
summand lie in the ball of Lemma A (`P1InqSmNear`) and the zeros of the nodal summands are in
normal form (`P1InqNodalNF`).  A zero `(sm, (p, ξ))` in normal form has distinct marked values
`p`, so it is in the smooth normal form, isomorphic to `(sm, (p, 0))`, and `ξ = 0`
(`p1SmStableMap_of_iso`). -/
theorem p1inq_nf_iff : P1InpNF D In h322 N hT k' δ' ↔
    P1InqSmNear D In h322 N hT k' δ' ∧ P1InqNodalNF D In h322 N hT k' δ' := by
  constructor
  · intro H
    refine ⟨fun z hz => ?_, fun x hx _ => H x hx⟩
    have hv : ∀ i, (LB ⟨ULift.up .sm, z⟩).u ((LB ⟨ULift.up .sm, z⟩).dom.marked i) =
        p1Pt z.1 i := fun i => congrFun (p1inp_ev_sm D In h322 N hT z) i
    rcases H _ hz with (⟨p, hp⟩ | ⟨s, c, hc⟩) | hd
    · obtain ⟨f⟩ := p1cls_iso_sm hp (p1inp_sm_nf D p)
      have e := (p1SmStableMap_of_iso
        (hξ := p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le z.2.down)
        (hξ' := p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le (p1inpSm D p).2.down) f).2
      rw [e]
      change ‖(0 : (p1H0 D.hAs D.δs D.h0s D.hmonos) 0)‖ < _
      rw [norm_zero]; exact p1SecRad_pos D.As
    · exfalso
      obtain ⟨-, hg⟩ := p1cls_NNF_val hc
      have h0 := hg 0
      have h1 := hg 1
      rw [p1cls_V_objEv, hv] at h0 h1
      exact p1inp_ghost_ne s (p1Pt_injective z.1 (h0.trans h1.symm))
    · exfalso
      obtain ⟨h1, -⟩ := p1cls_DNF_diag hd
      have e : p1Pt z.1 1 = p1Pt z.1 0 := (hv 1).symm.trans (h1.trans (hv 0))
      exact absurd (p1Pt_injective z.1 e) (by decide)
  · rintro ⟨hs, hn⟩ ⟨⟨i⟩, z⟩ hz
    cases i with
    | sm => exact Or.inl (Or.inl ⟨z.1, p1inp_nf_sm D In h322 N hT k' δ' z hz (hs z hz)⟩)
    | N s j => exact hn _ hz (by simp)
    | T j => exact hn _ hz (by simp)
    | C s j => exact hn _ hz (by simp)

end Split

/-! ## 2. The nodal summands near the centres of the charts -/

section Nodal

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)

/-- **A zero of a nodal summand with continuous `∂̄_J` is holomorphic** (the field `hz1` of
`P1GBNodal`). -/
theorem p1inq_hol {i : P1GIdx nN nT nC} (hi : i ≠ .sm) (x : (p1g2Psi D i).O)
    (hz : (⟨ULift.up i, x⟩ : (SA).Obj) ∈ ZS)
    (hc : IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd)) :
    (LB ⟨ULift.up i, x⟩).IsHolomorphic jStd := by
  have hg := (p1inp_zero_iff D In h322 N hT k' δ' _).1 hz
  have hd : ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd = 0 := by
    cases i with
    | sm => exact absurd rfl hi
    | N s j => exact N.hz1 (.N s j) hi x hg hc
    | T j => exact N.hz1 (.T j) hi x hg hc
    | C s j => exact N.hz1 (.C s j) hi x hg hc
  exact fun y => congrFun hd y

/-- **The zeros of a ghost-bubble summand `N_{s,j}` of small chart norm are in normal form**:
there is `r > 0` such that every zero `(N_{s,j}, (a, η))` with continuous `∂̄_J`, `|a| < r` and
`‖η‖ < r` satisfies `P1ClsNF ∨ P1ClsDNF` (`p1c8_N_nf_all` at the centre `c_{s,j}`). -/
theorem p1inq_nf_N (s : Fin 3) (j : Fin nN) : ∃ r > 0, ∀ x : (p1g2Psi D (.N s j)).O,
    (⟨ULift.up (.N s j), x⟩ : (SA).Obj) ∈ ZS →
    IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd) →
    ‖x.down.1.1‖ < r → ‖x.down.1.2‖ < r →
      P1ClsNF (LB ⟨ULift.up (.N s j), x⟩) ∨ P1ClsDNF (LB ⟨ULift.up (.N s j), x⟩) := by
  obtain ⟨r, hr, H⟩ := p1c8_N_nf_all D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (D.cN s j)
  refine ⟨r, hr, fun x hz hc ha hx => ?_⟩
  exact H (D.hRN s j) x.down ha hx (p1inq_hol D In h322 N hT k' δ' (by simp) x hz hc)

/-- **The hypotheses of `p1inq_nf_N` are met at the centre `(0, 0)` of `N_{s,j}`** when
`δ₀ < 2π`: it is a zero of `∂̄_J` (the field `hz0` of `P1GBNodal`, `p1c8_N_nf_all_hyps`), its
`∂̄_J` vanishes, and its chart norm is below every `r > 0`. -/
theorem p1inq_nf_N_centre (s : Fin 3) (j : Fin nN) (hd : D.CT.δ 0 < 2 * Real.pi) :
    (⟨ULift.up (.N s j), ULift.up (p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ
        D.CT.hδ0 isCutoff_stdCutoff (D.hRN s j).pos)⟩ : (SA).Obj) ∈ ZS ∧
      ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj (ULift.up (p1NO0 D.hA D.CT.δ D.CT.h0
        D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff (D.hRN s j).pos)))).dbar jStd = 0 ∧
      ∀ r > 0, ‖(p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
          isCutoff_stdCutoff (D.hRN s j).pos).1.1‖ < r ∧
        ‖(p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
          isCutoff_stdCutoff (D.hRN s j).pos).1.2‖ < r := by
  have hhol := (p1c8_N_nf_all_hyps D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (hG := D.hG) (hσ := D.hσ)
    (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff) (D.hRN s j) hd one_pos).2.2
  have hdb : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj (ULift.up (p1NO0 D.hA D.CT.δ
      D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff (D.hRN s j).pos)))).dbar
        jStd = 0 := funext hhol
  refine ⟨(p1inp_zero_iff D In h322 N hT k' δ' _).2 (N.hz0 (.N s j) (by simp) _ hdb), hdb,
    fun r hr => ?_⟩
  obtain ⟨h1, h2, -⟩ := p1c8_N_nf_all_hyps D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (hG := D.hG)
    (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff) (D.hRN s j) hd hr
  exact ⟨h1, h2⟩

/-- The point `(a, η)` of the neck chart of `D₁₂₃` under a point of the summand `T_j`. -/
def p1inqTPt (j : Fin nT) (x : (p1g2Psi D (.T j)).O) :
    p1NO (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
      (p1nb_glueCharts D.CT) (p1nb_sigDisc D.CT) D.CT.hδ0 isCutoff_stdCutoff (D.rT j) :=
  p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In x.down)) (p1tuPt_lt _)

/-- **The zeros of a summand `T_j` at `D₁₂₃` of small chart norm are in normal form**: there is
`r > 0` such that every zero of `T_j` with continuous `∂̄_J` whose point `(a, η)`
(`p1inqTPt`) has `|a| < r` and `‖η‖ < r` satisfies `P1ClsNF ∨ P1ClsDNF` (`p1c8_T_nf_all` at the
centre `c_j`). -/
theorem p1inq_nf_T (j : Fin nT) : ∃ r > 0, ∀ x : (p1g2Psi D (.T j)).O,
    (⟨ULift.up (.T j), x⟩ : (SA).Obj) ∈ ZS →
    IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd) →
    ‖(p1inqTPt D j x).1.1‖ < r → ‖(p1inqTPt D j x).1.2‖ < r →
      P1ClsNF (LB ⟨ULift.up (.T j), x⟩) ∨ P1ClsDNF (LB ⟨ULift.up (.T j), x⟩) := by
  obtain ⟨r, hr, H⟩ := p1c8_T_nf_all (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
    (p1nb_dense D.CT) (D.cT j)
  refine ⟨r, hr, fun x hz hc ha hx => ?_⟩
  exact H (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.hRT j) (p1inqTPt D j x) ha hx
    (p1inq_hol D In h322 N hT k' δ' (by simp) x hz hc)

/-- **The zeros of a corner summand `C_{s,j}` of small chart norm are in normal form**: there is
`r > 0` such that every zero `(C_{s,j}, ((a₁, a₂), x))` with continuous `∂̄_J`, `|a₁|, |a₂| < r`
and `‖x‖ < r` satisfies `P1ClsNF ∨ P1ClsDNF` (`p1c8_C_nf_all` at the Möbius map `κ_{s,j}`). -/
theorem p1inq_nf_C (s : Fin 3) (j : Fin nC) : ∃ r > 0, ∀ x : (p1g2Psi D (.C s j)).O,
    (⟨ULift.up (.C s j), x⟩ : (SA).Obj) ∈ ZS →
    IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd) →
    ‖(p1cuPt x.down).1.1.1‖ < r → ‖(p1cuPt x.down).1.1.2‖ < r → ‖(p1cuPt x.down).1.2‖ < r →
      P1ClsNF (LB ⟨ULift.up (.C s j), x⟩) ∨ P1ClsDNF (LB ⟨ULift.up (.C s j), x⟩) := by
  obtain ⟨r, hr, H⟩ := p1c8_C_nf_all D.CC (D.κC s j)
  refine ⟨r, hr, fun x hz hc ha₁ ha₂ hx => ?_⟩
  exact H (D.hRC s j) isCutoff_stdCutoff (p1cuPt x.down) s ha₁ ha₂ hx
    (p1inq_hol D In h322 N hT k' δ' (by simp) x hz hc)

end Nodal

/-! ## 3. Theorem 1.12 with the normal forms summand by summand -/

section Final5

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
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
local notation "EV" => p1inp_evaluation D (IN) (H322)

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of a covering family `D : P1GData2` of `p1g2fin_exists_cover`:
`memoir_theorem_1_12_p1_inp` with the normal forms of the zeros `P1InpNF` given summand by
summand (`p1inq_nf_iff`): the zeros of the smooth summand are the points `(p, 0)`
(`P1InqSmNear`, `p1inq_smNear_iff`) and the zeros of the nodal summands are in normal form
(`P1InqNodalNF`). -/
theorem memoir_theorem_1_12_p1_inq (τD : P1DiscData)
    (Θn : Fin 3 → Fin 3 → S2 × S2 × ℂ → (SA).X.OrbitSpace)
    (Θt : Fin 3 → Fin 3 → ℂ → S2 × ℂ × ℂ → (SA).X.OrbitSpace)
    (Θc : Fin 3 → Fin 3 → Fin 3 → S2 × ℂ × ℂ → (SA).X.OrbitSpace)
    (cont_n : ∀ s m, ContinuousOn (Θn s m) {z | P1cmNDom m z})
    (cont_t : ∀ i j l, ContinuousOn (Θt i j l) {z | P1cmTDom i j l z})
    (cont_c : ∀ m i j, ContinuousOn (Θc m i j) {z | P1cmCDom i j z})
    (sol_n : ∀ s m z, P1cmNDom m z → ∃ x ∈ ZS, (SA).X.π x = Θn s m z ∧
        p1cptNP s (EVc x) = p1cmNTrip m z)
    (sol_t : ∀ i j l z, P1cmTDom i j l z → ∃ x ∈ ZS, (SA).X.π x = Θt i j l z ∧
        EVc x = p1cmTCfg i j l z)
    (sol_c : ∀ m i j z, P1cmCDom i j z → ∃ x ∈ ZS, (SA).X.π x = Θc m i j z ∧
        p1cptCP m (EVc x) = p1cmCTrip i j z)
    (hTn : ∀ (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ)),
      ∃ y : (SA).Obj, (SA).X.π y = Θt i j l (q, 0, κ) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b)
    (hCn : ∀ (m i j : Fin 3) (q : S2) (a₂ : ℂ), P1cmCDom i j (q, 0, a₂) →
      ∃ y : (SA).Obj, (SA).X.π y = Θc m i j (q, 0, a₂) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b)
    (hsm : P1InqSmNear D (IN) (H322) N hT k' δ')
    (hnod : P1InqNodalNF D (IN) (H322) N hT k' δ')
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)) rfl _
      (dbarFunctor_mem_fredholm (CR)).1)
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A)
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hloc : P1InpSmLoc D (IN) (H322) N hT k' δ')
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg (CR) o (p1inpObj D (IN) (H322) N hT)) :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) o (gwEv (EV) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_inp_of_nodal D (IN) (H322) N hT k' δ' τD Θn Θt Θc cont_n cont_t
    cont_c sol_n sol_t sol_c hTn hCn
    ((p1inq_nf_iff D (IN) (H322) N hT k' δ').2 ⟨hsm, hnod⟩) o ho htr hgp hloc hcar

end Final5

end GWMemoir

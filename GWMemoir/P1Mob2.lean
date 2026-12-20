import GWMemoir.P1Mob1
import GWMemoir.P1Inp5

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the zeros of the smooth summand

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
for the polyfold of a family `D : P1GData2` with `P1GBNodal` and `P1GBTrans`
(`GWMemoir.P1Inp2`).

The map of the smooth chart at `(p, ξ)` is `M_p ∘ ex_id(ξ)`; the point `ex(y, η(y))` lies in the
open hemisphere of `y` (`ncM_ex_mem_hemi`) for every section `η`, and `η(eᵢ) = 0`.  So when
`M_p ∘ ex_id(ξ)` is holomorphic, `ex_id(ξ)` satisfies the hypotheses of Lemma B
(`p1mob_hol_eq_id`) and is the identity, for every `ξ` in the ball of the chart — not only for
`‖ξ‖ < p1SecRad` as in Lemma A (`p1cls_sm_chart`).

## Main results

* **`p1mob_sm_chart`**: `p1cls_sm_chart` without the bound `‖ξ‖ < p1SecRad`;
* `p1mob_nf_sm`, **`p1mob_zero_sm_eq`**: every zero `(sm, (p, ξ))` of the model is `(p, 0)`;
* **`p1mob_smNear`**: `P1InqSmNear` holds;
* **`memoir_theorem_1_12_p1_mob`**: `memoir_theorem_1_12_p1_inq` without the hypothesis
  `P1InqSmNear`.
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

/-! ## 1. The holomorphic objects of the smooth chart -/

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The holomorphic objects of the smooth chart are the Möbius maps**, on the whole ball of
`p1SmRad`: for `p ∈ Conf₃` and `ξ ∈ H₀` with `‖ξ‖ < p1SmRad`, if
`Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))` is `jStd`-holomorphic then `M_p ∘ ex_id(ξ) = M_p`, so
`Ψ_sm(p, ξ)` is in normal form (Lemma B, `p1mob_hol_eq_id`). -/
theorem p1mob_sm_chart (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0)
    (hξ : ‖ξ‖ < p1SmRad hA δ h0 hmono) (d : ℝ)
    (hhol : (p1SmStableMap hA δ h0 hmono p ξ hξ d).IsHolomorphic jStd) :
    p1SmU hA δ h0 hmono p ξ = p1Mob p ∧
      P1ClsSmNF (p1SmStableMap hA δ h0 hmono p ξ hξ d) p := by
  set η := p1H0Sec hA δ h0 hmono ξ.1 with hη
  obtain ⟨hc, hr⟩ := p1H0Sec_spec hA δ h0 hmono ξ.1
  have hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Ex η) y := fun y =>
    (p1SmRad_spec hA δ h0 hmono η _ hc hr hξ y).1
  have hcr : sphere3.dbar jStd (p1Ex η) = 0 := by
    funext x
    have e := (p1MobAut p).symm.dbar_aut (p1SmU hA δ h0 hmono p ξ) x
    have h1 : sphere3.dbar jStd (p1SmU hA δ h0 hmono p ξ) x = 0 := hhol x
    rw [h1] at e
    have heq : (p1MobAut p).symm.φ ∘ p1SmU hA δ h0 hmono p ξ = p1Ex η := by
      funext y
      change p1MobInv p (p1Mob p (p1Ex η y)) = p1Ex η y
      rw [p1MobInv_p1Mob]
    rw [← heq]
    exact e.trans (ContinuousLinearMap.comp_zero _)
  have hz : ∀ i, η (pt i) = 0 := p1sm_sec_pt hA δ h0 hmono ξ
  have hhem : ∀ y : S2, 0 < inner ℝ (y : E3) (p1Ex η y : E3) := fun y =>
    ncM_ex_mem_hemi y (η y)
  have hfix : ∀ i, p1Ex η (pt i) = pt i := fun i => by
    change ncM_localAddition.ex ⟨ncMU (pt i), η (pt i)⟩ = pt i
    rw [hz i]
    exact ncM_localAddition.ex_zero (pt i)
  have hid : p1Ex η = id := p1mob_hol_eq_id hd hcr hhem hfix
  have hu : p1SmU hA δ h0 hmono p ξ = p1Mob p := by
    rw [p1SmU_eq_ex, ← hη, hid]
    rfl
  exact ⟨hu, NodalSurface.Iso.refl _, fun x => by
    change p1Mob p x = p1SmU hA δ h0 hmono p ξ x
    rw [hu]⟩

/-- **The hypotheses of `p1mob_sm_chart` are met** at `ξ = 0`. -/
theorem p1mob_sm_chart_hyps (p : p1Conf3) (d : ℝ) :
    (p1SmStableMap hA δ h0 hmono p 0 (p1SmStableMap_hyp hA δ h0 hmono) d).IsHolomorphic jStd :=
  (p1cls_sm_chart_hyps hA δ h0 hmono p d).2

end Sm

/-! ## 2. The zeros of the smooth summand -/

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

/-- **Every zero `(sm, (p, ξ))` of the model is in the smooth normal form with `p`**
(`p1gb_hz1_sm`, `p1mob_sm_chart`). -/
theorem p1mob_nf_sm (z : (p1g2Psi D .sm).O) (hz : (⟨ULift.up .sm, z⟩ : (SA).Obj) ∈ ZS) :
    P1ClsSmNF (LB ⟨ULift.up .sm, z⟩) z.1 := by
  have hg : p1gbGsm D In h322 z = 0 := (p1inp_zero_iff D In h322 N hT k' δ' _).1 hz
  have hd := p1gb_hz1_sm D In h322 z hg
  exact (p1mob_sm_chart D.hAs D.δs D.h0s D.hmonos z.1 z.2.down.1
    (p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le z.2.down) D.d (congrFun hd)).2

/-- **Every zero `(sm, (q, ξ))` of the model is `(q, 0)`.** -/
theorem p1mob_zero_sm_eq (z : (p1g2Psi D .sm).O) (hz : (⟨ULift.up .sm, z⟩ : (SA).Obj) ∈ ZS) :
    z = p1inpSm D z.1 := by
  have h1 := p1mob_nf_sm D In h322 N hT k' δ' z hz
  have h2 := p1inp_sm_nf D z.1
  obtain ⟨f⟩ := p1cls_iso_sm h1 h2
  have e := (p1SmStableMap_of_iso
    (hξ := p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le z.2.down)
    (hξ' := p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le (p1inpSm D z.1).2.down) f).2
  refine Prod.ext rfl ?_
  change z.2 = ULift.up ⟨0, _⟩
  exact congrArg ULift.up (Subtype.ext e)

/-- **`P1InqSmNear` holds**: the zeros of the smooth summand are the points `(p, 0)`. -/
theorem p1mob_smNear : P1InqSmNear D In h322 N hT k' δ' :=
  (p1inq_smNear_iff D In h322 N hT k' δ').2 (p1mob_zero_sm_eq D In h322 N hT k' δ')

/-- **`P1InpNF` reduces to the nodal summands**: `P1InpNF ↔ P1InqNodalNF`. -/
theorem p1mob_nf_iff : P1InpNF D In h322 N hT k' δ' ↔ P1InqNodalNF D In h322 N hT k' δ' :=
  ⟨fun H => ((p1inq_nf_iff D In h322 N hT k' δ').1 H).2,
    fun H => (p1inq_nf_iff D In h322 N hT k' δ').2 ⟨p1mob_smNear D In h322 N hT k' δ', H⟩⟩

end Split

/-! ## 3. Theorem 1.12 without the hypothesis on the smooth summand -/

section FinalMob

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
`memoir_theorem_1_12_p1_inq` with the hypothesis on the smooth summand `P1InqSmNear` discharged
(`p1mob_smNear`, from Lemma B `p1mob_hol_eq_id`); the zeros of the nodal summands are assumed in
normal form (`P1InqNodalNF`). -/
theorem memoir_theorem_1_12_p1_mob (τD : P1DiscData)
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
    ((p1inq_nf_iff D (IN) (H322) N hT k' δ').2
      ⟨p1mob_smNear D (IN) (H322) N hT k' δ', hnod⟩) o ho htr hgp hloc hcar

end FinalMob

end GWMemoir

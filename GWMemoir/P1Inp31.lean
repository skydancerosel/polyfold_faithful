import GWMemoir.P1Inp30

/-!
# Continuity of the classes `Θ_T` at the parameters `(q₀, 0, κ₀)` reached by a chart at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at `D₁₂₃`),
Proposition 3.12, Lemmas 3.14–3.17, and Theorem 1.12 (three marked points, degree 1: compactness).

Let `z₀ = (q₀, 0, κ₀)` be a nodal parameter of `T_λ` with anchors `(e_i, e_j)`, and let `T_j` be a
chart at `D₁₂₃` (centre `c`, constant `λ_j`) with `κ₀ ∈ Λ_j` and `q₀` reached by the chart
(`q₀ ∈ p1inuUT`).  For `z` near `z₀` the parameter `(κ'(z), w(z), a'(z))` (`GWMemoir.p1inyPar`)
gives a point of `T_j` (`GWMemoir.p1inyTPt`) whose object is a zero (`GWMemoir.p1iny_T_zero`):

* for `a ≠ 0` its marked values are the configuration `p(z)` of `z` (`GWMemoir.p1iny_par_values`),
  so its class is `Θ_sm(p(z)) = Θ_T(z)` (uniqueness of the classes off the small diagonal);
* for `a = 0` it is in the normal form `P1ClsTNF λ_j κ` at `c' = (c₀, c₁, q)`, hence (rescaled)
  in `P1ClsTNF λ κ` with `c'₂ = q`, and its class is `Θ_T(z)` (`GWMemoir.p1cls_iso_T`).

The point depends continuously on `z`, hence so does `Θ_T` (**`p1iny_contT`**).  With the
coverings `P1InuTCov D K` of the family, `contT` of `P1InxNodal` is needed only for `κ₀ ∉ K`
(`P1InyNodal`, **`p1iny_inxNodal`**), and Theorem 1.12 is restated on `P1FinFam` with this input
(**`memoir_theorem_1_12_p1_main_inv2`**, `K = p1invK ∪ p1orieK` of the family).

## Main results

* **`p1iny_contT`**: `Θ_T` is continuous within its domain at every `(q₀, 0, κ₀)` with
  `κ₀ ∈ Λ_j` and `q₀ ∈ p1inuUT D.CT c_j r_j` for some chart `T_j`;
* `P1InyNodal K`: `P1InxNodal` with `contT` only for `κ₀ ∉ K`; **`p1iny_inxNodal`**,
  `p1iny_nodal_of`, `p1iny_tcov_union`;
* **`memoir_theorem_1_12_p1_main_inv2`**: Theorem 1.12 with the value `1` on every `F : P1FinFam`
  with the nodal input `P1InyNodal` for `K = p1invK ∪ p1orieK`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

/-! ## 1. Continuity of `Θ_T` -/

section Cont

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
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- `g_w(e₂) ∈ p1inxU` for the Möbius family `P'` of the charts at `D₁₂₃`. -/
lemma p1iny_hUT (w : Fin 4 → ℝ) : p1Mob (p1inuPT w) (pt 2) ∈ p1inxU := by
  have h := p1inx_hU w
  rw [p1Mob_eval] at h ⊢
  exact h

/-- **`Θ_T` is continuous at a nodal parameter reached by a chart at `D₁₂₃`**: for
`z₀ = (q₀, 0, κ₀)` in the domain of `T_λ` with anchors `(e_i, e_j)`, `κ₀ ∈ Λ_j` and
`q₀ ∈ p1inuUT D.CT c_j r_j` for a chart `T_j`, the family `p1insThT i j λ` is continuous within
its domain at `z₀`. -/
theorem p1iny_contT (hnf : P1InpNF D In h322 N hT k' δ') (i j : Fin 3) (l : ℂ) (jT : Fin nT)
    {z₀ : S2 × ℂ × ℂ} (hz : P1cmTDom i j l z₀) (ha : z₀.2.1 = 0) (hκ : z₀.2.2 ∈ D.ΛT jT)
    (hq : z₀.1 ∈ p1inuUT D.CT (D.cT jT) (D.rT jT)) :
    ContinuousWithinAt (p1insThT D In h322 N hT k' δ' i j l) {z | P1cmTDom i j l z} z₀ := by
  classical
  obtain ⟨m₁, hR⟩ := exists_etaGRad (p1nb_glueCharts D.CT)
  obtain ⟨q₀, a₀, κ₀⟩ := z₀
  change a₀ = 0 at ha
  subst ha
  change κ₀ ∈ D.ΛT jT at hκ
  change q₀ ∈ p1inuUT D.CT (D.cT jT) (D.rT jT) at hq
  have hl : l ≠ 0 := p1tco_lam_ne_zero hz.2.2
  have hκ0 : κ₀ ≠ 0 := hz.2.2.1
  have hlj : D.lT jT ≠ 0 := p1tco_lam_ne_zero (D.hΛT jT hκ)
  obtain ⟨hFc, hF0⟩ := continuousAt_p1inyPar (lj := D.lT jT) hq hz.1 hl hκ0
  set F := p1inyPar (D.cT jT) (D.lT jT) i j l with hFd
  have hw₀ : ‖p1intHit (D.cT jT) (p1Pt (D.cT jT) 0, q₀)‖ < mmRad D.CT p1inuFamT := hq.1
  have hr : ‖p1inuZT D.CT (p1intHit (D.cT jT) (p1Pt (D.cT jT) 0, q₀))‖ < D.rT jT := hq.2.1
  have hFt : Tendsto F (𝓝 (q₀, 0, κ₀))
      (𝓝 (κ₀, p1intHit (D.cT jT) (p1Pt (D.cT jT) 0, q₀), 0)) := by
    have h := hFc.tendsto; rwa [hF0] at h
  have hZ := hFt.eventually
    (p1iny_T_zero D In h322 N hT k' δ' hR jT hκ hw₀ hr (p1iny_hUT _))
  have hE := p1iny_par_values (lj := D.lT jT) hq hz.1 hl hlj hκ0
  set O := p1t1O D.CT isCutoff_stdCutoff (D.ΛT jT) (D.κT jT) (D.rT jT) (D.ρT jT) with hO
  set cls : _ → (SA).X.OrbitSpace := fun v => if h : v ∈ O then
    (SA).X.π ⟨ULift.up (.T jT), ULift.up ⟨v, h⟩⟩
    else p1insThT D In h322 N hT k' δ' i j l (q₀, 0, κ₀) with hcls
  have hcO : ContinuousOn cls O := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hup : Continuous fun v : O => (ULift.up v : (p1g2Psi D (.T jT)).O) := by
      exact continuous_uliftUp
    have hmk : Continuous fun v : O =>
        (⟨ULift.up (.T jT), (ULift.up v : (p1g2Psi D (.T jT)).O)⟩ : (SA).Obj) :=
      continuous_sigmaMk.comp hup
    refine ((SA).X.continuous_π.comp hmk).congr ?_
    intro v
    change _ = cls v.1
    rw [hcls]
    dsimp only [Function.comp_apply]
    rw [dif_pos v.2]
    rfl
  have hX0 : p1inyTZ hR (D.κT jT) (F (q₀, 0, κ₀)) ∈ O := hZ.self_of_nhds.1
  have hXc : ContinuousAt (fun z => p1inyTZ hR (D.κT jT) (F z)) (q₀, 0, κ₀) :=
    ContinuousAt.comp (g := p1inyTZ hR (D.κT jT)) (f := F)
      (by rw [hF0]; exact p1iny_continuousAt_TZ hR (D.κT jT) κ₀ hw₀) hFc
  have hcont : ContinuousAt (fun z => cls (p1inyTZ hR (D.κT jT) (F z))) (q₀, 0, κ₀) := by
    have h1 : Tendsto (fun z => p1inyTZ hR (D.κT jT) (F z)) (𝓝 (q₀, 0, κ₀))
        (𝓝[O] (p1inyTZ hR (D.κT jT) (F (q₀, 0, κ₀)))) :=
      tendsto_nhdsWithin_iff.2 ⟨hXc.tendsto, by filter_upwards [hZ] with z hz'; exact hz'.1⟩
    exact (hcO _ hX0).tendsto.comp h1
  have heq : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀), z ∈ {z | P1cmTDom i j l z} →
      p1insThT D In h322 N hT k' δ' i j l z = cls (p1inyTZ hR (D.κT jT) (F z)) := by
    filter_upwards [hZ, hE] with z ⟨hX, hzero, hnf0, hev⟩ ⟨hzd, hzQ, hval⟩ hzD
    have hc : cls (p1inyTZ hR (D.κT jT) (F z)) =
        (SA).X.π ⟨ULift.up (.T jT), p1inyTPt D hR jT hX⟩ := by
      rw [hcls]; exact dif_pos hX
    rw [hc]
    have hmob : ∀ y, p1Mob (p1intQ (D.cT jT) (p1inuPT (F z).2.1)) y =
        p1cfMob (p1inyGc (D.cT jT) z.1) y := fun y => p1iny_mob_intQ hzd y
    obtain ⟨q, a, κ⟩ := z
    by_cases ha0 : a = 0
    · subst ha0
      have hF : F (q, 0, κ) = (κ, p1intHit (D.cT jT) (p1Pt (D.cT jT) 0, q), 0) :=
        p1iny_par_zero hzQ (p1iny_G_mem hzd) κ
      obtain ⟨hκ', hTNF⟩ := hnf0 (by rw [hF])
      have hb : p1Pt (p1intQ (D.cT jT) (p1inuPT (F (q, 0, κ)).2.1)) 2 = q := by
        change (p1intQ (D.cT jT) (p1inuPT (F (q, 0, κ)).2.1)).1.2.2 = q
        rw [hF]
        change (p1intQ (D.cT jT) (p1inuPT (p1intHit (D.cT jT) (p1Pt (D.cT jT) 0, q)))).1.2.2 = q
        rw [p1iny_intQ hzd]
        rfl
      have hκF : (F (q, 0, κ)).1 = κ := by rw [hF]
      have key : ∀ (κ'' : ℂ), κ'' = κ → ∀ (h'' : P1TripLam (D.lT jT) κ''),
          P1ClsTNF (LB ⟨ULift.up (.T jT), p1inyTPt D hR jT hX⟩) (D.lT jT) κ'' h''
            (p1intQ (D.cT jT) (p1inuPT (F (q, 0, κ)).2.1)) →
          P1ClsTNF (LB ⟨ULift.up (.T jT), p1inyTPt D hR jT hX⟩) l κ hzD.2.2
            (p1intQ (D.cT jT) (p1inuPT (F (q, 0, κ)).2.1)) := by
        rintro _ rfl h'' H
        exact H.rescale hzD.2.2
      have hTNF' := key _ hκF hκ' hTNF
      have hevX : EVc ⟨ULift.up (.T jT), p1inyTPt D hR jT hX⟩ = p1cmTCfg i j l (q, 0, κ) := by
        rw [p1cm_TCfg_zero i j l hzQ κ]
        exact (p1cls_TNF_ev hTNF').trans (by rw [hb])
      obtain ⟨x', -, hπ', -, hn'⟩ := p1ins_thT_spec (D := D) (In := In) (h322 := h322)
        (N := N) (hT := hT) (k' := k') (δ' := δ')
        ⟨_, hzero, hevX, fun _ => ⟨_, rfl, hzD.2.2, _, hb, hTNF'⟩⟩
      obtain ⟨y', hy', _, b', hb', hn''⟩ := hn' rfl
      rw [← hπ', ← hy']
      exact p1cls_pi_eq_of_iso (p1inp_labelReflIso D) (p1cls_iso_T hn'' hTNF' (hb'.trans hb.symm))
    · obtain ⟨hA0, hv1, hv3⟩ := hval ha0 hzD.2.1 hzD.2.2.1
      have hevX : EVc ⟨ULift.up (.T jT), p1inyTPt D hR jT hX⟩ = p1cmTCfg i j l (q, a, κ) := by
        rw [hev hA0, hmob, hmob, hmob, hv1, hv3, p1iny_G_two (p1iny_G_mem hzd)]
        rfl
      rw [p1ins_thT_eq_sm D In h322 N hT k' δ' hnf hzD ha0]
      exact (p1ins_cls_eq_sm D In h322 N hT k' δ' hnf hzero (p1ins_TCfg_mem hzD ha0) hevX).symm
  exact hcont.continuousWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 heq)
    (heq.self_of_nhds hz)

/-- **The nodal input with `contT` off a set `K` of cross-ratios**: `P1InxNodal` with the
continuity of `Θ_T` asked only at the nodal parameters `(q₀, 0, κ₀)` with `κ₀ ∉ K`. -/
structure P1InyNodal (K : Set ℂ) : Prop where
  exN : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → p1inuSpr p < 4 * D.εN →
    ∃ x ∈ ZS, EVc x = p
  contN : ∀ (s m : Fin 3) (z : S2 × S2 × ℂ), P1cmNDom m z → z.2.2 = 0 →
    dist z.1 z.2.1 < 4 * D.εN →
    ContinuousWithinAt (p1insThN D In h322 N hT k' δ' s m) {z | P1cmNDom m z} z
  contT : ∀ (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ), P1cmTDom i j l z → z.2.1 = 0 →
    z.2.2 ∉ K → ContinuousWithinAt (p1insThT D In h322 N hT k' δ' i j l) {z | P1cmTDom i j l z} z
  contC : ∀ (m i j : Fin 3) (z : S2 × ℂ × ℂ), P1cmCDom i j z → (z.2.1 = 0 ∨ z.2.2 = 0) →
    ContinuousWithinAt (p1insThC D In h322 N hT k' δ' m i j) {z | P1cmCDom i j z} z

/-- **`P1InxNodal` from `P1InyNodal K`** under `P1InuTCov D K` and `P1InpNF`: the continuity of
`Θ_T` at `κ₀ ∈ K` is `p1iny_contT`. -/
theorem p1iny_inxNodal {K : Set ℂ} (hK : P1InuTCov D K) (hnf : P1InpNF D In h322 N hT k' δ')
    (H : P1InyNodal D In h322 N hT k' δ' K) : P1InxNodal D In h322 N hT k' δ' where
  exN := H.exN
  contN := H.contN
  contT i j l z hz ha := by
    by_cases hk : z.2.2 ∈ K
    · obtain ⟨jT, hκ, hq⟩ := hK z.1 z.2.2 hk
      exact p1iny_contT D In h322 N hT k' δ' hnf i j l jT hz ha hκ hq
    · exact H.contT i j l z hz ha hk
  contC := H.contC

/-- **`P1InyNodal K` asks no more than `P1InxNodal`.** -/
theorem p1iny_nodal_of {K : Set ℂ} (H : P1InxNodal D In h322 N hT k' δ') :
    P1InyNodal D In h322 N hT k' δ' K where
  exN := H.exN
  contN := H.contN
  contT i j l z hz ha _ := H.contT i j l z hz ha
  contC := H.contC

end Cont

/-- The coverings `P1InuTCov` of two sets of cross-ratios give the one of their union. -/
theorem p1iny_tcov_union {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {K₁ K₂ : Set ℂ}
    (h₁ : P1InuTCov D K₁) (h₂ : P1InuTCov D K₂) : P1InuTCov D (K₁ ∪ K₂) := by
  intro q κ hκ
  rcases hκ with hκ | hκ
  · exact h₁ q κ hκ
  · exact h₂ q κ hκ

/-! ## 2. Theorem 1.12 on the family -/

section Fam

variable (F : P1FinFam)
  (hNN : ∀ s j j', j < j' → P1g2NNZero F.D s j j')
  (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
  (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j')
  (hTC : ∀ j s j', P1g2TCZero F.D j s j')
  (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')
  (nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi F.D i).O, o ∉ p1g2V F.D i →
    ∃ U : Set (p1g2Psi F.D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi F.D i) (p1g2Psi F.D i') (p1g2V F.D i') U)

local notation "IN" => p1fin_transIn F hNN hNC hTT hTC hCC
local notation "H322" => p1fin_h322 F hNN hNC hTT hTC hCC nodal
local notation "NN" => p1finNN F hNN hNC hTT hTC hCC nodal

variable
  (hT : P1GBTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC nodal) (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC nodal))
    (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC nodal)))
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1gbFb F.D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 F.D (IN) (H322) hT
local notation "CV" => p1gbCover F.D (IN) (H322) hT
local notation "CR" => p1gb_crProps F.D (IN) (H322) hT (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

/-- The cross-ratios reached by the charts at `D₁₂₃` of a family `F : P1FinFam` over every node
value: `p1invK ∪ p1orieK` (`P1FinFam.tcovV`, `P1FinFam.tcovE`). -/
def p1inyFamK : Set ℂ :=
  p1invK F.D.CC ∪ p1orieK (p1oricNear F.D.CC ntNodeDiscs_centre3)

theorem p1iny_fam_tcov : P1InuTCov F.D (p1inyFamK F) :=
  p1iny_tcov_union F.tcovV F.tcovE

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam`, as `memoir_theorem_1_12_p1_main_inv` with the nodal input
`P1InxNodal` replaced by `P1InyNodal (p1inyFamK F)`: the continuity of `Θ_T` at the nodal
parameters `(q₀, 0, κ₀)` with `κ₀` in `p1invK ∪ p1orieK` is proved (`p1iny_inxNodal`, from the
coverings `P1FinFam.tcovV`, `P1FinFam.tcovE` and `p1fin_nf_trGP`).  The other inputs are those
of `memoir_theorem_1_12_p1_main_inv`. -/
theorem memoir_theorem_1_12_p1_main_inv2 (τD : P1DiscData)
    (hor : P1OriModel F.D (IN) (H322) (NN) hT k' δ')
    (hN : P1InyNodal F.D (IN) (H322) (NN) hT k' δ' (p1inyFamK F)) :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep F.D (IN) (H322) (NN) hT k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  obtain ⟨hnf, -⟩ := p1fin_nf_trGP F (IN) (H322) hT k' δ'
  exact memoir_theorem_1_12_p1_main_inv F hNN hNC hTT hTC hCC nodal hT k' δ' τD hor
    (p1iny_inxNodal F.D (IN) (H322) (NN) hT k' δ' (p1iny_fam_tcov F) hnf hN)

end Fam

end GWMemoir

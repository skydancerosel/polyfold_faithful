import GWMemoir.P1Inp33

/-!
# Continuity of the classes `Θ_C` over `a₂ = 0`, `a₁ ≠ 0` from the classes `Θ_N`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at a
ghost bubble and the corner charts), Proposition 3.12, Lemmas 3.14–3.17, and Theorem 1.12 (three
marked points, degree 1: compactness).

Let `z₀ = (q₀, a₁, 0)` be a parameter of a corner with anchors `(e_i, e_j)` and label `τ_m`,
`a₁ ≠ 0`.  Its configuration `b = (p1cptCP m)⁻¹ (p1cmCTrip i j z₀)` has exactly two equal
values, so it is read by a chart `N_s` with an anchor `e_{m'}` over `a = 0`
(`p1cm_exists_stratum`, `p1cpt_N_centre`): the inversion `p1cpt_N_invert` gives, for `z` near
`z₀`, a parameter `z_N(z)` of `N_s` with `p1cmNTrip m' (z_N(z)) = p1cptNP s (p(z))`, depending
continuously on `z` (`p1cpt_N_continuousOn_Q`, `p1cpt_N_continuousOn_A`), with `z_N(z₀)` over
`a = 0`.  For `a₁ ≠ 0` both `Θ_C(z)` and `Θ_N(z_N(z))` are classes of zeros with the marked
values `p(z)`, off the small diagonal, once such a zero exists (for `a₂ ≠ 0`, `p(z) ∈ Conf₃`;
for `a₂ = 0` this is `exN`); so they agree (**`p1inz_thC_eq_N`**), and `Θ_C` is continuous at
`z₀` once `Θ_N` is at `z_N(z₀)` (**`p1inz_contC_of_contN`**).

With `contN` (far from the diagonal `p1inx_contN_far`, near it an input) and `exN` (far from
the diagonal `p1inu_exN_far`, near it an input), the continuity of `Θ_C` is needed only over
`a₁ = 0`: at `a₂ = 0`, and at `a₂ ≠ 0` with `κ_m(c(a₂)) ∉ K` (`P1InzNodal K`,
**`p1inz_inyNodal`**), and Theorem 1.12 is restated with this input
(**`memoir_theorem_1_12_p1_main_inv3`**).

## Main results

* `p1inz_CP_mem`, `p1inz_CTrip_two`, `p1inz_cfg_not_conf`, `p1inz_cfg_not_diag`;
* **`p1inz_thC_eq_N`**: `Θ_C(z) = Θ_N(z_N)` for `a₁ ≠ 0` when the configurations agree;
* **`p1inz_contC_of_contN`**: the continuity of `Θ_C` over `a₂ = 0`, `a₁ ≠ 0`;
* `P1InzNodal K`, **`p1inz_inyNodal`**, `p1inz_nodal_of`;
* **`memoir_theorem_1_12_p1_main_inv3`**: Theorem 1.12 with the value `1` on every
  `F : P1FinFam` with the nodal input `P1InzNodal` for `K = p1invK ∪ p1orieK`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The corner configurations over `a₂ = 0` -/

/-- `p1cptCP m` keeps `Conf₃`. -/
lemma p1inz_CP_mem (m : Fin 3) {p : S2 × S2 × S2} (hp : p ∈ p1Conf3) : p1cptCP m p ∈ p1Conf3 := by
  obtain ⟨h1, h2, h3⟩ := hp
  fin_cases m
  · exact ⟨h2, h1, fun e => h3 e.symm⟩
  · exact ⟨fun e => h1 e.symm, h3, h2⟩
  · exact ⟨fun e => h2 e.symm, fun e => h3 e.symm, h1⟩

/-- Over `a₂ = 0` the last two values of the corner configuration agree. -/
lemma p1inz_CTrip_two (i j : Fin 3) (q : S2) (a₁ : ℂ) :
    (p1cmCTrip i j (q, a₁, 0)).2.1 = (p1cmCTrip i j (q, a₁, 0)).2.2 := by
  simp only [p1cmCTrip, nodeDef212_cc_zero, mul_zero]

/-- **Over `a₂ = 0` the corner configuration is not in `Conf₃`.** -/
lemma p1inz_cfg_not_conf (m i j : Fin 3) (q : S2) (a₁ : ℂ) :
    p1insCPinv m (p1cmCTrip i j (q, a₁, 0)) ∉ p1Conf3 := by
  intro h
  have h' := p1inz_CP_mem m h
  rw [p1ins_CP_inv] at h'
  exact h'.2.2 (p1inz_CTrip_two i j q a₁)

/-- **For `a₁ ≠ 0` the corner configuration is off the small diagonal.** -/
lemma p1inz_cfg_not_diag {m i j : Fin 3} {z : S2 × ℂ × ℂ} (hz : P1cmCDom i j z)
    (h1 : z.2.1 ≠ 0) : ¬ P1cmDiag (p1insCPinv m (p1cmCTrip i j z)) := by
  intro h
  apply p1ins_CTrip_not_diag hz h1
  rw [← p1ins_CP_inv m (p1cmCTrip i j z), p1cm_diag_eq h, p1cm_CP_diag]
  exact ⟨rfl, rfl⟩

/-! ## 2. `Θ_C` and `Θ_N` -/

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
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
local notation "ThC" => p1insThC D In h322 N hT k' δ'
local notation "ThN" => p1insThN D In h322 N hT k' δ'

/-- **`Θ_C = Θ_N` at parameters with the same configuration**: for `z` in the corner domain with
`a₁ ≠ 0` and a parameter `z_N` of `N_s` with `p1cmNTrip m' z_N = p1cptNP s (p(z))`,
`Θ_C(z) = Θ_N(z_N)`, given the zeros with the configurations off `Conf₃` and off the small
diagonal (`exN`). -/
theorem p1inz_thC_eq_N (hnf : P1InpNF D In h322 N hT k' δ')
    (hex : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → ∃ x ∈ ZS, EVc x = p)
    {m i j : Fin 3} {z : S2 × ℂ × ℂ} (hz : P1cmCDom i j z) (h1 : z.2.1 ≠ 0) {s m' : Fin 3}
    {zN : S2 × S2 × ℂ} (hN : p1cmNTrip m' zN = p1cptNP s (p1insCPinv m (p1cmCTrip i j z))) :
    ThC m i j z = ThN s m' zN := by
  set p := p1insCPinv m (p1cmCTrip i j z) with hp
  have hnd : ¬ P1cmDiag p := p1inz_cfg_not_diag hz h1
  have hexp : ∃ x ∈ ZS, EVc x = p := by
    by_cases hP : p ∈ p1Conf3
    · obtain ⟨y, hy, -, hev⟩ := p1inpThetaS_sol D In h322 N hT k' δ' p hP
      exact ⟨y, hy, hev⟩
    · exact hex p hP hnd
  obtain ⟨x, hx, hev⟩ := hexp
  obtain ⟨xC, hxC, hπC, hevC, -⟩ := p1ins_thC_spec (D := D) (In := In) (h322 := h322) (N := N)
    (hT := hT) (k' := k') (δ' := δ') (m := m) (i := i) (j := j) (z := z)
    ⟨x, hx, by rw [hev, hp, p1ins_CP_inv], fun h => absurd h h1⟩
  obtain ⟨xN, hxN, hπN, hevN⟩ := p1ins_thN_spec (D := D) (In := In) (h322 := h322) (N := N)
    (hT := hT) (k' := k') (δ' := δ') (s := s) (m := m') (z := zN) ⟨x, hx, by rw [hev, hN]⟩
  rw [← hπC, ← hπN]
  have eC : EVc xC = p :=
    p1cm_CP_injective m (hevC.trans (p1ins_CP_inv m (p1cmCTrip i j z)).symm)
  have eN : EVc xN = p := p1cm_NP_injective s (hevN.trans hN)
  exact p1ins_uniq D In h322 N hT k' δ' hnf xC hxC xN hxN (eC.trans eN.symm)
    (by rw [eC]; exact hnd)

/-- **`Θ_C` is continuous over `a₂ = 0`, `a₁ ≠ 0` where `Θ_N` is over `a = 0`**: for
`z₀ = (q₀, a₁, 0)` in the corner domain with `a₁ ≠ 0`, given the zeros with the configurations
off `Conf₃` and off the small diagonal and the continuity of every `Θ_N` within its domain at its
parameters over `a = 0`, `Θ_C` is continuous within its domain at `z₀`. -/
theorem p1inz_contC_of_contN (hnf : P1InpNF D In h322 N hT k' δ')
    (hex : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → ∃ x ∈ ZS, EVc x = p)
    (hcN : ∀ (s m' : Fin 3) (zN : S2 × S2 × ℂ), P1cmNDom m' zN → zN.2.2 = 0 →
      ContinuousWithinAt (ThN s m') {z | P1cmNDom m' z} zN)
    {m i j : Fin 3} {z₀ : S2 × ℂ × ℂ} (hz : P1cmCDom i j z₀) (h1 : z₀.2.1 ≠ 0)
    (h2 : z₀.2.2 = 0) : ContinuousWithinAt (ThC m i j) {z | P1cmCDom i j z} z₀ := by
  obtain ⟨q₀, a₁, a₂⟩ := z₀
  change a₂ = 0 at h2
  subst h2
  set P : S2 × ℂ × ℂ → S2 × S2 × S2 := fun z => p1insCPinv m (p1cmCTrip i j z) with hPd
  set b := P (q₀, a₁, 0) with hb
  have hb1 : b ∉ p1Conf3 := p1inz_cfg_not_conf m i j q₀ a₁
  have hb2 : ¬ P1cmDiag b := p1inz_cfg_not_diag hz h1
  obtain ⟨s, hq, hk⟩ := p1cm_exists_stratum hb1 hb2
  obtain ⟨m', hm1, hm2⟩ := p1cpt_anchor_exists (p1cptNP s b).1 (p1cptNP s b).2.1
  have hC : ((p1cptNP s b).1, pt m', (p1cptNP s b).2.1) ∈ p1Conf3 := ⟨Ne.symm hm1, hk, hm2⟩
  have hbe : p1cptNP s b = ((p1cptNP s b).1, (p1cptNP s b).2.1, (p1cptNP s b).2.1) :=
    Prod.ext rfl (Prod.ext rfl hq)
  obtain ⟨hG, hA0⟩ := p1cpt_N_centre hC
  rw [← hbe] at hG hA0
  -- the parameter of `N_s`
  set G : S2 × S2 × S2 → S2 × S2 × ℂ := fun p =>
    ((p1cptNP s p).1, p1cptNQ (pt m') (p1cptNP s p), p1cptNA (pt m') (p1cptNP s p)) with hGd
  have hPc : ContinuousAt P (q₀, a₁, 0) :=
    (p1ins_continuous_CPinv m).continuousAt.comp (p1ins_continuousAt_CTrip hz.1)
  have hO : IsOpen {p : S2 × S2 × S2 | P1cptNGood (pt m') (p1cptNP s p)} :=
    (p1cpt_N_isOpen (pt m')).preimage (p1cm_continuous_NP s)
  have hGc : ContinuousAt G b := by
    have hNP := (p1cm_continuous_NP s).continuousAt (x := b)
    have hQ : ContinuousAt (p1cptNQ (pt m')) (p1cptNP s b) :=
      (p1cpt_N_continuousOn_Q (pt m')).continuousAt ((p1cpt_N_isOpen (pt m')).mem_nhds hG)
    have hA : ContinuousAt (p1cptNA (pt m')) (p1cptNP s b) :=
      (p1cpt_N_continuousOn_A (pt m')).continuousAt ((p1cpt_N_isOpen (pt m')).mem_nhds hG)
    exact (continuous_fst.continuousAt.comp hNP).prodMk ((hQ.comp hNP).prodMk (hA.comp hNP))
  have hFc : ContinuousAt (fun z => G (P z)) (q₀, a₁, 0) :=
    ContinuousAt.comp (g := G) (f := P) hGc hPc
  have hgood : ∀ᶠ z in 𝓝 (q₀, a₁, (0 : ℂ)), P1cptNGood (pt m') (p1cptNP s (P z)) :=
    hPc.eventually (hO.mem_nhds hG)
  have h1ev : ∀ᶠ z in 𝓝 (q₀, a₁, (0 : ℂ)), z.2.1 ≠ 0 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually_ne h1
  have hev : ∀ᶠ z in 𝓝 (q₀, a₁, (0 : ℂ)), P1cmNDom m' (G (P z)) ∧
      (P1cmCDom i j z → ThC m i j z = ThN s m' (G (P z))) := by
    filter_upwards [hgood, h1ev] with z hzg hz1
    obtain ⟨hND, hNT⟩ := p1cm_N_cfg m' hzg
    exact ⟨hND, fun hzD => p1inz_thC_eq_N D In h322 N hT k' δ' hnf hex hzD hz1 hNT⟩
  have hND0 : P1cmNDom m' (G b) := (hev.self_of_nhds).1
  have hcN0 := hcN s m' (G b) hND0 hA0
  have htF : Tendsto (fun z => G (P z)) (𝓝[{z | P1cmCDom i j z}] (q₀, a₁, 0))
      (𝓝[{z | P1cmNDom m' z}] (G b)) :=
    tendsto_nhdsWithin_iff.2 ⟨hFc.tendsto.mono_left nhdsWithin_le_nhds,
      nhdsWithin_le_nhds (hev.mono fun z hz => hz.1)⟩
  have hcomp : ContinuousWithinAt (fun z => ThN s m' (G (P z))) {z | P1cmCDom i j z}
      (q₀, a₁, 0) := hcN0.tendsto.comp htF
  exact hcomp.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 (hev.mono fun z hz => hz.2))
    ((hev.self_of_nhds).2 hz)

/-- **The nodal input with `contC` over `a₁ = 0` only**: `P1InyNodal K` with the continuity of
`Θ_C` asked only at the parameters with `a₁ = 0` and either `a₂ = 0` or `κ_m(c(a₂)) ∉ K`. -/
structure P1InzNodal (K : Set ℂ) : Prop where
  exN : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → p1inuSpr p < 4 * D.εN →
    ∃ x ∈ ZS, EVc x = p
  contN : ∀ (s m : Fin 3) (z : S2 × S2 × ℂ), P1cmNDom m z → z.2.2 = 0 →
    dist z.1 z.2.1 < 4 * D.εN → ContinuousWithinAt (ThN s m) {z | P1cmNDom m z} z
  contT : ∀ (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ), P1cmTDom i j l z → z.2.1 = 0 →
    z.2.2 ∉ K → ContinuousWithinAt (p1insThT D In h322 N hT k' δ' i j l) {z | P1cmTDom i j l z} z
  contC : ∀ (m i j : Fin 3) (z : S2 × ℂ × ℂ), P1cmCDom i j z → z.2.1 = 0 →
    (z.2.2 = 0 ∨ p1clsKap m z.2.2 ∉ K) → ContinuousWithinAt (ThC m i j) {z | P1cmCDom i j z} z

/-- **`P1InyNodal K` from `P1InzNodal K`** under `P1InuFar`, `P1InuTCov D K` and `P1InpNF`: the
continuity of `Θ_C` over `a₂ = 0`, `a₁ ≠ 0` is `p1inz_contC_of_contN` (with `contN` and `exN`
far from the diagonal from `p1inx_contN_far` and `p1inu_exN_far`), and over `a₁ = 0`, `a₂ ≠ 0`,
`κ_m(c(a₂)) ∈ K` it is `p1inz_contC_K`. -/
theorem p1inz_inyNodal (NF : P1GBNFit D) (hF : P1InuFar D NF) {K : Set ℂ} (hK : P1InuTCov D K)
    (hnf : P1InpNF D In h322 N hT k' δ') (H : P1InzNodal D In h322 N hT k' δ' K) :
    P1InyNodal D In h322 N hT k' δ' K where
  exN := H.exN
  contN := H.contN
  contT := H.contT
  contC m i j z hz h := by
    have hex : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → ∃ x ∈ ZS, EVc x = p := by
      intro p h1 h2
      by_cases hd : 4 * D.εN ≤ p1inuSpr p
      · exact p1inu_exN_far D In h322 N hT k' δ' NF hF h1 h2 hd
      · exact H.exN p h1 h2 (not_le.1 hd)
    have hcN : ∀ (s m' : Fin 3) (zN : S2 × S2 × ℂ), P1cmNDom m' zN → zN.2.2 = 0 →
        ContinuousWithinAt (ThN s m') {z | P1cmNDom m' z} zN := by
      intro s m' zN hzN ha
      by_cases hd : 4 * D.εN ≤ dist zN.1 zN.2.1
      · exact p1inx_contN_far D In h322 N hT k' δ' NF hnf hF s m' hzN ha hd
      · exact H.contN s m' zN hzN ha (not_le.1 hd)
    by_cases h1 : z.2.1 = 0
    · by_cases h2 : z.2.2 = 0
      · exact H.contC m i j z hz h1 (Or.inl h2)
      by_cases hk : p1clsKap m z.2.2 ∈ K
      · exact p1inz_contC_K D In h322 N hT k' δ' hnf hK hz h1 h2 hk
      · exact H.contC m i j z hz h1 (Or.inr hk)
    · exact p1inz_contC_of_contN D In h322 N hT k' δ' hnf hex hcN hz h1 (h.resolve_left h1)

/-- **`P1InzNodal K` asks no more than `P1InyNodal K`.** -/
theorem p1inz_nodal_of {K : Set ℂ} (H : P1InyNodal D In h322 N hT k' δ' K) :
    P1InzNodal D In h322 N hT k' δ' K where
  exN := H.exN
  contN := H.contN
  contT := H.contT
  contC m i j z hz h1 _ := H.contC m i j z hz (Or.inl h1)

end Cont

/-! ## 3. Theorem 1.12 on the family -/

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

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam`, as `memoir_theorem_1_12_p1_main_inv2` with the nodal input
`P1InyNodal` replaced by `P1InzNodal (p1inyFamK F)`: the continuity of `Θ_C` over `a₂ = 0`,
`a₁ ≠ 0` and over `a₁ = 0`, `a₂ ≠ 0` with `κ_m(c(a₂)) ∈ p1invK ∪ p1orieK` is proved
(`p1inz_inyNodal`, from `P1FinFam.far`, the coverings `P1FinFam.tcovV`, `P1FinFam.tcovE` and
`p1fin_nf_trGP`).  The other inputs are those of `memoir_theorem_1_12_p1_main_inv2`. -/
theorem memoir_theorem_1_12_p1_main_inv3 (τD : P1DiscData)
    (hor : P1OriModel F.D (IN) (H322) (NN) hT k' δ')
    (hN : P1InzNodal F.D (IN) (H322) (NN) hT k' δ' (p1inyFamK F)) :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep F.D (IN) (H322) (NN) hT k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  obtain ⟨hnf, -⟩ := p1fin_nf_trGP F (IN) (H322) hT k' δ'
  exact memoir_theorem_1_12_p1_main_inv2 F hNN hNC hTT hTC hCC nodal hT k' δ' τD hor
    (p1inz_inyNodal F.D (IN) (H322) (NN) hT k' δ' F.NF F.far (p1iny_fam_tcov F) hnf hN)

end Fam

end GWMemoir

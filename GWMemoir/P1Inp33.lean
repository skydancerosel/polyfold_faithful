import GWMemoir.P1Inp32

/-!
# Continuity of the classes `Θ_C` over `a₁ = 0` from the classes `Θ_T`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at `D₁₂₃`
and the corner charts), Proposition 3.12, Lemmas 3.14–3.17, and Theorem 1.12 (three marked
points, degree 1: compactness).

Let `z₀ = (q₀, 0, a₂)` be a parameter of a corner with anchors `(e_i, e_j)` and label `τ_m`,
`a₂ ≠ 0`, and let `κ₀ = κ_m(c(a₂))` lie in `Λ_λ`.  Near `z₀` the parameter at `D₁₂₃`
(`GWMemoir.p1inzPar`, `GWMemoir.P1Inp32`) gives `Θ_C(z) = Θ_T(p1inzPar z)`:

* for `a₁ = 0` both classes are classes of zeros in the normal forms over the small diagonal,
  which correspond to each other: a corner normal form of type `01` is a normal form at `D₁₂₃`
  with `κ = κ_m(c(a₂))` (`p1cls_C01_T`) and conversely (**`p1inz_T_C01`**); when there is no
  such zero, both classes are `Θ_sm(q, q, q)` (**`p1inz_thC_zero`**);
* for `a₁ ≠ 0` both are `Θ_sm` of the same configuration of `Conf₃` (`p1inz_cfg`).

So `Θ_C` is continuous within its domain at `z₀` once `Θ_T` is at `(q₀, 0, κ₀)`
(**`p1inz_contC_of_contT`**).  For `κ₀` in the set `K` of cross-ratios reached by the charts at
`D₁₂₃` (`P1InuTCov D K`) this is `p1iny_contT` (**`p1inz_contC_K`**).

## Main results

* **`p1inz_T_C01`**: a normal form at `D₁₂₃` with `κ = κ_m(c(a₂))` is a corner normal form of
  type `01`;
* **`p1inz_thC_zero`**: `Θ_C(q, 0, a₂) = Θ_T(q, 0, κ_m(c(a₂)))` for `a₂ ≠ 0`;
* **`p1inz_thC_eq`**: `Θ_C = Θ_T ∘ p1inzPar` near `(q₀, 0, a₂)` on the corner domain;
* **`p1inz_contC_of_contT`**, **`p1inz_contC_K`**: the continuity of `Θ_C` over `a₁ = 0`,
  `a₂ ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Normal forms at `D₁₂₃` are corner normal forms of type `01` -/

section NF

variable {k : ℕ} {δ : ℝ}

/-- A normal form at `D₁₂₃` composed with the inverse of an isomorphism of a corner domain of
type `01` onto a domain at `D₁₂₃` which is the identity on the main sphere and keeps the ghost. -/
lemma p1inz_T_C01_of {α : StableMap omS2 3 k δ} {m : Fin 3} {a₂ : ℂ} {h0 : a₂ ≠ 0}
    {ha : ‖a₂‖ < 1 / 2} {c : p1Conf3} {l κ : ℂ} {hl : P1TripLam l κ}
    (g : (p1CDom01F (p1cdTau m) a₂ h0 ha).Iso (p1TripDom0F l κ hl))
    (gl : ∀ x, g.φ (Sum.inl x) = Sum.inl x) (gr : ∀ x, ∃ y, g.φ (Sum.inr x) = Sum.inr y)
    (hα : P1ClsTNF α l κ hl c) : P1ClsC01NF α m a₂ h0 ha c := by
  obtain ⟨f, hf⟩ := hα
  refine ⟨f.trans g.symm, fun x => ?_⟩
  rw [NodalSurface.Iso.trans_apply, ← hf]
  generalize f.φ x = w
  rcases w with u | u
  · have e : g.symm.φ (Sum.inl u) = Sum.inl u := by
      conv_lhs => rw [← gl u]
      exact NodalSurface.Iso.symm_apply_apply g _
    rw [e]
  · rcases hw : g.symm.φ (Sum.inr u) with v | v
    · exfalso
      have e := NodalSurface.Iso.apply_symm_apply g (Sum.inr u)
      rw [hw, gl] at e
      exact Sum.inl_ne_inr e
    · rw [p1NCentreU_inr, p1NCentreU_inr]

/-- **A normal form at `D₁₂₃` with `κ = κ_m(c(a₂))` is a corner normal form of type `01`**
(the converse of `p1cls_C01_T`). -/
theorem p1inz_T_C01 {α : StableMap omS2 3 k δ} {m : Fin 3} {a₂ : ℂ} {h0 : a₂ ≠ 0}
    {ha : ‖a₂‖ < 1 / 2} {c : p1Conf3} {l : ℂ} (hl : P1TripLam l (p1clsKap m a₂))
    (hα : P1ClsTNF α l (p1clsKap m a₂) hl c) : P1ClsC01NF α m a₂ h0 ha c := by
  fin_cases m
  · exact p1inz_T_C01_of (p1cmIso01F_τ0 h0 ha hl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) hα
  · exact p1inz_T_C01_of (p1cmIso01F h0 ha hl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) hα
  · exact p1inz_T_C01_of (p1cmIso01F_τ2 h0 ha hl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) hα

end NF

/-! ## 2. `Θ_C` and `Θ_T` -/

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
local notation "ThC" => p1insThC D In h322 N hT k' δ'
local notation "ThT" => p1insThT D In h322 N hT k' δ'

/-- `p1cptCP m` takes the value `(q, q, q)` exactly at `(q, q, q)`. -/
lemma p1inz_CP_diag_iff (m : Fin 3) (p : S2 × S2 × S2) (q : S2) :
    p1cptCP m p = (q, q, q) ↔ p = (q, q, q) := by
  constructor
  · intro h
    exact p1cm_CP_injective m (h.trans (p1cm_CP_diag m q).symm)
  · rintro rfl
    exact p1cm_CP_diag m q

/-- **`Θ_C` over `a₁ = 0` is `Θ_T` at `κ_m(c(a₂))`**: for `z = (q, 0, a₂)` with
`(e_i, e_j, q) ∈ Conf₃`, `0 < |a₂| < 1/2` and `κ_m(c(a₂)) ∈ Λ_λ`,
`Θ_C(z) = Θ_T(q, 0, κ_m(c(a₂)))`. -/
theorem p1inz_thC_zero {m i j : Fin 3} {z : S2 × ℂ × ℂ} (hQ : (pt i, pt j, z.1) ∈ p1Conf3)
    (h1 : z.2.1 = 0) (h0 : z.2.2 ≠ 0) (ha : ‖z.2.2‖ < 1 / 2) {l : ℂ}
    (hl : P1TripLam l (p1clsKap m z.2.2)) :
    ThC m i j z = ThT i j l (z.1, 0, p1clsKap m z.2.2) := by
  classical
  obtain ⟨q, a₁, a₂⟩ := z
  change a₁ = 0 at h1
  subst h1
  change a₂ ≠ 0 at h0
  change ‖a₂‖ < 1 / 2 at ha
  change (pt i, pt j, q) ∈ p1Conf3 at hQ
  change P1TripLam l (p1clsKap m a₂) at hl
  set κ := p1clsKap m a₂ with hκd
  have hCT : p1cmCTrip i j (q, 0, a₂) = (q, q, q) := p1cm_CTrip_zero i j hQ a₂
  have hTT : p1cmTCfg i j l (q, 0, κ) = (q, q, q) := p1cm_TCfg_zero i j l hQ κ
  by_cases hTif : ∃ x ∈ ZS, EVc x = p1cmTCfg i j l (q, 0, κ) ∧ ((q, (0 : ℂ), κ).2.1 = 0 →
      ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧ ∃ (hκ : P1TripLam l (q, (0 : ℂ), κ).2.2)
        (b : p1Conf3), p1Pt b 2 = (q, (0 : ℂ), κ).1 ∧ P1ClsTNF (LB y) l κ hκ b)
  · have hCif : ∃ x ∈ ZS, p1cptCP m (EVc x) = p1cmCTrip i j (q, 0, a₂) ∧
        ((q, (0 : ℂ), a₂).2.1 = 0 → ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
          ∃ b : p1Conf3, p1Pt b 2 = (q, (0 : ℂ), a₂).1 ∧
            P1ClsC0NF (LB y) m (q, (0 : ℂ), a₂).2.2 b) := by
      obtain ⟨x, hx, hev, hnf⟩ := hTif
      obtain ⟨y, hy, hκ, b, hb, hTNF⟩ := hnf rfl
      refine ⟨x, hx, ?_, fun _ => ⟨y, hy, b, hb, Or.inr ⟨h0, ha, p1inz_T_C01 hκ hTNF⟩⟩⟩
      rw [hCT, p1inz_CP_diag_iff, hev, hTT]
    obtain ⟨xC, -, hπC, -, hnfC⟩ := p1ins_thC_spec (D := D) (In := In) (h322 := h322) (N := N)
      (hT := hT) (k' := k') (δ' := δ') hCif
    obtain ⟨xT, -, hπT, -, hnfT⟩ := p1ins_thT_spec (D := D) (In := In) (h322 := h322) (N := N)
      (hT := hT) (k' := k') (δ' := δ') hTif
    rw [← hπC, ← hπT]
    obtain ⟨yC, hyC, bC, hbC, hC0⟩ := hnfC rfl
    obtain ⟨yT, hyT, hκT, bT, hbT, hTNF⟩ := hnfT rfl
    rw [← hyC, ← hyT]
    rcases hC0 with ⟨e, -⟩ | ⟨h0', ha', h01⟩
    · exact absurd e h0
    · exact p1cls_pi_eq_of_iso (p1inp_labelReflIso D)
        (p1cls_iso_T (p1cls_C01_T hκT h01) hTNF (hbC.trans hbT.symm))
  · have hCif : ¬ ∃ x ∈ ZS, p1cptCP m (EVc x) = p1cmCTrip i j (q, 0, a₂) ∧
        ((q, (0 : ℂ), a₂).2.1 = 0 → ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
          ∃ b : p1Conf3, p1Pt b 2 = (q, (0 : ℂ), a₂).1 ∧
            P1ClsC0NF (LB y) m (q, (0 : ℂ), a₂).2.2 b) := by
      rintro ⟨x, hx, hev, hnf⟩
      apply hTif
      obtain ⟨y, hy, b, hb, hC0⟩ := hnf rfl
      refine ⟨x, hx, ?_, fun _ => ⟨y, hy, hl, b, hb, ?_⟩⟩
      · rw [hCT, p1inz_CP_diag_iff] at hev
        rw [hev, hTT]
      · rcases hC0 with ⟨e, -⟩ | ⟨h0', ha', h01⟩
        · exact absurd e h0
        · exact p1cls_C01_T hl h01
    unfold p1insThC p1insThT
    rw [dif_neg hCif, dif_neg hTif, hCT, hTT]

/-- **Near `(q₀, 0, a₂)`, `Θ_C = Θ_T ∘ p1inzPar` on the corner domain**, for
`(e_i, e_j, q₀) ∈ Conf₃`, `0 < |a₂| < 1/2` and `κ_m(c(a₂)) ∈ Λ_λ`. -/
theorem p1inz_thC_eq (hnf : P1InpNF D In h322 N hT k' δ') {m i j : Fin 3} {q₀ : S2}
    (hQ : (pt i, pt j, q₀) ∈ p1Conf3) {a₂ : ℂ} (h0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) {l : ℂ}
    (hl : P1TripLam l (p1clsKap m a₂)) :
    ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), a₂), P1cmTDom i j l (p1inzPar m i j l z) ∧
      (P1cmCDom i j z → ThC m i j z = ThT i j l (p1inzPar m i j l z)) := by
  have h2ev : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), a₂), z.2.2 ≠ 0 :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually_ne h0
  filter_upwards [p1inz_eventually_TDom (m := m) hQ h0 ha hl, h2ev] with z ⟨hTD, hU⟩ hz2
  refine ⟨hTD, fun hzD => ?_⟩
  by_cases hz1 : z.2.1 = 0
  · obtain ⟨q, a₁, a₂'⟩ := z
    change a₁ = 0 at hz1
    subst hz1
    have hP : p1inzPar m i j l (q, 0, a₂') = (q, 0, p1clsKap m a₂') := by
      rw [p1inz_par_zero hzD.1, p1inz_kr_eq m hz2]
    rw [hP] at hTD ⊢
    exact p1inz_thC_zero D In h322 N hT k' δ' hzD.1 rfl hz2 hzD.2.2 hTD.2.2
  · obtain ⟨hA0, hcfg⟩ := p1inz_cfg hzD hz1 hz2 (p1tco_lam_ne_zero hl) hU
    rw [p1ins_thC_eq_sm D In h322 N hT k' δ' hnf hzD hz1 hz2,
      p1ins_thT_eq_sm D In h322 N hT k' δ' hnf hTD hA0, hcfg]

/-- **`Θ_C` is continuous over `a₁ = 0` where `Θ_T` is**: for `z₀ = (q₀, 0, a₂)` in the corner
domain with `a₂ ≠ 0` and `κ_m(c(a₂)) ∈ Λ_λ`, if `Θ_T` is continuous within its domain at
`(q₀, 0, κ_m(c(a₂)))`, then `Θ_C` is continuous within its domain at `z₀`. -/
theorem p1inz_contC_of_contT (hnf : P1InpNF D In h322 N hT k' δ') {m i j : Fin 3}
    {z₀ : S2 × ℂ × ℂ} (hz : P1cmCDom i j z₀) (h1 : z₀.2.1 = 0) (h0 : z₀.2.2 ≠ 0) {l : ℂ}
    (hl : P1TripLam l (p1clsKap m z₀.2.2))
    (hcT : ContinuousWithinAt (ThT i j l) {z | P1cmTDom i j l z}
      (z₀.1, 0, p1clsKap m z₀.2.2)) :
    ContinuousWithinAt (ThC m i j) {z | P1cmCDom i j z} z₀ := by
  obtain ⟨q₀, a₁, a₂⟩ := z₀
  change a₁ = 0 at h1
  subst h1
  change a₂ ≠ 0 at h0
  change P1TripLam l (p1clsKap m a₂) at hl
  have hQ : (pt i, pt j, q₀) ∈ p1Conf3 := hz.1
  have ha : ‖a₂‖ < 1 / 2 := hz.2.2
  set F := p1inzPar m i j l with hFd
  have hFc : ContinuousAt F (q₀, 0, a₂) := continuousAt_p1inzPar hQ h0 ha
  have hF0 : F (q₀, 0, a₂) = (q₀, 0, p1clsKap m a₂) := by
    rw [hFd, p1inz_par_zero hQ, p1inz_kr_eq m h0]
  have hev := p1inz_thC_eq D In h322 N hT k' δ' hnf (m := m) hQ h0 ha hl
  have htF : Tendsto F (𝓝[{z | P1cmCDom i j z}] (q₀, 0, a₂))
      (𝓝[{z | P1cmTDom i j l z}] (q₀, 0, p1clsKap m a₂)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hF0]; exact hFc.tendsto.mono_left nhdsWithin_le_nhds
    · exact nhdsWithin_le_nhds (hev.mono fun z hz => hz.1)
  have hcomp : ContinuousWithinAt (fun z => ThT i j l (F z)) {z | P1cmCDom i j z}
      (q₀, 0, a₂) := by
    show Tendsto _ _ (𝓝 (ThT i j l (F (q₀, 0, a₂))))
    rw [hF0]
    exact hcT.tendsto.comp htF
  refine hcomp.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 (hev.mono fun z hz => hz.2))
    ((hev.self_of_nhds).2 hz)

/-- **`Θ_C` is continuous over `a₁ = 0` at the cross-ratios reached at `D₁₂₃`**: for
`z₀ = (q₀, 0, a₂)` in the corner domain with `a₂ ≠ 0` and `κ_m(c(a₂)) ∈ K`, `P1InuTCov D K`. -/
theorem p1inz_contC_K (hnf : P1InpNF D In h322 N hT k' δ') {K : Set ℂ} (hK : P1InuTCov D K)
    {m i j : Fin 3} {z₀ : S2 × ℂ × ℂ} (hz : P1cmCDom i j z₀) (h1 : z₀.2.1 = 0)
    (h0 : z₀.2.2 ≠ 0) (hk : p1clsKap m z₀.2.2 ∈ K) :
    ContinuousWithinAt (ThC m i j) {z | P1cmCDom i j z} z₀ := by
  obtain ⟨l, hl⟩ := p1cls_kap_lam m h0 hz.2.2
  obtain ⟨jT, hκ, hq⟩ := hK z₀.1 _ hk
  have hTD : P1cmTDom i j l (z₀.1, 0, p1clsKap m z₀.2.2) :=
    ⟨hz.1, by rw [norm_zero]; norm_num, hl⟩
  exact p1inz_contC_of_contT D In h322 N hT k' δ' hnf hz h1 h0 hl
    (p1iny_contT D In h322 N hT k' δ' hnf i j l jT hTD rfl hκ hq)

end Cont

end GWMemoir

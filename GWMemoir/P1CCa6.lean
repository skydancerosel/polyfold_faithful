import GWMemoir.P1CSmInv6
import GWMemoir.P1NN95

/-!
# The corner charts near two nodes: the sections at the first node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and
Lemmas 3.14–3.17 (the transitions between charts of the same type), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`, near a stable map on the chain `A – B – C`.

The equations of Theorem 2.57 are solved at the two nodes separately, on `twoSpheres`.  This file
moves a section of the chain to `twoSpheres` at the first node, without a cut-off on `A`:

* `p1ccZA η = (η_A, θ · η_B)`, `θ = cut(-9/10, -1/2)`, a section along `u₀ = (id, e₂)`;
* **`p1ccTrA`**, **`p1ccTrA_isRep`**: the block transfer from `C.ntAtlas` to `p1NAtlas (p1csA1 C)`
  which maps the representatives of `η` to those of `p1ccZA η`;
* `p1ccCod`: an sc-operator with values in an sc-subspace.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The section -/

section ZA

/-- **The section of the first node, without a cut-off on `A`**: `(η_A, θ · η_B)`. -/
def p1ccZA (η : Section E2 chain3.X) : Section E2 twoSpheres :=
  Sum.elim (fun y => η (NTSph.comp chain3.k 0 y))
    (fun y => p1csTh1 y • η (NTSph.comp chain3.k 1 y))

variable (η : Section E2 chain3.X)

lemma p1ccZA_inl (y : S2) : p1ccZA η (Sum.inl y) = η (NTSph.comp chain3.k 0 y) := rfl

lemma p1ccZA_inr (y : S2) :
    p1ccZA η (Sum.inr y) = p1csTh1 y • η (NTSph.comp chain3.k 1 y) := rfl

lemma p1ccZA_inr_pt2 : p1ccZA η (Sum.inr (pt 2)) = η (NTSph.comp chain3.k 1 (pt 2)) := by
  rw [p1ccZA_inr, p1csTh1_one (by rw [p1nsHt_pt2]; norm_num), one_smul]

variable {η}

/-- `p1ccZA η` is continuous along `u₀`. -/
theorem p1ccZA_cont (hc : IsContSection ntCentre3.fold η) : IsContSection p1NFold (p1ccZA η) := by
  intro p
  rcases p with y₀ | y₀
  · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    have h := (hc (NTSph.comp chain3.k 0 y₀)).comp (f := NTSph.comp chain3.k 0)
      (NTSph.isOpenEmbedding_comp chain3.k 0).continuous.continuousAt
    simp only [Function.comp_def, p1cs_fold_A] at h
    exact h
  · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
    have h : Continuous fun y => p1csTh1 y • η (NTSph.comp chain3.k 1 y) :=
      (contMDiff_p1nsCut (-9 / 10) (-1 / 2)).continuous.smul
        (p1cs_continuous_ghost hc (v := 1) (by decide))
    refine h.continuousAt.congr (Eventually.of_forall fun y => ?_)
    change _ = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (_ • _)
    rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- `p1ccZA η` has matching values. -/
theorem p1ccZA_matching (hm : IsMatchingSection chain3.X η) :
    IsMatchingSection twoSpheres (p1ccZA η) := by
  have e2 := hm _ _ p1cs_mem_nodes₁
  intro x y hxy
  have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [p1ccZA_inl, p1ccZA_inr_pt2]; exact e2
  · rw [p1ccZA_inl, p1ccZA_inr_pt2]; exact e2.symm

end ZA

/-! ## 2. The block transfer -/

section Tr

variable (C : NTChart chain3 ntCentre3)

/-- The coefficient of the transfer on a disc centred at `v(z)`: `χ δ_{kl}` on `A`,
`χ θ δ_{kl}` on `B`. -/
def p1ccAc (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) : ℝ :=
  if v = 0 then chiP p * (if k = l then 1 else 0)
  else if v = 1 then chiP p * p1csTh1 (p1nsDp z ε p) * (if k = l then 1 else 0) else 0

lemma contDiff_p1ccAc (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1ccAc v z ε k l) := by
  unfold p1ccAc
  split_ifs
  · exact contDiff_chiP.mul contDiff_const
  · exact contDiff_chiP.mul contDiff_const
  · exact (contDiff_chiP.mul (contMDiff_iff_contDiff.1
      ((contMDiff_p1nsCut _ _).comp (contMDiff_p1nsDp z ε)))).mul contDiff_const
  · exact (contDiff_chiP.mul (contMDiff_iff_contDiff.1
      ((contMDiff_p1nsCut _ _).comp (contMDiff_p1nsDp z ε)))).mul contDiff_const
  · exact contDiff_const

lemma tsupport_p1ccAc (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) : tsupport (p1ccAc v z ε k l) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1ccAc
  split_ifs <;> simp [h0]

/-- **The coefficients of the transfer**: the disc `i + 1` of `p1csA1` reads the disc `i` of
`C.A`. -/
def p1ccAa (o : SIx (p1ciA1 C)) (t : SIx C.ntAtlas) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val + 1 then
    p1ccAc (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
      (C.A.ε t.1) o.2 t.2 p
  else 0

lemma contDiff_p1ccAa (o : SIx (p1ciA1 C)) (t : SIx C.ntAtlas) : ContDiff ℝ ∞ (p1ccAa C o t) := by
  unfold p1ccAa
  split_ifs
  · exact contDiff_p1ccAc _ _ _ _ _
  · exact contDiff_const

lemma tsupport_p1ccAa (o : SIx (p1ciA1 C)) (t : SIx C.ntAtlas) :
    tsupport (p1ccAa C o t) ⊆ (idCC : ChartChange).K := by
  unfold p1ccAa
  split_ifs
  · exact tsupport_p1ccAc _ _ _ _ _
  · refine (closure_mono (fun x hx => absurd rfl hx) : tsupport _ ⊆ closure ∅).trans ?_
    rw [closure_empty]; exact empty_subset _

/-- The necks of `C.A` read by `p1csA1`: those at `A(e₂)` and `B(e₂)`. -/
def p1ccPiA : Fin (p1ciA1 C).nn → Fin C.ntAtlas.nn := ![p1csJA C, p1csJB C]

/-- **The transfer at the first node into `p1NAtlas (p1csA1 C)`.** -/
def p1ccTrA : ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks (p1ciA1 C) C.δ C.h0 C.hmono) :=
  p1csTr C.ntAtlas (p1ciA1 C) C.δ C.h0 C.hmono (fun _ => idCC) (p1ccAa C) (contDiff_p1ccAa C)
    (tsupport_p1ccAa C) (p1ccPiA C)

variable {C}

/-- The disc identities of the transfer. -/
theorem p1ccTrA_disc (η : Section E2 chain3.X) (o : SIx (p1ciA1 C)) (p : ℝ × ℝ) :
    discRep (p1ciA1 C) o.1 o.2 (p1ccZA η) p =
      ∑ t : SIx C.ntAtlas,
        p1ccAa C o t p * discRep C.ntAtlas t.1 t.2 η ((idCC : ChartChange).ψ p) := by
  change _ = ∑ t : SIx C.ntAtlas, p1ccAa C o t p * discRep C.ntAtlas t.1 t.2 η p
  obtain ⟨i, k⟩ := o
  change Fin (C.A.nd + 1) at i
  have e : ∀ t : SIx C.ntAtlas, p1ccAa C (i, k) t p * discRep C.ntAtlas t.1 t.2 η p =
      if i.val = t.1.val + 1 then
        p1ccAc (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
          (C.A.ε t.1) k t.2 p * discRep C.ntAtlas t.1 t.2 η p else 0 := fun t => by
    unfold p1ccAa; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t]
  -- the disc at `-e₂` of the second sphere
  have hex : ∀ j : Fin (p1csA1 C).nd, (p1csA1 C).center j = Sum.inr (-pt 2) →
      (p1csA1 C).ε j = 1 / 4 → discRep (p1ciA1 C) j k (p1ccZA η) p = 0 := fun j h1 h2 => by
    rw [p1ns_discRep_inr (p1csA1_isStdNeck C) h1, h2]
    have := p1csZ1_extra η k p
    rw [p1cs_discPt_extra] at this
    exact this
  induction i using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_zero fun t _ => if_neg (by simp)]
    exact hex _ rfl rfl
  | succ i =>
    refine Eq.trans ?_ (p1cs_sum_succ (n := C.A.nd) (m := Module.finrank ℝ E2) i
      (fun t : Fin C.A.nd × Fin (Module.finrank ℝ E2) =>
        p1ccAc (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
          (C.A.ε t.1) k t.2 p * discRep C.ntAtlas t.1 t.2 η p)).symm
    obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    have hcen : (p1csA1 C).center i.succ = p1csC1 v z := p1csA1Ctr_succ C hc
    have heps : (p1csA1 C).ε i.succ = p1csE1 v (C.A.ε i) := p1csA1Eps_succ C hc
    simp only [p1cs_ntAtlas_discRep C hc]
    simp only [← hc, NTSph.proj_comp]
    have hd := discCut_mul_chiP p
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · rw [p1csC1_zero] at hcen
      rw [p1csE1_zero] at heps
      have hA : ∀ l, p1ccAc 0 z (C.A.ε i) k l p = chiP p * (if k = l then 1 else 0) :=
        fun l => if_pos rfl
      simp only [hA, p1cs_fold_A]
      rw [p1ns_discRep_inl (p1csA1_isStdNeck C) hcen, heps]
      rw [Finset.sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl)]; ring)
        (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]
      change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (p1nsDp z (C.A.ε i) p) z
        (p1nsDp z (C.A.ε i) p) (η (NTSph.comp chain3.k 0 (p1nsDp z (C.A.ε i) p)))) = _
      linear_combination (-(crd k (tangentCoordChange 𝓘(ℝ, E2) (p1nsDp z (C.A.ε i) p) z
        (p1nsDp z (C.A.ε i) p) (η (NTSph.comp chain3.k 0 (p1nsDp z (C.A.ε i) p)))))) * hd
    · rw [p1csC1_one] at hcen
      rw [p1csE1_one] at heps
      have hB : ∀ l, p1ccAc 1 z (C.A.ε i) k l p =
          chiP p * p1csTh1 (p1nsDp z (C.A.ε i) p) * (if k = l then 1 else 0) := fun l => by
        rw [p1ccAc, if_neg (by decide), if_pos rfl]
      simp only [hB, p1cec_fold_ghost (v := 1) (by decide)]
      rw [p1ns_discRep_inr (p1csA1_isStdNeck C) hcen, heps,
        tangentCoordChange_self (mem_extChartAt_source _), p1ccZA_inr,
        Finset.sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl)]; ring)
        (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, map_smul, smul_eq_mul]
      linear_combination (-(p1csTh1 (p1nsDp z (C.A.ε i) p) *
        crd k (η (NTSph.comp chain3.k 1 (p1nsDp z (C.A.ε i) p))))) * hd
    · rw [p1csC1_two] at hcen
      rw [p1csE1_two] at heps
      rw [hex _ hcen heps]
      have hC : ∀ l, p1ccAc 2 z (C.A.ε i) k l p = 0 := fun l => by
        rw [p1ccAc, if_neg (by decide), if_neg (by decide)]
      simp only [hC, zero_mul, Finset.sum_const_zero]

/-- The neck identities of the transfer. -/
theorem p1ccTrA_neck (η : Section E2 chain3.X) (j : Fin (p1ciA1 C).nn)
    (k : Fin (Module.finrank ℝ E2)) :
    neckConst (p1ciA1 C) j k (p1ccZA η) = neckConst C.ntAtlas (p1ccPiA C j) k η ∧
      neckRep (p1ciA1 C) j k (p1ccZA η) = neckRep C.ntAtlas (p1ccPiA C j) k η := by
  change Fin 2 at j
  fin_cases j
  · have hn : C.A.node (p1csJA C) = NTSph.comp chain3.k 0 (pt 2) := p1csJA_node C
    refine ⟨?_, funext fun p => ?_⟩
    · change crd k (η (NTSph.comp chain3.k 0 (pt 2))) = crd k (η (C.A.node (p1csJA C)))
      rw [hn]
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (holChartInl.symm (expPolar (p.1 + C.A.s0 (p1csJA C), p.2))))
      (p1NFold (Sum.inl (pt 2)))
      (p1NFold (holChartInl.symm (expPolar (p.1 + C.A.s0 (p1csJA C), p.2))))
      (p1ccZA η (holChartInl.symm (expPolar (p.1 + C.A.s0 (p1csJA C), p.2))))) -
        crd k (p1ccZA η (Sum.inl (pt 2)))) = neckRep C.ntAtlas (p1csJA C) k η p
    rw [p1cs_ntAtlas_neckRep, p1ci_neck_pts_JA, hn, p1cs_fold_A, p1cs_fold_A,
      nodeSec_holChartInl_symm]
    rfl
  · have hn : C.A.node (p1csJB C) = NTSph.comp chain3.k 1 (pt 2) := p1csJB_node C
    refine ⟨?_, funext fun p => ?_⟩
    · change crd k (p1ccZA η (Sum.inr (pt 2))) = crd k (η (C.A.node (p1csJB C)))
      rw [p1ccZA_inr_pt2, hn]
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (holChartInr.symm (expPolar (p.1 + C.A.s0 (p1csJB C), p.2))))
      (p1NFold (Sum.inr (pt 2)))
      (p1NFold (holChartInr.symm (expPolar (p.1 + C.A.s0 (p1csJB C), p.2))))
      (p1ccZA η (holChartInr.symm (expPolar (p.1 + C.A.s0 (p1csJB C), p.2))))) -
        crd k (p1ccZA η (Sum.inr (pt 2)))) = neckRep C.ntAtlas (p1csJB C) k η p
    rw [p1cs_ntAtlas_neckRep, p1ci_neck_pts_JB, hn, p1cec_fold_ghost (v := 1) (by decide),
      p1cec_fold_ghost (v := 1) (by decide), nodeSec_holChartInr_symm, p1ccZA_inr_pt2]
    rcases le_or_gt p.1 0 with hp1 | hp1
    · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul, zero_mul]
    rw [p1ccZA_inr, p1csTh1_one (le_trans (by norm_num) (p1ns_ht_neck
      (p1cs_neck_norm C (p1csJB C) hp1))), one_smul]
    rfl

/-- **The transfer maps the representatives of `η` to those of `(η_A, θ · η_B)`.** -/
theorem p1ccTrA_isRep {η : Section E2 chain3.X} {v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := C.ntAtlas) η v) :
    IsRep (A := p1ciA1 C) (p1ccZA η) (p1ccTrA C 0 v) :=
  p1csTr_isRep hv (p1ccTrA_disc η) (p1ccTrA_neck η)

end Tr

/-! ## 3. Operators with values in an sc-subspace -/

section Cod

variable {E F : ScBanach}

/-- **An sc-operator with values in an sc-subspace.** -/
def p1ccCod (T : ScOperator E F) {V : Submodule ℝ (F 0)} (hV : F.IsScSubspace V)
    (h : ∀ x, T 0 x ∈ V) : ScOperator E (F.ofSubspace hV) where
  lvl n := (T n).codRestrict (F.levelSub V n) fun x => by
    rw [ScBanach.mem_levelSub, ScOperator.toBase_comm]
    exact h _
  incl_comm n x := Subtype.ext (T.incl_comm n x)

lemma p1ccCod_val (T : ScOperator E F) {V : Submodule ℝ (F 0)} (hV : F.IsScSubspace V)
    (h : ∀ x, T 0 x ∈ V) (x : E 0) : (p1ccCod T hV h 0 x).1 = T 0 x := rfl

end Cod

end GWMemoir

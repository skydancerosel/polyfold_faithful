import GWMemoir.P1CSmTo9

/-!
# The corner charts and the smooth chart: the section of the second node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and Lemma 3.17
(p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

A section `η` of `u_c*TS²` on the chain, represented in the atlas `C.ntAtlas` of a corner chart,
is moved by a block transfer (`p1csTr` of `GWMemoir.P1CSmTo6`) to the section

  `ζ₂' = (θ · η_B ∘ r, η_C)`

of `twoSpheres × ℝ²`, with `θ = cut(-9/10, -1/2)` and `r` the half-turn exchanging `±e₂`,
represented in the constant atlas with the discs and necks of `p1csA2` (**`p1csOp2_isRep`**).  On
the discs of `B` the transfer is the change of strip coordinates `gwIso_ψ` of the rotation, with
the cut-off `gwIso_b`.  `ζ₂'` is continuous and matching (**`p1csZ2_continuous`**,
**`p1csZ2_matching`**), and agrees with the reading `p1cgZeta2 η = (η_B ∘ r, η_C)` at heights
`≥ -1/2` on the first sphere and everywhere on the second (`p1csZ2_agree_inl`,
`p1csZ2_agree_inr`), which is where the map `p1csKE` reads it (`p1csKE_congr₂`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The section -/

section Zeta

/-- **The section of the second node** `ζ₂' = (θ · η_B ∘ r, η_C)`. -/
def p1csZ2 (η : Section E2 chain3.X) : Section E2 twoSpheres :=
  Sum.elim (fun y => p1csTh1 y • η (NTSph.comp chain3.k 1 (gwIso_R y)))
    (fun y => η (NTSph.comp chain3.k 2 y))

lemma p1csZ2_inl_pt2 (η : Section E2 chain3.X) :
    p1csZ2 η (Sum.inl (pt 2)) = η (NTSph.comp chain3.k 1 (-pt 2)) := by
  change p1csTh1 (pt 2) • η (NTSph.comp chain3.k 1 (gwIso_R (pt 2))) = _
  rw [p1csTh1_one (by rw [p1nsHt_pt2]; norm_num), one_smul, gwIso_R_pt2]

/-- **`ζ₂'` agrees with `p1cgZeta2 η` on the first sphere at height `≥ -1/2`.** -/
lemma p1csZ2_agree_inl (η : Section E2 chain3.X) {z : S2} (hz : -1 / 2 ≤ p1nsHt z) :
    p1csZ2 η (Sum.inl z) = p1cgZeta2 η (Sum.inl z) := by
  change p1csTh1 z • η (NTSph.comp chain3.k 1 (gwIso_R z)) =
    η (NTSph.comp chain3.k 1 (rotS ntFlip z))
  rw [p1csTh1_one hz, one_smul, p1cs_R_eq_rot]

/-- **`ζ₂'` agrees with `p1cgZeta2 η` on the second sphere.** -/
lemma p1csZ2_agree_inr (η : Section E2 chain3.X) (z : S2) :
    p1csZ2 η (Sum.inr z) = p1cgZeta2 η (Sum.inr z) := rfl

/-- A continuous section along `u_c` is continuous on the ghost components. -/
lemma p1cs_continuous_ghost {η : Section E2 chain3.X} (hc : IsContSection ntCentre3.fold η)
    {v : Fin (chain3.k + 1)} (hv : v ≠ 0) : Continuous fun y => η (NTSph.comp chain3.k v y) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have h := (hc (NTSph.comp chain3.k v z)).comp (f := NTSph.comp chain3.k v)
    (NTSph.isOpenEmbedding_comp chain3.k v).continuous.continuousAt
  simp only [Function.comp_def, p1cec_fold_ghost hv] at h
  refine h.congr (Eventually.of_forall fun y => ?_)
  change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
    (η (NTSph.comp chain3.k v y)) = η (NTSph.comp chain3.k v y)
  rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- **`ζ₂'` is continuous** for a continuous section `η` along `u_c`. -/
theorem p1csZ2_continuous {η : Section E2 chain3.X} (hc : IsContSection ntCentre3.fold η) :
    Continuous (p1csZ2 η) := by
  suffices h : Continuous (fun x : S2 ⊕ S2 => p1csZ2 η x) from h
  rw [continuous_sum_dom]
  exact ⟨(contMDiff_p1nsCut (-9 / 10) (-1 / 2)).continuous.smul
      ((p1cs_continuous_ghost hc (v := 1) (by decide)).comp gwIso_R.continuous),
    p1cs_continuous_ghost hc (v := 2) (by decide)⟩

/-- **`ζ₂'` has matching values at the node** when `η` does. -/
theorem p1csZ2_matching {η : Section E2 chain3.X} (hm : IsMatchingSection chain3.X η) :
    IsMatchingSection twoSpheres (p1csZ2 η) := by
  have e2 := hm _ _ p1cs_mem_nodes₂
  have e3 : p1csZ2 η (Sum.inr (pt 2)) = η (NTSph.comp chain3.k 2 (pt 2)) := rfl
  intro x y hxy
  have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [p1csZ2_inl_pt2, e3]; exact e2
  · rw [p1csZ2_inl_pt2, e3]; exact e2.symm

end Zeta

/-! ## 2. The coefficients -/

section Coef

/-- The coefficient of the transfer on a disc of the chain centred at `v(z)`: on `B`,
`b(p) θ(y_p) δ_{kl}` (`y_p` the disc point at `r(z)`); on `C`, `χ(p) δ_{kl}`; `0` on `A`. -/
def p1csA2c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) : ℝ :=
  if v = 1 then gwIso_b p * p1csTh1 (p1nsDp (gwIso_R z) ε p) * (if k = l then 1 else 0)
  else if v = 2 then chiP p * (if k = l then 1 else 0) else 0

/-- The change of strip coordinates on a disc of the chain centred at `v(z)`: the rotation
`gwIso_ψ` on `B`, the identity otherwise. -/
def p1csD2 (v : Fin (chain3.k + 1)) (z : S2) : ChartChange :=
  if v = 1 then gwIso_cc (gwIso_R z) else idCC

lemma contDiff_p1csA2c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1csA2c v z ε k l) := by
  have hθ : ContDiff ℝ ∞ fun p => p1csTh1 (p1nsDp (gwIso_R z) ε p) :=
    contMDiff_iff_contDiff.1 ((contMDiff_p1nsCut _ _).comp (contMDiff_p1nsDp _ ε))
  unfold p1csA2c
  split_ifs
  · exact (gwIso_b_smooth.mul hθ).mul contDiff_const
  · exact (gwIso_b_smooth.mul hθ).mul contDiff_const
  · exact contDiff_chiP.mul contDiff_const
  · exact contDiff_chiP.mul contDiff_const
  · exact contDiff_const

lemma tsupport_p1csA2c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) : tsupport (p1csA2c v z ε k l) ⊆ (p1csD2 v z).K := by
  unfold p1csD2
  split_ifs with h1
  · refine (closure_mono ?_ : tsupport _ ⊆ tsupport gwIso_b).trans gwIso_b_supp
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    apply hp
    simp [p1csA2c, h1, h0]
  · refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    apply hp
    unfold p1csA2c
    rw [if_neg h1]
    split_ifs <;> simp [h0]

variable (C : NTChart chain3 ntCentre3)

/-- The constant atlas with values in `ℝ²` with the discs and necks of `p1csA2`. -/
abbrev p1csA2E : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2)) := p1nsCst E2 (p1csA2 C)

/-- The changes of strip coordinates of the transfer at the second node. -/
def p1csA2D (i : Fin (C.A.nd + 1)) : ChartChange :=
  Fin.cases idCC (fun i => p1csD2 (NTSph.proj chain3.k (C.A.center i)).1
    (NTSph.proj chain3.k (C.A.center i)).2) i

/-- **The coefficients of the transfer at the second node**: the disc `i + 1` of `p1csA2` reads
the disc `i` of `C.A`. -/
def p1csA2a (o : SIx (p1csA2E C)) (t : SIx C.ntAtlas) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val + 1 then
    p1csA2c (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
      (C.A.ε t.1) o.2 t.2 p
  else 0

lemma contDiff_p1csA2a (o : SIx (p1csA2E C)) (t : SIx C.ntAtlas) :
    ContDiff ℝ ∞ (p1csA2a C o t) := by
  unfold p1csA2a
  split_ifs
  · exact contDiff_p1csA2c _ _ _ _ _
  · exact contDiff_const

lemma tsupport_p1csA2a (o : SIx (p1csA2E C)) (t : SIx C.ntAtlas) :
    tsupport (p1csA2a C o t) ⊆ (p1csA2D C o.1).K := by
  unfold p1csA2a
  split_ifs with h
  · have ho : (o.1 : Fin (C.A.nd + 1)) = t.1.succ := Fin.ext (by rw [Fin.val_succ]; exact h)
    rw [ho]
    exact tsupport_p1csA2c _ _ _ _ _
  · refine (closure_mono (fun x hx => absurd rfl hx) : tsupport _ ⊆ closure ∅).trans ?_
    rw [closure_empty]; exact empty_subset _

/-- The necks of `C.A` read by `p1csA2`: those at `B(-e₂)` and `C(e₂)`. -/
def p1csPi2 : Fin (p1csA2E C).nn → Fin C.ntAtlas.nn := ![p1csJB' C, p1csJC C]

/-- **The transfer at the second node**, from the blocks of `C.ntAtlas` to those of
`p1csA2E C`. -/
def p1csOp2 :
    ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks (p1csA2E C) C.δ C.h0 C.hmono) :=
  p1csTr C.ntAtlas (p1csA2E C) C.δ C.h0 C.hmono (p1csA2D C) (p1csA2a C) (contDiff_p1csA2a C)
    (tsupport_p1csA2a C) (p1csPi2 C)

end Coef

/-! ## 3. The representatives -/

section Rep

variable {C : NTChart chain3 ntCentre3}

/-- `ζ₂'` vanishes on the disc at `-e₂` of the first sphere. -/
lemma p1csZ2_extra (η : Section E2 chain3.X) (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    discCut p * crd k (p1csZ2 η (twoSpheres.discPt (Sum.inl (-pt 2) : S22) (1 / 4) p)) = 0 := by
  by_cases hp : p ∈ closedDisc
  · rw [p1cs_discPt_extra']
    change discCut p * crd k (p1csTh1 (p1nsDp (-pt 2) (1 / 4) p) • _) = 0
    rw [p1csTh1_zero (p1cs_dp_neg_ht hp), zero_smul, map_zero, mul_zero]
  · have h0 : discCut p = 0 := by
      by_contra h
      have := discD_of_discCut_ne h
      simp only [discD, closedDisc, mem_ofPred_eq] at this hp
      linarith
    rw [h0, zero_mul]

/-- The disc identities of the transfer at the second node. -/
theorem p1csOp2_disc (η : Section E2 chain3.X) (o : SIx (p1csA2E C)) (p : ℝ × ℝ) :
    discRep (p1csA2E C) o.1 o.2 (p1csZ2 η) p =
      ∑ t : SIx C.ntAtlas,
        p1csA2a C o t p * discRep C.ntAtlas t.1 t.2 η ((p1csA2D C o.1).ψ p) := by
  rw [p1ns_discRep_cst]
  obtain ⟨i, k⟩ := o
  change Fin (C.A.nd + 1) at i
  have e : ∀ t : SIx C.ntAtlas, p1csA2a C (i, k) t p *
      discRep C.ntAtlas t.1 t.2 η ((p1csA2D C i).ψ p) =
      if i.val = t.1.val + 1 then
        p1csA2c (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
          (C.A.ε t.1) k t.2 p * discRep C.ntAtlas t.1 t.2 η ((p1csA2D C i).ψ p) else 0 :=
    fun t => by unfold p1csA2a; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t]
  induction i using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_zero fun t _ => if_neg (by simp)]
    exact p1csZ2_extra η k p
  | succ i =>
    refine Eq.trans ?_ (p1cs_sum_succ (n := C.A.nd) (m := Module.finrank ℝ E2) i
      (fun t : Fin C.A.nd × Fin (Module.finrank ℝ E2) =>
        p1csA2c (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
          (C.A.ε t.1) k t.2 p * discRep C.ntAtlas t.1 t.2 η ((p1csA2D C i.succ).ψ p))).symm
    obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    have hcen : (p1csA2 C).center i.succ = p1csC2 v z := p1csA2Ctr_succ C hc
    have heps : (p1csA2 C).ε i.succ = p1csE2 v (C.A.ε i) := p1csA2Eps_succ C hc
    have hD : p1csA2D C i.succ = p1csD2 v z := by
      simp only [p1csA2D, Fin.cases_succ, ← hc, NTSph.proj_comp]
    simp only [p1cs_ntAtlas_discRep C hc, hD]
    simp only [← hc, NTSph.proj_comp]
    rw [hcen, heps]
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · rw [p1csC2_zero, p1csE2_zero, p1csZ2_extra]
      have hC : ∀ l, p1csA2c 0 z (C.A.ε i) k l p = 0 := fun l => by
        rw [p1csA2c, if_neg (by decide), if_neg (by decide)]
      simp only [hC, zero_mul, Finset.sum_const_zero]
    · rw [p1csC2_one, p1csE2_one, p1ns_discPt_inl]
      have hB : ∀ l, p1csA2c 1 z (C.A.ε i) k l p =
          gwIso_b p * p1csTh1 (p1nsDp (gwIso_R z) (C.A.ε i) p) * (if k = l then 1 else 0) :=
        fun l => if_pos rfl
      have hDψ : (p1csD2 1 z).ψ p = gwIso_ψ (gwIso_R z) p := by
        rw [p1csD2, if_pos rfl]; rfl
      simp only [hB, hDψ, p1cec_fold_ghost (v := 1) (by decide)]
      rw [tangentCoordChange_self (mem_extChartAt_source _)]
      change discCut p * crd k (p1csTh1 (p1nsDp (gwIso_R z) (C.A.ε i) p) •
        η (NTSph.comp chain3.k 1 (gwIso_R (p1nsDp (gwIso_R z) (C.A.ε i) p)))) = _
      rw [p1cs_R_dp]
      rw [Finset.sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl)]; ring)
        (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, map_smul, smul_eq_mul]
      have h1 := gwIso_b_mul_discCut (gwIso_R z) p
      have h2 := gwIso_discCut_ψ (gwIso_R z) p
      rw [h2] at h1
      rw [h2]
      linear_combination (-(p1csTh1 (p1nsDp (gwIso_R z) (C.A.ε i) p) *
        crd k (η (NTSph.comp chain3.k 1 (p1nsDp z (C.A.ε i)
          (gwIso_ψ (gwIso_R z) p)))))) * h1
    · rw [p1csC2_two, p1csE2_two, p1ns_discPt_inr]
      have hB : ∀ l, p1csA2c 2 z (C.A.ε i) k l p = chiP p * (if k = l then 1 else 0) :=
        fun l => by rw [p1csA2c, if_neg (by decide), if_pos rfl]
      have hDψ : (p1csD2 2 z).ψ p = p := by
        rw [p1csD2, if_neg (by decide)]; rfl
      simp only [hB, hDψ, p1cec_fold_ghost (v := 2) (by decide)]
      rw [tangentCoordChange_self (mem_extChartAt_source _)]
      change discCut p * crd k (η (NTSph.comp chain3.k 2 (p1nsDp z (C.A.ε i) p))) = _
      rw [Finset.sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl)]; ring)
        (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]
      have := discCut_mul_chiP p
      linear_combination (-(crd k (η (NTSph.comp chain3.k 2 (p1nsDp z (C.A.ε i) p))))) * this

lemma p1cs_polar_neg (v : Fin (chain3.k + 1)) (p : ℝ × ℝ) :
    chain3.X.polar (chain3.nodeChart (NTSph.comp chain3.k v (-pt 2))) p =
      NTSph.comp chain3.k v (p1csS1.symm (expPolar p)) :=
  p1cs_polar_comp v false p

/-- The neck identities of the transfer at the second node. -/
theorem p1csOp2_neck (η : Section E2 chain3.X) (j : Fin (p1csA2E C).nn)
    (k : Fin (Module.finrank ℝ E2)) :
    neckConst (p1csA2E C) j k (p1csZ2 η) = neckConst C.ntAtlas (p1csPi2 C j) k η ∧
      neckRep (p1csA2E C) j k (p1csZ2 η) = neckRep C.ntAtlas (p1csPi2 C j) k η := by
  change Fin 2 at j
  fin_cases j
  · have hn : C.A.node (p1csJB' C) = NTSph.comp chain3.k 1 (-pt 2) := p1csJB'_node C
    refine ⟨?_, funext fun p => ?_⟩
    · change crd k (p1csZ2 η (Sum.inl (pt 2))) = crd k (η (C.A.node (p1csJB' C)))
      rw [p1csZ2_inl_pt2, hn]
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (0 : E2) (0 : E2)
      (0 : E2) (p1csZ2 η (holChartInl.symm (expPolar (p.1 + C.A.s0 (p1csJB' C), p.2))))) -
        crd k (p1csZ2 η (Sum.inl (pt 2)))) = neckRep C.ntAtlas (p1csJB' C) k η p
    rw [tangentCoordChange_self (mem_extChartAt_source _), p1cs_ntAtlas_neckRep, p1csZ2_inl_pt2,
      hn]
    rcases le_or_gt p.1 0 with hp1 | hp1
    · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul, zero_mul]
    congr 2
    rw [C.hA (p1csJB' C), hn, p1cs_polar_neg, p1cec_fold_ghost (v := 1) (by decide),
      p1cec_fold_ghost (v := 1) (by decide), tangentCoordChange_self (mem_extChartAt_source _),
      nodeSec_holChartInl_symm]
    change crd k (p1csTh1 _ • η (NTSph.comp chain3.k 1 (gwIso_R (nodeU_chart.symm _)))) = _
    rw [p1csTh1_one (le_trans (by norm_num) (p1ns_ht_neck
      (p1cs_neck_norm C (p1csJB' C) hp1))), one_smul, p1cs_R_symm]
  · have hn : C.A.node (p1csJC C) = NTSph.comp chain3.k 2 (pt 2) := p1csJC_node C
    refine ⟨?_, funext fun p => ?_⟩
    · change crd k (η (NTSph.comp chain3.k 2 (pt 2))) = crd k (η (C.A.node (p1csJC C)))
      rw [hn]
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (0 : E2) (0 : E2)
      (0 : E2) (p1csZ2 η (holChartInr.symm (expPolar (p.1 + C.A.s0 (p1csJC C), p.2))))) -
        crd k (η (NTSph.comp chain3.k 2 (pt 2)))) = neckRep C.ntAtlas (p1csJC C) k η p
    rw [tangentCoordChange_self (mem_extChartAt_source _), p1cs_ntAtlas_neckRep, hn]
    rcases le_or_gt p.1 0 with hp1 | hp1
    · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul, zero_mul]
    congr 2
    rw [C.hA (p1csJC C), hn, p1cs_polar_pt2, p1cec_fold_ghost (v := 2) (by decide),
      p1cec_fold_ghost (v := 2) (by decide), tangentCoordChange_self (mem_extChartAt_source _),
      nodeSec_holChartInr_symm]
    rfl

/-- **The transfer at the second node maps the representatives of `η` to those of
`ζ₂' = (θ · η_B ∘ r, η_C)`.** -/
theorem p1csOp2_isRep {η : Section E2 chain3.X} {v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := C.ntAtlas) η v) :
    IsRep (A := p1csA2E C) (p1csZ2 η) (p1csOp2 C 0 v) :=
  p1csTr_isRep hv (p1csOp2_disc η) (p1csOp2_neck η)

end Rep

end GWMemoir

import GWMemoir.P1CSmTo7

/-!
# The corner charts and the smooth chart: the section of the first node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and Lemma 3.17
(p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

A section `η` of `u_c*TS²` on the chain (`u_c = ntCentre3.fold`, the identity on `A` and `e₂` on
`B` and `C`) is represented in the atlas `C.ntAtlas` of a corner chart.  This file moves it, by a
block transfer (`p1csTr` of `GWMemoir.P1CSmTo6`), to the section

  `ζ₁' = (χ̃ · Γ η_A, θ · η_B)`

of `twoSpheres × ℝ²`, with `χ̃ = cut(-1/2, 0)` and `θ = cut(-9/10, -1/2)`, represented in the
constant atlas with the discs and necks of `p1csA1` (**`p1csOp1_isRep`**).  It is continuous and
matching (**`p1csZ1_continuous`**, **`p1csZ1_matching`**), and agrees with the reading
`p1cgZeta1 η = (Γ η_A, η_B)` at heights `≥ 0` on the first sphere and `≥ -1/2` on the second
(`p1csZ1_agree_inl`, `p1csZ1_agree_inr`), which is where the map `p1csKE` reads it
(`p1csKE_congr₁`).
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

/-- The cut-off `θ = cut(-9/10, -1/2)` of the second sphere. -/
abbrev p1csTh1 : S2 → ℝ := p1nsCut (-9 / 10) (-1 / 2)

/-- **The section of the first node** `ζ₁' = (χ̃ · Γ η_A, θ · η_B)`. -/
def p1csZ1 (η : Section E2 chain3.X) : Section E2 twoSpheres :=
  Sum.elim (fun y => p1nsChit y • p1cgZetaA η y)
    (fun y => p1csTh1 y • η (NTSph.comp chain3.k 1 y))

lemma p1nsChit_one {y : S2} (h : 0 ≤ p1nsHt y) : p1nsChit y = 1 :=
  p1nsCut_eq_one (lo := -1 / 2) (hi := 0) (by norm_num) h

lemma p1nsChit_zero {y : S2} (h : p1nsHt y ≤ -1 / 2) : p1nsChit y = 0 :=
  p1nsCut_eq_zero (lo := -1 / 2) (hi := 0) (by norm_num) h

lemma p1csTh1_one {y : S2} (h : -1 / 2 ≤ p1nsHt y) : p1csTh1 y = 1 :=
  p1nsCut_eq_one (lo := -9 / 10) (hi := -1 / 2) (by norm_num) h

lemma p1csTh1_zero {y : S2} (h : p1nsHt y ≤ -9 / 10) : p1csTh1 y = 0 :=
  p1nsCut_eq_zero (lo := -9 / 10) (hi := -1 / 2) (by norm_num) h

lemma p1cs_fold_A (y : S2) : ntCentre3.fold (NTSph.comp chain3.k 0 y) = y := by
  rw [ntCentre3.fold_comp_apply, p1cg_u_main]

lemma p1csZ1_inl_pt2 (η : Section E2 chain3.X) :
    p1csZ1 η (Sum.inl (pt 2)) = η (NTSph.comp chain3.k 0 (pt 2)) := by
  change p1nsChit (pt 2) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) _ = _
  rw [p1nsChit_one (by rw [p1nsHt_pt2]; norm_num), one_smul,
    tangentCoordChange_self (mem_extChartAt_source _)]

lemma p1csZ1_inr_pt2 (η : Section E2 chain3.X) :
    p1csZ1 η (Sum.inr (pt 2)) = η (NTSph.comp chain3.k 1 (pt 2)) := by
  change p1csTh1 (pt 2) • _ = _
  rw [p1csTh1_one (by rw [p1nsHt_pt2]; norm_num), one_smul]

/-- **`ζ₁'` agrees with `p1cgZeta1 η` on the first sphere at height `≥ 0`.** -/
lemma p1csZ1_agree_inl (η : Section E2 chain3.X) {z : S2} (hz : 0 ≤ p1nsHt z) :
    p1csZ1 η (Sum.inl z) = p1cgZeta1 η (Sum.inl z) := by
  change p1nsChit z • p1cgZetaA η z = p1cgZetaA η z
  rw [p1nsChit_one hz, one_smul]

/-- **`ζ₁'` agrees with `p1cgZeta1 η` on the second sphere at height `≥ -1/2`.** -/
lemma p1csZ1_agree_inr (η : Section E2 chain3.X) {z : S2} (hz : -1 / 2 ≤ p1nsHt z) :
    p1csZ1 η (Sum.inr z) = p1cgZeta1 η (Sum.inr z) := by
  change p1csTh1 z • η (NTSph.comp chain3.k 1 z) = η (NTSph.comp chain3.k 1 z)
  rw [p1csTh1_one hz, one_smul]

/-- **`ζ₁'` is continuous** for a continuous section `η` along `u_c`. -/
theorem p1csZ1_continuous {η : Section E2 chain3.X} (hc : IsContSection ntCentre3.fold η) :
    Continuous (p1csZ1 η) := by
  suffices h : Continuous (fun x : S2 ⊕ S2 => p1csZ1 η x) from h
  rw [continuous_sum_dom]
  constructor
  · refine continuous_iff_continuousAt.2 fun y₀ => ?_
    by_cases hy : p1nsHt y₀ < -1 / 2
    · have hev : ∀ᶠ y in 𝓝 y₀, p1nsHt y < -1 / 2 :=
        contMDiff_p1nsHt.continuous.continuousAt.eventually_lt continuousAt_const hy
      refine (continuousAt_const (y := (0 : E2))).congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [hev] with y hy'
      change p1nsChit y • _ = (0 : E2)
      rw [p1nsChit_zero hy'.le, zero_smul]
    · push Not at hy
      have hy2 : y₀ ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
        p1ns_mem_source_pt2 (by linarith)
      have hso : (extChartAt 𝓘(ℝ, E2) y₀).source ∩ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∈
          𝓝 y₀ :=
        ((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
          ⟨mem_extChartAt_source _, hy2⟩
      have hG : ContinuousAt (fun y : S2 =>
          tangentCoordChange 𝓘(ℝ, E2) y y₀ y (η (NTSph.comp chain3.k 0 y))) y₀ := by
        have h := (hc (NTSph.comp chain3.k 0 y₀)).comp (f := NTSph.comp chain3.k 0)
          (NTSph.isOpenEmbedding_comp chain3.k 0).continuous.continuousAt
        simp only [Function.comp_def, p1cs_fold_A] at h
        exact h
      have hT : ContinuousAt (tangentCoordChange 𝓘(ℝ, E2) y₀ (pt 2 : S2)) y₀ :=
        (continuousOn_tangentCoordChange y₀ (pt 2 : S2)).continuousAt hso
      refine (((contMDiff_p1nsCut (-1 / 2) 0).continuous.continuousAt).smul
        (hT.clm_apply hG)).congr ?_
      filter_upwards [hso] with y hy'
      change p1nsChit y • tangentCoordChange 𝓘(ℝ, E2) y₀ (pt 2 : S2) y
          (tangentCoordChange 𝓘(ℝ, E2) y y₀ y (η (NTSph.comp chain3.k 0 y))) =
        p1nsChit y • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (NTSph.comp chain3.k 0 y))
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy'.1⟩, hy'.2⟩]
  · refine continuous_iff_continuousAt.2 fun z => ?_
    have h := (hc (NTSph.comp chain3.k 1 z)).comp (f := NTSph.comp chain3.k 1)
      (NTSph.isOpenEmbedding_comp chain3.k 1).continuous.continuousAt
    simp only [Function.comp_def, p1cec_fold_ghost (v := 1) (by decide)] at h
    refine (((contMDiff_p1nsCut (-9 / 10) (-1 / 2)).continuous.continuousAt).smul h).congr
      (Eventually.of_forall fun y => ?_)
    change p1csTh1 y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
      (η (NTSph.comp chain3.k 1 y)) = p1csTh1 y • η (NTSph.comp chain3.k 1 y)
    rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- **`ζ₁'` has matching values at the node** when `η` does. -/
theorem p1csZ1_matching {η : Section E2 chain3.X} (hm : IsMatchingSection chain3.X η) :
    IsMatchingSection twoSpheres (p1csZ1 η) := by
  have e2 := hm _ _ p1cs_mem_nodes₁
  intro x y hxy
  have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [p1csZ1_inl_pt2, p1csZ1_inr_pt2]; exact e2
  · rw [p1csZ1_inl_pt2, p1csZ1_inr_pt2]; exact e2.symm

end Zeta

/-! ## 2. The coefficients -/

section Coef

/-- The coefficient of the transfer on a disc of the chain centred at `v(z)`: on `A`,
`χ(p) χ̃(y_p) e_k*(Γ_{z → e₂}(y_p) e_l)`; on `B`, `χ(p) θ(y_p) δ_{kl}`; `0` on `C`. -/
def p1csA1c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) : ℝ :=
  if v = 0 then chiP p * p1nsChit (p1nsDp z ε p) *
      crd k (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) (p1nsDp z ε p) (Module.finBasis ℝ E2 l))
  else if v = 1 then chiP p * p1csTh1 (p1nsDp z ε p) * (if k = l then 1 else 0) else 0

lemma contDiff_p1csA1c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1csA1c v z ε k l) := by
  unfold p1csA1c
  split_ifs
  · have hχd : ContDiff ℝ ∞ fun p => p1nsChit (p1nsDp z ε p) :=
      contMDiff_iff_contDiff.1 ((contMDiff_p1nsCut _ _).comp (contMDiff_p1nsDp z ε))
    have hht : Continuous fun p => p1nsHt (p1nsDp z ε p) :=
      contMDiff_p1nsHt.continuous.comp (contMDiff_p1nsDp z ε).continuous
    refine contDiff_mul_of_compact (contDiff_chiP.mul hχd)
      (K := {p | -1 / 2 ≤ p1nsHt (p1nsDp z ε p)})
      (U := {p | p1nsDp z ε p ∈ (extChartAt 𝓘(ℝ, E2) z).source ∩
        (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source})
      (fun p hp => by
        simp only [Set.mem_ofPred_eq, not_le] at hp
        rw [p1nsChit_zero hp.le, mul_zero])
      (isClosed_le continuous_const hht)
      (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).preimage
        (contMDiff_p1nsDp z ε).continuous)
      (fun p hp => ⟨p1nsDp_mem_source z _ p, p1ns_mem_source_pt2 (by
        simp only [Set.mem_ofPred_eq] at hp; linarith)⟩)
      (p1ns_contDiffOn_tcc z (pt 2) (contMDiff_p1nsDp z ε) k l)
  · exact (contDiff_chiP.mul (contMDiff_iff_contDiff.1
      ((contMDiff_p1nsCut _ _).comp (contMDiff_p1nsDp z ε)))).mul contDiff_const
  · exact (contDiff_chiP.mul (contMDiff_iff_contDiff.1
      ((contMDiff_p1nsCut _ _).comp (contMDiff_p1nsDp z ε)))).mul contDiff_const
  · exact contDiff_const

lemma tsupport_p1csA1c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) : tsupport (p1csA1c v z ε k l) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1csA1c
  split_ifs <;> simp [h0]

variable (C : NTChart chain3 ntCentre3)

/-- The constant atlas with values in `ℝ²` with the discs and necks of `p1csA1`. -/
abbrev p1csA1E : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2)) := p1nsCst E2 (p1csA1 C)

/-- **The coefficients of the transfer at the first node**: the disc `i + 1` of `p1csA1` reads
the disc `i` of `C.A`. -/
def p1csA1a (o : SIx (p1csA1E C)) (t : SIx C.ntAtlas) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val + 1 then
    p1csA1c (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
      (C.A.ε t.1) o.2 t.2 p
  else 0

lemma contDiff_p1csA1a (o : SIx (p1csA1E C)) (t : SIx C.ntAtlas) :
    ContDiff ℝ ∞ (p1csA1a C o t) := by
  unfold p1csA1a
  split_ifs
  · exact contDiff_p1csA1c _ _ _ _ _
  · exact contDiff_const

lemma tsupport_p1csA1a (o : SIx (p1csA1E C)) (t : SIx C.ntAtlas) :
    tsupport (p1csA1a C o t) ⊆ (idCC : ChartChange).K := by
  unfold p1csA1a
  split_ifs
  · exact tsupport_p1csA1c _ _ _ _ _
  · refine (closure_mono (fun x hx => absurd rfl hx) : tsupport _ ⊆ closure ∅).trans ?_
    rw [closure_empty]; exact empty_subset _

/-- The necks of `C.A` read by `p1csA1`: those at `A(e₂)` and `B(e₂)`. -/
def p1csPi1 : Fin (p1csA1E C).nn → Fin C.ntAtlas.nn := ![p1csJA C, p1csJB C]

/-- **The transfer at the first node**, from the blocks of `C.ntAtlas` to those of
`p1csA1E C`. -/
def p1csOp1 :
    ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks (p1csA1E C) C.δ C.h0 C.hmono) :=
  p1csTr C.ntAtlas (p1csA1E C) C.δ C.h0 C.hmono (fun _ => idCC) (p1csA1a C) (contDiff_p1csA1a C)
    (tsupport_p1csA1a C) (p1csPi1 C)

end Coef

/-! ## 3. The representatives -/

section Rep

variable (C : NTChart chain3 ntCentre3)

/-- The sum over the discs of a coefficient supported on the shifted diagonal. -/
lemma p1cs_sum_succ {n m : ℕ} {F : Type} [AddCommMonoid F] (i : Fin n)
    (g : Fin n × Fin m → F) :
    ∑ t : Fin n × Fin m, (if i.succ.val = t.1.val + 1 then g t else 0) = ∑ l, g (i, l) := by
  simp only [Fin.val_succ, add_left_inj, Fin.val_inj]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun b _ hb => by
    simp only [if_neg (Ne.symm hb), Finset.sum_const_zero]) (fun h => absurd
      (Finset.mem_univ i) h)]
  simp

/-- The disc representative of `C.ntAtlas` on a disc centred at `v(z)`. -/
lemma p1cs_ntAtlas_discRep {i : Fin C.A.nd} {v : Fin (chain3.k + 1)} {z : S2}
    (hc : NTSph.comp chain3.k v z = C.A.center i) (l : Fin (Module.finrank ℝ E2))
    (η : Section E2 chain3.X) (p : ℝ × ℝ) :
    discRep C.ntAtlas i l η p = discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2)
      (ntCentre3.fold (NTSph.comp chain3.k v (p1nsDp z (C.A.ε i) p)))
      (ntCentre3.fold (NTSph.comp chain3.k v z))
      (ntCentre3.fold (NTSph.comp chain3.k v (p1nsDp z (C.A.ε i) p)))
      (η (NTSph.comp chain3.k v (p1nsDp z (C.A.ε i) p)))) := by
  change discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2)
    (ntCentre3.fold (chain3.X.discPt (C.A.center i) (C.A.ε i) p)) (ntCentre3.fold (C.A.center i))
    (ntCentre3.fold (chain3.X.discPt (C.A.center i) (C.A.ε i) p))
    (η (chain3.X.discPt (C.A.center i) (C.A.ε i) p))) = _
  rw [← hc, p1cs_discPt_comp]

/-- `ζ₁'` vanishes on the disc at `-e₂` of the second sphere. -/
lemma p1csZ1_extra (η : Section E2 chain3.X) (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    discCut p * crd k (p1csZ1 η (twoSpheres.discPt (Sum.inr (-pt 2) : S22) (1 / 4) p)) = 0 := by
  by_cases hp : p ∈ closedDisc
  · rw [p1cs_discPt_extra]
    change discCut p * crd k (p1csTh1 (p1nsDp (-pt 2) (1 / 4) p) • _) = 0
    rw [p1csTh1_zero (p1cs_dp_neg_ht hp), zero_smul, map_zero, mul_zero]
  · have h0 : discCut p = 0 := by
      by_contra h
      have := discD_of_discCut_ne h
      simp only [discD, closedDisc, mem_ofPred_eq] at this hp
      linarith
    rw [h0, zero_mul]

variable {C}

/-- The disc identities of the transfer at the first node. -/
theorem p1csOp1_disc (η : Section E2 chain3.X) (o : SIx (p1csA1E C)) (p : ℝ × ℝ) :
    discRep (p1csA1E C) o.1 o.2 (p1csZ1 η) p =
      ∑ t : SIx C.ntAtlas,
        p1csA1a C o t p * discRep C.ntAtlas t.1 t.2 η ((idCC : ChartChange).ψ p) := by
  change _ = ∑ t : SIx C.ntAtlas, p1csA1a C o t p * discRep C.ntAtlas t.1 t.2 η p
  rw [p1ns_discRep_cst]
  obtain ⟨i, k⟩ := o
  change Fin (C.A.nd + 1) at i
  have e : ∀ t : SIx C.ntAtlas, p1csA1a C (i, k) t p * discRep C.ntAtlas t.1 t.2 η p =
      if i.val = t.1.val + 1 then
        p1csA1c (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
          (C.A.ε t.1) k t.2 p * discRep C.ntAtlas t.1 t.2 η p else 0 := fun t => by
    unfold p1csA1a; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t]
  induction i using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_zero fun t _ => if_neg (by simp)]
    exact p1csZ1_extra η k p
  | succ i =>
    refine Eq.trans ?_ (p1cs_sum_succ (n := C.A.nd) (m := Module.finrank ℝ E2) i
      (fun t : Fin C.A.nd × Fin (Module.finrank ℝ E2) =>
        p1csA1c (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
          (C.A.ε t.1) k t.2 p * discRep C.ntAtlas t.1 t.2 η p)).symm
    obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    have hcen : (p1csA1 C).center i.succ = p1csC1 v z := p1csA1Ctr_succ C hc
    have heps : (p1csA1 C).ε i.succ = p1csE1 v (C.A.ε i) := p1csA1Eps_succ C hc
    simp only [p1cs_ntAtlas_discRep C hc]
    simp only [← hc, NTSph.proj_comp]
    rw [hcen, heps]
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · rw [p1csC1_zero, p1csE1_zero, p1ns_discPt_inl]
      have hA : ∀ l, p1csA1c 0 z (C.A.ε i) k l p = chiP p * p1nsChit (p1nsDp z (C.A.ε i) p) *
          crd k (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) (p1nsDp z (C.A.ε i) p)
            (Module.finBasis ℝ E2 l)) := fun l => if_pos rfl
      simp only [hA, p1cs_fold_A]
      change discCut p * crd k (p1nsChit (p1nsDp z (C.A.ε i) p) • tangentCoordChange 𝓘(ℝ, E2)
        (p1nsDp z (C.A.ε i) p) (pt 2 : S2) (p1nsDp z (C.A.ε i) p)
          (η (NTSph.comp chain3.k 0 (p1nsDp z (C.A.ε i) p)))) = _
      set x : S2 := p1nsDp z (C.A.ε i) p with hx
      have e1 : ∀ l, chiP p * p1nsChit x * crd k (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) x
          (Module.finBasis ℝ E2 l)) * (discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) x z x
            (η (NTSph.comp chain3.k 0 x)))) = discCut p * p1nsChit x *
              (crd k (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) x (Module.finBasis ℝ E2 l)) *
                crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (η (NTSph.comp chain3.k 0 x)))) :=
        fun l => by
          have := discCut_mul_chiP p
          calc _ = (discCut p * chiP p) * p1nsChit x * (crd k (tangentCoordChange 𝓘(ℝ, E2) z
                (pt 2 : S2) x (Module.finBasis ℝ E2 l)) *
                  crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (η (NTSph.comp chain3.k 0 x)))) := by
                ring
            _ = _ := by rw [this]
      simp only [e1, ← Finset.mul_sum]
      erw [p1ns_sum_crd]
      rw [map_smul, smul_eq_mul]
      by_cases hx2 : x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source
      · rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, p1nsDp_mem_source z _ p⟩, hx2⟩]
        ring
      · have h0 : p1nsChit x = 0 := p1nsChit_zero (by
          by_contra h
          exact hx2 (p1ns_mem_source_pt2 (by linarith [not_le.1 h])))
        rw [h0]; ring
    · rw [p1csC1_one, p1csE1_one, p1ns_discPt_inr]
      have hB : ∀ l, p1csA1c 1 z (C.A.ε i) k l p =
          chiP p * p1csTh1 (p1nsDp z (C.A.ε i) p) * (if k = l then 1 else 0) := fun l => by
        rw [p1csA1c, if_neg (by decide), if_pos rfl]
      simp only [hB, p1cec_fold_ghost (v := 1) (by decide)]
      rw [tangentCoordChange_self (mem_extChartAt_source _)]
      change discCut p * crd k (p1csTh1 (p1nsDp z (C.A.ε i) p) •
        η (NTSph.comp chain3.k 1 (p1nsDp z (C.A.ε i) p))) = _
      rw [Finset.sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl)]; ring)
        (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, map_smul, smul_eq_mul]
      have := discCut_mul_chiP p
      linear_combination (-(p1csTh1 (p1nsDp z (C.A.ε i) p) *
        crd k (η (NTSph.comp chain3.k 1 (p1nsDp z (C.A.ε i) p))))) * this
    · rw [p1csC1_two, p1csE1_two, p1csZ1_extra]
      have hC : ∀ l, p1csA1c 2 z (C.A.ε i) k l p = 0 := fun l => by
        rw [p1csA1c, if_neg (by decide), if_neg (by decide)]
      simp only [hC, zero_mul, Finset.sum_const_zero]

/-- The neck representative of `C.ntAtlas`. -/
lemma p1cs_ntAtlas_neckRep (j : Fin C.A.nn) (k : Fin (Module.finrank ℝ E2))
    (η : Section E2 chain3.X) (p : ℝ × ℝ) :
    neckRep C.ntAtlas j k η p = Real.smoothTransition p.1 *
      (crd k (tangentCoordChange 𝓘(ℝ, E2)
        (ntCentre3.fold (chain3.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)))
        (ntCentre3.fold (C.A.node j))
        (ntCentre3.fold (chain3.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)))
        (η (chain3.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)))) - crd k (η (C.A.node j))) := rfl

lemma p1cs_polar_pt2 (v : Fin (chain3.k + 1)) (p : ℝ × ℝ) :
    chain3.X.polar (chain3.nodeChart (NTSph.comp chain3.k v (pt 2))) p =
      NTSph.comp chain3.k v (nodeU_chart.symm (expPolar p)) :=
  p1cs_polar_comp v true p

lemma p1cs_neck_norm (C : NTChart chain3 ntCentre3) (j : Fin C.A.nn) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ‖expPolar (p.1 + C.A.s0 j, p.2)‖ ≤ Real.exp (-2 * Real.pi) := by
  rw [norm_expPolar]
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, C.hs0 j])

/-- The neck identities of the transfer at the first node. -/
theorem p1csOp1_neck (η : Section E2 chain3.X) (j : Fin (p1csA1E C).nn)
    (k : Fin (Module.finrank ℝ E2)) :
    neckConst (p1csA1E C) j k (p1csZ1 η) = neckConst C.ntAtlas (p1csPi1 C j) k η ∧
      neckRep (p1csA1E C) j k (p1csZ1 η) = neckRep C.ntAtlas (p1csPi1 C j) k η := by
  change Fin 2 at j
  fin_cases j
  · have hn : C.A.node (p1csJA C) = NTSph.comp chain3.k 0 (pt 2) := p1csJA_node C
    refine ⟨?_, funext fun p => ?_⟩
    · change crd k (p1csZ1 η (Sum.inl (pt 2))) = crd k (η (C.A.node (p1csJA C)))
      rw [p1csZ1_inl_pt2, hn]
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (0 : E2) (0 : E2)
      (0 : E2) (p1csZ1 η (holChartInl.symm (expPolar (p.1 + C.A.s0 (p1csJA C), p.2))))) -
        crd k (p1csZ1 η (Sum.inl (pt 2)))) = neckRep C.ntAtlas (p1csJA C) k η p
    rw [tangentCoordChange_self (mem_extChartAt_source _), p1cs_ntAtlas_neckRep, p1csZ1_inl_pt2,
      hn]
    rcases le_or_gt p.1 0 with hp1 | hp1
    · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul, zero_mul]
    congr 2
    rw [C.hA (p1csJA C), hn, p1cs_polar_pt2, p1cs_fold_A, p1cs_fold_A, nodeSec_holChartInl_symm]
    change crd k (p1nsChit _ • p1cgZetaA η _) = _
    rw [p1nsChit_one (le_trans (by norm_num) (p1ns_ht_neck
      (p1cs_neck_norm C (p1csJA C) hp1))), one_smul]
    rfl
  · have hn : C.A.node (p1csJB C) = NTSph.comp chain3.k 1 (pt 2) := p1csJB_node C
    refine ⟨?_, funext fun p => ?_⟩
    · change crd k (p1csZ1 η (Sum.inr (pt 2))) = crd k (η (C.A.node (p1csJB C)))
      rw [p1csZ1_inr_pt2, hn]
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (0 : E2) (0 : E2)
      (0 : E2) (p1csZ1 η (holChartInr.symm (expPolar (p.1 + C.A.s0 (p1csJB C), p.2))))) -
        crd k (p1csZ1 η (Sum.inr (pt 2)))) = neckRep C.ntAtlas (p1csJB C) k η p
    rw [tangentCoordChange_self (mem_extChartAt_source _), p1cs_ntAtlas_neckRep, p1csZ1_inr_pt2,
      hn]
    rcases le_or_gt p.1 0 with hp1 | hp1
    · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul, zero_mul]
    congr 2
    rw [C.hA (p1csJB C), hn, p1cs_polar_pt2, p1cec_fold_ghost (v := 1) (by decide),
      p1cec_fold_ghost (v := 1) (by decide), tangentCoordChange_self (mem_extChartAt_source _),
      nodeSec_holChartInr_symm]
    change crd k (p1csTh1 _ • η _) = _
    rw [p1csTh1_one (le_trans (by norm_num) (p1ns_ht_neck
      (p1cs_neck_norm C (p1csJB C) hp1))), one_smul]

/-- **The transfer at the first node maps the representatives of `η` to those of
`ζ₁' = (χ̃ · Γ η_A, θ · η_B)`.** -/
theorem p1csOp1_isRep {η : Section E2 chain3.X} {v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := C.ntAtlas) η v) :
    IsRep (A := p1csA1E C) (p1csZ1 η) (p1csOp1 C 0 v) :=
  p1csTr_isRep hv (p1csOp1_disc η) (p1csOp1_neck η)

end Rep

end GWMemoir

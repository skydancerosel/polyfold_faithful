import GWMemoir.P1CSmInv3

/-!
# The inverse of the corner chart map into the smooth chart: the transfers back to the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and
Lemma 3.17 (p. 72), for the inverse of the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The inverse builds a section of `chain3` from two sections `ζ₁`, `ζ₂` of `twoSpheres`, the
first written in the atlas `p1csA1` at the first node, the second in the atlas `p1csA2` at the
second node (`GWMemoir.P1CSmTo7`, `GWMemoir.P1CSmTo9`).  With `χ̃ = cut(-1/2, 0)` of the height:

* `p1ciMk fA fB fC`: the section of `chain3` with the components `fA`, `fB`, `fC`;
* `p1ciS1 ζ₁ = (ζ₁ ∘ inl, χ̃ · ζ₁ ∘ inr, 0)` and
  `p1ciS2 ζ₂ = (0, (1 - χ̃) · ζ₂ ∘ inl ∘ r, ζ₂ ∘ inr)` (`r = gwIso_R`);
* **`p1ciTr1`**, **`p1ciTr2`**: block transfers (`GWMemoir.P1CSmInv3`) from the blocks of
  `p1NAtlas (p1csA1 C)` and of the constant atlas of `p1csA2 C` to those of `C.ntAtlas`; the
  disc `i` of `C.A` reads the disc `i + 1` of the atlas at the node, the necks at `A(e₂)`,
  `B(e₂)` (resp. `B(-e₂)`, `C(e₂)`) read the two necks of the atlas at the node, the others
  are `0`;
* **`p1ciTr1_isRep`**, **`p1ciTr2_isRep`**: they map the representatives of `ζ₁`, `ζ₂` to those
  of `p1ciS1 ζ₁`, `p1ciS2 ζ₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Sections of the chain from their components -/

section Mk

/-- **The section of `chain3` with the components `fA`, `fB`, `fC`.** -/
def p1ciMk (fA fB fC : S2 → E2) : Section E2 chain3.X :=
  fun x => Sum.elim fA (Sum.elim fB fC) (show S2 ⊕ (S2 ⊕ S2) from x)

variable (fA fB fC : S2 → E2) (y : S2)

@[simp] lemma p1ciMk_A : p1ciMk fA fB fC (NTSph.comp chain3.k 0 y) = fA y := rfl
@[simp] lemma p1ciMk_B : p1ciMk fA fB fC (NTSph.comp chain3.k 1 y) = fB y := rfl
@[simp] lemma p1ciMk_C : p1ciMk fA fB fC (NTSph.comp chain3.k 2 y) = fC y := rfl

/-- `r` reverses the height. -/
lemma p1nsHt_R (y : S2) : p1nsHt (gwIso_R y) = -p1nsHt y := by
  rw [p1cs_R_eq_rot, p1nsHt_eq, p1nsHt_eq, rotS_coe, ntFlip_apply]
  simp

/-- The neck points at `-e₂`: height `≤ -9/10`. -/
lemma p1ci_ht_neck_neg {w : ℂ} (hw : ‖w‖ ≤ Real.exp (-2 * Real.pi)) :
    p1nsHt (p1csS1.symm w) ≤ -9 / 10 := by
  rw [← p1cs_R_symm, p1nsHt_R]
  linarith [p1ns_ht_neck hw]

/-- The section read from the first node: `(ζ₁ ∘ inl, χ̃ · ζ₁ ∘ inr, 0)`. -/
def p1ciS1 (ζ : Section E2 twoSpheres) : Section E2 chain3.X :=
  p1ciMk (fun y => ζ (Sum.inl y)) (fun y => p1nsChit y • ζ (Sum.inr y)) 0

/-- The section read from the second node: `(0, (1 - χ̃) · ζ₂ ∘ inl ∘ r, ζ₂ ∘ inr)`. -/
def p1ciS2 (ζ : Section E2 twoSpheres) : Section E2 chain3.X :=
  p1ciMk 0 (fun y => (1 - p1nsChit y) • ζ (Sum.inl (gwIso_R y))) fun y => ζ (Sum.inr y)

/-- The sum over the discs of a coefficient supported on the shifted diagonal (the reverse of
`p1cs_sum_succ`). -/
lemma p1ci_sum_succ {n m : ℕ} {F : Type} [AddCommMonoid F] (i : Fin n)
    (g : Fin (n + 1) × Fin m → F) :
    ∑ t : Fin (n + 1) × Fin m, (if t.1.val = i.val + 1 then g t else 0) =
      ∑ l, g (i.succ, l) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.succ (fun b _ hb => by
    refine Finset.sum_eq_zero fun l _ => if_neg fun h => hb (Fin.ext ?_)
    rw [h, Fin.val_succ]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

end Mk

/-! ## 2. The necks of the chain -/

section Necks

variable (C : NTChart chain3 ntCentre3)

/-- **Every neck of `C.A` is one of the four.** -/
lemma p1ci_neck_cases (j : Fin C.A.nn) :
    j = p1csJA C ∨ j = p1csJB C ∨ j = p1csJB' C ∨ j = p1csJC C := by
  rcases p1cec_node_cases C.A j with h | h | h | h
  · exact Or.inl (p1cs_node_injective C (h.trans (p1csJA_node C).symm))
  · exact Or.inr (Or.inl (p1cs_node_injective C (h.trans (p1csJB_node C).symm)))
  · exact Or.inr (Or.inr (Or.inl (p1cs_node_injective C (h.trans (p1csJB'_node C).symm))))
  · exact Or.inr (Or.inr (Or.inr (p1cs_node_injective C (h.trans (p1csJC_node C).symm))))

/-- A section vanishing at the node of a neck and on its points with `s > 0` has vanishing
neck data. -/
lemma p1ci_neck_zero {η : Section E2 chain3.X} (j : Fin C.A.nn) (k : Fin (Module.finrank ℝ E2))
    (h0 : η (C.A.node j) = 0)
    (h1 : ∀ p : ℝ × ℝ, 0 < p.1 → η (chain3.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)) = 0) :
    neckConst C.ntAtlas j k η = 0 ∧ neckRep C.ntAtlas j k η = 0 := by
  refine ⟨by change crd k (η (C.A.node j)) = 0; rw [h0, map_zero], funext fun p => ?_⟩
  rw [p1cs_ntAtlas_neckRep, h0, map_zero, sub_zero, Pi.zero_apply]
  rcases le_or_gt p.1 0 with hp1 | hp1
  · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul]
  · rw [h1 p hp1, map_zero, map_zero, mul_zero]

lemma p1ci_neck_pts_JB' (p : ℝ × ℝ) :
    chain3.X.polar (C.A.hol (p1csJB' C)) (p.1 + C.A.s0 (p1csJB' C), p.2) =
      NTSph.comp chain3.k 1 (p1csS1.symm (expPolar (p.1 + C.A.s0 (p1csJB' C), p.2))) := by
  rw [C.hA (p1csJB' C), p1csJB'_node C, p1cs_polar_neg]

lemma p1ci_neck_pts_JA (p : ℝ × ℝ) :
    chain3.X.polar (C.A.hol (p1csJA C)) (p.1 + C.A.s0 (p1csJA C), p.2) =
      NTSph.comp chain3.k 0 (nodeU_chart.symm (expPolar (p.1 + C.A.s0 (p1csJA C), p.2))) := by
  rw [C.hA (p1csJA C), p1csJA_node C, p1cs_polar_pt2]

lemma p1ci_neck_pts_JB (p : ℝ × ℝ) :
    chain3.X.polar (C.A.hol (p1csJB C)) (p.1 + C.A.s0 (p1csJB C), p.2) =
      NTSph.comp chain3.k 1 (nodeU_chart.symm (expPolar (p.1 + C.A.s0 (p1csJB C), p.2))) := by
  rw [C.hA (p1csJB C), p1csJB_node C, p1cs_polar_pt2]

lemma p1ci_neck_pts_JC (p : ℝ × ℝ) :
    chain3.X.polar (C.A.hol (p1csJC C)) (p.1 + C.A.s0 (p1csJC C), p.2) =
      NTSph.comp chain3.k 2 (nodeU_chart.symm (expPolar (p.1 + C.A.s0 (p1csJC C), p.2))) := by
  rw [C.hA (p1csJC C), p1csJC_node C, p1cs_polar_pt2]

end Necks

/-! ## 3. The transfer from the first node -/

section Tr1

variable (C : NTChart chain3 ntCentre3)

/-- The coefficient of the transfer from the first node on a disc of the chain centred at
`v(z)`: `χ(p) δ_{kl}` on `A`, `χ(p) χ̃(y_p) δ_{kl}` on `B`, `0` on `C`. -/
def p1ciA1c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) : ℝ :=
  if v = 0 then chiP p * (if k = l then 1 else 0)
  else if v = 1 then chiP p * p1nsChit (p1nsDp z ε p) * (if k = l then 1 else 0) else 0

lemma contDiff_p1ciA1c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1ciA1c v z ε k l) := by
  unfold p1ciA1c
  split_ifs
  · exact contDiff_chiP.mul contDiff_const
  · exact contDiff_chiP.mul contDiff_const
  · exact (contDiff_chiP.mul (contMDiff_iff_contDiff.1
      ((contMDiff_p1nsCut _ _).comp (contMDiff_p1nsDp z ε)))).mul contDiff_const
  · exact (contDiff_chiP.mul (contMDiff_iff_contDiff.1
      ((contMDiff_p1nsCut _ _).comp (contMDiff_p1nsDp z ε)))).mul contDiff_const
  · exact contDiff_const

lemma tsupport_p1ciA1c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) : tsupport (p1ciA1c v z ε k l) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1ciA1c
  split_ifs <;> simp [h0]

/-- The source atlas of the transfer from the first node. -/
abbrev p1ciA1 : SectionAtlas (E := E2) twoSpheres p1NFold :=
  p1NAtlas (p1csA1 C) (p1csA1_isStdNeck C)

/-- **The coefficients of the transfer from the first node**: the disc `i` of `C.A` reads the
disc `i + 1` of `p1csA1`. -/
def p1ciA1a (o : SIx C.ntAtlas) (t : SIx (p1ciA1 C)) (p : ℝ × ℝ) : ℝ :=
  if t.1.val = o.1.val + 1 then
    p1ciA1c (NTSph.proj chain3.k (C.A.center o.1)).1 (NTSph.proj chain3.k (C.A.center o.1)).2
      (C.A.ε o.1) o.2 t.2 p
  else 0

lemma contDiff_p1ciA1a (o : SIx C.ntAtlas) (t : SIx (p1ciA1 C)) :
    ContDiff ℝ ∞ (p1ciA1a C o t) := by
  unfold p1ciA1a
  split_ifs
  · exact contDiff_p1ciA1c _ _ _ _ _
  · exact contDiff_const

lemma tsupport_p1ciA1a (o : SIx C.ntAtlas) (t : SIx (p1ciA1 C)) :
    tsupport (p1ciA1a C o t) ⊆ (idCC : ChartChange).K := by
  unfold p1ciA1a
  split_ifs
  · exact tsupport_p1ciA1c _ _ _ _ _
  · refine (closure_mono (fun x hx => absurd rfl hx) : tsupport _ ⊆ closure ∅).trans ?_
    rw [closure_empty]; exact empty_subset _

open Classical in
/-- The necks of `p1csA1` read by the necks of `C.A`: `A(e₂) ↦ 0`, `B(e₂) ↦ 1`. -/
def p1ciPi1 (j : Fin C.ntAtlas.nn) : Option (Fin (p1ciA1 C).nn) :=
  if j = p1csJA C then some (0 : Fin 2) else if j = p1csJB C then some (1 : Fin 2) else none

/-- **The transfer from the first node**, from the blocks of `p1NAtlas (p1csA1 C)` to those of
`C.ntAtlas`. -/
def p1ciTr1 :
    ScOperator (blocks (p1ciA1 C) C.δ C.h0 C.hmono) (blocks C.ntAtlas C.δ C.h0 C.hmono) :=
  p1csTrO (p1ciA1 C) C.ntAtlas C.δ C.h0 C.hmono (fun _ => idCC) (p1ciA1a C) (contDiff_p1ciA1a C)
    (tsupport_p1ciA1a C) (p1ciPi1 C)

variable {C}

/-- The disc identities of the transfer from the first node. -/
theorem p1ciTr1_disc (ζ : Section E2 twoSpheres) (o : SIx C.ntAtlas) (p : ℝ × ℝ) :
    discRep C.ntAtlas o.1 o.2 (p1ciS1 ζ) p =
      ∑ t : SIx (p1ciA1 C),
        p1ciA1a C o t p * discRep (p1ciA1 C) t.1 t.2 ζ ((idCC : ChartChange).ψ p) := by
  change _ = ∑ t : SIx (p1ciA1 C), p1ciA1a C o t p * discRep (p1ciA1 C) t.1 t.2 ζ p
  obtain ⟨i, k⟩ := o
  change Fin C.A.nd at i
  have e : ∀ t : SIx (p1ciA1 C), p1ciA1a C (i, k) t p * discRep (p1ciA1 C) t.1 t.2 ζ p =
      if t.1.val = i.val + 1 then
        p1ciA1c (NTSph.proj chain3.k (C.A.center i)).1 (NTSph.proj chain3.k (C.A.center i)).2
          (C.A.ε i) k t.2 p * discRep (p1ciA1 C) t.1 t.2 ζ p else 0 := fun t => by
    unfold p1ciA1a; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t]
  refine Eq.trans ?_ (p1ci_sum_succ (n := C.A.nd) (m := Module.finrank ℝ E2) i
    (fun t : Fin (C.A.nd + 1) × Fin (Module.finrank ℝ E2) =>
      p1ciA1c (NTSph.proj chain3.k (C.A.center i)).1 (NTSph.proj chain3.k (C.A.center i)).2
        (C.A.ε i) k t.2 p * discRep (p1ciA1 C) t.1 t.2 ζ p)).symm
  obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
  have hcen : (p1csA1 C).center i.succ = p1csC1 v z := p1csA1Ctr_succ C hc
  have heps : (p1csA1 C).ε i.succ = p1csE1 v (C.A.ε i) := p1csA1Eps_succ C hc
  rw [p1cs_ntAtlas_discRep C hc]
  simp only [← hc, NTSph.proj_comp]
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · rw [p1csC1_zero] at hcen
    rw [p1csE1_zero] at heps
    have hA : ∀ l, p1ciA1c 0 z (C.A.ε i) k l p = chiP p * (if k = l then 1 else 0) :=
      fun l => if_pos rfl
    simp only [hA, p1ns_discRep_inl (p1csA1_isStdNeck C) hcen, heps, p1cs_fold_A]
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl)]; ring)
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]
    have := discCut_mul_chiP p
    change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (p1nsDp z (C.A.ε i) p) z
      (p1nsDp z (C.A.ε i) p) (ζ (Sum.inl (p1nsDp z (C.A.ε i) p)))) = _
    linear_combination (-(crd k (tangentCoordChange 𝓘(ℝ, E2) (p1nsDp z (C.A.ε i) p) z
      (p1nsDp z (C.A.ε i) p) (ζ (Sum.inl (p1nsDp z (C.A.ε i) p)))))) * this
  · rw [p1csC1_one] at hcen
    rw [p1csE1_one] at heps
    have hB : ∀ l, p1ciA1c 1 z (C.A.ε i) k l p =
        chiP p * p1nsChit (p1nsDp z (C.A.ε i) p) * (if k = l then 1 else 0) := fun l => by
      rw [p1ciA1c, if_neg (by decide), if_pos rfl]
    simp only [hB, p1ns_discRep_inr (p1csA1_isStdNeck C) hcen, heps,
      p1cec_fold_ghost (v := 1) (by decide)]
    rw [tangentCoordChange_self (mem_extChartAt_source _)]
    change discCut p * crd k (p1nsChit (p1nsDp z (C.A.ε i) p) •
      ζ (Sum.inr (p1nsDp z (C.A.ε i) p))) = _
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl)]; ring)
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, map_smul, smul_eq_mul]
    have := discCut_mul_chiP p
    linear_combination (-(p1nsChit (p1nsDp z (C.A.ε i) p) *
      crd k (ζ (Sum.inr (p1nsDp z (C.A.ε i) p))))) * this
  · have hC : ∀ l, p1ciA1c 2 z (C.A.ε i) k l p = 0 := fun l => by
      rw [p1ciA1c, if_neg (by decide), if_neg (by decide)]
    simp only [hC, zero_mul, Finset.sum_const_zero]
    change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _ (0 : E2)) = 0
    rw [map_zero, map_zero, mul_zero]

/-- The neck identities of the transfer from the first node. -/
theorem p1ciTr1_neck (ζ : Section E2 twoSpheres) (j : Fin C.ntAtlas.nn) (j' : Fin (p1ciA1 C).nn)
    (hj : p1ciPi1 C j = some j') (k : Fin (Module.finrank ℝ E2)) :
    neckConst C.ntAtlas j k (p1ciS1 ζ) = neckConst (p1ciA1 C) j' k ζ ∧
      neckRep C.ntAtlas j k (p1ciS1 ζ) = neckRep (p1ciA1 C) j' k ζ := by
  unfold p1ciPi1 at hj
  split_ifs at hj with h1 h2
  · obtain rfl := Option.some_injective _ hj
    subst h1
    have hn : C.A.node (p1csJA C) = NTSph.comp chain3.k 0 (pt 2) := p1csJA_node C
    refine ⟨?_, funext fun p => ?_⟩
    · change crd k (p1ciS1 ζ (C.A.node (p1csJA C))) = crd k (ζ (Sum.inl (pt 2)))
      rw [hn]; rfl
    change _ = Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (holChartInl.symm (expPolar (p.1 + C.A.s0 (p1csJA C), p.2))))
      (p1NFold (Sum.inl (pt 2)))
      (p1NFold (holChartInl.symm (expPolar (p.1 + C.A.s0 (p1csJA C), p.2))))
      (ζ (holChartInl.symm (expPolar (p.1 + C.A.s0 (p1csJA C), p.2))))) -
        crd k (ζ (Sum.inl (pt 2))))
    rw [p1cs_ntAtlas_neckRep, p1ci_neck_pts_JA, hn, p1cs_fold_A, p1cs_fold_A,
      nodeSec_holChartInl_symm]
    rfl
  · obtain rfl := Option.some_injective _ hj
    subst h2
    have hn : C.A.node (p1csJB C) = NTSph.comp chain3.k 1 (pt 2) := p1csJB_node C
    have hc2 : p1nsChit (pt 2) = 1 := p1nsChit_one (by rw [p1nsHt_pt2]; norm_num)
    refine ⟨?_, funext fun p => ?_⟩
    · change crd k (p1ciS1 ζ (C.A.node (p1csJB C))) = crd k (ζ (Sum.inr (pt 2)))
      rw [hn]
      change crd k (p1nsChit (pt 2) • ζ (Sum.inr (pt 2))) = _
      rw [hc2, one_smul]
    change _ = Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (holChartInr.symm (expPolar (p.1 + C.A.s0 (p1csJB C), p.2))))
      (p1NFold (Sum.inr (pt 2)))
      (p1NFold (holChartInr.symm (expPolar (p.1 + C.A.s0 (p1csJB C), p.2))))
      (ζ (holChartInr.symm (expPolar (p.1 + C.A.s0 (p1csJB C), p.2))))) -
        crd k (ζ (Sum.inr (pt 2))))
    rw [p1cs_ntAtlas_neckRep, p1ci_neck_pts_JB, hn, p1cec_fold_ghost (v := 1) (by decide),
      p1cec_fold_ghost (v := 1) (by decide), nodeSec_holChartInr_symm]
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
      (pt 2 : S2) (pt 2 : S2) (p1nsChit _ • ζ _)) - crd k (p1nsChit (pt 2) • ζ _)) =
      Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
        (pt 2 : S2) (pt 2 : S2) (ζ _)) - _)
    rw [hc2, one_smul]
    rcases le_or_gt p.1 0 with hp1 | hp1
    · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul, zero_mul]
    rw [p1nsChit_one (le_trans (by norm_num) (p1ns_ht_neck
      (p1cs_neck_norm C (p1csJB C) hp1))), one_smul]

/-- The necks of the chain not read from the first node carry no data. -/
theorem p1ciTr1_neck_none (ζ : Section E2 twoSpheres) (j : Fin C.ntAtlas.nn)
    (hj : p1ciPi1 C j = none) (k : Fin (Module.finrank ℝ E2)) :
    neckConst C.ntAtlas j k (p1ciS1 ζ) = 0 ∧ neckRep C.ntAtlas j k (p1ciS1 ζ) = 0 := by
  unfold p1ciPi1 at hj
  split_ifs at hj with h1 h2
  rcases p1ci_neck_cases C j with h | h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · subst h
    have hc : ∀ y : S2, p1nsHt y ≤ -1 / 2 → p1ciS1 ζ (NTSph.comp chain3.k 1 y) = 0 :=
      fun y hy => by
        change p1nsChit y • ζ (Sum.inr y) = 0
        rw [p1nsChit_zero hy, zero_smul]
    refine p1ci_neck_zero C _ k ?_ fun p hp1 => ?_
    · rw [p1csJB'_node C]
      exact hc _ (by rw [p1nsHt_neg_two]; norm_num)
    · rw [p1ci_neck_pts_JB']
      exact hc _ (le_trans (p1ci_ht_neck_neg (p1cs_neck_norm C (p1csJB' C) hp1)) (by norm_num))
  · subst h
    refine p1ci_neck_zero C _ k ?_ fun p _ => ?_
    · rw [p1csJC_node C]; rfl
    · rw [p1ci_neck_pts_JC]; rfl

/-- **The transfer from the first node maps the representatives of `ζ₁` to those of
`p1ciS1 ζ₁`.** -/
theorem p1ciTr1_isRep {ζ : Section E2 twoSpheres} {v : (blocks (p1ciA1 C) C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := p1ciA1 C) ζ v) :
    IsRep (A := C.ntAtlas) (p1ciS1 ζ) (p1ciTr1 C 0 v) :=
  p1csTrO_isRep hv (p1ciTr1_disc ζ) (p1ciTr1_neck ζ) (p1ciTr1_neck_none ζ)

end Tr1

/-! ## 4. The transfer from the second node -/

section Tr2

variable (C : NTChart chain3 ntCentre3)

/-- The coefficient of the transfer from the second node on a disc of the chain centred at
`v(z)`: `0` on `A`, `b(p) (1 - χ̃(y_p)) δ_{kl}` on `B`, `χ(p) δ_{kl}` on `C`. -/
def p1ciA2c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) : ℝ :=
  if v = 1 then gwIso_b p * (1 - p1nsChit (p1nsDp z ε p)) * (if k = l then 1 else 0)
  else if v = 2 then chiP p * (if k = l then 1 else 0) else 0

/-- The change of strip coordinates on a disc of the chain centred at `v(z)`: the rotation
`gwIso_ψ z` on `B`, the identity otherwise. -/
def p1ciD2 (v : Fin (chain3.k + 1)) (z : S2) : ChartChange :=
  if v = 1 then gwIso_cc z else idCC

lemma contDiff_p1ciA2c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1ciA2c v z ε k l) := by
  have hθ : ContDiff ℝ ∞ fun p => 1 - p1nsChit (p1nsDp z ε p) :=
    contDiff_const.sub (contMDiff_iff_contDiff.1
      ((contMDiff_p1nsCut _ _).comp (contMDiff_p1nsDp _ ε)))
  unfold p1ciA2c
  split_ifs
  · exact (gwIso_b_smooth.mul hθ).mul contDiff_const
  · exact (gwIso_b_smooth.mul hθ).mul contDiff_const
  · exact contDiff_chiP.mul contDiff_const
  · exact contDiff_chiP.mul contDiff_const
  · exact contDiff_const

lemma tsupport_p1ciA2c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) : tsupport (p1ciA2c v z ε k l) ⊆ (p1ciD2 v z).K := by
  unfold p1ciD2
  split_ifs with h1
  · refine (closure_mono ?_ : tsupport _ ⊆ tsupport gwIso_b).trans gwIso_b_supp
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    apply hp
    simp [p1ciA2c, h1, h0]
  · refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    apply hp
    unfold p1ciA2c
    rw [if_neg h1]
    split_ifs <;> simp [h0]

/-- The source atlas of the transfer from the second node. -/
abbrev p1ciA2 : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2)) := p1nsCst E2 (p1csA2 C)

/-- The changes of strip coordinates of the transfer from the second node. -/
def p1ciA2D (i : Fin C.ntAtlas.nd) : ChartChange :=
  p1ciD2 (NTSph.proj chain3.k (C.A.center i)).1 (NTSph.proj chain3.k (C.A.center i)).2

/-- **The coefficients of the transfer from the second node**: the disc `i` of `C.A` reads the
disc `i + 1` of `p1csA2`. -/
def p1ciA2a (o : SIx C.ntAtlas) (t : SIx (p1ciA2 C)) (p : ℝ × ℝ) : ℝ :=
  if t.1.val = o.1.val + 1 then
    p1ciA2c (NTSph.proj chain3.k (C.A.center o.1)).1 (NTSph.proj chain3.k (C.A.center o.1)).2
      (C.A.ε o.1) o.2 t.2 p
  else 0

lemma contDiff_p1ciA2a (o : SIx C.ntAtlas) (t : SIx (p1ciA2 C)) :
    ContDiff ℝ ∞ (p1ciA2a C o t) := by
  unfold p1ciA2a
  split_ifs
  · exact contDiff_p1ciA2c _ _ _ _ _
  · exact contDiff_const

lemma tsupport_p1ciA2a (o : SIx C.ntAtlas) (t : SIx (p1ciA2 C)) :
    tsupport (p1ciA2a C o t) ⊆ (p1ciA2D C o.1).K := by
  unfold p1ciA2a
  split_ifs
  · exact tsupport_p1ciA2c _ _ _ _ _
  · refine (closure_mono (fun x hx => absurd rfl hx) : tsupport _ ⊆ closure ∅).trans ?_
    rw [closure_empty]; exact empty_subset _

open Classical in
/-- The necks of `p1csA2` read by the necks of `C.A`: `B(-e₂) ↦ 0`, `C(e₂) ↦ 1`. -/
def p1ciPi2 (j : Fin C.ntAtlas.nn) : Option (Fin (p1ciA2 C).nn) :=
  if j = p1csJB' C then some (0 : Fin 2) else if j = p1csJC C then some (1 : Fin 2) else none

/-- **The transfer from the second node**, from the blocks of the constant atlas of
`p1csA2 C` to those of `C.ntAtlas`. -/
def p1ciTr2 :
    ScOperator (blocks (p1ciA2 C) C.δ C.h0 C.hmono) (blocks C.ntAtlas C.δ C.h0 C.hmono) :=
  p1csTrO (p1ciA2 C) C.ntAtlas C.δ C.h0 C.hmono (p1ciA2D C) (p1ciA2a C) (contDiff_p1ciA2a C)
    (tsupport_p1ciA2a C) (p1ciPi2 C)

variable {C}

/-- The disc identities of the transfer from the second node. -/
theorem p1ciTr2_disc (ζ : Section E2 twoSpheres) (o : SIx C.ntAtlas) (p : ℝ × ℝ) :
    discRep C.ntAtlas o.1 o.2 (p1ciS2 ζ) p =
      ∑ t : SIx (p1ciA2 C),
        p1ciA2a C o t p * discRep (p1ciA2 C) t.1 t.2 ζ ((p1ciA2D C o.1).ψ p) := by
  obtain ⟨i, k⟩ := o
  change Fin C.A.nd at i
  have e : ∀ t : SIx (p1ciA2 C), p1ciA2a C (i, k) t p *
      discRep (p1ciA2 C) t.1 t.2 ζ ((p1ciA2D C i).ψ p) =
      if t.1.val = i.val + 1 then
        p1ciA2c (NTSph.proj chain3.k (C.A.center i)).1 (NTSph.proj chain3.k (C.A.center i)).2
          (C.A.ε i) k t.2 p * discRep (p1ciA2 C) t.1 t.2 ζ ((p1ciA2D C i).ψ p) else 0 :=
    fun t => by unfold p1ciA2a; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t]
  refine Eq.trans ?_ (p1ci_sum_succ (n := C.A.nd) (m := Module.finrank ℝ E2) i
    (fun t : Fin (C.A.nd + 1) × Fin (Module.finrank ℝ E2) =>
      p1ciA2c (NTSph.proj chain3.k (C.A.center i)).1 (NTSph.proj chain3.k (C.A.center i)).2
        (C.A.ε i) k t.2 p * discRep (p1ciA2 C) t.1 t.2 ζ ((p1ciA2D C i).ψ p))).symm
  obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
  have hcen : (p1csA2 C).center i.succ = p1csC2 v z := p1csA2Ctr_succ C hc
  have heps : (p1csA2 C).ε i.succ = p1csE2 v (C.A.ε i) := p1csA2Eps_succ C hc
  have hD : p1ciA2D C i = p1ciD2 v z := by
    simp only [p1ciA2D, ← hc, NTSph.proj_comp]
  have hrep : ∀ l q, discRep (p1ciA2 C) i.succ l ζ q = discCut q *
      crd l (ζ (twoSpheres.discPt ((p1csA2 C).center i.succ) ((p1csA2 C).ε i.succ) q)) :=
    fun l q => p1ns_discRep_cst (A := p1csA2 C) i.succ l ζ q
  rw [p1cs_ntAtlas_discRep C hc]
  simp only [hrep, hD]
  simp only [← hc, NTSph.proj_comp]
  rw [hcen, heps]
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · have hA : ∀ l, p1ciA2c 0 z (C.A.ε i) k l p = 0 := fun l => by
      rw [p1ciA2c, if_neg (by decide), if_neg (by decide)]
    simp only [hA, zero_mul, Finset.sum_const_zero]
    change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _ (0 : E2)) = 0
    rw [map_zero, map_zero, mul_zero]
  · rw [p1csC2_one, p1csE2_one, p1ns_discPt_inl]
    have hB : ∀ l, p1ciA2c 1 z (C.A.ε i) k l p =
        gwIso_b p * (1 - p1nsChit (p1nsDp z (C.A.ε i) p)) * (if k = l then 1 else 0) :=
      fun l => if_pos rfl
    have hDψ : (p1ciD2 1 z).ψ p = gwIso_ψ z p := by
      rw [p1ciD2, if_pos rfl]; rfl
    simp only [hB, hDψ, p1cec_fold_ghost (v := 1) (by decide)]
    rw [tangentCoordChange_self (mem_extChartAt_source _)]
    change discCut p * crd k ((1 - p1nsChit (p1nsDp z (C.A.ε i) p)) •
      ζ (Sum.inl (gwIso_R (p1nsDp z (C.A.ε i) p)))) = _
    rw [p1cs_R_dp']
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl)]; ring)
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, map_smul, smul_eq_mul]
    have h1 := gwIso_b_mul_discCut z p
    have h2 := gwIso_discCut_ψ z p
    rw [h2] at h1
    rw [h2]
    linear_combination (-((1 - p1nsChit (p1nsDp z (C.A.ε i) p)) *
      crd k (ζ (Sum.inl (p1nsDp (gwIso_R z) (C.A.ε i) (gwIso_ψ z p)))))) * h1
  · rw [p1csC2_two, p1csE2_two, p1ns_discPt_inr]
    have hC : ∀ l, p1ciA2c 2 z (C.A.ε i) k l p = chiP p * (if k = l then 1 else 0) :=
      fun l => by rw [p1ciA2c, if_neg (by decide), if_pos rfl]
    have hDψ : (p1ciD2 2 z).ψ p = p := by
      rw [p1ciD2, if_neg (by decide)]; rfl
    simp only [hC, hDψ, p1cec_fold_ghost (v := 2) (by decide)]
    rw [tangentCoordChange_self (mem_extChartAt_source _)]
    change discCut p * crd k (ζ (Sum.inr (p1nsDp z (C.A.ε i) p))) = _
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl)]; ring)
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]
    have := discCut_mul_chiP p
    linear_combination (-(crd k (ζ (Sum.inr (p1nsDp z (C.A.ε i) p))))) * this

/-- The neck identities of the transfer from the second node. -/
theorem p1ciTr2_neck (ζ : Section E2 twoSpheres) (j : Fin C.ntAtlas.nn) (j' : Fin (p1ciA2 C).nn)
    (hj : p1ciPi2 C j = some j') (k : Fin (Module.finrank ℝ E2)) :
    neckConst C.ntAtlas j k (p1ciS2 ζ) = neckConst (p1ciA2 C) j' k ζ ∧
      neckRep C.ntAtlas j k (p1ciS2 ζ) = neckRep (p1ciA2 C) j' k ζ := by
  unfold p1ciPi2 at hj
  split_ifs at hj with h1 h2
  · obtain rfl := Option.some_injective _ hj
    subst h1
    have hn : C.A.node (p1csJB' C) = NTSph.comp chain3.k 1 (-pt 2) := p1csJB'_node C
    have hc2 : 1 - p1nsChit (-pt 2) = 1 := by
      rw [p1nsChit_zero (by rw [p1nsHt_neg_two]; norm_num), sub_zero]
    have hval : p1ciS2 ζ (NTSph.comp chain3.k 1 (-pt 2)) = ζ (Sum.inl (pt 2)) := by
      change (1 - p1nsChit (-pt 2)) • ζ (Sum.inl (gwIso_R (-pt 2))) = _
      rw [hc2, one_smul, gwIso_R_neg_pt2]
    refine ⟨?_, funext fun p => ?_⟩
    · change crd k (p1ciS2 ζ (C.A.node (p1csJB' C))) = crd k (ζ (Sum.inl (pt 2)))
      rw [hn, hval]
    refine Eq.trans ?_ (p1ns_neckRep_cst (A := p1csA2 C) _ k ζ p).symm
    rw [p1cs_ntAtlas_neckRep, p1ci_neck_pts_JB', hn, hval,
      p1cec_fold_ghost (v := 1) (by decide), p1cec_fold_ghost (v := 1) (by decide),
      tangentCoordChange_self (mem_extChartAt_source _)]
    change _ = Real.smoothTransition p.1 * (crd k (ζ (holChartInl.symm
      (expPolar (p.1 + C.A.s0 (p1csJB' C), p.2)))) - crd k (ζ (Sum.inl (pt 2))))
    rw [nodeSec_holChartInl_symm]
    rcases le_or_gt p.1 0 with hp1 | hp1
    · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul, zero_mul]
    have hw := p1cs_neck_norm C (p1csJB' C) hp1
    change Real.smoothTransition p.1 * (crd k ((1 - p1nsChit (p1csS1.symm _)) •
      ζ (Sum.inl (gwIso_R (p1csS1.symm _)))) - _) = _
    rw [p1nsChit_zero (le_trans (p1ci_ht_neck_neg hw) (by norm_num)), sub_zero, one_smul,
      p1cs_R_symm']
  · obtain rfl := Option.some_injective _ hj
    subst h2
    have hn : C.A.node (p1csJC C) = NTSph.comp chain3.k 2 (pt 2) := p1csJC_node C
    refine ⟨?_, funext fun p => ?_⟩
    · change crd k (p1ciS2 ζ (C.A.node (p1csJC C))) = crd k (ζ (Sum.inr (pt 2)))
      rw [hn]; rfl
    refine Eq.trans ?_ (p1ns_neckRep_cst (A := p1csA2 C) _ k ζ p).symm
    rw [p1cs_ntAtlas_neckRep, p1ci_neck_pts_JC, hn,
      p1cec_fold_ghost (v := 2) (by decide), p1cec_fold_ghost (v := 2) (by decide),
      tangentCoordChange_self (mem_extChartAt_source _)]
    change _ = Real.smoothTransition p.1 * (crd k (ζ (holChartInr.symm
      (expPolar (p.1 + C.A.s0 (p1csJC C), p.2)))) - crd k (ζ (Sum.inr (pt 2))))
    rw [nodeSec_holChartInr_symm]
    rfl

/-- The necks of the chain not read from the second node carry no data. -/
theorem p1ciTr2_neck_none (ζ : Section E2 twoSpheres) (j : Fin C.ntAtlas.nn)
    (hj : p1ciPi2 C j = none) (k : Fin (Module.finrank ℝ E2)) :
    neckConst C.ntAtlas j k (p1ciS2 ζ) = 0 ∧ neckRep C.ntAtlas j k (p1ciS2 ζ) = 0 := by
  unfold p1ciPi2 at hj
  split_ifs at hj with h1 h2
  rcases p1ci_neck_cases C j with h | h | h | h
  · subst h
    refine p1ci_neck_zero C _ k ?_ fun p _ => ?_
    · rw [p1csJA_node C]; rfl
    · rw [p1ci_neck_pts_JA]; rfl
  · subst h
    have hc : ∀ y : S2, 0 ≤ p1nsHt y → p1ciS2 ζ (NTSph.comp chain3.k 1 y) = 0 :=
      fun y hy => by
        change (1 - p1nsChit y) • ζ (Sum.inl (gwIso_R y)) = 0
        rw [p1nsChit_one hy, sub_self, zero_smul]
    refine p1ci_neck_zero C _ k ?_ fun p hp1 => ?_
    · rw [p1csJB_node C]
      exact hc _ (by rw [p1nsHt_pt2]; norm_num)
    · rw [p1ci_neck_pts_JB]
      exact hc _ (le_trans (by norm_num) (p1ns_ht_neck (p1cs_neck_norm C (p1csJB C) hp1)))
  · exact absurd h h1
  · exact absurd h h2

/-- **The transfer from the second node maps the representatives of `ζ₂` to those of
`p1ciS2 ζ₂`.** -/
theorem p1ciTr2_isRep {ζ : Section E2 twoSpheres} {v : (blocks (p1ciA2 C) C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := p1ciA2 C) ζ v) :
    IsRep (A := C.ntAtlas) (p1ciS2 ζ) (p1ciTr2 C 0 v) :=
  p1csTrO_isRep hv (p1ciTr2_disc ζ) (p1ciTr2_neck ζ) (p1ciTr2_neck_none ζ)

end Tr2

end GWMemoir

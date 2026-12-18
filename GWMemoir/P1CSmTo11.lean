import GWMemoir.P1CSmTo10

/-!
# The corner charts and the smooth chart: the families of the three inputs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50) and
Lemma 3.17 (p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The section part of `τ_C` is a pointwise function (`p1csXg`, `GWMemoir.P1CSmTo3`) of three
sections of trivial bundles on `S²`: `A(y) = ψ(y') ι η_A(y')` and `Z₁(y) = nodeSec_G a₁ ζ₁ y'` at
`y' = S_{a₁}(Θ_C y)`, and `Z₂(y) = nodeSec_G a₂ ζ₂ (Θ_C y)`.  This file produces, near every
`(a₁⁰, a₂⁰)` with `0 < |a₁⁰|, |a₂⁰| < 1/2`, families of sc-operators from the blocks of the atlas
`C.ntAtlas` of a corner chart to the blocks of an atlas of `sphere3`, in the class `IsScFam n` for
every `n`, which map the representatives of `η` to those of these sections, with `ζ₁`, `ζ₂`
replaced by the sections `ζ₁'`, `ζ₂'` of `GWMemoir.P1CSmTo8`, `GWMemoir.P1CSmTo10` (they agree
where `p1csKE` reads them):

* `p1csOp0`, **`p1csOp0_isRep`**: the transfer of `η` to `ζ₀ = (ψ ι η_A, 0)`, a section of
  `twoSpheres × ℝ³` represented in the constant atlas with the discs and necks of `p1csA1`,
  `ψ = 1 - cut(4/5, 9/10)` (it vanishes near the nodes, so the neck blocks are `0`);
* **`p1cs_exists_Z1Fam`**, **`p1cs_exists_Z2Fam`**, **`p1cs_exists_AFam`**: the three families,
  the families of `GWMemoir.P1CSmTo4` composed with the transfers.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The transfer into `S² × ℝ³` -/

section Op0

/-- **The section of the first sphere in `ℝ³`**: `ζ₀ = (ψ ι η_A, 0)`. -/
def p1csZ0 (η : Section E2 chain3.X) : Section E3 twoSpheres :=
  Sum.elim (fun y => p1nsPsi y • incD y (η (NTSph.comp chain3.k 0 y))) fun _ => 0

/-- The coefficient of the transfer into `ℝ³` on a disc of the chain centred at `v(z)`: on `A`,
`χ(p) ψ(y_p) e_k*(D(φ_z⁻¹)(φ_z y_p) e_l)`; `0` on `B` and `C`. -/
def p1csA0c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ) (k : Fin (Module.finrank ℝ E3))
    (l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  if v = 0 then chiP p * p1nsPsi (p1nsDp z ε p) *
    crd k (fderiv ℝ (chartInv z) (p1nsPl z ε p) (Module.finBasis ℝ E2 l)) else 0

lemma contDiff_p1csA0c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k : Fin (Module.finrank ℝ E3)) (l : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1csA0c v z ε k l) := by
  unfold p1csA0c
  split_ifs
  · have hψd : ContDiff ℝ ∞ fun p => p1nsPsi (p1nsDp z ε p) :=
      contMDiff_iff_contDiff.1 ((p1nsCutS' (4 / 5) (9 / 10)).contMDiff.comp
        (contMDiff_p1nsDp z ε))
    exact (contDiff_chiP.mul hψd).mul (p1ns_contDiff_dchart z _ k l)
  · exact contDiff_const

lemma tsupport_p1csA0c (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ)
    (k : Fin (Module.finrank ℝ E3)) (l : Fin (Module.finrank ℝ E2)) :
    tsupport (p1csA0c v z ε k l) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1csA0c
  split_ifs <;> simp [h0]

variable (C : NTChart chain3 ntCentre3)

/-- The constant atlas with values in `ℝ³` with the discs and necks of `p1csA1`. -/
abbrev p1csA0E : SectionAtlas (E := E3) twoSpheres (fun _ => (0 : E3)) := p1nsCst E3 (p1csA1 C)

/-- The coefficients of the transfer into `ℝ³`: the disc `i + 1` of `p1csA1` reads the disc `i`
of `C.A`. -/
def p1csA0a (o : SIx (p1csA0E C)) (t : SIx C.ntAtlas) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val + 1 then
    p1csA0c (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
      (C.A.ε t.1) o.2 t.2 p
  else 0

lemma contDiff_p1csA0a (o : SIx (p1csA0E C)) (t : SIx C.ntAtlas) :
    ContDiff ℝ ∞ (p1csA0a C o t) := by
  unfold p1csA0a
  split_ifs
  · exact contDiff_p1csA0c _ _ _ _ _
  · exact contDiff_const

lemma tsupport_p1csA0a (o : SIx (p1csA0E C)) (t : SIx C.ntAtlas) :
    tsupport (p1csA0a C o t) ⊆ KP := by
  unfold p1csA0a
  split_ifs
  · exact tsupport_p1csA0c _ _ _ _ _
  · refine (closure_mono (fun x hx => absurd rfl hx) : tsupport _ ⊆ closure ∅).trans ?_
    rw [closure_empty]; exact empty_subset _

/-- **The transfer into `ℝ³`**, from the blocks of `C.ntAtlas` to those of `p1csA0E C`, `0` on
the necks. -/
def p1csOp0 :
    ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks (p1csA0E C) C.δ C.h0 C.hmono) :=
  p1nsMul C.δ C.h0 C.hmono (p1csA0a C) (contDiff_p1csA0a C) (tsupport_p1csA0a C)

variable {C}

lemma p1nsPsi_pt2 : p1nsPsi (pt 2) = 0 :=
  p1nsPsi_eq_zero (by rw [p1nsHt_pt2]; norm_num)

/-- `ζ₀` vanishes at the two copies of `e₂`. -/
lemma p1csZ0_node (η : Section E2 chain3.X) (j : Fin 2) : p1csZ0 η (p1csNd j) = 0 := by
  fin_cases j
  · change p1nsPsi (pt 2) • _ = (0 : E3)
    rw [p1nsPsi_pt2, zero_smul]
  · rfl

/-- The disc identities of the transfer into `ℝ³`. -/
theorem p1csOp0_disc (η : Section E2 chain3.X) (o : SIx (p1csA0E C)) (p : ℝ × ℝ) :
    discRep (p1csA0E C) o.1 o.2 (p1csZ0 η) p =
      ∑ t : SIx C.ntAtlas, p1csA0a C o t p * discRep C.ntAtlas t.1 t.2 η p := by
  rw [p1ns_discRep_cst]
  obtain ⟨i, k⟩ := o
  change Fin (C.A.nd + 1) at i
  have e : ∀ t : SIx C.ntAtlas, p1csA0a C (i, k) t p * discRep C.ntAtlas t.1 t.2 η p =
      if i.val = t.1.val + 1 then
        p1csA0c (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
          (C.A.ε t.1) k t.2 p * discRep C.ntAtlas t.1 t.2 η p else 0 := fun t => by
    unfold p1csA0a; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t]
  have hzero : ∀ y : S2, discCut p * crd k (p1csZ0 η (Sum.inr y)) = 0 := fun y => by
    change discCut p * crd k (0 : E3) = 0
    rw [map_zero, mul_zero]
  induction i using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_zero fun t _ => if_neg (by simp)]
    change discCut p * crd k (p1csZ0 η (twoSpheres.discPt (Sum.inr (-pt 2) : S22) (1 / 4) p)) = 0
    rw [p1cs_discPt_extra]
    exact hzero _
  | succ i =>
    refine Eq.trans ?_ (p1cs_sum_succ (n := C.A.nd) (m := Module.finrank ℝ E2) i
      (fun t : Fin C.A.nd × Fin (Module.finrank ℝ E2) =>
        p1csA0c (NTSph.proj chain3.k (C.A.center t.1)).1 (NTSph.proj chain3.k (C.A.center t.1)).2
          (C.A.ε t.1) k t.2 p * discRep C.ntAtlas t.1 t.2 η p)).symm
    obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    have hcen : (p1csA1 C).center i.succ = p1csC1 v z := p1csA1Ctr_succ C hc
    have heps : (p1csA1 C).ε i.succ = p1csE1 v (C.A.ε i) := p1csA1Eps_succ C hc
    simp only [p1cs_ntAtlas_discRep C hc]
    simp only [← hc, NTSph.proj_comp]
    rw [hcen, heps]
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · rw [p1csC1_zero, p1csE1_zero, p1ns_discPt_inl]
      have hA : ∀ l, p1csA0c 0 z (C.A.ε i) k l p = chiP p * p1nsPsi (p1nsDp z (C.A.ε i) p) *
          crd k (fderiv ℝ (chartInv z) (p1nsPl z (C.A.ε i) p) (Module.finBasis ℝ E2 l)) :=
        fun l => if_pos rfl
      simp only [hA, p1cs_fold_A]
      change discCut p * crd k (p1nsPsi (p1nsDp z (C.A.ε i) p) • incD (p1nsDp z (C.A.ε i) p)
        (η (NTSph.comp chain3.k 0 (p1nsDp z (C.A.ε i) p)))) = _
      set x : S2 := p1nsDp z (C.A.ε i) p with hx
      have e1 : ∀ l, chiP p * p1nsPsi x * crd k (fderiv ℝ (chartInv z) (p1nsPl z (C.A.ε i) p)
          (Module.finBasis ℝ E2 l)) * (discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) x z x
            (η (NTSph.comp chain3.k 0 x)))) = discCut p * p1nsPsi x * (crd k (fderiv ℝ
              (chartInv z) (p1nsPl z (C.A.ε i) p) (Module.finBasis ℝ E2 l)) *
                crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (η (NTSph.comp chain3.k 0 x)))) :=
        fun l => by
          have := discCut_mul_chiP p
          calc _ = (discCut p * chiP p) * p1nsPsi x * (crd k (fderiv ℝ (chartInv z)
                (p1nsPl z (C.A.ε i) p) (Module.finBasis ℝ E2 l)) *
                  crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (η (NTSph.comp chain3.k 0 x)))) := by
                ring
            _ = _ := by rw [this]
      simp only [e1, ← Finset.mul_sum]
      erw [p1ns_sum_crd]
      have hxs : x ∈ (extChartAt 𝓘(ℝ, E2) z).source := p1nsDp_mem_source z _ p
      have e2 : incD x (tangentCoordChange 𝓘(ℝ, E2) z x x
          (tangentCoordChange 𝓘(ℝ, E2) x z x (η (NTSph.comp chain3.k 0 x)))) =
          fderiv ℝ (chartInv z) (p1nsPl z (C.A.ε i) p)
            (tangentCoordChange 𝓘(ℝ, E2) x z x (η (NTSph.comp chain3.k 0 x))) :=
        incD_tcc z (p1nsPl z (C.A.ε i) p) _
      rw [← e2, tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hxs⟩,
        mem_extChartAt_source x⟩, tangentCoordChange_self (mem_extChartAt_source x), map_smul,
        smul_eq_mul]
      ring
    · rw [p1csC1_one, p1csE1_one, p1ns_discPt_inr, hzero]
      have hB : ∀ l, p1csA0c 1 z (C.A.ε i) k l p = 0 := fun l => if_neg (by decide)
      simp only [hB, zero_mul, Finset.sum_const_zero]
    · rw [p1csC1_two, p1csE1_two, p1ns_discPt_inr, hzero]
      have hB : ∀ l, p1csA0c 2 z (C.A.ε i) k l p = 0 := fun l => if_neg (by decide)
      simp only [hB, zero_mul, Finset.sum_const_zero]

/-- **The transfer into `ℝ³` maps the representatives of `η` to those of `ζ₀ = (ψ ι η_A, 0)`.** -/
theorem p1csOp0_isRep {η : Section E2 chain3.X} {v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := C.ntAtlas) η v) :
    IsRep (A := p1csA0E C) (p1csZ0 η) (p1csOp0 C 0 v) := by
  refine ⟨fun i k => ?_, fun j k => ?_⟩
  · filter_upwards [coeFn_p1nsMul (A := C.ntAtlas) (A' := p1csA0E C) (p1csA0a C)
      (contDiff_p1csA0a C) (tsupport_p1csA0a C) v (i, k),
      ae_all_iff.2 fun t : SIx C.ntAtlas => hv.1 t.1 t.2] with p h1 h2
    change (H.val ((p1csOp0 C 0 v).1 (i, k)) : ℝ × ℝ → ℝ) p = _
    change (H.val ((p1nsMul C.δ C.h0 C.hmono (p1csA0a C) (contDiff_p1csA0a C)
      (tsupport_p1csA0a C) 0 v).1 (i, k)) : ℝ × ℝ → ℝ) p = _
    rw [h1, p1csOp0_disc η (i, k) p]
    simp only [discBlock] at h2
    simp only [h2]
  · have hneck : neckBlock (p1csOp0 C 0 v) j k = (0, 0) := by
      change (p1nsMul C.δ C.h0 C.hmono (p1csA0a C) (contDiff_p1csA0a C)
        (tsupport_p1csA0a C) 0 v).2 (j, k) = (0, 0)
      rw [p1nsMul_neck (A := C.ntAtlas) (A' := p1csA0E C) (δ := C.δ) (h0 := C.h0)
        (hmono := C.hmono) (p1csA0a C) (contDiff_p1csA0a C) (tsupport_p1csA0a C) v]
      rfl
    have hnode : p1csZ0 η ((p1csA0E C).node j) = 0 := p1csZ0_node η j
    rw [hneck]
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) = crd k (p1csZ0 η ((p1csA0E C).node j))
      rw [hnode, map_zero]
    · have e0 : H.val (0 : H 3 (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) = 0 :=
        map_zero (valCLM 3 (Neck.δ_nonneg C.δ C.h0 C.hmono 0))
      change (H.val (0 : H 3 (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      rw [e0]
      filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with p hp
      rw [hp, p1ns_neckRep_cst, hnode, map_zero, sub_zero, Pi.zero_apply]
      rcases le_or_gt p.1 0 with hp1 | hp1
      · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul]
      · change Fin 2 at j
        fin_cases j
        · have hn := p1cs_neck_norm C (p1csJA C) hp1
          change _ = Real.smoothTransition p.1 * crd k (p1csZ0 η
            (holChartInl.symm (expPolar (p.1 + C.A.s0 (p1csJA C), p.2))))
          rw [nodeSec_holChartInl_symm]
          change _ = Real.smoothTransition p.1 * crd k (p1nsPsi _ • _)
          rw [p1nsPsi_eq_zero (p1ns_ht_neck hn), zero_smul, map_zero, mul_zero]
        · change _ = Real.smoothTransition p.1 * crd k (p1csZ0 η
            (holChartInr.symm (expPolar (p.1 + C.A.s0 (p1csJB C), p.2))))
          rw [nodeSec_holChartInr_symm]
          change _ = Real.smoothTransition p.1 * crd k (0 : E3)
          rw [map_zero, mul_zero]

end Op0

/-! ## 2. The three families -/

section Fam

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E2 Q'] [IsManifold 𝓘(ℝ, E2) ∞ Q']
  {q' : Q'} (As : SectionAtlas (E := E2) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Q3 : Type} [TopologicalSpace Q3] [ChartedSpace E3 Q3] [IsManifold 𝓘(ℝ, E3) ∞ Q3]
  {q3 : Q3} (As3 : SectionAtlas (E := E3) sphere3 (fun _ => q3))
  (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3))

/-- **The family of the first neck**: near every `(a₁⁰, a₂⁰)`, a family `Z₁(a₁, a₂)` from the
blocks of `C.ntAtlas` to those of `As`, in the class `IsScFam n` for every `n`, mapping the
representatives of a continuous matching `η` to those of
`y ↦ nodeSec_G a₁ ζ₁' (S_{a₁}(Θ_C y))`. -/
theorem p1cs_exists_Z1Fam {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ Z : ℂ × ℂ → ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks As δs h0s hmonos) B
          Z) ∧
        ∀ q ∈ B, ∀ (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0) (η : Section E2 chain3.X),
          IsRep (A := C.ntAtlas) η v → IsContSection ntCentre3.fold η →
            IsMatchingSection chain3.X η →
            IsRep (A := As) (fun y => nodeSec_G stdCutoff q.1 (p1csZ1 η)
              (p1tsS q.1 (p1csTh τ q.2 y))) (Z q 0 v) := by
  obtain ⟨B, hBo, haB, hBΛ, Z, hZ, hZr⟩ := p1cs_exists_z1Fam As δs h0s hmonos (p1csA1E C) C.δ
    C.h0 C.hmono τ (p1nsCst_isStdNeck (p1csA1_isStdNeck C))
    (p1nsCst_glueCharts (p1csA1_glueCharts C)) ha₁ ha₂
  refine ⟨B, hBo, haB, hBΛ, fun q => (Z q).comp (p1csOp1 C), fun n =>
    IsScFam.comp hBo (hZ n) (isScFam_const n B (p1csOp1 C)), fun q hq v η hr hc hm => ?_⟩
  rw [ScOperator.comp_apply]
  exact hZr q hq _ _ (p1csOp1_isRep hr) (p1csZ1_continuous hc) (p1csZ1_matching hm)

/-- **The family of the second neck**: near every `(a₁⁰, a₂⁰)`, a family `Z₂(a₁, a₂)` mapping the
representatives of a continuous matching `η` to those of `y ↦ nodeSec_G a₂ ζ₂' (Θ_C y)`. -/
theorem p1cs_exists_Z2Fam {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ Z : ℂ × ℂ → ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks As δs h0s hmonos) B
          Z) ∧
        ∀ q ∈ B, ∀ (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0) (η : Section E2 chain3.X),
          IsRep (A := C.ntAtlas) η v → IsContSection ntCentre3.fold η →
            IsMatchingSection chain3.X η →
            IsRep (A := As) (fun y => nodeSec_G stdCutoff q.2 (p1csZ2 η) (p1csTh τ q.2 y))
              (Z q 0 v) := by
  obtain ⟨B, hBo, haB, hBΛ, Z, hZ, hZr⟩ := p1cs_exists_z2Fam As δs h0s hmonos (p1csA2E C) C.δ
    C.h0 C.hmono τ (p1nsCst_isStdNeck (p1csA2_isStdNeck C))
    (p1nsCst_glueCharts (p1csA2_glueCharts C)) ha₁ ha₂
  refine ⟨B, hBo, haB, hBΛ, fun q => (Z q).comp (p1csOp2 C), fun n =>
    IsScFam.comp hBo (hZ n) (isScFam_const n B (p1csOp2 C)), fun q hq v η hr hc hm => ?_⟩
  rw [ScOperator.comp_apply]
  exact hZr q hq _ _ (p1csOp2_isRep hr) (p1csZ2_continuous hc) (p1csZ2_matching hm)

/-- **The family of the main sphere**: near every `(a₁⁰, a₂⁰)`, a family `A(a₁, a₂)` from the
blocks of `C.ntAtlas` to those of an atlas of `sphere3` with values in `ℝ³`, mapping the
representatives of `η` to those of `y ↦ φ(y') ψ(y') ι η_A(y')`, `y' = S_{a₁}(Θ_C y)`, for every
smooth `φ` vanishing near `e₂`. -/
theorem p1cs_exists_AFam (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0)
    {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ Ac : ℂ × ℂ → ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks As3 δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks As3 δs h0s hmonos)
          B Ac) ∧
        ∀ q ∈ B, ∀ (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0) (η : Section E2 chain3.X),
          IsRep (A := C.ntAtlas) η v →
            IsRep (A := As3) (fun y => φ (p1tsS q.1 (p1csTh τ q.2 y)) •
              p1csZ0 η (Sum.inl (p1tsS q.1 (p1csTh τ q.2 y)))) (Ac q 0 v) := by
  obtain ⟨B, hBo, haB, hBΛ, Ac, hAc, hAcr⟩ := p1cs_exists_aFam As3 δs h0s hmonos (p1csA0E C)
    C.δ C.h0 C.hmono τ (p1nsCst_isStdNeck (p1csA1_isStdNeck C))
    (p1nsCst_glueCharts (p1csA1_glueCharts C)) φ hφ ha₁ ha₂
  refine ⟨B, hBo, haB, hBΛ, fun q => (Ac q).comp (p1csOp0 C), fun n =>
    IsScFam.comp hBo (hAc n) (isScFam_const n B (p1csOp0 C)), fun q hq v η hr => ?_⟩
  rw [ScOperator.comp_apply]
  have h := hAcr q hq _ _ (p1csOp0_isRep hr)
  have e : p1csZ0 η (Sum.inl (pt 2)) = 0 := p1csZ0_node η 0
  simp only [e, smul_zero, add_zero] at h
  exact h

end Fam

end GWMemoir

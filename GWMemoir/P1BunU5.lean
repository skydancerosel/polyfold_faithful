import GWMemoir.P1BunU4

/-!
# The operators between the fibres of a corner chart and of its charts on two spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52) and §5.1 (pp. 135–147).

With `θ` the cut-off which is `1` at height `≥ -1/2` and `0` at height `≤ -9/10`:

* `p1bucI1 F = (F_A, θ F_B)`, `p1bucI2 F = U (θ r^*F_B, F_C)`, `p1bucI3 F = U (F_C, θ r^*F_B)`;
* `p1bucO1 μ = (μ₁, θ μ₂, 0)`, `p1bucO2 μ = (0, r^*(θ Q μ₁), μ₂)`,
  `p1bucO3 μ = (0, r^*(θ μ₂), Q μ₁)`;
* **`p1buc5_in1`, `p1buc5_in2`, `p1buc5_in3`, `p1buc5_out1`, `p1buc5_out2`, `p1buc5_out3`**: they are
  represented by sc-operators between the fibres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (scCodRestrict)

noncomputable section

namespace GWMemoir

local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. The maps -/

/-- `F ↦ (F_A, θ F_B)`. -/
abbrev p1bucI1 (F : Form E2 chain3.X) : Form E2 twoSpheres := p1bvR1 F

/-- `F ↦ (θ r^*F_B, F_C)`. -/
def p1bucR2 (F : Form E2 chain3.X) : Form E2 twoSpheres :=
  p1byTwo (zwM p1csTh1 (p1byRot (p1byCmp 1 F))) (p1byCmp 2 F)

/-- `F ↦ (F_C, θ r^*F_B)`. -/
def p1bucR3 (F : Form E2 chain3.X) : Form E2 twoSpheres := p1bucSf (p1bucR2 F)

/-- `μ ↦ (0, r^*(θ μ₁), μ₂)`. -/
def p1bucS2 (μ : Form E2 twoSpheres) : Form E2 chain3.X :=
  p1byMk 0 (p1byRot (zwM p1csTh1 (p1byL μ))) (p1byR μ)

def p1bucI2 (F : Form E2 chain3.X) : Form E2 twoSpheres := p1bvUf (p1bucR2 F)
def p1bucI3 (F : Form E2 chain3.X) : Form E2 twoSpheres := p1bvUf (p1bucR3 F)
abbrev p1bucO1 (μ : Form E2 twoSpheres) : Form E2 chain3.X := p1bvS1 μ
def p1bucO2 (μ : Form E2 twoSpheres) : Form E2 chain3.X := p1bucS2 (p1bvQf μ)
def p1bucO3 (μ : Form E2 twoSpheres) : Form E2 chain3.X := p1bucS2 (p1bucSf (p1bvQf μ))

/-! ## 2. The operators at the second node -/

section Two

variable (C : NTChart chain3 ntCentre3)

set_option hygiene false in
local notation "B3" => fibreBlocks C.ntAtlas C.δ C.h0 C.hmono
set_option hygiene false in
local notation "B2" => fibreBlocks (p1csA2E C) C.δ C.h0 C.hmono

lemma p1buc5_extra (d : Fin 2) (k : NN) (ζ : Form E2 sphere3) (p : ℝ × ℝ) :
    p1bvsD (-pt 2) (1 / 4) d k (zwM p1csTh1 ζ) p = 0 := p1bvR1_extra d k ζ p

theorem p1buc5_R2 : ∃ T : ScOperator (B3) (B2),
    ∀ (F : Form E2 chain3.X) (x : (B3) 0), IsFormRep (A := C.ntAtlas) F x →
      IsFormRep (A := p1csA2E C) (p1bucR2 F) (T 0 x) := by
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (A := C.ntAtlas) (A' := p1csA2E C)
    (fun i => ?_) (fun j => ?_)
  · change Fin (C.A.nd + 1) at i
    induction i using Fin.cases with
    | zero => exact Or.inl fun F d k p => (p1bvA2_rep_zero C d k _ p).trans (p1buc5_extra d k _ p)
    | succ i =>
      obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
      rcases p1cec_fin3 v with rfl | rfl | rfl
      · exact Or.inl fun F d k p => (p1bvA2_rep_two C hc d k _ p).trans (p1buc5_extra d k _ p)
      · refine p1bvDisc_rot (A := C.ntAtlas) i (gwIso_R z)
          (p1bv_cd_dp (contMDiff_p1nsCut (-9 / 10) (-1 / 2)) (gwIso_R z) (C.A.ε i))
          fun F d k p => ?_
        refine (p1bvA2_rep_inl C hc d k _ p).trans ?_
        simp only [p1buc4_dgh C (show (1 : Fin (chain3.k + 1)) ≠ 0 by decide) hc]
        refine (p1bvsD_mul (gwIso_R z) _ d k p1csTh1 _ p).trans ?_
        rw [p1bvsD_rot, gwIso_R_R]
      · refine p1bvDisc_id (A := C.ntAtlas) i (G := fun _ => 1) contDiff_const fun F d k p => ?_
        refine (p1bvA2_rep_inr C hc d k _ p).trans ?_
        rw [p1buc4_dgh C (by decide) hc, one_mul]
        rfl
  · change Fin 2 at j
    fin_cases j
    · refine Or.inr ⟨p1csJB' C, fun F k q => (p1bvA2_neck0 C k _ q).trans ?_⟩
      rw [p1buc4_nB']
      refine (p1bvsN_mul (C.hs0 _) k (c := 1) (fun y hy => ?_) _ q).trans (one_mul _)
      exact p1csTh1_one (by linarith)
    · refine Or.inr ⟨p1csJC C, fun F k q => (p1bvA2_neck1 C k _ q).trans ?_⟩
      rw [p1buc4_nC]
      rfl

lemma p1buc5_Tw0 {ξ : Form E2 chain3.X} (h : p1byCmp 0 ξ = 0) (q : S2) :
    p1byCmp 0 (p1bucTw ntCentre3 q ξ) = 0 := funext fun z : S2 => by
  rw [p1buc4_Tw_main, h]
  exact ContinuousLinearMap.comp_zero _

lemma p1buc5_dA0 {i : Fin C.A.nd} {z : S2} (hc : NTSph.comp chain3.k 0 z = C.A.center i)
    (d : Fin 2) (k : NN) {ξ : Form E2 chain3.X} (h : p1byCmp 0 ξ = 0) (p : ℝ × ℝ) :
    formDiscRep C.ntAtlas i d k ξ p = 0 := by
  rw [p1buc4_disc, p1bv_discRep_chain C.A hc, p1buc5_Tw0 h, p1bvsD_zero]

lemma p1buc5_nA0 (k : NN) {ξ : Form E2 chain3.X} (h : p1byCmp 0 ξ = 0) (q : ℝ × ℝ) :
    formNeckRep C.ntAtlas (p1csJA C) k ξ q = 0 := by
  rw [p1buc4_neck, p1bv_neckRep_JA, p1buc5_Tw0 h, p1bvsN_zero]

theorem p1buc5_S2 : ∃ T : ScOperator (B2) (B3),
    ∀ (μ : Form E2 twoSpheres) (x : (B2) 0), IsFormRep (A := p1csA2E C) μ x →
      IsFormRep (A := C.ntAtlas) (p1bucS2 μ) (T 0 x) := by
  have hrr : ∀ μ : Form E2 twoSpheres, p1byCmp 1 (p1bucS2 μ) =
      zwM (p1csTh1 ∘ gwIso_R) (p1byRot (p1byL μ)) := fun μ => p1bv_rot_mul _ _
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (A := p1csA2E C) (A' := C.ntAtlas)
    (fun i => ?_) (fun j => ?_)
  · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · exact Or.inl fun F d k p => p1buc5_dA0 C hc d k rfl p
    · refine p1bvDisc_rot (A := p1csA2E C) (Fin.succ i : Fin (C.A.nd + 1)) z
        (p1bv_cd_dp ((contMDiff_p1nsCut (-9 / 10) (-1 / 2)).comp gwIso_R.contMDiff) z (C.A.ε i))
        fun F d k p => ?_
      refine (p1buc4_dgh C (by decide) hc d k _ p).trans ?_
      rw [hrr]
      refine (p1bvsD_mul z _ d k (p1csTh1 ∘ gwIso_R) _ p).trans ?_
      rw [p1bvsD_rot]
      exact congrArg _ (Finset.sum_congr rfl fun e _ =>
        congrArg _ (p1bvA2_rep_inl C hc e k F _).symm)
    · refine p1bvDisc_id (A := p1csA2E C) (Fin.succ i : Fin (C.A.nd + 1)) (G := fun _ => 1)
        contDiff_const fun F d k p => ?_
      refine (p1buc4_dgh C (by decide) hc d k _ p).trans ?_
      rw [one_mul]
      exact (p1bvA2_rep_inr C hc d k F p).symm
  · rcases p1bv_neck_cases C j with rfl | rfl | rfl | rfl
    · exact Or.inl fun F k q => p1buc5_nA0 C k rfl q
    · refine Or.inl fun F k q => (p1buc4_nB C k _ q).trans ?_
      rw [hrr]
      refine (p1bvsN_mul (C.hs0 _) k (c := 0) (fun y hy => ?_) _ q).trans (zero_mul _)
      exact p1csTh1_zero (by rw [p1bv_ht_R]; linarith)
    · refine Or.inr ⟨(0 : Fin 2), fun F k q => (p1buc4_nB' C k _ q).trans ?_⟩
      refine Eq.trans ?_ (p1bvA2_neck0 C k F q).symm
      rw [show p1byRot (p1byCmp 1 (p1bucS2 F)) = zwM p1csTh1 (p1byL F) from p1byRot_rot _]
      refine (p1bvsN_mul (C.hs0 _) k (c := 1) (fun y hy => ?_) _ q).trans (one_mul _)
      exact p1csTh1_one (by linarith)
    · exact Or.inr ⟨(1 : Fin 2), fun F k q => (p1buc4_nC C k _ q).trans
        (p1bvA2_neck1 C k F q).symm⟩

end Two

/-! ## 3. Anti-linear forms -/

section Anti

local notation "AL" => sphere3.antiLinearForms p1bvJ0 (0 : E2)

lemma p1buc5_rot_anti {ξ : Form E2 sphere3} (h : ∀ w : S2, w ≠ pt 2 → ξ w ∈ (AL) w)
    (w : S2) (_ : w ≠ pt 2) (hw' : w ≠ -pt 2) : p1byRot (zwM p1csTh1 ξ) w ∈ (AL) w :=
  p1bvc_rot_anti (Submodule.smul_mem _ _ (h _ (p1bvc_R_ne' hw')))

lemma p1buc5_I1_anti {F : Form E2 chain3.X} (h : IsAntiOff jStd chain3.X ntCentre3.fold F) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bucI1 F : Form E2 sphTree2.X) := by
  obtain ⟨h0, h1, -⟩ := p1bvc_anti3.1 h
  refine p1bvc_anti2.2 ⟨h0, fun w hw => ?_⟩
  change p1csTh1 w • p1byCmp 1 F w ∈ _
  by_cases hw' : w = -pt 2
  · rw [hw', p1csTh1_zero (by rw [← gwIso_R_pt2, p1bv_ht_R, p1nsHt_pt2]; norm_num), zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (h1 w hw hw')

lemma p1buc5_O1_anti {μ : Form E2 twoSpheres}
    (h : IsAntiOff jStd sphTree2.X ntCentre2.fold (μ : Form E2 sphTree2.X)) :
    IsAntiOff jStd chain3.X ntCentre3.fold (p1bucO1 μ) := by
  obtain ⟨h0, h1⟩ := p1bvc_anti2.1 h
  exact p1bvc_anti3.2 ⟨h0, fun w hw _ => Submodule.smul_mem _ _ (h1 w hw),
    fun w _ => Submodule.zero_mem _⟩

lemma p1buc5_R2_mem {F : Form E2 chain3.X} (h : IsAntiOff jStd chain3.X ntCentre3.fold F) :
    (∀ z : S2, z ≠ pt 2 → p1byL (p1bucR2 F) z ∈ (AL) z) ∧
      ∀ w : S2, w ≠ pt 2 → p1byR (p1bucR2 F) w ∈ (AL) w := by
  obtain ⟨-, h1, h2⟩ := p1bvc_anti3.1 h
  refine ⟨fun w hw => ?_, h2⟩
  change p1csTh1 w • p1byRot (p1byCmp 1 F) w ∈ _
  by_cases hw' : w = -pt 2
  · rw [hw', p1csTh1_zero (by rw [← gwIso_R_pt2, p1bv_ht_R, p1nsHt_pt2]; norm_num), zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _
      (p1bvc_rot_anti (h1 _ (p1bvc_R_ne' hw') (p1bvc_R_ne hw)))

lemma p1buc5_I2_anti {F : Form E2 chain3.X} (h : IsAntiOff jStd chain3.X ntCentre3.fold F) :
    IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) (p1bucR2 F) :=
  p1bvc_anti2c (p1buc5_R2_mem h).1 (p1buc5_R2_mem h).2

lemma p1buc5_I3_anti {F : Form E2 chain3.X} (h : IsAntiOff jStd chain3.X ntCentre3.fold F) :
    IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) (p1bucR3 F) :=
  p1bvc_anti2c (p1buc5_R2_mem h).2 (p1buc5_R2_mem h).1

lemma p1buc5_Q_mem {μ : Form E2 twoSpheres}
    (h : IsAntiOff jStd sphTree2.X ntCentre2.fold (μ : Form E2 sphTree2.X)) :
    (∀ z : S2, z ≠ pt 2 → p1byL (p1bvQf μ) z ∈ (AL) z) ∧
      ∀ w : S2, w ≠ pt 2 → p1byR (p1bvQf μ) w ∈ (AL) w := by
  have hq := p1bvQf_anti h
  refine ⟨fun z hz => hq (Sum.inl z : S2 ⊕ S2) (zx_off_nodes (b := true) hz),
    fun z hz => hq (Sum.inr z : S2 ⊕ S2) (zx_off_nodes (b := false) hz)⟩

lemma p1buc5_S2_anti {μ : Form E2 twoSpheres} (h1 : ∀ z : S2, z ≠ pt 2 → p1byL μ z ∈ (AL) z)
    (h2 : ∀ w : S2, w ≠ pt 2 → p1byR μ w ∈ (AL) w) :
    IsAntiOff jStd chain3.X ntCentre3.fold (p1bucS2 μ) :=
  p1bvc_anti3.2 ⟨fun _ _ => Submodule.zero_mem _, p1buc5_rot_anti h1, h2⟩

end Anti

/-! ## 4. The operators between the fibres -/

section Ops

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

lemma p1buc5_mem {ξ : Form E2 chain3.X} {x : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0}
    (ha : IsAntiOff jStd chain3.X ntCentre3.fold ξ) (hr : repC ξ x) :
    x ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono :=
  formsSub_le jStd C.ntAtlas C.δ C.h0 C.hmono ⟨ξ, ha, hr⟩

theorem p1buc5_in1 : ∃ T : ScOperator (ntFib C) (ntFib (p1bucC1 C h1)),
    ∀ (F : Form E2 chain3.X) (w : (ntFib C) 0), repC F w.1 →
      IsFormRep (A := (p1bucC1 C h1).ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1bucI1 F : Form E2 sphTree2.X) (T 0 w).1 := by
  obtain ⟨T, hT⟩ := p1buc4_R1 C h1
  refine ⟨scCodRestrict (nt_formsDense (p1bucC1 C h1)) (T.comp (p1ncbIncl (nt_formsDense C)))
    fun w => ?_, fun F w hr => hT F w.1 hr⟩
  obtain ⟨ξ, ha, hr⟩ := p1bz9_ex_form w.2
  exact formsSub_le _ _ _ _ _ ⟨_, p1buc5_I1_anti ha, hT ξ w.1 hr⟩

theorem p1buc5_out1 : ∃ T : ScOperator (ntFib (p1bucC1 C h1)) (ntFib C),
    ∀ (μ : Form E2 twoSpheres) (w : (ntFib (p1bucC1 C h1)) 0),
      IsFormRep (A := (p1bucC1 C h1).ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (μ : Form E2 sphTree2.X) w.1 → repC (p1bucO1 μ) (T 0 w).1 := by
  obtain ⟨T, hT⟩ := p1buc4_S1 C h1
  refine ⟨scCodRestrict (nt_formsDense C) (T.comp (p1ncbIncl (nt_formsDense (p1bucC1 C h1))))
    fun w => ?_, fun F w hr => hT F w.1 hr⟩
  obtain ⟨ξ, ha, hr⟩ := p1bz9_ex_form w.2
  exact formsSub_le _ _ _ _ _ ⟨_, p1buc5_O1_anti ha, hT ξ w.1 hr⟩

theorem p1buc5_in2 : ∃ T : ScOperator (ntFib C) (ntFib (p1bucC2 C h1)),
    ∀ (F : Form E2 chain3.X) (w : (ntFib C) 0), repC F w.1 →
      IsFormRep (A := (p1bucC2 C h1).ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1bucI2 F : Form E2 sphTree2.X) (T 0 w).1 := by
  obtain ⟨R, hR⟩ := p1buc5_R2 C
  obtain ⟨U, hU⟩ := p1bv_exists_up (p1bucC2 C h1)
  refine ⟨U.comp (scCodRestrict (p1bv_cst_dense (p1bucC2 C h1))
    (R.comp (p1ncbIncl (nt_formsDense C))) fun w => ?_), fun F w hr => hU _ _ (hR F w.1 hr)⟩
  obtain ⟨ξ, ha, hr⟩ := p1bz9_ex_form w.2
  exact formsSub_le p1bvJ0 (p1bvA0 (p1bucC2 C h1)) C.δ C.h0 C.hmono
    ⟨_, p1buc5_I2_anti ha, hR ξ w.1 hr⟩

theorem p1buc5_in3 : ∃ T : ScOperator (ntFib C) (ntFib (p1bucC3 C h1)),
    ∀ (F : Form E2 chain3.X) (w : (ntFib C) 0), repC F w.1 →
      IsFormRep (A := (p1bucC3 C h1).ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1bucI3 F : Form E2 sphTree2.X) (T 0 w).1 := by
  obtain ⟨R, hR⟩ := p1buc5_R2 C
  obtain ⟨U, hU⟩ := p1bv_exists_up (p1bucC3 C h1)
  have hs : ∀ (F : Form E2 chain3.X) x, repC F x →
      IsFormRep (A := p1bvA0 (p1bucC3 C h1)) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1bucR3 F) (R 0 x) := fun F x hr => (p1buc3_form_sw (p1bvA2_std C)).2 (hR F x hr)
  refine ⟨U.comp (scCodRestrict (p1bv_cst_dense (p1bucC3 C h1))
    (R.comp (p1ncbIncl (nt_formsDense C))) fun w => ?_), fun F w hr => hU _ _ (hs F w.1 hr)⟩
  obtain ⟨ξ, ha, hr⟩ := p1bz9_ex_form w.2
  exact formsSub_le p1bvJ0 (p1bvA0 (p1bucC3 C h1)) C.δ C.h0 C.hmono
    ⟨_, p1buc5_I3_anti ha, hs ξ w.1 hr⟩

theorem p1buc5_out2 : ∃ T : ScOperator (ntFib (p1bucC2 C h1)) (ntFib C),
    ∀ (μ : Form E2 twoSpheres) (w : (ntFib (p1bucC2 C h1)) 0),
      IsFormRep (A := (p1bucC2 C h1).ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (μ : Form E2 sphTree2.X) w.1 → repC (p1bucO2 μ) (T 0 w).1 := by
  obtain ⟨R, hR⟩ := p1buc5_S2 C
  obtain ⟨U, hU⟩ := p1bv_exists_dn (p1bucC2 C h1)
  refine ⟨scCodRestrict (nt_formsDense C) (R.comp U) fun w => ?_,
    fun F w hr => hR _ _ (hU F w hr)⟩
  obtain ⟨ξ, ha, hr⟩ := p1bz9_ex_form w.2
  exact formsSub_le _ _ _ _ _ ⟨_, p1buc5_S2_anti (p1buc5_Q_mem ha).1 (p1buc5_Q_mem ha).2,
    hR _ _ (hU ξ w hr)⟩

lemma p1buc5_sw {μ : Form E2 twoSpheres} {x : (fibreBlocks (p1csA2E C) C.δ C.h0 C.hmono) 0}
    (h : IsFormRep (A := p1bvA0 (p1bucC3 C h1)) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) μ x) :
    IsFormRep (A := p1csA2E C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1bucSf μ) x :=
  (p1buc3_form_sw (p1bvA2_std C)).1 (by rw [p1buc3_Sf_Sf]; exact h)

lemma p1buc5_dn3 : ∃ U : ScOperator (ntFib (p1bucC3 C h1))
      (fibreBlocks (p1csA2E C) C.δ C.h0 C.hmono),
    ∀ (μ : Form E2 twoSpheres) (w : (ntFib (p1bucC3 C h1)) 0),
      IsFormRep (A := (p1bucC3 C h1).ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (μ : Form E2 sphTree2.X) w.1 →
      IsFormRep (A := p1csA2E C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1bucSf (p1bvQf μ)) (U 0 w) := by
  obtain ⟨U, hU⟩ := p1bv_exists_dn (p1bucC3 C h1)
  exact ⟨U, fun μ w hr => p1buc5_sw C h1 (hU μ w hr)⟩

theorem p1buc5_out3 : ∃ T : ScOperator (ntFib (p1bucC3 C h1)) (ntFib C),
    ∀ (μ : Form E2 twoSpheres) (w : (ntFib (p1bucC3 C h1)) 0),
      IsFormRep (A := (p1bucC3 C h1).ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (μ : Form E2 sphTree2.X) w.1 → repC (p1bucO3 μ) (T 0 w).1 := by
  obtain ⟨R, hR⟩ := p1buc5_S2 C
  obtain ⟨U, hU⟩ := p1buc5_dn3 C h1
  have hm : ∀ w : (ntFib (p1bucC3 C h1)) 0,
      R 0 (U 0 w) ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := fun w => by
    obtain ⟨ξ, ha, hr⟩ := p1bz9_ex_form w.2
    have hq := p1buc5_Q_mem ha
    exact p1buc5_mem C (p1buc5_S2_anti (μ := p1bucSf (p1bvQf ξ)) hq.2 hq.1) (hR _ _ (hU ξ w hr))
  exact ⟨scCodRestrict (nt_formsDense C) (R.comp U) hm, fun F w hr => hR _ _ (hU F w hr)⟩

end Ops

end GWMemoir

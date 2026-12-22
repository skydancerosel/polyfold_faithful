import GWMemoir.P1BunT49
import GWMemoir.P1CSmInv4

/-!
# The transfers between the chain and the two pairs of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (p. 51), §3.1 (p. 66) and
Lemma 3.17 (pp. 72–74).  With `θ` the cut-off of the height on `B` (`1` for heights `≥ -1/2`, `0`
for heights `≤ -9/10`) and `r` the half-turn exchanging `±e₂`:

* **`p1bv_exists_R1`**, **`p1bv_exists_R2`**: sc-operators `F ↦ (F_A, θ F_B)` and
  `F ↦ (r^*((1 - θ) F_B), F_C)` from the blocks of a corner chart along the constant map `e₂` to
  those of the atlases `p1csA1`, `p1csA2`;
* **`p1bv_exists_S1`**, **`p1bv_exists_S2`**: sc-operators `μ ↦ (μ₁, θ μ₂, 0)` and
  `μ ↦ (0, (1 - θ) r^*μ₁, μ₂)` back.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. The maps of forms -/

section Maps

/-- The complementary cut-off `1 - θ`. -/
def p1bvKap (y : S2) : ℝ := 1 - p1csTh1 y

/-- `F ↦ (F_A, θ F_B)`. -/
def p1bvR1 (F : Form E2 chain3.X) : Form E2 twoSpheres :=
  p1byTwo (p1byCmp 0 F) (zwM p1csTh1 (p1byCmp 1 F))

/-- `F ↦ (r^*((1 - θ) F_B), F_C)`. -/
def p1bvR2 (F : Form E2 chain3.X) : Form E2 twoSpheres :=
  p1byTwo (p1byRot (zwM p1bvKap (p1byCmp 1 F))) (p1byCmp 2 F)

/-- `μ ↦ (μ₁, θ μ₂, 0)`. -/
def p1bvS1 (μ : Form E2 twoSpheres) : Form E2 chain3.X :=
  p1byMk (p1byL μ) (zwM p1csTh1 (p1byR μ)) 0

/-- `μ ↦ (0, (1 - θ) r^*μ₁, μ₂)`. -/
def p1bvS2 (μ : Form E2 twoSpheres) : Form E2 chain3.X :=
  p1byMk 0 (zwM p1bvKap (p1byRot (p1byL μ))) (p1byR μ)

lemma p1bv_ht_R (y : S2) : p1nsHt (gwIso_R y) = -p1nsHt y := p1nsHt_R y

lemma p1bvKap_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ p1bvKap :=
  contMDiff_const.sub (contMDiff_p1nsCut _ _)

lemma p1bvKap_of_ge {y : S2} (h : -1 / 2 ≤ p1nsHt y) : p1bvKap y = 0 := by
  rw [p1bvKap, p1csTh1_one h, sub_self]

lemma p1bvKap_of_le {y : S2} (h : p1nsHt y ≤ -9 / 10) : p1bvKap y = 1 := by
  rw [p1bvKap, p1csTh1_zero h, sub_zero]

lemma p1bv_rot_mul (g : S2 → ℝ) (ζ : Form E2 sphere3) :
    p1byRot (zwM g ζ) = zwM (g ∘ gwIso_R) (p1byRot ζ) := zwPull_zwMul _ _ _

lemma p1bv_cd_dp {g : S2 → ℝ} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ g) (z : S2) (ε : ℝ) :
    ContDiff ℝ ∞ fun p => g (p1nsDp z ε p) :=
  contMDiff_iff_contDiff.1 (hg.comp (contMDiff_p1nsDp z ε))

end Maps

variable (C : NTChart chain3 ntCentre3)

/-! ## 2. The discs and necks of the two atlases -/

section Atl

lemma p1bvA1_rep_inl {i : Fin C.A.nd} {z : S2} (hc : NTSph.comp chain3.k 0 z = C.A.center i)
    (d : Fin 2) (k : NN) (ν : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (p1csA1E C) i.succ d k ν p = p1bvsD z (C.A.ε i) d k (p1byL ν) p := by
  have h := p1bv_discRep_inl (p1csA1E C) (i := i.succ) (z := z)
    ((p1csA1Ctr_succ C hc).trans (p1csC1_zero z)) d k ν p
  have he : (p1csA1E C).ε i.succ = C.A.ε i := (p1csA1Eps_succ C hc).trans (p1csE1_zero _)
  rwa [he] at h

lemma p1bvA1_rep_inr {i : Fin C.A.nd} {z : S2} (hc : NTSph.comp chain3.k 1 z = C.A.center i)
    (d : Fin 2) (k : NN) (ν : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (p1csA1E C) i.succ d k ν p = p1bvsD z (C.A.ε i) d k (p1byR ν) p := by
  have h := p1bv_discRep_inr (p1csA1E C) (i := i.succ) (z := z)
    ((p1csA1Ctr_succ C hc).trans (p1csC1_one z)) d k ν p
  have he : (p1csA1E C).ε i.succ = C.A.ε i := (p1csA1Eps_succ C hc).trans (p1csE1_one _)
  rwa [he] at h

lemma p1bvA1_rep_zero (d : Fin 2) (k : NN) (ν : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (p1csA1E C) (0 : Fin (C.A.nd + 1)) d k ν p =
      p1bvsD (-pt 2) (1 / 4) d k (p1byR ν) p :=
  p1bv_discRep_inr (p1csA1E C) (i := (0 : Fin (C.A.nd + 1))) (z := -pt 2) rfl d k ν p

lemma p1bvA1_rep_two {i : Fin C.A.nd} {z : S2} (hc : NTSph.comp chain3.k 2 z = C.A.center i)
    (d : Fin 2) (k : NN) (ν : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (p1csA1E C) i.succ d k ν p = p1bvsD (-pt 2) (1 / 4) d k (p1byR ν) p := by
  have h := p1bv_discRep_inr (p1csA1E C) (i := i.succ) (z := -pt 2)
    ((p1csA1Ctr_succ C hc).trans (p1csC1_two z)) d k ν p
  have he : (p1csA1E C).ε i.succ = 1 / 4 := (p1csA1Eps_succ C hc).trans (p1csE1_two _)
  rwa [he] at h

lemma p1bvA2_rep_inl {i : Fin C.A.nd} {z : S2} (hc : NTSph.comp chain3.k 1 z = C.A.center i)
    (d : Fin 2) (k : NN) (ν : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (p1csA2E C) i.succ d k ν p =
      p1bvsD (gwIso_R z) (C.A.ε i) d k (p1byL ν) p := by
  have h := p1bv_discRep_inl (p1csA2E C) (i := i.succ) (z := gwIso_R z)
    ((p1csA2Ctr_succ C hc).trans (p1csC2_one z)) d k ν p
  have he : (p1csA2E C).ε i.succ = C.A.ε i := (p1csA2Eps_succ C hc).trans (p1csE2_one _)
  rwa [he] at h

lemma p1bvA2_rep_inr {i : Fin C.A.nd} {z : S2} (hc : NTSph.comp chain3.k 2 z = C.A.center i)
    (d : Fin 2) (k : NN) (ν : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (p1csA2E C) i.succ d k ν p = p1bvsD z (C.A.ε i) d k (p1byR ν) p := by
  have h := p1bv_discRep_inr (p1csA2E C) (i := i.succ) (z := z)
    ((p1csA2Ctr_succ C hc).trans (p1csC2_two z)) d k ν p
  have he : (p1csA2E C).ε i.succ = C.A.ε i := (p1csA2Eps_succ C hc).trans (p1csE2_two _)
  rwa [he] at h

lemma p1bvA2_rep_zero (d : Fin 2) (k : NN) (ν : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (p1csA2E C) (0 : Fin (C.A.nd + 1)) d k ν p =
      p1bvsD (-pt 2) (1 / 4) d k (p1byL ν) p :=
  p1bv_discRep_inl (p1csA2E C) (i := (0 : Fin (C.A.nd + 1))) (z := -pt 2) rfl d k ν p

lemma p1bvA2_rep_two {i : Fin C.A.nd} {z : S2} (hc : NTSph.comp chain3.k 0 z = C.A.center i)
    (d : Fin 2) (k : NN) (ν : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (p1csA2E C) i.succ d k ν p = p1bvsD (-pt 2) (1 / 4) d k (p1byL ν) p := by
  have h := p1bv_discRep_inl (p1csA2E C) (i := i.succ) (z := -pt 2)
    ((p1csA2Ctr_succ C hc).trans (p1csC2_zero z)) d k ν p
  have he : (p1csA2E C).ε i.succ = 1 / 4 := (p1csA2Eps_succ C hc).trans (p1csE2_zero _)
  rwa [he] at h

lemma p1bvA1_std : IsStdNeck (p1csA1E C) := p1nsCst_isStdNeck (p1csA1_isStdNeck C)
lemma p1bvA2_std : IsStdNeck (p1csA2E C) := p1nsCst_isStdNeck (p1csA2_isStdNeck C)

lemma p1bvA1_neck0 (k : NN) (ν : Form E2 twoSpheres) (q : ℝ × ℝ) :
    formNeckRep (p1csA1E C) (0 : Fin 2) k ν q = p1bvsN (C.A.s0 (p1csJA C)) k (p1byL ν) q :=
  p1bv_neckS_inl (p1csA1E C) (p1bvA1_std C) (j := (0 : Fin 2)) rfl k ν q

lemma p1bvA1_neck1 (k : NN) (ν : Form E2 twoSpheres) (q : ℝ × ℝ) :
    formNeckRep (p1csA1E C) (1 : Fin 2) k ν q = p1bvsN (C.A.s0 (p1csJB C)) k (p1byR ν) q :=
  p1bv_neckS_inr (p1csA1E C) (p1bvA1_std C) (j := (1 : Fin 2)) rfl k ν q

lemma p1bvA2_neck0 (k : NN) (ν : Form E2 twoSpheres) (q : ℝ × ℝ) :
    formNeckRep (p1csA2E C) (0 : Fin 2) k ν q = p1bvsN (C.A.s0 (p1csJB' C)) k (p1byL ν) q :=
  p1bv_neckS_inl (p1csA2E C) (p1bvA2_std C) (j := (0 : Fin 2)) rfl k ν q

lemma p1bvA2_neck1 (k : NN) (ν : Form E2 twoSpheres) (q : ℝ × ℝ) :
    formNeckRep (p1csA2E C) (1 : Fin 2) k ν q = p1bvsN (C.A.s0 (p1csJC C)) k (p1byR ν) q :=
  p1bv_neckS_inr (p1csA2E C) (p1bvA2_std C) (j := (1 : Fin 2)) rfl k ν q

end Atl

/-! ## 3. The transfers -/

section Tr

local notation "BC" => fibreBlocks C.A C.δ C.h0 C.hmono
local notation "B1" => fibreBlocks (p1csA1E C) C.δ C.h0 C.hmono
local notation "B2" => fibreBlocks (p1csA2E C) C.δ C.h0 C.hmono

lemma p1bv_hs0 (j : Fin C.A.nn) : 1 ≤ C.A.s0 j := C.hs0 j

/-- `θ F_B` vanishes on the disc at `-e₂`. -/
lemma p1bvR1_extra (d : Fin 2) (k : NN) (ζ : Form E2 sphere3) (p : ℝ × ℝ) :
    p1bvsD (-pt 2) (1 / 4) d k (zwM p1csTh1 ζ) p = 0 :=
  p1bvsD_eq_zero d k (fun p hp => by
    change p1csTh1 (p1nsDp (-pt 2) (1 / 4) p) • ζ _ = 0
    rw [p1csTh1_zero (p1cs_dp_neg_ht hp), zero_smul]) p

lemma p1bvR2_extra (d : Fin 2) (k : NN) (ζ : Form E2 sphere3) (p : ℝ × ℝ) :
    p1bvsD (-pt 2) (1 / 4) d k (p1byRot (zwM p1bvKap ζ)) p = 0 := by
  rw [p1bv_rot_mul]
  exact p1bvsD_eq_zero d k (fun p hp => by
    change p1bvKap (gwIso_R (p1nsDp (-pt 2) (1 / 4) p)) • p1byRot ζ _ = 0
    rw [p1bvKap_of_ge (by rw [p1bv_ht_R]; linarith [p1cs_dp_neg_ht hp]), zero_smul]) p

theorem p1bv_exists_R1 : ∃ T : ScOperator (BC) (B1),
    ∀ (F : Form E2 chain3.X) (x : (BC) 0), IsFormRep (A := C.A) F x →
      IsFormRep (A := p1csA1E C) (p1bvR1 F) (T 0 x) := by
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (fun i => ?_) (fun j => ?_)
  · change Fin (C.A.nd + 1) at i
    induction i using Fin.cases with
    | zero =>
      exact Or.inl fun F d k p => (p1bvA1_rep_zero C d k _ p).trans (p1bvR1_extra d k _ p)
    | succ i =>
      obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
      rcases p1cec_fin3 v with rfl | rfl | rfl
      · refine p1bvDisc_id i (G := fun _ => 1) contDiff_const fun F d k p => ?_
        rw [p1bvA1_rep_inl C hc, p1bv_discRep_chain C.A hc, one_mul]
        rfl
      · refine p1bvDisc_id i (p1bv_cd_dp (contMDiff_p1nsCut (-9 / 10) (-1 / 2)) z (C.A.ε i))
          fun F d k p => ?_
        rw [p1bvA1_rep_inr C hc, p1bv_discRep_chain C.A hc]
        exact p1bvsD_mul z _ d k p1csTh1 _ p
      · exact Or.inl fun F d k p => (p1bvA1_rep_two C hc d k _ p).trans (p1bvR1_extra d k _ p)
  · change Fin 2 at j
    fin_cases j
    · refine Or.inr ⟨p1csJA C, fun F k q => ?_⟩
      rw [p1bv_neckRep_JA]
      exact p1bvA1_neck0 C k _ q
    · refine Or.inr ⟨p1csJB C, fun F k q => ?_⟩
      rw [p1bv_neckRep_JB]
      refine (p1bvA1_neck1 C k _ q).trans ?_
      refine (p1bvsN_mul (C.hs0 _) k (c := 1) (fun y hy => ?_) _ q).trans (one_mul _)
      exact p1csTh1_one (by linarith)

theorem p1bv_exists_R2 : ∃ T : ScOperator (BC) (B2),
    ∀ (F : Form E2 chain3.X) (x : (BC) 0), IsFormRep (A := C.A) F x →
      IsFormRep (A := p1csA2E C) (p1bvR2 F) (T 0 x) := by
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (fun i => ?_) (fun j => ?_)
  · change Fin (C.A.nd + 1) at i
    induction i using Fin.cases with
    | zero =>
      exact Or.inl fun F d k p => (p1bvA2_rep_zero C d k _ p).trans (p1bvR2_extra d k _ p)
    | succ i =>
      obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
      rcases p1cec_fin3 v with rfl | rfl | rfl
      · exact Or.inl fun F d k p => (p1bvA2_rep_two C hc d k _ p).trans (p1bvR2_extra d k _ p)
      · refine p1bvDisc_rot i (gwIso_R z) (p1bv_cd_dp (p1bvKap_smooth.comp gwIso_R.contMDiff)
          (gwIso_R z) (C.A.ε i)) fun F d k p => ?_
        rw [p1bvA2_rep_inl C hc]
        simp only [p1bv_discRep_chain C.A hc]
        change p1bvsD _ _ d k (p1byRot (zwM p1bvKap (p1byCmp 1 F))) p = _
        rw [p1bv_rot_mul]
        refine (p1bvsD_mul (gwIso_R z) _ d k (p1bvKap ∘ gwIso_R) _ p).trans ?_
        rw [p1bvsD_rot, gwIso_R_R]
      · refine p1bvDisc_id i (G := fun _ => 1) contDiff_const fun F d k p => ?_
        rw [p1bvA2_rep_inr C hc, p1bv_discRep_chain C.A hc, one_mul]
        rfl
  · change Fin 2 at j
    fin_cases j
    · refine Or.inr ⟨p1csJB' C, fun F k q => ?_⟩
      rw [p1bv_neckRep_JB']
      refine (p1bvA2_neck0 C k _ q).trans ?_
      change p1bvsN _ k (p1byRot (zwM p1bvKap (p1byCmp 1 F))) q = _
      rw [p1bv_rot_mul]
      refine (p1bvsN_mul (C.hs0 _) k (c := 1) (fun y hy => ?_) _ q).trans (one_mul _)
      exact p1bvKap_of_le (by rw [p1bv_ht_R]; linarith)
    · refine Or.inr ⟨p1csJC C, fun F k q => ?_⟩
      rw [p1bv_neckRep_JC]
      exact p1bvA2_neck1 C k _ q

theorem p1bv_exists_S1 : ∃ T : ScOperator (B1) (BC),
    ∀ (μ : Form E2 twoSpheres) (x : (B1) 0), IsFormRep (A := p1csA1E C) μ x →
      IsFormRep (A := C.A) (p1bvS1 μ) (T 0 x) := by
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (fun i => ?_) (fun j => ?_)
  · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · refine p1bvDisc_id (A := p1csA1E C) i.succ (G := fun _ => 1) contDiff_const
        fun F d k p => ?_
      rw [p1bvA1_rep_inl C hc, p1bv_discRep_chain C.A hc, one_mul]
      rfl
    · refine p1bvDisc_id (A := p1csA1E C) i.succ
        (p1bv_cd_dp (contMDiff_p1nsCut (-9 / 10) (-1 / 2)) z (C.A.ε i)) fun F d k p => ?_
      rw [p1bvA1_rep_inr C hc, p1bv_discRep_chain C.A hc]
      exact p1bvsD_mul z _ d k p1csTh1 _ p
    · refine Or.inl fun F d k p => ?_
      rw [p1bv_discRep_chain C.A hc]
      exact p1bvsD_zero z _ d k p
  · rcases p1bv_neck_cases C j with rfl | rfl | rfl | rfl
    · refine Or.inr ⟨(0 : Fin 2), fun F k q => ?_⟩
      rw [p1bv_neckRep_JA]
      exact (p1bvA1_neck0 C k _ q).symm
    · refine Or.inr ⟨(1 : Fin 2), fun F k q => ?_⟩
      rw [p1bv_neckRep_JB]
      refine Eq.trans ?_ (p1bvA1_neck1 C k _ q).symm
      refine (p1bvsN_mul (C.hs0 _) k (c := 1) (fun y hy => ?_) _ q).trans (one_mul _)
      exact p1csTh1_one (by linarith)
    · refine Or.inl fun F k q => ?_
      rw [p1bv_neckRep_JB']
      change p1bvsN _ k (p1byRot (zwM p1csTh1 (p1byR F))) q = _
      rw [p1bv_rot_mul]
      refine (p1bvsN_mul (C.hs0 _) k (c := 0) (fun y hy => ?_) _ q).trans (zero_mul _)
      exact p1csTh1_zero (by rw [p1bv_ht_R]; linarith)
    · refine Or.inl fun F k q => ?_
      rw [p1bv_neckRep_JC]
      exact p1bvsN_zero _ k q

theorem p1bv_exists_S2 : ∃ T : ScOperator (B2) (BC),
    ∀ (μ : Form E2 twoSpheres) (x : (B2) 0), IsFormRep (A := p1csA2E C) μ x →
      IsFormRep (A := C.A) (p1bvS2 μ) (T 0 x) := by
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (fun i => ?_) (fun j => ?_)
  · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · refine Or.inl fun F d k p => ?_
      rw [p1bv_discRep_chain C.A hc]
      exact p1bvsD_zero z _ d k p
    · refine p1bvDisc_rot (A := p1csA2E C) i.succ z (p1bv_cd_dp p1bvKap_smooth z (C.A.ε i))
        fun F d k p => ?_
      rw [p1bv_discRep_chain C.A hc]
      simp only [p1bvA2_rep_inl C hc]
      refine (p1bvsD_mul z _ d k p1bvKap _ p).trans ?_
      rw [p1bvsD_rot]
    · refine p1bvDisc_id (A := p1csA2E C) i.succ (G := fun _ => 1) contDiff_const
        fun F d k p => ?_
      rw [p1bvA2_rep_inr C hc, p1bv_discRep_chain C.A hc, one_mul]
      rfl
  · rcases p1bv_neck_cases C j with rfl | rfl | rfl | rfl
    · refine Or.inl fun F k q => ?_
      rw [p1bv_neckRep_JA]
      exact p1bvsN_zero _ k q
    · refine Or.inl fun F k q => ?_
      rw [p1bv_neckRep_JB]
      refine (p1bvsN_mul (C.hs0 _) k (c := 0) (fun y hy => ?_) _ q).trans (zero_mul _)
      exact p1bvKap_of_ge (by linarith)
    · refine Or.inr ⟨(0 : Fin 2), fun F k q => ?_⟩
      rw [p1bv_neckRep_JB']
      refine Eq.trans ?_ (p1bvA2_neck0 C k _ q).symm
      change p1bvsN _ k (p1byRot (zwM p1bvKap (p1byRot (p1byL F)))) q = _
      rw [p1bv_rot_mul, p1byRot_rot]
      refine (p1bvsN_mul (C.hs0 _) k (c := 1) (fun y hy => ?_) _ q).trans (one_mul _)
      exact p1bvKap_of_le (by rw [p1bv_ht_R]; linarith)
    · refine Or.inr ⟨(1 : Fin 2), fun F k q => ?_⟩
      rw [p1bv_neckRep_JC]
      exact (p1bvA2_neck1 C k _ q).symm

end Tr

end GWMemoir

import GWMemoir.P1BunU17
import GWMemoir.P1Kw18

/-!
# Multiplication of the forms on the chain by functions constant near the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §4.4, for the domain
which is a chain of three spheres `A ∼ B ∼ C`.

* `p1kyMul`: `(F_A, F_B, F_C) ↦ (c F_A, χ F_B, c' F_C)`; **`p1ky_exists_mul`**: for `χ` constant
  near the two nodal points of `B` this is an sc-operator of the fibre of the chain;
* `p1kyX1`, `p1kyX2`, `p1kyX3`: the three functions on `B`, with sum `1`: the first is `1` near the
  node `A ∼ B`, the second is `1` near the node `B ∼ C`, the third vanishes near both.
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

/-! ## 1. The heights on the neck -/

lemma p1ky_exp : Real.exp (-(4 * Real.pi)) < 1 / 4000 := by
  have h1 : Real.exp (-(4 * Real.pi)) ≤ Real.exp (-12) :=
    Real.exp_le_exp.2 (by linarith [Real.pi_gt_three])
  have h2 : Real.exp (-12) = (Real.exp 1 ^ 12)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  have h3 : (2 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
  have h4 : (Real.exp 1 ^ 12)⁻¹ ≤ ((2 : ℝ) ^ 12)⁻¹ := inv_anti₀ (by norm_num) h3
  rw [h2] at h1
  refine (h1.trans h4).trans_lt ?_
  norm_num

/-- The necks lie above the height `999/1000`. -/
lemma p1ky_Hs {s : ℝ} (hs : 1 ≤ s) : 999 / 1000 < p1nnHs s := by
  refine lt_of_lt_of_le ?_ (p1nnHs_mono' hs)
  have h := p1ky_exp
  have h0 := Real.exp_pos (-(4 * Real.pi))
  have e : p1nnHs 1 = (1 - Real.exp (-(4 * Real.pi))) / (1 + Real.exp (-(4 * Real.pi))) := by
    have h2 : Real.exp (-(4 * Real.pi)) = Real.exp (-(2 * Real.pi)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]; unfold p1nnHs; norm_num
  rw [e, lt_div_iff₀ (by linarith)]
  linarith

lemma p1ky_vsN_mul {s₀ : ℝ} (h1 : 1 ≤ s₀) (k : NN) {g : S2 → ℝ} {c : ℝ}
    (hg : ∀ y, 999 / 1000 ≤ p1nsHt y → g y = c) (ζ : Form E2 sphere3) (q : ℝ × ℝ) :
    p1bvsN s₀ k (zwM g ζ) q = c * p1bvsN s₀ k ζ q := by
  rcases le_or_gt q.1 s₀ with hq | hq
  · rw [p1bvsN, p1bvsN, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul,
      mul_zero]
  · have h : crd k ((zwM g ζ) (zyPS q) (zyDS q)) = c * crd k (ζ (zyPS q) (zyDS q)) := by
      change crd k (g (zyPS q) • ζ (zyPS q) (zyDS q)) = _
      rw [map_smul, smul_eq_mul, hg _ (by
        rw [p1bx17_ht_PS]; exact (p1ky_Hs (by linarith)).le)]
    rw [p1bvsN, h, p1bvsN]; ring

/-! ## 2. The multiplication -/

/-- `(F_A, F_B, F_C) ↦ (c F_A, χ F_B, c' F_C)`. -/
def p1kyMul (c : ℝ) (χ : S2 → ℝ) (c' : ℝ) (F : Form E2 chain3.X) : Form E2 chain3.X :=
  p1byMk (zwM (fun _ => c) (p1byCmp 0 F)) (zwM χ (p1byCmp 1 F)) (zwM (fun _ => c') (p1byCmp 2 F))

/-- The function `χ` is constant near the two nodal points, with the values `0` or `1`. -/
structure P1kyChi (c : ℝ) (χ : S2 → ℝ) (c' : ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ
  fst : ∀ y, 999 / 1000 ≤ p1nsHt y → χ y = c
  snd : ∀ y, 999 / 1000 ≤ p1nsHt y → χ (gwIso_R y) = c'
  val : c = 0 ∨ c = 1
  val' : c' = 0 ∨ c' = 1

section Op

variable (C : NTChart chain3 ntCentre3) {c c' : ℝ} {χ : S2 → ℝ} (H : P1kyChi c χ c')

set_option hygiene false in
local notation "B3" => fibreBlocks C.ntAtlas C.δ C.h0 C.hmono

lemma p1ky_vsD_mul (z : S2) (ε : ℝ) (d : Fin 2) (k : NN) (g : S2 → ℝ) (ζ : Form E2 sphere3)
    (p : ℝ × ℝ) : p1bvsD z ε d k (zwM g ζ) p = g (p1nsDp z ε p) * p1bvsD z ε d k ζ p :=
  p1bvsD_mul z ε d k g ζ p

lemma p1ky_Tw_mul (q : S2) (F : Form E2 chain3.X) :
    p1byCmp 0 (p1bucTw ntCentre3 q (p1kyMul c χ c' F)) =
      zwM (fun _ => c) (p1byCmp 0 (p1bucTw ntCentre3 q F)) := funext fun z : S2 => by
  have e : p1byCmp 0 (p1kyMul c χ c' F) z = c • p1byCmp 0 F z := rfl
  rw [p1buc4_Tw_main, e, ContinuousLinearMap.comp_smul, ← p1buc4_Tw_main]
  rfl

include H in
theorem p1ky_blocks_mul : ∃ T : ScOperator (B3) (B3),
    ∀ (F : Form E2 chain3.X) (x : (B3) 0), IsFormRep (A := C.ntAtlas) F x →
      IsFormRep (A := C.ntAtlas) (p1kyMul c χ c' F) (T 0 x) := by
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (A := C.ntAtlas) (A' := C.ntAtlas)
    (fun i => ?_) (fun j => ?_)
  · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · refine p1bvDisc_id (A := C.ntAtlas) i (G := fun _ => c) contDiff_const fun F d k p => ?_
      have e : ∀ G : Form E2 chain3.X, formDiscRep C.ntAtlas i d k G p = p1bvsD z (C.A.ε i) d k
          (p1byCmp 0 (p1bucTw ntCentre3 (ntCentre3.fold (C.A.center i)) G)) p := fun G =>
        (congrFun (p1buc4_disc C i d k G) p).trans (p1bv_discRep_chain C.A hc d k _ p)
      rw [e, e, p1ky_Tw_mul]
      exact p1ky_vsD_mul z _ d k _ _ p
    · refine p1bvDisc_id (A := C.ntAtlas) i (G := fun p => χ (p1nsDp z (C.A.ε i) p))
        (p1bv_cd_dp H.smooth z (C.A.ε i)) fun F d k p => ?_
      rw [p1buc4_dgh C (by decide) hc, p1buc4_dgh C (by decide) hc]
      exact p1ky_vsD_mul z _ d k χ _ p
    · refine p1bvDisc_id (A := C.ntAtlas) i (G := fun _ => c') contDiff_const fun F d k p => ?_
      rw [p1buc4_dgh C (by decide) hc, p1buc4_dgh C (by decide) hc]
      exact p1ky_vsD_mul z _ d k (fun _ => c') _ p
  · have key : ∀ {a : ℝ}, (a = 0 ∨ a = 1) → (∀ (F : Form E2 chain3.X) k q,
        formNeckRep C.ntAtlas j k (p1kyMul c χ c' F) q = a * formNeckRep C.ntAtlas j k F q) →
        P1BvNeck C.ntAtlas C.ntAtlas (p1kyMul c χ c') j := fun ha h => by
      rcases ha with rfl | rfl
      · exact Or.inl fun F k q => (h F k q).trans (zero_mul _)
      · exact Or.inr ⟨j, fun F k q => (h F k q).trans (one_mul _)⟩
    rcases p1bv_neck_cases C j with rfl | rfl | rfl | rfl
    · refine key H.val fun F k q => ?_
      have e : ∀ G : Form E2 chain3.X, formNeckRep C.ntAtlas (p1csJA C) k G q =
          p1bvsN (C.A.s0 (p1csJA C)) k (p1byCmp 0 (p1bucTw ntCentre3
            (ntCentre3.fold (C.A.node (p1csJA C))) G)) q := fun G =>
        (congrFun (p1buc4_neck C (p1csJA C) k G) q).trans (p1bv_neckRep_JA C k _ q)
      rw [e, e, p1ky_Tw_mul]
      exact p1ky_vsN_mul (C.hs0 _) k (fun _ _ => rfl) _ q
    · refine key H.val fun F k q => ?_
      rw [p1buc4_nB, p1buc4_nB]
      exact p1ky_vsN_mul (C.hs0 _) k H.fst _ q
    · refine key H.val' fun F k q => ?_
      rw [p1buc4_nB', p1buc4_nB']
      have e : p1byRot (p1byCmp 1 (p1kyMul c χ c' F)) =
          zwM (χ ∘ gwIso_R) (p1byRot (p1byCmp 1 F)) := p1bv_rot_mul _ _
      rw [e]
      exact p1ky_vsN_mul (C.hs0 _) k H.snd _ q
    · refine key H.val' fun F k q => ?_
      rw [p1buc4_nC, p1buc4_nC]
      exact p1ky_vsN_mul (C.hs0 _) k (fun _ _ => rfl) _ q

/-- The multiplication keeps the anti-linear forms. -/
lemma p1ky_mul_anti {F : Form E2 chain3.X} (h : IsAntiOff jStd chain3.X ntCentre3.fold F) :
    IsAntiOff jStd chain3.X ntCentre3.fold (p1kyMul c χ c' F) := by
  obtain ⟨h0, h1, h2⟩ := p1bvc_anti3.1 h
  exact p1bvc_anti3.2 ⟨fun z hz => Submodule.smul_mem _ _ (h0 z hz),
    fun w hw hw' => Submodule.smul_mem _ _ (h1 w hw hw'),
    fun w hw => Submodule.smul_mem _ _ (h2 w hw)⟩

include H in
/-- **The multiplication is an sc-operator of the fibre of the chain.** -/
theorem p1ky_exists_mul : ∃ T : ScOperator (ntFib C) (ntFib C),
    ∀ (F : Form E2 chain3.X) (w : (ntFib C) 0),
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1 →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1kyMul c χ c' F)
        (T 0 w).1 := by
  obtain ⟨T, hT⟩ := p1ky_blocks_mul C H
  refine ⟨scCodRestrict (nt_formsDense C) (T.comp (p1ncbIncl (nt_formsDense C)))
    fun w => ?_, fun F w hr => hT F w.1 hr⟩
  obtain ⟨ξ, ha, hr⟩ := p1bz9_ex_form w.2
  exact formsSub_le _ _ _ _ _ ⟨_, p1ky_mul_anti ha, hT ξ w.1 hr⟩

end Op

/-! ## 3. The three functions -/

/-- `1` at height `≥ 1/4`, `0` at height `≤ -1/4`. -/
def p1kyX1 : S2 → ℝ := p1nsCut (-1 / 4) (1 / 4)

/-- `1` at height `≤ -999/1000`, `0` at height `≥ -399/400`. -/
def p1kyX2 : S2 → ℝ := p1nsCut (399 / 400) (999 / 1000) ∘ gwIso_R

/-- The rest. -/
def p1kyX3 : S2 → ℝ := fun y => 1 - p1kyX1 y - p1kyX2 y

lemma p1kyX_sum (y : S2) : p1kyX1 y + p1kyX2 y + p1kyX3 y = 1 := by unfold p1kyX3; ring

lemma p1kyX1_one {y : S2} (h : 1 / 4 ≤ p1nsHt y) : p1kyX1 y = 1 := p1nsCut_eq_one (by norm_num) h
lemma p1kyX1_zero {y : S2} (h : p1nsHt y ≤ -1 / 4) : p1kyX1 y = 0 :=
  p1nsCut_eq_zero (by norm_num) h
lemma p1kyX2_one {y : S2} (h : p1nsHt y ≤ -(999 / 1000)) : p1kyX2 y = 1 :=
  p1nsCut_eq_one (by norm_num) (by rw [p1bv_ht_R]; linarith)
lemma p1kyX2_zero {y : S2} (h : -(399 / 400) ≤ p1nsHt y) : p1kyX2 y = 0 :=
  p1nsCut_eq_zero (by norm_num) (by rw [p1bv_ht_R]; linarith)
lemma p1kyX3_zero {y : S2} (h : 1 / 4 ≤ p1nsHt y) : p1kyX3 y = 0 := by
  rw [p1kyX3, p1kyX1_one h, p1kyX2_zero (by linarith)]; ring
lemma p1kyX3_zero' {y : S2} (h : p1nsHt y ≤ -(999 / 1000)) : p1kyX3 y = 0 := by
  rw [p1kyX3, p1kyX1_zero (by linarith), p1kyX2_one h]; ring

lemma p1kyX2_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ p1kyX2 :=
  (contMDiff_p1nsCut _ _).comp gwIso_R.contMDiff

lemma p1kyChi1 : P1kyChi 1 p1kyX1 0 where
  smooth := contMDiff_p1nsCut _ _
  fst y h := p1kyX1_one (by linarith)
  snd y h := p1kyX1_zero (by rw [p1bv_ht_R]; linarith)
  val := Or.inr rfl
  val' := Or.inl rfl

lemma p1kyChi2 : P1kyChi 0 p1kyX2 1 where
  smooth := p1kyX2_smooth
  fst y h := p1kyX2_zero (by linarith)
  snd y h := p1kyX2_one (by rw [p1bv_ht_R]; linarith)
  val := Or.inl rfl
  val' := Or.inr rfl

lemma p1kyChi3 : P1kyChi 0 p1kyX3 0 where
  smooth := (contMDiff_const.sub (contMDiff_p1nsCut _ _)).sub p1kyX2_smooth
  fst y h := p1kyX3_zero (by linarith)
  snd y h := p1kyX3_zero' (by rw [p1bv_ht_R]; linarith)
  val := Or.inl rfl
  val' := Or.inl rfl

end GWMemoir

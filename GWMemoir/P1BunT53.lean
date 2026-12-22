import GWMemoir.P1BunT52

/-!
# The operator families of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and Lemma 3.17 (pp. 72–74), for the chain `A ∪ B ∪ C` and the normalization
`Θ_C(a₁, a₂) = S_{a₁} ∘ M_{W(a₂)}`.

* `p1bvR1_anti`, `p1bvR2_anti`: the readings at the two nodes are anti-linear;
* `p1bvc_exists_const`: the operators which do not depend on the gluing parameters;
* **`p1bvC_exists_ops`**: the operator families `P1BvgOps` of a corner chart near every `(a₁, a₂)`
  with `0 < |a_i| < 1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Anti-linearity of the readings -/

section Anti

local notation "AL" => sphere3.antiLinearForms p1bvJ0 (0 : E2)

lemma p1bvc_anti3c {F : Form E2 chain3.X} (h : IsAntiOff jStd chain3.X (fun _ => (pt 2 : S2)) F) :
    (∀ z : S2, z ≠ pt 2 → p1byCmp 0 F z ∈ (AL) z) ∧
      (∀ w : S2, w ≠ pt 2 → w ≠ -pt 2 → p1byCmp 1 F w ∈ (AL) w) ∧
        ∀ w : S2, w ≠ pt 2 → p1byCmp 2 F w ∈ (AL) w := by
  have key : ∀ (v : Fin (chain3.k + 1)) (x : S2), (v = 1 → x ≠ -pt 2) → x ≠ pt 2 →
      ∀ q ∈ chain3.X.nodes, NTSph.comp chain3.k v x ∉ q := fun v x hv hx q hq hm => by
    have h := p1cs_comp_nodal ⟨q, hq, hm⟩
    rcases h.2 with h2 | h2
    · exact hx h2
    · by_cases h1 : v = 1
      · exact hv h1 h2
      · exact hx (h.1 h1)
  refine ⟨fun z hz => p1bvc_anti_pt.1 ?_, fun w hw hw' => p1bvc_anti_pt.1 ?_,
    fun w hw => p1bvc_anti_pt.1 ?_⟩
  · have h1 := h _ (key 0 z (fun h => absurd h (by decide)) hz)
    exact h1
  · have h1 := h _ (key 1 w (fun _ => hw') hw)
    exact h1
  · have h1 := h _ (key 2 w (fun h => absurd h (by decide)) hw)
    exact h1

lemma p1bvc_anti2c {ν : Form E2 twoSpheres} (h1 : ∀ z : S2, z ≠ pt 2 → p1byL ν z ∈ (AL) z)
    (h2 : ∀ w : S2, w ≠ pt 2 → p1byR ν w ∈ (AL) w) :
    IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν := by
  intro x hx
  rcases x with z | w
  · exact h1 z (zy_off_nodes hx z (Or.inl rfl))
  · exact h2 w (zy_off_nodes hx w (Or.inr rfl))

/-- `χ Γ F` is anti-linear along the constant map `e₂`. -/
lemma p1bvcD_anti (C : NTChart chain3 ntCentre3) {F : Form E2 chain3.X}
    (h : IsAntiOff jStd chain3.X ntCentre3.fold F) :
    IsAntiOff jStd chain3.X (fun _ => (pt 2 : S2)) (p1bvcD F) :=
  ntDownF_anti (p1bvcCut_for C (by norm_num) (by norm_num) (by norm_num)).supp h

lemma p1bvR1_anti {G : Form E2 chain3.X} (h : IsAntiOff jStd chain3.X (fun _ => (pt 2 : S2)) G) :
    IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) (p1bvR1 G) := by
  obtain ⟨h0, h1, -⟩ := p1bvc_anti3c h
  refine p1bvc_anti2c h0 fun w hw => ?_
  change p1csTh1 w • p1byCmp 1 G w ∈ _
  by_cases hw' : w = -pt 2
  · rw [hw', p1csTh1_zero (by rw [← gwIso_R_pt2, p1bv_ht_R, p1nsHt_pt2]; norm_num), zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (h1 w hw hw')

lemma p1bvR2_anti {G : Form E2 chain3.X} (h : IsAntiOff jStd chain3.X (fun _ => (pt 2 : S2)) G) :
    IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) (p1bvR2 G) := by
  obtain ⟨-, h1, h2⟩ := p1bvc_anti3c h
  refine p1bvc_anti2c (fun z hz => p1bvc_rot_anti ?_) h2
  change p1bvKap (gwIso_R z) • p1byCmp 1 G (gwIso_R z) ∈ _
  by_cases hz' : gwIso_R z = pt 2
  · rw [hz', p1bvKap_of_ge (by rw [p1nsHt_pt2]; norm_num), zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (h1 _ hz' (p1bvc_R_ne hz))

end Anti

/-! ## 2. The operators which do not depend on the parameters -/

section Const

variable (C : NTChart chain3 ntCentre3) (As : SectionAtlas (E := E2) sphere3 ncMU)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

local notation "BC" => fibreBlocks C.A C.δ C.h0 C.hmono
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
local notation "CA" => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0
local notation "HD" => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0
  (ntPart_discsInCharts C)

/-- `F ↦ χ Γ F`. -/
theorem p1bvc_exists_D : ∃ T : ScOperator (ntFib C) (BC),
    ∀ (F : Form E2 chain3.X) (w : (ntFib C) 0), repC F w.1 →
      IsFormRep (A := C.A) (p1bvcD F) (T 0 w) := by
  have hc : NTCutFor C (p1bvcCut (21 / 25) (43 / 50)) (fun _ => True) :=
    p1bvcCut_for C (by norm_num) (by norm_num) (by norm_num)
  refine ⟨((ntDnFB C hc).comp (p1ncbIncl (nt_formsDense C)) :), fun F w hr => ?_⟩
  have h := ntDownF_isFormRep C hc hr
  rw [← ntDnFB_zero] at h
  exact h

/-- `G ↦ χ₃ Γ⁻¹ G`. -/
theorem p1bvc_exists_U : ∃ T : ScOperator (BC) (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono),
    ∀ (G : Form E2 chain3.X) (x : (BC) 0), IsFormRep (A := C.A) G x →
      repC (p1bvcU G) (T 0 x) := by
  have hc : NTCutFor C (p1bvcCut (19 / 25) (39 / 50)) (fun _ => True) :=
    p1bvcCut_for C (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ntUpFB C hc, fun G x hr => ?_⟩
  rw [ntUpFB_zero]
  exact ntUpF_isFormRep C hc hr

lemma p1bvc_endW : ntEndW chain3 0 true = 1 ∧ ntEndW chain3 0 false = 0 := by
  constructor
  · exact if_pos ⟨p1ccrMG, Or.inl rfl⟩
  · refine if_neg ?_
    rintro ⟨j, h | h⟩
    · rcases p1bw9_fin2 j with rfl | rfl
      · exact Bool.false_ne_true (congrArg Prod.snd h)
      · exact absurd (congrArg Prod.fst h) (by decide)
    · exact Fin.succ_ne_zero j (congrArg Prod.fst h).symm

lemma p1bvc_compForm (F : Form E2 chain3.X) :
    ntCompForm chain3 0 F = zwM (fun z => 1 - p1bu1Chi z) (p1byCmp 0 F) := by
  refine funext fun z : S2 => ?_
  change (1 - ntCompChi chain3 0 z) • F (NTSph.comp chain3.k 0 z) = (1 - p1bu1Chi z) • _
  have h : ntCompChi chain3 0 z = p1bu1Chi z := by
    unfold ntCompChi
    rw [Fintype.sum_bool, p1bvc_endW.1, p1bvc_endW.2, one_mul, zero_mul, add_zero, p1bv_cutS]
  rw [h]
  rfl

lemma p1bvc_extForm (ζ : Form E2 sphere3) :
    ntExtForm chain3 0 (ntCompMulSq chain3 0) ζ =
      p1byMk (zwM (fun z => 1 - p1bu1Chi z ^ 2) ζ) 0 0 := by
  refine p1by_ext3 ?_ ?_ ?_
  · refine funext fun z : S2 => ?_
    have h : ntCompMulSq chain3 0 (NTSph.comp chain3.k 0 z) = 1 - p1bu1Chi z ^ 2 := by
      have e : ∀ b, ntChi4 chain3 (0, b) (NTSph.comp chain3.k 0 z) =
          ntCutS (21 / 25) (43 / 50) b z := fun b => ntChi4_comp_self (T := chain3) 0 b z
      change 1 - ∑ b : Bool, ntEndW chain3 0 b *
        ntChi4 chain3 (0, b) (NTSph.comp chain3.k 0 z) ^ 2 = _
      rw [Fintype.sum_bool, p1bvc_endW.1, p1bvc_endW.2, one_mul, zero_mul, add_zero, e,
        p1bv_cutS]
    refine (ntExtForm_comp (T := chain3) 0 (ntCompMulSq chain3 0) ζ z).trans ?_
    exact congrArg (fun r : ℝ => r • ζ z) h
  · exact funext fun w : S2 => ntExtForm_comp_ne (T := chain3) (v := 0) (v' := 1) (by decide) _ ζ w
  · exact funext fun w : S2 => ntExtForm_comp_ne (T := chain3) (v := 0) (v' := 2) (by decide) _ ζ w

lemma p1bvc_u0 : ntCentre3.u 0 = ncMU := NTCentre.std_u_main (Finset.mem_singleton_self 0)

/-- `F ↦ T ι (1 - χ) F_A`. -/
theorem p1bvc_exists_in :
    ∃ T : ScOperator (ntFib C) (fibreBlocks (p1nsCst E3 As) δs h0s hmonos),
      ∀ (F : Form E2 chain3.X) (w : (ntFib C) 0), repC F w.1 → ∀ a₂ : ℂ,
        IsFormRep (A := p1nsCst E3 As) (p1bvIf (p1bvcDn a₂ F)) (T 0 w) := by
  obtain ⟨I, hI⟩ := p1bv_inc_op As δs h0s hmonos p1bvc_u0 (CA) C.δ C.h0 C.hmono
  refine ⟨I.comp ((ntQ₁B (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0 C.δ C.h0 C.hmono).comp
    (p1ncbIncl (nt_formsDense C))), fun F w hr a₂ => ?_⟩
  have h := ntQ₁B_rep (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0 C.δ C.h0 C.hmono hr
  rw [p1bvc_compForm] at h
  exact hI _ _ h

lemma p1bvc_up_ext {a₂ : ℂ} (ζ : Form E3 sphere3) : p1bvcUp a₂ (p1bvEf ζ) =
    p1byMk (zwM (fun z => 1 - p1bu1Chi z ^ 2) (p1bvMl retrD ζ)) 0 0 := by
  have h0 : p1byR (p1bvEf ζ) = 0 := rfl
  have h1 : p1byRot (0 : Form E2 sphere3) = 0 :=
    funext fun w : S2 => ContinuousLinearMap.zero_comp _
  have h2 : p1bu1Cut a₂ (0 : Form E2 sphere3) = 0 := by
    funext x
    rcases x with z | w
    · rw [p1bu1Cut_inl]; exact smul_zero _
    · rw [p1bu1Cut_inr]
      change (Neck.F4 _ • (0 : E2 →L[ℝ] E2)).comp _ = 0
      rw [smul_zero]; exact ContinuousLinearMap.zero_comp _
  rw [p1bvcUp, h0, h1, h2]
  refine p1by_ext3 rfl ?_ rfl
  exact h1

/-- `ζ ↦ ((1 - χ²) T retr ζ, 0, 0)`. -/
theorem p1bvc_exists_ext :
    ∃ T : ScOperator (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) (ntFib C),
      ∀ (ζ : Form E3 sphere3) (v : (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) 0),
        IsAntiOff jStd sphere3 ncMU (p1bvMl retrD ζ) →
        IsFormRep (A := p1nsCst E3 As) ζ v → ∀ a₂ : ℂ,
          repC (p1bvcUp a₂ (p1bvEf ζ)) (T 0 v).1 := by
  obtain ⟨R, hR⟩ := p1bv_ret_op As δs h0s hmonos p1bvc_u0 (CA) C.δ C.h0 C.hmono
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj rfl sphere3_chartsOnto (ntCentre3.contMDiff_u 0) jStd
    (CA) (HD) C.δ C.h0 C.hmono (formsDense_of_discsInCharts rfl sphere3_chartsOnto
      (ntCentre3.contMDiff_u 0) jStd (CA) (HD) C.δ C.h0 C.hmono)
  refine ⟨(ntFiRFF C ntNodeDiscs_centre3 0).comp (P.comp R), fun ζ v ha hr a₂ => ?_⟩
  have h1 := hR ζ v hr
  have hm : R 0 v ∈ fibreSpace jStd (CA) C.δ C.h0 C.hmono :=
    formsSub_le jStd (CA) C.δ C.h0 C.hmono ⟨p1bvMl retrD ζ, by rw [p1bvc_u0]; exact ha, h1⟩
  have h2 := ntRFB_rep (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0 C.δ C.h0 C.hmono h1
  rw [p1bvc_extForm] at h2
  have e : (P 0 (R 0 v)).1 = R 0 v := congrArg Subtype.val (hP _ hm)
  change IsFormRep (A := C.ntAtlas) _ (ntRFB (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0
    C.δ C.h0 C.hmono 0 (P 0 (R 0 v)).1)
  rw [e, p1bvc_up_ext]
  exact h2

end Const

end GWMemoir

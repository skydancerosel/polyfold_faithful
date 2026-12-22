import GWMemoir.P1BunWa4
import GWMemoir.P1CSmInv9

/-!
# The gluing and the splitting at the second node as sc-smooth families of fibre maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and Lemma 3.17 (pp. 72–74), for the chain `A ∪ B ∪ C` near a parameter `a₂ ≠ 0`.

* **`p1bwt_exists_dnFam`**: operators from the fibre of the corner chart to the fibre of the chart
  at `D₁₂₃` representing `p1bvcDn a₂ F` for anti-linear `F`, in the classes `IsScFam n` for all `n`;
* **`p1bwt_exists_upFam`**: the same for `p1bvcUp a₂ ν` in the other direction.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Fam

variable (C₀ : NTChart chain3 ntCentre3) (CT : NTChart sphTree2 ntCentre2)
  (As : SectionAtlas (E := E2) sphere3 ncMU)
  (hs3 : ∀ j, C₀.A.s0 j = 1) (hs2 : ∀ j, CT.A.s0 j = 1)

set_option quotPrecheck false in
local notation "BC" => fibreBlocks (p1gCC C₀ CT).A CT.δ CT.h0 CT.hmono
set_option quotPrecheck false in
local notation "BT" => fibreBlocks (p1bvA0 CT) CT.δ CT.h0 CT.hmono
set_option quotPrecheck false in
local notation "B1" => fibreBlocks (p1csA1E (p1gCC C₀ CT)) CT.δ CT.h0 CT.hmono
set_option quotPrecheck false in
local notation "FC" => fibreBlocks (p1gCC C₀ CT).ntAtlas CT.δ CT.h0 CT.hmono
set_option quotPrecheck false in
local notation "FT" => fibreBlocks CT.ntAtlas CT.δ CT.h0 CT.hmono
set_option quotPrecheck false in
local notation "repC" => IsFormRep (A := (p1gCC C₀ CT).ntAtlas) (δ := CT.δ) (h0 := CT.h0) (hmono := CT.hmono)
set_option quotPrecheck false in
local notation "repT" => IsFormRep (A := CT.ntAtlas) (δ := CT.δ) (h0 := CT.h0) (hmono := CT.hmono)
set_option quotPrecheck false in
local notation "F2" => fibreBlocks (p1nsCst E2 As) CT.δ CT.h0 CT.hmono

/-- `ν ↦ φ Γ ν` on the fibre of the chart at `D₁₂₃`. -/
theorem p1bwt_exists_near2 : ∃ T : ScOperator (ntFib CT) (BT),
    ∀ (ν : Form E2 twoSpheres) (w : (ntFib CT) 0), repT (ν : Form E2 sphTree2.X) w.1 →
      IsFormRep (A := p1bvA0 CT) (δ := CT.δ) (h0 := CT.h0) (hmono := CT.hmono)
        (p1bwtDn2 ν) (T 0 w) := by
  have hc := p1bwtPh_for CT (p1bvCut4_for CT)
  refine ⟨((ntDnFB CT hc).comp (p1ncbIncl (nt_formsDense CT)) :), fun F w hr => ?_⟩
  refine (p1bv_cst_rep CT).1 ?_
  have h := ntDownF_isFormRep CT hc hr
  rw [← ntDnFB_zero] at h
  exact h

/-- `F ↦ φ Γ F` on the fibre of the corner chart. -/
theorem p1bwt_exists_near3 : ∃ T : ScOperator (ntFib (p1gCC C₀ CT)) (BC),
    ∀ (F : Form E2 chain3.X) (w : (ntFib (p1gCC C₀ CT)) 0), repC F w.1 →
      IsFormRep (A := (p1gCC C₀ CT).A) (δ := CT.δ) (h0 := CT.h0) (hmono := CT.hmono)
        (p1bwtDn3 F) (T 0 w) := by
  have hc := p1bwtPh_for (p1gCC C₀ CT) (p1bvcCut_for (p1gCC C₀ CT) (lo := 21 / 25) (hi := 43 / 50) (by norm_num)
    (by norm_num) (by norm_num))
  refine ⟨((ntDnFB (p1gCC C₀ CT) hc).comp (p1ncbIncl (nt_formsDense (p1gCC C₀ CT))) :), fun F w hr => ?_⟩
  have h := ntDownF_isFormRep (p1gCC C₀ CT) hc hr
  rw [← ntDnFB_zero] at h
  exact h

lemma p1bwtU_add (G G' : Form E2 chain3.X) : p1bvcU (G + G') = p1bvcU G + p1bvcU G' :=
  funext fun y => ContinuousLinearMap.ext fun w => by
    change p1bvcCut _ _ y • ntGam ntCentre3 y (G y w + G' y w) =
      p1bvcCut _ _ y • ntGam ntCentre3 y (G y w) + p1bvcCut _ _ y • ntGam ntCentre3 y (G' y w)
    rw [map_add, smul_add]

include As hs3 hs2 in
/-- **The gluing at `B ∼ C` as a family of fibre maps** near `a₂ ≠ 0`. -/
theorem p1bwt_exists_dnFam {v₀ : ℂ × ℂ} (h₂ : v₀.2 ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ v₀ ∈ B ∧ (∀ v ∈ B, v.2 ∈ t4kΛ) ∧
      ∃ T : ℂ × ℂ → ScOperator (ntFib (p1gCC C₀ CT)) (ntFib CT), (∀ n, IsScFam n (ℂ × ℂ) _ _ B T) ∧
        ∀ v ∈ B, ∀ (F : Form E2 chain3.X) (w : (ntFib (p1gCC C₀ CT)) 0),
          IsAntiOff jStd chain3.X ntCentre3.fold F → repC F w.1 →
            repT (p1bvcDn v.2 F : Form E2 sphTree2.X) (T v 0 w).1 := by
  obtain ⟨D, hD⟩ := p1bwt_exists_near3 C₀ CT
  obtain ⟨R₁, hR₁⟩ := p1bv_exists_R1 (p1gCC C₀ CT)
  obtain ⟨R₂, hR₂⟩ := p1bv_exists_R2 (p1gCC C₀ CT)
  obtain ⟨Tr, hTr⟩ := p1bwt_exists_transfer (p1bvA1_std (p1gCC C₀ CT))
    (p1nsCst_glueCharts (p1csA1_glueCharts (p1gCC C₀ CT))) (p1bvA0_std CT) (p1bvA0_glue CT)
    (fun j => p1ciA1_s0 (C := p1gCC C₀ CT) hs3 j) (fun j => hs2 j) CT.δ CT.h0 CT.hmono As
  obtain ⟨E, hE⟩ := p1bwt_exists_ext2 As (p1bvA0_std CT) CT.δ CT.h0 CT.hmono
  obtain ⟨b, o, m, l, G, fG, rG⟩ := p1bv_gluFam p1bvπ2 As CT.δ CT.h0 CT.hmono (p1csA2E (p1gCC C₀ CT)) CT.δ
    CT.h0 CT.hmono (p1bvA2_std (p1gCC C₀ CT)) (p1nsCst_glueCharts (p1csA2_glueCharts (p1gCC C₀ CT))) (v₀ := v₀) h₂
  obtain ⟨I, hI⟩ := p1bvc_exists_in (p1gCC C₀ CT) As CT.δ CT.h0 CT.hmono
  obtain ⟨X, hX⟩ := p1bv_exists_ext As CT.δ CT.h0 CT.hmono CT
  let U : ScOperator (BT) (FT) := ntUpFB CT (p1bvCut3_for CT)
  have hU : ∀ (ν : Form E2 twoSpheres) (x : (BT) 0),
      IsFormRep (A := p1bvA0 CT) (δ := CT.δ) (h0 := CT.h0) (hmono := CT.hmono) ν x →
        repT (p1bvUf ν : Form E2 sphTree2.X) (U 0 x) := fun ν x hr => by
    change repT _ (ntUpFB CT (p1bvCut3_for CT) 0 x)
    rw [ntUpFB_zero, p1bvUf_up]
    exact ntUpF_isFormRep CT (p1bvCut3_for CT) ((p1bv_cst_rep CT).2 hr)
  let J : ScOperator (ntFib CT) (FT) := p1ncbIncl (nt_formsDense CT)
  let K : ℂ × ℂ → ScOperator (ntFib (p1gCC C₀ CT)) (FT) := fun v =>
    ((U.comp (Tr.comp (R₁.comp D))) + (U.comp E).comp ((G v).comp (R₂.comp D))) +
      J.comp (X.comp I)
  have fK : ∀ n, IsScFam n (ℂ × ℂ) (ntFib (p1gCC C₀ CT)) (FT) b K := fun n =>
    ((isScFam_const n b _).add (IsScFam.comp o (isScFam_const n b (U.comp E))
      (IsScFam.comp o (fG n) (isScFam_const n b (R₂.comp D))))).add (isScFam_const n b _)
  have hrep : ∀ v ∈ b, ∀ (F : Form E2 chain3.X) (w : (ntFib (p1gCC C₀ CT)) 0),
      IsAntiOff jStd chain3.X ntCentre3.fold F → repC F w.1 →
        repT (p1bvcDn v.2 F : Form E2 sphTree2.X) (K v 0 w) := by
    intro v hv F w hF hw
    have hG := p1bwtDn3_anti (p1gCC C₀ CT) hF
    have e₀ := hD F w hw
    have e₁ := hU _ _ (hTr _ _ (p1bvR1_anti hG) (hR₁ _ _ e₀))
    have e₂ := hU _ _ (hE _ _ (rG v hv _ _ (p1bvR2_anti hG) (hR₂ _ _ e₀)))
    have hA := p1bvcDn_anti (a₂ := v.2) (l v hv) hF
    have e₃ := hX _ _ (p1bwtIf_anti hA) (hI F w hw v.2)
    have hUadd : ∀ ν ν' : Form E2 twoSpheres, p1bvUf (ν + ν') = p1bvUf ν + p1bvUf ν' :=
      fun ν ν' => by
        rw [p1bvUf_up, p1bvUf_up, p1bvUf_up]
        exact funext fun y => ContinuousLinearMap.ext fun w => by
          change p1bvCut _ _ y • ntGam ntCentre2 y (ν y w + ν' y w) =
            p1bvCut _ _ y • ntGam ntCentre2 y (ν y w) + p1bvCut _ _ y • ntGam ntCentre2 y (ν' y w)
          rw [map_add, smul_add]
    have e := p1bwt_dec (p1bvcDn v.2 F)
    rw [p1bwt_Dn2_dn, p1bwt_dn_split (a₂ := v.2) (l v hv), hUadd] at e
    exact (congrArg (fun r => repT (r : Form E2 sphTree2.X) (K v 0 w)) e).mp ((e₁.add e₂).add e₃)
  have hmem : ∀ v ∈ b, ∀ w, K v 0 w ∈ fibreSpace jStd CT.ntAtlas CT.δ CT.h0 CT.hmono := by
    intro v hv w
    obtain ⟨F, hF, hr⟩ := (fibreSpace_eq_formsSub jStd (p1gCC C₀ CT).ntAtlas CT.δ CT.h0 CT.hmono).le w.2
    exact (fibreSpace_eq_formsSub jStd CT.ntAtlas CT.δ CT.h0 CT.hmono).ge
      ⟨p1bvcDn v.2 F, p1bvcDn_anti (a₂ := v.2) (l v hv) hF, hrep v hv F w hF hr⟩
  refine ⟨b, o, m, l, famCodRestrict (nt_formsDense CT) K,
    fun n => IsScFam.codRestrict (nt_formsDense CT) o hmem (fK n), fun v hv F w hF hw => ?_⟩
  have h := famCodRestrict_apply (nt_formsDense CT) (T := K) (a := v) (hmem v hv) 0 w
  exact (congrArg (fun r => repT (p1bvcDn v.2 F : Form E2 sphTree2.X) r) h).mpr
    (hrep v hv F w hF hw)

include As hs3 hs2 in
/-- **The splitting at `B ∼ C` as a family of fibre maps** near `a₂ ≠ 0`. -/
theorem p1bwt_exists_upFam {v₀ : ℂ × ℂ} (h₂ : v₀.2 ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ v₀ ∈ B ∧ (∀ v ∈ B, v.2 ∈ t4kΛ) ∧
      ∃ T : ℂ × ℂ → ScOperator (ntFib CT) (ntFib (p1gCC C₀ CT)), (∀ n, IsScFam n (ℂ × ℂ) _ _ B T) ∧
        ∀ v ∈ B, ∀ (ν : Form E2 twoSpheres) (w : (ntFib CT) 0),
          IsAntiOff jStd sphTree2.X ntCentre2.fold (ν : Form E2 sphTree2.X) →
            repT (ν : Form E2 sphTree2.X) w.1 → repC (p1bvcUp v.2 ν) (T v 0 w).1 := by
  obtain ⟨D, hD⟩ := p1bwt_exists_near2 CT
  obtain ⟨S₁, hS₁⟩ := p1bv_exists_S1 (p1gCC C₀ CT)
  obtain ⟨S₂, hS₂⟩ := p1bv_exists_S2 (p1gCC C₀ CT)
  obtain ⟨Tr, hTr⟩ := p1bwt_exists_transfer (p1bvA0_std CT) (p1bvA0_glue CT)
    (p1bvA1_std (p1gCC C₀ CT)) (p1nsCst_glueCharts (p1csA1_glueCharts (p1gCC C₀ CT))) (fun j => hs2 j)
    (fun j => p1ciA1_s0 (C := p1gCC C₀ CT) hs3 j) CT.δ CT.h0 CT.hmono As
  obtain ⟨O, hO⟩ := p1bwt_exists_out2 As (p1bvA0_std CT) CT.δ CT.h0 CT.hmono (p1bvA0_glue CT)
  obtain ⟨b₀, o₀, m₀, G, fG, rG⟩ := p1bv_cutFam p1bvπ2 As CT.δ CT.h0 CT.hmono (p1csA2E (p1gCC C₀ CT)) CT.δ
    CT.h0 CT.hmono (p1bvA2_std (p1gCC C₀ CT)) (v₀ := v₀) h₂
  obtain ⟨I, hI⟩ := p1bv_exists_in As CT.δ CT.h0 CT.hmono CT
  obtain ⟨X, hX⟩ := p1bvc_exists_ext (p1gCC C₀ CT) As CT.δ CT.h0 CT.hmono
  obtain ⟨U, hU⟩ := p1bvc_exists_U (p1gCC C₀ CT)
  set b : Set (ℂ × ℂ) := b₀ ∩ {v | v.2 ∈ t4kΛ} with hb
  have o : IsOpen b := o₀.inter (isOpen_t4kΛ.preimage continuous_snd)
  let J : ScOperator (ntFib (p1gCC C₀ CT)) (FC) := p1ncbIncl (nt_formsDense (p1gCC C₀ CT))
  let K : ℂ × ℂ → ScOperator (ntFib CT) (FC) := fun v =>
    ((U.comp (S₁.comp (Tr.comp D))) + (U.comp S₂).comp ((G v).comp (O.comp D))) +
      J.comp (X.comp I)
  have fK : ∀ n, IsScFam n (ℂ × ℂ) (ntFib CT) (FC) b K := fun n =>
    ((isScFam_const n b _).add (IsScFam.comp o (isScFam_const n b (U.comp S₂))
      (IsScFam.comp o ((fG n).mono inter_subset_left)
        (isScFam_const n b (O.comp D))))).add (isScFam_const n b _)
  have hrep : ∀ v ∈ b, ∀ (ν : Form E2 twoSpheres) (w : (ntFib CT) 0),
      IsAntiOff jStd sphTree2.X ntCentre2.fold (ν : Form E2 sphTree2.X) →
        repT (ν : Form E2 sphTree2.X) w.1 → repC (p1bvcUp v.2 ν) (K v 0 w) := by
    intro v hv ν w hν hw
    have hμ := p1bwtDn2_anti hν
    have e₀ := hD ν w hw
    have e₁ := hU _ _ (hS₁ _ _ (hTr _ _ hμ e₀))
    have e₂ := hU _ _ (hS₂ _ _ (rG v hv.1 _ _ (hO _ _ hμ e₀)))
    have e₃ := hX _ _ (p1bwtIf_anti hν) (hI ν w hw) v.2
    have e : p1bvcUp v.2 ν = p1bvcU (p1bvS1 (p1bwtDn2 ν)) +
        p1bvcU (p1bvS2 (p1bu1Cut v.2 (p1byRot (zwM p1bwtKap (p1byR (p1bwtDn2 ν)))))) +
          p1bvcUp v.2 (p1bvEf (p1bvIf ν)) := by
      conv_lhs => rw [← p1bwt_dec ν]
      rw [p1bvcUp_add, p1bvc_Up_Uf, p1bwt_up_split hv.2, p1bwtU_add]
    exact (congrArg (fun r => repC r (K v 0 w)) e).mpr ((e₁.add e₂).add e₃)
  have hmem : ∀ v ∈ b, ∀ w, K v 0 w ∈ fibreSpace jStd (p1gCC C₀ CT).ntAtlas CT.δ CT.h0 CT.hmono := by
    intro v hv w
    obtain ⟨F, hF, hr⟩ := (fibreSpace_eq_formsSub jStd CT.ntAtlas CT.δ CT.h0 CT.hmono).le w.2
    exact (fibreSpace_eq_formsSub jStd (p1gCC C₀ CT).ntAtlas CT.δ CT.h0 CT.hmono).ge
      ⟨_, p1bvcUp_anti hv.2 hF, hrep v hv F w hF hr⟩
  refine ⟨b, o, ⟨m₀, h₂⟩, fun v hv => hv.2, famCodRestrict (nt_formsDense (p1gCC C₀ CT)) K,
    fun n => IsScFam.codRestrict (nt_formsDense (p1gCC C₀ CT)) o hmem (fK n), fun v hv ν w hν hw => ?_⟩
  have h := famCodRestrict_apply (nt_formsDense (p1gCC C₀ CT)) (T := K) (a := v) (hmem v hv) 0 w
  exact (congrArg (fun r => repC (p1bvcUp v.2 ν) r) h).mpr (hrep v hv ν w hν hw)

end Fam

end GWMemoir

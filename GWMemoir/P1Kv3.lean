import GWMemoir.P1Kv2
import GWMemoir.P1He3
import GWMemoir.P1WId4

/-!
# Superposition with two sections along the nodal centre on the two spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 5.7, on the space
`E_{u₀}` of the sections of class `H^{3,δ₀}` along the centre `u₀` on the two spheres.

* `p1kv_hat_cont`, `p1kv_sec_cont`: a section is continuous iff it is continuous in `ℝ³`;
* `p1kv_in_main`, `p1kv_in_ghost`: the section on one sphere, cut off near the node and read in
  `ℝ³`, as an sc-operator;
* **`p1kv_sup_two`**: for a smooth `n(z, P, V)` which vanishes for `z` near the nodal points, the
  map `(p, v) ↦ n(z, p(z), v(z))` from `E_{u₀} × E_{u₀}` to `E_{u₀}` is sc-smooth, jointly in `p`,
  `v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

/-! ## 1. Continuity in `ℝ³` -/

section Cont

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

/-- A continuous section is continuous in `ℝ³`. -/
theorem p1kv_hat_cont (hu : Continuous u) {η : Section E2 X} (hc : IsContSection u η) :
    Continuous fun y => incD (u y) (η y) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h2 : ContinuousAt (fun y => extChartAt 𝐈 (u y₀) (u y)) y₀ :=
    (continuousAt_extChartAt (u y₀)).comp hu.continuousAt
  have h3 : ContinuousAt (fun y => fderiv ℝ (s2Inc (u y₀)) (extChartAt 𝐈 (u y₀) (u y))
      (tangentCoordChange 𝐈 (u y) (u y₀) (u y) (η y))) y₀ :=
    (((contDiff_s2Inc (u y₀)).continuous_fderiv (by simp)).continuousAt.comp h2).clm_apply (hc y₀)
  refine h3.congr ?_
  filter_upwards [hu.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝐈) (u y₀))] with y hy
  exact (p1ns_incD_chart (u y₀) (u y) hy _).symm

/-- A section which is continuous in `ℝ³` is continuous. -/
theorem p1kv_sec_cont (hu : Continuous u) {η : Section E2 X}
    (h : Continuous fun y => incD (u y) (η y)) : IsContSection u η := fun y₀ => by
  have h1 : ContinuousAt (fun y => lbM (u y₀) (extChartAt 𝐈 (u y₀) (u y))) y₀ :=
    (contDiff_lbM (u y₀)).continuous.continuousAt.comp
      ((continuousAt_extChartAt (u y₀)).comp hu.continuousAt)
  refine (h1.clm_apply h.continuousAt).congr ?_
  filter_upwards [hu.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝐈) (u y₀))] with y hy
  have e : (extChartAt 𝐈 (u y₀)).symm (extChartAt 𝐈 (u y₀) (u y)) = u y :=
    (extChartAt 𝐈 (u y₀)).left_inv hy
  have := lbM_incD (u y₀) (extChartAt 𝐈 (u y₀) (u y)) (η y)
  rwa [e] at this

/-- The section `retrD (N)` for a continuous `N` with values in `ℝ³`. -/
theorem p1kv_retrD_cont (hu : Continuous u) {N : X.S → E3} (hN : Continuous N) :
    IsContSection u fun y => (retrD (u y) (N y) : E2) := by
  refine p1kv_sec_cont hu ?_
  have h : Continuous fun y => p1wiP (u y : E3) (N y) :=
    ((contDiff_p1wiP.continuous).comp (continuous_subtype_val.comp hu)).clm_apply hN
  exact h.congr fun y => (p1wi_incD_retrD (u y) (N y)).symm

end Cont

/-! ## 2. The sections on the two spheres as inputs -/

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) (As : SectionAtlas (E := E2) sphere3 ncMU)

/-- `y ↦ θ(y) D(ιφ⁻¹)(φ y)` is smooth, for a smooth `θ` which vanishes at height `≤ 0`. -/
lemma p1kv_Dv_smooth {θ : S2 → ℝ} (hθ : ContMDiff 𝐈 𝓘(ℝ) ∞ θ) (h : ∀ y, p1nsHt y ≤ 0 → θ y = 0) :
    ContMDiff 𝐈 𝓘(ℝ, E2 →L[ℝ] E3) ∞ fun y => θ y • p1nc1Dv y := fun y => by
  by_cases hy : y = -pt 2
  · refine (contMDiffAt_const (c := (0 : E2 →L[ℝ] E3))).congr_of_eventuallyEq ?_
    have h2 : p1nsHt y < 0 := by rw [hy, p1nsHt_neg_two]; norm_num
    filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually (gt_mem_nhds h2)] with x hx
    rw [h x hx.le, zero_smul]
  · exact (hθ y).smul (contMDiffAt_p1nc1Dv hy)

include hG h1 in
/-- **The section on the main sphere**, cut off near the node and read in `ℝ³`. -/
theorem p1kv_in_main {lo hi : ℝ} (hlo : 0 < lo) (h : lo < hi) (hi1 : hi < 1) :
    ∃ X : ScOperator (blocks (p1NAtlas A hA) δ h0 hmono) (blocks (p1nsCst E3 As) δ h0 hmono),
      ∀ (η : Section E2 twoSpheres) (v : (blocks (p1NAtlas A hA) δ h0 hmono) 0),
        IsRep (A := p1NAtlas A hA) η v → IsRep (A := p1nsCst E3 As)
          (fun y => p1ccHi lo hi y • incD y (η (Sum.inl y))) (X 0 v) := by
  obtain ⟨hi', h2, h3⟩ := exists_between hi1
  obtain ⟨T₁, hT₁⟩ := t4kk_transOut_side (p1nsCst E3 As) δ h0 hmono (p1nsCst E3 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) true (p1ccHi lo hi) (p1ccHi_near h hi1)
  obtain ⟨T₂, hT₂⟩ := t4kk_transOut_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) true (p1ccHi hi hi') (p1ccHi_near h2 h3)
  have hψ : ContMDiff 𝐈 𝓘(ℝ) ∞ p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff
  have hχ : ContMDiff 𝐈 𝓘(ℝ) ∞ p1nsChit := contMDiff_p1nsCut _ _
  have hχ0 : ∀ y, p1nsHt y ≤ -1 / 2 → p1nsChit y = 0 := fun y hy => p1nsChit_eq_zero hy
  obtain ⟨F, hF⟩ := p1kv_exists_mat As δ h0 hmono (p1kv_Dv_smooth
    (θ := fun y => p1ccHi lo hi y * (1 - p1nsPsi y))
    ((p1ccHi lo hi).contMDiff.mul (contMDiff_const.sub hψ))
    fun y hy => by rw [p1nsPsi_eq_one (by linarith), sub_self, mul_zero])
  refine ⟨T₁.comp (p1nsMul1 hA δ h0 hmono hψ) +
    F.comp (T₂.comp (p1nsMul2 hA δ h0 hmono hχ hχ0)), fun η v hv => ?_⟩
  have r1 := hT₁ _ _ (p1ns_mul1_isRep hA δ h0 hmono hψ h1 p1nsPsi_node hv)
  have r2 := hF _ _ (hT₂ _ _ (p1ns_mul2_isRep hA δ h0 hmono hχ hχ0 h1
    (fun y hy => p1nsChit_eq_one (by linarith)) hv))
  refine p1ns_isRep_congr ?_ (r1.add r2)
  funext (y : S2)
  have k1 : p1nsPsi (pt 2) = 0 := p1nsPsi_eq_zero (by rw [p1nsHt_pt2]; norm_num)
  change (p1ccHi lo hi y • (p1nsPsi y • incD y (η (Sum.inl y))) + (1 - p1ccHi lo hi y) •
      (p1nsPsi (pt 2) • incD (pt 2) (η (Sum.inl (pt 2))))) +
    (p1ccHi lo hi y * (1 - p1nsPsi y)) • p1nc1Dv y (p1ccHi hi hi' y • (p1nsChit y •
      tangentCoordChange 𝐈 y (pt 2 : S2) y (η (Sum.inl y))) + (1 - p1ccHi hi hi' y) •
        p1nsZeta p1nsChit η (Sum.inl (pt 2))) = _
  rw [k1, zero_smul, smul_zero, add_zero]
  by_cases hy : p1ccHi lo hi y = 0
  · rw [hy, zero_mul, zero_smul, zero_smul, zero_smul, zero_add]
  have hy' : p1nsHt y ≤ hi := p1ccHi_ht h hy
  by_cases hy2 : p1nsHt y ≤ 4 / 5
  · rw [p1nsPsi_eq_one hy2, sub_self, mul_zero, zero_smul, add_zero, one_smul]
  · have hy3 : 4 / 5 < p1nsHt y := not_le.1 hy2
    have hs : y ∈ (extChartAt 𝐈 (pt 2 : S2)).source := p1ns_mem_source_pt2 (by linarith)
    rw [p1ccHi_one h2 hy', one_smul, sub_self, zero_smul, add_zero,
      p1nsChit_eq_one (by linarith), one_smul, p1nc1Dv_eq hs,
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hs⟩, mem_extChartAt_source y⟩,
      tangentCoordChange_self (mem_extChartAt_source y), smul_smul, ← add_smul]
    congr 1
    ring

include hG h1 in
/-- **The section on the second sphere**, cut off near the node and read in `ℝ³`. -/
theorem p1kv_in_ghost {lo hi : ℝ} (h : lo < hi) (hi1 : hi < 1) :
    ∃ X : ScOperator (blocks (p1NAtlas A hA) δ h0 hmono) (blocks (p1nsCst E3 As) δ h0 hmono),
      ∀ (η : Section E2 twoSpheres) (v : (blocks (p1NAtlas A hA) δ h0 hmono) 0),
        IsRep (A := p1NAtlas A hA) η v → IsRep (A := p1nsCst E3 As)
          (fun y => p1ccHi lo hi y • incD (pt 2) (η (Sum.inr y))) (X 0 v) := by
  obtain ⟨hi', h2, h3⟩ := exists_between hi1
  obtain ⟨T₂, hT₂⟩ := t4kk_transOut_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) false (p1ccHi hi hi') (p1ccHi_near h2 h3)
  have hχ : ContMDiff 𝐈 𝓘(ℝ) ∞ p1nsChit := contMDiff_p1nsCut _ _
  have hχ0 : ∀ y, p1nsHt y ≤ -1 / 2 → p1nsChit y = 0 := fun y hy => p1nsChit_eq_zero hy
  obtain ⟨F, hF⟩ := p1kv_exists_mat As δ h0 hmono (M := fun y => p1ccHi lo hi y • incD (pt 2))
    ((p1ccHi lo hi).contMDiff.smul contMDiff_const)
  refine ⟨F.comp (T₂.comp (p1nsMul2 hA δ h0 hmono hχ hχ0)), fun η v hv => ?_⟩
  have r2 := hF _ _ (hT₂ _ _ (p1ns_mul2_isRep hA δ h0 hmono hχ hχ0 h1
    (fun y hy => p1nsChit_eq_one (by linarith)) hv))
  refine p1ns_isRep_congr ?_ r2
  funext (y : S2)
  change p1ccHi lo hi y • incD (pt 2) (p1ccHi hi hi' y • η (Sum.inr y) +
    (1 - p1ccHi hi hi' y) • η (Sum.inr (pt 2))) = _
  by_cases hy : p1ccHi lo hi y = 0
  · rw [hy, zero_smul, zero_smul]
  · rw [p1ccHi_one h2 (p1ccHi_ht h hy), one_smul, sub_self, zero_smul, add_zero]

/-! ## 3. The composition on `E_{u₀}` -/

variable (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηA" => p1NEta hA δ h0 hmono hD

/-- The value of a section in `ℝ³`. -/
abbrev p1kvH (x : (p1NEuSc hA δ h0 hmono hD) 0) (z : twoSpheres.S) : E3 :=
  incD (p1NFold z) (p1NEta hA δ h0 hmono hD x z)

lemma p1kvH_cont (x : EU 0) : Continuous (p1kvH hA δ h0 hmono hD x) :=
  p1kv_hat_cont contMDiff_p1NFold.continuous (p1NEta_spec hA δ h0 hmono hD x).1

include hG h1 As in
/-- **The superposition theorem on `E_{u₀}`.** -/
theorem p1kv_sup_two {n : twoSpheres.S × (E3 × E3) → E3}
    (hn : ContMDiff (𝐈.prod 𝓘(ℝ, E3 × E3)) 𝓘(ℝ, E3) ∞ n) {H : ℝ} (hH : H < 1)
    (hn0 : ∀ b y, H < p1nsHt y → ∀ w, n (t4kkι b y, w) = 0) (hn1 : n (Sum.inl (pt 1), (0, 0)) = 0) :
    ∃ N : ((EU).prod EU) 0 → EU 0, IsScSmooth univ N ∧ ∀ q z, ηA (N q) z =
      retrD (p1NFold z) (n (z, (p1kvH hA δ h0 hmono hD q.1 z, p1kvH hA δ h0 hmono hD q.2 z))) := by
  set lo := max H (19 / 20) with hlo
  have hlo1 : lo < 1 := max_lt hH (by norm_num)
  have hlo0 : 19 / 20 ≤ lo := le_max_right _ _
  obtain ⟨hi, h2, h3⟩ := exists_between hlo1
  obtain ⟨X₁, hX₁⟩ := p1kv_in_main hA δ h0 hmono hG h1 As (by linarith) h2 h3
  obtain ⟨X₂, hX₂⟩ := p1kv_in_ghost hA δ h0 hmono hG h1 As h2 h3
  have hι : ∀ b, ContMDiff 𝐈 𝐈 ∞ (t4kkι b) := t4kk_contMDiff_ι
  have hnb : ∀ b, ContMDiff (𝐈.prod 𝓘(ℝ, E3 × E3)) 𝓘(ℝ, E3) ∞
      fun q : S2 × (E3 × E3) => n (t4kkι b q.1, q.2) := fun b =>
    hn.comp (((hι b).comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨⟨N₁, hN₁, r₁⟩, -⟩ := p1kv_exists_sup As δ h0 hmono (hnb true)
  obtain ⟨-, N₂, hN₂, r₂⟩ := p1kv_exists_sup As δ h0 hmono (hnb false)
  obtain ⟨T, hT⟩ := t4kk_transIn_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) false (p1ccHi lo hi) (p1ccHi_near h2 h3)
  set iE := (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp with hiE
  have hd : IsScDomain ((EU).prod EU) univ := isScDomain_univ _
  have hin : ∀ X : ScOperator (blocks (p1NAtlas A hA) δ h0 hmono)
      (blocks (p1nsCst E3 As) δ h0 hmono),
      IsScSmooth (E := (EU).prod EU) univ
        (scPair (fun q => X 0 q.1.1) fun q => X 0 q.2.1) := fun X =>
    (((X.comp iE).comp (ScBanach.prodFstOp EU EU)).isScSmooth hd).scPair hd
      (((X.comp iE).comp (ScBanach.prodSndOp EU EU)).isScSmooth hd)
  set W₁ : ((EU).prod EU) 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0 := fun q =>
    p1nnMain hA δ h0 hmono As δ h0 hmono (p1ccHi lo hi) (p1ccHi_near h2 h3) 0
      (N₁ (X₁ 0 q.1.1, X₁ 0 q.2.1)) with hW₁
  set W₂ : ((EU).prod EU) 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0 := fun q =>
    ((p1nseMt hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero).comp T) 0
      (N₂ (X₂ 0 q.1.1, X₂ 0 q.2.1)) with hW₂
  have sW₁ : IsScSmooth univ W₁ := isScSmooth_p1nnMain hA δ h0 hmono As δ h0 hmono _ _ isOpen_univ
    (IsScSmooth.comp hd (isScDomain_univ _) hN₁ (hin X₁) (mapsTo_univ _ _))
  have sW₂ : IsScSmooth univ W₂ := IsScSmooth.comp hd (isScDomain_univ _)
    (ScOperator.isScSmooth _ (isScDomain_univ _))
    (IsScSmooth.comp hd (isScDomain_univ _) hN₂ (hin X₂) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  set S : ((EU).prod EU) 0 → Section E2 twoSpheres := fun q z => retrD (p1NFold z)
    (n (z, (p1kvH hA δ h0 hmono hD q.1 z, p1kvH hA δ h0 hmono hD q.2 z))) with hS
  have hz : ∀ b y, p1ccHi lo hi y ≠ 1 → ∀ w, n (t4kkι b y, w) = 0 := fun b y hy w => by
    refine hn0 b y ?_ w
    by_contra hc
    exact hy (p1ccHi_one h2 ((not_lt.1 hc).trans (le_max_left _ _)))
  have hcut : ∀ b y (P V : E3), n (t4kkι b y, (p1ccHi lo hi y • P, p1ccHi lo hi y • V)) =
      n (t4kkι b y, (P, V)) := fun b y P V => by
    by_cases hy : p1ccHi lo hi y = 1
    · rw [hy, one_smul, one_smul]
    · rw [hz b y hy, hz b y hy]
  have hrep : ∀ q, IsRep (A := p1NAtlas A hA) (S q) (W₁ q + W₂ q) := fun q => by
    have v1 := (p1NEta_spec hA δ h0 hmono hD q.1).2.2.1
    have v2 := (p1NEta_spec hA δ h0 hmono hD q.2).2.2.1
    have a1 := p1nnMain_isRep hA δ h0 hmono As δ h0 hmono (p1ccHi lo hi) (p1ccHi_near h2 h3) h1
      (fun y hy => p1ccHi_one h2 (by linarith)) (r₁ _ _ (X₁ 0 q.1.1, X₁ 0 q.2.1)
        (hX₁ _ _ v1) (hX₁ _ _ v2))
    have a2 := p1nseMt_isRep hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero h1 p1nnTh_one
      (hT _ _ (r₂ _ _ (X₂ 0 q.1.1, X₂ 0 q.2.1) (hX₂ _ _ v1) (hX₂ _ _ v2)))
    refine p1ns_isRep_congr ?_ (a1.add a2)
    funext z
    have e : ∀ (b : Bool) (c : S2) (y : S2) (P V : E3), p1ccHi lo hi y • (retrD c
        (n (t4kkι b y, (p1ccHi lo hi y • P, p1ccHi lo hi y • V))) : E2) =
        retrD c (n (t4kkι b y, (P, V))) := fun b c y P V => by
      rw [hcut]
      by_cases hy : p1ccHi lo hi y = 1
      · rw [hy, one_smul]
      · rw [hz b y hy, map_zero, smul_zero]
    rcases z with y | y
    · change _ + p1nnTh y • tangentCoordChange 𝐈 (pt 2 : S2) y y (0 : E2) = _
      rw [map_zero, smul_zero, add_zero]
      exact e true y y _ _
    · change (0 : E2) + _ = _
      rw [zero_add]
      exact e false (pt 2) y _ _
  have hcs : ∀ q, IsContSection p1NFold (S q) := fun q =>
    p1kv_retrD_cont contMDiff_p1NFold.continuous (hn.continuous.comp
      (continuous_id.prodMk ((p1kvH_cont hA δ h0 hmono hD q.1).prodMk
        (p1kvH_cont hA δ h0 hmono hD q.2))))
  have hmem : ∀ q, W₁ q + W₂ q ∈ p1NEu hA δ h0 hmono := fun q => by
    refine (mem_p1NEu_iff hA δ h0 hmono).2 ⟨_, hcs q, p1nc1_matching ?_, hrep q, ?_⟩
    · have e : ∀ b, n (t4kkι b (pt 2), (p1kvH hA δ h0 hmono hD q.1 (t4kkι b (pt 2)),
          p1kvH hA δ h0 hmono hD q.2 (t4kkι b (pt 2)))) = 0 := fun b =>
        hn0 b (pt 2) (by rw [p1nsHt_pt2]; exact hH) _
      exact ((congrArg (retrD (pt 2)) (e true)).trans (map_zero _)).trans
        ((congrArg (retrD (pt 2)) (e false)).trans (map_zero _)).symm
    · have e : ∀ x : EU 0, p1kvH hA δ h0 hmono hD x (Sum.inl (pt 1)) = 0 := fun x => by
        exact (congrArg (incD (pt 1)) (p1NEta_spec hA δ h0 hmono hD x).2.2.2).trans (map_zero _)
      change retrD _ (n (_, (p1kvH hA δ h0 hmono hD q.1 (Sum.inl (pt 1)),
        p1kvH hA δ h0 hmono hD q.2 (Sum.inl (pt 1))))) = 0
      rw [e, e, hn1, map_zero]
  refine ⟨scCod (p1n_isScSubspace_Eu hA δ h0 hmono hD) (fun q => W₁ q + W₂ q),
    isScSmooth_scCod _ isOpen_univ (sW₁.add hd sW₂) fun q _ => hmem q, fun q z => ?_⟩
  have e := scCod_val (p1n_isScSubspace_Eu hA δ h0 hmono hD) (f := fun q => W₁ q + W₂ q) (hmem q)
  exact congrFun (p1NEta_eq hA δ h0 hmono hD (hcs q) (e.symm ▸ hrep q)) z

end Two

end GWMemoir

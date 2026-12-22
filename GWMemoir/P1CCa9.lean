import GWMemoir.P1CCa8
import GWMemoir.P1MXa6

/-!
# The corner charts near two nodes: sections with replaced parts at the two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and
Lemmas 3.14–3.17 (the transitions between charts of the same type), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`, near a stable map on the chain `A – B – C`.

* `p1ccUx x`: the map `exp_{u_c}(η_x)` of the chain; its values at the points of `A`, `B`, `C` are
  those of `exp_{u₀}` of the sections at the two nodes (`p1ccUx_OA_inl`, `p1ccUx_OA_inr`,
  `p1ccUx_PB_inl`, `p1ccUx_PB_inr`);
* **`p1ccIns T P₁ P₂`** `= T + X_A(P₁ − O_A T) + X_B(P₂ − P_B T)`: the section `T` with its parts at
  the two nodes replaced by those of `P₁ ∈ E₁`, `P₂ ∈ E₂`; sc-smooth in its data
  (**`p1ccIns_smooth`**);
* for `P₁, P₂` which agree with the sections of `T` below a height `τ ≥ 9/10`
  (`P1mxLow`), its map is that of `P₁` on `A` and on the upper half of `B`, that of `P₂` on the
  lower end of `B` and on `C`, and that of `T` on the middle part of `B`
  (**`p1ccIns_A`**, **`p1ccIns_Bu`**, **`p1ccIns_Bl`**, **`p1ccIns_Bm`**, **`p1ccIns_C`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The map of a point of the chart -/

section U

variable {C : NTChart chain3 ntCentre3}

/-- **The map `exp_{u_c}(η_x)`** on the chain. -/
def p1ccUx (x : (ntEuSc C) 0) : chain3.X.S → S2 := ntExp ntCentre3 p1NLoc (ntocEta C x)

lemma p1ccUx_A (x : (ntEuSc C) 0) (y : S2) :
    p1ccUx x (NTSph.comp chain3.k 0 y) = p1NLoc.ex ⟨y, ntocEta C x (NTSph.comp chain3.k 0 y)⟩ :=
  p1cg_cmp_main p1NLoc _ y

/-- `ex(e₂, v) = φ⁻¹(v)`. -/
lemma p1cc_ex_pt2 (v : E2) : p1NLoc.ex ⟨pt 2, v⟩ = (φp).symm v := by
  rw [p1NLoc_chart (x := (pt 2 : S2)) (mem_extChartAt_source _)
    (p1lCen_eq_pt (by
      change 1 / 2 ≤ p1nsHt (pt 2); rw [p1nsHt_pt2]; norm_num)), p1ng_phi_pt2, zero_add,
    tangentCoordChange_self (mem_extChartAt_source _)]

/-- At a ghost sphere the map is `φ⁻¹(η)`. -/
lemma p1ccUx_gh (x : (ntEuSc C) 0) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (y : S2) :
    p1ccUx x (NTSph.comp chain3.k v y) = (φp).symm (ntocEta C x (NTSph.comp chain3.k v y)) :=
  (p1cg_cmp_ghost p1NLoc _ hv y).trans (p1cc_ex_pt2 _)

variable (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (h1 : ∀ j, C.A.s0 j = 1)

theorem p1ccUx_OA_inl (x : (ntEuSc C) 0) (y : S2) :
    p1NPre p1NLoc (p1ccEt1 C (p1ccOA hσ 0 x)) (Sum.inl y) =
      p1ccUx x (NTSph.comp chain3.k 0 y) := by
  rw [p1ccOA_eta, p1ccUx_A]; rfl

theorem p1ccUx_OA_inr (x : (ntEuSc C) 0) {y : S2} (hy : -1 / 2 ≤ p1nsHt y) :
    p1NPre p1NLoc (p1ccEt1 C (p1ccOA hσ 0 x)) (Sum.inr y) =
      p1ccUx x (NTSph.comp chain3.k 1 y) := by
  rw [p1ccOA_eta]
  change p1NLoc.ex ⟨pt 2, p1ccZA (ntocEta C x) (Sum.inr y)⟩ = _
  rw [p1ccZA_inr, p1csTh1_one hy, one_smul, p1cc_ex_pt2, p1ccUx_gh _ (by decide)]

/-- **Near the second node the map of `p1ccPB x` on the main sphere is that of the chain at
`B ∘ r`.** -/
theorem p1ccUx_PB_inl (x : (ntEuSc C) 0) {y : S2} (hy : 399 / 400 ≤ p1nsHt y) :
    p1NPre p1NLoc (p1ccEt2 C (p1ccPB h1 x)) (Sum.inl y) =
      p1ccUx x (NTSph.comp chain3.k 1 (gwIso_R y)) := by
  have hs : y ∈ (φp).source := p1ns_mem_source_pt2 (by linarith)
  have hne : y ≠ -pt 2 := fun h => by rw [h, p1nsHt_neg_two] at hy; norm_num at hy
  rw [p1ccPB_eta, p1ccUx_gh _ (by decide)]
  change p1NLoc.ex ⟨y, p1ccZB (ntocEta C x) (Sum.inl y) + p1ccCf y⟩ = _
  have hh : 1 / 2 ≤ p1nsHt y := by linarith
  rw [p1NLoc_chart hs (p1lCen_eq_pt hh), map_add, p1ccCf_read hne, p1ccCc_one hy,
    p1ccZB_inl, p1ccTh_one (by linarith), p1csTh1_one (by linarith), one_smul, one_smul, one_smul,
    tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source y⟩, hs⟩, tangentCoordChange_self hs]
  congr 1
  abel

theorem p1ccUx_PB_inr (x : (ntEuSc C) 0) (y : S2) :
    p1NPre p1NLoc (p1ccEt2 C (p1ccPB h1 x)) (Sum.inr y) = p1ccUx x (NTSph.comp chain3.k 2 y) := by
  rw [p1ccPB_eta, p1ccUx_gh _ (by decide)]
  change p1NLoc.ex ⟨pt 2, p1ccZB (ntocEta C x) (Sum.inr y) + p1ccCe (Sum.inr y)⟩ = _
  rw [p1ccCe_inr, add_zero, p1ccZB_inr, p1cc_ex_pt2]

end U

/-! ## 2. The insertion -/

section Ins

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)

/-- **The section `T` with the parts at the two nodes replaced** by those of `P₁`, `P₂`. -/
def p1ccIns (T : (ntEuSc C) 0) (P₁ : (p1ccE1 C) 0) (P₂ : (p1ccE2 C) 0) : (ntEuSc C) 0 :=
  T + p1ccXA h1 hσ 0 (P₁ - p1ccOA hσ 0 T) + p1ccXB h1 hσ 0 (P₂ - p1ccPB h1 T)

/-- The insertion is sc-smooth in its data. -/
theorem p1ccIns_smooth {S : ScBanach} {V : Set (S 0)} (hV : IsScDomain S V)
    {T : S 0 → (ntEuSc C) 0} {P₁ : S 0 → (p1ccE1 C) 0} {P₂ : S 0 → (p1ccE2 C) 0}
    (hT : IsScSmooth V T) (h₁ : IsScSmooth V P₁) (h₂ : IsScSmooth V P₂) :
    IsScSmooth V fun s => p1ccIns hσ h1 (T s) (P₁ s) (P₂ s) := by
  have hu := fun E : ScBanach => isScDomain_univ E
  have a1 : IsScSmooth V fun s => p1ccOA hσ 0 (T s) :=
    IsScSmooth.comp hV (hu _) ((p1ccOA hσ).isScSmooth (hu _)) hT (mapsTo_univ _ _)
  have a2 : IsScSmooth V fun s => p1ccPB h1 (T s) :=
    IsScSmooth.comp hV (hu _) (p1ccPB_smooth h1 (hu _)) hT (mapsTo_univ _ _)
  have b1 : IsScSmooth V fun s => p1ccXA h1 hσ 0 (P₁ s - p1ccOA hσ 0 (T s)) :=
    IsScSmooth.comp hV (hu _) ((p1ccXA h1 hσ).isScSmooth (hu _)) (h₁.sub hV a1)
      (mapsTo_univ _ _)
  have b2 : IsScSmooth V fun s => p1ccXB h1 hσ 0 (P₂ s - p1ccPB h1 (T s)) :=
    IsScSmooth.comp hV (hu _) ((p1ccXB h1 hσ).isScSmooth (hu _)) (h₂.sub hV a2)
      (mapsTo_univ _ _)
  exact (hT.add hV b1).add hV b2

lemma p1cc_eta_sub {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
    (x x' : (p1NEuSc hA δ h0 hmono hD) 0) :
    p1NEta hA δ h0 hmono hD (x - x') = p1NEta hA δ h0 hmono hD x - p1NEta hA δ h0 hmono hD x' := by
  rw [eq_sub_iff_add_eq, ← p1ce_eta_add, sub_add_cancel]

/-- The section of the insertion. -/
theorem p1ccIns_eta (T : (ntEuSc C) 0) (P₁ : (p1ccE1 C) 0) (P₂ : (p1ccE2 C) 0) :
    ntocEta C (p1ccIns hσ h1 T P₁ P₂) = ntocEta C T +
      p1ccSA (p1ccEt1 C P₁ - p1ccEt1 C (p1ccOA hσ 0 T)) +
      p1ccSB (p1ccEt2 C P₂ - p1ccEt2 C (p1ccPB h1 T)) := by
  rw [p1ccIns, p1cc_eta_add, p1cc_eta_add, p1ccXA_eta, p1ccXB_eta]
  exact congrArg₂ (· + ·) (congrArg (_ + ·) (congrArg p1ccSA (p1cc_eta_sub _ _ _ _ _ _ _)))
    (congrArg p1ccSB (p1cc_eta_sub _ _ _ _ _ _ _))

variable {hσ h1}
variable {T : (ntEuSc C) 0} {P₁ : (p1ccE1 C) 0} {P₂ : (p1ccE2 C) 0} {σ : ℝ}

lemma p1cc_ht_pt {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : 399 / 400 ≤ p1nsHt (p1ng1Pt s t) := by
  rw [p1ng1Pt, p1nsHt_symm, norm_expPolar]
  set r := Real.exp (-2 * Real.pi * (s + 1, t).1) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have h1 : r ≤ Real.exp (-1) ^ 6 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [Real.pi_gt_three]
  have h2 := Real.exp_neg_one_lt_half
  have he := (Real.exp_pos (-1)).le
  have h3 : Real.exp (-1) ^ 6 ≤ (1 / 2) ^ 6 := pow_le_pow_left₀ he h2.le 6
  have h4 : r ≤ 1 / 64 := by linarith [h1.trans h3, (by norm_num : ((1 : ℝ) / 2) ^ 6 = 1 / 64)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma p1cc_R_ht (y : S2) : p1nsHt (gwIso_R y) = -p1nsHt y := p1nsHt_R y

section Vals

variable (hs : 0 ≤ σ) (L₁ : P1mxLow (p1ccEt1 C (p1ccOA hσ 0 T)) (p1ccEt1 C P₁) σ)
  (L₂ : P1mxLow (p1ccEt2 C (p1ccPB h1 T)) (p1ccEt2 C P₂) σ)

include hs L₁ in
/-- **On `A` the map of the insertion is that of `P₁`.** -/
theorem p1ccIns_A (y : S2) :
    p1ccUx (p1ccIns hσ h1 T P₁ P₂) (NTSph.comp chain3.k 0 y) =
      p1NPre p1NLoc (p1ccEt1 C P₁) (Sum.inl y) := by
  rw [p1ccUx_A]
  change _ = p1NLoc.ex ⟨y, p1ccEt1 C P₁ (Sum.inl y)⟩
  congr 2
  rw [p1ccIns_eta]
  change ntocEta C T (NTSph.comp chain3.k 0 y) + p1ccSA _ (NTSph.comp chain3.k 0 y) +
    p1ccSB _ (NTSph.comp chain3.k 0 y) = _
  rw [p1ccSB_A, add_zero, p1ccSA_A]
  have e : ntocEta C T (NTSph.comp chain3.k 0 y) = p1ccEt1 C (p1ccOA hσ 0 T) (Sum.inl y) := by
    rw [p1ccOA_eta, p1ccZA_inl]
  rw [e]
  change _ + p1ccTh y • (p1ccEt1 C P₁ (Sum.inl y) - p1ccEt1 C (p1ccOA hσ 0 T) (Sum.inl y)) = _
  by_cases hy : 9 / 10 ≤ p1nsHt y
  · rw [p1ccTh_one hy, one_smul]; abel
  · rw [(L₁ y ((not_le.1 hy).trans_le (le_trans (by norm_num) (p1cc_ht_pt hs 0)))).1, sub_self,
      smul_zero, add_zero]

include hs L₁ L₂ in
/-- **On the upper half of `B` the map of the insertion is that of `P₁`.** -/
theorem p1ccIns_Bu {y : S2} (hy : 0 ≤ p1nsHt y) :
    p1ccUx (p1ccIns hσ h1 T P₁ P₂) (NTSph.comp chain3.k 1 y) =
      p1NPre p1NLoc (p1ccEt1 C P₁) (Sum.inr y) := by
  rw [p1ccUx_gh _ (by decide)]
  change _ = p1NLoc.ex ⟨pt 2, p1ccEt1 C P₁ (Sum.inr y)⟩
  rw [p1cc_ex_pt2, p1ccIns_eta]
  congr 1
  change ntocEta C T (NTSph.comp chain3.k 1 y) + p1ccSA _ (NTSph.comp chain3.k 1 y) +
    p1ccSB _ (NTSph.comp chain3.k 1 y) = _
  have e : ntocEta C T (NTSph.comp chain3.k 1 y) = p1ccEt1 C (p1ccOA hσ 0 T) (Sum.inr y) := by
    rw [p1ccOA_eta, p1ccZA_inr, p1csTh1_one (by linarith), one_smul]
  rw [p1ccSB_B, p1ccSA_B, p1nsChit_one hy, sub_self, zero_smul, add_zero, one_smul, e]
  change _ + (p1ccEt1 C P₁ (Sum.inr y) - p1ccEt1 C (p1ccOA hσ 0 T) (Sum.inr y)) = _
  abel

include hs L₁ L₂ in
/-- **On the middle part of `B` the map of the insertion is that of `T`.** -/
theorem p1ccIns_Bm {y : S2} (hy : p1nsHt y < p1nsHt (p1ng1Pt σ 0))
    (hy' : p1nsHt (gwIso_R y) < p1nsHt (p1ng1Pt σ 0)) :
    p1ccUx (p1ccIns hσ h1 T P₁ P₂) (NTSph.comp chain3.k 1 y) =
      p1ccUx T (NTSph.comp chain3.k 1 y) := by
  rw [p1ccUx_gh _ (by decide), p1ccUx_gh _ (by decide), p1ccIns_eta]
  congr 1
  change ntocEta C T (NTSph.comp chain3.k 1 y) + p1ccSA _ (NTSph.comp chain3.k 1 y) +
    p1ccSB _ (NTSph.comp chain3.k 1 y) = _
  rw [p1ccSB_B, p1ccSA_B]
  change _ + p1nsChit y • (p1ccEt1 C P₁ (Sum.inr y) - p1ccEt1 C (p1ccOA hσ 0 T) (Sum.inr y)) +
    (1 - p1nsChit y) • (p1nsChit (gwIso_R y) • tangentCoordChange 𝓘(ℝ, E2) (gwIso_R y) (pt 2 : S2)
      (gwIso_R y) (p1ccEt2 C P₂ (Sum.inl (gwIso_R y)) -
        p1ccEt2 C (p1ccPB h1 T) (Sum.inl (gwIso_R y)))) = _
  rw [(L₁ y hy).2, (L₂ _ hy').1, sub_self, sub_self, map_zero, smul_zero, smul_zero, smul_zero,
    add_zero, add_zero]

include hs L₁ L₂ in
/-- **On the lower end of `B` the map of the insertion is that of `P₂`.** -/
theorem p1ccIns_Bl {y : S2} (hy : 399 / 400 ≤ p1nsHt y) :
    p1ccUx (p1ccIns hσ h1 T P₁ P₂) (NTSph.comp chain3.k 1 (gwIso_R y)) =
      p1NPre p1NLoc (p1ccEt2 C P₂) (Sum.inl y) := by
  have hsr : y ∈ (φp).source := p1ns_mem_source_pt2 (by linarith)
  have hR : gwIso_R (gwIso_R y) = y := gwIso_R_R y
  have e0 := p1ccUx_PB_inl h1 T hy
  rw [p1ccUx_gh _ (by decide)] at e0 ⊢
  have e1 : ∀ v : E2, p1NLoc.ex ⟨y, v⟩ = (φp).symm (φp y +
      tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y v) := fun v =>
    p1NLoc_chart hsr (p1lCen_eq_pt (by change 1 / 2 ≤ p1nsHt y; linarith)) v
  change p1NLoc.ex ⟨y, p1ccEt2 C (p1ccPB h1 T) (Sum.inl y)⟩ = _ at e0
  change _ = p1NLoc.ex ⟨y, p1ccEt2 C P₂ (Sum.inl y)⟩
  rw [e1] at e0 ⊢
  have e2 := congrArg φp e0
  rw [p1ng_phi_symm, p1ng_phi_symm] at e2
  rw [p1ccIns_eta]
  congr 1
  change ntocEta C T (NTSph.comp chain3.k 1 (gwIso_R y)) +
    p1ccSA _ (NTSph.comp chain3.k 1 (gwIso_R y)) +
    p1ccSB _ (NTSph.comp chain3.k 1 (gwIso_R y)) = _
  rw [p1ccSB_B, p1ccSA_B, p1nsChit_zero (by rw [p1cc_R_ht]; linarith), hR, zero_smul, add_zero,
    sub_zero, one_smul, p1nsChit_one (by linarith), one_smul, ← e2]
  change _ + tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y
    (p1ccEt2 C P₂ (Sum.inl y) - p1ccEt2 C (p1ccPB h1 T) (Sum.inl y)) = _
  rw [map_sub]
  abel

include hs L₂ in
/-- **On `C` the map of the insertion is that of `P₂`.** -/
theorem p1ccIns_C (y : S2) :
    p1ccUx (p1ccIns hσ h1 T P₁ P₂) (NTSph.comp chain3.k 2 y) =
      p1NPre p1NLoc (p1ccEt2 C P₂) (Sum.inr y) := by
  rw [p1ccUx_gh _ (by decide)]
  change _ = p1NLoc.ex ⟨pt 2, p1ccEt2 C P₂ (Sum.inr y)⟩
  rw [p1cc_ex_pt2, p1ccIns_eta]
  congr 1
  change ntocEta C T (NTSph.comp chain3.k 2 y) + p1ccSA _ (NTSph.comp chain3.k 2 y) +
    p1ccSB _ (NTSph.comp chain3.k 2 y) = _
  have e : ntocEta C T (NTSph.comp chain3.k 2 y) = p1ccEt2 C (p1ccPB h1 T) (Sum.inr y) := by
    rw [p1ccPB_eta]
    change _ = p1ccZB (ntocEta C T) (Sum.inr y) + p1ccCe (Sum.inr y)
    rw [p1ccCe_inr, add_zero, p1ccZB_inr]
  rw [p1ccSA_C, p1ccSB_C, add_zero, e]
  change _ + (p1ccEt2 C P₂ (Sum.inr y) - p1ccEt2 C (p1ccPB h1 T) (Sum.inr y)) = _
  abel

end Vals

end Ins

end GWMemoir

import GWMemoir.P1BunU8
import GWMemoir.P1CCa9

/-!
# The sections and forms of the three charts of a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), §3.1 (p. 66) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* **`p1bucOC`** `: E_c → E₃`, with section `(θ Γ⁻¹ η_C, θ₁ η_B ∘ r)`, on the second node with the two
  spheres exchanged;
* `p1buc9_eta`: the two names for the section of a point of `E_c` agree;
* **`p1buc9_one`**, **`p1buc9_two`**, **`p1buc9_three`**: the forms `dg (⊕_a F) dD` of the corner chart
  at the two nodes are those of the charts on two spheres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The section on the exchanged spheres -/

section OC

variable (C : NTChart chain3 ntCentre3)

/-- The atlas of the exchanged spheres has dense smooth sections. -/
theorem p1bucD3 : P1NDense (p1buc3_A3_std C) C.δ C.h0 C.hmono :=
  p1n_dense _ _ _ _ (p1buc3_A3_glue C) C.hδ C.hδ0

/-- **The space of the second node with the two spheres exchanged.** -/
abbrev p1bucE3 : ScBanach := p1NEuSc (p1buc3_A3_std C) C.δ C.h0 C.hmono (p1bucD3 C)

/-- The section of a point of `E₃`. -/
abbrev p1bucEt3 (x : (p1bucE3 C) 0) : Section E2 twoSpheres :=
  p1NEta (p1buc3_A3_std C) C.δ C.h0 C.hmono (p1bucD3 C) x

/-- The section `(θ Γ⁻¹ η_C, θ₁ η_B ∘ r)`. -/
def p1bucZC (η : Section E2 chain3.X) : Section E2 twoSpheres :=
  p1nseZinv p1ccTh fun x => p1csZ2 η (p1bucS x)

lemma p1bucZC_inr (η : Section E2 chain3.X) (y : S2) :
    p1bucZC η (Sum.inr y) = p1csTh1 y • η (NTSph.comp chain3.k 1 (gwIso_R y)) := rfl

/-- The transfer into `p1NAtlas (p1bucA3 C)`. -/
def p1bucTrC : ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono)
    (blocks (p1NAtlas (p1bucA3 C) (p1buc3_A3_std C)) C.δ C.h0 C.hmono) :=
  (p1nseMt (p1buc3_A3_std C) C.δ C.h0 C.hmono (θ := p1ccTh) (contMDiff_p1nsCut _ _)
    fun _ h => p1ccTh_zero (by linarith)).comp (p1csOp2 C)

variable {C} (h1 : ∀ j, C.A.s0 j = 1)

include h1 in
theorem p1bucTrC_isRep {η : Section E2 chain3.X} {v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := C.ntAtlas) η v) :
    IsRep (A := p1NAtlas (p1bucA3 C) (p1buc3_A3_std C)) (p1bucZC η) (p1bucTrC C 0 v) :=
  p1nseMt_isRep _ _ _ _ (contMDiff_p1nsCut _ _) (fun _ h => p1ccTh_zero (by linarith))
    (p1buc3_A3_s0 C h1) (fun _ h => p1ccTh_one h) (p1buc3_rep_sw (p1bvA2_std C) (p1csOp2_isRep hv))

lemma p1buc9_S_cont : Continuous p1bucS := continuous_sum_swap

lemma p1buc9_S_matching {ζ : Section E2 twoSpheres} (hm : IsMatchingSection twoSpheres ζ) :
    IsMatchingSection twoSpheres fun x => ζ (p1bucS x) := by
  have e := hm (Sum.inl (pt 2)) (Sum.inr (pt 2)) (mem_singleton _)
  intro x y hxy
  have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e.symm
  · exact e

include h1 in
lemma p1bucOC_mem (x : (ntEuSc C) 0) :
    ((p1bucTrC C).comp (p1ccIn C)) 0 x ∈ p1NEu (p1buc3_A3_std C) C.δ C.h0 C.hmono := by
  have h := ntocEta_spec C x
  refine (mem_p1NEu_iff _ _ _ _).2 ⟨p1bucZC (ntocEta C x),
    p1cc_zinv_cont ((p1csZ2_continuous h.1).comp p1buc9_S_cont),
    p1cc_zinv_matching (p1buc9_S_matching (p1csZ2_matching h.2.1)),
    p1bucTrC_isRep h1 h.2.2.1, ?_⟩
  change p1ccTh (pt 1) • _ = _
  rw [p1ccTh_zero (by rw [p1nsHt_pt1]; norm_num), zero_smul]

/-- **`E_c → E₃`**, with section `(θ Γ⁻¹ η_C, θ₁ η_B ∘ r)`. -/
def p1bucOC : ScOperator (ntEuSc C) (p1bucE3 C) :=
  p1ccCod ((p1bucTrC C).comp (p1ccIn C)) _ (p1bucOC_mem h1)

/-- The section of `p1bucOC x`. -/
theorem p1bucOC_eta (x : (ntEuSc C) 0) :
    p1bucEt3 C (p1bucOC h1 0 x) = p1bucZC (ntocEta C x) :=
  p1NEta_eq _ _ _ _ _ (p1cc_zinv_cont ((p1csZ2_continuous (ntocEta_spec C x).1).comp p1buc9_S_cont))
    (p1bucTrC_isRep h1 (ntocEta_spec C x).2.2.1)

/-- The two names for the section of a point of `E_c`. -/
theorem p1buc9_eta (x : (ntEuSc C) 0) : ntKEta C x = ntocEta C x :=
  ntKEta_eq C (ntocEta_spec C x).1 (ntocEta_spec C x).2.2.1

lemma p1buc9_U (x : (ntEuSc C) 0) : p1byU (ntKEta C x) = p1ccUx x := by
  rw [p1buc9_eta]; rfl

/-- **The map of `p1bucOC x` on the second sphere is that of the chain at `B ∘ r`.** -/
theorem p1buc9_OC_inr (x : (ntEuSc C) 0) {y : S2} (hy : -1 / 2 ≤ p1nsHt y) :
    p1bxPre (p1bucEt3 C (p1bucOC h1 0 x)) (Sum.inr y) =
      p1ccUx x (NTSph.comp chain3.k 1 (gwIso_R y)) := by
  rw [p1bucOC_eta, p1ccUx_gh _ (by decide)]
  change p1NLoc.ex ⟨pt 2, p1bucZC (ntocEta C x) (Sum.inr y)⟩ = _
  rw [p1bucZC_inr, p1csTh1_one hy, one_smul, p1cc_ex_pt2]

/-- The map of `p1ccOB x` on the second sphere. -/
theorem p1buc9_OB_inr (x : (ntEuSc C) 0) (y : S2) :
    p1bxPre (p1ccEt2 C (p1ccOB h1 0 x)) (Sum.inr y) = p1ccUx x (NTSph.comp chain3.k 2 y) := by
  rw [p1ccOB_eta, p1ccUx_gh _ (by decide)]
  change p1NLoc.ex ⟨pt 2, p1ccZB (ntocEta C x) (Sum.inr y)⟩ = _
  rw [p1ccZB_inr, p1cc_ex_pt2]

end OC

/-! ## 2. The forms -/

section Cmp

variable {b : ℂ} (hb : ‖b‖ < 1 / 2) {W W' : twoSpheres.S → S2} {Φ Φ' : Form E2 twoSpheres}
  {g : HolAutS2} {D : S2D}

include hb in
/-- **Two pairs with the same values at `D z` and `I_b(D z)`.** -/
lemma p1buc9_congrP {z : S2} (h1 : W (Sum.inl (D z)) = W' (Sum.inl (D z)))
    (h1' : Φ (Sum.inl (D z)) = Φ' (Sum.inl (D z)))
    (h2 : b ≠ 0 → zyB b (D z) ≠ 1 → W (Sum.inr (t4kI b (D z))) = W' (Sum.inr (t4kI b (D z))) ∧
      Φ (Sum.inr (t4kI b (D z))) = Φ' (Sum.inr (t4kI b (D z)))) :
    p1bucRp b W Φ g D z = p1bucRp b W' Φ' g D z :=
  p1buc7_Rp_congr (p1buc6_mcongr hb h1 fun h0 h => (h2 h0 h).1) (p1buc6_congr hb h1 h1' h2)

lemma p1buc9_Rm_of {b₁ : ℂ} {w : S2} (h1 : p1bucMm b W (D w) = p1bucMm b₁ W' (D w))
    (h2 : p1bucMf b W Φ (D w) = p1bucMf b₁ W' Φ' (D w)) :
    p1bucRm b W Φ g D w = p1bucRm b₁ W' Φ' g D w := by
  refine ContinuousLinearMap.ext fun v => ?_
  change g.d (p1bucMm b W (D w)) (p1bucMf b W Φ (D w) _) =
    g.d (p1bucMm b₁ W' (D w)) (p1bucMf b₁ W' Φ' (D w) _)
  rw [h1, h2]

include hb in
/-- Two pairs with the same values at `D w` and `I_b(D w)`, on the second sphere. -/
lemma p1buc9_congrM {w : S2} (h1 : W (Sum.inr (D w)) = W' (Sum.inr (D w)))
    (h1' : Φ (Sum.inr (D w)) = Φ' (Sum.inr (D w)))
    (h2 : b ≠ 0 → W (Sum.inl (t4kI b (D w))) = W' (Sum.inl (t4kI b (D w))) ∧
      Φ (Sum.inl (t4kI b (D w))) = Φ' (Sum.inl (t4kI b (D w)))) :
    p1bucRm b W Φ g D w = p1bucRm b W' Φ' g D w := by
  by_cases h0 : b = 0
  · refine p1buc9_Rm_of ?_ ?_
    · rw [p1buc6_Mm0 h0, p1buc6_Mm0 h0, h1]
    · rw [p1buc6_Mf0 h0, p1buc6_Mf0 h0]; exact h1'
  · have ha : b ∈ t4kΛ := ⟨h0, hb⟩
    have e := t4kI_invol ha (D w)
    refine p1buc9_Rm_of ?_ ?_
    · rw [p1buc6_Mm1 h0, p1buc6_Mm1 h0, ← p1buc6_Pm1 h0, ← p1buc6_Pm1 h0]
      exact p1buc6_mcongr hb (h2 h0).1 fun _ _ => by rw [e]; exact h1
    · rw [p1buc6_Mf1 h0, p1buc6_Mf1 h0]
      exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI b) (D w) : E2 →L[ℝ] E2))
        (p1buc6_congr hb (h2 h0).1 (h2 h0).2 fun _ _ =>
          ⟨(congrArg (fun y : S2 => W (Sum.inr y)) e).trans
            (h1.trans (congrArg (fun y : S2 => W' (Sum.inr y)) e).symm),
          (congrArg (fun y : S2 => (Φ (Sum.inr y) : E2 →L[ℝ] E2)) e).trans
            (h1'.trans (congrArg (fun y : S2 => (Φ' (Sum.inr y) : E2 →L[ℝ] E2)) e).symm)⟩)

/-- **Away from the neck the parameter does not enter**, on the first sphere. -/
lemma p1buc9_farP {z : S2} (h : b = 0 ∨ zyB b (D z) = 1) :
    p1bucRp b W Φ g D z = p1bucRp 0 W Φ g D z :=
  p1buc7_Rp_congr (by rw [p1buc6_mfar h, p1buc6_mfar (Or.inl rfl)])
    (by rw [p1buc6_far h, p1buc6_far (Or.inl rfl)])

include hb in
/-- Away from the neck the parameter does not enter, on the second sphere. -/
lemma p1buc9_farM {w : S2} (hs : W (Sum.inr (D w)) ∈ (φp).source)
    (h : b = 0 ∨ zyB b (t4kI b (D w)) = 0) :
    p1bucRm b W Φ g D w = p1bucRm 0 W Φ g D w :=
  p1buc9_Rm_of (by rw [p1buc6_mfar' hb hs h, p1buc6_Mm0 rfl])
    (by rw [p1buc6_far' hb hs h, p1buc6_Mf0 rfl]; rfl)

end Cmp

section Three

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (x : (ntEuSc C) 0) (F : Form E2 chain3.X)

set_option hygiene false in
local notation "ηx" => ntKEta C x
set_option hygiene false in
local notation "Ux" => p1byU (ntKEta C x)

lemma p1buc9_KM (η : Section E2 twoSpheres) (w : S2) {p : S2} (h : p1bxPre η (Sum.inr w) = p) :
    p1bxKM η w = p1bxFr p := by rw [← h]; rfl

lemma p1buc9_Lgh {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1byLg ηx (NTSph.comp chain3.k v z) = p1bxFr (Ux (NTSph.comp chain3.k v z)) :=
  p1by_Lg_ghost ηx hv z

/-- The values of the first chart. -/
lemma p1buc9_v1A (z : S2) :
    p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x)) (Sum.inl z) = p1cgW1 Ux (Sum.inl z) ∧
    p1bucOm (p1ccEt1 C (p1ccOA hσ 0 x)) (p1bucI1 F) (Sum.inl z) =
      p1byPull0 (p1bucL ηx F) (Sum.inl z) := by
  refine ⟨(p1ccUx_OA_inl hσ x z).trans (by rw [p1buc9_U]; rfl), ?_⟩
  have e : p1bu1M (p1ccEt1 C (p1ccOA hσ 0 x)) z = p1byLg ηx (NTSph.comp chain3.k 0 z) := by
    rw [p1buc9_eta, p1byLg, p1cs_fold_A, p1bu1M, p1ccOA_eta]; rfl
  change (p1bu1M _ z).comp (p1byCmp 0 F z) = (p1byLg ηx (NTSph.comp chain3.k 0 z)).comp (p1byCmp 0 F z)
  rw [e]

lemma p1buc9_v1B {w : S2} (hw : -1 / 2 ≤ p1nsHt w) :
    p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x)) (Sum.inr w) = p1cgW1 Ux (Sum.inr w) ∧
    p1bucOm (p1ccEt1 C (p1ccOA hσ 0 x)) (p1bucI1 F) (Sum.inr w) =
      p1byPull0 (p1bucL ηx F) (Sum.inr w) := by
  have e := (p1ccUx_OA_inr hσ x hw).trans (by rw [← p1buc9_U])
  refine ⟨e, ?_⟩
  change (p1bxKM _ w).comp (p1csTh1 w • p1byCmp 1 F w) =
    (p1byLg ηx (NTSph.comp chain3.k 1 w)).comp (p1byCmp 1 F w)
  rw [p1csTh1_one hw, one_smul, p1buc9_KM _ w e, p1buc9_Lgh x (by decide)]

/-- The values of the second chart on the second sphere, for the two sections. -/
lemma p1buc9_v2C (η : Section E2 twoSpheres)
    (h : ∀ w, p1bxPre η (Sum.inr w) = p1ccUx x (NTSph.comp chain3.k 2 w)) (w : S2) :
    p1bxPre η (Sum.inr w) = p1cgW2 Ux (Sum.inr w) ∧
    p1bucOm η (p1bucI2 F) (Sum.inr w) = p1byPull1 (p1bucL ηx F) (Sum.inr w) := by
  have e := (h w).trans (by rw [← p1buc9_U])
  refine ⟨e, ?_⟩
  change (p1bxKM _ w).comp (p1byCmp 2 F w) =
    (p1byLg ηx (NTSph.comp chain3.k 2 w)).comp (p1byCmp 2 F w)
  rw [p1buc9_KM _ w e, p1buc9_Lgh x (by decide)]

lemma p1buc9_v2B {z : S2} (hz : 399 / 400 ≤ p1nsHt z) :
    p1bxPre (p1ccEt2 C (p1ccPB h1 x)) (Sum.inl z) = p1cgW2 Ux (Sum.inl z) ∧
    p1bucOm (p1ccEt2 C (p1ccPB h1 x)) (p1bucI2 F) (Sum.inl z) =
      p1byPull1 (p1bucL ηx F) (Sum.inl z) := by
  have e : p1bxPre (p1ccEt2 C (p1ccPB h1 x)) (Sum.inl z) =
      Ux (NTSph.comp chain3.k 1 (gwIso_R z)) :=
    (p1ccUx_PB_inl h1 x hz).trans (by rw [← p1buc9_U])
  refine ⟨e.trans (by rw [p1cg_R_eq_flip]; rfl), ?_⟩
  have hh : (1 / 2 : ℝ) ≤ p1nsHt z := by linarith
  have h3 : p1bu1Chi3 z = 1 := p1nsCut_eq_one (by norm_num) (by linarith)
  change (p1bu1M _ z).comp (p1bu1Chi3 z • (p1bxFr z).comp
    (p1csTh1 z • p1byRot (p1byCmp 1 F) z)) = p1byRot (p1byCmp 1 (p1bucL ηx F)) z
  rw [h3, p1csTh1_one (by linarith), one_smul, one_smul, p1bx10_M _ hh, e,
    ← ContinuousLinearMap.comp_assoc]
  refine (congrArg (fun T : E2 →L[ℝ] E2 => T.comp (p1byRot (p1byCmp 1 F) z))
    ((ContinuousLinearMap.comp_assoc _ _ _).trans
      (congrArg (fun T : E2 →L[ℝ] E2 => (p1bxFr _).comp T) (p1bxTo_Fr (p1bu1_source hh))))).trans ?_
  rw [ContinuousLinearMap.comp_id, ← p1buc9_Lgh x (by decide)]
  rfl

/-- The values of the third chart on the second sphere. -/
lemma p1buc9_v3 {z : S2} (hz : -1 / 2 ≤ p1nsHt z) :
    p1bxPre (p1bucEt3 C (p1bucOC h1 0 x)) (Sum.inr z) = p1cgW2 Ux (Sum.inl z) ∧
    p1bucOm (p1bucEt3 C (p1bucOC h1 0 x)) (p1bucI3 F) (Sum.inr z) =
      p1byPull1 (p1bucL ηx F) (Sum.inl z) := by
  have e : p1bxPre (p1bucEt3 C (p1bucOC h1 0 x)) (Sum.inr z) =
      Ux (NTSph.comp chain3.k 1 (gwIso_R z)) :=
    (p1buc9_OC_inr h1 x hz).trans (by rw [← p1buc9_U])
  refine ⟨e.trans (by rw [p1cg_R_eq_flip]; rfl), ?_⟩
  change (p1bxKM _ z).comp (p1csTh1 z • p1byRot (p1byCmp 1 F) z) =
    p1byRot (p1byCmp 1 (p1bucL ηx F)) z
  rw [p1csTh1_one hz, one_smul, p1buc9_KM _ z e, ← p1buc9_Lgh x (by decide)]
  rfl

end Three

end GWMemoir

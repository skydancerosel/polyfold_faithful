import GWMemoir.P1CCa7
import GWMemoir.P1CSmTo10
import GWMemoir.P1NN98
import GWMemoir.P1NSmInv11

/-!
# The corner charts near two nodes: the sections at the two nodes and back

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and
Lemmas 3.14–3.17 (the transitions between charts of the same type), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`, near a stable map on the chain `A – B – C`.

Sc-operators between the space `E_c` of a corner chart and the two spaces `E₁, E₂` of sections of
`twoSpheres` along `u₀ = (id, e₂)`, in the atlases `p1csA1 C`, `p1csA2 C` of the two nodes:

* **`p1ccOA`** `: E_c → E₁`, with section `(η_A, θ₁ η_B)`;
* **`p1ccOB`** `: E_c → E₂`, with section `(θ Γ⁻¹ (θ₁ η_B ∘ r), η_C)`, and the affine map
  `p1ccPB = p1ccOB + b`, `b` the smooth point of the collapsing section `p1ccCe`: near the node
  `exp_{u₀}` of its section is `φ⁻¹(η_B ∘ r)`, the map of the chain at `B ∘ r`;
* **`p1ccXA`** `: E₁ → E_c`, with section `(θ χ̃ ζ ∘ inl, χ̃ ζ ∘ inr, 0)`;
* **`p1ccXB`** `: E₂ → E_c`, with section `(0, (1 − χ̃) (χ̃ Γ ζ ∘ inl) ∘ r, ζ ∘ inr)`.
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

/-! ## 1. The two spaces -/

section Sp

variable (C : NTChart chain3 ntCentre3)

/-- The atlas of the first node has dense smooth sections. -/
theorem p1ccD1 : P1NDense (p1csA1_isStdNeck C) C.δ C.h0 C.hmono :=
  p1n_dense _ _ _ _ (p1csA1_glueCharts C) C.hδ C.hδ0

/-- The atlas of the second node has dense smooth sections. -/
theorem p1ccD2 : P1NDense (p1csA2_isStdNeck C) C.δ C.h0 C.hmono :=
  p1n_dense _ _ _ _ (p1csA2_glueCharts C) C.hδ C.hδ0

/-- **The space of the first node.** -/
abbrev p1ccE1 : ScBanach := p1NEuSc (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)

/-- **The space of the second node.** -/
abbrev p1ccE2 : ScBanach := p1NEuSc (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C)

/-- The section of a point of `E₁`. -/
abbrev p1ccEt1 (x : (p1ccE1 C) 0) : Section E2 twoSpheres :=
  p1NEta (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) x

/-- The section of a point of `E₂`. -/
abbrev p1ccEt2 (x : (p1ccE2 C) 0) : Section E2 twoSpheres :=
  p1NEta (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C) x

variable {C}

lemma p1cc_s0A1 (h1 : ∀ j, C.A.s0 j = 1) (j : Fin (p1csA1 C).nn) : (p1csA1 C).s0 j = 1 := by
  change Fin 2 at j
  fin_cases j
  · exact h1 _
  · exact h1 _

lemma p1cc_s0A2 (h1 : ∀ j, C.A.s0 j = 1) (j : Fin (p1csA2 C).nn) : (p1csA2 C).s0 j = 1 := by
  change Fin 2 at j
  fin_cases j
  · exact h1 _
  · exact h1 _

end Sp

/-- The cut-off `θ = cut(1/2, 9/10)` of the height. -/
abbrev p1ccTh : S2 → ℝ := p1nsCut (1 / 2) (9 / 10)

lemma p1ccTh_one {y : S2} (h : 9 / 10 ≤ p1nsHt y) : p1ccTh y = 1 :=
  p1nsCut_eq_one (by norm_num) h

lemma p1ccTh_zero {y : S2} (h : p1nsHt y ≤ 1 / 2) : p1ccTh y = 0 :=
  p1nsCut_eq_zero (by norm_num) h

/-! ## 2. From the chain to the first node -/

section OA

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

/-- The inclusion of `E_c` into the blocks. -/
def p1ccIn : ScOperator (ntEuSc C) (blocks C.ntAtlas C.δ C.h0 C.hmono) where
  lvl n := ((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) n).subtypeL
  incl_comm _ _ := rfl

lemma p1ccIn_val (x : (ntEuSc C) 0) : p1ccIn C 0 x = x.1 := rfl

variable {C}

include hσ in
/-- The sections of `E_c` vanish at `A(e₀)`, `A(e₁)`. -/
lemma p1cc_eta_sig (x : (ntEuSc C) 0) :
    ntocEta C x (NTSph.comp chain3.k 0 (pt 0)) = 0 ∧
      ntocEta C x (NTSph.comp chain3.k 0 (pt 1)) = 0 := by
  obtain ⟨e, he⟩ := hσ
  have h := (ntocEta_spec C x).2.2.2
  have h' : ∀ l' : Fin 2, ntocEta C x (ntSig3 l') = 0 := fun l' => by
    have := h (Fin.cast e.symm l')
    rw [he] at this
    simpa using this
  exact ⟨h' 0, h' 1⟩

include hσ in
lemma p1ccOA_mem (x : (ntEuSc C) 0) :
    ((p1ccTrA C).comp (p1ccIn C)) 0 x ∈
      p1NEu (p1csA1_isStdNeck C) C.δ C.h0 C.hmono := by
  have h := ntocEta_spec C x
  exact (mem_p1NEu_iff _ _ _ _).2 ⟨p1ccZA (ntocEta C x), p1ccZA_cont h.1, p1ccZA_matching h.2.1,
    p1ccTrA_isRep h.2.2.1, (p1cc_eta_sig hσ x).2⟩

/-- **`E_c → E₁`**, with section `(η_A, θ₁ η_B)`. -/
def p1ccOA : ScOperator (ntEuSc C) (p1ccE1 C) :=
  p1ccCod ((p1ccTrA C).comp (p1ccIn C)) _ (p1ccOA_mem hσ)

/-- The section of `p1ccOA x`. -/
theorem p1ccOA_eta (x : (ntEuSc C) 0) :
    p1ccEt1 C (p1ccOA hσ 0 x) = p1ccZA (ntocEta C x) :=
  p1NEta_eq _ _ _ _ _ (p1ccZA_cont (ntocEta_spec C x).1) (p1ccTrA_isRep (ntocEta_spec C x).2.2.1)

end OA

/-! ## 3. From the chain to the second node -/

section OB

variable (C : NTChart chain3 ntCentre3)

/-- The transfer into `p1NAtlas (p1csA2 C)`. -/
def p1ccTrB : ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono)
    (blocks (p1NAtlas (p1csA2 C) (p1csA2_isStdNeck C)) C.δ C.h0 C.hmono) :=
  (p1nseMt (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (θ := p1ccTh) (contMDiff_p1nsCut _ _)
    fun _ h => p1ccTh_zero (by linarith)).comp (p1csOp2 C)

/-- The section at the second node: `(θ Γ⁻¹ (θ₁ η_B ∘ r), η_C)`. -/
def p1ccZB (η : Section E2 chain3.X) : Section E2 twoSpheres := p1nseZinv p1ccTh (p1csZ2 η)

lemma p1ccZB_inl (η : Section E2 chain3.X) (y : S2) :
    p1ccZB η (Sum.inl y) = p1ccTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
      (p1csTh1 y • η (NTSph.comp chain3.k 1 (gwIso_R y))) := rfl

lemma p1ccZB_inr (η : Section E2 chain3.X) (y : S2) :
    p1ccZB η (Sum.inr y) = η (NTSph.comp chain3.k 2 y) := rfl

/-- A section `θ Γ⁻¹ ζ` is continuous along `u₀`. -/
lemma p1cc_zinv_cont {ζ : Section E2 twoSpheres} (hζ : Continuous ζ) :
    IsContSection p1NFold (p1nseZinv p1ccTh ζ) := by
  intro p
  rcases p with y₀ | y₀
  · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    change ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y y₀ y
      (p1ccTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (ζ (Sum.inl y)))) y₀
    by_cases hy : p1nsHt y₀ < 1 / 2
    · refine (continuousAt_const (y := (0 : E2))).congr ?_
      filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually
        (gt_mem_nhds hy)] with y hy'
      rw [p1ccTh_zero hy'.le, zero_smul, map_zero]
    · have hs : y₀ ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
        p1ns_mem_source_pt2 (by linarith [not_lt.1 hy])
      have h1 : ContinuousAt (fun y => p1ccTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y₀ y
          (ζ (Sum.inl y))) y₀ := by
        refine (contMDiff_p1nsCut _ _).continuous.continuousAt.smul ?_
        have h2 := (continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (pt 2 : S2) y₀).continuousAt
          (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
            ⟨hs, mem_extChartAt_source y₀⟩)
        exact h2.clm_apply (hζ.comp continuous_inl).continuousAt
      refine h1.congr ?_
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hs,
        (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) y₀).mem_nhds (mem_extChartAt_source y₀)]
        with y hy1 hy2
      rw [map_smul, tangentCoordChange_comp ⟨⟨hy1, mem_extChartAt_source y⟩, hy2⟩]
  · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
    refine (hζ.comp continuous_inr).continuousAt.congr (Eventually.of_forall fun y => ?_)
    change _ = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (ζ (Sum.inr y))
    rw [tangentCoordChange_self (mem_extChartAt_source _)]
    rfl

lemma p1cc_zinv_matching {ζ : Section E2 twoSpheres} (hm : IsMatchingSection twoSpheres ζ) :
    IsMatchingSection twoSpheres (p1nseZinv p1ccTh ζ) := by
  have e0 : p1nseZinv p1ccTh ζ (Sum.inl (pt 2)) = ζ (Sum.inl (pt 2)) := by
    change p1ccTh (pt 2) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) _ = _
    rw [p1ccTh_one (by rw [p1nsHt_pt2]; norm_num), one_smul,
      tangentCoordChange_self (mem_extChartAt_source _)]
  have e1 := hm (Sum.inl (pt 2)) (Sum.inr (pt 2)) (mem_singleton _)
  intro x y hxy
  have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [e0]; exact e1
  · rw [e0]; exact e1.symm

variable {C} (h1 : ∀ j, C.A.s0 j = 1)

include h1 in
theorem p1ccTrB_isRep {η : Section E2 chain3.X} {v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := C.ntAtlas) η v) :
    IsRep (A := p1NAtlas (p1csA2 C) (p1csA2_isStdNeck C)) (p1ccZB η) (p1ccTrB C 0 v) :=
  p1nseMt_isRep _ _ _ _ (contMDiff_p1nsCut _ _) (fun _ h => p1ccTh_zero (by linarith))
    (p1cc_s0A2 h1) (fun _ h => p1ccTh_one h) (p1csOp2_isRep hv)

include h1 in
lemma p1ccOB_mem (x : (ntEuSc C) 0) :
    ((p1ccTrB C).comp (p1ccIn C)) 0 x ∈ p1NEu (p1csA2_isStdNeck C) C.δ C.h0 C.hmono := by
  have h := ntocEta_spec C x
  refine (mem_p1NEu_iff _ _ _ _).2 ⟨p1ccZB (ntocEta C x), p1cc_zinv_cont (p1csZ2_continuous h.1),
    p1cc_zinv_matching (p1csZ2_matching h.2.1), p1ccTrB_isRep h1 h.2.2.1, ?_⟩
  rw [p1ccZB_inl, p1ccTh_zero (by rw [p1nsHt_pt1]; norm_num), zero_smul]

/-- **`E_c → E₂`**, with section `(θ Γ⁻¹ (θ₁ η_B ∘ r), η_C)`. -/
def p1ccOB : ScOperator (ntEuSc C) (p1ccE2 C) :=
  p1ccCod ((p1ccTrB C).comp (p1ccIn C)) _ (p1ccOB_mem h1)

/-- The section of `p1ccOB x`. -/
theorem p1ccOB_eta (x : (ntEuSc C) 0) :
    p1ccEt2 C (p1ccOB h1 0 x) = p1ccZB (ntocEta C x) :=
  p1NEta_eq _ _ _ _ _ (p1cc_zinv_cont (p1csZ2_continuous (ntocEta_spec C x).1))
    (p1ccTrB_isRep h1 (ntocEta_spec C x).2.2.1)

variable (C) in
/-- **The collapsing section is a smooth point of `E₂`.** -/
theorem p1cc_exists_col :
    ∃ b ∈ (p1ccE2 C).smooth, p1ccEt2 C b = p1ccCe := by
  obtain ⟨x, hx, hs⟩ := p1nc_exists_field (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C)
    (C.hδ 0) p1ccCf_sm (p1ccCf_zero (by rw [p1nsHt_pt1]; norm_num))
  exact ⟨x, hs C.hδ, hx⟩

variable (C) in
/-- The smooth point of the collapsing section. -/
def p1ccCol : (p1ccE2 C) 0 := (p1cc_exists_col C).choose

variable (C) in
lemma p1ccCol_smooth : p1ccCol C ∈ (p1ccE2 C).smooth := (p1cc_exists_col C).choose_spec.1

variable (C) in
lemma p1ccCol_eta : p1ccEt2 C (p1ccCol C) = p1ccCe := (p1cc_exists_col C).choose_spec.2

/-- **The point of `E₂` of a section of the chain**: `p1ccOB x + b`. -/
def p1ccPB (x : (ntEuSc C) 0) : (p1ccE2 C) 0 := p1ccOB h1 0 x + p1ccCol C

theorem p1ccPB_eta (x : (ntEuSc C) 0) :
    p1ccEt2 C (p1ccPB h1 x) = p1ccZB (ntocEta C x) + p1ccCe := by
  rw [p1ccPB, p1ccEt2, p1ce_eta_add]
  exact congrArg₂ (· + ·) (p1ccOB_eta h1 x) (p1ccCol_eta C)

/-- `p1ccPB` is sc-smooth. -/
theorem p1ccPB_smooth {U : Set ((ntEuSc C) 0)} (hU : IsScDomain (ntEuSc C) U) :
    IsScSmooth U (p1ccPB h1) :=
  ((p1ccOB h1).isScSmooth hU).add hU (isScSmooth_const_of_mem_smooth hU (p1ccCol_smooth C))

end OB

/-! ## 4. From the two nodes to the chain -/

section X

variable (C : NTChart chain3 ntCentre3)

/-- The transfer from `p1NAtlas (p1csA1 C)`, with the cut-offs `θ χ̃` on `A`. -/
def p1ccTrXA : ScOperator (blocks (p1ciA1 C) C.δ C.h0 C.hmono)
    (blocks C.ntAtlas C.δ C.h0 C.hmono) :=
  (p1ciTr1 C).comp ((p1nseMt (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (θ := p1ccTh)
    (contMDiff_p1nsCut _ _) fun _ h => p1ccTh_zero (by linarith)).comp
      (p1nsMul2 (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (χt := p1nsChit)
        (contMDiff_p1nsCut _ _) fun _ h => p1nsChit_zero h))

/-- The transfer from `p1NAtlas (p1csA2 C)`. -/
def p1ccTrXB : ScOperator (blocks (p1NAtlas (p1csA2 C) (p1csA2_isStdNeck C)) C.δ C.h0 C.hmono)
    (blocks C.ntAtlas C.δ C.h0 C.hmono) :=
  (p1ciTr2 C).comp (p1nsMul2 (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (χt := p1nsChit)
    (contMDiff_p1nsCut _ _) fun _ h => p1nsChit_zero h)

/-- The section on the chain of a section at the first node. -/
def p1ccSA (ζ : Section E2 twoSpheres) : Section E2 chain3.X :=
  p1ciS1 (p1nseZinv p1ccTh (p1nsZeta p1nsChit ζ))

/-- The section on the chain of a section at the second node. -/
def p1ccSB (ζ : Section E2 twoSpheres) : Section E2 chain3.X := p1ciS2 (p1nsZeta p1nsChit ζ)

variable (ζ : Section E2 twoSpheres) (y : S2)

lemma p1cc_zinv_inr (θ : S2 → ℝ) : p1nseZinv θ ζ (Sum.inr y) = ζ (Sum.inr y) := rfl
lemma p1cc_zeta_inr (χ : S2 → ℝ) : p1nsZeta χ ζ (Sum.inr y) = ζ (Sum.inr y) := rfl

lemma p1cc_S1_A : p1ciS1 ζ (NTSph.comp chain3.k 0 y) = ζ (Sum.inl y) := rfl
lemma p1cc_S1_B : p1ciS1 ζ (NTSph.comp chain3.k 1 y) = p1nsChit y • ζ (Sum.inr y) := rfl
lemma p1cc_S1_C : p1ciS1 ζ (NTSph.comp chain3.k 2 y) = 0 := rfl
lemma p1cc_S2_A : p1ciS2 ζ (NTSph.comp chain3.k 0 y) = 0 := rfl
lemma p1cc_S2_B : p1ciS2 ζ (NTSph.comp chain3.k 1 y) =
    (1 - p1nsChit y) • ζ (Sum.inl (gwIso_R y)) := rfl
lemma p1cc_S2_C : p1ciS2 ζ (NTSph.comp chain3.k 2 y) = ζ (Sum.inr y) := rfl

lemma p1ccSA_A' : p1ccSA ζ (NTSph.comp chain3.k 0 y) =
    p1nseZinv p1ccTh (p1nsZeta p1nsChit ζ) (Sum.inl y) := p1cc_S1_A _ y

lemma p1ccSA_B' : p1ccSA ζ (NTSph.comp chain3.k 1 y) =
    p1nsChit y • p1nsZeta p1nsChit ζ (Sum.inr y) := by
  rw [p1ccSA, p1cc_S1_B, p1cc_zinv_inr]

lemma p1ccSB_B' : p1ccSB ζ (NTSph.comp chain3.k 1 y) =
    (1 - p1nsChit y) • p1nsZeta p1nsChit ζ (Sum.inl (gwIso_R y)) := p1cc_S2_B _ y

lemma p1ccSA_A : p1ccSA ζ (NTSph.comp chain3.k 0 y) = p1ccTh y • ζ (Sum.inl y) := by
  rw [p1ccSA_A']
  change p1ccTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (p1nsChit y •
    tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (ζ (Sum.inl y))) = _
  by_cases h : p1nsHt y ≤ 1 / 2
  · rw [p1ccTh_zero h, zero_smul, zero_smul]
  · have h' := not_le.1 h
    rw [p1nsChit_one (by linarith), one_smul, tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source y, p1ns_mem_source_pt2 (by linarith)⟩, mem_extChartAt_source y⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]

lemma p1ccSA_B : p1ccSA ζ (NTSph.comp chain3.k 1 y) = p1nsChit y • ζ (Sum.inr y) := by
  rw [p1ccSA_B', p1cc_zeta_inr]

lemma p1ccSA_C : p1ccSA ζ (NTSph.comp chain3.k 2 y) = 0 := p1cc_S1_C _ y

lemma p1ccSB_A : p1ccSB ζ (NTSph.comp chain3.k 0 y) = 0 := p1cc_S2_A _ y

lemma p1ccSB_B : p1ccSB ζ (NTSph.comp chain3.k 1 y) = (1 - p1nsChit y) • (p1nsChit (gwIso_R y) •
    tangentCoordChange 𝓘(ℝ, E2) (gwIso_R y) (pt 2 : S2) (gwIso_R y)
      (ζ (Sum.inl (gwIso_R y)))) := p1cc_S2_B _ y

lemma p1ccSB_C : p1ccSB ζ (NTSph.comp chain3.k 2 y) = ζ (Sum.inr y) := p1cc_S2_C _ y

variable {C ζ}

/-- The reading `χ̃ Γ ζ` is continuous. -/
lemma p1cc_zeta_cont (hζ : IsContSection p1NFold ζ) : Continuous (p1nsZeta p1nsChit ζ) :=
  p1ns_zeta_continuous (contMDiff_p1nsCut _ _).continuous (fun _ h => p1nsChit_eq_zero h) hζ

lemma p1ccSA_cont (hζ : IsContSection p1NFold ζ) : IsContSection ntCentre3.fold (p1ccSA ζ) := by
  have h := p1cc_zinv_cont (p1cc_zeta_cont hζ)
  refine p1ci_isContSection (fun z => ?_) ?_ ?_
  · simp only [p1ccSA_A']
    exact (Topology.IsOpenEmbedding.inl.continuousAt_iff).2 (h (Sum.inl z))
  · simp only [p1ccSA_B']
    exact (contMDiff_p1nsCut _ _).continuous.smul ((p1cc_zeta_cont hζ).comp continuous_inr)
  · simp only [p1ccSA_C]; exact continuous_const

lemma p1ccSB_cont (hζ : IsContSection p1NFold ζ) : IsContSection ntCentre3.fold (p1ccSB ζ) := by
  have h := p1cc_zeta_cont hζ
  refine p1ci_isContSection (fun z => ?_) ?_ ?_
  · simp only [p1ccSB_A, map_zero]; exact continuousAt_const
  · simp only [p1ccSB_B']
    exact (continuous_const.sub (contMDiff_p1nsCut _ _).continuous).smul
      (h.comp (continuous_inl.comp gwIso_R.continuous))
  · simp only [p1ccSB_C]
    exact h.comp continuous_inr

/-- A section of the chain with equal values at the two nodes is matching. -/
lemma p1cc_matching {η : Section E2 chain3.X}
    (e1 : η (NTSph.comp chain3.k 0 (pt 2)) = η (NTSph.comp chain3.k 1 (pt 2)))
    (e2 : η (NTSph.comp chain3.k 1 (-pt 2)) = η (NTSph.comp chain3.k 2 (pt 2))) :
    IsMatchingSection chain3.X η := by
  intro x y hxy
  rw [chain3_nodes] at hxy
  rcases hxy with hxy | hxy
  · rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [e1, e1.symm]
  · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [e2, e2.symm]

lemma p1ccSA_matching (hm : IsMatchingSection twoSpheres ζ) :
    IsMatchingSection chain3.X (p1ccSA ζ) := by
  have hn := hm (Sum.inl (pt 2)) (Sum.inr (pt 2)) (mem_singleton _)
  refine p1cc_matching ?_ ?_
  · rw [p1ccSA_A, p1ccSA_B, p1ccTh_one (by rw [p1nsHt_pt2]; norm_num),
      p1nsChit_one (by rw [p1nsHt_pt2]; norm_num), one_smul, one_smul]
    exact hn
  · rw [p1ccSA_B, p1ccSA_C, p1nsChit_zero (by rw [p1nsHt_neg_two]; norm_num), zero_smul]

lemma p1ccSB_matching (hm : IsMatchingSection twoSpheres ζ) :
    IsMatchingSection chain3.X (p1ccSB ζ) := by
  have hn := hm (Sum.inl (pt 2)) (Sum.inr (pt 2)) (mem_singleton _)
  refine p1cc_matching ?_ ?_
  · rw [p1ccSB_A, p1ccSB_B, p1nsChit_one (by rw [p1nsHt_pt2]; norm_num), sub_self, zero_smul]
  · rw [p1ccSB_B, p1ccSB_C, p1nsChit_zero (by rw [p1nsHt_neg_two]; norm_num), sub_zero, one_smul,
      gwIso_R_neg_pt2, p1nsChit_one (by rw [p1nsHt_pt2]; norm_num), one_smul,
      tangentCoordChange_self (mem_extChartAt_source _)]
    exact hn

variable (h1 : ∀ j, C.A.s0 j = 1) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

/-- The inclusion of `E₁` into the blocks. -/
abbrev p1ccIn1 (C : NTChart chain3 ntCentre3) :
    ScOperator (p1ccE1 C) (blocks (p1ciA1 C) C.δ C.h0 C.hmono) :=
  (p1n_isScSubspace_Eu (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)).inclOp

/-- The inclusion of `E₂` into the blocks. -/
abbrev p1ccIn2 (C : NTChart chain3 ntCentre3) : ScOperator (p1ccE2 C)
    (blocks (p1NAtlas (p1csA2 C) (p1csA2_isStdNeck C)) C.δ C.h0 C.hmono) :=
  (p1n_isScSubspace_Eu (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C)).inclOp

include h1 in
lemma p1ccTrXA_isRep {v : (blocks (p1ciA1 C) C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := p1ciA1 C) ζ v) : IsRep (A := C.ntAtlas) (p1ccSA ζ) (p1ccTrXA C 0 v) := by
  have a := p1ns_mul2_isRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (χt := p1nsChit)
    (contMDiff_p1nsCut _ _) (fun _ h => p1nsChit_zero h) (p1cc_s0A1 h1)
    (fun _ h => p1nsChit_one (by linarith)) hv
  have b := p1nseMt_isRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (θ := p1ccTh)
    (contMDiff_p1nsCut _ _) (fun _ h => p1ccTh_zero (by linarith)) (p1cc_s0A1 h1)
    (fun _ h => p1ccTh_one h) a
  exact p1ciTr1_isRep b

include h1 in
lemma p1ccTrXB_isRep {v : (blocks (p1NAtlas (p1csA2 C) (p1csA2_isStdNeck C)) C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := p1NAtlas (p1csA2 C) (p1csA2_isStdNeck C)) ζ v) :
    IsRep (A := C.ntAtlas) (p1ccSB ζ) (p1ccTrXB C 0 v) := by
  have a := p1ns_mul2_isRep (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (χt := p1nsChit)
    (contMDiff_p1nsCut _ _) (fun _ h => p1nsChit_zero h) (p1cc_s0A2 h1)
    (fun _ h => p1nsChit_one (by linarith)) hv
  exact p1ciTr2_isRep a

include h1 in
lemma p1ccXA_rep (x : (p1ccE1 C) 0) :
    IsRep (A := C.ntAtlas) (p1ccSA (p1ccEt1 C x)) (((p1ccTrXA C).comp (p1ccIn1 C)) 0 x) :=
  p1ccTrXA_isRep h1 (p1NEta_spec _ _ _ _ (p1ccD1 C) x).2.2.1

include h1 in
lemma p1ccXB_rep (x : (p1ccE2 C) 0) :
    IsRep (A := C.ntAtlas) (p1ccSB (p1ccEt2 C x)) (((p1ccTrXB C).comp (p1ccIn2 C)) 0 x) :=
  p1ccTrXB_isRep h1 (p1NEta_spec _ _ _ _ (p1ccD2 C) x).2.2.1

include hσ in
lemma p1cc_mem_ntEu {η : Section E2 chain3.X} {v : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hc : IsContSection ntCentre3.fold η) (hm : IsMatchingSection chain3.X η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (e0 : η (NTSph.comp chain3.k 0 (pt 0)) = 0) (e1 : η (NTSph.comp chain3.k 0 (pt 1)) = 0) :
    v ∈ ntEu C := by
  obtain ⟨e, he⟩ := hσ
  refine (mem_ntEu_iff C).2 ⟨η, hc, hm, hr, fun l => ?_⟩
  have h2 : ∀ l' : Fin 2, η (ntSig3 l') = 0 := by
    intro l'
    fin_cases l'
    · exact e0
    · exact e1
  rw [he]; exact h2 _

include h1 hσ in
lemma p1ccXA_mem (x : (p1ccE1 C) 0) : ((p1ccTrXA C).comp (p1ccIn1 C)) 0 x ∈ ntEu C := by
  have h := p1NEta_spec _ _ _ _ (p1ccD1 C) x
  refine p1cc_mem_ntEu hσ (p1ccSA_cont h.1) (p1ccSA_matching h.2.1) (p1ccXA_rep h1 x) ?_ ?_
  · rw [p1ccSA_A, p1ccTh_zero (by rw [p1nsHt_pt0]; norm_num), zero_smul]
  · rw [p1ccSA_A, p1ccTh_zero (by rw [p1nsHt_pt1]; norm_num), zero_smul]

include h1 hσ in
lemma p1ccXB_mem (x : (p1ccE2 C) 0) : ((p1ccTrXB C).comp (p1ccIn2 C)) 0 x ∈ ntEu C := by
  have h := p1NEta_spec _ _ _ _ (p1ccD2 C) x
  exact p1cc_mem_ntEu hσ (p1ccSB_cont h.1) (p1ccSB_matching h.2.1) (p1ccXB_rep h1 x)
    (p1ccSB_A _ _) (p1ccSB_A _ _)

/-- **`E₁ → E_c`**, with section `(θ ζ ∘ inl, χ̃ ζ ∘ inr, 0)`. -/
def p1ccXA : ScOperator (p1ccE1 C) (ntEuSc C) :=
  p1ccCod ((p1ccTrXA C).comp (p1ccIn1 C)) (nt_isScSubspace_Eu C) (p1ccXA_mem h1 hσ)

/-- **`E₂ → E_c`**, with section `(0, (1 − χ̃) (χ̃ Γ ζ ∘ inl) ∘ r, ζ ∘ inr)`. -/
def p1ccXB : ScOperator (p1ccE2 C) (ntEuSc C) :=
  p1ccCod ((p1ccTrXB C).comp (p1ccIn2 C)) (nt_isScSubspace_Eu C) (p1ccXB_mem h1 hσ)

/-- The section of a point of `E_c` is the continuous section which it represents. -/
lemma p1cc_eta_eq {x : (ntEuSc C) 0} {η : Section E2 chain3.X}
    (hc : IsContSection ntCentre3.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1) :
    ntocEta C x = η :=
  p1n_rep_unique C.δ C.h0 C.hmono ntCentre3.contMDiff_fold.continuous C.ntAtlas
    (ntocEta_spec C x).1 (ntocEta_spec C x).2.2.1 hc hr

theorem p1ccXA_eta (x : (p1ccE1 C) 0) :
    ntocEta C (p1ccXA h1 hσ 0 x) = p1ccSA (p1ccEt1 C x) :=
  p1cc_eta_eq (p1ccSA_cont (p1NEta_spec _ _ _ _ (p1ccD1 C) x).1) (p1ccXA_rep h1 x)

theorem p1ccXB_eta (x : (p1ccE2 C) 0) :
    ntocEta C (p1ccXB h1 hσ 0 x) = p1ccSB (p1ccEt2 C x) :=
  p1cc_eta_eq (p1ccSB_cont (p1NEta_spec _ _ _ _ (p1ccD2 C) x).1) (p1ccXB_rep h1 x)

lemma p1cc_eta_add (x x' : (ntEuSc C) 0) :
    ntocEta C (x + x') = ntocEta C x + ntocEta C x' :=
  p1cc_eta_eq ((ntocEta_spec C x).1.add (ntocEta_spec C x').1)
    ((ntocEta_spec C x).2.2.1.add (ntocEta_spec C x').2.2.1)

end X

end GWMemoir

import GWMemoir.P1TCa8

/-!
# The inverse of the gluing at the node between the two ghost spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing at a node)
and Lemmas 3.14–3.17, for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a point with `a₂ ≠ 0`.

A section `ζ` of the nodal sphere with one node is the glued section `p1tcGs a₂ η` of a section
`η = p1tcUn a₂ ζ` of the chain `A – B – C`, whose part near the node `B ∼ C` is the point of the
splicing core over `ζ`.

* `p1tcUn`: the section; **`p1tcGs_Un`**: `p1tcGs a (p1tcUn a ζ) = ζ`;
* **`p1tc1_exists_unglue`**: along sc-smooth `a(s)`, `X(s) ∈ E₁` with `η_{X(s)}(A(e₀)) = 0`, the
  points of `E_c` with these sections are sc-smooth in `s`, and lie in the splicing core over
  `(a₁, a(s))` if `a₁ = 0` or `X(s)` lies in the core over `a₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The section -/

section Un

/-- The ghost part of `ζ`, constant near the node with the main sphere, in the coordinate of the
node `B ∼ C`. -/
def p1tcZr (ζ : Section E2 twoSpheres) (z : S2) : E2 :=
  p1ccHi 0 (1 / 2) (gwIso_R z) • ζ (Sum.inr (gwIso_R z)) +
    (1 - p1ccHi 0 (1 / 2) (gwIso_R z)) • ζ (Sum.inr (pt 2))

/-- **The section of the chain over a section of the nodal sphere.** -/
def p1tcUn (a : ℂ) (ζ : Section E2 twoSpheres) : Section E2 chain3.X :=
  p1ciS1 ζ + p1ciS2 (t4mEta stdCutoff a (p1tcZr ζ))

variable {a : ℂ} {ζ : Section E2 twoSpheres}

lemma p1tcZr_eq {y : S2} (hy : p1nsHt y ≤ 0) : p1tcZr ζ (gwIso_R y) = ζ (Sum.inr y) := by
  rw [p1tcZr, gwIso_R_R, p1ccHi_one (by norm_num) hy, one_smul, sub_self, zero_smul, add_zero]

lemma p1tcUn_A (y : S2) : p1tcUn a ζ (NTSph.comp chain3.k 0 y) = ζ (Sum.inl y) := by
  change ζ (Sum.inl y) + 0 = _
  rw [add_zero]

lemma p1tcUn_B (y : S2) : p1tcUn a ζ (NTSph.comp chain3.k 1 y) = p1nsChit y • ζ (Sum.inr y) +
    (1 - p1nsChit y) • t4mEta stdCutoff a (p1tcZr ζ) (Sum.inl (gwIso_R y)) := rfl

lemma p1tcUn_C (y : S2) : p1tcUn a ζ (NTSph.comp chain3.k 2 y) =
    t4mEta stdCutoff a (p1tcZr ζ) (Sum.inr y) := by
  change (0 : E2) + _ = _
  rw [zero_add]
  rfl

/-- `ht(z) ≤ 1/2` gives `‖χ(z)‖ ≥ 1/2`. -/
lemma p1tc1_half_le_chi {z : S2} (hz : z ≠ -pt 2) (h : p1nsHt z ≤ 1 / 2) :
    1 / 2 ≤ ‖nodeU_chart z‖ := by
  have e := p1nsHt_symm (nodeU_chart z)
  rw [nodeSa_chi_symm_chi hz] at e
  rw [e] at h
  by_contra hc
  have hn := norm_nonneg (nodeU_chart z)
  have : 1 / 2 < (1 - ‖nodeU_chart z‖ ^ 2) / (1 + ‖nodeU_chart z‖ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [not_le.1 hc]
  linarith

/-- At height `≤ 1/2` the spliced section on the first sphere is the glued one. -/
lemma p1tc1_eta_low (ha : a ∈ t4kΛ) (Z : S2 → E2) {z : S2} (h : p1nsHt z ≤ 1 / 2) :
    t4mEta stdCutoff a Z (Sum.inl z) = Z z := by
  change t4mG1 stdCutoff a Z z = _
  rw [t4mG1]
  by_cases hz : z = -pt 2
  · rw [if_pos hz, hz]
  · have h1 := p1tc1_half_le_chi hz h
    have h0 : nodeU_chart z ≠ 0 := fun e => by rw [e, norm_zero] at h1; norm_num at h1
    have hR := two_le_glLength ha.1 ha.2
    have h2 : Real.exp (-Real.pi * glLength a) ≤ ‖nodeU_chart z‖ := by
      refine le_trans ?_ h1
      have h3 : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-1) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
      have h4 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      exact h3.trans h4
    rw [if_neg hz, nodeSec_b_eq_one isCutoff_stdCutoff h0 h2, t4m_F3_one, one_smul,
      add_sub_cancel]

/-- **The glued section of `p1tcUn a ζ` is `ζ`.** -/
theorem p1tcGs_Un (ha : a ∈ t4kΛ)
    (hg : nodeSec_G stdCutoff a (t4mEta stdCutoff a (p1tcZr ζ)) = p1tcZr ζ) :
    p1tcGs a (p1tcUn a ζ) = ζ := by
  funext x
  rcases x with y | y
  · rw [p1tcGs_inl, p1tcUn_A]
  · by_cases hy : 0 ≤ p1nsHt y
    · rw [p1tcGs_high ha hy, p1tcUn_B, p1nsChit_one hy, one_smul, sub_self, zero_smul, add_zero]
    · have hy' : p1nsHt y ≤ 0 := (not_le.1 hy).le
      have e0 : nodeSec_G stdCutoff a (t4mEta stdCutoff a (p1tcZr ζ)) (gwIso_R y) =
          ζ (Sum.inr y) := (congrFun hg (gwIso_R y)).trans (p1tcZr_eq hy')
      rw [p1tcGs_inr]
      refine Eq.trans ?_ e0
      refine p1tc1_G_congr a ?_ fun z => ?_
      · change p1tcUn a ζ (NTSph.comp chain3.k 1 (rotS ntFlip (gwIso_R y))) = _
        rw [← p1cs_R_eq_rot, gwIso_R_R, p1tcUn_B]
        by_cases h2 : p1nsHt y ≤ -1 / 2
        · rw [p1nsChit_zero h2, zero_smul, zero_add, sub_zero, one_smul]
        · rw [p1tc1_eta_low ha _ (by rw [p1nsHt_R]; linarith [not_le.1 h2]), p1tcZr_eq hy',
            ← add_smul, add_sub_cancel, one_smul]
      · exact p1tcUn_C z

lemma p1tcZr_cont (hc : IsContSection p1NFold ζ) : Continuous (p1tcZr ζ) := by
  have h2 : Continuous fun y : S2 => ζ (Sum.inr y) := by
    refine continuous_iff_continuousAt.2 fun y₀ => ?_
    have h := (Topology.IsOpenEmbedding.inr.continuousAt_iff).2 (hc (Sum.inr y₀))
    refine h.congr (Eventually.of_forall fun y => ?_)
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (ζ (Sum.inr y)) = _
    rw [tangentCoordChange_self (mem_extChartAt_source _)]
  have hR := gwIso_R.continuous
  have h3 := (p1ccHi 0 (1 / 2)).contMDiff.continuous.comp hR
  exact (h3.smul (h2.comp hR)).add ((continuous_const.sub h3).smul continuous_const)

theorem p1tcUn_cont (hc : IsContSection p1NFold ζ)
    (hc2 : Continuous (t4mEta stdCutoff a (p1tcZr ζ))) :
    IsContSection ntCentre3.fold (p1tcUn a ζ) := by
  have h2 : Continuous fun y : S2 => ζ (Sum.inr y) := by
    refine continuous_iff_continuousAt.2 fun y₀ => ?_
    have h := (Topology.IsOpenEmbedding.inr.continuousAt_iff).2 (hc (Sum.inr y₀))
    refine h.congr (Eventually.of_forall fun y => ?_)
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (ζ (Sum.inr y)) = _
    rw [tangentCoordChange_self (mem_extChartAt_source _)]
  have hχ : Continuous p1nsChit := (contMDiff_p1nsCut _ _).continuous
  refine p1ci_isContSection (fun z => ?_) ?_ ?_
  · simp only [p1tcUn_A]
    have h := (Topology.IsOpenEmbedding.inl.continuousAt_iff).2 (hc (Sum.inl z))
    exact h
  · simp only [p1tcUn_B]
    exact (hχ.smul h2).add ((continuous_const.sub hχ).smul
      (hc2.comp (continuous_inl.comp gwIso_R.continuous)))
  · simp only [p1tcUn_C]
    exact hc2.comp continuous_inr

theorem p1tcUn_matching (hm : IsMatchingSection twoSpheres ζ)
    (hm2 : IsMatchingSection twoSpheres (t4mEta stdCutoff a (p1tcZr ζ))) :
    IsMatchingSection chain3.X (p1tcUn a ζ) := by
  have hn := hm (Sum.inl (pt 2)) (Sum.inr (pt 2)) (mem_singleton _)
  have hn2 := hm2 (Sum.inl (pt 2)) (Sum.inr (pt 2)) (mem_singleton _)
  refine p1cc_matching ?_ ?_
  · rw [p1tcUn_A, p1tcUn_B, p1nsChit_one (by rw [p1nsHt_pt2]; norm_num), sub_self, zero_smul,
      one_smul, add_zero]
    exact hn
  · rw [p1tcUn_B, p1tcUn_C, p1nsChit_zero (by rw [p1nsHt_neg_two]; norm_num), sub_zero, one_smul,
      zero_smul, zero_add, gwIso_R_neg_pt2]
    exact hn2

end Un

/-! ## 2. The splicing core -/

section Core

variable {C : NTChart chain3 ntCentre3}
  {v₁ : (blocks (p1ciA1 C) C.δ C.h0 C.hmono) 0} {v₂ : (blocks (p1ciA2 C) C.δ C.h0 C.hmono) 0}

/-- **The vector is fixed by the splicing projection over `(0, a₂)`** when `v₂` lies in the
splicing core over `a₂`. -/
theorem p1tc1_proj_zero {a₂ : ℂ} (ha₂ : a₂ ∈ t4kΛ) (h : ‖p1ccrPar ((0 : ℂ), a₂)‖ < ntSpA1 C)
    (x : (ntEuSc C) 0) (hx : x.1 = p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂)
    (hK₂ : SaK (p1csA2 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a₂ v₂) :
    ntProj C isCutoff_stdCutoff (p1ccrPar ((0 : ℂ), a₂)) x = x := by
  refine (ntProj_eq_self_iff C isCutoff_stdCutoff h x).2 fun j ha k => ?_
  have hPK : ntSpPair C j k 0 x =
      ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k x.1 := rfl
  change saAntiL C.δ C.h0 C.hmono isCutoff_stdCutoff ha _ (ntSpPair C j k 0 x) = 0
  rw [hPK, hx]
  fin_cases j
  · exact absurd rfl ha
  · erw [p1ci_pair_one]
    have hk := hK₂ k
    rw [piSc_of_mem isCutoff_stdCutoff ⟨ha₂.1, ha₂.2⟩] at hk
    exact (Neck.piLvl_eq_self_iff C.δ C.h0 C.hmono isCutoff_stdCutoff _ _ 0 _).1 hk

end Core

/-! ## 3. The inverse as an sc-smooth map -/

section Inv

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)

include h1 in
/-- **The operators of the inverse gluing.** -/
theorem p1tc1_exists_unFam {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (ha₀' : ‖a₀‖ < ntSpA1 C) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ (∀ a ∈ B, a ∈ t4kΛ ∧ ‖a‖ < ntSpA1 C) ∧
      ∃ Γ : ℂ → ScOperator (p1ccE1 C) (blocks (p1ciA2 C) C.δ C.h0 C.hmono),
        (∀ n, IsScFam n ℂ (p1ccE1 C) (blocks (p1ciA2 C) C.δ C.h0 C.hmono) B Γ) ∧
        ∀ a ∈ B, ∀ x : (p1ccE1 C) 0,
          IsRep (A := p1ciA2 C) (t4mEta stdCutoff a (p1tcZr (p1ccEt1 C x))) (Γ a 0 x) ∧
          SaK (p1csA2 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a (Γ a 0 x) ∧
          Continuous (t4mEta stdCutoff a (p1tcZr (p1ccEt1 C x))) ∧
          IsMatchingSection twoSpheres (t4mEta stdCutoff a (p1tcZr (p1ccEt1 C x))) ∧
          nodeSec_G stdCutoff a (t4mEta stdCutoff a (p1tcZr (p1ccEt1 C x))) =
            p1tcZr (p1ccEt1 C x) := by
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨W, hW⟩ := t4kk_transOut_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA1E C) C.δ C.h0
    C.hmono (p1nsCst_isStdNeck (p1csA1_isStdNeck C)) (p1nsCst_glueCharts (p1csA1_glueCharts C))
    false (p1ccHi 0 (1 / 2)) (p1ccHi_near (by norm_num) (by norm_num))
  obtain ⟨R, hR⟩ := p1cc_exists_rot As C.δ C.h0 C.hmono
  obtain ⟨B, hBo, haB, hBp, Γ, hΓ, hΓr⟩ := p1cg_exists_neckFam2 (p1csA2_isStdNeck C)
    (p1cc_s0A2 h1) (p1csA2_glueCharts C) C.δ C.h0 C.hmono C.hδ0 (Bs := p1nsCst E2 As) C.δ C.h0
    C.hmono (ntSpSig_one C) (p1cfb_far2 C) (p1cfb_far_le C) ha₀ ha₀'
  set M := p1nsMul2 (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (χt := p1nsChit)
    (contMDiff_p1nsCut _ _) fun _ h => p1nsChit_zero h
  set T := R.comp (W.comp (M.comp (p1ccIn1 C))) with hT
  refine ⟨B, hBo, haB, hBp, fun a => (Γ a).comp T, fun n => ?_, fun a ha x => ?_⟩
  · exact IsScFam.comp hBo (hΓ n) (isScFam_const n B T)
  · have hs := p1NEta_spec _ _ _ _ (p1ccD1 C) x
    have r1 := p1ns_mul2_isRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (χt := p1nsChit)
      (contMDiff_p1nsCut _ _) (fun _ h => p1nsChit_zero h) (p1cc_s0A1 h1)
      (fun _ h => p1nsChit_one (by linarith)) hs.2.2.1
    have r2 := hR _ _ (hW _ _ r1)
    exact hΓr a ha (p1tcZr (p1ccEt1 C x)) (T 0 x) r2 (p1tcZr_cont hs.1)

include hσ h1 in
/-- **The inverse of the gluing at the node of the two ghost spheres**, along sc-smooth
parameters. -/
theorem p1tc1_exists_unglue {S : ScBanach} {V : Set (S 0)} (hV : IsOpen V) {s₀ : S 0}
    (hs₀ : s₀ ∈ V) {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) V a)
    {X : S 0 → (p1ccE1 C) 0} (hX : IsScSmooth V X)
    (hX0 : ∀ s ∈ V, p1ccEt1 C (X s) (Sum.inl (pt 0)) = 0)
    (ha₀ : a s₀ ∈ t4kΛ) (ha₀' : ‖a s₀‖ < ntSpA1 C) :
    ∃ V' : Set (S 0), IsOpen V' ∧ s₀ ∈ V' ∧ V' ⊆ V ∧ ∃ ξ : S 0 → (ntEuSc C) 0,
      IsScSmooth V' ξ ∧ ∀ s ∈ V', a s ∈ t4kΛ ∧ ‖a s‖ < ntSpA1 C ∧
        ntocEta C (ξ s) = p1tcUn (a s) (p1ccEt1 C (X s)) ∧
        p1tcGs (a s) (ntocEta C (ξ s)) = p1ccEt1 C (X s) ∧
        ∀ a₁ : ℂ, (a₁ = 0 ∨ a₁ ∈ t4kΛ ∧
            SaK (p1csA1 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a₁ (X s).1) →
          ‖p1ccrPar (a₁, a s)‖ < ntSpA1 C →
          ntProj C isCutoff_stdCutoff (p1ccrPar (a₁, a s)) (ξ s) = ξ s := by
  obtain ⟨B, hBo, haB, hBp, Γ, hΓ, hΓr⟩ := p1tc1_exists_unFam C h1 ha₀ ha₀'
  have hac : ContinuousOn a V := (has 0).continuousOn_base
  set V' : Set (S 0) := {s | s ∈ V ∧ a s ∈ B} with hV'
  have hVo : IsOpen V' := hac.isOpen_inter_preimage hV hBo
  have hVd : IsScDomain S V' := p1nsi_isScDomain hVo
  have hsub : V' ⊆ V := fun s hs => hs.1
  have hXs := hX.of_subset hVd hsub
  have hp := IsScSmooth.scPair hVd (has.of_subset hVd hsub) hXs
  have s2 : IsScSmooth V' fun s => Γ (a s) 0 (X s) :=
    IsScSmooth.comp (g := famMap Γ) hVd (isScDomain_famDom hBo)
      (fun n => (hΓ n).isSck hBo) hp fun s hs => hs.2
  have s3 : IsScSmooth V' fun s => p1ciTr1 C 0 (p1ccIn1 C 0 (X s)) :=
    IsScSmooth.comp (g := ⇑(((p1ciTr1 C).comp (p1ccIn1 C)) 0)) hVd (isScDomain_univ _)
      (((p1ciTr1 C).comp (p1ccIn1 C)).isScSmooth (isScDomain_univ _)) hXs (mapsTo_univ _ _)
  have s4 : IsScSmooth V' fun s => p1ciTr2 C 0 (Γ (a s) 0 (X s)) :=
    IsScSmooth.comp hVd (isScDomain_univ _) ((p1ciTr2 C).isScSmooth (isScDomain_univ _)) s2
      (mapsTo_univ _ _)
  set f : S 0 → (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 := fun s =>
    p1ciTr1 C 0 (p1ccIn1 C 0 (X s)) + p1ciTr2 C 0 (Γ (a s) 0 (X s)) with hf
  have hfs : IsScSmooth V' f := s3.add hVd s4
  have hfr : ∀ s ∈ V', IsContSection ntCentre3.fold (p1tcUn (a s) (p1ccEt1 C (X s))) ∧
      IsMatchingSection chain3.X (p1tcUn (a s) (p1ccEt1 C (X s))) ∧
      IsRep (A := C.ntAtlas) (p1tcUn (a s) (p1ccEt1 C (X s))) (f s) := fun s hs => by
    have h := p1NEta_spec _ _ _ _ (p1ccD1 C) (X s)
    obtain ⟨k1, k2, k3, k4, k5⟩ := hΓr (a s) hs.2 (X s)
    exact ⟨p1tcUn_cont h.1 k3, p1tcUn_matching h.2.1 k4,
      (p1ciTr1_isRep h.2.2.1).add (p1ciTr2_isRep k1)⟩
  have hE : ∀ s ∈ V', f s ∈ ntEu C := fun s hs => by
    obtain ⟨g1, g2, g3⟩ := hfr s hs
    refine p1cc_mem_ntEu hσ g1 g2 g3 ?_ ?_
    · rw [p1tcUn_A]; exact hX0 s hs.1
    · rw [p1tcUn_A]; exact (p1NEta_spec _ _ _ _ (p1ccD1 C) (X s)).2.2.2
  refine ⟨V', hVo, ⟨hs₀, haB⟩, hsub, scCod (nt_isScSubspace_Eu C) f,
    isScSmooth_scCod _ hVo hfs hE, fun s hs => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hfr s hs
  have hp := hBp (a s) hs.2
  have hv : (scCod (nt_isScSubspace_Eu C) f s).1 = f s := scCod_val _ (hE s hs)
  have e1 : ntocEta C (scCod (nt_isScSubspace_Eu C) f s) = p1tcUn (a s) (p1ccEt1 C (X s)) :=
    p1cc_eta_eq g1 (by rw [hv]; exact g3)
  obtain ⟨k1, k2, k3, k4, k5⟩ := hΓr (a s) hs.2 (X s)
  refine ⟨hp.1, hp.2, e1, by rw [e1]; exact p1tcGs_Un hp.1 k5, fun a₁ h h' => ?_⟩
  rcases h with rfl | ⟨h2, h3⟩
  · exact p1tc1_proj_zero hp.1 h' _ hv k2
  · exact p1ci_proj h2 hp.1 h' _ hv h3 k2

end Inv

end GWMemoir

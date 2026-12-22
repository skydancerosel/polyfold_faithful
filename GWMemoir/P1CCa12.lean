import GWMemoir.P1CCa11
import GWMemoir.P1Prop11

/-!
# The corner charts near two nodes: the section at the first node with values near those of `B`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and
Lemmas 3.14–3.17 (the transitions between charts of the same type), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`, near a stable map on the chain `A – B – C`.

In `p1ccOA x = (η_A, θ₁ η_B)` the values on the lower half of `B` are multiples of those of `η_B`.
Here the cut-off is moved to the end of `B`, and the section is continued by the value of `η_B` at
the second node, so that all values on `B` lie in a given open set which contains those of `η_B` at
the base point.

* **`p1cc_exists_OA`**: for `9/10 ≤ H < 1` an sc-operator `E_c → E₁` with section
  `(η_A, ω)`, `ω = η_B` at height `≥ −H` and `ω(y) ∈ [η_B(y), η_B(−e₂)]` below;
* `p1cc_ghost_near`: the values of `η_x` on the ghost spheres depend on `x` uniformly
  continuously;
* **`p1cc_exists_OA_open`**: the values lie in the given open set, for a suitable `H`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- `1 − θ₁` as a smooth function. -/
def p1ccTh' : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y => 1 - p1csTh1 y, contMDiff_const.sub (contMDiff_p1nsCut _ _)⟩

lemma p1ccTh'_near : ∀ᶠ y in 𝓝 (pt 2), p1ccTh' y = 0 := by
  filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually
    (lt_mem_nhds (by rw [p1nsHt_pt2]; norm_num : (-1 / 2 : ℝ) < p1nsHt (pt 2)))] with y hy
  change 1 - p1csTh1 y = 0
  rw [p1csTh1_one (le_of_lt hy), sub_self]

/-- A neighbourhood of `e₂` contains the points of large height. -/
lemma p1cc_exists_ht_nhds {U : Set S2} (hU : IsOpen U) (h2 : pt 2 ∈ U) :
    ∃ H₀ < 1, ∀ z, H₀ < p1nsHt z → z ∈ U := by
  have hK : IsCompact Uᶜ := hU.isClosed_compl.isCompact
  rcases (Uᶜ).eq_empty_or_nonempty with he | hne
  · exact ⟨0, one_pos, fun z _ => by_contra fun h => by
      have : z ∈ Uᶜ := h
      rw [he] at this; exact this⟩
  · obtain ⟨z₀, hz₀, hm⟩ := hK.exists_isMaxOn hne contMDiff_p1nsHt.continuous.continuousOn
    exact ⟨p1nsHt z₀, p1ng1_ht_lt_one fun e => hz₀ (e ▸ h2), fun z hz => by_contra fun h =>
      absurd (hm h) (not_le.2 hz)⟩

section OAH

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

include hσ hs1 in
/-- **The operator `E_c → E₁`** with section `(η_A, ω)`, `ω = η_B` at height `≥ −H`. -/
theorem p1cc_exists_OA {H : ℝ} (hH : 9 / 10 ≤ H) (hH1 : H < 1) :
    ∃ X : ScOperator (ntEuSc C) (p1ccE1 C), ∀ x : (ntEuSc C) 0,
      (∀ y, p1ccEt1 C (X 0 x) (Sum.inl y) = ntocEta C x (NTSph.comp chain3.k 0 y)) ∧
      (∀ y, -H ≤ p1nsHt y →
        p1ccEt1 C (X 0 x) (Sum.inr y) = ntocEta C x (NTSph.comp chain3.k 1 y)) ∧
      ∀ y, p1nsHt y < -H → ∃ t ∈ Icc (0 : ℝ) 1, p1ccEt1 C (X 0 x) (Sum.inr y) =
        t • ntocEta C x (NTSph.comp chain3.k 1 y) +
          (1 - t) • ntocEta C x (NTSph.comp chain3.k 1 (-pt 2)) := by
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨H', h2, h3⟩ := exists_between hH1
  have g1 := p1nsCst_isStdNeck (E' := E2) (p1csA1_isStdNeck C)
  have g2 := p1nsCst_isStdNeck (E' := E2) (p1csA2_isStdNeck C)
  obtain ⟨T2, hT2⟩ := t4kk_transOut_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA2E C) C.δ C.h0
    C.hmono g2 (p1nsCst_glueCharts (p1csA2_glueCharts C)) true (p1ccHi H H') (p1ccHi_near h2 h3)
  obtain ⟨R, hR⟩ := p1cc_exists_rot As C.δ C.h0 C.hmono
  obtain ⟨T1, hT1⟩ := t4kk_transIn_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA1E C) C.δ C.h0
    C.hmono g1 false p1ccTh' p1ccTh'_near
  have hθ : ∀ y : S2, p1nsHt y ≤ -1 / 2 → p1ccTh y = 0 := fun _ h => p1ccTh_zero (by linarith)
  set Q : ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks (p1ciA1 C) C.δ C.h0 C.hmono) :=
    (p1nseMt (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (θ := p1ccTh)
      (contMDiff_p1nsCut _ _) hθ).comp (T1.comp (R.comp (T2.comp (p1csOp2 C)))) with hQ
  -- the correction on `B`
  let f : Section E2 chain3.X → S2 → E2 := fun η y =>
    p1ccHi H H' (gwIso_R y) • η (NTSph.comp chain3.k 1 y) +
      (1 - p1ccHi H H' (gwIso_R y)) • η (NTSph.comp chain3.k 1 (-pt 2))
  let wB : Section E2 chain3.X → S2 → E2 := fun η y =>
    p1csTh1 y • η (NTSph.comp chain3.k 1 y) + (1 - p1csTh1 y) • f η y
  let Z : Section E2 chain3.X → Section E2 twoSpheres := fun η =>
    Sum.elim (fun y => η (NTSph.comp chain3.k 0 y)) (wB η)
  have hrep : ∀ (η : Section E2 chain3.X) (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0),
      IsRep (A := C.ntAtlas) η v →
      IsRep (A := p1ciA1 C) (Z η) (((p1ccTrA C) + Q) 0 v) := fun η v hv => by
    have a := p1ccTrA_isRep hv
    have b := p1nseMt_isRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (θ := p1ccTh)
      (contMDiff_p1nsCut _ _) hθ (p1cc_s0A1 hs1) (fun _ h => p1ccTh_one h)
      (hT1 _ _ (hR _ _ (hT2 _ _ (p1csOp2_isRep hv))))
    refine p1ns_isRep_congr ?_ (a.add b)
    funext w
    rcases w with y | y
    · change η (NTSph.comp chain3.k 0 y) +
        p1ccTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (0 : E2) = _
      rw [map_zero, smul_zero, add_zero]
      rfl
    · change p1csTh1 y • η (NTSph.comp chain3.k 1 y) + (1 - p1csTh1 y) •
        (p1ccHi H H' (gwIso_R y) • (p1csTh1 (gwIso_R y) •
          η (NTSph.comp chain3.k 1 (gwIso_R (gwIso_R y)))) +
          (1 - p1ccHi H H' (gwIso_R y)) • p1csZ2 η (Sum.inl (pt 2))) = wB η y
      rw [gwIso_R_R, p1csZ2_inl_pt2]
      by_cases h5 : -1 / 2 ≤ p1nsHt y
      · change _ = p1csTh1 y • η (NTSph.comp chain3.k 1 y) + (1 - p1csTh1 y) • f η y
        rw [p1csTh1_one h5, sub_self, zero_smul, zero_smul]
      · rw [p1csTh1_one (y := gwIso_R y) (by rw [p1nsHt_R]; linarith [not_le.1 h5]), one_smul]
  have hcont : ∀ η : Section E2 chain3.X, IsContSection ntCentre3.fold η →
      IsContSection p1NFold (Z η) := fun η hη p => by
    rcases p with y₀ | y₀
    · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
      have h := (hη (NTSph.comp chain3.k 0 y₀)).comp (f := NTSph.comp chain3.k 0)
        (NTSph.isOpenEmbedding_comp chain3.k 0).continuous.continuousAt
      simp only [Function.comp_def, p1cs_fold_A] at h
      exact h
    · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
      have hB := p1cs_continuous_ghost hη (v := 1) (by decide)
      have hc := (contMDiff_p1nsCut (-9 / 10) (-1 / 2)).continuous
      have hh := (p1ccHi H H').contMDiff.continuous.comp gwIso_R.continuous
      have h : Continuous (wB η) := (hc.smul hB).add ((continuous_const.sub hc).smul
        ((hh.smul hB).add ((continuous_const.sub hh).smul continuous_const)))
      refine h.continuousAt.congr (Eventually.of_forall fun y => ?_)
      change _ = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (wB η y)
      rw [tangentCoordChange_self (mem_extChartAt_source _)]
  have hwu : ∀ η y, -H ≤ p1nsHt y → wB η y = η (NTSph.comp chain3.k 1 y) := fun η y hy => by
    change p1csTh1 y • _ + (1 - p1csTh1 y) • (p1ccHi H H' (gwIso_R y) • _ +
      (1 - p1ccHi H H' (gwIso_R y)) • _) = _
    rw [p1ccHi_one h2 (by rw [p1nsHt_R]; linarith), one_smul, sub_self, zero_smul, add_zero,
      ← add_smul, add_sub_cancel, one_smul]
  have hmat : ∀ η : Section E2 chain3.X, IsMatchingSection chain3.X η →
      IsMatchingSection twoSpheres (Z η) := fun η hm => by
    have e2 := hm _ _ p1cs_mem_nodes₁
    have e3 : wB η (pt 2) = η (NTSph.comp chain3.k 1 (pt 2)) :=
      hwu η _ (by rw [p1nsHt_pt2]; linarith)
    intro x y hxy
    have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
    rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e2.trans e3.symm
    · exact e3.trans e2.symm
  have hmem : ∀ x : (ntEuSc C) 0, (((p1ccTrA C) + Q).comp (p1ccIn C)) 0 x ∈
      p1NEu (p1csA1_isStdNeck C) C.δ C.h0 C.hmono := fun x => by
    have h := ntocEta_spec C x
    exact (mem_p1NEu_iff _ _ _ _).2 ⟨Z (ntocEta C x), hcont _ h.1, hmat _ h.2.1,
      hrep _ _ h.2.2.1, (p1cc_eta_sig hσ x).2⟩
  refine ⟨p1ccCod (((p1ccTrA C) + Q).comp (p1ccIn C)) _ hmem, fun x => ?_⟩
  have h := ntocEta_spec C x
  have e : p1ccEt1 C (p1ccCod (((p1ccTrA C) + Q).comp (p1ccIn C)) _ hmem 0 x) =
      Z (ntocEta C x) := p1NEta_eq _ _ _ _ _ (hcont _ h.1) (hrep _ _ h.2.2.1)
  refine ⟨fun y => congrFun e _, fun y hy => (congrFun e _).trans (hwu _ y hy), fun y hy => ?_⟩
  refine ⟨p1ccHi H H' (gwIso_R y), ?_, ?_⟩
  · rw [p1ccHi_apply]
    exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · refine (congrFun e _).trans ?_
    change p1csTh1 y • _ + (1 - p1csTh1 y) • (p1ccHi H H' (gwIso_R y) • _ +
      (1 - p1ccHi H H' (gwIso_R y)) • _) = _
    rw [p1csTh1_zero (by linarith), zero_smul, zero_add, sub_zero, one_smul]

/-- **The values on the ghost spheres depend on `x` uniformly continuously.** -/
theorem p1cc_ghost_near (x₀ : (ntEuSc C) 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ y,
      ‖ntocEta C x (NTSph.comp chain3.k v y) - ntocEta C x₀ (NTSph.comp chain3.k v y)‖ < ε := by
  obtain ⟨K, hK, hb⟩ := p1prop11_ghost C
  have hc : ContinuousAt (fun x : (ntEuSc C) 0 => K * ‖x - x₀‖) x₀ := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (by simpa using hε : K * ‖x₀ - x₀‖ < ε))]
    with x hx v hv y
  have e : ntocEta C x = ntocEta C (x - x₀) + ntocEta C x₀ := by
    rw [← p1cc_eta_add, sub_add_cancel]
  rw [e, Pi.add_apply, add_sub_cancel_right]
  exact (hb _ v hv y).trans_lt hx

include hσ hs1 in
/-- **The values on `B` lie in an open set `O`** which contains those of `η_{x₀}` on `B`, for all
`x` near `x₀`. -/
theorem p1cc_exists_OA_open {O : Set E2} (hO : IsOpen O) (x₀ : (ntEuSc C) 0)
    (hx₀ : ∀ y, ntocEta C x₀ (NTSph.comp chain3.k 1 y) ∈ O) :
    ∃ X : ScOperator (ntEuSc C) (p1ccE1 C),
      (∀ y, p1ccEt1 C (X 0 x₀) (Sum.inr y) ∈ O) ∧ ∀ x : (ntEuSc C) 0,
        (∀ y, p1ccEt1 C (X 0 x) (Sum.inl y) = p1ccEt1 C (p1ccOA hσ 0 x) (Sum.inl y)) ∧
        (∀ ρ : ℝ, (∀ y, ‖(ntocEta C x (NTSph.comp chain3.k 1 y) : E2)‖ ≤ ρ) →
          ∀ y, ‖(p1ccEt1 C (X 0 x) (Sum.inr y) : E2)‖ ≤ ρ) ∧
        (∀ y, p1NPre p1NLoc (p1ccEt1 C (X 0 x)) (Sum.inl y) =
          p1ccUx x (NTSph.comp chain3.k 0 y)) ∧
        ∀ y, -9 / 10 ≤ p1nsHt y → p1NPre p1NLoc (p1ccEt1 C (X 0 x)) (Sum.inr y) =
          p1ccUx x (NTSph.comp chain3.k 1 y) := by
  have hc := p1cs_continuous_ghost (ntocEta_spec C x₀).1 (v := 1) (by decide)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ (hx₀ (-pt 2))
  obtain ⟨H₀, hH₀, hH⟩ : ∃ H₀ < 1, ∀ z, H₀ < p1nsHt z →
      ntocEta C x₀ (NTSph.comp chain3.k 1 (gwIso_R z)) ∈
        Metric.ball (ntocEta C x₀ (NTSph.comp chain3.k 1 (-pt 2))) ε :=
    p1cc_exists_ht_nhds ((Metric.isOpen_ball.preimage (hc.comp gwIso_R.continuous))) (by
      change ntocEta C x₀ (NTSph.comp chain3.k 1 (gwIso_R (pt 2))) ∈
        Metric.ball (ntocEta C x₀ (NTSph.comp chain3.k 1 (-pt 2))) ε
      rw [gwIso_R_pt2]
      exact Metric.mem_ball_self hε)
  obtain ⟨X, hX⟩ := p1cc_exists_OA hσ hs1 (H := max (9 / 10) H₀) (le_max_left _ _)
    (max_lt (by norm_num) hH₀)
  refine ⟨X, fun y => ?_, fun x => ⟨fun y => ?_, fun ρ hρ y => ?_, fun y => ?_, fun y hy => ?_⟩⟩
  · by_cases hy : -(max (9 / 10) H₀) ≤ p1nsHt y
    · rw [(hX x₀).2.1 y hy]; exact hx₀ y
    · obtain ⟨t, ht, e⟩ := (hX x₀).2.2 y (not_le.1 hy)
      rw [e]
      refine hb ?_
      have h1 := hH (gwIso_R y) (by
        rw [p1nsHt_R]; linarith [not_le.1 hy, le_max_right (9 / 10 : ℝ) H₀])
      rw [gwIso_R_R] at h1
      exact (convex_ball _ ε) h1 (Metric.mem_ball_self hε) ht.1 (by linarith [ht.2]) (by ring)
  · rw [(hX x).1 y, p1ccOA_eta]; rfl
  · by_cases hy : -(max (9 / 10) H₀) ≤ p1nsHt y
    · rw [(hX x).2.1 y hy]; exact hρ y
    · obtain ⟨t, ht, e⟩ := (hX x).2.2 y (not_le.1 hy)
      rw [e]
      have h1 := (convex_closedBall (0 : E2) ρ) (mem_closedBall_zero_iff.2 (hρ y))
        (mem_closedBall_zero_iff.2 (hρ (-pt 2))) ht.1 (by linarith [ht.2] : 0 ≤ 1 - t) (by ring)
      exact mem_closedBall_zero_iff.1 h1
  · rw [p1ccUx_A]
    change p1NLoc.ex ⟨y, _⟩ = _
    rw [(hX x).1 y]
  · change p1NLoc.ex ⟨pt 2, _⟩ = _
    rw [(hX x).2.1 y (by linarith [le_max_left (9 / 10 : ℝ) H₀]), p1cc_ex_pt2,
      p1ccUx_gh _ (by decide)]

end OAH

end GWMemoir

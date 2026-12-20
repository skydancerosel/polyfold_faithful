import GWMemoir.P1CSmInv17

/-!
# The far bound of the chain bounds the discs of the two atlases at the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
projection near a node, pp. 45–50), for the inverse of the corner chart map `τ_C : C → Ψ_sm` of
`GWMemoir.P1CSmTo1` (Lemma 3.17, pp. 72–74).

The neck families with the cut `σ` a parameter (`GWMemoir.P1CSmInv17`) need a far bound `σ₁ ≤ σ`
of the discs of the atlases `p1csA1 C`, `p1csA2 C` of `twoSpheres` read at the two nodes of the
chain.  Their discs are those of `C.A` (moved to `twoSpheres`, for `p1csA2` through the rotation
`r`) and discs of scale `1/4` at `-e₂`; their necks are the standard ones at the copies of `e₂`,
read as the necks of `C.A` at `A(e₂)`, `B(e₂)` (`p1csA1`) and `B(-e₂)`, `C(e₂)` (`p1csA2`).
So the far bound `ntSpFar C` of `C.A` is one of each of them:

* a disc of `C.A` meeting the support of a neck cut-off of `p1csAₖ` meets that of `C.A` at the
  same point of the same sphere, with the same neck coordinate `w`
  (`p1cfb_mem_tsupport_lift`, `p1cfb_chi_R`);
* the discs at `-e₂` lie at height `≤ -9/10`, where `|w| ≥ 1` (`p1cfb_log_nonneg`);
* the support of a neck cut-off on one sphere misses the other sphere (`p1cfb_not_inr`,
  `p1cfb_not_inl`).

**`p1cfb_far1`**, **`p1cfb_far2`**: `FarBound (p1csA1 C) (ntSpFar C)` and
`FarBound (p1csA2 C) (ntSpFar C)`; `ntSpFar C ≤ ntSpSig C` (`p1cfb_far_le`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Supports of neck cut-offs read on a sphere -/

section Supp

open Classical in
/-- The neck cut-off of a chart of `S²`: `g(|φ|²)` on the source, `0` off it. -/
def p1cfbChi (φ : OpenPartialHomeomorph S2 ℂ) (s : ℝ) (x : S2) : ℝ :=
  if x ∈ φ.source then gN s (‖φ x‖ ^ 2) else 0

lemma p1cfb_tsupport_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (g : Y → ℝ) : tsupport (g ∘ f) ⊆ f ⁻¹' tsupport g := by
  refine closure_minimal ?_ ((isClosed_tsupport g).preimage hf)
  rw [Function.support_comp_eq_preimage]
  exact preimage_mono (subset_tsupport g)

/-- The neck cut-off of a lifted chart, read on the sphere. -/
lemma p1cfb_chiSN_lift {m : ℕ} {X : NodalSurface m} (φ : OpenPartialHomeomorph S2 ℂ)
    {e : S2 → X.S} (he : Topology.IsOpenEmbedding e) (s : ℝ) :
    chiSN (φ.lift_openEmbedding he) s ∘ e = p1cfbChi φ s := by
  funext x
  have hs : e x ∈ (φ.lift_openEmbedding he).source ↔ x ∈ φ.source := by
    rw [OpenPartialHomeomorph.lift_openEmbedding_source, he.injective.mem_set_image]
  simp only [Function.comp, chiSN, p1cfbChi, OpenPartialHomeomorph.lift_openEmbedding_apply]
  by_cases h : x ∈ φ.source
  · rw [if_pos (hs.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hs.1 h')), if_neg h]

/-- **A point of a sphere lies in the support of the lifted cut-off iff it lies in that of the
cut-off on the sphere.** -/
theorem p1cfb_mem_tsupport_lift {m : ℕ} {X : NodalSurface m} (φ : OpenPartialHomeomorph S2 ℂ)
    {e : S2 → X.S} (he : Topology.IsOpenEmbedding e) (s : ℝ) (x : S2) :
    e x ∈ tsupport (chiSN (φ.lift_openEmbedding he) s) ↔ x ∈ tsupport (p1cfbChi φ s) := by
  rw [← p1cfb_chiSN_lift φ he s]
  change x ∈ e ⁻¹' closure _ ↔ x ∈ closure _
  rw [he.isOpenMap.preimage_closure_eq_closure_preimage he.continuous,
    Function.support_comp_eq_preimage]

/-- The support of the cut-off of `σ₋₁` on the first sphere misses the second sphere. -/
lemma p1cfb_not_inr (s : ℝ) (x : S2) :
    (Sum.inr x : S22) ∉ tsupport (chiSN (X := twoSpheres) holChartInl s) := by
  intro h
  have hsub : tsupport (chiSN (X := twoSpheres) holChartInl s) ⊆ range (Sum.inl : S2 → S22) := by
    refine closure_minimal (fun y hy => ?_) isClosed_range_inl
    by_contra hn
    refine hy (chiSN_of_not_mem fun hs => hn ?_)
    rw [holChartInl, OpenPartialHomeomorph.lift_openEmbedding_source] at hs
    obtain ⟨z, -, rfl⟩ := hs
    exact ⟨z, rfl⟩
  obtain ⟨z, hz⟩ := hsub h
  exact Sum.inl_ne_inr hz

/-- The support of the cut-off of `σ₋₁` on the second sphere misses the first sphere. -/
lemma p1cfb_not_inl (s : ℝ) (x : S2) :
    (Sum.inl x : S22) ∉ tsupport (chiSN (X := twoSpheres) holChartInr s) := by
  intro h
  have hsub : tsupport (chiSN (X := twoSpheres) holChartInr s) ⊆ range (Sum.inr : S2 → S22) := by
    refine closure_minimal (fun y hy => ?_) isClosed_range_inr
    by_contra hn
    refine hy (chiSN_of_not_mem fun hs => hn ?_)
    rw [holChartInr, OpenPartialHomeomorph.lift_openEmbedding_source] at hs
    obtain ⟨z, -, rfl⟩ := hs
    exact ⟨z, rfl⟩
  obtain ⟨z, hz⟩ := hsub h
  exact Sum.inr_ne_inl hz

/-- **At height `≤ 0`, `log |σ₋₁(x)| ≥ 0`** (at `-e₂` the value is `0`). -/
lemma p1cfb_log_nonneg {x : S2} (hx : p1nsHt x ≤ 0) : 0 ≤ Real.log ‖nodeU_chart x‖ := by
  by_cases hs : x ∈ nodeU_chart.source
  · have e := p1nsHt_symm (nodeU_chart x)
    rw [nodeU_chart.left_inv hs] at e
    rw [e] at hx
    have hd : 0 < 1 + ‖nodeU_chart x‖ ^ 2 := by positivity
    have h1 : 1 ≤ ‖nodeU_chart x‖ ^ 2 := by
      rw [div_nonpos_iff] at hx
      rcases hx with ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · linarith
    exact Real.log_nonneg (by nlinarith [norm_nonneg (nodeU_chart x)])
  · have h0 : nodeU_chart x = 0 := by
      have hs' : (-1 : ℝ) * (x : E3) 2 = 1 := by
        by_contra hn
        exact hs hn
      change stereoC (-1) (x : E3) = 0
      simp only [stereoC]
      rw [hs', sub_self, inv_zero, Complex.ofReal_zero, mul_zero]
    rw [h0, norm_zero, Real.log_zero]

lemma p1cfb_neg_le {x : S2} (hx : p1nsHt x ≤ 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    -Real.log ‖nodeU_chart x‖ / (2 * Real.pi) ≤ σ := by
  have := p1cfb_log_nonneg hx
  have hp : 0 < 2 * Real.pi := by positivity
  rw [div_le_iff₀ hp]
  nlinarith

/-- `σ₁(r x) = σ₋₁(x)` for every `x`. -/
lemma p1cfb_hol_R (x : S2) : holChart 1 (by norm_num) (gwIso_R x) = nodeU_chart x := by
  rw [nt_holChart_one_eq_rot, p1cs_R_eq_rot, p1cg_flip_flip]

lemma p1cfb_src_R (x : S2) :
    gwIso_R x ∈ (holChart 1 (by norm_num)).source ↔ x ∈ nodeU_chart.source := by
  rw [nt_holChart_one_source_iff, p1cs_R_eq_rot, p1cg_flip_flip]

/-- The cut-off of `σ₁` read through `r` is that of `σ₋₁`. -/
lemma p1cfb_chi_R (s : ℝ) :
    p1cfbChi (holChart 1 (by norm_num)) s ∘ gwIso_R = p1cfbChi nodeU_chart s := by
  funext x
  simp only [Function.comp, p1cfbChi, p1cfb_hol_R]
  by_cases h : x ∈ nodeU_chart.source
  · rw [if_pos ((p1cfb_src_R x).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((p1cfb_src_R x).1 h')), if_neg h]

end Supp

/-! ## 2. The necks of the chain -/

section Chain

variable (C : NTChart chain3 ntCentre3)

lemma p1cfb_hol_JA :
    C.A.hol (p1csJA C) = NTSph.liftChart chain3.k 0 (holChart (-1) (by norm_num)) := by
  rw [C.hA, p1csJA_node]
  exact chain3.nodeChart_endPt (0, true)

lemma p1cfb_hol_JB :
    C.A.hol (p1csJB C) = NTSph.liftChart chain3.k 1 (holChart (-1) (by norm_num)) := by
  rw [C.hA, p1csJB_node]
  exact chain3.nodeChart_endPt (1, true)

lemma p1cfb_hol_JB' :
    C.A.hol (p1csJB' C) = NTSph.liftChart chain3.k 1 (holChart 1 (by norm_num)) := by
  rw [C.hA, p1csJB'_node]
  exact chain3.nodeChart_endPt (1, false)

lemma p1cfb_hol_JC :
    C.A.hol (p1csJC C) = NTSph.liftChart chain3.k 2 (holChart (-1) (by norm_num)) := by
  rw [C.hA, p1csJC_node]
  exact chain3.nodeChart_endPt (2, true)

lemma p1cfb_spec : ntFarBound C.A (ntSpFar C) :=
  (ntExists_farBound chain3.chartsOnto C.hG).choose_spec

lemma p1cfb_far_nonneg : 0 ≤ ntSpFar C := by
  linarith [(p1cfb_spec C).1 (p1csJA C), C.hs0 (p1csJA C)]

/-- **`ntSpFar C ≤ ntSpSig C`.** -/
lemma p1cfb_far_le : ntSpFar C ≤ ntSpSig C := by
  have : 0 ≤ ∑ j, |C.A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [ntSpSig]
  linarith [le_abs_self (ntSpFar C)]

/-- **A disc of `C.A` on the component `v`, read at a neck chart `σ` lifted to `v`.** -/
lemma p1cfb_transfer {i : Fin C.A.nd} {v : Fin (chain3.k + 1)} {z : S2}
    (hc : NTSph.comp chain3.k v z = C.A.center i) {j : Fin C.A.nn}
    {φ : OpenPartialHomeomorph S2 ℂ} (hj : C.A.hol j = NTSph.liftChart chain3.k v φ) {a : Fin 2}
    {p : ℝ × ℝ} (hp : p ∈ closedDisc) (ht : p1nsDp z (C.A.ε i) p ∈ tsupport (p1cfbChi φ (C.A.s0 j)))
    (hs : φ (p1nsDp z (C.A.ε i) p) ∈ secT a) :
    p ∈ KDn C.A i j a ∧ wN C.A i j p = φ (p1nsDp z (C.A.ε i) p) := by
  have hd : chain3.X.discPt (C.A.center i) (C.A.ε i) p =
      NTSph.comp chain3.k v (p1nsDp z (C.A.ε i) p) := by
    rw [← hc, p1cs_discPt_comp]
  have hw : wN C.A i j p = φ (p1nsDp z (C.A.ε i) p) := by
    unfold wN
    rw [hd, hj, NTSph.liftChart_apply]
  refine ⟨⟨hp, ?_, ?_⟩, hw⟩
  · change chain3.X.discPt (C.A.center i) (C.A.ε i) p ∈ tsupport (chiSN (C.A.hol j) (C.A.s0 j))
    rw [hd, hj]
    exact (p1cfb_mem_tsupport_lift φ (NTSph.isOpenEmbedding_comp chain3.k v) _ _).2 ht
  · change C.A.hol j (chain3.X.discPt (C.A.center i) (C.A.ε i) p) ∈ secT a
    rw [hd, hj, NTSph.liftChart_apply]
    exact hs

end Chain

/-! ## 3. The far bounds -/

section Far

variable (C : NTChart chain3 ntCentre3)

lemma p1cfb_inl_mem {x : S2} {s : ℝ} (h : (Sum.inl x : S22) ∈ tsupport (chiSN (X := twoSpheres)
    holChartInl s)) : x ∈ tsupport (p1cfbChi nodeU_chart s) :=
  (p1cfb_mem_tsupport_lift (X := twoSpheres) nodeU_chart Topology.IsOpenEmbedding.inl s x).1 h

lemma p1cfb_inr_mem {x : S2} {s : ℝ} (h : (Sum.inr x : S22) ∈ tsupport (chiSN (X := twoSpheres)
    holChartInr s)) : x ∈ tsupport (p1cfbChi nodeU_chart s) :=
  (p1cfb_mem_tsupport_lift (X := twoSpheres) nodeU_chart Topology.IsOpenEmbedding.inr s x).1 h

lemma p1cfb_inl_apply (x : S2) : holChartInl (Sum.inl x) = nodeU_chart x :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

lemma p1cfb_inr_apply (x : S2) : holChartInr (Sum.inr x) = nodeU_chart x :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

/-- **The far bound of the chain is a far bound of `p1csA1 C`.** -/
theorem p1cfb_far1 : FarBound (p1csA1 C) (ntSpFar C) := by
  obtain ⟨hF1, hF2⟩ := p1cfb_spec C
  have hσ0 := p1cfb_far_nonneg C
  refine ⟨fun j => ?_, fun i j a p hp => ?_⟩
  · fin_cases j
    exacts [hF1 (p1csJA C), hF1 (p1csJB C)]
  obtain ⟨hpD, hts, hsec⟩ := hp
  -- the discs at `-e₂` on the second sphere
  have hneg : ∀ x : S2, p1nsHt x ≤ 0 →
      twoSpheres.discPt ((p1csA1 C).center i) ((p1csA1 C).ε i) p = Sum.inr x →
      -Real.log ‖wN (p1csA1 C) i j p‖ / (2 * Real.pi) ≤ ntSpFar C := by
    intro x hx e
    change twoSpheres.discPt ((p1csA1 C).center i) ((p1csA1 C).ε i) p ∈
      tsupport (chiSN ((p1csA1 C).hol j) ((p1csA1 C).s0 j)) at hts
    unfold wN
    rw [e] at hts ⊢
    fin_cases j
    · exact absurd hts (p1cfb_not_inr _ x)
    · change -Real.log ‖holChartInr (Sum.inr x)‖ / (2 * Real.pi) ≤ ntSpFar C
      rw [p1cfb_inr_apply]
      exact p1cfb_neg_le hx hσ0
  induction i using Fin.cases with
  | zero =>
    exact hneg (p1nsDp (-pt 2) (1 / 4) p) (by linarith [p1cs_dp_neg_ht hpD])
      (p1ns_discPt_inr _ _ _)
  | succ i =>
    obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    have hctr : (p1csA1 C).center i.succ = p1csC1 v z := p1csA1Ctr_succ C hc
    have heps : (p1csA1 C).ε i.succ = p1csE1 v (C.A.ε i) := p1csA1Eps_succ C hc
    change twoSpheres.discPt ((p1csA1 C).center i.succ) ((p1csA1 C).ε i.succ) p ∈
      tsupport (chiSN ((p1csA1 C).hol j) ((p1csA1 C).s0 j)) at hts
    change (p1csA1 C).hol j (twoSpheres.discPt ((p1csA1 C).center i.succ)
      ((p1csA1 C).ε i.succ) p) ∈ secT a at hsec
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · have e : twoSpheres.discPt ((p1csA1 C).center i.succ) ((p1csA1 C).ε i.succ) p =
          Sum.inl (p1nsDp z (C.A.ε i) p) := by
        rw [hctr, heps, p1csC1_zero, p1csE1_zero, p1ns_discPt_inl]
      unfold wN
      rw [e] at hts hsec ⊢
      fin_cases j
      · change Sum.inl _ ∈ tsupport (chiSN (X := twoSpheres) holChartInl (C.A.s0 (p1csJA C)))
          at hts
        change holChartInl (Sum.inl _) ∈ secT a at hsec
        rw [p1cfb_inl_apply] at hsec
        obtain ⟨hK, hw⟩ := p1cfb_transfer C hc (p1cfb_hol_JA C) hpD (p1cfb_inl_mem hts) hsec
        change -Real.log ‖holChartInl (Sum.inl _)‖ / (2 * Real.pi) ≤ ntSpFar C
        rw [p1cfb_inl_apply, ← hw]
        exact hF2 i _ a p hK
      · exact absurd hts (p1cfb_not_inl _ _)
    · have e : twoSpheres.discPt ((p1csA1 C).center i.succ) ((p1csA1 C).ε i.succ) p =
          Sum.inr (p1nsDp z (C.A.ε i) p) := by
        rw [hctr, heps, p1csC1_one, p1csE1_one, p1ns_discPt_inr]
      unfold wN
      rw [e] at hts hsec ⊢
      fin_cases j
      · exact absurd hts (p1cfb_not_inr _ _)
      · change Sum.inr _ ∈ tsupport (chiSN (X := twoSpheres) holChartInr (C.A.s0 (p1csJB C)))
          at hts
        change holChartInr (Sum.inr _) ∈ secT a at hsec
        rw [p1cfb_inr_apply] at hsec
        obtain ⟨hK, hw⟩ := p1cfb_transfer C hc (p1cfb_hol_JB C) hpD (p1cfb_inr_mem hts) hsec
        change -Real.log ‖holChartInr (Sum.inr _)‖ / (2 * Real.pi) ≤ ntSpFar C
        rw [p1cfb_inr_apply, ← hw]
        exact hF2 i _ a p hK
    · refine hneg _ ?_ (by rw [hctr, heps, p1csC1_two, p1csE1_two, p1ns_discPt_inr])
      linarith [p1cs_dp_neg_ht hpD]

/-- **The far bound of the chain is a far bound of `p1csA2 C`.** -/
theorem p1cfb_far2 : FarBound (p1csA2 C) (ntSpFar C) := by
  obtain ⟨hF1, hF2⟩ := p1cfb_spec C
  have hσ0 := p1cfb_far_nonneg C
  refine ⟨fun j => ?_, fun i j a p hp => ?_⟩
  · fin_cases j
    exacts [hF1 (p1csJB' C), hF1 (p1csJC C)]
  obtain ⟨hpD, hts, hsec⟩ := hp
  -- the discs at `-e₂` on the first sphere
  have hneg : ∀ x : S2, p1nsHt x ≤ 0 →
      twoSpheres.discPt ((p1csA2 C).center i) ((p1csA2 C).ε i) p = Sum.inl x →
      -Real.log ‖wN (p1csA2 C) i j p‖ / (2 * Real.pi) ≤ ntSpFar C := by
    intro x hx e
    change twoSpheres.discPt ((p1csA2 C).center i) ((p1csA2 C).ε i) p ∈
      tsupport (chiSN ((p1csA2 C).hol j) ((p1csA2 C).s0 j)) at hts
    unfold wN
    rw [e] at hts ⊢
    fin_cases j
    · change -Real.log ‖holChartInl (Sum.inl x)‖ / (2 * Real.pi) ≤ ntSpFar C
      rw [p1cfb_inl_apply]
      exact p1cfb_neg_le hx hσ0
    · exact absurd hts (p1cfb_not_inl _ x)
  induction i using Fin.cases with
  | zero =>
    exact hneg (p1nsDp (-pt 2) (1 / 4) p) (by linarith [p1cs_dp_neg_ht hpD])
      (p1ns_discPt_inl _ _ _)
  | succ i =>
    obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    have hctr : (p1csA2 C).center i.succ = p1csC2 v z := p1csA2Ctr_succ C hc
    have heps : (p1csA2 C).ε i.succ = p1csE2 v (C.A.ε i) := p1csA2Eps_succ C hc
    change twoSpheres.discPt ((p1csA2 C).center i.succ) ((p1csA2 C).ε i.succ) p ∈
      tsupport (chiSN ((p1csA2 C).hol j) ((p1csA2 C).s0 j)) at hts
    change (p1csA2 C).hol j (twoSpheres.discPt ((p1csA2 C).center i.succ)
      ((p1csA2 C).ε i.succ) p) ∈ secT a at hsec
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · refine hneg _ ?_ (by rw [hctr, heps, p1csC2_zero, p1csE2_zero, p1ns_discPt_inl])
      linarith [p1cs_dp_neg_ht hpD]
    · set p' := gwIso_ψ (gwIso_R z) p
      have hp' : p' ∈ closedDisc := p1cs_ψ_closedDisc _ hpD
      set x := p1nsDp (gwIso_R z) (C.A.ε i) p
      have hRx : gwIso_R x = p1nsDp z (C.A.ε i) p' := p1cs_R_dp z (C.A.ε i) p
      have e : twoSpheres.discPt ((p1csA2 C).center i.succ) ((p1csA2 C).ε i.succ) p =
          Sum.inl x := by
        rw [hctr, heps, p1csC2_one, p1csE2_one, p1ns_discPt_inl]
      unfold wN
      rw [e] at hts hsec ⊢
      fin_cases j
      · change Sum.inl _ ∈ tsupport (chiSN (X := twoSpheres) holChartInl (C.A.s0 (p1csJB' C)))
          at hts
        change holChartInl (Sum.inl _) ∈ secT a at hsec
        rw [p1cfb_inl_apply, ← p1cfb_hol_R, hRx] at hsec
        have ht := p1cfb_inl_mem hts
        rw [← p1cfb_chi_R] at ht
        have ht' := p1cfb_tsupport_comp gwIso_R.continuous _ ht
        rw [mem_preimage, hRx] at ht'
        obtain ⟨hK, hw⟩ := p1cfb_transfer C hc (p1cfb_hol_JB' C) hp' ht' hsec
        change -Real.log ‖holChartInl (Sum.inl _)‖ / (2 * Real.pi) ≤ ntSpFar C
        rw [p1cfb_inl_apply, ← p1cfb_hol_R, hRx, ← hw]
        exact hF2 i _ a p' hK
      · exact absurd hts (p1cfb_not_inl _ _)
    · have e : twoSpheres.discPt ((p1csA2 C).center i.succ) ((p1csA2 C).ε i.succ) p =
          Sum.inr (p1nsDp z (C.A.ε i) p) := by
        rw [hctr, heps, p1csC2_two, p1csE2_two, p1ns_discPt_inr]
      unfold wN
      rw [e] at hts hsec ⊢
      fin_cases j
      · exact absurd hts (p1cfb_not_inr _ _)
      · change Sum.inr _ ∈ tsupport (chiSN (X := twoSpheres) holChartInr (C.A.s0 (p1csJC C)))
          at hts
        change holChartInr (Sum.inr _) ∈ secT a at hsec
        rw [p1cfb_inr_apply] at hsec
        obtain ⟨hK, hw⟩ := p1cfb_transfer C hc (p1cfb_hol_JC C) hpD (p1cfb_inr_mem hts) hsec
        change -Real.log ‖holChartInr (Sum.inr _)‖ / (2 * Real.pi) ≤ ntSpFar C
        rw [p1cfb_inr_apply, ← hw]
        exact hF2 i _ a p hK

end Far

end GWMemoir

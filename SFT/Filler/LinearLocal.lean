import SFT.Filler.LinearCoretraction

/-!
# The splicing of the filler at a periodic orbit depends on the neck away from the ends only

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definition 3.22, Lemmas 3.54 and 3.55; *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.3.

`linMap` is the coretraction of `LinearCoretraction.lean`, `R` the length of the neck. The averages in it are taken over the middle loop. So for `s₁ ≤ R/2 - 1`:

* **`linMap_local`**: if the glued maps of two elements agree for `s₁ ≤ s ≤ R - s₁`, then the parameters of the images agree, and the images agree for `|s| ≥ s₁`.
* **`linProj_local`**: if `π h = h` and `h₂ = h` for `|s| ≥ s₁`, then `π h₂ = h₂`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Filler

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {γ : C(S1, RN N)} {hγ : ContDiff ℝ ∞ fun t : ℝ => γ t} {B : PhaseNorm γ} {k : ℤ} (hk : k ≠ 0) {T : ℝ} {a : ℂ} {r : ℝ} {p p' : Par4} {h h' : (orbitSc N δ h0 hmono) 0}
  {s₁ : ℝ}

/-! ## 1. The averages -/

/-- The middle values depend on the values at `±R/2`. -/
lemma midVal_local (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) (hs : s₁ ≤ glLength a / 2) (hP : ∀ z : HalfP, s₁ ≤ z.1.1 → valP h' z = valP h z)
    (hN : ∀ z : HalfN, z.1.1 ≤ -s₁ → valN h' z = valN h z) (t : S1) : midVal ha0 ha h' t = midVal ha0 ha h t := by
  rw [midVal, midVal, hP _ hs, hN _ (neg_le_neg hs)]

include hβ in
/-- `curve_of_glued` with the glued maps on the middle loop. -/
lemma curve_of_mid (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4)
    (h1 : ∀ t : S1, stdP T γ k p (midP (glLength_nonneg' ha0 ha) t) + glueVal β a h (midP (glLength_nonneg' ha0 ha) t) (midP_le _ t) =
      stdP T γ k p' (midP (glLength_nonneg' ha0 ha) t) + glueVal β a h' (midP (glLength_nonneg' ha0 ha) t) (midP_le _ t)) :
    p.1 + avgShift δ h0 hmono a h = p'.1 + avgShift δ h0 hmono a h' ∧
      coveredLoop γ k (p.2.2.1 : S1) + avgCurve δ h0 hmono a h = coveredLoop γ k (p'.2.2.1 : S1) + avgCurve δ h0 hmono a h' := by
  replace h1 : ∀ t : S1, stdP T γ k p (midP (glLength_nonneg' ha0 ha) t) + midVal ha0 ha h t = stdP T γ k p' (midP (glLength_nonneg' ha0 ha) t) + midVal ha0 ha h' t := fun t => by
    rw [midVal_eq_glueVal hβ, midVal_eq_glueVal hβ]; exact h1 t
  constructor
  · have h2 : ∀ h : (orbitSc N δ h0 hmono) 0, IntervalIntegrable (fun t : ℝ => (midVal ha0 ha h (t : S1)).1) volume 0 1 := fun h =>
      (continuous_fst.comp ((continuous_midVal ha0 ha h).comp continuous_coeCircle)).intervalIntegrable _ _
    have h3 : ∀ t : ℝ, p.1 + (midVal ha0 ha h (t : S1)).1 = p'.1 + (midVal ha0 ha h' (t : S1)).1 := fun t => by
      have h4 : T * _ + p.1 + (midVal ha0 ha h (t : S1)).1 = T * _ + p'.1 + (midVal ha0 ha h' (t : S1)).1 := congrArg Prod.fst (h1 t)
      rw [add_assoc, add_assoc] at h4
      exact add_left_cancel h4
    have h5 := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1) (μ := volume) fun t _ => h3 t
    rw [intervalIntegral.integral_add intervalIntegrable_const (h2 h), intervalIntegral.integral_add intervalIntegrable_const (h2 h'),
      ← avgShift_eq ha0 ha, ← avgShift_eq ha0 ha] at h5
    simpa using h5
  · ext1 t
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, avgCurve_apply ha0 ha, avgCurve_apply ha0 ha]
    exact congrArg Prod.snd (h1 t)

/-! ## 2. The glued maps away from the ends -/

include hβ in
lemma F3_high {s R : ℝ} (h : R / 2 + 1 ≤ s) : F3 (β (s - R / 2)) = 0 := by rw [hβ.zero_of_ge (by linarith), F3_zero]

include hβ in
lemma F3_low {s R : ℝ} (h : s ≤ R / 2 - 1) : F3 (β (s - R / 2)) = 1 := by rw [hβ.one_of_le _ (by linarith), F3_one]

/-- **Two elements with the same `r`, `a` and the same glued map for `s₁ ≤ s ≤ R - s₁`** have images with the same parameters, which agree for `|s| ≥ s₁`. -/
theorem linVal_local (hT : 0 < T) {d d' : ℝ} (L : LinSol hγ B k T r p a d h) (L' : LinSol hγ B k T r p' a d' h') (hs : s₁ ≤ glLength a / 2 - 1)
    (hg : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength a), s₁ ≤ z.1.1 → z.1.1 ≤ glLength a - s₁ → stdP T γ k p z + glueVal β a h z hz = stdP T γ k p' z + glueVal β a h' z hz)
    (hd : ((p'.2.2.1 + d' : ℝ) : S1) = ((p.2.2.1 + d : ℝ) : S1)) :
    RotPar k 0 0 (linPar δ h0 hmono a p d h) (linPar δ h0 hmono a p' d' h') ∧
      (∀ z : HalfP, s₁ ≤ z.1.1 → valP (linVal hβ hγ B hk T (r, p') d' h') z = valP (linVal hβ hγ B hk T (r, p) d h) z) ∧
      ∀ z : HalfN, z.1.1 ≤ -s₁ → valN (linVal hβ hγ B hk T (r, p') d' h') z = valN (linVal hβ hγ B hk T (r, p) d h) z := by
  have had := L.adapted hT
  have had' := L'.adapted hT
  have c1 := (curve_of_mid hβ (L.ne hT) L.small fun t => hg _ (midP_le _ t) (by change s₁ ≤ glLength a / 2; linarith) (by change glLength a / 2 ≤ _; linarith)).1
  have c2 : p.2.1 + avgShift δ h0 hmono a h = p'.2.1 + avgShift δ h0 hmono a h' := by linarith [had.1, had'.1]
  have c4 : (p'.2.2.2 : S1) = (p.2.2.2 : S1) := had'.2.symm.trans had.2
  refine ⟨⟨c1.symm, c2.symm, hd.trans (by rw [smul_zero, add_zero]; rfl), c4.trans (by rw [sub_zero, sub_zero]; rfl)⟩, fun z hz1 => ?_, fun z hz1 => ?_⟩
  · have eP : stdP T γ k (linPar δ h0 hmono a p' d' h') z = stdP T γ k (linPar δ h0 hmono a p d h) z := by simp only [stdP, linPar, c1, hd]
    rw [valP_linVal hβ hk hT L', valP_linVal hβ hk hT L]
    split_ifs with hz
    · rcases le_total z.1.1 (glLength a - s₁) with h2 | h2
      · rw [eP, sub_add_eq_add_sub, sub_add_eq_add_sub, hg z hz hz1 h2]
      · rw [F3_high hβ (by linarith), zero_smul, zero_smul]
    · rfl
  · have eN : stdN T γ k (linPar δ h0 hmono a p' d' h') z = stdN T γ k (linPar δ h0 hmono a p d h) z := by simp only [stdN, linPar, c2, c4, hd]
    rw [valN_linVal hβ hk hT L', valN_linVal hβ hk hT L]
    split_ifs with hz
    · rcases le_total s₁ (z.1.1 + glLength a) with h2 | h2
      · have hl : lowPt (glLength a) (glTwist a : S1) (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz) = z := lowPt_upPt hz
        have := hg (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz) h2 (by change z.1.1 + glLength a ≤ _; linarith)
        rw [← stdN_lowPt k had _ (upPt_le hz), ← stdN_lowPt k had' _ (upPt_le hz), hl, add_assoc, add_assoc] at this
        rw [eN, sub_add_eq_add_sub, sub_add_eq_add_sub, add_left_cancel this]
      · rw [F3_high hβ (by linarith), zero_smul, zero_smul]
    · rfl

/-- The same for `linMap`. -/
theorem linMap_local {ε : ℝ} (hε : PhaseRadius hγ B k ε) (hT : 0 < T) (hr : 0 < r) (hx : ((r, p), h) ∈ coreSmall N δ h0 hmono T ε) (hx' : ((r, p'), h') ∈ coreSmall N δ h0 hmono T ε)
    (e : coreGl T (r, p') = coreGl T (r, p)) (hs : s₁ ≤ glLength (coreGl T (r, p)) / 2 - 1)
    (hg : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength (coreGl T (r, p))), s₁ ≤ z.1.1 → z.1.1 ≤ glLength (coreGl T (r, p)) - s₁ →
      gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p h z hz = gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p' h' z hz) :
    RotPar k 0 0 (linMap hβ hγ B hk T ((r, p), h)).1.2 (linMap hβ hγ B hk T ((r, p'), h')).1.2 ∧
      (∀ z : HalfP, s₁ ≤ z.1.1 → valP (linMap hβ hγ B hk T ((r, p'), h')).2 z = valP (linMap hβ hγ B hk T ((r, p), h)).2 z) ∧
      ∀ z : HalfN, z.1.1 ≤ -s₁ → valN (linMap hβ hγ B hk T ((r, p'), h')).2 z = valN (linMap hβ hγ B hk T ((r, p), h)).2 z := by
  have L := linSol hγ hε hr hx
  have L' := linSol hγ hε hr hx'
  have n1 : ‖avgCurve δ h0 hmono (coreGl T (r, p)) h‖ < ε / 2 := hx.2
  have n2 : ‖avgCurve δ h0 hmono (coreGl T (r, p')) h'‖ < ε / 2 := hx'.2
  rw [e] at L' n2
  have hg' : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength (coreGl T (r, p))), s₁ ≤ z.1.1 → z.1.1 ≤ glLength (coreGl T (r, p)) - s₁ →
      stdP T γ k p z + glueVal β _ h z hz = stdP T γ k p' z + glueVal β _ h' z hz := fun z hz h1 h2 => by
    have := hg z hz h1 h2
    rwa [gluedMap_eq hβ k (L.adapted hT), gluedMap_eq hβ k (L'.adapted hT)] at this
  have hc := (curve_of_mid hβ (L.ne hT) L.small fun t => hg' _ (midP_le _ t) (by change s₁ ≤ glLength (coreGl T (r, p)) / 2; linarith)
    (by change glLength (coreGl T (r, p)) / 2 ≤ _; linarith)).2
  have hd : ((p'.2.2.1 + linD hγ B k T ((r, p'), h') : ℝ) : S1) = ((p.2.2.1 + linD hγ B k T ((r, p), h) : ℝ) : S1) := by
    have := linPhase_congr hε hk n1 n2 hc
    rw [linD, linD]; simp only; rw [e]; exact this
  have h1 := linVal_local hβ hk hT L L' hs hg' hd
  refine ⟨?_, h1.2⟩
  have h2 := h1.1
  change RotPar k 0 0 _ (linPar δ h0 hmono (coreGl T (r, p')) p' (linD hγ B k T ((r, p'), h')) h')
  rw [e]; exact h2

/-! ## 3. The fixed points -/

/-- **If `π h = h` and `h' = h` for `|s| ≥ s₁`, then `π h' = h'`.** -/
theorem linProj_local (hT : 0 < T) (hr : 0 ≤ r) (hp : (r, p) ∈ corePar T) (hs : r ≠ 0 → s₁ ≤ glLength (coreGl T (r, p)) / 2 - 1) (h1 : linProj hβ hγ B hk T (r, p) h = h)
    (hP : ∀ z : HalfP, s₁ ≤ z.1.1 → valP h' z = valP h z) (hN : ∀ z : HalfN, z.1.1 ≤ -s₁ → valN h' z = valN h z) : linProj hβ hγ B hk T (r, p) h' = h' := by
  rcases hr.eq_or_lt with h2 | h2
  · obtain rfl : (0 : ℝ) = r := h2
    exact linVal_of_zero hβ hγ B hk p 0 h'
  replace hs := hs h2.ne'
  obtain ⟨e1, L⟩ := linSol_of_proj hβ hk hT h2 hp rfl h1
  set a := coreGl T (r, p) with ha
  have hm := midVal_local (h := h) (h' := h') (L.ne hT) L.small (by linarith) hP hN
  have e2 : avgShift δ h0 hmono a h' = 0 := by
    rw [← e1, avgShift_eq (L.ne hT) L.small, avgShift_eq (L.ne hT) L.small]; simp only [hm]
  have e3 : avgCurve δ h0 hmono a h' = avgCurve δ h0 hmono a h := by
    ext1 t; rw [avgCurve_apply (L.ne hT) L.small, avgCurve_apply (L.ne hT) L.small, hm]
  have L' : LinSol hγ B k T r p a 0 h' := ⟨L.pos, L.mem, L.gl, L.lt, by rw [e3]; exact L.eq⟩
  have q1 := fun z => valP_linVal hβ hk hT L z
  have q2 := fun z => valN_linVal hβ hk hT L z
  have q1' := fun z => valP_linVal hβ hk hT L' z
  have q2' := fun z => valN_linVal hβ hk hT L' z
  simp only [linPar_zero e1, linPar_zero e2, sub_self, zero_add] at q1 q2 q1' q2'
  have e4 : linVal hβ hγ B hk T (r, p) 0 h = h := h1
  rw [e4] at q1 q2
  refine val_ext (funext fun z => ?_) (funext fun z => ?_)
  · refine (q1' z).trans ?_
    by_cases hz : z.1.1 ≤ glLength a
    · rw [dif_pos hz]
      rcases le_total s₁ z.1.1 with h3 | h3
      · rw [hP z h3, q1 z, dif_pos hz]
        rcases le_total z.1.1 (glLength a - s₁) with h4 | h4
        · refine congrArg _ ?_
          rw [glueVal, glueVal, hP z h3, hN _ (by change z.1.1 - glLength a ≤ _; linarith)]
        · rw [F3_high hβ (by linarith), zero_smul, zero_smul]
      · rw [F3_low hβ (by linarith), one_smul, glueVal, hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]
    · rw [dif_neg hz, hP z (by linarith [not_le.1 hz, L.pos, three_lt_half (L.ne hT) L.small]), q1 z, dif_neg hz]
  · refine (q2' z).trans ?_
    by_cases hz : -glLength a ≤ z.1.1
    · rw [dif_pos hz]
      have eu : (upPt (glLength a) (glTwist a : S1) z hz).1.1 = z.1.1 + glLength a := rfl
      rcases le_total z.1.1 (-s₁) with h3 | h3
      · rw [hN z h3, q2 z, dif_pos hz]
        rcases le_total s₁ (z.1.1 + glLength a) with h4 | h4
        · refine congrArg _ ?_
          rw [glueVal, glueVal, lowPt_upPt, hP _ h4, hN z h3]
        · rw [F3_high hβ (by linarith), zero_smul, zero_smul]
      · rw [F3_low hβ (by linarith), one_smul, glueVal, eu, hβ.zero_of_ge (by linarith), hβ.one_of_le _ (by linarith), one_smul, zero_smul, zero_add, lowPt_upPt]
    · rw [dif_neg hz, hN z (by linarith [not_le.1 hz, three_lt_half (L.ne hT) L.small]), q2 z, dif_neg hz]

end SFT.Filler

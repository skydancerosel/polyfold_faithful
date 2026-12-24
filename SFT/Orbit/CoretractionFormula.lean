import SFT.Orbit.CoretractionTerms
import SFT.Orbit.OrbitProfile

/-!
# The second coretraction in coordinates

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions* (arXiv 1808.04939), Theorem 3.53 and
Lemmas 3.54, 3.55, with the coordinates part of Proposition 3.46.

The coordinates of `V` are `x = (r, (c^x, c^y, m, ϑ), h)`, `r ∈ ℝ`, `h = (h^x, h^y) ∈ H^{3,δ}(D, ℝ × ℝᴺ)`, with the gluing parameter
`a = ρ(r, c^y - c^x) e^{-2πiϑ}` (`coreGl`).  The map is

  `K ⊕̄ (r, q + h) = (r, p + 𝒟(r, q + h) + β_{-2} · ⊕_a(h))` for `r > 0`, and `(0, q + h)` for `r = 0`,

where `p` is the averaged standard map.

* `coreDom T`: the open set on which `ρ` is defined and `|a| < 1/4`; it contains all points with `r = 0`, and the points with
  `(r, c^y - c^x) ∈ lengthDomain T`.  `coreSmall`: the open subset `‖e‖ < ε/2`, `e` the middle curve of `h`.
* `coreAvg x`: the coordinates of `p`; **`isScSmooth_coreAvg`**; **`coreAvg_eq_average`**: for `r > 0` and `x ∈ coreSmall`,
  `c^x(p) = ∮ b(R/2, t) dt - ½TR` and `m(p) = d(v(R/2, ·))` for the glued map `w = (b, v)`, the formulas of Definition 3.43.
* **`isScSmooth_coreDiff`**: `x ↦ 𝒟(x)` is sc-smooth.
* **`coreMap`**, **`isScSmooth_coreMap`**: the formula above is sc-smooth on `coreDom T`; `coreMap_of_zero`: it is the identity at
  `r = 0`; `coreGl_coreMap`: it does not change `a`; **`gluedMap_coreMap`**: it does not change the glued map.
* **`coreMap_idem`**: `coreMap (coreMap x) = coreMap x` if `x` and `coreMap x` lie in `coreSmall`;
  **`coreNhd`**: an open neighbourhood of `{r = 0}` with `coreMap (coreNhd ∩ {r ≥ 0}) ⊆ coreNhd`, on which `coreMap` is an sc-smooth
  retraction (`isScSmooth_coreMap_retraction`).
* **`coreVal_rotate`**, **`coreMap_rotate`**: rotations of the decorations, `(m, ϑ, h) ↦ (m + kθ, ϑ - θ - θ', h rotated)`, and other real
  representatives of the angles, commute with the map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {γ : C(S1, RN N)} {A : AveragingCoordinate γ} {ε : ℝ} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)

/-! ## 1. The formula for a given gluing parameter -/

section Values

/-- `a` is the gluing parameter of the standard map with the coordinates `p`: `TR = φ + c^y - c^x`, `R = φ(|a|)`, and `ϑ(a) = ϑ` in
`S¹`; here `φ` is a real number, in the applications `φ(r)`. -/
def Adapted (T φ : ℝ) (a : ℂ) (p : Par4) : Prop :=
  T * glLength a = φ + (p.2.1 - p.1) ∧ (glTwist a : S1) = (p.2.2.2 : S1)

/-- `𝒟 + β_{-2} · ⊕_a(h)`, the difference to `p` of the new element. -/
def coreVal (a : ℂ) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) : (orbitSc N δ h0 hmono) 0 :=
  diffTerm hβ hγ hε k a p h + gluSc N δ h0 hmono hβ a 0 h

/-- **The glued map** `β(s - R/2) ũ^x(s,t) + β(-(s - R/2)) (φ ∗ ũ^y)(s - R, t - ϑ)`, `0 ≤ s ≤ R`, of the element `(p, h)`. -/
def gluedMap (β : ℝ → ℝ) (T φ : ℝ) (γ : S1 → RN N) (k : ℤ) (a : ℂ) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) (z : HalfP)
    (hz : z.1.1 ≤ glLength a) : Tgt N :=
  β (z.1.1 - glLength a / 2) • (stdP T γ k p z + valP h z) +
    β (-(z.1.1 - glLength a / 2)) • ((φ, (0 : RN N)) + (stdN T γ k p (lowPt (glLength a) (glTwist a : S1) z hz) +
      valN h (lowPt (glLength a) (glTwist a : S1) z hz)))

variable {T φ : ℝ} {a : ℂ} {p : Par4}

/-- `φ ∗ q^y = q^x` on `Z_a`. -/
theorem stdN_lowPt (had : Adapted T φ a p) (z : HalfP) (hz : z.1.1 ≤ glLength a) :
    (φ, (0 : RN N)) + stdN T γ k p (lowPt (glLength a) (glTwist a : S1) z hz) = stdP T γ k p z := by
  refine Prod.ext ?_ ?_
  · change φ + (T * (z.1.1 - glLength a) + p.2.1) = T * z.1.1 + p.1
    linarith [had.1]
  · change (0 : RN N) + γ (k • (z.2 - (glTwist a : S1)) + (p.2.2.1 : S1) + k • (p.2.2.2 : S1)) = γ (k • z.2 + (p.2.2.1 : S1))
    rw [zero_add, had.2, smul_sub]
    congr 1; abel

include hβ in
lemma beta_add (s : ℝ) (v : Tgt N) : β s • v + β (-s) • v = v := by
  have e : β s + β (-s) = 1 := by linarith [hβ.symm s]
  rw [← add_smul, e, one_smul]

include hβ in
/-- **The glued map is `q^x + ⊕_a(h)`** on `Z_a`. -/
theorem gluedMap_eq (had : Adapted T φ a p) (h : (orbitSc N δ h0 hmono) 0) (z : HalfP) (hz : z.1.1 ≤ glLength a) :
    gluedMap β T φ γ k a p h z hz = stdP T γ k p z + glueVal β a h z hz := by
  rw [gluedMap, ← add_assoc (φ, (0 : RN N)), stdN_lowPt k had, smul_add, smul_add, add_add_add_comm, beta_add hβ, glueVal]

lemma adapted_avgPar (had : Adapted T φ a p) (h : (orbitSc N δ h0 hmono) 0) : Adapted T φ a (avgPar hε k a p h) :=
  ⟨had.1.trans (by simp only [avgPar]; ring), had.2⟩

variable (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) (h : (orbitSc N δ h0 hmono) 0)

lemma upPt_lowPt {R : ℝ} {ϑ : S1} {z : HalfP} (hz : z.1.1 ≤ R) (h' : -R ≤ (lowPt R ϑ z hz).1.1) :
    upPt R ϑ (lowPt R ϑ z hz) h' = z :=
  Prod.ext (Subtype.ext (sub_add_cancel _ _)) (sub_add_cancel _ _)

include hγ ha0 ha in
/-- The values on the lower half-cylinder: `β(s - R/2 - 2)(q^x - p^x + ⊕_a(h))`, and `0` for `s > R`. -/
theorem valP_coreVal (T : ℝ) (z : HalfP) : valP (coreVal hβ hγ hε k a p h) z =
    if hz : z.1.1 ≤ glLength a then β (z.1.1 - glLength a / 2 - 2) •
      (stdP T γ k p z - stdP T γ k (avgPar hε k a p h) z + glueVal β a h z hz) else 0 := by
  rw [coreVal, valP_add_sc, valP_diffTerm hβ hγ hε k T, valP_gluSc_apply hβ ha0 ha]
  split_ifs with hz
  · rw [smul_add]
  · have h3 := three_lt_half ha0 ha
    rw [hβ.zero_of_ge (by push Not at hz; linarith), zero_smul, add_zero]

include hγ ha0 ha in
/-- The values on the upper half-cylinder: `β(-s' - R/2 - 2)(q^y - p^y + ⊕_a(h)(s' + R, t' + ϑ))`, and `0` for `s' < -R`. -/
theorem valN_coreVal (T : ℝ) (z : HalfN) : valN (coreVal hβ hγ hε k a p h) z =
    if hz : -glLength a ≤ z.1.1 then β (-z.1.1 - glLength a / 2 - 2) •
      (stdN T γ k p z - stdN T γ k (avgPar hε k a p h) z +
        glueVal β a h (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz)) else 0 := by
  rw [coreVal, valN_add_sc, valN_diffTerm hβ hγ hε k T, valN_gluSc_apply hβ ha0 ha]
  split_ifs with hz
  · rw [smul_add]
  · have h3 := three_lt_half ha0 ha
    rw [hβ.zero_of_ge (by push Not at hz; linarith), zero_smul, add_zero]

include hγ ha0 ha in
/-- **Gluing the new element**: `⊕_a(𝒟 + β_{-2} · ⊕_a(h)) = q^x - p^x + ⊕_a(h)` on `Z_a`. -/
theorem glueVal_coreVal (had : Adapted T φ a p) (z : HalfP) (hz : z.1.1 ≤ glLength a) :
    glueVal β a (coreVal hβ hγ hε k a p h) z hz =
      stdP T γ k p z - stdP T γ k (avgPar hε k a p h) z + glueVal β a h z hz := by
  have h1 : -glLength a ≤ (lowPt (glLength a) (glTwist a : S1) z hz).1.1 := by
    have h2 : (0 : ℝ) ≤ z.1.1 := z.1.2
    change -glLength a ≤ z.1.1 - glLength a
    linarith
  have h3 : stdN T γ k p (lowPt (glLength a) (glTwist a : S1) z hz) -
      stdN T γ k (avgPar hε k a p h) (lowPt (glLength a) (glTwist a : S1) z hz) =
        stdP T γ k p z - stdP T γ k (avgPar hε k a p h) z := by
    rw [← stdN_lowPt k had z hz, ← stdN_lowPt k (adapted_avgPar hε k had h) z hz, add_sub_add_left_eq_sub]
  have h4 : glueVal β a h (upPt (glLength a) (glTwist a : S1) (lowPt (glLength a) (glTwist a : S1) z hz) h1) (upPt_le h1) =
      glueVal β a h z hz := by
    have e := upPt_lowPt hz h1
    simp only [e]
  rw [glueVal, valP_coreVal hβ hγ hε k ha0 ha h T, valN_coreVal hβ hγ hε k ha0 ha h T, dif_pos hz, dif_pos h1, h3, h4]
  set V := stdP T γ k p z - stdP T γ k (avgPar hε k a p h) z + glueVal β a h z hz
  have e1 : -(lowPt (glLength a) (glTwist a : S1) z hz).1.1 - glLength a / 2 - 2 = -(z.1.1 - glLength a / 2) - 2 := by
    change -(z.1.1 - glLength a) - glLength a / 2 - 2 = _
    ring
  rw [e1, smul_smul, smul_smul, mul_comm (β _), β2_mul hβ, mul_comm (β _), β2_mul hβ, beta_add hβ]

include hγ ha0 ha in
/-- **The glued map does not change** (Notes II, Lemma 3.54: `⊕̄ ∘ K = Id`). -/
theorem gluedMap_coreVal (had : Adapted T φ a p) (z : HalfP) (hz : z.1.1 ≤ glLength a) :
    gluedMap β T φ γ k a (avgPar hε k a p h) (coreVal hβ hγ hε k a p h) z hz = gluedMap β T φ γ k a p h z hz := by
  rw [gluedMap_eq hβ k (adapted_avgPar hε k had h), gluedMap_eq hβ k had, glueVal_coreVal hβ hγ hε k ha0 ha h had]
  abel

/-! ### The middle values -/

include hβ in
lemma beta_zero : β 0 = 1 / 2 := by have := hβ.symm 0; rw [neg_zero] at this; linarith

lemma midP_le {R : ℝ} (hR : 0 ≤ R) (t : S1) : (midP hR t).1.1 ≤ R := by
  change R / 2 ≤ R
  linarith

include hβ in
/-- The middle value is the value of `⊕_a(h)` at `(R/2, t)`. -/
theorem midVal_eq_glueVal (t : S1) : midVal ha0 ha h t = glueVal β a h (midP (glLength_nonneg' ha0 ha) t) (midP_le _ t) := by
  have e1 : (midP (glLength_nonneg' ha0 ha) t).1.1 - glLength a / 2 = 0 := sub_self _
  have e2 : lowPt (glLength a) (glTwist a : S1) (midP (glLength_nonneg' ha0 ha) t) (midP_le _ t) =
      midN (glLength_nonneg' ha0 ha) (t - (glTwist a : S1)) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change glLength a / 2 - glLength a = -(glLength a / 2)
    ring
  rw [glueVal, e1, e2, neg_zero, beta_zero hβ, midVal, smul_add]

include hγ in
theorem midVal_coreVal (had : Adapted T φ a p) (t : S1) : midVal ha0 ha (coreVal hβ hγ hε k a p h) t =
    (-avgShift δ h0 hmono a h, coveredLoop γ k (p.2.2.1 : S1) t -
      coveredLoop γ k ((p.2.2.1 + avgPhase hε k a p.2.2.1 h : ℝ) : S1) t) + midVal ha0 ha h t := by
  rw [midVal_eq_glueVal hβ, midVal_eq_glueVal hβ, glueVal_coreVal hβ hγ hε k ha0 ha h had]
  congr 1
  refine Prod.ext ?_ rfl
  change (T * _ + p.1) - (T * _ + (p.1 + avgShift δ h0 hmono a h)) = _
  ring

include hγ ha0 ha in
/-- The new `ε₁` is `0`. -/
theorem avgShift_coreVal (had : Adapted T φ a p) : avgShift δ h0 hmono a (coreVal hβ hγ hε k a p h) = 0 := by
  rw [avgShift_eq ha0 ha]
  have h1 : ∀ t : ℝ, (midVal ha0 ha (coreVal hβ hγ hε k a p h) (t : S1)).1 =
      -avgShift δ h0 hmono a h + (midVal ha0 ha h (t : S1)).1 := fun t => by
    rw [midVal_coreVal hβ hγ hε k ha0 ha h had]; rfl
  simp only [h1]
  have h2 : Continuous fun t : ℝ => (midVal ha0 ha h (t : S1)).1 :=
    continuous_fst.comp ((continuous_midVal ha0 ha h).comp continuous_coeCircle)
  rw [intervalIntegral.integral_add intervalIntegrable_const (h2.intervalIntegrable _ _), ← avgShift_eq ha0 ha]
  simp

include hγ ha0 ha in
/-- The new middle curve is `γ₀(k · + m) - γ₀(k · + m + Δ) + e`. -/
theorem avgCurve_coreVal (had : Adapted T φ a p) : avgCurve δ h0 hmono a (coreVal hβ hγ hε k a p h) =
    coveredLoop γ k (p.2.2.1 : S1) - coveredLoop γ k ((p.2.2.1 + avgPhase hε k a p.2.2.1 h : ℝ) : S1) +
      avgCurve δ h0 hmono a h := by
  ext1 t
  rw [avgCurve_apply ha0 ha, midVal_coreVal hβ hγ hε k ha0 ha h had, ContinuousMap.add_apply, avgCurve_apply ha0 ha]
  rfl

include hγ ha0 ha in
/-- The new `Δ` is `0`, if the two middle curves are small. -/
theorem avgPhase_coreVal (had : Adapted T φ a p) (h1 : ‖avgCurve δ h0 hmono a h‖ ≤ ε / 2)
    (h2 : ‖avgCurve δ h0 hmono a (coreVal hβ hγ hε k a p h)‖ ≤ ε / 2) :
    avgPhase hε k a (p.2.2.1 + avgPhase hε k a p.2.2.1 h) (coreVal hβ hγ hε k a p h) = 0 := by
  have e1 := loopAverage_eq_add_phaseShift hε k (p.2.2.1 : S1) fun t => (ContinuousMap.norm_coe_le_norm _ t).trans h1
  have e2 := loopAverage_eq_add_phaseShift hε k ((p.2.2.1 + avgPhase hε k a p.2.2.1 h : ℝ) : S1)
    fun t => (ContinuousMap.norm_coe_le_norm _ t).trans h2
  have e3 := abs_phaseShift_lt hε k ((p.2.2.1 + avgPhase hε k a p.2.2.1 h : ℝ) : S1)
    fun t => (ContinuousMap.norm_coe_le_norm _ t).trans h2
  rw [avgCurve_coreVal hβ hγ hε k ha0 ha h had, ← add_assoc, add_sub_cancel, e1,
    ← avgCurve_coreVal hβ hγ hε k ha0 ha h had] at e2
  change (p.2.2.1 : S1) + ((avgPhase hε k a p.2.2.1 h : ℝ) : S1) = _ at e2
  rw [← AddCircle.coe_add, left_eq_add] at e2
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 e2
  rw [zsmul_eq_mul, mul_one] at hn
  change (n : ℝ) = avgPhase hε k a _ _ at hn
  change |avgPhase hε k a _ _| < 1 / 2 at e3
  rw [← hn] at e3 ⊢
  have h4 : |n| < 1 := by
    have : ((|n| : ℤ) : ℝ) < 1 := by push_cast; linarith
    exact_mod_cast this
  rw [Int.abs_lt_one_iff.1 h4, Int.cast_zero]

include hγ ha0 ha in
/-- **The averaged standard map of the new element is `p`.** -/
theorem avgPar_coreVal (had : Adapted T φ a p) (h1 : ‖avgCurve δ h0 hmono a h‖ ≤ ε / 2)
    (h2 : ‖avgCurve δ h0 hmono a (coreVal hβ hγ hε k a p h)‖ ≤ ε / 2) :
    avgPar hε k a (avgPar hε k a p h) (coreVal hβ hγ hε k a p h) = avgPar hε k a p h := by
  have e1 := avgShift_coreVal hβ hγ hε k ha0 ha h had
  have e2 := avgPhase_coreVal hβ hγ hε k ha0 ha h had h1 h2
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact (congrArg (_ + ·) e1).trans (add_zero _)
  · exact (congrArg (_ + ·) e1).trans (add_zero _)
  · exact (congrArg (_ + ·) e2).trans (add_zero _)

include ha0 ha in
/-- **Idempotence** for a given gluing parameter. -/
theorem coreVal_idem (had : Adapted T φ a p) (h1 : ‖avgCurve δ h0 hmono a h‖ ≤ ε / 2)
    (h2 : ‖avgCurve δ h0 hmono a (coreVal hβ hγ hε k a p h)‖ ≤ ε / 2) :
    coreVal hβ hγ hε k a (avgPar hε k a p h) (coreVal hβ hγ hε k a p h) = coreVal hβ hγ hε k a p h := by
  have e := avgPar_coreVal hβ hγ hε k ha0 ha h had h1 h2
  refine val_ext (funext fun z => ?_) (funext fun z => ?_)
  · rw [valP_coreVal hβ hγ hε k ha0 ha _ T, valP_coreVal hβ hγ hε k ha0 ha h T, e]
    split_ifs with hz
    · rw [sub_self, zero_add, glueVal_coreVal hβ hγ hε k ha0 ha h had]
    · rfl
  · rw [valN_coreVal hβ hγ hε k ha0 ha _ T, valN_coreVal hβ hγ hε k ha0 ha h T, e]
    split_ifs with hz
    · have e3 : ∀ q : Par4, Adapted T φ a q → stdN T γ k q z =
          -(φ, (0 : RN N)) + stdP T γ k q (upPt (glLength a) (glTwist a : S1) z hz) := fun q hq => by
        rw [← stdN_lowPt k hq _ (upPt_le hz), lowPt_upPt, neg_add_cancel_left]
      rw [sub_self, zero_add, glueVal_coreVal hβ hγ hε k ha0 ha h had, e3 p had, e3 _ (adapted_avgPar hε k had h),
        add_sub_add_left_eq_sub]
    · rfl

/-! ### Rotations -/

/-- The integral over the circle is invariant under rotations. -/
lemma integral_circle_shift (f : S1 → ℝ) (θ : S1) :
    ∫ t in (0 : ℝ)..1, f ((t : S1) + θ) = ∫ t in (0 : ℝ)..1, f (t : S1) := by
  obtain ⟨c, rfl⟩ := coeCircle_surj θ
  have hp : Function.Periodic (fun t : ℝ => f (t : S1)) 1 := fun t => by simp only [coeCircle_add_one]
  have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) (fun t : ℝ => f (t : S1)) c
  simp only [AddCircle.coe_add] at h1
  rw [h1, zero_add, add_comm 1 c, hp.intervalIntegral_add_eq c 0, zero_add]

/-- The parameters of the two elements which differ by the rotation `(θ, θ')` of the decorations:
`m' = m + kθ`, `ϑ' = ϑ - θ - θ'` in `S¹`. -/
def RotPar (k : ℤ) (θ θ' : S1) (p p' : Par4) : Prop :=
  p'.1 = p.1 ∧ p'.2.1 = p.2.1 ∧ (p'.2.2.1 : S1) = (p.2.2.1 : S1) + k • θ ∧
    (p'.2.2.2 : S1) = (p.2.2.2 : S1) - θ - θ'

section Rotate

variable {a' : ℂ} (ha0' : a' ≠ 0) (ha' : ‖a'‖ < 1 / 4) (hl : glLength a' = glLength a) {θ θ' : S1} {p' : Par4}
  (hp : RotPar k θ θ' p p') (hϑ : (glTwist a' : S1) = (glTwist a : S1) - θ - θ')

lemma stdP_rot (T : ℝ) (hp : RotPar k θ θ' p p') (z : HalfP) : stdP T γ k p' z = stdP T γ k p (z.1, z.2 + θ) := by
  rw [stdP, stdP, hp.1, hp.2.2.1, smul_add]
  congr 2; abel

lemma stdN_rot (T : ℝ) (hp : RotPar k θ θ' p p') (z : HalfN) : stdN T γ k p' z = stdN T γ k p (z.1, z.2 + -θ') := by
  rw [stdN, stdN, hp.2.1, hp.2.2.1, hp.2.2.2]
  simp only [smul_add, smul_sub, smul_neg]
  congr 2; abel

include hl hϑ in
lemma glueVal_rot (z : HalfP) (hz : z.1.1 ≤ glLength a') : glueVal β a' (rotSc N δ h0 hmono θ (-θ') 0 h) z hz =
    glueVal β a h (z.1, z.2 + θ) (hl ▸ hz) := by
  have e : ((lowPt (glLength a') (glTwist a' : S1) z hz).1, (lowPt (glLength a') (glTwist a' : S1) z hz).2 + -θ') =
      lowPt (glLength a) (glTwist a : S1) (z.1, z.2 + θ) (hl ▸ hz) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change z.1.1 - glLength a' = z.1.1 - glLength a
      rw [hl]
    · change z.2 - (glTwist a' : S1) + -θ' = z.2 + θ - (glTwist a : S1)
      rw [hϑ]; abel
  have e0 : z.1.1 - glLength a' / 2 = z.1.1 - glLength a / 2 := by rw [hl]
  rw [glueVal, glueVal, valP_rotSc, valN_rotSc, e, e0]

include hβ hl hϑ in
lemma midVal_rot (t : S1) : midVal ha0' ha' (rotSc N δ h0 hmono θ (-θ') 0 h) t = midVal ha0 ha h (t + θ) := by
  rw [midVal_eq_glueVal hβ, midVal_eq_glueVal hβ, glueVal_rot h hl hϑ]
  have e : ((midP (glLength_nonneg' ha0' ha') t).1, (midP (glLength_nonneg' ha0' ha') t).2 + θ) =
      midP (glLength_nonneg' ha0 ha) (t + θ) :=
    Prod.ext (Subtype.ext (congrArg (· / 2) hl)) rfl
  simp only [e]

include hβ ha0 ha ha0' ha' hl hϑ in
theorem avgShift_rot : avgShift δ h0 hmono a' (rotSc N δ h0 hmono θ (-θ') 0 h) = avgShift δ h0 hmono a h := by
  rw [avgShift_eq ha0' ha', avgShift_eq ha0 ha]
  simp only [midVal_rot hβ ha0 ha h ha0' ha' hl hϑ]
  exact integral_circle_shift (fun t => (midVal ha0 ha h t).1) θ

include hβ ha0 ha ha0' ha' hl hϑ in
theorem avgCurve_rot (t : S1) :
    avgCurve δ h0 hmono a' (rotSc N δ h0 hmono θ (-θ') 0 h) t = avgCurve δ h0 hmono a h (t + θ) := by
  rw [avgCurve_apply ha0' ha', avgCurve_apply ha0 ha, midVal_rot hβ ha0 ha h ha0' ha' hl hϑ]

include hβ ha0 ha ha0' ha' hl hp hϑ in
theorem avgPhase_rot : avgPhase hε k a' p'.2.2.1 (rotSc N δ h0 hmono θ (-θ') 0 h) = avgPhase hε k a p.2.2.1 h := by
  rw [avgPhase, avgPhase, phaseShift, phaseShift, hp.2.2.1]
  simp only [avgCurve_rot hβ ha0 ha h ha0' ha' hl hϑ]
  refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) (integral_circle_shift (fun u => A.avgLCut hε.1
    (k • u + (p.2.2.1 : S1)) (avgCurve δ h0 hmono a h u) (avgCurve δ h0 hmono a h u)) θ)
  have e : k • (t : S1) + ((p.2.2.1 : S1) + k • θ) = k • ((t : S1) + θ) + (p.2.2.1 : S1) := by rw [smul_add]; abel
  simp only [e]

include hβ ha0 ha ha0' ha' hl hp hϑ in
/-- **The averaged standard map commutes with the rotations.** -/
theorem avgPar_rot : RotPar k θ θ' (avgPar hε k a p h) (avgPar hε k a' p' (rotSc N δ h0 hmono θ (-θ') 0 h)) := by
  have e1 := avgShift_rot hβ ha0 ha h ha0' ha' hl hϑ
  have e2 := avgPhase_rot hβ hε k ha0 ha h ha0' ha' hl hp hϑ
  refine ⟨congrArg₂ (· + ·) hp.1 e1, congrArg₂ (· + ·) hp.2.1 e1, ?_, hp.2.2.2⟩
  change ((p'.2.2.1 + avgPhase hε k a' p'.2.2.1 _ : ℝ) : S1) = ((p.2.2.1 + avgPhase hε k a p.2.2.1 h : ℝ) : S1) + _
  rw [e2, AddCircle.coe_add, hp.2.2.1, AddCircle.coe_add]
  abel

include ha0 ha ha0' ha' hl hp hϑ in
/-- **The new difference commutes with the rotations** `(h^x, h^y) ↦ (h^x(·, · + θ), h^y(·, · - θ'))`; for `θ = θ' = 0` this says that
the choice of the real representatives of `m` and `ϑ` has no effect. -/
theorem coreVal_rotate : coreVal hβ hγ hε k a' p' (rotSc N δ h0 hmono θ (-θ') 0 h) =
    rotSc N δ h0 hmono θ (-θ') 0 (coreVal hβ hγ hε k a p h) := by
  have hq := avgPar_rot hβ hε k ha0 ha h ha0' ha' hl hp hϑ
  refine val_ext (funext fun z => ?_) (funext fun z => ?_)
  · rw [valP_rotSc, valP_coreVal hβ hγ hε k ha0' ha' _ 1, valP_coreVal hβ hγ hε k ha0 ha h 1]
    by_cases hz : z.1.1 ≤ glLength a
    · have e0 : z.1.1 - glLength a' / 2 - 2 = z.1.1 - glLength a / 2 - 2 := by rw [hl]
      rw [dif_pos (hl.symm ▸ hz : z.1.1 ≤ glLength a'), dif_pos hz, stdP_rot k 1 hp, stdP_rot k 1 hq, glueVal_rot h hl hϑ, e0]
    · rw [dif_neg (fun h' => hz (hl ▸ h') : ¬ z.1.1 ≤ glLength a'), dif_neg hz]
  · rw [valN_rotSc, valN_coreVal hβ hγ hε k ha0' ha' _ 1, valN_coreVal hβ hγ hε k ha0 ha h 1]
    by_cases hz : -glLength a ≤ z.1.1
    · have hz' : -glLength a' ≤ z.1.1 := hl.symm ▸ hz
      have e0 : -z.1.1 - glLength a' / 2 - 2 = -z.1.1 - glLength a / 2 - 2 := by rw [hl]
      have e : ((upPt (glLength a') (glTwist a' : S1) z hz').1, (upPt (glLength a') (glTwist a' : S1) z hz').2 + θ) =
          upPt (glLength a) (glTwist a : S1) (z.1, z.2 + -θ') hz := by
        refine Prod.ext (Subtype.ext ?_) ?_
        · change z.1.1 + glLength a' = z.1.1 + glLength a
          rw [hl]
        · change z.2 + (glTwist a' : S1) + θ = z.2 + -θ' + (glTwist a : S1)
          rw [hϑ]; abel
      rw [dif_pos hz', dif_pos hz, stdN_rot k 1 hp, stdN_rot k 1 hq, glueVal_rot h hl hϑ, e0]
      simp only [e]
    · rw [dif_neg (fun h' => hz (hl ▸ h') : ¬ -glLength a' ≤ z.1.1), dif_neg hz]

end Rotate

end Values

/-! ## 2. The coordinates `(r, (c^x, c^y, m, ϑ), h)` -/

section Core

variable (N δ h0 hmono) in
/-- The space `(ℝ × ℝ⁴) ⊕ H^{3,δ}(D, ℝ × ℝᴺ)` of the points `((r, (c^x, c^y, m, ϑ)), h)`. -/
abbrev coreSc : ScBanach := (ScBanach.const (ℝ × Par4)).prod (orbitSc N δ h0 hmono)

/-- **The gluing parameter** `a(r, q) = ρ(r, c^y - c^x) e^{-2πiϑ}`. -/
def coreGl (T : ℝ) (q : ℝ × Par4) : ℂ := orbitGluing T q.1 (q.2.2.1 - q.2.1) q.2.2.2.2

/-- The parameters `(r, (c^x, c^y, m, ϑ))` for which `ρ` is defined and `|a| < 1/4`. -/
def corePar (T : ℝ) : Set (ℝ × Par4) := {q | (q.1, q.2.2.1 - q.2.1) ∈ rhoDomain T ∧ ‖coreGl T q‖ < 1 / 4}

variable (N δ h0 hmono) in
/-- **The domain** `|a| < 1/4`. -/
def coreDom (T : ℝ) : Set ((coreSc N δ h0 hmono) 0) := {x | x.1 ∈ corePar T}

variable (N δ h0 hmono) in
/-- **The smallness condition** `‖e‖ < ε/2` for the middle curve `e` of `h`. -/
def coreSmall (T ε : ℝ) : Set ((coreSc N δ h0 hmono) 0) :=
  {x | x ∈ coreDom N δ h0 hmono T ∧ ‖avgCurve δ h0 hmono (coreGl T x.1) x.2‖ < ε / 2}

variable {T : ℝ}

@[simp] lemma coreGl_zero (T : ℝ) (p : Par4) : coreGl T (0, p) = 0 := orbitGluing_zero _ _ _

lemma contDiffOn_coreGl' (T : ℝ) : ContDiffOn ℝ ∞ (coreGl T) {q | (q.1, q.2.2.1 - q.2.1) ∈ rhoDomain T} := by
  have h : ContDiff ℝ ∞ fun q : ℝ × Par4 => ((q.1, q.2.2.1 - q.2.1), q.2.2.2.2) := by fun_prop
  exact (contDiffOn_orbitGluing T).comp h.contDiffOn fun _ hq => ⟨hq, mem_univ _⟩

theorem isOpen_corePar (T : ℝ) : IsOpen (corePar T) := by
  have h : Continuous fun q : ℝ × Par4 => (q.1, q.2.2.1 - q.2.1) := by fun_prop
  exact (contDiffOn_coreGl' T).continuousOn.norm.isOpen_inter_preimage ((isOpen_rhoDomain T).preimage h) isOpen_Iio

theorem isOpen_coreDom (T : ℝ) : IsOpen (coreDom N δ h0 hmono T) :=
  (isOpen_corePar T).preimage (continuous_fst : Continuous fun x : (ℝ × Par4) × (orbitSc N δ h0 hmono) 0 => x.1)

theorem isScDomain_coreDom (T : ℝ) : IsScDomain (coreSc N δ h0 hmono) (coreDom N δ h0 hmono T) :=
  Orbit.isScDomain_of_isOpen (isOpen_coreDom T)

/-- The points which satisfy the condition of Definition 3.12 belong to the domain. -/
theorem mem_corePar_of_lengthDomain (hT : 0 < T) {r : ℝ} {p : Par4} (h : (r, p.2.1 - p.1) ∈ lengthDomain T) :
    (r, p) ∈ corePar T := ⟨lengthDomain_subset_rhoDomain hT h, norm_orbitGluing_lt hT h _⟩

/-- For `0 ≤ r < 1` these are all points of the domain. -/
theorem mem_corePar_iff (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {p : Par4} :
    (r, p) ∈ corePar T ↔ (r, p.2.1 - p.1) ∈ lengthDomain T := by
  refine ⟨fun h => ?_, mem_corePar_of_lengthDomain hT⟩
  rw [lengthDomain_eq hT]
  exact ⟨⟨h.1, (norm_orbitGluing hr h.1 _).symm.trans_lt h.2⟩, hr, hr1⟩

theorem zero_mem_coreDom (hT : 0 < T) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) :
    ((0, p), h) ∈ coreDom N δ h0 hmono T := mem_corePar_of_lengthDomain hT (zero_mem_lengthDomain _ _)

include hε in
theorem zero_mem_coreSmall (hT : 0 < T) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) :
    ((0, p), h) ∈ coreSmall N δ h0 hmono T ε := by
  refine ⟨zero_mem_coreDom hT p h, ?_⟩
  change ‖avgCurve δ h0 hmono (coreGl T (0, p)) h‖ < _
  rw [coreGl_zero, avgCurve_zero, norm_zero]
  exact half_pos hε.1

private lemma continuousOn_comp_aux {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F : ℂ → Y → Z} (hF : ContinuousOn (fun x : ℂ × ℝ × Y => F x.1 x.2.2) {x | ‖x.1‖ < 1 / 4}) {S : Set X} {f : X → ℂ} {g : X → Y}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hS : ∀ x ∈ S, ‖f x‖ < 1 / 4) : ContinuousOn (fun x => F (f x) (g x)) S :=
  ContinuousOn.comp (g := fun x : ℂ × ℝ × Y => F x.1 x.2.2) hF
    (hf.prodMk ((continuousOn_const (c := (0 : ℝ))).prodMk hg)) hS

/-- The middle curve depends continuously on `(a, h)`, `a = 0` included. -/
lemma continuousOn_avgCurve_comp {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℂ}
    {g : X → (orbitSc N δ h0 hmono) 0} (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hS : ∀ x ∈ S, ‖f x‖ < 1 / 4) :
    ContinuousOn (fun x => avgCurve δ h0 hmono (f x) (g x)) S :=
  continuousOn_comp_aux (F := midCurve 3 δ h0 hmono (by norm_num) (tgtMap N))
    (continuousOn_midCurve (ℓ := 3) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) (tgtMap N)) hf
    ((unswapSc N δ h0 hmono 0).continuous.comp_continuousOn hg) hS

lemma continuousOn_avgCurve (T : ℝ) : ContinuousOn
    (fun x : (coreSc N δ h0 hmono) 0 => avgCurve δ h0 hmono (coreGl T x.1) x.2) (coreDom N δ h0 hmono T) :=
  continuousOn_avgCurve_comp ((contDiffOn_coreGl' T).continuousOn.comp
      (continuous_fst : Continuous fun x : (ℝ × Par4) × (orbitSc N δ h0 hmono) 0 => x.1).continuousOn fun _ hx => hx.1)
    (continuous_snd : Continuous fun x : (ℝ × Par4) × (orbitSc N δ h0 hmono) 0 => x.2).continuousOn fun _ hx => hx.2

theorem isOpen_coreSmall (T ε : ℝ) : IsOpen (coreSmall N δ h0 hmono T ε) :=
  (continuousOn_avgCurve T).norm.isOpen_inter_preimage (isOpen_coreDom T) isOpen_Iio

/-- For `r > 0` in the domain: `a ≠ 0`, and `a` is adapted to the standard map with `φ = φ(r)`. -/
theorem coreGl_adapted (hT : 0 < T) {r : ℝ} (hr : 0 < r) {p : Par4} (h : (r, p) ∈ corePar T) :
    coreGl T (r, p) ≠ 0 ∧ Adapted T (expProfile r) (coreGl T (r, p)) p := by
  refine ⟨fun h1 => hr.ne' ((orbitGluing_eq_zero_iff h.1 _).1 h1), mul_glLength_orbitGluing hT hr h.1 _, ?_⟩
  obtain ⟨n, hn⟩ := glTwist_orbitGluing hr h.1 p.2.2.2
  change ((glTwist (orbitGluing T r (p.2.1 - p.1) p.2.2.2) : ℝ) : S1) = _
  have e : ((n : ℝ) : S1) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
  rw [hn, AddCircle.coe_add, e, add_zero]

/-- **The coordinates of the averaged standard map** `p`. -/
def coreAvg (T : ℝ) (x : (coreSc N δ h0 hmono) 0) : Par4 := avgPar hε k (coreGl T x.1) (x.1 : ℝ × Par4).2 x.2

/-- **The map** `x ↦ 𝒟(x)`. -/
def coreDiff (T : ℝ) (x : (coreSc N δ h0 hmono) 0) : (orbitSc N δ h0 hmono) 0 :=
  diffTerm hβ hγ hε k (coreGl T x.1) (x.1 : ℝ × Par4).2 x.2

/-- **The second coretraction in coordinates**: `(r, q, h) ↦ (r, p, 𝒟 + β_{-2} · ⊕_a(h))`. -/
def coreMap (T : ℝ) (x : (coreSc N δ h0 hmono) 0) : (coreSc N δ h0 hmono) 0 :=
  (((x.1 : ℝ × Par4).1, coreAvg hε k T x), coreDiff hβ hγ hε k T x + gluSc N δ h0 hmono hβ (coreGl T x.1) 0 x.2)

lemma coreMap_eq (T r : ℝ) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) : coreMap hβ hγ hε k T ((r, p), h) =
    ((r, avgPar hε k (coreGl T (r, p)) p h), coreVal hβ hγ hε k (coreGl T (r, p)) p h) := rfl

/-! ### Sc-smoothness -/

lemma isScSmooth_coreProj (T : ℝ) :
    IsScSmooth (E := coreSc N δ h0 hmono) (F := ScBanach.const ℂ) (coreDom N δ h0 hmono T) (fun x => coreGl T x.1) ∧
    IsScSmooth (E := coreSc N δ h0 hmono) (F := ScBanach.const Par4) (coreDom N δ h0 hmono T)
      (fun x => (x.1 : ℝ × Par4).2) ∧
    IsScSmooth (E := coreSc N δ h0 hmono) (F := orbitSc N δ h0 hmono) (coreDom N δ h0 hmono T) (fun x => x.2) := by
  have hU := isScDomain_coreDom (N := N) (h0 := h0) (hmono := hmono) T
  have h1 : IsScSmooth (E := coreSc N δ h0 hmono) (F := ScBanach.const (ℝ × Par4)) (coreDom N δ h0 hmono T) fun x => x.1 :=
    (fstSc _ _).isScSmooth hU
  have hP : IsScDomain (ScBanach.const (ℝ × Par4)) (corePar T) := Orbit.isScDomain_of_isOpen (isOpen_corePar T)
  have g1 : IsScSmooth (E := ScBanach.const (ℝ × Par4)) (F := ScBanach.const ℂ) (corePar T) (coreGl T) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hP ((contDiffOn_coreGl' T).mono fun _ h => h.1)
  have g2 : IsScSmooth (E := ScBanach.const (ℝ × Par4)) (F := ScBanach.const Par4) (corePar T) fun q => (q : ℝ × Par4).2 :=
    IsScSmooth.of_contDiffOn_finiteDimensional hP (contDiff_snd : ContDiff ℝ ∞ fun q : ℝ × Par4 => q.2).contDiffOn
  exact ⟨IsScSmooth.comp hU hP g1 h1 fun _ h => h, IsScSmooth.comp hU hP g2 h1 fun _ h => h, (sndSc _ _).isScSmooth hU⟩

include hβ hγ in
/-- **The coordinates of the averaged standard map are sc-smooth**, `r = 0` included (Notes II, Proposition 3.46). -/
theorem isScSmooth_coreAvg (T : ℝ) : IsScSmooth (E := coreSc N δ h0 hmono) (F := ScBanach.const Par4)
    (coreDom N δ h0 hmono T) (coreAvg hε k T) :=
  have h := isScSmooth_coreProj (N := N) (h0 := h0) (hmono := hmono) T
  isScSmooth_avgPar hβ hγ hε k (isScDomain_coreDom T) h.1 (fun _ hx => hx.2) h.2.1 h.2.2

/-- **`𝒟` is sc-smooth**, `r = 0` included (Notes II, Proposition 3.48). -/
theorem isScSmooth_coreDiff (hδ : 0 < δ 0) (T : ℝ) : IsScSmooth (E := coreSc N δ h0 hmono) (F := orbitSc N δ h0 hmono)
    (coreDom N δ h0 hmono T) (coreDiff hβ hγ hε k T) :=
  have h := isScSmooth_coreProj (N := N) (h0 := h0) (hmono := hmono) T
  isScSmooth_diffTerm hβ hγ hε k (isScDomain_coreDom T) h.1 (fun _ hx => hx.2) h.2.1 h.2.2 hδ

/-- **The second coretraction is sc-smooth in coordinates**, `r = 0` included (Notes II, Lemma 3.55). -/
theorem isScSmooth_coreMap (hδ : 0 < δ 0) (T : ℝ) : IsScSmooth (E := coreSc N δ h0 hmono) (F := coreSc N δ h0 hmono)
    (coreDom N δ h0 hmono T) (coreMap hβ hγ hε k T) := by
  have hU := isScDomain_coreDom (N := N) (h0 := h0) (hmono := hmono) T
  have h := isScSmooth_coreProj (N := N) (h0 := h0) (hmono := hmono) T
  have h1 : IsScSmooth (E := coreSc N δ h0 hmono) (F := ScBanach.const (ℝ × Par4)) (coreDom N δ h0 hmono T) fun x => x.1 :=
    (fstSc _ _).isScSmooth hU
  have g : IsScSmooth (E := (ScBanach.const (ℝ × Par4)).prod (ScBanach.const Par4)) (F := ScBanach.const (ℝ × Par4)) univ
      fun q => ((q.1 : ℝ × Par4).1, (q.2 : Par4)) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd : ContDiff ℝ ∞ fun q : (ℝ × Par4) × Par4 => (q.1.1, q.2)).contDiffOn
  exact (IsScSmooth.comp hU (isScDomain_univ _) g (h1.scPair hU (isScSmooth_coreAvg hβ hγ hε k T)) fun _ _ => mem_univ _).scPair hU
    ((isScSmooth_coreDiff hβ hγ hε k hδ T).add hU (isScSmooth_gluSc_comp hβ hU h.1 h.2.2 fun _ hx => hx.2))

/-! ### The values at `r = 0` -/

theorem coreAvg_of_zero (T : ℝ) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) : coreAvg hε k T ((0, p), h) = p := by
  change avgPar hε k (coreGl T (0, p)) p h = p
  rw [coreGl_zero, avgPar_zero]

theorem coreDiff_of_zero (T : ℝ) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) : coreDiff hβ hγ hε k T ((0, p), h) = 0 := by
  change diffTerm hβ hγ hε k (coreGl T (0, p)) p h = 0
  rw [coreGl_zero, diffTerm_zero]

/-- **At `r = 0` the map is the identity**: `(0, q + h) ↦ (0, q + h)`. -/
theorem coreMap_of_zero (T : ℝ) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) :
    coreMap hβ hγ hε k T ((0, p), h) = ((0, p), h) := by
  have e1 := coreAvg_of_zero hε k T p h
  have e2 := coreDiff_of_zero hβ hγ hε k T p h
  have e3 : gluSc N δ h0 hmono hβ (coreGl T (0, p)) 0 h = h := by
    rw [coreGl_zero]
    exact congrArg (swapSc N δ h0 hmono 0) (gluCut_zero hβ 0 (unswapSc N δ h0 hmono 0 h))
  refine Prod.ext (congrArg (Prod.mk (0 : ℝ)) e1) ?_
  change coreDiff hβ hγ hε k T ((0, p), h) + gluSc N δ h0 hmono hβ (coreGl T (0, p)) 0 h = h
  rw [e2, e3, zero_add]

/-! ### The gluing parameter, the glued map -/

/-- **The gluing parameter does not change** (blueprint 9.7). -/
theorem coreGl_avgPar (T r : ℝ) (p : Par4) (a : ℂ) (h : (orbitSc N δ h0 hmono) 0) :
    coreGl T (r, avgPar hε k a p h) = coreGl T (r, p) := by
  have e : p.2.1 + avgShift δ h0 hmono a h - (p.1 + avgShift δ h0 hmono a h) = p.2.1 - p.1 := by ring
  change orbitGluing T r (p.2.1 + avgShift δ h0 hmono a h - (p.1 + avgShift δ h0 hmono a h)) p.2.2.2 = _
  rw [e]; rfl

theorem coreGl_coreMap (T : ℝ) (x : (coreSc N δ h0 hmono) 0) : coreGl T (coreMap hβ hγ hε k T x).1 = coreGl T x.1 :=
  coreGl_avgPar hε k T _ _ _ _

theorem coreMap_mem_coreDom {x : (coreSc N δ h0 hmono) 0} (hx : x ∈ coreDom N δ h0 hmono T) :
    coreMap hβ hγ hε k T x ∈ coreDom N δ h0 hmono T := by
  refine ⟨?_, (congrArg norm (coreGl_coreMap hβ hγ hε k T x)).trans_lt hx.2⟩
  have e : (coreMap hβ hγ hε k T x).1.2.2.1 - (coreMap hβ hγ hε k T x).1.2.1 = x.1.2.2.1 - x.1.2.1 := add_sub_add_right_eq_sub _ _ _
  change (x.1.1, (coreMap hβ hγ hε k T x).1.2.2.1 - (coreMap hβ hγ hε k T x).1.2.1) ∈ rhoDomain T
  rw [e]; exact hx.1

/-- **The glued map does not change**: for `r > 0` the elements `(r, q + h)` and `coreMap (r, q + h)` have the same glued map on
`Z_a`, at every point `(s, t)`, `0 ≤ s ≤ R` (Notes II, Lemma 3.54). -/
theorem gluedMap_coreMap (hT : 0 < T) {r : ℝ} (hr : 0 < r) {p : Par4} (hp : (r, p) ∈ corePar T)
    (h : (orbitSc N δ h0 hmono) 0) (z : HalfP) (hz : z.1.1 ≤ glLength (coreGl T (r, p))) :
    gluedMap β T (expProfile r) γ k (coreGl T (r, p)) (coreMap hβ hγ hε k T ((r, p), h)).1.2
      (coreMap hβ hγ hε k T ((r, p), h)).2 z hz = gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p h z hz :=
  have h1 := coreGl_adapted hT hr hp
  gluedMap_coreVal hβ hγ hε k h1.1 hp.2 h h1.2 z hz

include hβ in
/-- The middle loop `t ↦ v(R/2, t)` of the `ℝᴺ`-component of the glued map. -/
theorem gluedMap_mid (hT : 0 < T) {r : ℝ} (hr : 0 < r) {p : Par4} (hp : (r, p) ∈ corePar T) (h : (orbitSc N δ h0 hmono) 0)
    (ha0 : coreGl T (r, p) ≠ 0) (t : S1) : gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p h
      (midP (glLength_nonneg' ha0 hp.2) t) (midP_le _ t) =
    (T * (glLength (coreGl T (r, p)) / 2) + p.1 + (midVal ha0 hp.2 h t).1,
      (coveredLoop γ k (p.2.2.1 : S1) + avgCurve δ h0 hmono (coreGl T (r, p)) h) t) := by
  rw [gluedMap_eq hβ k (coreGl_adapted hT hr hp).2, ← midVal_eq_glueVal hβ ha0 hp.2, ContinuousMap.add_apply,
    avgCurve_apply ha0 hp.2]
  rfl

include hβ in
/-- **The formulas of Definition 3.43**: for `r > 0` and `‖e‖ < ε/2`, with the glued map `w = (b, v)`,
`c^x(p) = ∮ b(R/2, t) dt - ½ T R`, `c^y(p) = c^x(p) + T R - φ(r)`, `m(p) = d(v(R/2, ·))` in `S¹`, and `ϑ(p) = ϑ(q)`. -/
theorem coreAvg_eq_average (hT : 0 < T) {r : ℝ} (hr : 0 < r) {p : Par4} {h : (orbitSc N δ h0 hmono) 0}
    (hx : ((r, p), h) ∈ coreSmall N δ h0 hmono T ε) (ha0 : coreGl T (r, p) ≠ 0) :
    (coreAvg hε k T ((r, p), h)).1 = (∫ t in (0 : ℝ)..1, (gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p h
        (midP (glLength_nonneg' ha0 hx.1.2) (t : S1)) (midP_le _ _)).1) - 1 / 2 * (T * glLength (coreGl T (r, p))) ∧
    (coreAvg hε k T ((r, p), h)).2.1 = (coreAvg hε k T ((r, p), h)).1 + T * glLength (coreGl T (r, p)) - expProfile r ∧
    (∃ w : C(S1, RN N), (∀ t, w t = (gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p h
        (midP (glLength_nonneg' ha0 hx.1.2) t) (midP_le _ t)).2) ∧
      ((coreAvg hε k T ((r, p), h)).2.2.1 : S1) = loopAverage A.toFun k w) ∧
    (coreAvg hε k T ((r, p), h)).2.2.2 = p.2.2.2 := by
  have hp : (r, p) ∈ corePar T := hx.1
  refine ⟨?_, ?_, ⟨coveredLoop γ k (p.2.2.1 : S1) + avgCurve δ h0 hmono (coreGl T (r, p)) h, fun t => ?_, ?_⟩, rfl⟩
  · have h2 : Continuous fun t : ℝ => (midVal ha0 hp.2 h (t : S1)).1 :=
      continuous_fst.comp ((continuous_midVal ha0 hp.2 h).comp continuous_coeCircle)
    simp only [gluedMap_mid hβ k hT hr hp h ha0]
    rw [intervalIntegral.integral_add intervalIntegrable_const (h2.intervalIntegrable _ _), ← avgShift_eq ha0 hp.2]
    change p.1 + avgShift δ h0 hmono (coreGl T (r, p)) h = _
    simp
    ring
  · have h1 := (coreGl_adapted hT hr hp).2.1
    change p.2.1 + avgShift δ h0 hmono (coreGl T (r, p)) h = p.1 + avgShift δ h0 hmono (coreGl T (r, p)) h + _ - _
    linarith
  · rw [gluedMap_mid hβ k hT hr hp h ha0]
  · have e1 := loopAverage_eq_add_phaseShift hε k (p.2.2.1 : S1)
      fun t => (ContinuousMap.norm_coe_le_norm (avgCurve δ h0 hmono (coreGl T (r, p)) h) t).trans hx.2.le
    exact (AddCircle.coe_add (1 : ℝ) p.2.2.1 (avgPhase hε k (coreGl T (r, p)) p.2.2.1 h)).trans e1.symm

/-! ### Idempotence -/

/-- **Idempotence** (Notes II, Theorem 3.53). -/
theorem coreMap_idem (hT : 0 < T) {x : (coreSc N δ h0 hmono) 0} (hr : 0 ≤ (x.1 : ℝ × Par4).1)
    (hx : x ∈ coreSmall N δ h0 hmono T ε) (hx' : coreMap hβ hγ hε k T x ∈ coreSmall N δ h0 hmono T ε) :
    coreMap hβ hγ hε k T (coreMap hβ hγ hε k T x) = coreMap hβ hγ hε k T x := by
  obtain ⟨⟨r, p⟩, h⟩ := x
  rcases hr.eq_or_lt with h1 | h1
  · obtain rfl : (0 : ℝ) = r := h1
    rw [coreMap_of_zero, coreMap_of_zero]
  · have hp : (r, p) ∈ corePar T := hx.1
    obtain ⟨ha0, had⟩ := coreGl_adapted hT h1 hp
    have h2 := hx'.2.le
    rw [coreGl_coreMap] at h2
    change ‖avgCurve δ h0 hmono (coreGl T (r, p)) (coreVal hβ hγ hε k (coreGl T (r, p)) p h)‖ ≤ ε / 2 at h2
    rw [coreMap_eq, coreMap_eq, coreGl_avgPar, avgPar_coreVal hβ hγ hε k ha0 hp.2 h had hx.2.le h2,
      coreVal_idem hβ hγ hε k ha0 hp.2 h had hx.2.le h2]

variable (N δ h0 hmono) in
/-- **The neighbourhood of `{r = 0}` on which the map is a retraction**: `x` and `coreMap x` satisfy the smallness condition. -/
def coreNhd (T : ℝ) : Set ((coreSc N δ h0 hmono) 0) :=
  {x | x ∈ coreSmall N δ h0 hmono T ε ∧ coreMap hβ hγ hε k T x ∈ coreSmall N δ h0 hmono T ε}

theorem isOpen_coreNhd (hδ : 0 < δ 0) (T : ℝ) : IsOpen (coreNhd N δ h0 hmono hβ hγ hε k T) :=
  ((isScSmooth_coreMap hβ hγ hε k hδ T).isSc1.isSc0.continuousOn_base.mono fun _ hx => hx.1).isOpen_inter_preimage
    (isOpen_coreSmall T ε) (isOpen_coreSmall T ε)

theorem zero_mem_coreNhd (hT : 0 < T) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) :
    ((0, p), h) ∈ coreNhd N δ h0 hmono hβ hγ hε k T := by
  refine ⟨zero_mem_coreSmall hε hT p h, ?_⟩
  rw [coreMap_of_zero]; exact zero_mem_coreSmall hε hT p h

/-- **The map is an sc-smooth retraction** of the open neighbourhood `coreNhd` of `{r = 0}`, on `r ≥ 0`. -/
theorem isScSmooth_coreMap_retraction (hδ : 0 < δ 0) (hT : 0 < T) :
    IsScSmooth (E := coreSc N δ h0 hmono) (F := coreSc N δ h0 hmono) (coreNhd N δ h0 hmono hβ hγ hε k T)
      (coreMap hβ hγ hε k T) ∧
    ∀ x ∈ coreNhd N δ h0 hmono hβ hγ hε k T, 0 ≤ (x.1 : ℝ × Par4).1 →
      coreMap hβ hγ hε k T x ∈ coreNhd N δ h0 hmono hβ hγ hε k T ∧
      coreMap hβ hγ hε k T (coreMap hβ hγ hε k T x) = coreMap hβ hγ hε k T x := by
  have hO : IsScDomain (coreSc N δ h0 hmono) (coreNhd N δ h0 hmono hβ hγ hε k T) :=
    Orbit.isScDomain_of_isOpen (isOpen_coreNhd hβ hγ hε k hδ T)
  refine ⟨IsScSmooth.comp hO (isScDomain_coreDom T) (isScSmooth_coreMap hβ hγ hε k hδ T)
    ((ScOperator.id _).isScSmooth hO) fun _ hx => hx.1.1, fun x hx hr => ?_⟩
  have e := coreMap_idem hβ hγ hε k hT hr hx.1 hx.2
  exact ⟨⟨hx.2, by rw [e]; exact hx.2⟩, e⟩

/-! ### Rotations and representatives -/

/-- **Independence of the choices**: if the parameters differ by a rotation `(θ, θ')` of the decorations and by the choice of the real
representatives of `m`, `ϑ`, and the difference `h` is rotated, then the same holds for the images; `r ≥ 0`. -/
theorem coreMap_rotate (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) {θ θ' : S1} {p p' : Par4} (hp : RotPar k θ θ' p p')
    (hx : (r, p) ∈ corePar T) (h : (orbitSc N δ h0 hmono) 0) :
    (r, p') ∈ corePar T ∧
    RotPar k θ θ' (coreMap hβ hγ hε k T ((r, p), h)).1.2
      (coreMap hβ hγ hε k T ((r, p'), rotSc N δ h0 hmono θ (-θ') 0 h)).1.2 ∧
    (coreMap hβ hγ hε k T ((r, p'), rotSc N δ h0 hmono θ (-θ') 0 h)).2 =
      rotSc N δ h0 hmono θ (-θ') 0 (coreMap hβ hγ hε k T ((r, p), h)).2 := by
  have h1 : (r, p'.2.1 - p'.1) ∈ rhoDomain T := by rw [hp.1, hp.2.1]; exact hx.1
  have hn : ‖coreGl T (r, p')‖ = ‖coreGl T (r, p)‖ := by
    refine (norm_orbitGluing hr h1 _).trans ((norm_orbitGluing hr hx.1 _).trans ?_).symm
    change orbitRho T r (p.2.1 - p.1) = orbitRho T r (p'.2.1 - p'.1)
    rw [hp.1, hp.2.1]
  have hx' : (r, p') ∈ corePar T := ⟨h1, hn.trans_lt hx.2⟩
  refine ⟨hx', ?_⟩
  rcases hr.eq_or_lt with h2 | h2
  · obtain rfl : (0 : ℝ) = r := h2
    rw [coreMap_of_zero, coreMap_of_zero]
    exact ⟨hp, rfl⟩
  · obtain ⟨ha0, had⟩ := coreGl_adapted hT h2 hx
    obtain ⟨ha0', had'⟩ := coreGl_adapted hT h2 hx'
    have hl : glLength (coreGl T (r, p')) = glLength (coreGl T (r, p)) := congrArg expProfile hn
    have hϑ : (glTwist (coreGl T (r, p')) : S1) = (glTwist (coreGl T (r, p)) : S1) - θ - θ' := by
      rw [had.2, had'.2, hp.2.2.2]
    exact ⟨avgPar_rot hβ hε k ha0 hx.2 h ha0' hx'.2 hl hp hϑ, coreVal_rotate hβ hγ hε k ha0 hx.2 h ha0' hx'.2 hl hp hϑ⟩

end Core

end SFT

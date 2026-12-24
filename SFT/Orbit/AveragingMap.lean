import SFT.Orbit.AveragingWindow
import SFT.Orbit.OrbitSpaceAction

/-!
# The averaged standard map `A_Φ : W → S_γ`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Sections 3.3, 3.4: Lemma 3.39, Definitions 3.40, 3.43, Exercise 9,
Proposition 3.46; blueprint 9.2–9.10.

`γ₀ ∈ [γ]`, a good averaging coordinate `Φ : U → S¹` for `γ₀` and decorations `x̂₀`, `ŷ₀` are fixed; `d(w) = ∮ (Φ(w(t)) - k t) dt` is
`loopAverage`.  For `(r, (a, w)) ∈ X`, `w = (b, w̄)`, let `α` be the coordinate of `a`, `R = φ(|a|)`.

* `midMap`, `muLoop`, `muMean`: the middle loop `t ↦ w(R/2, t)`, its component `μ` in `ℝᴺ`, the mean of its first component `b`;
  `muLoop_eq`, `muMean_eq`: in the coordinates `𝑓(a, w)`; `muLoop_change`, `muMean_change`: other decorations.
* `avPt`: the coordinates `(c^x, c^x + T R - φ(r), m, ϑ)`; `avPt_mem_vPos`, `aBar_avPt`: the gluing parameter belonging to them is `a`.
* **`aPhi`**: the map `A_Φ` (Definition 3.43): `A_Φ(0, q + h) = q`, and `A_Φ(r, (a, w)) = Ξ(c^x, c^y, m, ϑ)` with
  `c^x = ∮ b(R/2, t) dt - ½ T R`, `c^y = c^x + T R - φ(r)`, `m = d(μ)`, `ϑ` the angle of `a`.
* **`aPhi_glued_dec`**: on `W` the decorations do not matter (Lemma 3.39); **`aBar_of_stdOf_eq_aPhi`**: `a(r, A_Φ(y) + h) = a(y)` for all
  `h`; **`aPhi_glueBar_std`**: `A_Φ(⊕̄(r, q)) = q` (Exercise 9); **`aPhi_glueBar_eq`**: the formula for `A_Φ(⊕̄(r, q + h))`.
* **`exists_avPar`**: near every point of `X ∩ W` the coordinates of `A_Φ` are sc-smooth functions; **`aPhi_glueBar_core`**: near the points
  with `r = 0` they are the functions of `CoretractionFormula`.
* **`isScSmoothOn_aPhi_glueBar`** (Proposition 3.46): `A_Φ ∘ ⊕̄` is sc-smooth on `𝒰 = V ∩ ⊕̄⁻¹(W)`, the points with `r = 0` included.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-! ## 1. The middle loop -/

section Middle

variable (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec)

/-- The middle loop `t ↦ w(R/2, t)`. -/
def midMap (z : XDot D o hβ) : C(S1, Tgt N) :=
  (winMap hβ x₀ y₀ z).comp ⟨fun t => (⟨0, by norm_num⟩, t), by fun_prop⟩

/-- Its component `μ` in `ℝᴺ`. -/
def muLoop (z : XDot D o hβ) : C(S1, RN N) := ContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ (midMap hβ x₀ y₀ z)

/-- The mean `∮ b(R/2, t) dt` of its first component. -/
def muMean (z : XDot D o hβ) : ℝ := ∫ t in (0 : ℝ)..1, (midMap hβ x₀ y₀ z (t : S1)).1

lemma muLoop_mem {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) {z : XDot D o hβ}
    (h : winLoop hβ x₀ y₀ z ∈ windowLoops (Icc (-3 : ℝ) 3) A.toFun A.domain o.k) :
    muLoop hβ x₀ y₀ z ∈ degreeLoops A.toFun A.domain o.k := ⟨fun _ => h.1 _, h.2 _⟩

lemma midMap_apply (z : XDot D o hβ) (t : S1) : midMap hβ x₀ y₀ z t = winMap hβ x₀ y₀ z (⟨0, by norm_num⟩, t) := rfl

include hβ in
lemma winFun_zero_eq_midVal {v : (xSc o) 0} (hv : v ∈ xDom o) (t : S1) :
    winFun β v 0 t = midVal hv.1 hv.2 v.2 t := by
  have hb : β 0 = 1 / 2 := beta_zero hβ
  have h3 := three_lt_of_mem hv
  rw [winFun, midVal, neg_zero, hb, smul_add, projIci_of_mem (mem_Ici.2 (by linarith)),
    projIic_of_mem (mem_Iic.2 (by linarith))]
  congr 3
  · exact Prod.ext (Subtype.ext (add_zero _)) rfl
  · exact Prod.ext (Subtype.ext (zero_sub _)) rfl

/-- **The middle loop in the coordinates** `v = 𝑓(a, w)`: it is `avgCurve`. -/
lemma muLoop_eq (z : XDot D o hβ) : muLoop hβ x₀ y₀ z =
    avgCurve o.δ o.δ_pos.le o.δ_mono (xCut hβ x₀ y₀ z).1 (xCut hβ x₀ y₀ z).2 := by
  have hv := xCut_mem hβ x₀ y₀ z
  ext1 t
  rw [avgCurve_apply hv.1 hv.2]
  exact congrArg Prod.snd ((winMap_xCut hβ x₀ y₀ z _).trans (winFun_zero_eq_midVal hβ hv t))

lemma muMean_eq (z : XDot D o hβ) : muMean hβ x₀ y₀ z =
    avgShift o.δ o.δ_pos.le o.δ_mono (xCut hβ x₀ y₀ z).1 (xCut hβ x₀ y₀ z).2 := by
  have hv := xCut_mem hβ x₀ y₀ z
  rw [avgShift_eq hv.1 hv.2, muMean]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact congrArg Prod.fst ((winMap_xCut hβ x₀ y₀ z _).trans (winFun_zero_eq_midVal hβ hv t))

/-- **Other decorations**: `μ` is rotated (blueprint 9.2). -/
lemma muLoop_change (z : XDot D o hβ) : muLoop hβ x₁ y₁ z = rotateLoop (x₁ -ᵥ x₀) (muLoop hβ x₀ y₀ z) := by
  ext1 t
  exact congrArg Prod.snd (winMap_change hβ x₀ x₁ y₀ y₁ z _)

/-- The mean does not change. -/
lemma muMean_change (z : XDot D o hβ) : muMean hβ x₁ y₁ z = muMean hβ x₀ y₀ z := by
  obtain ⟨τ, hτ⟩ := coeCircle_surj (x₁ -ᵥ x₀)
  have h1 : ∀ t : ℝ, (midMap hβ x₁ y₁ z (t : S1)).1 = (midMap hβ x₀ y₀ z ((t - τ : ℝ) : S1)).1 := fun t => by
    rw [AddCircle.coe_sub, hτ]
    exact congrArg Prod.fst (winMap_change hβ x₀ x₁ y₀ y₁ z _)
  have hp : Periodic (fun t : ℝ => (midMap hβ x₀ y₀ z (t : S1)).1) 1 := fun t => by simp only [coeCircle_add_one]
  rw [muMean, muMean]
  simp only [h1]
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => (midMap hβ x₀ y₀ z (t : S1)).1)]
  have h2 := hp.intervalIntegral_add_eq (0 - τ) 0
  rw [zero_add] at h2
  rw [← h2]
  congr 1; ring

/-- The middle loop of `⊕̄(r, q + h)`: `μ = γ₀(k · + m) + e`. -/
lemma muLoop_gluedPt {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) {r : Ico (0 : ℝ) 1} {p : (zdSc o) 0}
    (h : (r, zdLift hγ₀ x₀ y₀ p) ∈ vPos D o) : muLoop hβ x₀ y₀ (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ p)) =
      coveredLoop (orbitLoop hγ₀) o.k (p.1.2.2.1 : S1) +
        avgCurve o.δ o.δ_pos.le o.δ_mono (parGl o.T ((r : ℝ), p.1)) p.2 := by
  have hα := parGl_mem ⟨mem_parOpen hγ₀ x₀ y₀ h.1, h.2⟩
  ext1 t
  refine (congrArg Prod.snd (winMap_gluedPt hβ x₀ y₀ hγ₀ h (⟨0, by norm_num⟩, t))).trans ?_
  simp only
  rw [winFun_zero_eq_midVal hβ (v := ((parGl o.T ((r : ℝ), p.1), p.2) : (xSc o) 0)) hα, ContinuousMap.add_apply,
    avgCurve_apply hα.1 hα.2]
  change γ₀ (o.k • t + _) + _ = γ₀ ((o.k : ℤ) • t + _) + _
  rw [natCast_zsmul]

/-- The mean of the first component for `⊕̄(r, q + h)`: `½ T R + c^x + ε₁`. -/
lemma muMean_gluedPt {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) {r : Ico (0 : ℝ) 1} {p : (zdSc o) 0}
    (h : (r, zdLift hγ₀ x₀ y₀ p) ∈ vPos D o) : muMean hβ x₀ y₀ (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ p)) =
      1 / 2 * (o.T * glLength (parGl o.T ((r : ℝ), p.1))) + p.1.1 +
        avgShift o.δ o.δ_pos.le o.δ_mono (parGl o.T ((r : ℝ), p.1)) p.2 := by
  have hα := parGl_mem ⟨mem_parOpen hγ₀ x₀ y₀ h.1, h.2⟩
  have e : ∀ t : ℝ, (midMap hβ x₀ y₀ (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ p)) (t : S1)).1 =
      1 / 2 * (o.T * glLength (parGl o.T ((r : ℝ), p.1))) + p.1.1 + (midVal hα.1 hα.2 p.2 (t : S1)).1 := fun t => by
    refine (congrArg Prod.fst (winMap_gluedPt hβ x₀ y₀ hγ₀ h (⟨0, by norm_num⟩, (t : S1)))).trans ?_
    simp only
    rw [winFun_zero_eq_midVal hβ (v := ((parGl o.T ((r : ℝ), p.1), p.2) : (xSc o) 0)) hα]
    change o.T * (glLength _ / 2 + 0) + p.1.1 + _ = _
    simp only
    ring
  have h2 : Continuous fun t : ℝ => (midVal hα.1 hα.2 p.2 (t : S1)).1 :=
    continuous_fst.comp ((continuous_midVal hα.1 hα.2 p.2).comp continuous_coeCircle)
  rw [muMean]
  simp only [e]
  rw [intervalIntegral.integral_add intervalIntegrable_const (h2.intervalIntegrable _ _), ← avgShift_eq hα.1 hα.2]
  simp

end Middle

/-! ## 2. The coordinates of the standard maps with a given gluing parameter -/

section Coordinates

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

variable (o) in
/-- The coordinates `(c, c + T R - φ(r), m, ϑ)`, `R = φ(|α|)`. -/
def avPt (r : ℝ) (α : ℂ) (c m ϑ : ℝ) : W4 := (c, c + o.T * glLength α - expProfile r, m, ϑ)

lemma parQ_avPt (r : ℝ) (α : ℂ) (c m ϑ : ℝ) : parQ o.T (r, avPt o r α c m ϑ) = (glLength α, c, m, ϑ) := by
  have : (expProfile r + (c + o.T * glLength α - expProfile r - c)) / o.T = glLength α := by
    have := o.T_pos.ne'
    field_simp; ring
  exact Prod.ext this rfl

lemma parGl_avPt {r : ℝ} (hr : 0 < r) {α : ℂ} (hα : α ≠ 0) {c m ϑ : ℝ} (hϑ : (ϑ : S1) = (glTwist α : S1)) :
    parGl o.T (r, avPt o r α c m ϑ) = α := by
  have h := (eq_orbitRho o.T_pos hr (norm_pos_iff.2 hα) (c := c + o.T * glLength α - expProfile r - c) (by
    rw [glLength]; ring)).2
  change orbitGluing o.T r (c + o.T * glLength α - expProfile r - c) ϑ = α
  rw [orbitGluing, ← h]
  refine Eq.trans ?_ (eq_mul_cis_glTwist α).symm
  rw [← hϑ, ← AddCircle.coe_neg, cis_coe]
  congr 2; push_cast; ring

/-- **All `(r, p + h)` lie in `V`**, if `p` has the coordinates `avPt`. -/
lemma avPt_mem_vPos (r : Ioo (0 : ℝ) 1) {α : ℂ} (hα : α ≠ 0 ∧ ‖α‖ < 1 / 4) (c m ϑ : ℝ) (w : (WeightedOrbit.sc o) 0) :
    ((⟨r, r.2.1.le, r.2.2⟩ : Ico (0 : ℝ) 1), zdLift hγ₀ x₀ y₀ (avPt o r α c m ϑ, w)) ∈ vPos D o := by
  refine ⟨(mem_vSet_iff_exists (r := ⟨r, r.2.1.le, r.2.2⟩) r.2.1 _).2 ⟨‖α‖, ⟨norm_pos_iff.2 hα.1, hα.2⟩, ?_⟩, r.2.1⟩
  rw [zdC_zdLift]
  change o.T * glLength α = expProfile r + (c + o.T * glLength α - expProfile r - c)
  ring

/-- **Their gluing parameter is `a`.** -/
lemma aBar_avPt (r : Ioo (0 : ℝ) 1) {a : D.GluePar} (ha : a.abs ≠ 0) (c m : ℝ) {ϑ : ℝ}
    (hϑ : (ϑ : S1) = (glTwist (GluePar.coord x₀ y₀ a) : S1)) (w : (WeightedOrbit.sc o) 0) :
    aBar ((⟨r, r.2.1.le, r.2.2⟩ : Ico (0 : ℝ) 1), zdLift hγ₀ x₀ y₀ (avPt o r (GluePar.coord x₀ y₀ a) c m ϑ, w)) = a := by
  refine coord_injective x₀ y₀ ?_
  rw [coord_aBar_zdLift hγ₀ x₀ y₀ (avPt_mem_vPos hγ₀ x₀ y₀ r (coord_mem x₀ y₀ ha) c m ϑ w).1]
  exact parGl_avPt r.2.1 (coord_mem x₀ y₀ ha).1 hϑ

end Coordinates

/-! ## 3. The map `A_Φ` -/

section Map

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec)

lemma stdOf_zdLift (p : (zdSc o) 0) : stdOf (zdLift hγ₀ x₀ y₀ p) = stdLift hγ₀ x₀ y₀ p.1 :=
  congrArg Prod.fst ((zdCoord x₀ y₀).apply_symm_apply (stdLift hγ₀ x₀ y₀ p.1, p.2))

/-- `A_Φ(r, (a, w))`, for the decorations `x̂₀`, `ŷ₀`. -/
def aPhiDec (z : XD D o hβ) : StdMaps D o.toEmbeddedOrbit :=
  xi hγ₀ x₀ y₀ (muMean hβ x₀ y₀ z.2 - 1 / 2 * (o.T * expProfile (XDot.par hβ z.2).abs),
    muMean hβ x₀ y₀ z.2 - 1 / 2 * (o.T * expProfile (XDot.par hβ z.2).abs) + o.T * expProfile (XDot.par hβ z.2).abs -
      expProfile z.1,
    loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2), (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1))

/-- **The averaged standard map** `A_Φ : W → S_γ` (Notes II, Definition 3.43): `A_Φ(0, q + h) = q`, and for `r > 0`
`A_Φ(r, (a, w)) = Ξ(c^x, c^y, m, ϑ)`, `c^x = ∮ b(R/2, t) dt - ½ T R`, `c^y = c^x + T R - φ(r)`, `m = d(μ)`, `ϑ` the angle of `a`.
Only the values on `W` have a meaning. -/
def aPhi (y : YD D o hβ) : StdMaps D o.toEmbeddedOrbit :=
  Sum.elim stdOf (aPhiDec hβ hγ₀ A (Classical.arbitrary _) (Classical.arbitrary _)) y

@[simp] lemma aPhi_node (u : ZD D o) : aPhi hβ hγ₀ A (YD.node hβ u) = stdOf u := rfl

/-- **On `W` the decorations do not matter** (Lemma 3.39, Definition 3.43). -/
theorem aPhi_glued_dec {z : XD D o hβ} (h : YD.glued hβ z ∈ wSet hβ hγ₀ A) :
    aPhi hβ hγ₀ A (YD.glued hβ z) = aPhiDec hβ hγ₀ A x₀ y₀ z := by
  have key : ∀ (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec), aPhiDec hβ hγ₀ A x₁ y₁ z = aPhiDec hβ hγ₀ A x₀ y₀ z := by
    intro x₀ x₁ y₀ y₁
    have h1 := muLoop_mem hβ x₀ y₀ hγ₀ A ((mem_wSet_glued_iff hβ hγ₀ A x₀ y₀ z).1 h)
    rw [aPhiDec, aPhiDec, xi_change_dec hγ₀ x₀ x₁ y₀ y₁, muMean_change hβ x₀ x₁ y₀ y₁, muLoop_change hβ x₀ x₁ y₀ y₁,
      loopAverage_rotate h1, coe_glTwist_coord_change x₀ x₁ y₀ y₁ (XDot.abs_ne hβ z.2), natCast_zsmul, sub_add_cancel,
      add_neg_cancel_right]
  exact key _ _ _ _

/-- `A_Φ` in real coordinates. -/
lemma aPhiDec_eq (z : XD D o hβ) {m ϑ : ℝ} (hm : (m : S1) = loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2))
    (hϑ : (ϑ : S1) = (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1)) : aPhiDec hβ hγ₀ A x₀ y₀ z =
      stdLift hγ₀ x₀ y₀ (avPt o z.1 (GluePar.coord x₀ y₀ (XDot.par hβ z.2))
        (muMean hβ x₀ y₀ z.2 - 1 / 2 * (o.T * expProfile (XDot.par hβ z.2).abs)) m ϑ) := by
  rw [aPhiDec, ← hm, ← hϑ, stdLift, avPt, glLength_coord]

/-- **`a(r, A_Φ(y) + h) = a(y)`**, and `(r, A_Φ(y) + h) ∈ V`, for all `h`: here `r = r̄(y)`, and an element `u ∈ Z_D` is of the form
`A_Φ(y) + h` if its standard map is `A_Φ(y)` (blueprint 9.7). -/
theorem aBar_of_stdOf_eq_aPhi (y : YD D o hβ) {u : ZD D o} (hu : stdOf u = aPhi hβ hγ₀ A y) :
    (rBarY hβ y, u) ∈ vSet D o ∧ aBar (rBarY hβ y, u) = aBarY hβ y := by
  induction y using YD.ind with
  | h0 u₀ =>
    have h1 : (rBarY hβ (YD.node hβ u₀), u) ∈ vSet D o := zero_mem_vSet rfl u
    refine ⟨h1, ?_⟩
    rw [aBar_of_mem h1]
    exact GluePar.mk_eq_mk.2 ⟨Subtype.ext ((orbitRho_eq_zero_iff (lengthDomain_subset_rhoDomain o.T_pos h1)).2 rfl), Or.inl
      ((orbitRho_eq_zero_iff (lengthDomain_subset_rhoDomain o.T_pos h1)).2 rfl)⟩
  | h1 z =>
    set x₀ : D.X.Dec := Classical.arbitrary _
    set y₀ : D.Y.Dec := Classical.arbitrary _
    obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u
    obtain ⟨m, hm⟩ := coeCircle_surj (loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2))
    rw [stdOf_zdLift] at hu
    have h2 := hu.trans (aPhiDec_eq hβ hγ₀ A x₀ y₀ z hm rfl)
    have h3 : zdLift hγ₀ x₀ y₀ (p, w) = zdLift hγ₀ x₀ y₀ (avPt o z.1 (GluePar.coord x₀ y₀ (XDot.par hβ z.2))
        (muMean hβ x₀ y₀ z.2 - 1 / 2 * (o.T * expProfile (XDot.par hβ z.2).abs)) m
        (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2))), w) := by
      rw [zdLift, zdLift]; exact congrArg (fun q => (zdCoord x₀ y₀).symm (q, w)) h2
    rw [h3]
    have ha := XDot.abs_ne hβ z.2
    exact ⟨(avPt_mem_vPos hγ₀ x₀ y₀ z.1 (coord_mem x₀ y₀ ha) _ _ _ w).1, aBar_avPt hγ₀ x₀ y₀ z.1 ha _ _ rfl w⟩

/-- **`A_Φ(⊕̄(r, q + h))` in the coordinates** (blueprint 9.9), for `r > 0`: `(c^x + ε₁, c^y + ε₁, d(γ₀(k · + m) + e), ϑ)`,
`ε₁ = avgShift`, `e = avgCurve`. -/
theorem aPhi_glueBar_eq {r : Ico (0 : ℝ) 1} {p : (zdSc o) 0} (h : (r, zdLift hγ₀ x₀ y₀ p) ∈ vPos D o)
    (hW : (r, zdLift hγ₀ x₀ y₀ p) ∈ uSet hβ hγ₀ A) : aPhi hβ hγ₀ A (glueBar hβ (r, zdLift hγ₀ x₀ y₀ p)) =
      xi hγ₀ x₀ y₀ (p.1.1 + avgShift o.δ o.δ_pos.le o.δ_mono (parGl o.T ((r : ℝ), p.1)) p.2,
        p.1.2.1 + avgShift o.δ o.δ_pos.le o.δ_mono (parGl o.T ((r : ℝ), p.1)) p.2,
        loopAverage A.toFun o.k (coveredLoop (orbitLoop hγ₀) o.k (p.1.2.2.1 : S1) +
          avgCurve o.δ o.δ_pos.le o.δ_mono (parGl o.T ((r : ℝ), p.1)) p.2), (p.1.2.2.2 : S1)) := by
  have h1 : YD.glued hβ (gluePos hβ (r, zdLift hγ₀ x₀ y₀ p)) ∈ wSet hβ hγ₀ A := by
    rw [← glueBar_glued hβ h.2]; exact hW.2
  have e1 : GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ p)) = parGl o.T ((r : ℝ), p.1) := coord_aBar_zdLift hγ₀ x₀ y₀ h.1
  have e2 : (parQ o.T ((r : ℝ), p.1)).1 = glLength (parGl o.T ((r : ℝ), p.1)) := by
    rw [← expProfile_aBar_zdLift hγ₀ x₀ y₀ h, ← e1, glLength_coord]
  have e3 : (glTwist (parGl o.T ((r : ℝ), p.1)) : S1) = (p.1.2.2.2 : S1) := by
    rw [← e1]; exact coe_glTwist_aBar hγ₀ x₀ y₀ h
  have e4 : o.T * glLength (parGl o.T ((r : ℝ), p.1)) = expProfile r + (p.1.2.1 - p.1.1) := by
    rw [← e2]; exact mul_div_cancel₀ _ o.T_pos.ne'
  have e5 : expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs = glLength (parGl o.T ((r : ℝ), p.1)) := by
    rw [← e1, glLength_coord]
  rw [glueBar_glued hβ h.2, aPhi_glued_dec hβ hγ₀ A x₀ y₀ h1]
  have e6 : XDot.par hβ (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ p)) = aBar (r, zdLift hγ₀ x₀ y₀ p) := par_gluedPt hβ h
  have e7 : ((posPart r : Ioo (0 : ℝ) 1) : ℝ) = r := coe_posPart h.2
  rw [aPhiDec]
  simp only [gluePos]
  rw [e6, e7, e5, e1, muMean_gluedPt hβ x₀ y₀ hγ₀ h, muLoop_gluedPt hβ x₀ y₀ hγ₀ h, e3, e4]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring

/-- **Exercise 9**: `A_Φ(⊕̄(r, q)) = q` for a standard map `q`, with the coordinates `p`. -/
theorem aPhi_glueBar_std {r : Ico (0 : ℝ) 1} {p : W4} (h : (r, zdLift hγ₀ x₀ y₀ (p, 0)) ∈ vSet D o) :
    (r, zdLift hγ₀ x₀ y₀ (p, 0)) ∈ uSet hβ hγ₀ A ∧
      aPhi hβ hγ₀ A (glueBar hβ (r, zdLift hγ₀ x₀ y₀ (p, 0))) = stdLift hγ₀ x₀ y₀ p := by
  rcases r.2.1.eq_or_lt with h0 | h0
  · refine ⟨zero_mem_uSet hβ hγ₀ A h0.symm _, ?_⟩
    rw [glueBar_node hβ h0.symm, aPhi_node, stdOf_zdLift]
  · obtain ⟨ε, hε, h1⟩ := exists_small_mem_uSet hβ hγ₀ A x₀ y₀
    have hU := h1 r (p, 0) ⟨h, h0⟩ fun s _ t => by
      have h2 := winFun_add (o := o) (β := β) (parGl o.T ((r : ℝ), p)) 0 0 s t
      rw [add_zero, left_eq_add] at h2
      rw [h2, norm_zero]; exact hε
    refine ⟨hU, ?_⟩
    have hα := parGl_mem ⟨mem_parOpen hγ₀ x₀ y₀ h, h0⟩
    have v0 : ∀ t, midVal hα.1 hα.2 (0 : (WeightedOrbit.sc o) 0) t = 0 := fun t => by
      have h2 := winFun_add (o := o) (β := β) (parGl o.T ((r : ℝ), p)) 0 0 0 t
      rw [add_zero, left_eq_add] at h2
      rw [← h2]
      exact (winFun_zero_eq_midVal hβ (v := ((parGl o.T ((r : ℝ), p), 0) : (xSc o) 0)) hα t).symm
    have e1 : avgShift o.δ o.δ_pos.le o.δ_mono (parGl o.T ((r : ℝ), p)) (0 : (WeightedOrbit.sc o) 0) = 0 := by
      rw [avgShift_eq hα.1 hα.2]; simp [v0]
    have e2 : avgCurve o.δ o.δ_pos.le o.δ_mono (parGl o.T ((r : ℝ), p)) (0 : (WeightedOrbit.sc o) 0) = 0 := by
      ext1 t; rw [avgCurve_apply hα.1 hα.2, v0]; rfl
    rw [aPhi_glueBar_eq hβ hγ₀ A x₀ y₀ ⟨h, h0⟩ hU, e1, e2, add_zero, add_zero, add_zero, A.loopAverage_coveredLoop]
    rfl

end Map

/-! ## 4. Sc-smoothness -/

section Smooth

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- **The mean of `b` is sc-smooth.** -/
theorem isScSmoothMap_muMean : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const ℝ))
    (fun z => muMean hβ x₀ y₀ z.2) := by
  have h1 : IsScSmooth (E := xSc o) (F := ScBanach.const ℝ) (xDom o)
      fun v => avgShift o.δ o.δ_pos.le o.δ_mono v.1 v.2 :=
    isScSmooth_avgShift (Orbit.isScDomain_of_isOpen isOpen_xDom) ((fstSc _ _).isScSmooth (Orbit.isScDomain_of_isOpen isOpen_xDom))
      (fun v hv => hv.2) ((sndSc _ _).isScSmooth (Orbit.isScDomain_of_isOpen isOpen_xDom))
  have hv : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (xSc o)) (fun z => xCut hβ x₀ y₀ z.2) :=
    IsScSmoothOn.comp (isScSmoothMap_xCut hβ x₀ y₀) (isScSmoothMap_snd _ _) (mapsTo_univ _ _)
  exact (IsScSmoothOn.comp (isScSmoothOn_sc isOpen_xDom h1) hv fun z _ => xCut_mem hβ x₀ y₀ z.2).congr
    fun z _ => (muMean_eq hβ x₀ y₀ z.2).symm

/-- **The phase `d(μ)` is sc-smooth**: near every point with `μ ∈ 𝒞` it has an sc-smooth real representative. -/
theorem exists_phase_lift {z₀ : XD D o hβ} (h₀ : muLoop hβ x₀ y₀ z₀.2 ∈ degreeLoops A.toFun A.domain o.k) :
    ∃ (U : Set (XD D o hβ)) (m : XD D o hβ → ℝ), IsOpen U ∧ z₀ ∈ U ∧
      (xPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const ℝ)) m U ∧
      ∀ z ∈ U, (m z : S1) = loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2) := by
  set w₀ := muLoop hβ x₀ y₀ z₀.2
  set c := chartAt ℝ (loopAverage A.toFun o.k w₀)
  have hd := isOpen_degreeLoops A.isOpen_domain A.continuousOn o.k
  have hL := contMDiffOn_loopAverage A.isOpen_domain A.contMDiffOn o.k
  set O₁ : Set C(S1, RN N) := degreeLoops A.toFun A.domain o.k ∩ loopAverage A.toFun o.k ⁻¹' c.source
  have hO₁ : IsOpen O₁ := hL.continuousOn.isOpen_inter_preimage hd c.open_source
  have hf : ContDiffOn ℝ ∞ (fun w => c (loopAverage A.toFun o.k w)) O₁ := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_chart.comp (hL.mono inter_subset_left) fun w hw => hw.2
  let S : C(S1, Option (Fin N) → ℝ) →L[ℝ] C(S1, RN N) := (tgtMap N).compLeftContinuous ℝ S1
  set O₂ : Set (ℂ × C(S1, Option (Fin N) → ℝ)) := (fun x => S x.2) ⁻¹' O₁
  have hO₂ : IsOpen O₂ := hO₁.preimage (S.continuous.comp continuous_snd)
  have hG : ContDiffOn ℝ ∞ (fun x : ℂ × C(S1, Option (Fin N) → ℝ) => c (loopAverage A.toFun o.k (S x.2))) O₂ :=
    hf.comp (S.contDiff.comp contDiff_snd).contDiffOn fun _ hx => hx
  let V : Set ((xSc o) 0) := xDom o ∩ (fun v => avgCurve o.δ o.δ_pos.le o.δ_mono v.1 v.2) ⁻¹' O₁
  have hV : IsOpen V := (continuousOn_avgCurve_comp (S := xDom o) (f := fun v : (xSc o) 0 => v.1) (g := fun v => v.2)
    continuous_fst.continuousOn continuous_snd.continuousOn fun v hv => hv.2).isOpen_inter_preimage isOpen_xDom hO₁
  have hVd : IsScDomain (xSc o) V := Orbit.isScDomain_of_isOpen hV
  have g1 : IsScSmooth (E := xSc o) (F := ScBanach.const ℂ) V fun v => v.1 := (fstSc _ _).isScSmooth hVd
  have g2 : IsScSmooth (E := xSc o) (F := pairSc 3 o.δ o.δ_pos.le o.δ_mono (Option (Fin N))) V
      fun v => unswapSc N o.δ o.δ_pos.le o.δ_mono 0 v.2 :=
    ((unswapSc N o.δ o.δ_pos.le o.δ_mono).comp (sndSc _ _)).isScSmooth hVd
  have g3 : IsScSmooth (E := xSc o) (F := vecSc (Option (Fin N)) loopSc) V fun v =>
      midLoop 3 o.δ o.δ_pos.le o.δ_mono (by norm_num) (Option (Fin N)) v.1 0 (unswapSc N o.δ o.δ_pos.le o.δ_mono 0 v.2) :=
    isScSmooth_family_comp hVd Metric.isOpen_ball (fun n => isScFam_midLoop _ n) g1 g2 fun v hv => by
      simpa using hv.1.2.trans (by norm_num)
  have g4 := isScSmooth_loop_functional hO₂ hG hVd g1 g3 fun v hv => hv.2
  have hv : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (xSc o)) (fun z => xCut hβ x₀ y₀ z.2) :=
    IsScSmoothOn.comp (isScSmoothMap_xCut hβ x₀ y₀) (isScSmoothMap_snd _ _) (mapsTo_univ _ _)
  have hU := hV.preimage (continuousOn_univ.1 hv.continuousOn)
  refine ⟨_, fun z => c (loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2)), hU, ⟨xCut_mem hβ x₀ y₀ z₀.2, ?_⟩, ?_, fun z hz => ?_⟩
  · change avgCurve _ _ _ _ _ ∈ O₁
    rw [← muLoop_eq hβ x₀ y₀ z₀.2]
    exact ⟨h₀, mem_chart_source ℝ (loopAverage A.toFun o.k w₀)⟩
  · refine (IsScSmoothOn.comp (isScSmoothOn_sc hV g4) (hv.mono hU (subset_univ _)) fun z hz => hz).congr fun z _ => ?_
    simp only [comp_apply]
    rw [muLoop_eq hβ x₀ y₀ z.2]
    rfl
  · have h1 : muLoop hβ x₀ y₀ z.2 ∈ O₁ := by rw [muLoop_eq hβ x₀ y₀ z.2]; exact hz.2
    exact coe_chart_apply (chart_mem_atlas ℝ _) h1.2

/-- **The coordinates of `A_Φ` are sc-smooth near the points of `X ∩ W`** (blueprint 9.10). -/
theorem exists_avPar {z₀ : XD D o hβ} (h₀ : YD.glued hβ z₀ ∈ wSet hβ hγ₀ A) :
    ∃ (U : Set (XD D o hβ)) (P : XD D o hβ → W4), IsOpen U ∧ z₀ ∈ U ∧
      (xPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const W4)) P U ∧
      ∀ z ∈ U, ∃ m ϑ : ℝ, (m : S1) = loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2) ∧
        (ϑ : S1) = (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1) ∧
        P z = avPt o z.1 (GluePar.coord x₀ y₀ (XDot.par hβ z.2))
          (muMean hβ x₀ y₀ z.2 - 1 / 2 * (o.T * expProfile (XDot.par hβ z.2).abs)) m ϑ := by
  obtain ⟨U₁, m, hU₁, h1, hm, hm'⟩ := exists_phase_lift hβ hγ₀ A x₀ y₀ (z₀ := z₀)
    (muLoop_mem hβ x₀ y₀ hγ₀ A ((mem_wSet_glued_iff hβ hγ₀ A x₀ y₀ z₀).1 h₀))
  obtain ⟨O, θ, hO, h0, hne, hθ, hθ'⟩ := exists_twist_branch (xCut_mem hβ x₀ y₀ z₀.2).1
  have hr : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const ℝ)) (fun z => (z.1 : ℝ)) :=
    IsScSmoothOn.comp isScSmoothMap_ioo_val (isScSmoothMap_fst _ _) (mapsTo_univ _ _)
  have hv : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (xSc o)) (fun z => xCut hβ x₀ y₀ z.2) :=
    IsScSmoothOn.comp (isScSmoothMap_xCut hβ x₀ y₀) (isScSmoothMap_snd _ _) (mapsTo_univ _ _)
  have hα : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const ℂ))
      (fun z => (xCut hβ x₀ y₀ z.2).1) := IsScSmoothOn.comp isScSmoothMap_sc_fst hv (mapsTo_univ _ _)
  have hb := isScSmoothMap_muMean (o := o) hβ x₀ y₀
  set U₂ : Set (XD D o hβ) := U₁ ∩ (fun z => (xCut hβ x₀ y₀ z.2).1) ⁻¹' O
  have hU₂ : IsOpen U₂ := hU₁.inter (hO.preimage (continuousOn_univ.1 hα.continuousOn))
  have p1 : (xPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const (ℝ × ℂ)))
      (fun z => ((z.1 : ℝ), (xCut hβ x₀ y₀ z.2).1)) U₂ :=
    IsScSmoothOn.comp (isScSmoothMap_op (constProdOp ℝ ℂ)) (isScSmoothOn_sc_pair (hr.mono hU₂ (subset_univ _))
      (hα.mono hU₂ (subset_univ _))) (mapsTo_univ _ _)
  have p2 : (xPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const (ℝ × ℝ)))
      (fun z => (muMean hβ x₀ y₀ z.2, m z)) U₂ :=
    IsScSmoothOn.comp (isScSmoothMap_op (constProdOp ℝ ℝ)) (isScSmoothOn_sc_pair (hb.mono hU₂ (subset_univ _))
      (hm.mono hU₂ inter_subset_left)) (mapsTo_univ _ _)
  have p3 : (xPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const ((ℝ × ℂ) × (ℝ × ℝ))))
      (fun z => (((z.1 : ℝ), (xCut hβ x₀ y₀ z.2).1), (muMean hβ x₀ y₀ z.2, m z))) U₂ :=
    IsScSmoothOn.comp (isScSmoothMap_op (constProdOp (ℝ × ℂ) (ℝ × ℝ))) (isScSmoothOn_sc_pair p1 p2) (mapsTo_univ _ _)
  set O' : Set ((ℝ × ℂ) × (ℝ × ℝ)) := (Ioi 0 ×ˢ O) ×ˢ univ
  have hO' : IsOpen O' := (isOpen_Ioi.prod hO).prod isOpen_univ
  have hl : ContDiffOn ℝ ∞ (fun q : (ℝ × ℂ) × (ℝ × ℝ) => glLength q.1.2) O' := by
    have h1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℂ) × (ℝ × ℝ) => ‖q.1.2‖) O' := fun q hq =>
      ((contDiffAt_norm ℝ (hne q.1.2 hq.1.2)).comp q (contDiffAt_snd.comp q contDiffAt_fst)).contDiffWithinAt
    exact contDiffOn_expProfile.comp h1 fun q hq => norm_pos_iff.2 (hne q.1.2 hq.1.2)
  have he : ContDiffOn ℝ ∞ (fun q : (ℝ × ℂ) × (ℝ × ℝ) => expProfile q.1.1) O' :=
    contDiffOn_expProfile.comp (contDiff_fst.comp contDiff_fst).contDiffOn fun q hq => hq.1.1
  have ht : ContDiffOn ℝ ∞ (fun q : (ℝ × ℂ) × (ℝ × ℝ) => θ q.1.2) O' :=
    hθ.comp (contDiff_snd.comp contDiff_fst).contDiffOn fun q hq => hq.1.2
  have hc : ContDiffOn ℝ ∞ (fun q : (ℝ × ℂ) × (ℝ × ℝ) => q.2.1 - 1 / 2 * (o.T * glLength q.1.2)) O' :=
    (contDiff_fst.comp contDiff_snd).contDiffOn.sub (contDiffOn_const.mul (contDiffOn_const.mul hl))
  have hp : ContDiffOn ℝ ∞ (fun q : (ℝ × ℂ) × (ℝ × ℝ) =>
      avPt o q.1.1 q.1.2 (q.2.1 - 1 / 2 * (o.T * glLength q.1.2)) q.2.2 (θ q.1.2)) O' :=
    hc.prodMk (((hc.add (contDiffOn_const.mul hl)).sub he).prodMk ((contDiff_snd.comp contDiff_snd).contDiffOn.prodMk ht))
  refine ⟨U₂, _, hU₂, ⟨h1, h0⟩, IsScSmoothOn.comp (isScSmoothOn_const_const hO' hp) p3 fun z hz =>
    ⟨⟨z.1.2.1, hz.2⟩, mem_univ _⟩, fun z hz => ⟨m z, θ (xCut hβ x₀ y₀ z.2).1, hm' z hz.1, hθ' _ hz.2, ?_⟩⟩
  have e : expProfile (XDot.par hβ z.2).abs = glLength (xCut hβ x₀ y₀ z.2).1 := (glLength_coord x₀ y₀ _).symm
  rw [e]; rfl

/-- **`A_Φ` near the points with `r = 0`**: where the middle curve is small, `A_Φ(⊕̄(r, u))` is the standard map of the element
`coreZD r u` of `CoretractionDescent`. -/
theorem aPhi_glueBar_core {ε : ℝ} (hε : A.GoodRadius ε) {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ uSet hβ hγ₀ A)
    (hs : q ∈ coreZSmall D hγ₀ ε) : aPhi hβ hγ₀ A (glueBar hβ q) = stdOf (coreZD hγ₀ hβ hε q.1 q.2) := by
  obtain ⟨r, u⟩ := q
  rcases r.2.1.eq_or_lt with h0 | h0
  · rw [glueBar_node hβ h0.symm, aPhi_node]
    change stdOf u = stdOf (coreZD hγ₀ hβ hε r u)
    rw [← h0, coreZD_zero]
  · set x₀ : D.X.Dec := Classical.arbitrary _
    set y₀ : D.Y.Dec := Classical.arbitrary _
    obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u
    have hs' := (mem_coreZSmall_iff hγ₀ hβ x₀ y₀ r p w).1 hs
    rw [aPhi_glueBar_eq hβ hγ₀ A x₀ y₀ ⟨hq.1, h0⟩ hq]
    change _ = stdOf (coreZD hγ₀ hβ hε r (zdLift hγ₀ x₀ y₀ (p, w)))
    rw [coreZD_zdLift hγ₀ hβ hε x₀ y₀ r.2.1 ((mem_vSet_zdLift_iff hγ₀ x₀ y₀ r p w).1 hq.1), stdOf_zdLift]
    have e1 := loopAverage_eq_add_phaseShift hε o.k (p.2.2.1 : S1) (e := avgCurve o.δ o.δ_pos.le o.δ_mono
      (parGl o.T ((r : ℝ), p)) w) fun t => (ContinuousMap.norm_coe_le_norm _ t).trans hs'.2.le
    simp only
    rw [e1]
    refine congrArg (xi hγ₀ x₀ y₀) (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
    exact (AddCircle.coe_add (1 : ℝ) p.2.2.1 _).symm

/-- **Proposition 3.46: `A_Φ ∘ ⊕̄ : 𝒰 → S_γ` is sc-smooth**, the points with `r = 0` included. -/
theorem isScSmoothOn_aPhi_glueBar : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (stdPolyfold D o.toEmbeddedOrbit)
    (fun q => aPhi hβ hγ₀ A (glueBar hβ q)) (uSet hβ hγ₀ A) := by
  refine IsScSmoothOn.of_locally (isOpen_uSet hβ hγ₀ A) fun q₀ hq₀ => ?_
  rcases q₀.1.2.1.eq_or_lt with h0 | h0
  · obtain ⟨ε, hε⟩ := A.exists_goodRadius
    have hO := (isOpen_uSet (D := D) hβ hγ₀ A).inter (isOpen_coreZSmall (D := D) (ε := ε) hγ₀ hβ)
    refine ⟨_, hO, ⟨hq₀, ?_⟩, inter_subset_left, ?_⟩
    · obtain ⟨⟨p, w⟩, e⟩ := zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) q₀.2
      have h1 : (q₀.1, zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (p, w)) ∈ coreZSmall D hγ₀ ε := by
        refine (mem_coreZSmall_iff hγ₀ hβ _ _ q₀.1 p w).2 ?_
        rw [← h0]; exact zero_mem_coreSmall hε o.T_pos p w
      rwa [e] at h1
    · exact (IsScSmoothOn.comp isScSmoothMap_stdOf ((isScSmoothOn_coreZD hγ₀ hβ hε).mono hO fun q hq => hq.1.1)
        (mapsTo_univ _ _)).congr fun q hq => (aPhi_glueBar_core hβ hγ₀ A hε hq.1 hq.2).symm
  · let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    have h1 : YD.glued hβ (gluePos hβ q₀) ∈ wSet hβ hγ₀ A := by rw [← glueBar_glued hβ h0]; exact hq₀.2
    obtain ⟨U, P, hU, h2, hP, hP'⟩ := exists_avPar hβ hγ₀ A x₀ y₀ h1
    have hg := isScSmoothOn_gluePos (D := D) (o := o) hβ
    have hO := (isOpen_uSet (D := D) hβ hγ₀ A).inter (hg.continuousOn.isOpen_inter_preimage isOpen_vPos hU)
    refine ⟨_, hO, ⟨hq₀, ⟨hq₀.1, h0⟩, h2⟩, inter_subset_left, ?_⟩
    have h3 := IsScSmoothOn.comp hP (hg.mono hO fun q hq => hq.2.1) fun q hq => hq.2.2
    have h4 : (scPolyfold (ScBanach.const W4)).IsScSmoothOn (stdPolyfold D o.toEmbeddedOrbit) (stdLift hγ₀ x₀ y₀) univ :=
      isScSmoothOn_of_const (W := W4) isOpen_univ (contMDiff_stdLift hγ₀ x₀ y₀).contMDiffOn
    refine (IsScSmoothOn.comp h4 h3 (mapsTo_univ _ _)).congr fun q hq => ?_
    obtain ⟨m, ϑ, hm, hϑ, e⟩ := hP' _ hq.2.2
    have h5 : YD.glued hβ (gluePos hβ q) ∈ wSet hβ hγ₀ A := by rw [← glueBar_glued hβ hq.2.1.2]; exact hq.1.2
    rw [glueBar_glued hβ hq.2.1.2, aPhi_glued_dec hβ hγ₀ A x₀ y₀ h5, aPhiDec_eq hβ hγ₀ A x₀ y₀ _ hm hϑ, ← e]
    rfl

end Smooth

end SFT

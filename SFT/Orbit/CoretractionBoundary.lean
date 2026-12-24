import SFT.Orbit.AveragingMap

/-!
# The second coretraction `K : W → V`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.5: Aim 3.52, (3.43), (3.44), Theorem 3.53,
Lemmas 3.54, 3.55; blueprint section 11.

`γ₀ ∈ [γ]` and a good averaging coordinate `Φ : U → S¹` for `γ₀` are fixed; `W ⊂ Y` is `wSet`, `𝒰 = V ∩ ⊕̄⁻¹(W)` is `uSet`, and
`A_Φ : W → S_γ` is `aPhi`.

* **`corK`**: the map `K` with `K(0, u) = (0, u)`, and for `r > 0`, with `p = A_Φ(r, (a, w))`, `R = φ(|a|)`,
  `K(r, (a, w)) = (r, p + (β(s - R/2 - 2)(w - p^x), β(-s' - R/2 - 2)((-φ(r)) ∗ w - p^y)))`.
  **`corK_fst`**, **`corK_snd`**: these are the formulas, for all decorations; `corK_glued_dec`: `K` in the coordinates.
* **Lemma 3.54**: `corK_mem` (`K(W) ⊂ 𝒰`), `rBar_corK` (`r̄ ∘ K = r̄`), `aBar_corK` (`a ∘ K = ā`), `stdOf_corK`,
  **`glueBar_corK`** (`⊕̄ ∘ K = id`).
* **Theorem 3.53**: **`isScSmoothOn_corK_glueBar`**: `K ∘ ⊕̄ : 𝒰 → [0,1) × Z_D` is sc-smooth, the points with `r = 0` included;
  `corK_glueBar_idem`: it is a retraction.  `isScSmoothOn_corK_glued`: `K` is sc-smooth on `X ∩ W`.
* `corK_glueBar_core`: near the points with `r = 0` the map `K ∘ ⊕̄` is `(r, u) ↦ (r, coreZD r u)`; the sc-smoothness there is
  `isScSmoothOn_coreZD`.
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
  {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀))

/-! ## 1. The map in the coordinates -/

section Def

variable (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec)

/-- The element `P + (h - β_{-2} · P)` of `Z_D`, for the coordinates `P` of a standard map with gluing parameter of length `R`. -/
def corKU (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) : ZD D o := zdLift hγ₀ x₀ y₀ (P, h - cutQ hβ hγ₀ (parQ o.T (r, P)))

/-- The mean `c^x = ∮ b(R/2, t) dt - ½ T R`. -/
def avC (z : XD D o hβ) : ℝ := muMean hβ x₀ y₀ z.2 - 1 / 2 * (o.T * expProfile (XDot.par hβ z.2).abs)

/-- Real coordinates of `A_Φ(r, (a, w))`. -/
def avPar (z : XD D o hβ) : W4 := avPt o z.1 (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) (avC hβ x₀ y₀ z)
  (coeCircle_surj (loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2))).choose (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)))

/-- `K(r, (a, w))` for the decorations `x̂₀`, `ŷ₀`. -/
def corKDec (z : XD D o hβ) : Ico (0 : ℝ) 1 × ZD D o :=
  (⟨z.1, z.1.2.1.le, z.1.2.2⟩, corKU hβ hγ₀ x₀ y₀ z.1 (avPar hβ hγ₀ A x₀ y₀ z) (xCut hβ x₀ y₀ z.2).2)

/-- **The second coretraction** `K : W → V` (Notes II, (3.43), (3.44)): the identity on `∂Z`, and for `r > 0`
`K(r, (a, w)) = (r, p + (β(s - R/2 - 2)(w - p^x), β(-s' - R/2 - 2)((-φ(r)) ∗ w - p^y)))`, `p = A_Φ(r, (a, w))`; see `corK_fst`,
`corK_snd`.  Only the values on `W` have a meaning. -/
def corK (y : YD D o hβ) : Ico (0 : ℝ) 1 × ZD D o :=
  Sum.elim (fun u => (⟨0, le_rfl, one_pos⟩, u)) (corKDec hβ hγ₀ A (Classical.arbitrary _) (Classical.arbitrary _)) y

@[simp] lemma corK_node (u : ZD D o) : corK hβ hγ₀ A (YD.node hβ u) = (⟨0, le_rfl, one_pos⟩, u) := rfl

lemma stdLift_avPar (z : XD D o hβ) : stdLift hγ₀ x₀ y₀ (avPar hβ hγ₀ A x₀ y₀ z) = aPhiDec hβ hγ₀ A x₀ y₀ z :=
  (aPhiDec_eq hβ hγ₀ A x₀ y₀ z (coeCircle_surj (loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2))).choose_spec rfl).symm

/-- Other real representatives `m`, `ϑ` give the same element. -/
lemma corKDec_snd_eq (z : XD D o hβ) {m ϑ : ℝ} (hm : (m : S1) = loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2))
    (hϑ : (ϑ : S1) = (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1)) : (corKDec hβ hγ₀ A x₀ y₀ z).2 =
      corKU hβ hγ₀ x₀ y₀ z.1 (avPt o z.1 (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) (avC hβ x₀ y₀ z) m ϑ)
        (xCut hβ x₀ y₀ z.2).2 := by
  have e1 := (stdLift_avPar hβ hγ₀ A x₀ y₀ z).trans (aPhiDec_eq hβ hγ₀ A x₀ y₀ z hm hϑ)
  have hm' := (coeCircle_surj (loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2))).choose_spec
  have e2 : cutQ hβ hγ₀ (parQ o.T ((z.1 : ℝ), avPar hβ hγ₀ A x₀ y₀ z)) =
      cutQ hβ hγ₀ (parQ o.T ((z.1 : ℝ), avPt o z.1 (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) (avC hβ x₀ y₀ z) m ϑ)) := by
    rw [avPar, parQ_avPt, parQ_avPt]
    exact cutQ_congr hβ hγ₀ (hm'.trans hm.symm) hϑ.symm
  change corKU hβ hγ₀ x₀ y₀ z.1 _ _ = _
  rw [corKU, corKU, e2, zdLift, zdLift]
  exact congrArg (fun q => (zdCoord x₀ y₀).symm (q, _)) e1

/-- The parameters of `corKDec z`. -/
lemma corKDec_mem (z : XD D o hβ) : corKDec hβ hγ₀ A x₀ y₀ z ∈ vPos D o :=
  avPt_mem_vPos hγ₀ x₀ y₀ z.1 (coord_mem x₀ y₀ (XDot.abs_ne hβ z.2)) _ _ _ _

/-- `⊕̄ ∘ K = id`, for `r > 0`. -/
lemma gluePos_corKDec (z : XD D o hβ) : gluePos hβ (corKDec hβ hγ₀ A x₀ y₀ z) = z := by
  have h := corKDec_mem hβ hγ₀ A x₀ y₀ z
  refine Prod.ext (Subtype.ext (coe_posPart h.2)) ?_
  refine (gluedPt_zdLift hβ hγ₀ x₀ y₀ h).trans ?_
  change oplus hβ x₀ y₀ (parGl o.T ((z.1 : ℝ), avPt o z.1 _ _ _ (glTwist _)),
    cutQ hβ hγ₀ (parQ o.T ((z.1 : ℝ), avPar hβ hγ₀ A x₀ y₀ z)) + ((xCut hβ x₀ y₀ z.2).2 - _)) = z.2
  rw [parGl_avPt z.1.2.1 (coord_mem x₀ y₀ (XDot.abs_ne hβ z.2)).1 rfl, add_sub_cancel]
  exact oplus_xCut hβ x₀ y₀ z.2

/-! ### The formulas -/

private lemma aux_sub (b : ℝ) (Q w c : Tgt N) (h : c + b • Q = b • w) : c = b • (w - Q) := by
  rw [smul_sub, ← h, add_sub_cancel_right]

/-- The first formula of (3.44), for the decorations used in the definition. -/
lemma corKDec_fst (z : XD D o hβ) (p : HalfP) : (corKDec hβ hγ₀ A x₀ y₀ z).2.1.1 (sigmaP x₀ p) =
    (aPhiDec hβ hγ₀ A x₀ y₀ z).1.1 (sigmaP x₀ p) + β (p.1.1 - expProfile (XDot.par hβ z.2).abs / 2 - 2) •
      ((if h : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs then XDot.map hβ z.2 (zPt x₀ y₀ (XDot.par hβ z.2) p h) else 0) -
        (aPhiDec hβ hγ₀ A x₀ y₀ z).1.1 (sigmaP x₀ p)) := by
  have hR := glLength_coord x₀ y₀ (XDot.par hβ z.2)
  set P := avPar hβ hγ₀ A x₀ y₀ z with hP
  set c := (xCut hβ x₀ y₀ z.2).2 - cutQ hβ hγ₀ (parQ o.T ((z.1 : ℝ), P)) with hc
  have h1 : valP c p + valP (cutQ hβ hγ₀ (parQ o.T ((z.1 : ℝ), P))) p = valP (xCut hβ x₀ y₀ z.2).2 p := by
    rw [← valP_add, sub_add_cancel]
  have hQ : (aPhiDec hβ hγ₀ A x₀ y₀ z).1.1 (sigmaP x₀ p) = orbQ o γ₀ P.1 (P.2.2.1 : S1) p.1.1 p.2 := by
    rw [← stdLift_avPar]; exact xi_fst hγ₀ x₀ y₀ _ _ _ _ p
  have h2 : (corKDec hβ hγ₀ A x₀ y₀ z).2.1.1 (sigmaP x₀ p) = orbQ o γ₀ P.1 (P.2.2.1 : S1) p.1.1 p.2 + valP c p :=
    zdLift_fst hγ₀ x₀ y₀ (P, c) p
  rw [valP_cutQ, (xCut_val hβ x₀ y₀ z.2).1] at h1
  have h3 : (parQ o.T ((z.1 : ℝ), P)).1 = expProfile (XDot.par hβ z.2).abs := by rw [hP, avPar, parQ_avPt]; exact hR
  rw [h3] at h1
  rw [h2, hQ]
  congr 1
  refine aux_sub _ _ _ _ (h1.trans ?_)
  split_ifs
  · rfl
  · rw [smul_zero]

/-- The point of `Z_a` with the coordinate `p = (s', t')` of `D_y`. -/
def zPtN (x : D.X.Dec) (y : D.Y.Dec) (a : D.GluePar) (p : HalfN) (h : -expProfile a.abs ≤ p.1.1) : D.X.Pt × D.Y.Pt :=
  twoPt x y (upPt (expProfile a.abs) (glTwist (GluePar.coord x y a) : S1) p h) p

lemma zPtN_eq (x : D.X.Dec) (y : D.Y.Dec) (a : D.GluePar) (p : HalfN) (h : -expProfile a.abs ≤ p.1.1) :
    zPtN x y a p h = zPt x y a (upPt (expProfile a.abs) (glTwist (GluePar.coord x y a) : S1) p h) (upPt_le h) := by
  rw [zPtN, zPt, lowPt_upPt]

lemma zPtN_change {a : D.GluePar} (ha : a.abs ≠ 0) (p : HalfN) (h : -expProfile a.abs ≤ p.1.1) :
    zPtN x₁ y₁ a p h = zPtN x₀ y₀ a (p.1, p.2 + (y₁ -ᵥ y₀)) h := by
  rw [zPtN_eq, zPt_change x₀ x₁ y₀ y₁ ha, zPtN_eq]
  congr 1
  refine Prod.ext rfl ?_
  change p.2 + (glTwist (GluePar.coord x₁ y₁ a) : S1) - (x₁ -ᵥ x₀) = p.2 + (y₁ -ᵥ y₀) + (glTwist (GluePar.coord x₀ y₀ a) : S1)
  rw [coe_glTwist_coord_change x₀ x₁ y₀ y₁ ha]
  abel

lemma tShift_add_smul (c b : ℝ) (Q w : Tgt N) : b • (w - Q) = b • (tShift c w - tShift c Q) := by
  congr 1
  refine Prod.ext ?_ rfl
  change w.1 - Q.1 = w.1 + c - (Q.1 + c)
  ring

/-- The second formula of (3.44), for the decorations used in the definition. -/
lemma corKDec_snd (z : XD D o hβ) (p : HalfN) : (corKDec hβ hγ₀ A x₀ y₀ z).2.1.2.2 (sigmaN y₀ p) =
    (aPhiDec hβ hγ₀ A x₀ y₀ z).1.2.2 (sigmaN y₀ p) + β (-p.1.1 - expProfile (XDot.par hβ z.2).abs / 2 - 2) •
      ((if h : -expProfile (XDot.par hβ z.2).abs ≤ p.1.1 then
        tShift (-expProfile z.1) (XDot.map hβ z.2 (zPtN x₀ y₀ (XDot.par hβ z.2) p h)) else 0) -
          (aPhiDec hβ hγ₀ A x₀ y₀ z).1.2.2 (sigmaN y₀ p)) := by
  have hR := glLength_coord x₀ y₀ (XDot.par hβ z.2)
  set P := avPar hβ hγ₀ A x₀ y₀ z with hP
  set c := (xCut hβ x₀ y₀ z.2).2 - cutQ hβ hγ₀ (parQ o.T ((z.1 : ℝ), P)) with hc
  have h1 : valN c p + valN (cutQ hβ hγ₀ (parQ o.T ((z.1 : ℝ), P))) p = valN (xCut hβ x₀ y₀ z.2).2 p := by
    rw [← valN_add, sub_add_cancel]
  set R := expProfile (XDot.par hβ z.2).abs
  set Q := orbQ o γ₀ P.1 (P.2.2.1 : S1) (p.1.1 + R) (p.2 + (P.2.2.2 : S1))
  have hP2 : P.2.1 = P.1 + o.T * R - expProfile z.1 := by
    change P.1 + o.T * glLength _ - expProfile z.1 = _
    rw [hR]
  have hQ : (aPhiDec hβ hγ₀ A x₀ y₀ z).1.2.2 (sigmaN y₀ p) = tShift (-expProfile z.1) Q := by
    rw [← stdLift_avPar]
    refine (xi_snd hγ₀ x₀ y₀ _ _ _ _ p).trans (Prod.ext ?_ ?_)
    · change o.T * p.1.1 + P.2.1 = o.T * (p.1.1 + R) + P.1 + -expProfile z.1
      rw [hP2]; ring
    · change γ₀ (o.k • p.2 + (P.2.2.1 : S1) + o.k • (P.2.2.2 : S1)) = γ₀ (o.k • (p.2 + (P.2.2.2 : S1)) + (P.2.2.1 : S1))
      rw [smul_add]; congr 1; abel
  have h2 : (corKDec hβ hγ₀ A x₀ y₀ z).2.1.2.2 (sigmaN y₀ p) = (aPhiDec hβ hγ₀ A x₀ y₀ z).1.2.2 (sigmaN y₀ p) + valN c p := by
    rw [← stdLift_avPar]
    refine (zdLift_snd hγ₀ x₀ y₀ (P, c) p).trans ?_
    congr 1
    exact (xi_snd hγ₀ x₀ y₀ _ _ _ _ p).symm
  rw [valN_cutQ, (xCut_val hβ x₀ y₀ z.2).2] at h1
  have h3 : (parQ o.T ((z.1 : ℝ), P)).1 = R := by rw [hP, avPar, parQ_avPt]; exact hR
  rw [h3] at h1
  change valN c p + β (-p.1.1 - R / 2 - 2) • Q = _ at h1
  rw [h2, hQ]
  congr 1
  split_ifs with h
  · rw [dif_pos h] at h1
    rw [aux_sub _ _ _ _ h1, tShift_add_smul (-expProfile z.1)]
    rfl
  · rw [dif_neg h] at h1
    have h4 := three_lt_abs (XDot.abs_ne hβ z.2)
    rw [hβ.zero_of_ge (by push Not at h; linarith), zero_smul, add_zero] at h1
    rw [h1, hβ.zero_of_ge (by push Not at h; linarith), zero_smul]

/-- **On `W` the map `K` does not depend on the decorations.** -/
theorem corK_glued_dec {z : XD D o hβ} (h : YD.glued hβ z ∈ wSet hβ hγ₀ A) :
    corK hβ hγ₀ A (YD.glued hβ z) = corKDec hβ hγ₀ A x₀ y₀ z := by
  have key : ∀ (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec), corKDec hβ hγ₀ A x₁ y₁ z = corKDec hβ hγ₀ A x₀ y₀ z := by
    intro x₀ x₁ y₀ y₁
    have e : aPhiDec hβ hγ₀ A x₁ y₁ z = aPhiDec hβ hγ₀ A x₀ y₀ z :=
      (aPhi_glued_dec hβ hγ₀ A x₁ y₁ h).symm.trans (aPhi_glued_dec hβ hγ₀ A x₀ y₀ h)
    have ha := XDot.abs_ne hβ z.2
    refine Prod.ext rfl (Subtype.ext (Prod.ext (funext fun q => ?_) (Prod.ext ?_ (funext fun q => ?_))))
    · obtain ⟨p, rfl⟩ := (sigmaP x₁).surjective q
      have h1 : sigmaP x₁ p = sigmaP x₀ (p.1, p.2 - (x₁ -ᵥ x₀)) := by
        conv_lhs => rw [← vsub_vadd x₁ x₀, sigmaP_vadd]
        rw [turnP, sub_eq_add_neg]
      rw [corKDec_fst, e, h1, corKDec_fst]
      simp only [zPt_change x₀ x₁ y₀ y₁ ha]
    · change (stdLift hγ₀ x₁ y₁ (avPar hβ hγ₀ A x₁ y₁ z)).1.2.1 = (stdLift hγ₀ x₀ y₀ (avPar hβ hγ₀ A x₀ y₀ z)).1.2.1
      rw [stdLift_avPar, stdLift_avPar, e]
    · obtain ⟨p, rfl⟩ := (sigmaN y₁).surjective q
      have h1 : sigmaN y₁ p = sigmaN y₀ (p.1, p.2 + (y₁ -ᵥ y₀)) := by
        conv_lhs => rw [← vsub_vadd y₁ y₀, sigmaN_vadd]
        rfl
      rw [corKDec_snd, e, h1, corKDec_snd]
      simp only [zPtN_change x₀ x₁ y₀ y₁ ha]
  exact key _ _ _ _

/-- **(3.44), the first component**: `K(r, (a, w))^x = p^x + β(s - R/2 - 2)(w - p^x)`, `p = A_Φ(r, (a, w))`.  Outside of
`Z_a`, where the cut-off function is `0`, the value of `w` is `0`. -/
theorem corK_fst {z : XD D o hβ} (h : YD.glued hβ z ∈ wSet hβ hγ₀ A) (p : HalfP) :
    (corK hβ hγ₀ A (YD.glued hβ z)).2.1.1 (sigmaP x₀ p) = (aPhi hβ hγ₀ A (YD.glued hβ z)).1.1 (sigmaP x₀ p) +
      β (p.1.1 - expProfile (XDot.par hβ z.2).abs / 2 - 2) •
        ((if h : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs then XDot.map hβ z.2 (zPt x₀ y₀ (XDot.par hβ z.2) p h) else 0) -
          (aPhi hβ hγ₀ A (YD.glued hβ z)).1.1 (sigmaP x₀ p)) := by
  rw [corK_glued_dec hβ hγ₀ A x₀ y₀ h, aPhi_glued_dec hβ hγ₀ A x₀ y₀ h]
  exact corKDec_fst hβ hγ₀ A x₀ y₀ z p

/-- **(3.44), the second component**: `K(r, (a, w))^y = p^y + β(-s' - R/2 - 2)((-φ(r)) ∗ w - p^y)`. -/
theorem corK_snd {z : XD D o hβ} (h : YD.glued hβ z ∈ wSet hβ hγ₀ A) (p : HalfN) :
    (corK hβ hγ₀ A (YD.glued hβ z)).2.1.2.2 (sigmaN y₀ p) = (aPhi hβ hγ₀ A (YD.glued hβ z)).1.2.2 (sigmaN y₀ p) +
      β (-p.1.1 - expProfile (XDot.par hβ z.2).abs / 2 - 2) •
        ((if h : -expProfile (XDot.par hβ z.2).abs ≤ p.1.1 then
          tShift (-expProfile z.1) (XDot.map hβ z.2 (zPtN x₀ y₀ (XDot.par hβ z.2) p h)) else 0) -
            (aPhi hβ hγ₀ A (YD.glued hβ z)).1.2.2 (sigmaN y₀ p)) := by
  rw [corK_glued_dec hβ hγ₀ A x₀ y₀ h, aPhi_glued_dec hβ hγ₀ A x₀ y₀ h]
  exact corKDec_snd hβ hγ₀ A x₀ y₀ z p

end Def

/-! ## 2. Lemma 3.54 -/

section Lemma354

/-- **`r̄ ∘ K = r̄`.** -/
theorem rBar_corK (y : YD D o hβ) : (corK hβ hγ₀ A y).1 = rBarY hβ y := by
  induction y using YD.ind with
  | h0 u => rfl
  | h1 z => rfl

/-- **`⊕̄ ∘ K = id`.** -/
theorem glueBar_corK (y : YD D o hβ) : glueBar hβ (corK hβ hγ₀ A y) = y := by
  induction y using YD.ind with
  | h0 u => exact glueBar_node hβ (p := (⟨0, le_rfl, one_pos⟩, u)) rfl
  | h1 z =>
    change glueBar hβ (corKDec hβ hγ₀ A _ _ z) = _
    rw [glueBar_glued hβ (corKDec_mem hβ hγ₀ A _ _ z).2, gluePos_corKDec]

lemma corK_mem_vSet (y : YD D o hβ) : corK hβ hγ₀ A y ∈ vSet D o := by
  induction y using YD.ind with
  | h0 u => exact zero_mem_vSet rfl u
  | h1 z => exact (corKDec_mem hβ hγ₀ A _ _ z).1

/-- **`K(W) ⊂ 𝒰`.** -/
theorem corK_mem {y : YD D o hβ} (hy : y ∈ wSet hβ hγ₀ A) : corK hβ hγ₀ A y ∈ uSet hβ hγ₀ A :=
  ⟨corK_mem_vSet hβ hγ₀ A y, by
    change glueBar hβ (corK hβ hγ₀ A y) ∈ wSet hβ hγ₀ A
    rwa [glueBar_corK]⟩

/-- **`a ∘ K = ā`.** -/
theorem aBar_corK (y : YD D o hβ) : aBar (corK hβ hγ₀ A y) = aBarY hβ y := by
  rw [← aBarY_glueBar hβ (corK_mem_vSet hβ hγ₀ A y), glueBar_corK]

/-- The standard map of `K(y)` is `A_Φ(y)`. -/
theorem stdOf_corK (y : YD D o hβ) : stdOf (corK hβ hγ₀ A y).2 = aPhi hβ hγ₀ A y := by
  induction y using YD.ind with
  | h0 u => rfl
  | h1 z => exact (stdOf_zdLift hγ₀ _ _ _).trans (stdLift_avPar hβ hγ₀ A _ _ z)

/-- `K ∘ ⊕̄` maps `𝒰` into itself, and is a retraction. -/
theorem corK_glueBar_idem (q : Ico (0 : ℝ) 1 × ZD D o) :
    corK hβ hγ₀ A (glueBar hβ (corK hβ hγ₀ A (glueBar hβ q))) = corK hβ hγ₀ A (glueBar hβ q) := by rw [glueBar_corK]

end Lemma354

/-! ## 3. Theorem 3.53 -/

section Smooth

include hγ₀ in
lemma avPt_mem_parPos (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (r : Ioo (0 : ℝ) 1) {α : ℂ} (hα : α ≠ 0 ∧ ‖α‖ < 1 / 4) (c m ϑ : ℝ) :
    (((r : ℝ), avPt o r α c m ϑ) : ℝ × W4) ∈ parPos o.T := by
  let w : (WeightedOrbit.sc o) 0 := 0
  have h3 := (avPt_mem_vPos hγ₀ x₀ y₀ r hα c m ϑ w).1
  have h4 : (((r : ℝ), avPt o r α c m ϑ) : ℝ × W4) ∈ parOpen o.T :=
    mem_parOpen hγ₀ x₀ y₀ (r := ⟨r, r.2.1.le, r.2.2⟩) (p := (avPt o r α c m ϑ, w)) h3
  have h5 : (((r : ℝ), avPt o r α c m ϑ) : ℝ × W4) ∈ {q : ℝ × W4 | 0 < q.1} := r.2.1
  exact mem_inter h4 h5

/-- The element with sc-smooth coordinates `P(z)`. -/
lemma isScSmoothOn_corKU (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {U : Set (XD D o hβ)} (hU : IsOpen U) {P : XD D o hβ → W4}
    (hP : (xPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const W4)) P U)
    (hP' : ∀ z ∈ U, ((z.1 : ℝ), P z) ∈ parPos o.T) :
    (xPolyfold D o hβ).IsScSmoothOn (zdPolyfold D o) (fun z => corKU hβ hγ₀ x₀ y₀ z.1 (P z) (xCut hβ x₀ y₀ z.2).2) U := by
  have hr : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const ℝ)) (fun z => (z.1 : ℝ)) :=
    IsScSmoothOn.comp isScSmoothMap_ioo_val (isScSmoothMap_fst _ _) (mapsTo_univ _ _)
  have hv : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (xSc o)) (fun z => xCut hβ x₀ y₀ z.2) :=
    IsScSmoothOn.comp (isScSmoothMap_xCut hβ x₀ y₀) (isScSmoothMap_snd _ _) (mapsTo_univ _ _)
  have hh : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (WeightedOrbit.sc o))
      (fun z => (xCut hβ x₀ y₀ z.2).2) := IsScSmoothOn.comp isScSmoothMap_sc_snd hv (mapsTo_univ _ _)
  have h1 : (xPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const (ℝ × W4))) (fun z => ((z.1 : ℝ), P z)) U :=
    IsScSmoothOn.comp (isScSmoothMap_op (constProdOp ℝ W4)) (isScSmoothOn_sc_pair (hr.mono hU (subset_univ _)) hP)
      (mapsTo_univ _ _)
  have h2 : (xPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const W4)) (fun z => parQ o.T ((z.1 : ℝ), P z)) U :=
    IsScSmoothOn.comp (isScSmoothOn_const_const (isOpen_parPos o.T) (contDiffOn_parQ o.T)) h1 hP'
  have h3 : (xPolyfold D o hβ).IsScSmoothOn (scPolyfold (WeightedOrbit.sc o))
      (fun z => cutQ hβ hγ₀ (parQ o.T ((z.1 : ℝ), P z))) U :=
    IsScSmoothOn.comp (isScSmoothMap_cutQ hβ hγ₀) h2 (mapsTo_univ _ _)
  have h4 := isScSmoothOn_sc_sub (hh.mono hU (subset_univ _)) h3
  exact IsScSmoothOn.comp (isScSmoothMap_zdLift hγ₀ x₀ y₀) (isScSmoothOn_sc_pair hP h4) (mapsTo_univ _ _)

/-- `X ∩ W` as a set in `X`. -/
lemma isOpen_glued_wSet : IsOpen (YD.glued (D := D) (o := o) hβ ⁻¹' wSet hβ hγ₀ A) :=
  (isOpen_wSet hβ hγ₀ A).preimage (isOpenEmbedding_glued (D := D) (o := o) hβ).continuous

lemma isScSmoothOn_corK_glued_snd : (xPolyfold D o hβ).IsScSmoothOn (zdPolyfold D o)
    (fun z => (corK hβ hγ₀ A (YD.glued hβ z)).2) (YD.glued hβ ⁻¹' wSet hβ hγ₀ A) := by
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  have hO := isOpen_glued_wSet (D := D) (o := o) hβ hγ₀ A
  refine IsScSmoothOn.of_locally hO fun z₀ hz₀ => ?_
  obtain ⟨U, P, hU, h0, hP, hP'⟩ := exists_avPar hβ hγ₀ A x₀ y₀ hz₀
  have hW := hO.inter hU
  have h2 : ∀ z ∈ YD.glued hβ ⁻¹' wSet hβ hγ₀ A ∩ U, (((z.1 : ℝ), P z) : ℝ × W4) ∈ parPos o.T := fun z hz => by
    obtain ⟨m, ϑ, -, -, e⟩ := hP' z hz.2
    rw [e]
    exact avPt_mem_parPos hγ₀ x₀ y₀ z.1 (coord_mem x₀ y₀ (XDot.abs_ne hβ z.2)) _ m ϑ
  have h1 := isScSmoothOn_corKU hβ hγ₀ x₀ y₀ hW (hP.mono hW inter_subset_right) h2
  refine ⟨_, hW, ⟨hz₀, h0⟩, inter_subset_left, h1.congr fun z hz => ?_⟩
  obtain ⟨m, ϑ, hm, hϑ, e⟩ := hP' z hz.2
  have e2 := corKDec_snd_eq hβ hγ₀ A x₀ y₀ z hm hϑ
  rw [avC, ← e] at e2
  exact e2.symm.trans (congrArg Prod.snd (corK_glued_dec hβ hγ₀ A x₀ y₀ hz.1)).symm

/-- **`K` is sc-smooth on `X ∩ W`.** -/
theorem isScSmoothOn_corK_glued : (xPolyfold D o hβ).IsScSmoothOn (icoPolyfold.prod (zdPolyfold D o))
    (fun z => corK hβ hγ₀ A (YD.glued hβ z)) (YD.glued hβ ⁻¹' wSet hβ hγ₀ A) := by
  have hr : (xPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const ℝ)) (fun z => (z.1 : ℝ)) :=
    IsScSmoothOn.comp isScSmoothMap_ioo_val (isScSmoothMap_fst _ _) (mapsTo_univ _ _)
  have h1 : (xPolyfold D o hβ).IsScSmoothOn icoPolyfold (fun z => (corK hβ hγ₀ A (YD.glued hβ z)).1)
      (YD.glued hβ ⁻¹' wSet hβ hγ₀ A) :=
    isScSmoothOn_ico_iff.2 (hr.mono (isOpen_glued_wSet hβ hγ₀ A) (subset_univ _))
  exact IsScSmoothOn.prodMk h1 (isScSmoothOn_corK_glued_snd hβ hγ₀ A)

/-- **`K ∘ ⊕̄` near the points with `r = 0`**: where the middle curve is small, `K(⊕̄(r, u)) = (r, coreZD r u)`. -/
theorem corK_glueBar_core {ε : ℝ} (hε : A.GoodRadius ε) {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ uSet hβ hγ₀ A)
    (hs : q ∈ coreZSmall D hγ₀ ε) : corK hβ hγ₀ A (glueBar hβ q) = (q.1, coreZD hγ₀ hβ hε q.1 q.2) := by
  obtain ⟨r, u⟩ := q
  rcases r.2.1.eq_or_lt with h0 | h0
  · rw [glueBar_node hβ h0.symm, corK_node]
    change _ = (r, coreZD hγ₀ hβ hε r u)
    refine Prod.ext (Subtype.ext h0) ?_
    change u = coreZD hγ₀ hβ hε r u
    rw [← h0, coreZD_zero]
  · set x₀ : D.X.Dec := Classical.arbitrary _
    set y₀ : D.Y.Dec := Classical.arbitrary _
    obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u
    have hV : (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ vPos D o := ⟨hq.1, h0⟩
    have hs' := (mem_coreZSmall_iff hγ₀ hβ x₀ y₀ r p w).1 hs
    set z := gluePos hβ (r, zdLift hγ₀ x₀ y₀ (p, w)) with hz
    have h1 : YD.glued hβ z ∈ wSet hβ hγ₀ A := by rw [hz, ← glueBar_glued hβ h0]; exact hq.2
    have hr : (z.1 : ℝ) = r := coe_posPart h0
    set α := parGl o.T ((r : ℝ), p) with hα
    have ha : aBar (r, zdLift hγ₀ x₀ y₀ (p, w)) = XDot.par hβ z.2 := (par_gluedPt hβ hV).symm
    have hc : GluePar.coord x₀ y₀ (XDot.par hβ z.2) = α := by rw [← ha]; exact coord_aBar_zdLift hγ₀ x₀ y₀ hV.1
    have hR : expProfile (XDot.par hβ z.2).abs = glLength α := by rw [← hc, glLength_coord]
    obtain ⟨hα0, had⟩ : α ≠ 0 ∧ Adapted o.T (expProfile r) α p := coreGl_adapted o.T_pos h0 hs'.1
    have hα1 : ‖α‖ < 1 / 4 := hs'.1.2
    set P : W4 := avgPar hε o.k α p w with hP
    have had' := adapted_avgPar (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono) hε o.k had w
    -- the coordinates of the averaged standard map
    have hPP : P = avPt o z.1 (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) (avC hβ x₀ y₀ z) P.2.2.1 P.2.2.2 := by
      have e1 : avC hβ x₀ y₀ z = P.1 := by
        rw [avC, hR]
        have := muMean_gluedPt hβ x₀ y₀ hγ₀ hV
        change muMean hβ x₀ y₀ (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ (p, w))) - _ = _
        rw [this]
        change 1 / 2 * (o.T * glLength α) + p.1 + avgShift _ _ _ α w - _ = p.1 + avgShift _ _ _ α w
        ring
      refine Prod.ext e1.symm (Prod.ext ?_ rfl)
      change P.2.1 = avC hβ x₀ y₀ z + o.T * glLength (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) - expProfile z.1
      rw [e1, hc, hr]
      have := had'.1
      change o.T * glLength α = expProfile r + (P.2.1 - P.1) at this
      linarith
    have hm : (P.2.2.1 : S1) = loopAverage A.toFun o.k (muLoop hβ x₀ y₀ z.2) := by
      have e1 := loopAverage_eq_add_phaseShift hε o.k (p.2.2.1 : S1) (e := avgCurve o.δ o.δ_pos.le o.δ_mono α w)
        fun t => (ContinuousMap.norm_coe_le_norm _ t).trans hs'.2.le
      have e2 : muLoop hβ x₀ y₀ z.2 = _ := muLoop_gluedPt hβ x₀ y₀ hγ₀ hV
      rw [e2]
      exact (AddCircle.coe_add (1 : ℝ) p.2.2.1 _).trans e1.symm
    have hϑ : (P.2.2.2 : S1) = (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1) := by
      rw [hc]; exact had.2.symm
    -- the values of the glued map
    have hg : ∀ (x : HalfP) (h : x.1.1 ≤ expProfile (XDot.par hβ z.2).abs) (h' : x.1.1 ≤ glLength α),
        XDot.map hβ z.2 (zPt x₀ y₀ (XDot.par hβ z.2) x h) = stdP o.T (orbitLoop hγ₀) o.k p x + glueVal β α w x h' := by
      intro x h h'
      have e1 : XDot.map hβ z.2 = gluedFun β (r, zdLift hγ₀ x₀ y₀ (p, w)) := map_gluedPt hβ hV
      rw [e1, zPt, gluedFun_eq_gluedMap hγ₀ hV ha hc x h h']
      exact gluedMap_eq hβ o.k had w x h'
    have h3 := three_lt_half hα0 hα1
    have hQ : parQ o.T ((r : ℝ), P) = (glLength α, P.1, P.2.2.1, P.2.2.2) := by
      rw [← hr]
      conv_lhs => rw [hPP]
      rw [parQ_avPt, hc]
      conv_rhs => rw [hPP]
      rfl
    -- the pair of maps
    have hval : (xCut hβ x₀ y₀ z.2).2 - cutQ hβ hγ₀ (parQ o.T ((r : ℝ), P)) =
        coreVal hβ (contDiff_orbitLoop hγ₀) hε o.k α p w := by
      rw [hQ, sub_eq_iff_eq_add]
      refine val_ext (funext fun x => ?_) (funext fun x => ?_)
      · rw [valP_add, valP_coreVal hβ (contDiff_orbitLoop hγ₀) hε o.k hα0 hα1 w o.T, valP_cutQ,
          (xCut_val hβ x₀ y₀ z.2).1]
        have e2 : stdP o.T (orbitLoop hγ₀) o.k P x = orbQ o γ₀ P.1 (P.2.2.1 : S1) x.1.1 x.2 := by
          rw [stdP, natCast_zsmul]; rfl
        by_cases h : x.1.1 ≤ glLength α
        · have h' : x.1.1 ≤ expProfile (XDot.par hβ z.2).abs := by rw [hR]; exact h
          rw [dif_pos h, dif_pos h']
          refine (congrArg (fun v => β (x.1.1 - expProfile (XDot.par hβ z.2).abs / 2 - 2) • v) (hg x h' h)).trans ?_
          rw [hR]
          change _ = β (x.1.1 - glLength α / 2 - 2) • (stdP o.T (orbitLoop hγ₀) o.k p x - stdP o.T (orbitLoop hγ₀) o.k P x +
            glueVal β α w x h) + β (x.1.1 - glLength α / 2 - 2) • orbQ o γ₀ P.1 (P.2.2.1 : S1) x.1.1 x.2
          rw [← e2, ← smul_add]
          congr 1; abel
        · rw [dif_neg h, dif_neg (by rw [hR]; exact h)]
          simp only
          rw [hβ.zero_of_ge (by push Not at h; linarith), zero_smul, add_zero]
      · rw [valN_add, valN_coreVal hβ (contDiff_orbitLoop hγ₀) hε o.k hα0 hα1 w o.T, valN_cutQ,
          (xCut_val hβ x₀ y₀ z.2).2]
        by_cases h : -glLength α ≤ x.1.1
        · have h' : -expProfile (XDot.par hβ z.2).abs ≤ x.1.1 := by rw [hR]; exact h
          have e3 : ∀ q : Par4, Adapted o.T (expProfile r) α q → stdN o.T (orbitLoop hγ₀) o.k q x =
              -(expProfile r, (0 : RN N)) + stdP o.T (orbitLoop hγ₀) o.k q (upPt (glLength α) (glTwist α : S1) x h) := fun q hq => by
            rw [← stdN_lowPt o.k hq _ (upPt_le h), lowPt_upPt, neg_add_cancel_left]
          have e2 : stdP o.T (orbitLoop hγ₀) o.k P (upPt (glLength α) (glTwist α : S1) x h) =
              orbQ o γ₀ P.1 (P.2.2.1 : S1) (x.1.1 + glLength α) (x.2 + (P.2.2.2 : S1)) := by
            rw [stdP, natCast_zsmul, had'.2]; rfl
          have e5 : ∀ (h1 : (upPt (expProfile (XDot.par hβ z.2).abs)
              (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1) x h').1.1 ≤ glLength α),
              stdP o.T (orbitLoop hγ₀) o.k p (upPt (expProfile (XDot.par hβ z.2).abs)
                (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1) x h') +
              glueVal β α w (upPt (expProfile (XDot.par hβ z.2).abs)
                (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1) x h') h1 =
              stdP o.T (orbitLoop hγ₀) o.k p (upPt (glLength α) (glTwist α : S1) x h) +
              glueVal β α w (upPt (glLength α) (glTwist α : S1) x h) (upPt_le h) := by
            simp only [hc, hR, implies_true]
          have e6 := (congrArg (XDot.map hβ z.2) (zPtN_eq x₀ y₀ (XDot.par hβ z.2) x h')).trans
            ((hg _ (upPt_le h') (by rw [← hR]; exact upPt_le h')).trans (e5 _))
          rw [dif_pos h, dif_pos h', e3 p had]
          refine (congrArg (fun v => β (-x.1.1 - expProfile (XDot.par hβ z.2).abs / 2 - 2) • v) e6).trans ?_
          rw [hR]
          change _ = β (-x.1.1 - glLength α / 2 - 2) • (-(expProfile r, (0 : RN N)) +
            stdP o.T (orbitLoop hγ₀) o.k p (upPt (glLength α) (glTwist α : S1) x h) - stdN o.T (orbitLoop hγ₀) o.k P x +
              glueVal β α w (upPt (glLength α) (glTwist α : S1) x h) (upPt_le h)) +
                β (-x.1.1 - glLength α / 2 - 2) • orbQ o γ₀ P.1 (P.2.2.1 : S1) (x.1.1 + glLength α) (x.2 + (P.2.2.2 : S1))
          rw [e3 P had', ← e2, ← smul_add]
          congr 1; abel
        · rw [dif_neg h, dif_neg (by rw [hR]; exact h)]
          simp only
          rw [hβ.zero_of_ge (by push Not at h; linarith), zero_smul, add_zero]
    rw [glueBar_glued hβ h0]
    change corK hβ hγ₀ A (YD.glued hβ z) = _
    rw [corK_glued_dec hβ hγ₀ A x₀ y₀ h1]
    refine Prod.ext (Subtype.ext hr) ?_
    rw [corKDec_snd_eq hβ hγ₀ A x₀ y₀ z hm hϑ, ← hPP, hr, corKU, hval]
    exact (coreZD_zdLift hγ₀ hβ hε x₀ y₀ r.2.1 hs'.1 w).symm

/-- **Theorem 3.53: `K ∘ ⊕̄ : 𝒰 → V` is sc-smooth**, as a map into `[0,1) × Z_D`, the points with `r = 0` included. -/
theorem isScSmoothOn_corK_glueBar : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (icoPolyfold.prod (zdPolyfold D o))
    (fun q => corK hβ hγ₀ A (glueBar hβ q)) (uSet hβ hγ₀ A) := by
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
    · exact (IsScSmoothOn.prodMk ((isScSmoothMap_fst icoPolyfold (zdPolyfold D o)).mono hO (subset_univ _))
        ((isScSmoothOn_coreZD hγ₀ hβ hε).mono hO fun q hq => hq.1.1)).congr
          fun q hq => (corK_glueBar_core hβ hγ₀ A hε hq.1 hq.2).symm
  · have hg := isScSmoothOn_gluePos (D := D) (o := o) hβ
    have hO := (isOpen_uSet (D := D) hβ hγ₀ A).inter (isOpen_vPos (D := D) (o := o))
    refine ⟨_, hO, ⟨hq₀, hq₀.1, h0⟩, inter_subset_left, ?_⟩
    refine (IsScSmoothOn.comp (isScSmoothOn_corK_glued hβ hγ₀ A) (hg.mono hO inter_subset_right) fun q hq => ?_).congr
      fun q hq => ?_
    · change YD.glued hβ (gluePos hβ q) ∈ wSet hβ hγ₀ A
      rw [← glueBar_glued hβ hq.2.2]; exact hq.1.2
    · change corK hβ hγ₀ A (YD.glued hβ (gluePos hβ q)) = _
      rw [← glueBar_glued hβ hq.2.2]

end Smooth

end SFT

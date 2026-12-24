import SFT.Orbit.CoretractionFormula
import SFT.Orbit.CoretractionInterior
import SFT.Orbit.OrbitExample

/-!
# The second coretraction on `[0,1) × Z_D`

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions* (arXiv 1808.04939), Theorem 3.53: the formula of
`SFT.Orbit.CoretractionFormula` does not depend on the coordinates, so it defines a map on an open subset of `[0,1) × Z_D`.

* **`zdLift_eq_iff`**: two sets of parameters, for two choices of the decorations, give the same element of `Z_D` if and only if they
  differ by a rotation (`RotPar`): `m' = m + kθ`, `ϑ' = ϑ - θ - θ'`, and `h` is rotated.
* **`coreZD r u`**: the element of `Z_D` with `K ⊕̄ (r, u) = (r, coreZD r u)`; **`coreZD_zdLift`**: in all coordinates it is `coreMap`.
* **`isScSmoothOn_coreZD`**: `(r, u) ↦ coreZD r u` is sc-smooth on `V = vSet` (Definition 3.12, `GluingDomain`).
* `coreZD_zero`: it is the identity for `r = 0`; `aBar_coreZD`, **`gluedFun_coreZD`**, **`glueBar_coreZD`**: it changes neither the
  gluing parameter nor the glued map.  `gluedFun_eq_gluedMap`: the glued map of `OrbitGluing` is the `gluedMap` of `CoretractionFormula`.
* `coreZSmall`: the smallness condition (`isOpen_coreZSmall`); **`coreMap_congr_glued`**, **`coreZD_eq_of_glueBar_eq`**: on it `coreZD r u` depends only on
  `⊕̄(r, u)`, so the map descends to the image in `Y`.
* **`coreZNhd`**: an open neighbourhood of `{0} × Z_D` in `V`, which is mapped to itself, and on which the map is idempotent
  (`isOpen_coreZNhd`, `zero_mem_coreZNhd`, `coreZD_retraction`).
* **`exists_coreZD`**: the summary, for every weighted periodic orbit in `ℝᴺ`.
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

/-! ## 1. The smallness condition is invariant under rotations -/

section Small

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) (k : ℤ) {T ε : ℝ}

include hβ in
lemma norm_avgCurve_rot {a a' : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) (h : (orbitSc N δ h0 hmono) 0) (ha0' : a' ≠ 0)
    (ha' : ‖a'‖ < 1 / 4) (hl : glLength a' = glLength a) {θ θ' : S1} (hϑ : (glTwist a' : S1) = (glTwist a : S1) - θ - θ') :
    ‖avgCurve δ h0 hmono a' (rotSc N δ h0 hmono θ (-θ') 0 h)‖ = ‖avgCurve δ h0 hmono a h‖ := by
  have e := avgCurve_rot hβ ha0 ha h ha0' ha' hl hϑ
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_)
  · rw [e]; exact ContinuousMap.norm_coe_le_norm _ _
  · have e1 := e (t - θ)
    rw [sub_add_cancel] at e1
    rw [← e1]; exact ContinuousMap.norm_coe_le_norm _ _

include hβ in
/-- The smallness condition does not depend on the choices. -/
theorem coreSmall_rotate (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) {θ θ' : S1} {p p' : Par4} (hp : RotPar k θ θ' p p')
    {h : (orbitSc N δ h0 hmono) 0} (hx : ((r, p), h) ∈ coreSmall N δ h0 hmono T ε) :
    ((r, p'), rotSc N δ h0 hmono θ (-θ') 0 h) ∈ coreSmall N δ h0 hmono T ε := by
  have hx1 : (r, p) ∈ corePar T := hx.1
  have h1 : (r, p'.2.1 - p'.1) ∈ rhoDomain T := by rw [hp.1, hp.2.1]; exact hx1.1
  have hn : ‖coreGl T (r, p')‖ = ‖coreGl T (r, p)‖ := by
    refine (norm_orbitGluing hr h1 _).trans ((norm_orbitGluing hr hx1.1 _).trans ?_).symm
    change orbitRho T r (p.2.1 - p.1) = orbitRho T r (p'.2.1 - p'.1)
    rw [hp.1, hp.2.1]
  have hx' : (r, p') ∈ corePar T := ⟨h1, hn.trans_lt hx1.2⟩
  refine ⟨hx', ?_⟩
  change ‖avgCurve δ h0 hmono (coreGl T (r, p')) _‖ < ε / 2
  have h3 : ‖avgCurve δ h0 hmono (coreGl T (r, p)) h‖ < ε / 2 := hx.2
  rcases hr.eq_or_lt with h2 | h2
  · obtain rfl : (0 : ℝ) = r := h2
    rw [coreGl_zero, avgCurve_zero] at h3 ⊢
    exact h3
  · obtain ⟨ha0, had⟩ := coreGl_adapted hT h2 hx1
    obtain ⟨ha0', had'⟩ := coreGl_adapted hT h2 hx'
    rw [norm_avgCurve_rot hβ ha0 hx1.2 h ha0' hx'.2 (congrArg expProfile hn) (by rw [had.2, had'.2, hp.2.2.2])]
    exact h3

end Small

/-! ## 2. The formula depends only on the glued map -/

section Congr

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {γ : C(S1, RN N)} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) {A : AveragingCoordinate γ} {ε : ℝ} (hε : A.GoodRadius ε) (k : ℤ)
  {T : ℝ}

lemma rotSc_zero_apply (h : (orbitSc N δ h0 hmono) 0) : rotSc N δ h0 hmono 0 0 0 h = h := by
  refine val_ext (funext fun z => ?_) (funext fun z => ?_)
  · rw [valP_rotSc, add_zero]
  · rw [valN_rotSc, add_zero]

include hβ in
/-- `coreAvg_eq_average` with a free name for the gluing parameter. -/
private lemma coreAvg_eq_average' (hT : 0 < T) {r : ℝ} (hr : 0 < r) {p : Par4} {h : (orbitSc N δ h0 hmono) 0}
    (hx : ((r, p), h) ∈ coreSmall N δ h0 hmono T ε) {a : ℂ} (e : coreGl T (r, p) = a) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) :
    (coreAvg hε k T ((r, p), h)).1 = (∫ t in (0 : ℝ)..1, (gluedMap β T (expProfile r) γ k a p h
        (midP (glLength_nonneg' ha0 ha) (t : S1)) (midP_le _ _)).1) - 1 / 2 * (T * glLength a) ∧
    (coreAvg hε k T ((r, p), h)).2.1 = (coreAvg hε k T ((r, p), h)).1 + T * glLength a - expProfile r ∧
    (∃ w : C(S1, RN N), (∀ t, w t = (gluedMap β T (expProfile r) γ k a p h (midP (glLength_nonneg' ha0 ha) t) (midP_le _ t)).2) ∧
      ((coreAvg hε k T ((r, p), h)).2.2.1 : S1) = loopAverage A.toFun k w) ∧
    (coreAvg hε k T ((r, p), h)).2.2.2 = p.2.2.2 := by
  subst e
  exact coreAvg_eq_average hβ hε k hT hr hx ha0

/-- **Two elements with the same `r`, `a` and glued map have the same image**, up to integers in the representatives of the angles. -/
theorem coreMap_congr_glued (hT : 0 < T) {r : ℝ} (hr : 0 < r) {p p' : Par4} {h h' : (orbitSc N δ h0 hmono) 0}
    (hx : ((r, p), h) ∈ coreSmall N δ h0 hmono T ε) (hx' : ((r, p'), h') ∈ coreSmall N δ h0 hmono T ε)
    (e : coreGl T (r, p') = coreGl T (r, p)) (hg : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength (coreGl T (r, p))),
      gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p h z hz = gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p' h' z hz) :
    RotPar k 0 0 (coreMap hβ hγ hε k T ((r, p), h)).1.2 (coreMap hβ hγ hε k T ((r, p'), h')).1.2 ∧
      (coreMap hβ hγ hε k T ((r, p'), h')).2 = (coreMap hβ hγ hε k T ((r, p), h)).2 := by
  obtain ⟨ha0, had⟩ := coreGl_adapted hT hr hx.1
  have had' := (coreGl_adapted hT hr hx'.1).2
  rw [e] at had'
  have ha : ‖coreGl T (r, p)‖ < 1 / 4 := hx.1.2
  obtain ⟨a1, a2, ⟨v, a3, a4⟩, a5⟩ := coreAvg_eq_average' hβ hε k hT hr hx rfl ha0 ha
  obtain ⟨b1, b2, ⟨v', b3, b4⟩, b5⟩ := coreAvg_eq_average' hβ hε k hT hr hx' e ha0 ha
  have c1 : (coreAvg hε k T ((r, p'), h')).1 = (coreAvg hε k T ((r, p), h)).1 := by
    rw [a1, b1]; simp only [hg]
  have c2 : (coreAvg hε k T ((r, p'), h')).2.1 = (coreAvg hε k T ((r, p), h)).2.1 := by rw [a2, b2, c1]
  have c3 : ((coreAvg hε k T ((r, p'), h')).2.2.1 : S1) = ((coreAvg hε k T ((r, p), h)).2.2.1 : S1) := by
    have : v' = v := ContinuousMap.ext fun t => by rw [a3, b3, hg]
    rw [a4, b4, this]
  have c4 : ((coreAvg hε k T ((r, p'), h')).2.2.2 : S1) = ((coreAvg hε k T ((r, p), h)).2.2.2 : S1) := by
    rw [a5, b5, ← had.2, ← had'.2]
  refine ⟨⟨c1, c2, c3.trans (by rw [smul_zero, add_zero]; rfl), c4.trans (by rw [sub_zero, sub_zero]; rfl)⟩, ?_⟩
  set a := coreGl T (r, p) with hadef
  have d1 : coreAvg hε k T ((r, p), h) = avgPar hε k a p h := rfl
  have d2 : coreAvg hε k T ((r, p'), h') = avgPar hε k a p' h' := by rw [← e]; rfl
  rw [d1, d2] at c1 c2 c3 c4
  have eP : ∀ z, stdP T γ k (avgPar hε k a p' h') z = stdP T γ k (avgPar hε k a p h) z := fun z => by
    rw [stdP, stdP, c1, c3]
  have eN : ∀ z, stdN T γ k (avgPar hε k a p' h') z = stdN T γ k (avgPar hε k a p h) z := fun z => by
    rw [stdN, stdN, c2, c3, c4]
  have g1 : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength a), stdP T γ k p' z + glueVal β a h' z hz = stdP T γ k p z + glueVal β a h z hz :=
    fun z hz => by
      have := hg z hz
      rw [gluedMap_eq hβ k had, gluedMap_eq hβ k had'] at this
      exact this.symm
  have g2 : ∀ (z : HalfN) (hz : -glLength a ≤ z.1.1), stdN T γ k p' z + glueVal β a h' (upPt (glLength a) (glTwist a : S1) z hz)
      (upPt_le hz) = stdN T γ k p z + glueVal β a h (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz) := fun z hz => by
    have hl : lowPt (glLength a) (glTwist a : S1) (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz) = z :=
      Prod.ext (Subtype.ext (add_sub_cancel_right _ _)) (add_sub_cancel_right _ _)
    have := g1 (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz)
    rw [← stdN_lowPt k had _ (upPt_le hz), ← stdN_lowPt k had' _ (upPt_le hz), hl, add_assoc, add_assoc] at this
    exact add_left_cancel this
  have d3 : (coreMap hβ hγ hε k T ((r, p'), h')).2 = coreVal hβ hγ hε k a p' h' := by rw [coreMap_eq, e]
  rw [d3, coreMap_eq]
  refine val_ext (funext fun z => ?_) (funext fun z => ?_)
  · rw [valP_coreVal hβ hγ hε k ha0 ha h' T, valP_coreVal hβ hγ hε k ha0 ha h T]
    split_ifs with hz
    · rw [eP, sub_add_eq_add_sub, sub_add_eq_add_sub, g1 z hz]
    · rfl
  · rw [valN_coreVal hβ hγ hε k ha0 ha h' T, valN_coreVal hβ hγ hε k ha0 ha h T]
    split_ifs with hz
    · rw [eN, sub_add_eq_add_sub, sub_add_eq_add_sub, g2 z hz]
    · rfl

end Congr

/-! ## 3. The parameters of an element of `Z_D` -/

section Params

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)

/-- Two coordinates `Ξ` for the same `γ₀`. -/
lemma xi_change_dec (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (cx cy : ℝ) (m ϑ : S1) :
    xi hγ₀ x₁ y₁ (cx, cy, m, ϑ) = xi hγ₀ x₀ y₀
      (cx, cy, m + o.k • (x₁ -ᵥ x₀), ϑ + -((x₁ -ᵥ x₀) + (y₁ -ᵥ y₀))) := by
  have key : ∀ {γ' : S1 → RN N} (h : γ' ∈ o.cls), γ' = γ₀ → xi h x₁ y₁ (cx, cy, m, ϑ) = xi hγ₀ x₁ y₁ (cx, cy, m, ϑ) := by
    rintro _ _ rfl; rfl
  have h := xi_change hγ₀ 0 x₀ x₁ y₀ y₁ cx cy m ϑ
  rw [zero_add] at h
  exact (key _ (shiftLoop_zero γ₀)).symm.trans h

/-- **Two sets of parameters of an element of `Z_D`** differ by a rotation. -/
theorem zdLift_eq_iff (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (p p' : Par4) (w w' : (WeightedOrbit.sc o) 0) :
    zdLift hγ₀ x₁ y₁ (p', w') = zdLift hγ₀ x₀ y₀ (p, w) ↔
      RotPar (o.k : ℤ) (-(x₁ -ᵥ x₀)) (-(y₁ -ᵥ y₀)) p p' ∧
        w' = rotSc N o.δ o.δ_pos.le o.δ_mono (-(x₁ -ᵥ x₀)) (- -(y₁ -ᵥ y₀)) 0 w := by
  set a := x₁ -ᵥ x₀ with ha
  set b := y₁ -ᵥ y₀ with hb
  have h1 := zdCoord_change (o := o) x₀ y₀ a b (stdLift hγ₀ x₀ y₀ p, w)
  rw [ha, hb, vsub_vadd, vsub_vadd, ← ha, ← hb] at h1
  have h2 : zdLift hγ₀ x₁ y₁ (p', w') = zdLift hγ₀ x₀ y₀ (p, w) ↔
      (stdLift hγ₀ x₁ y₁ p', w') = (stdLift hγ₀ x₀ y₀ p, rotSc N o.δ o.δ_pos.le o.δ_mono (-a) b 0 w) := by
    rw [zdLift, zdLift, Equiv.symm_apply_eq]
    exact Eq.congr_right h1
  rw [h2, Prod.mk.injEq, stdLift, stdLift, xi_change_dec hγ₀ x₀ x₁ y₀ y₁, (xi hγ₀ x₀ y₀).injective.eq_iff, ← ha, ← hb,
    neg_neg]
  refine and_congr_left fun _ => ?_
  simp only [Prod.mk.injEq, RotPar, smul_neg, natCast_zsmul, sub_neg_eq_add]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
  · rw [← sub_eq_add_neg, sub_eq_iff_eq_add, add_assoc]

/-- `γ₀` as a continuous map. -/
def orbitLoop : C(S1, RN N) := ⟨γ₀, (o.isLoopEmbedding hγ₀).contMDiff.continuous⟩

lemma contDiff_orbitLoop : ContDiff ℝ ∞ fun t : ℝ => orbitLoop hγ₀ t := (o.isLoopEmbedding hγ₀).smooth.contDiff

lemma zdLift_fst_std (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (p : Par4) (w : (WeightedOrbit.sc o) 0) (z : HalfP) :
    (zdLift hγ₀ x₀ y₀ (p, w)).1.1 (sigmaP x₀ z) = stdP o.T (orbitLoop hγ₀) o.k p z + valP w z := by
  refine (orbitCover_fst hγ₀ x₀ y₀ p w z).trans ?_
  rw [stdP, natCast_zsmul]; rfl

lemma zdLift_snd_std (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (p : Par4) (w : (WeightedOrbit.sc o) 0) (z : HalfN) :
    (zdLift hγ₀ x₀ y₀ (p, w)).1.2.2 (sigmaN y₀ z) = stdN o.T (orbitLoop hγ₀) o.k p z + valN w z := by
  refine (orbitCover_snd hγ₀ x₀ y₀ p w z).trans ?_
  rw [stdN, natCast_zsmul, natCast_zsmul]; rfl

end Params

/-! ## 4. The map on `[0,1) × Z_D` -/

section Map

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {A : AveragingCoordinate (orbitLoop hγ₀)} {ε : ℝ} (hε : A.GoodRadius ε)

/-- `coreMap` for the orbit `o`. -/
def coreO : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0 → (coreSc N o.δ o.δ_pos.le o.δ_mono) 0 :=
  coreMap hβ (contDiff_orbitLoop hγ₀) hε o.k o.T

variable (D) in
/-- Parameters of an element of `Z_D`. -/
def someParam (u : ZD D o) : (zdSc o) 0 := surjInv (zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)) u

lemma zdLift_someParam (u : ZD D o) :
    zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (someParam D hγ₀ u) = u := surjInv_eq _ u

/-- **The second coretraction on `Z_D`**: `K ⊕̄ (r, u) = (r, coreZD r u)`. -/
def coreZD (r : ℝ) (u : ZD D o) : ZD D o :=
  zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)
    ((coreO hγ₀ hβ hε ((r, (someParam D hγ₀ u).1), (someParam D hγ₀ u).2)).1.2,
      (coreO hγ₀ hβ hε ((r, (someParam D hγ₀ u).1), (someParam D hγ₀ u).2)).2)

/-- **The map is given by `coreMap` in all coordinates.** -/
theorem coreZD_zdLift (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {r : ℝ} (hr : 0 ≤ r) {p : Par4} (hp : (r, p) ∈ corePar o.T)
    (w : (WeightedOrbit.sc o) 0) : coreZD hγ₀ hβ hε r (zdLift hγ₀ x₀ y₀ (p, w)) =
      zdLift hγ₀ x₀ y₀ ((coreO hγ₀ hβ hε ((r, p), w)).1.2, (coreO hγ₀ hβ hε ((r, p), w)).2) := by
  set s := someParam D hγ₀ (zdLift hγ₀ x₀ y₀ (p, w)) with hs
  have h1 : zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (s.1, s.2) = zdLift hγ₀ x₀ y₀ (p, w) :=
    zdLift_someParam hγ₀ _
  obtain ⟨h2, h3⟩ := (zdLift_eq_iff hγ₀ _ _ _ _ _ _ _ _).1 h1
  have h4 := coreMap_rotate (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono) hβ (contDiff_orbitLoop hγ₀) hε o.k o.T_pos hr h2 hp w
  rw [← h3] at h4
  exact (zdLift_eq_iff hγ₀ _ _ _ _ _ _ _ _).2 h4.2

/-- The set `V` (`vSet`) in the parameters. -/
theorem mem_vSet_zdLift_iff (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (r : Ico (0 : ℝ) 1) (p : Par4) (w : (WeightedOrbit.sc o) 0) :
    (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ vSet D o ↔ ((r : ℝ), p) ∈ corePar o.T := by
  refine Iff.trans ?_ (mem_corePar_iff o.T_pos r.2.1 r.2.2).symm
  change ((r : ℝ), zdC (zdLift hγ₀ x₀ y₀ (p, w))) ∈ lengthDomain o.T ↔ _
  rw [zdC_zdLift]

/-- **At `r = 0` the map is the identity.** -/
theorem coreZD_zero (u : ZD D o) : coreZD hγ₀ hβ hε 0 u = u := by
  have e := coreMap_of_zero (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono) hβ (contDiff_orbitLoop hγ₀) hε o.k o.T
    (someParam D hγ₀ u).1 (someParam D hγ₀ u).2
  rw [coreZD, coreO, e]
  exact zdLift_someParam hγ₀ u

/-- The map takes `V` to `V`. -/
theorem coreZD_mem_vSet {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) :
    (q.1, coreZD hγ₀ hβ hε q.1 q.2) ∈ vSet D o := by
  obtain ⟨r, u⟩ := q
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
  have hp := (mem_vSet_zdLift_iff hγ₀ _ _ r p w).1 hq
  rw [coreZD_zdLift hγ₀ hβ hε _ _ r.2.1 hp, mem_vSet_zdLift_iff]
  exact coreMap_mem_coreDom (x := (((r : ℝ), p), w)) hβ (contDiff_orbitLoop hγ₀) hε o.k hp

/-- The gluing parameter `a(r, u)` of `V` is `coreGl` in the parameters. -/
lemma coord_aBar_coreGl {x₀ : D.X.Dec} {y₀ : D.Y.Dec} {r : Ico (0 : ℝ) 1} {p : Par4} {w : (WeightedOrbit.sc o) 0}
    (h : (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ vSet D o) :
    GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ (p, w))) = coreGl o.T ((r : ℝ), p) := coord_aBar_zdLift hγ₀ x₀ y₀ h

/-- **The map does not change the gluing parameter.** -/
theorem aBar_coreZD {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) : aBar (q.1, coreZD hγ₀ hβ hε q.1 q.2) = aBar q := by
  obtain ⟨r, u⟩ := q
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
  have hp := (mem_vSet_zdLift_iff hγ₀ _ _ r p w).1 hq
  have h' := coreZD_mem_vSet hγ₀ hβ hε hq
  have e := coreZD_zdLift hγ₀ hβ hε (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) r.2.1 hp w
  have hC : zdC (coreZD hγ₀ hβ hε r (zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (p, w))) =
      zdC (zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (p, w)) := by
    rw [e, zdC_zdLift, zdC_zdLift]
    exact add_sub_add_right_eq_sub _ _ _
  rw [aBar_of_mem h', aBar_of_mem hq]
  refine GluePar.mk_eq_mk.2 ⟨Subtype.ext ?_, Or.inr ?_⟩
  · exact congrArg (orbitRho o.T r) hC
  · simp only; rw [e]; rfl

/-- The glued map of `(r, u)` on `Z_a` is `gluedMap` in the parameters. -/
theorem gluedFun_eq_gluedMap {x₀ : D.X.Dec} {y₀ : D.Y.Dec} {r : Ico (0 : ℝ) 1} {p : Par4} {w : (WeightedOrbit.sc o) 0}
    (h : (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ vPos D o) {a : D.GluePar} (ha : aBar (r, zdLift hγ₀ x₀ y₀ (p, w)) = a) {α : ℂ}
    (hα : GluePar.coord x₀ y₀ a = α) (z : HalfP) (hz : z.1.1 ≤ expProfile a.abs) (hz' : z.1.1 ≤ glLength α) :
    gluedFun β (r, zdLift hγ₀ x₀ y₀ (p, w)) (twoPt x₀ y₀ z (lowPt (expProfile a.abs) (glTwist (GluePar.coord x₀ y₀ a) : S1) z hz)) =
      gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k α p w z hz' := by
  subst ha hα
  have hl : expProfile (aBar (r, zdLift hγ₀ x₀ y₀ (p, w))).abs =
      glLength (GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ (p, w)))) := (glLength_coord _ _ _).symm
  rw [gluedFun, glueFun_twoPt β (abs_aBar_ne h) _ _ x₀ y₀ z hz, zdLift_fst_std, zdLift_snd_std, gluedMap]
  simp only [hl, tShift]
  congr 2
  exact Prod.ext (add_comm _ _) (zero_add _).symm

/-- **The glued map does not change**: `(r, u)` and `(r, coreZD r u)` have the same glued map on `Z_a` (Notes II, Lemma 3.54). -/
theorem gluedFun_coreZD {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vPos D o) :
    gluedFun β (q.1, coreZD hγ₀ hβ hε q.1 q.2) = gluedFun β q := by
  have h1 := aBar_coreZD hγ₀ hβ hε hq.1
  have h2 := coreZD_mem_vSet hγ₀ hβ hε hq.1
  obtain ⟨r, u⟩ := q
  set x₀ := Classical.arbitrary D.X.Dec
  set y₀ := Classical.arbitrary D.Y.Dec
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u
  have hp := (mem_vSet_zdLift_iff hγ₀ _ _ r p w).1 hq.1
  have e := coreZD_zdLift hγ₀ hβ hε x₀ y₀ r.2.1 hp w
  simp only at h1 h2 ⊢
  rw [e] at h1 h2 ⊢
  refine ext_twoPt (abs_aBar_ne hq) (fun z hz => gluedFun_of_notMem _ (by rwa [h1])) (fun z hz => gluedFun_of_notMem _ hz) x₀ y₀
    fun z hz => ?_
  have hα := coord_aBar_coreGl hγ₀ hq.1
  have hz' : z.1.1 ≤ glLength (coreGl o.T ((r : ℝ), p)) := by rw [← hα, glLength_coord]; exact hz
  rw [gluedFun_eq_gluedMap hγ₀ ⟨h2, hq.2⟩ h1 hα z hz hz', gluedFun_eq_gluedMap hγ₀ hq rfl hα z hz hz']
  exact gluedMap_coreMap hβ (contDiff_orbitLoop hγ₀) hε o.k o.T_pos hq.2 hp w z _

/-- **`⊕̄ (r, coreZD r u) = ⊕̄ (r, u)`** on `V`. -/
theorem glueBar_coreZD {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) :
    glueBar hβ (q.1, coreZD hγ₀ hβ hε q.1 q.2) = glueBar hβ q := by
  rcases q.1.2.1.eq_or_lt with h | h
  · refine (glueBar_node hβ (p := (q.1, coreZD hγ₀ hβ hε q.1 q.2)) h.symm).trans
      ((congrArg (YD.node hβ) ?_).trans (glueBar_node hβ (p := q) h.symm).symm)
    change coreZD hγ₀ hβ hε q.1 q.2 = q.2
    rw [← h, coreZD_zero]
  · have h2 := coreZD_mem_vSet hγ₀ hβ hε hq
    have e : gluedPt hβ (q.1, coreZD hγ₀ hβ hε q.1 q.2) = gluedPt hβ q := by
      refine XDot.ext' hβ ?_ ?_
      · exact (par_gluedPt hβ ⟨h2, h⟩).trans ((aBar_coreZD hγ₀ hβ hε hq).trans (par_gluedPt hβ ⟨hq, h⟩).symm)
      · exact (map_gluedPt hβ ⟨h2, h⟩).trans ((gluedFun_coreZD hγ₀ hβ hε ⟨hq, h⟩).trans (map_gluedPt hβ ⟨hq, h⟩).symm)
    have e' : gluePos hβ (q.1, coreZD hγ₀ hβ hε q.1 q.2) = gluePos hβ q := Prod.ext rfl e
    exact (glueBar_glued hβ (p := (q.1, coreZD hγ₀ hβ hε q.1 q.2)) h).trans
      ((congrArg (YD.glued hβ) e').trans (glueBar_glued hβ (p := q) h).symm)

/-! ### The map depends only on the glued element -/

variable (D ε) in
/-- **The smallness condition** on `V`: the middle curve of `u` is smaller than `ε/2`. -/
def coreZSmall : Set (Ico (0 : ℝ) 1 × ZD D o) :=
  {q | (((q.1 : ℝ), (someParam D hγ₀ q.2).1), (someParam D hγ₀ q.2).2) ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε}

include hβ in
theorem mem_coreZSmall_iff (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (r : Ico (0 : ℝ) 1) (p : Par4) (w : (WeightedOrbit.sc o) 0) :
    (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ coreZSmall D hγ₀ ε ↔
      (((r : ℝ), p), w) ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε := by
  have key : ∀ (x x' : D.X.Dec) (y y' : D.Y.Dec) (p p' : Par4) (w w' : (WeightedOrbit.sc o) 0),
      zdLift hγ₀ x' y' (p', w') = zdLift hγ₀ x y (p, w) →
      (((r : ℝ), p), w) ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε →
      (((r : ℝ), p'), w') ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε := by
    intro x x' y y' p p' w w' h h1
    obtain ⟨h2, rfl⟩ := (zdLift_eq_iff hγ₀ _ _ _ _ _ _ _ _).1 h
    exact coreSmall_rotate hβ o.k o.T_pos r.2.1 h2 h1
  have h1 : zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)
      ((someParam D hγ₀ (zdLift hγ₀ x₀ y₀ (p, w))).1, (someParam D hγ₀ (zdLift hγ₀ x₀ y₀ (p, w))).2) =
        zdLift hγ₀ x₀ y₀ (p, w) := zdLift_someParam hγ₀ _
  exact ⟨key _ _ _ _ _ _ _ _ h1.symm, key _ _ _ _ _ _ _ _ h1⟩

/-- **The second coretraction depends only on the glued element**: if `⊕̄ q = ⊕̄ q'` for `q, q'` with the smallness condition, then
the images agree.  So the map descends to the image of `coreZSmall` in `Y`. -/
theorem coreZD_eq_of_glueBar_eq {q q' : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) (hq' : q' ∈ coreZSmall D hγ₀ ε)
    (e : glueBar hβ q = glueBar hβ q') : coreZD hγ₀ hβ hε q.1 q.2 = coreZD hγ₀ hβ hε q'.1 q'.2 := by
  have er : q.1 = q'.1 := by rw [← rBarY_glueBar hβ q, e, rBarY_glueBar]
  obtain ⟨r, u⟩ := q
  obtain ⟨r', u'⟩ := q'
  obtain rfl : r = r' := er
  rcases r.2.1.eq_or_lt with h | h
  · rw [glueBar_node hβ h.symm, glueBar_node hβ h.symm] at e
    have e1 : u = u' := YD.node_injective hβ e
    rw [e1]
  set x₀ := Classical.arbitrary D.X.Dec
  set y₀ := Classical.arbitrary D.Y.Dec
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u
  obtain ⟨⟨p', w'⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u'
  have hs := (mem_coreZSmall_iff hγ₀ hβ _ _ r p w).1 hq
  have hs' := (mem_coreZSmall_iff hγ₀ hβ _ _ r p' w').1 hq'
  have hV := (mem_vSet_zdLift_iff hγ₀ x₀ y₀ r p w).2 hs.1
  have hV' := (mem_vSet_zdLift_iff hγ₀ x₀ y₀ r p' w').2 hs'.1
  have ea : aBar (r, zdLift hγ₀ x₀ y₀ (p', w')) = aBar (r, zdLift hγ₀ x₀ y₀ (p, w)) := by
    rw [← aBarY_glueBar hβ hV, ← aBarY_glueBar hβ hV', e]
  have ef : gluedFun β (r, zdLift hγ₀ x₀ y₀ (p, w)) = gluedFun β (r, zdLift hγ₀ x₀ y₀ (p', w')) := by
    rw [glueBar_glued hβ h, glueBar_glued hβ h] at e
    have e2 := congrArg (fun z : XD D o hβ => XDot.map hβ z.2) (YD.glued_injective hβ e)
    exact (map_gluedPt hβ ⟨hV, h⟩).symm.trans (e2.trans (map_gluedPt hβ ⟨hV', h⟩))
  have hα := coord_aBar_coreGl hγ₀ hV
  have hα' : coreGl o.T ((r : ℝ), p') = coreGl o.T ((r : ℝ), p) := by
    rw [← hα, ← ea]; exact (coord_aBar_coreGl hγ₀ hV').symm
  have := coreMap_congr_glued hβ (contDiff_orbitLoop hγ₀) hε o.k o.T_pos h hs hs' hα' fun z hz => by
    have hz' : z.1.1 ≤ expProfile (aBar (r, zdLift hγ₀ x₀ y₀ (p, w))).abs := by rw [← glLength_coord x₀ y₀, hα]; exact hz
    rw [← gluedFun_eq_gluedMap hγ₀ ⟨hV, h⟩ rfl hα z hz' hz, ← gluedFun_eq_gluedMap hγ₀ ⟨hV', h⟩ ea hα z hz' hz, ef]
  rw [coreZD_zdLift hγ₀ hβ hε x₀ y₀ r.2.1 hs.1, coreZD_zdLift hγ₀ hβ hε x₀ y₀ r.2.1 hs'.1]
  have h3 := (zdLift_eq_iff hγ₀ x₀ x₀ y₀ y₀ _ _ _ _).2 (by
    simp only [vsub_self, neg_zero]
    exact ⟨this.1, this.2.trans (rotSc_zero_apply _).symm⟩)
  exact h3.symm

/-! ### Sc-smoothness -/

/-- The parameters of the elements near a given one, as sc-smooth functions on `[0,1) × Z_D`. -/
lemma exists_coreSection (q₀ : Ico (0 : ℝ) 1 × ZD D o) : ∃ (U : Set (Ico (0 : ℝ) 1 × ZD D o))
    (f : Ico (0 : ℝ) 1 × ZD D o → (coreSc N o.δ o.δ_pos.le o.δ_mono) 0), q₀ ∈ U ∧ IsOpen U ∧
      (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (scPolyfold (coreSc N o.δ o.δ_pos.le o.δ_mono)) f U ∧
      ∀ q ∈ U, (f q).1.1 = q.1 ∧ zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) ((f q).1.2, (f q).2) = q.2 := by
  obtain ⟨W, κ, hW, hκ, hl⟩ := exists_zdLift_section (o := o) hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) q₀.2
  have hU : IsOpen (Prod.snd ⁻¹' W : Set (Ico (0 : ℝ) 1 × ZD D o)) := hκ.isOpen.preimage continuous_snd
  have h1 : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (scPolyfold (zdSc o)) (fun q => κ q.2) (Prod.snd ⁻¹' W) :=
    IsScSmoothOn.comp hκ ((isScSmoothMap_snd icoPolyfold (zdPolyfold D o)).mono hU (subset_univ _)) fun _ hq => hq
  have h2 : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (scPolyfold (ScBanach.const ℝ)) (fun q => (q.1 : ℝ))
      (Prod.snd ⁻¹' W) :=
    IsScSmoothOn.comp isScSmoothMap_ico_val ((isScSmoothMap_fst icoPolyfold (zdPolyfold D o)).mono hU (subset_univ _))
      (mapsTo_univ _ _)
  have h3 := IsScSmoothOn.comp (isScSmoothMap_op (fstSc (ScBanach.const Par4) (WeightedOrbit.sc o))) h1 (mapsTo_univ _ _)
  have h4 := IsScSmoothOn.comp (isScSmoothMap_op (sndSc (ScBanach.const Par4) (WeightedOrbit.sc o))) h1 (mapsTo_univ _ _)
  have h5 := IsScSmoothOn.comp (isScSmoothMap_op (constProdOp ℝ Par4)) (isScSmoothOn_sc_pair h2 h3) (mapsTo_univ _ _)
  exact ⟨_, fun q => (((q.1 : ℝ), (κ q.2).1), (κ q.2).2), hW, hU, isScSmoothOn_sc_pair h5 h4, fun q hq => ⟨rfl, hl _ hq⟩⟩

lemma mem_vSet_section {q : Ico (0 : ℝ) 1 × ZD D o} {x : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0} (h1 : x.1.1 = q.1)
    (h2 : zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (x.1.2, x.2) = q.2) :
    q ∈ vSet D o ↔ x ∈ coreDom N o.δ o.δ_pos.le o.δ_mono o.T := by
  obtain ⟨r, u⟩ := q
  obtain ⟨⟨r', p⟩, w⟩ := x
  obtain rfl : r' = r := h1
  change zdLift _ _ _ (p, w) = u at h2
  subst h2
  exact mem_vSet_zdLift_iff hγ₀ _ _ r p w

/-- **The second coretraction is sc-smooth on `V`** (Notes II, Lemma 3.55): `(r, u) ↦ coreZD r u`. -/
theorem isScSmoothOn_coreZD : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (zdPolyfold D o)
    (fun q => coreZD hγ₀ hβ hε q.1 q.2) (vSet D o) := by
  refine IsScSmoothOn.of_locally isOpen_vSet fun q₀ hq₀ => ?_
  obtain ⟨U, f, h0, hU, hf, h⟩ := exists_coreSection hγ₀ q₀
  have hV := (isOpen_vSet (D := D) (o := o)).inter hU
  refine ⟨_, hV, ⟨hq₀, h0⟩, inter_subset_left, ?_⟩
  have g1 := isScSmoothOn_sc (isOpen_coreDom o.T) (isScSmooth_coreMap (N := N) (h0 := o.δ_pos.le) (hmono := o.δ_mono) hβ
    (contDiff_orbitLoop hγ₀) hε o.k o.δ_pos o.T)
  have g2 := IsScSmoothOn.comp g1 (hf.mono hV inter_subset_right) fun q hq =>
    (mem_vSet_section hγ₀ (h _ hq.2).1 (h _ hq.2).2).1 hq.1
  let π : ScOperator (ScBanach.const (ℝ × Par4)) (ScBanach.const Par4) :=
    ⟨fun _ => ContinuousLinearMap.snd ℝ ℝ Par4, fun _ _ => rfl⟩
  have g3 := IsScSmoothOn.comp (isScSmoothMap_op (pairOp (π.comp (fstSc (ScBanach.const (ℝ × Par4)) (WeightedOrbit.sc o)))
    (sndSc _ _))) g2 (mapsTo_univ _ _)
  have g4 := IsScSmoothOn.comp (isScSmoothMap_zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)) g3
    (mapsTo_univ _ _)
  refine g4.congr fun q hq => ?_
  obtain ⟨e1, e2⟩ := h q hq.2
  have e3 := (mem_vSet_section hγ₀ e1 e2).1 hq.1
  have e4 : 0 ≤ (f q).1.1 := by rw [e1]; exact q.1.2.1
  have e5 := coreZD_zdLift hγ₀ hβ hε (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) e4 (p := (f q).1.2) e3 (f q).2
  rw [e1, e2] at e5
  refine Eq.trans ?_ e5.symm
  rw [← e1]; rfl

include hβ in
/-- **`coreZSmall` is open** in `[0,1) × Z_D`. -/
theorem isOpen_coreZSmall : IsOpen (coreZSmall D hγ₀ ε) := by
  refine isOpen_iff_mem_nhds.2 fun q₀ hq₀ => ?_
  obtain ⟨U, f, h0, hU, hf, h⟩ := exists_coreSection hγ₀ q₀
  have key : ∀ q ∈ U, q ∈ coreZSmall D hγ₀ ε ↔ f q ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε := fun q hq => by
    obtain ⟨e1, e2⟩ := h q hq
    have e3 := mem_coreZSmall_iff (ε := ε) hγ₀ hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) q.1 (f q).1.2 (f q).2
    rw [e2, ← e1] at e3
    exact e3
  exact mem_of_superset ((hf.continuousOn.isOpen_inter_preimage hU (isOpen_coreSmall o.T ε)).mem_nhds ⟨h0, (key _ h0).1 hq₀⟩)
    fun q hq => (key q hq.1).2 hq.2

/-! ### The neighbourhood of `{r = 0}` -/

/-- **The open neighbourhood of `{0} × Z_D`** given by `coreNhd`: the middle curves of `u` and of its image are smaller than `ε/2`. -/
def coreZNhd : Set (Ico (0 : ℝ) 1 × ZD D o) :=
  {q | (((q.1 : ℝ), (someParam D hγ₀ q.2).1), (someParam D hγ₀ q.2).2) ∈
    coreNhd N o.δ o.δ_pos.le o.δ_mono hβ (contDiff_orbitLoop hγ₀) hε o.k o.T}

theorem mem_coreZNhd_iff (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (r : Ico (0 : ℝ) 1) (p : Par4) (w : (WeightedOrbit.sc o) 0) :
    (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ coreZNhd (D := D) hγ₀ hβ hε ↔
      (((r : ℝ), p), w) ∈ coreNhd N o.δ o.δ_pos.le o.δ_mono hβ (contDiff_orbitLoop hγ₀) hε o.k o.T := by
  have key : ∀ (x x' : D.X.Dec) (y y' : D.Y.Dec) (p p' : Par4) (w w' : (WeightedOrbit.sc o) 0),
      zdLift hγ₀ x' y' (p', w') = zdLift hγ₀ x y (p, w) →
      (((r : ℝ), p), w) ∈ coreNhd N o.δ o.δ_pos.le o.δ_mono hβ (contDiff_orbitLoop hγ₀) hε o.k o.T →
      (((r : ℝ), p'), w') ∈ coreNhd N o.δ o.δ_pos.le o.δ_mono hβ (contDiff_orbitLoop hγ₀) hε o.k o.T := by
    intro x x' y y' p p' w w' h h1
    obtain ⟨h2, rfl⟩ := (zdLift_eq_iff hγ₀ _ _ _ _ _ _ _ _).1 h
    have h4 := coreMap_rotate (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono) hβ (contDiff_orbitLoop hγ₀) hε o.k o.T_pos
      r.2.1 h2 h1.1.1 w
    refine ⟨coreSmall_rotate hβ o.k o.T_pos r.2.1 h2 h1.1, ?_⟩
    have h5 := coreSmall_rotate hβ o.k o.T_pos r.2.1 h4.2.1 h1.2
    have h6 : ∀ (y : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0) (v : (WeightedOrbit.sc o) 0), y.2 = v →
        (((y.1.1, y.1.2), v) : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0) ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε →
          y ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε := by rintro y _ rfl hy; exact hy
    exact h6 _ _ h4.2.2 h5
  have h1 : zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)
      ((someParam D hγ₀ (zdLift hγ₀ x₀ y₀ (p, w))).1, (someParam D hγ₀ (zdLift hγ₀ x₀ y₀ (p, w))).2) =
        zdLift hγ₀ x₀ y₀ (p, w) := zdLift_someParam hγ₀ _
  exact ⟨key _ _ _ _ _ _ _ _ h1.symm, key _ _ _ _ _ _ _ _ h1⟩

theorem isOpen_coreZNhd : IsOpen (coreZNhd (D := D) hγ₀ hβ hε) := by
  refine isOpen_iff_mem_nhds.2 fun q₀ hq₀ => ?_
  obtain ⟨U, f, h0, hU, hf, h⟩ := exists_coreSection hγ₀ q₀
  have key : ∀ q ∈ U, q ∈ coreZNhd (D := D) hγ₀ hβ hε ↔
      f q ∈ coreNhd N o.δ o.δ_pos.le o.δ_mono hβ (contDiff_orbitLoop hγ₀) hε o.k o.T := fun q hq => by
    obtain ⟨e1, e2⟩ := h q hq
    have e3 := mem_coreZNhd_iff hγ₀ hβ hε (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) q.1 (f q).1.2 (f q).2
    rw [e2, ← e1] at e3
    exact e3
  exact mem_of_superset ((hf.continuousOn.isOpen_inter_preimage hU (isOpen_coreNhd hβ (contDiff_orbitLoop hγ₀) hε o.k o.δ_pos
    o.T)).mem_nhds ⟨h0, (key _ h0).1 hq₀⟩) fun q hq => (key q hq.1).2 hq.2

theorem coreZNhd_subset : coreZNhd (D := D) hγ₀ hβ hε ⊆ vSet D o := fun q hq => by
  have h := (mem_vSet_zdLift_iff hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) q.1 _ (someParam D hγ₀ q.2).2).2 hq.1.1
  have e : zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)
      ((someParam D hγ₀ q.2).1, (someParam D hγ₀ q.2).2) = q.2 := zdLift_someParam hγ₀ q.2
  rwa [e] at h

theorem zero_mem_coreZNhd {r : Ico (0 : ℝ) 1} (hr : (r : ℝ) = 0) (u : ZD D o) :
    (r, u) ∈ coreZNhd (D := D) hγ₀ hβ hε := by
  change (((r : ℝ), _), _) ∈ coreNhd N o.δ o.δ_pos.le o.δ_mono hβ (contDiff_orbitLoop hγ₀) hε o.k o.T
  rw [hr]; exact zero_mem_coreNhd hβ _ hε o.k o.T_pos _ _

/-- **The map is a retraction** of the neighbourhood `coreZNhd` of `{0} × Z_D` (Notes II, Theorem 3.53). -/
theorem coreZD_retraction {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZNhd (D := D) hγ₀ hβ hε) :
    (q.1, coreZD hγ₀ hβ hε q.1 q.2) ∈ coreZNhd (D := D) hγ₀ hβ hε ∧
      coreZD hγ₀ hβ hε q.1 (coreZD hγ₀ hβ hε q.1 q.2) = coreZD hγ₀ hβ hε q.1 q.2 := by
  obtain ⟨r, u⟩ := q
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
  have h1 := (mem_coreZNhd_iff hγ₀ hβ hε _ _ r p w).1 hq
  obtain ⟨h2, h3⟩ := (isScSmooth_coreMap_retraction hβ (contDiff_orbitLoop hγ₀) hε o.k o.δ_pos o.T_pos).2 _ h1 r.2.1
  have hp : ((r : ℝ), p) ∈ corePar o.T := h1.1.1
  have hp' : ((r : ℝ), (coreO hγ₀ hβ hε (((r : ℝ), p), w)).1.2) ∈ corePar o.T := h2.1.1
  simp only
  rw [coreZD_zdLift hγ₀ hβ hε _ _ r.2.1 hp, coreZD_zdLift hγ₀ hβ hε _ _ r.2.1 hp']
  refine ⟨(mem_coreZNhd_iff hγ₀ hβ hε _ _ r _ _).2 h2, ?_⟩
  exact congrArg (fun y : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0 => zdLift hγ₀ (Classical.arbitrary D.X.Dec)
    (Classical.arbitrary D.Y.Dec) (y.1.2, y.2)) h3

include hβ in
/-- **Summary** (Notes II, Theorem 3.53 and Lemmas 3.54, 3.55, near `r = 0`): for every weighted periodic orbit in `ℝᴺ` there are an open
neighbourhood `O ⊆ V` of `{0} × Z_D` in `[0,1) × Z_D` and a map `F` on it, sc-smooth, with `(r, F(r, u)) ∈ O`, `F(r, F(r, u)) = F(r, u)`,
`F(0, u) = u`, `⊕̄(r, F(r, u)) = ⊕̄(r, u)`, and `F` depends only on `⊕̄(r, u)`. -/
theorem exists_coreZD : ∃ (O : Set (Ico (0 : ℝ) 1 × ZD D o)) (F : ℝ → ZD D o → ZD D o), IsOpen O ∧
    O ⊆ vSet D o ∧ (∀ (r : Ico (0 : ℝ) 1) (u : ZD D o), (r : ℝ) = 0 → (r, u) ∈ O ∧ F r u = u) ∧
    (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (zdPolyfold D o) (fun q => F q.1 q.2) O ∧
    (∀ q ∈ O, (q.1, F q.1 q.2) ∈ O ∧ F q.1 (F q.1 q.2) = F q.1 q.2) ∧
    (∀ q ∈ O, glueBar hβ (q.1, F q.1 q.2) = glueBar hβ q) ∧
    ∀ q ∈ O, ∀ q' ∈ O, glueBar hβ q = glueBar hβ q' → F q.1 q.2 = F q'.1 q'.2 := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  obtain ⟨ε, hε⟩ := A.exists_goodRadius
  refine ⟨coreZNhd hγ₀ hβ hε, coreZD hγ₀ hβ hε, isOpen_coreZNhd hγ₀ hβ hε, coreZNhd_subset hγ₀ hβ hε,
    fun r u hr => ⟨zero_mem_coreZNhd hγ₀ hβ hε hr u, by rw [hr]; exact coreZD_zero hγ₀ hβ hε u⟩,
    (isScSmoothOn_coreZD hγ₀ hβ hε).mono (isOpen_coreZNhd hγ₀ hβ hε) (coreZNhd_subset hγ₀ hβ hε),
    fun q hq => coreZD_retraction hγ₀ hβ hε hq,
    fun q hq => glueBar_coreZD hγ₀ hβ hε (coreZNhd_subset hγ₀ hβ hε hq),
    fun q hq q' hq' e => coreZD_eq_of_glueBar_eq hγ₀ hβ hε hq.1 hq'.1 e⟩

end Map

end SFT

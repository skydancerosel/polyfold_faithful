import SFT.Building.CRUnglued
import SFT.Building.GluedLift
import SFT.Building.GluedFibre

/-!
# The Cauchy–Riemann operator of the glued maps as an sc-smooth section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 11.1 to 11.3 and §18.3; blueprint for the stable buildings, 15.1 and 15.2.

Let `w_x = ⊕̄(r, a, ũ)` be the glued map, `x = (r, a, ũ) ∈ hatDom`, with values in `ℝ × ℝᴺ`, and `𝒥 : ℝᴺ → End(ℝ × ℝᴺ)` a smooth family for which the trivial cylinders over the orbits at
the punctures are solutions, for example the extension of `J̃`. The principal part of the section is
`ξ(v, x) = 𝑓̂(½ [T w_x + 𝒥(w_x) T w_x j(v)] ∘ χ_v⁻¹)`, in the fixed space of forms on the surface before gluing.

* `cxOne 𝒥 q`: the map `ζ ↦ ζ - i 𝒥(q) ζ` of `(ℝ × ℝᴺ) ⊗ ℂ`, linear over `ℂ`; `cxPair T = (T, T ∘ j)`.
* `cxOne_rawCR`: `cxOne` maps the values of the operator of `CRUnglued.lean` to `(T, T j)`, `T = ½ [D g + 𝒥 D g j]`; on the discs this uses `𝒥(w)² D = -D`.
* `dsVal_rev`, `hatRho_rawCR`: at the two ends of a glued pair the values on `∂_s` are opposite, therefore `ρ_a` does not change the values at the points with `s < R/2 + 1`.
* **`exists_crSection`**: the section `ξ`, on `O × hatDom`, all necks at once, with `r_m = 0` and `a_e = 0` included.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ) {𝒥 : RN N → Tgt N →L[ℝ] Tgt N}

/-! ## 1. The complex linear map `1 - i 𝒥` -/

section Algebra

/-- `(a, b) ↦ (a + 𝒥(q) b, b - 𝒥(q) a)`, that is `ζ ↦ ζ - i 𝒥(q) ζ`. -/
def cxOne (𝒥 : RN N → Tgt N →L[ℝ] Tgt N) (q : RN N) : Cx (RN N) →L[ℝ] Cx (RN N) :=
  ContinuousLinearMap.id ℝ (Cx (RN N)) +
    ((𝒥 q ∘L ContinuousLinearMap.snd ℝ (Tgt N) (Tgt N)).prod (-(𝒥 q ∘L ContinuousLinearMap.fst ℝ (Tgt N) (Tgt N))))

lemma cxOne_apply (q : RN N) (z : Cx (RN N)) : cxOne 𝒥 q z = (z.1 + 𝒥 q z.2, z.2 - 𝒥 q z.1) := by
  rw [sub_eq_add_neg]; rfl

lemma cxOne_mulI (q : RN N) (z : Cx (RN N)) : cxOne 𝒥 q (mulI (RN N) z) = mulI (RN N) (cxOne 𝒥 q z) := by
  rw [cxOne_apply, cxOne_apply, mulI_apply, mulI_apply]
  refine Prod.ext ?_ ?_
  · simp only; abel
  · simp only [map_neg, sub_neg_eq_add]

lemma contDiff_cxOne (h : ContDiff ℝ ∞ 𝒥) : ContDiff ℝ ∞ (cxOne 𝒥) := by
  have h1 : ContDiff ℝ ∞ fun q => (𝒥 q ∘L ContinuousLinearMap.snd ℝ (Tgt N) (Tgt N) : Cx (RN N) →L[ℝ] Tgt N) := h.clm_comp contDiff_const
  have h2 : ContDiff ℝ ∞ fun q => (-(𝒥 q ∘L ContinuousLinearMap.fst ℝ (Tgt N) (Tgt N)) : Cx (RN N) →L[ℝ] Tgt N) := (h.clm_comp contDiff_const).neg
  have h3 : cxOne 𝒥 = fun q => ContinuousLinearMap.id ℝ (Cx (RN N)) + (ContinuousLinearMap.inl ℝ (Tgt N) (Tgt N) ∘L (𝒥 q ∘L ContinuousLinearMap.snd ℝ (Tgt N) (Tgt N)) +
      ContinuousLinearMap.inr ℝ (Tgt N) (Tgt N) ∘L (-(𝒥 q ∘L ContinuousLinearMap.fst ℝ (Tgt N) (Tgt N)))) := funext fun q => ContinuousLinearMap.ext fun z => by
    rw [cxOne_apply]
    refine Prod.ext ?_ ?_
    · simp
    · simp [sub_eq_add_neg]
  rw [h3]
  exact contDiff_const.add ((contDiff_const.clm_comp h1).add (contDiff_const.clm_comp h2))

/-- **The form `(T, T ∘ j)`**, the `ℂ`-valued form of an anti-linear `T`. -/
def cxPair {X : NodedSurface} (y : X.S) (T : E2 →L[ℝ] Tgt N) : E2 →L[ℝ] Cx (RN N) := T.prod (T ∘L X.j.J y)

lemma cxPair_apply {X : NodedSurface} (y : X.S) (T : E2 →L[ℝ] Tgt N) (v : E2) : cxPair y T v = (T v, T (X.j.J y v)) := rfl

lemma cxPair_anti {X : NodedSurface} (y : X.S) (T : E2 →L[ℝ] Tgt N) (v : E2) : cxPair y T (X.j.J y v) = -mulI (RN N) (cxPair y T v) := by
  rw [cxPair_apply, cxPair_apply, EndBundle.J_J, map_neg, mulI_apply]
  exact Prod.ext (neg_neg _).symm rfl

/-- In the core: `(½ D g, ½ D g j)` is mapped to `(T, T j)`. -/
lemma cxOne_crForm {X : NodedSurface} (q : RN N) (y : X.S) (g : E2 →L[ℝ] E2) (D : E2 →L[ℝ] Tgt N) :
    cxOne 𝒥 q ∘L EndSystem.crForm (mulI (RN N)) (inlC N) y g D = cxPair y (EndSystem.crForm (𝒥 q) (ContinuousLinearMap.id ℝ (Tgt N)) y g D) := by
  ext1 v
  rw [ContinuousLinearMap.comp_apply, crForm_apply, cxPair_apply, crForm_apply, crForm_apply, cxOne_apply, EndBundle.J_J]
  simp only [inlC, ContinuousLinearMap.inl_apply, mulI_apply, neg_zero, ContinuousLinearMap.id_apply, map_neg, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
    add_zero, zero_add, map_smul, smul_add, smul_neg]
  exact Prod.ext rfl (sub_eq_add_neg _ _)

lemma cxOne_inl (q : RN N) (v : Tgt N) : cxOne 𝒥 q (inlC N v) = (v, -𝒥 q v) := by
  refine (cxOne_apply q (v, 0)).trans ?_
  simp only [map_zero, add_zero, zero_sub]

end Algebra

/-! ## 2. The values of the operator -/

section Values

variable {g : (NodedSurface.sigma Y).S → E2 →L[ℝ] E2} {w : (NodedSurface.sigma Y).S → Tgt N}

/-- The points with `s < R/2 + 1` are used for the glued surface. -/
lemma mid_subset_kept {x : (GSp δ hB N) 0} (hx : x ∈ hatDom hB) {y : (NodedSurface.sigma Y).S} (hy : y ∈ (𝔅.necks hB).mid (hatPar x)) : y ∈ (𝔅.necks hB).kept (hatPar x) := by
  rcases Necks.below_cases (Necks.NeckGluing.mid_pos (hatPar_mem hx)) hy with h | ⟨i, b, p, h0, h1, h2, rfl⟩
  · exact (𝔅.necks hB).kept_of_notMem_active h
  · exact (𝔅.necks hB).polar_mem_kept h1 (by linarith)

/-- **The values after `1 - i 𝒥`**: at a point off the discs, and at a point of a disc if `g = id` there and `𝒥(w)² = -1` on the image of `T w`. -/
theorem cxOne_rawCR {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts)
    (h : ∀ x ∈ (endSystem δ hB).pts, y ∈ (𝔅.chart x).symm '' closedBall 0 1 → (∀ v, g y v = v) ∧
      ∀ v, 𝒥 (w y).2 (𝒥 (w y).2 ((NodedSurface.sigma Y).d w y v)) = -(NodedSurface.sigma Y).d w y v) :
    cxOne 𝒥 (w y).2 ∘L rawCR 𝔅 hB 𝒥 g w y =
      cxPair (X := NodedSurface.sigma Y) y (EndSystem.crForm (X := NodedSurface.sigma Y) (𝒥 (w y).2) (ContinuousLinearMap.id ℝ (Tgt N)) y (g y) ((NodedSurface.sigma Y).d w y)) := by
  set T := EndSystem.crForm (X := NodedSurface.sigma Y) (𝒥 (w y).2) (ContinuousLinearMap.id ℝ (Tgt N)) y (g y) ((NodedSurface.sigma Y).d w y) with hT
  by_cases hd : ∃ x ∈ (endSystem δ hB).pts, y ∈ (𝔅.chart x).symm '' closedBall 0 1
  swap
  · have h1 : ∀ x ∈ (endSystem δ hB).finite_pts.toFinset, surfCut (farCut 1) (𝔅.chart x) y = 0 := fun x hx => by
      have hx := (endSystem δ hB).finite_pts.mem_toFinset.1 hx
      exact surfCut_eq_zero (isCut_farCut hx zero_le_one) fun h => hd ⟨x, hx, h⟩
    rw [rawCR, ptsCut, Finset.sum_eq_zero h1, Finset.sum_eq_zero fun x hx => by rw [h1 x hx, zero_smul], sub_zero, one_smul, add_zero, cxOne_crForm]
  obtain ⟨x, hx, hyd⟩ := hd
  obtain ⟨hg, hs⟩ := h x hx hyd
  have hdx := 𝔅.isDisk hB hx
  have h2 : ∑ x ∈ (endSystem δ hB).finite_pts.toFinset, surfCut (farCut 1) (𝔅.chart x) y • ((endSystem δ hB).cxBundle (RN N)).antiForm (𝔅.chart x) y (inlC N (dsVal 𝒥 w (𝔅.chart x) y)) =
      surfCut (farCut 1) (𝔅.chart x) y • ((endSystem δ hB).cxBundle (RN N)).antiForm (𝔅.chart x) y (inlC N (dsVal 𝒥 w (𝔅.chart x) y)) := by
    refine Finset.sum_eq_single x (fun x' hx' hne => ?_) fun h => absurd ((endSystem δ hB).finite_pts.mem_toFinset.2 hx) h
    have hx' := (endSystem δ hB).finite_pts.mem_toFinset.1 hx'
    rw [surfCut_eq_zero (isCut_farCut hx' zero_le_one) fun h => Set.disjoint_left.1 (𝔅.disjoint_disc ((mem_pts_iff hB).1 hx) ((mem_pts_iff hB).1 hx') hne.symm) hyd h, zero_smul]
  have hys : y ∈ (𝔅.chart x).source := by
    obtain ⟨z, hz, rfl⟩ := hyd
    exact (𝔅.chart x).map_target (hdx.target hz)
  have h0 : 𝔅.chart x y ≠ 0 := fun h => hy (by
    have h3 := (𝔅.chart x).left_inv hys
    rw [h, ← hdx.hol.2.1, (𝔅.chart x).left_inv hdx.hol.1] at h3
    exact h3 ▸ hx)
  -- the anti-linear form
  have h3 : cxOne 𝒥 (w y).2 ∘L ((endSystem δ hB).cxBundle (RN N)).antiForm (𝔅.chart x) y (inlC N (dsVal 𝒥 w (𝔅.chart x) y)) = cxPair (X := NodedSurface.sigma Y) y T := by
    refine anti_ext (X := NodedSurface.sigma Y) (J₀ := mulI (RN N)) hdx.hol hys h0 (fun v => ?_) (cxPair_anti y T) ?_
    · rw [ContinuousLinearMap.comp_apply, EndBundle.antiForm_anti _ hy hdx.hol hys, map_neg, ContinuousLinearMap.comp_apply]
      exact congrArg Neg.neg (cxOne_mulI _ _)
    · rw [ContinuousLinearMap.comp_apply, EndBundle.antiForm_ds _ hdx.hol hys h0]
      refine (cxOne_inl _ (dsVal 𝒥 w (𝔅.chart x) y)).trans ?_
      rw [cxPair_apply, hT, crForm_apply, crForm_apply, EndBundle.J_J, hg, hg, hg]
      simp only [ContinuousLinearMap.id_apply, dsVal, map_smul, map_add, map_neg, hs]
      refine Prod.ext rfl ?_
      rw [← smul_neg]
      congr 1; abel
  rw [rawCR, h2, ptsCut_of_mem 𝔅 hB zero_le_one hx hyd, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, h3, cxOne_crForm, ← hT, ← add_smul,
    sub_add_cancel, one_smul]

end Values

/-! ## 3. The two ends of a glued pair -/

section Rev

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- The glued map takes the same values at the two descriptions of a point of a neck. -/
lemma glueMap_rev {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
    (i : (NodedSurface.sigma Y).nodes) (h0 : hatPar x i ≠ 0) (b : Bool) {s t : ℝ} (hs : 0 < s) (hs' : s < glLength (hatPar x i)) :
    glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t))) =
      glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) (glLength (hatPar x i) - s, glTwist (hatPar x i) - t))) := by
  rw [glueMap_neckT 𝔅 L hB hβ hk hx i h0 b hs.le hs', glueMap_neckT 𝔅 L hB hβ hk hx i h0 (!b) (by linarith) (by linarith), Bool.not_not, sub_sub_cancel, sub_sub_cancel,
    show glLength (hatPar x i) - s - glLength (hatPar x i) / 2 = -(s - glLength (hatPar x i) / 2) by ring, neg_neg, add_comm]

/-- A lift `u` of the glued map: `s_i ∗ u` is the glued map at the points used for the glued surface. -/
def IsLiftOf (β : ℝ → ℝ) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (x : (GSp δ hB N) 0) (u : (NodedSurface.sigma Y).S → Tgt N) : Prop :=
  ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = tShift (gluedShift x.1 (flo hB y)) (u y)

variable {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)} {x : (GSp δ hB N) 0} (hx : x ∈ hatDom hB) {u : (NodedSurface.sigma Y).S → Tgt N}
  (hu : IsLiftOf 𝔅 L hB β hk x u) (hud : ∀ y ∉ (endSystem δ hB).pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, Tgt N) u y)
include hβ hx hu

/-- Near the middle of a neck the lifts at the two ends differ by a shift. -/
lemma lift_rev {i : (NodedSurface.sigma Y).nodes} (h0 : hatPar x i ≠ 0) (b : Bool) {q : ℝ × ℝ} (hq : |q.1 - glLength (hatPar x i) / 2| < 3) :
    u ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) q) =
      u ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) (glLength (hatPar x i) - q.1, glTwist (hatPar x i) - q.2)) +
        (gluedShift x.1 (flo hB ((𝔅.necks hB).pt (i, !b))) - gluedShift x.1 (flo hB ((𝔅.necks hB).pt (i, b))), 0) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  have h5 := five_lt_glLength h0 (hatPar_mem hx i)
  have a1 : 0 ≤ q.1 := by linarith
  have a2 : 0 ≤ (glLength (hatPar x i) - q.1, glTwist (hatPar x i) - q.2).1 := by simp only; linarith
  have h3 := glueMap_rev 𝔅 L hB hβ hk hx.1 i h0 b (s := q.1) (t := q.2) (by linarith) (by linarith)
  have h4 := hu _ (((𝔅.necks hB).disk (i, b)).polar_notMem a1) ((𝔅.necks hB).polar_mem_kept a1 (by linarith))
  have h6 := hu _ (((𝔅.necks hB).disk (i, !b)).polar_notMem a2) ((𝔅.necks hB).polar_mem_kept a2 (by simp only; linarith))
  have h7 := (h4.symm.trans h3).trans h6
  rw [necks_φ, necks_φ, flo_polar 𝔅 hB ((𝔅.necks hB).mem _) a1, flo_polar 𝔅 hB ((𝔅.necks hB).mem _) a2, ← necks_φ, ← necks_φ] at h7
  have h8 := congrArg Prod.fst h7
  have h9 := congrArg Prod.snd h7
  simp only [tShift] at h8 h9
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add]; linarith
  · simp only [Prod.snd_add, add_zero]; exact h9

include hud in
/-- **At the two ends of a glued pair the values on `∂_s` are opposite.** -/
theorem dsVal_rev {i : (NodedSurface.sigma Y).nodes} (h0 : hatPar x i ≠ 0) (b : Bool) {s t : ℝ} (hs : |s - glLength (hatPar x i) / 2| < 3) :
    dsVal 𝒥 u ((𝔅.necks hB).φ (i, !b)) ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) (glLength (hatPar x i) - s, glTwist (hatPar x i) - t)) =
      -dsVal 𝒥 u ((𝔅.necks hB).φ (i, b)) ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have h5 := five_lt_glLength h0 (hatPar_mem hx i)
  have a1 : 0 ≤ (s, t).1 := by simp only; linarith
  have a2 : 0 ≤ (glLength (hatPar x i) - s, glTwist (hatPar x i) - t).1 := by simp only; linarith
  have d1 := (𝔅.necks hB).disk (i, b)
  have d2 := (𝔅.necks hB).disk (i, !b)
  have m1 := hud _ (d1.polar_notMem a1)
  have m2 := hud _ (d2.polar_notMem a2)
  have t1 : expPolar (s, t) ∈ ((𝔅.necks hB).φ (i, b)).target := d1.expPolar_mem a1
  have t2 : expPolar (glLength (hatPar x i) - s, glTwist (hatPar x i) - t) ∈ ((𝔅.necks hB).φ (i, !b)).target := d2.expPolar_mem a2
  have e1 := fderiv_polar d1.hol t1 m1
  have e2 := fderiv_polar d2.hol t2 m2
  -- the derivatives
  have h3 : HasFDerivAt (fun q => u ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) q)) _ (glLength (hatPar x i) - s, glTwist (hatPar x i) - t) :=
    (NodedSurface.d_polar d2.hol t2 m2).differentiableAt.hasFDerivAt
  have h4 : HasFDerivAt (fun q : ℝ × ℝ => (glLength (hatPar x i) - q.1, glTwist (hatPar x i) - q.2)) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (s, t)).const_sub (glLength (hatPar x i), glTwist (hatPar x i))
    exact h
  have h6 := (HasFDerivAt.comp (s, t) h3 h4).add_const (gluedShift x.1 (flo hB ((𝔅.necks hB).pt (i, !b))) - gluedShift x.1 (flo hB ((𝔅.necks hB).pt (i, b))), (0 : RN N))
  have h7 : (fun q => u ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) q)) =ᶠ[𝓝 (s, t)] fun q =>
      ((fun q => u ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) q)) ∘ fun q : ℝ × ℝ => (glLength (hatPar x i) - q.1, glTwist (hatPar x i) - q.2)) q +
        (gluedShift x.1 (flo hB ((𝔅.necks hB).pt (i, !b))) - gluedShift x.1 (flo hB ((𝔅.necks hB).pt (i, b))), (0 : RN N)) := by
    have ho : IsOpen {q : ℝ × ℝ | |q.1 - glLength (hatPar x i) / 2| < 3} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds hs] with q hq using lift_rev 𝔅 L hB hβ hx hu h0 b hq
  have h8 := (h6.congr_of_eventuallyEq h7).fderiv
  have h9 : ∀ v, fderiv ℝ (fun q => u ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) q)) (s, t) v =
      -fderiv ℝ (fun q => u ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) q)) (glLength (hatPar x i) - s, glTwist (hatPar x i) - t) v := fun v => by
    rw [h8, ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg]; rfl
  have h10 := congrArg Prod.snd (lift_rev 𝔅 L hB hβ hx hu h0 b (q := (s, t)) hs)
  rw [Prod.snd_add, add_zero] at h10
  rw [dsVal, dsVal, ← e1.1, ← e1.2, ← e2.1, ← e2.2, h9, h9, h10, map_neg, ← neg_add, smul_neg, neg_neg]

variable {g : (NodedSurface.sigma Y).S → E2 →L[ℝ] E2}

omit hβ hx hu in
/-- The value on `∂_s` for `s ≥ 2`. -/
lemma rawCR_ds (q : (NodedSurface.sigma Y).nodes × Bool) {p : ℝ × ℝ} (hp : 2 ≤ p.1) :
    rawCR 𝔅 hB 𝒥 g u ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q) p) ((NodedSurface.sigma Y).ds ((𝔅.necks hB).φ q) ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q) p)) =
      inlC N (dsVal 𝒥 u ((𝔅.necks hB).φ q) ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q) p)) := by
  have hx := (𝔅.necks hB).mem q
  have hp0 : 0 ≤ p.1 := by linarith
  have hd := (𝔅.necks hB).disk q
  have hyd : (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q) p ∈ (𝔅.chart ((𝔅.necks hB).pt q)).symm '' closedBall 0 1 := polar_mem_disc _ hp0
  have h1 : surfCut (farCut 1) (𝔅.chart ((𝔅.necks hB).pt q)) ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q) p) = 1 := by
    rw [← ptsCut_of_mem 𝔅 hB zero_le_one hx hyd]
    exact (ptsCut_polar 𝔅 hB zero_le_one hx hp0).trans (Real.smoothTransition.one_of_one_le (by linarith))
  rw [rawCR, ptsCut_of_mem 𝔅 hB zero_le_one hx hyd, h1, sub_self, zero_smul, zero_add, Finset.sum_eq_single ((𝔅.necks hB).pt q) (fun x' hx' hne => ?_) fun h =>
    absurd ((endSystem δ hB).finite_pts.mem_toFinset.2 hx) h, h1, one_smul]
  · refine EndBundle.antiForm_ds _ hd.hol (hd.polar_mem hp0) ?_ _
    rw [hd.apply_polar hp0]
    exact expPolar_ne_zero _
  · have hx' := (endSystem δ hB).finite_pts.mem_toFinset.1 hx'
    rw [surfCut_eq_zero (isCut_farCut hx' zero_le_one) fun h => Set.disjoint_left.1 (𝔅.disjoint_disc ((mem_pts_iff hB).1 hx) ((mem_pts_iff hB).1 hx') hne.symm) hyd h, zero_smul]

include hud in
/-- **`ρ_a` does not change the values at the points with `s < R/2 + 1`.** -/
theorem hatRho_rawCR {ξ : (formSc N δ hB) 0} (hξ : ∀ y ∉ (endSystem δ hB).pts, evF 0 y ξ = rawCR 𝔅 hB 𝒥 g u y) {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts)
    (hym : y ∈ (𝔅.necks hB).mid (hatPar x)) : evF 0 y (hatRho 𝔅 hB hβ (hatPar x) 0 ξ) = rawCR 𝔅 hB 𝒥 g u y := by
  have ha := hatPar_mem hx
  rcases Necks.below_cases (Necks.NeckGluing.mid_pos ha) hym with h | ⟨i, b, ⟨s, t⟩, h0, hs, hs', rfl⟩
  · exact (Necks.hatOp_off _ _ _ _ _ _ _ _ h).trans (hξ y hy)
  have h5 := ten_lt ha h0
  have hd := (𝔅.necks hB).disk (i, b)
  have hd' := (𝔅.necks hB).disk (i, !b)
  rw [← hξ _ hy]
  refine anti_ext (X := NodedSurface.sigma Y) (J₀ := mulI (RN N)) hd.hol (hd.polar_mem hs) (by rw [hd.apply_polar hs]; exact expPolar_ne_zero _)
    ((EndBundle.ev_mem_forms _ _).1.anti _ hy) ((EndBundle.ev_mem_forms _ _).1.anti _ hy) ?_
  have h1 := ((𝔅.necks hB).hat_neck mulI_mulI (crdCx N) hβ ha h0 b ξ (t := t) hs).1 (by simp only at hs'; linarith)
  refine h1.trans ?_
  simp only at hs hs'
  rw [hβ.one_of_le _ (by linarith), one_smul, Necks.hatPlus]
  by_cases h2 : s ≤ glLength (hatPar x i) / 2 - 1
  · rw [hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_smul, zero_smul, sub_zero]; rfl
  · have h3 : (𝔅.necks hB).neckVal (i, !b) (fun y => evF 0 y ξ) (glLength (hatPar x i) - s, glTwist (hatPar x i) - t) =
        -(𝔅.necks hB).neckVal (i, b) (fun y => evF 0 y ξ) (s, t) := by
      have a2 : 2 ≤ (glLength (hatPar x i) - s, glTwist (hatPar x i) - t).1 := by simp only; linarith
      rw [Necks.neckVal, Necks.neckVal]
      rw [hξ _ hy, hξ _ (hd'.polar_notMem (by linarith)), rawCR_ds 𝔅 hB (i, !b) a2, rawCR_ds 𝔅 hB (i, b) (p := (s, t)) (by simp only; linarith),
        dsVal_rev 𝔅 L hB hβ hx hu hud h0 b (abs_lt.2 ⟨by linarith, by linarith⟩), map_neg]
    refine (congrArg (fun v => β (s - glLength (hatPar x i) / 2) • (𝔅.necks hB).neckVal (i, b) (fun y => evF 0 y ξ) (s, t) - β (-(s - glLength (hatPar x i) / 2)) • v) h3).trans ?_
    rw [smul_neg, sub_neg_eq_add, ← add_smul, add_comm (β _), hβ.symm, one_smul]
    rfl

end Rev

/-! ## 4. The section -/

section Section

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {O : Set V}

variable (β) in
/-- The glued map `w_x` along the projection to the glued surface. -/
def gluedAt {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (x : (GSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : Tgt N :=
  glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)

variable (𝒥) in
/-- **The operator along the glued map**: `T(v) = ½ [T w (g v) + 𝒥(w) T w (g (j v))]`, with `w = w_x`. For `g = χ⁻¹` it is `½ [T w_x + 𝒥(w_x) T w_x j(v)] ∘ χ⁻¹`. -/
def gluedCR (β : ℝ → ℝ) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (g : (NodedSurface.sigma Y).S → E2 →L[ℝ] E2) (x : (GSp δ hB N) 0)
    (y : (NodedSurface.sigma Y).S) : E2 →L[ℝ] Tgt N :=
  EndSystem.crForm (X := NodedSurface.sigma Y) (𝒥 (gluedAt 𝔅 L hB β hk x y).2) (ContinuousLinearMap.id ℝ (Tgt N)) y (g y) ((NodedSurface.sigma Y).d (gluedAt 𝔅 L hB β hk x) y)

include hβ in
/-- **15.1 and 15.2: the principal part of the Cauchy–Riemann section is sc-smooth.** There is an sc-smooth map `ξ` on `O × hatDom`, with values in the fixed space of forms on the surface
before gluing, for all necks at once and also at the points with `r_m = 0` and `a_e = 0`, such that `ρ_a ξ(v, x) = ξ(v, x)`, and at the points `y` with `s < R/2 + 1`, whose images cover the
glued surface, `ξ(v, x)(y) = (T, T ∘ j)` for the operator `T` along the glued map `w_x`. On the closed discs this holds where `g = id` and `𝒥(w_x)² = -1` on the image of `T w_x`; both hold
on all discs if `w_x` has values in `ℝ × Q`. -/
theorem exists_crSection (hJ : IsCRField L 𝒥) (hO : IsOpen O) {g : V → (NodedSurface.sigma Y).S → E2 →L[ℝ] E2} (hg : IsSmoothEnd (endSystem δ hB) O g) :
    ∃ ξ : V × (GSp δ hB N) 0 → (formSc N δ hB) 0, IsScSmooth (E := (ScBanach.const V).prod (GSp δ hB N)) (F := formSc N δ hB) (O ×ˢ hatDom hB) ξ ∧
      ∀ v ∈ O, ∀ x ∈ hatDom hB, hatRho 𝔅 hB hβ (hatPar x) 0 (ξ (v, x)) = ξ (v, x) ∧
        ∀ (k : ∀ c, AlmostComplexStructure E2 (Y c).S) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)), ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).mid (hatPar x) →
          (∀ x' ∈ (endSystem δ hB).pts, y ∈ (𝔅.chart x').symm '' closedBall 0 1 → (∀ e, g v y e = e) ∧
            ∀ e, 𝒥 (gluedAt 𝔅 L hB β hk x y).2 (𝒥 (gluedAt 𝔅 L hB β hk x y).2 ((NodedSurface.sigma Y).d (gluedAt 𝔅 L hB β hk x) y e)) =
              -(NodedSurface.sigma Y).d (gluedAt 𝔅 L hB β hk x) y e) →
          evF 0 y (ξ (v, x)) = cxPair (X := NodedSurface.sigma Y) y (gluedCR 𝔅 L hB 𝒥 β hk (g v) x y) := by
  classical
  let _ := hB.fintypeFree
  let k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S := fun c => (Y c).j
  have hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c) := fun c z y _ => rfl
  let r := ScRetraction.id (isRelOpen_hatDom (N := N) hB)
  obtain ⟨M, hM, hM'⟩ := exists_unglued 𝔅 L hB hJ hO hg
  obtain ⟨Γ, hΓ, -, -, hΓ'⟩ := exists_lift 𝔅 L hB hβ (isRelOpen_hatDom (N := N) hB).isScDomain Subset.rfl
  obtain ⟨P, i1, i2, i3, 𝒟, e1, -, e3⟩ := exists_glueData 𝔅 L hB hβ hk₀ r Subset.rfl (A := univ) fun _ _ _ _ _ _ => mem_univ _
  have hd : IsRelOpenInQuadrant ((ScBanach.const V).prod (GSp δ hB N)) (univ ×ˢ {x | ∀ m, 0 ≤ x.1 m}) (O ×ˢ hatDom hB) :=
    IsRelOpenInQuadrant.prod ⟨isPartialQuadrant_univ _, O, hO, (inter_univ _).symm⟩ (isRelOpen_hatDom hB)
  have hd := hd.isScDomain
  have hc := contDiff_cxOne hJ.smooth
  have p1 : IsScSmooth (E := (ScBanach.const V).prod (GSp δ hB N)) (F := ScBanach.const V) (O ×ˢ hatDom hB) fun p => p.1 := (fstSc _ _).isScSmooth hd
  have p2 : IsScSmooth (E := (ScBanach.const V).prod (GSp δ hB N)) (F := GSp δ hB N) (O ×ˢ hatDom hB) fun p => p.2 := (sndSc _ _).isScSmooth hd
  have s1 : IsScSmooth (E := (ScBanach.const V).prod (GSp δ hB N)) (F := ZSp δ hB N) (O ×ˢ hatDom hB) fun p => Γ p.2 :=
    IsScSmooth.comp hd (isRelOpen_hatDom (N := N) hB).isScDomain hΓ p2 fun _ hp => hp.2
  have hOu : IsScDomain ((ScBanach.const V).prod (ZSp δ hB N)) (O ×ˢ univ) :=
    (IsRelOpenInQuadrant.prod_univ (E := ScBanach.const V) (C := univ) (U := O) ⟨isPartialQuadrant_univ _, O, hO, (inter_univ _).symm⟩ (ZSp δ hB N)).isScDomain
  have s2 : IsScSmooth (E := (ScBanach.const V).prod (GSp δ hB N)) (F := formSc N δ hB) (O ×ˢ hatDom hB) fun p => M (p.1, Γ p.2) :=
    IsScSmooth.comp hd hOu hM (p1.scPair hd s1) fun _ hp => ⟨hp.1, mem_univ _⟩
  have hrs := (𝔅.necks hB).isStrongBundleRetraction_hat (B := (endSystem δ hB).cxBundle (RN N)) le_rfl (crdCx N) hβ (fun _ _ _ => rfl) r 𝒟.a_smooth 𝒟.a_mem
  have hdf : IsScDomain ((GSp δ hB N).prod (formSc N δ hB)) (hatDom hB ×ˢ univ) := (r.relOpen.prod_univ _).isScDomain
  have s3 : IsScSmooth (E := (ScBanach.const V).prod (GSp δ hB N)) (F := (GSp δ hB N).prod (formSc N δ hB)) (O ×ˢ hatDom hB)
      fun p => (p.2, hatRho 𝔅 hB hβ (𝒟.a p.2) 0 (M (p.1, Γ p.2))) :=
    IsScSmooth.comp hd hdf hrs.isScSmooth_zero (p2.scPair hd s2) fun _ hp => ⟨hp.2, mem_univ _⟩
  have hcJ := cxOne_mulI (N := N) (𝒥 := 𝒥)
  have s4 : IsScSmooth (E := (ScBanach.const V).prod (GSp δ hB N)) (F := formSc N δ hB) (O ×ˢ hatDom hB)
      fun p => 𝒟.mul mulI_mulI hc hcJ (p.2, hatRho 𝔅 hB hβ (𝒟.a p.2) 0 (M (p.1, Γ p.2))) :=
    IsScSmooth.comp hd hdf (𝒟.toMapFamily.isScSmooth_mulFam mulI_mulI hc hcJ r.relOpen) s3 fun _ hp => ⟨hp.2, mem_univ _⟩
  refine ⟨_, s4, fun v hv x hx => ⟨?_, fun k hk y hy hym hcond => ?_⟩⟩
  · have h4 := 𝒟.hatOp_mul mulI_mulI (crdCx N) hβ hc hcJ (p := x) hx rfl
      ((𝔅.necks hB).hatOp_idem le_rfl (crdCx N) hβ (fun _ _ _ => rfl) (𝒟.a_mem hx) 0 (M (v, Γ x)))
    rw [e1] at h4 ⊢
    exact h4
  have hyk := mid_subset_kept 𝔅 hB hx hym
  set u := mapOf δ 𝔅 L hB (Γ x) with hu
  have hlift : ∀ (k : ∀ c, AlmostComplexStructure E2 (Y c).S) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)), IsLiftOf 𝔅 L hB β hk x u := fun k hk y hy hyk => hΓ' x hx k hk y hy hyk
  have hud : ∀ y ∉ (endSystem δ hB).pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, Tgt N) u y := fun y hy => mdiff_mapOf 𝔅 L hB (Γ x) hy
  have e4 : gluedAt 𝔅 L hB β hk x y = tShift (gluedShift x.1 (flo hB y)) (u y) := hlift k hk y hy hyk
  have e5 : (𝒟.w x y) = (u y).2 := by
    have h1 := congrArg (fun q : Tgt N => q.2) (hlift k₀ hk₀ y hy hyk)
    exact (e3 x hx y hy hyk).trans h1
  have e6 : (gluedAt 𝔅 L hB β hk x y).2 = (u y).2 := by rw [e4]; rfl
  -- the derivatives
  have e7 : (NodedSurface.sigma Y).d (gluedAt 𝔅 L hB β hk x) y = (NodedSurface.sigma Y).d u y := by
    have h1 : gluedAt 𝔅 L hB β hk x =ᶠ[𝓝 y] fun y' => u y' + (gluedShift x.1 (flo hB y), (0 : RN N)) := by
      filter_upwards [flo_near hB y, (Necks.isOpen_below (Necks.NeckGluing.mid_pos (hatPar_mem hx))).mem_nhds hym, (endSystem δ hB).finite_pts.isClosed.isOpen_compl.mem_nhds hy] with y' h2 h3 h4
      refine (hlift k hk y' h4 (mid_subset_kept 𝔅 hB hx h3)).trans ?_
      rw [h2]
      exact Prod.ext rfl (add_zero _).symm
    refine (Filter.EventuallyEq.mfderiv_eq h1).trans ?_
    have h2 := (((hasFDerivAt_id (𝕜 := ℝ) (u y)).add_const (gluedShift x.1 (flo hB y), (0 : RN N))).hasMFDerivAt).comp y (hud y hy).hasMFDerivAt
    exact h2.mfderiv.trans (ContinuousLinearMap.id_comp _)
  have h1 : evF 0 y (𝒟.mul mulI_mulI hc hcJ (x, hatRho 𝔅 hB hβ (𝒟.a x) 0 (M (v, Γ x)))) = cxOne 𝒥 (u y).2 ∘L rawCR 𝔅 hB 𝒥 (g v) u y := by
    refine (𝒟.ev_mul mulI_mulI hc hcJ hx _ hy).trans ?_
    rw [e5, e1]
    exact congrArg _ (hatRho_rawCR 𝔅 L hB hβ hx (hlift k hk) hud (fun y hy => hM' v hv (Γ x) y hy) hy hym)
  refine h1.trans ?_
  rw [gluedCR, e6, e7]
  refine cxOne_rawCR 𝔅 hB hy fun x' hx' hd' => ?_
  have := hcond x' hx' hd'
  rw [e6, e7] at this
  exact this

end Section

end SFT

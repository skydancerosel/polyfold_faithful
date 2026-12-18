import GWMemoir.P1NSmTo5

/-!
# The ghost-bubble chart and the smooth chart: the sections read in constant atlases

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and Lemma 3.17
(p. 72), for the chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

A section `η` of `u₀*TS²` on the nodal domain (`u₀ = p1NFold`, the identity on the first sphere
and `e₂` on the second) is represented in the atlas `p1NAtlas A hA`.  This file moves it, by block
multipliers, to two sections of trivial bundles on `twoSpheres` represented in constant atlases
with the discs and necks of `A`:

* `η₁ = ψ · ι(η)` on the first sphere, `0` on the second, a section of `S² × ℝ³`, with `ι` the
  inclusion of `TS²` in `ℝ³` (`incD`) and `ψ` a cut-off vanishing near the node
  (**`p1ns_mul1_isRep`**);
* `ζ = χ̃ · Γ η` on the first sphere and `η` on the second, a section of `S² × ℝ²`, with
  `Γ_y = Γ_{y → e₂}` the change of the charts of `S²` to the chart at `e₂` and `χ̃` a cut-off
  equal to `1` near the node and vanishing near `-e₂` (**`p1ns_mul2_isRep`**).

Both multipliers have smooth coefficients: on the first sphere `ι ∘ Γ_{z → y}` is the derivative
of the inverse chart at `z` (`incD_tcc`), and `Γ_{z → e₂}` along a disc is smooth where the point
lies in the chart at `e₂` (`p1ns_contDiffOn_tcc`).

* `p1nsHt y = ⟪y, e₂⟫`, `p1nsCut lo hi`: a smooth cut-off in the height, `0` below `lo`, `1` above
  `hi`; `p1nsHt_symm`: the height of `χ⁻¹(w)` is `(1 - |w|²)/(1 + |w|²)`;
* `p1ns_mem_source`: every point other than `-x` lies in the chart at `x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Heights and cut-offs on `S²` -/

section Cut

/-- The height `⟪y, e₂⟫`. -/
def p1nsHt (y : S2) : ℝ := inner ℝ (y : E3) ((pt 2 : S2) : E3)

lemma p1nsHt_eq (y : S2) : p1nsHt y = (y : E3) 2 := by
  simp [p1nsHt, pt, EuclideanSpace.inner_single_right]

lemma contMDiff_p1nsHt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsHt :=
  (contDiff_id.inner ℝ (contDiff_const (c := ((pt 2 : S2) : E3)))).contMDiff.comp
    contMDiff_coe_sphere

/-- **The height of `χ⁻¹(w)`** is `(1 - |w|²)/(1 + |w|²)`. -/
lemma p1nsHt_symm (w : ℂ) :
    p1nsHt (nodeU_chart.symm w) = (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) := by
  rw [p1nsHt_eq]
  change stereoCInv (-1) w 2 = _
  rw [(stereoCInv_apply _ _).2.2, Complex.normSq_eq_norm_sq]
  ring

/-- Every point other than `-x` lies in the chart at `x`. -/
lemma p1ns_mem_source {x y : S2} (h : y ≠ -x) : y ∈ (extChartAt 𝓘(ℝ, E2) x).source := by
  rw [extChartAt_source]
  change y ∈ (stereographic' 2 (-x)).source
  rw [stereographic'_source]
  exact h

lemma p1nsHt_neg_two : p1nsHt (-pt 2) = -1 := by
  rw [p1nsHt_eq]; simp [pt]

/-- Points of height `> -1` lie in the chart at `e₂`. -/
lemma p1ns_mem_source_pt2 {y : S2} (h : -1 < p1nsHt y) :
    y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
  p1ns_mem_source fun hy => by rw [hy, p1nsHt_neg_two] at h; exact lt_irrefl _ h

/-- **A cut-off in the height**: `0` for `⟪y, e₂⟫ ≤ lo`, `1` for `⟪y, e₂⟫ ≥ hi`. -/
def p1nsCut (lo hi : ℝ) (y : S2) : ℝ := Real.smoothTransition ((p1nsHt y - lo) / (hi - lo))

lemma contMDiff_p1nsCut (lo hi : ℝ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1nsCut lo hi) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - lo) / (hi - lo)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact h.contMDiff.comp contMDiff_p1nsHt

lemma p1nsCut_eq_zero {lo hi : ℝ} (hlh : lo < hi) {y : S2} (hy : p1nsHt y ≤ lo) :
    p1nsCut lo hi y = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))

lemma p1nsCut_eq_one {lo hi : ℝ} (hlh : lo < hi) {y : S2} (hy : hi ≤ p1nsHt y) :
    p1nsCut lo hi y = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The cut-off as a bundled smooth function. -/
def p1nsCutS (lo hi : ℝ) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := ⟨p1nsCut lo hi, contMDiff_p1nsCut lo hi⟩

/-- `1 - cut`, bundled. -/
def p1nsCutS' (lo hi : ℝ) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y => 1 - p1nsCut lo hi y, contMDiff_const.sub (contMDiff_p1nsCut lo hi)⟩

end Cut

/-! ## 2. Smoothness of the changes of charts along a disc -/

section Tcc

/-- The disc coordinate of `sphere3`, as a point of `ℝ²`. -/
def p1nsPl (z : S2) (ε : ℝ) (p : ℝ × ℝ) : E2 := sphere3.place z ε p

/-- The disc point of `sphere3`, as a point of `S²`. -/
def p1nsDp (z : S2) (ε : ℝ) (p : ℝ × ℝ) : S2 := sphere3.discPt z ε p

lemma p1nsDp_eq (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    p1nsDp z ε p = (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε p) := rfl

lemma contDiff_p1nsPl (z : S2) (ε : ℝ) : ContDiff ℝ ∞ (p1nsPl z ε) :=
  contDiff_place (X := sphere3) z ε

lemma contMDiff_p1nsDp (z : S2) (ε : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (p1nsDp z ε) :=
  contMDiff_discPt sphere3_chartsOnto z ε

lemma p1nsDp_mem_source (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    p1nsDp z ε p ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
  discPt_mem_source sphere3_chartsOnto z ε p

lemma p1ns_sum_crd {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    [FiniteDimensional ℝ F'] (L : F →L[ℝ] F') (k : Fin (Module.finrank ℝ F')) (w : F) :
    ∑ l, crd k (L (Module.finBasis ℝ F l)) * crd l w = crd k (L w) := by
  conv_rhs => rw [← (Module.finBasis ℝ F).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, crd, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- **`Γ_{z → z'}` at `f(p)` is smooth in `p`** where `f(p)` lies in both charts. -/
theorem p1ns_contDiffOn_tcc (z z' : S2) {f : ℝ × ℝ → S2}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ f) (k l : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (fun p => crd k (tangentCoordChange 𝓘(ℝ, E2) z z' (f p)
      (Module.finBasis ℝ E2 l)))
      {p | f p ∈ (extChartAt 𝓘(ℝ, E2) z).source ∩ (extChartAt 𝓘(ℝ, E2) z').source} := by
  set g : ℝ × ℝ → E2 := fun p => extChartAt 𝓘(ℝ, E2) z (f p)
  have hg : ContDiffOn ℝ ∞ g
      {p | f p ∈ (extChartAt 𝓘(ℝ, E2) z).source ∩ (extChartAt 𝓘(ℝ, E2) z').source} := by
    have h2 := contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞) (x := z)
    refine contMDiffOn_iff_contDiffOn.1 (h2.comp hf.contMDiffOn fun p hp => ?_)
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hp.1
  have hinst : IsManifold 𝓘(ℝ, E2) (∞ + 1) S2 := by
    have e : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    rw [e]; infer_instance
  have hF := contDiffOn_fderiv_coord_change (I := 𝓘(ℝ, E2)) (n := ∞)
    ⟨chartAt E2 z, chart_mem_atlas E2 z⟩ ⟨chartAt E2 z', chart_mem_atlas E2 z'⟩
  have hmaps : MapsTo g
      {p | f p ∈ (extChartAt 𝓘(ℝ, E2) z).source ∩ (extChartAt 𝓘(ℝ, E2) z').source}
      (((chartAt E2 z).extend 𝓘(ℝ, E2)).symm ≫ (chartAt E2 z').extend 𝓘(ℝ, E2)).source := by
    intro p hp
    refine ⟨(extChartAt 𝓘(ℝ, E2) z).map_source hp.1, ?_⟩
    change (extChartAt 𝓘(ℝ, E2) z).symm (g p) ∈ (extChartAt 𝓘(ℝ, E2) z').source
    rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hp.1]; exact hp.2
  have hc := (hF.comp hg hmaps).clm_apply (contDiffOn_const (c := Module.finBasis ℝ E2 l))
  refine ((contDiff_crd k).comp_contDiffOn hc).congr fun p _ => ?_
  simp only [tangentCoordChange_def]
  rfl

/-- The smooth coefficient `p ↦ crd_k(D(φ_z⁻¹)(place p) e_l)`. -/
lemma p1ns_contDiff_dchart (z : S2) (ε : ℝ) (k : Fin (Module.finrank ℝ E3))
    (l : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      crd k (fderiv ℝ (chartInv z) (p1nsPl z ε p) (Module.finBasis ℝ E2 l)) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (chartInv z)) :=
    (contDiff_chartInv z).fderiv_right (m := ∞) (by simp)
  exact (contDiff_crd k).comp ((h1.comp (contDiff_place (X := sphere3) z ε)).clm_apply
    contDiff_const)

end Tcc

/-! ## 3. The multipliers from the nodal atlas -/

section Mult

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The disc points of a disc of `twoSpheres` centred on the first sphere. -/
lemma p1ns_discPt_inl (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    twoSpheres.discPt (Sum.inl z : S22) ε p = Sum.inl (p1nsDp z ε p) :=
  t4kk_discPt_inl z ε p

lemma p1ns_discPt_inr (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    twoSpheres.discPt (Sum.inr z : S22) ε p = Sum.inr (p1nsDp z ε p) :=
  t4kk_discPt_inr z ε p

/-- The disc representative of `p1NAtlas` on a disc of the first sphere. -/
lemma p1ns_discRep_inl {i : Fin A.nd} {z : S2} (hi : A.center i = Sum.inl z)
    (l : Fin (Module.finrank ℝ E2)) (η : Section E2 twoSpheres) (p : ℝ × ℝ) :
    discRep (p1NAtlas A hA) i l η p = discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2)
      (p1nsDp z (A.ε i) p) z (p1nsDp z (A.ε i) p)
        (η (Sum.inl (p1nsDp z (A.ε i) p)))) := by
  change discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2)
    (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p)) (p1NFold (A.center i))
    (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
    (η (twoSpheres.discPt (A.center i) (A.ε i) p))) = _
  rw [hi, p1ns_discPt_inl]
  rfl

/-- The disc representative of `p1NAtlas` on a disc of the second sphere. -/
lemma p1ns_discRep_inr {i : Fin A.nd} {z : S2} (hi : A.center i = Sum.inr z)
    (l : Fin (Module.finrank ℝ E2)) (η : Section E2 twoSpheres) (p : ℝ × ℝ) :
    discRep (p1NAtlas A hA) i l η p =
      discCut p * crd l (η (Sum.inr (p1nsDp z (A.ε i) p))) := by
  change discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2)
    (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p)) (p1NFold (A.center i))
    (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
    (η (twoSpheres.discPt (A.center i) (A.ε i) p))) = _
  rw [hi, p1ns_discPt_inr]
  change discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) _) = _
  rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- The disc representative of a constant atlas. -/
lemma p1ns_discRep_cst {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (i : Fin A.nd) (k : Fin (Module.finrank ℝ E'))
    (ζ : Section E' twoSpheres) (p : ℝ × ℝ) :
    discRep (p1nsCst E' A) i k ζ p =
      discCut p * crd k (ζ (twoSpheres.discPt (A.center i) (A.ε i) p)) := by
  change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E') (0 : E') (0 : E') (0 : E') _) = _
  rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- The neck representative of a constant atlas. -/
lemma p1ns_neckRep_cst {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (j : Fin A.nn) (k : Fin (Module.finrank ℝ E'))
    (ζ : Section E' twoSpheres) (p : ℝ × ℝ) :
    neckRep (p1nsCst E' A) j k ζ p = Real.smoothTransition p.1 *
      (crd k (ζ (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) - crd k (ζ (A.node j))) := by
  change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E') (0 : E') (0 : E')
    (0 : E') _) - crd k (ζ (A.node j))) = _
  rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- The nodes of `A` are the two copies of `e₂`. -/
lemma p1ns_node_cases (j : Fin A.nn) :
    A.node j = Sum.inl (pt 2) ∨ A.node j = Sum.inr (pt 2) := by
  obtain ⟨q, hq, hjq⟩ := A.node_nodal j
  exact twoSpheres_nodal_cases ⟨q, hq, hjq⟩

include hA in
/-- **On the necks the points have small chart value**: for `s ≥ 0` the polar point of the neck
`j` of `A` (with `s₀ = 1`) is `χ⁻¹(w)` on the sphere of the node, `|w| ≤ e^{-2π}`. -/
lemma p1ns_polar_eq (hs : ∀ j, A.s0 j = 1) (j : Fin A.nn) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ∃ w : ℂ, ‖w‖ ≤ Real.exp (-2 * Real.pi) ∧
      ((A.node j = Sum.inl (pt 2) ∧
        twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2) = Sum.inl (nodeU_chart.symm w)) ∨
       (A.node j = Sum.inr (pt 2) ∧
        twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2) = Sum.inr (nodeU_chart.symm w))) := by
  refine ⟨expPolar (p.1 + A.s0 j, p.2), ?_, ?_⟩
  · rw [expPolar, Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (-2 * Real.pi * (((p.1 + A.s0 j : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I)).re =
        -2 * Real.pi * (p.1 + A.s0 j) := by simp
    rw [this, hs j]
    nlinarith [Real.pi_pos]
  rcases p1ns_node_cases j with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [twoSpheres.polar_eq, hA j, h]
    rfl
  · refine Or.inr ⟨h, ?_⟩
    rw [twoSpheres.polar_eq, hA j, h]
    rfl

/-- `e^{-2π} < 1/7`. -/
lemma p1ns_exp_lt : Real.exp (-2 * Real.pi) < 1 / 7 := by
  have h1 : Real.exp (-2 * Real.pi) ≤ Real.exp (-2) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have h2 : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h4 := Real.exp_one_gt_d9
    nlinarith
  linarith

/-- `|w| ≤ e^{-2π}` gives height `≥ 9/10`. -/
lemma p1ns_ht_neck {w : ℂ} (hw : ‖w‖ ≤ Real.exp (-2 * Real.pi)) :
    9 / 10 ≤ p1nsHt (nodeU_chart.symm w) := by
  rw [p1nsHt_symm]
  have hn : ‖w‖ ^ 2 ≤ 1 / 49 := by nlinarith [norm_nonneg w, p1ns_exp_lt]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w‖]

/-! ### The multiplier into `S² × ℝ³` -/

/-- The coefficient of the first multiplier on a disc centred at `c`: on the first sphere,
`χ(p) ψ(y_p) e_k*(D(φ_z⁻¹)(φ_z y_p) e_l)`; `0` on the second sphere. -/
def p1nsA1c (ψ : S2 → ℝ) (c : S22) (ε : ℝ) (k : Fin (Module.finrank ℝ E3))
    (l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  Sum.elim (fun z => chiP p * ψ (p1nsDp z ε p) *
    crd k (fderiv ℝ (chartInv z) (p1nsPl z ε p) (Module.finBasis ℝ E2 l))) (fun _ => 0) c

variable (A) in
/-- The coefficients of the first multiplier, diagonal in the discs. -/
def p1nsA1 (ψ : S2 → ℝ) (o : SIx (p1nsCst E3 A)) (t : SIx (p1NAtlas A hA)) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val then p1nsA1c ψ (A.center o.1) (A.ε o.1) o.2 t.2 p else 0

variable {ψ : S2 → ℝ} (hψ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ψ)

include hψ in
lemma contDiff_p1nsA1 (o : SIx (p1nsCst E3 A)) (t : SIx (p1NAtlas A hA)) :
    ContDiff ℝ ∞ (p1nsA1 A hA ψ o t) := by
  unfold p1nsA1
  split_ifs
  · unfold p1nsA1c
    rcases A.center o.1 with z | z
    · have hψd : ContDiff ℝ ∞ fun p => ψ (p1nsDp z (A.ε o.1) p) :=
        contMDiff_iff_contDiff.1 (hψ.comp (contMDiff_p1nsDp z (A.ε o.1)))
      exact (contDiff_chiP.mul hψd).mul (p1ns_contDiff_dchart z _ o.2 t.2)
    · exact contDiff_const
  · exact contDiff_const

lemma tsupport_p1nsA1 (o : SIx (p1nsCst E3 A)) (t : SIx (p1NAtlas A hA)) :
    tsupport (p1nsA1 A hA ψ o t) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1nsA1 p1nsA1c
  split_ifs
  · rcases A.center o.1 with z | z <;> simp [h0]
  · rfl

/-- **The first multiplier**, from the blocks of `p1NAtlas` to those of the constant atlas with
values in `ℝ³`. -/
def p1nsMul1 : ScOperator (blocks (p1NAtlas A hA) δ h0 hmono) (blocks (p1nsCst E3 A) δ h0 hmono) :=
  p1nsMul δ h0 hmono (p1nsA1 A hA ψ) (contDiff_p1nsA1 hA hψ) (tsupport_p1nsA1 hA)

/-- The section `ψ · ι(η)` on the first sphere, `0` on the second. -/
def p1nsEta1 (ψ : S2 → ℝ) (η : Section E2 twoSpheres) : Section E3 twoSpheres :=
  Sum.elim (fun y => ψ y • incD y (η (Sum.inl y))) fun _ => 0

/-- The sum over the discs of a diagonal coefficient. -/
lemma p1ns_sum_diag {n m : ℕ} {F : Type} [AddCommMonoid F] (i : Fin n)
    (g : Fin n × Fin m → F) :
    ∑ t : Fin n × Fin m, (if i.val = t.1.val then g t else 0) = ∑ l, g (i, l) := by
  simp only [Fin.val_inj]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun b _ hb => by
    simp only [if_neg (Ne.symm hb), Finset.sum_const_zero]) (fun h => absurd
      (Finset.mem_univ i) h)]
  simp

include hψ in
/-- **The first multiplier maps the representatives of `η` to those of `ψ · ι(η)`**, for `ψ`
vanishing at the points `χ⁻¹(w)`, `|w| ≤ e^{-2π}`, of the first sphere (with `s₀ = 1`). -/
theorem p1ns_mul1_isRep (hs : ∀ j, A.s0 j = 1)
    (hψ0 : ∀ w : ℂ, ‖w‖ ≤ Real.exp (-2 * Real.pi) → ψ (nodeU_chart.symm w) = 0)
    {η : Section E2 twoSpheres} {v : (blocks (p1NAtlas A hA) δ h0 hmono) 0}
    (hv : IsRep (A := p1NAtlas A hA) η v) :
    IsRep (A := p1nsCst E3 A) (p1nsEta1 ψ η) (p1nsMul1 hA δ h0 hmono hψ 0 v) := by
  refine ⟨fun i k => ?_, fun j k => ?_⟩
  · filter_upwards [coeFn_p1nsMul (A := p1NAtlas A hA) (A' := p1nsCst E3 A) (p1nsA1 A hA ψ)
      (contDiff_p1nsA1 hA hψ) (tsupport_p1nsA1 hA) v (i, k),
      ae_all_iff.2 fun t : SIx (p1NAtlas A hA) => hv.1 t.1 t.2] with p h1 h2
    change (H.val ((p1nsMul δ h0 hmono (p1nsA1 A hA ψ) (contDiff_p1nsA1 hA hψ)
      (tsupport_p1nsA1 hA) 0 v).1 (i, k)) : ℝ × ℝ → ℝ) p = _
    rw [h1]
    simp only [discBlock] at h2
    simp only [h2]
    have e : ∀ t : SIx (p1NAtlas A hA), p1nsA1 A hA ψ (i, k) t p *
        discRep (p1NAtlas A hA) t.1 t.2 η p = if i.val = t.1.val then
          p1nsA1c ψ (A.center i) (A.ε i) k t.2 p * discRep (p1NAtlas A hA) t.1 t.2 η p
        else 0 := fun t => by
      unfold p1nsA1; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun t _ => e t]
    refine (p1ns_sum_diag (n := A.nd) (m := Module.finrank ℝ E2) i
      (fun t : Fin A.nd × Fin (Module.finrank ℝ E2) => p1nsA1c ψ (A.center i) (A.ε i) k t.2 p *
        discRep (p1NAtlas A hA) t.1 t.2 η p)).trans ?_
    rw [p1ns_discRep_cst]
    rcases hc : A.center i with z | z
    · simp only [p1nsA1c, p1ns_discRep_inl hA hc, p1ns_discPt_inl, p1nsEta1]
      dsimp only [Sum.elim]
      set x : S2 := p1nsDp z (A.ε i) p with hx
      have e1 : ∀ l, chiP p * ψ x * crd k (fderiv ℝ (chartInv z) (p1nsPl z (A.ε i) p)
          (Module.finBasis ℝ E2 l)) * (discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) x z x
            (η (Sum.inl x)))) = discCut p * ψ x * (crd k (fderiv ℝ (chartInv z)
              (p1nsPl z (A.ε i) p) (Module.finBasis ℝ E2 l)) *
                crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (η (Sum.inl x)))) := fun l => by
        have := discCut_mul_chiP p
        calc _ = (discCut p * chiP p) * ψ x * (crd k (fderiv ℝ (chartInv z)
              (p1nsPl z (A.ε i) p) (Module.finBasis ℝ E2 l)) *
                crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (η (Sum.inl x)))) := by ring
          _ = _ := by rw [this]
      simp only [e1, ← Finset.mul_sum]
      erw [p1ns_sum_crd]
      have hxs : x ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
        p1nsDp_mem_source z _ p
      have e2 : incD x (tangentCoordChange 𝓘(ℝ, E2) z x x
          (tangentCoordChange 𝓘(ℝ, E2) x z x (η (Sum.inl x)))) =
          fderiv ℝ (chartInv z) (p1nsPl z (A.ε i) p)
            (tangentCoordChange 𝓘(ℝ, E2) x z x (η (Sum.inl x))) :=
        incD_tcc z (p1nsPl z (A.ε i) p) _
      rw [← e2, tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hxs⟩,
        mem_extChartAt_source x⟩, tangentCoordChange_self (mem_extChartAt_source x), map_smul,
        smul_eq_mul]
      ring
    · simp only [p1nsA1c, p1ns_discPt_inr, p1nsEta1]
      dsimp only [Sum.elim]
      simp
  · have hneck : neckBlock (p1nsMul1 hA δ h0 hmono hψ 0 v) j k = (0, 0) := by
      change (p1nsMul δ h0 hmono (p1nsA1 A hA ψ) (contDiff_p1nsA1 hA hψ)
        (tsupport_p1nsA1 hA) 0 v).2 (j, k) = (0, 0)
      rw [p1nsMul_neck (A := p1NAtlas A hA) (A' := p1nsCst E3 A) (δ := δ) (h0 := h0)
        (hmono := hmono) (p1nsA1 A hA ψ) (contDiff_p1nsA1 hA hψ) (tsupport_p1nsA1 hA) v]
      rfl
    have hnode : p1nsEta1 ψ η (A.node j) = 0 := by
      rcases p1ns_node_cases j with h | h
      · rw [h]
        simp only [p1nsEta1, Sum.elim_inl]
        have : ψ (pt 2) = 0 := by
          have e : nodeU_chart.symm 0 = pt 2 := by
            rw [← holChart_neg_pt2]; exact nodeU_chart.left_inv pt2_mem_holChart_neg_source
          rw [← e]; exact hψ0 0 (by rw [norm_zero]; positivity)
        rw [this, zero_smul]
      · rw [h]; rfl
    rw [hneck]
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) = crd k (p1nsEta1 ψ η (A.node j))
      rw [hnode, map_zero]
    · have e0 : H.val (0 : H 3 (Neck.δ_nonneg δ h0 hmono 0)) = 0 :=
        map_zero (valCLM 3 (Neck.δ_nonneg δ h0 hmono 0))
      change (H.val (0 : H 3 (Neck.δ_nonneg δ h0 hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      rw [e0]
      filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with p hp
      rw [hp, p1ns_neckRep_cst, hnode, map_zero, sub_zero, Pi.zero_apply]
      rcases le_or_gt p.1 0 with hp1 | hp1
      · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul]
      · obtain ⟨w, hw, h | h⟩ := p1ns_polar_eq hA hs j hp1.le
        · rw [h.2]
          simp only [p1nsEta1, Sum.elim_inl, hψ0 w hw, zero_smul, map_zero, mul_zero]
        · rw [h.2]
          simp only [p1nsEta1, Sum.elim_inr, map_zero, mul_zero]

/-! ### The multiplier into `S² × ℝ²` -/

/-- The coefficient of the second multiplier on a disc centred at `c`: on the first sphere,
`χ(p) χ̃(y_p) e_k*(Γ_{z → e₂}(y_p) e_l)`; on the second sphere `χ(p) δ_{kl}`. -/
def p1nsA2c (χt : S2 → ℝ) (c : S22) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  Sum.elim (fun z => chiP p * χt (p1nsDp z ε p) *
    crd k (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) (p1nsDp z ε p) (Module.finBasis ℝ E2 l)))
    (fun _ => chiP p * if k = l then 1 else 0) c

variable (A) in
/-- The coefficients of the second multiplier, diagonal in the discs. -/
def p1nsA2 (χt : S2 → ℝ) (o : SIx (p1nsCst E2 A)) (t : SIx (p1NAtlas A hA)) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val then p1nsA2c χt (A.center o.1) (A.ε o.1) o.2 t.2 p else 0

variable {χt : S2 → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χt)
  (hχ0 : ∀ y, p1nsHt y ≤ -1 / 2 → χt y = 0)

include hχ hχ0 in
lemma contDiff_p1nsA2 (o : SIx (p1nsCst E2 A)) (t : SIx (p1NAtlas A hA)) :
    ContDiff ℝ ∞ (p1nsA2 A hA χt o t) := by
  unfold p1nsA2
  split_ifs
  · unfold p1nsA2c
    rcases A.center o.1 with z | z
    · have hχd : ContDiff ℝ ∞ fun p => χt (p1nsDp z (A.ε o.1) p) :=
        contMDiff_iff_contDiff.1 (hχ.comp (contMDiff_p1nsDp z (A.ε o.1)))
      have hht : Continuous fun p => p1nsHt (p1nsDp z (A.ε o.1) p) :=
        contMDiff_p1nsHt.continuous.comp (contMDiff_p1nsDp z (A.ε o.1)).continuous
      refine contDiff_mul_of_compact (contDiff_chiP.mul hχd)
        (K := {p | -1 / 2 ≤ p1nsHt (p1nsDp z (A.ε o.1) p)})
        (U := {p | p1nsDp z (A.ε o.1) p ∈ (extChartAt 𝓘(ℝ, E2) z).source ∩
          (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source})
        (fun p hp => by
          simp only [Set.mem_ofPred_eq, not_le] at hp
          rw [hχ0 _ hp.le, mul_zero])
        (isClosed_le continuous_const hht)
        (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).preimage
          (contMDiff_p1nsDp z (A.ε o.1)).continuous)
        (fun p hp => ⟨p1nsDp_mem_source z _ p, p1ns_mem_source_pt2 (by
          simp only [Set.mem_ofPred_eq] at hp; linarith)⟩)
        (p1ns_contDiffOn_tcc z (pt 2) (contMDiff_p1nsDp z (A.ε o.1)) o.2 t.2)
    · exact contDiff_chiP.mul contDiff_const
  · exact contDiff_const

lemma tsupport_p1nsA2 (o : SIx (p1nsCst E2 A)) (t : SIx (p1NAtlas A hA)) :
    tsupport (p1nsA2 A hA χt o t) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  by_cases h : o.1.val = t.1.val
  · simp only [p1nsA2, if_pos h, p1nsA2c]
    rcases A.center o.1 with z | z <;> simp [h0]
  · simp only [p1nsA2, if_neg h]

/-- The identity on the neck blocks, from the blocks of `p1NAtlas` to those of the constant
atlas with values in `ℝ²` (the two have the same type). -/
def p1nsNeckC : ScOperator (blocks (p1NAtlas A hA) δ h0 hmono) (blocks (p1nsCst E2 A) δ h0 hmono)
    where
  lvl := (p1nsNeck (p1NAtlas A hA) δ h0 hmono).lvl
  incl_comm := (p1nsNeck (p1NAtlas A hA) δ h0 hmono).incl_comm

@[simp] lemma p1nsNeckC_fst (v : (blocks (p1NAtlas A hA) δ h0 hmono) 0) :
    (p1nsNeckC hA δ h0 hmono 0 v).1 = 0 := rfl

@[simp] lemma p1nsNeckC_snd (v : (blocks (p1NAtlas A hA) δ h0 hmono) 0) :
    (p1nsNeckC hA δ h0 hmono 0 v).2 = v.2 := rfl

/-- **The second multiplier**, from the blocks of `p1NAtlas` to those of the constant atlas with
values in `ℝ²`: the coefficients `p1nsA2` on the discs, the identity on the necks. -/
def p1nsMul2 : ScOperator (blocks (p1NAtlas A hA) δ h0 hmono) (blocks (p1nsCst E2 A) δ h0 hmono) :=
  p1nsMul δ h0 hmono (p1nsA2 A hA χt) (contDiff_p1nsA2 hA hχ hχ0) (tsupport_p1nsA2 hA) +
    p1nsNeckC hA δ h0 hmono

/-- The section `χ̃ · Γ η` on the first sphere, `η` on the second. -/
def p1nsZeta (χt : S2 → ℝ) (η : Section E2 twoSpheres) : Section E2 twoSpheres :=
  Sum.elim (fun y => χt y • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
    fun y => η (Sum.inr y)

lemma p1ns_pt2_eq : nodeU_chart.symm 0 = pt 2 := by
  rw [← holChart_neg_pt2]; exact nodeU_chart.left_inv pt2_mem_holChart_neg_source

lemma p1nsHt_pt2 : p1nsHt (pt 2) = 1 := by
  rw [← p1ns_pt2_eq, p1nsHt_symm]; simp

include hχ hχ0 in
/-- **The second multiplier maps the representatives of `η` to those of `χ̃ · Γ η`**, for `χ̃`
equal to `1` at height `≥ 9/10` (with `s₀ = 1`). -/
theorem p1ns_mul2_isRep (hs : ∀ j, A.s0 j = 1) (hχ1 : ∀ y, 9 / 10 ≤ p1nsHt y → χt y = 1)
    {η : Section E2 twoSpheres} {v : (blocks (p1NAtlas A hA) δ h0 hmono) 0}
    (hv : IsRep (A := p1NAtlas A hA) η v) :
    IsRep (A := p1nsCst E2 A) (p1nsZeta χt η) (p1nsMul2 hA δ h0 hmono hχ hχ0 0 v) := by
  refine ⟨fun i k => ?_, fun j k => ?_⟩
  · filter_upwards [coeFn_p1nsMul (A := p1NAtlas A hA) (A' := p1nsCst E2 A) (p1nsA2 A hA χt)
      (contDiff_p1nsA2 hA hχ hχ0) (tsupport_p1nsA2 hA) v (i, k),
      ae_all_iff.2 fun t : SIx (p1NAtlas A hA) => hv.1 t.1 t.2] with p h1 h2
    have hd : (p1nsMul2 hA δ h0 hmono hχ hχ0 0 v).1 = (p1nsMul δ h0 hmono (p1nsA2 A hA χt)
        (contDiff_p1nsA2 hA hχ hχ0) (tsupport_p1nsA2 hA) 0 v).1 := add_zero _
    change (H.val ((p1nsMul2 hA δ h0 hmono hχ hχ0 0 v).1 (i, k)) : ℝ × ℝ → ℝ) p = _
    rw [hd, h1]
    simp only [discBlock] at h2
    simp only [h2]
    have e : ∀ t : SIx (p1NAtlas A hA), p1nsA2 A hA χt (i, k) t p *
        discRep (p1NAtlas A hA) t.1 t.2 η p = if i.val = t.1.val then
          p1nsA2c χt (A.center i) (A.ε i) k t.2 p * discRep (p1NAtlas A hA) t.1 t.2 η p
        else 0 := fun t => by
      unfold p1nsA2; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun t _ => e t]
    refine (p1ns_sum_diag (n := A.nd) (m := Module.finrank ℝ E2) i
      (fun t : Fin A.nd × Fin (Module.finrank ℝ E2) => p1nsA2c χt (A.center i) (A.ε i) k t.2 p *
        discRep (p1NAtlas A hA) t.1 t.2 η p)).trans ?_
    rw [p1ns_discRep_cst]
    rcases hc : A.center i with z | z
    · simp only [p1nsA2c, p1ns_discRep_inl hA hc, p1ns_discPt_inl, p1nsZeta]
      dsimp only [Sum.elim]
      set x : S2 := p1nsDp z (A.ε i) p with hx
      have e1 : ∀ l, chiP p * χt x * crd k (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) x
          (Module.finBasis ℝ E2 l)) * (discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) x z x
            (η (Sum.inl x)))) = discCut p * χt x * (crd k (tangentCoordChange 𝓘(ℝ, E2) z
              (pt 2 : S2) x (Module.finBasis ℝ E2 l)) *
                crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (η (Sum.inl x)))) := fun l => by
        have := discCut_mul_chiP p
        calc _ = (discCut p * chiP p) * χt x * (crd k (tangentCoordChange 𝓘(ℝ, E2) z
              (pt 2 : S2) x (Module.finBasis ℝ E2 l)) *
                crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (η (Sum.inl x)))) := by ring
          _ = _ := by rw [this]
      simp only [e1, ← Finset.mul_sum]
      erw [p1ns_sum_crd]
      rw [map_smul, smul_eq_mul]
      by_cases hx2 : x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source
      · rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, p1nsDp_mem_source z _ p⟩, hx2⟩]
        ring
      · have h0 : χt x = 0 := hχ0 x (by
          by_contra h
          exact hx2 (p1ns_mem_source_pt2 (by linarith [not_le.1 h])))
        rw [h0]; ring
    · simp only [p1nsA2c, p1ns_discRep_inr hA hc, p1ns_discPt_inr, p1nsZeta]
      dsimp only [Sum.elim]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rw [← mul_assoc, mul_comm (chiP p), discCut_mul_chiP]
  · have hneck : neckBlock (p1nsMul2 hA δ h0 hmono hχ hχ0 0 v) j k = neckBlock v j k := by
      change (p1nsMul δ h0 hmono (p1nsA2 A hA χt) (contDiff_p1nsA2 hA hχ hχ0)
        (tsupport_p1nsA2 hA) 0 v).2 (j, k) + v.2 (j, k) = v.2 (j, k)
      rw [p1nsMul_neck (A := p1NAtlas A hA) (A' := p1nsCst E2 A) (δ := δ)
        (h0 := h0) (hmono := hmono) (p1nsA2 A hA χt) (contDiff_p1nsA2 hA hχ hχ0)
        (tsupport_p1nsA2 hA) v]
      exact zero_add _
    have hnode : p1nsZeta χt η (A.node j) = η (A.node j) := by
      rcases p1ns_node_cases j with h | h
      · rw [h]
        simp only [p1nsZeta]
        dsimp only [Sum.elim]
        rw [hχ1 _ (by rw [p1nsHt_pt2]; norm_num), one_smul,
          tangentCoordChange_self (mem_extChartAt_source _)]
      · rw [h]; rfl
    have hrep : ∀ p, neckRep (p1nsCst E2 A) j k (p1nsZeta χt η) p =
        neckRep (p1NAtlas A hA) j k η p := fun p => by
      rw [p1ns_neckRep_cst, hnode]
      change _ = Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) (p1NFold (A.node j))
        (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))
        (η (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) - crd k (η (A.node j)))
      rcases le_or_gt p.1 0 with hp1 | hp1
      · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul, zero_mul]
      · obtain ⟨w, hw, h | h⟩ := p1ns_polar_eq hA hs j hp1.le
        · rw [h.2, h.1]
          simp only [p1nsZeta]
          dsimp only [Sum.elim]
          rw [hχ1 _ (p1ns_ht_neck hw), one_smul]
          rfl
        · rw [h.2, h.1]
          simp only [p1nsZeta]
          dsimp only [Sum.elim]
          change _ = Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
            (pt 2 : S2) (pt 2 : S2) _) - _)
          rw [tangentCoordChange_self (mem_extChartAt_source _)]
    rw [hneck]
    refine ⟨(hv.2 j k).1.trans ?_, ?_⟩
    · change crd k (η (A.node j)) = crd k (p1nsZeta χt η (A.node j))
      rw [hnode]
    · filter_upwards [(hv.2 j k).2] with p hp
      rw [hp, hrep]

end Mult

/-! ## 4. Witnesses -/

/-- **Witness** for the hypotheses of `p1ns_mul1_isRep` and `p1ns_mul2_isRep`: an atlas with the
standard necks and `s₀ = 1`, the cut-off `1 - cut(4/5, 9/10)`, vanishing at the points `χ⁻¹(w)`,
`|w| ≤ e^{-2π}`, and the cut-off `cut(-1/2, 0)`, vanishing at height `≤ -1/2` and equal to `1` at
height `≥ 9/10`. -/
theorem p1ns_mul_witness :
    (∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)), IsStdNeck A ∧
      ∀ j, A.s0 j = 1) ∧
    (ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1nsCutS' (4 / 5) (9 / 10)) ∧
      ∀ w : ℂ, ‖w‖ ≤ Real.exp (-2 * Real.pi) →
        p1nsCutS' (4 / 5) (9 / 10) (nodeU_chart.symm w) = 0) ∧
    (ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1nsCut (-1 / 2) 0) ∧
      (∀ y, p1nsHt y ≤ -1 / 2 → p1nsCut (-1 / 2) 0 y = 0) ∧
      ∀ y, 9 / 10 ≤ p1nsHt y → p1nsCut (-1 / 2) 0 y = 1) := by
  obtain ⟨A, hA, h1, -⟩ := p1n_exists_atlas
  refine ⟨⟨A, hA, h1⟩, ⟨(p1nsCutS' _ _).contMDiff, fun w hw => ?_⟩,
    ⟨contMDiff_p1nsCut _ _, fun y hy => p1nsCut_eq_zero (by norm_num) hy,
      fun y hy => p1nsCut_eq_one (by norm_num) (by linarith)⟩⟩
  change 1 - p1nsCut (4 / 5) (9 / 10) (nodeU_chart.symm w) = 0
  rw [p1nsCut_eq_one (by norm_num) (p1ns_ht_neck hw), sub_self]

end GWMemoir

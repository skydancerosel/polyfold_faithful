import GWMemoir.NTBundleG4

/-!
# The zeros of the filled section of a chart on a tree of spheres, with continuity off the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23 (pp. 102–118).

`GWMemoir.NTZeroHyp` asks for the continuity of `f_c(η_x)` at every point of the nodal surface,
the nodal points included.  Off the nodal points it is enough that `exp_c(η_x)` is `C¹`: then
`∂̄(exp_c η_x)` read in charts is continuous there, and `f_c(η_x)` vanishes exactly where
`∂̄(exp_c η_x)` does.

* `g5_formAt_dbar_eq`, **`g5_continuousAt_formAt_dbar`**: `∂̄_J w` read in the charts at `z`
  and `w(z)` is `½ (A + J̃ A j̃)` with `A` the derivative of `w` in coordinates; it is continuous
  at `z` when `w` is `C¹` at `z`;
* `g5_eq_zero_on_neck`, `g5_eq_zero_on_disc`, **`g5_eq_zero_of_far`**: the analogues of
  `ntbg_eq_zero_on_neck`, `ntbg_eq_zero_on_disc`, `ntbg_eq_zero_of_far` for `ξ = f_c(η)` with
  only `exp_c(η)` `C¹` off the nodal points and the transport invertible; the conclusion is
  `∂̄(exp_c η) = 0`;
* **`NTZeroHypO C hcap x`**: `NTZeroHyp` with `cont` replaced by `exp_c(η_x)` `C¹` off the nodal
  points; **`ntZeroHypO_exists`**: there is `r > 0` with `NTZeroHypO` at every `x` with
  `‖x‖ < r` (given `NTCapBall C r'`, `r ≤ r'`); no smoothness of `x` is needed;
* `nt_fillG_zero_dbarO`, `nt_fillG_eq_zero_of_dbarO`: the two directions of
  `GWMemoir.nt_fillG_zero_dbar`, `GWMemoir.nt_fillG_eq_zero_of_dbar` under `NTZeroHypO`;
* **`nt_fillG_zero_iff_glued_sphTree2_smoothO`**: on a chart on `sphTree2` with local addition
  `p1NLoc` and necks `s₀ = 1`, under `NTCapBall`, there are `R₀` and `r₀ > 0` such that for
  `(a, x)` in `O` with `x` a smooth point, `‖x‖ < r₀`, `a ≠ 0`, `‖a‖ < 1/2` and `R(a) > R₀`:
  `f′(a, x) = 0` iff `∂̄_{jStd}(p1NMapSa p1NLoc c β a η_x) = 0` on `S_a`.  No `NTZeroHyp`;
  `nt_fillG_zero_iff_glued_sphTree2_smoothO_sat`: its hypotheses hold together.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `∂̄` of a `C¹` map read in charts -/

section Dbar

variable {m : ℕ} {X : NodalSurface m}

/-- The derivative of `w` read in the charts at `z` and `w(z)`. -/
def g5A (w : X.S → S2) (z y : X.S) : E2 →L[ℝ] E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (w y) (w z) (w y) ∘L
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y ∘L tangentCoordChange 𝓘(ℝ, E2) z y y)

/-- **`∂̄_J w` read in the charts at `z` and `w(z)`**: `½ (A + J̃(w y) ∘ A ∘ j̃(y))`, `A` the
derivative of `w` in the charts at `z` and `w(z)`. -/
lemma g5_formAt_dbar_eq (J : AlmostComplexStructure E2 S2) (w : X.S → S2) {z y : X.S}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hwy : w y ∈ (extChartAt 𝓘(ℝ, E2) (w z)).source) :
    formAt w z (X.dbar J w) y = (1 / 2 : ℝ) •
      (g5A w z y + qJMat J (w z) (w y) ∘L (g5A w z y ∘L qJMat X.j z y)) := by
  ext1 v
  have e1 : tangentCoordChange 𝓘(ℝ, E2) z y y (qJMat X.j z y v) =
      X.j.J y (tangentCoordChange 𝓘(ℝ, E2) z y y v) := by
    simp only [qJMat, ContinuousLinearMap.comp_apply]
    exact S2Q.q_tcc_inv z y hy _
  have e2 : qJMat J (w z) (w y) (tangentCoordChange 𝓘(ℝ, E2) (w y) (w z) (w y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y (tangentCoordChange 𝓘(ℝ, E2) z y y
        (qJMat X.j z y v)))) = tangentCoordChange 𝓘(ℝ, E2) (w y) (w z) (w y)
      (J.J (w y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y
        (X.j.J y (tangentCoordChange 𝓘(ℝ, E2) z y y v)))) := by
    rw [e1]; exact tcc_qJMat J hwy _
  change tangentCoordChange 𝓘(ℝ, E2) (w y) (w z) (w y) ((1 / 2 : ℝ) •
      @HAdd.hAdd E2 E2 E2 _ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y (tangentCoordChange 𝓘(ℝ, E2) z y y v))
        (J.J (w y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y
          (X.j.J y (tangentCoordChange 𝓘(ℝ, E2) z y y v))))) =
    (1 / 2 : ℝ) • @HAdd.hAdd E2 E2 E2 _ (tangentCoordChange 𝓘(ℝ, E2) (w y) (w z) (w y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y (tangentCoordChange 𝓘(ℝ, E2) z y y v))) (
      qJMat J (w z) (w y) (tangentCoordChange 𝓘(ℝ, E2) (w y) (w z) (w y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y (tangentCoordChange 𝓘(ℝ, E2) z y y
          (qJMat X.j z y v)))))
  rw [e2, map_smul]
  exact congrArg _ ((tangentCoordChange 𝓘(ℝ, E2) (w y) (w z) (w y)).map_add _ _)

/-- **`∂̄_J w` read in charts is continuous at a point where `w` is `C¹`.** -/
theorem g5_continuousAt_formAt_dbar (J : AlmostComplexStructure E2 S2) {w : X.S → S2} {z : X.S}
    (hw : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w z) :
    ContinuousAt (formAt w z (X.dbar J w)) z := by
  have hA : ContinuousAt (g5A w z) z := by
    refine (hw.mfderiv_const (m := 0) (by simp)).continuousAt.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) z,
      hw.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (w z))]
      with y h1 h2
    have h1' : id y ∈ (chartAt E2 (id z)).source := by simpa using h1
    have h2' : w y ∈ (chartAt E2 (w z)).source := by simpa using h2
    exact (inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id w _ h1' h2').trans rfl
  have hJ : ContinuousAt (fun y => qJMat J (w z) (w y)) z :=
    ContinuousAt.comp (g := qJMat J (w z))
      (contMDiffAt_qJMat J (mem_extChartAt_source (w z))).continuousAt hw.continuousAt
  have hj : ContinuousAt (qJMat X.j z) z :=
    (contMDiffAt_qJMat X.j (mem_extChartAt_source z)).continuousAt
  refine ((hA.add (hJ.clm_comp (hA.clm_comp hj))).const_smul (1 / 2 : ℝ)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) z,
    hw.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (w z))]
    with y h1 h2
  exact (g5_formAt_dbar_eq J w h1 h2).symm

/-- A form vanishing near a point (in the closure of its zero set) where it is continuous in the
charts at that point vanishes there. -/
lemma g5_eq_zero_of_mem_closure {u : X.S → S2} {ξ : Form E2 X} {z : X.S}
    (hc : ContinuousAt (formAt u z ξ) z) (hz : z ∈ closure {y | ξ y = 0}) : ξ z = 0 := by
  have h0 : formAt u z ξ z = 0 := by
    by_contra hne
    obtain ⟨x, hx, hx'⟩ := ((mem_closure_iff_frequently.1 hz).and_eventually
      (hc.eventually_ne hne)).exists
    exact hx' (nodeFib_formAt_of_eq_zero hx)
  exact eq_zero_of_formAt (mem_extChartAt_source z) (mem_extChartAt_source (u z)) h0

end Dbar

/-- A function into a normed group, continuous at `p₀` (`0 < t₀ < 1`) and vanishing for almost
every point of an open neighbourhood `U` of `p₀`, vanishes at `p₀`. -/
lemma g5_eq_zero_of_ae_on {F : Type*} [NormedAddCommGroup F] {g : ℝ × ℝ → F} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {p₀ : ℝ × ℝ} (hp : p₀ ∈ U) (h1 : 0 < p₀.2) (h2 : p₀.2 < 1)
    (hg : ContinuousAt g p₀) (h : ∀ᵐ x ∂cyl, x ∈ U → g x = 0) : g p₀ = 0 := by
  by_contra hne
  have hW : {p | g p ≠ 0} ∩ U ∈ 𝓝 p₀ := inter_mem (hg.eventually_ne hne) (hU.mem_nhds hp)
  have h0 : cyl ({p | g p ≠ 0} ∩ U) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with x hx hmem
    exact hmem.1 (hx hmem.2)
  exact (cyl_pos_of_mem_nhds h1 h2 hW).ne' h0


/-- A form read in the charts at its own base point. -/
lemma g5_formAt_self {m : ℕ} {X : NodalSurface m} (u : X.S → S2) (ξ : Form E2 X) (z : X.S) :
    formAt u z ξ z = ξ z := by
  ext1 v
  simp only [formAt, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_self (mem_extChartAt_source _),
    tangentCoordChange_self (mem_extChartAt_source _)]

/-! ## 2. The transport is invertible for small sections -/

section Unit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

lemma g5_zero_mem_qGood (w : Q) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    (x, (0 : E)) ∈ S2Q.qGood J L w := by
  refine ⟨S2Q.zero_mem_qDom L w hx, ?_⟩
  change IsUnit (S2Q.qGam J L w (x, 0))
  rw [S2Q.qGam_zero J L w hx]
  exact isUnit_one

/-- The transport at `(u y, η y)` is invertible when the pair read at `u z` lies in `qGood`. -/
lemma g5_isUnit_of_qGood {z y : X.S} {η : Section E X}
    (hy : u y ∈ (extChartAt 𝓘(ℝ, E) (u z)).source)
    (h : p1nzG u z η y ∈ S2Q.qGood J L (u z)) : IsUnit (L.transport J (u y) (η y)) := by
  have h1 := S2Q.isUnit_transport_of_qGam J L (u z) h.1 h.2
  have e : (extChartAt 𝓘(ℝ, E) (u z)).symm (p1nzG u z η y).1 = u y :=
    (extChartAt 𝓘(ℝ, E) (u z)).left_inv hy
  have h2 := S2Q.q_isUnit_transport_base L J (u z) e _ h1
  have e2 : tangentCoordChange 𝓘(ℝ, E) (u z) (u y) (u y) (secAt u z η y) = η y :=
    S2Q.q_tcc_inv (u z) (u y) hy (η y)
  rwa [e2] at h2

variable (hT : ChartsOnto X) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  {A : SectionAtlas (E := E) X u} (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

include hT hu hA in
/-- **The transport is invertible at every point for sections of small norm**: there is `r > 0`
such that for every continuous section `η` represented by `v` with `‖v‖ < r`, the transport
`Γ(ex(u y, η y), u y)` is invertible at every point `y`. -/
theorem g5_exists_unit : ∃ r > 0, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0),
    IsContSection u η → IsRep η v → ‖v‖ < r → ∀ y, IsUnit (L.transport J (u y) (η y)) := by
  have hd : ∀ i : Fin A.nd, ∃ r > 0, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0),
      IsContSection u η → IsRep η v → ‖v‖ < r →
        ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
          p1nzG u (A.center i) η (X.discPt (A.center i) (A.ε i) p) ∈
            S2Q.qGood J L (u (A.center i)) := fun i => by
    have hO : IsOpen ((fun t : E × (E × (E2 →L[ℝ] E)) => (t.1, t.2.1)) ⁻¹'
        S2Q.qGood J L (u (A.center i))) :=
      (S2Q.isOpen_qGood J L _).preimage (by fun_prop)
    obtain ⟨r, hr, h⟩ := p1nz_exists_rad_disc hT hu hA δ h0 hmono i hO fun p hp =>
      g5_zero_mem_qGood J L _ ((extChartAt 𝓘(ℝ, E) (u (A.center i))).map_source
        (hA i p (closedDisc_sub_KP (p1sa_core_sub hp))))
    exact ⟨r, hr, fun η v hc hrep hv p hp => h η v hc hrep hv p hp⟩
  have hn : ∀ j : Fin A.nn, ∃ r > 0, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0),
      IsContSection u η → IsRep η v → ‖v‖ < r →
        p1nzG u (A.node j) η (A.node j) ∈ S2Q.qGood J L (u (A.node j)) ∧
        ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 →
          p1nzG u (A.node j) η (X.polar (A.hol j) p) ∈ S2Q.qGood J L (u (A.node j)) := fun j =>
    p1nz_exists_rad_neck hu δ h0 hmono j (S2Q.isOpen_qGood J L _)
      (g5_zero_mem_qGood J L _ (mem_extChartAt_target _))
      fun p hp => g5_zero_mem_qGood J L _ ((extChartAt 𝓘(ℝ, E) (u (A.node j))).map_source
        (A.neck_chart j p (by linarith)).2)
  choose rd hrd hd' using hd
  choose rn hrn hn' using hn
  obtain ⟨h1, h1'⟩ := p1nz_inv_sum rd hrd
  obtain ⟨h2, h2'⟩ := p1nz_inv_sum rn hrn
  refine ⟨min (1 + ∑ i, (rd i)⁻¹)⁻¹ (1 + ∑ j, (rn j)⁻¹)⁻¹, lt_min h1 h2,
    fun η v hc hrep hv y => ?_⟩
  have hvd : ∀ i, ‖v‖ < rd i := fun i => lt_of_lt_of_le hv ((min_le_left _ _).trans (h1' i))
  have hvn : ∀ j, ‖v‖ < rn j := fun j => lt_of_lt_of_le hv ((min_le_right _ _).trans (h2' j))
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact g5_isUnit_of_qGood J L (hA i p (closedDisc_sub_KP (p1sa_core_sub hp)))
      (hd' i η v hc hrep (hvd i) p hp)
  · exact g5_isUnit_of_qGood J L (mem_extChartAt_source _) (hn' j η v hc hrep (hvn j)).1
  · exact g5_isUnit_of_qGood J L (A.neck_chart j p (by linarith)).2
      ((hn' j η v hc hrep (hvn j)).2 p hp)

end Unit

/-! ## 3. Forms of a chart on a tree of spheres -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- The points of the necks are not nodal. -/
lemma g5_polar_not_nodal (j : Fin C.A.nn) (p : ℝ × ℝ) :
    T.X.polar (C.A.hol j) p ∉ T.X.nodalPts := by
  obtain ⟨vb, hvb, -⟩ := ntoc_hol_symm C.hA j
  rw [ntoc_polar_eq C.hA j hvb p]
  exact ntoc_not_nodal vb.1 vb.2 (expPolar_ne_zero p)

/-- The points of the discs are not nodal. -/
lemma g5_discPt_not_nodal (i : Fin C.A.nd) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8) :
    T.X.discPt (C.A.center i) (C.A.ε i) p ∉ T.X.nodalPts := by
  rintro ⟨q, hq, hx⟩
  exact C.A.disc_avoid i p hp q hq hx

variable {η : Section E2 T.X}
  (hU : ∀ y, IsUnit (C.L.transport jStd (c.fold y) (η y)))
  (hw : ∀ z ∉ T.X.nodalPts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (ntExp c C.L η) z)

include hU in
/-- Where `f_c(η)` vanishes on one nonzero vector, `∂̄(exp_c η)` vanishes. -/
lemma g5_dbar_zero_of_secF {y : T.X.S} {v : E2} (hv : v ≠ 0) (h : ntSecF c C.L η y v = 0) :
    T.X.dbar jStd (ntExp c C.L η) y = 0 :=
  (ntbg_secF_eq_zero_iff C.L η y (hU y)).1
    (nodeFib_form_eq_zero jStd (ntbg_secF_mem C.L η y (hU y)) hv h)

include hU hw in
/-- **The neck part**: if the neck blocks `(j, k)` of a representative of `f_c(η)` vanish for
`s ∈ I`, then `∂̄(exp_c η)` vanishes at `σ(s, t)`, `s ∈ I`, `s > s₀ + 1`, `0 < t < 1`.  Only the
continuity of `∂̄(exp_c η)` at the points of the neck is used. -/
theorem g5_eq_zero_on_neck {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (h : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntSecF c C.L η) v)
    (j : Fin C.A.nn) {I : Set ℝ} (hI : IsOpen I)
    (hv : ∀ k, ∀ᵐ x ∂cyl, x.1 ∈ I → (H.val (v.2 (j, k)) : ℝ × ℝ → ℝ) x = 0)
    {p₀ : ℝ × ℝ} (hs : C.A.s0 j + 1 < p₀.1) (hpI : p₀.1 ∈ I) (ht0 : 0 < p₀.2)
    (ht1 : p₀.2 < 1) :
    T.X.dbar jStd (ntExp c C.L η) (T.X.polar (C.A.hol j) p₀) = 0 := by
  set ξ := ntSecF c C.L η
  set w := ntExp c C.L η
  set ζ := T.X.dbar jStd w
  set σ := T.X.polar (C.A.hol j)
  set z := σ p₀
  set u := c.fold
  have hσc := ntbg_continuous_polar C j
  have hσs := ntbg_contMDiff_polar C j
  -- a.e. on `I ∩ (s₀ + 1, ∞)`, `∂̄(exp_c η) = 0` along the neck
  set I' := I ∩ Ioi (C.A.s0 j + 1) with hI'def
  have hI' : IsOpen I' := hI.inter isOpen_Ioi
  have hall : ∀ᵐ p ∂cyl, ∀ k, p.1 ∈ I → formNeckRep C.ntAtlas j k ξ p = 0 := by
    rw [ae_all_iff]
    intro k
    filter_upwards [hv k, h.2 j k] with x h1 h2 hx
    rw [← h2]; exact h1 hx
  have hae : ∀ᵐ p ∂cyl, p ∈ Prod.fst ⁻¹' I' → ζ (σ p) = 0 := by
    filter_upwards [hall] with p hp hpI'
    have hp1 : C.A.s0 j + 1 < p.1 := hpI'.2
    have hk : ∀ k, crd k (T.X.formInPolar u ξ (C.A.hol j) (C.A.node j) p) = 0 := fun k => by
      have h1 := hp k hpI'.1
      change Real.smoothTransition (p.1 - C.A.s0 j) *
        crd k (T.X.formInPolar u ξ (C.A.hol j) (C.A.node j) p) = 0 at h1
      rwa [Real.smoothTransition.one_of_one_le (by linarith), one_mul] at h1
    have h0 : T.X.formInPolar u ξ (C.A.hol j) (C.A.node j) p = 0 :=
      (Module.finBasis ℝ E2).ext_elem fun k => by simpa using hk k
    unfold NodalSurface.formInPolar at h0
    have hsrc : u (σ p) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      C.fold_polar j p (by linarith)
    have hn : u (C.A.node j) = pt 2 := C.fold_node j
    rw [hn] at h0
    have h3 := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (u (σ p)) (u (σ p))) h0
    rw [map_zero, S2Q.q_tcc_inv (pt 2 : S2) (u (σ p)) hsrc] at h3
    exact g5_dbar_zero_of_secF C hU (ntbg_mfderiv_polar_ne_zero C j p) h3
  -- the reading along the neck is continuous at `p₀`
  set N : Set (ℝ × ℝ) := σ ⁻¹' (extChartAt 𝓘(ℝ, E2) z).source
  have hNo : IsOpen N := (isOpen_extChartAt_source z).preimage hσc
  have hp₀N : p₀ ∈ N := mem_extChartAt_source z
  have hcd : ContDiffOn ℝ ∞ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) N := by
    intro p hp
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z) (σ p) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hp)
    exact (contMDiffAt_iff_contDiffAt.1 (h1.comp p (hσs p))).contDiffWithinAt
  have hD : ContinuousAt (fun p => fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) p) p₀ :=
    (hcd.continuousOn_fderiv_of_isOpen hNo (by simp)).continuousAt (hNo.mem_nhds hp₀N)
  have hF : ContinuousAt (fun p => formAt w z ζ (σ p)) p₀ :=
    ContinuousAt.comp (f := σ) (g := formAt w z ζ)
      (g5_continuousAt_formAt_dbar jStd (hw z (g5_polar_not_nodal C j p₀))) hσc.continuousAt
  set g : ℝ × ℝ → E2 := fun p =>
    formAt w z ζ (σ p) (fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) p (1, 0))
  have hg : ContinuousAt g p₀ := hF.clm_apply (hD.clm_apply continuousAt_const)
  have hg0 : g p₀ = 0 := by
    refine g5_eq_zero_of_ae_on (hI'.preimage continuous_fst) ⟨hpI, hs⟩ ht0 ht1 hg ?_
    filter_upwards [hae] with p hp hpU
    change formAt w z ζ (σ p) _ = 0
    rw [nodeFib_formAt_of_eq_zero (hp hpU)]
    rfl
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p₀ := (hσs p₀).mdifferentiableAt (by simp)
  have e1 := tcc_mfderivN hmd z (mem_extChartAt_source z) (1, 0)
  have e3 : tangentCoordChange 𝓘(ℝ, E2) z z z (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p₀ (1, 0)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p₀ (1, 0) := tangentCoordChange_self (mem_extChartAt_source _)
  change tangentCoordChange 𝓘(ℝ, E2) z z z _ = _ at e1
  rw [e3] at e1
  have hz : ζ z (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p₀ (1, 0)) = 0 := by
    have := hg0
    change formAt w z ζ z (fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) p₀ (1, 0)) = 0 at this
    rwa [g5_formAt_self, ← e1] at this
  exact nodeFib_form_eq_zero jStd (NodalSurface.dbar_mem_antiLinearForms jStd T.X w z)
    (ntbg_mfderiv_polar_ne_zero C j p₀) hz

include hU hw in
/-- **The disc part**: if the disc blocks `(i, ·, ·)` of `f_c(η)` vanish, then `∂̄(exp_c η)`
vanishes on the disc core of `i`. -/
theorem g5_eq_zero_on_disc (i : Fin C.A.nd)
    (hd : ∀ d k, formDiscRep C.ntAtlas i d k (ntSecF c C.L η) =ᵐ[cyl] 0)
    {p₀ : ℝ × ℝ} (hp₀ : p₀.1 ^ 2 + (p₀.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    T.X.dbar jStd (ntExp c C.L η) (T.X.discPt (C.A.center i) (C.A.ε i) p₀) = 0 := by
  set ξ := ntSecF c C.L η
  set w := ntExp c C.L η
  set ζ := T.X.dbar jStd w
  set ψ := T.X.discPt (C.A.center i) (C.A.ε i)
  set z := ψ p₀
  set U : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8}
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hp₀U : p₀ ∈ U := by
    change p₀.1 ^ 2 + (p₀.2 - 1 / 2) ^ 2 < 1 / 8
    linarith
  have hall : ∀ᵐ p ∂cyl, ∀ d k, formDiscRep C.ntAtlas i d k ξ p = 0 := by
    rw [ae_all_iff]; intro d
    rw [ae_all_iff]; intro k
    filter_upwards [hd d k] with p hp
    exact hp
  have hae : ∀ᵐ p ∂cyl, p ∈ U → ζ (ψ p) = 0 := by
    filter_upwards [hall] with p hp hpU
    have hcut : discCut p ≠ 0 := (Real.smoothTransition.pos_of_pos (by
      have : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 := hpU
      linarith)).ne'
    have hdc := C.ntAtlas.disc_chart i p hpU
    have hF : formAt c.fold (C.A.center i) ξ (ψ p) = 0 := by
      refine E2_ext fun d => ?_
      refine (Module.finBasis ℝ E2).ext_elem fun k => ?_
      have h1 := hp d k
      change discCut p * crd k (formAt c.fold (C.A.center i) ξ (ψ p)
        (EuclideanSpace.single d 1)) = 0 at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left hcut
      simpa using h2
    have hξ : ξ (ψ p) = 0 :=
      eq_zero_of_formAt ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).map_target hdc.1) hdc.2 hF
    exact (ntbg_secF_eq_zero_iff C.L η (ψ p) (hU _)).1 hξ
  have hψ : ContinuousAt ψ p₀ := (continuous_discPt T.chartsOnto _ _).continuousAt
  have hg : ContinuousAt (fun p => formAt w z ζ (ψ p)) p₀ :=
    ContinuousAt.comp (f := ψ) (g := formAt w z ζ)
      (g5_continuousAt_formAt_dbar jStd (hw z (g5_discPt_not_nodal C i hp₀U))) hψ
  have hp2 : 1 / 4 ≤ p₀.2 ∧ p₀.2 ≤ 3 / 4 := by
    constructor <;> nlinarith [sq_nonneg p₀.1, sq_nonneg (p₀.2 - 1 / 4), sq_nonneg (p₀.2 - 3 / 4)]
  have hg0 : formAt w z ζ (ψ p₀) = 0 := by
    refine g5_eq_zero_of_ae_on hUo hp₀U (by linarith) (by linarith) hg ?_
    filter_upwards [hae] with p hp hpU
    exact nodeFib_formAt_of_eq_zero (hp hpU)
  rwa [g5_formAt_self] at hg0

include hU hw in
/-- **A representative of `f_c(η)` carried by the far part of the necks**: `∂̄(exp_c η)`
vanishes on the disc cores and at `σ(s, t)` for `s₀ + 1 ≤ s < σ`. -/
theorem g5_eq_zero_of_far {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (h : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntSecF c C.L η) v)
    {σ : ℝ} (hv : ntIsFar σ v) :
    (∀ i (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      T.X.dbar jStd (ntExp c C.L η) (T.X.discPt (C.A.center i) (C.A.ε i) p) = 0) ∧
    ∀ j (p : ℝ × ℝ), C.A.s0 j + 1 ≤ p.1 → p.1 < σ →
      T.X.dbar jStd (ntExp c C.L η) (T.X.polar (C.A.hol j) p) = 0 := by
  refine ⟨fun i p hp => ?_, fun j p hp1 hp2 => ?_⟩
  · refine g5_eq_zero_on_disc C hU hw i (fun d k => ?_) hp
    refine (h.1 i d k).symm.trans ?_
    have e : fDiscBlock (A := C.ntAtlas) v i d k = 0 := by
      change v.1 (i, d, k) = 0
      rw [hv.1]; rfl
    convert (val_zero_ae (k := 2) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)) using 3
    exact congrArg Subtype.val e
  · have hU' : T.X.polar (C.A.hol j) '' (Ioo (C.A.s0 j + 1) σ ×ˢ Ioo (0 : ℝ) 1) ⊆
        {y | T.X.dbar jStd (ntExp c C.L η) y = 0} := by
      rintro _ ⟨q, ⟨⟨hs, hsσ⟩, ht0, ht1⟩, rfl⟩
      exact g5_eq_zero_on_neck C hU hw h j isOpen_Iio (fun k => (hv.2 (j, k)).mono
        fun x hx hxI => hx (le_of_lt (mem_Iio.1 hxI))) hs hsσ ht0 ht1
    have he : T.X.polar (C.A.hol j) p = T.X.polar (C.A.hol j) (p.1, Int.fract p.2) := by
      rw [← polar_add_int (C.A.hol j) p.1 (Int.fract p.2) ⌊p.2⌋, Int.fract_add_floor]
    rw [he]
    refine g5_eq_zero_of_mem_closure
      (g5_continuousAt_formAt_dbar jStd (hw _ (g5_polar_not_nodal C j _))) (closure_mono hU' ?_)
    refine image_closure_subset_closure_image (ntbg_continuous_polar C j) ⟨_, ?_, rfl⟩
    rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by norm_num)]
    exact ⟨⟨hp1, hp2.le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

end Tree

/-! ## 4. The hypotheses off the nodal points -/

section Zeros

open Neck (glLength isCutoff_stdCutoff)

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ
set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- **The hypotheses on a point `x` of `E_c`, off the nodal points**: on the ball of `ntN`, the
caps of the node cut-offs lie in the affine region for `η_x`, the transport along `exp_c(η_x)`
is invertible at every point and `exp_c(η_x)` is `C¹` at every point which is not nodal.  It
holds at every `x` of small norm (`ntZeroHypO_exists`). -/
structure NTZeroHypO (x : (ntEuSc C) 0) : Prop where
  ball : ‖x‖ < ntRad C hcap
  cap : NTNodeCap C (ntKEta C x)
  unit : ∀ y, IsUnit (C.L.transport jStd (c.fold y) (ntKEta C x y))
  c1 : ∀ z ∉ T.X.nodalPts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (ntExp c C.L (ntKEta C x)) z

variable {C hcap}

lemma NTZeroHypO.rep {x : (ntEuSc C) 0} (H : NTZeroHypO C hcap x) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntSecF c C.L (ntKEta C x)) (ntN C hcap x).1 :=
  ntN_rep C hcap H.ball (ntKEta_spec C x).1 (ntKEta_spec C x).2.2.1 H.cap

variable (C hcap)

/-- **`NTZeroHypO` holds at every point of small norm**: given `NTCapBall C r'`, there is
`r > 0` such that `NTZeroHypO C hcap x` holds for every `x` with `‖x‖ < r` and `‖x‖ < r'`. -/
theorem ntZeroHypO_exists {r' : ℝ} (hb : NTCapBall C r') :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → ‖x‖ < r' → NTZeroHypO C hcap x := by
  obtain ⟨r1, hr1, hs⟩ := ntoc_exists_small C C.L
  obtain ⟨r2, hr2, hu⟩ := g5_exists_unit jStd C.L T.chartsOnto c.contMDiff_fold
    (nt_discsInCharts C) C.δ C.h0 C.hmono
  refine ⟨min (ntRad C hcap) (min r1 r2), lt_min (ntRad_pos C hcap) (lt_min hr1 hr2),
    fun x hx hx' => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := ntKEta_spec C x
  have h1 : ‖x‖ < r1 := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : ‖x‖ < r2 := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact
    { ball := hx.trans_le (min_le_left _ _)
      cap := hb x hx' _ hc hrep
      unit := hu _ x.1 hc hrep h2
      c1 := fun z hz =>
        ntoc_contMDiffAt C C.L contMDiff_id hc hrep (hs _ x.1 hc hrep h1) hz }

/-- `NTZeroHypO` at `x = 0` on the ball of `NTCapBall`. -/
theorem ntZeroHypO_zero {r' : ℝ} (hb : NTCapBall C r') (hr' : 0 < r') : NTZeroHypO C hcap 0 := by
  obtain ⟨r, hr, h⟩ := ntZeroHypO_exists C hcap hb
  exact h 0 (by rw [norm_zero]; exact hr) (by rw [norm_zero]; exact hr')

/-- **Over `a ≠ 0`, a zero of `f′` is holomorphic off the middle of the necks**, under
`NTZeroHypO` (as `GWMemoir.nt_fillG_zero_dbar_near`). -/
theorem nt_fillG_zero_dbar_nearO (e : Fin T.k → SC 0) {p : (parDom VV (ntEuSc C)) 0}
    (hp : ‖p.1‖ < ntA0 C) (H : NTZeroHypO C hcap p.2) {σ : ℝ}
    (hσ : ∀ j, p.1 j ≠ 0 → ∀ j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j')
    (h0 : ntFillG C hcap e p = 0) :
    (∀ i (q : ℝ × ℝ), q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.discPt (C.A.center i) (C.A.ε i) q) = 0) ∧
    ∀ j (q : ℝ × ℝ), C.A.s0 j + 1 ≤ q.1 → q.1 < σ →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.polar (C.A.hol j) q) = 0 :=
  g5_eq_zero_of_far C H.unit H.c1 H.rep (ntbg_ntN_isFar C hcap e hp hσ h0)

/-- **`ntN x` is carried by the far part when `exp_c(η_x)` is holomorphic off it**, under
`NTZeroHypO` (as `GWMemoir.nt_ntN_isFar_of_dbar`). -/
theorem nt_ntN_isFar_of_dbarO {x : (ntEuSc C) 0} (H : NTZeroHypO C hcap x) {σ : ℝ}
    (hd : ∀ i (q : ℝ × ℝ), q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C x)) (T.X.discPt (C.A.center i) (C.A.ε i) q) = 0)
    (hn : ∀ j (q : ℝ × ℝ), C.A.s0 j < q.1 → q.1 ≤ σ →
      T.X.dbar jStd (ntExp c C.L (ntKEta C x)) (T.X.polar (C.A.hol j) q) = 0) :
    ntIsFar σ ((ntN C hcap x).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) := by
  set ξ := ntSecF c C.L (ntKEta C x)
  have hz : ∀ y, T.X.dbar jStd (ntExp c C.L (ntKEta C x)) y = 0 → ξ y = 0 := fun y h =>
    (ntbg_secF_eq_zero_iff C.L _ y (H.unit y)).2 h
  have hr := H.rep
  refine ⟨funext fun o => ?_, fun jk => ?_⟩
  · obtain ⟨i, d, k⟩ := o
    have hf : formDiscRep C.ntAtlas i d k ξ = 0 := funext fun q => by
      change discCut q * crd k (formAt c.fold (C.A.center i) ξ
        (T.X.discPt (C.A.center i) (C.A.ε i) q) (EuclideanSpace.single d 1)) = 0
      by_cases hq : q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8
      · have h0 := hz _ (hd i q hq)
        simp [formAt, h0]
      · have : discCut q = 0 := Real.smoothTransition.zero_of_nonpos (by
          simp only [not_lt] at hq; linarith)
        rw [this, zero_mul]
    refine H_ext_ae ((hr.1 i d k).trans ?_)
    rw [hf]
    exact val_zero_ae.symm
  · obtain ⟨j, k⟩ := jk
    filter_upwards [hr.2 j k] with q hq hqI
    refine Eq.trans hq ?_
    by_cases hp : 0 < q.1 - C.A.s0 j
    · change Real.smoothTransition (q.1 - C.A.s0 j) *
        crd k (T.X.formInPolar c.fold ξ (C.A.hol j) (C.A.node j) q) = 0
      unfold NodalSurface.formInPolar
      have h0 : ξ (T.X.polar (C.A.hol j) q)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) q (1, 0)) = 0 := by
        rw [hz _ (hn j q (by linarith) hqI)]; rfl
      rw [h0, map_zero, map_zero, mul_zero]
    · change Real.smoothTransition (q.1 - C.A.s0 j) * _ = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

variable {C hcap} in
/-- **At a zero of `f′` on `O`**, under `NTZeroHypO` (as `GWMemoir.nt_fillG_zero_dbar`). -/
theorem nt_fillG_zero_dbarO (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha : ∀ j, p.1 j ≠ 0) (H : NTZeroHypO C hcap p.2) {s₁ σ : ℝ} (hs₁ : 1 ≤ s₁)
    (hR : ∀ j, s₁ + 1 < glLength (p.1 j) / 2) (hσ1 : ∀ o, C.A.s0 o + s₁ ≤ σ)
    (hσ2 : ∀ j j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j') (hDe : NTDeNear C e s₁)
    (h0 : ntFillG C hcap e p = 0) :
    (∀ i (q : ℝ × ℝ), q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.discPt (C.A.center i) (C.A.ε i) q) = 0) ∧
    (∀ j (q : ℝ × ℝ), C.A.s0 j + 1 ≤ q.1 → q.1 < σ →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.polar (C.A.hol j) q) = 0) ∧
    NTGlHolMid C e p s₁ :=
  have h := nt_fillG_zero_dbar_nearO C hcap e hp.1 H (fun j _ j' => hσ2 j j') h0
  ⟨h.1, h.2, ((nt_fillG_zero_iff_core C hcap hb e hp hpa hO ha hs₁ hR hσ1 hσ2 hDe).1 h0).2⟩

variable {C hcap} in
/-- **The converse on `O`**, under `NTZeroHypO` (as `GWMemoir.nt_fillG_eq_zero_of_dbar`). -/
theorem nt_fillG_eq_zero_of_dbarO (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha : ∀ j, p.1 j ≠ 0) (H : NTZeroHypO C hcap p.2) {s₁ σ : ℝ} (hs₁ : 1 ≤ s₁)
    (hR : ∀ j, s₁ + 1 < glLength (p.1 j) / 2) (hσ1 : ∀ o, C.A.s0 o + s₁ ≤ σ)
    (hσ2 : ∀ j j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j') (hDe : NTDeNear C e s₁)
    (hd : ∀ i (q : ℝ × ℝ), q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.discPt (C.A.center i) (C.A.ε i) q) = 0)
    (hn : ∀ j (q : ℝ × ℝ), C.A.s0 j < q.1 → q.1 ≤ σ →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.polar (C.A.hol j) q) = 0)
    (hM : NTGlHolMid C e p s₁) : ntFillG C hcap e p = 0 :=
  (nt_fillG_zero_iff_core C hcap hb e hp hpa hO ha hs₁ hR hσ1 hσ2 hDe).2
    ⟨nt_ntN_isFar_of_dbarO C hcap H hd hn, hM⟩

end Zeros

/-! ## 5. `sphTree2` -/

section Two

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2)

/-- **The zeros of the filled section over `a ≠ 0` are the holomorphic glued maps, under
`NTZeroHypO` and the off-node regularity `P1NGlRegO`**: as
`GWMemoir.nt_fillG_zero_iff_glued_sphTree2_reg`, with `NTZeroHypO` in place of `NTZeroHyp`. -/
theorem nt_fillG_zero_iff_glued_sphTree2_regO (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) :
    ∃ R₀ : ℝ, ∀ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
      p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} →
      ‖p.1‖ < ntSpA1 C → ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 →
      ∀ (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2), R₀ < glLength (p.1 p1nbJ) →
      NTZeroHypO C hcap p.2 → P1NGlRegO (ntKEta C p.2) → ∀ (s : Fin 3) (c : p1Conf3),
      ((p1NDomSa s (p.1 p1nbJ) ha0 ha).dbar jStd
          (p1NMapSa p1NLoc c Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) = 0 ↔
        ntFillG C hcap (fun _ => ntcE C) p = 0) := by
  obtain ⟨δ, hδ, hdisc⟩ := g3t_disc_bound C
  refine ⟨max 8 (-Real.log (δ / 2) / Real.pi), ?_⟩
  intro p hp hpa hO ha0 ha hR H hη s c
  set a := p.1 p1nbJ with hadef
  set R := glLength a with hRdef
  set η := ntKEta C p.2
  have hpi := Real.pi_pos
  have hR8 : 8 < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hRδ : 2 * Real.exp (-Real.pi * R) < δ := by
    have h1 : -Real.log (δ / 2) / Real.pi < R := lt_of_le_of_lt (le_max_right _ _) hR
    have h2 : -Real.pi * R < Real.log (δ / 2) := by
      rw [div_lt_iff₀ hpi] at h1; linarith
    have h3 := Real.exp_lt_exp.2 h2
    rw [Real.exp_log (by positivity)] at h3
    linarith
  have haj : ∀ j, p.1 j ≠ 0 := fun j => by rw [p1nb_fin_eq j]; exact ha0
  have hRj : ∀ j, (1 : ℝ) + 1 < glLength (p.1 j) / 2 := fun j => by
    rw [p1nb_fin_eq j]; linarith
  have hσ1 : ∀ o, C.A.s0 o + 1 ≤ 3 := fun o => by rw [hs0]; norm_num
  have hσ2 : ∀ j j', (3 : ℝ) + 2 < glLength (p.1 j) / 2 + C.A.s0 j' := fun j j' => by
    rw [p1nb_fin_eq j, hs0]; linarith
  have hDe := ntDeNear_ntcE C (ntCentreUp_two C) 1
  have hexp : ntExp ntCentre2 C.L η = p1NPre p1NLoc η :=
    (ntbg_exp_two C η).trans (by rw [hL])
  have hMid := g4_glHolMid_iff hs0 ha0 ha (by linarith) hη
  have h6 : Real.exp (-Real.pi * R) < Real.exp (-2 * Real.pi * 3) :=
    Real.exp_lt_exp.2 (by nlinarith)
  rw [p1NMapSa_dbar_zero_iff_gl ha0 ha p1NLoc s c _ η
    (g4_gl_mdifferentiableAt isCutoff_stdCutoff hη (by linarith))]
  constructor
  · intro h0
    obtain ⟨hi, hii, hiii⟩ := g4_pieces_of_dbar_gl isCutoff_stdCutoff hη h0
    refine nt_fillG_eq_zero_of_dbarO hb _ hp hpa hO haj H le_rfl hRj hσ1 hσ2 hDe ?_ ?_
      (hMid.2 fun y h1 _ => hiii y h1)
    · intro i q hq
      rw [hexp]
      have hd := hdisc i q (show q ∈ closedDisc from hq.le)
      generalize sphTree2.X.discPt (C.A.center i) (C.A.ε i) q = y at hd ⊢
      rcases y with z | z
      · exact hi z (g3t_far_of_dist hd hRδ)
      · exact hii z (g3t_far_of_dist hd hRδ)
    · intro o q hq1 hq3
      rw [hexp]
      rw [hs0] at hq1
      have hb' : 2 * Real.exp (-Real.pi * R) < ‖φp (nodeU_chart.symm (expPolar q))‖ := by
        rw [g3t_norm_phi_polar]
        have : Real.exp (-2 * Real.pi * 3) ≤ Real.exp (-2 * Real.pi * q.1) :=
          Real.exp_le_exp.2 (by nlinarith)
        linarith
      rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
      · rw [g3t_polar_inl C ho]; exact hi _ (Or.inr hb')
      · rw [g3t_polar_inr C ho]; exact hii _ (Or.inr hb')
  · intro h0
    obtain ⟨hd, hn, hM⟩ := nt_fillG_zero_dbarO hb _ hp hpa hO haj H le_rfl hRj hσ1 hσ2 hDe h0
    rw [hexp] at hd hn
    have key : ∀ y : sphTree2.X.S, ∀ z : S2, (y = Sum.inl z ∨ y = Sum.inr z) →
        (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
        sphTree2.X.dbar jStd (p1NPre p1NLoc η) y = 0 := by
      intro y z hyz hz
      rcases C.A.cover y with ⟨i, q, hq, hy⟩ | ⟨o, hy | ⟨q, hq, hy⟩⟩
      · rw [hy]; exact hd i q hq
      · exfalso
        have hz' : z = pt 2 := by
          rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho <;>
            rw [ho] at hy <;> rcases hyz with rfl | rfl <;> first
              | exact Sum.inl.inj hy | exact Sum.inr.inj hy | exact absurd hy Sum.inl_ne_inr
              | exact absurd hy Sum.inr_ne_inl
        rw [hz', p1ng_phi_pt2, norm_zero] at hz
        rcases hz with h | h
        · exact pt_ne_neg 2 h
        · have := Real.exp_pos (-6 * Real.pi); linarith
      · rw [hs0] at hq
        have hzq : z = nodeU_chart.symm (expPolar q) := by
          rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
          · rw [g3t_polar_inl C ho] at hy
            rcases hyz with rfl | rfl
            · exact Sum.inl.inj hy
            · exact absurd hy Sum.inr_ne_inl
          · rw [g3t_polar_inr C ho] at hy
            rcases hyz with rfl | rfl
            · exact absurd hy Sum.inl_ne_inr
            · exact Sum.inr.inj hy
        have hq3 : q.1 < 3 := by
          rcases hz with h | h
          · exact absurd (hzq ▸ h) (nodeSa_chi_symm_ne _)
          · rw [hzq, g3t_norm_phi_polar] at h
            by_contra hc
            have : Real.exp (-2 * Real.pi * q.1) ≤ Real.exp (-6 * Real.pi) :=
              Real.exp_le_exp.2 (by nlinarith)
            linarith
        rw [hy]
        exact hn o q (by rw [hs0]; linarith) hq3
    refine g4_dbar_gl_of_pieces isCutoff_stdCutoff hη (by linarith) (fun z hz => ?_)
      (fun z hz => ?_) (hMid.1 hM)
    · exact key (Sum.inl z) z (Or.inl rfl) hz
    · exact key (Sum.inr z) z (Or.inr rfl) hz

/-- **The zeros of the filled section at the smooth points, with no further hypothesis**: on a
chart on `sphTree2` with local addition `p1NLoc` and necks `s₀ = 1`, under `NTCapBall`, there
are `R₀` and `r₀ > 0` such that for `(a, x)` in `O` with `x` a smooth point of `E_c`,
`‖x‖ < r₀`, `a ≠ 0`, `‖a‖ < 1/2` and `R(a) > R₀`: `f′(a, x) = 0` (with `eⱼ = ntcE C`) iff
`∂̄_{jStd}(p1NMapSa p1NLoc c β a η_x) = 0` on `S_a`.  `NTZeroHyp` is not assumed: its fields
off the nodal points hold for small `x` (`ntZeroHypO_exists`). -/
theorem nt_fillG_zero_iff_glued_sphTree2_smoothO (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) :
    ∃ R₀ : ℝ, ∃ r₀ > 0, ∀ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
      p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} →
      ‖p.1‖ < ntSpA1 C → ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 →
      p.2 ∈ (ntEuSc C).smooth → ‖p.2‖ < r₀ →
      ∀ (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2), R₀ < glLength (p.1 p1nbJ) →
      ∀ (s : Fin 3) (c : p1Conf3),
      ((p1NDomSa s (p.1 p1nbJ) ha0 ha).dbar jStd
          (p1NMapSa p1NLoc c Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) = 0 ↔
        ntFillG C hcap (fun _ => ntcE C) p = 0) := by
  obtain ⟨R₀, hR₀⟩ := nt_fillG_zero_iff_glued_sphTree2_regO C hcap hL hs0 hb
  obtain ⟨r₁, hr₁, hreg⟩ := ntg4_exists_p1NGlRegO C hL hs0
  obtain ⟨r₂, hr₂, hH⟩ := ntZeroHypO_exists C hcap hb
  refine ⟨R₀, min r₁ r₂, lt_min hr₁ hr₂, fun p hp hpa hO hsm hr ha0 ha hR => ?_⟩
  have hp2 : ‖p.2‖ < ntPtdRad C hcap := hp.2
  exact hR₀ p hp hpa hO ha0 ha hR (hH p.2 (hr.trans_le (min_le_right _ _)) hp2)
    (hreg p.2 hsm (hr.trans_le (min_le_left _ _)))

omit hcap in
/-- **The hypotheses of `nt_fillG_zero_iff_glued_sphTree2_smoothO` hold together**: on a chart
of `p1nb_exists_chart`, `NTCapBall` holds, and for every `R₀` and `r₀ > 0` there is a point
`(a, 0)` of `O` (`0` a smooth point, `‖0‖ < r₀`) with `a ≠ 0`, `‖a‖ < 1/2` and `R(a) > R₀`. -/
theorem nt_fillG_zero_iff_glued_sphTree2_smoothO_sat :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      (∀ o, C.A.s0 o = 1) ∧ NTCapBall C (ntPtdRad C hcap) ∧ ∀ R₀ : ℝ, ∀ r₀ > 0,
        ∃ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
          p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} ∧
          ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧
          p.2 ∈ (ntEuSc C).smooth ∧ ‖p.2‖ < r₀ ∧ p.1 p1nbJ ≠ 0 ∧
          ‖p.1 p1nbJ‖ < 1 / 2 ∧ R₀ < glLength (p.1 p1nbJ) := by
  obtain ⟨C, hcap, hL, hs0, hb, h⟩ := nt_fillG_zero_iff_glued_sphTree2_smooth_sat
  refine ⟨C, hcap, hL, hs0, hb, fun R₀ r₀ hr₀ => ?_⟩
  obtain ⟨p, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h R₀ r₀ hr₀
  exact ⟨p, h1, h2, h3, h4, h5, h6, h7, h8⟩

end Two

end GWMemoir

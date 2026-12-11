import GWMemoir.P1NAreaCmp
import GWMemoir.P1SmArea

/-!
# Area `≥ 0` and area `> 0` on a component, for maps with punctures in one chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4): the
conditions `∫_C u*ω ≥ 0` on every domain component and `∫_C u*ω > 0` on the unstable ones (the
fields `area_nonneg` and `stable` of `StableMap`).

For a map `ŵ` on the component `C` through `x`:

* **`p1na_area_nonneg_on`**: if `ω(dŵ v, dŵ (j v)) ≥ 0` at every point of `C`, then
  `∫_C ŵ*ω ≥ 0` (the statement `p1sm_area_nonneg` with the condition on `C` only);
* **`p1na_area_pos`**: if moreover `ŵ` is `C¹` on `C` and `ω(dŵ v, dŵ (j v)) > 0` for all
  `v ≠ 0` at one point of `C`, then `∫_C ŵ*ω > 0`.  The chart densities of `ρ_i 1_C ŵ*ω` are
  continuous, integrable and `≥ 0`, and one of them is positive at a point.

With the comparison `p1na_area_eq_of_chart` (whose hypotheses are collected in `P1NACmp`) the
same holds for a map `w` which agrees with such a `ŵ` on `C` off a closed set `K`, is `C¹` near
`K` off finitely many punctures, and lies with `ŵ` in a ball of one chart of `Q` near `K`:

* **`P1NACmp.area_eq`**: `∫_C w*ω = ∫_C ŵ*ω`;
* **`P1NACmp.area_nonneg`**, **`P1NACmp.area_pos`**.

For `Q = S²` (`omS2`, `jStd`) and `ŵ` holomorphic on `C` the pointwise conditions hold
(`p1na_omS2_holo`):

* **`p1na_area_nonneg_of_holo_on`**, **`p1na_area_pos_of_holo`**: a map which is holomorphic on
  `C` has area `≥ 0` there, and area `> 0` if it is `C¹` on `C` and its differential is injective
  at one point of `C`;
* **`P1NACmp.area_pos_of_holo`**: the same for `w` compared with a holomorphic `ŵ`.

`P1NACmp` holds with `ŵ = w` and `P = ∅` for every `w` of class `C¹` on `C` and every closed
`K` inside an open `U ⊆ C` mapped into the ball (`p1naCmp_self`); the hypotheses of
`p1na_area_pos_of_holo` hold for `id : S² → S²` (`p1na_sphere3_id_area_pos`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

variable {m : ℕ} (X : NodalSurface m)

/-! ## 1. The chart density of `ρ 1_C u*ω` -/

lemma p1na_sign_mul_pos {c x : ℝ} (h : 0 < c * x) : 0 < (SignType.sign c : ℝ) * x := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · rw [sign_neg hc]
    have : x < 0 := by nlinarith
    simp only [SignType.coe_neg, SignType.coe_one]
    linarith
  · rw [hc, zero_mul] at h; exact absurd h (lt_irrefl _)
  · rw [sign_pos hc]
    have : 0 < x := by nlinarith
    simp only [SignType.coe_one, one_mul]
    exact this

/-- The tangent coordinate changes of the chart at `i` are inverse to each other. -/
lemma p1na_areaT_inv {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) (w : E2) :
    X.areaT i y (tangentCoordChange 𝓘(ℝ, E2) (X.areaPt i y) i (X.areaPt i y) w) = w ∧
      tangentCoordChange 𝓘(ℝ, E2) (X.areaPt i y) i (X.areaPt i y) (X.areaT i y w) = w := by
  set z := X.areaPt i y with hzdef
  have hz : z ∈ (extChartAt 𝓘(ℝ, E2) i).source := NodalSurface.areaPt_mem hy
  constructor
  · change tangentCoordChange 𝓘(ℝ, E2) i z z (tangentCoordChange 𝓘(ℝ, E2) z i z w) = w
    rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := z) (x := i) (y := z) (z := z)
      ⟨⟨mem_extChartAt_source z, hz⟩, mem_extChartAt_source z⟩,
      tangentCoordChange_self (mem_extChartAt_source z)]
  · change tangentCoordChange 𝓘(ℝ, E2) z i z (tangentCoordChange 𝓘(ℝ, E2) i z z w) = w
    rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := i) (x := z) (y := i) (z := z)
      ⟨⟨hz, mem_extChartAt_source z⟩, hz⟩, tangentCoordChange_self hz]

/-- `j a = κ₀ a + κ₁ b` for the frame `a = T e₀`, `b = T e₁` of the chart at `i`, with
`κ = areaJ e₀`. -/
lemma p1na_J_frame {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    X.j.J (X.areaPt i y) (X.areaT i y (areaE 0)) =
      X.areaJ i y (areaE 0) 0 • X.areaT i y (areaE 0) +
        X.areaJ i y (areaE 0) 1 • X.areaT i y (areaE 1) := by
  have h := (p1na_areaT_inv X hy (X.j.J (X.areaPt i y) (X.areaT i y (areaE 0)))).1
  have hd := area_decomp (X.areaJ i y (areaE 0))
  have hJ : X.areaJ i y (areaE 0) = tangentCoordChange 𝓘(ℝ, E2) (X.areaPt i y) i (X.areaPt i y)
      (X.j.J (X.areaPt i y) (X.areaT i y (areaE 0))) := rfl
  rw [← hJ] at h
  rw [← h]
  conv_lhs => rw [hd]
  rw [map_add, map_smul, map_smul]

lemma p1na_areaT_ne {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    X.areaT i y (areaE 0) ≠ 0 := fun h => by
  have h2 := (p1na_areaT_inv X hy (areaE 0)).2
  rw [h, map_zero] at h2
  have h3 := congrArg (fun w : E2 => w 0) h2
  simp [areaE] at h3

/-- The chart density of `ρ 1_C u*ω` at a point of `C`. -/
lemma p1na_dens_eq (om : SymplecticForm E Q) (u : X.S → Q) {C : Set X.S} (i : X.S)
    (ρ : X.S → ℝ) {y : E2} (hz : X.areaPt i y ∈ C) :
    X.areaDens i (fun z => ρ z • C.indicator (p1naPull X om u) z) y =
      ρ (X.areaPt i y) * (X.areaSgn i y * om.form (u (X.areaPt i y))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.areaPt i y) (X.areaT i y (areaE 0)))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.areaPt i y) (X.areaT i y (areaE 1)))) := by
  classical
  simp only [NodalSurface.areaDens, indicator_of_mem hz, p1naPull, _root_.smul_apply,
    smul_eq_mul]
  rw [mul_left_comm]
  rfl

lemma p1na_dens_eq_zero (om : SymplecticForm E Q) (u : X.S → Q) {C : Set X.S} (i : X.S)
    (ρ : X.S → ℝ) {y : E2} (hz : X.areaPt i y ∉ C) :
    X.areaDens i (fun z => ρ z • C.indicator (p1naPull X om u) z) y = 0 := by
  classical
  simp [NodalSurface.areaDens, indicator_of_notMem hz]

/-- `ω(du a, du (j a)) = κ₁ ω(du a, du b)` in the frame of the chart at `i`. -/
lemma p1na_form_frame (om : SymplecticForm E Q) (u : X.S → Q) {i : X.S} {y : E2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    om.form (u (X.areaPt i y))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.areaPt i y) (X.areaT i y (areaE 0)))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.areaPt i y)
          (X.j.J (X.areaPt i y) (X.areaT i y (areaE 0)))) =
      X.areaJ i y (areaE 0) 1 * om.form (u (X.areaPt i y))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.areaPt i y) (X.areaT i y (areaE 0)))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.areaPt i y) (X.areaT i y (areaE 1))) := by
  set D : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.areaPt i y) with hD
  change om.form (u (X.areaPt i y)) (D (X.areaT i y (areaE 0)))
      (D (X.j.J (X.areaPt i y) (X.areaT i y (areaE 0)))) =
    X.areaJ i y (areaE 0) 1 * om.form (u (X.areaPt i y)) (D (X.areaT i y (areaE 0)))
      (D (X.areaT i y (areaE 1)))
  rw [p1na_J_frame X hy, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  have haa := om.antisymm (u (X.areaPt i y)) (D (X.areaT i y (areaE 0)))
    (D (X.areaT i y (areaE 0)))
  have haa' : om.form (u (X.areaPt i y)) (D (X.areaT i y (areaE 0)))
      (D (X.areaT i y (areaE 0))) = 0 := by linarith
  rw [haa', smul_zero, zero_add, smul_eq_mul]

/-- **The chart density is `≥ 0`** where `ω(du v, du (j v)) ≥ 0` on `C` and `ρ ≥ 0`. -/
lemma p1na_dens_nonneg (om : SymplecticForm E Q) (u : X.S → Q) {C : Set X.S}
    (h : ∀ y ∈ C, ∀ v, 0 ≤ om.form (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y (X.j.J y v))) (i : X.S) {ρ : X.S → ℝ} (hρ : ∀ z, 0 ≤ ρ z)
    {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    0 ≤ X.areaDens i (fun z => ρ z • C.indicator (p1naPull X om u) z) y := by
  by_cases hz : X.areaPt i y ∈ C
  · rw [p1na_dens_eq X om u i ρ hz]
    refine mul_nonneg (hρ _) (p1sm_sign_mul_nonneg ?_)
    rw [← p1na_form_frame X om u hy]
    exact h _ hz _
  · rw [p1na_dens_eq_zero X om u i ρ hz]

/-- **The chart density is `> 0`** at a point of `C` with `ρ > 0` and `ω(du v, du (j v)) > 0`
for `v ≠ 0`. -/
lemma p1na_dens_pos (om : SymplecticForm E Q) (u : X.S → Q) {C : Set X.S} (i : X.S)
    {ρ : X.S → ℝ} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hz : X.areaPt i y ∈ C) (hρ : 0 < ρ (X.areaPt i y))
    (h : ∀ v, v ≠ 0 → 0 < om.form (u (X.areaPt i y))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.areaPt i y) v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.areaPt i y) (X.j.J (X.areaPt i y) v))) :
    0 < X.areaDens i (fun z => ρ z • C.indicator (p1naPull X om u) z) y := by
  rw [p1na_dens_eq X om u i ρ hz]
  refine mul_pos hρ (p1na_sign_mul_pos ?_)
  rw [← p1na_form_frame X om u hy]
  exact h _ (p1na_areaT_ne X hy)

/-! ## 2. Area `≥ 0` and area `> 0` -/

/-- **Area `≥ 0` from pointwise tameness on the component**: if `ω(du v, du (j v)) ≥ 0` at every
point of the component `C` through `x`, then `∫_C u*ω ≥ 0`. -/
theorem p1na_area_nonneg_on (om : SymplecticForm E Q) (u : X.S → Q) (x : X.S)
    (h : ∀ y ∈ connectedComponent x, ∀ v, 0 ≤ om.form (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y (X.j.J y v))) : 0 ≤ X.area om u x := by
  obtain ⟨ρ, s, -, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  rw [p1na_area_eq, hsum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [NodalSurface.chartIntegral_eq_areaDens]
  exact setIntegral_nonneg (isOpen_extChartAt_target i).measurableSet fun y hy =>
    p1na_dens_nonneg X om u h i (ρ.nonneg i) hy

/-- **Area `> 0`**: if `u` is `C¹` on the component `C` through `x`, `ω(du v, du (j v)) ≥ 0` at
every point of `C`, and `ω(du v, du (j v)) > 0` for all `v ≠ 0` at one point of `C`, then
`∫_C u*ω > 0`. -/
theorem p1na_area_pos (om : SymplecticForm E Q) (u : X.S → Q) (x : X.S)
    (hu : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y)
    (h : ∀ y ∈ connectedComponent x, ∀ v, 0 ≤ om.form (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y (X.j.J y v)))
    (hpos : ∃ z ∈ connectedComponent x, ∀ v, v ≠ 0 →
      0 < om.form (u z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z (X.j.J z v))) : 0 < X.area om u x := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hCc : IsClosed C := isClosed_connectedComponent
  obtain ⟨ρ, s, hsupp, hone, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  obtain ⟨z₀, hz₀C, hz₀⟩ := hpos
  rw [p1na_area_eq, hsum]
  have hnn : ∀ i ∈ s, 0 ≤ X.chartIntegral i fun y => ρ i y • C.indicator (p1naPull X om u) y := by
    intro i _
    rw [NodalSurface.chartIntegral_eq_areaDens]
    exact setIntegral_nonneg (isOpen_extChartAt_target i).measurableSet fun y hy =>
      p1na_dens_nonneg X om u h i (ρ.nonneg i) hy
  obtain ⟨i, his, hρi⟩ : ∃ i ∈ s, 0 < ρ i z₀ := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos hcon
    rw [hone z₀] at this
    linarith
  refine Finset.sum_pos' hnn ⟨i, his, ?_⟩
  have hUo := isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) (M := X.S) i
  have hz₀s : z₀ ∈ (extChartAt 𝓘(ℝ, E2) i).source :=
    hsupp i (subset_tsupport _ (mem_support.2 hρi.ne'))
  set y₀ := extChartAt 𝓘(ℝ, E2) i z₀ with hy₀
  have hy₀t : y₀ ∈ (extChartAt 𝓘(ℝ, E2) i).target := (extChartAt 𝓘(ℝ, E2) i).map_source hz₀s
  have hpt : X.areaPt i y₀ = z₀ := NodalSurface.areaPt_extChartAt hz₀s
  set d := X.areaDens i fun z => ρ i z • C.indicator (p1naPull X om u) z with hd
  have hdc : ContinuousOn d (extChartAt 𝓘(ℝ, E2) i).target :=
    p1na_continuousOn_dens X om hCo hCc hu i (ρ i).contMDiff.continuous
  have hdi : IntegrableOn d (extChartAt 𝓘(ℝ, E2) i).target :=
    p1na_integrableOn_dens X om hCo hCc hu i (ρ i).contMDiff.continuous (hsupp i)
  have hd0 : 0 < d y₀ :=
    p1na_dens_pos X om u i hy₀t (by rw [hpt]; exact hz₀C) (by rw [hpt]; exact hρi)
      (by rw [hpt]; exact hz₀)
  rw [NodalSurface.chartIntegral_eq_areaDens]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hdi).2 ?_
  · refine (ae_restrict_iff' hUo.measurableSet).2 (ae_of_all _ fun y hy => ?_)
    exact p1na_dens_nonneg X om u h i (ρ.nonneg i) hy
  · refine MeasureTheory.Measure.measure_pos_of_mem_nhds volume (x := y₀) ?_
    have hca : ContinuousAt d y₀ := hdc.continuousAt (hUo.mem_nhds hy₀t)
    filter_upwards [hca.eventually (lt_mem_nhds hd0), hUo.mem_nhds hy₀t] with y hy hyt
    exact ⟨mem_support.2 (ne_of_gt hy), hyt⟩

/-! ## 3. Maps compared with a `C¹` map through one chart near the punctures -/

/-- **The comparison data** of `p1na_area_eq_of_chart` on the component through `x`: `w` and `ŵ`
agree on the component off the closed set `K`; on the open `U ⊇ K` both lie in
`φ_q⁻¹(B(c, R))`; `ŵ` is `C¹` on the component; `w` is continuous on `U`, `C¹` on `U` off the
finite set `P ⊂ U`, and `φ_q ∘ w` decays at the points of `P`. -/
structure P1NACmp (q : Q) (c : E) (R : ℝ) (x : X.S) (K U : Set X.S) (P : Finset X.S)
    (w w' : X.S → Q) : Prop where
  ball_subset : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target
  isClosed : IsClosed K
  isOpen : IsOpen U
  subset : K ⊆ U
  punct_mem : ∀ p ∈ P, p ∈ U
  continuousOn : ContinuousOn w U
  contMDiffAt : ∀ y ∈ U, y ∉ P → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w y
  decay : ∀ p ∈ P, AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E) q (w z)) ∘ X.areaPt p)
    (extChartAt 𝓘(ℝ, E2) p p)
  mem_source : ∀ y ∈ U, w y ∈ (extChartAt 𝓘(ℝ, E) q).source
  mem_ball : ∀ y ∈ U, extChartAt 𝓘(ℝ, E) q (w y) ∈ ball c R
  contMDiffAt' : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w' y
  mem_source' : ∀ y ∈ U, w' y ∈ (extChartAt 𝓘(ℝ, E) q).source
  mem_ball' : ∀ y ∈ U, extChartAt 𝓘(ℝ, E) q (w' y) ∈ ball c R
  eq_off : ∀ y ∈ connectedComponent x, y ∉ K → w y = w' y

variable {X}
variable {q : Q} {c : E} {R : ℝ} {x : X.S} {K U : Set X.S} {P : Finset X.S} {w w' : X.S → Q}

/-- **The comparison**: `∫_C w*ω = ∫_C ŵ*ω`, for every symplectic form `ω` on `Q`. -/
theorem P1NACmp.area_eq (h : P1NACmp X q c R x K U P w w') (om : SymplecticForm E Q) :
    X.area om w x = X.area om w' x :=
  p1na_area_eq_of_chart X om q h.ball_subset x h.isClosed h.isOpen h.subset h.punct_mem
    h.continuousOn h.contMDiffAt h.decay h.mem_source h.mem_ball h.contMDiffAt' h.mem_source'
    h.mem_ball' h.eq_off

/-- **Area `≥ 0`** for `w` compared with `ŵ`, if `ω(dŵ v, dŵ (j v)) ≥ 0` on the component. -/
theorem P1NACmp.area_nonneg (h : P1NACmp X q c R x K U P w w') (om : SymplecticForm E Q)
    (hnn : ∀ y ∈ connectedComponent x, ∀ v,
      0 ≤ om.form (w' y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w' y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w' y (X.j.J y v))) : 0 ≤ X.area om w x := by
  rw [h.area_eq om]
  exact p1na_area_nonneg_on X om w' x hnn

/-- **Area `> 0`** for `w` compared with `ŵ`, if `ω(dŵ v, dŵ (j v)) ≥ 0` on the component and
`> 0` for `v ≠ 0` at one of its points. -/
theorem P1NACmp.area_pos (h : P1NACmp X q c R x K U P w w') (om : SymplecticForm E Q)
    (hnn : ∀ y ∈ connectedComponent x, ∀ v,
      0 ≤ om.form (w' y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w' y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w' y (X.j.J y v)))
    (hpos : ∃ z ∈ connectedComponent x, ∀ v, v ≠ 0 →
      0 < om.form (w' z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w' z v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w' z (X.j.J z v))) : 0 < X.area om w x := by
  rw [h.area_eq om]
  exact p1na_area_pos X om w' x h.contMDiffAt' hnn hpos

variable (X) in
/-- The comparison data hold for `ŵ = w` and `P = ∅`, for every `w` of class `C¹` on the
component and every closed `K` inside an open `U` which `w` maps into `φ_q⁻¹(B(c, R))` (for
instance `K = U = ∅`). -/
theorem p1naCmp_self (q : Q) {c : E} {R : ℝ}
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) (w : X.S → Q) (x : X.S)
    (hw1 : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w y)
    {K U : Set X.S} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUC : U ⊆ connectedComponent x)
    (hws : ∀ y ∈ U, w y ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hwb : ∀ y ∈ U, extChartAt 𝓘(ℝ, E) q (w y) ∈ ball c R) :
    P1NACmp X q c R x K U ∅ w w where
  ball_subset := hR
  isClosed := hK
  isOpen := hU
  subset := hKU
  punct_mem := fun p hp => absurd hp (Finset.notMem_empty p)
  continuousOn := fun y hy => (hw1 y (hUC hy)).continuousAt.continuousWithinAt
  contMDiffAt := fun y hy _ => hw1 y (hUC hy)
  decay := fun p hp => absurd hp (Finset.notMem_empty p)
  mem_source := hws
  mem_ball := hwb
  contMDiffAt' := hw1
  mem_source' := hws
  mem_ball' := hwb
  eq_off := fun _ _ _ => rfl

end General

/-! ## 4. The target `S²` and holomorphic comparison maps -/

section Sphere

variable {m : ℕ} (X : NodalSurface m)

/-- For a differential which commutes with the complex structures, `ω(du v, du (j v))` is
`ω(du v, J du v)`: it is `≥ 0`, and `> 0` where `du v ≠ 0`. -/
lemma p1na_omS2_holo {u : X.S → S2} {y : X.S}
    (hh : ∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (X.j.J y v) =
      jStdMap (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y v)) (v : E2) :
    0 ≤ omS2.form (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (X.j.J y v)) ∧
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y v ≠ 0 →
        0 < omS2.form (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y v)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (X.j.J y v))) := by
  rw [hh v]
  exact ⟨p1sm_omS2_tame _ _, fun hne => p1sa_omS2_pos _ hne⟩

/-- **A map into `S²` which is holomorphic on the component through `x` has area `≥ 0`
there.** -/
theorem p1na_area_nonneg_of_holo_on (u : X.S → S2) (x : X.S)
    (hh : ∀ y ∈ connectedComponent x, ∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (X.j.J y v) =
      jStdMap (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y v)) : 0 ≤ X.area omS2 u x :=
  p1na_area_nonneg_on X omS2 u x fun y hy v => (p1na_omS2_holo X (hh y hy) v).1

/-- **A map into `S²` which is `C¹` and holomorphic on the component through `x`, with
injective differential at one point of the component, has area `> 0` there.** -/
theorem p1na_area_pos_of_holo (u : X.S → S2) (x : X.S)
    (hu : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u y)
    (hh : ∀ y ∈ connectedComponent x, ∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (X.j.J y v) =
      jStdMap (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y v))
    (hinj : ∃ z ∈ connectedComponent x, ∀ v, v ≠ 0 → mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u z v ≠ 0) :
    0 < X.area omS2 u x := by
  obtain ⟨z, hz, hzi⟩ := hinj
  exact p1na_area_pos X omS2 u x hu (fun y hy v => (p1na_omS2_holo X (hh y hy) v).1)
    ⟨z, hz, fun v hv => (p1na_omS2_holo X (hh z hz) v).2 (hzi v hv)⟩

variable {X}
variable {q : S2} {c : E2} {R : ℝ} {x : X.S} {K U : Set X.S} {P : Finset X.S} {w w' : X.S → S2}

/-- **Area `≥ 0`** for `w` compared with a map `ŵ` into `S²` which is holomorphic on the
component. -/
theorem P1NACmp.area_nonneg_of_holo (h : P1NACmp X q c R x K U P w w')
    (hh : ∀ y ∈ connectedComponent x, ∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' y (X.j.J y v) =
      jStdMap (w' y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' y v)) : 0 ≤ X.area omS2 w x := by
  rw [h.area_eq omS2]
  exact p1na_area_nonneg_of_holo_on X w' x hh

/-- **Area `> 0`** for `w` compared with a map `ŵ` into `S²` which is holomorphic on the
component, with injective differential at one of its points. -/
theorem P1NACmp.area_pos_of_holo (h : P1NACmp X q c R x K U P w w')
    (hh : ∀ y ∈ connectedComponent x, ∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' y (X.j.J y v) =
      jStdMap (w' y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' y v))
    (hinj : ∃ z ∈ connectedComponent x, ∀ v, v ≠ 0 → mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' z v ≠ 0) :
    0 < X.area omS2 w x := by
  rw [h.area_eq omS2]
  exact p1na_area_pos_of_holo X w' x h.contMDiffAt' hh hinj

/-- **The Möbius centre `id : S² → S²` has area `> 0`**: the hypotheses of
`p1na_area_pos_of_holo` hold for it. -/
theorem p1na_sphere3_id_area_pos (x : S2) : 0 < sphere3.area omS2 (id : S2 → S2) x := by
  have hid : ∀ y : S2,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y = ContinuousLinearMap.id ℝ E2 :=
    fun y => mfderiv_id
  refine p1na_area_pos_of_holo sphere3 (id : S2 → S2) x (fun (y : S2) _ => contMDiffAt_id)
    (fun (y : S2) _ v => ?_) ⟨x, mem_connectedComponent, fun v hv => ?_⟩
  · change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y (jStdMap y v) =
      jStdMap y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y v)
    rw [hid y]; rfl
  · change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) x v ≠ 0
    rw [hid x]; exact hv

end Sphere

end GWMemoir

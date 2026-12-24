import GWMemoir.General.ComplexTransport
import GWMemoir.General.HolomorphicNormalForm

/-!
# The energy of a `J`-holomorphic map

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1–1.3 and Remark 4.10 (p. 104).  `(Q, ω)` is a symplectic manifold and `J` an almost
complex structure; maps are defined on open subsets of `ℂ`, `z = s + it`.

* `du E u z`: the differential of `u` at `z`; `IsJHol J u O`: `u` is smooth on `O` and
  `∂_t u = J(u) ∂_s u` there; `IsJHol.du_mul_I`: `du(z) ∘ i = J(u(z)) ∘ du(z)`.
* `IsTame ω J`: `ω(v, Jv) > 0` for `v ≠ 0`; compatible structures are tame.
* `sqNorm ω J q v = ω(v, Jv)`; `energyDensity`: `½ (|∂_s u|² + |∂_t u|²)`; `energy`: its integral.
* **`IsJHol.energyDensity_eq_pull`**: for a `J`-holomorphic map the density is
  `u^*ω(∂_s, ∂_t)`, and it is equal to `|∂_s u|²` and `|∂_t u|²`;
  **`IsJHol.energy_eq_area`**: the energy is the area.
* Charts: `chartJ J q`, `chartSq ω J q`: the structure `J` and the square of the norm in the chart
  at `q`; `chartRead q u`: the map in the chart; **`IsJHol.isLocalCurve`**: it is a local curve in
  the sense of `HolomorphicNormalForm`; `sqNorm_eq_chartSq`; `isJHol_of_isLocalCurve`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. `J`-holomorphic maps and the energy identity -/

variable (E) in
/-- The differential of `u : ℂ → Q` at `z`, in the tangent coordinates at `u(z)`. -/
def du (u : ℂ → Q) (z : ℂ) : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z

/-- `u` is smooth on `O` and `∂_t u = J(u) ∂_s u`. -/
structure IsJHol (J : AlmostComplexStructure E Q) (u : ℂ → Q) (O : Set ℂ) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u O
  holo : ∀ z ∈ O, du E u z Complex.I = J.J (u z) (du E u z 1)

/-- `J` is tamed by `ω`: `ω(v, Jv) > 0` for `v ≠ 0`. -/
def IsTame (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) : Prop :=
  ∀ x v, v ≠ 0 → 0 < om.form x v (J.J x v)

theorem _root_.GWMemoir.IsCompatible.isTame {om : SymplecticForm E Q}
    {J : AlmostComplexStructure E Q} (h : IsCompatible om J) : IsTame om J := h.2

/-- `|v|² = ω(v, Jv)`. -/
def sqNorm (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (q : Q) (v : E) : ℝ :=
  om.form q v (J.J q v)

/-- The energy density `½ (|∂_s u|² + |∂_t u|²)`. -/
def energyDensity (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (u : ℂ → Q)
    (z : ℂ) : ℝ :=
  (1 / 2) * (sqNorm om J (u z) (du E u z 1) + sqNorm om J (u z) (du E u z Complex.I))

/-- The energy `∫_A ½ |du|²`. -/
def energy (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (u : ℂ → Q) (A : Set ℂ) :
    ℝ≥0∞ :=
  ∫⁻ z in A, ENNReal.ofReal (energyDensity om J u z)

/-- The coefficient `u^*ω(∂_s, ∂_t)`. -/
def pullArea (om : SymplecticForm E Q) (u : ℂ → Q) (z : ℂ) : ℝ :=
  om.form (u z) (du E u z 1) (du E u z Complex.I)

variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

lemma AlmostComplexStructure.sq_apply (J : AlmostComplexStructure E Q) (q : Q) (v : E) :
    J.J q (J.J q v) = -v := congrArg (fun A : E →L[ℝ] E => A v) (J.sq q)

lemma sqNorm_zero (q : Q) : sqNorm om J q 0 = 0 := by simp [sqNorm]

lemma sqNorm_smul (q : Q) (c : ℝ) (v : E) : sqNorm om J q (c • v) = c ^ 2 * sqNorm om J q v := by
  simp [sqNorm, pow_two, mul_assoc]

lemma IsTame.sqNorm_nonneg (h : IsTame om J) (q : Q) (v : E) : 0 ≤ sqNorm om J q v := by
  by_cases hv : v = 0
  · rw [hv, sqNorm_zero]
  · exact (h q v hv).le

lemma IsTame.sqNorm_eq_zero (h : IsTame om J) {q : Q} {v : E} (h0 : sqNorm om J q v = 0) :
    v = 0 := by
  by_contra hv
  exact (h q v hv).ne' h0

/-- `|Jv| = |v|`. -/
lemma sqNorm_J (q : Q) (v : E) : sqNorm om J q (J.J q v) = sqNorm om J q v := by
  simp only [sqNorm]
  rw [AlmostComplexStructure.sq_apply, map_neg, om.antisymm, neg_neg]

namespace IsJHol

variable {u : ℂ → Q} {O : Set ℂ}

lemma mono (h : IsJHol J u O) {O' : Set ℂ} (hO : O' ⊆ O) : IsJHol J u O' :=
  ⟨h.smooth.mono hO, fun z hz => h.holo z (hO hz)⟩

lemma congr (h : IsJHol J u O) (hO : IsOpen O) {v : ℂ → Q} (hv : EqOn v u O) : IsJHol J v O := by
  refine ⟨h.smooth.congr hv, fun z hz => ?_⟩
  have h1 : v =ᶠ[𝓝 z] u := by filter_upwards [hO.mem_nhds hz] with w hw using hv hw
  have h2 : du E v z = du E u z := h1.mfderiv_eq
  rw [h2, hv hz]; exact h.holo z hz

lemma mdiff (h : IsJHol J u O) (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z :=
  (h.smooth.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)

/-- `du(z)` intertwines the multiplication by `i` and `J(u(z))`. -/
lemma du_mul_I (h : IsJHol J u O) {z : ℂ} (hz : z ∈ O) (w : ℂ) :
    du E u z (Complex.I * w) = J.J (u z) (du E u z w) := by
  have h1 : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  have h2 : Complex.I * w = (-w.im) • (1 : ℂ) + w.re • Complex.I := by
    apply Complex.ext <;> simp
  rw [h2]
  conv_rhs => rw [h1]
  simp only [map_add, map_smul, h.holo z hz, AlmostComplexStructure.sq_apply]
  module

/-- `|∂_s u|² = |∂_t u|²`, and both are the energy density. -/
lemma sqNorm_one (h : IsJHol J u O) {z : ℂ} (hz : z ∈ O) :
    sqNorm om J (u z) (du E u z 1) = energyDensity om J u z := by
  rw [energyDensity, h.holo z hz, sqNorm_J]; ring

lemma sqNorm_I (h : IsJHol J u O) {z : ℂ} (hz : z ∈ O) :
    sqNorm om J (u z) (du E u z Complex.I) = energyDensity om J u z := by
  rw [energyDensity, h.holo z hz, sqNorm_J]; ring

/-- **The energy identity, pointwise**: `½ |du|² = u^*ω(∂_s, ∂_t)`. -/
theorem energyDensity_eq_pull (h : IsJHol J u O) {z : ℂ} (hz : z ∈ O) :
    energyDensity om J u z = pullArea om u z := by
  rw [← h.sqNorm_one hz, pullArea, h.holo z hz, sqNorm]

/-- `|du(w)|² = |w|² e(u)`. -/
lemma sqNorm_du (h : IsJHol J u O) {z : ℂ} (hz : z ∈ O) (w : ℂ) :
    sqNorm om J (u z) (du E u z w) = ‖w‖ ^ 2 * energyDensity om J u z := by
  have h1 : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  have h2 : du E u z w = w.re • du E u z 1 + w.im • J.J (u z) (du E u z 1) := by
    conv_lhs => rw [h1]
    simp only [map_add, map_smul, h.holo z hz]
  rw [← h.sqNorm_one hz, h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sqNorm, map_add, map_smul, add_apply, smul_apply, AlmostComplexStructure.sq_apply,
    smul_eq_mul, map_neg]
  have h3 : ∀ v : E, om.form (u z) v v = 0 := fun v => by
    have := om.antisymm (u z) v v; linarith
  rw [h3, h3, om.antisymm (u z) (J.J (u z) (du E u z 1))]
  ring

end IsJHol

lemma IsTame.energyDensity_nonneg (h : IsTame om J) (u : ℂ → Q) (z : ℂ) :
    0 ≤ energyDensity om J u z :=
  mul_nonneg (by norm_num) (add_nonneg (h.sqNorm_nonneg _ _) (h.sqNorm_nonneg _ _))

lemma energy_mono (u : ℂ → Q) {A B : Set ℂ} (h : A ⊆ B) : energy om J u A ≤ energy om J u B :=
  lintegral_mono_set h

lemma energy_congr {u v : ℂ → Q} {A : Set ℂ} (hA : IsOpen A) (h : EqOn u v A) :
    energy om J u A = energy om J v A := by
  refine setLIntegral_congr_fun hA.measurableSet fun z hz => ?_
  have h1 : u =ᶠ[𝓝 z] v := by filter_upwards [hA.mem_nhds hz] with w hw using h hw
  have h2 : du E u z = du E v z := h1.mfderiv_eq
  simp only [energyDensity, h2, h hz]

/-- **The energy identity**: `∫_A ½ |du|² = ∫_A u^*ω`. -/
theorem IsJHol.energy_eq_area {u : ℂ → Q} {O A : Set ℂ} (h : IsJHol J u O) (ht : IsTame om J)
    (hA : MeasurableSet A) (hAO : A ⊆ O) (hi : IntegrableOn (pullArea om u) A) :
    energy om J u A = ENNReal.ofReal (∫ z in A, pullArea om u z) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi]
  · exact setLIntegral_congr_fun hA fun z hz => by
      simp only [h.energyDensity_eq_pull (hAO hz)]
  · refine (ae_restrict_iff' hA).2 (Eventually.of_forall fun z hz => ?_)
    rw [← h.energyDensity_eq_pull (J := J) (hAO hz)]
    exact ht.energyDensity_nonneg u z

/-! ## 2. Charts of the target -/

lemma chartAt_mem (q : Q) : chartAt E q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q :=
  IsManifold.chart_mem_maximalAtlas q

/-- `J` in the chart at `q`. -/
def chartJ (J : AlmostComplexStructure E Q) (q : Q) : E → E →L[ℝ] E := readJ J (chartAt E q)

/-- The square of the norm in the chart at `q`. -/
def chartSq (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (q : Q) (y a : E) : ℝ :=
  inChart om.form q y a (chartJ J q y a)

/-- The map `u` read in the chart at `q`. -/
def chartRead (q : Q) (u : ℂ → Q) (z : ℂ) : E := chartAt E q (u z)

lemma contDiffOn_chartJ (J : AlmostComplexStructure E Q) (q : Q) :
    ContDiffOn ℝ ∞ (chartJ J q) (chartAt E q).target := fun _ hy =>
  (contDiffAt_readJ J (chartAt_mem q) hy).contDiffWithinAt

lemma dchartSymm_dchart_symm (q : Q) {y : E} (hy : y ∈ (chartAt E q).target) (w : E) :
    dchartSymm (chartAt E q) y (dchart (chartAt E q) ((chartAt E q).symm y) w) = w := by
  have h := dchartSymm_dchart (chartAt_mem q) ((chartAt E q).map_target hy) w
  rwa [(chartAt E q).right_inv hy] at h

lemma chartJ_sq (J : AlmostComplexStructure E Q) (q : Q) {y : E} (hy : y ∈ (chartAt E q).target)
    (v : E) : chartJ J q y (chartJ J q y v) = -v := by
  set e := chartAt E q
  have h1 : ∀ w, dchartSymm e y (dchart e (e.symm y) w) = w := dchartSymm_dchart_symm q hy
  change dchart e _ (J.J _ (dchartSymm e y (dchart e _ (J.J _ (dchartSymm e y v))))) = -v
  rw [h1, AlmostComplexStructure.sq_apply, map_neg, dchart_dchartSymm (chartAt_mem q) hy]

/-- The coordinate change of the tangent bundle is the derivative of the inverse chart. -/
lemma tangentCoordChange_eq_dchartSymm (q : Q) {y : E} (hy : y ∈ (chartAt E q).target) (v : E) :
    tangentCoordChange 𝓘(ℝ, E) q ((chartAt E q).symm y) ((chartAt E q).symm y) v =
      dchartSymm (chartAt E q) y v := by
  set e := chartAt E q
  set x := e.symm y with hx
  have hxs : x ∈ e.source := e.map_target hy
  have h1 : dchart e x (dchartSymm e y v) = v := dchart_dchartSymm (chartAt_mem q) hy v
  have h2 : dchart e x = tangentCoordChange 𝓘(ℝ, E) x q x := by
    have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q) x : E →L[ℝ] E) =
        tangentCoordChange 𝓘(ℝ, E) x q x := by
      rw [tangentCoordChange_def, mfderiv]
      have h4 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q) x :=
        mdifferentiableAt_extChartAt (by simpa using hxs)
      exact if_pos h4
    rw [← h3, dchart]
    congr 1
  rw [h2] at h1
  conv_lhs => rw [← h1]
  rw [tangentCoordChange_comp ⟨⟨by simp, by simpa using hxs⟩, by simp⟩,
    tangentCoordChange_self (by simp)]

lemma inChart_eq_dchartSymm (om : SymplecticForm E Q) (q : Q) {y : E}
    (hy : y ∈ (chartAt E q).target) (a b : E) :
    inChart om.form q y a b = om.form ((chartAt E q).symm y) (dchartSymm (chartAt E q) y a)
      (dchartSymm (chartAt E q) y b) := by
  rw [← tangentCoordChange_eq_dchartSymm q hy, ← tangentCoordChange_eq_dchartSymm q hy]
  simp [inChart]

lemma contDiffOn_inChart (om : SymplecticForm E Q) (q : Q) :
    ContDiffOn ℝ ∞ (inChart om.form q) (chartAt E q).target := by
  simpa using om.smooth q

/-- The square of the norm in the chart. -/
lemma sqNorm_eq_chartSq (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (q : Q) {x : Q}
    (hx : x ∈ (chartAt E q).source) (v : E) :
    sqNorm om J x v = chartSq om J q (chartAt E q x) (dchart (chartAt E q) x v) := by
  set e := chartAt E q
  have h1 : dchartSymm e (e x) (dchart e x v) = v := dchartSymm_dchart (chartAt_mem q) hx v
  have h2 : dchartSymm e (e x) (chartJ J q (e x) (dchart e x v)) = J.J x v := by
    change dchartSymm e (e x) (dchart e (e.symm (e x)) (J.J (e.symm (e x))
      (dchartSymm e (e x) (dchart e x v)))) = _
    rw [h1, e.left_inv hx, dchartSymm_dchart (chartAt_mem q) hx]
  rw [chartSq, inChart_eq_dchartSymm om q (e.map_source hx), h2, h1, e.left_inv hx, sqNorm]

/-- `ω` in the chart. -/
lemma form_eq_inChart (om : SymplecticForm E Q) (q : Q) {x : Q}
    (hx : x ∈ (chartAt E q).source) (v w : E) :
    om.form x v w = inChart om.form q (chartAt E q x) (dchart (chartAt E q) x v)
      (dchart (chartAt E q) x w) := by
  rw [inChart_eq_dchartSymm om q ((chartAt E q).map_source hx),
    dchartSymm_dchart (chartAt_mem q) hx, dchartSymm_dchart (chartAt_mem q) hx,
    (chartAt E q).left_inv hx]

lemma contDiffOn_chartSq (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (q : Q) :
    ContDiffOn ℝ ∞ (fun p : E × E => chartSq om J q p.1 p.2) ((chartAt E q).target ×ˢ univ) := by
  have hm : MapsTo Prod.fst ((chartAt E q).target ×ˢ (univ : Set E)) (chartAt E q).target :=
    fun p hp => hp.1
  exact (((contDiffOn_inChart om q).comp contDiffOn_fst hm).clm_apply contDiffOn_snd).clm_apply
    (((contDiffOn_chartJ J q).comp contDiffOn_fst hm).clm_apply contDiffOn_snd)

lemma chartSq_smul (q : Q) (y a : E) (c : ℝ) :
    chartSq om J q y (c • a) = c ^ 2 * chartSq om J q y a := by
  simp [chartSq, pow_two, mul_assoc]

lemma IsTame.chartSq_pos (h : IsTame om J) (q : Q) {y : E} (hy : y ∈ (chartAt E q).target)
    {a : E} (ha : a ≠ 0) : 0 < chartSq om J q y a := by
  set e := chartAt E q
  have h1 := sqNorm_eq_chartSq om J q (e.map_target hy) (dchartSymm e y a)
  rw [dchart_dchartSymm (chartAt_mem q) hy, e.right_inv hy] at h1
  rw [← h1]
  refine h _ _ fun h0 => ha ?_
  have h2 := dchart_dchartSymm (chartAt_mem q) hy a
  rw [h0, map_zero] at h2; exact h2.symm

section Read

variable {u : ℂ → Q} {O : Set ℂ} {q : Q}

/-- The derivative of the map read in a chart. -/
lemma fderiv_chartRead {z : ℂ} (hz : u z ∈ (chartAt E q).source)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z) (w : ℂ) :
    fderiv ℝ (chartRead (E := E) q u) z w = dchart (chartAt E q) (u z) (du E u z w) := by
  have h1 := mfderiv_comp z
    ((mdifferentiable_of_mem (chartAt_mem q)).mdifferentiableAt hz) hu
  rw [← mfderiv_eq_fderiv]
  exact congrArg (fun A : ℂ →L[ℝ] E => A w) h1

lemma contDiffOn_chartRead (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u O)
    (hm : MapsTo u O (chartAt E q).source) : ContDiffOn ℝ ∞ (chartRead (E := E) q u) O :=
  ((contMDiffOn_of_mem_maximalAtlas (chartAt_mem q)).comp hu hm).contDiffOn

/-- **A `J`-holomorphic map read in a chart.** -/
theorem IsJHol.isLocalCurve (h : IsJHol J u O) (hO : IsOpen O)
    (hm : MapsTo u O (chartAt E q).source) :
    IsLocalCurve (chartJ J q) O (chartRead (E := E) q u) := by
  refine ⟨contDiffOn_chartRead h.smooth hm, fun z hz => ?_⟩
  rw [fderiv_chartRead (hm hz) (h.mdiff hO hz), fderiv_chartRead (hm hz) (h.mdiff hO hz),
    h.holo z hz]
  set e := chartAt E q
  change _ = dchart e (e.symm (e (u z))) (J.J (e.symm (e (u z)))
    (dchartSymm e (e (u z)) (dchart e (u z) (du E u z 1))))
  rw [dchartSymm_dchart (chartAt_mem q) (hm hz), e.left_inv (hm hz)]

/-- The energy density in a chart. -/
lemma IsJHol.energyDensity_eq_chartSq (h : IsJHol J u O) (hO : IsOpen O) {z : ℂ} (hz : z ∈ O)
    (hm : u z ∈ (chartAt E q).source) :
    energyDensity om J u z =
      chartSq om J q (chartRead (E := E) q u z) (fderiv ℝ (chartRead (E := E) q u) z 1) := by
  rw [← h.sqNorm_one hz, sqNorm_eq_chartSq om J q hm, fderiv_chartRead hm (h.mdiff hO hz)]
  rfl

/-- A map into `E` which is a local curve for `J` read in the chart at `q` gives a
`J`-holomorphic map into `Q`. -/
theorem isJHol_of_isLocalCurve {f : ℂ → E} (hO : IsOpen O)
    (hf : IsLocalCurve (chartJ J q) O f) (hm : MapsTo f O (chartAt E q).target) :
    IsJHol J (fun z => (chartAt E q).symm (f z)) O := by
  set e := chartAt E q
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z => e.symm (f z)) O :=
    (contMDiffOn_symm_of_mem_maximalAtlas (chartAt_mem q)).comp hf.smooth.contMDiffOn hm
  refine ⟨hs, fun z hz => ?_⟩
  have hms : MapsTo (fun z => e.symm (f z)) O e.source := fun w hw => e.map_target (hm hw)
  have hd := (hs.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)
  have he : chartRead (E := E) q (fun z => e.symm (f z)) =ᶠ[𝓝 z] f := by
    filter_upwards [hO.mem_nhds hz] with w hw using e.right_inv (hm hw)
  have h1 := hf.holo z hz
  rw [← he.fderiv_eq, fderiv_chartRead (hms hz) hd, fderiv_chartRead (hms hz) hd] at h1
  have h2 : chartJ J q (f z) (dchart e (e.symm (f z)) (du E (fun z => e.symm (f z)) z 1)) =
      dchart e (e.symm (f z)) (J.J (e.symm (f z)) (du E (fun z => e.symm (f z)) z 1)) := by
    change dchart e _ (J.J _ (dchartSymm e (f z) (dchart e _ _))) = _
    rw [dchartSymm_dchart_symm q (hm hz)]
  rw [h2] at h1
  have h4 := congrArg (dchartSymm e (e (e.symm (f z)))) h1
  rwa [dchartSymm_dchart (chartAt_mem q) (hms hz), dchartSymm_dchart (chartAt_mem q) (hms hz)]
    at h4

end Read

end GWMemoir.General

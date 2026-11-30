import GWMemoir.NodeQBase

/-!
# Smooth maps into a general target `Q` are of the class of Memoir Definition 1.4

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1 and 1.4
(pp. 3–4): the regularity fields `IsHlocNear` and `IsClassNear` of the library's `StableMap` read
a map `u : S → Q` in the chart of `Q` at `u(x)`.  For `Q = E` they are
`GWMemoir.NodeSecSmooth`; here `Q` is any finite-dimensional manifold, and the chart expression is
smooth only near `x`, which the cut-offs see.

* `nodeQ_contDiff_mul`: `χ h` is smooth if `χ` is smooth, `χ = 0` off a closed set `K` and `h` is
  smooth on an open set containing `K`.
* **`nodeQ_isHlocNear`**: a smooth map `u : S → Q` is of class `H^k_loc` near every point of a
  surface whose charts are onto `ℝ²`.
* **`nodeQ_isClassNear_of_chart`**, `nodeQ_isClassNear_inl`, `nodeQ_isClassNear_inr`: a smooth
  map `twoSpheres → Q` is of class `(k, δ)` at both nodal points for `δ < 2π`; the cut-off
  `ρ(e^{2πs₀} w)` sits inside the region where the chart expression is defined.
* **`nodeQ_area_curve`**: the area of `G ∘ f` vanishes for `f : S → ℝ` and `G : ℝ → Q`
  differentiable (`du = dG ∘ df` has rank `≤ 1`, `ω(w, w) = 0`).
* **`memoir_glued_regular_nodeQ`**: the glued maps into `Q` of a small smooth section are of the
  class of the library's `StableMap` over `a = 0` and over `0 < |a| < 1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Products with cut-offs -/

/-- `χ h` is smooth when `χ` is smooth and vanishes off a closed set `K`, and `h` is smooth at
every point of an open set `O ⊇ K`. -/
theorem nodeQ_contDiff_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {χ h : F → ℝ}
    {K O : Set F} (hK : IsClosed K) (hKO : K ⊆ O) (hχ : ContDiff ℝ ∞ χ)
    (hχK : ∀ p ∉ K, χ p = 0) (hh : ∀ p ∈ O, ContDiffAt ℝ ∞ h p) :
    ContDiff ℝ ∞ fun p => χ p * h p := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ O
  · exact hχ.contDiffAt.mul (hh p hp)
  · have hpK : p ∉ K := fun h => hp (hKO h)
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hpK] with y hy
    rw [hχK y hy, zero_mul]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 2. Class `H^k_loc` -/

section Hloc

/-- The chart expression `y ↦ φ_{u(x)}(u(κ⁻¹ y))` of a smooth map is smooth near every point of
the open set where it is defined. -/
lemma nodeQ_contDiffAt_chartExpr {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold 𝓘(ℝ, E2) ∞ M] {u : M → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {x : M}
    (hX : (extChartAt 𝓘(ℝ, E2) x).target = univ) (q : Q) {y : E2}
    (hy : u ((extChartAt 𝓘(ℝ, E2) x).symm y) ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    ContDiffAt ℝ ∞ (fun y => extChartAt 𝓘(ℝ, E) q (u ((extChartAt 𝓘(ℝ, E2) x).symm y))) y := by
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) x).symm y := by
    have := (contMDiffOn_extChartAt_symm (n := ∞) x) y (by rw [hX]; trivial)
    rw [hX] at this
    exact this.contMDiffAt univ_mem
  have hq : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) q)
      (u ((extChartAt 𝓘(ℝ, E2) x).symm y)) :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := 𝓘(ℝ, E))])
  exact contMDiffAt_iff_contDiffAt.1 (hq.comp y ((hu _).comp y hs))

lemma nodeQ_norm_place_le {m : ℕ} (X : NodalSurface m) (x : X.S) (ε : ℝ) (hε : 0 ≤ ε)
    (p : ℝ × ℝ) : ‖X.place x ε p - extChartAt 𝓘(ℝ, E2) x x‖ ≤ ε * (|p.1| + |p.2 - 1 / 2|) := by
  unfold NodalSurface.place
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
  refine mul_le_mul_of_nonneg_left ?_ hε
  refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]

lemma nodeQ_abs_add_lt {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 4) :
    |p.1| + |p.2 - 1 / 2| < 1 := by
  have h1 : |p.1| < 1 / 2 := by
    rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (p.2 - 1 / 2)]
  have h2 : |p.2 - 1 / 2| < 1 / 2 := by
    rw [abs_lt]; constructor <;> nlinarith [sq_nonneg p.1]
  linarith

/-- **A smooth map into `Q` is of class `H^k_loc` near every point** of a noded surface whose
charts are onto `ℝ²`. -/
theorem nodeQ_isHlocNear {m : ℕ} (X : NodalSurface m)
    (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ) {u : X.S → Q}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (k : ℕ) (x : X.S) :
    X.IsHlocNear (E := E) k u x := by
  set φ := extChartAt 𝓘(ℝ, E2) x
  set ψ := extChartAt 𝓘(ℝ, E) (u x)
  set U : Set E2 := (fun y => u (φ.symm y)) ⁻¹' ψ.source
  have hcont : Continuous fun y => u (φ.symm y) := by
    have h := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
    rw [hX] at h
    exact hu.continuous.comp (continuousOn_univ.1 h)
  have hUo : IsOpen U := (isOpen_extChartAt_source (u x)).preimage hcont
  have hx0 : φ x ∈ U := by
    change u (φ.symm (φ x)) ∈ ψ.source
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source (u x)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo _ hx0
  have hball : ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 4 → X.place x r p ∈ U := by
    intro p hp
    refine hrU ?_
    rw [mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (nodeQ_norm_place_le X x r hr.le p) ?_
    have := nodeQ_abs_add_lt hp
    nlinarith
  refine ⟨r, hr, fun p hp => ⟨by rw [hX]; trivial, hball p (by linarith)⟩, fun ℓ => ?_⟩
  have hs : ∀ i : Fin 2, ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single i t := fun i => by
    have : (fun t : ℝ => EuclideanSpace.single i t) = fun t => t • EuclideanSpace.single i 1 := by
      funext t; ext j; simp [PiLp.single_apply]
    rw [this]; exact contDiff_id.smul contDiff_const
  have hpl : ContDiff ℝ ∞ (X.place x r) := by
    unfold NodalSurface.place
    have h01 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (EuclideanSpace.single (0 : Fin 2) p.1 : E2) +
        EuclideanSpace.single (1 : Fin 2) (p.2 - 1 / 2) :=
      ((hs 0).comp contDiff_fst).add ((hs 1).comp (contDiff_snd.sub contDiff_const))
    exact contDiff_const.add (h01.const_smul r)
  set χ₂ : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (3 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2))
  have hχ₂ : ContDiff ℝ ∞ χ₂ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hG : ContDiff ℝ ∞ fun p => χ₂ p * ℓ (ψ (u (φ.symm (X.place x r p)))) := by
    refine nodeQ_contDiff_mul (K := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16})
      (O := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 4})
      (isClosed_le (by fun_prop) continuous_const) (fun p hp => by
        simp only [mem_ofPred_eq] at hp ⊢; linarith) hχ₂ (fun p hp => ?_) (fun p hp => ?_)
    · simp only [mem_ofPred_eq, not_le] at hp
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · exact ℓ.contDiff.contDiffAt.comp p
        ((nodeQ_contDiffAt_chartExpr hu (hX x) (u x) (hball p hp)).comp p hpl.contDiffAt)
  have h := nodeSec_memH_cutoff hG k 0
  convert h using 1
  funext p
  by_cases hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8
  · have h1 : χ₂ p = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [h1, one_mul]
  · push Not at hp
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]

end Hloc

/-! ## 3. The class `(k, δ)` at the nodal points -/

section ClassNear

lemma nodeQ_mul_expPolar (s₀ : ℝ) (p : ℝ × ℝ) :
    ((Real.exp (2 * Real.pi * s₀) : ℝ) : ℂ) * expPolar p = expPolar (p.1 - s₀, p.2) := by
  unfold expPolar
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Class `(k, δ)` at a nodal point, in a holomorphic chart onto `ℂ` with smooth inverse**, for
a smooth map into `Q` and `δ < 2π`. -/
theorem nodeQ_isClassNear_of_chart {φ : OpenPartialHomeomorph twoSpheres.S ℂ}
    {x : twoSpheres.S} (hφ : twoSpheres.IsHolChart φ x) (ht : φ.target = univ)
    (h0 : φ.symm 0 = x) (hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm) {u : twoSpheres.S → Q}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) :
    twoSpheres.IsClassNear (E := E) k δ u x := by
  set ψ := extChartAt 𝓘(ℝ, E) (u x)
  set g : ℂ → E := fun w => ψ (u (φ.symm w))
  set U : Set ℂ := (fun w => u (φ.symm w)) ⁻¹' ψ.source
  have hUo : IsOpen U :=
    (isOpen_extChartAt_source (u x)).preimage (hu.continuous.comp hsm.continuous)
  have h0U : (0 : ℂ) ∈ U := by
    change u (φ.symm 0) ∈ ψ.source
    rw [h0]; exact mem_extChartAt_source (u x)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo _ h0U
  have hg : ∀ w ∈ U, ContDiffAt ℝ ∞ g w := fun w hw => by
    have hq : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (u (φ.symm w)) :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := 𝓘(ℝ, E))])
    exact contMDiffAt_iff_contDiffAt.1 (hq.comp w ((hu _).comp w (hsm w)))
  set s₀ : ℝ := |Real.log (r / 2)| / (2 * Real.pi)
  have hpi := Real.pi_pos
  have hs₀ : 0 ≤ s₀ := by positivity
  have hes : Real.exp (-2 * Real.pi * s₀) ≤ r / 2 := by
    have : -2 * Real.pi * s₀ = -|Real.log (r / 2)| := by
      simp only [s₀]; field_simp
    rw [this]
    calc Real.exp (-|Real.log (r / 2)|) ≤ Real.exp (Real.log (r / 2)) :=
          Real.exp_le_exp.2 (neg_abs_le _)
      _ = r / 2 := Real.exp_log (by positivity)
  set c : ℝ := Real.exp (2 * Real.pi * s₀)
  have hc1 : 1 ≤ c := Real.one_le_exp (by positivity)
  have hcinv : c⁻¹ = Real.exp (-2 * Real.pi * s₀) := by
    simp only [c]; rw [← Real.exp_neg]; ring_nf
  have hsmall : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ ball (0 : ℂ) r := by
    intro p hp
    rw [mem_ball_zero_iff, norm_expPolar]
    have : Real.exp (-2 * Real.pi * p.1) ≤ Real.exp (-2 * Real.pi * s₀) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  refine ⟨φ, hφ, s₀, fun p hp => ⟨by rw [ht]; trivial, hrU (hsmall p hp)⟩, fun ℓ => ?_⟩
  set H : ℂ → ℝ := fun w => nodeSec_rho ((c : ℂ) * w) * ℓ (g w - g 0)
  have hρc : ContDiff ℝ ∞ fun w : ℂ => nodeSec_rho ((c : ℂ) * w) :=
    nodeSec_contDiff_rho.comp (contDiff_const.mul contDiff_id)
  have hρ0 : ∀ w : ℂ, c⁻¹ < ‖w‖ → nodeSec_rho ((c : ℂ) * w) = 0 := fun w hw => by
    refine nodeSec_rho_zero_of_gt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc0 : 0 < c := by positivity
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc0.ne').symm
      _ < c * ‖w‖ := mul_lt_mul_of_pos_left hw hc0
  have hNC : NeckCls 1 H := by
    refine ⟨?_, by simp [H], fun w hw => ?_⟩
    · refine nodeQ_contDiff_mul (K := closedBall 0 (r / 2)) (O := ball 0 r) isClosed_closedBall
        (closedBall_subset_ball (by linarith)) hρc (fun w hw => hρ0 w ?_) (fun w hw =>
          ℓ.contDiff.contDiffAt.comp w ((hg w (hrU hw)).sub contDiffAt_const))
      rw [mem_closedBall, dist_zero_right, not_le] at hw
      rw [hcinv]; linarith
    · simp only [H]
      rw [hρ0 w (lt_of_le_of_lt (inv_le_one_of_one_le₀ hc1) hw), zero_mul]
  have h := (hNC.smoothW hδ).memH k
  convert h using 1
  funext p
  simp only [Function.comp_apply, ePol, add_zero, H]
  rw [nodeQ_mul_expPolar, nodeSec_rho_expPolar, twoSpheres.polar_eq]
  simp only [g, h0, Prod.mk.eta]
  rfl

theorem nodeQ_isClassNear_inl {u : twoSpheres.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) :
    twoSpheres.IsClassNear (E := E) k δ u (Sum.inl (pt 2)) :=
  nodeQ_isClassNear_of_chart isHolChart_inl nodeSec_holChartInl_target
    ((nodeSec_holChartInl_symm 0).trans (by rw [nodeSa_chi_symm_zero]))
    (contMDiff_nodeChart_symm (Sum.inl (pt 2))) hu k hδ

theorem nodeQ_isClassNear_inr {u : twoSpheres.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) :
    twoSpheres.IsClassNear (E := E) k δ u (Sum.inr (pt 2)) :=
  nodeQ_isClassNear_of_chart isHolChart_inr nodeSec_holChartInr_target
    ((nodeSec_holChartInr_symm 0).trans (by rw [nodeSa_chi_symm_zero]))
    (contMDiff_nodeChart_symm (Sum.inr (pt 2))) hu k hδ

/-- **A smooth map `twoSpheres → Q` is of class `(k, δ)` at the nodal points** (`δ < 2π`) and of
class `H^k_loc` near every point. -/
theorem nodeQ_regular_twoSpheres {u : twoSpheres.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) :
    (∀ p ∈ twoSpheres.nodes, ∀ x ∈ p, twoSpheres.IsClassNear (E := E) k δ u x) ∧
      ∀ x, twoSpheres.IsHlocNear (E := E) k u x := by
  refine ⟨fun p hp x hx => ?_, nodeQ_isHlocNear twoSpheres twoSpheres_target hu k⟩
  obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact nodeQ_isClassNear_inl hu k hδ
  · exact nodeQ_isClassNear_inr hu k hδ

end ClassNear

/-! ## 4. Maps through a curve have zero area -/

/-- **The area of `G ∘ f` vanishes** for `f : S → ℝ` differentiable and `G : ℝ → Q`
differentiable at the values of `f`: `d(G ∘ f) = dG ∘ df` has rank `≤ 1` and `ω(w, w) = 0`. -/
theorem nodeQ_area_curve {m : ℕ} (X : NodalSurface m) (om : SymplecticForm E Q) {f : X.S → ℝ}
    (hf : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f) {G : ℝ → Q}
    (hG : ∀ y, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) G (f y)) (x : X.S) :
    X.area om (fun y => G (f y)) x = 0 := by
  have hz : X.surfaceIntegral (fun _ => 0) = 0 := by
    simp [NodalSurface.surfaceIntegral, NodalSurface.chartIntegral]
  unfold NodalSurface.area
  convert hz using 2
  ext y a b
  by_cases hy : y ∈ connectedComponent x
  · simp only [Set.indicator_of_mem hy]
    have h0 : ∀ (q : Q) (w : E), om.form q w w = 0 := fun q w => by
      have := om.antisymm q w w; linarith
    have hcomp : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => G (f y)) y =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) G (f y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f y) :=
      mfderiv_comp (f := f) (g := G) y (hG y) (hf y)
    rw [hcomp]
    exact nodeSec_bilin_line _ (h0 _ _) _ rfl _ a b
  · simp [hy]

/-! ## 5. The glued maps into `Q` -/

section Glued

variable {q : Q}

/-- A smooth map `S → E` with values in `B(φ_q(q), r_q)`, followed by `φ_q⁻¹`, is smooth. -/
theorem nodeQ_contMDiff_symm_comp {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M]
    {v : M → E} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ v)
    (hs : ∀ y, v y ∈ ball (nodeQ_c q) (nodeQ_r E q)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ fun y => (extChartAt 𝓘(ℝ, E) q).symm (v y) := fun y => by
  have hmem := nodeQ_ball_subset q (hs y)
  have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) q).symm (v y) :=
    ((contMDiffOn_extChartAt_symm q) _ hmem).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hmem)
  exact h.comp y (hv y)

lemma nodeQ_mem_ball_of_small {η : twoSpheres.S → E} (hs : NodeQSmall q η) (z : twoSpheres.S) :
    nodeQ_c q + η z ∈ ball (nodeQ_c q) (nodeQ_r E q) := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hs z

/-- The glued map on the sphere `S_a` takes its values in `B(φ_q(q), r_q)`. -/
lemma nodeQ_u_mem {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} {η : twoSpheres.S → E}
    (hs : NodeQSmall q η) (y : S2) :
    nodeSec_u β a (nodeQ_c q) η y ∈ ball (nodeQ_c q) (nodeQ_r E q) := by
  have hC : ∀ w : E, w ∈ ball (0 : E) (nodeQ_r E q) →
      nodeQ_c q + w ∈ ball (nodeQ_c q) (nodeQ_r E q) := fun w hw => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hw
  refine hC _ ?_
  have hη : ∀ z, η z ∈ ball (0 : E) (nodeQ_r E q) := fun z => mem_ball_zero_iff.2 (hs z)
  set y' := nodeSa_mobInv (nodeSa_c a) y
  unfold nodeSec_G
  split_ifs
  · exact hη _
  · exact hη _
  · have hb : nodeSec_b β (glLength a) (nodeU_chart y') ∈ Icc (0 : ℝ) 1 := by
      unfold nodeSec_b
      split_ifs
      all_goals first | exact ⟨le_rfl, zero_le_one⟩ | exact hβ.mem _
    exact convex_ball (0 : E) _ (hη _) (hη _) hb.1 (sub_nonneg.2 hb.2) (add_sub_cancel _ _)

/-- The glued map into `Q` on the sphere `S_a`: `φ_q⁻¹ ∘ nodeSec_u`. -/
def nodeQ_u (q : Q) (β : ℝ → ℝ) (a : ℂ) (η : twoSpheres.S → E) (y : S2) : Q :=
  (extChartAt 𝓘(ℝ, E) q).symm (nodeSec_u β a (nodeQ_c q) η y)

/-- `nodeQ_u a ∘ Ψ_a = ⊕_a exp_u(η)` into `Q`. -/
theorem nodeQ_u_Psi {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (η : twoSpheres.S → E) (z : nodeU_Sa nodeU_stdDisks (glLength a)) :
    nodeQ_u q β a η (nodeSa_Psi a z) = nodeQ_glued q nodeU_stdDisks β a η z := by
  simp only [nodeQ_u, nodeQ_glued]
  rw [nodeSec_u_Psi hβ ha0 ha]

/-- **The glued maps into `Q` are of the class of the library's `StableMap`**: for a cut-off
`β`, `q ∈ Q`, a smooth section `η` with values in `‖v‖ < r_q` and `δ₀ < 2π`,
1. over `a = 0`, `exp_u(η)` on `twoSpheres` is continuous, of class `(k, δ₀)` at the nodal points
   and of class `H^k_loc` near every point;
2. for `0 < |a| < 1/2`, the map `nodeQ_u a : S² → Q` with `nodeQ_u a ∘ Ψ_a = ⊕_a exp_u(η)` is
   smooth and of class `H^k_loc` near every point of `S_a`. -/
theorem memoir_glued_regular_nodeQ {β : ℝ → ℝ} (hβ : IsCutoff β) (q : Q)
    {η : twoSpheres.S → E} (hη : NodeSecSmooth η) (hs : NodeQSmall q η) (k : ℕ) {δ₀ : ℝ}
    (hδ : δ₀ < 2 * Real.pi) :
    (Continuous (nodeQ_glued0 q η) ∧
      (∀ p ∈ twoSpheres.nodes, ∀ x ∈ p,
        twoSpheres.IsClassNear (E := E) k δ₀ (nodeQ_glued0 q η) x) ∧
      ∀ x, twoSpheres.IsHlocNear (E := E) k (nodeQ_glued0 q η) x) ∧
    ∀ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2),
      (∀ z, nodeQ_u q β a η (nodeSa_Psi a z) = nodeQ_glued q nodeU_stdDisks β a η z) ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (nodeQ_u q β a η) ∧
      ∀ x, (nodeSa_surf a ha0 ha).IsHlocNear (E := E) k (nodeQ_u q β a η) x := by
  have h0 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (nodeQ_glued0 q η) :=
    nodeQ_contMDiff_symm_comp (nodeSec_contMDiff_zero hη (nodeQ_c q))
      fun z => by rcases z with y | y <;> exact nodeQ_mem_ball_of_small hs _
  refine ⟨⟨h0.continuous, nodeQ_regular_twoSpheres h0 k hδ⟩, fun a ha0 ha => ?_⟩
  have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (nodeQ_u q β a η) :=
    nodeQ_contMDiff_symm_comp (nodeSec_contMDiff_u hβ ha0 ha (nodeQ_c q) hη)
      (nodeQ_u_mem hβ hs)
  exact ⟨nodeQ_u_Psi hβ ha0 ha η, h1,
    nodeQ_isHlocNear (nodeSa_surf a ha0 ha) S2_target h1 k⟩

end Glued

end GWMemoir

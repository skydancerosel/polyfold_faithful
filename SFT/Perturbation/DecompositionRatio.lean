import SFT.Perturbation.DecompositionRadii
import SFT.Perturbation.DecompositionForward
import SFT.Perturbation.DecompositionDepth
import SFT.Perturbation.FormsLocalPull

/-!
# The ratio of two coordinates at a puncture

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7.

Let `Θ` be holomorphic and injective on the disc `{|φ| ≤ ρ₂}` at `y`, and let `h` be a coordinate at `Θ(y)`. The limit of `|h(Θ)| / |φ|` at `y` is bounded above and below by the values of `h ∘ Θ` on one circle `{|φ| = ρ₁}` and at one point farther out.

* **`image_disc`**, **`exists_ratio_circle`**: the image of the disc, and this bound.
* `bigDisc`: the discs `|h_z| < 1` of a chart as coordinates of the members; `exists_radii`: the choice of the circle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

/-! ## 1. One circle -/

section Circle

variable {X Y : NodedSurface}

/-- A holomorphic function and a holomorphic map. -/
theorem HolFun.comp_intertwines {f : X.S → ℂ} {Θ : Y.S → X.S} {y : Y.S} (hf : HolFun X.j f (Θ y)) (hΘ : Intertwines Y.j X.j Θ y) : HolFun Y.j (fun y => f (Θ y)) y := by
  obtain ⟨D, d1, d2⟩ := hf
  obtain ⟨T, t1, t2⟩ := hΘ
  exact ⟨D ∘L T, d1.comp y t1, fun v => by rw [ContinuousLinearMap.comp_apply, t2, d2]; rfl⟩

/-- The coordinate change has a derivative which is not zero. -/
theorem deriv_chart_ne {h φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hh : X.IsHolChart h x) (hφ : X.IsHolChart φ x) : deriv (fun w => h (φ.symm w)) 0 ≠ 0 := by
  have e1 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have e2 : h.symm 0 = x := by rw [← hh.2.1]; exact h.left_inv hh.1
  have t1 : (0 : ℂ) ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
  have t2 : (0 : ℂ) ∈ h.target := hh.2.1 ▸ h.map_source hh.1
  have e3 : h (φ.symm 0) = 0 := by rw [e1, hh.2.1]
  have d1 : DifferentiableAt ℂ (fun w => h (φ.symm w)) 0 := differentiableAt_chart_symm hh hφ t1 (e1 ▸ hh.1)
  have d2 : DifferentiableAt ℂ (fun w => φ (h.symm w)) (h (φ.symm 0)) := by rw [e3]; exact differentiableAt_chart_symm hφ hh t2 (e2 ▸ hφ.1)
  have h1 : (fun w => φ (h.symm (h (φ.symm w)))) =ᶠ[𝓝 0] id := by
    have c1 : ContinuousAt φ.symm 0 := φ.continuousAt_symm t1
    filter_upwards [φ.open_target.mem_nhds t1, c1.eventually (by rw [e1]; exact h.open_source.mem_nhds hh.1)] with w a b
    rw [h.left_inv b, φ.right_inv a]; rfl
  have h2 := (d2.hasDerivAt.comp (0 : ℂ) d1.hasDerivAt).congr_of_eventuallyEq h1.symm
  have h3 := h2.unique (hasDerivAt_id (0 : ℂ))
  intro h4
  rw [h4, mul_zero] at h3
  exact zero_ne_one h3

/-- **The image of the disc**: if `|h(Θ)| < m` on `{|φ| = ρ₁}`, and `m < |h(Θ)| < 1` at one point of `{ρ₁ < |φ| ≤ ρ₂}`, then `|h(Θ)| < m` on `{|φ| ≤ ρ₁}`. -/
theorem image_disc {h : OpenPartialHomeomorph X.S ℂ} {φ : OpenPartialHomeomorph Y.S ℂ} {Θ : Y.S → X.S} (hr : ball (0 : ℂ) 1 ⊆ h.target) {ρ₁ ρ₂ m : ℝ} (hρ : 0 < ρ₁) (hρ2 : ρ₁ < ρ₂) (hm : 0 < m) (hm1 : m < 1)
    (ht : closedBall (0 : ℂ) ρ₂ ⊆ φ.target) (hΘ : ∀ w ∈ closedBall (0 : ℂ) ρ₂, IsLocalHolIso Y X Θ (φ.symm w)) (hinj : InjOn (fun w => Θ (φ.symm w)) (closedBall 0 ρ₂))
    (hci : ∀ w : ℂ, ‖w‖ = ρ₁ → Θ (φ.symm w) ∈ h.source ∧ ‖h (Θ (φ.symm w))‖ < m) (hout : ∃ t : ℂ, ρ₁ < ‖t‖ ∧ ‖t‖ ≤ ρ₂ ∧ Θ (φ.symm t) ∈ h.source ∧ m < ‖h (Θ (φ.symm t))‖ ∧ ‖h (Θ (φ.symm t))‖ < 1) :
    ∀ w ∈ closedBall (0 : ℂ) ρ₁, Θ (φ.symm w) ∈ h.source ∧ ‖h (Θ (φ.symm w))‖ < m := by
  obtain ⟨t, t1, t2, t3, t4, t5⟩ := hout
  have hsub : closedBall (0 : ℂ) ρ₁ ⊆ closedBall 0 ρ₂ := closedBall_subset_closedBall hρ2.le
  have hcφ : ∀ w ∈ closedBall (0 : ℂ) ρ₂, ContinuousAt φ.symm w := fun w hw => φ.continuousAt_symm (ht hw)
  have hc : ∀ w ∈ closedBall (0 : ℂ) ρ₂, ContinuousAt (fun w => Θ (φ.symm w)) w := fun w hw =>
    ContinuousAt.comp (g := Θ) (f := φ.symm) (hΘ w hw).mdifferentiableAt.continuousAt (hcφ w hw)
  have hop : ∀ U ⊆ ball (0 : ℂ) ρ₁, IsOpen U → IsOpen ((fun w => Θ (φ.symm w)) '' U) := fun U hU hUo => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' := hsub (ball_subset_closedBall (hU hw))
    obtain ⟨e, e1, e2, -⟩ := (hΘ w hw').exists_local_homeo
    have h1 : φ.symm '' U ∈ 𝓝 (φ.symm w) := (φ.isOpen_image_symm_of_subset_target hUo ((hU.trans ball_subset_closedBall).trans (hsub.trans ht))).mem_nhds (mem_image_of_mem _ hw)
    have h2 := e.image_mem_nhds e1 h1
    rw [e2] at h2
    refine mem_of_superset h2 ?_
    rintro _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
    exact ⟨w', hw', (e2 _).symm⟩
  have hin := mapsTo_disc_of_circle (h := h) (θ := fun w => Θ (φ.symm w)) hρ hm hm1 hr (fun w hw => (hc w hw).continuousWithinAt) hρ2 hinj hop hci t1 t2 t3 t4 t5
  intro w hw
  rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h1 | h1
  · exact hin w (mem_ball_zero_iff.2 h1)
  · exact hci w h1

/-- **The ratio of two coordinates**, bounded by the values on one circle: `a ≤ |h(Θ)| < m` on `{|φ| = ρ₁}`, and `m < |h(Θ)| < 1` at one point of `{ρ₁ < |φ| ≤ ρ₂}`. -/
theorem exists_ratio_circle {h : OpenPartialHomeomorph X.S ℂ} {φ : OpenPartialHomeomorph Y.S ℂ} {y : Y.S} {Θ : Y.S → X.S} (hφ : Y.IsHolChart φ y) (hh : X.IsHolChart h (Θ y)) (hr : ball (0 : ℂ) 1 ⊆ h.target) {ρ₁ ρ₂ a m : ℝ} (hρ : 0 < ρ₁) (hρ2 : ρ₁ < ρ₂) (ha : 0 < a) (hm : 0 < m) (hm1 : m < 1)
    (ht : closedBall (0 : ℂ) ρ₂ ⊆ φ.target) (hΘ : ∀ w ∈ closedBall (0 : ℂ) ρ₂, IsLocalHolIso Y X Θ (φ.symm w)) (hinj : InjOn (fun w => Θ (φ.symm w)) (closedBall 0 ρ₂))
    (hci : ∀ w : ℂ, ‖w‖ = ρ₁ → Θ (φ.symm w) ∈ h.source ∧ a ≤ ‖h (Θ (φ.symm w))‖ ∧ ‖h (Θ (φ.symm w))‖ < m) (hout : ∃ t : ℂ, ρ₁ < ‖t‖ ∧ ‖t‖ ≤ ρ₂ ∧ Θ (φ.symm t) ∈ h.source ∧ m < ‖h (Θ (φ.symm t))‖ ∧ ‖h (Θ (φ.symm t))‖ < 1) :
    ∃ A : ℝ, a / ρ₁ ≤ A ∧ A ≤ m / ρ₁ ∧ Tendsto (fun x => ‖h (Θ x)‖ / ‖φ x‖) (𝓝[≠] y) (𝓝 A) := by
  have hρ0 : 0 < ρ₂ := hρ.trans hρ2
  have hsub : closedBall (0 : ℂ) ρ₁ ⊆ closedBall 0 ρ₂ := closedBall_subset_closedBall hρ2.le
  have e1 : φ.symm 0 = y := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have hin' : ∀ w ∈ closedBall (0 : ℂ) ρ₁, Θ (φ.symm w) ∈ h.source := fun w hw => (image_disc hr hρ hρ2 hm hm1 ht hΘ hinj (fun w hw => ⟨(hci w hw).1, (hci w hw).2.2⟩) hout w hw).1
  set F : ℂ → ℂ := fun w => h (Θ (φ.symm w)) with hF
  have hd : ∀ w ∈ closedBall (0 : ℂ) ρ₁, DifferentiableAt ℂ F w := fun w hw =>
    HolFun.differentiableAt (H := fun x => h (Θ x)) hφ (ht (hsub hw)) (HolFun.comp_intertwines (holFun_chart hh (hin' w hw)) (hΘ w (hsub hw)).hol.self_of_nhds)
  have h0 : F 0 = 0 := by rw [hF]; change h (Θ (φ.symm 0)) = 0; rw [e1, hh.2.1]
  have hne : ∀ w ∈ closedBall (0 : ℂ) ρ₁, w ≠ 0 → F w ≠ 0 := fun w hw hw0 h1 => hw0 (by
    have h2 : Θ (φ.symm w) = Θ (φ.symm 0) := h.injOn (hin' w hw) (hin' 0 (mem_closedBall_self hρ.le)) (h1.trans h0.symm)
    exact hinj (hsub hw) (mem_closedBall_self hρ0.le) h2)
  have hy : IsLocalHolIso Y X Θ y := e1 ▸ hΘ 0 (mem_closedBall_self hρ0.le)
  obtain ⟨φ', p1, -, p3⟩ := hy.exists_push_local hφ
  have hd0 : deriv F 0 ≠ 0 := by
    have h1 : F = fun w => h (φ'.symm w) := funext fun w => by rw [p3]
    rw [h1]; exact deriv_chart_ne hh p1
  obtain ⟨b1, b2⟩ := norm_deriv_mem hρ ha (fun w hw => (hd w (ball_subset_closedBall hw)).differentiableWithinAt) (fun w hw => (hd w hw).continuousAt.continuousWithinAt) h0 hne hd0 fun w hw => ⟨(hci w hw).2.1, (hci w hw).2.2.le⟩
  refine ⟨‖deriv F 0‖, b1, b2, ?_⟩
  have h1 : Tendsto (fun w => F w / w) (𝓝[≠] 0) (𝓝 (deriv F 0)) := by
    have := hasDerivAt_iff_tendsto_slope.1 (hd 0 (mem_closedBall_self hρ.le)).hasDerivAt
    refine this.congr fun w => ?_
    rw [slope_def_field, h0, sub_zero, sub_zero]
  have h2 : Tendsto φ (𝓝[≠] y) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (φ.continuousAt hφ.1).tendsto
      rw [hφ.2.1] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hφ.1)] with x hx hx' h3
      exact hx (φ.injOn hx' hφ.1 ((show φ x = 0 from h3).trans hφ.2.1.symm))
  refine (h1.comp h2).norm.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hφ.1)] with x hx
  change ‖h (Θ (φ.symm (φ x))) / φ x‖ = _
  rw [φ.left_inv hx, norm_div]

end Circle

/-! ## 2. The transition from a chart to a chart -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {X : ChartData δ}

attribute [local instance] marksFintype

/-- The disc `|h_z| < 1` of the chart at the free puncture `z`, as a coordinate of the member `p`. -/
def bigDisc (p : X.Sp 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) : OpenPartialHomeomorph (surf X p).S ℂ := (exists_bigDiscChart p hz).choose

variable {p : X.Sp 0} {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos)

theorem bigDisc_hol : (surf X p).IsHolChart (bigDisc p hz) (X.pr p z) := (exists_bigDiscChart p hz).choose_spec.1

theorem bigDisc_target : (bigDisc p hz).target = ball 0 1 := (exists_bigDiscChart p hz).choose_spec.2.1

theorem bigDisc_symm (w : ℂ) : (bigDisc p hz).symm w = X.pr p ((X.𝓕.𝔅.free z hz).symm w) := (exists_bigDiscChart p hz).choose_spec.2.2.1 w

theorem bigDisc_pr {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ (X.𝓕.𝔅.free z hz).source) (h1 : ‖X.𝓕.𝔅.free z hz y‖ < 1) : bigDisc p hz (X.pr p y) = X.𝓕.𝔅.free z hz y ∧ X.pr p y ∈ (bigDisc p hz).source := by
  refine ⟨(exists_bigDiscChart p hz).choose_spec.2.2.2 y hy h1, ?_⟩
  have h2 : X.𝓕.𝔅.free z hz y ∈ (bigDisc p hz).target := by rw [bigDisc_target]; exact mem_ball_zero_iff.2 h1
  have h3 := (bigDisc p hz).map_target h2
  rwa [bigDisc_symm, (X.𝓕.𝔅.free z hz).left_inv hy] at h3

/-- A point of the disc is a point `[y]`, `y` in the disc `|h_z| < 1`. -/
theorem exists_of_mem_bigDisc {x : (surf X p).S} (hx : x ∈ (bigDisc p hz).source) : ∃ y ∈ (X.𝓕.𝔅.free z hz).source, ‖X.𝓕.𝔅.free z hz y‖ < 1 ∧ X.pr p y = x := by
  have h1 := (bigDisc p hz).map_source hx
  have h2 := h1
  rw [bigDisc_target] at h2
  have h3 := X.𝓕.𝔅.free_target z hz (ball_subset_closedBall h2)
  exact ⟨_, (X.𝓕.𝔅.free z hz).map_target h3, by rw [(X.𝓕.𝔅.free z hz).right_inv h3]; exact mem_ball_zero_iff.1 h2, by rw [← bigDisc_symm]; exact (bigDisc p hz).left_inv hx⟩

/-- The discs of the chart contain no other puncture. -/
theorem eq_of_punct_free {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ (X.𝓕.𝔅.free z hz).source) (h1 : ‖X.𝓕.𝔅.free z hz y‖ < 1) (hp : y ∈ X.B.punct) : y = z := by
  have h2 : y ∈ (X.𝓕.𝔅.free z hz).symm '' closedBall 0 1 := ⟨_, mem_closedBall_zero_iff.2 h1.le, (X.𝓕.𝔅.free z hz).left_inv hy⟩
  rcases free_or_nodal (Or.inl hp : y ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) with h3 | h3
  · by_contra h4
    have h5 := X.𝓕.𝔅.free_hol y h3
    refine disjoint_left.1 (X.𝓕.𝔅.free_disjoint z hz y h3 (Ne.symm h4)) h2 ⟨0, mem_closedBall_self zero_le_one, ?_⟩
    rw [← h5.2.1]; exact (X.𝓕.𝔅.free y h3).left_inv h5.1
  · refine (disjoint_left.1 (X.𝓕.𝔅.free_nodal z hz y.1 ⟨y.2, h3⟩) h2 ⟨y.2, ?_, rfl⟩).elim
    have h4 := SmallDiskStructure.isHolChart (𝒟 := X.𝓕.𝔅.𝒟 y.1) ⟨y.2, h3⟩
    exact ⟨h4.1, by rw [h4.2.1, norm_zero]; exact zero_le_one⟩

/-- The discs of the chart contain no nodal points. -/
theorem notMem_nodal_free {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ (X.𝓕.𝔅.free z hz).source) (h1 : ‖X.𝓕.𝔅.free z hz y‖ < 1) : y ∉ (NodedSurface.sigma X.Y).nodalPts := fun h => by
  have h2 : y ∈ (X.𝓕.𝔅.free z hz).symm '' closedBall 0 1 := ⟨_, mem_closedBall_zero_iff.2 h1.le, (X.𝓕.𝔅.free z hz).left_inv hy⟩
  have h3 := mem_nodalPts_sigma.1 h
  refine (disjoint_left.1 (X.𝓕.𝔅.free_nodal z hz y.1 ⟨y.2, h3⟩) h2 ⟨y.2, ?_, rfl⟩).elim
  have h4 := SmallDiskStructure.isHolChart (𝒟 := X.𝓕.𝔅.𝒟 y.1) ⟨y.2, h3⟩
  exact ⟨h4.1, by rw [h4.2.1, norm_zero]; exact zero_le_one⟩

/-- The disc of a member contains no other puncture. -/
theorem eq_of_punct_bigDisc (hp : p ∈ X.O) {x : (X.glued p hp).dom.S} (hx : x ∈ (bigDisc p hz).source) (h : x ∈ (X.glued p hp).data.punct) : x = X.pr p z := by
  obtain ⟨y, h1, h2, rfl⟩ := exists_of_mem_bigDisc hz hx
  have h3 : y ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := MultiDisks.subset_core_of_disjoint (X.𝓕.𝔅.free_nodal z hz) ⟨_, mem_closedBall_zero_iff.2 h2.le, (X.𝓕.𝔅.free z hz).left_inv h1⟩
  rw [eq_of_punct_free hz h1 h2 ((pr_mem_punct hp (MultiDisks.core_subset_dom h3)).1 h)]

/-- The point `h_z⁻¹(w)`. -/
theorem free_symm_mem {w : ℂ} (hw : ‖w‖ ≤ 1) : (X.𝓕.𝔅.free z hz).symm w ∈ (X.𝓕.𝔅.free z hz).source ∧ X.𝓕.𝔅.free z hz ((X.𝓕.𝔅.free z hz).symm w) = w :=
  have h := X.𝓕.𝔅.free_target z hz (mem_closedBall_zero_iff.2 hw)
  ⟨(X.𝓕.𝔅.free z hz).map_target h, (X.𝓕.𝔅.free z hz).right_inv h⟩

theorem free_symm_dom {w : ℂ} (hw : ‖w‖ ≤ 1) (q : X.Sp 0) : (X.𝓕.𝔅.free z hz).symm w ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar q.1) :=
  MultiDisks.subset_core_of_disjoint (X.𝓕.𝔅.free_nodal z hz) ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩

/-- Compact parts of the punctured discs lie in the core. -/
theorem core_free {S : Set ℂ} (hS : IsCompact S) (h : ∀ w ∈ S, ‖w‖ < 1 ∧ w ≠ 0) : Core X ((X.𝓕.𝔅.free z hz).symm '' S) := by
  refine ⟨hS.image_of_continuousOn ((X.𝓕.𝔅.free z hz).continuousOn_symm.mono fun w hw => X.𝓕.𝔅.free_target z hz (mem_closedBall_zero_iff.2 (h w hw).1.le)), ?_⟩
  rintro _ ⟨w, hw, rfl⟩ h1
  obtain ⟨a1, a2⟩ := free_symm_mem hz (h w hw).1.le
  rcases h1 with h1 | h1
  · have h2 := eq_of_punct_free hz a1 (by rw [a2]; exact (h w hw).1) h1
    rw [h2, (X.𝓕.𝔅.free_hol z hz).2.1] at a2
    exact (h w hw).2 a2.symm
  · exact notMem_nodal_free hz a1 (by rw [a2]; exact (h w hw).1) h1

/-- The open sets `{a < |h_z| < m}` of the surface of the chart. -/
theorem isOpen_annulus_free (a m : ℝ) : IsOpen {y : (NodedSurface.sigma X.Y).S | y ∈ (X.𝓕.𝔅.free z hz).source ∧ a < ‖X.𝓕.𝔅.free z hz y‖ ∧ ‖X.𝓕.𝔅.free z hz y‖ < m} :=
  (X.𝓕.𝔅.free z hz).isOpen_inter_preimage (s := {w : ℂ | a < ‖w‖ ∧ ‖w‖ < m}) ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))

/-- **Two radii**: for a holomorphic function `F` with `F(0) = 0`, `F'(0) ≠ 0` and small `ρ`, the points with `ρ/1024 ≤ |w| ≤ ρ/16` are mapped into `{a < |F| < m}` and the points with `ρ/4 ≤ |w| ≤ ρ` into `{m < |F| < 1}`. -/
theorem exists_radii {F : ℂ → ℂ} (hd : DifferentiableAt ℂ F 0) (h0 : F 0 = 0) (h1 : deriv F 0 ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ‖deriv F 0‖ * ρ / 8 ∧ ‖deriv F 0‖ * ρ / 8 < 1 ∧ (∀ w : ℂ, ρ / 1024 ≤ ‖w‖ → ‖w‖ ≤ ρ / 16 → ‖deriv F 0‖ * ρ / 2048 < ‖F w‖ ∧ ‖F w‖ < ‖deriv F 0‖ * ρ / 8) ∧ ∀ w : ℂ, ρ / 4 ≤ ‖w‖ → ‖w‖ ≤ ρ → ‖deriv F 0‖ * ρ / 8 < ‖F w‖ ∧ ‖F w‖ < 1 := by
  set μ := ‖deriv F 0‖ with hμ
  have h2 : 0 < μ := norm_pos_iff.2 h1
  have h3 := (hasDerivAt_iff_isLittleO_nhds_zero.1 hd.hasDerivAt).def (show 0 < μ / 4 by positivity)
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  have h5 : ∀ w : ℂ, ‖w‖ < r → 3 / 4 * μ * ‖w‖ ≤ ‖F w‖ ∧ ‖F w‖ ≤ 5 / 4 * μ * ‖w‖ := fun w hw => by
    have h6 := h4 w (mem_ball_zero_iff.2 hw)
    rw [zero_add, h0, sub_zero, smul_eq_mul] at h6
    have h7 : ‖w * deriv F 0‖ = μ * ‖w‖ := by rw [norm_mul, mul_comm]
    have h8 := norm_sub_norm_le (w * deriv F 0) (F w)
    have h9 := norm_sub_norm_le (F w) (w * deriv F 0)
    rw [norm_sub_rev] at h8
    rw [h7] at h8 h9
    constructor <;> linarith
  have h6 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min r (1 / (2 * μ)) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hr (by positivity)))
  filter_upwards [h6, self_mem_nhdsWithin] with ρ h7 (h8 : 0 < ρ)
  have h9 : μ * ρ < 1 / 2 := by
    have := mul_lt_mul_of_pos_left (h7.trans_le (min_le_right _ _)) h2
    rwa [show μ * (1 / (2 * μ)) = 1 / 2 by field_simp] at this
  have h10 : 0 < μ * ρ := mul_pos h2 h8
  refine ⟨by linarith, by linarith, fun w a b => ?_, fun w a b => ?_⟩
  · obtain ⟨c, d⟩ := h5 w (b.trans_lt (by linarith [h7.trans_le (min_le_left _ _)]))
    constructor <;> nlinarith
  · obtain ⟨c, d⟩ := h5 w (b.trans_lt (h7.trans_le (min_le_left _ _)))
    constructor <;> nlinarith

end SFT.Perturbation

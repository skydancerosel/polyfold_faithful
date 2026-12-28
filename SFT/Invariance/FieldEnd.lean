import SFT.Invariance.ConstSphereKernel
import SFT.Perturbation.ProductPositionCylVarField
import SFT.Building.FiltrationPeriods

/-!
# The fields of the tangent vectors at the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9, §3.1.

Let `X` be a chart of the space of buildings, `u` the map of its centre, and `w` a parameter with the field `ξ_w` along `u`. In positive polar coordinates `(s, t)` at a puncture the map `u` converges to a loop `q(t)` and `ξ_w` to `(b, λ q'(t))`, where `(b, λ)` are the constants of `w` at the puncture; the difference and its first derivatives decay exponentially.

* `ChartData.contMDiffAt_fldA`: the field is of class `C¹` off the punctures and the nodal points.
* `ChartData.fldPair w`: the map `(u, ξ_w)` to `ℝ^N × (ℝ × ℝ^N)`; `ChartData.endLoop`: its limit loop at a puncture.
* **`ChartData.angEnd_fldPair`**: the bounds at a puncture which are used for Stokes' theorem, for every `1`-form `λ` on `ℝ^N × (ℝ × ℝ^N)` for which `λ` is constant along the limit loop.
* **`ChartData.stokes_fldPair`**: if there are no nodes, and `λ` vanishes along the limit loops at all punctures, then `∫ (u, ξ_w)^* dλ = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change SFT.Perturbation

/-- Maps of class `H^k_loc`, `k ≥ 3`, are of class `C¹`. -/
theorem NodedSurface.contMDiffAt_of_hloc {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ} {f : X.S → F} {y : X.S} (hk : 3 ≤ k) (h : ∀ᶠ z in 𝓝 y, SobInvHloc k f z) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 f y := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  have h1 : ∀ᶠ w in 𝓝 (φ y), SobInvAt sobInv_Lℂ k (f ∘ φ.symm) w := by
    have h2 : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
      have := φ.continuousAt_symm (φ.map_source hφ.1)
      rwa [ContinuousAt, φ.left_inv hφ.1] at this
    filter_upwards [h2.eventually h, φ.open_target.mem_nhds (φ.map_source hφ.1)] with w hw hwt
    have := (hloc_iff_chart hφ (φ.map_target hwt) f).1 hw
    rwa [φ.right_inv hwt] at this
  have h3 : ContDiffAt ℝ 1 (f ∘ φ.symm) (φ y) := areaH_contDiffAt_of_sobInvAt sobInv_Lℂ hk h1
    (fun w hw => (show SobInvAt sobInv_Lℂ k (f ∘ φ.symm) w from hw).1.continuousWithinAt) h1.self_of_nhds
  have h4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 ((f ∘ φ.symm) ∘ φ) y := h3.contMDiffAt.comp y ((hφ.smooth y hφ.1).of_le (by simp))
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hφ.1] with z hz
  simp only [comp_apply, φ.left_inv hz]

/-- If `λ(∂_θ f)` decays, the bounds of Stokes' theorem hold. -/
theorem AngEnd.tangentEnd {m : ℕ} {X : NodalSurface m} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A : AreaPrim V} {f : X.S → V} {x : X.S} (h : AngEnd X A 0 f x) : TangentEnd X A f x := by
  obtain ⟨φ, h1, h2, h3, h4, γ, C, a1, a2, a3, h5⟩ := h
  refine ⟨φ, h1, h2, h3, h4, ?_⟩
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : V) C).exists_bound_of_continuousOn A.continuous_lam.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : V) C).exists_bound_of_continuousOn A.cont_om.continuousOn
  have k1 : C ≤ max C (max M₁ M₂) := le_max_left _ _
  have k2 : M₁ ≤ max C (max M₁ M₂) := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : M₂ ≤ max C (max M₁ M₂) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨γ, max C (max M₁ M₂), a1, a2, a3.trans k1, ?_⟩
  filter_upwards [h5] with w ⟨b1, b2, b3, b4, b5⟩
  have hw : 0 ≤ ‖w‖ ^ γ := by positivity
  have hm := mem_closedBall_zero_iff.2 b2
  rw [sub_zero] at b3
  exact ⟨b1, (hM₁ _ hm).trans k2, b3.trans (mul_le_mul_of_nonneg_right k1 hw), (hM₂ _ hm).trans k3, b4.trans (mul_le_mul_of_nonneg_right k1 hw), b5.trans k1⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-- **The field is of class `C¹`** off the punctures and the nodal points. -/
theorem contMDiffAt_fldA (w : (ZSp δ X.hB X.N) 0) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) 1 (fldA X.𝓕.𝔅 X.L X.v₀ w) y := by
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hev : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN X.N) 1 (fun z => (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 z (ZSp.rest w)) y :=
    NodedSurface.contMDiffAt_of_hloc (k := 3 + 0) (by omega) ((EndSystem.eventually_notMem hy).mono fun _ hz => EndSystem.hloc_of_mem (EndSystem.ev_mem _) hz)
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) 1 (fun z => (cvT X.N).symm ((endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 z (ZSp.rest w))) y :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × RN X.N)) y (cvT X.N).symm.contDiff.contMDiff.contMDiffAt hev
  have e1 : fldA X.𝓕.𝔅 X.L X.v₀ w = (fun z => (cvT X.N).symm ((endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 z (ZSp.rest w))) + fldP X.𝓕.𝔅 X.L X.v₀ (ZSp.par w) := funext fun x => fldA_eq X.𝓕.𝔅 X.L X.v₀ w x
  rw [e1]
  exact h2.add ((smooth_fldP X.𝓕.𝔅 X.L X.v₀ (ZSp.par w) hyp).of_le (by simp))

/-- The map `(u, ξ_w)`. -/
def fldPair (w : (ZSp δ X.hB X.N) 0) (y : X.Srf.S) : (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ)) := (emC X.L (X.B.u y), fldA X.𝓕.𝔅 X.L X.v₀ w y)

/-- The limit loop `(q, (b, λ q'))`. -/
def endLoop (c : ℝ × ℝ) (g : ℝ → Fin X.N → ℝ) (t : ℝ) : (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ)) := (g t, (c.1, c.2 • deriv g t))

set_option maxHeartbeats 1000000 in
/-- **The decay of the field at a puncture.** -/
theorem end_fldA (𝒜 : Ambient J (emC X.L)) (w : (ZSp δ X.hB X.N) 0) (e : PEnd X.B) (D : PunctData (endSystem δ X.hB) J X.B.a X.B.u e.pt) (hD : D.φ = X.𝓕.𝔅.chart e.pt) :
    P1WiEnd 3 ((endSystem δ X.hB).w 0 e.pt) fun p => fldA X.𝓕.𝔅 X.L X.v₀ w (X.Srf.polar D.φ p) - ((endConst (ZSp.par w) e).1, (endConst (ZSp.par w) e).2 • deriv (fun t => emC X.L (D.q t)) p.2) := by
  have hc := chart_hol (𝔅 := X.𝓕.𝔅) e.pt
  have hm := EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest w))
  have hpt : e.pt ∈ (endSystem δ X.hB).pts := (mem_pts_iff X.hB).2 (Or.inl e.pt_mem)
  obtain ⟨φ', h1, h2⟩ := hm.2.2.2.1 _ hpt
  let f : X.Srf.S → ℝ × RN X.N := fun y => (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest w)
  have h3 := endClass_change (f := f) h1 hc h2
  have h0 : (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 e.pt (ZSp.rest w) = 0 := (EndSystem.ev_mem _).2.1 _ e.pt_mem
  have h4 : P1WiEnd 3 ((endSystem δ X.hB).w 0 e.pt) fun p => (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 (X.Srf.polar (X.𝓕.𝔅.chart e.pt) p) (ZSp.rest w) - (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 e.pt (ZSp.rest w) := h3
  rw [h0] at h4
  obtain ⟨s, hs⟩ := hc.exists_polar_mem (X.hB.eventually_punct e.pt)
  refine (h4.clm (cvT X.N).symm.toContinuousLinearMap).congr (s₁ := max s 1) fun p hp => ?_
  have hy := (hs p ((le_max_left _ _).trans hp)).2.1
  rw [hD, fldA_eq, fldP_polar X.h₀ 𝒜 e rfl D hD _ ((le_max_right _ _).trans hp) hy, add_sub_cancel_right, sub_zero]
  rfl

theorem endLoop_smooth (𝒜 : Ambient J (emC X.L)) {x : X.Srf.S} (D : PunctData (endSystem δ X.hB) J X.B.a X.B.u x) (c : ℝ × ℝ) : ContDiff ℝ ∞ (endLoop (X := X) c fun t => emC X.L (D.q t)) := by
  have h1 : ContDiff ℝ ∞ fun t => emC X.L (D.q t) := contMDiff_iff_contDiff.1 (𝒜.emb.contMDiff.comp D.end_.smooth)
  have h2 : ContDiff ℝ ∞ fun t => c.2 • deriv (fun t => emC X.L (D.q t)) t := (contDiff_infty_iff_deriv.1 h1).2.const_smul c.2
  exact h1.prodMk (contDiff_const.prodMk h2)

/-- **The bounds at a puncture** for a `1`-form which is constant along the limit loop. -/
theorem angEnd_fldPair [Nonempty X.Srf.S] (𝒜 : Ambient J (emC X.L)) (w : (ZSp δ X.hB X.N) 0) (e : PEnd X.B) (D : PunctData (endSystem δ X.hB) J X.B.a X.B.u e.pt) (hD : D.φ = X.𝓕.𝔅.chart e.pt) (hu : ∀ y ∉ (endSystem δ X.hB).pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ X.B.u y)
    {A : AreaPrim ((Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ)))} {a : ℝ}
    (ha : ∀ t, A.lam (endLoop (X := X) (endConst (ZSp.par w) e) (fun t => emC X.L (D.q t)) t) (deriv (endLoop (X := X) (endConst (ZSp.par w) e) fun t => emC X.L (D.q t)) t) = a) :
    AngEnd X.Srf.conn A (-(a / (2 * Real.pi))) (X.fldPair w) e.pt := by
  have hφ : X.Srf.IsHolChart D.φ e.pt := D.end_.hol
  have hF : ∀ y ∉ (endSystem δ X.hB).pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ))) 1 (X.fldPair w) y := fun y hy =>
    (((𝒜.emb.contMDiff _).comp y (hu y hy)).of_le (by simp)).prodMk_space (contMDiffAt_fldA w hy)
  have hn : ∀ᶠ y in 𝓝[≠] e.pt, y ∉ (endSystem δ X.hB).pts := EndSystem.eventually_ne_notMem e.pt
  have h0t : (0 : ℂ) ∈ D.φ.target := by rw [← hφ.2.1]; exact D.φ.map_source hφ.1
  refine ⟨D.φ, hφ.holChart, hφ.1, hφ.2.1, hn.mono fun y hy => hF y hy, ?_⟩
  refine angBd_of_loop (k := 3) le_rfl ((endSystem δ X.hB).w_pos 0 e.pt) ?_ ((endLoop_smooth 𝒜 D _).of_le (by simp)) (fun t => ?_) (fun ℓ => ?_) ha
  · filter_upwards [hφ.tendsto_symm.eventually hn, nhdsWithin_le_nhds (D.φ.open_target.mem_nhds h0t)] with z h3 h4
    exact contMDiffAt_iff_contDiffAt.1 ((hF _ h3).comp z ((hφ.holChart.smooth_symm z h4).of_le (by simp)))
  · have h1 : (fun t => emC X.L (D.q (t + 1))) = fun t => emC X.L (D.q t) := funext fun t => by rw [D.end_.per]
    have h2 : deriv (fun t => emC X.L (D.q t)) (t + 1) = deriv (fun t => emC X.L (D.q t)) t := by
      rw [← deriv_comp_add_const, h1]
    simp only [endLoop, h2, D.end_.per]
  · have h1 := D.end_.u_cls (fun q => ℓ (emC X.L q, 0)) ((ℓ.comp (ContinuousLinearMap.inl ℝ _ _)).contDiff.contMDiff.comp 𝒜.emb.contMDiff) 3 0
    have h2 := (end_fldA 𝒜 w e D hD).clm (ℓ.comp (ContinuousLinearMap.inr ℝ (Fin X.N → ℝ) (ℝ × (Fin X.N → ℝ))))
    refine (h1.add h2).congr (s₁ := 0) fun p _ => ?_
    have h3 : ∀ (a a' : Fin X.N → ℝ) (b b' : ℝ × (Fin X.N → ℝ)), ℓ (a, 0) - ℓ (a', 0) + ℓ (0, b - b') = ℓ (a, b) - ℓ (a', b') := fun a a' b b' => by
      rw [← map_sub, ← map_add, ← map_sub]; congr 1; simp
    exact h3 _ _ _ _

/-- **Stokes' theorem for `(u, ξ_w)`**: there are no nodes, and `λ` vanishes along the limit loops. -/
theorem stokes_fldPair [Nonempty X.Srf.S] (𝒜 : Ambient J (emC X.L)) (hN : (NodedSurface.sigma X.Y).nodes = ∅) (hl : ∀ m, (bld X.hB).IsLevel δ m) (w : (ZSp δ X.hB X.N) 0) {A : AreaPrim ((Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ)))}
    (ha : ∀ (e : PEnd X.B) (D : PunctData (endSystem δ X.hB) J X.B.a X.B.u e.pt) t, A.lam (endLoop (X := X) (endConst (ZSp.par w) e) (fun t => emC X.L (D.q t)) t) (deriv (endLoop (X := X) (endConst (ZSp.par w) e) fun t => emC X.L (D.q t)) t) = 0) :
    SurfIntegrable X.Srf.conn (X.Srf.conn.areaHPull A (X.fldPair w)) ∧ X.Srf.conn.surfaceIntegral (X.Srf.conn.areaHPull A (X.fldPair w)) = 0 := by
  classical
  have hsm := Building.isSmoothCylMap hl
  have hfin : (endSystem δ X.hB).pts.Finite := (endSystem δ X.hB).finite_pts
  have hpts : ∀ x, x ∈ (endSystem δ X.hB).pts → x ∈ X.B.punct := fun x hx => ((mem_pts_iff X.hB).1 hx).elim id fun h => by
    obtain ⟨p, hp, -⟩ := h
    rw [hN] at hp; exact hp.elim
  have hS : ∀ y ∉ (endSystem δ X.hB).pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ))) 1 (X.fldPair w) y := fun y hy =>
    (((𝒜.emb.contMDiff _).comp y (hsm.smooth y hy).2).of_le (by simp)).prodMk_space (contMDiffAt_fldA w hy)
  have hE : ∀ x ∈ (endSystem δ X.hB).pts, TangentEnd X.Srf.conn A (X.fldPair w) x := fun x hx => by
    obtain ⟨e, rfl⟩ := PEnd.exists_pt (hpts x hx)
    obtain ⟨D, hD⟩ := exists_punctData_chart (hB := X.hB) X.𝓕.𝔅 hl e.pt_mem
    have h1 := angEnd_fldPair 𝒜 w e D hD (fun y hy => (hsm.smooth y hy).2) (ha e D)
    rw [zero_div, neg_zero] at h1
    exact h1.tangentEnd
  exact stokes_tangentEnds (X := X.Srf.conn) hfin.toFinset A (g := X.fldPair w) (fun x hx => hE x (hfin.mem_toFinset.1 hx)) fun x hx => hS x fun h => hx (hfin.mem_toFinset.2 h)

end ChartData

end SFT

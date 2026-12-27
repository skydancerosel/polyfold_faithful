import SFT.Building.FilledCollarPair
import SFT.Building.FilledCoreEnd
import SFT.Building.FilledFredholmPlus

/-!
# The estimate of the filled section on the core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

* `exists_pairPt`: every nodal point is an end of a neck, so the points of the ends which are not ends of necks are the free punctures.
* `coreFn_pair`: near the ends of the necks the cut-off function of the core is `0`.
* `filM_congr_end`: near a free puncture the values of the filled section depend only on the parameters and on the values of the section there; **`coreLocalAt_filN_end`**: the estimate near the free punctures, in the variables with shears.
* **`coreEstimate_filN`**: the estimate `CoreEstimate` for the filled section in the variables `(b, (c, x))`, on every level and for every `σ ≥ -3`.
* **`coreEstimates_of_matched`**: this holds at every building of all classes, for all necks `𝒯` matched with the readings, all maps `M`, all neck profiles `χ`, all sections `x₀` in all levels and all projections `Φ` as in `exists_neckProj`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) {χ : Pr X.B → ℝ → ℝ} (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (x₀ : ∀ m, secF 𝒜 h m)
  {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

/-! ## 1. The points of the ends -/

/-- **Every nodal point is an end of a neck.** -/
theorem exists_pairPt {x : X.Srf.S} (hx : x ∈ X.Srf.nodalPts) : ∃ q : Pr X.B × Bool, pairPt q = x := by
  obtain ⟨p, hp, hxp⟩ := hx
  by_cases hf : ∀ y ∈ p, y ∉ X.B.punct
  · let e : FloorNode X.B := ⟨p, hp, hf⟩
    have h1 : x ∈ s(nodeL e, nodeR e) := by rw [node_mk]; exact hxp
    rcases Sym2.mem_iff.1 h1 with h2 | h2
    · exact ⟨(.inr e, false), h2.symm⟩
    · exact ⟨(.inr e, true), h2.symm⟩
  · obtain ⟨y, hy⟩ := not_forall.1 hf
    obtain ⟨hy, hyp⟩ := Classical.not_imp.1 hy
    rw [not_not] at hyp
    have hyn : y ∈ X.Srf.nodalPts := ⟨p, hp, hy⟩
    -- the puncture `y` belongs to an interface pair, which is `p`
    have key : ∀ i : IfacePair X.B, y ∈ s(i.1.1, i.1.2) → ∃ q : Pr X.B × Bool, pairPt q = x := fun i hi => by
      have h1 : p = s(i.1.1, i.1.2) := X.Srf.disjoint p hp _ i.2.1 y hy hi
      rw [h1] at hxp
      rcases Sym2.mem_iff.1 hxp with h2 | h2
      · exact ⟨(.inl i, false), h2.symm⟩
      · exact ⟨(.inl i, true), h2.symm⟩
    rcases hyp with (h1 | ⟨z', h1⟩) | (h1 | ⟨z, h1⟩)
    · exact (Set.disjoint_left.1 X.hB.free_nodal (Or.inr h1) hyn).elim
    · exact key ⟨(y, z'), h1⟩ (Sym2.mem_mk_left _ _)
    · exact (Set.disjoint_left.1 X.hB.free_nodal (Or.inl (Or.inl h1)) hyn).elim
    · exact key ⟨(z, y), h1⟩ (Sym2.mem_mk_right _ _)

variable (𝒯) in
/-- **Near the ends of the necks the cut-off function of the core is `0`.** -/
theorem coreFn_pair {σ : ℝ} (hσ : 0 ≤ σ) (q : Pr X.B × Bool) : pairPt q ∉ tsupport ((pairSystem (h := h) 𝒯).coreFn σ) := by
  obtain ⟨j, b⟩ := q
  have hx : pairPt (j, b) ∈ (endSystem δ X.hB).pts := pairPt_mem_pts X (j, b)
  have h1 := (pairSystem (h := h) 𝒯).coreFn_const hσ (x := pairPt (j, b)) (by rw [EndSystem.free_pts]; exact hx)
  have hd := X.𝓕.𝔅.isDisk X.hB hx
  obtain ⟨s, hs⟩ := hd.hol.exists_polar_mem_nhds h1
  have h2 := hs (max s (σ + 1), 0) (le_max_left _ _)
  have h3 : (pairSystem (h := h) 𝒯).coreFn σ (X.Srf.polar (X.𝓕.𝔅.chart (pairPt (j, b))) (max s (σ + 1), 0)) = 0 := by
    have h4 := (pairSystem (h := h) 𝒯).coreFn_polar hσ j (!b) (p := (max s (σ + 1), 0)) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have h5 : ((pairSystem (h := h) 𝒯).𝓔 j).φ (!b) = X.𝓕.𝔅.chart (pairPt (j, b)) := by change X.𝓕.𝔅.chart (pairPt (j, !!b)) = _; rw [Bool.not_not]
    rw [h5, cutAt_one (le_max_right _ _), sub_self] at h4
    exact h4
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [h1] with y hy
  exact hy.trans (h2.symm.trans h3)

/-! ## 2. The free punctures -/

/-- **Near a free puncture the filled section depends only on the parameters and the values of the section there.** -/
theorem filM_congr_end {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)
    (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (m : ℕ) {y : X.Srf.S} (hx : y ∈ (endSystem δ X.hB).pts) (hn : y ∉ X.Srf.nodalPts) {O : Set X.Srf.S} (hO : O ∈ 𝓝 y) :
    ∃ U : Set X.Srf.S, IsOpen U ∧ y ∈ U ∧ ∃ ε > 0, ∀ᶠ b in 𝓝 (kPar₀ X), ∀ x x' : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m, ‖x‖ < ε → ‖x'‖ < ε → (kMap 𝒜 h Φ m (x.1.1, x.2)).1 = (kMap 𝒜 h Φ m (x'.1.1, x'.2)).1 →
      (∀ z ∈ O, z ∉ (endSystem δ X.hB).pts → sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m (x.1.1, x.2)).2 = sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m (x'.1.1, x'.2)).2) →
      ∀ z ∈ U, (mapBundle 𝒜 h).ev le_rfl m z (filM Φ f m b x) = (mapBundle 𝒜 h).ev le_rfl m z (filM Φ f m b x') := by
  obtain ⟨e, rfl⟩ := PEnd.exists_pt (((mem_pts_iff X.hB).1 hx).resolve_right hn)
  have hd := X.𝓕.𝔅.isDisk X.hB hx
  obtain ⟨T, hT, s₁, hs₁, ε, hε, hv⟩ := hf.value_end hΦ m e hn
  obtain ⟨c, R, hR⟩ := exists_endAff Φ hs m e
  obtain ⟨s, hsO⟩ := hd.hol.exists_polar_mem_nhds hO
  obtain ⟨U, hU, hxU, hUv⟩ := ev_eq_of_polar (mapBundle 𝒜 h) hx (max s₁ (max s 0 + 1))
  refine ⟨U, hU, hxU, ε, hε, hv.mono fun b hb x x' hxε hxε' e1 e2 => hUv m _ _ fun q hq hq1 _ => ⟨_, rfl, ?_⟩⟩
  have q1 : s₁ ≤ q.1 := (le_max_left _ _).trans hq1
  have q2 : max s 0 + 1 ≤ q.1 := (le_max_right _ _).trans hq1
  have k1 := hb x hxε q q1 _ (differentiableAt_endRd (Nat.le_succ 2) le_rfl hd (c + R x).2 (by rw [one_mul]; exact hq)) (hR x).2
  have k2 := hb x' hxε' q q1 _ (differentiableAt_endRd (Nat.le_succ 2) le_rfl hd (c + R x').2 (by rw [one_mul]; exact hq)) (hR x').2
  have k3 : endRd (endSystem δ X.hB) (Nat.le_succ 2) (X.𝓕.𝔅.chart e.pt) e.pt 1 (c + R x).2 =ᶠ[𝓝 q] endRd (endSystem δ X.hB) (Nat.le_succ 2) (X.𝓕.𝔅.chart e.pt) e.pt 1 (c + R x').2 := by
    have : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, max s 0 < q'.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [this] with q' hq'
    rw [(hR x).2, (hR x').2, e2 _ (hsO q' ((le_max_left _ _).trans hq'.le)) (hd.polar_notMem ((le_max_right _ _).trans hq'.le))]
  rw [e1, k3.fderiv_eq, k3.self_of_nhds, ← k2] at k1
  rw [k1]
  exact (EndBundle.antiForm_eq (B := mapBundle 𝒜 h) ((mapBundle 𝒜 h).ev_mem_forms _).1 (hd.polar_notMem hq) hd.hol (hd.polar_mem hq) (by rw [show X.𝓕.𝔅.chart e.pt (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q) = expPolar q from (X.𝓕.𝔅.chart e.pt).right_inv (hd.expPolar_mem hq)]; exact expPolar_ne q)).symm

variable (𝒯) in
/-- A puncture which is not a nodal point has a neighbourhood in which the shears change nothing. -/
lemma collar_nhds {y : X.Srf.S} (hx : y ∈ (endSystem δ X.hB).pts) (hn : y ∉ X.Srf.nodalPts) : (⋂ i, (collarSet (h := h) 𝒯 i)ᶜ) ∈ 𝓝 y := by
  have hr : ∀ i : IfacePair X.B, Real.exp (-2 * Real.pi * (((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ + 2)) ≤ 1 := fun i => by
    rw [Real.exp_le_one_iff]
    have := ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).one_le
    nlinarith [Real.pi_pos]
  have hcl : ∀ i, IsClosed (collarSet (h := h) 𝒯 i) := fun i => ((isCompact_closedBall _ _).image_of_continuousOn (((pairEnds X (.inl i)).φ false).continuousOn_symm.mono ((closedBall_subset_closedBall (hr i)).trans ((pairEnds X (.inl i)).disk false).target))).isClosed
  refine IsOpen.mem_nhds (isOpen_iInter_of_finite fun i => (hcl i).isOpen_compl) (mem_iInter.2 fun i hy => ?_)
  have h1 : y ∈ (X.𝓕.𝔅.chart (pairPt (.inl i, true))).symm '' closedBall 0 1 := image_mono (closedBall_subset_closedBall (hr i)) hy
  have hd := (X.𝓕.𝔅.isDisk X.hB hx).hol
  have h2 : y ∈ (X.𝓕.𝔅.chart y).symm '' closedBall 0 1 := ⟨X.𝓕.𝔅.chart y y, by rw [hd.2.1]; exact mem_closedBall_self zero_le_one, (X.𝓕.𝔅.chart y).left_inv hd.1⟩
  refine Set.disjoint_left.1 (X.𝓕.𝔅.disjoint_disc ((mem_pts_iff X.hB).1 (pairPt_mem_pts X (.inl i, true))) ((mem_pts_iff X.hB).1 hx) fun e => hn ?_) h1 h2
  rw [← e]; exact pairPt_nodal _

/-- A map which is strictly differentiable at `0`, in the variables without shears. -/
lemma contracts_strict_linN (m : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m → V} {N' : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] V} (hN : HasStrictFDerivAt N N' 0) :
    Contracts (fun b (x : CV X 𝒜 h × secF 𝒜 h m) => N (linN 𝒜 h m b x)) (fun _ => N'.comp (linNL 𝒜 h m)) (pv₀ X) := fun η hη => by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 (hN.isLittleO.def (show 0 < η / (‖linNL (X := X) 𝒜 h m‖ + 1) by positivity))
  have hc : Tendsto (fun q : ↥(pvQ X) × (CV X 𝒜 h × secF 𝒜 h m) => linN 𝒜 h m q.1 q.2) (𝓝 (pv₀ X, 0)) (𝓝 0) := by
    have := (continuous_linN 𝒜 h m).tendsto (pv₀ X, 0)
    rwa [linN_zero] at this
  obtain ⟨r', hr', h2⟩ := exists_ball_of_eventually (hc.eventually (Metric.ball_mem_nhds 0 hr))
  refine ⟨r', hr', h2.mono fun b hb x x' hx hx' => ?_⟩
  have l1 := h1 (y := (linN 𝒜 h m b x, linN 𝒜 h m b x')) (by rw [Prod.dist_eq]; exact max_lt (hb x hx) (hb x' hx'))
  have l2 : linN 𝒜 h m b x - linN 𝒜 h m b x' = linNL 𝒜 h m (x - x') := by rw [linN_eq m b x, linN_eq m b x', add_sub_add_left_eq_sub, ← map_sub]
  dsimp only at l1
  rw [l2] at l1
  refine l1.trans ?_
  calc η / (‖linNL (X := X) 𝒜 h m‖ + 1) * ‖linNL 𝒜 h m (x - x')‖ ≤ η / (‖linNL (X := X) 𝒜 h m‖ + 1) * ((‖linNL (X := X) 𝒜 h m‖ + 1) * ‖x - x'‖) := by
        gcongr
        exact ((linNL 𝒜 h m).le_opNorm _).trans (by gcongr; linarith)
    _ = η * ‖x - x'‖ := by field_simp

set_option maxHeartbeats 800000 in
include hχ in
/-- **The estimate near the free punctures**, in the variables with shears. -/
theorem coreLocalAt_filN_end {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)
    (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (m : ℕ) {y : X.Srf.S} (hx : y ∈ (endSystem δ X.hB).pts) (hn : y ∉ X.Srf.nodalPts) :
    CoreLocalAt (mapBundle 𝒜 h.free) le_rfl m (pv₀ X) (fun b (x : CV X 𝒜 h × secF 𝒜 h m) => filN M χ x₀ Φ f m b x) y := by
  obtain ⟨N, N', hN, U₁, u1, u2, ε₁, hε₁, he⟩ := hf.exists_end_map hΦ hs m hx hn
  obtain ⟨U₂, v1, v2, ε₂, hε₂, hc⟩ := filM_congr_end (C := C) hf hΦ hs m hx hn (collar_nhds (h := h) 𝒯 hx hn)
  obtain ⟨U₃, w3, w1, w2⟩ := _root_.mem_nhds_iff.1 (collar_nhds (h := h) 𝒯 hx hn)
  let I : ((mapBundle 𝒜 h).sp 2 le_rfl) m →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) m := (((mapBundle 𝒜 h).formsFree le_rfl m).symm : ((mapBundle 𝒜 h).sp 2 le_rfl) m →L[ℝ] ((mapBundle 𝒜 h).free.sp 2 le_rfl) m)
  have h1 := (contracts_strict_linN m hN).comp I (ContinuousLinearMap.id ℝ _)
  let A : CV X 𝒜 h × secF 𝒜 h m →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) m := I.comp (N'.comp (linNL 𝒜 h m))
  -- the variables are small
  have t1 := (tendsto_varN M hχ x₀ m).eventually (((continuous_snd.tendsto (kPar₀ X, (0 : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m))).eventually (Metric.ball_mem_nhds 0 hε₂)))
  have t2 : Tendsto (fun q : ↥(pvQ X) × (CV X 𝒜 h × secF 𝒜 h m) => linN 𝒜 h m q.1 q.2) (𝓝 (pv₀ X, 0)) (𝓝 0) := by
    have := (continuous_linN 𝒜 h m).tendsto (pv₀ X, 0)
    rwa [linN_zero] at this
  have t3 : Tendsto (kPV (X := X)) (𝓝 (pv₀ X)) (𝓝 (kPar₀ X)) := continuous_kPV.tendsto (pv₀ X)
  obtain ⟨ε, hε, hall⟩ := exists_ball_of_eventually (t1.and (t2.eventually (Metric.ball_mem_nhds 0 (lt_min hε₁ hε₂))))
  refine ⟨U₁ ∩ U₂ ∩ U₃, (u1.inter v1).inter w1, ⟨⟨u2, v2⟩, w2⟩, fun b x => I (N (linN 𝒜 h m b x)), fun _ => A.comp (ContinuousLinearMap.inl ℝ _ _), A.comp (ContinuousLinearMap.inr ℝ _ _), Fredholm.StrongAt.const _, ?_, ε, hε, ?_⟩
  · have e1 : (A.comp (ContinuousLinearMap.inl ℝ (CV X 𝒜 h) (secF 𝒜 h m))).coprod (A.comp (ContinuousLinearMap.inr ℝ (CV X 𝒜 h) (secF 𝒜 h m))) = A := ContinuousLinearMap.ext fun x => by
      change A (x.1, 0) + A (0, x.2) = A x
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    beta_reduce
    rw [e1]
    exact h1
  · filter_upwards [hall, t3.eventually he, t3.eventually hc] with b hb b1 b2 x hxε z hz
    obtain ⟨b3, b4⟩ := hb x hxε
    replace b3 : ‖varN M χ x₀ m b x‖ < ε₂ := mem_ball_zero_iff.1 b3
    replace b4 : ‖linN 𝒜 h m b x‖ < min ε₁ ε₂ := mem_ball_zero_iff.1 b4
    by_cases hzW : z ∈ (endSystem δ X.hB).pts
    · have hz' : z ∈ (endSystem δ X.hB).free.pts := by rw [EndSystem.free_pts]; exact hzW
      exact (ev_of_pt (B := mapBundle 𝒜 h.free) hz').trans (ev_of_pt (B := mapBundle 𝒜 h.free) hz').symm
    · have hfree : ∀ z ∈ ⋂ i, (collarSet (h := h) 𝒯 i)ᶜ, z ∉ (endSystem δ X.hB).pts → z ∈ shearFree (h := h) 𝒯 := fun z a1 a2 => ⟨a2, a1⟩
      have k1 := b2 (varN M χ x₀ m b x) (linN 𝒜 h m b x) b3 (b4.trans_le (min_le_right _ _)) (by rw [kMap_varN M χ x₀ hΦ m b x]; exact add_zero _)
        (fun z a1 a2 => (sev_kMap_varN M x₀ hΦ m b x z).trans (by rw [sev_dSh_free M hχ x₀ m x.1 x.2 (hfree z a1 a2), add_zero])) z hz.1.2
      have k2 := b1 (linN 𝒜 h m b x) (b4.trans_le (min_le_left _ _)) z hz.1.1
      exact ((ev_formShear_free M hχ m x.1 _ (hfree z (w3 hz.2) hzW)).trans (ev_formsFree_symm m _ z)).trans ((k1.trans k2).trans (ev_formsFree_symm m _ z).symm)

/-! ## 3. The estimate on the core -/

include hχ in
/-- **The estimate on the core.** Let `f` be the filled section near a building whose map is of all classes, `𝒯` trivializations of the necks matched with the readings, `χ` shear profiles, `x₀` a section in all levels, and `Φ` a projection onto the good coordinates which keeps the parameters and the
values near the ends (`exists_neckProj`). Then the filled section in the variables `(b, (c, x))` has the estimate `CoreEstimate` on every level, for every `σ ≥ -3`. -/
theorem coreEstimate_filN {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth)
    (hM : ∀ j, Matched C j (𝒯 j)) (hx₀ : ∀ m, (sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (x₀ m) = x₀ 0) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)
    (hp : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ) (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) {σ : ℝ} (hσ : -3 ≤ σ) (m : ℕ) :
    (pairSystem (h := h) 𝒯).CoreEstimate (hℓ := le_rfl) (mapBundle 𝒜 h).isMatched_free (pv₀ X) σ m (filN M χ x₀ Φ f m) := by
  refine (pairSystem (h := h) 𝒯).coreEstimate_of_local (mapBundle 𝒜 h).isMatched_free fun y hy => ?_
  by_cases hyW : y ∈ (endSystem δ X.hB).pts
  · refine coreLocalAt_filN_end M hχ x₀ hf hΦ hs m hyW fun hn => ?_
    obtain ⟨q, rfl⟩ := exists_pairPt hn
    exact coreFn_pair (h := h) 𝒯 (by linarith) q hy
  by_cases hfr : y ∈ shearFree (h := h) 𝒯
  · by_cases ho : y ∈ offDiscs X
    · obtain ⟨φ, c, hφ, hys, h0⟩ := exists_chart_ne (endSystem δ X.hB) hyW
      exact coreLocalAt_filN_free M hχ x₀ hΦ m hφ hys h0 (valueAt_off M hχ x₀ hf hΦ m hφ ho hys) hfr
    · obtain ⟨q₀, hq, hyq⟩ : ∃ q₀ ∈ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.chart q₀).symm '' closedBall 0 1 := by
        by_contra hne
        exact ho fun x hx hyx => hne ⟨x, hx, hyx⟩
      have hd := X.𝓕.𝔅.isDisk X.hB hq
      obtain ⟨p, hp0, rfl⟩ := hd.exists_polar hyq fun e => hyW (e ▸ hq)
      exact coreLocalAt_filN_free M hχ x₀ hΦ m hd.hol (hd.polar_mem hp0) (by rw [show X.𝓕.𝔅.chart q₀ (X.Srf.polar (X.𝓕.𝔅.chart q₀) p) = expPolar p from (X.𝓕.𝔅.chart q₀).right_inv (hd.expPolar_mem hp0)]; exact expPolar_ne p) (valueAt_disc M hχ x₀ hf hM hΦ hp hv m hq hp0) hfr
  · obtain ⟨i, hi⟩ : ∃ i, y ∈ collarSet (h := h) 𝒯 i := by
      by_contra hne
      exact hfr ⟨hyW, mem_iInter.2 fun i hi => hne ⟨i, hi⟩⟩
    have hd := (pairEnds X (.inl i)).disk false
    obtain ⟨p, hp1, rfl⟩ := exists_polar_image _ hi fun e => hyW (by
      have h1 : ((pairEnds X (.inl i)).φ false).symm 0 = (pairEnds X (.inl i)).x false := by
        rw [← hd.hol.2.1, ((pairEnds X (.inl i)).φ false).left_inv hd.hol.1]
      rw [e, h1]; exact pairPt_mem_pts X (.inl i, true))
    have h1 := ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).one_le
    exact coreLocalAt_filN_pair M hχ x₀ hx₀ hv m i (by linarith) (by linarith) (valueAt_disc M hχ x₀ hf hM hΦ hp hv m (q₀ := pairPt (.inl i, true)) (pairPt_mem_pts X _) (by linarith))

/-- **The estimates on the core at a building of all classes**, for all necks which are matched with the readings, with the same `σ₀` for all levels. -/
theorem coreEstimates_of_matched {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsReadSection Fc D f W s₂)
    (𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))) (hM : ∀ j, Matched C j (𝒯 j))
    (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j))
    (χ : Pr X.B → ℝ → ℝ) (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (x₀ : ∀ m, secF 𝒜 h m) (hx₀ : ∀ m, (sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).incl m (x₀ (m + 1)) = x₀ m)
    (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (hp : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ)
    (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ m, (pairSystem (h := h) 𝒯).CoreEstimate (hℓ := le_rfl) (mapBundle 𝒜 h).isMatched_free (pv₀ X) σ m (filN M χ x₀ Φ f m) := by
  refine ⟨-3, fun σ hσ m => coreEstimate_filN M hχ x₀ hf (rest_smooth hB) hM (fun m => ?_) hΦ hp hv hσ m⟩
  induction m with
  | zero => rfl
  | succ m ih => exact (congrArg _ (hx₀ m)).trans ih

end SFT.Filler

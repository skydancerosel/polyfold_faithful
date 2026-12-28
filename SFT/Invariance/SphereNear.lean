import SFT.Invariance.SphereChartMap

/-!
# Maps near a constant on an open and closed set

The map `u` of a building has the area `0` on an open and closed set without punctures, if its values there lie in a small neighbourhood of a point `q`. If the map of a building is changed on an open and closed set without punctures and nodal points, whose components are stable, then the new data are a building if the new map is regular and has areas `≥ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n}

/-- **A neighbourhood of a point can be contracted to the point.** -/
theorem exists_contraction (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] (q : Q) : ∃ V : Set Q, IsOpen V ∧ q ∈ V ∧ ∃ c : unitInterval → Q → Q, ContinuousOn (uncurry c) (univ ×ˢ V) ∧ (∀ x ∈ V, c 0 x = x) ∧ ∀ x, c 1 x = q := by
  let e := chartAt E q
  have hq : q ∈ e.source := mem_chart_source E q
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 e.open_target (e q) (e.map_source hq)
  refine ⟨e.source ∩ e ⁻¹' ball (e q) r, e.isOpen_inter_preimage isOpen_ball, ⟨hq, mem_ball_self hr⟩, fun t x => e.symm ((1 - (t : ℝ)) • e x + (t : ℝ) • e q), ?_, fun x hx => ?_, fun x => ?_⟩
  · refine e.continuousOn_symm.comp (f := fun p : unitInterval × Q => (1 - (p.1 : ℝ)) • e p.2 + (p.1 : ℝ) • e q) ?_ fun p hp => hb ?_
    · have h1 : ContinuousOn (fun p : unitInterval × Q => e p.2) (univ ×ˢ (e.source ∩ e ⁻¹' ball (e q) r)) := e.continuousOn.comp continuousOn_snd fun p hp => hp.2.1
      have h2 : Continuous fun p : unitInterval × Q => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      exact ((continuousOn_const.sub h2.continuousOn).smul h1).add (h2.continuousOn.smul continuousOn_const)
    · exact (convex_ball (e q) r) hp.2.2 (mem_ball_self hr) (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  · simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, one_smul, zero_smul, add_zero]
    exact e.left_inv hx.1
  · simp only [show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, zero_smul, one_smul, zero_add]
    exact e.left_inv hq

/-- **The area is `0` on an open and closed set without punctures which is mapped near a point.** -/
theorem exists_integral_eq_zero_near [T2Space Q] [CompactSpace Q] (H : StableHamiltonian E Q n) (q : Q) : ∃ V : Set Q, IsOpen V ∧ q ∈ V ∧
    ∀ {X : NodedSurface} {P N : Set X.S} {u : X.S → Q}, IsEndMap H X 3 P N u → ∀ {C : Set X.S}, IsClopen C → (∀ x ∈ C, x ∉ P) → (∀ x ∈ C, u x ∈ V) →
      X.surfaceIntegral (C.indicator (pullOm H.om u)) = 0 := by
  obtain ⟨V, hV, hq, c, h1, h2, h3⟩ := exists_contraction E q
  refine ⟨V, hV, hq, fun {X P N u} hu {C} hC hP hCV => ?_⟩
  have h4 : P ∩ C = ∅ := eq_empty_of_forall_notMem fun x hx => hP x hx.2 hx.1
  have h5 := hu.cutMap hC (q₀ := q)
  rw [h4] at h5
  have h6 : IsEndMap H X 3 ∅ ∅ (fun _ : X.S => q) := ⟨finite_empty, finite_empty, fun _ _ _ => contMDiffAt_const, fun _ _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩
  have hdi : C \ P = C := sdiff_eq_left.2 (disjoint_left.2 hP)
  have hc : ContinuousOn (uncurry fun t x => c t (u x)) (univ ×ˢ (C \ P)) := by
    have h7 : ContinuousOn (fun p : unitInterval × X.S => (p.1, u p.2)) (univ ×ˢ (C \ P)) :=
      continuousOn_fst.prodMk (ContinuousOn.comp (g := u) (t := C \ P) (fun x hx => (hu.continuousAt hx.2).continuousWithinAt) continuousOn_snd fun p hp => hp.2)
    exact h1.comp h7 fun p hp => ⟨mem_univ _, hCV _ hp.2.1⟩
  have h8 := continuousOn_cutMap hC hc q
  rw [h4] at h8
  rw [← pullOm_cutMap hC (q₀ := q)]
  refine (integral_eq_of_orbit_homotopy_univ (h := fun t => cutMap C q fun x => c t (u x)) le_rfl h5 h6 h8 (fun _ h => absurd h (notMem_empty _)) (fun z _ => ?_) fun z _ => ?_).trans ?_
  · by_cases hz : z ∈ C
    · simp only [cutMap, if_pos hz]; exact h2 _ (hCV z hz)
    · simp only [cutMap, if_neg hz]
  · by_cases hz : z ∈ C
    · simp only [cutMap, if_pos hz]; exact h3 _
    · simp only [cutMap, if_neg hz]
  · rcases isEmpty_or_nonempty X.S with hX | hX
    · exact NodedSurface.surfaceIntegral_of_isEmpty hX _
    · rw [show pullOm H.om (fun _ : X.S => q) = fun _ => 0 from funext fun y => pullOm_eq_zero mfderiv_const]
      exact surfaceIntegral_zero (X := X.conn)

namespace BuildingData

variable {X : NodedSurface} {D B' : BuildingData H X} {C : Set X.S} {a' : X.S → ℝ} {u' : X.S → Q}

theorem isTrivialCyl_withMaps (hC : IsClopen C) (hP : ∀ y ∈ C, y ∉ D.punct) (hoff : ∀ y ∉ C, u' y = D.u y) (x : X.S) : (D.withMaps a' u').IsTrivialCyl x ↔ D.IsTrivialCyl x := by
  have key : ∀ {a₁ : X.S → ℝ} {u₁ : X.S → Q} {a₂ : X.S → ℝ} {u₂ : X.S → Q}, (∀ y ∉ C, u₂ y = u₁ y) → (D.withMaps a₁ u₁).IsTrivialCyl x → (D.withMaps a₂ u₂).IsTrivialCyl x := fun {a₁ u₁ a₂ u₂} hu h => by
    obtain ⟨h0, z, hz, z', hz', h1, h2, h3, P, h4, γ, hγ, g, hh, θ, θ', c1, c2, c3, c4, c5, c6⟩ := h
    refine ⟨h0, z, hz, z', hz', h1, h2, h3, P, h4, γ, hγ, g, hh, θ, θ', c1, c2, c3, fun p => ?_, c5, c6⟩
    rw [c4 p]
    refine (hu _ fun hy => ?_).symm
    have h5 : connectedComponent x ⊆ C := connectedComponent_eq (g p).2.1 ▸ hC.connectedComponent_subset hy
    exact hP z (h5 (h2.symm.subset (Or.inl rfl)).2) (Or.inl hz)
  exact ⟨key (a₂ := D.a) (u₂ := D.u) fun y hy => (hoff y hy).symm, key (a₁ := D.a) (u₁ := D.u) hoff⟩

/-- **The data with another map on `C` are a building**, if the new map is regular and has areas `≥ 0` on `C`. -/
theorem IsBuilding.withMaps {k : ℕ} {δ : OrbitsStar H → ℝ} (h : D.IsBuilding k δ) (hr : (D.withMaps a' u').IsRegular k δ) (hC : IsClopen C) (hP : ∀ y ∈ C, y ∉ D.punct)
    (hoff : ∀ y ∉ C, u' y = D.u y) (har : ∀ x ∈ C, 0 ≤ (D.withMaps a' u').area x) (hS : ∀ y ∈ C, ¬ D.IsUnstable y) : (D.withMaps a' u').IsBuilding k δ := by
  have hn : ∀ y ∈ D.punct, y ∉ C := fun y h1 h2 => hP y h2 h1
  have hnear : ∀ y ∉ C, ∀ᶠ z in 𝓝 y, u' z = D.u z := fun y hy => Filter.mem_of_superset (hC.compl.isOpen.mem_nhds hy) hoff
  have har' : ∀ x ∉ C, (D.withMaps a' u').area x = D.area x := fun x hx => by
    have h1 : Disjoint (connectedComponent x) C := disjoint_left.2 fun y hy hyC => hx (hC.connectedComponent_subset hyC (connectedComponent_eq hy ▸ mem_connectedComponent))
    refine congrArg X.surfaceIntegral (funext fun y => ?_)
    by_cases hy : y ∈ connectedComponent x
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      exact pullOm_congr (hnear y (disjoint_left.1 h1 hy))
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
  have hs : (D.withMaps a' u').IsShape := by
    have g := h.isShape
    exact ⟨g.finite_neg, g.finite_mark, g.finite_pos, g.neg_mark, g.neg_pos, g.mark_pos, g.free_nodal, g.floor_const, g.floor_le, g.floor_surj, g.floor_node, g.floor_neg, g.floor_pos, g.orbit_none, g.orbit_iface, g.angle_iface, g.angle_empty⟩
  refine hs.isBuilding hr.continuousOn_a hr.continuousOn_u hr.regular hr.nodal hr.end_pos hr.end_neg (fun z z' v hv => ?_) (fun x => ?_) (fun x hx hu => ?_) fun i hi => ?_
  · have hz : D.IsIface z z' := by
      by_contra h1
      have h2 : v ∈ D.angle z z' := hv
      rw [h.angle_empty z z' h1] at h2; exact h2
    obtain ⟨p, h1, h2⟩ := h.angle_match z z' v hv
    exact ⟨p, h1.congr_near (nhdsWithin_le_nhds (hnear _ (hn z (Or.inl (Or.inr ⟨z', hz⟩))))), h2.congr_near (nhdsWithin_le_nhds (hnear _ (hn z' (Or.inr (Or.inr ⟨z, hz⟩)))))⟩
  · by_cases hxC : x ∈ C
    · exact har x hxC
    · rw [har' x hxC]; exact h.area_nonneg x
  · by_cases hxC : x ∈ C
    · exact absurd hu (hS x hxC)
    · rw [har' x hxC]; exact h.stable x (fun h1 => hx ((isTrivialCyl_withMaps hC hP hoff x).2 h1)) hu
  · obtain ⟨x, h1, h2⟩ := h.nontrivial i hi
    exact ⟨x, h1, fun h3 => h2 ((isTrivialCyl_withMaps hC hP hoff x).1 h3)⟩

end BuildingData

end SFT

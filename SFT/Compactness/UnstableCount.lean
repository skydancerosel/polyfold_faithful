import SFT.Compactness.BuildingCylinders
import SFT.Compactness.MembersBound
import SFT.Building.MarksStable

/-!
# The number of the components of a building of bounded energy

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), the beginning of Section 10.1.

Let `T` be the points of `exists_points_cylinder_decay` for a building of energy at most `Λ`.  A sphere with at most two special points which avoids `T` is a holomorphic cylinder over `ℝ`.  On the part `(-m, m)` the area at distance at least `m/2` from the ends is at most `A e^{-ν m/2}`.
With `m → ∞` the area of the sphere is `0`.  So each component with positive area which is a sphere with at most two special points has a point of `T`, and the number of these components is bounded.  A component without special points is the whole surface, since the noded surface is connected.  With
`exists_members_bound` this gives a bound for the number of all components, which depends on `J`, the genus, the number of the marked points, the energy and the height only.

* `BuildingData.IsCurveBuilding.areaMeasure_clopen`: the area measure of an open and closed set.
* `BuildingData.IsCurveBuilding.area_eq_zero_of_cylinder`: the argument for a sphere.
* **`exists_unstableArea_bound`**: the bound for the number of the components which are not stable and have positive area.
* **`exists_components_bound`**: the bounds for the numbers of the components, the nodes and the punctures, and for the periods.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Compactness

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {X : NodedSurface} {B : BuildingData H X}

/-! ## 1. The area of a component as a measure -/

namespace BuildingData

section Measure

variable [MeasurableSpace X.S] [BorelSpace X.S]

/-- The measure of a form which is cut off to an open and closed set. -/
theorem _root_.SFT.Compactness.formMeasure_indicator {m : ℕ} {Y : NodalSurface m} [MeasurableSpace Y.S] [BorelSpace Y.S] (σ : Y.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) {W : Set Y.S} (hW : MeasurableSet W) :
    formMeasure Y (W.indicator σ) univ = formMeasure Y σ W := by
  classical
  rw [formMeasure_apply _ MeasurableSet.univ, formMeasure_apply _ hW]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) i
  have hc : ContinuousOn (Y.areaPt i) (extChartAt 𝓘(ℝ, E2) i).target := continuousOn_extChartAt_symm i
  have hm : MeasurableSet (Y.areaPt i ⁻¹' W ∩ (extChartAt 𝓘(ℝ, E2) i).target) := by
    rw [inter_comm]
    have h1 := (MeasurableEmbedding.subtype_coe hTo.measurableSet).measurableSet_image' ((continuousOn_iff_continuous_domRestrict.1 hc).measurable hW)
    convert h1 using 1
    ext y
    simp [and_comm]
  rw [preimage_univ, univ_inter, ← inter_eq_self_of_subset_left (inter_subset_right : Y.areaPt i ⁻¹' W ∩ (extChartAt 𝓘(ℝ, E2) i).target ⊆ (extChartAt 𝓘(ℝ, E2) i).target), ← setLIntegral_indicator hm]
  refine setLIntegral_congr_fun hTo.measurableSet fun y hy => ?_
  by_cases h : Y.areaPt i y ∈ W
  · rw [indicator_of_mem (show y ∈ _ ∩ _ from ⟨h, hy⟩)]
    simp only [NodalSurface.areaDens, indicator_of_mem h]
  · rw [indicator_of_notMem (show y ∉ Y.areaPt i ⁻¹' W ∩ _ from fun h' => h h'.1)]
    simp only [NodalSurface.areaDens, indicator_of_notMem h, smul_zero, _root_.zero_apply, mul_zero, ENNReal.ofReal_zero]

/-- **The measure of an open and closed set** is its `ω`-area. -/
theorem IsCurveBuilding.areaMeasure_clopen (h : B.IsCurveBuilding J) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hne : Nonempty X.S) {W : Set X.S} (hW : IsClopen W) : B.areaMeasure W = ENNReal.ofReal (B.partArea W) := by
  obtain ⟨δ⟩ := exists_weightSequence J hN
  have hi : SurfIntegrable X.conn (W.indicator (pullOm H.om B.u)) := ((h.isEndMap hn δ).integrable le_rfl hne).indicator hW
  have p1 : ∀ (y : X.S) (a : E2), W.indicator (pullOm H.om B.u) y a a = 0 := fun y a => by
    by_cases hy : y ∈ W
    · rw [indicator_of_mem hy]; exact pullOm_self _
    · rw [indicator_of_notMem hy]; rfl
  have p2 : ∀ z ∉ B.punct, ∀ v : E2, 0 ≤ W.indicator (pullOm H.om B.u) z v (X.j.J z v) := fun z hz v => by
    by_cases hy : z ∈ W
    · rw [indicator_of_mem hy]; exact om_nonneg_of_hol (h.hol z hz v)
    · rw [indicator_of_notMem hy]; exact le_rfl
  have q1 := formMeasure_indicator (Y := X.conn) (pullOm H.om B.u) (W := W) hW.isOpen.measurableSet
  have q2 := formMeasure_univ (X := X.conn) (N := B.punct) p1 h.finite_punct p2 hi
  exact (areaMeasure_apply hne W).trans (q1.symm.trans q2)

/-! ## 2. Spheres which avoid the points -/

/-- The chart `s⁻¹ φ` moves the polar coordinates by `m`, for `s = e^{2π m}`. -/
theorem polar_scaleChart (φ : OpenPartialHomeomorph X.S ℂ) (m : ℝ) (hs : ((Real.exp (2 * Real.pi * m) : ℝ) : ℂ) ≠ 0) (p : ℝ × ℝ) : X.polar (General.scaleChart φ _ hs) p = X.polar φ (p.1 - m, p.2) := by
  refine (General.scaleChart_symm hs _).trans (congrArg φ.symm ?_)
  rw [expPolar, expPolar, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **A sphere on which the area decays from the ends of all long cylinders has no area.** -/
theorem IsCurveBuilding.area_eq_zero_of_cylinder (h : B.IsCurveBuilding J) (hn : 2 ≤ n) (hN : H.IsNondegenerate) {T : Finset X.S} {L ν A : ℝ} (hL : 0 < L) (hν : 0 < ν)
    (key : ∀ (z : X.S) (φ : OpenPartialHomeomorph X.S ℂ), X.IsHolChart φ z → ∀ R : ℝ, 2 * L ≤ R → (∀ p : ℝ × ℝ, expPolar p ∈ φ.target ∧ X.polar φ p ∉ B.special ∧ X.polar φ p ∉ T) →
      ∀ s, L ≤ s → ∫⁻ p in {p : ℝ × ℝ | s < p.1 ∧ p.1 < R - s ∧ p.2 ∈ Ioc (0 : ℝ) 1}, ENNReal.ofReal |cylOm H (fun p => B.u (X.polar φ p)) p| ≤ ENNReal.ofReal (A * Real.exp (-(ν * s))))
    {x : X.S} (hs : SimplyConnectedSpace (connectedComponent x)) (h2 : (B.special ∩ connectedComponent x).ncard ≤ 2) (hT : ∀ y ∈ connectedComponent x, y ∉ T) : B.area x = 0 := by
  have hloc : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hne : Nonempty X.S := ⟨x⟩
  obtain ⟨z, z', hne', hz, hz', hP⟩ : ∃ z z' : X.S, z ≠ z' ∧ z ∈ connectedComponent x ∧ z' ∈ connectedComponent x ∧ B.special ∩ connectedComponent x ⊆ {z, z'} := by
    obtain ⟨z, z', h3, h4, h5, h6⟩ := exists_pair_avoiding (X := X.conn) (p := x) (F := ∅) (h.finite_special.subset inter_subset_left) h2 inter_subset_right finite_empty (disjoint_empty _)
    exact ⟨z, z', h3, h4.1, h5.1, h6⟩
  have hC : connectedComponent z = connectedComponent x := (connectedComponent_eq hz).symm
  obtain ⟨φ, φ', hc⟩ := X.exists_cylCoord (z := z) (z' := z') (hC ▸ hs) (hC ▸ hz') hne'
  have hmem : ∀ p, X.polar φ p ∈ connectedComponent x ∧ X.polar φ p ≠ z ∧ X.polar φ p ≠ z' := fun p => by
    have ht : expPolar p ∈ φ.target := hc.target ▸ mem_univ _
    have h3 : X.polar φ p ∈ φ.source := φ.map_target ht
    refine ⟨?_, fun h4 => expPolar_ne_zero p ?_, fun h4 => ?_⟩
    · have h5 := h3; rw [hc.source, hC] at h5; exact h5.1
    · rw [← φ.right_inv ht, ← hc.pos.2.1]; exact congrArg φ h4
    · have h5 := h3; rw [hc.source] at h5; exact h5.2 h4
  have hav : ∀ p, X.polar φ p ∉ B.special ∧ X.polar φ p ∉ T := fun p =>
    ⟨fun h3 => (hP ⟨h3, (hmem p).1⟩).elim (hmem p).2.1 (hmem p).2.2, hT _ (hmem p).1⟩
  have hφ : HolChart X.j φ := ⟨hc.pos.smooth, hc.pos.smooth_symm, fun y hy => (hc.pos.2.2 y hy).2⟩
  -- the parts `(-k, k)`
  set V : ℝ → Set X.S := fun k => X.polar φ '' (Ioo (-k) k ×ˢ univ) with hV
  have hVm : Monotone V := fun k k' hk => image_mono (prod_mono (Ioo_subset_Ioo (neg_le_neg hk) hk) subset_rfl)
  have hbd : ∀ k : ℝ, L ≤ k → B.areaMeasure (V k) ≤ ENNReal.ofReal (A * Real.exp (-(ν * k))) := fun k hk => by
    have hs0 : ((Real.exp (2 * Real.pi * (2 * k)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    set ψ := General.scaleChart φ _ hs0 with hψ
    have hψs : ψ.source = φ.source := General.scaleChart_source hs0
    have hψt : ∀ w, w ∈ ψ.target := fun w => (General.mem_scaleChart_target hs0).2 (hc.target ▸ mem_univ _)
    have hψp : ∀ p, X.polar ψ p = X.polar φ (p.1 - 2 * k, p.2) := polar_scaleChart φ (2 * k) hs0
    have hψh : HolChart X.j ψ := by
      refine SFT.Compactness.HolChart.trans_plane hφ (fun w _ => ?_) fun w _ => ?_
      · exact (contDiff_const.mul contDiff_id).contDiffAt
      · have e : ⇑(Homeomorph.mulLeft₀ ((Real.exp (2 * Real.pi * (2 * k)) : ℝ) : ℂ)⁻¹ (inv_ne_zero hs0)).toOpenPartialHomeomorph.symm = fun w => ((Real.exp (2 * Real.pi * (2 * k)) : ℝ) : ℂ) * w := funext fun w => by
          change (Homeomorph.mulLeft₀ _ _).symm w = _
          rw [Homeomorph.mulLeft₀_symm_apply, inv_inv]
        rw [e]
        exact (contDiff_const.mul contDiff_id).contDiffAt
    have hψc : X.IsHolChart ψ z := by
      refine ⟨hψs ▸ hc.pos.1, ?_, fun y hy => ⟨(hψh.smooth y hy).mdifferentiableAt (by simp), hψh.holo y hy⟩⟩
      change _ * φ z = 0
      rw [hc.pos.2.1, mul_zero]
    have h3 := key z ψ hψc (4 * k) (by linarith) (fun p => ⟨hψt _, by rw [hψp]; exact hav _⟩) k hk
    have e1 : V k = X.polar ψ '' (Ioo k (3 * k) ×ˢ univ) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1 + 2 * k, p.2), ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩, by rw [hψp, add_sub_cancel_right]⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1 - 2 * k, p.2), ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩, (hψp p).symm⟩
    rw [e1, h.areaMeasure_polar hψh measurableSet_Ioo fun p _ => ⟨hψt _, fun h4 => by rw [hψp] at h4; exact (hav _).1 (BuildingData.punct_subset_special h4)⟩]
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (le_trans (le_of_eq ?_) h3)
    congr 2
    ext p
    simp only [mem_prod, mem_Ioo, mem_ofPred_eq, and_assoc]
    rw [show 4 * k - k = 3 * k by ring]
  have hzero : ∀ k, B.areaMeasure (V k) = 0 := fun k => by
    have h3 : Tendsto (fun m : ℝ => ENNReal.ofReal (A * Real.exp (-(ν * m)))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun m : ℝ => A * Real.exp (-(ν * m))) atTop (𝓝 (A * 0)) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hν)).const_mul A
      rw [mul_zero] at h4
      simpa using ENNReal.tendsto_ofReal h4
    refine le_antisymm (ge_of_tendsto h3 ?_) zero_le
    filter_upwards [eventually_ge_atTop (max k L)] with m hm
    exact (measure_mono (hVm ((le_max_left _ _).trans hm))).trans (hbd m ((le_max_right _ _).trans hm))
  -- the component
  have hcov : connectedComponent x ⊆ {z} ∪ {z'} ∪ ⋃ k : ℕ, V k := fun y hy => by
    by_cases h1 : y = z
    · exact Or.inl (Or.inl h1)
    by_cases h3 : y = z'
    · exact Or.inl (Or.inr h3)
    have hys : y ∈ φ.source := by rw [hc.source, hC]; exact ⟨hy, h3⟩
    have h0 : φ y ≠ 0 := fun h4 => h1 (φ.injOn hys hc.pos.1 (h4.trans hc.pos.2.1.symm))
    obtain ⟨p, hp⟩ := exists_expPolar h0
    obtain ⟨k, hk⟩ := exists_nat_gt |p.1|
    refine Or.inr (mem_iUnion.2 ⟨k, p, ⟨abs_lt.1 hk, mem_univ _⟩, ?_⟩)
    change φ.symm (expPolar p) = y
    rw [hp, φ.left_inv hys]
  have h3 : B.areaMeasure (connectedComponent x) = 0 := by
    refine measure_mono_null hcov (measure_union_null (measure_union_null (measure_singleton _) (measure_singleton _)) (measure_iUnion_null fun k => hzero k))
  rw [h.areaMeasure_clopen hn hN hne isClopen_connectedComponent, ENNReal.ofReal_eq_zero] at h3
  exact le_antisymm h3 (h.area_nonneg x)

end Measure

/-! ## 3. The count -/

/-- **A component without special points is the whole surface**, if the noded surface is connected. -/
theorem mem_component_of_genera {g : ℤ} (hg : X.genera = {g}) {x : X.S} (h : B.special ∩ connectedComponent x = ∅) (y : X.S) : y ∈ connectedComponent x := by
  have hloc : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have h1 : Subsingleton X.PieceIdx := by
    have h2 : X.genera.card = 1 := by rw [hg]; rfl
    rw [Building.genera_card, Nat.card_eq_one_iff_unique] at h2
    exact h2.1
  exact NodedSurface.mem_of_pieceOf_eq isClopen_connectedComponent (fun a b hab ha => (notMem_empty a (h ▸ ⟨Or.inr ⟨_, hab, Sym2.mem_mk_left _ _⟩, ha⟩)).elim) (Subsingleton.elim (X.pieceOf x) (X.pieceOf y)) mem_connectedComponent

end BuildingData

/-- **The number of the components which are not stable and have positive area** is bounded for the connected holomorphic buildings of energy at most `Λ`. -/
theorem exists_unstableArea_bound (hn : 2 ≤ n) (hN : H.IsNondegenerate) (J : H.CompatibleJ) (Λ : ℝ) : ∃ M : ℕ, ∀ (X : NodedSurface) (B : BuildingData H X) (g : ℤ), B.IsCurveBuilding J → X.genera = {g} → B.EnergyLE Λ → B.unstableArea.ncard ≤ M := by
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  have hΦ : IsProperEmbedding E e := IsProperEmbedding.of_compactSpace he he'.injective he''
  obtain ⟨δ⟩ := exists_weightSequence J hN
  obtain ⟨K, _, L, ν, _, M, A, hL, hν, _, _, key⟩ := exists_points_cylinder_decay J hn hN hΦ (δ.δ 0) one_pos (by linarith [Real.pi_gt_three]) Λ
  refine ⟨K + 1, fun X B g h hg hΛ => ?_⟩
  classical
  let _ : MeasurableSpace X.S := borel X.S
  have : BorelSpace X.S := ⟨rfl⟩
  have hloc : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  obtain ⟨T, hT, -, -, hcyl⟩ := key X B h hΛ
  by_cases h0 : ∃ c ∈ B.unstableArea, B.special ∩ connectedComponent (c.out : X.S) = ∅
  · obtain ⟨c, -, hc⟩ := h0
    have h1 : B.unstableArea ⊆ {c} := fun c' _ => by
      rw [mem_singleton_iff, ← mk_out c, ← mk_out c']
      exact ConnectedComponents.coe_eq_coe'.2 (BuildingData.mem_component_of_genera hg hc _)
    exact (ncard_le_ncard h1 (finite_singleton c)).trans (by rw [ncard_singleton]; omega)
  · push Not at h0
    have h1 : B.unstableArea ⊆ (fun x : X.S => ConnectedComponents.mk x) '' T := fun c hc => by
      have h2 := hc.1.resolve_right fun h3 => (h0 c hc).ne_empty h3.2
      by_contra h3
      refine hc.2.ne' (h.area_eq_zero_of_cylinder hn hN (T := T) (L := L) (A := A 0) hL hν (fun z φ hφ R hR hav s hs => ?_) h2.1 h2.2 fun y hy hyT => h3 ⟨y, hyT, (ConnectedComponents.coe_eq_coe'.2 hy).trans (mk_out c)⟩)
      have h4 := (hcyl z φ hφ 0 True R (fun _ => by linarith) fun p _ => hav p).2 s (by linarith)
      simpa only [true_imp_iff] using h4
    refine (ncard_le_ncard h1 (T.finite_toSet.image _)).trans ((ncard_image_le T.finite_toSet).trans ?_)
    rw [ncard_coe_finset]; omega

/-- **The numbers of the components, the nodes and the punctures, and the periods at the punctures, are bounded** for the stable holomorphic buildings of genus `g` with `μ` marked points, energy at most `Λ` and height at most `N`.  The components are those of the surface without
identification of the nodal points; punctures and nodes at the interfaces are counted. -/
theorem exists_components_bound (hn : 2 ≤ n) (hN : H.IsNondegenerate) (J : H.CompatibleJ) (g : ℤ) (μ : ℕ) (Λ : ℝ) (N : ℕ) : ∃ K : ℕ, ∀ F : OrderedBuilding H J, F.HasSignature g μ → F.B.EnergyLE Λ → F.B.top ≤ N →
    Nat.card (ConnectedComponents F.X.S) ≤ K ∧ F.X.nodes.ncard ≤ K ∧ F.B.punct.ncard ≤ K ∧ ∀ x ∈ F.B.punct, ∀ P : orbits H, F.B.orbit x = some P → P.1.T ≤ K := by
  obtain ⟨K, hK⟩ := exists_members_bound hn hN J g μ Λ N
  obtain ⟨M, hM⟩ := exists_unstableArea_bound hn hN J Λ
  refine ⟨K + 3 * M, fun F hF hΛ ht => ?_⟩
  obtain ⟨-, h1, h3, h2⟩ := hK F hF hΛ ht
  have h4 := h2 M (hM F.X F.B g F.curve hF.genus hΛ)
  refine ⟨h4.1, h4.2, by omega, fun x hx P hP => ?_⟩
  -- one period is at most the sum of the periods of the floor
  have key : ∀ A : Set F.X.S, A ⊆ F.B.punct → x ∈ A → totalPeriod (labels A F.B.orbit) ≤ K → P.1.T ≤ ((K + 3 * M : ℕ) : ℝ) := fun A hA hxA hle => by
    have h5 := totalPeriod_labels_mono (F.curve.finite_punct.subset hA) (singleton_subset_iff.2 hxA) F.B.orbit
    rw [labels_singleton, hP] at h5
    have h6 : totalPeriod ({some P} : Multiset (OrbitsStar H)) = P.1.T := by simp [totalPeriod, period]
    rw [h6] at h5
    exact (h5.trans hle).trans (by exact_mod_cast (by omega : K ≤ K + 3 * M))
  have h5 := h3 (F.B.floor x) (F.curve.floor_le x)
  exact hx.elim (fun h => key (F.B.posAll ∩ {y | F.B.floor y = F.B.floor x}) (fun y hy => Or.inl hy.1) ⟨h, rfl⟩ h5.1) fun h => key (F.B.negAll ∩ {y | F.B.floor y = F.B.floor x}) (fun y hy => Or.inr hy.1) ⟨h, rfl⟩ h5.2

end SFT

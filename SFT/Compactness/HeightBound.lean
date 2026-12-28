import SFT.Compactness.UnstableCount

/-!
# The height of the buildings of bounded energy

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.1, 7.2 and the beginning of Section 10.1.

The heights of the stable connected holomorphic buildings of genus `g` with `μ` marked points and energy at most `Λ` are bounded.  In the sum `∑_C (2g(C) - 2 + #(special points on C)) = 2g - 2 + μ + #(free punctures)` a stable component contributes at least `1`, a trivial cylinder
`0`, and each other component at least `-2`.  The components of the last kind have positive area, so their number is bounded by `exists_unstableArea_bound`.  The free punctures lie on the lowest and on the highest floor, so their number is bounded by the energy.  So the number of the
components which are not trivial cylinders is bounded.  By stability each floor has one of them.

* `BuildingData.IsCurveBuilding.card_nonCyl_le`: the counting.  `BuildingData.IsPubBuilding.ncard_free_le`: the free punctures.
* **`exists_top_bound`**: the bound for the height.
* **`exists_components_bound_of_energy`**: the numbers of the components, the nodes and the punctures, the periods and the height, for all buildings of the given signature and energy.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {X : NodedSurface} {B : BuildingData H X}

namespace BuildingData

/-- **The free punctures**: their number is bounded by the energy, for any height. -/
theorem IsPubBuilding.ncard_free_le (h : B.IsPubBuilding J) (hn : 2 ≤ n) (δ : WeightSequence J) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (q : Q) (v : E) (r : ℝ), |dForm H.lam q ![v, r • H.reeb q + J.J q v]| ≤ C * H.om q ![v, r • H.reeb q + J.J q v]) {τ : ℝ} (hτ : 0 < τ) (hτ' : ∀ P : orbits H, τ ≤ P.1.T) {Λ : ℝ} (hΛ : B.EnergyLE Λ) :
    (B.neg.ncard : ℝ) + B.pos.ncard ≤ (2 + 3 * C) * Λ / τ := by
  classical
  have hc := h.isCurveBuilding
  have key : ∀ A A' : Set X.S, A ⊆ A' → A' ⊆ B.punct → (A.ncard : ℝ) * τ ≤ totalPeriod (labels A' B.orbit) := fun A A' hA hA' => by
    have hAf := hc.finite_punct.subset hA'
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ncard_le_ncard hA hAf)) hτ.le) ?_
    rw [totalPeriod_labels hAf, ncard_eq_toFinset_card _ hAf, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
    obtain ⟨P, hP⟩ := hc.exists_orbit (hA' ((Finite.mem_toFinset _).1 hx))
    rw [hP]; exact hτ' P
  obtain ⟨-, -, h3⟩ := h.period_floor_le_energy hn δ hC0 hC hΛ (Nat.zero_le _)
  obtain ⟨-, h2, -⟩ := h.period_floor_le_energy hn δ hC0 hC hΛ le_rfl
  have h4 := key B.pos (B.posAll ∩ {x | B.floor x = B.top}) (fun x hx => ⟨Or.inl hx, hc.floor_pos x hx⟩) fun x hx => Or.inl hx.1
  have h5 := key B.neg (B.negAll ∩ {x | B.floor x = 0}) (fun x hx => ⟨Or.inl hx, hc.floor_neg x hx⟩) fun x hx => Or.inr hx.1
  rw [le_div_iff₀ hτ]
  nlinarith

/-- **The number of the components which are not trivial cylinders**, for a holomorphic building without constant components which are not stable. -/
theorem IsCurveBuilding.card_nonCyl_le (h : B.IsCurveBuilding J) (hn : 2 ≤ n) (δ : WeightSequence J) {g : ℤ} (hg : X.genera = {g}) (hs : ∀ x, B.IsConstOn x → ¬ B.IsUnstable x) :
    (({c : ConnectedComponents X.S | ¬ B.IsVertCyl (c.out : X.S)}.ncard : ℕ) : ℤ) ≤ 2 * g - 2 + B.neg.ncard + B.pos.ncard + B.mark.ncard + 3 * B.unstableArea.ncard := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have hsp := h.finite_special
  have h1 : (B.special.ncard : ℤ) = B.neg.ncard + B.pos.ncard + B.mark.ncard + 2 * X.nodes.ncard := by
    rw [special, ncard_union_eq h.free_nodal ((h.finite_neg.union h.finite_mark).union h.finite_pos) X.finite_nodalPts,
      ncard_union_eq (disjoint_union_left.2 ⟨h.neg_pos, h.mark_pos⟩) (h.finite_neg.union h.finite_mark) h.finite_pos, ncard_union_eq h.neg_mark h.finite_neg h.finite_mark, ncard_nodalPts_eq]
    push_cast; ring
  have h2 : (B.special.ncard : ℤ) = ∑ c : ConnectedComponents X.S, ((B.special ∩ connectedComponent (c.out : X.S)).ncard : ℤ) := by
    rw [ncard_eq_toFinset_card _ hsp, Finset.card_eq_sum_card_fiberwise (f := fun x : X.S => ConnectedComponents.mk x) (t := Finset.univ) fun x _ => Finset.mem_coe.2 (Finset.mem_univ _), Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ncard_coe_finset]
    congr 2
    ext x
    simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq, mem_inter_iff]
    refine and_congr_right fun _ => ?_
    rw [← ConnectedComponents.coe_eq_coe', mk_out]
  set V : Finset (ConnectedComponents X.S) := Finset.univ.filter fun c : ConnectedComponents X.S => ¬ B.IsVertCyl (c.out : X.S) with hV
  set U : Finset (ConnectedComponents X.S) := Finset.univ.filter fun c : ConnectedComponents X.S => c ∈ B.unstableArea with hU
  have hmV : ∀ c : ConnectedComponents X.S, c ∈ V ↔ ¬ B.IsVertCyl (c.out : X.S) := fun c => by simp [hV]
  have hmU : ∀ c : ConnectedComponents X.S, c ∈ U ↔ c ∈ B.unstableArea := fun c => by simp [hU]
  -- the contribution of a component
  have h3 : ∀ c : ConnectedComponents X.S, (if c ∈ V then (1 : ℤ) else 0) ≤ -2 * compWeight (c.out : X.S) + (B.special ∩ connectedComponent (c.out : X.S)).ncard + 3 * if c ∈ U then 1 else 0 := fun c => by
    have hw := compWeight_le_one (c.out : X.S)
    have hp := Int.natCast_nonneg (B.special ∩ connectedComponent (c.out : X.S)).ncard
    have hU0 : (0 : ℤ) ≤ if c ∈ U then 1 else 0 := by split_ifs <;> norm_num
    by_cases hv : B.IsVertCyl (c.out : X.S)
    · rw [if_neg fun h' => (hmV c).1 h' hv]
      obtain ⟨-, z, hz, z', hz', h8, -⟩ := hv
      have hne : z ≠ z' := h.pos_ne_neg hn δ hz hz'
      have h9 : ((B.special ∩ connectedComponent (c.out : X.S)).ncard : ℤ) = 2 := by rw [h8, ncard_pair hne]; rfl
      linarith
    · rw [if_pos ((hmV c).2 hv)]
      by_cases hc : B.IsUnstable (c.out : X.S)
      · have h0 : 0 < B.area (c.out : X.S) := (h.area_nonneg _).lt_of_ne' fun h7 => (h.const_or_cyl hn δ hc h7).elim (fun h9 => hs _ h9 hc) hv
        rw [if_pos ((hmU c).2 ⟨hc, h0⟩)]
        linarith
      · have := NodedSurface.one_le_of_not_isUnstableFor (X := X) hsp (p := (c.out : X.S)) hc
        linarith
  have h4 := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (ConnectedComponents X.S))) => h3 c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← h2, ← halfEuler_univ_eq_sum, halfEuler_of_genera hg, h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_mem, Finset.univ_inter] at h4
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h4
  have e1 : {c : ConnectedComponents X.S | ¬ B.IsVertCyl (c.out : X.S)}.ncard = V.card := by rw [← ncard_coe_finset]; congr 1; ext c; simp [hV]
  have e2 : B.unstableArea.ncard = U.card := by rw [← ncard_coe_finset]; congr 1; ext c; simp [hU]
  rw [e1, e2]
  linarith

/-- Being a trivial cylinder is a property of the component. -/
theorem IsVertCyl.congr {x y : X.S} (h : B.IsVertCyl x) (hy : connectedComponent y = connectedComponent x) : B.IsVertCyl y := by
  rw [IsVertCyl, hy]; exact h

end BuildingData

/-- **The height is bounded**: for `g`, `μ` and `Λ` there is `N` such that each stable connected holomorphic building of genus `g` with `μ` marked points and energy at most `Λ` has at most `N + 1` floors. -/
theorem exists_top_bound (hn : 2 ≤ n) (hN : H.IsNondegenerate) (J : H.CompatibleJ) (g : ℤ) (μ : ℕ) (Λ : ℝ) : ∃ N : ℕ, ∀ F : OrderedBuilding H J, F.HasSignature g μ → F.B.EnergyLE Λ → F.B.top ≤ N := by
  classical
  obtain ⟨δ⟩ := exists_weightSequence (J := J) hN
  obtain ⟨C, hC0, hC⟩ := J.exists_dlam_le
  obtain ⟨τ, hτ, hτ'⟩ := exists_least_period hN
  obtain ⟨M, hM⟩ := exists_unstableArea_bound hn hN J Λ
  set K : ℕ := ⌈(2 + 3 * C) * Λ / τ⌉₊ with hK
  refine ⟨2 * g.natAbs + K + μ + 3 * M, fun F hF hΛ => ?_⟩
  have hc := F.curve
  have h1 : F.B.neg.ncard + F.B.pos.ncard ≤ K := by
    have h2 := ((hF.stable.isPubBuilding hn δ).ncard_free_le hn δ hC0 hC hτ hτ' hΛ).trans (Nat.le_ceil _)
    exact_mod_cast h2
  have h2 := hc.card_nonCyl_le hn δ hF.genus hF.stable.2
  have h3 := hM F.X F.B g hc hF.genus hΛ
  have h5 : F.B.mark.ncard = μ := by
    rw [← hF.marked, ← List.toFinset_card_of_nodup F.nodup_marks, ← ncard_coe_finset]
    congr 1; ext x; simp [F.mem_marks]
  -- each floor has a component which is not a trivial cylinder
  have h6 : F.B.top + 1 ≤ {c : ConnectedComponents F.X.S | ¬ F.B.IsVertCyl (c.out : F.X.S)}.ncard := by
    have : LocallyConnectedSpace F.X.S := ChartedSpace.locallyConnectedSpace E2 F.X.S
    have h7 : (Finset.range (F.B.top + 1) : Set ℕ) ⊆ (fun c : ConnectedComponents F.X.S => F.B.floor (c.out : F.X.S)) '' {c | ¬ F.B.IsVertCyl (c.out : F.X.S)} := fun i hi => by
      obtain ⟨x, hx, hxv⟩ := hF.stable.1 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hi)))
      have h8 : connectedComponent ((ConnectedComponents.mk x).out : F.X.S) = connectedComponent x := ConnectedComponents.coe_eq_coe.1 (mk_out _)
      refine ⟨ConnectedComponents.mk x, fun hv => hxv (hv.congr h8.symm), ?_⟩
      have h9 : ((ConnectedComponents.mk x).out : F.X.S) ∈ connectedComponent x := h8 ▸ mem_connectedComponent
      exact (hc.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent h9 mem_connectedComponent).trans hx
    have h8 := (ncard_le_ncard h7 (toFinite _)).trans (ncard_image_le (toFinite _))
    rwa [ncard_coe_finset, Finset.card_range] at h8
  omega

/-- **All numbers are bounded by the signature and the energy**: for `g`, `μ` and `Λ` there is `K` such that for each stable connected holomorphic building of genus `g` with `μ` marked points and energy at most `Λ`, the height, the numbers of the components, of the nodes and of the punctures,
interfaces included, and the periods of the orbits at the punctures are at most `K`. -/
theorem exists_components_bound_of_energy (hn : 2 ≤ n) (hN : H.IsNondegenerate) (J : H.CompatibleJ) (g : ℤ) (μ : ℕ) (Λ : ℝ) : ∃ K : ℕ, ∀ F : OrderedBuilding H J, F.HasSignature g μ → F.B.EnergyLE Λ →
    F.B.top ≤ K ∧ Nat.card (ConnectedComponents F.X.S) ≤ K ∧ F.X.nodes.ncard ≤ K ∧ F.B.punct.ncard ≤ K ∧ ∀ x ∈ F.B.punct, ∀ P : orbits H, F.B.orbit x = some P → P.1.T ≤ K := by
  obtain ⟨N, hN'⟩ := exists_top_bound hn hN J g μ Λ
  obtain ⟨K, hK⟩ := exists_components_bound hn hN J g μ Λ N
  refine ⟨max N K, fun F hF hΛ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hK F hF hΛ (hN' F hF hΛ)
  exact ⟨(hN' F hF hΛ).trans (le_max_left _ _), h1.trans (le_max_right _ _), h2.trans (le_max_right _ _), h3.trans (le_max_right _ _), fun x hx P hP => (h4 x hx P hP).trans (by exact_mod_cast le_max_right N K)⟩

end SFT

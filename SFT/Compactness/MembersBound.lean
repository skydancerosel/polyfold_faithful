import SFT.Compactness.LamEnergy
import SFT.Compactness.AreaMeasure
import SFT.Building.PubFromOrdered
import SFT.Building.IndexAddFloor

/-!
# Bounds for the members of a sequence of bounded energy

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.3, 5.13 and the beginning of Section 10.1.

Let `F` be a stable holomorphic building with a connected domain of arithmetic genus `g`, with `μ` marked points, energy at most `Λ` and at most `N + 1` floors.

* The periods at the punctures of each floor are bounded, by `abs_lamEnergy_sub_le`; as the periods have a positive minimum, the number of the punctures, interfaces included, is bounded.
* The components are counted by `∑_C (2g(C) - 2 + #(special points on C)) = 2g - 2 + μ + #(free punctures)`.  A stable component contributes at least `1` and each other one at least `-2`.  The components which are not stable are not constant; those without `ω`-area are trivial
  cylinders, which have punctures, so their number is bounded by the number of the punctures.
* The number of the components which are not stable and have positive `ω`-area is not bounded by this argument.  It is a number `M` in the statement.

Results:

* `BuildingData.IsPubBuilding.period_floor_le_energy`: the periods.
* `exists_least_period`, `IsPubBuilding.ncard_punct_le`: the number of the punctures.
* **`BuildingData.IsCurveBuilding.card_components_le`**, `card_nodes_le`: the counting.
* **`exists_members_bound`**: one constant for all buildings with the given data.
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

/-! ## 1. The periods and the punctures -/

/-- **The periods of the periodic orbits have a positive lower bound.** -/
theorem exists_least_period (hN : H.IsNondegenerate) : ∃ τ : ℝ, 0 < τ ∧ ∀ P : orbits H, τ ≤ P.1.T := by
  have h1 : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ P ∈ {P : orbits H | P.1.T ≤ 1}, τ ≤ P.1.T := (eventually_all_finite (finite_orbits_le hN 1)).2 fun P _ => by
    filter_upwards [Ioc_mem_nhdsGT P.1.T_pos] with τ hτ using hτ.2
  obtain ⟨τ, ⟨h2, h3⟩, h4⟩ := ((h1.and (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).and self_mem_nhdsWithin).exists
  exact ⟨τ, h4, fun P => (le_total P.1.T 1).elim (h2 P) h3.2.trans⟩

namespace BuildingData

/-- **The periods at the punctures of a floor** are bounded by the energy. -/
theorem IsPubBuilding.period_floor_le_energy (h : B.IsPubBuilding J) (hn : 2 ≤ n) (δ : WeightSequence J) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (q : Q) (v : E) (r : ℝ), |dForm H.lam q ![v, r • H.reeb q + J.J q v]| ≤ C * H.om q ![v, r • H.reeb q + J.J q v]) {Λ : ℝ} (hΛ : B.EnergyLE Λ) {i : ℕ} (hi : i ≤ B.top) :
    0 ≤ Λ ∧ totalPeriod (labels (B.posAll ∩ {x | B.floor x = i}) B.orbit) ≤ (1 + C) * Λ ∧ totalPeriod (labels (B.negAll ∩ {x | B.floor x = i}) B.orbit) ≤ (1 + 2 * C) * Λ := by
  have hB := h.isBuilding hn δ
  have hδ := (δ.δ 0).pos
  have hW : IsClopen {x | B.floor x = i} := ⟨⟨h.floor_const {i}ᶜ⟩, h.floor_const {i}⟩
  obtain ⟨φ, hφ⟩ := Compactness.exists_isEnergyDensity
  have h1 := abs_le.1 (h.abs_lamEnergy_sub_le hn δ hC hW hφ)
  have h2 := hΛ i hi φ hφ
  have h3 : B.partArea univ = X.surfaceIntegral (pullOm H.om B.u) := by rw [BuildingData.partArea, indicator_univ]
  have h4 := hB.partArea_mono le_rfl hδ hW isClopen_univ (subset_univ _)
  have h5 := (hB.partArea_nonneg le_rfl hδ hW).1
  have h6 := h.isCurveBuilding.surfaceIntegral_le_of_energyLE hΛ
  have h7 := abs_le.1 (hB.abs_totalPeriod_sub_le hC le_rfl hδ hW fun x _ hx _ v => h.hol x hx v)
  have h8 : C * B.partArea {x | B.floor x = i} ≤ C * Λ := mul_le_mul_of_nonneg_left (by linarith) hC0
  refine ⟨by linarith, ?_, ?_⟩ <;> linarith [h1.1, h7.1]

/-- **The number of the punctures**, interfaces included. -/
theorem IsPubBuilding.ncard_punct_le (h : B.IsPubBuilding J) (hn : 2 ≤ n) (δ : WeightSequence J) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (q : Q) (v : E) (r : ℝ), |dForm H.lam q ![v, r • H.reeb q + J.J q v]| ≤ C * H.om q ![v, r • H.reeb q + J.J q v]) {τ : ℝ} (hτ : 0 < τ) (hτ' : ∀ P : orbits H, τ ≤ P.1.T) {Λ : ℝ} (hΛ : B.EnergyLE Λ) :
    (B.punct.ncard : ℝ) ≤ (B.top + 1) * ((2 + 3 * C) * Λ / τ) := by
  classical
  have hc := h.isCurveBuilding
  have hf := hc.finite_punct
  -- the number of the points of a set of punctures
  have key : ∀ A : Set X.S, A ⊆ B.punct → (A.ncard : ℝ) * τ ≤ totalPeriod (labels A B.orbit) := fun A hA => by
    have hAf := hf.subset hA
    rw [totalPeriod_labels hAf, ncard_eq_toFinset_card _ hAf, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
    obtain ⟨P, hP⟩ := hc.exists_orbit (hA ((Finite.mem_toFinset _).1 hx))
    rw [hP]; exact hτ' P
  have h1 : ∀ i ∈ Finset.range (B.top + 1), ((hf.toFinset.filter fun x => B.floor x = i).card : ℝ) ≤ (2 + 3 * C) * Λ / τ := fun i hi => by
    obtain ⟨-, h2, h3⟩ := h.period_floor_le_energy hn δ hC0 hC hΛ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    have h4 := key (B.posAll ∩ {x | B.floor x = i}) fun x hx => Or.inl hx.1
    have h5 := key (B.negAll ∩ {x | B.floor x = i}) fun x hx => Or.inr hx.1
    have h6 : (hf.toFinset.filter fun x => B.floor x = i).card ≤ (B.posAll ∩ {x | B.floor x = i}).ncard + (B.negAll ∩ {x | B.floor x = i}).ncard := by
      refine le_trans (le_of_eq ?_) (ncard_union_le _ _)
      rw [← ncard_coe_finset]
      congr 1
      ext x
      simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq, punct, mem_union, mem_inter_iff]
      tauto
    have h7 : ((hf.toFinset.filter fun x => B.floor x = i).card : ℝ) ≤ (B.posAll ∩ {x | B.floor x = i}).ncard + (B.negAll ∩ {x | B.floor x = i}).ncard := by exact_mod_cast h6
    rw [le_div_iff₀ hτ]
    nlinarith
  rw [ncard_eq_toFinset_card _ hf, Finset.card_eq_sum_card_fiberwise (f := B.floor) (t := Finset.range (B.top + 1)) fun x _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_iff.2 (h.floor_le x))), Nat.cast_sum]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl

/-! ## 2. The components -/

/-- `∑_C (1 - g(C)) = 1 + #(nodes) - g` for a noded surface with one connected piece of arithmetic genus `g`. -/
theorem _root_.SFT.halfEuler_of_genera {g : ℤ} (hg : X.genera = {g}) : halfEuler (univ : Set X.S) = 1 + X.nodes.ncard - g := by
  obtain ⟨Z, rfl⟩ := exists_ofNodal_eq (X := X) (by rw [hg]; rfl)
  rw [genera_ofNodal] at hg
  rw [← Multiset.singleton_inj.1 hg]
  exact NodedSurface.halfEuler_nodal Z

/-- `halfEuler` of the whole surface as a sum. -/
theorem _root_.SFT.halfEuler_univ_eq_sum [Fintype (ConnectedComponents X.S)] : halfEuler (univ : Set X.S) = ∑ c : ConnectedComponents X.S, compWeight (c.out : X.S) := by
  rw [halfEuler, show {c : ConnectedComponents X.S | (c.out : X.S) ∈ univ} = univ from eq_univ_of_forall fun _ => mem_univ _, finsum_mem_univ, finsum_eq_sum_of_fintype]

theorem _root_.SFT.compWeight_le_one {S : Type} [TopologicalSpace S] (x : S) : compWeight x ≤ 1 := by
  rw [compWeight]; have := Int.natCast_nonneg (NodalSurface.genusOf (connectedComponent x) ⟨x, mem_connectedComponent⟩); omega

/-- The area of a component is not negative. -/
theorem IsCurveBuilding.area_nonneg (h : B.IsCurveBuilding J) (x : X.S) : 0 ≤ B.area x := by
  have hne : Nonempty X.S := ⟨x⟩
  refine surfaceIntegral_nonneg (X := X.conn) (N := B.punct) (fun (y : X.S) a => ?_) h.finite_punct fun (z : X.S) hz (v : E2) => ?_
  · by_cases hy : y ∈ connectedComponent x
    · rw [indicator_of_mem hy]; exact pullOm_self _
    · rw [indicator_of_notMem hy]; rfl
  · by_cases hy : z ∈ connectedComponent x
    · rw [indicator_of_mem hy]; exact om_nonneg_of_hol (h.hol z hz v)
    · rw [indicator_of_notMem hy]; exact le_rfl

variable (B) in
/-- The components which are not stable and have positive `ω`-area. -/
def unstableArea : Set (ConnectedComponents X.S) := {c | B.IsUnstable (c.out : X.S) ∧ 0 < B.area (c.out : X.S)}

/-- **The number of the components** of a holomorphic building without constant components which are not stable. -/
theorem IsCurveBuilding.card_components_le (h : B.IsCurveBuilding J) (hn : 2 ≤ n) (δ : WeightSequence J) {g : ℤ} (hg : X.genera = {g}) (hs : ∀ x, B.IsConstOn x → ¬ B.IsUnstable x) :
    (Nat.card (ConnectedComponents X.S) : ℤ) ≤ 2 * g - 2 + B.neg.ncard + B.pos.ncard + B.mark.ncard + 3 * (B.punct.ncard + B.unstableArea.ncard) := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have hsp := h.finite_special
  -- the special points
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
  -- the contribution of a component
  set U : Finset (ConnectedComponents X.S) := Finset.univ.filter fun c : ConnectedComponents X.S => B.IsUnstable (c.out : X.S) with hU
  have h3 : ∀ c : ConnectedComponents X.S, (1 : ℤ) ≤ -2 * compWeight (c.out : X.S) + (B.special ∩ connectedComponent (c.out : X.S)).ncard + 3 * if c ∈ U then 1 else 0 := fun c => by
    by_cases hc : B.IsUnstable (c.out : X.S)
    · have hcU : c ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
      rw [if_pos hcU]
      have := compWeight_le_one (c.out : X.S)
      have := Int.natCast_nonneg (B.special ∩ connectedComponent (c.out : X.S)).ncard
      linarith
    · have hcU : c ∉ U := fun h' => hc (Finset.mem_filter.1 h').2
      rw [if_neg hcU]
      have := NodedSurface.one_le_of_not_isUnstableFor (X := X) hsp (p := (c.out : X.S)) hc
      linarith
  have h4 := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (ConnectedComponents X.S))) => h3 c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← h2, ← halfEuler_univ_eq_sum, halfEuler_of_genera hg, h1, Finset.sum_ite_mem, Finset.univ_inter] at h4
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h4
  -- the components which are not stable
  have h5 : U.card ≤ B.punct.ncard + B.unstableArea.ncard := by
    have h6 : (U : Set (ConnectedComponents X.S)) ⊆ (fun x : X.S => ConnectedComponents.mk x) '' B.punct ∪ B.unstableArea := fun c hc => by
      have hc := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
      by_cases h0 : 0 < B.area (c.out : X.S)
      · exact Or.inr ⟨hc, h0⟩
      · have h7 : B.area (c.out : X.S) = 0 := le_antisymm (not_lt.1 h0) (h.area_nonneg _)
        obtain ⟨-, z, hz, z', -, h8, -⟩ := (h.const_or_cyl hn δ hc h7).resolve_left fun h9 => hs _ h9 hc
        exact Or.inl ⟨z, Or.inl hz, (ConnectedComponents.coe_eq_coe'.2 (h8.symm.subset (Or.inl rfl)).2).trans (mk_out c)⟩
    rw [← ncard_coe_finset]
    exact (ncard_le_ncard h6 (toFinite _)).trans ((ncard_union_le _ _).trans (Nat.add_le_add_right (ncard_image_le h.finite_punct) _))
  have h5' : (U.card : ℤ) ≤ B.punct.ncard + B.unstableArea.ncard := by exact_mod_cast h5
  rw [Nat.card_eq_fintype_card]
  linarith

/-- **The number of the nodes**, interfaces included. -/
theorem _root_.SFT.card_nodes_le {g : ℤ} (hg : X.genera = {g}) : (X.nodes.ncard : ℤ) ≤ Nat.card (ConnectedComponents X.S) + g - 1 := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have h1 := halfEuler_of_genera hg
  have h2 : halfEuler (univ : Set X.S) ≤ Nat.card (ConnectedComponents X.S) := by
    rw [halfEuler_univ_eq_sum, Nat.card_eq_fintype_card]
    refine (Finset.sum_le_sum fun c _ => compWeight_le_one (c.out : X.S)).trans (le_of_eq ?_)
    simp
  linarith

end BuildingData

/-! ## 3. One constant for all members -/

/-- **The bounds for the members of a sequence.**  For `g`, `μ`, `Λ` and `N` there is `K` such that for each stable holomorphic building of genus `g` with `μ` marked points, energy at most `Λ` and height at most `N`:
the `ω`-area is at most `Λ`; the number of the punctures, interfaces included, and the periods at the punctures of each floor are at most `K`; and if there are at most `M` components which are not stable and have positive `ω`-area, the numbers of the
components and of the nodes are at most `K + 3M`. -/
theorem exists_members_bound (hn : 2 ≤ n) (hN : H.IsNondegenerate) (J : H.CompatibleJ) (g : ℤ) (μ : ℕ) (Λ : ℝ) (N : ℕ) : ∃ K : ℕ, ∀ F : OrderedBuilding H J, F.HasSignature g μ → F.B.EnergyLE Λ → F.B.top ≤ N →
    F.X.surfaceIntegral (pullOm H.om F.B.u) ≤ Λ ∧ F.B.punct.ncard ≤ K ∧
    (∀ i ≤ F.B.top, totalPeriod (labels (F.B.posAll ∩ {x | F.B.floor x = i}) F.B.orbit) ≤ K ∧ totalPeriod (labels (F.B.negAll ∩ {x | F.B.floor x = i}) F.B.orbit) ≤ K) ∧
    ∀ M : ℕ, F.B.unstableArea.ncard ≤ M → Nat.card (ConnectedComponents F.X.S) ≤ K + 3 * M ∧ F.X.nodes.ncard ≤ K + 3 * M := by
  classical
  obtain ⟨δ⟩ := exists_weightSequence (J := J) hN
  obtain ⟨C, hC0, hC⟩ := J.exists_dlam_le
  obtain ⟨τ, hτ, hτ'⟩ := exists_least_period hN
  set K₁ : ℕ := ⌈((N : ℝ) + 1) * ((2 + 3 * C) * Λ / τ)⌉₊ with hK₁
  set K₂ : ℕ := ⌈(1 + 2 * C) * Λ⌉₊ with hK₂
  refine ⟨K₂ + 4 * K₁ + μ + 3 * g.natAbs, fun F hF hΛ ht => ?_⟩
  have h := hF.stable.isPubBuilding hn δ
  have hc := F.curve
  have h0 := (h.period_floor_le_energy hn δ hC0 hC hΛ (Nat.zero_le _)).1
  have h1 : F.B.punct.ncard ≤ K₁ := by
    have ht' : (F.B.top : ℝ) + 1 ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ ht
    have h2 : (F.B.punct.ncard : ℝ) ≤ ((N : ℝ) + 1) * ((2 + 3 * C) * Λ / τ) := (h.ncard_punct_le hn δ hC0 hC hτ hτ' hΛ).trans (mul_le_mul_of_nonneg_right ht' (by positivity))
    exact Nat.cast_le.1 (h2.trans (Nat.le_ceil _))
  have h2 : ∀ r : ℝ, r ≤ (1 + 2 * C) * Λ → r ≤ ((K₂ + 4 * K₁ + μ + 3 * g.natAbs : ℕ) : ℝ) := fun r hr => (hr.trans (Nat.le_ceil _)).trans (by
    rw [← hK₂]; exact_mod_cast (by omega : K₂ ≤ K₂ + 4 * K₁ + μ + 3 * g.natAbs))
  refine ⟨hc.surfaceIntegral_le_of_energyLE hΛ, by omega, fun i hi => ?_, fun M hM => ?_⟩
  · obtain ⟨-, h3, h4⟩ := h.period_floor_le_energy hn δ hC0 hC hΛ hi
    exact ⟨h2 _ (h3.trans (by nlinarith [mul_nonneg hC0 h0])), h2 _ h4⟩
  · have h3 := hc.card_components_le hn δ hF.genus hF.stable.2
    have h4 := card_nodes_le hF.genus
    have h5 : F.B.mark.ncard = μ := by
      rw [← hF.marked, ← List.toFinset_card_of_nodup F.nodup_marks, ← ncard_coe_finset]
      congr 1; ext x; simp [F.mem_marks]
    have h6 : F.B.neg.ncard + F.B.pos.ncard ≤ F.B.punct.ncard := by
      rw [← ncard_union_eq hc.neg_pos hc.finite_neg hc.finite_pos]
      exact ncard_le_ncard (union_subset (fun x hx => Or.inr (Or.inl hx)) fun x hx => Or.inl (Or.inl hx)) hc.finite_punct
    omega

end SFT

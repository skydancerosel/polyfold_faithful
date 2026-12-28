import SFT.Compactness.SphereRemoval

/-!
# Contraction of the unstable components without area

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.  Curves `(a_n, u_n)` on noded surfaces `Y_n` have limit data on the noded surface `X`.  After a subsequence `X` can be chosen such that each
unstable component of `X` on which the limit has no area is a component of all `Y_n`, with the same special points, and has no area there.  The statements and the proofs are ours.

Two properties of the curves on `Y_n` are used, both proved for holomorphic buildings in `ContractionBuildings.lean`.  `UnstableGap`: a sphere in `Y_n` with at most two special points whose area is less than a constant has no area, and an unstable component without area has two special points, as a
trivial cylinder has.  `ClosedGap`: if `Y_n` has no special points and `D.X` is one unstable component without area, then the area of `Y_n` is `0` for some `n`.

* `tendsto_area_of_unresolved`: a part of `X` without area, no node of which to the other part is resolved, gives a part of `Y_n` whose area tends to `0`.
* `image_component`: a component of `X` none of whose nodes is resolved is a component of `Y_n`.
* `exists_dichotomy`: after a subsequence each node is resolved for all `n` or for no `n`.
* **`LimitData.exists_contraction`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {Y : ℕ → NodalSurface M}

/-- **A component none of whose nodes is resolved is a component of `Y_n`.** -/
theorem image_component {X : NodalSurface M} {P : GluedPresentation X Y} {n : ℕ} {x₀ : X.S} (h : ∀ x : nodalPts X, x.1 ∈ connectedComponent x₀ → (P.c n).at' x = 0) :
    (∀ p ∈ connectedComponent x₀, p ∈ P.𝒟.dom (P.c n)) ∧ P.toY n '' connectedComponent x₀ = connectedComponent (P.toY n x₀) := by
  have hZ : IsClopen (connectedComponent x₀) := ⟨isClosed_connectedComponent, p1ut_isOpen_comp X x₀⟩
  have hr : P.Unresolved (connectedComponent x₀) n := fun x hx => Or.inr (h x hx)
  have hd : ∀ p ∈ connectedComponent x₀, p ∈ P.𝒟.dom (P.c n) := fun p hp x h0 hpx =>
    h0 (h x ((GluedPresentation.cdisk_subset hZ x (SmallDiskStructure.cdisk_mono ((P.c n).norm_lt x).le hpx)).1 hp))
  have hcl := GluedPresentation.isClopen_image hZ hr
  rw [inter_eq_left.2 hd] at hcl
  have hcont : ContinuousOn (P.toY n) (connectedComponent x₀) := fun p hp => (GluedPresentation.continuousAt_toY (hd p hp)).continuousWithinAt
  refine ⟨hd, Subset.antisymm ?_ (hcl.connectedComponent_subset ⟨x₀, mem_connectedComponent, rfl⟩)⟩
  exact (isPreconnected_connectedComponent.image _ hcont).subset_connectedComponent ⟨x₀, mem_connectedComponent, rfl⟩

variable [∀ n, MeasurableSpace (Y n).S] {ν : ∀ n, Measure (Y n).S}

/-! ## 1. The area of a part of the surfaces -/

/-- **The area of a part without area.**  Let `Z` be an open and closed part of `X` without area, no node between `Z` and its complement being resolved.  Then the areas of the parts of `Y_n` which come from `Z` tend to `0`. -/
theorem tendsto_area_of_unresolved {X : NodalSurface M} {P : GluedPresentation X Y} (hN : NoNeckLoss P.toGluedSeq ν) (hν : ∀ n y, ν n {y} = 0) {Z : Set X.S} (hZ : IsClopen Z) (hV : ∀ p ∈ Z, p ∉ X.special → NullAt P.toGluedSeq ν p)
    (hr : ∀ᶠ n in atTop, P.Unresolved Z n) : Tendsto (fun n => ν n (P.toY n '' (Z ∩ P.𝒟.dom (P.c n)))) atTop (𝓝 0) := by
  classical
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  have : Finite (nodalPts X) := (finite_nodalPts X).to_subtype
  obtain ⟨ρ, hρ, hρ1, h1⟩ := exists_common_radius P.toGluedSeq (fun z : nodalPts X => z.1) (fun z => P.𝒟.chart z) hN.node h3
  choose φ hφ using fun i => exists_attachDisk_marked P.𝒟 i
  obtain ⟨r, hr0, hr1, h2⟩ := exists_common_radius P.toGluedSeq X.marked φ (fun i => hN.marked i _ (hφ i)) h3
  set O₁ : Set X.S := ⋃ i, ((φ i).source ∩ φ i ⁻¹' ball 0 r) with hO₁
  set O₂ : Set X.S := ⋃ z : nodalPts X, P.𝒟.disk z ρ with hO₂
  have hO₁o : IsOpen O₁ := isOpen_iUnion fun i => (φ i).isOpen_inter_preimage isOpen_ball
  have hO₂o : IsOpen O₂ := isOpen_iUnion fun z => SmallDiskStructure.isOpen_disk z ρ
  have hKc : IsCompact (Z \ (O₁ ∪ O₂)) := hZ.isClosed.isCompact.diff (hO₁o.union hO₂o)
  have hKs : ∀ p ∈ Z \ (O₁ ∪ O₂), NullAt P.toGluedSeq ν p := fun p hp => hV p hp.1 (by
    rintro (⟨i, rfl⟩ | h)
    · exact hp.2 (Or.inl (mem_iUnion.2 ⟨i, (hφ i).mem, mem_ball_zero_iff.2 (by rw [(hφ i).zero, norm_zero]; exact hr0)⟩))
    · exact hp.2 (Or.inr (mem_iUnion.2 ⟨⟨p, h⟩, SmallDiskStructure.self_mem_disk _ hρ⟩)))
  have h4 := tendsto_of_nullAt (D := P.toGluedSeq) hKc hKs
  filter_upwards [h1, h2, h4.eventually (gt_mem_nhds h3), hr] with n h1 h2 h4 h5
  have hs : P.toY n '' (Z ∩ P.𝒟.dom (P.c n)) ⊆ ((⋃ z : nodalPts X, neckImage P.toGluedSeq z.1 (P.𝒟.chart z) n ρ) ∪ ⋃ z : nodalPts X, {P.toY n z.1}) ∪
      (((⋃ i, neckImage P.toGluedSeq (X.marked i) (φ i) n r) ∪ ⋃ i, {P.toY n (X.marked i)}) ∪ P.toY n '' (Z \ (O₁ ∪ O₂))) := by
    rintro _ ⟨q, ⟨hqZ, hqd⟩, rfl⟩
    by_cases hq1 : q ∈ O₁
    · refine Or.inr (Or.inl ?_)
      obtain ⟨i, q1, q2⟩ := mem_iUnion.1 hq1
      by_cases h0 : φ i q = 0
      · exact Or.inr (mem_iUnion.2 ⟨i, by rw [mem_singleton_iff, ← (hφ i).symm_zero, ← h0, (φ i).left_inv q1]⟩)
      · refine Or.inl (mem_iUnion.2 ⟨i, φ i q, mem_annulus_marked P.toGluedSeq i n h0 (mem_ball_zero_iff.1 q2), ?_⟩)
        change P.toY n ((φ i).symm (φ i q)) = _
        rw [(φ i).left_inv q1]
    by_cases hq2 : q ∈ O₂
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hq2
      by_cases h0 : P.𝒟.chart z q = 0
      · have h6 := SmallDiskStructure.pt_chart hz.1
        rw [h0, SmallDiskStructure.pt_zero] at h6
        exact Or.inl (Or.inr (mem_iUnion.2 ⟨z, by rw [mem_singleton_iff, h6]⟩))
      by_cases h7 : ‖(P.c n).at' z‖ / ρ < ‖P.𝒟.chart z q‖
      · refine Or.inl (Or.inl (mem_iUnion.2 ⟨z, P.𝒟.chart z q, (annulus_node P.toGluedSeq z n ρ).superset ⟨h7, hz.2⟩, ?_⟩))
        change P.toY n (P.𝒟.pt z (P.𝒟.chart z q)) = _
        rw [SmallDiskStructure.pt_chart hz.1]
      · -- the point lies on the other side of the neck
        have c4 : 0 < ‖P.𝒟.chart z q‖ := norm_pos_iff.2 h0
        have c5 : (P.c n).at' z ≠ 0 := fun c6 => h7 (by rw [c6, norm_zero, zero_div]; exact c4)
        have c7 : q ∈ P.𝒟.disk z 1 := SmallDiskStructure.disk_mono hρ1 hz
        have c8 : P.𝒟.RelAt (P.c n) z q (P.𝒟.trans (P.c n) z q) := SmallDiskStructure.relAt_trans c5 c7 ((SmallDiskStructure.mem_dom_iff (SmallDiskStructure.disk_subset_cdisk _ _ c7)).1 hqd c5)
        have c9 : P.𝒟.chart (partner z) (P.𝒟.trans (P.c n) z q) = (P.c n).at' z / P.𝒟.chart z q := by
          rw [← c8.2.2.2, mul_div_cancel_left₀ _ c8.chart_ne_zero]
        have c10 : P.𝒟.trans (P.c n) z q ∈ P.𝒟.cdisk (partner z) 1 := SmallDiskStructure.disk_subset_cdisk _ _ c8.2.2.1
        have c11 : (partner z).1 ∈ Z := (h5 z ((GluedPresentation.cdisk_subset hZ z (SmallDiskStructure.disk_subset_cdisk _ _ c7)).1 hqZ)).resolve_right c5
        refine Or.inr (Or.inr ⟨P.𝒟.trans (P.c n) z q, ⟨(GluedPresentation.cdisk_subset hZ _ c10).2 c11, ?_⟩, ((GluedPresentation.toY_eq_iff c8.mem_dom c8.symm.mem_dom).2 (Or.inr ⟨z, c8⟩)).symm⟩)
        rintro (h8 | h8)
        · obtain ⟨i, q1, q2⟩ := mem_iUnion.1 h8
          refine disjoint_left.1 ((hφ i).disjoint (partner z) fun h => GWMemoir.General.marked_not_mem_nodalPts i (h ▸ (partner z).2)) c10 ((hφ i).norm_image.2 ⟨q1, ?_⟩)
          exact (mem_ball_zero_iff.1 q2).le.trans hr1
        · obtain ⟨z', h9⟩ := mem_iUnion.1 h8
          have h10 := SmallDiskStructure.eq_of_mem (SmallDiskStructure.disk_subset_cdisk _ _ (SmallDiskStructure.disk_mono hρ1 h9)) c10
          have h11 : ‖P.𝒟.chart (partner z) (P.𝒟.trans (P.c n) z q)‖ < ρ := (h10 ▸ h9).2
          rw [c9, norm_div, div_lt_iff₀ c4] at h11
          exact h7 (by rw [div_lt_iff₀ hρ]; linarith)
    · exact Or.inr (Or.inr ⟨q, ⟨hqZ, fun h => h.elim hq1 hq2⟩, rfl⟩)
  have e1 : ν n (⋃ z : nodalPts X, {P.toY n z.1}) = 0 := measure_iUnion_null fun _ => hν n _
  have e2 : ν n (⋃ i, {P.toY n (X.marked i)}) = 0 := measure_iUnion_null fun _ => hν n _
  calc ν n (P.toY n '' (Z ∩ P.𝒟.dom (P.c n))) ≤ (ε / 3 + 0) + ((ε / 3 + 0) + ε / 3) :=
        (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h1 e1.le))
          ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h2 e2.le)) h4.le))))
    _ = ε := by rw [add_zero, ← add_assoc, ENNReal.add_thirds]

/-! ## 2. The parameters after a subsequence -/

/-- Finitely many properties hold always or never, after a subsequence. -/
theorem exists_dichotomy {ι : Type*} [Finite ι] (p : ℕ → ι → Prop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, (∀ n, p (φ n) i) ∨ ∀ n, ¬ p (φ n) i := by
  classical
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber fun (n : ℕ) (i : ι) => decide (p n i)
  have h1 : ∃ᶠ n in atTop, (fun i => decide (p n i)) = b := Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hb)
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop h1
  refine ⟨φ, hφ, fun i => ?_⟩
  cases hbi : b i with
  | true => exact Or.inl fun n => by have := congrFun (h2 n) i; rw [hbi] at this; exact of_decide_eq_true this
  | false => exact Or.inr fun n => by have := congrFun (h2 n) i; rw [hbi] at this; exact of_decide_eq_false this

/-! ## 3. The contraction -/

section Hol

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]
variable {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q}

/-- **Unstable components of the surfaces `Y_n`**: an unstable sphere whose area is less than `ħ` has area `0`, and an unstable component of area `0` has exactly two special points.  For holomorphic buildings of bounded energy whose constant components are stable
this is `exists_sphere_gap` and `isVertCyl_of_area_eq_zero`. -/
structure UnstableGap (Y : ℕ → NodalSurface M) [∀ n, MeasurableSpace (Y n).S] (ν : ∀ n, Measure (Y n).S) (ħ : ℝ≥0∞) : Prop where
  sphere : ∀ n y, SimplyConnectedSpace (connectedComponent y) → ((Y n).special ∩ connectedComponent y).ncard ≤ 2 → ν n (connectedComponent y) < ħ → ν n (connectedComponent y) = 0
  special : ∀ n y, (Y n).IsUnstableComponent y → ν n (connectedComponent y) = 0 → ((Y n).special ∩ connectedComponent y).ncard = 2

theorem UnstableGap.comp {ħ : ℝ≥0∞} (h : UnstableGap Y ν ħ) (φ : ℕ → ℕ) : UnstableGap (fun n => Y (φ n)) (fun n => ν (φ n)) ħ := ⟨fun n => h.sphere (φ n), fun n => h.special (φ n)⟩

/-- **The closed curves of small area**: let `D.X` be one unstable component without area, and let the surfaces `Y_n` have no special points.  Then the area of `Y_n` is `0` for some `n`.  The surfaces `Y_n` are spheres or tori, and `D.X` is a sphere or a torus without
nodes, or a sphere with two of its points identified. -/
def ClosedGap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] (Y : ℕ → NodalSurface M) [∀ n, MeasurableSpace (Y n).S] (a : ∀ n, (Y n).S → ℝ) (u : ∀ n, (Y n).S → Q) (ν : ∀ n, Measure (Y n).S) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (D : GluedSeq fun n => Y (φ n)) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q), LimitData (E := E) D (fun n => a (φ n)) (fun n => u (φ n)) (fun n => ν (φ n)) σ a₀ u₀ →
    ∀ x₀, (∀ z, z ∈ connectedComponent x₀) → D.X.IsUnstableComponent x₀ → (∀ p, p ∉ D.X.special → NullAt D (fun n => ν (φ n)) p) → (∀ n, (Y (φ n)).special = ∅) → ∃ n, ν (φ n) univ = 0

theorem ClosedGap.comp (h : ClosedGap E Y a u ν) {φ : ℕ → ℕ} (hφ : StrictMono φ) : ClosedGap E (fun n => Y (φ n)) (fun n => a (φ n)) (fun n => u (φ n)) fun n => ν (φ n) := fun ψ hψ => h (φ ∘ ψ) (hφ.comp hψ)

/-- **Contracted limit data**: each node is resolved for all `n` or for no `n`; and an unstable component of `D.X` without area has no resolved node, and it is a component of each `Y_n`, with area `0` and two special points. -/
structure Contracted (D : GluedSeq Y) (ν : ∀ n, Measure (Y n).S) : Prop where
  dichotomy : ∀ x : nodalPts D.X, (∀ n, (D.c n).at' x = 0) ∨ ∀ n, (D.c n).at' x ≠ 0
  unresolved : ∀ x₀, D.X.IsUnstableComponent x₀ → (∀ p ∈ connectedComponent x₀, p ∉ D.X.special → NullAt D ν p) → ∀ x : nodalPts D.X, x.1 ∈ connectedComponent x₀ → ∀ n, (D.c n).at' x = 0
  component : ∀ x₀, D.X.IsUnstableComponent x₀ → (∀ p ∈ connectedComponent x₀, p ∉ D.X.special → NullAt D ν p) → ∀ n,
    D.toY n '' connectedComponent x₀ = connectedComponent (D.toY n x₀) ∧ (Y n).IsUnstableComponent (D.toY n x₀) ∧ ν n (connectedComponent (D.toY n x₀)) = 0 ∧ ((Y n).special ∩ connectedComponent (D.toY n x₀)).ncard = 2

variable [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {Λ : ℝ}

/-- **The surfaces `Y_n` have special points**, if `D.X` is one unstable component without area. -/
theorem LimitData.false_of_closed {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) {ħ : ℝ≥0∞} (hgap : UnstableGap Y ν ħ) (hclosed : ClosedGap E Y a u ν)
    {x₀ : D.X.S} (hall : ∀ z, z ∈ connectedComponent x₀) (hun : D.X.IsUnstableComponent x₀) (hV : ∀ p, p ∉ D.X.special → NullAt D ν p) (hno : ∀ n, (Y n).special = ∅) : False := by
  classical
  obtain ⟨n, hn⟩ := hclosed id strictMono_id D σ a₀ u₀ h x₀ hall hun hV hno
  have hst : ∀ ζ, ¬ (Y n).IsUnstableComponent ζ := fun ζ hζ => by
    have h2 := hgap.special n ζ hζ (measure_mono_null (subset_univ _) hn)
    rw [hno n, empty_inter, ncard_empty] at h2
    exact absurd h2 (by norm_num)
  have : LocallyConnectedSpace (Y n).S := ChartedSpace.locallyConnectedSpace E2 (Y n).S
  have : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  have : Fintype (ConnectedComponents (Y n).S) := Fintype.ofFinite _
  have : Fintype (ConnectedComponents D.X.S) := Fintype.ofFinite _
  have h2 := sum_stabilityNumber (X := Y n)
  have h3 := sum_stabilityNumber (X := D.X)
  have h4 : D.X.arithGenus = (Y n).arithGenus := (SmallDiskStructure.arithGenus_gluedC D.𝒟 (D.c n) (D.k n) (D.agrees n)).symm.trans (arithGenus_iso (D.iso n))
  have h5 : (1 : ℤ) ≤ ∑ C : ConnectedComponents (Y n).S, stabilityNumber (Y n) C.out := by
    refine (one_le_stabilityNumber (hst (ConnectedComponents.mk (D.presentation.toY n x₀)).out)).trans ?_
    exact Finset.single_le_sum (f := fun C : ConnectedComponents (Y n).S => stabilityNumber (Y n) C.out) (fun C _ => zero_le_one.trans (one_le_stabilityNumber (hst _))) (Finset.mem_univ _)
  have h6 : ∑ C : ConnectedComponents D.X.S, stabilityNumber D.X C.out ≤ 0 :=
    Finset.sum_nonpos fun C _ => stabilityNumber_nonpos ((isUnstableComponent_congr (connectedComponent_eq (hall C.out))).1 hun)
  rw [h2, ← h4] at h5
  rw [h3] at h6
  omega

/-- A nodal point whose node is resolved is not in the domain of the gluing. -/
theorem notMem_dom_of_ne {D : GluedSeq Y} {n : ℕ} {y : nodalPts D.X} (hy : (D.c n).at' y ≠ 0) : y.1 ∉ D.𝒟.dom (D.c n) := fun hyd => by
  refine hyd y hy ⟨(attachDisk_nodal (𝒟 := D.𝒟) y).mem, ?_⟩
  rw [(attachDisk_nodal (𝒟 := D.𝒟) y).zero, norm_zero]
  exact norm_nonneg _

/-- **No resolved node joins two points of an unstable component without area.**  Such a component would be all of `D.X`, a sphere with two special points, and the surfaces `Y_n` would have no special points. -/
theorem LimitData.false_of_loop {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) {ħ : ℝ≥0∞} (hgap : UnstableGap Y ν ħ) (hclosed : ClosedGap E Y a u ν)
    {x₀ : D.X.S} (hun : D.X.IsUnstableComponent x₀) (hV : ∀ p ∈ connectedComponent x₀, p ∉ D.X.special → NullAt D ν p) {x : nodalPts D.X} (hx : x.1 ∈ connectedComponent x₀) (hp : (partner x).1 ∈ connectedComponent x₀) (h0 : ∀ n, (D.c n).at' x ≠ 0) : False := by
  obtain ⟨-, hcard⟩ := sphere_of_unstable hun (Or.inr x.2) hx
  have hne : x.1 ≠ (partner x).1 := fun h => partner_ne x (Subtype.ext h.symm)
  have hsp : ∀ s ∈ D.X.special, s ∈ connectedComponent x₀ → s = x.1 ∨ s = (partner x).1 := fun s hs hs' => eq_or_eq_of_ncard_le hcard ⟨Or.inr x.2, hx⟩ ⟨Or.inr (partner x).2, hp⟩ ⟨hs, hs'⟩ hne
  -- the component is the whole surface
  have hall : ∀ z, z ∈ connectedComponent x₀ := fun z => by_contra fun hz => by
    obtain ⟨x₁, hx₁, hp₁⟩ := exists_outer_node hz
    rcases hsp x₁.1 (Or.inr x₁.2) hx₁ with h | h
    · exact hp₁ (by rw [Subtype.ext h]; exact hp)
    · exact hp₁ (by rw [Subtype.ext h, partner_partner]; exact hx)
  refine h.false_of_closed hgap hclosed hall hun (fun p => hV p (hall p)) fun n => eq_empty_of_forall_notMem fun ζ hζ => ?_
  rcases hζ with ⟨i, -⟩ | hζ
  · rcases hsp _ (Or.inl ⟨i, rfl⟩) (hall _) with h | h
    · exact GWMemoir.General.marked_not_mem_nodalPts i (h ▸ x.2)
    · exact GWMemoir.General.marked_not_mem_nodalPts i (h ▸ (partner x).2)
  · obtain ⟨p, hpd, rfl⟩ := D.presentation.exists_toY n ζ
    rcases hsp p (Or.inr ((GluedPresentation.toY_mem_nodalPts_iff hpd).1 hζ)) (hall p) with h | h
    · exact notMem_dom_of_ne (h0 n) (h ▸ hpd)
    · exact notMem_dom_of_ne (y := partner x) (by rw [PlumbingPar.at_partner]; exact h0 n) (h ▸ hpd)

theorem NullAt.of_shift {D : GluedSeq Y} {p : D.X.S} {N : ℕ} {hN : StrictMono fun n => n + N} (h : NullAt (D.comp hN) (fun n => ν (n + N)) p) : NullAt D ν p := by
  obtain ⟨O, hO, h1⟩ := h
  exact ⟨O, hO, (tendsto_add_atTop_iff_nat (f := fun n => ν n (D.toY n '' O)) N).1 h1⟩

/-- If no unstable component without area has a resolved node, the tail of the sequence is contracted. -/
theorem LimitData.exists_contracted_tail {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) (hν : ∀ n y, ν n {y} = 0) {ħ : ℝ≥0∞} (hħ : 0 < ħ) (hgap : UnstableGap Y ν ħ) (hclosed : ClosedGap E Y a u ν)
    (hd : ∀ x : nodalPts D.X, (∀ n, (D.c n).at' x = 0) ∨ ∀ n, (D.c n).at' x ≠ 0)
    (hu : ∀ x₀, D.X.IsUnstableComponent x₀ → (∀ p ∈ connectedComponent x₀, p ∉ D.X.special → NullAt D ν p) → ∀ x : nodalPts D.X, x.1 ∈ connectedComponent x₀ → ∀ n, (D.c n).at' x = 0) :
    ∃ (N : ℕ) (hN : StrictMono fun n => n + N), Contracted (D.comp hN) fun n => ν (n + N) := by
  classical
  let G : D.X.S → Prop := fun x₀ => D.X.IsUnstableComponent x₀ ∧ ∀ p ∈ connectedComponent x₀, p ∉ D.X.special → NullAt D ν p
  have h1 : ∀ x₀, G x₀ → ∀ᶠ n in atTop, ν n (connectedComponent (D.toY n x₀)) < ħ := fun x₀ hx₀ => by
    have h2 := tendsto_area_of_unresolved (P := D.presentation) h.necks hν ⟨isClosed_connectedComponent, p1ut_isOpen_comp D.X x₀⟩ hx₀.2 (Eventually.of_forall fun n x hx => Or.inr (hu x₀ hx₀.1 hx₀.2 x hx n))
    filter_upwards [h2.eventually (gt_mem_nhds hħ)] with n hn
    obtain ⟨h3, h4⟩ := image_component (P := D.presentation) (n := n) fun x hx => hu x₀ hx₀.1 hx₀.2 x hx n
    rw [inter_eq_left.2 h3, h4] at hn
    exact hn
  have : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  have h2 : ∀ᶠ n in atTop, ∀ C : ConnectedComponents D.X.S, G C.out → ν n (connectedComponent (D.toY n C.out)) < ħ := eventually_all.2 fun C => by
    by_cases hC : G C.out
    · exact (h1 _ hC).mono fun n hn _ => hn
    · exact Eventually.of_forall fun n h => absurd h hC
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine ⟨N, fun _ _ h => Nat.add_lt_add_right h N, fun x => (hd x).imp (fun h n => h (n + N)) fun h n => h (n + N), fun x₀ h3 h4 x hx n => hu x₀ h3 (fun p hp hs => (h4 p hp hs).of_shift) x hx (n + N), fun x₀ h3 h4 n => ?_⟩
  have h4' : ∀ p ∈ connectedComponent x₀, p ∉ D.X.special → NullAt D ν p := fun p hp hs => (h4 p hp hs).of_shift
  have h5 := image_component (P := D.presentation) (n := n + N) fun x hx => hu x₀ h3 h4' x hx (n + N)
  have h6 : (Y (n + N)).IsUnstableComponent (D.toY (n + N) x₀) := GluedPresentation.isUnstable_of_unglued (P := D.presentation) (fun x hx => hu x₀ h3 h4' x hx (n + N)) h3
  -- the representative of the component
  let C : ConnectedComponents D.X.S := ConnectedComponents.mk x₀
  have h7 : connectedComponent C.out = connectedComponent x₀ := ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq C)
  have h8 : C.out ∈ connectedComponent x₀ := h7 ▸ mem_connectedComponent
  have h9 : connectedComponent (D.toY (n + N) x₀) = connectedComponent (D.toY (n + N) C.out) := connectedComponent_eq (h5.2.subset ⟨_, h8, rfl⟩)
  have h10 : ν (n + N) (connectedComponent (D.toY (n + N) x₀)) < ħ := by
    rw [h9]
    exact hN (n + N) (Nat.le_add_left N n) C ⟨(isUnstableComponent_congr h7.symm).1 h3, fun p hp => h4' p (h7 ▸ hp)⟩
  -- the component of `Y_n` is a sphere
  have h11 : ∃ s ∈ D.X.special, s ∈ connectedComponent x₀ := by
    by_contra h12
    push Not at h12
    have hall : ∀ z, z ∈ connectedComponent x₀ := fun z => by_contra fun hz => by
      obtain ⟨x₁, hx₁, -⟩ := exists_outer_node hz
      exact h12 _ (Or.inr x₁.2) hx₁
    refine h.false_of_closed hgap hclosed hall h3 (fun p => h4' p (hall p)) fun l => eq_empty_of_forall_notMem fun ζ hζ => ?_
    rcases hζ with ⟨i, -⟩ | hζ
    · exact h12 _ (Or.inl ⟨i, rfl⟩) (hall _)
    · obtain ⟨p, hpd, rfl⟩ := D.presentation.exists_toY l ζ
      exact h12 p (Or.inr ((GluedPresentation.toY_mem_nodalPts_iff hpd).1 hζ)) (hall p)
  obtain ⟨s, hs, hsx⟩ := h11
  have h14 : D.toY (n + N) s ∈ (Y (n + N)).special := hs.elim (fun ⟨i, hi⟩ => Or.inl ⟨i, by rw [← hi]; exact (GluedPresentation.toY_marked (P := D.presentation) (n + N) i).symm⟩)
    fun hs => Or.inr ((GluedPresentation.toY_mem_nodalPts_iff (P := D.presentation) (h5.1 s hsx)).2 hs)
  obtain ⟨h15, h16⟩ := sphere_of_unstable h6 h14 (h5.2.subset ⟨s, hsx, rfl⟩)
  have h17 := hgap.sphere (n + N) _ h15 h16 h10
  exact ⟨h5.2, h6, h17, hgap.special (n + N) _ h6 h17⟩

/-- **Contraction of the unstable components without area.** -/
theorem LimitData.exists_contraction [∀ n, BorelSpace (Y n).S] {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) (hν : ∀ n y, ν n {y} = 0) (hJ : PointLimit J) (hH : HolSeq J Y a u ν Λ)
    {ħ : ℝ≥0∞} (hħ : 0 < ħ) (hgap : UnstableGap Y ν ħ) (hclosed : ClosedGap E Y a u ν) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (D' : GluedSeq fun n => Y (φ n)) (σ' : ℕ → D'.X.S → ℝ) (a₁ : D'.X.S → ℝ) (u₁ : D'.X.S → Q),
      LimitData (E := E) D' (fun n => a (φ n)) (fun n => u (φ n)) (fun n => ν (φ n)) σ' a₁ u₁ ∧ Contracted D' (fun n => ν (φ n)) ∧ Nat.card (ConnectedComponents D'.X.S) ≤ Nat.card (ConnectedComponents D.X.S) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, Nat.card (ConnectedComponents D.X.S) = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing Y with
  | _ N ih =>
  have : Finite (nodalPts D.X) := (finite_nodalPts D.X).to_subtype
  obtain ⟨φ, hφ, hd⟩ := exists_dichotomy fun n (x : nodalPts D.X) => (D.c n).at' x = 0
  have h1 : LimitData (E := E) (D.comp hφ) (fun n => a (φ n)) (fun n => u (φ n)) (fun n => ν (φ n)) (fun n => σ (φ n)) a₀ u₀ := h.comp hφ
  have hν1 : ∀ n y, ν (φ n) {y} = 0 := fun n => hν (φ n)
  have hgap1 : UnstableGap (fun n => Y (φ n)) (fun n => ν (φ n)) ħ := hgap.comp φ
  have hcl1 := hclosed.comp hφ
  by_cases hres : ∃ x₀, D.X.IsUnstableComponent x₀ ∧ (∀ p ∈ connectedComponent x₀, p ∉ D.X.special → NullAt (D.comp hφ) (fun n => ν (φ n)) p) ∧ ∃ x : nodalPts D.X, x.1 ∈ connectedComponent x₀ ∧ ∀ n, (D.c (φ n)).at' x ≠ 0
  · obtain ⟨x₀, h2, h3, x, h4, h5⟩ := hres
    by_cases h6 : (partner x).1 ∈ connectedComponent x₀
    · exact (h1.false_of_loop hgap1 hcl1 h2 h3 h4 h6 h5).elim
    obtain ⟨N₁, D₁, σ₁, a₁, u₁, h7, h8⟩ := h1.exists_fewer_components hν1 hJ (hH.comp φ) h2 h3 h4 h6 h5
    obtain ⟨ψ, hψ, D₂, σ₂, a₂, u₂, h9, h10, h11⟩ := ih _ (lt_of_lt_of_eq h8 hN) (Y := fun n => Y (φ (n + N₁))) h7 (fun n => hν (φ (n + N₁))) (hH.comp fun n => φ (n + N₁)) (hgap.comp fun n => φ (n + N₁)) (hclosed.comp (φ := fun n => φ (n + N₁)) fun i j hij => hφ (Nat.add_lt_add_right hij N₁)) rfl
    exact ⟨fun n => φ (ψ n + N₁), fun i j hij => hφ (Nat.add_lt_add_right (hψ hij) N₁), D₂, σ₂, a₂, u₂, h9, h10, h11.trans h8.le⟩
  · push Not at hres
    obtain ⟨N₁, hN₁, h2⟩ := h1.exists_contracted_tail hν1 hħ hgap1 hcl1 hd fun x₀ h3 h4 x hx => (hd x).resolve_right fun h5 => by
      obtain ⟨n, hn⟩ := hres x₀ h3 h4 x hx
      exact h5 n hn
    exact ⟨fun n => φ (n + N₁), fun i j hij => hφ (Nat.add_lt_add_right hij N₁), (D.comp hφ).comp hN₁, _, a₀, u₀, h1.comp hN₁, h2, le_rfl⟩

end Hol

end SFT.Compactness

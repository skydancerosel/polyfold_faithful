import SFT.Compactness.FloorConst
import SFT.Compactness.FloorSteps
import SFT.Compactness.NeckPair
import SFT.Compactness.HeightBound

/-!
# The levels of the components of a limit exist

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  The components of the limit which are not trivial cylinders are ordered by the floors of the buildings `B_n` and by the growth of their shifts, `exists_levelOrder`.  A trivial cylinder of the limit is a trivial cylinder of all `B_n`;
it gets a level over its floor, and its shift is moved to the shift of this level.  The proofs are ours.

* `IsLimitCyl.congr`, `kind_ne_none_of_isLimitCyl`: the ends of a trivial cylinder have kinds over orbits.
* `NodeForms.floor_none`, `NodeForms.floor_pos`: the floors on the two sides of a nodal pair.
* **`levelsExist`**: the statement `LevelsExist`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General GWMemoir.General.SmallDiskStructure SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {N M : ℕ} {Φ : Q → RN N} {Y : ℕ → NodalSurface M} {D : GluedSeq Y} {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}
  {rate : EndKind H → ℝ} {κ : nodalPts D.X → EndKind H} {c₀ m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q}

/-! ## 1. The trivial cylinders of the limit -/

/-- The property depends on the component only. -/
theorem IsLimitCyl.congr {X : NodalSurface M} {a₀ : X.S → ℝ} {u₀ : X.S → Q} {x y : X.S} (h : IsLimitCyl H X a₀ u₀ x) (hy : connectedComponent y = connectedComponent x) : IsLimitCyl H X a₀ u₀ y := by
  unfold IsLimitCyl at h ⊢; rwa [hy]

theorem isLimitCyl_iff {X : NodalSurface M} {a₀ : X.S → ℝ} {u₀ : X.S → Q} {x y : X.S} (hy : y ∈ connectedComponent x) : IsLimitCyl H X a₀ u₀ y ↔ IsLimitCyl H X a₀ u₀ x :=
  ⟨fun h => h.congr (connectedComponent_eq hy), fun h => h.congr (connectedComponent_eq hy).symm⟩

/-- **The nodal points of a trivial cylinder of all `B_n` have kinds over orbits.** -/
theorem kind_ne_none_of_isLimitCyl (hN : NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) (hcyl : ∀ x ∉ nodalPts D.X, IsLimitCyl H D.X a₀ u₀ x → (∀ n, (B n).IsVertCyl (D.toY n x)) ∧ ∀ y : nodalPts D.X, y.1 ∈ connectedComponent x → ∀ n, (D.c n).at' y = 0)
    {y : nodalPts D.X} (hy : IsLimitCyl H D.X a₀ u₀ y.1) : (∀ n, (D.c n).at' y = 0) ∧ κ y ≠ none := by
  obtain ⟨x, h1, h2⟩ := exists_notMem_special D.X y.1
  have hc := (hcyl x (fun h => h2 (Or.inr h)) ((isLimitCyl_iff h1).2 hy)).2 y (by rw [← connectedComponent_eq h1]; exact mem_connectedComponent)
  refine ⟨hc, fun h => ?_⟩
  obtain ⟨n, hn⟩ := (hN.node y hc h).exists
  obtain ⟨q, h3, -, h4, h5⟩ := D.exists_near_node (hc n)
  have h6 : (B n).IsVertCyl (D.toY n y.1) := ((hcyl q h3 ((isLimitCyl_iff h4).2 hy)).1 n).congr (connectedComponent_eq h5)
  obtain ⟨-, z, hz, z', hz', h7, -⟩ := h6
  have h8 : D.toY n y.1 ∈ (B n).special := Or.inr (mem_nodalPts_of_mem_nodes (mem_nodes_toY (D := D) (y := y) (hc n))).1
  rcases h7.subset ⟨h8, mem_connectedComponent⟩ with h9 | h9
  · exact hn (h9 ▸ Or.inl hz)
  · exact hn ((show D.toY n y.1 = z' from h9) ▸ Or.inr hz')

/-! ## 2. The floors on the two sides of a nodal pair -/

section Floors

variable {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {fl : D.X.S → ℕ} (hfl : IsLocallyConstant fl) (hB : ∀ n, (B n).IsCurveBuilding J) (h : ∀ᶠ n in atTop, ∀ q ∈ D.𝒟.dom (D.c (φ n)), q ∉ nodalPts D.X → (B (φ n)).floor (D.toY (φ n) q) = fl q)
include hfl hB h

/-- The floor at a nodal point which is not resolved. -/
theorem eventually_floor_node {y : nodalPts D.X} (hc : ∀ n, (D.c n).at' y = 0) : ∀ᶠ n in atTop, (B (φ n)).floor (D.toY (φ n) y.1) = fl y.1 := by
  filter_upwards [h] with n hn
  obtain ⟨q, h1, h2, h3, h4⟩ := D.exists_near_node (hc (φ n))
  rw [← hfl.apply_eq_of_isPreconnected isPreconnected_connectedComponent h3 mem_connectedComponent, ← hn q h2 h1]
  exact ((hB _).floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent h4 mem_connectedComponent).symm

/-- The two sides of a neck are on one floor. -/
theorem floor_of_glued {y : nodalPts D.X} (hc : ∀ n, (D.c n).at' y ≠ 0) : fl (partner y).1 = fl y.1 := by
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨q, h1, q', h2, h3, h4, h5, h6, h7⟩ := D.exists_on_neck (hc (φ n))
  rw [← hfl.apply_eq_of_isPreconnected isPreconnected_connectedComponent h5 mem_connectedComponent, ← hfl.apply_eq_of_isPreconnected isPreconnected_connectedComponent h6 mem_connectedComponent, ← hn q h3 h1, ← hn q' h4 h2, h7]

include hφ

/-- **The two sides of an inner node are on one floor.** -/
theorem NodeForms.floor_none (hN : NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) {y : nodalPts D.X} (hy : κ y = none) : fl (partner y).1 = fl y.1 := by
  rcases hN.par y with hc | hc
  swap
  · exact floor_of_glued hfl hB h hc
  have hc' : ∀ n, (D.c n).at' (partner y) = 0 := fun n => by rw [(D.c n).at_partner]; exact hc n
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((eventually_floor_node hfl hB h hc).and (eventually_floor_node hfl hB h hc')).and (hφ.eventually (hN.node y hc hy))).exists
  rw [← h1, ← h2]
  rcases (hB (φ n)).floor_node _ _ (mem_nodes_toY (D := D) (y := y) (hc (φ n))) with h4 | h4 | h4
  · exact h4.symm
  · exact absurd (Or.inl (Or.inr ⟨_, h4⟩)) h3
  · exact absurd (Or.inr (Or.inr ⟨_, h4⟩)) h3

/-- **At a positive puncture** either the pair is glued, and the shift on the other side tends to `∞`, or the other side is on the next floor. -/
theorem NodeForms.floor_pos (hN : NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) {y : nodalPts D.X} {P : orbits H} (hy : κ y = some (P, true)) :
    ((∀ n, (D.c n).at' y ≠ 0) ∧ fl (partner y).1 = fl y.1 ∧ Tendsto (fun n => σ n (partner y).1 - σ n y.1) atTop atTop) ∨ fl (partner y).1 = fl y.1 + 1 := by
  rcases hN.par y with hc | hc
  · have hc' : ∀ n, (D.c n).at' (partner y) = 0 := fun n => by rw [(D.c n).at_partner]; exact hc n
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((eventually_floor_node hfl hB h hc).and (eventually_floor_node hfl hB h hc')).and (hφ.eventually (hN.iface y hc P true hy))).exists
    refine Or.inr ?_
    rw [← h1, ← h2]
    have h4 : (B (φ n)).IsIface (D.toY (φ n) y.1) (D.toY (φ n) (partner y).1) := h3.2
    exact h4.2
  · refine Or.inl ⟨hc, floor_of_glued hfl hB h hc, ?_⟩
    have h1 := hN.shift y (Or.inl hc)
    have h2 : Tendsto (fun n => neckLen ((D.c n).at' y)) atTop atTop := tendsto_atTop.2 fun r => (tendsto_neckLen (D.c_lim y) r).mono fun n h => (h (hc n)).le
    have h3 : 0 < (κ y).slope := by rw [hy]; change 0 < sgn true * P.1.T; rw [sgn_true, one_mul]; exact P.1.T_pos
    exact (h1.add_atTop (h2.const_mul_atTop h3)).congr fun n => sub_add_cancel _ _

end Floors

/-! ## 3. The levels -/

open Classical in
/-- **The levels exist**, [BEHWZ], 10.2.4: the statement `LevelsExist`, for all `Φ` and all rates. -/
theorem levelsExist (J : H.CompatibleJ) (Φ : Q → RN N) (rate : EndKind H → ℝ) : LevelsExist J Φ rate := by
  intro M Y _ _ B ν hB _ _ hst D σ a₀ u₀ κ c₀ m₀ ϑ₀ q₀ χ κm cm mm qm hD hN _ _ hcyl _
  have hloc : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  -- the floors
  obtain ⟨φ₁, hφ₁, fl, hfl, h1⟩ := D.exists_floor_dom (F := fun n => (B n).floor) (fun n => (hB n).floor_const) (t := fun n => (B n).top) (fun n => (hB n).floor_le) fun n i hi => (hst n i hi).imp fun _ h => h.1
  -- each floor has a component which is not a trivial cylinder
  have h2 : ∀ᶠ n in atTop, (∀ i ≤ (B (φ₁ n)).top, ∃ q ∉ nodalPts D.X, fl q = i ∧ ¬ IsLimitCyl H D.X a₀ u₀ q) ∧ ∀ q ∉ nodalPts D.X, q ∈ D.𝒟.dom (D.c (φ₁ n)) → fl q ≤ (B (φ₁ n)).top := by
    filter_upwards [h1] with n hn
    refine ⟨fun i hi => ?_, fun q hq hq' => by rw [← hn q hq' hq]; exact (hB _).floor_le _⟩
    obtain ⟨y, hy1, hy2⟩ := hst (φ₁ n) i hi
    obtain ⟨y', hy', hs⟩ := exists_notMem_special (Y (φ₁ n)) y
    obtain ⟨q, hq, rfl⟩ := GluedPresentation.exists_toY D.presentation (φ₁ n) y'
    have h7 : q ∉ nodalPts D.X := fun h => hs (Or.inr ((GluedPresentation.toY_mem_nodalPts_iff (P := D.presentation) hq).2 h))
    refine ⟨q, h7, ?_, fun h => hy2 (((hcyl q h7 h).1 (φ₁ n)).congr (connectedComponent_eq hy'))⟩
    rw [← hn q hq h7, ← hy1]
    exact (hB _).floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy' mem_connectedComponent
  obtain ⟨T₀, h3, h4, h5⟩ : ∃ T₀, (∀ q, fl q ≤ T₀) ∧ (∀ i ≤ T₀, ∃ q, fl q = i ∧ ¬ IsLimitCyl H D.X a₀ u₀ q) ∧ ∀ᶠ n in atTop, (B (φ₁ n)).top = T₀ := by
    obtain ⟨n₀, hn₀, -⟩ := h2.exists
    obtain ⟨x₀, -⟩ := hn₀ 0 (Nat.zero_le _)
    obtain ⟨_, ⟨q₁, rfl⟩, hq₁⟩ := exists_max_image (range fl) id hfl.range_finite ⟨_, x₀, rfl⟩
    obtain ⟨q, hq, hs⟩ := exists_notMem_special D.X q₁
    have h4 : q ∉ nodalPts D.X := fun h => hs (Or.inr h)
    have h5 : fl q = fl q₁ := hfl.apply_eq_of_isPreconnected isPreconnected_connectedComponent hq mem_connectedComponent
    have h6 : ∀ᶠ n in atTop, q ∈ D.𝒟.dom (D.c (φ₁ n)) := hφ₁.tendsto_atTop.eventually ((tendsto_id.prodMk (tendsto_const_nhds (x := q))).eventually (D.eventually_mem_dom h4))
    have h7 : ∀ᶠ n in atTop, (B (φ₁ n)).top = fl q₁ := by
      filter_upwards [h2, h6] with n hn hn'
      obtain ⟨q', -, h8, -⟩ := hn.1 _ le_rfl
      exact le_antisymm (h8 ▸ hq₁ _ ⟨q', rfl⟩) (h5 ▸ hn.2 q h4 hn')
    obtain ⟨n, h8, h9⟩ := (h2.and h7).exists
    exact ⟨fl q₁, fun q' => hq₁ _ ⟨q', rfl⟩, fun i hi => (h8.1 i (h9 ▸ hi)).imp fun _ h => h.2, h7⟩
  -- the levels of the components which are not trivial cylinders
  let T := {c : ConnectedComponents D.X.S // ¬ IsLimitCyl H D.X a₀ u₀ c.out}
  have hfin : Finite (ConnectedComponents D.X.S) := finite_components (S := (NodedSurface.ofNodal D.X).S)
  have hout : ∀ x : D.X.S, (ConnectedComponents.mk x).out ∈ connectedComponent x := fun x => by
    have h6 : connectedComponent (ConnectedComponents.mk x).out = connectedComponent x := ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
    rw [← h6]; exact mem_connectedComponent
  have hT : ∀ x, ¬ IsLimitCyl H D.X a₀ u₀ x → ∃ t : T, t.1 = ConnectedComponents.mk x := fun x hx => ⟨⟨_, fun h => hx ((isLimitCyl_iff (hout x)).1 h)⟩, rfl⟩
  let e : T → ℕ := fun t => fl t.1.out
  have he : ∀ (t : T) x, t.1 = ConnectedComponents.mk x → e t = fl x := fun t x h => by
    change fl t.1.out = _
    rw [h]; exact hfl.apply_eq_of_isPreconnected isPreconnected_connectedComponent (hout x) mem_connectedComponent
  have hne : Nonempty T := by
    obtain ⟨q, -, h6⟩ := h4 0 (Nat.zero_le _)
    exact ⟨(hT q h6).choose⟩
  obtain ⟨φ₂, hφ₂, m, lv, hL⟩ := exists_levelOrder e fun t n => σ (φ₁ n) t.1.out
  -- each component of the limit gets a component which is not a trivial cylinder, on the same floor
  have hR : ∀ c : ConnectedComponents D.X.S, ∃ t : T, e t = fl c.out ∧ (¬ IsLimitCyl H D.X a₀ u₀ c.out → t.1 = c) := fun c => by
    by_cases h6 : IsLimitCyl H D.X a₀ u₀ c.out
    · obtain ⟨q, h7, h8⟩ := h4 _ (h3 c.out)
      obtain ⟨t, ht⟩ := hT q h8
      exact ⟨t, (he t q ht).trans h7, fun h => absurd h6 h⟩
    · exact ⟨⟨c, h6⟩, rfl, fun _ => rfl⟩
  choose R hR1 hR2 using hR
  let r : D.X.S → T := fun x => R (ConnectedComponents.mk x)
  have f1 : ∀ x, e (r x) = fl x := fun x => (hR1 _).trans (hfl.apply_eq_of_isPreconnected isPreconnected_connectedComponent (hout x) mem_connectedComponent)
  have f2 : ∀ x, ¬ IsLimitCyl H D.X a₀ u₀ x → ∀ n, σ n (r x).1.out = σ n x := fun x hx n => by
    have h6 : (r x).1 = ConnectedComponents.mk x := hR2 _ fun h => hx ((isLimitCyl_iff (hout x)).1 h)
    rw [h6]; exact (hD.shift n).apply_eq_of_isPreconnected isPreconnected_connectedComponent (hout x) mem_connectedComponent
  have f3 : ∀ x, ∀ y ∈ connectedComponent x, r y = r x := fun x y hy => congrArg R (ConnectedComponents.coe_eq_coe'.2 hy)
  have hrl : IsLocallyConstant r := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy using f3 x y hy
  let s : ℕ → D.X.S → ℝ := fun n x => if IsLimitCyl H D.X a₀ u₀ x then σ (φ₁ (φ₂ n)) (r x).1.out - σ (φ₁ (φ₂ n)) x else 0
  have f4 : ∀ n x, σ (φ₁ (φ₂ n)) x + s n x = σ (φ₁ (φ₂ n)) (r x).1.out := fun n x => by
    by_cases h6 : IsLimitCyl H D.X a₀ u₀ x
    · simp only [s, if_pos h6]; ring
    · simp only [s, if_neg h6]; rw [f2 x h6, add_zero]
  let g : ℕ → ℕ := fun i => e (hL.surj ⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩).choose
  have g1 : ∀ i, ∃ t : T, (lv t : ℕ) = min i m ∧ g i = e t := fun i => ⟨_, congrArg Fin.val (hL.surj ⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩).choose_spec, rfl⟩
  have g2 : ∀ t : T, g (lv t) = e t := fun t => by
    obtain ⟨t', h6, h7⟩ := g1 (lv t)
    rw [h7]
    exact hL.floor _ _ (Fin.ext (h6.trans (min_eq_left (Nat.lt_succ_iff.1 (lv t).2))))
  have g3 : Monotone g := fun i j hij => by
    obtain ⟨t, h6, h7⟩ := g1 i
    obtain ⟨t', h8, h9⟩ := g1 j
    rw [h7, h9]
    exact hL.floor_mono (Fin.le_def.2 (by rw [h6, h8]; exact min_le_min_right _ hij))
  -- each floor has a level
  have g4 : ∀ i ≤ T₀, ∃ t : T, e t = i := fun i hi => by
    obtain ⟨q, h6, h7⟩ := h4 i hi
    obtain ⟨t, ht⟩ := hT q h7
    exact ⟨t, (he t q ht).trans h6⟩
  have g5 : ∀ t : T, e t ≤ T₀ := fun t => h3 _
  -- the two sides of a node of kind `none` or of a neck are not trivial cylinders
  have hfl' : ∀ y : nodalPts D.X, κ y = none ∨ (∀ n, (D.c n).at' y ≠ 0) → ¬ IsLimitCyl H D.X a₀ u₀ y.1 := fun y hy h6 => by
    obtain ⟨h7, h8⟩ := kind_ne_none_of_isLimitCyl hN hcyl h6
    exact hy.elim h8 fun h => h 0 (h7 0)
  have hpar : ∀ y : nodalPts D.X, κ y = none ∨ (∀ n, (D.c n).at' y ≠ 0) → κ (partner y) = none ∨ (∀ n, (D.c n).at' (partner y) ≠ 0) := fun y hy =>
    hy.imp (fun h => by rw [hN.kind, h]; rfl) fun h n => by rw [(D.c n).at_partner]; exact h n
  have hφ := hφ₁.comp hφ₂
  have h1' : ∀ᶠ n in atTop, ∀ q ∈ D.𝒟.dom (D.c (φ₁ n)), q ∉ nodalPts D.X → (B (φ₁ n)).floor (D.toY (φ₁ n) q) = fl q := h1
  have n1 : ∀ y : nodalPts D.X, κ y = none → lv (r (partner y).1) = lv (r y.1) := fun y hy => by
    have h8 : κ (partner y) = none := by rw [hN.kind, hy]; rfl
    refine (hL.lev_eq_iff).2 ⟨by rw [f1, f1]; exact hN.floor_none hφ₁.tendsto_atTop hfl hB h1' hy, _, ((hN.shift (partner y) (Or.inr h8)).comp hφ.tendsto_atTop).congr fun n => ?_⟩
    simp only [comp_apply]
    rw [h8, partner_partner, f2 _ (hfl' y (Or.inl hy)), f2 _ (hfl' _ (Or.inl h8))]
    simp only [EndKind.slope]; ring
  have n2 : ∀ (y : nodalPts D.X) P, κ y = some (P, true) → lv (r y.1) < lv (r (partner y).1) := fun y P hy => by
    refine (hL.lev_lt_iff).2 ?_
    rw [f1, f1]
    rcases hN.floor_pos hφ₁.tendsto_atTop hfl hB h1' hy with ⟨h6, h7, h8⟩ | h6
    · refine Or.inr ⟨h7.symm, (h8.comp hφ.tendsto_atTop).congr fun n => ?_⟩
      simp only [comp_apply]
      rw [f2 _ (hfl' y (Or.inr h6)), f2 _ (hfl' _ (hpar y (Or.inr h6)))]
    · exact Or.inl (by omega)
  have n3 : ∀ y : nodalPts D.X, (∀ n, (D.c n).at' y ≠ 0) → g (lv (r (partner y).1)) = g (lv (r y.1)) := fun y hy => by
    rw [g2, g2, f1, f1]; exact floor_of_glued hfl hB h1' hy
  have n4 : ∀ x ∉ nodalPts D.X, ∀ᶠ n in atTop, (B (φ₁ (φ₂ n))).floor (D.toY (φ₁ (φ₂ n)) x) = g (lv (r x)) := fun x hx => by
    rw [g2, f1]
    have h6 : ∀ᶠ n in atTop, x ∈ D.𝒟.dom (D.c (φ₁ n)) := hφ₁.tendsto_atTop.eventually ((tendsto_id.prodMk (tendsto_const_nhds (x := x))).eventually (D.eventually_mem_dom hx))
    exact hφ₂.tendsto_atTop.eventually ((h1'.and h6).mono fun n h => h.1 x h.2 hx)
  have n5 : ∀ x y : D.X.S, (fun n => σ (φ₁ (φ₂ n)) (r y).1.out - σ (φ₁ (φ₂ n)) (r x).1.out) = fun n => (σ (φ₁ (φ₂ n)) y + s n y) - (σ (φ₁ (φ₂ n)) x + s n x) := fun x y => funext fun n => by rw [f4, f4]
  have n6 : ∀ x y : D.X.S, (lv (r x) : ℕ) = lv (r y) → ∃ c, Tendsto (fun n => (σ (φ₁ (φ₂ n)) y + s n y) - (σ (φ₁ (φ₂ n)) x + s n x)) atTop (𝓝 c) := fun x y hxy => by
    rw [← n5]; exact hL.conv _ _ (Fin.ext hxy)
  have n7 : ∀ x y : D.X.S, (lv (r x) : ℕ) < lv (r y) → g (lv (r x)) = g (lv (r y)) → Tendsto (fun n => (σ (φ₁ (φ₂ n)) y + s n y) - (σ (φ₁ (φ₂ n)) x + s n x)) atTop atTop := fun x y hxy hg => by
    rw [g2, g2] at hg
    rw [← n5]; exact ((hL.lt _ _ (Fin.lt_def.2 hxy)).resolve_left hg.not_lt).2
  refine ⟨φ₁ ∘ φ₂, hφ, m, fun x => lv (r x), g, s, fun n => ?_, fun n x hx => if_neg hx,
  { const := hrl.comp fun t => (lv t : ℕ)
    le := fun x => Nat.lt_succ_iff.1 (lv (r x)).2
    node := fun y hy => congrArg Fin.val (n1 y hy)
    iface := fun y P hy => Fin.lt_def.1 (n2 y P hy)
    glued := fun y hy => n3 y ((hN.par y).resolve_left fun h => hy 0 (h _))
    stable := fun i hi => ?_
    mono := g3
    zero := ?_
    top_eq := ?_
    succ := fun i => ?_
    floor := n4
    conv := n6
    diverge := n7 }⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
    have h6 := f4 n y
    have h7 := f4 n x
    rw [f3 x y hy, (hD.shift _).apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent] at h6
    linarith
  · obtain ⟨t, ht⟩ := hL.surj ⟨i, Nat.lt_succ_of_le hi⟩
    refine ⟨t.1.out, ?_, t.2⟩
    have h6 : r t.1.out = t := (congrArg R (Quotient.out_eq t.1)).trans (Subtype.ext (hR2 _ t.2))
    change (lv (r t.1.out) : ℕ) = i
    rw [h6, ht]
  · obtain ⟨t, h6⟩ := g4 0 (Nat.zero_le _)
    have h7 := g3 (Nat.zero_le (lv t))
    rw [g2, h6] at h7; exact Nat.le_zero.1 h7
  · filter_upwards [hφ₂.tendsto_atTop.eventually h5] with n hn
    change (B (φ₁ (φ₂ n))).top = _
    rw [hn]
    obtain ⟨t, h6⟩ := g4 T₀ le_rfl
    obtain ⟨t', -, h8⟩ := g1 m
    refine le_antisymm ?_ (h8 ▸ g5 t')
    have h7 := g3 (Nat.lt_succ_iff.1 (lv t).2)
    rwa [g2, h6] at h7
  · by_contra h6
    obtain ⟨t', h7, h8⟩ := g1 (i + 1)
    obtain ⟨t, h9⟩ := g4 (g i + 1) (by have := g5 t'; omega)
    have h10 : ¬ (lv t : ℕ) ≤ i := fun h => by have := g3 h; rw [g2, h9] at this; omega
    have h11 := g3 (not_le.1 h10)
    rw [g2, h9] at h11
    exact h6 h11

end SFT.Compactness

import SFT.Compactness.FloorAttach
import SFT.Compactness.FormsComp

/-!
# The floors of a limit: the insertion of trivial cylinders

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  Given floors for which the other side of a nodal pair over an orbit may be several floors higher, and the free punctures may be on any floor, trivial cylinders are inserted, one at a time, until every pair connects neighbouring floors and the free punctures are on the highest and on the lowest floor.

* `IsPreFloored.floor_nodal`, `iface_floor`, `floor_pos`, `floor_neg`: the floors of `B_n` at the nodal pairs which are not glued and at the free punctures.
* `IsPreFloored.exists_gap`: if a cylinder is missing, there is a place for one, on a floor over the same floor of `B_n`.
* `IsPreFloored.insert`: the conditions after the insertion.  No floor is added, so each floor keeps a component which is not a trivial cylinder.
* **`exists_floored`**: after `jumps` insertions, a number which does not depend on `n`, there are floors.
* **`floorsExist_of`**: `LevelsExist`, `TranslatesExist` and `InsertsExist` give `FloorsExist`. The three hypotheses are proved in `LevelsProof.lean`, `CylinderTranslate.lean` and `InsertExists.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {N M : ℕ} {Φ : Q → RN N} {rate : EndKind H → ℝ}
  {Y : ℕ → NodalSurface M} {D : GluedSeq Y} {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {κ : nodalPts D.X → EndKind H} {top : ℕ} {lev : D.X.S → ℕ} {g : ℕ → ℕ}

namespace IsPreFloored

/-! ## 1. The floors of the buildings at the special points -/

/-- The floors correspond at the points of a pair which is not glued. -/
theorem floor_nodal (hL : IsPreFloored D B σ a₀ u₀ κ top lev g) (hB : ∀ n, (B n).IsCurveBuilding J) {y : nodalPts D.X} (h0 : ∀ n, (D.c n).at' y = 0) : ∀ᶠ n in atTop, (B n).floor (D.toY n y.1) = g (lev y.1) := by
  filter_upwards [eventually_floor D (fun n => (hB n).floor_const) hL.const hL.floor] with n hn
  have hd : y.1 ∈ D.𝒟.dom (D.c n) := (SmallDiskStructure.nodal_mem_dom_iff y).2 (h0 n)
  have h1 : ∀ᶠ q in 𝓝 y.1, (B n).floor (D.toY n q) = (B n).floor (D.toY n y.1) := (continuousAt_toY D hd).eventually ((hB n).floor_const.eventually_eq _)
  have h2 : Tendsto (D.𝒟.pt y) (𝓝[≠] 0) (𝓝 y.1) := by
    have h3 := ((SmallDiskStructure.continuousOn_pt (𝒟 := D.𝒟) y).continuousAt (closedBall_mem_nhds (0 : ℂ) one_pos)).tendsto
    rw [SmallDiskStructure.pt_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D.𝒟.pt y z ∉ nodalPts D.X := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)] with z h4 h5
    exact pt_notMem_nodalPts (mem_closedBall_zero_iff.1 h5) h4
  obtain ⟨z, ⟨⟨h4, h5⟩, h6⟩, h7⟩ := ((h2.eventually ((h1.and (hL.const.eventually_eq y.1)).and (SmallDiskStructure.isOpen_dom.mem_nhds hd))).and h3).exists
  rw [← h4, hn _ h6 h7, h5]

/-- **At an interface the floor of `B_n` increases by one.** -/
theorem iface_floor (hL : IsPreFloored D B σ a₀ u₀ κ top lev g) (hB : ∀ n, (B n).IsCurveBuilding J) {c₀ m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q} (hF : NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) {y : nodalPts D.X} (h0 : ∀ n, (D.c n).at' y = 0) {P : orbits H}
    (hy : κ y = some (P, true)) : g (lev (partner y).1) = g (lev y.1) + 1 := by
  have h0' : ∀ n, (D.c n).at' (partner y) = 0 := fun n => by rw [PlumbingPar.at_partner, h0]
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((hL.floor_nodal hB h0).and (hL.floor_nodal hB h0')).and (hF.iface y h0 P true hy)).exists
  have h4 := h3.2
  rw [if_pos rfl] at h4
  rw [← h1, ← h2, h4.2]

variable {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} {κm : Fin M → EndKind H} {cm mm : Fin M → ℝ} {qm : Fin M → Q}

theorem floor_pos (hL : IsPreFloored D B σ a₀ u₀ κ top lev g) (hB : ∀ n, (B n).IsCurveBuilding J) (hM : MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm) {i : Fin M} {P : orbits H} (hi : κm i = some (P, true)) : g (lev (D.X.marked i)) = g top := by
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((hL.floor _ (marked_not_mem_nodalPts i)).and hL.top_eq).and (hM.punct i P true hi)).exists
  have h4 := h3.2
  rw [if_pos rfl] at h4
  rw [← h1, ← h2, toY_marked, (hB n).floor_pos _ h4]

theorem floor_neg (hL : IsPreFloored D B σ a₀ u₀ κ top lev g) (hB : ∀ n, (B n).IsCurveBuilding J) (hM : MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm) {i : Fin M} {P : orbits H} (hi : κm i = some (P, false)) : g (lev (D.X.marked i)) = 0 := by
  obtain ⟨n, h1, h3⟩ := ((hL.floor _ (marked_not_mem_nodalPts i)).and (hM.punct i P false hi)).exists
  have h4 := h3.2
  rw [if_neg Bool.false_ne_true] at h4
  rw [← h1, toY_marked, (hB n).floor_neg _ h4]

/-! ## 2. A place for a trivial cylinder -/

/-- **If a cylinder is missing, there is a place for one**, on a floor which lies over the same floor of `B_n` as the point where it is inserted. -/
theorem exists_gap (hL : IsPreFloored D B σ a₀ u₀ κ top lev g) (hB : ∀ n, (B n).IsCurveBuilding J) {c₀ m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q} (hF : NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) (hM : MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm)
    (h : jumps κ κm top lev ≠ 0) : ∃ x P b j, IsGap κ κm top lev x P b j ∧ g j = g (lev x) := by
  have h1 : (∃ y, nodeJump κ lev y ≠ 0) ∨ ∃ i, markJump κm top lev i ≠ 0 := by
    by_contra h2
    push Not at h2
    exact h (by rw [jumps, Finset.sum_eq_zero fun y _ => h2.1 y, Finset.sum_eq_zero fun i _ => h2.2 i, add_zero])
  rcases h1 with ⟨y, hy⟩ | ⟨i, hi⟩
  · rw [nodeJump] at hy
    split at hy
    swap
    · exact absurd rfl hy
    rename_i P hP
    have hyf := hF.kind y
    rw [hP] at hyf
    have h2 := hL.le (partner y).1
    have h3 := hL.succ (lev y.1)
    have h4 := hL.mono (show lev y.1 ≤ lev y.1 + 1 by omega)
    have h5 := hL.mono (show lev y.1 + 1 ≤ lev (partner y).1 by omega)
    have hup : g (lev y.1 + 1) = g (lev y.1) → ∃ x P b j, IsGap κ κm top lev x P b j ∧ g j = g (lev x) := fun h6 =>
      ⟨y.1, P, true, lev y.1 + 1, ⟨Or.inl ⟨y, rfl, hP⟩, by omega, by rw [if_pos rfl]; omega, fun y' hy' => by rw [if_pos rfl, Subtype.ext hy']; omega⟩, h6⟩
    rcases hF.par y with h0 | h0
    · have h6 := hL.iface_floor hB hF h0 hP
      by_cases h7 : g (lev y.1 + 1) = g (lev y.1)
      · exact hup h7
      · refine ⟨(partner y).1, P, false, lev y.1 + 1, ⟨Or.inl ⟨partner y, rfl, hyf⟩, by omega, by rw [if_neg Bool.false_ne_true]; omega, fun y' hy' => ?_⟩, by omega⟩
        rw [if_neg Bool.false_ne_true, Subtype.ext hy', partner_partner]; omega
    · have h6 := hL.glued y h0
      exact hup (by omega)
  · rw [markJump] at hi
    split at hi
    · rename_i P hP
      have h2 := hL.floor_pos hB hM hP
      have h4 := hL.mono (show lev (D.X.marked i) ≤ lev (D.X.marked i) + 1 by omega)
      have h5 := hL.mono (show lev (D.X.marked i) + 1 ≤ top by omega)
      exact ⟨_, P, true, lev (D.X.marked i) + 1, ⟨Or.inr ⟨i, rfl, hP⟩, by omega, by rw [if_pos rfl]; omega, fun y hy => absurd hy.symm (marked_ne y i)⟩, by omega⟩
    · rename_i P hP
      have h2 := hL.floor_neg hB hM hP
      have h3 := hL.le (D.X.marked i)
      have h4 := hL.mono (show lev (D.X.marked i) - 1 ≤ lev (D.X.marked i) by omega)
      exact ⟨_, P, false, lev (D.X.marked i) - 1, ⟨Or.inr ⟨i, rfl, hP⟩, by omega, by rw [if_neg Bool.false_ne_true]; omega, fun y hy => absurd hy.symm (marked_ne y i)⟩, by omega⟩
    · exact absurd rfl hi

/-- **If no cylinder is missing, these are floors.** -/
theorem isFloored (hL : IsPreFloored D B σ a₀ u₀ κ top lev g) (h : jumps κ κm top lev = 0) : IsFloored D B σ a₀ u₀ κ κm top lev g := by
  rw [jumps, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff] at h
  refine ⟨hL.const, hL.le, hL.node, fun y P hP => ?_, fun i P hP => ?_, fun i P hP => ?_, hL.stable, hL.mono, hL.zero, hL.top_eq, hL.succ, hL.floor, hL.conv, hL.diverge⟩
  · have h1 := h.1 y (Finset.mem_univ _)
    rw [nodeJump, hP] at h1
    have h2 : lev (partner y).1 - lev y.1 - 1 = 0 := h1
    have h3 := hL.iface y P hP
    omega
  · have h1 := h.2 i (Finset.mem_univ _)
    rw [markJump, hP] at h1
    have h2 : top - lev (D.X.marked i) = 0 := h1
    have h3 := hL.le (D.X.marked i)
    omega
  · have h1 := h.2 i (Finset.mem_univ _)
    rw [markJump, hP] at h1
    exact h1

/-! ## 3. The insertion -/

/-- **The conditions after the insertion** of a sphere at `x` on the floor `j`, with the shifts of a component `xj` of this floor. -/
theorem insert (hL : IsPreFloored D B σ a₀ u₀ κ top lev g) {x : D.X.S} {P : orbits H} {b : Bool} {j : ℕ} (hG : IsGap κ κm top lev x P b j) (hg : g j = g (lev x)) {xj : D.X.S} (hj : lev xj = j) (hflip : ∀ y, κ (partner y) = (κ y).flip)
    (hpar : ∀ y, (∀ n, (D.c n).at' y = 0) ∨ ∀ n, (D.c n).at' y ≠ 0) {φ : ℕ → ℕ} (hφ : StrictMono φ) (G : GluedPresentation (attach D.X x) fun n => Y (φ n)) (b₁ : S2 → ℝ) (w₁ : S2 → Q) {κ' : nodalPts (attach D.X x) → EndKind H} (h1 : κ' (nodeBase D.X x) = some (P, b))
    (h2 : κ' (nodeInfty D.X x) = some (P, !b)) (h3 : ∀ y, κ' (nodeOld x y) = κ y) (h4 : ∀ y, (∀ n, (D.c n).at' y = 0) → ∀ n, (G.c n).at' (nodeOld x y) = 0) (h5 : ∀ q ∉ nodalPts D.X, q ≠ x → ∀ᶠ n in atTop, (B (φ n)).floor (G.toY n (Sum.inl q : D.X.S ⊕ S2)) = (B (φ n)).floor (D.toY (φ n) q))
    (h6 : ∀ s : S2, (Sum.inr s : D.X.S ⊕ S2) ∉ nodalPts (attach D.X x) → ∀ q ∈ connectedComponent x, q ∉ nodalPts D.X → ∀ᶠ n in atTop, (B (φ n)).floor (G.toY n (Sum.inr s : D.X.S ⊕ S2)) = (B (φ n)).floor (D.toY (φ n) q)) :
    IsPreFloored G.toGluedSeq (fun n => B (φ n)) (fun n => (Sum.elim (σ (φ n)) fun _ => σ (φ n) xj : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ b₁ : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ w₁ : D.X.S ⊕ S2 → Q) κ' top (levIns x lev j) g := by
  have hx : x ∈ nodalPts D.X ∪ range D.X.marked := by
    rcases hG.kind with ⟨y, rfl, -⟩ | ⟨i, rfl, -⟩
    exacts [Or.inl y.2, Or.inr ⟨i, rfl⟩]
  have hnear := hG.near
  -- a nodal point at `x` has the kind `(P, b)`
  have hkind : ∀ y : nodalPts D.X, y.1 = x → κ y = some (P, b) := fun y hy => by
    rcases hG.kind with ⟨y', h7, h8⟩ | ⟨i, h7, -⟩
    · rwa [Subtype.ext (hy.trans h7.symm)]
    · exact absurd (h7.trans hy.symm) (marked_ne y i)
  have hl : ∀ y : nodalPts D.X, y.1 ≠ x → levIns x lev j (nodeOld x y).1 = lev y.1 := fun y hy => levIns_attachPt lev j hy
  have hl' : ∀ y : nodalPts D.X, y.1 = x → levIns x lev j (nodeOld x y).1 = j := fun y hy => by
    subst hy; exact levIns_attachPt_self lev j
  have hgl : ∀ y : nodalPts D.X, g (levIns x lev j (nodeOld x y).1) = g (lev y.1) := fun y => by
    by_cases hy : y.1 = x
    · rw [hl' y hy, hg, hy]
    · rw [hl y hy]
  have hb : levIns x lev j (nodeBase D.X x).1 = lev x := rfl
  have hi : levIns x lev j (nodeInfty D.X x).1 = j := rfl
  -- the floors and the shifts are those of `X` at the points `r p`
  let r : D.X.S ⊕ S2 → D.X.S := Sum.elim id fun _ => xj
  have hr : ∀ p : D.X.S ⊕ S2, levIns x lev j p = lev (r p) := by rintro (p | p); exacts [rfl, hj.symm]
  have hs : ∀ n (p : D.X.S ⊕ S2), (Sum.elim (σ (φ n)) fun _ => σ (φ n) xj : D.X.S ⊕ S2 → ℝ) p = σ (φ n) (r p) := by rintro n (p | p) <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hL.mono, hL.zero, hφ.tendsto_atTop.eventually hL.top_eq, hL.succ, ?_, ?_, ?_⟩
  · refine (IsLocallyConstant.iff_continuous _).2 ?_
    exact Continuous.sumElim ((IsLocallyConstant.iff_continuous _).1 hL.const) continuous_const
  · intro p
    exact (hr p).trans_le (hL.le _)
  · intro ξ hξ
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · rw [h1] at hξ; cases hξ
    · rw [h2] at hξ; cases hξ
    · rw [h3] at hξ
      have h7 : y.1 ≠ x := fun e => by rw [hkind y e] at hξ; cases hξ
      have h8 : (partner y).1 ≠ x := fun e => by have h9 := hkind _ e; rw [hflip, hξ] at h9; cases h9
      show levIns x lev j (partner (nodeOld x y)).1 = _
      rw [partner_nodeOld, hl _ h7, hl _ h8, hL.node y hξ]
  · intro ξ P' hξ
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · rw [h1] at hξ
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Option.some_injective _ hξ)
      show _ < levIns x lev j (partner (nodeBase D.X x)).1
      rw [partner_nodeBase, hb, hi]
      simpa using hnear
    · rw [h2] at hξ
      have h7 : (!b) = true := (Prod.ext_iff.1 (Option.some_injective _ hξ)).2
      have h8 : b = false := by simpa using h7
      show _ < levIns x lev j (partner (nodeInfty D.X x)).1
      rw [partner_nodeInfty, hb, hi]
      rw [h8] at hnear; simpa using hnear
    · rw [h3] at hξ
      show _ < levIns x lev j (partner (nodeOld x y)).1
      rw [partner_nodeOld]
      have h7 := hL.iface y P' hξ
      by_cases h8 : y.1 = x
      · have h9 := hkind y h8
        rw [hξ] at h9
        have h10 : true = b := (Prod.ext_iff.1 (Option.some_injective _ h9)).2
        have h11 := hG.far y h8
        rw [← h10, if_pos rfl] at h11
        rw [hl' y h8, hl _ fun e => partner_ne_coe y (e.trans h8.symm)]
        exact h11
      · by_cases h9 : (partner y).1 = x
        · have h10 := hkind _ h9
          rw [hflip, hξ] at h10
          have h11 : false = b := (Prod.ext_iff.1 (Option.some_injective _ h10)).2
          have h12 := hG.far _ h9
          rw [← h11, if_neg Bool.false_ne_true, partner_partner] at h12
          rwa [hl y h8, hl' _ h9]
        · rwa [hl y h8, hl _ h9]
  · intro ξ hξ
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · show g (levIns x lev j (partner (nodeBase D.X x)).1) = _
      rw [partner_nodeBase, hb, hi, hg]
    · show g (levIns x lev j (partner (nodeInfty D.X x)).1) = _
      rw [partner_nodeInfty, hb, hi, hg]
    · show g (levIns x lev j (partner (nodeOld x y)).1) = _
      rw [partner_nodeOld, hgl, hgl]
      exact hL.glued y ((hpar y).resolve_left fun h7 => hξ 0 (h4 y h7 0))
  · intro i hi
    obtain ⟨p, hp, hc⟩ := hL.stable i hi
    exact ⟨(Sum.inl p : D.X.S ⊕ S2), hp, fun h7 => hc (IsLimitCyl.of_attach hx h7)⟩
  · rintro (q | s) hq
    · have h7 : q ≠ x := fun e => hq (e ▸ (nodeBase D.X x).2)
      have h8 : q ∉ nodalPts D.X := fun h => hq (inl_mem_nodalPts_iff.2 (Or.inr h))
      filter_upwards [h5 q h8 h7, hφ.tendsto_atTop.eventually (hL.floor q h8)] with n h9 h10
      exact h9.trans h10
    · obtain ⟨q, hq1, hq2⟩ := ((infinite_off_discs D.𝒟 x).nonempty)
      have h8 : q ∉ nodalPts D.X := fun h => hq2 (mem_iUnion.2 ⟨⟨q, h⟩, SmallDiskStructure.self_mem_cdisk _ zero_le_one⟩)
      filter_upwards [h6 s hq q hq1 h8, hφ.tendsto_atTop.eventually (hL.floor q h8)] with n h9 h10
      refine (h9.trans h10).trans ?_
      rw [hL.const.apply_eq_of_isPreconnected isPreconnected_connectedComponent hq1 mem_connectedComponent]
      exact hg.symm
  · intro p q hpq
    obtain ⟨c, hc⟩ := hL.conv _ _ ((hr p).symm.trans (hpq.trans (hr q)))
    exact ⟨c, (hc.comp hφ.tendsto_atTop).congr fun n => (congrArg₂ (· - ·) (hs n q) (hs n p)).symm⟩
  · intro p q hpq hgg
    exact ((hL.diverge _ _ ((hr p).symm.trans_lt (hpq.trans_eq (hr q))) ((congrArg g (hr p)).symm.trans (hgg.trans (congrArg g (hr q))))).comp hφ.tendsto_atTop).congr fun n => (congrArg₂ (· - ·) (hs n q) (hs n p)).symm

end IsPreFloored

/-! ## 4. The induction -/

/-- The conclusion of `FloorsExist` for the whole sequence. -/
def HasFloors (Φ : Q → RN N) (rate : EndKind H → ℝ) {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (ν : ∀ n, Measure (Y n).S) (κm : Fin M → EndKind H) : Prop :=
  ∃ (D' : GluedSeq Y) (σ' : ℕ → D'.X.S → ℝ) (a₁ : D'.X.S → ℝ) (u₁ : D'.X.S → Q) (κ' : nodalPts D'.X → EndKind H) (c₁ m₁ ϑ₁ : nodalPts D'.X → ℝ) (q₁ : nodalPts D'.X → Q) (χ' : Fin M → OpenPartialHomeomorph D'.X.S ℂ) (cm' mm' : Fin M → ℝ) (qm' : Fin M → Q),
    LimitData (E := E) D' (fun n => (B n).a) (fun n => (B n).u) ν σ' a₁ u₁ ∧ NodeForms D' B Φ σ' a₁ u₁ rate κ' c₁ m₁ ϑ₁ q₁ ∧ MarkedFormsStd D' B Φ σ' a₁ u₁ rate χ' κm cm' mm' qm' ∧ MarkedDiscs D' χ' ∧ UnstableHasEnd D'.X u₁ κ' κm ∧
    ∃ (top : ℕ) (lev : D'.X.S → ℕ) (g : ℕ → ℕ), IsFloored D' B σ' a₁ u₁ κ' κm top lev g

/-- **After `m` insertions there are floors**, if `m` cylinders are missing. -/
theorem exists_floored (C : InsertsExist J Φ rate) (m : ℕ) : ∀ {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (ν : ∀ n, Measure (Y n).S), (∀ n, (B n).IsCurveBuilding J) → (∀ n y, ν n {y} = 0) →
    ∀ (D : GluedSeq Y) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (κ : nodalPts D.X → EndKind H) (c₀ m₀ ϑ₀ : nodalPts D.X → ℝ) (q₀ : nodalPts D.X → Q) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ) (κm : Fin M → EndKind H) (cm mm : Fin M → ℝ) (qm : Fin M → Q),
      LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) ν σ a₀ u₀ → NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ → MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm → MarkedDiscs D χ → UnstableHasEnd D.X u₀ κ κm →
      ∀ (top : ℕ) (lev : D.X.S → ℕ) (g : ℕ → ℕ), IsPreFloored D B σ a₀ u₀ κ top lev g → jumps κ κm top lev = m →
      ∃ (φ : ℕ → ℕ) (_ : StrictMono φ), HasFloors Φ rate (fun n => B (φ n)) (fun n => ν (φ n)) κm := by
  induction m with
  | zero =>
    intro Y _ _ B ν hB hν D σ a₀ u₀ κ c₀ m₀ ϑ₀ q₀ χ κm cm mm qm h1 h2 h3 h4 h5 top lev g hL hm
    exact ⟨id, strictMono_id, D, σ, a₀, u₀, κ, c₀, m₀, ϑ₀, q₀, χ, cm, mm, qm, h1, h2, h3, h4, h5, top, lev, g, hL.isFloored hm⟩
  | succ m ih =>
    intro Y _ _ B ν hB hν D σ a₀ u₀ κ c₀ m₀ ϑ₀ q₀ χ κm cm mm qm h1 h2 h3 h4 h5 top lev g hL hm
    obtain ⟨x, P, b, j, hG, hg⟩ := hL.exists_gap hB h2 h3 (by rw [hm]; exact Nat.succ_ne_zero m)
    obtain ⟨xj, hj, -⟩ := hL.stable j hG.le
    have hnear := hG.near
    obtain ⟨φ, hφ, G, b₁, w₁, κ', c₁, m₁, ϑ₁, q₁, χ', cm', mm', qm', k1, k2, k3, k4, k5, k6, -, -, k9, k10, k11⟩ := C B ν hB hν D σ a₀ u₀ κ c₀ m₀ ϑ₀ q₀ χ κm cm mm qm h1 h2 h3 h4 x P b (fun n => σ n xj) hG.kind (by
      cases b with
      | true =>
        have h7 : lev x < lev xj := by rw [hj]; simpa using hnear
        simpa [bsgn] using hL.diverge x xj h7 (by rw [hj, hg])
      | false =>
        have h7 : lev xj < lev x := by rw [hj]; simpa using hnear
        simpa [bsgn] using hL.diverge xj x h7 (by rw [hj, hg])) (fun y hy h0 => by
      have h8 := hL.glued y h0
      have h9 := hG.far y hy
      rw [← hy] at hg
      cases b with
      | true =>
        have h7 : lev xj < lev (partner y).1 := by rw [hj]; simpa using h9
        simpa [bsgn] using hL.diverge xj _ h7 (by rw [hj, hg, h8])
      | false =>
        have h7 : lev (partner y).1 < lev xj := by rw [hj]; simpa using h9
        simpa [bsgn] using hL.diverge _ xj h7 (by rw [hj, hg, h8]))
    have k5' : κ' (nodeInfty D.X x) = some (P, !b) := by
      have h7 : κ' (partner (nodeBase D.X x)) = (κ' (nodeBase D.X x)).flip := k2.kind (nodeBase D.X x)
      rw [partner_nodeBase, k5] at h7
      exact h7
    have hL' := hL.insert hG hg hj h2.kind h2.par hφ G b₁ w₁ k5 k5' k6 k9 k10 k11
    have hm' : jumps (X := attach D.X x) κ' κm top (levIns x lev j) = m := by
      have h7 := hG.jumps h2.kind hL.le k5 k5' k6
      omega
    obtain ⟨φ', hφ', h8⟩ := ih (fun n => B (φ n)) (fun n => ν (φ n)) (fun n => hB _) (fun n => hν _) G.toGluedSeq _ _ _ κ' c₁ m₁ ϑ₁ q₁ χ' κm cm' mm' qm' k1 k2 k3 k4 (h5.attach (by rw [k5]; exact Option.some_ne_none _) (by rw [k5']; exact Option.some_ne_none _) k6) top (levIns x lev j) g hL' hm'
    exact ⟨φ ∘ φ', hφ.comp hφ', h8⟩

/-! ## 5. The floors -/

/-- The conditions do not change if the presentation is followed by automorphisms which preserve the floors. -/
theorem IsPreFloored.transAut (hL : IsPreFloored D B σ a₀ u₀ κ top lev g) {A : ∀ n, (Y n).Iso (Y n)} (hA : ∀ n x, (B n).floor ((A n).φ x) = (B n).floor x) : IsPreFloored (D.transAut A) B σ a₀ u₀ κ top lev g :=
  ⟨hL.const, hL.le, hL.node, hL.iface, hL.glued, hL.stable, hL.mono, hL.zero, hL.top_eq, hL.succ, fun x hx => (hL.floor x hx).mono fun n hn => (hA n _).trans hn, hL.conv, hL.diverge⟩

/-- **The floors exist**, if the levels exist, trivial cylinders can be translated and spheres can be inserted. -/
theorem floorsExist_of (A : LevelsExist J Φ rate) (T : TranslatesExist J Φ rate) (C : InsertsExist J Φ rate) : FloorsExist J Φ rate := by
  intro M Y _ _ B ν hB hν hvert hfl D σ a₀ u₀ κ c₀ m₀ ϑ₀ q₀ χ κm cm mm qm h1 h2 h3 h4 h5 h6
  obtain ⟨φ, hφ, top, lev, g, s, hs1, hs2, hL⟩ := A B ν hB hν hvert hfl D σ a₀ u₀ κ c₀ m₀ ϑ₀ q₀ χ κm cm mm qm h1 h2 h3 h4 h5 h6
  obtain ⟨A', hA1, -, k1, k2, k3⟩ := T (fun n => B (φ n)) (fun n => ν (φ n)) (fun n => hB _) (fun n => hν _) (fun n => hvert _) (D.comp hφ) (fun n => σ (φ n)) a₀ u₀ κ c₀ m₀ ϑ₀ q₀ χ κm cm mm qm (h1.comp hφ) (h2.comp hφ) (h3.comp hφ) (h4.comp hφ)
    (fun x hx hc => ⟨fun n => (h5 x hx hc).1 (φ n), fun y hy n => (h5 x hx hc).2 y hy (φ n)⟩) s hs1 hs2
  obtain ⟨φ', hφ', h7⟩ := exists_floored C _ (fun n => B (φ n)) (fun n => ν (φ n)) (fun n => hB _) (fun n => hν _) ((D.comp hφ).transAut A') _ a₀ u₀ κ c₀ m₀ ϑ₀ q₀ χ κm cm mm qm k1 k2 k3
    ⟨(h4.comp hφ).disc, (h4.comp hφ).disjoint, (h4.comp hφ).struct⟩ h6 top lev g (hL.transAut hA1) rfl
  exact ⟨φ ∘ φ', hφ.comp hφ', h7⟩

end SFT.Compactness

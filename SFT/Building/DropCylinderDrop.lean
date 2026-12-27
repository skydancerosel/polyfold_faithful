import SFT.Building.DropCylinderChain

/-!
# Removing trivial cylinders, 8: the building without the dropped floors

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

Let `W` be a range of floors of a stable building `p` with at least one component which is not a trivial cylinder, and let the trivial cylinders on the floors of `W` which consist of trivial cylinders be orbit cylinders. If these floors are left out, `W` is again a
stable building `y`. Its interface pairs are the chains of `p`, with the composed angles.

* `BuildingData.rank`: the number of the kept floors below a floor.
* **`BuildingData.IsDrop B W m C E`**: `C` is the building which consists of the kept floors `≤ m` of `W`, and `E` is its inclusion.
* **`Building.exists_drop`**: it exists.
* `IsDrop.area_eq`, `IsDrop.special_iff`: areas and special points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.NodedSurface

noncomputable section

namespace SFT

/-- The angle classes of an embedded surface with two parts. -/
theorem NodedSurface.preimage_crossAngle {X Y Z : NodedSurface} {f : Y.S → X.S} {g : Z.S → X.S} (hf : NodedSurface.IsEmb (X := X) (Y := Y) f) (hg : NodedSurface.IsEmb (X := X) (Y := Z) g) (y : Y.S) (z : Z.S) (v w : E2) :
    Prod.map (tm Y X f y) (tm Z X g z) ⁻¹' X.angleClass (f y) (g z) (tm Y X f y v) (tm Z X g z w) = crossAngle Y Z y z v w := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨r, r', hr, hr', θ, h⟩
    refine ⟨r, r', hr, hr', θ, Prod.ext (hf.tm_injective y ?_) (hg.tm_injective z ?_)⟩
    · rw [map_smul, hf.tm_rot]; exact congrArg Prod.fst h
    · rw [map_smul, hg.tm_rot]; exact congrArg Prod.snd h
  · rintro ⟨r, r', hr, hr', θ, h⟩
    refine ⟨r, r', hr, hr', θ, ?_⟩
    rw [h, Prod.map_apply, map_smul, map_smul, hf.tm_rot, hg.tm_rot]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {X : NodedSurface}

namespace BuildingData

open Classical in
/-- The number of the kept floors below the floor `i`. -/
def rank (B : BuildingData H X) (W : Set X.S) (i : ℕ) : ℕ := ((Finset.range i).filter (B.Kept W)).card

section Rank

variable {B : BuildingData H X} {W : Set X.S} {i j : ℕ}

theorem rank_succ_of_kept (h : B.Kept W i) : B.rank W (i + 1) = B.rank W i + 1 := by
  classical
  rw [rank, rank, Finset.range_add_one, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp)]

theorem rank_succ_of_not (h : ¬ B.Kept W i) : B.rank W (i + 1) = B.rank W i := by
  classical
  rw [rank, rank, Finset.range_add_one, Finset.filter_insert, if_neg h]

theorem rank_mono (h : i ≤ j) : B.rank W i ≤ B.rank W j := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem rank_eq_zero (h : ∀ j < i, ¬ B.Kept W j) : B.rank W i = 0 := by
  classical
  exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j hj => h j (Finset.mem_range.1 hj))

theorem rank_lt (hij : i < j) (h : B.Kept W i) : B.rank W i < B.rank W j := by
  have := rank_mono (B := B) (W := W) (Nat.succ_le_of_lt hij)
  rw [Nat.succ_eq_add_one, rank_succ_of_kept h] at this
  omega

end Rank

/-- **`C` is the building of the kept floors `≤ m` of `W`**, with the inclusion `E`: the maps, orbits, punctures, marked points, nodes and trivial cylinders are those of `B`, the interface pairs of `C` are the chains of `B`, and the angles are the composed angles. -/
structure IsDrop (B : BuildingData H X) (W : Set X.S) (m : ℕ) {Y : NodedSurface} (C : BuildingData H Y) (E : Y.S → X.S) : Prop where
  emb : NodedSurface.IsEmb (X := X) (Y := Y) E
  range : range E = {x | x ∈ W ∧ B.floor x ≤ m ∧ B.Kept W (B.floor x)}
  top : C.top + 1 = B.rank W (m + 1)
  floor : ∀ y, C.floor y = B.rank W (B.floor (E y))
  a : ∀ y, C.a y = B.a (E y)
  u : ∀ y, C.u y = B.u (E y)
  orbit : ∀ y, C.orbit y = B.orbit (E y)
  mark : ∀ y, E y ∈ B.mark ↔ y ∈ C.mark
  posAll : ∀ y, E y ∈ B.posAll ↔ y ∈ C.posAll
  negAll : ∀ y, E y ∈ B.negAll ↔ y ∈ C.negAll
  trivial : ∀ y, C.IsTrivialCyl y ↔ B.IsTrivialCyl (E y)
  node : ∀ y y', C.IsNode y y' ↔ B.IsNode (E y) (E y')
  iface : ∀ y y', C.IsIface y y' ↔ ∃ R, Chain B W (E y) (E y') R
  angle : ∀ y y' R, Chain B W (E y) (E y') R → C.angle y y' = Prod.map (tm Y X E y) (tm Y X E y') ⁻¹' R

variable {B : BuildingData H X} {W : Set X.S} {l h m : ℕ} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- One kept floor is a part. -/
theorem IsRange.isPart_floor (hB : B.IsBuilding k δ) (hW : B.IsRange W l h) (hm : B.Kept W m) : B.IsPart {x | x ∈ W ∧ B.floor x = m} m m where
  clopen := hW.clopen.inter ⟨⟨hB.floor_const {i | i = m}ᶜ⟩, hB.floor_const {i | i = m}⟩
  node x y h hx := ⟨hW.node x y h hx.1, h.2 ▸ hx.2⟩
  le := le_rfl
  floor_ge _ hx := hx.2.ge
  floor_le _ hx := hx.2.le
  neg _ hx _ _ := hx.2
  pos _ hx _ _ := hx.2
  nontrivial i h1 h2 := by
    obtain ⟨x, hx, h3, h4⟩ := hm
    exact ⟨x, ⟨hx, h3⟩, h3.trans (le_antisymm h1 h2), h4⟩

/-- **The lowest kept floor.** -/
theorem IsRange.isDrop_floor (hB : B.IsBuilding k δ) (hW : B.IsRange W l h) (hm : B.Kept W m) (h0 : ∀ j < m, ¬ B.Kept W j) :
    IsDrop B W m (B.restrict (hW.isPart_floor hB hm).clopen m m) (X.incl (hW.isPart_floor hB hm).clopen) := by
  have hp := hW.isPart_floor hB hm
  have ha := hp.agree
  have hf : ∀ y, B.floor (X.incl hp.clopen y) = m := fun y => (X.incl_mem hp.clopen y).2
  have hr0 := rank_eq_zero h0
  have hC : ∀ y y', ¬ ∃ R, Chain B W (X.incl hp.clopen y) (X.incl hp.clopen y') R := fun y y' ⟨R, hc⟩ => by
    have := (hc.floors hB).1
    rw [hf, hf] at this; omega
  refine ⟨ha.emb, ?_, ?_, fun y => ?_, ha.a, ha.u, ha.orbit, ha.mark, ha.pos, ha.neg, ha.isTrivialCyl_iff hB.floor_node, fun y y' => (ha.isNode_iff y y').symm, fun y y' => iff_of_false (fun h1 => ?_) (hC y y'),
    fun y y' R hc => (hC y y' ⟨R, hc⟩).elim⟩
  · refine (X.range_incl hp.clopen).trans ?_
    ext x
    refine ⟨fun hx => ⟨hx.1, hx.2.le, hx.2 ▸ hm⟩, fun hx => ⟨hx.1, ?_⟩⟩
    by_contra h1
    exact h0 _ (lt_of_le_of_ne hx.2.1 h1) hx.2.2
  · rw [rank_succ_of_kept hm, hr0]; change m - m + 1 = _; omega
  · rw [hf, hr0]; change B.floor (X.incl hp.clopen y) - m = 0; rw [hf]; omega
  · have h2 := ((ha.isIface_iff y y').2 h1).2
    rw [hf, hf] at h2; omega

/-- A dropped floor does not change anything. -/
theorem IsDrop.succ {Y : NodedSurface} {C : BuildingData H Y} {E : Y.S → X.S} (h : IsDrop B W m C E) (hm : ¬ B.Kept W (m + 1)) : IsDrop B W (m + 1) C E :=
  { h with
    range := by
      rw [h.range]
      ext x
      refine ⟨fun hx => ⟨hx.1, by have := hx.2.1; omega, hx.2.2⟩, fun hx => ⟨hx.1, ?_, hx.2.2⟩⟩
      by_contra h1
      have h2 := hx.2.1
      exact hm (by rw [← show B.floor x = m + 1 by omega]; exact hx.2.2)
    top := by rw [rank_succ_of_not hm]; exact h.top }

namespace IsDrop

variable {Y : NodedSurface} {C : BuildingData H Y} {E : Y.S → X.S} (hD : IsDrop B W m C E)
include hD

/-- A node of `B` with one point on the kept floors lies on them. -/
theorem node_mem (hW : B.IsRange W l m) (y : Y.S) (x : X.S) (hx : B.IsNode (E y) x) : ∃ y', E y' = x := by
  have h1 := hD.range.subset ⟨y, rfl⟩
  exact hD.range.superset ⟨hW.node _ _ hx h1.1, hx.2 ▸ h1.2.1, hx.2 ▸ h1.2.2⟩

/-- **The special points are those of `B`.** -/
theorem special_iff (hW : B.IsRange W l m) (hB : B.IsBuilding k δ) (hC : C.IsBuilding k δ) (y : Y.S) : E y ∈ B.special ↔ y ∈ C.special := by
  rw [mem_special_iff hB.floor_node, mem_special_iff hC.floor_node, hD.mark]
  refine or_congr_right (or_congr (or_congr (hD.posAll y) (hD.negAll y)) ⟨fun ⟨x, hx⟩ => ?_, fun ⟨y', hy⟩ => ⟨_, (hD.node _ _).1 hy⟩⟩)
  obtain ⟨y', rfl⟩ := hD.node_mem hW y x hx
  exact ⟨y', (hD.node _ _).2 hx⟩

/-- **The areas are those of `B`.** -/
theorem area_eq [T2Space Q] (hB : B.IsBuilding k δ) (hC : C.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (y : Y.S) : C.area y = B.area (E y) := by
  have hu : C.u = fun y => B.u (E y) := funext hD.u
  have h1 := hD.emb.surfaceIntegral_eq (hB.integrable hk hδ) (hu ▸ hC.integrable hk hδ) (C := connectedComponent (E y)) isClopen_connectedComponent (hD.emb.isClopen_range.connectedComponent_subset ⟨y, rfl⟩)
  rw [hD.emb.preimage_component, ← hu] at h1
  exact h1

end IsDrop

end BuildingData

namespace Building

open BuildingData

variable {k : ℕ} {δ : OrbitsStar H → ℝ} [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)

include hk hδ in
/-- **One more kept floor.** -/
theorem exists_drop_succ (α : Building H k δ) {W : Set α.dom.S} {l h m : ℕ} (hW : α.data.IsRange W l h) (hO : ∀ q p, q ∈ W → ¬ α.data.Kept W (α.data.floor q) → α.data.IsCylPair q p → α.data.IsOrbitCyl p q)
    (hm : α.data.Kept W (m + 1)) {y : Building H k δ} {E : y.dom.S → α.dom.S} (hD : IsDrop α.data W m y.data E) (h0 : ∃ i ≤ m, α.data.Kept W i) :
    ∃ (y' : Building H k δ) (E' : y'.dom.S → α.dom.S), IsDrop α.data W (m + 1) y'.data E' := by
  classical
  have hB := α.isBuilding
  have hp := hW.isPart_floor hB hm
  let F : Building H k δ := α.restrict hk hδ hp
  let ι : F.dom.S → α.dom.S := α.dom.incl hp.clopen
  have ha : BuildingData.Agree ι F.data α.data (m + 1) := hp.agree
  have hιW : ∀ t, ι t ∈ W ∧ α.data.floor (ι t) = m + 1 := fun t => α.dom.incl_mem hp.clopen t
  have hιs : ∀ x ∈ W, α.data.floor x = m + 1 → ∃ t, ι t = x := fun x hx hf => (α.dom.range_incl hp.clopen).superset ⟨hx, hf⟩
  have hEW : ∀ s, E s ∈ W ∧ α.data.floor (E s) ≤ m ∧ α.data.Kept W (α.data.floor (E s)) := fun s => hD.range.subset ⟨s, rfl⟩
  have hhm : m + 1 ≤ h := by obtain ⟨x, hx, h1, -⟩ := hm; exact h1 ▸ hW.floor_le x hx
  -- between a free positive puncture of `y` and the floor `m + 1` all floors are dropped
  have hfree : ∀ s ∈ y.data.pos, ∀ j, α.data.floor (E s) < j → j < m + 1 → ¬ α.data.Kept W j := fun s hs j h1 h2 h3 => by
    have h4 := y.isBuilding.floor_pos s hs
    rw [hD.floor] at h4
    have h5 := hD.top
    have h6 := rank_lt h1 (hEW s).2.2
    have h7 := rank_lt h2 h3
    omega
  have hFneg : ∀ t, t ∈ F.data.neg ↔ ι t ∈ α.data.negAll := fun t => ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun w hw hwW => by
    have h2 := hw.2
    have h3 : α.data.floor w = m + 1 := hwW.2
    have h4 := (hιW t).2
    change α.data.floor (ι t) = _ at h2
    omega⟩⟩
  have hup : ∀ s : y.data.pos, ∃ t : F.data.neg, ∃ R, Chain α.data W (E s.1) (ι t.1) R := fun s => by
    obtain ⟨q, R, hc, hq⟩ := hW.exists_chain_up hB (hEW s.1).1 ((hD.posAll s.1).2 (Or.inl s.2)) (hEW s.1).2.2 (Nat.lt_succ_of_le (hEW s.1).2.1) hhm (hfree s.1 s.2)
    obtain ⟨t, rfl⟩ := hιs q hc.mem_right.1 hq
    exact ⟨⟨t, (hFneg t).2 hc.mem_right.2⟩, R, hc⟩
  -- a chain which ends on the floor `m + 1` begins at a free puncture of `y`
  have hpos : ∀ s t R, Chain α.data W (E s) (ι t) R → s ∈ y.data.pos := fun s t R hc => by
    rcases (hD.posAll s).1 hc.mem_left.2.2 with h1 | ⟨s', h1⟩
    · exact h1
    · obtain ⟨R', h2⟩ := (hD.iface s s').1 h1
      have h3 := (h2.floors hB).1
      have h4 := (hEW s').2
      exact absurd h4.2 ((hc.floors hB).2 _ h3 (by rw [(hιW t).2]; omega))
  choose e R hR using hup
  have he : Bijective e := by
    refine ⟨fun s s' hs => ?_, fun t => ?_⟩
    · have h1 := hR s
      rw [hs] at h1
      exact Subtype.ext (hD.emb.injective (h1.unique_left hB (hR s')).1)
    · obtain ⟨i, hi, hki, hmax⟩ : ∃ i ≤ m, α.data.Kept W i ∧ ∀ j, i < j → j ≤ m → ¬ α.data.Kept W j := by
        obtain ⟨i₀, h1, h2⟩ := h0
        have h3 := Nat.findGreatest_spec (P := α.data.Kept W) h1 h2
        exact ⟨_, Nat.findGreatest_le m, h3, fun j h4 h5 => Nat.findGreatest_is_greatest h4 h5⟩
      obtain ⟨z, R', hc, hz⟩ := hW.exists_chain_down hB (hιW t.1).1 ((hFneg t.1).1 t.2) hki (by rw [(hιW t.1).2]; omega) fun j h1 h2 => hmax j h1 (by rw [(hιW t.1).2] at h2; omega)
      obtain ⟨s, rfl⟩ := hD.range.superset (show z ∈ _ from ⟨hc.mem_left.1, hz ▸ hi, hc.mem_left.2.1⟩)
      refine ⟨⟨s, hpos s t.1 R' hc⟩, Subtype.ext (ha.emb.injective ?_)⟩
      exact hc.unique_right hB (hR ⟨s, _⟩) (by rw [(hιW _).2, (hιW _).2])
  let M : Matching y F :=
    { e := Equiv.ofBijective e he
      orbit := fun s => by
        rw [hD.orbit, (hR s).orbit hB]
        exact (ha.orbit _).symm
      angle := fun s => Prod.map (tm y.dom α.dom E s.1) (tm F.dom α.dom ι (e s).1) ⁻¹' R s
      isAngle := fun s => by
        obtain ⟨v, w, hv, hw, h1⟩ := (hR s).isAngle hB
        obtain ⟨v, rfl⟩ := hD.emb.tm_surjective s.1 v
        obtain ⟨w, rfl⟩ := ha.emb.tm_surjective (e s).1 w
        refine ⟨v, w, fun h2 => hv (by rw [h2, map_zero]), fun h2 => hw (by rw [h2, map_zero]), ?_⟩
        rw [h1]
        exact NodedSurface.preimage_crossAngle hD.emb ha.emb _ _ _ _
      lim := fun s v hv => by
        obtain ⟨b, h1, h2⟩ := (hR s).angle_match hB hO _ hv
        refine ⟨b, ?_, ha.isDirLimit_iff.2 h2⟩
        rw [show y.data.u = fun z => α.data.u (E z) from funext hD.u]
        exact hD.emb.isDirLimit_iff.2 h1 }
  let G : M.dom.S → α.dom.S := glueFun (α := y) (β := F) E ι
  have hne : ∀ s t, E s ≠ ι t := fun s t h1 => by
    have h2 := (hEW s).2.1
    rw [h1, (hιW t).2] at h2; omega
  have hG : NodedSurface.IsEmb (X := α.dom) (Y := M.dom) G := M.isEmb_glue hD.emb ha.emb hne
  have tl : ∀ s, tm M.dom α.dom G (M.low s) = tm y.dom α.dom E s := fun s => by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := NodedSurface.IsEmb.tm_comp hG M.isEmb_low s v
    rw [M.tm_low] at h1
    exact h1.symm
  have tu : ∀ t, tm M.dom α.dom G (M.upp t) = tm F.dom α.dom ι t := fun t => by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := NodedSurface.IsEmb.tm_comp hG M.isEmb_upp t v
    rw [M.tm_upp] at h1
    exact h1.symm
  have hFf : ∀ t, F.data.floor t = 0 := fun t => by
    have := ha.floor t
    rw [(hιW t).2] at this; omega
  have hFi : ∀ t t', ¬ F.data.IsIface t t' := fun t t' h1 => by have := h1.2; rw [hFf, hFf] at this; omega
  have hcross : ∀ s t R', Chain α.data W (E s) (ι t) R' → ∃ z : y.data.pos, s = z.1 ∧ t = (M.e z).1 ∧ R' = R z := fun s t R' hc => by
    have h1 := hc.unique_right hB (hR ⟨s, hpos s t R' hc⟩) (by rw [(hιW _).2, (hιW _).2])
    have h2 : t = (e ⟨s, hpos s t R' hc⟩).1 := (ha.emb.injective h1).symm
    exact ⟨⟨s, hpos s t R' hc⟩, rfl, h2, (hc.unique_left hB (h1 ▸ hR ⟨s, hpos s t R' hc⟩)).2⟩
  refine ⟨stack hk hδ M, G, hG, ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x x' => ?_, fun x x' => ?_, fun x x' R' hc => ?_⟩
  · ext x
    constructor
    · rintro ⟨w, rfl⟩
      rcases M.cases w with ⟨s, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(hEW s).1, (hEW s).2.1.trans (Nat.le_succ _), (hEW s).2.2⟩
      · exact ⟨(hιW t).1, (hιW t).2.le, by rw [show α.data.floor (G (M.upp t)) = m + 1 from (hιW t).2]; exact hm⟩
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_or_ge (α.data.floor x) (m + 1) with h4 | h4
      · obtain ⟨s, rfl⟩ := hD.range.superset (show x ∈ _ from ⟨h1, Nat.lt_succ_iff.1 h4, h3⟩)
        exact ⟨M.low s, rfl⟩
      · obtain ⟨t, rfl⟩ := hιs x h1 (le_antisymm h2 h4)
        exact ⟨M.upp t, rfl⟩
  · rw [rank_succ_of_kept hm, ← hD.top]
    change y.data.top + (m + 1 - (m + 1)) + 1 + 1 = _; omega
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · exact hD.floor s
    · change F.data.floor t + (y.data.top + 1) = α.data.rank W (α.data.floor (ι t))
      rw [hFf, (hιW t).2, hD.top, zero_add]
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · exact hD.a s
    · exact ha.a t
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · exact hD.u s
    · exact ha.u t
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · exact hD.orbit s
    · exact ha.orbit t
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · exact (hD.mark s).trans (M.agree_low.mark s).symm
    · exact (ha.mark t).trans (M.agree_upp.mark t).symm
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · exact (hD.posAll s).trans (M.agree_low.pos s).symm
    · exact (ha.pos t).trans (M.agree_upp.pos t).symm
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · exact (hD.negAll s).trans (M.agree_low.neg s).symm
    · exact (ha.neg t).trans (M.agree_upp.neg t).symm
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · exact (M.agree_low.isTrivialCyl_iff M.floor_node s).symm.trans (hD.trivial s)
    · exact (M.agree_upp.isTrivialCyl_iff M.floor_node t).symm.trans (ha.isTrivialCyl_iff hB.floor_node t)
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩ <;> rcases M.cases x' with ⟨s', rfl⟩ | ⟨t', rfl⟩
    · exact (M.agree_low.isNode_iff s s').trans (hD.node s s')
    · refine iff_of_false (fun h1 => M.not_isNode _ _ h1.2) fun h1 => ?_
      have h2 := h1.2
      have h3 := (hEW s).2.1
      change α.data.floor (E s) = α.data.floor (ι t') at h2
      rw [(hιW t').2] at h2; omega
    · refine iff_of_false (fun h1 => M.not_isNode _ _ h1.2.symm) fun h1 => ?_
      have h2 := h1.2
      have h3 := (hEW s').2.1
      change α.data.floor (ι t) = α.data.floor (E s') at h2
      rw [(hιW t).2] at h2; omega
    · exact (M.agree_upp.isNode_iff t t').trans (ha.isNode_iff t t').symm
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩ <;> rcases M.cases x' with ⟨s', rfl⟩ | ⟨t', rfl⟩
    · exact (M.isIface_low s s').trans (hD.iface s s')
    · refine (M.isIface_cross s t').trans ⟨?_, fun ⟨R', hc⟩ => ?_⟩
      · rintro ⟨z, rfl, rfl⟩
        exact ⟨R z, hR z⟩
      · obtain ⟨z, h1, h2, -⟩ := hcross s t' R' hc
        exact ⟨z, h1, h2⟩
    · refine iff_of_false (M.not_isIface _ _) fun ⟨R', hc⟩ => ?_
      have h1 := (hc.floors hB).1
      have h2 := (hEW s').2.1
      change α.data.floor (ι t) < α.data.floor (E s') at h1
      rw [(hιW t).2] at h1; omega
    · refine iff_of_false (fun h1 => hFi t t' ((M.isIface_upp t t').1 h1)) fun ⟨R', hc⟩ => ?_
      have h1 := (hc.floors hB).1
      change α.data.floor (ι t) < α.data.floor (ι t') at h1
      rw [(hιW t).2, (hιW t').2] at h1; omega
  · rcases M.cases x with ⟨s, rfl⟩ | ⟨t, rfl⟩ <;> rcases M.cases x' with ⟨s', rfl⟩ | ⟨t', rfl⟩
    · change M.data.angle (M.low s) (M.low s') = Prod.map (tm M.dom α.dom G (M.low s)) (tm M.dom α.dom G (M.low s')) ⁻¹' R'
      rw [tl, tl]; exact hD.angle s s' R' hc
    · obtain ⟨z, rfl, rfl, rfl⟩ := hcross s t' R' hc
      change M.data.angle (M.low z.1) (M.upp (M.e z).1) = Prod.map (tm M.dom α.dom G (M.low z.1)) (tm M.dom α.dom G (M.upp (M.e z).1)) ⁻¹' R z
      rw [tl, tu]
      ext v
      refine ⟨fun ⟨z', h1, _, h2⟩ => ?_, fun h1 => ⟨z, rfl, rfl, h1⟩⟩
      rwa [Subtype.ext h1]
    · have h1 := (hc.floors hB).1
      have h2 := (hEW s').2.1
      change α.data.floor (ι t) < α.data.floor (E s') at h1
      rw [(hιW t).2] at h1; omega
    · have h1 := (hc.floors hB).1
      change α.data.floor (ι t) < α.data.floor (ι t') at h1
      rw [(hιW t).2, (hιW t').2] at h1; omega

include hk hδ in
/-- **The building without the dropped floors.** Let `W` be a range of floors of a stable building with a component which is not a trivial cylinder, and let the trivial cylinders on the floors which consist of trivial cylinders only be orbit cylinders. Then the
kept floors of `W` form a stable building, whose interface pairs are the chains, with the composed angles. -/
theorem exists_drop (α : Building H k δ) {W : Set α.dom.S} {l h : ℕ} (hW : α.data.IsRange W l h) (hO : ∀ q p, q ∈ W → ¬ α.data.Kept W (α.data.floor q) → α.data.IsCylPair q p → α.data.IsOrbitCyl p q)
    (hne : ∃ x ∈ W, ¬ α.data.IsTrivialCyl x) : ∃ (y : Building H k δ) (E : y.dom.S → α.dom.S), IsDrop α.data W h y.data E := by
  have key : ∀ m, (∃ i ≤ m, α.data.Kept W i) → ∃ (y : Building H k δ) (E : y.dom.S → α.dom.S), IsDrop α.data W m y.data E := fun m => by
    have hfirst : ∀ m, α.data.Kept W m → (∀ j < m, ¬ α.data.Kept W j) → ∃ (y : Building H k δ) (E : y.dom.S → α.dom.S), IsDrop α.data W m y.data E := fun m hm h0 =>
      ⟨α.restrict hk hδ (hW.isPart_floor α.isBuilding hm), _, hW.isDrop_floor α.isBuilding hm h0⟩
    induction m with
    | zero =>
      rintro ⟨i, hi, hki⟩
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact hfirst 0 hki fun j hj => absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      intro h1
      by_cases hm : α.data.Kept W (m + 1)
      · by_cases h0 : ∃ i ≤ m, α.data.Kept W i
        · obtain ⟨y, E, hD⟩ := ih h0
          exact exists_drop_succ hk hδ α hW hO hm hD h0
        · push Not at h0
          exact hfirst _ hm fun j hj => h0 j (Nat.lt_succ_iff.1 hj)
      · obtain ⟨i, hi, hki⟩ := h1
        obtain ⟨y, E, hD⟩ := ih ⟨i, by
          by_contra h2
          exact hm (by rwa [← show i = m + 1 by omega]), hki⟩
        exact ⟨y, E, hD.succ hm⟩
  obtain ⟨x, hx, hxt⟩ := hne
  exact key h ⟨_, hW.floor_le x hx, x, hx, rfl, hxt⟩

end Building

end SFT

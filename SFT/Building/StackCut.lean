import SFT.Building.Stack

/-!
# Every building with an interface is stacked

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4: cutting a building `α = (α₀, b̂₁, …, α_d)` at an interface `m` gives the building of the floors
`≤ m`, the building of the floors `> m`, and the matching `b̂_{m+1}`; stacking gives back `α`.

* **`Building.cutMatching`**: the matching of the lower and of the upper part.
* **`Building.stackCutIso`**: `stack` of the lower and the upper part is isomorphic to `α`.
* `Building.top_lower`, `Building.top_upper`: the heights.
* **`Building.exists_stack_ellipsoid`**: an example over `S³` with a non-degenerate structure: two buildings of height one and a matching with a puncture over an orbit with covering number `2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- The inclusion of a part is the identity on tangent vectors. -/
theorem NodedSurface.tm_incl (X : NodedSurface) {W : Set X.S} (hW : IsClopen W) (y : (X.clopen hW).S) : tm (X.clopen hW) X (X.incl hW) y = ContinuousLinearMap.id ℝ E2 :=
  mfderiv_opens_val (U := ⟨W, hW.2⟩) y

namespace BuildingData

/-- The data agree with themselves. -/
theorem Agree.refl {X : NodedSurface} (B : BuildingData H X) : Agree (fun x : X.S => x) B B 0 where
  emb := NodedSurface.isEmb_iso (NodedSurface.Iso.refl X)
  floor _ := rfl
  nodes _ _ := Iff.rfl
  node_mem _ x _ := ⟨x, rfl⟩
  mark _ := Iff.rfl
  pos _ := Iff.rfl
  neg _ := Iff.rfl
  orbit _ := rfl
  a _ := rfl
  u _ := rfl
  angle y y' := by
    have h : ∀ y, tm X X (fun x : X.S => x) y = ContinuousLinearMap.id ℝ E2 := fun y => mfderiv_id
    rw [h, h]; rfl

end BuildingData

namespace Building

private theorem eq_of_nodes' {X : NodedSurface} {x y z : X.S} (h : s(y, x) ∈ X.nodes) (h' : s(z, x) ∈ X.nodes) : y = z :=
  BuildingData.eq_of_nodes (x := x) (by rw [Sym2.eq_swap]; exact h) (by rw [Sym2.eq_swap]; exact h')

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {m : ℕ} (α : WithIface H k δ m)

/-- The part below the interface `m`. -/
abbrev lower : Building H k δ := (lowerFunctor hk hδ m).obj α

/-- The part above the interface `m`. -/
abbrev upper : Building H k δ := (upperFunctor hk hδ m).obj α

/-- The inclusions. -/
def inL : (lower hk hδ α).dom.S → α.1.dom.S := ((lowerPart m).obj α).incl hk hδ

/-- The inclusions. -/
def inU : (upper hk hδ α).dom.S → α.1.dom.S := ((upperPart m).obj α).incl hk hδ

theorem agree_inL : BuildingData.Agree (inL hk hδ α) (lower hk hδ α).data α.1.data 0 := ((lowerPart m).obj α).agree hk hδ

theorem agree_inU : BuildingData.Agree (inU hk hδ α) (upper hk hδ α).data α.1.data (m + 1) := ((upperPart m).obj α).agree hk hδ

theorem tm_inL (y : (lower hk hδ α).dom.S) : tm (lower hk hδ α).dom α.1.dom (inL hk hδ α) y = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_incl _ ((lowerPart m).obj α).isPart.clopen y

theorem tm_inU (y : (upper hk hδ α).dom.S) : tm (upper hk hδ α).dom α.1.dom (inU hk hδ α) y = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_incl _ ((upperPart m).obj α).isPart.clopen y

/-- **The height of the lower part.** -/
theorem top_lower : (lower hk hδ α).data.top = m := rfl

/-- **The height of the upper part.** -/
theorem top_upper : (upper hk hδ α).data.top = α.1.data.top - (m + 1) := rfl

theorem floor_inL (y : (lower hk hδ α).dom.S) : α.1.data.floor (inL hk hδ α y) ≤ m := ((lowerPart m).obj α).isPart.floor_le _ (NodedSurface.incl_mem _ ((lowerPart m).obj α).isPart.clopen y)

theorem floor_inU (y : (upper hk hδ α).dom.S) : m < α.1.data.floor (inU hk hδ α y) := ((upperPart m).obj α).isPart.floor_ge _ (NodedSurface.incl_mem _ ((upperPart m).obj α).isPart.clopen y)

theorem exists_inL {x : α.1.dom.S} (h : α.1.data.floor x ≤ m) : ∃ y, inL hk hδ α y = x := (((lowerPart m).obj α).range_incl hk hδ).superset h

theorem exists_inU {x : α.1.dom.S} (h : m < α.1.data.floor x) : ∃ y, inU hk hδ α y = x := (((upperPart m).obj α).range_incl hk hδ).superset h

/-- The positive punctures of the lower part are the lower points of the interface pairs `m`. -/
theorem mem_pos_lower {y : (lower hk hδ α).dom.S} : y ∈ (lower hk hδ α).data.pos ↔ ∃ y', α.1.data.IsIface (inL hk hδ α y) (inU hk hδ α y') := by
  constructor
  · rintro ⟨h1 | ⟨w, hw⟩, h2⟩
    · have h3 := α.1.isBuilding.floor_pos _ h1
      have h4 := floor_inL hk hδ α y
      have h5 : m < α.1.data.top := α.2
      change α.1.data.floor (inL hk hδ α y) = _ at h3
      omega
    · obtain ⟨y', rfl⟩ := exists_inU hk hδ α (not_le.1 (h2 w hw))
      exact ⟨y', hw⟩
  · rintro ⟨y', h⟩
    refine ⟨Or.inr ⟨_, h⟩, fun w hw => ?_⟩
    rw [← BuildingData.eq_of_nodes h.1 hw.1]
    exact not_le.2 (floor_inU hk hδ α y')

/-- The negative punctures of the upper part are the upper points of the interface pairs `m`. -/
theorem mem_neg_upper {y' : (upper hk hδ α).dom.S} : y' ∈ (upper hk hδ α).data.neg ↔ ∃ y, α.1.data.IsIface (inL hk hδ α y) (inU hk hδ α y') := by
  constructor
  · rintro ⟨h1 | ⟨w, hw⟩, h2⟩
    · have h3 := α.1.isBuilding.floor_neg _ h1
      have h4 := floor_inU hk hδ α y'
      change α.1.data.floor (inU hk hδ α y') = _ at h3
      omega
    · obtain ⟨y, rfl⟩ := exists_inL hk hδ α (not_lt.1 (h2 w hw))
      exact ⟨y, hw⟩
  · rintro ⟨y, h⟩
    refine ⟨Or.inr ⟨_, h⟩, fun w hw => ?_⟩
    rw [← eq_of_nodes' h.1 hw.1]
    exact not_lt.2 (floor_inL hk hδ α y)

/-- The partner of a puncture. -/
private def partner (z : (lower hk hδ α).data.pos) : (upper hk hδ α).data.neg :=
  ⟨((mem_pos_lower hk hδ α).1 z.2).choose, (mem_neg_upper hk hδ α).2 ⟨_, ((mem_pos_lower hk hδ α).1 z.2).choose_spec⟩⟩

private theorem iface_partner (z : (lower hk hδ α).data.pos) : α.1.data.IsIface (inL hk hδ α z.1) (inU hk hδ α (partner hk hδ α z).1) :=
  ((mem_pos_lower hk hδ α).1 z.2).choose_spec

private theorem partner_bijective : Bijective (partner hk hδ α) := by
  constructor
  · intro z z' h
    have h1 := iface_partner hk hδ α z
    have h2 := iface_partner hk hδ α z'
    rw [← h] at h2
    exact Subtype.ext ((agree_inL hk hδ α).emb.injective (eq_of_nodes' h1.1 h2.1))
  · intro y'
    obtain ⟨y, hy⟩ := (mem_neg_upper hk hδ α).1 y'.2
    refine ⟨⟨y, (mem_pos_lower hk hδ α).2 ⟨_, hy⟩⟩, Subtype.ext ((agree_inU hk hδ α).emb.injective (BuildingData.eq_of_nodes (iface_partner hk hδ α _).1 hy.1))⟩

/-- **The matching at the interface `m`.** -/
def cutMatching : Matching (lower hk hδ α) (upper hk hδ α) where
  e := Equiv.ofBijective _ (partner_bijective hk hδ α)
  orbit z := by
    rw [(agree_inL hk hδ α).orbit, (agree_inU hk hδ α).orbit]
    exact α.1.isBuilding.orbit_iface _ _ (iface_partner hk hδ α z)
  angle z := α.1.data.angle (inL hk hδ α z.1) (inU hk hδ α (partner hk hδ α z).1)
  isAngle z := α.1.isBuilding.angle_iface _ _ (iface_partner hk hδ α z)
  lim z v hv := by
    obtain ⟨q, h1, h2⟩ := α.1.isBuilding.angle_match _ _ v hv
    refine ⟨q, (agree_inL hk hδ α).isDirLimit_iff.2 ?_, (agree_inU hk hδ α).isDirLimit_iff.2 ?_⟩
    · rw [tm_inL]; exact h1
    · rw [tm_inU]; exact h2

theorem iface_cutMatching (z : (lower hk hδ α).data.pos) : α.1.data.IsIface (inL hk hδ α z.1) (inU hk hδ α ((cutMatching hk hδ α).e z).1) := iface_partner hk hδ α z

/-- The interface pairs `m` are the pairs of the matching. -/
theorem isIface_iff_cutMatching (y : (lower hk hδ α).dom.S) (y' : (upper hk hδ α).dom.S) :
    α.1.data.IsIface (inL hk hδ α y) (inU hk hδ α y') ↔ ∃ z, y = z.1 ∧ y' = ((cutMatching hk hδ α).e z).1 := by
  constructor
  · intro h
    have hy := (mem_pos_lower hk hδ α).2 ⟨_, h⟩
    exact ⟨⟨y, hy⟩, rfl, (agree_inU hk hδ α).emb.injective (BuildingData.eq_of_nodes h.1 (iface_cutMatching hk hδ α ⟨y, hy⟩).1)⟩
  · rintro ⟨z, rfl, rfl⟩
    exact iface_cutMatching hk hδ α z

/-- The map from the stacked surface to the surface of `α`. -/
def unstack : (cutMatching hk hδ α).dom.S → α.1.dom.S := glueFun (α := lower hk hδ α) (β := upper hk hδ α) (inL hk hδ α) (inU hk hδ α)

theorem isEmb_unstack : NodedSurface.IsEmb (X := α.1.dom) (Y := (cutMatching hk hδ α).dom) (unstack hk hδ α) :=
  (cutMatching hk hδ α).isEmb_glue (agree_inL hk hδ α).emb (agree_inU hk hδ α).emb fun y y' h => by
    have h1 := floor_inL hk hδ α y
    have h2 := floor_inU hk hδ α y'
    rw [h] at h1; omega

theorem unstack_surjective : Surjective (unstack hk hδ α) := fun x => by
  rcases le_or_gt (α.1.data.floor x) m with h | h
  · obtain ⟨y, rfl⟩ := exists_inL hk hδ α h
    exact ⟨(cutMatching hk hδ α).low y, rfl⟩
  · obtain ⟨y, rfl⟩ := exists_inU hk hδ α h
    exact ⟨(cutMatching hk hδ α).upp y, rfl⟩

theorem tm_unstack (x : (cutMatching hk hδ α).dom.S) : tm (cutMatching hk hδ α).dom α.1.dom (unstack hk hδ α) x = ContinuousLinearMap.id ℝ E2 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rcases (cutMatching hk hδ α).cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have h1 := (isEmb_unstack hk hδ α).tm_comp (cutMatching hk hδ α).isEmb_low y v
    rw [(cutMatching hk hδ α).tm_low] at h1
    refine h1.symm.trans ?_
    exact congrArg (fun L : E2 →L[ℝ] E2 => L v) (tm_inL hk hδ α y)
  · have h1 := (isEmb_unstack hk hδ α).tm_comp (cutMatching hk hδ α).isEmb_upp y v
    rw [(cutMatching hk hδ α).tm_upp] at h1
    refine h1.symm.trans ?_
    exact congrArg (fun L : E2 →L[ℝ] E2 => L v) (tm_inU hk hδ α y)

theorem floor_unstack (x : (cutMatching hk hδ α).dom.S) : α.1.data.floor (unstack hk hδ α x) = (cutMatching hk hδ α).data.floor x + 0 := by
  rcases (cutMatching hk hδ α).cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact (agree_inL hk hδ α).floor y
  · exact (agree_inU hk hδ α).floor y

theorem nodes_unstack (x x' : (cutMatching hk hδ α).dom.S) : s(unstack hk hδ α x, unstack hk hδ α x') ∈ α.1.dom.nodes ↔ s(x, x') ∈ (cutMatching hk hδ α).dom.nodes := by
  have key : ∀ y y', s(inL hk hδ α y, inU hk hδ α y') ∈ α.1.dom.nodes ↔ s((cutMatching hk hδ α).low y, (cutMatching hk hδ α).upp y') ∈ (cutMatching hk hδ α).dom.nodes := fun y y' => by
    rw [Matching.mem_nodes_cross, ← isIface_iff_cutMatching]
    refine ⟨fun h => ?_, fun h => h.1⟩
    have h1 := floor_inL hk hδ α y
    have h2 := floor_inU hk hδ α y'
    rcases α.1.isBuilding.floor_node _ _ h with h3 | h3 | h3
    · omega
    · exact h3
    · have := h3.2; omega
  rcases (cutMatching hk hδ α).cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rcases (cutMatching hk hδ α).cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
  · exact ((agree_inL hk hδ α).nodes y y').trans (cutMatching hk hδ α).mem_nodes_low.symm
  · exact key y y'
  · rw [Sym2.eq_swap, Sym2.eq_swap (a := (cutMatching hk hδ α).upp y)]; exact key y' y
  · exact ((agree_inU hk hδ α).nodes y y').trans (cutMatching hk hδ α).mem_nodes_upp.symm

theorem isIface_unstack (x x' : (cutMatching hk hδ α).dom.S) : α.1.data.IsIface (unstack hk hδ α x) (unstack hk hδ α x') ↔ (cutMatching hk hδ α).data.IsIface x x' := by
  rw [BuildingData.IsIface, BuildingData.IsIface, nodes_unstack, floor_unstack, floor_unstack]; rfl

/-- The stacked data are those of `α`. -/
theorem agree_unstack : BuildingData.Agree (unstack hk hδ α) (stack hk hδ (cutMatching hk hδ α)).data α.1.data 0 where
  emb := isEmb_unstack hk hδ α
  floor := floor_unstack hk hδ α
  nodes := nodes_unstack hk hδ α
  node_mem _ x _ := unstack_surjective hk hδ α x
  mark x := by rcases (cutMatching hk hδ α).cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rfl
  pos x := by
    refine Iff.trans ?_ (or_congr_right (b := ∃ x', α.1.data.IsIface (unstack hk hδ α x) x')
      ⟨fun ⟨x', h⟩ => ?_, fun ⟨x', h⟩ => ⟨_, (isIface_unstack hk hδ α x x').2 h⟩⟩)
    · by_cases h : ∃ x', α.1.data.IsIface (unstack hk hδ α x) x'
      · exact iff_of_true (Or.inr h) (Or.inr h)
      · refine or_congr_left ?_
        rcases (cutMatching hk hδ α).cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · refine iff_of_false (fun h1 => ?_) fun h1 => h1
          have h3 := α.1.isBuilding.floor_pos _ h1
          have h4 : α.1.data.floor (unstack hk hδ α ((cutMatching hk hδ α).low y)) ≤ m := floor_inL hk hδ α y
          have h5 : m < α.1.data.top := α.2
          omega
        · exact ⟨fun h1 => ⟨Or.inl h1, fun w hw => (h ⟨w, hw⟩).elim⟩, fun h1 => h1.1.resolve_right h⟩
    · obtain ⟨x', rfl⟩ := unstack_surjective hk hδ α x'
      exact ⟨x', (isIface_unstack hk hδ α x x').1 h⟩
  neg x := by
    refine Iff.trans ?_ (or_congr_right (b := ∃ x', α.1.data.IsIface x' (unstack hk hδ α x))
      ⟨fun ⟨x', h⟩ => ?_, fun ⟨x', h⟩ => ⟨_, (isIface_unstack hk hδ α x' x).2 h⟩⟩)
    · by_cases h : ∃ x', α.1.data.IsIface x' (unstack hk hδ α x)
      · exact iff_of_true (Or.inr h) (Or.inr h)
      · refine or_congr_left ?_
        rcases (cutMatching hk hδ α).cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact ⟨fun h1 => ⟨Or.inl h1, fun w hw => (h ⟨w, hw⟩).elim⟩, fun h1 => h1.1.resolve_right h⟩
        · refine iff_of_false (fun h1 => ?_) fun h1 => h1
          have h3 := α.1.isBuilding.floor_neg _ h1
          have h4 : m < α.1.data.floor (unstack hk hδ α ((cutMatching hk hδ α).upp y)) := floor_inU hk hδ α y
          omega
    · obtain ⟨x', rfl⟩ := unstack_surjective hk hδ α x'
      exact ⟨x', (isIface_unstack hk hδ α x' x).1 h⟩
  orbit x := by rcases (cutMatching hk hδ α).cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rfl
  a x := by rcases (cutMatching hk hδ α).cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rfl
  u x := by rcases (cutMatching hk hδ α).cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rfl
  angle x x' := by
    rw [tm_unstack, tm_unstack]
    change _ = α.1.data.angle (unstack hk hδ α x) (unstack hk hδ α x')
    rcases (cutMatching hk hδ α).cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rcases (cutMatching hk hδ α).cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · rfl
    · change {v | ∃ z, y = z.1 ∧ y' = ((cutMatching hk hδ α).e z).1 ∧ v ∈ (cutMatching hk hδ α).angle z} = α.1.data.angle (inL hk hδ α y) (inU hk hδ α y')
      ext v
      constructor
      · rintro ⟨z, rfl, rfl, hv⟩; exact hv
      · intro hv
        have h1 : α.1.data.IsIface (inL hk hδ α y) (inU hk hδ α y') := by
          by_contra h
          rw [α.1.isBuilding.angle_empty _ _ h] at hv; exact hv
        obtain ⟨z, rfl, rfl⟩ := (isIface_iff_cutMatching hk hδ α y y').1 h1
        exact ⟨z, rfl, rfl, hv⟩
    · change ∅ = α.1.data.angle (inU hk hδ α y) (inL hk hδ α y')
      refine (α.1.isBuilding.angle_empty _ _ fun h => ?_).symm
      have h1 := floor_inL hk hδ α y'
      have h2 := floor_inU hk hδ α y
      have := h.2; omega
    · rfl

/-- **Cutting at an interface and stacking gives back the building.** -/
def stackCutIso : Iso (stack hk hδ (cutMatching hk hδ α)) α.1 :=
  isoOfAgree (β₁ := α.1) (β₂ := α.1) (agree_unstack hk hδ α) (BuildingData.Agree.refl α.1.data) (Iso.refl _) (by
    ext x
    refine iff_of_true ?_ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := unstack_surjective hk hδ α x
    exact ⟨y, trivial, rfl⟩)

/-- **Example**: over `S³` with a non-degenerate structure there are two buildings of height one and a matching between them which contains a puncture over an orbit with covering number `2`. -/
theorem exists_stack_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    CompactSpace S3 ∧ (ellSH hb).IsNondegenerate ∧ ∃ (δ : WeightSequence (ellCJ hb)) (α β : Building (ellSH hb) 3 (δ.δ 0).δ) (M : Matching α β) (z : α.data.pos) (P : orbits (ellSH hb)),
      α.data.top = 0 ∧ β.data.top = 0 ∧ α.data.orbit z.1 = some P ∧ P.1.k = 2 ∧ (stack le_rfl (δ.δ 0).pos M).data.top = 1 := by
  obtain ⟨h1, h2, δ, α, P, z, z', hP, htop, hz, -, hi, -⟩ := exists_building_height_two hb hirr
  let α' : WithIface (ellSH hb) 3 (δ.δ 0).δ 0 := ⟨α, by omega⟩
  have h3 : α.data.IsIface z z' := (hi z z').2 ⟨rfl, rfl⟩
  have h4 : α.data.floor z = 0 ∧ α.data.floor z' = 1 := by
    have h5 := h3.2
    have h6 := α.isBuilding.floor_le z'
    omega
  obtain ⟨y, hy⟩ := exists_inL le_rfl (δ.δ 0).pos α' (x := z) h4.1.le
  obtain ⟨y', hy'⟩ := exists_inU le_rfl (δ.δ 0).pos α' (x := z') (lt_of_lt_of_eq Nat.zero_lt_one h4.2.symm)
  refine ⟨h1, h2, δ, _, _, cutMatching le_rfl (δ.δ 0).pos α', ⟨y, (mem_pos_lower le_rfl (δ.δ 0).pos α').2 ⟨y', by rw [hy, hy']; exact h3⟩⟩, P, rfl, ?_, ?_, hP, ?_⟩
  · change α.data.top - (0 + 1) = 0; omega
  · rw [(agree_inL le_rfl (δ.δ 0).pos α').orbit, hy]; exact hz
  · change 0 + (α.data.top - (0 + 1)) + 1 = 1; omega

end Building

end SFT

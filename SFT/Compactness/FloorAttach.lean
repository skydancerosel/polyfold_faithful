import SFT.Compactness.FloorSteps
import SFT.Compactness.GluedPubForms
import SFT.Building.MarksStable

/-!
# The components after the insertion of a sphere

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  The surface `attach X x` is the disjoint union of `X` and a sphere, with a new nodal pair `{x, ∞}`, and the point `0` of the sphere takes the place of `x`.

* `isEmb_inl`: the inclusion of `X` is a holomorphic open embedding.
* **`IsLimitCyl.of_attach`**: if a component of `X` is a trivial cylinder after the insertion, then before it.
* **`UnstableHasEnd.attach`**: the condition on the unstable components is preserved.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {X : NodalSurface M} {x : X.S}

/-! ## 1. The embedding -/

theorem isEmb_inl (X : NodalSurface M) (x : X.S) : NodedSurface.IsEmb (X := NodedSurface.ofNodal (attach X x)) (Y := NodedSurface.ofNodal X) (Sum.inl : X.S → X.S ⊕ S2) where
  emb := IsOpenEmbedding.inl
  smooth := ContMDiff.inl
  inv y := ⟨Sum.elim id fun _ => y, fun _ => rfl, (ContMDiff.sumElim contMDiff_id contMDiff_const) _⟩
  holo y v := by
    have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Sum.inl : X.S → X.S ⊕ S2) y = ContinuousLinearMap.id ℝ E2 := mfderiv_sumInl (p := (Sum.inl y : X.S ⊕ S2))
    have h1 : ∀ w : E2, tm (NodedSurface.ofNodal X) (NodedSurface.ofNodal (attach X x)) (Sum.inl : X.S → X.S ⊕ S2) y w = w := fun w => congrArg (fun L : E2 →L[ℝ] E2 => L w) h
    rw [h1, h1]
    rfl

theorem component_inl (X : NodalSurface M) (x p : X.S) : connectedComponent (α := (attach X x).S) (Sum.inl p) = (Sum.inl '' connectedComponent p : Set (X.S ⊕ S2)) := sum_connectedComponent_inl p

theorem component_inr' (X : NodalSurface M) (x : X.S) (s : S2) : connectedComponent (α := (attach X x).S) (Sum.inr s) = (range Sum.inr : Set (X.S ⊕ S2)) := sum_connectedComponent_inr s

/-- The homeomorphism of the components. -/
def compInl (X : NodalSurface M) (x p : X.S) : connectedComponent p ≃ₜ connectedComponent (α := (attach X x).S) (Sum.inl p) :=
  ((isEmb_inl X x).emb.isEmbedding.homeomorphImage (connectedComponent p)).trans (Homeomorph.setCongr (component_inl X x p).symm)

theorem simplyConnected_inl {p : X.S} : SimplyConnectedSpace (connectedComponent (α := (attach X x).S) (Sum.inl p)) ↔ SimplyConnectedSpace (connectedComponent p) :=
  (compInl X x p).toHomotopyEquiv.simplyConnectedSpace_iff.symm

/-- The special points of `X` other than `x` stay special, and `x` is nodal. -/
theorem inl_mem_special {p : X.S} (hx : x ∈ nodalPts X ∪ range X.marked) : (Sum.inl p : (attach X x).S) ∈ nodalPts (attach X x) ∪ range (attach X x).marked ↔ p ∈ nodalPts X ∪ range X.marked := by
  by_cases h : p = x
  · subst h
    exact ⟨fun _ => hx, fun _ => Or.inl (nodeBase X p).2⟩
  constructor
  · rintro (h1 | ⟨i, h1⟩)
    · exact Or.inl ((inl_mem_nodalPts_iff.1 h1).resolve_left h)
    · rw [attach_marked] at h1
      by_cases h2 : X.marked i = x
      · rw [h2, attachPt_self] at h1; exact absurd h1 Sum.inr_ne_inl
      · rw [attachPt_of_ne h2] at h1; exact Or.inr ⟨i, Sum.inl_injective h1⟩
  · rintro (h1 | ⟨i, rfl⟩)
    · exact Or.inl (inl_mem_nodalPts_iff.2 (Or.inr h1))
    · exact Or.inr ⟨i, by rw [attach_marked, attachPt_of_ne h]⟩

/-! ## 2. Trivial cylinders -/

/-- Coordinates of a cylinder in the image of an embedding, pulled back. -/
theorem _root_.SFT.NodedSurface.IsEmb.pull_isCylCoord {X Y : NodedSurface} {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) {z z' : Y.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hc : X.IsCylCoord (ι z) (ι z') φ φ') (hz : z' ∈ connectedComponent z) :
    ∃ ψ ψ', Y.IsCylCoord z z' ψ ψ' ∧ ∀ w, ι (ψ.symm w) = φ.symm w := by
  have hr : connectedComponent (ι z) ⊆ range ι := h.image_component z ▸ image_subset_range _ _
  have hz' : ι z' ∈ connectedComponent (ι z) := h.image_component z ▸ mem_image_of_mem ι hz
  have hcs : φ'.source = connectedComponent (ι z) \ {ι z} := by rw [hc.symm.source, ← connectedComponent_eq hz']
  obtain ⟨ψ, h1, -, h3, h4⟩ := h.exists_pull hc.pos
  obtain ⟨ψ', k1, -, k3, k4⟩ := h.exists_pull hc.neg
  have h5 : ∀ w, w ∈ ψ.target ∧ ι (ψ.symm w) = φ.symm w := fun w => h4 w (hc.target ▸ mem_univ w) (hr (hc.source.subset (φ.map_target (hc.target ▸ mem_univ w))).1)
  have k5 : ∀ w, w ∈ ψ'.target ∧ ι (ψ'.symm w) = φ'.symm w := fun w => k4 w (hc.target' ▸ mem_univ w) (hr (hcs.subset (φ'.map_target (hc.target' ▸ mem_univ w))).1)
  refine ⟨ψ, ψ', ⟨h1, k1, eq_univ_of_forall fun w => (h5 w).1, eq_univ_of_forall fun w => (k5 w).1, Set.ext fun y => ?_, fun w hw => h.injective ?_⟩, fun w => (h5 w).2⟩
  · rw [h3, hc.source, ← h.image_component, Set.mem_sdiff, Set.mem_sdiff, h.injective.mem_set_image, mem_singleton_iff, mem_singleton_iff, h.injective.eq_iff]
  · rw [(k5 w).2, (h5 _).2, hc.inv w hw]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k}

theorem _root_.SFT.NodedSurface.IsCylCoord.ne {X : NodedSurface} {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (h : X.IsCylCoord z z' φ φ') : z ≠ z' := fun e =>
  (h.source.subset h.pos.1).2 e

/-- **A component of `X` which is a trivial cylinder after the insertion is one before.** -/
theorem IsLimitCyl.of_attach (hx : x ∈ nodalPts X ∪ range X.marked) {a₀ : X.S → ℝ} {u₀ : X.S → Q} {b₁ : S2 → ℝ} {w₁ : S2 → Q} {p : X.S}
    (h : IsLimitCyl H (attach X x) (Sum.elim a₀ b₁ : X.S ⊕ S2 → ℝ) (Sum.elim u₀ w₁ : X.S ⊕ S2 → Q) (Sum.inl p : X.S ⊕ S2)) : IsLimitCyl H X a₀ u₀ p := by
  obtain ⟨h1, z, z', h2, φ, φ', hc, P, γ, hγ, c, h3⟩ := h
  have hcc := component_inl X x p
  have hz : z ∈ connectedComponent (α := (attach X x).S) (Sum.inl p) := (h2.symm.subset (Or.inl rfl)).2
  have hz' : z' ∈ connectedComponent (α := (attach X x).S) (Sum.inl p) := (h2.symm.subset (Or.inr rfl)).2
  rw [hcc] at hz hz'
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨w', hw', rfl⟩ := hz'
  have hww : w' ∈ connectedComponent w := by rwa [← connectedComponent_eq hw]
  obtain ⟨ψ, ψ', hc', h4⟩ := (isEmb_inl X x).pull_isCylCoord hc hww
  refine ⟨simplyConnected_inl.1 h1, w, w', Set.ext fun q => ?_, ψ, ψ', hc', P, γ, hγ, c, fun r => ?_⟩
  · constructor
    · rintro ⟨h5, h6⟩
      exact (h2.subset ⟨(inl_mem_special hx).2 h5, hcc.symm.subset (mem_image_of_mem _ h6)⟩).imp (fun e => Sum.inl_injective e) fun e => Sum.inl_injective e
    · intro h5
      have h6 : (Sum.inl q : X.S ⊕ S2) ∈ ({Sum.inl w, Sum.inl w'} : Set (X.S ⊕ S2)) := h5.imp (congrArg _) (congrArg _)
      have h7 := h2.symm.subset h6
      obtain ⟨q', h8, h9⟩ := hcc.subset h7.2
      exact ⟨(inl_mem_special hx).1 h7.1, Sum.inl_injective h9 ▸ h8⟩
  · have h5 := h3 r
    rw [show (NodedSurface.ofNodal (attach X x)).polar φ r = (Sum.inl ((NodedSurface.ofNodal X).polar ψ r) : X.S ⊕ S2) from (h4 _).symm] at h5
    exact h5

/-! ## 3. Unstable components -/

theorem inl_mem_special_iff {q : X.S} (h : q ≠ x) : (Sum.inl q : X.S ⊕ S2) ∈ (attach X x).special ↔ q ∈ X.special := by
  have h1 : attachPt X x q ∈ (attach X x).special ↔ q ∈ X.special := StepData.attachPt_mem_special_iff
  have h2 := attachPt_of_ne h
  exact ⟨fun h3 => h1.1 (h2.symm ▸ h3), fun h3 => h2 ▸ h1.2 h3⟩

/-- A component which does not contain `x` is unstable after the insertion if and only if it was before; one direction. -/
theorem isUnstable_of_attach {p : X.S} (hp : x ∉ connectedComponent p) (h : (attach X x).IsUnstableComponent (Sum.inl p : X.S ⊕ S2)) : X.IsUnstableComponent p := by
  have h1 : (attach X x).special ∩ connectedComponent (α := (attach X x).S) (Sum.inl p) = (Sum.inl '' (X.special ∩ connectedComponent p) : Set (X.S ⊕ S2)) := by
    rw [component_inl, image_inter Sum.inl_injective]
    ext q
    constructor
    · rintro ⟨h2, q, hq, rfl⟩
      have hqx : q ≠ x := fun e => hp (e ▸ hq)
      exact ⟨⟨q, (inl_mem_special_iff hqx).1 h2, rfl⟩, q, hq, rfl⟩
    · rintro ⟨⟨q, h2, rfl⟩, q', hq, e⟩
      obtain rfl := Sum.inl_injective e
      have hqx : q' ≠ x := fun e => hp (e ▸ hq)
      exact ⟨(inl_mem_special_iff hqx).2 h2, q', hq, rfl⟩
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h1] at h3
    exact Or.inl ⟨simplyConnected_inl.1 h2, (ncard_image_of_injective _ Sum.inl_injective).symm.trans_le h3⟩
  · have h3 := image_eq_empty.1 (h1.symm.trans h3)
    refine Or.inr ⟨fun y a b => ?_, h3⟩
    let e := compInl X x p
    let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
    let g : FundamentalGroup (connectedComponent p) y ≃* FundamentalGroup (connectedComponent (α := (attach X x).S) (Sum.inl p)) (e y) :=
      F.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk y)
    apply g.injective
    rw [map_mul, map_mul, h2]

/-- **The condition on the unstable components is preserved.** -/
theorem UnstableHasEnd.attach {u₀ : X.S → Q} {w₁ : S2 → Q} {κ : nodalPts X → EndKind H} {κ' : nodalPts (General.attach X x) → EndKind H} {κm : Fin M → EndKind H} (h : UnstableHasEnd X u₀ κ κm)
    (h1 : κ' (nodeBase X x) ≠ none) (h2 : κ' (nodeInfty X x) ≠ none) (h3 : ∀ y, κ' (nodeOld x y) = κ y) :
    UnstableHasEnd (General.attach X x) (Sum.elim u₀ w₁ : X.S ⊕ S2 → Q) κ' κm := by
  rintro (p | s) hun ⟨q, hq⟩
  · by_cases hp : x ∈ connectedComponent p
    · exact Or.inl ⟨nodeBase X x, (component_inl X x p).symm ▸ mem_image_of_mem _ hp, h1⟩
    have hne : ∀ r ∈ connectedComponent p, r ≠ x := fun r hr e => hp (e ▸ hr)
    rcases h p (isUnstable_of_attach hp hun) ⟨q, fun r hr hs => hq (Sum.inl r : X.S ⊕ S2) ((component_inl X x p).symm ▸ mem_image_of_mem _ hr) (fun h4 => hs ((inl_mem_special_iff (hne r hr)).1 h4))⟩ with ⟨y, hy, hk⟩ | ⟨i, hi, hk⟩
    · refine Or.inl ⟨nodeOld x y, ?_, by rwa [h3]⟩
      rw [component_inl]
      exact ⟨y.1, hy, (attachPt_of_ne (hne _ hy)).symm⟩
    · refine Or.inr ⟨i, ?_, hk⟩
      rw [component_inl]
      exact ⟨_, hi, (attachPt_of_ne (hne _ hi)).symm⟩
  · exact Or.inl ⟨nodeInfty X x, (component_inr' X x s).symm ▸ mem_range_self _, h2⟩

/-! ## 4. The numbers of floors which are jumped over -/

/-- The number of floors between the two sides of a nodal pair, counted at the positive puncture. -/
def nodeJump (κ : nodalPts X → EndKind H) (lev : X.S → ℕ) (y : nodalPts X) : ℕ :=
  match κ y with
  | some (_, true) => lev (partner y).1 - lev y.1 - 1
  | _ => 0

/-- The number of floors between a free puncture and the highest or the lowest floor. -/
def markJump (κm : Fin M → EndKind H) (top : ℕ) (lev : X.S → ℕ) (i : Fin M) : ℕ :=
  match κm i with
  | some (_, true) => top - lev (X.marked i)
  | some (_, false) => lev (X.marked i)
  | none => 0

/-- **The number of trivial cylinders which are missing.** -/
def jumps (κ : nodalPts X → EndKind H) (κm : Fin M → EndKind H) (top : ℕ) (lev : X.S → ℕ) : ℕ := ∑ y, nodeJump κ lev y + ∑ i, markJump κm top lev i

/-- The nodal points of `attach X x`. -/
theorem sum_nodal (f : nodalPts (General.attach X x) → ℕ) : ∑ ξ, f ξ = f (nodeBase X x) + f (nodeInfty X x) + ∑ y, f (nodeOld x y) := by
  let e : Option (Option (nodalPts X)) → nodalPts (General.attach X x) := fun o => o.elim (nodeBase X x) fun o => o.elim (nodeInfty X x) (nodeOld x)
  have he : Bijective e := by
    constructor
    · rintro (_ | _ | y) (_ | _ | y') h
      · rfl
      · exact absurd h (nodeBase_ne_infty x)
      · exact absurd h.symm (nodeOld_ne_base x _)
      · exact absurd h.symm (nodeBase_ne_infty x)
      · rfl
      · exact absurd h.symm (nodeOld_ne_infty x _)
      · exact absurd h (nodeOld_ne_base x _)
      · exact absurd h (nodeOld_ne_infty x _)
      · rw [nodeOld_injective x h]
    · intro ξ
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      exacts [⟨none, rfl⟩, ⟨some none, rfl⟩, ⟨some (some y), rfl⟩]
  rw [← he.sum_comp f, Fintype.sum_option, Fintype.sum_option, add_assoc]
  rfl

theorem sum_change {ι : Type*} [Fintype ι] {f f' : ι → ℕ} {i : ι} {d : ℕ} (h : ∀ i' ≠ i, f' i' = f i') (h1 : f' i + d = f i) : ∑ i, f' i + d = ∑ i, f i := by
  classical
  have h2 : ∑ i' ∈ {i}ᶜ, f' i' = ∑ i' ∈ {i}ᶜ, f i' := Finset.sum_congr rfl fun i' hi => h i' (by simpa using hi)
  rw [Fintype.sum_eq_add_sum_compl i f', Fintype.sum_eq_add_sum_compl i f, h2, ← h1]
  exact add_right_comm _ _ _

/-- The floors after the insertion. -/
def levIns (x : X.S) (lev : X.S → ℕ) (j : ℕ) : (General.attach X x).S → ℕ := (Sum.elim lev fun _ => j : X.S ⊕ S2 → ℕ)

theorem levIns_attachPt (lev : X.S → ℕ) (j : ℕ) {q : X.S} (h : q ≠ x) : levIns x lev j (attachPt X x q) = lev q := by rw [attachPt_of_ne h]; rfl

theorem levIns_attachPt_self (lev : X.S → ℕ) (j : ℕ) : levIns x lev j (attachPt X x x) = j := by rw [attachPt_self]; rfl

theorem marked_ne (y : nodalPts X) (i : Fin M) : X.marked i ≠ y.1 := fun h => marked_not_mem_nodalPts i (h ▸ y.2)

/-- **Where a sphere is inserted**: a point `x` over an orbit with sign `b`, and a floor `j` between the floor of `x` and the one at the other side. -/
structure IsGap (κ : nodalPts X → EndKind H) (κm : Fin M → EndKind H) (top : ℕ) (lev : X.S → ℕ) (x : X.S) (P : orbits H) (b : Bool) (j : ℕ) : Prop where
  kind : (∃ y : nodalPts X, y.1 = x ∧ κ y = some (P, b)) ∨ ∃ i, X.marked i = x ∧ κm i = some (P, b)
  le : j ≤ top
  near : if b then lev x < j else j < lev x
  far : ∀ y : nodalPts X, y.1 = x → if b then j < lev (partner y).1 else lev (partner y).1 < j

/-- **The number decreases by one.** -/
theorem IsGap.jumps {κ : nodalPts X → EndKind H} {κm : Fin M → EndKind H} {top : ℕ} {lev : X.S → ℕ} {P : orbits H} {b : Bool} {j : ℕ} (h : IsGap κ κm top lev x P b j) (hflip : ∀ y, κ (partner y) = (κ y).flip) (hle : ∀ x, lev x ≤ top)
    {κ' : nodalPts (General.attach X x) → EndKind H} (h1 : κ' (nodeBase X x) = some (P, b)) (h2 : κ' (nodeInfty X x) = some (P, !b)) (h3 : ∀ y, κ' (nodeOld x y) = κ y) :
    jumps (X := General.attach X x) κ' κm top (levIns x lev j) + 1 = jumps κ κm top lev := by
  have e1 : nodeJump (X := General.attach X x) κ' (levIns x lev j) (nodeBase X x) = if b then j - lev x - 1 else 0 := by
    rw [nodeJump, h1, partner_nodeBase]; cases b <;> rfl
  have e2 : nodeJump (X := General.attach X x) κ' (levIns x lev j) (nodeInfty X x) = if b then 0 else lev x - j - 1 := by
    rw [nodeJump, h2, partner_nodeInfty]; cases b <;> rfl
  have e3 : ∀ y, y.1 ≠ x → (partner y).1 ≠ x → nodeJump (X := General.attach X x) κ' (levIns x lev j) (nodeOld x y) = nodeJump κ lev y := fun y hy hy' => by
    have a1 : levIns x lev j (nodeOld x y).1 = lev y.1 := levIns_attachPt lev j hy
    have a2 : levIns x lev j (nodeOld x (partner y)).1 = lev (partner y).1 := levIns_attachPt lev j hy'
    rw [nodeJump, nodeJump, h3, partner_nodeOld, a1, a2]
  have e4 : ∀ i, X.marked i ≠ x → markJump (X := General.attach X x) κm top (levIns x lev j) i = markJump κm top lev i := fun i hi => by
    have a1 : levIns x lev j ((General.attach X x).marked i) = lev (X.marked i) := levIns_attachPt lev j hi
    rw [markJump, markJump, a1]
  have hnear := h.near
  have hj := h.le
  rw [Compactness.jumps, Compactness.jumps, sum_nodal, e1, e2]
  rcases h.kind with ⟨y, rfl, hy⟩ | ⟨i, rfl, hi⟩
  · have hm : ∑ i, markJump (X := General.attach X y.1) κm top (levIns y.1 lev j) i = ∑ i, markJump κm top lev i := Finset.sum_congr rfl fun i _ => e4 i (marked_ne y i)
    have hfar := h.far y rfl
    have hpy : (partner y).1 ≠ y.1 := partner_ne_coe y
    have a1 : levIns y.1 lev j (nodeOld y.1 y).1 = j := levIns_attachPt_self lev j
    have a2 : levIns y.1 lev j (nodeOld y.1 (partner y)).1 = lev (partner y).1 := levIns_attachPt lev j hpy
    have hyf := hflip y
    rw [hy] at hyf
    cases b with
    | true =>
      simp only [if_true] at hnear hfar ⊢
      have := sum_change (f := nodeJump κ lev) (f' := fun y' => nodeJump (X := General.attach X y.1) κ' (levIns y.1 lev j) (nodeOld y.1 y')) (i := y) (d := j - lev y.1) (fun y' hy' => by
        have b1 : y'.1 ≠ y.1 := fun e => hy' (Subtype.ext e)
        by_cases b2 : (partner y').1 = y.1
        · have b3 : y' = partner y := by rw [← partner_partner y', Subtype.ext b2]
          have b4 : κ y' = some (P, false) := b3 ▸ hyf
          show nodeJump _ _ _ = _
          rw [nodeJump, nodeJump, h3, b4]
        · exact e3 y' b1 b2) (by
        show nodeJump _ _ _ + _ = _
        rw [nodeJump, nodeJump, h3, partner_nodeOld, a1, a2, hy]
        show lev (partner y).1 - j - 1 + (j - lev y.1) = lev (partner y).1 - lev y.1 - 1
        omega)
      rw [hm]
      omega
    | false =>
      simp only [Bool.false_eq_true, if_false] at hnear hfar ⊢
      have := sum_change (f := nodeJump κ lev) (f' := fun y' => nodeJump (X := General.attach X y.1) κ' (levIns y.1 lev j) (nodeOld y.1 y')) (i := partner y) (d := lev y.1 - j) (fun y' hy' => by
        have b2 : (partner y').1 ≠ y.1 := fun e => hy' (by rw [← partner_partner y', Subtype.ext e])
        by_cases b1 : y'.1 = y.1
        · have b3 : y' = y := Subtype.ext b1
          show nodeJump _ _ _ = _
          rw [nodeJump, nodeJump, h3, b3, hy]
        · exact e3 y' b1 b2) (by
        show nodeJump _ _ _ + _ = _
        have b4 : κ (partner y) = some (P, true) := hyf
        rw [nodeJump, nodeJump, h3, partner_nodeOld, partner_partner, a1, a2, b4]
        show j - lev (partner y).1 - 1 + (lev y.1 - j) = lev y.1 - lev (partner y).1 - 1
        omega)
      rw [hm]
      omega
  · have hn : ∑ y, nodeJump (X := General.attach X (X.marked i)) κ' (levIns (X.marked i) lev j) (nodeOld (X.marked i) y) = ∑ y, nodeJump κ lev y :=
      Finset.sum_congr rfl fun y _ => e3 y (marked_ne y i).symm (marked_ne _ i).symm
    have a1 : levIns (X.marked i) lev j ((General.attach X (X.marked i)).marked i) = j := levIns_attachPt_self lev j
    have hl := hle (X.marked i)
    cases b with
    | true =>
      simp only [if_true] at hnear ⊢
      have := sum_change (f := markJump κm top lev) (f' := markJump (X := General.attach X (X.marked i)) κm top (levIns (X.marked i) lev j)) (i := i) (d := j - lev (X.marked i)) (fun i' hi' => e4 i' fun e => hi' (X.marked.injective e)) (by
        rw [markJump, markJump, a1, hi]
        show top - j + (j - lev (X.marked i)) = top - lev (X.marked i)
        omega)
      rw [hn]
      omega
    | false =>
      simp only [Bool.false_eq_true, if_false] at hnear ⊢
      have := sum_change (f := markJump κm top lev) (f' := markJump (X := General.attach X (X.marked i)) κm top (levIns (X.marked i) lev j)) (i := i) (d := lev (X.marked i) - j) (fun i' hi' => e4 i' fun e => hi' (X.marked.injective e)) (by
        rw [markJump, markJump, a1, hi]
        show j + (lev (X.marked i) - j) = lev (X.marked i)
        omega)
      rw [hn]
      omega

end SFT.Compactness

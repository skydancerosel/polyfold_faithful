import SFT.Perturbation.UniqueSurfacesPlaced

/-!
# The nodes and the marked points of two decompositions of the same shape

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

* `Decomposition.isNode_of_nodes`: the images of the nodes of the pieces are the nodes inside the floors of the building.
* **`Decomposition.nodeSet_iso`**: so two exact decompositions of isomorphic buildings have the same images of nodes.
* `JoinedFamily.Placed.place_end`: the ends of the pieces of `W_i` are the ends of the decomposition.
* **`JoinedFamily.Placed.iUnion_nodesOver`**: the nodes over all `W_i` are the images of the nodes of the pieces and the joined ends which are not glued; `Decomposition.SameShape.endSet`: the latter are the same for two decompositions of the same shape.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L L' : ℝ} {d d' : p.floorPieces → DiscFam δ} {β β' : p.floorPieces → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]
  {q q' : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {hq' : ∀ b, q' b ∈ (Xb b).O}

/-! ## 1. The nodes inside the floors -/

/-- A nodal pair whose first point is no puncture is a node inside a floor. -/
theorem Building.isNode_of_notMem_punct (α : Building H 3 (δ.δ 0).δ) {x x' : α.dom.S} (h : s(x, x') ∈ α.dom.nodes) (hx : x ∉ α.data.punct) : α.data.IsNode x x' := by
  rcases α.isBuilding.floor_node x x' h with h1 | h1 | h1
  · exact ⟨h, h1⟩
  · exact absurd (Or.inl (Or.inr ⟨x', h1⟩)) hx
  · exact absurd (Or.inr (Or.inr ⟨x', h1⟩)) hx

/-- An isomorphism preserves the nodes inside the floors. -/
theorem Building.Iso.isNode_iff (Ξ : Building.Iso α α') (x x' : α.dom.S) : α'.data.IsNode (Ξ.φ.φ x) (Ξ.φ.φ x') ↔ α.data.IsNode x x' :=
  and_congr (Ξ.φ.mem_nodes_iff x x') (by rw [Ξ.floor, Ξ.floor])

/-- **The images of the nodes of the pieces** are nodes inside the floors. -/
theorem Decomposition.isNode_of_nodes (D : Decomposition ρ L d β α) {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} (hE : D.IsExact N) (hA : D.IsAdapted Φb Ψ) (hβ : ∀ b, (β b).data.top = 0)
    {b : p.floorPieces} {y y' : (β b).dom.S} (h : s(y, y') ∈ (β b).dom.nodes) : α.data.IsNode (D.Θ ⟨b, y⟩) (D.Θ ⟨b, y'⟩) := by
  have h0 : y ∈ (β b).dom.nodalPts := ⟨_, h, Sym2.mem_mk_left _ _⟩
  have hfl : ∀ z, (β b).data.floor z = 0 := fun z => Nat.le_zero.1 (((β b).isBuilding.floor_le z).trans_eq (hβ b))
  have h1 : y ∉ (β b).data.punct := by
    rintro ((h1 | ⟨w, h1⟩) | (h1 | ⟨w, h1⟩))
    · exact disjoint_left.1 (β b).isBuilding.free_nodal (Or.inr h1) h0
    · have := h1.2; rw [hfl, hfl] at this; omega
    · exact disjoint_left.1 (β b).isBuilding.free_nodal (Or.inl (Or.inl h1)) h0
    · have := h1.2; rw [hfl, hfl] at this; omega
  refine α.isNode_of_notMem_punct (hE.node b y y' h) (hA.punct b y (fun e he hy => ?_) h1)
  obtain ⟨s, h2, -⟩ := exists_of_mem_endDiscs hy
  obtain ⟨b', z⟩ := e
  obtain rfl : b = b' := congrArg Sigma.fst h2
  have h3 : y = z := hE.clean _ he y (Or.inr h0) hy
  subst h3
  exact absurd (he.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)) h1

/-- The set of the images of the nodes of the pieces. -/
def Decomposition.nodeSet (D : Decomposition ρ L d β α) : Set (Sym2 α.dom.S) := {e | ∃ b y y', s(y, y') ∈ (β b).dom.nodes ∧ e = s(D.Θ ⟨b, y⟩, D.Θ ⟨b, y'⟩)}

theorem Decomposition.nodeSet_eq (D : Decomposition ρ L d β α) {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} (hE : D.IsExact N) (hA : D.IsAdapted Φb Ψ) (hβ : ∀ b, (β b).data.top = 0) :
    D.nodeSet = {e | ∃ x x', α.data.IsNode x x' ∧ e = s(x, x')} := by
  ext e; constructor
  · rintro ⟨b, y, y', h, rfl⟩; exact ⟨_, _, D.isNode_of_nodes hE hA hβ h, rfl⟩
  · rintro ⟨x, x', h, rfl⟩
    obtain ⟨b, y, y', h1, rfl, rfl⟩ := hE.exists_node x x' h
    exact ⟨b, y, y', h1, rfl⟩

/-- **Two exact decompositions of isomorphic buildings have the same images of nodes.** -/
theorem Decomposition.nodeSet_iso (D : Decomposition ρ L d β α) (D' : Decomposition ρ L' d' β' α') (Ξ : Building.Iso α α') {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}
    {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} {N' : ∀ b, ∀ y : (β' b).dom.S, Set (CoordAt (β' b).dom y)} (hE : D.IsExact N) (hE' : D'.IsExact N') (hA : D.IsAdapted Φb Ψ) (hA' : D'.IsAdapted Φb Ψ')
    (hβ : ∀ b, (β b).data.top = 0) (hβ' : ∀ b, (β' b).data.top = 0) : Sym2.map Ξ.φ.φ '' D.nodeSet = D'.nodeSet := by
  rw [D.nodeSet_eq hE hA hβ, D'.nodeSet_eq hE' hA' hβ']
  ext e; constructor
  · rintro ⟨_, ⟨x, x', h, rfl⟩, rfl⟩
    exact ⟨_, _, (Ξ.isNode_iff x x').2 h, rfl⟩
  · rintro ⟨x, x', h, rfl⟩
    refine ⟨s(Ξ.φ.φ.symm x, Ξ.φ.φ.symm x'), ⟨_, _, (Ξ.isNode_iff _ _).1 ?_, rfl⟩, ?_⟩
    · rw [Ξ.φ.φ.apply_symm_apply, Ξ.φ.φ.apply_symm_apply]; exact h
    · rw [Sym2.map_pair_eq, Ξ.φ.φ.apply_symm_apply, Ξ.φ.φ.apply_symm_apply]

/-! ## 2. The ends -/

namespace JoinedFamily.Placed

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} {𝓙 : JoinedFamily D} {tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)}
  {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {M : ℝ} {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l : Λ₀} {ε : ℝ}

/-- **The ends of the pieces of `W_i`** are the ends of the decomposition. -/
theorem place_end (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) {i : D.I₀} (k : 𝓙.Idx i) {z : (𝓙.surf i k).S} (he : (⟨k.b, ⟨k.c, z⟩⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∈ chartEnds Xb) :
    𝓙.place Pl.θ i (𝓙.cutProjMap (𝓙.pieceParam tr q) i ⟨k, z⟩) = pieceAt Ψ k.b ⟨k.c, z⟩ := by
  have h1 := (𝓙.endMap_eq tr ⟨_, he⟩ (Pl.piece k.b)).self_of_nhds
  rw [(Pl.change ⟨_, he⟩).1] at h1
  have h2 : 𝓙.endMap Pl.θ ⟨_, he⟩ 0 = (endAt Ψ ⟨_, he⟩).2 := h1.trans (eq_of_heq (Sigma.mk.inj (endPt_zero Ψ ⟨_, he⟩)).2)
  have h3 : ((𝓙.𝓕' k.b).𝔅.free ⟨k.c, z⟩ he).symm 0 = ⟨k.c, z⟩ := by
    have h := (𝓙.𝓕' k.b).𝔅.free_hol ⟨k.c, z⟩ he
    exact (congrArg _ h.2.1.symm).trans (((𝓙.𝓕' k.b).𝔅.free ⟨k.c, z⟩ he).left_inv h.1)
  refine congrArg (Sigma.mk k.b) (Eq.trans ?_ h2)
  exact congrArg (fun y => (Pl.θ k.b).φ ((𝓙.𝓕' k.b).prAt (𝓙.pieceParam tr q k.b) y)) h3.symm

/-- The image in `α` of a point of the pieces of `W_i`. -/
def pt (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (i : D.I₀) (P : (NodedSurface.sigma fun k : 𝓙.Idx i => (𝓙.piece i k).X).S) : α.dom.S := 𝔡.Θ (𝓙.place Pl.θ i (𝓙.cutProjMap (𝓙.pieceParam tr q) i P))

/-- The nodes over `W_i`, for the gluing parameters `u`. -/
def nodesOver (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (i : D.I₀) (u : (𝓙.𝓕.T.F i).Param) : Set (Sym2 α.dom.S) :=
  {e | ∃ P P', ∃ x : nodalPts (D.W i), 𝓙.cutMap i P = x.1 ∧ 𝓙.cutMap i P' = (partner x).1 ∧ gluingConst (u.1 (nodeOf x)) = 0 ∧ e = s(Pl.pt i P, Pl.pt i P')}

/-- The joined ends which are not glued. -/
def _root_.SFT.Decomposition.endSet (𝔡 : Decomposition ρ L d β α) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) : Set (Sym2 α.dom.S) :=
  {e | ∃ e₁ ∈ chartEnds Xb, ∃ e₂ ∈ chartEnds Xb, Joined Φb e₁ e₂ ∧ 𝔡.𝔓.c (pieceAt Ψ e₁.1 e₁.2) = 0 ∧ e = s(𝔡.Θ (pieceAt Ψ e₁.1 e₁.2), 𝔡.Θ (pieceAt Ψ e₂.1 e₂.2))}

/-- The place of the point of `W_i` over an end. -/
theorem pt_pre (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) {i : D.I₀} {x : nodalPts (D.W i)} (hx : x ∉ IsCut.inner _ (𝓙.cut i)) {P : (NodedSurface.sigma fun k : 𝓙.Idx i => (𝓙.piece i k).X).S} (h : 𝓙.cutMap i P = x.1) : Pl.pt i P = 𝔡.Θ (D.endOf Ψ i x) := by
  obtain ⟨k, z⟩ := P
  have h1 : D.pre ⟨i, x.1⟩ = ⟨k.b, ⟨k.c, z⟩⟩ := by rw [← h]; exact 𝓙.pre_cutMap i k z
  have h2 := 𝓙.pre_mem hx
  rw [h1] at h2
  refine congrArg 𝔡.Θ ((Pl.place_end k h2).trans ?_)
  rw [JoinedDomain.endOf, h1]

set_option maxHeartbeats 1000000 in
/-- **The nodes over all `W_i`** are the images of the nodes of the pieces and the joined ends which are not glued. -/
theorem iUnion_nodesOver (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (u : ∀ i, (𝓙.𝓕.T.F i).Param) (hin : ∀ i (k : 𝓙.Idx i) e, (𝓙.idxParam tr q i k).1.1 e = (u i).1 ((𝓙.cut i).nodeMap k e))
    (hcut : ∀ i, ∀ x ∉ IsCut.inner _ (𝓙.cut i), gluingConst ((u i).1 (nodeOf x)) = 0 ↔ 𝔡.𝔓.c (D.endOf Ψ i x) = 0) : ⋃ i, Pl.nodesOver i (u i) = 𝔡.nodeSet ∪ 𝔡.endSet Φb Ψ := by
  -- the nodes of the members
  have key : ∀ i (k : 𝓙.Idx i) (x : nodalPts (𝓙.surf i k)), gluingConst ((u i).1 (nodeOf ((𝓙.cut i).pt k x))) = 0 → s((𝓙.place Pl.θ i (𝓙.cutProjMap (𝓙.pieceParam tr q) i ⟨k, x.1⟩)).2, (𝓙.place Pl.θ i (𝓙.cutProjMap (𝓙.pieceParam tr q) i ⟨k, (partner x).1⟩)).2) ∈ (β k.b).dom.nodes := fun i k x h => by
    refine ((Pl.θ k.b).mem_nodes_iff _ _).2 ((MultiDisks.mem_nodes_glued ((𝓙.𝓕' k.b).T.agrees (𝓙.pieceParam tr q k.b))).2 ⟨⟨k.c, x.1⟩, ⟨k.c, (partner x).1⟩, mem_nodes_sigma.2 ⟨k.c, x, rfl, rfl⟩, ?_, rfl, rfl⟩)
    refine (MultiPar.at_mk ((𝓙.𝓕' k.b).T.plumb (𝓙.pieceParam tr q k.b)) (c := k.c) x).trans ?_
    change gluingConst ((𝓙.idxParam tr q i k).1.1 (nodeOf x)) = 0
    exact (congrArg gluingConst ((hin i k (nodeOf x)).trans (congrArg (u i).1 ((𝓙.cut i).nodeMap_nodeOf k x)))).trans h
  ext e; constructor
  · intro h
    obtain ⟨i, P, P', x, h1, h2, h3, rfl⟩ := mem_iUnion.1 h
    by_cases hx : x ∈ IsCut.inner _ (𝓙.cut i)
    · obtain ⟨k, x', rfl⟩ := (IsCut.mem_inner (𝓙.cut i)).1 hx
      obtain rfl : P = ⟨k, x'.1⟩ := (𝓙.cut i).emb.injective h1
      obtain rfl : P' = ⟨k, (partner x').1⟩ := (𝓙.cut i).emb.injective (h2.trans (congrArg Subtype.val ((𝓙.cut i).pt_partner k x')).symm)
      exact Or.inl ⟨k.b, _, _, key i k x' h3, rfl⟩
    · refine Or.inr ⟨_, 𝓙.pre_mem hx, _, 𝓙.pre_mem (𝓙.partner_notMem_inner hx), 𝓙.joined_pre hx, (hcut i x hx).1 h3, ?_⟩
      rw [Pl.pt_pre hx h1, Pl.pt_pre (𝓙.partner_notMem_inner hx) h2]; rfl
  · rintro (⟨b, y, y', h, rfl⟩ | ⟨e₁, he₁, e₂, he₂, h1, h2, rfl⟩)
    · have h1 : s((Pl.θ b).φ ((Pl.θ b).φ.symm y), (Pl.θ b).φ ((Pl.θ b).φ.symm y')) ∈ (β b).dom.nodes := by
        rw [(Pl.θ b).φ.apply_symm_apply, (Pl.θ b).φ.apply_symm_apply]; exact h
      obtain ⟨z, z', h2, h3, h4, h5⟩ := (MultiDisks.mem_nodes_glued ((𝓙.𝓕' b).T.agrees (𝓙.pieceParam tr q b))).1 (((Pl.θ b).mem_nodes_iff _ _).1 h1)
      obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h2
      let k : 𝓙.Idx ((𝓙.𝔭 b).κ c) := ⟨b, c, rfl⟩
      have h6 : gluingConst ((𝓙.idxParam tr q _ k).1.1 (nodeOf x)) = 0 := (MultiPar.at_mk ((𝓙.𝓕' b).T.plumb (𝓙.pieceParam tr q b)) (c := c) x).symm.trans h3
      refine mem_iUnion.2 ⟨_, ⟨k, x.1⟩, ⟨k, (partner x).1⟩, (𝓙.cut _).pt k x, rfl, (congrArg Subtype.val ((𝓙.cut _).pt_partner k x)), ?_, ?_⟩
      · exact (congrArg gluingConst ((hin _ k (nodeOf x)).trans (congrArg (u _).1 ((𝓙.cut _).nodeMap_nodeOf k x)))).symm.trans h6
      · have h7 : ∀ {w : (β b).dom.S} {w' : (NodedSurface.sigma (Xb b).Y).S}, MultiDisks.proj (𝓙.𝓕' b).T.discs ((𝓙.𝓕' b).T.plumb (𝓙.pieceParam tr q b)) ((𝓙.𝓕' b).T.agrees (𝓙.pieceParam tr q b)) w' = (Pl.θ b).φ.symm w →
            𝔡.Θ ⟨b, w⟩ = 𝔡.Θ ⟨b, (Pl.θ b).φ ((𝓙.𝓕' b).prAt (𝓙.pieceParam tr q b) w')⟩ := fun {w w'} h => by
          refine congrArg (fun w => 𝔡.Θ ⟨b, w⟩) (((Pl.θ b).φ.apply_symm_apply w).symm.trans (congrArg (Pl.θ b).φ h.symm))
        rw [h7 h4, h7 h5]; rfl
    · obtain ⟨i, x, hx, h3⟩ := 𝓙.exists_cut_of_joined h1
      have h4 : D.pre ⟨i, (partner x).1⟩ = e₂ := (isEndPairing_joined Φb).unique _ _ _ (h3 ▸ 𝓙.joined_pre hx) h1
      obtain ⟨P, hP⟩ := (𝓙.cut i).surj x.1
      obtain ⟨P', hP'⟩ := (𝓙.cut i).surj (partner x).1
      refine mem_iUnion.2 ⟨i, P, P', x, hP, hP', (hcut i x hx).2 ?_, ?_⟩
      · rw [JoinedDomain.endOf, h3]; exact h2
      · rw [Pl.pt_pre hx hP, Pl.pt_pre (𝓙.partner_notMem_inner hx) hP', JoinedDomain.endOf, JoinedDomain.endOf, h3, h4]

end JoinedFamily.Placed

/-- **The joined ends which are not glued are the same** for two decompositions of the same shape. -/
theorem Decomposition.SameShape.endSet {𝔡 : Decomposition ρ L d β α} {𝔡' : Decomposition ρ L' d' β' α'} {Ξ : Building.Iso α α'} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}
    (h : 𝔡.SameShape 𝔡' Ξ Ψ Ψ') (hA : 𝔡.IsAdapted Φb Ψ) : Sym2.map Ξ.φ.φ '' 𝔡.endSet Φb Ψ = 𝔡'.endSet Φb Ψ' := by
  have hmem : ∀ {e₁ e₂}, e₁ ∈ chartEnds Xb → e₂ ∈ chartEnds Xb → Joined Φb e₁ e₂ → pieceAt Ψ e₁.1 e₁.2 ∈ 𝔡.𝔓.A := fun h1 h2 h3 => (hA.mem _ h1).2 ⟨_, h2, h3⟩
  have key : ∀ {e₁ e₂}, e₁ ∈ chartEnds Xb → e₂ ∈ chartEnds Xb → Joined Φb e₁ e₂ → 𝔡.𝔓.c (pieceAt Ψ e₁.1 e₁.2) = 0 →
      s(𝔡'.Θ (pieceAt Ψ' e₁.1 e₁.2), 𝔡'.Θ (pieceAt Ψ' e₂.1 e₂.2)) = Sym2.map Ξ.φ.φ s(𝔡.Θ (pieceAt Ψ e₁.1 e₁.2), 𝔡.Θ (pieceAt Ψ e₂.1 e₂.2)) := fun {e₁ e₂} h1 h2 h3 h4 => by
    have h5 : 𝔡.𝔓.c (pieceAt Ψ e₂.1 e₂.2) = 0 := by rw [← hA.partner _ h1 _ h2 h3, 𝔡.gluing.pairs.c_σ _ (hmem h1 h2 h3)]; exact h4
    rw [h.center _ h1 fun _ => h4, h.center _ h2 fun _ => h5]; rfl
  ext e; constructor
  · rintro ⟨_, ⟨e₁, h1, e₂, h2, h3, h4, rfl⟩, rfl⟩
    exact ⟨e₁, h1, e₂, h2, h3, (h.zero _ h1 (hmem h1 h2 h3)).2 h4, (key h1 h2 h3 h4).symm⟩
  · rintro ⟨e₁, h1, e₂, h2, h3, h4, rfl⟩
    have h5 := (h.zero _ h1 (hmem h1 h2 h3)).1 h4
    exact ⟨_, ⟨e₁, h1, e₂, h2, h3, h5, rfl⟩, (key h1 h2 h3 h5).symm⟩

end SFT

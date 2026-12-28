import SFT.Invariance.SphereClass

/-!
# The collar formula and the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

The marked sphere has no punctures. So in a decomposition of a building near a product of solutions the sphere of the block lies in the core, outside the discs at the free punctures, and it is mapped onto the marked sphere of the building. Hence a functor which is given by the collar formula does not perturb on the marked sphere, if this holds for the block.

* **`Decomposition.sphereZero`**: if the form of the block is `0` on the marked sphere, then so is the form of the building.
* **`IsCollar.exists_sphereZero`**: near a product of solutions the functor of the collar formula has only vectors of positive weight which are `0` on the marked sphere.
* **`exists_collar_all_sphere`**: the functor over a neighbourhood of all products of solutions, with the same property.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. One decomposition -/

/-- The marked points of the sphere of a building with a marked sphere lie on one component. -/
theorem Building.IsMarked.mark_comp {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) {x : α.dom.S} (hx : x ∈ α.data.sphereMark) : α.data.special ∩ connectedComponent x = α.data.sphereMark := by
  obtain ⟨x₀, -, -, h1, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  rw [connectedComponent_eq (h1.superset hx).2] at h1
  exact h1

namespace Decomposition

variable {K : Type} {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α}

/-- **The marked sphere of `β_b` meets no disc at a free puncture**: a disc is connected, and the sphere has no punctures. -/
theorem notMem_disc_of_sphere {b : K} (hm : (β b).IsMarked) {x y : (β b).dom.S} (hx : x ∈ (β b).data.sphereMark) (hy : y ∈ connectedComponent x) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) : (⟨b, y⟩ : Σ b, (β b).dom.S) ∉ (endDiscs D.φ).D e := fun hp => by
  obtain ⟨y', h1, h2, h3⟩ := exists_of_mem_endDiscs hp
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
  obtain rfl := eq_of_heq h1
  obtain ⟨hφ, -⟩ := D.isDisc e he
  have h4 : IsPreconnected ((D.φ e).symm '' Metric.ball 0 1) := ((convex_ball (0 : ℂ) 1).isPreconnected).image _ ((D.φ e).continuousOn_symm.mono fun z hz => mem_target_of_isDiscs D.discs he (mem_ball_zero_iff.1 hz))
  have h5 : e.2 ∈ connectedComponent y := h4.subset_connectedComponent ⟨_, mem_ball_zero_iff.2 h3, (D.φ e).left_inv h2⟩ ⟨0, Metric.mem_ball_self one_pos, by rw [← hφ.2.1]; exact (D.φ e).left_inv hφ.1⟩
  rw [← connectedComponent_eq hy] at h5
  have h6 : e.2 ∈ (β e.1).data.sphereMark := (hm.mark_comp hx).subset ⟨he.elim (fun h => Or.inl (Or.inl (Or.inl h))) fun h => Or.inl (Or.inr h), h5⟩
  exact notMem_punct_of_mark h6.1 (he.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))

/-- **`Θ` maps the marked sphere of `β_b` onto a component of `α`**, which is the marked sphere of `α`. -/
theorem image_sphere [Finite K] {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} (hD : D.IsExact N) (hL : 0 < L) {b : K} (hm : (β b).IsMarked) {x : (β b).dom.S} (hx : x ∈ (β b).data.sphereMark) :
    (fun y => D.Θ ⟨b, y⟩) '' connectedComponent x = connectedComponent (D.Θ ⟨b, x⟩) := by
  have hl : LocallyConnectedSpace (β b).dom.S := ChartedSpace.locallyConnectedSpace E2 (β b).dom.S
  have h1 : ∀ y ∈ connectedComponent x, IsLocalHolIso (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y := fun y hy => hD.isLocalHolIso hL fun e he hp => (notMem_disc_of_sphere hm hx hy he hp).elim
  have hc : ContinuousOn (fun y => D.Θ ⟨b, y⟩) (connectedComponent x) := fun y hy => (h1 y hy).mdifferentiableAt.continuousAt.continuousWithinAt
  refine Subset.antisymm ((isPreconnected_connectedComponent.image _ hc).subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩) (IsClopen.connectedComponent_subset ⟨?_, ?_⟩ ⟨x, mem_connectedComponent, rfl⟩)
  · exact ((isClosed_connectedComponent.isCompact).image_of_continuousOn hc).isClosed
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, g1, g2, -⟩ := (h1 y hy).exists_local_homeo
    have h2 := g.image_mem_nhds g1 (isOpen_connectedComponent.mem_nhds hy)
    rw [g2] at h2
    exact mem_of_superset h2 (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (g2 z).symm⟩)

/-- **The image of the marked sphere of `β_b` has the area, the Euler characteristic and the number of marked points of the marked sphere**, so the marked points of the sphere of `β_b` are mapped to marked points of a sphere of `α`. -/
theorem mem_sphereMark [Finite K] {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) {b : K} (hm : (β b).IsMarked) {x : (β b).dom.S} (hx : x ∈ (β b).data.sphereMark) : D.Θ ⟨b, x⟩ ∈ α.data.sphereMark := by
  refine ⟨(hD.mark _).2 ⟨b, x, hx.1, rfl⟩, ?_⟩
  have hl : LocallyConnectedSpace (β b).dom.S := ChartedSpace.locallyConnectedSpace E2 (β b).dom.S
  have hl' : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hB := (β b).isBuilding
  have hC : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hsp : ∀ y ∈ connectedComponent x, y ∈ (β b).data.special → y ∈ (β b).data.mark := fun y hy h => ((hm.mark_comp hx).subset ⟨h, hy⟩).1
  have hpu : ∀ y ∈ connectedComponent x, y ∉ (β b).data.punct := fun y hy h => notMem_punct_of_mark (hsp y hy (BuildingData.punct_subset_special h)) h
  have hsh : ∀ y ∈ connectedComponent x, ∀ M, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := fun y hy M e he hp => (notMem_disc_of_sphere hm hx hy he hp).elim
  have hfl : ∀ y ∈ connectedComponent x, (β b).data.floor y = (β b).data.floor x := fun y hy => hB.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  -- the sphere as a building
  have hp : (β b).data.IsPart (connectedComponent x) ((β b).data.floor x) ((β b).data.floor x) :=
    ⟨hC, fun y z hyz hy => have hn : y ∈ (β b).dom.nodalPts := ⟨_, hyz.1, Sym2.mem_mk_left _ _⟩; (disjoint_left.1 hB.free_nodal (Or.inl (Or.inr (hsp y hy (Or.inr hn)))) hn).elim, le_rfl, fun y hy => (hfl y hy).ge, fun y hy => (hfl y hy).le, fun y hy _ _ => hfl y hy, fun y hy _ _ => hfl y hy,
      fun i h1 h2 => ⟨x, mem_connectedComponent, le_antisymm h1 h2, fun ht => notMem_mark_of_isTrivialCyl ht hx.1⟩⟩
  have hA := agree_part hp
  have hin : ∀ z, Building.partIncl hp z ∈ connectedComponent x := fun z => ((β b).dom.range_incl hC).subset ⟨z, rfl⟩
  have hι : NodedSurface.IsEmb (X := α.dom) (Y := (Building.part hp).dom) fun z => D.Θ ⟨b, Building.partIncl hp z⟩ :=
    NodedSurface.isEmb_of_good (fun z z' h => hA.emb.injective (eq_of_heq (Sigma.mk.inj (hD.shallow_injOn hL (hsh _ (hin z) _) (hsh _ (hin z') _) h)).2)) fun z =>
      (IsLocalHolIso.comp (Θ' := fun y => D.Θ ⟨b, y⟩) (hD.isLocalHolIso hL (hsh _ (hin z) _)) ⟨Eventually.of_forall hA.emb.intertwines, univ, univ_mem, hA.emb.injective.injOn⟩).good
  have hr : range (fun z => D.Θ ⟨b, Building.partIncl hp z⟩) = connectedComponent (D.Θ ⟨b, x⟩) := by
    exact (range_comp (fun y => D.Θ ⟨b, y⟩) (Building.partIncl hp)).trans ((congrArg _ ((β b).dom.range_incl hC)).trans (image_sphere hD hL hm hx))
  -- the special points of `β` have small depth
  have hcl : ∀ (c : K) (y : (β c).dom.S), y ∈ (β c).data.mark ∨ y ∈ (β c).dom.nodalPts → (⟨c, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun c y hy e he hp => by
    obtain ⟨y', h1, -⟩ := exists_of_mem_endDiscs hp
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
    obtain rfl := eq_of_heq h1
    have h2 := hD.clean e he y (hy.elim (fun h => Or.inl (Or.inl (Or.inr h))) Or.inr) hp
    refine (hy.elim (fun h => ?_) fun h => ?_ : False).elim
    · exact notMem_punct_of_mark h (h2 ▸ he.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))
    · exact disjoint_left.1 (β e.1).isBuilding.free_nodal (h2 ▸ he.elim (fun h => Or.inl (Or.inl h)) Or.inr) h
  have hmk : ∀ z, D.Θ ⟨b, Building.partIncl hp z⟩ ∈ α.data.mark ↔ z ∈ (Building.part hp).data.mark := fun z => by
    rw [← hA.mark, hD.mark]
    refine ⟨fun ⟨c, y, hy, h⟩ => ?_, fun h => ⟨b, _, h, rfl⟩⟩
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj (hD.shallow_injOn hL (hcl c y (Or.inl hy)) (hsh _ (hin z) _) h)
    exact eq_of_heq h1 ▸ hy
  have key := hι.partInv_preimage (fun z => (hA.u z).trans (D.map_shallow hL hρ (hsh _ (hin z) _) (hpu _ (hin z))).1) α.isBuilding (Building.part hp).isBuilding le_rfl (δ.δ 0).pos (K := connectedComponent (D.Θ ⟨b, x⟩))
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ hr.ge (fun z _ => ?_) fun z _ => hmk z
  · rw [← key, ← hx.2, ← hA.partInv_eq hB (Building.part hp).isBuilding le_rfl (δ.δ 0).pos hC ((β b).dom.range_incl hC).ge]
    exact congrArg _ ((preimage_eq_univ_iff.2 hr.le).trans (preimage_eq_univ_iff.2 ((β b).dom.range_incl hC).le).symm)
  · rw [← hA.special hB.floor_node]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h0
      by_cases h1 : D.Θ ⟨b, Building.partIncl hp z⟩ ∈ α.data.punct
      · exact hD.notMem_punct hL hρ (hsh _ (hin z) _) (hpu _ (hin z)) h1
      rcases (BuildingData.mem_special_iff α.isBuilding.floor_node).1 h with h2 | h2 | ⟨w, h2⟩
      · exact h0 (Or.inl (Or.inl (Or.inr ((hA.mark z).2 ((hmk z).1 h2)))))
      · exact h1 h2
      · obtain ⟨c, y, y', h3, h4, -⟩ := hD.exists_node _ _ h2
        have h5 : y ∈ (β c).dom.nodalPts := ⟨_, h3, Sym2.mem_mk_left _ _⟩
        obtain ⟨rfl, h6⟩ := Sigma.mk.inj (hD.shallow_injOn hL (hcl c y (Or.inr h5)) (hsh _ (hin z) _) h4)
        exact h0 (Or.inr (eq_of_heq h6 ▸ h5))
    · exact Or.inl (Or.inl (Or.inr ((hD.mark _).2 ⟨b, _, hsp _ (hin z) h, rfl⟩)))

/-- **If the form of the block is `0` on the marked sphere, then so is the form of the building.** -/
theorem sphereZero [Finite K] {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) {b : K} (hm : (β b).IsMarked) (hα : α.IsMarked) {e : α.Forms} {eb : ∀ b, (β b).Forms} (h : D.IsCoreForm e eb) (hz : SphereZero (eb b)) : SphereZero e := by
  obtain ⟨x, hx, -⟩ := hm.exists_sphere le_rfl (δ.δ 0).pos
  have h1 : D.Θ ⟨b, x⟩ ∈ α.data.sphereMark := mem_sphereMark hD hL hρ hm hx
  intro x' hx' y' hy' v
  rw [← connectedComponent_eq ((hα.mark_comp h1).superset hx').2, ← image_sphere hD hL hm hx] at hy'
  obtain ⟨y, hy, rfl⟩ := hy'
  have h2 : IsLocalHolIso (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y := hD.isLocalHolIso hL fun e he hp => (notMem_disc_of_sphere hm hx hy he hp).elim
  obtain ⟨w, rfl⟩ := h2.tm_surjective v
  rw [← h.core b y (fun e he hp => (notMem_disc_of_sphere hm hx hy he hp).elim) w]
  exact hz x hx y hy w

end Decomposition

/-! ## 2. The functor near a product of solutions -/

/-- **The collar formula near a building `p` with a marked piece `b`**: if near `b` the forms of positive weight for `Λ_b` are `0` on the marked sphere, then this holds near `p` for `Λ`. -/
theorem IsCollarAt.exists_sphereZero {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {Λb : p.floorPieces → FormSpace δ → ℚ≥0} {Λ : FormSpace δ → ℚ≥0} (h : IsCollarAt stdRho p db Λb Λ) (hp : p.IsMarked) {b : p.floorPieces} (hb : (p.piece b).IsMarked)
    {W : Set (BldSpace δ)} (hW : IsOpen W) (hbW : buildingClass δ (p.piece b) ∈ W) (hz : ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β ∈ W → ∀ e : β.Forms, 0 < Λb b (formClass β e) → SphereZero e) :
    ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V → ∀ e : α.Forms, 0 < Λ (formClass α e) → SphereZero e := by
  classical
  obtain ⟨X, hX, ⟨Φ⟩⟩ := SFT.Perturbation.exists_center p
  choose Xb hf hi using fun b => SFT.Perturbation.exists_center (p.piece b)
  have Φb := fun b => (hi b).some
  have hWm : IsOpen (W ∩ markedSet δ) := hW.inter isClopen_markedSet.isOpen
  -- the pieces `β_b` near the piece `b` are marked
  have h1 : ∀ᶠ q in 𝓝 (Xb b).center, ∀ hq : q ∈ (Xb b).O, buildingClass δ ((Xb b).glued q hq) ∈ W ∩ markedSet δ := by
    refine (hf b).eventually_class_mem hWm ?_
    obtain ⟨F, -⟩ := (Xb b).exists_isoCenter
    rw [show buildingClass δ (bld (Xb b).hB) = buildingClass δ (p.piece b) from buildingClass_eq.2 ⟨F.trans (Φb b).symm⟩]
    exact ⟨hbW, mem_markedSet.2 hb⟩
  obtain ⟨σ, h2⟩ := (h X Xb Φ Φb hX hf).exists
  let U : ∀ c, Set ((Xb c).Sp 0) := fun c => {q | ∀ h : c = b, ∀ hq : q ∈ (Xb c).O, buildingClass δ ((Xb c).glued q hq) ∈ W ∩ markedSet δ}
  have hU : ∀ c, U c ∈ 𝓝 (Xb c).center := fun c => by
    by_cases hc : c = b
    · subst hc; filter_upwards [h1] with q hq _ using hq
    · exact Filter.mem_of_superset univ_mem fun q _ h => absurd h hc
  obtain ⟨L, h3, hL⟩ := ((h2 U hU (NearTest.empty _ _ _ _)).and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨r, r1, r2⟩ := Metric.eventually_nhds_iff_ball.1 h3
  obtain ⟨V, v1, v2, v3⟩ := ChartData.exists_nhds_ball hX r1
  have hV : IsOpen (show Set (BldSpace δ) from V) := v1
  refine ⟨V ∩ markedSet δ, hV.inter isClopen_markedSet.isOpen, ⟨?_, mem_markedSet.2 hp⟩, fun γ hγ e he => ?_⟩
  · rw [show buildingClass δ p = buildingClass δ (X.glued X.center X.center_mem) from buildingClass_eq.2 ⟨Φ⟩]; exact v2
  obtain ⟨x, hx, h4, ⟨f⟩⟩ := v3 γ hγ.1
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, -, a4⟩ := r2 x h4 hx
  let g : Building.Iso γ α := f.trans Ψ₀.symm
  have h5 := a4 (g.actCLE e)
  rw [formClass_iso] at h5
  obtain ⟨eb, h6⟩ : ∃ eb, D.IsCoreForm (g.actCLE e) eb := by
    by_contra h6
    rw [h5.2 h6] at he
    exact lt_irrefl _ he
  have h7 : 0 < Λb b (formClass (β b) (eb b)) := by
    rw [h5.1 eb h6] at he
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.1 he.ne' b (Finset.mem_univ b))
  have h8 : buildingClass δ (β b) ∈ W ∩ markedSet δ := by
    rw [buildingClass_eq.2 ⟨Ψ b⟩]; exact a1 b rfl (hq b)
  have h9 : α.IsMarked := (mem_markedSet.1 hγ.2).iso g le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have h10 := SphereZero.iso g.symm (Decomposition.sphereZero a2 hL isStraightening_stdRho (mem_markedSet.1 h8.2) h9 h6 (hz _ h8.1 _ h7))
  have h11 : g.symm.actCLE (g.actCLE e) = e := g.actCLE.symm_apply_apply e
  rwa [h11] at h10

/-- **Near a product of solutions with a marked sphere the functor of the collar formula does not perturb on the sphere**, if this holds for the data of the earlier blocks. -/
theorem IsCollar.exists_sphereZero (hc : ModuliCompact δ) {R : CRRep δ} {𝒟 : Position × BClass H → ClassData δ} {b : BClass H} (hE : letI := markedDataKeys δ; EarlierGood R stdRho 𝒟 (.block, b))
    (hz : letI := markedDataKeys δ; ∀ b', DataKeys.Lt δ ((Position.block, b') : Position × BClass H) (.block, b) → ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β ∈ (𝒟 (.block, b')).Up → ∀ e : β.Forms, 0 < (𝒟 (.block, b')).Λ (formClass β e) → SphereZero e)
    {p : Building H 3 (δ.δ 0).δ} {t : ℝ} (hp : letI := markedDataKeys δ; (buildingClass δ p, t) ∈ prodSols 𝒟 ((Position.block, b) : Position × BClass H)) {Λ : FormSpace δ → ℚ≥0} (h : letI := markedDataKeys δ; IsCollar stdRho 𝒟 ((Position.block, b) : Position × BClass H) p Λ) :
    ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V → ∀ e : α.Forms, 0 < Λ (formClass α e) → SphereZero e := by
  let := markedDataKeys δ
  let _ := p.blockPartition
  obtain ⟨h1, h2, -, h3⟩ := mem_prodSols.1 hp
  have hm : p.IsMarked := h1.1 rfl
  have h4 : ∀ c, ¬ DataKeys.IsEmpty (δ := δ) (DataKeys.key ((Position.block, b) : Position × BClass H) p c) := fun c hb => by
    have h5 := h3 c
    rw [hE.1 _ hb, ClassData.sols_empty] at h5; exact h5
  have h5 : DataKeys.key ((Position.block, b) : Position × BClass H) p (none : p.blockPartition.idx) = (.block, (p.piece (none : p.blockPartition.idx)).cls) := Prod.ext (by change Position.of _ _ = _; rw [floor_base_none, Position.of_self]) rfl
  have h6 := DataKeys.key_lt' hc h1 h2 h4 (none : p.blockPartition.idx)
  have h7 := hE.2 _ (h4 (none : p.blockPartition.idx)) h6
  have h8 := (h3 (none : p.blockPartition.idx)).1
  rw [h5] at h6 h7 h8
  obtain ⟨f⟩ := nonempty_iso_block p
  refine IsCollarAt.exists_sphereZero h hm (b := (none : p.blockPartition.idx)) (hm.isMarked_block.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt) h7.isOpen_Up (h7.sub h8) fun β hβ e he => hz _ h6 β hβ e ?_
  rw [h5] at he
  exact he

/-- **One functor near all products of solutions** (`exists_collar_all`) which does not perturb on the marked sphere. -/
theorem exists_collar_all_sphere (hc : ModuliCompact δ) {R : CRRep δ} {𝒟 : Position × BClass H → ClassData δ} {b : BClass H} (I : letI := markedDataKeys δ; StepStatements (Position × BClass H) R) (hE : letI := markedDataKeys δ; EarlierGood R stdRho 𝒟 (.block, b))
    (hz : letI := markedDataKeys δ; ∀ b', DataKeys.Lt δ ((Position.block, b') : Position × BClass H) (.block, b) → ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β ∈ (𝒟 (.block, b')).Up → ∀ e : β.Forms, 0 < (𝒟 (.block, b')).Λ (formClass β e) → SphereZero e) :
    letI := markedDataKeys δ; ∃ (V₀ : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), IsOpen V₀ ∧ V₀ ⊆ DataKeys.memSet ((Position.block, b) : Position × BClass H) ∧ Prod.fst '' prodSols 𝒟 ((Position.block, b) : Position × BClass H) ⊆ V₀ ∧ (ebClass R).IsOver (R.over V₀) (pullΛ R Λ) ∧
      (∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 ((Position.block, b) : Position × BClass H) → IsCollar stdRho 𝒟 ((Position.block, b) : Position × BClass H) p Λ ∧ HasNeckRep R Λ (buildingClass δ p)) ∧
      (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V₀ → (DataKeys.free (δ := δ) ((Position.block, b) : Position × BClass H) → 1 ≤ α.data.top) → ∀ s ∈ Icc (0 : ℝ) 1, (∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e) ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 ((Position.block, b) : Position × BClass H)) ∧
      ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V₀ → ∀ e : α.Forms, 0 < Λ (formClass α e) → SphereZero e := by
  let := markedDataKeys δ
  obtain ⟨V₀, Λ, a1, a2, a3, a4, a5, a6⟩ := exists_collar_all I hc hE
  let 𝒱 : Set (Set (BldSpace δ)) := {V | IsOpen V ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V → ∀ e : α.Forms, 0 < Λ (formClass α e) → SphereZero e}
  refine ⟨V₀ ∩ ⋃₀ 𝒱, Λ, a1.inter (isOpen_sUnion fun V hV => hV.1), inter_subset_left.trans a2, ?_, a4.mono fun x hx => hx.1, a5, fun α hα => a6 α hα.1, fun α hα => ?_⟩
  · rintro _ ⟨⟨z, t⟩, hq, rfl⟩
    obtain ⟨p, rfl⟩ := exists_buildingClass z
    obtain ⟨V, v1, v2, v3⟩ := IsCollar.exists_sphereZero hc hE hz hq (a5 p t hq).1
    exact ⟨a3 ⟨_, hq, rfl⟩, V, ⟨v1, v3⟩, v2⟩
  · obtain ⟨V, hV, h1⟩ := hα.2
    exact hV.2 α h1

end SFT

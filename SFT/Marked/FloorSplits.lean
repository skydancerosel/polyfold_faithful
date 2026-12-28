import SFT.Marked.PerturbationOver
import SFT.Marked.FloorTangent

/-!
# Solutions which split at their floors: consistent perturbations and perturbations with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16 and 18.

* **`ConsistentPerturbation.splitsAtFloors`**: every solution of a consistent perturbation splits at its floors.
* `glueΛ M Λ Λ'`: for an open and closed set `M` of buildings, the function which is `Λ` over `M` and `Λ'` over the other buildings; **`PerturbationOver.glue`**: with two perturbations it is a perturbation over the set which is `𝒰` in `M` and `𝒰'` outside.
* `BlockPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ`: a perturbation `Λ` for the buildings with a marked sphere, given by `Λ₀` below and by `Λ₁` above the floor of the marked sphere; only the product formula and the description of the solutions by their floors are asked. A `MarkedPerturbation` has this property.
* Let `M` be the set of the buildings with a marked sphere. **`BlockPerturbation.splitsAtFloors_top`**: a solution with the marked sphere on its highest floor splits at its floors for `glueΛ M Λ Λ₀`; **`BlockPerturbation.splitsAtFloors_bot`**: a solution with the marked sphere on its lowest floor splits at its floors for `glueΛ M Λ Λ₁`.
  So one function describes the weights of the solution and of all its floors. Every solution with two floors is of one of the two kinds (`Building.sphereFloor_of_top_one`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ}

/-! ## 1. Consistent perturbations -/

/-- **Every solution of a consistent perturbation splits at its floors.** -/
theorem ConsistentPerturbation.splitsAtFloors {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)
    {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : SplitsAtFloors 𝒰 Λ α := by
  obtain ⟨x₀, hx₀⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨x, rfl, -⟩ := h.exists_level hR hF hα hx₀
  refine .of_eventually hx₀ ?_
  filter_upwards [h.eventually_product hR hF hα hx₀] with y hy γ hγ ht
  exact ⟨h.isSolutionFor_iff_floors, fun hfl e => (hy γ hγ ht).isProductAt_floors h hfl e⟩

/-! ## 2. Two perturbations over disjoint sets of buildings -/

section Glue

open Classical in
/-- The function which is `Λ` over the buildings in `M` and `Λ'` over the other buildings. -/
def glueΛ (M : Set (BldSpace δ)) (Λ Λ' : FormSpace δ → ℚ≥0) : FormSpace δ → ℚ≥0 := fun f => if formBase f ∈ M then Λ f else Λ' f

variable {M 𝒰 𝒰' : Set (BldSpace δ)} {Λ Λ' : FormSpace δ → ℚ≥0}

theorem glueΛ_of_mem {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∈ M) (e : α.Forms) : glueΛ M Λ Λ' (formClass α e) = Λ (formClass α e) := if_pos hα

theorem glueΛ_of_notMem {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∉ M) (e : α.Forms) : glueΛ M Λ Λ' (formClass α e) = Λ' (formClass α e) := if_neg hα

theorem pullΛ_glue_of_mem {w : R.S.A.W} (hw : R.g (R.S.A.P w) ∈ M) : pullΛ R (glueΛ M Λ Λ') w = pullΛ R Λ w := by
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.P w)
  have h1 := pullΛ_form T.mem (glueΛ M Λ Λ') ⟨w, rfl⟩
  have h2 := pullΛ_form T.mem Λ ⟨w, rfl⟩
  exact h1.trans ((glueΛ_of_mem ((buildingClass_bld T T.mem).symm ▸ hw) _).trans h2.symm)

theorem pullΛ_glue_of_notMem {w : R.S.A.W} (hw : R.g (R.S.A.P w) ∉ M) : pullΛ R (glueΛ M Λ Λ') w = pullΛ R Λ' w := by
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.P w)
  have h1 := pullΛ_form T.mem (glueΛ M Λ Λ') ⟨w, rfl⟩
  have h2 := pullΛ_form T.mem Λ' ⟨w, rfl⟩
  exact h1.trans ((glueΛ_of_notMem ((buildingClass_bld T T.mem).symm ▸ hw) _).trans h2.symm)

theorem mem_ite_of_mem {z : BldSpace δ} (hz : z ∈ M) : z ∈ M.ite 𝒰 𝒰' ↔ z ∈ 𝒰 := ⟨fun h => h.elim (fun h1 => h1.1) fun h1 => (h1.2 hz).elim, fun h => Or.inl ⟨h, hz⟩⟩

theorem mem_ite_of_notMem {z : BldSpace δ} (hz : z ∉ M) : z ∈ M.ite 𝒰 𝒰' ↔ z ∈ 𝒰' := ⟨fun h => h.elim (fun h1 => (hz h1.2).elim) fun h1 => h1.1, fun h => Or.inr ⟨h, hz⟩⟩

/-- The solutions in `M` are those of the first perturbation. -/
theorem isSolutionFor_glue_of_mem {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∈ M) : IsSolutionFor (M.ite 𝒰 𝒰') (glueΛ M Λ Λ') α ↔ IsSolutionFor 𝒰 Λ α :=
  and_congr (mem_ite_of_mem hα) (by rw [glueΛ_of_mem hα])

/-- The solutions outside `M` are those of the second perturbation. -/
theorem isSolutionFor_glue_of_notMem {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∉ M) : IsSolutionFor (M.ite 𝒰 𝒰') (glueΛ M Λ Λ') α ↔ IsSolutionFor 𝒰' Λ' α :=
  and_congr (mem_ite_of_notMem hα) (by rw [glueΛ_of_notMem hα])

/-- **Two perturbations over disjoint sets of buildings are one perturbation**: over the buildings in the open and closed set `M` it is the first, over the others the second. -/
theorem PerturbationOver.glue (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hM : IsClopen M) (h : PerturbationOver R 𝒰 Λ) (h' : PerturbationOver R 𝒰' Λ') : PerturbationOver R (M.ite 𝒰 𝒰') (glueΛ M Λ Λ') := by
  have e1 : ∀ {x : R.S.A.Obj}, R.g x ∈ M → EqNear (pullΛ R (glueΛ M Λ Λ')) (pullΛ R Λ) x := fun hx => ⟨R.over M, R.isOpen_over hM.isOpen, hx, fun w hw => pullΛ_glue_of_mem hw⟩
  have e2 : ∀ {x : R.S.A.Obj}, R.g x ∉ M → EqNear (pullΛ R (glueΛ M Λ Λ')) (pullΛ R Λ') x := fun hx => ⟨R.over Mᶜ, R.isOpen_over hM.compl.isOpen, hx, fun w hw => pullΛ_glue_of_notMem hw⟩
  have hs : ∀ x : R.S.A.Obj, R.S.A.P (R.F x) = x := fun x => hF.1.1.1 x
  refine ⟨(h.isOpen.inter hM.isOpen).union (h'.isOpen.sdiff hM.isClosed), ⟨isWFunctorOn_pullΛ R _ _, fun x hx => ?_⟩, fun a => ?_, fun x hx hpos => ?_⟩
  · by_cases hxM : R.g x ∈ M
    · exact (scPlusGermClass R.S.A).congr (h.multi.2 x ((mem_ite_of_mem hxM).1 hx)) (e1 hxM)
    · exact (scPlusGermClass R.S.A).congr (h'.multi.2 x ((mem_ite_of_notMem hxM).1 hx)) (e2 hxM)
  · convert ((h.compact a).inter_right hM.isClosed).union ((h'.compact a).inter_right hM.compl.isClosed) using 1
    ext z
    constructor
    · rintro ⟨α, rfl, h2, h3, h4⟩
      by_cases hz : buildingClass δ α ∈ M
      · exact Or.inl ⟨⟨α, rfl, h2, (mem_ite_of_mem hz).1 h3, by rwa [glueΛ_of_mem hz] at h4⟩, hz⟩
      · exact Or.inr ⟨⟨α, rfl, h2, (mem_ite_of_notMem hz).1 h3, by rwa [glueΛ_of_notMem hz] at h4⟩, hz⟩
    · rintro (⟨⟨α, rfl, h2, h3, h4⟩, hz⟩ | ⟨⟨α, rfl, h2, h3, h4⟩, hz⟩)
      · exact ⟨α, rfl, h2, (mem_ite_of_mem hz).2 h3, by rwa [glueΛ_of_mem hz]⟩
      · exact ⟨α, rfl, h2, (mem_ite_of_notMem hz).2 h3, by rwa [glueΛ_of_notMem hz]⟩
  · by_cases hxM : R.g x ∈ M
    · have h1 := (mem_ite_of_mem hxM).1 hx
      obtain ⟨h2, h3⟩ := h.generalPos x h1 (by rwa [pullΛ_glue_of_mem (by rwa [hs])] at hpos)
      have h4 := R.S.A.X.PObj.levelVal_levelMk 1 x h2
      exact ⟨h2, IsReducedOntoAtPt.congr hF (h4.symm ▸ (scPlusGermClass R.S.A).hasRepNear (h.multi.2 x h1)) (h4.symm ▸ e1 hxM) h3⟩
    · have h1 := (mem_ite_of_notMem hxM).1 hx
      obtain ⟨h2, h3⟩ := h'.generalPos x h1 (by rwa [pullΛ_glue_of_notMem (by rwa [hs])] at hpos)
      have h4 := R.S.A.X.PObj.levelVal_levelMk 1 x h2
      exact ⟨h2, IsReducedOntoAtPt.congr hF (h4.symm ▸ (scPlusGermClass R.S.A).hasRepNear (h'.multi.2 x h1)) (h4.symm ▸ e2 hxM) h3⟩

end Glue

/-! ## 3. Perturbations with a marked sphere -/

/-- In a building with two floors a marked sphere lies on the highest or on the lowest floor. -/
theorem Building.sphereFloor_of_top_one {α : Building H 3 (δ.δ 0).δ} (ht : α.data.top = 1) : α.sphereFloor = α.data.top ∨ α.sphereFloor = 0 := by
  have := α.sphereFloor_le
  omega

/-- **A perturbation for the buildings with a marked sphere, between two perturbations**: the floor of the marked sphere is one block, which need not be connected, with the function `Λ`; below it the pieces have the function `Λ₀`, above it `Λ₁`. -/
structure BlockPerturbation (R : CRRep δ) (𝒰₀ : Set (BldSpace δ)) (Λ₀ : FormSpace δ → ℚ≥0) (𝒰₁ : Set (BldSpace δ)) (Λ₁ : FormSpace δ → ℚ≥0) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) : Prop where
  base : PerturbationOver R 𝒰 Λ
  /-- the buildings in `𝒰` have a marked sphere -/
  sub : 𝒰 ⊆ markedSet δ
  /-- the product formula with one block, where the block and the pieces lie in the three open sets -/
  product : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → buildingClass δ α.block ∈ 𝒰 → (∀ p : α.floorPieces, pieceFloor p < α.sphereFloor → buildingClass δ (α.piece p) ∈ 𝒰₀) →
    (∀ p : α.floorPieces, α.sphereFloor < pieceFloor p → buildingClass δ (α.piece p) ∈ 𝒰₁) → ∀ e : α.Forms, IsBlockProductAt (Λ (formClass α e)) Λ₀ Λ₁ Λ e
  /-- a building in `𝒰` is a solution if and only if its trivial cylinders are holomorphic, its block is a solution, and its pieces are solutions for `Λ₀` below and for `Λ₁` above the block -/
  solution_iff : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → (IsSolutionFor 𝒰 Λ α ↔
    α.CylHolomorphic ∧ IsSolutionFor 𝒰 Λ α.block ∧ (∀ p : α.floorPieces, pieceFloor p < α.sphereFloor → IsSolutionFor 𝒰₀ Λ₀ (α.piece p)) ∧ ∀ p : α.floorPieces, α.sphereFloor < pieceFloor p → IsSolutionFor 𝒰₁ Λ₁ (α.piece p))

theorem MarkedPerturbation.blockPerturbation {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) : BlockPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ where
  base := h.over
  sub := h.sub
  product := h.product
  solution_iff α hα := h.solution_iff α (mem_markedSet.1 (h.sub hα)) (h.three α hα)

namespace BlockPerturbation

variable {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} (h : BlockPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁)
  (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

include h in
theorem isMarked {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : α.IsMarked := mem_markedSet.1 (h.sub hα.1)

include h h₀ h₁ in
/-- The floors of a solution are solutions: for `Λ` the floor of the marked sphere, for `Λ₀` the floors below it, and for `Λ₁` the floors above it. -/
theorem isSolutionFor_floor {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {i : ℕ} (hi : i ≤ α.data.top) :
    (i = α.sphereFloor → IsSolutionFor 𝒰 Λ (α.floorBlock hi)) ∧ (i < α.sphereFloor → IsSolutionFor 𝒰₀ Λ₀ (α.floorBlock hi)) ∧ (α.sphereFloor < i → IsSolutionFor 𝒰₁ Λ₁ (α.floorBlock hi)) := by
  obtain ⟨-, h2, h3, h4⟩ := (h.solution_iff α hα.1).1 hα
  exact ⟨fun h5 => by subst h5; exact h2, fun h5 => h₀.isSolutionFor_floorBlock hi fun p hp => h3 p (hp ▸ h5), fun h5 => h₁.isSolutionFor_floorBlock hi fun p hp => h4 p (hp ▸ h5)⟩

include h in
/-- The product formula for the floors at a building in `𝒰`, if the floors satisfy the conditions of the product formulas. -/
theorem isProductAt_floors {γ : Building H 3 (δ.δ 0).δ} {s : ℕ} (hs : γ.sphereFloor = s) (hγ : buildingClass δ γ ∈ 𝒰)
    (hfl : ∀ i (hi : i ≤ γ.data.top), (i = s → buildingClass δ (γ.floorBlock hi) ∈ 𝒰) ∧ (i < s → HasPieceProduct 𝒰₀ Λ₀ (γ.floorBlock hi)) ∧ (s < i → HasPieceProduct 𝒰₁ Λ₁ (γ.floorBlock hi))) (e : γ.Forms) :
    @IsProductAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ γ γ.floorPartition (Λ (formClass γ e)) (fun i : Fin (γ.data.top + 1) => blockWeight Λ₀ Λ₁ Λ s i.1) e := by
  subst hs
  have key : ∀ (p : γ.floorPieces) (𝒱 : Set (BldSpace δ)) (Θ : FormSpace δ → ℚ≥0), HasPieceProduct 𝒱 Θ (γ.floorBlock (γ.isBuilding.floor_le (Building.pieceBase p))) → buildingClass δ (γ.piece p) ∈ 𝒱 := fun p 𝒱 Θ h1 => by
    obtain ⟨φ, -, h2, h3⟩ := γ.exists_pieces_floorBlock (γ.isBuilding.floor_le (Building.pieceBase p))
    obtain ⟨q, hq⟩ := (h2 p).2 rfl
    have h4 := h1.1 q
    rwa [(h3 q).1, hq] at h4
  refine isProductAt_floor (h.product γ hγ ((hfl _ γ.sphereFloor_le).1 rfl) (fun p hp => key p _ _ ((hfl _ _).2.1 hp)) (fun p hp => key p _ _ ((hfl _ _).2.2 hp)) e) fun i hi hne e' => ?_
  rcases lt_or_gt_of_ne hne with h1 | h1
  · rw [blockWeight_lt h1]; exact ((hfl i hi).2.1 h1).2 e'
  · rw [blockWeight_gt h1]; exact ((hfl i hi).2.2 h1).2 e'

include h h₀ h₁ hR hF in
/-- **The floors of the buildings near a solution**, on its stratum: the marked sphere is on the same floor, and the floors satisfy the conditions of the product formulas. -/
theorem eventually_floors {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = α.data.top → buildingClass δ γ ∈ 𝒰 ∧ γ.sphereFloor = α.sphereFloor ∧
      ∀ i (hi : i ≤ γ.data.top), (i = α.sphereFloor → buildingClass δ (γ.floorBlock hi) ∈ 𝒰) ∧ (i < α.sphereFloor → HasPieceProduct 𝒰₀ Λ₀ (γ.floorBlock hi)) ∧ (α.sphereFloor < i → HasPieceProduct 𝒰₁ Λ₁ (γ.floorBlock hi)) := by
  letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, hface, 𝔓, -, hxb, hfl'⟩ := exists_faceGerm_floor hR hF.1.1.1 𝒜 ((h.solution_iff α hα.1).1 hα).1 hx (h.base.exists_level hR hF hα hx).choose_spec.2.1
  have hsol := fun b => h.isSolutionFor_floor h₀ h₁ hα (Nat.lt_succ_iff.1 (e b).2)
  have hnear : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, ∀ γ : Building H 3 (δ.δ 0).δ, R.g (𝔤.ptb b u) = buildingClass δ γ → γ.data.top = 0 →
      ((e b).1 = α.sphereFloor → buildingClass δ γ ∈ 𝒰) ∧ ((e b).1 < α.sphereFloor → HasPieceProduct 𝒰₀ Λ₀ γ) ∧ (α.sphereFloor < (e b).1 → HasPieceProduct 𝒰₁ Λ₁ γ) := eventually_all.2 fun b => by
    have h3 := (VarGerm.continuousAt_ptb (𝔤 := 𝔤) b).tendsto
    rw [𝔤.ptb_zero] at h3
    have ht : (α.floorBlock (Nat.lt_succ_iff.1 (e b).2)).data.top = 0 := top_floorBlock _
    rcases lt_trichotomy ((e b).1) α.sphereFloor with h4 | h4 | h4
    · filter_upwards [h3.eventually (h₀.eventually_product hR hF ((hsol b).2.1 h4) (hxb b))] with u hu γ h5 h6
      exact ⟨fun h7 => absurd h7 h4.ne, fun _ => hu γ h5 (h6.trans ht.symm), fun h7 => absurd h7 h4.not_gt⟩
    · filter_upwards [((continuous_g R).continuousAt.tendsto.comp h3).eventually (h.base.isOpen.mem_nhds ((hxb b).symm ▸ ((hsol b).1 h4).1))] with u hu γ h5 h6
      exact ⟨fun _ => h5 ▸ hu, fun h7 => absurd h4 h7.ne, fun h7 => absurd h4 h7.ne'⟩
    · filter_upwards [h3.eventually (h₁.eventually_product hR hF ((hsol b).2.2 h4) (hxb b))] with u hu γ h5 h6
      exact ⟨fun h7 => absurd h7 h4.ne', fun h7 => absurd h7 h4.not_gt, fun _ => hu γ h5 (h6.trans ht.symm)⟩
  filter_upwards [hface.onto_face _ hnear, (R.isOpen_over h.base.isOpen).mem_nhds (show R.g _ ∈ 𝒰 from hx ▸ hα.1), T.iso.base.isOpen_source.mem_nhds T.mem] with y h2 h3 h4 γ hγ ht
  obtain ⟨u, ⟨h6, h7⟩, rfl⟩ := h2 (by rw [degIndex_eq_top hγ, degIndex_eq_top hx, ht])
  obtain ⟨-, -, -, hcls⟩ := hfl' u h7
  obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T h4).trans hγ)
  have h𝒰 : buildingClass δ γ ∈ 𝒰 := hγ ▸ h3
  have hfl : ∀ i (hi : i ≤ γ.data.top), (i = α.sphereFloor → buildingClass δ (γ.floorBlock hi) ∈ 𝒰) ∧ (i < α.sphereFloor → HasPieceProduct 𝒰₀ Λ₀ (γ.floorBlock hi)) ∧ (α.sphereFloor < i → HasPieceProduct 𝒰₁ Λ₁ (γ.floorBlock hi)) := fun i hi => by
    obtain ⟨b, hb⟩ := e.surjective ⟨i, by omega⟩
    obtain rfl : (e b).1 = i := congrArg Fin.val hb
    have hi' : (e b).1 ≤ (T.bld (𝔤.pt u)).data.top := f.top ▸ hi
    obtain ⟨g⟩ := nonempty_iso_floorBlock_of_iso f hi' hi
    exact h6 b _ ((hcls b hi').trans (buildingClass_eq.2 ⟨g⟩)) (top_floorBlock _)
  have hs : α.sphereFloor ≤ γ.data.top := ht ▸ α.sphereFloor_le
  exact ⟨h𝒰, (mem_markedSet.1 (h.sub h𝒰)).sphereFloor_eq_of_floorBlock hs (mem_markedSet.1 (h.sub ((hfl _ hs).1 rfl))), hfl⟩

include h h₀ h₁ hR hF in
/-- If the floors without the marked sphere all lie below it, or all above it, one function gives the weights at all floors. -/
theorem splitsAtFloors_glue {𝒰' : Set (BldSpace δ)} {Λ' : FormSpace δ → ℚ≥0} {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α)
    (hw : ∀ i ≤ α.data.top, i = α.sphereFloor ∨ (i < α.sphereFloor ∧ 𝒰' = 𝒰₀ ∧ Λ' = Λ₀) ∨ (α.sphereFloor < i ∧ 𝒰' = 𝒰₁ ∧ Λ' = Λ₁)) : SplitsAtFloors ((markedSet δ).ite 𝒰 𝒰') (glueΛ (markedSet δ) Λ Λ') α := by
  obtain ⟨x₀, hx₀⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨x, rfl, -⟩ := h.base.exists_level hR hF hα hx₀
  refine .of_eventually hx₀ ?_
  filter_upwards [h.eventually_floors h₀ h₁ hR hF hα hx₀] with y hy γ hγ ht
  obtain ⟨h𝒰, hs, hfl⟩ := hy γ hγ ht
  have hM : buildingClass δ γ ∈ markedSet δ := h.sub h𝒰
  have hm : γ.IsMarked := mem_markedSet.1 hM
  rw [← ht, ← hs] at hw
  rw [← hs] at hfl
  have hmem : ∀ i (hi : i ≤ γ.data.top), i = γ.sphereFloor → buildingClass δ (γ.floorBlock hi) ∈ markedSet δ := fun i hi h1 => h.sub ((hfl i hi).1 h1)
  have hnot : ∀ i (hi : i ≤ γ.data.top), i ≠ γ.sphereFloor → buildingClass δ (γ.floorBlock hi) ∉ markedSet δ := fun i hi h1 h2 => h1 (hm.sphereFloor_eq_of_floorBlock hi (mem_markedSet.1 h2)).symm
  -- a piece is a solution if its floor is
  have hpiece : ∀ {𝒱 : Set (BldSpace δ)} {Θ : FormSpace δ → ℚ≥0} (_ : ConsistentPerturbation R 𝒱 Θ) (p : γ.floorPieces), IsSolutionFor 𝒱 Θ (γ.floorBlock (γ.isBuilding.floor_le (Building.pieceBase p))) → IsSolutionFor 𝒱 Θ (γ.piece p) := fun h' p h4 => by
    obtain ⟨φ, -, k2, k3⟩ := γ.exists_pieces_floorBlock (γ.isBuilding.floor_le (Building.pieceBase p))
    obtain ⟨q, hq⟩ := (k2 p).2 rfl
    have h3 := (k3 q).1
    rw [hq] at h3
    exact (h'.isSol_piece h4 q).iso (buildingClass_eq.1 h3)
  refine ⟨(isSolutionFor_glue_of_mem hM).trans ⟨fun h1 => ⟨((h.solution_iff γ h𝒰).1 h1).1, fun i hi => ?_⟩, fun ⟨h1, h2⟩ => (h.solution_iff γ h𝒰).2 ⟨h1, ?_, fun p hp => ?_, fun p hp => ?_⟩⟩, fun _ e => ?_⟩
  · have h2 := h.isSolutionFor_floor h₀ h₁ h1 hi
    rcases hw i hi with h3 | ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩
    · exact (isSolutionFor_glue_of_mem (hmem i hi h3)).2 (h2.1 h3)
    · exact (isSolutionFor_glue_of_notMem (hnot i hi h3.ne)).2 (h2.2.1 h3)
    · exact (isSolutionFor_glue_of_notMem (hnot i hi h3.ne')).2 (h2.2.2 h3)
  · exact (isSolutionFor_glue_of_mem (hmem _ γ.sphereFloor_le rfl)).1 (h2 _ γ.sphereFloor_le)
  · rcases hw _ (γ.isBuilding.floor_le (Building.pieceBase p)) with h5 | ⟨h5, rfl, rfl⟩ | ⟨h5, -, -⟩
    · exact absurd h5 hp.ne
    · exact hpiece h₀ p ((isSolutionFor_glue_of_notMem (hnot _ _ h5.ne)).1 (h2 _ _))
    · exact absurd h5 hp.not_gt
  · rcases hw _ (γ.isBuilding.floor_le (Building.pieceBase p)) with h5 | ⟨h5, -, -⟩ | ⟨h5, rfl, rfl⟩
    · exact absurd h5 hp.ne'
    · exact absurd h5 hp.not_gt
    · exact hpiece h₁ p ((isSolutionFor_glue_of_notMem (hnot _ _ h5.ne')).1 (h2 _ _))
  · classical
    have h3 := h.isProductAt_floors rfl h𝒰 hfl e
    unfold IsProductAt at h3 ⊢
    rw [glueΛ_of_mem hM]
    refine h3.trans (if_congr Iff.rfl (Finset.prod_congr rfl fun i _ => ?_) rfl)
    have hi : i.1 ≤ γ.data.top := Nat.lt_succ_iff.1 i.2
    have h6 := (formClass_part_congr (floor_base_floor i) (floor_base_floor i) (γ.floorPartition.isPart i) (γ.isPart_floorPart hi) e).1
    rcases hw i.1 hi with h4 | ⟨h4, rfl, rfl⟩ | ⟨h4, rfl, rfl⟩
    · exact (congrFun (h4 ▸ blockWeight_self _) _).trans (glueΛ_of_mem (h6 ▸ hmem i.1 hi h4) _).symm
    · exact (congrFun (blockWeight_lt h4) _).trans (glueΛ_of_notMem (h6 ▸ hnot i.1 hi h4.ne) _).symm
    · exact (congrFun (blockWeight_gt h4) _).trans (glueΛ_of_notMem (h6 ▸ hnot i.1 hi h4.ne') _).symm

include h h₀ h₁ hR hF in
/-- **A solution with the marked sphere on its highest floor splits at its floors**, for the function which is `Λ` over the buildings with a marked sphere and `Λ₀` over the others. -/
theorem splitsAtFloors_top {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hs : α.sphereFloor = α.data.top) : SplitsAtFloors ((markedSet δ).ite 𝒰 𝒰₀) (glueΛ (markedSet δ) Λ Λ₀) α :=
  h.splitsAtFloors_glue h₀ h₁ hR hF hα fun i hi => (eq_or_lt_of_le (hs ▸ hi)).imp_right fun h1 => Or.inl ⟨h1, rfl, rfl⟩

include h h₀ h₁ hR hF in
/-- **A solution with the marked sphere on its lowest floor splits at its floors**, for the function which is `Λ` over the buildings with a marked sphere and `Λ₁` over the others. -/
theorem splitsAtFloors_bot {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hs : α.sphereFloor = 0) : SplitsAtFloors ((markedSet δ).ite 𝒰 𝒰₁) (glueΛ (markedSet δ) Λ Λ₁) α :=
  h.splitsAtFloors_glue h₀ h₁ hR hF hα fun _ _ => (Nat.eq_zero_or_pos _).imp (fun h1 => h1.trans hs.symm) fun h1 => Or.inr ⟨hs ▸ h1, rfl, rfl⟩


end BlockPerturbation

end SFT

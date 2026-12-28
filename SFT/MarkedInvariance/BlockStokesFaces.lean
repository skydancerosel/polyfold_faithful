import SFT.MarkedInvariance.BlockFaceNull

/-!
# The sum of the boundary integrals of `τ ∧ Ω_w(b)` is zero

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 1.8, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), 9.5 and Theorem 15.4.1.

Let `Λ` be a perturbation for the buildings `b ⊔ c` with a marked sphere `c`, given by `Λ₀` below and by `Λ₁` above the floor of the sphere, and let `B` be a class of such buildings. The solutions of index `k + deg w + 1` (translations divided out) in the class `B` have the boundary measure of the closed form `τ ∧ Ω_w(b)`.

* `floorLabel`: the classes of the two floors of a building, and whether the sphere lies on the upper floor. Trivial cylinders are left out;
* `SpherePerturbation.exists_finite_floor_cls`: only finitely many classes occur as the floors of the solutions in the class `B`;
* `joinFace`: the boundary points over the buildings `join v u M`, where `v` and `u` are solutions with given classes, and `M` is any partial matching of the positive ends of `v` with the negative ends of `u`; it may be empty;
* **`SpherePerturbation.sum_blockFaces_eq_zero`**: the sum of the measures of the faces with a connected curve for `Λ₀` below the block, and of the faces with a connected curve for `Λ₁` above the block, is zero. The connected curve may have no ends; it is then a curve with marked points, and `M = ∅`. The block need not be connected: besides the sphere it can have any number of connected pieces;
* **`SpherePerturbation.sum_blockFaces_classes_eq_zero`**: the same for the sum over a finite set of classes `B`. If a floor is not connected, the class of `join v u M` is not determined by the classes of the floors, but its invariant is.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter

noncomputable section

namespace SFT

open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle Building SFT.Perturbation Linearization15 MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-- A sum over the proofs of a statement is zero if its terms are zero. -/
theorem finsum_prop_eq_zero {P : Prop} {M : Type*} [AddCommMonoid M] {f : P → M} (hf : ∀ h, f h = 0) : ∑ᶠ h : P, f h = 0 :=
  (finsum_congr hf).trans finsum_zero

/-! ## 1. The classes of the floors -/

namespace Building

/-- A building without trivial cylinders has at most as many connected parts as pieces. -/
theorem numParts_le_of_no_cyl {v : Building H 3 (δ.δ 0).δ} (hv : ∀ x, ¬ v.data.IsTrivialCyl x) : v.cls.numParts ≤ Fintype.card v.floorPieces := by
  rw [numParts_cls, card_type_eq, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_surjective (fun c : v.floorPieces => v.dom.pieceOf (pieceBase c)) fun d => ?_
  obtain ⟨x, rfl⟩ := v.exists_pieceOf d
  obtain ⟨c, hc⟩ := exists_pieceSet (hv x)
  exact ⟨c, (pieceOf_of_mem hc).symm⟩

/-- A building without trivial cylinders and with at most one piece is connected. -/
theorem isConn_of_card_floorPieces {v : Building H 3 (δ.δ 0).δ} (hv : ∀ x, ¬ v.data.IsTrivialCyl x) (hc : Fintype.card v.floorPieces ≤ 1) : v.cls.IsConn := isConn_iff.2 fun x y => by
  obtain ⟨c, h1⟩ := exists_pieceSet (hv x)
  obtain ⟨c', h2⟩ := exists_pieceSet (hv y)
  obtain rfl := Fintype.card_le_one_iff.1 hc c c'
  exact (pieceOf_of_mem h1).trans (pieceOf_of_mem h2).symm

open Classical in
/-- The class of the floor `i`, without its trivial cylinders. -/
def floorCls (α : Building H 3 (δ.δ 0).δ) (i : ℕ) : BClass H := if hi : i ≤ α.data.top then (α.floorBlock hi).cls else α.cls

theorem floorCls_eq {α : Building H 3 (δ.δ 0).δ} {i : ℕ} (hi : i ≤ α.data.top) : α.floorCls i = (α.floorBlock hi).cls := dif_pos hi

/-- **The label of a building with two floors**: the classes of the lower and of the upper floor, and the statement that the sphere lies on the upper floor. -/
def floorLabel (α : Building H 3 (δ.δ 0).δ) : (BClass H × BClass H) × Prop := ((α.floorCls 0, α.floorCls 1), ∃ h1 : 1 ≤ α.data.top, (α.floorBlock h1).HasSphere)

theorem floorLabel_iso {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) : β.floorLabel = α.floorLabel := by
  have h1 : ∀ i, β.floorCls i = α.floorCls i := fun i => by
    by_cases hi : i ≤ α.data.top
    · have hi' : i ≤ β.data.top := f.top ▸ hi
      obtain ⟨g⟩ := nonempty_iso_floorBlock_of_iso f hi hi'
      rw [floorCls_eq hi, floorCls_eq hi', cls_eq_of_iso g]
    · rw [floorCls, floorCls, dif_neg hi, dif_neg (f.top ▸ hi), cls_eq_of_iso f]
  refine Prod.ext (Prod.ext (h1 0) (h1 1)) (propext ⟨fun ⟨h2, h3⟩ => ?_, fun ⟨h2, h3⟩ => ?_⟩)
  · obtain ⟨g⟩ := nonempty_iso_floorBlock_of_iso f.symm h2 (f.top ▸ h2)
    exact ⟨f.top ▸ h2, (hasSphere_iff_of_iso g).1 h3⟩
  · obtain ⟨g⟩ := nonempty_iso_floorBlock_of_iso f h2 (f.top ▸ h2)
    exact ⟨f.top ▸ h2, (hasSphere_iff_of_iso g).1 h3⟩

end Building

/-- **The invariants of the two floors of a joined building** with a given invariant are finitely many, if both are invariants of holomorphic buildings or of trivial cylinders. -/
theorem ModuliCompact.finite_floor_inv (hc : ModuliCompact δ) (t : Invariants H) : ∃ F : Set (Invariants H), F.Finite ∧ ∀ (p q : Invariants H) (o low upp : Multiset (OrbitsStar H)), (∃ i, IsRealized δ p i) → (∃ j, IsRealized δ q j) →
    p.2.2 = o + upp → q.2.1 = o + low → t = (p.1 + q.1, p.2.1 + low, q.2.2 + upp) → p ∈ F ∧ q ∈ F := by
  classical
  refine ⟨_, (hc.finite_split t).biUnion fun x _ => (Set.toFinite ({x.1, t.1 - x.1} : Set (ℝ × ℤ × ℕ))).prod (((finite_Iic x.2.1).union (finite_Iic x.2.2)).prod ((finite_Iic x.2.2).union (finite_Iic t.2.2))), ?_⟩
  rintro p q o low upp ⟨i, hp⟩ ⟨j, hq⟩ h1 h2 h3
  have n1 : none ∉ low := fun h => hq.none_notMem_neg (h2 ▸ Multiset.mem_add.2 (Or.inr h))
  have n2 : none ∉ upp := fun h => hp.none_notMem_pos (h1 ▸ Multiset.mem_add.2 (Or.inr h))
  have hx := hp.add (isRealized_cyl n1)
  have hy := hq.add (isRealized_cyl n2)
  have e1 : (p + Invariants.cyl low).1 = p.1 := add_zero _
  have e2 : (q + Invariants.cyl upp).1 = q.1 := add_zero _
  have hS : ∃ (y : Invariants H) (i j : ℕ), IsRealized δ (p + Invariants.cyl low) i ∧ IsRealized δ y j ∧ (p + Invariants.cyl low).2.2 = y.2.1 ∧ t = (p + Invariants.cyl low).comp y := by
    refine ⟨_, _, _, hx, hy, ?_, ?_⟩
    · change p.2.2 + low = q.2.1 + upp
      rw [h1, h2]; abel
    · rw [h3, Invariants.comp, e1, e2]; rfl
  have k1 : t.1 - p.1 = q.1 := by
    rw [h3]
    exact Prod.ext (add_sub_cancel_left _ _) (Prod.ext (add_sub_cancel_left _ _) (Nat.add_sub_cancel_left ..))
  refine ⟨mem_biUnion hS ⟨Or.inl e1.symm, Or.inl (Multiset.le_add_right _ _), Or.inl (Multiset.le_add_right _ _)⟩, mem_biUnion hS ⟨Or.inr ?_, Or.inr ?_, Or.inr ?_⟩⟩
  · change q.1 = t.1 - (p + Invariants.cyl low).1
    rw [e1, k1]
  · change q.2.1 ≤ p.2.2 + low
    rw [h1, h2, add_right_comm]; exact Multiset.le_add_right _ _
  · rw [h3]; exact Multiset.le_add_right _ _

variable [HasProperEmbedding E Q] {R : CRRep δ}

/-- **The invariant of a solution of a consistent perturbation is realized**, and the number of its connected parts is bounded by the largest height for this invariant. -/
theorem ConsistentPerturbation.exists_isRealized_inv {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) {v : Building H 3 (δ.δ 0).δ} (hv : IsSolutionFor 𝒰 Λ v) (hn : ∀ x, ¬ v.data.IsTrivialCyl x) :
    (∃ i, IsRealized δ v.inv i) ∧ (v.cls.numParts : ℕ∞) ≤ maxHeight δ v.inv := by
  have h1 : ∀ p : v.floorPieces, maxHeight δ (pieceBuilding le_rfl (δ.δ 0).pos p).inv ≠ 0 := fun p => h.maxHeight_ne_zero _ (h.isSol_piece hv p).1 (h.isSol_piece hv p).2
  choose c hc using fun p => exists_isRealized_iff.2 (Or.inr (h1 p))
  exact ⟨⟨_, isRealized_inv c hc⟩, le_trans (by exact_mod_cast numParts_le_of_no_cyl hn) (card_floorPieces_le h1)⟩

/-! ## 2. The label on the objects -/

variable (R) in
/-- **The label of an object**: that of the buildings over which it lies. -/
def objFloorLabel (y : R.S.A.Obj) : (BClass H × BClass H) × Prop := (exists_g_eq R y).choose.floorLabel

theorem objFloorLabel_eq {y : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hy : R.g y = buildingClass δ α) : objFloorLabel R y = α.floorLabel := by
  obtain ⟨f⟩ := buildingClass_eq.1 (hy.symm.trans (exists_g_eq R y).choose_spec)
  exact floorLabel_iso f

variable (R) in
/-- **The boundary points over the buildings `join v u M`**, where `v` is a solution for `Λ_v` with the class `a` and `u` is a solution for `Λ_u` with the class `a'`. The partial matching `M` is arbitrary, and it may be empty. -/
def joinFace (V : Set R.S.A.Obj) (Λ : FormSpace δ → ℚ≥0) (𝒰v : Set (BldSpace δ)) (Λv : FormSpace δ → ℚ≥0) (𝒰u : Set (BldSpace δ)) (Λu : FormSpace δ → ℚ≥0) (a a' : BClass H) : Set (R.S.A.baseEP.bdOver V (modelTheta R Λ)) :=
  {q | ∃ (y : R.S.A.Obj) (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u), R.S.A.X.π y = q.1 ∧ R.g y = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧
    IsSolutionFor 𝒰v Λv v ∧ IsSolutionFor 𝒰u Λu u ∧ v.cls = a ∧ u.cls = a'}

namespace SpherePerturbation

variable {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}
  (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h h₀ h₁

/-- **The floors of a solution with two floors**: the sphere lies on one of them, and it is a solution for `Λ`; the other one is a solution for `Λ₀` if it is the lower one, and for `Λ₁` if it is the upper one. -/
theorem floors_of_solution {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 1) :
    (α.sphereFloor = 1 ∧ α.floorLabel.2 ∧ IsSolutionFor 𝒰₀ Λ₀ (α.floorBlock (Nat.zero_le _)) ∧ IsSolutionFor 𝒰 Λ (α.floorBlock ht.ge)) ∨
      (α.sphereFloor = 0 ∧ ¬ α.floorLabel.2 ∧ IsSolutionFor 𝒰 Λ (α.floorBlock (Nat.zero_le _)) ∧ IsSolutionFor 𝒰₁ Λ₁ (α.floorBlock ht.ge)) := by
  have hm : α.IsMarked := mem_markedSet.1 (h.sub hα.1)
  have hfl := fun {j : ℕ} (hj : j ≤ α.data.top) => h.blockPerturbation.isSolutionFor_floor h₀ h₁ hα hj
  have hle := α.sphereFloor_le
  rcases Nat.lt_or_ge α.sphereFloor 1 with hs | hs
  · have hs0 : α.sphereFloor = 0 := by omega
    refine Or.inr ⟨hs0, fun ⟨h1, h2⟩ => ?_, (hfl _).1 hs0.symm, (hfl _).2.2 hs⟩
    have := hm.sphereFloor_eq_of_floorBlock h1 ((isMarked_iff_hasSphere le_rfl (δ.δ 0).pos).2 h2)
    omega
  · have hs1 : α.sphereFloor = 1 := by omega
    have h2 := (hfl ht.ge).1 hs1.symm
    exact Or.inl ⟨hs1, ⟨ht.ge, (mem_markedSet.1 (h.sub h2.1)).hasSphere le_rfl (δ.δ 0).pos⟩, (hfl _).2.1 (by omega), h2⟩

/-- **Only finitely many classes occur as the floors of the solutions in the class `B`.** -/
theorem exists_finite_floor_cls (hc : ModuliCompact δ) (B : BClass H) : ∃ S : Finset (BClass H), ∀ α : Building H 3 (δ.δ 0).δ, α.cls = B → IsSolutionFor 𝒰 Λ α → α.data.top = 1 → α.floorCls 0 ∈ S ∧ α.floorCls 1 ∈ S := by
  classical
  obtain ⟨F, hF, hF'⟩ := hc.finite_floor_inv (((B.inv.1.1, B.inv.1.2.1 - 2, B.inv.1.2.2 - 3), B.inv.2) : Invariants H)
  have f1 : ∀ p : Invariants H, {a : BClass H | ∃ v : Building H 3 (δ.δ 0).δ, v.inv = p ∧ a.numParts ≤ (maxHeight δ p).toNat ∧ v.cls = a}.Finite := fun p => finite_cls_of_numParts p _
  have hS : (⋃ p ∈ F, ({a : BClass H | ∃ v : Building H 3 (δ.δ 0).δ, v.inv = p ∧ a.numParts ≤ (maxHeight δ p).toNat ∧ v.cls = a} ∪ {a : BClass H | ∃ α : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ α ∧ α.inv = p + sphereInv ∧ α.cls = a})).Finite :=
    hF.biUnion fun p _ => (f1 p).union (h.finite_cls _)
  refine ⟨hS.toFinset, fun α hB hα ht => ?_⟩
  have hm : α.IsMarked := mem_markedSet.1 (h.sub hα.1)
  have mα : α.HasSphere := hm.hasSphere le_rfl (δ.δ 0).pos
  obtain ⟨hv, hu, M, ⟨Φ⟩⟩ := mα.exists_join ht ((h.blockPerturbation.solution_iff α hα.1).1 hα).1.stdCyl
  have hi : α.inv = _ := (inv_iso Φ le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans (inv_join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)
  have hb : (((B.inv.1.1, B.inv.1.2.1 - 2, B.inv.1.2.2 - 3), B.inv.2) : Invariants H) = α.bInv := by rw [← hB, inv_cls]; rfl
  rw [hb] at hF'
  -- the two kinds of floors
  have key₀ : ∀ {𝒰' : Set (BldSpace δ)} {Λ' : FormSpace δ → ℚ≥0} (_ : ConsistentPerturbation R 𝒰' Λ') {v : Building H 3 (δ.δ 0).δ}, IsSolutionFor 𝒰' Λ' v → (∀ x, ¬ v.data.IsTrivialCyl x) → v.inv ∈ F → v.cls ∈ hS.toFinset := fun h' v h1 h2 h3 => by
    refine hS.mem_toFinset.2 (mem_biUnion h3 (Or.inl ⟨v, rfl, ?_, rfl⟩))
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (hc.maxHeight_lt_top v.inv).ne
    have h4 := (h'.exists_isRealized_inv h1 h2).2
    rw [← hN] at h4 ⊢
    exact_mod_cast h4
  have key : ∀ {u : Building H 3 (δ.δ 0).δ}, IsSolutionFor 𝒰 Λ u → u.bInv ∈ F → u.cls ∈ hS.toFinset := fun h1 h3 =>
    hS.mem_toFinset.2 (mem_biUnion h3 (Or.inr ⟨_, h1, (mem_markedSet.1 (h.sub h1.1)).inv_eq, rfl⟩))
  have real : ∀ {u : Building H 3 (δ.δ 0).δ}, IsSolutionFor 𝒰 Λ u → ∃ i, IsRealized δ u.bInv i := fun h1 => exists_isRealized_iff.2 (h.cond _ h1).hasCurves
  rw [floorCls_eq (Nat.zero_le _), floorCls_eq ht.ge]
  have n0 := not_isTrivialCyl_floorBlock (α := α) (Nat.zero_le _)
  have n1 := not_isTrivialCyl_floorBlock (α := α) ht.ge
  rcases h.floors_of_solution h₀ h₁ hα ht with ⟨-, -, s0, s1⟩ | ⟨-, -, s0, s1⟩
  · have e1 := (mem_markedSet.1 (h.sub s1.1)).inv_eq
    obtain ⟨m1, m2⟩ := hF' (α.floorBlock (Nat.zero_le _)).inv (α.floorBlock ht.ge).bInv M.orbits M.lowOrbits M.uppOrbits (h₀.exists_isRealized_inv s0 n0).1 (real s1) M.labels_pos M.labels_neg (by
      refine (eq_bInv (hi.trans ?_)).symm
      rw [e1]
      exact Prod.ext (add_assoc _ _ _).symm (Prod.ext (add_zero _).symm (add_right_comm _ _ _)))
    exact ⟨key₀ h₀ s0 n0 m1, key s1 m2⟩
  · have e1 := (mem_markedSet.1 (h.sub s0.1)).inv_eq
    obtain ⟨m1, m2⟩ := hF' (α.floorBlock (Nat.zero_le _)).bInv (α.floorBlock ht.ge).inv M.orbits M.lowOrbits M.uppOrbits (real s0) (h₁.exists_isRealized_inv s1 n1).1 M.labels_pos M.labels_neg (by
      refine (eq_bInv (hi.trans ?_)).symm
      rw [e1]
      exact Prod.ext (add_right_comm _ _ _) (Prod.ext (add_right_comm _ _ _) (add_zero _).symm))
    exact ⟨key s0 m1, key₀ h₁ s1 n1 m2⟩

/-! ## 3. The faces -/

include hn hR in
/-- **The label is constant on the boundary points with two floors near a solution.** -/
theorem eventually_objFloorLabel {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 1) {y : R.S.A.Obj} (hy : R.g y = buildingClass δ α) : ∀ᶠ z in 𝓝 y, R.S.A.X.PObj.degIndex z = 1 → objFloorLabel R z = objFloorLabel R y := by
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  obtain ⟨x, rfl, -⟩ := h.over.exists_level hR hF hα hy
  obtain ⟨𝒱, Θ', hP, hPα, hsp, -, -⟩ := h.exists_glued h₀ h₁ hn hR hα ht
  obtain ⟨O, hxO, cut, xb, hc, -, hfl, -⟩ := hP.exists_ker_equiv hn hR hPα hsp ht hy
  have hcont : ∀ i, ContinuousAt (fun z => R.g (cut i z)) (R.S.A.X.PObj.levelVal 1 x) := fun i => (continuous_g R).continuousAt.comp ((hc i).continuousOn.continuousAt ((hc i).isOpen.mem_nhds hxO))
  have hO : O ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x) := (hc ⟨0, Nat.succ_pos _⟩).isOpen.mem_nhds hxO
  have hd : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = α.data.top := degIndex_eq_top hy
  have hcls : ∀ i : Fin (α.data.top + 1), ∀ᶠ z in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.g (cut i z) ∈ classSet δ (α.floorCls i.1) := fun i =>
    (hcont i).eventually ((isClopen_classSet _).2.mem_nhds (show R.g (cut i (R.S.A.X.PObj.levelVal 1 x)) ∈ classSet δ (α.floorCls i.1) from by rw [hfl _ hxO hd α hy i (Nat.lt_succ_iff.1 i.2), floorCls_eq (Nat.lt_succ_iff.1 i.2)]; exact mem_classSet_iff.2 rfl))
  let i₁ : Fin (α.data.top + 1) := ⟨1, by omega⟩
  have hsph : ∀ᶠ z in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.g (cut i₁ z) ∈ hasSphereSet δ ↔ R.g (cut i₁ (R.S.A.X.PObj.levelVal 1 x)) ∈ hasSphereSet δ := by
    by_cases h2 : R.g (cut i₁ (R.S.A.X.PObj.levelVal 1 x)) ∈ hasSphereSet δ
    · filter_upwards [(hcont i₁).eventually (isClopen_hasSphereSet.2.mem_nhds h2)] with z hz using iff_of_true hz h2
    · filter_upwards [(hcont i₁).eventually (isClopen_hasSphereSet.compl.2.mem_nhds h2)] with z hz using iff_of_false hz h2
  filter_upwards [hO, eventually_all.2 hcls, hsph] with z hz h2 h3 hdz
  obtain ⟨γ, hγ⟩ := exists_g_eq R z
  have ht' : γ.data.top = 1 := (degIndex_eq_top hγ).symm.trans hdz
  have hfz := fun (i : Fin (α.data.top + 1)) (hi : i.1 ≤ γ.data.top) => hfl z hz (hdz.trans ht.symm) γ hγ i hi
  have e : ∀ i : Fin (α.data.top + 1), γ.floorCls i.1 = α.floorCls i.1 := fun i => by
    have hi : i.1 ≤ γ.data.top := (Nat.lt_succ_iff.1 i.2).trans (ht.trans ht'.symm).le
    have h4 := h2 i
    rw [hfz i hi] at h4
    exact (floorCls_eq hi).trans (mem_classSet_iff.1 h4)
  rw [objFloorLabel_eq hγ, objFloorLabel_eq hy]
  refine Prod.ext (Prod.ext (e ⟨0, Nat.succ_pos _⟩) (e i₁)) (propext ?_)
  rw [hfz i₁ ht'.ge, hfl _ hxO hd α hy i₁ ht.ge] at h3
  replace h3 : (γ.floorBlock ht'.ge).HasSphere ↔ (α.floorBlock ht.ge).HasSphere := mem_hasSphereSet.symm.trans (h3.trans mem_hasSphereSet)
  exact ⟨fun ⟨_, h5⟩ => ⟨ht.ge, h3.1 h5⟩, fun ⟨_, h5⟩ => ⟨ht'.ge, h3.2 h5⟩⟩

omit h h₀ h₁ in
/-- The buildings over a point of the support in the class `B` are solutions in this class. -/
theorem _root_.SFT.solution_of_mem_classPart (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {V : Set R.S.A.Obj} {B : BClass H} (hV : V ⊆ classPart R 𝒰 B) {y : R.S.A.Obj} (hy : y ∈ supp (V.indicator (modelTheta R Λ)))
    {γ : Building H 3 (δ.δ 0).δ} (hγ : R.g y = buildingClass δ γ) : γ.cls = B ∧ IsSolutionFor 𝒰 Λ γ := by
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  rw [supp_indicator] at hy
  have h1 : R.g y ∈ 𝒰 ∩ classSet δ B := hV hy.1
  rw [hγ] at h1
  refine ⟨mem_classSet_iff.1 h1.2, h1.1, ?_⟩
  rw [← pullΛ_section hR hF.1.1.1 Λ hγ]
  have h2 : (0 : ℚ) < modelTheta R Λ y := hy.2
  exact_mod_cast h2

variable {V : Set R.S.A.Obj} {B : BClass H}

include hn hR in
/-- **The label of the floors is a label of the faces.** -/
theorem isFaceLabel_objFloorLabel (hV : V ⊆ classPart R 𝒰 B) : R.S.A.baseEP.IsFaceLabel V (modelTheta R Λ) (objFloorLabel R) where
  invariant φ := by
    obtain ⟨α, hα⟩ := exists_g_eq R (R.S.A.X.src φ)
    have h1 : R.S.A.X.π (R.S.A.X.src φ) = R.S.A.X.π (R.S.A.X.tgt φ) := R.S.A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩
    exact (objFloorLabel_eq hα).trans (objFloorLabel_eq (((g_eq_iff R).2 h1).symm.trans hα)).symm
  locConst y hy hd := by
    obtain ⟨α, hα⟩ := exists_g_eq R y
    filter_upwards [h.eventually_objFloorLabel h₀ h₁ hn hR (solution_of_mem_classPart hn hR hV (supp_boundaryTheta_subset _ hy).2 hα).2 ((degIndex_eq_top hα).symm.trans hd) hα] with z hz _ hdz using hz hdz

include hn hR in
/-- **The faces with a connected curve below the block**: they consist of the points with the label `(a, a')` and the sphere on the upper floor. -/
theorem joinFace_upper_eq (hV : V ⊆ classPart R 𝒰 B) {a a' : BClass H} (ha : a.IsConn) : joinFace R V Λ 𝒰₀ Λ₀ 𝒰 Λ a a' = R.S.A.baseEP.face V (modelTheta R Λ) (objFloorLabel R) ((a, a'), True) := by
  ext q
  constructor
  · rintro ⟨y, v, u, hv, hu, M, hy, hg, sv, su, rfl, rfl⟩
    have mu : u.HasSphere := (mem_markedSet.1 (h.sub su.1)).hasSphere le_rfl (δ.δ 0).pos
    obtain ⟨g0⟩ := floorBlock_join_low hv hu M (not_isTrivialCyl_of_conn hv ha)
    obtain ⟨g1⟩ := floorBlock_join_upp hv hu M (mu.not_isTrivialCyl le_rfl (δ.δ 0).pos hu)
    refine ⟨y, hy, degIndex_eq_top hg, (objFloorLabel_eq hg).trans (Prod.ext (Prod.ext ?_ ?_) (propext ⟨fun _ => trivial, fun _ => ⟨le_rfl, (hasSphere_iff_of_iso g1).2 mu⟩⟩))⟩
    · exact (floorCls_eq (Nat.zero_le _)).trans (cls_eq_of_iso g0).symm
    · exact (floorCls_eq (i := 1) le_rfl).trans (cls_eq_of_iso g1).symm
  · rintro ⟨y, hy, hd, hl⟩
    obtain ⟨z, hz, hzq⟩ := q.2
    obtain ⟨γ, hγ⟩ := exists_g_eq R z
    have hyz : R.S.A.X.π y = R.S.A.X.π z := hy.trans hzq.symm
    have hγy : R.g y = buildingClass δ γ := ((g_eq_iff R).2 hyz).trans hγ
    have sγ := (solution_of_mem_classPart hn hR hV (supp_boundaryTheta_subset _ hz).2 hγ).2
    have ht := (degIndex_eq_top hγy).symm.trans hd
    rw [objFloorLabel_eq hγy] at hl
    have h5 : γ.floorLabel.2 := by rw [hl]; trivial
    rcases h.floors_of_solution h₀ h₁ sγ ht with ⟨-, -, s0, s1⟩ | ⟨-, h6, -⟩
    · obtain ⟨hv, hu, M, ⟨Φ⟩⟩ := ((mem_markedSet.1 (h.sub sγ.1)).hasSphere le_rfl (δ.δ 0).pos).exists_join ht ((h.blockPerturbation.solution_iff γ sγ.1).1 sγ).1.stdCyl
      exact ⟨y, _, _, hv, hu, M, hy, hγy.trans (buildingClass_eq.2 ⟨Φ.symm⟩), s0, s1, (floorCls_eq _).symm.trans (congrArg (fun l => l.1.1) hl), (floorCls_eq _).symm.trans (congrArg (fun l => l.1.2) hl)⟩
    · exact absurd h5 h6

include hn hR in
/-- **The faces with a connected curve above the block**: they consist of the points with the label `(a, a')` and the sphere on the lower floor. -/
theorem joinFace_lower_eq (hV : V ⊆ classPart R 𝒰 B) {a a' : BClass H} (ha : a'.IsConn) : joinFace R V Λ 𝒰 Λ 𝒰₁ Λ₁ a a' = R.S.A.baseEP.face V (modelTheta R Λ) (objFloorLabel R) ((a, a'), False) := by
  ext q
  constructor
  · rintro ⟨y, v, u, hv, hu, M, hy, hg, sv, su, rfl, rfl⟩
    have mv : v.IsMarked := mem_markedSet.1 (h.sub sv.1)
    obtain ⟨g0⟩ := floorBlock_join_low hv hu M ((mv.hasSphere le_rfl (δ.δ 0).pos).not_isTrivialCyl le_rfl (δ.δ 0).pos hv)
    obtain ⟨g1⟩ := floorBlock_join_upp hv hu M (not_isTrivialCyl_of_conn hu ha)
    obtain ⟨z, hz, hzq⟩ := q.2
    have hgz : R.g z = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := ((g_eq_iff R).2 (hzq.trans hy.symm)).trans hg
    have mj : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).IsMarked := mem_markedSet.1 (h.sub (solution_of_mem_classPart hn hR hV (supp_boundaryTheta_subset _ hz).2 hgz).2.1)
    refine ⟨y, hy, degIndex_eq_top hg, (objFloorLabel_eq hg).trans (Prod.ext (Prod.ext ?_ ?_) (propext ⟨fun ⟨h1, h2⟩ => ?_, False.elim⟩))⟩
    · exact (floorCls_eq (Nat.zero_le _)).trans (cls_eq_of_iso g0).symm
    · exact (floorCls_eq (i := 1) le_rfl).trans (cls_eq_of_iso g1).symm
    · have e1 := mj.sphereFloor_eq_of_floorBlock (Nat.zero_le _) (mv.iso g0.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt)
      have e2 := mj.sphereFloor_eq_of_floorBlock h1 ((isMarked_iff_hasSphere le_rfl (δ.δ 0).pos).2 h2)
      omega
  · rintro ⟨y, hy, hd, hl⟩
    obtain ⟨z, hz, hzq⟩ := q.2
    obtain ⟨γ, hγ⟩ := exists_g_eq R z
    have hyz : R.S.A.X.π y = R.S.A.X.π z := hy.trans hzq.symm
    have hγy : R.g y = buildingClass δ γ := ((g_eq_iff R).2 hyz).trans hγ
    have sγ := (solution_of_mem_classPart hn hR hV (supp_boundaryTheta_subset _ hz).2 hγ).2
    have ht := (degIndex_eq_top hγy).symm.trans hd
    rw [objFloorLabel_eq hγy] at hl
    have h5 : ¬ γ.floorLabel.2 := by rw [hl]; exact not_false
    rcases h.floors_of_solution h₀ h₁ sγ ht with ⟨-, h6, -⟩ | ⟨-, -, s0, s1⟩
    · exact absurd h6 h5
    · obtain ⟨hv, hu, M, ⟨Φ⟩⟩ := ((mem_markedSet.1 (h.sub sγ.1)).hasSphere le_rfl (δ.δ 0).pos).exists_join ht ((h.blockPerturbation.solution_iff γ sγ.1).1 sγ).1.stdCyl
      exact ⟨y, _, _, hv, hu, M, hy, hγy.trans (buildingClass_eq.2 ⟨Φ.symm⟩), s0, s1, (floorCls_eq _).symm.trans (congrArg (fun l => l.1.1) hl), (floorCls_eq _).symm.trans (congrArg (fun l => l.1.2) hl)⟩

/-! ## 4. The sum over the faces -/

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy}
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))
  {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (w : List ι) (hm : 0 < k + wordDeg d w)

section OneClass

variable (hV : V ⊆ indexClassPart R 𝒰 B (k + wordDeg d w + 1 : ℕ)) (ho : IsOrientationOver (isTame_rep R) hF hft hsec V o) (hcpt : IsCompact (R.S.A.X.π '' (V ∩ EpGroupoid.supp (modelTheta R Λ))))

include hn hR in
/-- **The boundary measure of `τ ∧ Ω_w(b)` is zero on the faces with two or more pieces off the floor of the sphere.** These are the labels for which the floor without the sphere is not connected. -/
theorem boundaryMeasure_face_eq_zero {l : (BClass H × BClass H) × Prop} (h1 : l.2 → ¬ l.1.1.IsConn) (h2 : ¬ l.2 → ¬ l.1.2.IsConn) :
    h.over.boundaryMeasure hm hV ho hcpt (sphereBlockClass R hρ Θ β hΘ hβ η hη w) (R.S.A.baseEP.face V (modelTheta R Λ) (objFloorLabel R) l) = 0 := by
  have hV' := hV.trans (indexClassPart_subset _)
  have ho1 := h.over.tameOrientedOver_of_orientation hV ho
  refine ho1.boundaryMeasure_eq_zero_of_form R.S.A.baseEP hm hcpt ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ ((h.isFaceLabel_objFloorLabel h₀ h₁ hn hR hV').measurableSet_face ho1 hcpt l) fun x₀ C hC i x hx hxD b hb => ?_
  obtain ⟨q, ⟨y, hy, hd, hl⟩, hq⟩ := hxD
  have hyx : R.S.A.X.π y = R.S.A.X.π (R.S.A.X.PObj.levelVal 1 x) := hy.trans hq
  obtain ⟨α, hα⟩ := exists_g_eq R (R.S.A.X.PObj.levelVal 1 x)
  have hαy : R.g y = buildingClass δ α := ((g_eq_iff R).2 hyx).trans hα
  have ht : α.data.top = 1 := (degIndex_eq_top hαy).symm.trans hd
  rw [objFloorLabel_eq hαy] at hl
  subst hl
  have hsα : IsSolutionFor 𝒰 Λ α := (solution_of_mem_classPart hn hR hV' (by rw [supp_indicator]; exact (mem_support_of_mem_sheet (A := R.S.A.baseEP) hC (C.boundarySheet_subset i hx)).1) hα).2
  have hcard : ∀ j (hj : j ≤ α.data.top), ¬ (α.floorCls j).IsConn → 1 < Fintype.card (α.floorBlock hj).floorPieces := fun j hj h3 => by
    by_contra h4
    exact h3 (floorCls_eq hj ▸ isConn_of_card_floorPieces (not_isTrivialCyl_floorBlock hj) (not_lt.1 h4))
  refine h.sphereBlockForm_eq_zero_of_pieces h₀ h₁ hn hR (hF := hF) hft hρ Θ β hβ η w hV' hC hx hα ht (fun j hj hne => hcard j hj ?_) b hb
  rcases h.floors_of_solution h₀ h₁ hsα ht with ⟨hs, h3, -⟩ | ⟨hs, h3, -⟩
  · obtain rfl : j = 0 := by omega
    exact h1 h3
  · obtain rfl : j = 1 := by omega
    exact h2 h3

include hn hR hV ho hcpt in
/-- The faces with a connected curve below the block are measurable. -/
theorem measurableSet_joinFace_upper {a a' : BClass H} (ha : a.IsConn) : MeasurableSet[R.S.A.baseEP.bdSigma (k + wordDeg d w) V (modelTheta R Λ)] (joinFace R V Λ 𝒰₀ Λ₀ 𝒰 Λ a a') := by
  have hV' := hV.trans (indexClassPart_subset _)
  rw [h.joinFace_upper_eq h₀ h₁ hn hR hV' ha]
  exact (h.isFaceLabel_objFloorLabel h₀ h₁ hn hR hV').measurableSet_face (h.over.tameOrientedOver_of_orientation hV ho) hcpt _

include hn hR hV ho hcpt in
/-- The faces with a connected curve above the block are measurable. -/
theorem measurableSet_joinFace_lower {a a' : BClass H} (ha : a'.IsConn) : MeasurableSet[R.S.A.baseEP.bdSigma (k + wordDeg d w) V (modelTheta R Λ)] (joinFace R V Λ 𝒰 Λ 𝒰₁ Λ₁ a a') := by
  have hV' := hV.trans (indexClassPart_subset _)
  rw [h.joinFace_lower_eq h₀ h₁ hn hR hV' ha]
  exact (h.isFaceLabel_objFloorLabel h₀ h₁ hn hR hV').measurableSet_face (h.over.tameOrientedOver_of_orientation hV ho) hcpt _

include hn hR in
/-- **The sum of the boundary integrals, with the faces given by finitely many classes of the floors.** Outside the finite set `S × S` the faces are empty. -/
theorem exists_sum_blockFaces (hc : ModuliCompact δ) (hcΘ : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hcη : ManifoldForm.extDeriv η = 0) :
    ∃ S : Finset (BClass H × BClass H), (∀ p : BClass H × BClass H, p.1.IsConn → p ∉ S → joinFace R V Λ 𝒰₀ Λ₀ 𝒰 Λ p.1 p.2 = ∅) ∧ (∀ p : BClass H × BClass H, p.2.IsConn → p ∉ S → joinFace R V Λ 𝒰 Λ 𝒰₁ Λ₁ p.1 p.2 = ∅) ∧
      (∑ p ∈ S, ∑ᶠ _ : p.1.IsConn, h.over.boundaryMeasure hm hV ho hcpt (sphereBlockClass R hρ Θ β hΘ hβ η hη w) (joinFace R V Λ 𝒰₀ Λ₀ 𝒰 Λ p.1 p.2)) +
        ∑ p ∈ S, ∑ᶠ _ : p.2.IsConn, h.over.boundaryMeasure hm hV ho hcpt (sphereBlockClass R hρ Θ β hΘ hβ η hη w) (joinFace R V Λ 𝒰 Λ 𝒰₁ Λ₁ p.1 p.2) = 0 := by
  classical
  have hV' := hV.trans (indexClassPart_subset _)
  have hlab := h.isFaceLabel_objFloorLabel h₀ h₁ hn hR hV'
  obtain ⟨S, hS⟩ := h.exists_finite_floor_cls h₀ h₁ hc B
  -- the labels of the solutions lie in a finite set
  have hmem : ∀ y ∈ supp (R.S.A.baseEP.X.boundaryTheta (V.indicator (modelTheta R Λ))), R.S.A.X.PObj.degIndex y = 1 → (objFloorLabel R y).1 ∈ S ×ˢ S := fun y hy hd => by
    obtain ⟨α, hα⟩ := exists_g_eq R y
    obtain ⟨h1, h2⟩ := solution_of_mem_classPart hn hR hV' (supp_boundaryTheta_subset _ hy).2 hα
    rw [objFloorLabel_eq hα]
    exact Finset.mem_product.2 (hS α h1 h2 ((degIndex_eq_top hα).symm.trans hd))
  have hempty : ∀ (p : BClass H × BClass H) (s : Prop), p ∉ S ×ˢ S → R.S.A.baseEP.face V (modelTheta R Λ) (objFloorLabel R) (p, s) = ∅ := fun p s hp => by
    refine eq_empty_of_forall_notMem fun q hq => hp ?_
    obtain ⟨y, hy, hd, hl⟩ := hq
    obtain ⟨z, hz, hzq⟩ := q.2
    have hyz : R.S.A.X.π z = R.S.A.X.π y := hzq.trans hy.symm
    have h1 := hmem z hz ((EP.degIndex_eq_of_π (A := R.S.A.baseEP) hyz).trans hd)
    rwa [hlab.eq_of_π hyz, hl] at h1
  refine ⟨S ×ˢ S, fun p hp hpS => (h.joinFace_upper_eq h₀ h₁ hn hR hV' hp).trans (hempty p _ hpS), fun p hp hpS => (h.joinFace_lower_eq h₀ h₁ hn hR hV' hp).trans (hempty p _ hpS), ?_⟩
  -- Stokes' theorem for the closed form
  have ho1 := h.over.tameOrientedOver_of_orientation hV ho
  have key := ho1.stokes_faces R.S.A.baseEP hm hcpt (h.over.isTransversal (hF := hF) (hft := hft) hV') hlab ((S ×ˢ S) ×ˢ ({True, False} : Finset Prop)) (fun y hy hd => Finset.mem_product.2 ⟨hmem y hy hd, by
    by_cases h1 : (objFloorLabel R y).2 <;> simp [h1]⟩) (sphereBlockClass R hρ Θ β hΘ hβ η hη w)
  rw [epFormsInftyD_sphereBlockClass R hρ Θ β hΘ hβ η hη hcΘ hcη w] at key
  have key' := key.symm.trans (show _ = (0 : ℝ) by simp [FormEval.tameBranchedIntegral, FormEval.concreteBranchedIntegral, branchedIntegral])
  rw [Finset.sum_product, Finset.sum_congr rfl fun p _ => Finset.sum_pair true_ne_false, Finset.sum_add_distrib] at key'
  refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_) (Finset.sum_congr rfl fun p _ => ?_)) key'
  · by_cases hp : p.1.IsConn
    · rw [finsum_eq_if, if_pos hp, h.joinFace_upper_eq h₀ h₁ hn hR hV' hp]; rfl
    · rw [finsum_eq_if, if_neg hp]
      exact (h.boundaryMeasure_face_eq_zero h₀ h₁ hn hR hρ Θ β hΘ hβ η hη w hm hV ho hcpt (l := (p, True)) (fun _ => hp) fun h1 => absurd trivial h1).symm
  · by_cases hp : p.2.IsConn
    · rw [finsum_eq_if, if_pos hp, h.joinFace_lower_eq h₀ h₁ hn hR hV' hp]; rfl
    · rw [finsum_eq_if, if_neg hp]
      exact (h.boundaryMeasure_face_eq_zero h₀ h₁ hn hR hρ Θ β hΘ hβ η hη w hm hV ho hcpt (l := (p, False)) (fun h1 => h1.elim) fun _ => hp).symm

include hn hR in
/-- **The sum of the boundary integrals of `τ ∧ Ω_w(b)` over the faces is zero**, for the closed form with the primitives `β`. The first sum is over the faces with a connected curve for `Λ₀` below the block, the second over those with a connected curve for `Λ₁` above the block; both have only finitely many terms which are not zero.
The connected curve may be without ends. In the block, connected pieces other than the sphere are allowed. -/
theorem sum_blockFaces_eq_zero (hc : ModuliCompact δ) (hcΘ : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hcη : ManifoldForm.extDeriv η = 0) :
    (∑ᶠ (p : BClass H × BClass H) (_ : p.1.IsConn), h.over.boundaryMeasure hm hV ho hcpt (sphereBlockClass R hρ Θ β hΘ hβ η hη w) (joinFace R V Λ 𝒰₀ Λ₀ 𝒰 Λ p.1 p.2)) +
      ∑ᶠ (p : BClass H × BClass H) (_ : p.2.IsConn), h.over.boundaryMeasure hm hV ho hcpt (sphereBlockClass R hρ Θ β hΘ hβ η hη w) (joinFace R V Λ 𝒰 Λ 𝒰₁ Λ₁ p.1 p.2) = 0 := by
  obtain ⟨S, e1, e2, e3⟩ := h.exists_sum_blockFaces h₀ h₁ hn hR hρ Θ β hΘ hβ η hη w hm hV ho hcpt hc hcΘ hcη
  rw [finsum_eq_sum_of_support_subset, finsum_eq_sum_of_support_subset]
  · exact e3
  · intro p hp
    by_contra h1
    refine hp ?_
    beta_reduce
    refine finsum_prop_eq_zero fun h2 => ?_
    rw [e2 p h2 h1]
    exact VectorMeasure.empty _
  · intro p hp
    by_contra h1
    refine hp ?_
    beta_reduce
    refine finsum_prop_eq_zero fun h2 => ?_
    rw [e1 p h2 h1]
    exact VectorMeasure.empty _

end OneClass

include hn hR in
/-- **The sum over a finite set `ℬ` of classes**, for example of all the classes of solutions with a given invariant (`SpherePerturbation.finite_cls`). For each pair of classes `p` of the two floors the measures of the faces in all the classes `B ∈ ℬ` are added, so that a pair `(v, u)` occurs with every partial matching `M` for which the class of `join v u M` is in `ℬ`. Outside the finite set `S` all the faces are empty. -/
theorem sum_blockFaces_classes_eq_zero (ℬ : Finset (BClass H)) {V : BClass H → Set R.S.A.Obj} {o : BClass H → ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} (hV : ∀ B, V B ⊆ indexClassPart R 𝒰 B (k + wordDeg d w + 1 : ℕ))
    (ho : ∀ B, IsOrientationOver (isTame_rep R) hF hft hsec (V B) (o B)) (hcpt : ∀ B, IsCompact (R.S.A.X.π '' (V B ∩ EpGroupoid.supp (modelTheta R Λ))))
    (hc : ModuliCompact δ) (hcΘ : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hcη : ManifoldForm.extDeriv η = 0) :
    ∃ S : Finset (BClass H × BClass H), (∀ B ∈ ℬ, ∀ p : BClass H × BClass H, p.1.IsConn → p ∉ S → joinFace R (V B) Λ 𝒰₀ Λ₀ 𝒰 Λ p.1 p.2 = ∅) ∧ (∀ B ∈ ℬ, ∀ p : BClass H × BClass H, p.2.IsConn → p ∉ S → joinFace R (V B) Λ 𝒰 Λ 𝒰₁ Λ₁ p.1 p.2 = ∅) ∧
      (∑ p ∈ S, ∑ᶠ _ : p.1.IsConn, ∑ B ∈ ℬ, h.over.boundaryMeasure hm (hV B) (ho B) (hcpt B) (sphereBlockClass R hρ Θ β hΘ hβ η hη w) (joinFace R (V B) Λ 𝒰₀ Λ₀ 𝒰 Λ p.1 p.2)) +
        ∑ p ∈ S, ∑ᶠ _ : p.2.IsConn, ∑ B ∈ ℬ, h.over.boundaryMeasure hm (hV B) (ho B) (hcpt B) (sphereBlockClass R hρ Θ β hΘ hβ η hη w) (joinFace R (V B) Λ 𝒰 Λ 𝒰₁ Λ₁ p.1 p.2) = 0 := by
  classical
  choose S e1 e2 e3 using fun B => h.exists_sum_blockFaces h₀ h₁ hn hR hρ Θ β hΘ hβ η hη w hm (hV B) (ho B) (hcpt B) hc hcΘ hcη
  have hsub : ∀ B ∈ ℬ, S B ⊆ ℬ.biUnion S := fun B hB => Finset.subset_biUnion_of_mem S hB
  refine ⟨ℬ.biUnion S, fun B hB p hp hpS => e1 B p hp fun h1 => hpS (hsub B hB h1), fun B hB p hp hpS => e2 B p hp fun h1 => hpS (hsub B hB h1), ?_⟩
  have comm : ∀ (P : Prop) (f : BClass H → ℝ), (∑ᶠ _ : P, ∑ B ∈ ℬ, f B) = ∑ B ∈ ℬ, ∑ᶠ _ : P, f B := fun P f => by
    by_cases hP : P <;> simp [hP]
  simp_rw [comm]
  rw [Finset.sum_comm, Finset.sum_comm (s := ℬ.biUnion S), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [← Finset.sum_subset (hsub B hB), ← Finset.sum_subset (hsub B hB)]
  · exact e3 B
  · refine fun p _ h1 => finsum_prop_eq_zero fun h2 => ?_
    rw [e2 B p h2 h1]
    exact VectorMeasure.empty _
  · refine fun p _ h1 => finsum_prop_eq_zero fun h2 => ?_
    rw [e1 B p h2 h1]
    exact VectorMeasure.empty _

end SpherePerturbation

end SFT

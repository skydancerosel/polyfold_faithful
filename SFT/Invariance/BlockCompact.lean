import SFT.Invariance.PartSolutions
import SFT.Invariance.BlockLimit
import SFT.Building.InterleaveAssembly

/-!
# The compactness of the solutions given by the parts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 16 and 18; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9.

Let `b` be a class of buildings with a marked sphere `c`, and let the data for the earlier keys be given. `blockSols 𝒟 b` is the set of the buildings `b₁ ⊔ … ⊔ b_k ⊔ c` with one floor in the class `b` for which `∂̄ = 0` on `c` and all `b_i ⊔ c` are solutions of the earlier data.

* `exists_connEquiv`, `exists_iso_piece_comp`: the connected parts of such a building are its pieces, and the pieces of `b_i ⊔ c` are `b_i` and `c`.
* `finite_cls_comp`: only finitely many classes of parts `b_i ⊔ c` occur.
* `exists_limit_of_comps`: the case of at least two components besides `c`. The limits of all `b_i ⊔ c` give the limits of the pieces, so the buildings converge; the limits of the `b_i ⊔ c` are parts of the limit `p`; and `p` is in `blockSols` or it is a product of solutions.
* **`exists_limit_of_parts`**: every sequence in `blockSols 𝒟 b` has a limit, along an ultrafilter, which is in `blockSols 𝒟 b` or is a product of solutions with several floors, if `b` does not have exactly two components.
* **`isCompact_blockSols`**: `blockSols 𝒟 b` together with the products of solutions is compact.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The pieces of a building with one floor and a marked sphere -/

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

/-- **The connected parts are the pieces.** -/
theorem exists_connEquiv (h : α.IsMarked) (ht : α.data.top = 0) : ∃ e : α.dom.PieceIdx ≃ α.floorPieces, ∀ i, pieceSet (e i) = α.connSet i := by
  let F : α.floorPieces → α.dom.PieceIdx := fun c => α.dom.pieceOf (pieceBase c)
  have hf : ∀ x, α.data.floor x = 0 := fun x => Nat.le_zero.1 ((α.isBuilding.floor_le x).trans ht.le)
  have h1 : Injective F := fun c c' hcc => by
    refine eq_of_mem_pieceSet (x := pieceBase c) (pieceBase_mem_pieceSet c) ?_
    exact NodedSurface.mem_of_pieceOf_eq (X := α.dom) (isPart_pieceSet c').clopen (fun a b hab ha => (isPart_pieceSet c').node a b ⟨hab, by rw [hf, hf]⟩ ha) (Eq.symm hcc) (pieceBase_mem_pieceSet c')
  have h2 : Surjective F := fun d => by
    obtain ⟨x, hx, ht⟩ := h.exists_not_isTrivialCyl d
    obtain ⟨c, hc⟩ := exists_pieceSet ht
    exact ⟨c, (pieceOf_of_mem hc).symm.trans hx⟩
  let e := Equiv.ofBijective F ⟨h1, h2⟩
  have h3 : ∀ i, F (e.symm i) = i := fun i => e.apply_symm_apply i
  refine ⟨e.symm, fun i => Subset.antisymm (fun x hx => (pieceOf_of_mem hx).trans (h3 i)) fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := exists_pieceSet (h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x)
  have h4 : F c = i := (pieceOf_of_mem hc).symm.trans hx
  rw [show e.symm i = c from e.symm_apply_eq.2 h4.symm]
  exact hc

/-- **The pieces of `b_i ⊔ c`** are the pieces `b_i` and `c` of the building. -/
theorem exists_iso_piece_comp (h : α.IsMarked) (ht : α.data.top = 0) {i j : α.dom.PieceIdx} (hj : j = i ∨ j = sphereIdx h) {p : α.floorPieces} (hp : pieceSet p = α.connSet j) :
    ∃ hq : (comp h ht i).data.IsPart (compIncl h ht i ⁻¹' α.connSet j) 0 0, Nonempty (Iso (Building.part hq) (α.piece p)) := by
  have hA := agree_part (isPart_withSphere h ht i)
  have hr := range_compIncl h ht i
  have hsub : α.connSet j ⊆ withSphere h i := by
    rcases hj with rfl | rfl
    exacts [subset_union_left, subset_union_right]
  have hq : (comp h ht i).data.IsPart (compIncl h ht i ⁻¹' α.connSet j) 0 0 := by
    refine (comp_isMarked h ht i).isPart_of_isClopen (top_comp h ht i) ((α.isClopen_connSet j).preimage hA.emb.emb.continuous) (fun x y hxy hx => (α.dom.pieceOf_eq ((hA.nodes x y).2 hxy)).symm.trans hx) ?_
    obtain ⟨x, hx⟩ := α.exists_pieceOf j
    obtain ⟨y, rfl⟩ := hr.superset (hsub hx)
    exact ⟨y, hx⟩
  refine ⟨hq, ?_⟩
  have h0 : pieceFloor p = 0 := Nat.le_zero.1 ((α.isBuilding.floor_le _).trans ht.le)
  have hB := α.agree_piece p
  rw [h0] at hB
  refine ⟨isoOfAgree (hA.comp (agree_part hq)) hB (Iso.refl α) ?_⟩
  have h1 : range (Building.partIncl hq) = compIncl h ht i ⁻¹' α.connSet j := (comp h ht i).dom.range_incl hq.clopen
  have h2 : range (α.pieceIncl p) = pieceSet p := α.dom.range_incl _
  rw [image_univ, h2, hp]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact h1.subset ⟨y, rfl⟩
  · intro hx
    obtain ⟨y, rfl⟩ := hr.superset (hsub hx)
    obtain ⟨z, rfl⟩ := h1.superset (show y ∈ _ from hx)
    exact ⟨z, rfl⟩

/-- The marked sphere is a holomorphic piece, if `∂̄α = 0` on it. -/
theorem isHolomorphic_piece_sphere (h : α.IsMarked) (hz : SphereZero α.cr) {p : α.floorPieces} (hp : pieceSet p = α.connSet (sphereIdx h)) : (α.piece p).IsHolomorphic := by
  rw [← cr_eq_zero_iff, ← resForm_cr]
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  refine Forms.ext_eval fun y v => ?_
  rw [resForm_eval, hz x hx _ (connSet_sphereIdx h hx ▸ hp ▸ (α.dom.range_incl _).subset ⟨y, rfl⟩) v]
  rfl

/-- **Only finitely many classes occur for the parts `b_i ⊔ c`** of the buildings in a class. -/
theorem finite_cls_comp (hc : ModuliCompact δ) (b : BClass H) :
    {a : BClass H | ∃ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx), α.cls = b ∧ i ≠ sphereIdx h ∧ SphereZero α.cr ∧ (∀ j, j ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht j).cls) ∧ (comp h ht i).cls = a}.Finite := by
  have h1 := hc.finite_pieces b.inv
  have h2 : {v : Invariants H | ∃ m ∈ {m : Multiset (Invariants H) | ∃ α : Building H 3 (δ.δ 0).δ, α.inv = b.inv ∧ (∀ p : α.floorPieces, SFT.maxHeight δ (Building.pieceBuilding le_rfl (δ.δ 0).pos p).inv ≠ 0) ∧
      m = (Finset.univ : Finset α.floorPieces).val.map fun p => (Building.pieceBuilding le_rfl (δ.δ 0).pos p).inv}, v ∈ m}.Finite := by
    refine (h1.biUnion fun m _ => Multiset.finite_toSet m).subset ?_
    rintro v ⟨m, hm, hv⟩
    exact mem_iUnion₂.2 ⟨m, hm, hv⟩
  refine (h2.biUnion fun v _ => finite_cls_of_blockCond hc (v + sphereInv)).subset ?_
  rintro a ⟨α, h, ht, i, hb, hi, hz, hne, rfl⟩
  obtain ⟨e, he⟩ := exists_connEquiv h ht
  have h0 : ∀ p : α.floorPieces, pieceFloor p = 0 := fun p => Nat.le_zero.1 ((α.isBuilding.floor_le _).trans ht.le)
  have hinv : ∀ j, (Building.pieceBuilding le_rfl (δ.δ 0).pos (e j)).inv = α.data.slab (α.connSet j) 0 0 := fun j => by rw [inv_pieceBuilding, he, h0]
  refine mem_iUnion₂.2 ⟨(comp h ht i).bInv, ⟨_, ⟨α, by rw [← hb, inv_cls], fun p => ?_, rfl⟩, Multiset.mem_map.2 ⟨e i, Finset.mem_univ _, (hinv i).trans (bInv_comp h ht hi).symm⟩⟩, comp h ht i, (comp_isMarked h ht i).inv_eq, ?_, rfl⟩
  · obtain ⟨j, rfl⟩ := e.surjective p
    by_cases hj : j = sphereIdx h
    · exact maxHeight_ne_zero_iff.2 ⟨α.piece (e j), isHolomorphic_piece_sphere h hz (hj ▸ he j), rfl⟩
    · rw [hinv, ← bInv_comp h ht hj]
      exact maxHeight_comp_ne_zero h ht hj (hne j hj)
  · have h3 := hne i hi
    simp only [Position.Empty, not_not, bInv_cls] at h3
    exact h3

end Building

/-- The elements of a finite set with a distinguished element. -/
theorem exists_optionEquiv {T : Type} [Finite T] (s : T) {M : ℕ} (h : Nat.card T = M + 1) : ∃ e : Option (Fin M) ≃ T, e none = s := by
  classical
  have h1 : Nat.card {t : T // t ≠ s} = M := by
    have h2 := Nat.card_congr (Equiv.optionSubtypeNe s)
    rw [Finite.card_option, h] at h2
    omega
  exact ⟨(Equiv.optionCongr (Finite.equivFinOfCardEq h1).symm).trans (Equiv.optionSubtypeNe s), rfl⟩

/-! ## 2. The limits -/

/-- **The buildings with one floor whose parts `b_i ⊔ c` are solutions.** -/
def blockSols (𝒟 : Position × BClass H → ClassData δ) (b : BClass H) : Set (BldSpace δ × ℝ) :=
  {w | ∃ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α = w.1 ∧ α.cls = b ∧ IsBlockSol 𝒟 h ht w.2}

attribute [local instance] markedDataKeys

variable {R : CRRep δ} {𝒟 : Position × BClass H → ClassData δ} {b : BClass H}

theorem EarlierGood.of_lt {K : Type} [DataKeys δ K] {𝒟 : K → ClassData δ} {a a' : K} (h : EarlierGood R stdRho 𝒟 a) (h' : DataKeys.Lt δ a' a) : EarlierGood R stdRho 𝒟 a' := ⟨h.1, fun b h1 h2 => h.2 b h1 (h2.trans h')⟩

/-- **The key of the block of a solution** is the key of the solution or an earlier one, and it is not empty. -/
theorem block_key_of_mem_sols (hc : ModuliCompact δ) {y : Building H 3 (δ.δ 0).δ} {t : ℝ} (h : EarlierGood R stdRho 𝒟 ((.block, y.cls) : Position × BClass H)) (hg : IsGood R stdRho 𝒟 ((.block, y.cls) : Position × BClass H)) (hy : (buildingClass δ y, t) ∈ (𝒟 (.block, y.cls)).sols) :
    ¬ Position.Empty δ .block y.block.cls ∧ (y.block.cls = y.cls ∨ DataKeys.Lt δ ((.block, y.block.cls) : Position × BClass H) (.block, y.cls)) := by
  refine ⟨h.notMem_empty (b := ((.block, y.block.cls) : Position × BClass H)) ⟨_, (block_mem_sols hy hg).1⟩, ?_⟩
  have hm : y.IsMarked := (mem_of_mem_sols hg hy).1 rfl
  rcases top_eq_zero_or_mem_prodSols hg hy with ⟨-, h1⟩ | h1
  · obtain ⟨f⟩ := (hm.formClass_block h1 y.cr).1
    exact .inl (cls_eq_of_iso f).symm
  · have h2 := (h.isGood_piece hc h1 none).2.1
    obtain ⟨f⟩ := nonempty_iso_block y
    change DataKeys.Lt δ ((Position.of _ (y.data.floor (y.blockPartition.base none)), _) : Position × BClass H) _ at h2
    rw [floor_base_none, Position.of_self, cls_eq_of_iso f] at h2
    exact .inr h2

/-- A building whose block has solutions as parts, and whose other pieces are solutions, is in `blockSols` or it is a product of solutions. -/
theorem mem_blockSols_or_prodSols (hc : ModuliCompact δ) (h : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hS : ∀ b', ¬ Position.Empty δ .block b' → DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b) → HasBlockSols 𝒟 b')
    {p : Building H 3 (δ.δ 0).δ} (hm : p.IsMarked) (hcyl : p.CylHolomorphic) (hb : p.cls = b) {s : ℝ} (h1 : IsBlockSol 𝒟 hm.isMarked_block (top_floorBlock _) s)
    (h2 : ∀ c : p.floorPieces, pieceFloor c ≠ p.sphereFloor → (buildingClass δ (p.piece c), s) ∈ (𝒟 (.of p.sphereFloor (pieceFloor c), (p.piece c).cls)).sols) :
    (buildingClass δ p, s) ∈ blockSols 𝒟 b ∪ prodSols 𝒟 ((.block, b) : Position × BClass H) := by
  rcases Nat.eq_zero_or_pos p.data.top with ht | ht
  · obtain ⟨f⟩ := (hm.formClass_block ht p.cr).1
    exact .inl ⟨p.block, hm.isMarked_block, top_floorBlock _, buildingClass_eq.2 ⟨f⟩, (cls_eq_of_iso f).symm.trans hb, h1⟩
  · obtain ⟨f⟩ := nonempty_iso_block p
    have hmem : Position.Mem .block b p := ⟨fun _ => hm, hb⟩
    have hkey : ((Position.key p .block none, (letI := p.blockPartition; (p.piece (none : p.blockPartition.idx)).cls)) : Position × BClass H) = (.block, p.block.cls) := Prod.ext (Position.of_eq_block.2 floor_base_none) (cls_eq_of_iso f)
    have h3 : ¬ Position.Empty δ .block p.block.cls := not_isEmpty_of_comp hm.isMarked_block (top_floorBlock _) fun i hi => h.notMem_empty (b := ((.block, _) : Position × BClass H)) ⟨_, (h1.2.2 i hi).1⟩
    have h4 : ∀ c : p.blockPartition.idx, ¬ Position.Empty δ (Position.key p .block c) (letI := p.blockPartition; (p.piece c).cls) := by
      rintro (_ | ⟨c, hc'⟩)
      · exact fun h5 => h3 ((congrArg (fun k : Position × BClass H => Position.Empty δ k.1 k.2) hkey).mp h5)
      · exact h.notMem_empty (b := ((.of p.sphereFloor (pieceFloor c), (p.piece c).cls) : Position × BClass H)) ⟨_, (h2 c hc').1⟩
    have h5 := DataKeys.key_lt' (a := ((.block, b) : Position × BClass H)) hc hmem (fun _ => ht) h4 none
    replace h5 : DataKeys.Lt δ ((.block, p.block.cls) : Position × BClass H) (.block, b) := (congrArg (fun k : Position × BClass H => DataKeys.Lt δ k (.block, b)) hkey).mp h5
    refine .inr (mem_prodSols.2 ⟨hmem, fun _ => ht, hcyl, ?_⟩)
    rintro (_ | ⟨c, hc'⟩)
    · have h6 := (hS _ h3 h5 p.block hm.isMarked_block (top_floorBlock _) s rfl).2 h1
      rw [buildingClass_eq.2 ⟨f⟩] at h6
      exact (congrArg (fun k => (buildingClass δ (letI := p.blockPartition; p.piece (none : p.blockPartition.idx)), s) ∈ (𝒟 k).sols) hkey).mpr h6
    · exact h2 c hc'

/-- The value `t` of the elements of a sequence in a compact set of solutions converges. -/
theorem exists_limit_sols {𝒰 : Ultrafilter ℕ} {D : ClassData δ} (hD : IsCompact D.sols) {γ : ℕ → Building H 3 (δ.δ 0).δ} {t : ℕ → ℝ} (h : ∀ᶠ k in (𝒰 : Filter ℕ), (buildingClass δ (γ k), t k) ∈ D.sols) :
    ∃ (y : Building H 3 (δ.δ 0).δ) (s : ℝ), (buildingClass δ y, s) ∈ D.sols ∧ Tendsto (fun k => bldClass (γ k)) 𝒰 (𝓝 (bldClass y)) ∧ Tendsto t 𝒰 (𝓝 s) := by
  let w : ℕ → BldSpace δ × ℝ := fun k => (bldClass (γ k), t k)
  have h5 : ∀ᶠ v in ((𝒰.map w : Ultrafilter _) : Filter (BldSpace δ × ℝ)), v ∈ D.sols := eventually_map.2 h
  obtain ⟨⟨z, s⟩, hz, hzl⟩ := hD.ultrafilter_le_nhds (𝒰.map w) (le_principal_iff.2 h5)
  obtain ⟨y, rfl⟩ := exists_buildingClass z
  have hzl' : Tendsto w 𝒰 (𝓝 (bldClass y, s)) := hzl
  exact ⟨y, s, hz, (continuous_fst.tendsto (bldClass y, s)).comp hzl', (continuous_snd.tendsto (bldClass y, s)).comp hzl'⟩

/-- **The limit of buildings with at least two components besides the sphere**, all of whose parts `b_i ⊔ c` are solutions. -/
theorem exists_limit_of_comps {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hn : 2 ≤ n) (hE : CollarExists (Position × BClass H) R) (hU : CollarUnique (Position × BClass H) R) (hc : ModuliCompact δ)
    (h : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hS : ∀ b', ¬ Position.Empty δ .block b' → DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b) → HasBlockSols 𝒟 b') {M : ℕ} (hM : Multiset.card b.1.1 = M + 1) (hM2 : 2 ≤ M)
    {α : ℕ → Building H 3 (δ.δ 0).δ} {t : ℕ → ℝ} (hα : ∀ k, (α k).IsMarked) (ht : ∀ k, (α k).data.top = 0) (hb : ∀ k, (α k).cls = b) (hs : ∀ k, IsBlockSol 𝒟 (hα k) (ht k) (t k)) :
    ∃ p s, Tendsto (fun k => (bldClass (α k), t k)) 𝒰 (𝓝 (bldClass p, s)) ∧ (buildingClass δ p, s) ∈ blockSols 𝒟 b ∪ prodSols 𝒟 ((.block, b) : Position × BClass H) := by
  -- the components
  choose E hE' using fun k => exists_connEquiv (hα k) (ht k)
  have hcard : ∀ k, Nat.card (α k).dom.PieceIdx = M + 1 := fun k => by rw [← card_type_eq, ← hM, ← hb k]; rfl
  choose e he using fun k => exists_optionEquiv (sphereIdx (hα k)) (hcard k)
  have hes : ∀ k (c : Fin M), e k (some c) ≠ sphereIdx (hα k) := fun k c h1 => by
    rw [← he k] at h1; exact Option.some_ne_none c ((e k).injective h1)
  have hne : ∀ k i, i ≠ sphereIdx (hα k) → ¬ Position.Empty δ .block (comp (hα k) (ht k) i).cls := fun k i hi => h.notMem_empty (b := ((.block, _) : Position × BClass H)) ⟨_, ((hs k).2.2 i hi).1⟩
  let γ : Fin M → ℕ → Building H 3 (δ.δ 0).δ := fun c k => comp (hα k) (ht k) (e k (some c))
  -- the keys of the parts are constant
  have h1 : ∀ c, ∃ a : BClass H, ∀ᶠ k in (𝒰 : Filter ℕ), (γ c k).cls = a := fun c =>
    exists_eventually_eq 𝒰 (finite_cls_comp hc b) (f := fun k => (γ c k).cls) fun k => ⟨α k, hα k, ht k, e k (some c), hb k, hes k c, (hs k).2.1, hne k, rfl⟩
  choose B hB using h1
  have hkey : ∀ c, ¬ Position.Empty δ .block (B c) ∧ DataKeys.Lt δ ((.block, B c) : Position × BClass H) (.block, b) := fun c => by
    obtain ⟨k, hk⟩ := (hB c).exists
    have : Nontrivial (Fin M) := Fin.nontrivial_iff_two_le.2 hM2
    obtain ⟨c', hc'⟩ := exists_ne c
    rw [← hk, ← hb k]
    exact ⟨hne k _ (hes k c), comp_key_lt hc (hα k) (ht k) (hne k) (hes k c) (hes k c') fun h1 => hc' (Option.some_injective _ ((e k).injective h1)).symm⟩
  have hgood : ∀ c, IsGood R stdRho 𝒟 ((.block, B c) : Position × BClass H) := fun c => h.2 _ (hkey c).1 (hkey c).2
  have hsol : ∀ c, ∀ᶠ k in (𝒰 : Filter ℕ), (buildingClass δ (γ c k), t k) ∈ (𝒟 (.block, B c)).sols := fun c => (hB c).mono fun k hk => by
    rw [← hk]; exact (hs k).2.2 _ (hes k c)
  -- the limits of the parts
  choose y s' hy hyl htl using fun c => exists_limit_sols (hgood c).compact (hsol c)
  let c₀ : Fin M := ⟨0, by omega⟩
  let s := s' c₀
  have hs' : ∀ c, s' c = s := fun c => tendsto_nhds_unique (htl c) (htl c₀)
  replace hy : ∀ c, (buildingClass δ (y c), s) ∈ (𝒟 (.block, B c)).sols := fun c => hs' c ▸ hy c
  have hycls : ∀ c, (y c).cls = B c := fun c => (mem_of_mem_sols (hgood c) (hy c)).2
  -- the limits of the pieces
  have hv : ∀ (c : Fin M) (j : ∀ k, (α k).dom.PieceIdx), (∀ k, j k = e k (some c) ∨ j k = sphereIdx (hα k)) → ∃ v : Building H 3 (δ.δ 0).δ, v.CylHolomorphic ∧ Tendsto (fun k => bldClass ((α k).piece (E k (j k)))) 𝒰 (𝓝 (bldClass v)) := fun c j hj => by
    choose hq f using fun k => exists_iso_piece_comp (hα k) (ht k) (hj k) (hE' k (j k))
    obtain ⟨P, hP⟩ := exists_tendsto_part hn hE hU hc (h.of_lt (hkey c).2) (hgood c) (hsol c) (hy c) (hyl c) hq
    exact ⟨P.y, P.cylHolomorphic (cylHolomorphic_of_mem_sols (hgood c) (hy c)), hP.congr fun k => buildingClass_eq.2 (f k)⟩
  have hv' : ∀ o : Option (Fin M), ∃ v : Building H 3 (δ.δ 0).δ, v.CylHolomorphic ∧ Tendsto (fun k => bldClass ((α k).piece (((e k).trans (E k)) o))) 𝒰 (𝓝 (bldClass v)) := by
    rintro (_ | c)
    · exact hv c₀ (fun k => e k none) fun k => .inr (he k)
    · exact hv c (fun k => e k (some c)) fun k => .inl rfl
  choose v hvc hvl using hv'
  obtain ⟨p, p1, p2, p3, -, -⟩ := piecesInterleaveOne δ 𝒰 h𝒰 b α (fun k x hx => absurd hx ((hα k).not_isTrivialCyl le_rfl (δ.δ 0).pos (ht k) x)) hb ht (Option (Fin M)) (fun k => (e k).trans (E k)) v hvc hvl
  have hm : p.IsMarked := mem_markedSet.1 ((isClopen_markedSet (δ := δ)).1.mem_of_tendsto p1 (.of_forall fun k => mem_markedSet.2 (hα k)))
  -- the limits of the parts are parts of the limit
  obtain ⟨P, P1, P2, P3⟩ := exists_partData_of_tendsto h𝒰 p2 p1 (K := Fin M) (S := fun k c => withSphere (hα k) (e k (some c))) (m := fun _ _ => 0) (fun k c => isPart_withSphere (hα k) (ht k) _)
    (fun k c => (mark_subset_sphereIdx (hα k)).trans subset_union_right) (fun k x => by
      obtain ⟨o, ho⟩ := (e k).surjective ((α k).dom.pieceOf x)
      rcases o with _ | c
      · exact ⟨c₀, .inr (ho.symm.trans (he k))⟩
      · exact ⟨c, .inl ho.symm⟩) hyl
  have hPs : ∀ c, (buildingClass δ (P c).y, s) ∈ (𝒟 (.block, (P c).y.cls)).sols ∧ IsGood R stdRho 𝒟 ((.block, (P c).y.cls) : Position × BClass H) ∧ HasBlockSols 𝒟 (P c).y.block.cls := fun c => by
    obtain ⟨f⟩ := P2 c
    have a1 : (P c).y.cls = B c := (cls_eq_of_iso f).trans (hycls c)
    have a2 : (buildingClass δ (P c).y, s) ∈ (𝒟 (.block, (P c).y.cls)).sols := by rw [a1, ← buildingClass_eq.2 ⟨f⟩]; exact hy c
    have a3 : IsGood R stdRho 𝒟 ((.block, (P c).y.cls) : Position × BClass H) := a1.symm ▸ hgood c
    have a4 : DataKeys.Lt δ ((.block, (P c).y.cls) : Position × BClass H) (.block, b) := a1.symm ▸ (hkey c).2
    obtain ⟨a5, a6⟩ := block_key_of_mem_sols hc (h.of_lt a4) a3 a2
    have a7 : DataKeys.Lt δ ((.block, (P c).y.block.cls) : Position × BClass H) (.block, b) := by
      rcases a6 with a6 | a6
      · rw [a6]; exact a4
      · exact a6.trans a4
    exact ⟨a2, a3, hS _ a5 a7⟩
  have key := fun c => isBlockSol_of_partData hm (P c) (P1 c) (hPs c).1 (hPs c).2.1 (hPs c).2.2
  refine ⟨p, s, p1.prodMk_nhds (htl c₀), mem_blockSols_or_prodSols hc h hS hm p2 p3 ⟨(key c₀).1, (key c₀).2.1, fun i hi => ?_⟩ fun d hd => ?_⟩
  · obtain ⟨x, rfl⟩ := p.block.exists_pieceOf i
    obtain ⟨c, hc'⟩ := P3 (Building.partIncl (p.isPart_floorPart p.sphereFloor_le) x)
    exact (key c).2.2.2 x hc' hi
  · obtain ⟨c, hc'⟩ := P3 (Building.pieceBase d)
    refine (key c).2.2.1 d hd fun x hx => ?_
    exact NodedSurface.mem_of_pieceOf_eq (X := p.data.inner) (P c).range.clopen (fun a b hab ha => (P c).range.node a b (floor_inner hab) ha) (Eq.symm hx) hc'

/-- **The limit of spheres**: the case of no component besides the marked sphere. -/
theorem exists_limit_of_sphere {𝒰 : Ultrafilter ℕ} (hc : ModuliCompact δ) (hM : Multiset.card b.1.1 = 1)
    {α : ℕ → Building H 3 (δ.δ 0).δ} {t : ℕ → ℝ} (hα : ∀ k, (α k).IsMarked) (ht : ∀ k, (α k).data.top = 0) (hb : ∀ k, (α k).cls = b) (hs : ∀ k, IsBlockSol 𝒟 (hα k) (ht k) (t k)) :
    ∃ p s, Tendsto (fun k => (bldClass (α k), t k)) 𝒰 (𝓝 (bldClass p, s)) ∧ (buildingClass δ p, s) ∈ blockSols 𝒟 b := by
  have hone : ∀ {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked), β.cls = b → ∀ i, i = sphereIdx h := fun {β} h hβ i => by
    have h1 : Nat.card β.dom.PieceIdx = 1 := by rw [← card_type_eq, ← hM, ← hβ]; rfl
    have := (Nat.card_eq_one_iff_unique.1 h1).1
    exact Subsingleton.elim _ _
  have hhol : ∀ k, (α k).IsHolomorphic := fun k => cr_eq_zero_iff.1 (Forms.ext_eval fun y v => by
    obtain ⟨x, hx, -⟩ := (hα k).exists_sphere le_rfl (δ.δ 0).pos
    exact ((hs k).2.1 x hx y (connSet_sphereIdx (hα k) hx ▸ hone (hα k) (hb k) _) v).trans rfl)
  have hinv : ∀ {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked), β.data.top = 0 → β.cls = b → β.inv = sphereInv := fun {β} h ht hβ => by
    classical
    have h1 := bInv_eq_sum h ht ∅ fun i => ⟨fun h1 => absurd h1 (Finset.notMem_empty i), fun h1 => absurd (hone h hβ i) h1⟩
    rw [h.inv_eq, h1, Finset.sum_empty, zero_add]
  have hin : ∀ k, bldClass (α k) ∈ {z : BldSpace δ | ∃ a : (buildings δ).Obj, (buildingsData δ).gct.toGroupoidStr.π a = z ∧ a.1.IsHolomorphic ∧ a.1.type = (α 0).type ∧ a.1.totalArea ≤ (α 0).totalArea} := fun k =>
    ⟨(α k, none), rfl, hhol k, congrArg Prod.fst ((hb k).trans (hb 0).symm), by rw [totalArea_eq, totalArea_eq, Building.inv_eq_of_cls ((hb k).trans (hb 0).symm)]⟩
  obtain ⟨z, ⟨⟨p, m⟩, hz, hp, -, -⟩, hzl⟩ := (hc (α 0).type (α 0).totalArea).ultrafilter_le_nhds (𝒰.map fun k => bldClass (α k)) (le_principal_iff.2 (eventually_map.2 (.of_forall hin)))
  obtain ⟨s, hsI, hsl⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map t) (le_principal_iff.2 (eventually_map.2 (.of_forall fun k => (hs k).1)))
  have hpz : bldClass p = z := ((buildingClass_eq_iff m).2 ⟨Iso.refl _⟩).trans hz
  subst hpz
  have hlim : Tendsto (fun k => bldClass (α k)) 𝒰 (𝓝 (bldClass p)) := hzl
  obtain ⟨k, hk⟩ := (eventually_cls hlim).exists
  have hpb : p.cls = b := hk.symm.trans (hb k)
  have hpi : p.inv = sphereInv := (Building.inv_eq_of_cls hk).symm.trans (hinv (hα k) (ht k) (hb k))
  have hpm : p.IsMarked := isMarked_of_inv hpi le_rfl (δ.δ 0).pos
  obtain ⟨-, -, -, -, -, -, htop⟩ := exists_sphere_of_inv hpi le_rfl (δ.δ 0).pos
  exact ⟨p, s, hlim.prodMk_nhds hsl, p, hpm, htop, rfl, hpb, hsI, by rw [cr_eq_zero_iff.2 hp]; exact sphereZero_zero, fun i hi => absurd (hone hpm hpb i) hi⟩

/-- **The limits of the buildings all of whose parts `b_i ⊔ c` are solutions**: they are of the same kind, or they are products of solutions with several floors. The class `b` does not have exactly two components; for two components, `c` and one more, the only part `b₁ ⊔ c` is the building. -/
theorem exists_limit_of_parts {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hn : 2 ≤ n) (hE : CollarExists (Position × BClass H) R) (hU : CollarUnique (Position × BClass H) R) (hc : ModuliCompact δ)
    (h : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hS : ∀ b', ¬ Position.Empty δ .block b' → DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b) → HasBlockSols 𝒟 b') (hb : Multiset.card b.1.1 ≠ 2)
    {α : ℕ → Building H 3 (δ.δ 0).δ} {t : ℕ → ℝ} (hα : ∀ k, (buildingClass δ (α k), t k) ∈ blockSols 𝒟 b) :
    ∃ p s, Tendsto (fun k => (bldClass (α k), t k)) 𝒰 (𝓝 (bldClass p, s)) ∧ (buildingClass δ p, s) ∈ blockSols 𝒟 b ∪ prodSols 𝒟 ((.block, b) : Position × BClass H) := by
  choose β h1 h2 h3 h4 h5 using hα
  have h6 : (fun k => (bldClass (α k), t k)) = fun k => (bldClass (β k), t k) := funext fun k => Prod.ext (h3 k).symm rfl
  rw [h6]
  have h7 : Multiset.card b.1.1 = Nat.card (β 0).dom.PieceIdx := by rw [← card_type_eq, ← h4 0]; rfl
  have h8 : 0 < Nat.card (β 0).dom.PieceIdx := by
    have : Nonempty (β 0).dom.PieceIdx := ⟨sphereIdx (h1 0)⟩
    exact Nat.card_pos
  rcases Nat.lt_or_ge (Multiset.card b.1.1) 2 with h9 | h9
  · obtain ⟨p, s, h10, h11⟩ := exists_limit_of_sphere (𝒰 := 𝒰) hc (by omega) h1 h2 h4 h5
    exact ⟨p, s, h10, .inl h11⟩
  · exact exists_limit_of_comps h𝒰 hn hE hU hc h hS (M := Multiset.card b.1.1 - 1) (by omega) (by omega) h1 h2 h4 h5

/-- **The buildings all of whose parts `b_i ⊔ c` are solutions, together with the products of solutions, are a compact set.** -/
theorem isCompact_blockSols (hn : 2 ≤ n) (hE : CollarExists (Position × BClass H) R) (hU : CollarUnique (Position × BClass H) R) (hP : ProductsCompact (Position × BClass H) R) (hc : ModuliCompact δ)
    (h : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hS : ∀ b', ¬ Position.Empty δ .block b' → DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b) → HasBlockSols 𝒟 b') (hb : Multiset.card b.1.1 ≠ 2) :
    IsCompact (blockSols 𝒟 b ∪ prodSols 𝒟 ((.block, b) : Position × BClass H)) := by
  have : TopologicalSpace.MetrizableSpace (BldSpace δ) := (buildingsData δ).metrizable
  let _ := TopologicalSpace.metrizableSpaceMetric (BldSpace δ)
  refine IsSeqCompact.isCompact fun q hq => ?_
  by_cases h1 : ∃ᶠ i in atTop, q i ∈ prodSols 𝒟 ((.block, b) : Position × BClass H)
  · obtain ⟨φ, hφ, h2⟩ := Filter.extraction_of_frequently_atTop h1
    obtain ⟨z, hz, ψ, hψ, hl⟩ := (hP hc 𝒟 _ h).isSeqCompact h2
    exact ⟨z, .inr hz, φ ∘ ψ, hφ.comp hψ, hl⟩
  · obtain ⟨φ, hφ, h2⟩ := Filter.extraction_of_eventually_atTop ((Filter.not_frequently.1 h1).mono fun i hi => (hq i).resolve_right hi)
    have h3 : ∀ i, ∃ (α : Building H 3 (δ.δ 0).δ) (t : ℝ), q (φ i) = (bldClass α, t) := fun i => by
      obtain ⟨α, hα⟩ := exists_buildingClass (q (φ i)).1
      exact ⟨α, (q (φ i)).2, Prod.ext hα.symm rfl⟩
    choose α t hqi using h3
    obtain ⟨p, s, h4, h5⟩ := exists_limit_of_parts (𝒰 := hyperfilter ℕ) Nat.hyperfilter_le_atTop hn hE hU hc h hS hb (α := α) (t := t) fun k => hqi k ▸ h2 k
    have hql : Tendsto (fun i => q (φ i)) (hyperfilter ℕ) (𝓝 (bldClass p, s)) := h4.congr fun i => (hqi i).symm
    obtain ⟨ψ, hψ, hψl⟩ := (hql.mapClusterPt.mono Nat.hyperfilter_le_atTop).tendsto_subseq
    exact ⟨_, h5, φ ∘ ψ, hφ.comp hψ, hψl⟩

end SFT

import SFT.Invariance.PartStepBlock
import SFT.Invariance.PartsProduct
import SFT.Invariance.VisibleT
import SFT.Invariance.OverTest
import SFT.Invariance.BlockSolNear
import SFT.Perturbation.ProductFormulaMain

/-!
# The product formula near a product of solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 16 and 18.

Let `p` be a product of solutions for the key `(block, b)`, and `Λ` a functor given by the collar formula near `p`. The data of the earlier keys satisfy the conditions of the recursion.

* `eventually_isBlockProductFor`: the product formula for the members of a chart at `p`.
* **`exists_isBlockProductFor`**: near `p` the value of `Λ` at a building with one floor is the product of the values at the parts `b_i ⊔ c`, if these parts lie in the sets `U` of their keys.
* **`exists_nhds_isBlockSol_of_collar`**: the solutions with one floor near `p` have parts `b_i ⊔ c` which are solutions.

The class `b` does not have exactly two components: then the only part `b₁ ⊔ c` is the building, and its key is not earlier.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface BuildingDisks SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

attribute [local instance] markedDataKeys

/-- The connected parts are finitely many. -/
local instance pieceIdxFintypeProd (X : NodedSurface) : Fintype X.PieceIdx := Fintype.ofFinite _

/-- Finitely many tests are implied by one. -/
theorem Perturbation.exists_pieceTest_union {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
    {ι : Type} [Finite ι] (𝒩 : ι → PieceTest Φ Φb) : ∃ 𝒩' : PieceTest Φ Φb, ∀ {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α}
      {x : X.Sp 0} {hx : x ∈ X.O} {Ψ₀ : Building.Iso α (X.glued x hx)} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))}, D.IsNearId Φ Φb 𝒩' Ψ₀ Ψ → ∀ i, D.IsNearId Φ Φb (𝒩 i) Ψ₀ Ψ := by
  classical
  let _ := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ 𝒩' : PieceTest Φ Φb, ∀ {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α}
      {x : X.Sp 0} {hx : x ∈ X.O} {Ψ₀ : Building.Iso α (X.glued x hx)} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))}, D.IsNearId Φ Φb 𝒩' Ψ₀ Ψ → ∀ i ∈ s, D.IsNearId Φ Φb (𝒩 i) Ψ₀ Ψ := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨NearTest.empty _ _ _ _, fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a s _ ih =>
      obtain ⟨𝒩', h⟩ := ih
      refine ⟨(𝒩 a).union 𝒩', fun h1 i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h1.left
      · exact h h1.right i hi
  obtain ⟨𝒩', h⟩ := key Finset.univ
  exact ⟨𝒩', fun h1 i => h h1 i (Finset.mem_univ i)⟩

section Main

variable {𝒟 : Position × BClass H → ClassData δ} {R : CRRep δ} {t : ℝ} (hn : 2 ≤ n) (hc : ModuliCompact δ) {b : BClass H} (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2)
  {p : Building H 3 (δ.δ 0).δ} (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H))

/-- If a building with one floor has the class of `p`, which has more floors, then it has a component besides the marked sphere. -/
theorem exists_comp_ne {α p : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (hcl : α.cls = p.cls) (hp : 1 ≤ p.data.top) : ∃ i, i ≠ sphereIdx h := by
  by_contra h1
  push Not at h1
  have hW : withSphere h (sphereIdx h) = univ := eq_univ_of_forall fun x => Or.inl (h1 (α.dom.pieceOf x))
  obtain ⟨f, -⟩ := exists_iso_part (isPart_withSphere h ht (sphereIdx h)) hW
  have h2 : (comp h ht (sphereIdx h)).inv = sphereInv := by
    refine (BuildingData.inv_restrict (isPart_withSphere h ht (sphereIdx h)) le_rfl (δ.δ 0).pos).trans ?_
    rw [show withSphere h (sphereIdx h) = α.connSet (sphereIdx h) from union_self _]; exact slab_sphereIdx h ht
  have h3 : p.inv = sphereInv := by rw [← h2, ← Building.inv_cls, ← hcl, cls_eq_of_iso f, Building.inv_cls]
  obtain ⟨-, -, -, -, -, -, h4⟩ := exists_sphere_of_inv h3 le_rfl (δ.δ 0).pos
  omega

include hc h𝒟 hinv hb hp

set_option maxHeartbeats 1600000 in
/-- **The product formula for the members of a chart at `p`.** -/
theorem eventually_isBlockProductFor {Λ : FormSpace δ → ℚ≥0} (hΛ : IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ) :
    ∃ (X : ChartData δ) (_ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull ∧ ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (h : (X.glued x hx).IsMarked) (ht : (X.glued x hx).data.top = 0), PartsMem 𝒟 h ht → IsBlockProductFor 𝒟 Λ h ht := by
  classical
  let _ := p.blockPartition
  obtain ⟨k1, k2, k3, k4⟩ := mem_prodSols.1 hp
  have k2 : 1 ≤ p.data.top := k2 (Or.inl rfl)
  have hm : p.IsMarked := k1.1 rfl
  obtain ⟨X, hX, hA, ⟨Φ⟩⟩ := exists_goodCenter R p
  let U : ∀ b', CompCharts (p.piece b') := fun b' => (nonempty_compCharts (Building.isPlain_piece b')).some
  -- the data at `p`
  let κp : p.floorPieces → Position × BClass H := fun k => (markedDataKeys δ).key ((.block, b) : Position × BClass H) p k
  have hgp : ∀ k, IsGood R stdRho 𝒟 (κp k) := fun k => (h𝒟.isGood_piece hc hp k).2.2
  have hfr : ∀ k, (markedDataKeys δ).free (κp k) := fun k => (markedDataKeys δ).free_key _ p k1 k
  choose Vp hVp hVp' using fun k => (hgp k).disc (hfr k)
  have hVp2 : ∀ k, p.piece k ∈ Vp k := fun k => hVp' k _ ⟨_, k4 k, rfl⟩
  have hVp3 : ∀ k, (U k).X.glued (U k).X.center (U k).X.center_mem ∈ Vp k := fun k => (hVp k).invariant _ _ ⟨(U k).Φ⟩ (hVp2 k)
  have hS : ∀ k, HasStraightCollar (U k).X (𝒟 (κp k)).d (𝒟 (κp k)).Λ := fun k =>
    ((hgp k).blind (hfr k)).exists_oneFloor (U k).full (by rw [← buildingClass_eq.2 ⟨(U k).Φ⟩]; exact (k4 k).1) ((Building.isPlain_piece k).iso (U k).Φ) (hVp k) (hVp3 k) (hasStraightMembers _ _)
  have hE : NearExact Φ (fun k => (U k).Φ) fun k => (𝒟 (κp k)).d := nearExact_of_nearDecompositionId hA hX (fun k => (U k).full) Φ (fun k => (U k).Φ) hVp hVp2 (nearDecompositionCont p hVp hVp2).toId
  -- the parts of `p`
  obtain ⟨𝒞₀, -⟩ := exists_partCover (Φ := Φ) p.cls k3 (fun _ _ _ => univ) (fun _ _ _ => univ_mem) fun _ _ _ => NearTest.empty _ _ _ _
  have : Finite 𝒞₀.ι := 𝒞₀.fin
  let Good : 𝒞₀.ι → Prop := fun i => p.data.sphereMark ⊆ (𝒞₀.P i).W ∧ (𝒞₀.P i).y.IsMarked ∧ DataKeys.Lt δ ((.block, (𝒞₀.P i).y.cls) : Position × BClass H) (.block, b)
  let _ : ∀ i, (𝒞₀.P i).y.Partition := fun i => (𝒞₀.P i).y.blockPartition
  choose f hf d' Λ' c c1 c2 c3 c4 c5 using fun i : {i // Good i} => exists_blockStep hc h𝒟 hinv hp (𝒞₀.P i.1) i.2.1 i.2.2.1 i.2.2.2 (𝒞₀.full i.1) Φ (𝒞₀.Φc i.1) U
  have hfin : Finite {i // Good i} := inferInstance
  obtain ⟨Θ, -⟩ := X.exists_isoCenter
  have hXp : buildingClass δ p = buildingClass δ (bld X.hB) := buildingClass_eq.2 ⟨Φ.trans Θ.symm⟩
  -- the block of `p`
  have e0 : κp none = (.block, (p.piece (none : p.blockPartition.idx)).cls) := key_none' p _
  have m0 : (p.piece (none : p.blockPartition.idx)).IsMarked := ((markedDataKeys δ).mem_key _ p k1 none).1 (congrArg Prod.fst e0)
  have e1 : DataKeys.Lt δ (κp none) (.block, b) := (h𝒟.isGood_piece hc hp none).2.1
  have e2 : (buildingClass δ (p.piece (none : p.blockPartition.idx)), t) ∈ (𝒟 (κp none)).sols := k4 none
  rw [e0] at e1 e2
  obtain ⟨N₀, b1, b2, b3⟩ := exists_nhds_isBlockNear_of_sols hc h𝒟 hinv m0 (Building.isPlain_piece _).top e1 e2
  have b4 := (U none).eventually_mem b1 b2
  obtain ⟨Uc, uc1, uc2⟩ := exists_nhds_pull (f := fun i => f i (c i)) (c := fun b' => (U b').X.center) c4
  -- one scale
  obtain ⟨σ, ⟨s1, s2⟩, ⟨s3, s4⟩, s5, s6⟩ := (((exists_visibleT hA (fun k => (U k).full) Φ (fun k => (U k).Φ) hVp hVp2 hS hE).and (exists_overTest (ρ := stdRho) Φ (fun k => (U k).Φ) fun k => (U k).full)).and
    (((eventually_valueAt (Φ := Φ) (Φb := fun k => (U k).Φ) hVp hVp2 (uniqueNearId p _) hΛ hX fun k => (U k).full).and (eventually_all.2 c5)).and
      ((eventually_all.2 fun k => eventually_isRatio (U k).X (hVp k) (hVp3 k)).and (eventually_ge_atTop (0 : ℝ))))).exists
  obtain ⟨Uo, uo1, uo2, 𝒩o, ho⟩ := s2
  obtain ⟨Uv, uv1, 𝒩v, hv⟩ := s3
  choose Us us1 𝒩s hs using s4
  obtain ⟨𝒩a, hNa⟩ := exists_pieceTest_union 𝒩s
  -- the depth `L`
  obtain ⟨L, ⟨ℓ, t1⟩, t2, t3, hL⟩ := ((s1 (fun k => (Uo k ∩ Uv k) ∩ ((⋂ i, Us i k) ∩ (Uc k ∩ ({q | ∀ z (hz : z ∈ (U k).X.B.neg ∪ (U k).X.B.pos), IsRatio (U k).X ((𝒟 (κp k)).d) σ hz q} ∩ {q | ∀ h : k = none, ∀ hq : (h ▸ q : (U none).X.Sp 0) ∈ (U none).X.O, buildingClass δ ((U none).X.glued (h ▸ q) hq) ∈ N₀}))))
    (fun k => inter_mem (inter_mem (uo1 k) (uv1 k)) (inter_mem (iInter_mem.2 fun i => us1 i k) (inter_mem (uc1 k) (inter_mem (s5 k) (by
      by_cases h : k = none
      · subst h
        filter_upwards [b4] with q hq _ using hq
      · exact Filter.mem_of_superset univ_mem fun q _ h' => absurd h' h))))) ((𝒩o.union 𝒩v).union 𝒩a)).and (hv.and ((eventually_all.2 hs).and (eventually_gt_atTop (0 : ℝ))))).exists
  choose U₁ w1 𝒩₁ ℓ₁ w2 using fun i => t3 i ℓ
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : ℝ, ∀ i, ℓ₁ i ≤ ℓ' := (finite_range ℓ₁).bddAbove.imp fun _ h i => h (mem_range_self i)
  -- the cover
  have hclP : ∀ i, ∀ᶠ r in 𝓝 (𝒞₀.Xc i).center, ∀ hr : r ∈ (𝒞₀.Xc i).O, ((𝒞₀.Xc i).glued r hr).cls = (𝒞₀.P i).y.cls := fun i => by
    obtain ⟨Θ', -⟩ := (𝒞₀.Xc i).exists_isoCenter
    filter_upwards [(𝒞₀.full i).eventually_class_mem (isClopen_classSet (𝒞₀.P i).y.cls).isOpen (mem_classSet_iff.2 (cls_eq_of_iso ((𝒞₀.Φc i).trans Θ'.symm)))] with r h hr using mem_classSet_iff.1 (h hr)
  let 𝒞 : PartCover Φ p.cls := { 𝒞₀ with
    U := fun i => {r | ∀ hr : r ∈ (𝒞₀.Xc i).O, ((𝒞₀.Xc i).glued r hr).cls = (𝒞₀.P i).y.cls} ∩ {r | ∀ h : Good i, r ∈ U₁ ⟨i, h⟩}
    mem_U := fun i => inter_mem (hclP i) (by
      by_cases h : Good i
      · filter_upwards [w1 ⟨i, h⟩] with r hr _ using hr
      · exact Filter.mem_of_superset univ_mem fun q _ h' => absurd h' h)
    𝒩 := fun i => if h : Good i then 𝒩₁ ⟨i, h⟩ else NearTest.empty _ _ _ _ }
  refine ⟨X, Φ, hX, ?_⟩
  filter_upwards [t1, t2, ho, hA, partsVisiblyNear_range k3 𝒞 ℓ', eventually_all.2 fun i => w2 i ℓ' (hℓ' i), hX.eventually_class_mem (isClopen_classSet b).isOpen (hXp ▸ mem_classSet_iff.2 k1.2)] with x x1 x2 x3 x4 x5 x6 x7 hx h ht hmem
  have hαb : (X.glued x hx).cls = b := mem_classSet_iff.1 (x7 hx)
  obtain ⟨q, hq, hqU, D, hD, hN, hdeep⟩ := x1 hx
  have b5 : D.IsExact (fun b' => pullDiscs (Building.Iso.refl ((U b').X.glued (q b') (hq b'))) (normDiscs (U b').X ((𝒟 (κp b')).d) σ (q b') (hq b'))) := hD.mono fun b' x _ h hh => ⟨h, hh, Eventually.of_forall fun _ => rfl⟩
  have hr : D.HasRatio (fun b' => Building.Iso.refl ((U b').X.glued (q b') (hq b'))) σ := fun e _ hw => Decomposition.exists_ratio_end b5 (fun b' => (hqU b').2.2.2.1) e hw
  have hβ : ∀ b', ((U b').X.glued (q b') (hq b')).IsPlain := fun b' => uo2 b' _ (hqU b').1.1 _
  have hα : (X.glued x hx).IsPlain := ⟨ht, fun y => h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht y⟩
  obtain ⟨hm0, ht0, hB0⟩ := b3 _ ((hqU none).2.2.2.2 rfl (hq none))
  have hne : ∃ i, i ≠ sphereIdx h := exists_comp_ne h ht (hαb.trans k1.2.symm) k2
  -- the keys of the parts of `Ψ(x)`
  have hE' : ∀ i, i ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht i).cls := fun i hi => h𝒟.notMem_empty (b := ((.block, _) : Position × BClass H)) ⟨_, hmem i hi⟩
  have hlt : ∀ i, i ≠ sphereIdx h → DataKeys.Lt δ ((.block, (comp h ht i).cls) : Position × BClass H) (.block, b) := fun i hi => by
    obtain ⟨j, hj, hij⟩ : ∃ j, j ≠ sphereIdx h ∧ i ≠ j := by
      by_contra h2
      push Not at h2
      refine hb ?_
      have h3 : Multiset.card (X.glued x hx).cls.1.1 = Nat.card (X.glued x hx).dom.PieceIdx := by rw [← card_type_eq]; rfl
      rw [← hαb, h3, Nat.card_eq_two_iff]
      exact ⟨i, sphereIdx h, hi, eq_univ_of_forall fun j => (Classical.em (j = sphereIdx h)).symm.imp (fun h4 => (h2 j h4).symm) id⟩
    have h4 := comp_key_lt hc h ht hE' hi hj hij
    rwa [hαb] at h4
  -- the collar formula at the parts
  have key : ∀ i : {i // i ≠ sphereIdx h}, ∃ (j : {j // Good j}) (P' : D.PartOf (withSphere h i.1) (f j) fun k => {ζ | ζ.1 ∈ (hf j).T U k}) (hd : P'.Discs (d' j)), ∀ e : (X.glued x hx).Forms, (P'.restr hβ isStraightening_stdRho hα hd hD hL).IsCollarValue (Λ' j) (resPart P'.hS e) (compVal 𝒟 h ht e i.1) := fun ⟨i, hi⟩ => by
    obtain ⟨j, a1, a2, -, ⟨r, hr', e, a3, a4, a5⟩, a6⟩ := x5 hx _ 0 (isPart_withSphere h ht i)
    have a1 := a1 ((mark_subset_sphereIdx h).trans subset_union_right)
    have a7 : (𝒞₀.P j).y.IsMarked := isMarked_y_of_range hm hx (x4 hx) h ht (𝒞.P j) a1 a2
    have a8 : (comp h ht i).cls = (𝒞₀.P j).y.cls := by
      refine Prod.ext ?_ (congrArg Prod.fst a6)
      exact (Building.type_eq_of_agrees (α := (𝒞₀.Xc j).glued r hr') (γ := comp h ht i) a4).trans (congrArg Prod.fst (a3.1 hr'))
    have hj : Good j := ⟨a1, a7, a8 ▸ hlt i hi⟩
    have a5 : ∀ l, ∀ z ∈ (𝒩₁ ⟨j, hj⟩).C () l, ∃ s ∈ (𝒩₁ ⟨j, hj⟩).V () l, (X.glued x hx).dom.incl (isPart_withSphere h ht i).clopen (e.φ ((𝒞₀.Xc j).pr r z)) = X.pr x s := by
      have h5 : (𝒞.partChart j).𝒩 = 𝒩₁ ⟨j, hj⟩ := dif_pos hj
      rw [← h5]; exact a5
    have hU : buildingClass δ (Building.part (isPart_withSphere h ht i)) ∈ (𝒟 (.block, (𝒞₀.P j).y.cls)).U := a8 ▸ hmem i hi
    obtain ⟨P', hd, h6⟩ := x6 ⟨j, hj⟩ hx _ (isPart_withSphere h ht i) r hr' e (a3.2 hj) ⟨a2, a4, a5⟩ hU hα q hq hβ D hD hL (fun b' => mem_iInter.1 (hqU b').2.1 _) (hNa hN.right _) hdeep
      (x3 hx L hL q hq _ D _ (fun b' => (hqU b').1.1) hr hD hN.left.left _ _ (isPart_withSphere h ht i).clopen (fun y y' hyy => by
        have h7 : (X.glued x hx).dom.pieceOf y = (X.glued x hx).dom.pieceOf y' := (X.glued x hx).dom.pieceOf_eq hyy
        change (_ ∨ _) ↔ (_ ∨ _)
        exact or_congr ⟨fun g => h7.symm.trans g, fun g => h7.trans g⟩ ⟨fun g => h7.symm.trans g, fun g => h7.trans g⟩) (𝒞₀.P j).range.clopen a2)
    refine ⟨⟨j, hj⟩, P', hd, fun e' => ?_⟩
    have h8 := h6 (resPart P'.hS e')
    have h9 : compVal 𝒟 h ht e' i = (𝒟 (.block, (𝒞₀.P j).y.cls)).Λ (formClass (Building.part P'.hS) (resPart P'.hS e')) := congrArg (fun a => (𝒟 ((.block, a) : Position × BClass H)).Λ _) a8
    rw [h9]; exact h8
  choose j P' hd hval using key
  intro e
  have hΛe := x2 hx _ (Building.Iso.refl _) q hq _ (fun _ => Building.Iso.refl _) D (fun b' => (hqU b').1.2) b5 hN.left.right e
  refine (D.existsUnique_collarValue _ e).unique hΛe ?_
  exact D.isCollarValue_parts (𝒟 := 𝒟) hD hL isStraightening_stdRho hβ hα h ht (a := none) hm0 ht0 hne P' hd (c := fun i => c (j i)) (fun i => c1 (j i))
    (fun i k hk => (hf (j i)).T_eq_univ U (c2 (j i) k hk) (hq _)) (fun i k hk => c3 (j i) k hk) (by
      rw [show (𝒟 (κp none)).Λ = _ from congrArg (fun a => (𝒟 a).Λ) e0]; exact hB0.value)
    (fun i h' => uc2 q (fun b' => (hqU b').2.2.1) (j i) (hq _) _ h') fun i => hval i e

/-- **The product formula near a product of solutions.** Let `Λ` be given by the collar formula near `p`. For the buildings `α` with one floor and a marked sphere near `p` whose parts `b_i ⊔ c` belong to the sets `U` of their keys, `Λ(α, e)` is the product of the values at the parts if `e` vanishes on the marked sphere, and `0` otherwise. -/
theorem exists_isBlockProductFor {Λ : FormSpace δ → ℚ≥0} (hΛ : IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ p ∈ N ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ N → PartsMem 𝒟 h ht → IsBlockProductFor 𝒟 Λ h ht := by
  obtain ⟨X, Φ, hX, h1⟩ := eventually_isBlockProductFor hc h𝒟 hinv hb hp hΛ
  obtain ⟨r, r1, r2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨V, v1, v2, v3⟩ := ChartData.exists_nhds_ball hX r1
  refine ⟨V, v1, ?_, fun α h ht hα hU e => ?_⟩
  · rw [show buildingClass δ p = buildingClass δ (X.glued X.center X.center_mem) from buildingClass_eq.2 ⟨Φ⟩]; exact v2
  obtain ⟨x, hx, h4, ⟨g⟩⟩ := v3 α hα
  have h' : (X.glued x hx).IsMarked := h.iso g le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have ht' : (X.glued x hx).data.top = 0 := g.top.trans ht
  obtain ⟨κ, k1, k2⟩ := exists_iso_comps h ht h' ht' g
  have hU' : PartsMem 𝒟 h' ht' := fun i hi => by
    obtain ⟨i, rfl⟩ := κ.surjective i
    obtain ⟨f, -⟩ := k2 i
    rw [cls_eq_of_iso f, ← buildingClass_eq.2 ⟨f⟩]
    exact hU i fun h5 => hi (h5 ▸ k1)
  have h5 : _ = blockValue 𝒟 h' ht' (g.actCLE e) := r2 x h4 hx h' ht' hU' (g.actCLE e)
  rw [formClass_iso, blockValue_iso h ht h' ht' g e] at h5
  exact h5

include hn in
/-- **The solutions of the collar formula near `p` have parts which are solutions**, for all parameters `s ∈ [0, 1]` at once: `exists_nhds_isBlockSol` with the product formula proved. -/
theorem exists_nhds_isBlockSol_of_collar {Λ : FormSpace δ → ℚ≥0} (hΛ : IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ p ∈ N ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ N → ∀ s ∈ Icc (0 : ℝ) 1, (∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e) → IsBlockSol 𝒟 h ht s :=
  exists_nhds_isBlockSol hn hc h𝒟 hinv hb hp hΛ (exists_isBlockProductFor hc h𝒟 hinv hb hp hΛ)

end Main

end SFT

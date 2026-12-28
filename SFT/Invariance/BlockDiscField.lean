import SFT.Invariance.BlockProduct
import SFT.Invariance.BlockGlued
import SFT.Invariance.PartDiscForm

/-!
# The discs of a block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 14 and 18.3.

Let `α` be a building with one floor and a marked sphere `c₀`, with the parts `b_i ⊔ c₀`. Every free puncture of `α` lies on exactly one component `b_i`, so coordinates at the free punctures of the parts give coordinates at the free punctures of `α`.

* `exists_blockDiscs`: there is a family of discs which is at all these buildings given by the parts.
* **`isDiscField_block`**: if the discs of every key form a field of discs on a set `V_b`, then the discs of the blocks form a field of discs on the set of buildings all of whose parts lie in the sets `V_b` of their keys.
* **`exists_blockDiscField`**: this field contains all blocks of solutions, if the discs of the earlier keys satisfy the invariant `HasBlockDiscs`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData SFT.Perturbation StrongPolyfoldBundle PreChart.UnionFam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Coordinates of a part -/

/-- **Every class of coordinates of a part gives a class of the building.** -/
theorem exists_discAlong {X Y : NodedSurface} {ι : X.S → Y.S} (hι : NodedSurface.IsEmb (X := Y) (Y := X) ι) {x : X.S} (d : Perturbation.DiscAt X x) : ∃ d' : Perturbation.DiscAt Y (ι x), DiscAlong ι x d d' := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep d
  obtain ⟨φ, hφ, he⟩ := h.2
  obtain ⟨φ', h1, h2, -⟩ := hι.exists_push hφ
  exact ⟨_, h, CoordAt.ofChart h1, rfl, rfl, he.mono fun y hy => (h2 y).symm.trans hy.symm⟩

/-- **Change of the part by an isomorphism `g`** which is compatible with the inclusions. -/
theorem DiscAlong.of_iso {X X' Y : NodedSurface} {ι : X.S → Y.S} {ι' : X'.S → Y.S} (hι' : NodedSurface.IsEmb (X := Y) (Y := X') ι') (g : X.Iso X') (hg : ∀ y, ι' (g.φ y) = ι y) {D : ∀ ζ, Perturbation.DiscAt Y ζ} {x : X.S} {D₁ : Perturbation.DiscAt X x}
    {D₂ : ∀ z, Perturbation.DiscAt X' z} (hD : Perturbation.DiscAt.pull g (D₂ (g.φ x)) = D₁) (h : DiscAlong ι x D₁ (D (ι x))) : ∀ x', g.φ x = x' → DiscAlong ι' x' (D₂ x') (D (ι' x')) := by
  rintro _ rfl
  obtain rfl : ι = fun y => ι' (g.φ y) := funext fun y => (hg y).symm
  obtain ⟨d', h1⟩ := exists_discAlong hι' (D₂ (g.φ x))
  have hc : IsOpenMap fun y => ι' (g.φ y) := hι'.emb.isOpenMap.comp (NodedSurface.isEmb_iso g).emb.isOpenMap
  have h2 : DiscAlong (fun y => ι' (g.φ y)) x D₁ d' := by
    obtain ⟨k, k', a1, a2, a3⟩ := h1
    exact ⟨CoordAt.pull g k, k', by rw [← hD, a1]; rfl, a2, (g.φ.continuous.tendsto x).eventually a3⟩
  rw [DiscAlong.unique hc h h2]
  exact h1

/-- The pullback under an isomorphism of the building. -/
theorem DiscAlong.pull_right {X Y Y' : NodedSurface} {ι : X.S → Y.S} (f : Y.Iso Y') {x : X.S} {D₁ : Perturbation.DiscAt X x} {D₂ : Perturbation.DiscAt Y' (f.φ (ι x))} (h : DiscAlong (fun y => f.φ (ι y)) x D₁ D₂) :
    DiscAlong ι x D₁ (Perturbation.DiscAt.pull f D₂) := by
  obtain ⟨k, k', a1, a2, a3⟩ := h
  exact ⟨k, CoordAt.pull f k', a1, by rw [a2]; rfl, a3⟩

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

theorem free_punct {x : α.dom.S} (h : x ∈ α.data.neg ∪ α.data.pos) : x ∈ α.data.punct := h.symm.imp Or.inl Or.inl

/-- The free punctures of the part `b_i ⊔ c₀` lie on `b_i`. -/
theorem pieceOf_compIncl (h : α.IsMarked) (ht : α.data.top = 0) {i : α.dom.PieceIdx} {x : (comp h ht i).dom.S} (hx : x ∈ (comp h ht i).data.neg ∪ (comp h ht i).data.pos) : α.dom.pieceOf (compIncl h ht i x) = i :=
  ((range_compIncl h ht i).subset ⟨x, rfl⟩).resolve_right fun h1 => h.notMem_punct ((mem_sphereSet_iff h).2 h1) (((agree_part (isPart_withSphere h ht i)).punct x).2 (free_punct hx))

/-- Every free puncture lies on a component which is not the marked sphere, and it is a free puncture of the part. -/
theorem exists_free_comp (h : α.IsMarked) (ht : α.data.top = 0) {ζ : α.dom.S} (hζ : ζ ∈ α.data.neg ∪ α.data.pos) : ∃ i, i ≠ sphereIdx h ∧ ∃ x ∈ (comp h ht i).data.neg ∪ (comp h ht i).data.pos, compIncl h ht i x = ζ := by
  have hA := agree_part (isPart_withSphere h ht (α.dom.pieceOf ζ))
  obtain ⟨x, hx⟩ := (range_compIncl h ht (α.dom.pieceOf ζ)).superset (Or.inl rfl)
  have hf : ∀ a b, ¬ (comp h ht (α.dom.pieceOf ζ)).data.IsIface a b := ((comp h ht (α.dom.pieceOf ζ)).isBuilding.isFlat (top_comp h ht _)).not_isIface
  refine ⟨α.dom.pieceOf ζ, fun h1 => h.notMem_punct ((mem_sphereSet_iff h).2 h1) (free_punct hζ), x, ?_, hx⟩
  rcases hζ with h1 | h1
  · exact Or.inl (((hA.neg x).1 (show compIncl h ht _ x ∈ α.data.negAll by rw [hx]; exact Or.inl h1)).resolve_right fun ⟨w, hw⟩ => hf _ _ hw)
  · exact Or.inr (((hA.pos x).1 (show compIncl h ht _ x ∈ α.data.posAll by rw [hx]; exact Or.inl h1)).resolve_right fun ⟨w, hw⟩ => hf _ _ hw)

end Building

/-- **There is a family of discs which is given by the parts**, at all buildings with one floor and a marked sphere. -/
theorem exists_blockDiscs (𝒟 : Position × BClass H → ClassData δ) : ∃ d : DiscFam δ, ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), IsBlockDiscsFor 𝒟 d h ht := by
  have key : ∀ (α : Building H 3 (δ.δ 0).δ) (ζ : α.dom.S), ∃ D : Perturbation.DiscAt α.dom ζ, ∀ (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx), ∀ x ∈ (comp h ht i).data.neg ∪ (comp h ht i).data.pos, compIncl h ht i x = ζ →
      ∀ D' : ∀ ζ, Perturbation.DiscAt α.dom ζ, D' ζ = D → DiscAlong (compIncl h ht i) x ((𝒟 (.block, (comp h ht i).cls)).d (comp h ht i) x) (D' (compIncl h ht i x)) := fun α ζ => by
    by_cases H : ∃ (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx), ∃ x ∈ (comp h ht i).data.neg ∪ (comp h ht i).data.pos, compIncl h ht i x = ζ
    · obtain ⟨h, ht, i, x, hx, rfl⟩ := H
      obtain ⟨D, hD⟩ := exists_discAlong (agree_part (isPart_withSphere h ht i)).emb ((𝒟 (.block, (comp h ht i).cls)).d (comp h ht i) x)
      refine ⟨D, fun h' ht' i' x' hx' he D' hD' => ?_⟩
      obtain rfl : i' = i := (pieceOf_compIncl h ht hx').symm.trans ((congrArg α.dom.pieceOf he).trans (pieceOf_compIncl h ht hx))
      obtain rfl : x' = x := (agree_part (isPart_withSphere h ht i')).emb.injective he
      rw [hD']; exact hD
    · exact ⟨Classical.arbitrary _, fun h ht i x hx he => absurd ⟨h, ht, i, x, hx, he⟩ H⟩
  choose d hd using key
  exact ⟨d, fun α h ht i _ x hx => hd α _ h ht i x hx rfl (d α) rfl⟩

/-! ## 2. The field -/

/-- The buildings with one floor and a marked sphere all of whose parts `b_i ⊔ c₀` lie in the sets `V` of their keys. -/
def partsIn (V : BClass H → Set (Building H 3 (δ.δ 0).δ)) : Set (Building H 3 (δ.δ 0).δ) := {α | ∃ (h : α.IsMarked) (ht : α.data.top = 0), ∀ i, i ≠ sphereIdx h → comp h ht i ∈ V (comp h ht i).cls}

variable {V : BClass H → Set (Building H 3 (δ.δ 0).δ)} {𝒟 : Position × BClass H → ClassData δ} {d : DiscFam δ}

theorem isoInvariant_partsIn (hV : ∀ b, IsoInvariant (V b)) : IsoInvariant (partsIn V) := by
  rintro α β ⟨f⟩ ⟨h, ht, h1⟩
  have h' : β.IsMarked := h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have ht' : β.data.top = 0 := f.top.trans ht
  obtain ⟨κ, k1, k2⟩ := exists_pieceEquiv f h ht h' ht'
  refine ⟨h', ht', fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ := κ.surjective i
  obtain ⟨g, -⟩ := k2 i
  rw [cls_eq_of_iso g]
  exact hV _ _ _ ⟨g⟩ (h1 i fun h2 => hi (h2 ▸ k1))

/-- **The discs which are given by the parts are natural**, if the discs of the keys are natural. -/
theorem natural_partsIn (hV : ∀ b, Natural (V b) (𝒟 (.block, b)).d) (hd : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), IsBlockDiscsFor 𝒟 d h ht) : Natural (partsIn V) d := by
  rintro α β f ⟨h, ht, h1⟩ ζ hζ
  have h' : β.IsMarked := h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have ht' : β.data.top = 0 := f.top.trans ht
  obtain ⟨κ, k1, k2⟩ := exists_pieceEquiv f h ht h' ht'
  obtain ⟨i, hi, x, hx, rfl⟩ := exists_free_comp h ht hζ
  obtain ⟨g, hg⟩ := k2 i
  have hi' : κ i ≠ sphereIdx h' := fun h2 => hi (κ.injective (h2.trans k1.symm))
  have hA := agree_part (isPart_withSphere h ht i)
  have a1 := hd α h ht i hi x hx
  have a2 := hd β h' ht' (κ i) hi' (g.φ.φ x) ((g.mem_free x).2 hx)
  rw [cls_eq_of_iso g] at a2
  have a3 := hV _ _ _ g (h1 i hi) x hx
  have a4 : DiscAlong (fun y => compIncl h' ht' (κ i) (g.φ.φ y)) x ((𝒟 (.block, (comp h ht i).cls)).d (comp h ht i) x) (d β (compIncl h' ht' (κ i) (g.φ.φ x))) := by
    obtain ⟨k, k', b1, b2, b3⟩ := a2
    exact ⟨CoordAt.pull g.φ k, k', by rw [← a3, b1]; rfl, b2, (g.φ.φ.continuous.tendsto x).eventually b3⟩
  have a5 : ∀ k : (comp h ht i).dom.S → β.dom.S, k = (fun y => compIncl h' ht' (κ i) (g.φ.φ y)) → DiscAlong k x ((𝒟 (.block, (comp h ht i).cls)).d (comp h ht i) x) (d β (k x)) := by rintro _ rfl; exact a4
  exact DiscAlong.unique hA.emb.emb.isOpenMap (DiscAlong.pull_right f.φ (a5 _ (funext fun y => (hg y).symm))) a1

/-- Two equal parts of a building have the same members, compatible with the inclusions. -/
theorem Building.exists_iso_incOf {α β : Building H 3 (δ.δ 0).δ} {W W' : Set α.dom.S} {l : ℕ} (hW : W = W') (hl : 0 = l) (h : α.data.IsPart W 0 0) (h' : α.data.IsPart W' l l) (Φ : (part h').Iso β) : ∃ f : (part h).Iso β, ∀ y, incOf h' Φ (f.φ.φ y) = partIncl h y := by
  subst hW hl
  exact ⟨Φ, incOf_apply h' Φ⟩

/-- **The part `b_c ⊔ c₀` of `Ψ(p)` is the member of the chart at `Y_c ⊔ Y_{c₀}`**, compatible with the inclusions. -/
theorem PreChart.UnionFam.exists_incIso {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
    {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} {F : D.UnionFam β hβ} {S : D.Dom hβ} {p : (D.chart S).Sp 0} {hp : p ∈ (D.chart S).O} {c₀ : I} (hm : ∀ m ∈ (ChartData.glued p hp).data.sphereMark, m.1 = c₀) (h : (ChartData.glued p hp).IsMarked) (ht : (ChartData.glued p hp).data.top = 0) (c : I)
    (P : (F.part _ (pairSet_nonempty c₀ c)).PieceIso S (F.S _ (pairSet_nonempty c₀ c)) p (F.κ S _ (pairSet_nonempty c₀ c) p)) :
    ∃ f : Iso (comp h ht (ChartData.idxEquiv hp c)) (ChartData.glued _ P.hq), ∀ y, P.inc (f.φ.φ y) = compIncl h ht (ChartData.idxEquiv hp c) y := by
  have h3 : withSphere h (ChartData.idxEquiv hp c) = ChartData.pr (X := D.chart S) p '' (range (F.P _ (pairSet_nonempty c₀ c)).e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1)) := by
    rw [partSet_eq]
    ext ζ
    exact or_congr (ChartData.pieceOf_eq_idx (X := D.chart S) hp ζ c) ((iff_of_eq (congrArg (_ = ·) (idxEquiv_sphere hm h).symm)).trans (ChartData.pieceOf_eq_idx (X := D.chart S) hp ζ c₀))
  have h4 : 0 = P.l := by
    obtain ⟨x, -, hx, -⟩ := P.hW.nontrivial P.l le_rfl le_rfl
    exact ((Nat.le_zero.1 (((ChartData.glued p hp).isBuilding.floor_le x).trans ht.le)).symm.trans hx)
  exact exists_iso_incOf h3 h4 (isPart_withSphere h ht _) P.hW P.Φ

/-- **The local form of the discs passes from the part `Y_T` to the building**, if the discs of the members at the free punctures of the part are those of the members of the chart at `Y_T`. -/
theorem PreChart.UnionFam.hasDiscForm {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
    {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} (F : D.UnionFam β hβ) (S : D.Dom hβ) (h0 : B.top = 0) (T : Set I) (hT : T.Nonempty) {d d' : DiscFam δ} {z : (NodedSurface.sigma (F.P T hT).Y₁).S} (hz : z ∈ (F.P T hT).C.neg ∪ (F.P T hT).C.pos)
    (hz' : (F.P T hT).e z ∈ B.neg ∪ B.pos) (h : HasDiscForm (F.X T hT) (F.X T hT).center hz d')
    (hP : ∀ᶠ p in 𝓝 (D.chart S).center, ∀ hp : p ∈ (D.chart S).O, (ChartData.glued p hp).data.top = 0 ∧ ∀ P : (F.part T hT).PieceIso S (F.S T hT) p (F.κ S T hT p),
      DiscAlong (X := (ChartData.glued _ P.hq).dom) (Y := (ChartData.glued p P.hp).dom) P.inc (ChartData.pr (X := F.X T hT) _ z) (d' (ChartData.glued _ P.hq) _) (d (ChartData.glued p P.hp) _)) :
    HasDiscForm (D.chart S) (D.chart S).center hz' d := by
  refine (F.part T hT).hasDiscForm S (F.S T hT) h0 (tendsto_κ (F := F) (S := S) T hT) hz hz' h ?_
  filter_upwards [hP, eventually_near (F := F) (S := S) h0] with p a1 a2 hp
  obtain ⟨P⟩ := a2.nonempty_pieceIso hp T hT
  exact ⟨P, (ChartData.glued p hp).isBuilding.isFlat (a1 hp).1, (a1 hp).2 P⟩

set_option maxHeartbeats 1000000 in
/-- **The discs of the blocks form a field of discs** on the set of buildings all of whose parts lie in the sets `V_b`, if the discs of the key `b` form a field of discs on `V_b`. -/
theorem isDiscField_block (hV : ∀ b, IsDiscField (V b) (𝒟 (.block, b)).d) (hd : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), IsBlockDiscsFor 𝒟 d h ht) : IsDiscField (partsIn V) d := by
  have hinv := isoInvariant_partsIn fun b => (hV b).invariant
  refine .of_exists hinv (natural_partsIn (fun b => (hV b).natural) hd) fun α hα => ?_
  obtain ⟨R, -⟩ := Quotient.exists_rep (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨G⟩ := exists_blockCharts hx.symm hα.choose hα.choose_spec.choose
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld G.T G.T.mem).symm)
  let X := G.D.chart G.S
  have hX : Nonempty (Building.Iso α (X.glued X.center X.center_mem)) := by
    have h1 : ∀ a : X.O, G.T.pt x = a → Nonempty (Building.Iso α (X.glued a.1 a.2)) := by rintro _ rfl; exact ⟨f⟩
    exact h1 ⟨X.center, X.center_mem⟩ (Subtype.ext BlockCharts.pt_center)
  obtain ⟨hm, ht, hγ⟩ := hinv _ _ hX hα
  have hn₀ : G.F.Near G.S X.center := (eventually_near (F := G.F) (S := G.S) G.top).self_of_nhds
  have m₀ : ∀ z ∈ (X.glued X.center X.center_mem).data.sphereMark, z.1 = G.c₀ := G.marks.self_of_nhds _
  have htop : ∀ p (hp : p ∈ X.O), (X.glued p hp).data.top = 0 := fun p hp => by
    have : IsEmpty (Fin X.B.top) := ⟨fun m => absurd (G.top ▸ m.2 : m.1 < 0) (Nat.not_lt_zero _)⟩
    refine (ChartData.glued_top hp).trans ?_
    rw [Finset.univ_eq_empty]; rfl
  -- the members of the charts at the parts
  let b : G.Ix → BClass H := fun c => ((G.F.X _ (G.pr_ne c)).glued _ (G.F.X _ (G.pr_ne c)).center_mem).cls
  have hbV : ∀ c, (G.F.X _ (G.pr_ne c)).glued _ (G.F.X _ (G.pr_ne c)).center_mem ∈ V (b c) := fun c => by
    have h1 : ∀ q (hq : q ∈ (G.F.X _ (G.pr_ne c)).O), q = (G.F.X _ (G.pr_ne c)).center → (G.F.X _ (G.pr_ne c)).glued q hq ∈ V ((G.F.X _ (G.pr_ne c)).glued q hq).cls → (G.F.X _ (G.pr_ne c)).glued _ (G.F.X _ (G.pr_ne c)).center_mem ∈ V (b c) := by
      rintro _ _ rfl h; exact h
    refine h1 _ (κ_mem hn₀ _ (G.pr_ne c)) (κ_center _ (G.pr_ne c)) ?_
    obtain ⟨g⟩ := nonempty_iso_comp (hp := X.center_mem) m₀ hm ht hn₀ c.1 G.K.toFormData (G.K' _ (G.pr_ne c)).toFormData
    rw [cls_eq_of_iso g]
    exact (hV _).invariant _ _ ⟨g⟩ (hγ _ (idxEquiv_ne m₀ hm c.2))
  have e1 : ∀ᶠ p in 𝓝 X.center, ∀ c : G.Ix, ∀ hq : G.F.κ G.S _ (G.pr_ne c) p ∈ (G.F.X _ (G.pr_ne c)).O, (G.F.X _ (G.pr_ne c)).glued _ hq ∈ V (b c) ∧ ((G.F.X _ (G.pr_ne c)).glued _ hq).cls = b c :=
    eventually_all.2 fun c => by
      have h1 : ∀ᶠ q in 𝓝 (G.F.X _ (G.pr_ne c)).center, ∀ hq : q ∈ (G.F.X _ (G.pr_ne c)).O, (G.F.X _ (G.pr_ne c)).glued q hq ∈ V (b c) ∧ ((G.F.X _ (G.pr_ne c)).glued q hq).cls = b c := by
        filter_upwards [(hV (b c)).near _ (hbV c), (isLevelOpen_buildingClass R (isClopen_classSet (b c)).2).near _ (mem_classSet_iff.2 rfl)] with q a1 a2 hq
        exact ⟨a1 hq, mem_classSet_iff.1 (a2 hq)⟩
      exact (tendsto_κ (F := G.F) (S := G.S) _ (G.pr_ne c)).eventually h1
  obtain ⟨M, hM, hM'⟩ := isOpen_memSet_block (δ := δ) (X.glued X.center X.center_mem).cls
  have e2 : ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, (X.glued p hp).IsMarked := ((isLevelOpen_buildingClass R hM).near X ((hM' _).2 ⟨fun _ => hm, rfl⟩)).mono fun p a hp => ((hM' _).1 (a hp)).1 rfl
  have e3 := eventually_near (F := G.F) (S := G.S) G.top
  refine ⟨X, X.center, X.center_mem, hX, ?_, fun z hz => ?_⟩
  · filter_upwards [e1, e2, e3, G.marks] with p a1 a2 a3 a4 hp
    refine ⟨a2 hp, htop p hp, fun i hi => ?_⟩
    obtain ⟨c, rfl⟩ := (ChartData.idxEquiv (X := X) hp).surjective i
    have hc : c ≠ G.c₀ := fun h1 => hi (by rw [h1]; exact idxEquiv_sphere (a4 hp) (a2 hp))
    obtain ⟨g⟩ := nonempty_iso_comp (hp := hp) (a4 hp) (a2 hp) (htop p hp) a3 c G.K.toFormData (G.K' _ (G.pr_ne ⟨c, hc⟩)).toFormData
    obtain ⟨b1, b2⟩ := a1 ⟨c, hc⟩ (κ_mem a3 _ (G.pr_ne ⟨c, hc⟩))
    have b3 : (comp (a2 hp) (htop p hp) (ChartData.idxEquiv (X := X) hp c)).cls = b ⟨c, hc⟩ := (cls_eq_of_iso g).symm.trans b2
    rw [b3]
    exact (hV _).invariant _ _ ⟨g.symm⟩ b1
  · have hc : z.1 ≠ G.c₀ := fun h1 => by
      have h2 : X.pr X.center z ∈ (X.glued X.center X.center_mem).data.punct := free_punct ((free_glued X.center_mem).superset (mem_image_of_mem _ hz))
      exact hm.notMem_punct ((mem_sphereSet_iff hm).2 (((ChartData.pieceOf_eq_idx (X := X) X.center_mem _ G.c₀).2 h1).trans (idxEquiv_sphere m₀ hm))) h2
    obtain ⟨c, hzc⟩ : ∃ c : G.Ix, z.1 = c.1 := ⟨⟨z.1, hc⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (G.F.mem_range (hT := G.pr_ne c) z).2 (Or.inl hzc)
    let 𝔮 := G.F.part _ (G.pr_ne c)
    have hf : ∀ y y', ¬ (G.F.P _ (G.pr_ne c)).C.IsIface y y' := ((G.F.P _ (G.pr_ne c)).hC.isFlat 𝔮.top).not_isIface
    have hz' : z ∈ (G.F.P _ (G.pr_ne c)).C.neg ∪ (G.F.P _ (G.pr_ne c)).C.pos := by
      rcases hz with h1 | h1
      · exact Or.inl (((𝔮.hR.negAll z).1 (Or.inl h1)).resolve_right fun ⟨w, hw⟩ => hf _ _ hw)
      · exact Or.inr (((𝔮.hR.posAll z).1 (Or.inl h1)).resolve_right fun ⟨w, hw⟩ => hf _ _ hw)
    refine G.F.hasDiscForm G.S G.top _ (G.pr_ne c) hz' hz ((hV (b c)).form _ (hbV c) z hz') ?_
    filter_upwards [e1, e2, G.marks] with p a1 a2 a4 hp
    refine ⟨htop p hp, fun P => ?_⟩
    obtain ⟨g, hg⟩ := exists_incIso (a4 hp) (a2 hp) (htop p hp) c.1 P
    obtain ⟨b1, b2⟩ := a1 c P.hq
    have b3 : (comp (a2 hp) (htop p hp) (ChartData.idxEquiv (X := X) hp c.1)).cls = b c := (cls_eq_of_iso g).symm.trans b2
    obtain ⟨w, hw⟩ := g.φ.surjective (ChartData.pr (X := G.F.X _ (G.pr_ne c)) _ z)
    have b4 : w ∈ (comp (a2 hp) (htop p hp) (ChartData.idxEquiv (X := X) hp c.1)).data.neg ∪ (comp (a2 hp) (htop p hp) (ChartData.idxEquiv (X := X) hp c.1)).data.pos :=
      (g.mem_free w).1 (by rw [hw]; exact (free_glued P.hq).superset (mem_image_of_mem _ hz'))
    have b5 := hd _ (a2 hp) (htop p hp) _ (idxEquiv_ne (a4 hp) (a2 hp) c.2) w b4
    rw [b3] at b5
    exact DiscAlong.of_iso (isEmb_incOf P.hW P.Φ) g.φ hg ((hV (b c)).natural _ _ g ((hV _).invariant _ _ ⟨g.symm⟩ b1) w b4) b5 _ hw

/-! ## 3. The blocks of solutions -/

theorem isDiscField_empty (d : DiscFam δ) : IsDiscField ∅ d := ⟨⟨fun _ _ _ h => h.elim, fun _ h => h.elim⟩, fun _ _ _ h => h.elim, fun _ h => h.elim⟩

attribute [local instance] markedDataKeys

/-- **The discs of the parts form a field of discs near the blocks of solutions**, if the discs of the earlier keys satisfy the invariant on the discs. -/
theorem exists_blockDiscField {R : CRRep δ} {b : BClass H} (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2) :
    ∃ (V : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField V d ∧ (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' blockSols 𝒟 b → α ∈ V) ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), IsBlockDiscsFor 𝒟 d h ht := by
  have key : ∀ b' : BClass H, ∃ V : Set (Building H 3 (δ.δ 0).δ), IsDiscField V (𝒟 (.block, b')).d ∧ (¬ Position.Empty δ .block b' → DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b) →
      ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' (𝒟 (.block, b')).sols → α.data.top = 0 → α ∈ V) := fun b' => by
    by_cases h : ¬ Position.Empty δ .block b' ∧ DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b)
    · obtain ⟨V, h1, h2, -⟩ := (hinv b' h.1 h.2).discs
      exact ⟨V, h1, fun _ _ => h2⟩
    · exact ⟨∅, isDiscField_empty _, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose V hV hV' using key
  obtain ⟨d, hd⟩ := exists_blockDiscs 𝒟
  refine ⟨partsIn V, d, isDiscField_block hV hd, ?_, hd⟩
  rintro α ⟨⟨z, s⟩, hz, rfl⟩
  obtain ⟨h1, h, ht, h2⟩ := mem_blockSols.1 hz
  refine ⟨h, ht, fun i hi => ?_⟩
  obtain ⟨h3, h4⟩ := lt_of_mem_blockU hc h𝒟 hb h ht h1 (fun j hj => (h2.2.2 j hj).1) hi
  exact hV' _ h3 h4 _ ⟨_, h2.2.2 i hi, rfl⟩ (top_comp h ht i)

end SFT

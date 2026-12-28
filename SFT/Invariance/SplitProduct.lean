import SFT.Invariance.BlockProduct
import SFT.Invariance.SplitSolutions

/-!
# The value of the perturbation near a building which is split into two parts

Source: Eliashberg, Givental and Hofer, *Introduction to symplectic field theory*, §2; the product form of the perturbation is the one of the blocks (`IsBlockProductFor`).

* `Building.formClass_part_part`: a part of a part is a part, with the same restriction of forms;
* `Building.IsSplit.value_eq`: `Λ(β, e) = Λ(V₁, e|) Λ(V₂, e|) Λ(c, e|)`, if the product formula over the components holds at `β`, `V₁` and `V₂`;
* `exists_nhds_isBlockProductFor`: the product formula over the components holds near a solution with one floor;
* `Building.IsSplit.exists_nhds_value`: near a split solution the value is the product of the values at the three parts.

The last two statements use that the parts `b_i ⊔ c` depend continuously on the building (`exists_comp_near`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.SBLocalization Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {α β : Building H 3 (δ.δ 0).δ}

/-! ## 1. Parts of a part -/

namespace Building

/-- **A part of a part is a part**, with the same restriction of forms. -/
theorem formClass_part_part {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) {U : Set (part hp).dom.S} (hq : (part hp).data.IsPart U 0 0) {U' : Set β.dom.S} (hr : β.data.IsPart U' 0 0) (hU : partIncl hp '' U = U') (e : β.Forms) :
    Nonempty (Iso (part hq) (part hr)) ∧ formClass (part hq) (resPart hq (resPart hp e)) = formClass (part hr) (resPart hr e) := by
  have hA := agree_part hp
  have hB := agree_part hq
  have hC := agree_part hr
  have h0 : (fun y => partIncl hp (partIncl hq y)) '' univ = range (partIncl hr) := by
    rw [image_univ, range_comp' (partIncl hp), show range (partIncl hq) = U from (part hp).dom.range_incl hq.clopen, hU]
    exact (β.dom.range_incl hr.clopen).symm
  let g : Iso (part hq) (part hr) := isoOfAgree (hA.comp hB) hC (Iso.refl β) h0
  have hg : ∀ y, partIncl hr (g.φ.φ y) = partIncl hp (partIncl hq y) := isoOfAgree_apply (hA.comp hB) hC (Iso.refl β) h0
  refine ⟨⟨g⟩, ?_⟩
  rw [← formClass_iso g]
  refine congrArg _ (Forms.ext_eval fun z v => ?_)
  obtain ⟨y, rfl⟩ := g.φ.surjective z
  obtain ⟨w, rfl⟩ : ∃ w, g.φ.D y w = v := ⟨_, g.φ.D_apply_symm y v⟩
  have i1 : ∀ v, tm _ _ (partIncl hp) (partIncl hq y) v = v := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl β.dom hp.clopen _)
  have i2 : ∀ v, tm _ _ (partIncl hq) y v = v := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl (part hp).dom hq.clopen y)
  have i3 : ∀ z v, tm _ _ (partIncl hr) z v = v := fun z v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl β.dom hr.clopen z)
  have h3 : ∀ k : (part hq).dom.S → β.dom.S, k = (fun y => partIncl hp (partIncl hq y)) → tm (part hq).dom β.dom k y w = w := by
    rintro _ rfl
    exact (hA.emb.tm_comp hB.emb y w).trans ((i1 _).trans (i2 w))
  have h4 : g.φ.D y w = w := ((i3 _ _).symm.trans (hC.emb.tm_comp (NodedSurface.isEmb_iso g.φ) y w).symm).trans (h3 _ (funext hg))
  have h5 : (g.actCLE (resPart hq (resPart hp e))).eval (g.φ.φ y) (g.φ.D y w) = (resPart hq (resPart hp e)).eval y w := g.act_apply_φ _ y w
  refine h5.trans ((resPart_eval _ _ y w).trans ((resPart_eval _ _ _ _).trans (Eq.symm ((resPart_eval _ _ _ _).trans ?_))))
  rw [h4]
  exact congrArg (fun z => e.eval z _) (hg y)

/-- The part `b_i ⊔ c` of a part is a part `b_i ⊔ c` of the building. -/
theorem image_withSphere (h : β.IsMarked) (ht : β.data.top = 0) {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (hW : β.data.sphereMark ⊆ W) (h' : (part hp).IsMarked) (z : (part hp).dom.S) :
    partIncl hp '' withSphere h' ((part hp).dom.pieceOf z) = withSphere h (β.dom.pieceOf (partIncl hp z)) := by
  have hn := node_of_isPart ht hp
  have hr : range (partIncl hp) = W := β.dom.range_incl hp.clopen
  have hs : ∀ w, (part hp).dom.pieceOf w = sphereIdx h' ↔ β.dom.pieceOf (partIncl hp w) = sphereIdx h := fun w => (nonempty_iso_comp_part h ht hp hn hW h' (Nat.sub_self _) w).2
  have h3 : ∀ w, partIncl hp w ∈ withSphere h (β.dom.pieceOf (partIncl hp z)) ↔ w ∈ withSphere h' ((part hp).dom.pieceOf z) := fun w =>
    or_congr (pieceOf_partIncl_iff hp hn w z) (hs w).symm
  ext a
  constructor
  · rintro ⟨w, hw, rfl⟩; exact (h3 w).2 hw
  · intro ha
    have haW : a ∈ W := by
      rcases ha with ha | ha
      · exact NodedSurface.mem_of_pieceOf_eq hp.clopen hn (Eq.symm ha) (hr.subset ⟨z, rfl⟩)
      · obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
        exact NodedSurface.mem_of_pieceOf_eq hp.clopen hn ((pieceOf_eq_sphereIdx h hx).trans (Eq.symm ha)) (hW hx)
    obtain ⟨w, rfl⟩ := hr.superset haW
    exact ⟨w, (h3 w).1 ha, rfl⟩

end Building

/-! ## 2. The product over the components in two parts -/

variable {𝒟₀ 𝒟₁ : BClass H → ClassData δ} {𝒟 : Position × BClass H → ClassData δ}

/-- The value at the part `b_i ⊔ c`. -/
def compVal (𝒟 : Position × BClass H → ClassData δ) (h : β.IsMarked) (ht : β.data.top = 0) (e : β.Forms) (i : β.dom.PieceIdx) : ℚ≥0 := (𝒟 (.block, (comp h ht i).cls)).Λ (formClass (comp h ht i) (resComp h ht i e))

theorem compVal_part (h : β.IsMarked) (ht : β.data.top = 0) {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (hW : β.data.sphereMark ⊆ W) (h' : (Building.part hp).IsMarked) (ht' : (Building.part hp).data.top = 0) (e : β.Forms) (z : (Building.part hp).dom.S) :
    compVal 𝒟 h' ht' (resPart hp e) ((Building.part hp).dom.pieceOf z) = compVal 𝒟 h ht e (β.dom.pieceOf (Building.partIncl hp z)) := by
  obtain ⟨⟨f⟩, h1⟩ := formClass_part_part hp (isPart_withSphere h' ht' _) (isPart_withSphere h ht _) (image_withSphere h ht hp hW h' z) e
  have h2 : (comp h' ht' ((Building.part hp).dom.pieceOf z)).cls = (comp h ht (β.dom.pieceOf (Building.partIncl hp z))).cls := (cls_eq_of_iso f).symm
  unfold compVal
  rw [h2]
  exact congrArg _ h1

open Classical in
/-- The product over the components of a part besides the sphere. -/
theorem prod_compVal_part [Fintype β.dom.PieceIdx] (h : β.IsMarked) (ht : β.data.top = 0) {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (hW : β.data.sphereMark ⊆ W) (h' : (Building.part hp).IsMarked) (ht' : (Building.part hp).data.top = 0) (e : β.Forms)
    [Fintype {j : (Building.part hp).dom.PieceIdx // j ≠ sphereIdx h'}] :
    ∏ j : {j : (Building.part hp).dom.PieceIdx // j ≠ sphereIdx h'}, compVal 𝒟 h' ht' (resPart hp e) j.1 = ∏ i with i ≠ sphereIdx h ∧ β.connSet i ⊆ W, compVal 𝒟 h ht e i := by
  have hn := node_of_isPart ht hp
  have hr : range (Building.partIncl hp) = W := β.dom.range_incl hp.clopen
  choose r hr' using (Building.part hp).exists_pieceOf
  let φ : {j : (Building.part hp).dom.PieceIdx // j ≠ sphereIdx h'} → β.dom.PieceIdx := fun j => β.dom.pieceOf (Building.partIncl hp (r j.1))
  have hφ : Injective φ := fun j j' hj => Subtype.ext (by rw [← hr' j.1, ← hr' j'.1]; exact (pieceOf_partIncl_iff hp hn _ _).1 hj)
  have hs : ∀ w, (Building.part hp).dom.pieceOf w = sphereIdx h' ↔ β.dom.pieceOf (Building.partIncl hp w) = sphereIdx h := fun w => (nonempty_iso_comp_part h ht hp hn hW h' ht' w).2
  have h1 : ∀ j : {j : (Building.part hp).dom.PieceIdx // j ≠ sphereIdx h'}, compVal 𝒟 h' ht' (resPart hp e) j.1 = compVal 𝒟 h ht e (φ j) := fun j => by
    conv_lhs => rw [← hr' j.1]
    exact compVal_part h ht hp hW h' ht' e _
  rw [Finset.prod_congr rfl fun j _ => h1 j, ← Finset.prod_image (s := Finset.univ) (g := φ) (f := compVal 𝒟 h ht e) fun a _ b _ hab => hφ hab]
  refine Finset.prod_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  rw [Finset.mem_image, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨j, -, rfl⟩
    refine ⟨fun h2 => j.2 (by rw [← hr' j.1]; exact (hs _).2 h2), fun x hx => ?_⟩
    exact NodedSurface.mem_of_pieceOf_eq hp.clopen hn (Eq.symm hx) (hr.subset ⟨r j.1, rfl⟩)
  · rintro ⟨h2, h3⟩
    obtain ⟨x, rfl⟩ := β.exists_pieceOf i
    obtain ⟨w, rfl⟩ := hr.superset (h3 rfl)
    refine ⟨⟨(Building.part hp).dom.pieceOf w, fun h4 => h2 ((hs w).1 h4)⟩, Finset.mem_univ _, ?_⟩
    exact (pieceOf_partIncl_iff hp hn _ _).2 (hr' _)

/-- The marked points of a building with the invariant `sphereInv` lie on its sphere. -/
theorem Building.sphereMark_of_inv {γ : Building H 3 (δ.δ 0).δ} (hi : γ.inv = sphereInv) : γ.data.sphereMark = γ.data.mark :=
  (isMarked_of_inv hi le_rfl (δ.δ 0).pos).sphereMark_eq ((congrArg ncard (inter_univ _)).symm.trans (congrArg (fun i => i.1.2.2) hi))

/-- **The value at `b₁ ⊔ b₂ ⊔ c` is the product of the values at `b₁ ⊔ c`, `b₂ ⊔ c` and `c`**, if the product formula over the components holds at `b₁ ⊔ b₂ ⊔ c` and at the two parts. -/
theorem Building.IsSplit.value_eq (hD : MarkedData R 𝒟₀ 𝒟₁ 𝒟) {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) (h₁ : (Building.part hW.left).IsMarked) (h₂ : (Building.part hW.right).IsMarked)
    (hc : buildingClass δ (Building.part (hW.isPart_inter ht)) ∈ unionU (blockData 𝒟)) (p : IsBlockProductFor 𝒟 (unionΛ (blockData 𝒟)) h ht) (p₁ : IsBlockProductFor 𝒟 (unionΛ (blockData 𝒟)) h₁ (Nat.sub_self _)) (p₂ : IsBlockProductFor 𝒟 (unionΛ (blockData 𝒟)) h₂ (Nat.sub_self _)) (e : β.Forms) :
    unionΛ (blockData 𝒟) (formClass β e) = unionΛ (blockData 𝒟) (formClass (Building.part hW.left) (resPart hW.left e)) * unionΛ (blockData 𝒟) (formClass (Building.part hW.right) (resPart hW.right e)) *
      unionΛ (blockData 𝒟) (formClass (Building.part (hW.isPart_inter ht)) (resPart (hW.isPart_inter ht) e)) := by
  classical
  let _ : ∀ X : NodedSurface, Fintype X.PieceIdx := fun X => Fintype.ofFinite _
  have hm := subset_inter hW.mark_left hW.mark_right
  rw [p e, p₁, p₂]
  simp only [sphereZero_resPart hW.left hW.mark_left, sphereZero_resPart hW.right hW.mark_right]
  by_cases he : SphereZero e
  · rw [if_pos he, if_pos he, if_pos he]
    have hi : (Building.part (hW.isPart_inter ht)).inv = sphereInv := by
      refine (BuildingData.inv_restrict (hW.isPart_inter ht) le_rfl (δ.δ 0).pos).trans ?_
      rw [hW.inter]; exact slab_sphereIdx h ht
    have h0 : resPart (hW.isPart_inter ht) e = 0 := by
      obtain ⟨x, hx, -, hu, -⟩ := exists_sphere_of_inv hi le_rfl (δ.δ 0).pos
      exact Building.Forms.ext_eval fun y v => (sphereZero_resPart (hW.isPart_inter ht) hm e).2 he x ((Building.sphereMark_of_inv hi).superset hx) y (hu ▸ mem_univ y) v
    rw [h0, hD.weight_sphere hi hc, mul_one]
    change ∏ i : {i : β.dom.PieceIdx // i ≠ sphereIdx h}, compVal 𝒟 h ht e i.1 = (∏ j : {j : (Building.part hW.left).dom.PieceIdx // j ≠ sphereIdx h₁}, compVal 𝒟 h₁ (Nat.sub_self _) (resPart hW.left e) j.1) * ∏ j : {j : (Building.part hW.right).dom.PieceIdx // j ≠ sphereIdx h₂}, compVal 𝒟 h₂ (Nat.sub_self _) (resPart hW.right e) j.1
    refine Eq.trans ?_ (congrArg₂ (· * ·) (prod_compVal_part h ht hW.left hW.mark_left h₁ (Nat.sub_self _) e) (prod_compVal_part h ht hW.right hW.mark_right h₂ (Nat.sub_self _) e)).symm
    rw [← Finset.prod_union]
    · rw [← Finset.prod_subtype (p := fun i => i ≠ sphereIdx h) (Finset.univ.filter fun i => i ≠ sphereIdx h) (fun i => by simp) (compVal 𝒟 h ht e)]
      refine Finset.prod_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ← and_or_left]
      refine ⟨fun h1 => ⟨h1, ?_⟩, fun h1 => h1.1⟩
      obtain ⟨x, rfl⟩ := β.exists_pieceOf i
      rcases hW.union.superset (mem_univ x) with hx | hx
      · exact .inl fun y hy => NodedSurface.mem_of_pieceOf_eq hW.left.clopen (node_of_isPart ht hW.left) (Eq.symm hy) hx
      · exact .inr fun y hy => NodedSurface.mem_of_pieceOf_eq hW.right.clopen (node_of_isPart ht hW.right) (Eq.symm hy) hx
    · refine Finset.disjoint_left.2 fun i a b => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at a b
      obtain ⟨x, rfl⟩ := β.exists_pieceOf i
      exact a.1 (hW.inter.subset ⟨a.2 rfl, b.2 rfl⟩)
  · rw [if_neg he, if_neg he, zero_mul, zero_mul]

/-! ## 3. The product formula near a solution -/

/-- Two parts which cover a building, and whose intersection has the invariant of the marked sphere, have the marked sphere in common. -/
theorem Building.isSplit_of_inv (h : β.IsMarked) (ht : β.data.top = 0) {V₁ V₂ : Set β.dom.S} (h₁ : β.data.IsPart V₁ 0 0) (h₂ : β.data.IsPart V₂ 0 0) (hu : V₁ ∪ V₂ = univ) (hc : β.data.IsPart (V₁ ∩ V₂) 0 0) (hi : (Building.part hc).inv = sphereInv) : β.IsSplit h V₁ V₂ := by
  refine ⟨h₁, h₂, hu, ?_⟩
  have hA := agree_part hc
  have hr : range (Building.partIncl hc) = V₁ ∩ V₂ := β.dom.range_incl hc.clopen
  obtain ⟨x, hx, -, hx', -⟩ := exists_sphere_of_inv hi le_rfl (δ.δ 0).pos
  have hm : Building.partIncl hc x ∈ β.data.sphereMark := (hA.sphereMark x).2 ((Building.sphereMark_of_inv hi).superset hx)
  refine Subset.antisymm ?_ fun y hy => NodedSurface.mem_of_pieceOf_eq hc.clopen (node_of_isPart ht hc) ((pieceOf_eq_sphereIdx h hm).trans (Eq.symm hy)) (hr.subset ⟨x, rfl⟩)
  intro y hy
  obtain ⟨z, rfl⟩ := hr.superset hy
  rw [connSet_sphereIdx h hm]
  exact hA.emb.emb.continuous.image_connectedComponent_subset x ⟨z, hx'.superset (mem_univ z), rfl⟩

section Near

variable (hD : MarkedData R 𝒟₀ 𝒟₁ 𝒟) (hI : ∀ b, ¬ Position.Empty δ .block b → BlockInv R 𝒟 b)

include hD in
theorem MarkedData.isOpen_block (b : BClass H) : IsOpen (𝒟 (.block, b)).U := by
  let _ := markedDataKeys δ
  by_cases hb : DataKeys.IsEmpty (δ := δ) ((.block, b) : Position × BClass H)
  · rw [hD.data.empty _ hb]; exact isOpen_empty
  · exact (hD.data.good _ hb).isOpen_U

include hD hI in
/-- **Near a solution with one floor the value is the product over the components.** -/
theorem exists_nhds_isBlockProductFor (hβ : IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) β) (ht : β.data.top = 0) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ β ∈ N ∧ N ⊆ (𝒟 (.block, β.cls)).U ∧ ∀ (γ : Building H 3 (δ.δ 0).δ) (h : γ.IsMarked) (ht : γ.data.top = 0), buildingClass δ γ ∈ N → IsBlockProductFor 𝒟 (unionΛ (blockData 𝒟)) h ht := by
  obtain ⟨h3, hs⟩ := hD.isSolutionFor_iff.1 hβ
  have hb := hD.not_empty hs
  have hm := (hD.isMarked_of_mem hs.1).1
  have hp := (((hI _ hb).sols β hm ht 1 rfl).1 hs).2.2
  obtain ⟨W, w1, w2, w3⟩ := (hI _ hb).product
  obtain ⟨U, u1, u2, u3⟩ := exists_comp_near hm ht (N := fun i => (𝒟 (.block, (comp hm ht i).cls)).U) fun i hi => ⟨hD.isOpen_block _, (hp i hi).1⟩
  refine ⟨(W ∩ U) ∩ (𝒟 (.block, β.cls)).U, (w1.inter u1).inter (hD.isOpen_block _), ⟨⟨w2 β ⟨ht, _, hs, rfl⟩, u2⟩, hs.1⟩, inter_subset_right, fun γ h ht' hγ e => ?_⟩
  have hc := (hD.isMarked_of_mem hγ.2).2
  rw [unionΛ_formClass, hc, blockData_eq ((cls_marks β).trans h3)]
  refine w3 γ h ht' hγ.1.1 (fun j hj => ?_) e
  obtain ⟨κ, k1, k2⟩ := u3 γ h ht' hγ.1.2
  obtain ⟨i, rfl⟩ := κ.surjective j
  have h1 := k2 i fun h2 => hj (h2 ▸ k1)
  have h2 := (hD.isMarked_of_mem h1).2
  rw [h2]; exact h1

include hD hI in
/-- **The value at the buildings near `b₁ ⊔ b₂ ⊔ c` is the product of the values at the three parts**, for all coverings by parts which are near `b₁ ⊔ c`, `b₂ ⊔ c` and `c`. -/
theorem Building.IsSplit.exists_nhds_value {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) (hβ : IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) β) :
    ∃ N N₁ N₂ N₃ : Set (BldSpace δ), (IsOpen N ∧ buildingClass δ β ∈ N) ∧ (IsOpen N₁ ∧ buildingClass δ (Building.part hW.left) ∈ N₁) ∧ (IsOpen N₂ ∧ buildingClass δ (Building.part hW.right) ∈ N₂) ∧ (IsOpen N₃ ∧ buildingClass δ (Building.part (hW.isPart_inter ht)) ∈ N₃) ∧
      ∀ (γ : Building H 3 (δ.δ 0).δ) {V₁ V₂ : Set γ.dom.S} (h₁ : γ.data.IsPart V₁ 0 0) (h₂ : γ.data.IsPart V₂ 0 0) (hc : γ.data.IsPart (V₁ ∩ V₂) 0 0), V₁ ∪ V₂ = univ → buildingClass δ γ ∈ N → buildingClass δ (Building.part h₁) ∈ N₁ → buildingClass δ (Building.part h₂) ∈ N₂ → buildingClass δ (Building.part hc) ∈ N₃ →
        ∀ e : γ.Forms, unionΛ (blockData 𝒟) (formClass γ e) = unionΛ (blockData 𝒟) (formClass (Building.part h₁) (resPart h₁ e)) * unionΛ (blockData 𝒟) (formClass (Building.part h₂) (resPart h₂ e)) * unionΛ (blockData 𝒟) (formClass (Building.part hc) (resPart hc e)) := by
  have hS := fun b hb => (hI b hb).sols
  obtain ⟨g₁, g₂⟩ := (hW.isSolutionFor_iff hD hS ht).1 hβ
  have g₃ := hW.isSolutionFor_inter hD hS ht hβ
  obtain ⟨N, a1, a2, a3, a4⟩ := exists_nhds_isBlockProductFor hD hI hβ ht
  obtain ⟨N₁, b1, b2, b3, b4⟩ := exists_nhds_isBlockProductFor hD hI g₁ (Nat.sub_self _)
  obtain ⟨N₂, c1, c2, c3, c4⟩ := exists_nhds_isBlockProductFor hD hI g₂ (Nat.sub_self _)
  have hi : (Building.part (hW.isPart_inter ht)).inv = sphereInv := by
    refine (BuildingData.inv_restrict (hW.isPart_inter ht) le_rfl (δ.δ 0).pos).trans ?_
    rw [hW.inter]; exact slab_sphereIdx h ht
  refine ⟨N ∩ {z | SFT.floors δ z ≤ 0}, N₁, N₂, (𝒟 (.block, (Building.part (hW.isPart_inter ht)).cls)).U, ⟨a1.inter (isOpen_floors_le 0), a2, (floors_buildingClass β).trans_le ht.le⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨hD.isOpen_block _, (hD.isSolutionFor_iff.1 g₃).2.1⟩, fun γ V₁ V₂ h₁ h₂ hc hu m m₁ m₂ m₃ e => ?_⟩
  have hγ := (hD.isMarked_of_mem (a3 m.1)).1
  have ht' : γ.data.top = 0 := Nat.le_zero.1 ((floors_buildingClass γ).symm.trans_le m.2)
  have hi' : (Building.part hc).inv = sphereInv := by rw [← Building.inv_cls, (hD.isMarked_of_mem m₃).2, Building.inv_cls, hi]
  have hV := isSplit_of_inv hγ ht' h₁ h₂ hu hc hi'
  have k₁ := isMarked_part hγ ht' h₁ hV.mark_left
  have k₂ := isMarked_part hγ ht' h₂ hV.mark_right
  exact hV.value_eq hD ht' k₁ k₂ (mem_iUnion.2 ⟨_, by rw [blockData_eq ((cls_marks _).trans (hD.isSolutionFor_iff.1 g₃).1)]; exact m₃⟩) (a4 γ hγ ht' m.1) (b4 _ k₁ (Nat.sub_self _) m₁) (c4 _ k₂ (Nat.sub_self _) m₂) e

end Near

end SFT

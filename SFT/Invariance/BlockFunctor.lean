import SFT.Invariance.BlockCompact
import SFT.Invariance.SphereReplace

/-!
# The product functor of the parts of a block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 16 and 18.

Let `b` be a class of buildings with a marked sphere `c`, and let the data for the earlier keys be given. A building `α = b₁ ⊔ … ⊔ b_k ⊔ c` with one floor has the parts `b_i ⊔ c`.

* `exists_iso_comps`: an isomorphism of buildings gives isomorphisms of the parts `b_i ⊔ c`, compatible with the restrictions of forms.
* **`exists_blockΛ`**: there is a functor on the pairs (building, form) which is, at all buildings with one floor, the product of the values at the parts.
* `blockU 𝒟 b`: the buildings with one floor in the class `b` whose parts lie in the sets `U` of their keys. **`isOpen_blockU`**: it is open, if the parts depend continuously on the building.
* **`isOver_blockΛ`**: the product is a multisection over `blockU 𝒟 b`, if products of multisections are multisections.
* **`exists_form_iff_isBlockSol`**: over `blockU 𝒟 b` the solutions of the product are the buildings all of whose parts are solutions.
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

/-! ## 1. The parts of isomorphic buildings -/

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ}

/-- **An isomorphism of buildings gives isomorphisms of the parts `b_i ⊔ c`**, and the restrictions of forms correspond. -/
theorem exists_iso_comps (h : α.IsMarked) (ht : α.data.top = 0) (h' : β.IsMarked) (ht' : β.data.top = 0) (f : Iso α β) :
    ∃ κ : α.dom.PieceIdx ≃ β.dom.PieceIdx, κ (sphereIdx h) = sphereIdx h' ∧ ∀ i, ∃ g : Iso (comp h ht i) (comp h' ht' (κ i)), ∀ e : α.Forms, g.actCLE (resComp h ht i e) = resComp h' ht' (κ i) (f.actCLE e) := by
  have hx : ∀ i : α.dom.PieceIdx, ∃ x, α.dom.pieceOf x = i := α.exists_pieceOf
  choose x hx using hx
  let F : α.dom.PieceIdx → β.dom.PieceIdx := fun i => β.dom.pieceOf (f.φ.φ (x i))
  have hF : ∀ y, F (α.dom.pieceOf y) = β.dom.pieceOf (f.φ.φ y) := fun y => (pieceOf_iso f.φ _ _).2 (hx _)
  have h1 : Injective F := fun i j hij => by rw [← hx i, ← hx j]; exact (pieceOf_iso f.φ _ _).1 hij
  have h2 : Surjective F := fun j => by
    obtain ⟨y, rfl⟩ := β.exists_pieceOf j
    obtain ⟨z, rfl⟩ := f.φ.surjective y
    exact ⟨_, hF z⟩
  have hs : F (sphereIdx h) = sphereIdx h' := (pieceOf_iso_eq_sphereIdx h h' f _).2 (hx _)
  have hB : Bijective F := ⟨h1, h2⟩
  refine ⟨Equiv.ofBijective F hB, hs, fun i => ?_⟩
  change ∃ g : Iso (comp h ht i) (comp h' ht' (F i)), ∀ e : α.Forms, g.actCLE (resComp h ht i e) = resComp h' ht' (F i) (f.actCLE e)
  have hr : (fun y => f.φ.φ (compIncl h ht i y)) '' univ = range (compIncl h' ht' (F i)) := by
    rw [image_univ, range_comp' f.φ.φ, range_compIncl, range_compIncl]
    ext z
    obtain ⟨y, rfl⟩ := f.φ.surjective z
    rw [f.φ.injective.mem_set_image]
    change α.dom.pieceOf y = i ∨ α.dom.pieceOf y = sphereIdx h ↔ β.dom.pieceOf (f.φ.φ y) = F i ∨ β.dom.pieceOf (f.φ.φ y) = sphereIdx h'
    rw [← hF, ← hs, h1.eq_iff, h1.eq_iff]
  have hA := agree_part (isPart_withSphere h ht i)
  have hA' := agree_part (isPart_withSphere h' ht' (F i))
  let g : Iso (comp h ht i) (comp h' ht' (F i)) := isoOfAgree hA hA' f hr
  have hg : ∀ y, compIncl h' ht' (F i) (g.φ.φ y) = f.φ.φ (compIncl h ht i y) := isoOfAgree_apply hA hA' f hr
  refine ⟨g, fun e => Forms.ext_eval fun z v => ?_⟩
  obtain ⟨y, rfl⟩ := g.φ.surjective z
  obtain ⟨w, rfl⟩ : ∃ w, g.φ.D y w = v := ⟨_, g.φ.D_apply_symm y v⟩
  have hi : ∀ v, tm _ _ (compIncl h ht i) y v = v := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl α.dom (isPart_withSphere h ht i).clopen y)
  have hi' : ∀ z v, tm _ _ (compIncl h' ht' (F i)) z v = v := fun z v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl β.dom (isPart_withSphere h' ht' (F i)).clopen z)
  have h3 : ∀ k : (comp h ht i).dom.S → β.dom.S, k = (fun y => f.φ.φ (compIncl h ht i y)) → tm (comp h ht i).dom β.dom k y w = f.φ.D (compIncl h ht i y) w := by
    rintro _ rfl
    exact ((NodedSurface.isEmb_iso f.φ).tm_comp hA.emb y w).trans (congrArg (f.φ.D _) (hi w))
  have h4 : g.φ.D y w = f.φ.D (compIncl h ht i y) w := by
    rw [← h3 _ (funext hg)]
    exact ((hi' _ _).symm.trans (hA'.emb.tm_comp (NodedSurface.isEmb_iso g.φ) y w).symm)
  have h5 : ∀ {γ γ' : Building H 3 (δ.δ 0).δ} (k : Iso γ γ') (e : γ.Forms) (y : γ.dom.S) (w : E2), (k.actCLE e).eval (k.φ.φ y) (k.φ.D y w) = e.eval y w := fun k e y w => k.act_apply_φ e.down y w
  refine (h5 g _ y w).trans ((resPart_eval _ e y w).trans (Eq.symm ((resPart_eval _ (f.actCLE e) _ _).trans ?_)))
  rw [h4]
  exact (congrArg (fun z => (f.actCLE e).eval z _) (hg y)).trans (h5 f e _ w)

end Building

/-! ## 2. The product functor -/

section Functor

variable {𝒟 : Position × BClass H → ClassData δ}

local instance pieceIdxFintype' (X : NodedSurface) : Fintype X.PieceIdx := Fintype.ofFinite _

open Classical in
/-- The product of the values at the parts `b_i ⊔ c`. -/
def blockValue (𝒟 : Position × BClass H → ClassData δ) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (e : α.Forms) : ℚ≥0 :=
  if SphereZero e then ∏ i : {i : α.dom.PieceIdx // i ≠ sphereIdx h}, (𝒟 (.block, (comp h ht i.1).cls)).Λ (formClass (comp h ht i.1) (resComp h ht i.1 e)) else 0

theorem sphereZero_iso_iff {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) {e : α.Forms} : SphereZero (f.actCLE e) ↔ SphereZero e :=
  ⟨fun h => by have h1 := h.iso f.symm; rwa [actCLE_symm] at h1, fun h => h.iso f⟩

/-- The product does not change under isomorphisms. -/
theorem blockValue_iso {α β : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (h' : β.IsMarked) (ht' : β.data.top = 0) (f : Iso α β) (e : α.Forms) : blockValue 𝒟 h' ht' (f.actCLE e) = blockValue 𝒟 h ht e := by
  classical
  obtain ⟨κ, h1, h2⟩ := exists_iso_comps h ht h' ht' f
  unfold blockValue
  refine if_congr (sphereZero_iso_iff f) (Eq.symm ?_) rfl
  refine Fintype.prod_equiv (κ.subtypeEquiv fun i => by rw [← h1, κ.injective.ne_iff]) _ _ fun i => ?_
  obtain ⟨g, hg⟩ := h2 i.1
  change _ = (𝒟 (.block, (comp h' ht' (κ i.1)).cls)).Λ (formClass (comp h' ht' (κ i.1)) (resComp h' ht' (κ i.1) (f.actCLE e)))
  rw [← hg, formClass_iso, cls_eq_of_iso g]

variable (𝒟) in
open Classical in
/-- **The product functor**: at the buildings with one floor and a marked sphere it is the product of the values at the parts `b_i ⊔ c`. -/
def blockΛ (z : FormSpace δ) : ℚ≥0 :=
  if hz : ∃ (α : Building H 3 (δ.δ 0).δ) (_ : α.IsMarked) (_ : α.data.top = 0) (e : α.Forms), formClass α e = z then blockValue 𝒟 hz.choose_spec.choose hz.choose_spec.choose_spec.choose hz.choose_spec.choose_spec.choose_spec.choose else 0

theorem isBlockProductFor_blockΛ (𝒟 : Position × BClass H → ClassData δ) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) : IsBlockProductFor 𝒟 (blockΛ 𝒟) h ht := fun e => by
  have hz : ∃ (β : Building H 3 (δ.δ 0).δ) (_ : β.IsMarked) (_ : β.data.top = 0) (e' : β.Forms), formClass β e' = formClass α e := ⟨α, h, ht, e, rfl⟩
  change blockΛ 𝒟 _ = blockValue 𝒟 h ht e
  rw [blockΛ, dif_pos hz]
  obtain ⟨f, hf⟩ := Building.exists_iso_of_π_pair (e := hz.choose_spec.choose_spec.choose_spec.choose.down) (e' := e.down) hz.choose_spec.choose_spec.choose_spec.choose_spec
  have h2 : f.actCLE hz.choose_spec.choose_spec.choose_spec.choose = e := ULift.ext _ _ hf
  rw [← blockValue_iso _ _ h ht f, h2]

/-- **There is a functor which is the product of the values at the parts**, at all buildings with one floor. -/
theorem exists_blockΛ (𝒟 : Position × BClass H → ClassData δ) : ∃ Λ : FormSpace δ → ℚ≥0, ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), IsBlockProductFor 𝒟 Λ h ht := ⟨blockΛ 𝒟, fun _ h ht => isBlockProductFor_blockΛ 𝒟 h ht⟩

/-! ## 3. The buildings all of whose parts lie in the sets of their keys -/

/-- The buildings with one floor in the class `b` whose parts `b_i ⊔ c` lie in the sets `U` of their keys. -/
def blockU (𝒟 : Position × BClass H → ClassData δ) (b : BClass H) : Set (BldSpace δ) :=
  {z | ∃ α : Building H 3 (δ.δ 0).δ, ∃ (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α = z ∧ α.cls = b ∧ ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).U}

/-- Membership in `blockU` for a given building. -/
theorem mem_blockU {b : BClass H} {α : Building H 3 (δ.δ 0).δ} : buildingClass δ α ∈ blockU 𝒟 b ↔ ∃ (h : α.IsMarked) (ht : α.data.top = 0), α.cls = b ∧ ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).U := by
  refine ⟨fun ⟨β, h, ht, h1, h2, h3⟩ => ?_, fun ⟨h, ht, h1, h2⟩ => ⟨α, h, ht, rfl, h1, h2⟩⟩
  obtain ⟨f⟩ := buildingClass_eq.1 h1
  have h' : α.IsMarked := h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have ht' : α.data.top = 0 := f.top.trans ht
  obtain ⟨κ, h4, h5⟩ := exists_iso_comps h ht h' ht' f
  refine ⟨h', ht', (cls_eq_of_iso f).trans h2, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ := κ.surjective i
  obtain ⟨g, -⟩ := h5 i
  rw [← buildingClass_eq.2 ⟨g⟩, cls_eq_of_iso g]
  exact h3 i fun h6 => hi (h6 ▸ h4)

attribute [local instance] markedDataKeys

variable {R : CRRep δ} {b : BClass H}

/-- The buildings which belong to the key `(block, b)` are an open set. -/
theorem isOpen_memSet_block (b : BClass H) : ∃ M : Set (BldSpace δ), IsOpen M ∧ ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β ∈ M ↔ Position.Mem .block b β := by
  let K := markedDataKeys δ
  exact ⟨K.memSet (.block, b), (K.isClopen_memSet (.block, b)).isOpen, fun β => K.mem_memSet (.block, b) β⟩

/-- The buildings of `blockU 𝒟 b` belong to the key `(block, b)`. -/
theorem mem_of_mem_blockU {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∈ blockU 𝒟 b) : Position.Mem .block b α :=
  let ⟨h, _, h1, _⟩ := mem_blockU.1 hα; ⟨fun _ => h, h1⟩

/-- The keys of the parts are earlier, if the parts lie in the sets of their keys and there is not exactly one component besides the sphere. -/
theorem lt_of_mem_blockU (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hb : Multiset.card b.1.1 ≠ 2) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (hα : α.cls = b)
    (hU : ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).U) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) :
    ¬ Position.Empty δ .block (comp h ht i).cls ∧ DataKeys.Lt δ ((.block, (comp h ht i).cls) : Position × BClass H) (.block, b) := by
  have h1 : ∀ i, i ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht i).cls := fun i hi h2 => by
    have h3 := hU i hi
    have h4 : 𝒟 (.block, (comp h ht i).cls) = ClassData.empty := h𝒟.1 (.block, _) h2
    rw [h4] at h3
    exact h3
  refine ⟨h1 i hi, ?_⟩
  obtain ⟨j, hj, hij⟩ : ∃ j, j ≠ sphereIdx h ∧ i ≠ j := by
    by_contra h2
    push Not at h2
    refine hb ?_
    rw [← hα]
    have h3 : Multiset.card α.cls.1.1 = Nat.card α.dom.PieceIdx := by rw [← card_type_eq]; rfl
    rw [h3, Nat.card_eq_two_iff]
    exact ⟨i, sphereIdx h, hi, eq_univ_of_forall fun j => (Classical.em (j = sphereIdx h)).symm.imp (fun h4 => (h2 j h4).symm) id⟩
  subst hα
  exact comp_key_lt hc h ht h1 hi hj hij

/-- **`blockU 𝒟 b` is open**, by the continuity `hcomp` of the parts `b_i ⊔ c`. -/
theorem isOpen_blockU (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hb : Multiset.card b.1.1 ≠ 2)
    (hcomp : ∀ {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) {N : α.dom.PieceIdx → Set (BldSpace δ)}, (∀ i, i ≠ sphereIdx h → IsOpen (N i) ∧ buildingClass δ (comp h ht i) ∈ N i) →
      ∃ U : Set (BldSpace δ), IsOpen U ∧ buildingClass δ α ∈ U ∧ ∀ (β : Building H 3 (δ.δ 0).δ) (h' : β.IsMarked) (ht' : β.data.top = 0), buildingClass δ β ∈ U →
        ∃ κ : α.dom.PieceIdx ≃ β.dom.PieceIdx, κ (sphereIdx h) = sphereIdx h' ∧ ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h' ht' (κ i)) ∈ N i) :
    IsOpen (blockU 𝒟 b) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  obtain ⟨α, h, ht, rfl, h1, h2⟩ := hz
  have hg : ∀ i, i ≠ sphereIdx h → IsGood R stdRho 𝒟 ((.block, (comp h ht i).cls) : Position × BClass H) := fun i hi =>
    let ⟨h3, h4⟩ := lt_of_mem_blockU hc h𝒟 hb h ht h1 h2 hi; h𝒟.2 _ h3 h4
  obtain ⟨U, h3, h4, h5⟩ := hcomp h ht (N := fun i => (𝒟 (.block, (comp h ht i).cls)).U) fun i hi => ⟨(hg i hi).isOpen_U, h2 i hi⟩
  obtain ⟨M, hM, hM'⟩ := isOpen_memSet_block (δ := δ) b
  filter_upwards [h3.mem_nhds h4, (isOpen_floors_le (δ := δ) 0).mem_nhds (show floors δ (buildingClass δ α) ≤ 0 from (floors_buildingClass α).trans_le ht.le),
    hM.mem_nhds ((hM' α).2 (mem_of_mem_blockU (𝒟 := 𝒟) (mem_blockU.2 ⟨h, ht, h1, h2⟩)))] with z h6 h7 h8
  obtain ⟨β, rfl⟩ := exists_buildingClass z
  have h9 : Position.Mem .block b β := (hM' β).1 h8
  have ht' : β.data.top = 0 := Nat.le_zero.1 h7
  obtain ⟨κ, h10, h11⟩ := h5 β (h9.1 rfl) ht' h6
  refine mem_blockU.2 ⟨h9.1 rfl, ht', h9.2, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ := κ.surjective i
  have hi' : i ≠ sphereIdx h := fun h12 => hi (h12 ▸ h10)
  have h12 := h11 i hi'
  have h13 : Position.Mem .block (comp h ht i).cls (comp (h9.1 rfl) ht' (κ i)) := (markedDataKeys δ).mem_memSet (.block, _) _ |>.1 ((hg i hi').sub_class ((hg i hi').sub h12))
  rw [h13.2]
  exact h12

/-- **The product is a multisection over `blockU 𝒟 b`** without perturbation on the marked sphere, by the theorem `hprod` on products of multisections. -/
theorem isOver_blockΛ (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2) (hU : IsOpen (blockU 𝒟 b))
    (hprod : ∀ (𝒟 : Position × BClass H → ClassData δ) {𝒰 : Set (BldSpace δ)}, IsOpen 𝒰 → ∀ {Λ : FormSpace δ → ℚ≥0}, (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → α.IsMarked ∧ α.data.top = 0) →
      (∀ b, IsOpen (𝒟 (.block, b)).Up ∧ (sphereClass R).IsOver (R.over (𝒟 (.block, b)).Up) (pullΛ R (𝒟 (.block, b)).Λ)) →
      (∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ 𝒰 → (∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up) ∧ IsBlockProductFor 𝒟 Λ h ht) →
      (sphereClass R).IsOver (R.over 𝒰) (pullΛ R Λ))
    {Λ : FormSpace δ → ℚ≥0} (hΛ : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ blockU 𝒟 b → IsBlockProductFor 𝒟 Λ h ht) :
    (sphereClass R).IsOver (R.over (blockU 𝒟 b)) (pullΛ R Λ) := by
  classical
  -- the data which are empty at all keys which are not earlier
  let 𝒟' : Position × BClass H → ClassData δ := fun a => if ¬ Position.Empty δ a.1 a.2 ∧ DataKeys.Lt δ a ((.block, b) : Position × BClass H) then ⟨(𝒟 a).U, (𝒟 a).U, (𝒟 a).Λ, (𝒟 a).d⟩ else ClassData.empty
  refine hprod 𝒟' hU (fun α hα => ?_) (fun b' => ?_) fun α h ht hα => ?_
  · obtain ⟨h, ht, -⟩ := mem_blockU.1 hα
    exact ⟨h, ht⟩
  · by_cases h1 : ¬ Position.Empty δ .block b' ∧ DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b)
    · have hg := h𝒟.2 _ h1.1 h1.2
      rw [show 𝒟' (.block, b') = ⟨(𝒟 (.block, b')).U, (𝒟 (.block, b')).U, (𝒟 (.block, b')).Λ, (𝒟 (.block, b')).d⟩ from if_pos h1]
      exact ⟨hg.isOpen_U, (hinv b' h1.1 h1.2).isOver.mono fun x hx => hg.sub hx⟩
    · rw [show 𝒟' (.block, b') = ClassData.empty from if_neg h1]
      exact ⟨isOpen_empty, isWFunctorOn_pullΛ R _ _, fun _ h => h.elim⟩
  · obtain ⟨_, _, h1, h2⟩ := mem_blockU.1 hα
    have h3 : ∀ i, i ≠ sphereIdx h → 𝒟' (.block, (comp h ht i).cls) = ⟨(𝒟 (.block, (comp h ht i).cls)).U, (𝒟 (.block, (comp h ht i).cls)).U, (𝒟 (.block, (comp h ht i).cls)).Λ, (𝒟 (.block, (comp h ht i).cls)).d⟩ := fun i hi => if_pos (lt_of_mem_blockU hc h𝒟 hb h ht h1 h2 hi)
    refine ⟨fun i hi => by rw [h3 i hi]; exact h2 i hi, fun e => ?_⟩
    rw [hΛ α h ht hα e]
    refine if_congr Iff.rfl (Finset.prod_congr rfl fun i _ => ?_) rfl
    rw [h3 i.1 i.2]

/-- **Over every object of its domain a multisection has a form of positive weight.** -/
theorem exists_form_pos {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hΛ : (sphereClass R).IsOver (R.over 𝒰) (pullΛ R Λ)) {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∈ 𝒰) : ∃ e : α.Forms, 0 < Λ (formClass α e) := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
  obtain ⟨w, hw⟩ := HasRepNear.exists_pos ((sphereClass R).hasRepNear (hΛ.2 x (show R.g x ∈ 𝒰 by rw [hx]; exact hα)))
  refine ⟨f.actCLE (Forms.up _ (T.form x w)), ?_⟩
  rw [formClass_iso]
  exact (pullΛ_form (Λ := Λ) T.mem w) ▸ hw

/-- **The solutions of the product over `blockU 𝒟 b`** are the buildings all of whose parts are solutions. -/
theorem exists_form_iff_isBlockSol {Λ : FormSpace δ → ℚ≥0} (hΛ : (sphereClass R).IsOver (R.over (blockU 𝒟 b)) (pullΛ R Λ))
    {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (hα : buildingClass δ α ∈ blockU 𝒟 b) (hp : IsBlockProductFor 𝒟 Λ h ht) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e) ↔ IsBlockSol 𝒟 h ht s := by
  classical
  obtain ⟨_, _, -, h2⟩ := mem_blockU.1 hα
  -- a form of positive weight is `0` on the sphere and has positive weight at the parts
  have key : ∀ e : α.Forms, 0 < Λ (formClass α e) ↔ SphereZero e ∧ ∀ i, i ≠ sphereIdx h → 0 < (𝒟 (.block, (comp h ht i).cls)).Λ (formClass (comp h ht i) (resComp h ht i e)) := fun e => by
    rw [hp e]
    by_cases hz : SphereZero e
    · rw [if_pos hz, CanonicallyOrderedAdd.prod_pos]
      exact ⟨fun h3 => ⟨hz, fun i hi => h3 ⟨i, hi⟩ (Finset.mem_univ _)⟩, fun h3 i _ => h3.2 i.1 i.2⟩
    · rw [if_neg hz]
      exact ⟨fun h3 => absurd h3 (lt_irrefl _), fun h3 => absurd h3.1 hz⟩
  have hres : ∀ i (e : α.Forms), α.cr = s • e → (comp h ht i).cr = s • resComp h ht i e := fun i e he => by
    rw [← resPart_cr (isPart_withSphere h ht i), he]
    exact Forms.ext_eval fun y v => (resPart_eval _ _ y v).trans (congrArg (s • ·) (resPart_eval _ e y v)).symm
  constructor
  · rintro ⟨e, he, hcr⟩
    obtain ⟨h3, h4⟩ := (key e).1 he
    refine ⟨hs, hcr ▸ h3.smul s, fun i hi => ?_⟩
    exact ClassData.mem_sols.2 ⟨h2 i hi, hs, _, h4 i hi, hres i e hcr⟩
  · rintro ⟨-, h3, h4⟩
    rcases eq_or_ne s 0 with rfl | h0
    · obtain ⟨e, he⟩ := exists_form_pos hΛ hα
      refine ⟨e, he, ?_⟩
      rw [zero_smul]
      refine Forms.ext_eval fun x v => ?_
      by_cases hx : α.dom.pieceOf x = sphereIdx h
      · exact congrArg (fun L : E2 →L[ℝ] _ => L v) ((sphereZero_iff_connSet h).1 h3 x hx)
      · obtain ⟨-, -, e', -, h5⟩ := ClassData.mem_sols.1 (h4 _ hx)
        obtain ⟨y, hy⟩ := (range_compIncl h ht (α.dom.pieceOf x)).superset (Or.inl rfl)
        have h6 := resPart_eval (isPart_withSphere h ht (α.dom.pieceOf x)) α.cr y v
        rw [resPart_cr, h5, zero_smul] at h6
        rw [show x = compIncl h ht (α.dom.pieceOf x) y from hy.symm]
        exact h6.symm
    · refine ⟨s⁻¹ • α.cr, (key _).2 ⟨h3.smul _, fun i hi => ?_⟩, (smul_inv_smul₀ h0 _).symm⟩
      obtain ⟨-, -, e', h5, h6⟩ := ClassData.mem_sols.1 (h4 i hi)
      have h7 : resComp h ht i (s⁻¹ • α.cr) = e' := by
        refine (Forms.ext_eval fun y v => (resPart_eval _ _ y v).trans (congrArg (s⁻¹ • ·) (resPart_eval _ α.cr y v)).symm : resComp h ht i (s⁻¹ • α.cr) = s⁻¹ • resComp h ht i α.cr).trans ?_
        exact (congrArg (s⁻¹ • ·) ((resPart_cr _).trans h6)).trans (inv_smul_smul₀ h0 e')
      rw [h7]; exact h5

end Functor

end SFT

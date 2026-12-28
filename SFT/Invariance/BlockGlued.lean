import SFT.Invariance.BlockFunctor
import SFT.Invariance.SphereCollar
import SFT.Invariance.SphereCompSet
import SFT.Perturbation.CoherentDiscsGlue

/-!
# The functor and the discs of a block, near the products of solutions and near the blocks of solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 16 and 18.

Let `b` be a class of buildings with a marked sphere, and let the data for the earlier keys be given. Near the products of solutions with several floors the functor is given by the collar formula, and near the blocks with one floor it is the product of the values at the parts `b_i ⊔ c`. The two agree where both are defined.

* `isDiscField_of_local`: a family of discs which agrees locally with fields of discs is a field of discs.
* `DiscAlong.unique`: the discs of the parts determine those of the building.
* **`exists_block_glued`**: there are an open set `V₀`, a functor `Λ₀` and a field of discs `d`, whose solutions are the blocks of solutions and the products of solutions, with the collar formula and coherent discs near the latter, and the product formula near the former.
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

/-! ## 1. Fields of discs given locally -/

/-- The buildings near which the family `d` agrees with a field of discs. -/
def localDiscSet (d : DiscFam δ) : Set (Building H 3 (δ.δ 0).δ) :=
  {α | ∃ (W : Set (Building H 3 (δ.δ 0).δ)) (d₁ : DiscFam δ) (O : Set (BldSpace δ)), IsDiscField W d₁ ∧ α ∈ W ∧ IsOpen O ∧ buildingClass δ α ∈ O ∧ ∀ β ∈ W, buildingClass δ β ∈ O → AgreeAt d d₁ β}

/-- **A family of discs which agrees locally with fields of discs is a field of discs.** -/
theorem isDiscField_of_local (R : CRRep δ) (d : DiscFam δ) : IsDiscField (localDiscSet d) d := by
  have hnear : ∀ {W : Set (Building H 3 (δ.δ 0).δ)} {d₁ : DiscFam δ} {O : Set (BldSpace δ)}, IsDiscField W d₁ → IsOpen O → ∀ X : ChartData δ, X.glued X.center X.center_mem ∈ W → buildingClass δ (X.glued X.center X.center_mem) ∈ O →
      ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, X.glued p hp ∈ W ∧ buildingClass δ (X.glued p hp) ∈ O := fun hd hO X h1 h2 => by
    filter_upwards [hd.near X h1, (isLevelOpen_buildingClass R hO).near X h2] with p a b hp
    exact ⟨a hp, b hp⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro α β ⟨f⟩ ⟨W, d₁, O, h1, h2, h3, h4, h5⟩
    exact ⟨W, d₁, O, h1, h1.invariant _ _ ⟨f⟩ h2, h3, buildingClass_eq.2 ⟨f⟩ ▸ h4, h5⟩
  · rintro X ⟨W, d₁, O, h1, h2, h3, h4, h5⟩
    filter_upwards [hnear h1 h3 X h2 h4] with p a hp
    exact ⟨W, d₁, O, h1, (a hp).1, h3, (a hp).2, h5⟩
  · rintro α β Φ ⟨W, d₁, O, h1, h2, h3, h4, h5⟩ ζ hζ
    have h6 : β ∈ W := h1.invariant _ _ ⟨Φ⟩ h2
    rw [h5 β h6 (buildingClass_eq.2 ⟨Φ⟩ ▸ h4) _ ((Φ.mem_free ζ).2 hζ), h5 α h2 h4 ζ hζ]
    exact h1.natural _ _ Φ h2 ζ hζ
  · rintro X ⟨W, d₁, O, h1, h2, h3, h4, h5⟩ z hz
    refine (h1.form X h2 z hz).congr_near ?_
    filter_upwards [hnear h1 h3 X h2 h4] with p a hp
    exact h5 _ (a hp).1 (a hp).2

/-- **A class of coordinates of a part determines the class of the building.** -/
theorem DiscAlong.unique {X Y : NodedSurface} {ι : X.S → Y.S} (hι : IsOpenMap ι) {x : X.S} {d : Perturbation.DiscAt X x} {d₁ d₂ : Perturbation.DiscAt Y (ι x)} (h₁ : DiscAlong ι x d d₁) (h₂ : DiscAlong ι x d d₂) : d₁ = d₂ := by
  obtain ⟨k₁, l₁, a1, a2, a3⟩ := h₁
  obtain ⟨k₂, l₂, b1, b2, b3⟩ := h₂
  obtain ⟨c, hc, h1⟩ := Perturbation.DiscAt.mk_eq.1 (a1.symm.trans b1)
  rw [a2, b2]
  refine Perturbation.DiscAt.mk_eq.2 ⟨c, hc, hι.nhds_le x ?_⟩
  change ∀ᶠ y in 𝓝 x, l₁.1 (ι y) = c * l₂.1 (ι y)
  filter_upwards [a3, b3, h1] with y e1 e2 e3
  rw [e1, e2, e3]

/-- **Two families of discs which are given by the parts `b_i ⊔ c` agree** at all free punctures. -/
theorem IsBlockDiscsFor.agree {𝒟 : Position × BClass H → ClassData δ} {d₁ d₂ : DiscFam δ} {α : Building H 3 (δ.δ 0).δ} {h : α.IsMarked} {ht : α.data.top = 0} (h₁ : IsBlockDiscsFor 𝒟 d₁ h ht) (h₂ : IsBlockDiscsFor 𝒟 d₂ h ht) : AgreeAt d₁ d₂ α := fun ζ hζ => by
  have hA := agree_part (isPart_withSphere h ht (α.dom.pieceOf ζ))
  have hi : α.dom.pieceOf ζ ≠ sphereIdx h := fun h1 => h.notMem_punct ((mem_sphereSet_iff h).2 h1) (hζ.symm.imp Or.inl Or.inl)
  obtain ⟨x, hx⟩ := (range_compIncl h ht (α.dom.pieceOf ζ)).superset (Or.inl rfl)
  have hf : ∀ a b, ¬ (comp h ht (α.dom.pieceOf ζ)).data.IsIface a b := ((comp h ht (α.dom.pieceOf ζ)).isBuilding.isFlat (top_comp h ht _)).not_isIface
  have hx' : x ∈ (comp h ht (α.dom.pieceOf ζ)).data.neg ∪ (comp h ht (α.dom.pieceOf ζ)).data.pos := by
    rcases hζ with h1 | h1
    · exact Or.inl (((hA.neg x).1 (show compIncl h ht _ x ∈ α.data.negAll by rw [hx]; exact Or.inl h1)).resolve_right fun ⟨w, hw⟩ => hf _ _ hw)
    · exact Or.inr (((hA.pos x).1 (show compIncl h ht _ x ∈ α.data.posAll by rw [hx]; exact Or.inl h1)).resolve_right fun ⟨w, hw⟩ => hf _ _ hw)
  have key := DiscAlong.unique hA.emb.emb.isOpenMap (h₁ _ hi x hx') (h₂ _ hi x hx')
  have e : ∀ z, z = ζ → d₁ α z = d₂ α z → d₁ α ζ = d₂ α ζ := by rintro _ rfl h; exact h
  exact e _ hx key

/-! ## 2. The gluing -/

/-- Membership in `blockSols` for a given building. -/
theorem mem_blockSols {𝒟 : Position × BClass H → ClassData δ} {b : BClass H} {α : Building H 3 (δ.δ 0).δ} {s : ℝ} : (buildingClass δ α, s) ∈ blockSols 𝒟 b ↔ α.cls = b ∧ ∃ (h : α.IsMarked) (ht : α.data.top = 0), IsBlockSol 𝒟 h ht s := by
  refine ⟨fun ⟨β, h, ht, h1, h2, h3⟩ => ?_, fun ⟨h1, h, ht, h2⟩ => ⟨α, h, ht, rfl, h1, h2⟩⟩
  obtain ⟨f⟩ := buildingClass_eq.1 h1
  have h' : α.IsMarked := h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have ht' : α.data.top = 0 := f.top.trans ht
  obtain ⟨κ, h4, h5⟩ := exists_iso_comps h ht h' ht' f
  refine ⟨(cls_eq_of_iso f).trans h2, h', ht', h3.1, actCLE_cr f ▸ h3.2.1.iso f, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ := κ.surjective i
  obtain ⟨g, -⟩ := h5 i
  rw [← buildingClass_eq.2 ⟨g⟩, cls_eq_of_iso g]
  exact h3.2.2 i fun h6 => hi (h6 ▸ h4)

attribute [local instance] markedDataKeys

variable {R : CRRep δ} {𝒟 : Position × BClass H → ClassData δ} {b : BClass H}

/-- The data of the earlier keys do not perturb on the marked sphere. -/
theorem sphereZero_of_earlier (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (b' : BClass H) (hlt : DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b)) {β : Building H 3 (δ.δ 0).δ} (hβ : buildingClass δ β ∈ (𝒟 (.block, b')).Up) (e : β.Forms) (he : 0 < (𝒟 (.block, b')).Λ (formClass β e)) : SphereZero e := by
  have h1 : ¬ Position.Empty δ .block b' := fun h1 => by
    have h2 : 𝒟 (.block, b') = ClassData.empty := h𝒟.1 (.block, _) h1
    rw [h2] at hβ
    exact hβ
  have hg := h𝒟.2 (.block, b') h1 hlt
  have hm : Position.Mem .block b' β := (markedDataKeys δ).mem_memSet (.block, _) _ |>.1 (hg.sub_class hβ)
  exact ((sphereClass_isOver_iff hg.isOpen_Up).1 (hinv b' h1 hlt).isOver).2 β hβ (hm.1 rfl) e he

/-- **The gluing.** Let the product of the values at the parts be a multisection over the open set `blockU 𝒟 b` (`hU`, `hΛ`), and let the discs of the parts form a field of discs near the blocks of solutions (`hfield`). Near every product of solutions `p` let a functor with the collar formula be the product of the values at the parts (`hcol`), let its solutions with one floor be blocks of solutions (`hsol`), and let coherent discs be those of the parts near the blocks of solutions (`hdisc`). Then there are an open set `V₀`, a functor `Λ₀` and a field of discs `d` whose solutions are the blocks of solutions and the products of solutions, with the collar formula and coherent discs at the products of solutions, and with the product formula and the discs of the parts near the blocks of solutions. -/
theorem exists_block_glued (hn : 2 ≤ n) (I : StepStatements (Position × BClass H) R) (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2)
    (hU : IsOpen (blockU 𝒟 b)) (hΛ : (sphereClass R).IsOver (R.over (blockU 𝒟 b)) (pullΛ R (blockΛ 𝒟)))
    (hcol : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) → ∀ Λ : FormSpace δ → ℚ≥0, IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ →
      ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ p ∈ N ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ N → PartsMem 𝒟 h ht → IsBlockProductFor 𝒟 Λ h ht)
    (hsol : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) → ∀ Λ : FormSpace δ → ℚ≥0, IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ →
      ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ p ∈ N ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ N → ∀ s ∈ Icc (0 : ℝ) 1, (∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e) → IsBlockSol 𝒟 h ht s)
    (hdisc : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) → ∀ (V : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField V d → p ∈ V → IsCoherent stdRho 𝒟 ((.block, b) : Position × BClass H) p d →
      ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ p ∈ N ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0) (s : ℝ), buildingClass δ α ∈ N → IsBlockSol 𝒟 h ht s →
        ∃ N' : Set (BldSpace δ), IsOpen N' ∧ buildingClass δ α ∈ N' ∧ ∀ (γ : Building H 3 (δ.δ 0).δ) (h' : γ.IsMarked) (ht' : γ.data.top = 0), buildingClass δ γ ∈ N' → IsBlockDiscsFor 𝒟 d h' ht')
    (hfield : ∃ (V : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField V d ∧ (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' blockSols 𝒟 b → α ∈ V) ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), IsBlockDiscsFor 𝒟 d h ht) :
    ∃ (V₀ : Set (BldSpace δ)) (Λ₀ : FormSpace δ → ℚ≥0) (V : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsOpen V₀ ∧ (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V₀ → Position.Mem .block b α) ∧ (sphereClass R).IsOver (R.over V₀) (pullΛ R Λ₀) ∧
      ClassData.sols ⟨V₀, V₀, Λ₀, d⟩ = blockSols 𝒟 b ∪ prodSols 𝒟 ((.block, b) : Position × BClass H) ∧
      (∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) → IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ₀ ∧ IsCoherent stdRho 𝒟 ((.block, b) : Position × BClass H) p d) ∧
      IsDiscField V d ∧ (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' ClassData.sols ⟨V₀, V₀, Λ₀, d⟩ → α ∈ V) ∧
      ∃ W : Set (BldSpace δ), IsOpen W ∧ Prod.fst '' blockSols 𝒟 b ⊆ W ∧ W ⊆ blockU 𝒟 b ∧ W ⊆ V₀ ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ W → IsBlockProductFor 𝒟 Λ₀ h ht ∧ IsBlockDiscsFor 𝒟 d h ht := by
  classical
  let a : Position × BClass H := (.block, b)
  have hfree : (markedDataKeys δ).free a := Or.inl rfl
  have hmem : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ (markedDataKeys δ).memSet a ↔ Position.Mem .block b α := fun α => (markedDataKeys δ).mem_memSet a α
  -- compactness
  have hP : IsCompact (prodSols 𝒟 a) := I.compact hc 𝒟 a h𝒟
  have hK : IsCompact (blockSols 𝒟 b ∪ prodSols 𝒟 a) := isCompact_blockSols hn I.collar I.unique I.compact hc h𝒟 (fun b' h1 h2 => (hinv b' h1 h2).sols) hb
  have hP1 : IsCompact (Prod.fst '' prodSols 𝒟 a) := hP.image continuous_fst
  have hK1 : IsCompact (Prod.fst '' (blockSols 𝒟 b ∪ prodSols 𝒟 a)) := hK.image continuous_fst
  -- the blocks of solutions
  have hS : ∀ {α : Building H 3 (δ.δ 0).δ} {s : ℝ}, (buildingClass δ α, s) ∈ blockSols 𝒟 b ↔ α.cls = b ∧ ∃ (h : α.IsMarked) (ht : α.data.top = 0), IsBlockSol 𝒟 h ht s := mem_blockSols
  have hSU : ∀ z ∈ Prod.fst '' blockSols 𝒟 b, z ∈ blockU 𝒟 b := by
    rintro _ ⟨⟨z, s⟩, hz, rfl⟩
    obtain ⟨α, rfl⟩ := exists_buildingClass z
    obtain ⟨h1, h, ht, h2⟩ := hS.1 hz
    exact mem_blockU.2 ⟨h, ht, h1, fun i hi => (h2.2.2 i hi).1⟩
  -- the functor near the products of solutions
  obtain ⟨Vc, Λc, c1, c2, c3, c4, c5, c6, c7⟩ := exists_collar_all_sphere hc I h𝒟 fun b' hlt β hβ e he => sphereZero_of_earlier h𝒟 hinv b' hlt hβ e he
  have hΛc : (sphereClass R).IsOver (R.over Vc) (pullΛ R Λc) := (sphereClass_isOver_iff c1).2 ⟨c4, fun α hα _ e he => c7 α hα e he⟩
  -- the discs near the solutions
  obtain ⟨V', d', e1, e2, e3⟩ := I.discs hc 𝒟 a h𝒟 hfree _ hK1 (by
    rintro _ ⟨⟨z, s⟩, hz | hz, rfl⟩
    · obtain ⟨α, rfl⟩ := exists_buildingClass z
      obtain ⟨h1, h, ht, h2⟩ := hS.1 hz
      exact (hmem α).2 ⟨fun _ => h, h1⟩
    · exact c2 (c3 ⟨_, hz, rfl⟩)) (image_mono subset_union_right) (by
    rintro α ⟨⟨z, s⟩, hz | hz, h1⟩ h2
    · obtain rfl : z = buildingClass δ α := h1
      obtain ⟨-, -, ht, -⟩ := hS.1 hz
      omega
    · obtain rfl : z = buildingClass δ α := h1
      exact ⟨s, hz⟩)
  obtain ⟨V₁, d₁, g1, g2, g3⟩ := hfield
  -- the neighbourhoods of the products of solutions
  have hN : ∀ z ∈ Prod.fst '' prodSols 𝒟 a, ∃ N : Set (BldSpace δ), IsOpen N ∧ z ∈ N ∧ N ⊆ Vc ∧ (∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ N → PartsMem 𝒟 h ht → IsBlockProductFor 𝒟 Λc h ht) ∧
      (∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ N → ∀ s ∈ Icc (0 : ℝ) 1, (∃ e : α.Forms, 0 < Λc (formClass α e) ∧ α.cr = s • e) → IsBlockSol 𝒟 h ht s) ∧
      ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0) (s : ℝ), buildingClass δ α ∈ N → IsBlockSol 𝒟 h ht s →
        ∃ N' : Set (BldSpace δ), IsOpen N' ∧ buildingClass δ α ∈ N' ∧ ∀ (γ : Building H 3 (δ.δ 0).δ) (h' : γ.IsMarked) (ht' : γ.data.top = 0), buildingClass δ γ ∈ N' → IsBlockDiscsFor 𝒟 d' h' ht' := by
    rintro _ ⟨⟨z, s⟩, hz, rfl⟩
    obtain ⟨p, rfl⟩ := exists_buildingClass z
    obtain ⟨N₁, a1, a2, a3⟩ := hcol p s hz Λc (c5 p s hz).1
    obtain ⟨N₂, b1, b2, b3⟩ := hsol p s hz Λc (c5 p s hz).1
    obtain ⟨N₃, d1, d2, d3⟩ := hdisc p s hz V' d' e1 (e2 p (image_mono subset_union_right ⟨_, hz, rfl⟩)) (e3 p s hz)
    exact ⟨Vc ∩ (N₁ ∩ (N₂ ∩ N₃)), c1.inter (a1.inter (b1.inter d1)), ⟨c3 ⟨_, hz, rfl⟩, a2, b2, d2⟩, inter_subset_left, fun α h ht hα => a3 α h ht hα.2.1, fun α h ht hα => b3 α h ht hα.2.2.1, fun α h ht s hα => d3 α h ht s hα.2.2.2⟩
  choose! N n1 n2 n3 n4 n5 n6 using hN
  let M : Set (BldSpace δ) := ⋃ z ∈ Prod.fst '' prodSols 𝒟 a, N z
  have hM : IsOpen M := isOpen_biUnion n1
  have hPM : Prod.fst '' prodSols 𝒟 a ⊆ M := fun z hz => mem_biUnion hz (n2 z hz)
  obtain ⟨N', m1, m2, m3⟩ := normal_exists_closure_subset hP1.isClosed hM hPM
  have hN'M : N' ⊆ M := subset_closure.trans m3
  have hN'c : N' ⊆ Vc := fun z hz => by
    obtain ⟨y, hy, h1⟩ := mem_iUnion₂.1 (hN'M hz)
    exact n3 y hy h1
  -- the functor
  let Λ₀ : FormSpace δ → ℚ≥0 := fun w => if formBase w ∈ N' then Λc w else blockΛ 𝒟 w
  have hΛN : ∀ w, formBase w ∈ N' → Λ₀ w = Λc w := fun w hw => if_pos hw
  have hblock : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ blockU 𝒟 b → IsBlockProductFor 𝒟 Λ₀ h ht := fun α h ht hα e => by
    by_cases h1 : buildingClass δ α ∈ N'
    · obtain ⟨y, hy, h2⟩ := mem_iUnion₂.1 (hN'M h1)
      obtain ⟨_, _, -, h3⟩ := mem_blockU.1 hα
      rw [hΛN (formClass α e) h1]
      exact n4 y hy α h ht h2 h3 e
    · rw [show Λ₀ (formClass α e) = blockΛ 𝒟 (formClass α e) from if_neg h1]
      exact isBlockProductFor_blockΛ 𝒟 h ht e
  have hΛB : ∀ w, formBase w ∈ blockU 𝒟 b → Λ₀ w = blockΛ 𝒟 w := fun w hw => by
    obtain ⟨α, e, rfl⟩ := exists_formClass w
    obtain ⟨h, ht, -⟩ := mem_blockU.1 hw
    rw [hblock α h ht hw e, isBlockProductFor_blockΛ 𝒟 h ht e]
  have hoverB : (sphereClass R).IsOver (R.over (blockU 𝒟 b)) (pullΛ R Λ₀) := hΛ.congr (R.isOpen_over hU) fun w hw => hΛB _ (by rw [formBase_Γ]; exact hw)
  have hoverN : (sphereClass R).IsOver (R.over N') (pullΛ R Λ₀) := (hΛc.mono fun x hx => hN'c hx).congr (R.isOpen_over m1) fun w hw => hΛN _ (by rw [formBase_Γ]; exact hw)
  -- the discs
  let G : Set (BldSpace δ) := {z | ∃ O : Set (BldSpace δ), IsOpen O ∧ z ∈ O ∧ ∀ (γ : Building H 3 (δ.δ 0).δ) (h' : γ.IsMarked) (ht' : γ.data.top = 0), buildingClass δ γ ∈ O → IsBlockDiscsFor 𝒟 d' h' ht'}
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun z ⟨O, h1, h2, h3⟩ => mem_of_superset (h1.mem_nhds h2) fun y hy => ⟨O, h1, hy, h3⟩
  have hSG : ∀ z ∈ Prod.fst '' blockSols 𝒟 b, z ∈ closure N' → z ∈ G := by
    rintro _ ⟨⟨z, s⟩, hz, rfl⟩ h1
    obtain ⟨α, rfl⟩ := exists_buildingClass z
    obtain ⟨-, h, ht, h2⟩ := hS.1 hz
    obtain ⟨y, hy, h3⟩ := mem_iUnion₂.1 (m3 h1)
    exact n6 y hy α h ht s h3 h2
  let d : DiscFam δ := fun α => if buildingClass δ α ∈ N' then d' α else d₁ α
  have hdN : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ N' → d α = d' α := fun α hα => if_pos hα
  have hdN' : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∉ N' → d α = d₁ α := fun α hα => if_neg hα
  have hdB : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), (buildingClass δ α ∈ N' → buildingClass δ α ∈ G) → IsBlockDiscsFor 𝒟 d h ht := fun α h ht h1 => by
    by_cases h2 : buildingClass δ α ∈ N'
    · obtain ⟨O, -, h3, h4⟩ := h1 h2
      intro i hi x hx
      rw [hdN α h2]
      exact h4 α h ht h3 i hi x hx
    · intro i hi x hx
      rw [hdN' α h2]
      exact g3 α h ht i hi x hx
  have hloc : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' (blockSols 𝒟 b ∪ prodSols 𝒟 a) → α ∈ localDiscSet d := by
    intro α hα
    by_cases h1 : buildingClass δ α ∈ N'
    · exact ⟨V', d', N', e1, e2 α hα, m1, h1, fun β _ hβ ζ _ => congrFun (hdN β hβ) ζ⟩
    · have h2 : buildingClass δ α ∈ Prod.fst '' blockSols 𝒟 b := by
        obtain ⟨q, hq | hq, h3⟩ := hα
        · exact ⟨q, hq, h3⟩
        · exact absurd (m2 ⟨q, hq, h3⟩) h1
      by_cases h3 : buildingClass δ α ∈ closure N'
      · refine ⟨V₁, d₁, G ∩ blockU 𝒟 b, g1, g2 α h2, hG.inter hU, ⟨hSG _ h2 h3, hSU _ h2⟩, fun β _ hβ => ?_⟩
        obtain ⟨h, ht, -⟩ := mem_blockU.1 hβ.2
        exact IsBlockDiscsFor.agree (hdB β h ht fun _ => hβ.1) (g3 β h ht)
      · exact ⟨V₁, d₁, (closure N')ᶜ, g1, g2 α h2, isClosed_closure.isOpen_compl, h3, fun β _ hβ ζ _ => congrFun (hdN' β fun h4 => hβ (subset_closure h4)) ζ⟩
  -- the solutions
  have hsols : ClassData.sols ⟨N' ∪ blockU 𝒟 b, N' ∪ blockU 𝒟 b, Λ₀, d⟩ = blockSols 𝒟 b ∪ prodSols 𝒟 a := by
    ext ⟨z, s⟩
    obtain ⟨α, rfl⟩ := exists_buildingClass z
    refine ClassData.mem_sols.trans ?_
    constructor
    · rintro ⟨h1, hs, h2⟩
      by_cases h3 : buildingClass δ α ∈ blockU 𝒟 b
      · obtain ⟨h, ht, h4, -⟩ := mem_blockU.1 h3
        exact .inl (hS.2 ⟨h4, h, ht, (exists_form_iff_isBlockSol hoverB h ht h3 (hblock α h ht h3) hs).1 h2⟩)
      · have h4 : buildingClass δ α ∈ N' := h1.resolve_right h3
        have h5 : ∃ e : α.Forms, 0 < Λc (formClass α e) ∧ α.cr = s • e := h2.imp fun e he => ⟨by rw [← hΛN (formClass α e) h4]; exact he.1, he.2⟩
        have hm := (hmem α).1 (c2 (hN'c h4))
        rcases Nat.eq_zero_or_pos α.data.top with ht | ht
        · obtain ⟨y, hy, h6⟩ := mem_iUnion₂.1 (hN'M h4)
          exact .inl (hS.2 ⟨hm.2, hm.1 rfl, ht, n5 y hy α (hm.1 rfl) ht h6 s hs h5⟩)
        · exact .inr ((c6 α (hN'c h4) (fun _ => ht) s hs).1 h5)
    · rintro (h1 | h1)
      · have h2 := hSU _ ⟨_, h1, rfl⟩
        obtain ⟨-, h, ht, h3⟩ := hS.1 h1
        exact ⟨.inr h2, h3.1, (exists_form_iff_isBlockSol hoverB h ht h2 (hblock α h ht h2) h3.1).2 h3⟩
      · have h2 : buildingClass δ α ∈ N' := m2 ⟨_, h1, rfl⟩
        have hs : s ∈ Icc (0 : ℝ) 1 := by
          obtain ⟨p⟩ : Nonempty (DataKeys.part a α).idx := inferInstance
          exact ((mem_prodSols.1 h1).2.2.2 p).2.1
        exact ⟨.inl h2, hs, ((c6 α (hN'c h2) (mem_prodSols.1 h1).2.1 s hs).2 h1).imp fun e he => ⟨show 0 < Λ₀ (formClass α e) by rw [hΛN (formClass α e) h2]; exact he.1, he.2⟩⟩
  refine ⟨N' ∪ blockU 𝒟 b, Λ₀, localDiscSet d, d, m1.union hU, ?_, ?_, hsols, fun p t hp => ⟨?_, ?_⟩, isDiscField_of_local R d, fun α hα => hloc α (hsols ▸ hα), blockU 𝒟 b ∩ (G ∪ (closure N')ᶜ), hU.inter (hG.union isClosed_closure.isOpen_compl), ?_, inter_subset_left, inter_subset_left.trans subset_union_right, ?_⟩
  · rintro α (h1 | h1)
    · exact (hmem α).1 (c2 (hN'c h1))
    · exact mem_of_mem_blockU h1
  · exact ⟨isWFunctorOn_pullΛ R _ _, fun x hx => hx.elim (fun h => hoverN.2 x h) fun h => hoverB.2 x h⟩
  · exact (c5 p t hp).1.congr m1 (m2 ⟨_, hp, rfl⟩) hΛN
  · have hpK : buildingClass δ p ∈ Prod.fst '' (blockSols 𝒟 b ∪ prodSols 𝒟 a) := ⟨_, .inr hp, rfl⟩
    let := (markedDataKeys δ).part a p
    have h1 : IsCoherentAt stdRho p (fun c => (𝒟 ((markedDataKeys δ).key a p c)).d) d' := e3 p t hp
    refine IsCoherentAt.congr e1 (e2 p hpK) (isDiscField_of_local R d) (hloc p hpK) (fun X hX hpX => ?_) h1
    filter_upwards [(isLevelOpen_buildingClass R m1).near X (show buildingClass δ _ ∈ N' from buildingClass_eq.2 hpX ▸ m2 ⟨_, hp, rfl⟩)] with x hx hxO ζ _
    exact (congrFun (hdN _ (hx hxO)) ζ).symm
  · intro z hz
    refine ⟨hSU z hz, ?_⟩
    by_cases h1 : z ∈ closure N'
    · exact .inl (hSG z hz h1)
    · exact .inr h1
  · rintro α h ht ⟨h1, h2⟩
    exact ⟨hblock α h ht h1, hdB α h ht fun h3 => h2.resolve_right fun h4 => h4 (subset_closure h3)⟩

end SFT

import SFT.Invariance.BlockDiscField
import SFT.Invariance.BlockDiscsNear
import SFT.Invariance.BlockProductNear
import SFT.Invariance.BlockViaSphere
import SFT.Invariance.HbarHamiltonianTheorem
import SFT.Invariance.MarkedDataExists
import SFT.Invariance.SphereContinuous
import SFT.Invariance.SphereDiscs

/-!
# The step of the recursion for the blocks with several components

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 15, 16 and 18.

Let `b` be a class of buildings with a marked sphere and at least two further components. The data of `b` are determined by those of the parts `b_i ⊔ c`: near the blocks with one floor the functor is the product of the values at the parts, and near the products of solutions with several floors it has the collar formula. The functor `Λ₀` which is glued from the two is then replaced by `Λ₀ ∘ r_q`, where `r_q` replaces the map on the marked sphere by the constant map with the value `q`.

* `isOver_viaSphere_blocks`: near the blocks `Λ₀ ∘ r_q` is a multisection which does not perturb on the marked sphere.
* `blockInv_viaSphere`: the data with the functor `Λ₀ ∘ r_q` and the discs `d ∘ r_q` have the properties `BlockInv`.
* **`blockStep_of_several`**: the step `BlockStep R b` for the classes with more than two components.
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

attribute [local instance] markedDataKeys

local instance pieceIdxFintypeSeveral (X : NodedSurface) : Fintype X.PieceIdx := Fintype.ofFinite _

variable {R : CRRep δ} {𝒟 𝒟' : Position × BClass H → ClassData δ} {b : BClass H} {q : Q}

/-! ## 1. The parts of a block and the earlier keys -/

/-- The keys of the parts are earlier, if they are not empty and there is not exactly one component besides the sphere. -/
theorem comp_key_lt_of_card (hc : ModuliCompact δ) (hb : Multiset.card b.1.1 ≠ 2) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (hα : α.cls = b)
    (h1 : ∀ i, i ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht i).cls) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) : DataKeys.Lt δ ((.block, (comp h ht i).cls) : Position × BClass H) (.block, b) := by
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

/-- An earlier key is a different key. -/
theorem ne_of_keyLt {a a' : Position × BClass H} (h : DataKeys.Lt δ a a') : a ≠ a' := by
  rintro rfl
  exact lt_irrefl _ h

/-- The data of the earlier blocks do not depend on the map on the marked sphere. -/
theorem sphereFree_of_earlier (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) {b' : BClass H} (h1 : ¬ Position.Empty δ .block b') (h2 : DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b)) :
    (𝒟 (.block, b')).SphereFree ∧ (𝒟 (.block, b')).SphereVanish ∧ (𝒟 (.block, b')).U ⊆ (𝒟 (.block, b')).Up :=
  have hg := h𝒟.2 (.block, b') h1 h2
  ⟨(hinv b' h1 h2).free, (hinv b' h1 h2).sphereVanish hg.isOpen_Up, hg.sub⟩

/-- **The parts of a building `α` for which `r_q α` lies in `blockU 𝒟 b`** have earlier keys which are not empty, and they lie in the sets `U⁺` of these keys. -/
theorem parts_of_viaU (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0)
    (hα : buildingClass δ (α.setSphere h q) ∈ blockU 𝒟 b) : α.cls = b ∧ ∀ i, i ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht i).cls ∧ DataKeys.Lt δ ((.block, (comp h ht i).cls) : Position × BClass H) (.block, b) ∧
      buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up := by
  obtain ⟨h', ht', h1, h2⟩ := mem_blockU.1 hα
  refine ⟨(cls_setSphere h q).symm.trans h1, fun i hi => ?_⟩
  have hi' : i ≠ sphereIdx h' := fun h3 => hi (h3.trans (sphereIdx_setSphere h q h'))
  obtain ⟨h3, h4⟩ := lt_of_mem_blockU hc h𝒟 hb h' ht' h1 h2 hi'
  have h5 := h2 i hi'
  have e : (comp h' ht' i).cls = (comp h ht i).cls := cls_comp_setSphere h ht i q
  have e' : buildingClass δ (comp h' ht' i) = buildingClass δ ((comp h ht i).setSphere (comp_isMarked h ht i) q) := buildingClass_comp_setSphere h ht i q
  rw [e] at h3 h4 h5
  obtain ⟨g1, g2, g3⟩ := sphereFree_of_earlier h𝒟 hinv h3 h4
  refine ⟨h3, h4, (g1.mem_iff _ (mem_markedSet.2 (comp_isMarked h ht i)) q).1 ?_⟩
  rw [setSphereClass_buildingClass (comp_isMarked h ht i), ← e']
  exact g3 h5

/-- **`α` is a block of solutions if and only if `∂̄α = 0` on the marked sphere and `r_q α` is one.** -/
theorem mem_blockSols_setSphere (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (hα : α.cls = b) {t : ℝ} :
    IsBlockSol 𝒟 h ht t ↔ SphereZero α.cr ∧ (buildingClass δ (α.setSphere h q), t) ∈ blockSols 𝒟 b := by
  have key : (∀ i, i ≠ sphereIdx h → (𝒟 (.block, (comp h ht i).cls)).U.Nonempty) → (IsBlockSol 𝒟 h ht t ↔ SphereZero α.cr ∧ IsBlockSol 𝒟 (h.setSphere q) ht t) := fun hne => by
    have h1 : ∀ i, i ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht i).cls := fun i hi => h𝒟.notMem_empty (hne i hi)
    exact isBlockSol_setSphere h ht q fun i hi => sphereFree_of_earlier h𝒟 hinv (h1 i hi) (comp_key_lt_of_card hc hb h ht hα h1 hi)
  constructor
  · intro h1
    obtain ⟨h2, h3⟩ := (key fun i hi => ⟨_, (h1.2.2 i hi).1⟩).1 h1
    exact ⟨h2, mem_blockSols.2 ⟨(cls_setSphere h q).trans hα, h.setSphere q, ht, h3⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨-, h', ht', h3⟩ := mem_blockSols.1 h2
    refine (key fun i hi => ?_).2 ⟨h1, h3⟩
    have h4 := (h3.2.2 i fun h5 => hi (h5.trans (sphereIdx_setSphere h q h'))).1
    have e : (comp h' ht' i).cls = (comp h ht i).cls := cls_comp_setSphere h ht i q
    rw [e] at h4
    exact ⟨_, h4⟩

/-- **A holomorphic building with one floor is a block of solutions** with `t = 0`. -/
theorem mem_blockSols_zero (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hb : Multiset.card b.1.1 ≠ 2) {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (hm : Position.Mem .block b α) (ht : α.data.top = 0) :
    (buildingClass δ α, (0 : ℝ)) ∈ blockSols 𝒟 b := by
  have h := hm.1 rfl
  have h0 := cr_eq_zero_iff.2 hα
  have h1 : ∀ i, (comp h ht i).cr = 0 := fun i => by
    rw [← resPart_cr (isPart_withSphere h ht i), h0]
    exact Forms.ext_eval fun y v => by rw [resPart_eval]; rfl
  have hk : ∀ i, Position.Mem .block (comp h ht i).cls (comp h ht i) := fun i => ⟨fun _ => comp_isMarked h ht i, rfl⟩
  have h2 : ∀ i, i ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht i).cls := fun i _ => (markedDataKeys δ).not_isEmpty (.block, _) _ (hk i) (cr_eq_zero_iff.1 (h1 i))
  refine mem_blockSols.2 ⟨hm.2, h, ht, ⟨le_rfl, zero_le_one⟩, by rw [h0]; exact sphereZero_zero, fun i hi => ?_⟩
  have hg := h𝒟.2 (.block, (comp h ht i).cls) (h2 i hi) (comp_key_lt_of_card hc hb h ht hm.2 h2 hi)
  have h3 := hg.hol _ (cr_eq_zero_iff.1 (h1 i)) (hk i)
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ (comp h ht i))
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
  obtain ⟨w, hw⟩ := HasRepNear.exists_pos ((ebClass R).hasRepNear (hg.multi.2 x (hg.sub (by rw [hx]; exact h3))))
  refine ClassData.mem_sols.2 ⟨h3, ⟨le_rfl, zero_le_one⟩, f.actCLE (Forms.up _ (T.form x w)), ?_, by rw [zero_smul, h1]⟩
  rw [formClass_iso]
  rw [← pullΛ_form T.mem (𝒟 (.block, (comp h ht i).cls)).Λ w]
  exact hw

/-! ## 2. The functor near the blocks -/

/-- **Near the blocks `Λ₀ ∘ r_q` is a multisection which does not perturb on the marked sphere**, since it is the product of the values at the parts. -/
theorem isOver_viaSphere_blocks (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2) {W : Set (BldSpace δ)} (hW : IsOpen W) (hWU : W ⊆ blockU 𝒟 b)
    {Λ : FormSpace δ → ℚ≥0} (hΛ : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ viaU q W → IsBlockProductFor 𝒟 Λ h ht) :
    (sphereClass R).IsOver (R.over (viaU q W)) (pullΛ R Λ) := by
  classical
  let 𝒟₁ : Position × BClass H → ClassData δ := fun a => if ¬ Position.Empty δ a.1 a.2 ∧ DataKeys.Lt δ a ((.block, b) : Position × BClass H) then 𝒟 a else ClassData.empty
  have hm : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ viaU q W → ∃ (h : α.IsMarked) (_ : α.data.top = 0), buildingClass δ (α.setSphere h q) ∈ blockU 𝒟 b := fun α hα => by
    have h := mem_markedSet.1 hα.1
    have h1 := hWU ((buildingClass_mem_viaU h).1 hα)
    exact ⟨h, (mem_blockU.1 h1).choose_spec.choose, h1⟩
  refine isOver_prod_comp (𝒟 := 𝒟₁) (isOpen_viaU hW q) (fun α hα => ?_) (fun b' => ?_) fun α h ht hα => ?_
  · obtain ⟨h, ht, -⟩ := hm α hα
    exact ⟨h, ht⟩
  · by_cases h1 : ¬ Position.Empty δ .block b' ∧ DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b)
    · rw [show 𝒟₁ (.block, b') = 𝒟 (.block, b') from if_pos h1]
      exact ⟨(h𝒟.2 _ h1.1 h1.2).isOpen_Up, (hinv b' h1.1 h1.2).isOver⟩
    · rw [show 𝒟₁ (.block, b') = ClassData.empty from if_neg h1]
      exact ⟨isOpen_empty, isWFunctorOn_pullΛ R _ _, fun _ h => h.elim⟩
  · obtain ⟨_, _, h1⟩ := hm α hα
    obtain ⟨-, h2⟩ := parts_of_viaU hc h𝒟 hinv hb h ht h1
    have h3 : ∀ i, i ≠ sphereIdx h → 𝒟₁ (.block, (comp h ht i).cls) = 𝒟 (.block, (comp h ht i).cls) := fun i hi => if_pos ⟨(h2 i hi).1, (h2 i hi).2.1⟩
    refine ⟨fun i hi => by rw [h3 i hi]; exact (h2 i hi).2.2, fun e => ?_⟩
    rw [hΛ α h ht hα e]
    refine if_congr Iff.rfl (Finset.prod_congr rfl fun i _ => ?_) rfl
    rw [h3 i.1 i.2]

/-- **The product formula for `Λ₀ ∘ r_q` near the blocks.** -/
theorem isBlockProductFor_viaU (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2) {W : Set (BldSpace δ)} (hWU : W ⊆ blockU 𝒟 b)
    {Λ₀ : FormSpace δ → ℚ≥0} (hΛ : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ W → IsBlockProductFor 𝒟 Λ₀ h ht)
    (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0) (hα : buildingClass δ α ∈ viaU q W) : IsBlockProductFor 𝒟 (viaSphere q Λ₀) h ht := by
  have h1 := (buildingClass_mem_viaU h).1 hα
  obtain ⟨-, h2⟩ := parts_of_viaU hc h𝒟 hinv hb h ht (hWU h1)
  exact isBlockProductFor_viaSphere h ht q (fun i hi => ⟨(hinv _ (h2 i hi).1 (h2 i hi).2.1).free, (h2 i hi).2.2⟩) (hΛ _ (h.setSphere q) ht h1)

/-! ## 3. The properties of the new data -/

/-- **The data with the functor `Λ₀ ∘ r_q` and the discs `d ∘ r_q` have the properties `BlockInv`.** Here `V₀`, `Λ₀`, `V`, `d`, `W` are the results of the gluing, and `𝒟'` is a family of data with `D` at the key `(block, b)` and with the earlier data. -/
theorem blockInv_viaSphere (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2) (hne : ¬ Position.Empty δ .block b)
    {V₀ : Set (BldSpace δ)} {Λ₀ : FormSpace δ → ℚ≥0} {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hv : ClassData.SphereVanish ⟨V₀, V₀, Λ₀, d⟩)
    (hs : ClassData.sols ⟨V₀, V₀, Λ₀, d⟩ = blockSols 𝒟 b ∪ prodSols 𝒟 ((.block, b) : Position × BClass H)) (hd : IsDiscField V d) (hdV : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' ClassData.sols ⟨V₀, V₀, Λ₀, d⟩ → α ∈ V)
    {W : Set (BldSpace δ)} (hW : IsOpen W) (hsW : Prod.fst '' blockSols 𝒟 b ⊆ W) (hWU : W ⊆ blockU 𝒟 b)
    (hWp : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ W → IsBlockProductFor 𝒟 Λ₀ h ht ∧ IsBlockDiscsFor 𝒟 d h ht)
    {D : ClassData δ} (e1 : D.Up = viaU q V₀) (e2 : D.Λ = viaSphere q Λ₀) (e3 : D.d = discVia q d) (e4 : D.sols = ClassData.sols ⟨D.Up, D.Up, D.Λ, D.d⟩) (hf : D.SphereFree) (hf' : D.HasSphereFreeDiscs)
    (ho : (sphereClass R).IsOver (R.over D.Up) (pullΛ R D.Λ)) (h1 : 𝒟' (.block, b) = D) (h2 : ∀ a, a ≠ ((.block, b) : Position × BClass H) → 𝒟' a = 𝒟 a) : BlockInv R 𝒟' b := by
  classical
  -- the solutions with one floor
  have hsol : ∀ {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (_ : α.data.top = 0) {t : ℝ}, (buildingClass δ α, t) ∈ D.sols ↔ SphereZero α.cr ∧ (buildingClass δ (α.setSphere h q), t) ∈ blockSols 𝒟 b := fun {α} h ht {t} => by
    rw [e4, e1, e2, mem_sols_viaSphere hv h, hs]
    refine and_congr_right fun _ => or_iff_left fun h3 => ?_
    have h4 : 1 ≤ α.data.top := (mem_prodSols.1 h3).2.1 (Or.inl rfl)
    omega
  have hmk : ∀ {α : Building H 3 (δ.δ 0).δ}, buildingClass δ α ∈ Prod.fst '' D.sols → α.IsMarked := fun {α} h3 => by
    obtain ⟨⟨z, t⟩, h4, rfl⟩ := h3
    rw [e4] at h4
    exact mem_markedSet.1 (hf.sub h4.1)
  have hWs : ∀ {α : Building H 3 (δ.δ 0).δ}, buildingClass δ α ∈ Prod.fst '' D.sols → α.data.top = 0 → buildingClass δ α ∈ viaU q W := fun {α} h3 ht => by
    have h := hmk h3
    obtain ⟨⟨z, t⟩, h4, rfl⟩ := h3
    exact (buildingClass_mem_viaU h).2 (hsW ⟨_, ((hsol h ht).1 h4).2, rfl⟩)
  -- near the solutions with one floor the keys of the parts are earlier
  have hpar := fun {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (hα : buildingClass δ α ∈ viaU q W) => parts_of_viaU hc h𝒟 hinv hb h ht (hWU ((buildingClass_mem_viaU h).1 hα))
  have hpar' : ∀ {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ viaU q W → ∀ i, i ≠ sphereIdx h → 𝒟' (.block, (comp h ht i).cls) = 𝒟 (.block, (comp h ht i).cls) := fun h ht hα i hi => h2 _ (ne_of_keyLt ((hpar h ht hα).2 i hi).2.1)
  have key : ∀ b' : BClass H, ∃ Vb : Set (Building H 3 (δ.δ 0).δ), IsDiscField Vb (𝒟 (.block, b')).d ∧ (¬ Position.Empty δ .block b' → DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b) →
      (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' (𝒟 (.block, b')).sols → α.data.top = 0 → α ∈ Vb) ∧
      ∀ α ∈ Vb, ∀ (h : α.IsMarked) (q : Q), α.setSphere h q ∈ Vb ∧ ∀ ζ ∈ α.data.neg ∪ α.data.pos, (𝒟 (.block, b')).d (α.setSphere h q) ζ = (𝒟 (.block, b')).d α ζ) := fun b' => by
    by_cases h : ¬ Position.Empty δ .block b' ∧ DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b)
    · obtain ⟨Vb, a1, a2, a3⟩ := (hinv b' h.1 h.2).discsFree
      exact ⟨Vb, a1, fun _ _ => ⟨a2, a3⟩⟩
    · exact ⟨∅, isDiscField_empty _, fun a1 a2 => absurd ⟨a1, a2⟩ h⟩
  choose Vb hVb hVb' using key
  refine ⟨h1 ▸ ho, h1 ▸ hf, h1 ▸ hf', ?_, ?_, fun α h ht t hα => ?_⟩
  · rw [h1]
    refine ⟨viaU q W, isOpen_viaU hW q, fun α hα => hWs hα.2 hα.1, fun α h ht hα _ e => ?_⟩
    rw [e2, isBlockProductFor_viaU hc h𝒟 hinv hb hWU (fun α h ht hα => (hWp α h ht hα).1) α h ht hα e]
    refine if_congr Iff.rfl (Finset.prod_congr rfl fun i _ => ?_) rfl
    rw [hpar' h ht hα i.1 i.2]
  · rw [h1]
    obtain ⟨d₀, hd₀⟩ := exists_blockDiscs 𝒟
    have a1 := (isDiscField_block hVb hd₀).toIsLevelOpen
    have a2 := isLevelOpen_buildingClass R (isOpen_viaU hW q)
    have a3 := hd.via R q
    refine ⟨{α | ∃ h : α.IsMarked, α.setSphere h q ∈ V} ∩ (partsIn Vb ∩ {α | buildingClass δ α ∈ viaU q W}), ?_, fun α hα ht => ?_, fun α hα h ht _ => ?_⟩
    · rw [e3]
      refine a3.mono ⟨fun α β f hα => ⟨a3.invariant α β f hα.1, a1.invariant α β f hα.2.1, a2.invariant α β f hα.2.2⟩, fun X hX => ?_⟩ inter_subset_left
      filter_upwards [a3.near X hX.1, a1.near X hX.2.1, a2.near X hX.2.2] with p g1 g2 g3 hp
      exact ⟨g1 hp, g2 hp, g3 hp⟩
    · have h := hmk hα
      have h3 := hWs hα ht
      obtain ⟨hcl, h4⟩ := hpar h ht h3
      obtain ⟨⟨z, t⟩, h5, rfl⟩ := hα
      have h6 := (hsol h ht).1 h5
      have h7 := (mem_blockSols_setSphere (q := q) hc h𝒟 hinv hb h ht hcl).2 h6
      exact ⟨⟨h, hdV _ ⟨(_, t), by rw [hs]; exact Or.inl h6.2, rfl⟩⟩, ⟨h, ht, fun i hi => (hVb' _ (h4 i hi).1 (h4 i hi).2.1).1 _ ⟨_, h7.2.2 i hi, rfl⟩ (top_comp h ht i)⟩, h3⟩
    · obtain ⟨-, ⟨_, _, h3⟩, h4⟩ := hα
      obtain ⟨-, h5⟩ := hpar h ht h4
      have h6 := isBlockDiscsFor_discVia (V := Vb) h ht q (fun i hi => ⟨h3 i hi, hVb _, (hVb' _ (h5 i hi).1 (h5 i hi).2.1).2⟩) (hWp _ (h.setSphere q) ht ((buildingClass_mem_viaU h).1 h4)).2
      intro i hi x hx
      rw [hpar' h ht h4 i hi, e3]
      exact h6 i hi x hx
  · rw [h1, hsol h ht, ← mem_blockSols_setSphere hc h𝒟 hinv hb h ht hα]
    have h0 : ∀ a, DataKeys.IsEmpty (δ := δ) a → 𝒟' a = ClassData.empty := fun a ha => (h2 a fun h3 => by subst h3; exact hne ha).trans (h𝒟.1 a ha)
    have h3 : (∀ i, i ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht i).cls) → ∀ i, i ≠ sphereIdx h → 𝒟' (.block, (comp h ht i).cls) = 𝒟 (.block, (comp h ht i).cls) := fun h4 i hi => h2 _ (ne_of_keyLt (comp_key_lt_of_card hc hb h ht hα h4 hi))
    constructor
    · intro h4
      refine ⟨h4.1, h4.2.1, fun i hi => ?_⟩
      rw [h3 (fun i hi => h𝒟.notMem_empty ⟨_, (h4.2.2 i hi).1⟩) i hi]
      exact h4.2.2 i hi
    · intro h4
      refine ⟨h4.1, h4.2.1, fun i hi => ?_⟩
      rw [← h3 (fun i hi h5 => ?_) i hi]
      · exact h4.2.2 i hi
      · have h6 := (h4.2.2 i hi).1
        have h7 : 𝒟' (.block, (comp h ht i).cls) = ClassData.empty := h0 (.block, _) h5
        rw [h7] at h6
        exact h6

/-! ## 4. The step -/

/-- If the key `(block, b)` is not empty and `b` has more than two components, then there is a point of `Q`. -/
theorem nonempty_of_not_isEmpty (hne : ¬ Position.Empty δ .block b) (hb : 2 < b.numParts) : Nonempty Q := by
  have h1 : BlockCond δ b.bInv b.numParts := not_not.1 hne
  have h2 : maxHeight δ b.bInv ≠ 0 := fun h3 => by
    have h4 := h1.2
    rw [h3, zero_add] at h4
    have h5 : b.numParts ≤ 1 := by exact_mod_cast h4
    omega
  obtain ⟨γ, -, -⟩ := maxHeight_ne_zero_iff.1 h2
  obtain ⟨x, -, -⟩ := γ.isBuilding.nontrivial 0 (Nat.zero_le _)
  exact ⟨γ.data.u x⟩

/-- **The step of the recursion for the classes with more than two components**, that is, with at least two components besides the marked sphere. Two statements are hypotheses here:
* `hgp`: a functor which is near the blocks the product of the values at the parts is in general position there;
* `hvia`: the data for a functor `Λ₀ ∘ r_q`. -/
theorem blockStep_of_several (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hb : 2 < b.numParts)
    (hgp : ∀ 𝒟 : Position × BClass H → ClassData δ, EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H) → EarlierInv R 𝒟 b →
      ∀ {W : Set (BldSpace δ)}, IsOpen W → (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ W → ∃ (h : α.IsMarked) (ht : α.data.top = 0), α.cls = b ∧ ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up) →
      ∀ {Λ : FormSpace δ → ℚ≥0}, (sphereClass R).IsOver (R.over W) (pullΛ R Λ) → (∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ W → IsBlockProductFor 𝒟 Λ h ht) →
      ∀ x, R.g x ∈ W → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x)
    (hvia : ¬ Position.Empty δ .block b → ∀ 𝒟 : Position × BClass H → ClassData δ, EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H) → EarlierInv R 𝒟 b → ViaSphereStep R 𝒟 b) : BlockStep R b := by
  classical
  intro 𝒟 hne h𝒟 hinv
  have hc := moduliCompact hn δ
  have I := stepStatements_marked hn R
  have hb' : Multiset.card b.1.1 ≠ 2 := fun h => by
    have h1 : b.numParts = 2 := h
    omega
  have hF := (isTameFredholm_rep hn hR).1
  have hU : IsOpen (blockU 𝒟 b) := isOpen_blockU hc h𝒟 hb' fun {_} h ht {_} hN => exists_comp_near h ht hN
  have hΛ := isOver_blockΛ hc h𝒟 hinv hb' hU (fun _ {_} h1 {_} h2 h3 h4 => isOver_prod_comp h1 h2 h3 h4) (Λ := blockΛ 𝒟) fun α h ht _ => isBlockProductFor_blockΛ 𝒟 h ht
  obtain ⟨V₀, Λ₀, V, d, g1, g2, g3, g4, g5, g6, g7, W, w1, w2, w3, w4, w5⟩ := exists_block_glued hn I hc h𝒟 hinv hb' hU hΛ (fun p t hp Λ hΛ => exists_isBlockProductFor hc h𝒟 hinv hb' hp hΛ)
    (fun p t hp Λ hΛ => exists_nhds_isBlockSol_of_collar hn hc h𝒟 hinv hb' hp hΛ) (fun p t hp V d hd hpV hco => exists_nhds_blockDiscs hn hc h𝒟 hinv hb' hp hd hpV hco) (exists_blockDiscField hc h𝒟 hinv hb')
  obtain ⟨q⟩ := nonempty_of_not_isEmpty hne hb
  have hv : ClassData.SphereVanish ⟨V₀, V₀, Λ₀, d⟩ := fun α hα => ((sphereClass_isOver_iff g1).1 g3).2 α hα ((g2 α hα).1 rfl)
  have htop : ∀ {α : Building H 3 (δ.δ 0).δ} {s : ℝ}, (buildingClass δ α, s) ∈ blockSols 𝒟 b → α.data.top = 0 := fun h => (mem_blockSols.1 h).2.choose_spec.choose
  have hprod := isBlockProductFor_viaU (q := q) hc h𝒟 hinv hb' w3 fun α h ht hα => (w5 α h ht hα).1
  obtain ⟨D, hD, e1, e2, e3, e4, e5, e6, e7⟩ := hvia hne 𝒟 h𝒟 hinv q V₀ Λ₀ V d g1 g2 g3 (g4 ▸ isCompact_blockSols hn I.collar I.unique I.compact hc h𝒟 (fun b' h1 h2 => (hinv b' h1 h2).sols) hb')
    (fun α ht s => by rw [g4]; exact or_iff_right fun h => by have := htop h; omega)
    (fun α hα hm => by
      have h1 : (buildingClass δ α, (0 : ℝ)) ∈ ClassData.sols ⟨V₀, V₀, Λ₀, d⟩ := by
        rw [g4]
        rcases Nat.eq_zero_or_pos α.data.top with ht | ht
        · exact Or.inl (mem_blockSols_zero hc h𝒟 hb' hα hm ht)
        · exact Or.inr (mem_prodSols_zero hc h𝒟 hα hm fun _ => ht)
      exact h1.1)
    g5 g6 g7 fun x hx hfl hpos => by
      obtain ⟨α, hα⟩ := exists_buildingClass (R.g x)
      have h := mem_markedSet.1 (hα ▸ hx.1)
      have ht : α.data.top = 0 := by rw [← hα, floors_buildingClass] at hfl; exact hfl
      rw [pullΛ_section hR hF.1.1.1 _ hα.symm] at hpos
      have h1 : (buildingClass δ α, (1 : ℝ)) ∈ ClassData.sols ⟨viaU q V₀, viaU q V₀, viaSphere q Λ₀, d⟩ := ClassData.mem_sols_one.2 ⟨hα ▸ hx, hpos⟩
      have h2 := ((mem_sols_viaSphere hv h).1 h1).2
      rw [g4] at h2
      have h3 : (buildingClass δ (α.setSphere h q), (1 : ℝ)) ∈ blockSols 𝒟 b := h2.resolve_right fun h3 => by
        have h4 : 1 ≤ α.data.top := (mem_prodSols.1 h3).2.1 (Or.inl rfl)
        omega
      refine hgp 𝒟 h𝒟 hinv (isOpen_viaU w1 q) (fun β hβ => ?_) (isOver_viaSphere_blocks hc h𝒟 hinv hb' w1 w3 hprod) hprod x (hα ▸ (buildingClass_mem_viaU h).2 (w2 ⟨_, h3, rfl⟩)) (by rwa [pullΛ_section hR hF.1.1.1 _ hα.symm])
      have k := mem_markedSet.1 hβ.1
      have k1 := w3 ((buildingClass_mem_viaU k).1 hβ)
      have kt : β.data.top = 0 := (mem_blockU.1 k1).choose_spec.choose
      obtain ⟨k2, k3⟩ := parts_of_viaU hc h𝒟 hinv hb' k kt k1
      exact ⟨k, kt, k2, fun i hi => (k3 i hi).2.2⟩
  exact ⟨D, hD, blockInv_viaSphere hc h𝒟 hinv hb' hne hv g4 g6 g7 w1 w2 w3 w5 e1 e2 e3 e4 e5 e6 e7 (Function.update_self _ _ _) fun a ha => Function.update_of_ne ha _ _⟩

end SFT

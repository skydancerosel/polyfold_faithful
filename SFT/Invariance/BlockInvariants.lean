import SFT.Invariance.SphereComp
import SFT.Invariance.SphereSolutions
import SFT.Perturbation.CoherentDiscsPropagate

/-!
# The conditions of the recursion for the buildings with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 16 and 18.

Let `α = b₁ ⊔ … ⊔ b_k ⊔ c` be a building with one floor and a marked sphere `c`. In the recursion over the keys `(block, b)` the data have to satisfy, besides the conditions `IsGood`, the following conditions, by which the solutions `α`, their values and their discs are determined by the parts `b_i ⊔ c`.

* **`HasBlockProduct`, `HasBlockSols`**: the value at a block is the product over its components, near the solutions with one floor (`ClassData.OneFloorSol`); `α` is a solution if and only if `∂̄α = 0` on `c` and all `b_i ⊔ c` are solutions for their keys (`IsBlockSol`). The condition on the discs is `Building.HasBlockDiscs`.
* `HasBlockSols.comp_mem`, `HasBlockSols.mem_of_comp`: the two directions of `HasBlockSols`.
* **`BlockInv`**: all conditions for the key `(block, b)`, together with the independence of the map on the marked sphere; `EarlierInv`: they hold for the earlier keys.
* `comp_key_eq_or_lt`, `data_comp_eq`, **`BlockInv.congr`**: the conditions depend only on the data at the key and at the earlier keys.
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

/-! ## 1. The conditions -/

/-- `α` is a **solution with one floor** of the data `D`, for some parameter `t`. -/
def ClassData.OneFloorSol (D : ClassData δ) (α : Building H 3 (δ.δ 0).δ) : Prop := α.data.top = 0 ∧ buildingClass δ α ∈ Prod.fst '' D.sols

/-- **The invariant on the values**: on an open set which contains all solutions with one floor, the value at a block is the product over its components, if the parts `b_i ⊔ c` belong to the sets `U` of their keys. In place of `IsBlockProduct`, which speaks of all of `D.U`. -/
def HasBlockProduct (𝒟 : Position × BClass H → ClassData δ) (D : ClassData δ) : Prop :=
  ∃ W : Set (BldSpace δ), IsOpen W ∧ (∀ α, D.OneFloorSol α → buildingClass δ α ∈ W) ∧
    ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ W → PartsMem 𝒟 h ht → IsBlockProductFor 𝒟 D.Λ h ht

/-- **The parts of `α` solve the equations with the parameter `t`**: `∂̄α = 0` on the marked sphere, and every `b_i ⊔ c` is a solution for its key. If `α` is the marked sphere only, then this says that it is constant and `t ∈ [0, 1]`. -/
def IsBlockSol (𝒟 : Position × BClass H → ClassData δ) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (t : ℝ) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧ SphereZero α.cr ∧ ∀ i, i ≠ sphereIdx h → (buildingClass δ (comp h ht i), t) ∈ (𝒟 (.block, (comp h ht i).cls)).sols

/-- **The invariant on the solutions**: a building with one floor in the class `b` is a solution for the parameter `t` if and only if its parts are. -/
def HasBlockSols (𝒟 : Position × BClass H → ClassData δ) (b : BClass H) : Prop :=
  ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0) (t : ℝ), α.cls = b → ((buildingClass δ α, t) ∈ (𝒟 (.block, b)).sols ↔ IsBlockSol 𝒟 h ht t)

/-- The set `W` may be replaced by every smaller open set which still contains the solutions with one floor. -/
theorem HasBlockProduct.exists_subset {𝒟 : Position × BClass H → ClassData δ} {D : ClassData δ} (h : HasBlockProduct 𝒟 D) {W' : Set (BldSpace δ)} (hW : IsOpen W') (hs : ∀ α, D.OneFloorSol α → buildingClass δ α ∈ W') :
    ∃ W ⊆ W', IsOpen W ∧ (∀ α, D.OneFloorSol α → buildingClass δ α ∈ W) ∧
      ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ W → PartsMem 𝒟 h ht → IsBlockProductFor 𝒟 D.Λ h ht :=
  let ⟨W, h1, h2, h3⟩ := h; ⟨W ∩ W', inter_subset_right, h1.inter hW, fun α hα => ⟨h2 α hα, hs α hα⟩, fun α h ht hα => h3 α h ht hα.1⟩

/-- The parts of a solution with one floor are solutions. -/
theorem HasBlockSols.comp_mem {𝒟 : Position × BClass H → ClassData δ} {α : Building H 3 (δ.δ 0).δ} (hS : HasBlockSols 𝒟 α.cls) (h : α.IsMarked) (ht : α.data.top = 0) {t : ℝ} (hα : (buildingClass δ α, t) ∈ (𝒟 (.block, α.cls)).sols) :
    ∀ i, i ≠ sphereIdx h → (buildingClass δ (comp h ht i), t) ∈ (𝒟 (.block, (comp h ht i).cls)).sols := ((hS α h ht t rfl).1 hα).2.2

/-- **If there is a component besides the sphere, then a building whose parts are solutions is a solution**: the conditions on `t` and on the marked sphere follow from those for the parts. -/
theorem HasBlockSols.mem_of_comp {𝒟 : Position × BClass H → ClassData δ} {α : Building H 3 (δ.δ 0).δ} (hS : HasBlockSols 𝒟 α.cls) (h : α.IsMarked) (ht : α.data.top = 0) {t : ℝ} {i₀ : α.dom.PieceIdx} (h0 : i₀ ≠ sphereIdx h)
    (hU : (𝒟 (.block, (comp h ht i₀).cls)).U ⊆ (𝒟 (.block, (comp h ht i₀).cls)).Up) (hv : (𝒟 (.block, (comp h ht i₀).cls)).SphereVanish)
    (hi : ∀ i, i ≠ sphereIdx h → (buildingClass δ (comp h ht i), t) ∈ (𝒟 (.block, (comp h ht i).cls)).sols) : (buildingClass δ α, t) ∈ (𝒟 (.block, α.cls)).sols := by
  obtain ⟨h1, h2, e, h3, h4⟩ := ClassData.mem_sols.1 (hi i₀ h0)
  refine (hS α h ht t rfl).2 ⟨h2, ?_, hi⟩
  rw [← sphereZero_resPart (isPart_withSphere h ht i₀) ((mark_subset_sphereIdx h).trans subset_union_right), resPart_cr]
  exact h4 ▸ (hv _ (hU h1) e h3).smul t

/-- **The conditions on the data of the key `(block, b)`** in the recursion, besides `IsGood`. -/
structure BlockInv (R : CRRep δ) (𝒟 : Position × BClass H → ClassData δ) (b : BClass H) : Prop where
  /-- there is no perturbation on the marked sphere -/
  isOver : (sphereClass R).IsOver (R.over (𝒟 (.block, b)).Up) (pullΛ R (𝒟 (.block, b)).Λ)
  /-- the data do not depend on the map on the marked sphere -/
  free : (𝒟 (.block, b)).SphereFree
  /-- the discs do not depend on the map on the marked sphere -/
  discsFree : (𝒟 (.block, b)).HasSphereFreeDiscs
  product : HasBlockProduct 𝒟 (𝒟 (.block, b))
  discs : HasBlockDiscs 𝒟 (𝒟 (.block, b))
  sols : HasBlockSols 𝒟 b

/-- **The conditions hold for the earlier keys** `(block, b')` which are not empty. -/
def EarlierInv (R : CRRep δ) (𝒟 : Position × BClass H → ClassData δ) (b : BClass H) : Prop :=
  letI := markedDataKeys δ; ∀ b' : BClass H, ¬ DataKeys.IsEmpty (δ := δ) ((.block, b') : Position × BClass H) → DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b) → BlockInv R 𝒟 b'

/-- An open set of the space of buildings is open in the charts. -/
theorem isLevelOpen_buildingClass (R : CRRep δ) {V : Set (BldSpace δ)} (hV : IsOpen V) : IsLevelOpen {α : Building H 3 (δ.δ 0).δ | buildingClass δ α ∈ V} := by
  have h2 := isLevelOpen_preimage_orb (a := R) (hV.preimage R.S.γ.continuous)
  have e : orb R ⁻¹' (R.S.γ ⁻¹' V) = {α : Building H 3 (δ.δ 0).δ | buildingClass δ α ∈ V} := by
    ext α; change R.S.γ (orb R α) ∈ V ↔ _; rw [γ_orb]; exact Iff.rfl
  rwa [e] at h2

/-! ## 2. The conditions read earlier data only -/

section Congr

variable {𝒟 𝒟' : Position × BClass H → ClassData δ} {α : Building H 3 (δ.δ 0).δ}

/-- If there is only one component besides the sphere, then the part `b₁ ⊔ c` has the class of `α`. -/
theorem cls_comp_of_one (h : α.IsMarked) (ht : α.data.top = 0) {i : α.dom.PieceIdx} (hi : ∀ j, j = i ∨ j = sphereIdx h) : (comp h ht i).cls = α.cls := by
  obtain ⟨f, -⟩ := exists_iso_part (isPart_withSphere h ht i) (withSphere_eq_univ h hi)
  exact (cls_eq_of_iso f).symm

/-- **The key of a part `b_i ⊔ c` is that of `α` or an earlier one**, if the keys of the parts are not empty. -/
theorem comp_key_eq_or_lt (hc : ModuliCompact δ) (h : α.IsMarked) (ht : α.data.top = 0) (hne : letI := markedDataKeys δ; ∀ i, i ≠ sphereIdx h → ¬ DataKeys.IsEmpty (δ := δ) ((.block, (comp h ht i).cls) : Position × BClass H)) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) :
    letI := markedDataKeys δ; (comp h ht i).cls = α.cls ∨ DataKeys.Lt δ ((.block, (comp h ht i).cls) : Position × BClass H) (.block, α.cls) := by
  let := markedDataKeys δ
  by_cases h1 : ∃ j, j ≠ sphereIdx h ∧ i ≠ j
  · obtain ⟨j, hj, hij⟩ := h1
    exact .inr (comp_key_lt hc h ht hne hi hj hij)
  · push Not at h1
    exact .inl (cls_comp_of_one h ht fun j => (Classical.em (j = sphereIdx h)).symm.imp (fun h2 => (h1 j h2).symm) id)

/-- **Two families of data which agree at the key of `α` and at the earlier keys agree at the keys of the parts `b_i ⊔ c`**, if the sets `U` of the first one are not empty there. -/
theorem data_comp_eq (hc : ModuliCompact δ) (h : α.IsMarked) (ht : α.data.top = 0) (h0 : letI := markedDataKeys δ; ∀ a, DataKeys.IsEmpty (δ := δ) a → 𝒟 a = ClassData.empty) (he : 𝒟 (.block, α.cls) = 𝒟' (.block, α.cls))
    (hlt : letI := markedDataKeys δ; ∀ a, DataKeys.Lt δ a ((.block, α.cls) : Position × BClass H) → 𝒟 a = 𝒟' a) (hne : ∀ i, i ≠ sphereIdx h → (𝒟 (.block, (comp h ht i).cls)).U.Nonempty) (i : α.dom.PieceIdx) (hi : i ≠ sphereIdx h) :
    𝒟 (.block, (comp h ht i).cls) = 𝒟' (.block, (comp h ht i).cls) := by
  let := markedDataKeys δ
  have h1 : ∀ i, i ≠ sphereIdx h → ¬ DataKeys.IsEmpty (δ := δ) ((.block, (comp h ht i).cls) : Position × BClass H) := fun i hi hp => by
    obtain ⟨z, hz⟩ := hne i hi
    rw [h0 _ hp] at hz
    exact hz
  rcases comp_key_eq_or_lt hc h ht h1 hi with h2 | h2
  · rw [h2]; exact he
  · exact hlt _ h2

variable (hc : ModuliCompact δ) (h0 : letI := markedDataKeys δ; ∀ a, DataKeys.IsEmpty (δ := δ) a → 𝒟 a = ClassData.empty) (h0' : letI := markedDataKeys δ; ∀ a, DataKeys.IsEmpty (δ := δ) a → 𝒟' a = ClassData.empty)
  {b : BClass H} (he : 𝒟 (.block, b) = 𝒟' (.block, b)) (hlt : letI := markedDataKeys δ; ∀ a, DataKeys.Lt δ a ((.block, b) : Position × BClass H) → 𝒟 a = 𝒟' a)

include hc h0 he hlt

theorem IsBlockSol.congr {h : α.IsMarked} {ht : α.data.top = 0} {t : ℝ} (hb : α.cls = b) (hs : IsBlockSol 𝒟 h ht t) : IsBlockSol 𝒟' h ht t := by
  subst hb
  exact ⟨hs.1, hs.2.1, fun i hi => data_comp_eq hc h ht h0 he hlt (fun i hi => ⟨_, (hs.2.2 i hi).1⟩) i hi ▸ hs.2.2 i hi⟩

omit h0 in
include h0' in
/-- If the parts belong to the sets `U` of `𝒟'`, then the two families agree at their keys. -/
theorem data_comp_eq_of_partsMem (h : α.IsMarked) (ht : α.data.top = 0) (hb : α.cls = b) (hp : PartsMem 𝒟' h ht) (i : α.dom.PieceIdx) (hi : i ≠ sphereIdx h) : 𝒟 (.block, (comp h ht i).cls) = 𝒟' (.block, (comp h ht i).cls) := by
  subst hb
  exact (data_comp_eq hc h ht h0' he.symm (fun a ha => (hlt a ha).symm) (fun i hi => ⟨_, hp i hi⟩) i hi).symm

include h0'

/-- **The conditions for the key `(block, b)` depend only on the data at this key and at the earlier keys**, if the empty keys have the empty data and the buildings of the set `U` of the key have the class `b`. -/
theorem BlockInv.congr {R : CRRep δ} (hU : letI := markedDataKeys δ; (𝒟 (.block, b)).U ⊆ DataKeys.memSet ((.block, b) : Position × BClass H)) (h : BlockInv R 𝒟 b) : BlockInv R 𝒟' b := by
  let := markedDataKeys δ
  have hcl : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ DataKeys.memSet ((.block, b) : Position × BClass H) → α.cls = b := fun α hα => DataKeys.cls_eq _ α ((DataKeys.mem_memSet _ α).1 hα)
  have hso : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' (𝒟 (.block, b)).sols → buildingClass δ α ∈ DataKeys.memSet ((.block, b) : Position × BClass H) := by
    rintro α ⟨q, hq, h1⟩
    exact h1 ▸ hU hq.1
  have key := fun {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) => data_comp_eq_of_partsMem (α := α) hc h0' he hlt h ht
  have keyM : ∀ {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0), α.cls = b → PartsMem 𝒟' h ht → PartsMem 𝒟 h ht := fun h ht hb hp i hi => by rw [key h ht hb hp i hi]; exact hp i hi
  refine ⟨he ▸ h.isOver, he ▸ h.free, he ▸ h.discsFree, ?_, ?_, fun α hm ht t hb => ?_⟩
  · obtain ⟨W, h0W, h1, h2, h3⟩ := h.product.exists_subset (DataKeys.isClopen_memSet ((.block, b) : Position × BClass H)).isOpen fun α hα => hso α hα.2
    rw [← he]
    refine ⟨W, h1, h2, fun α hm ht hα hp e => ?_⟩
    have hb := hcl α (h0W hα)
    rw [h3 α hm ht hα (keyM hm ht hb hp) e]
    classical
    refine if_congr Iff.rfl (Finset.prod_congr rfl fun i _ => ?_) rfl
    rw [key hm ht hb hp i.1 i.2]
  · have hW : IsLevelOpen {α : Building H 3 (δ.δ 0).δ | buildingClass δ α ∈ DataKeys.memSet ((.block, b) : Position × BClass H)} := isLevelOpen_buildingClass R (DataKeys.isClopen_memSet _).isOpen
    obtain ⟨V, h1, h2, h3, h4⟩ := h.discs.exists_subset hW fun α hα _ => hso α hα
    rw [← he]
    refine ⟨V, h2, h3, fun α hα hm ht hp i hi x hx => ?_⟩
    have hb := hcl α (h1 hα)
    rw [← key hm ht hb hp i hi]
    exact h4 α hα hm ht (keyM hm ht hb hp) i hi x hx
  · rw [← he, h.sols α hm ht t hb]
    exact ⟨IsBlockSol.congr hc h0 he hlt hb, IsBlockSol.congr hc h0' he.symm (fun a ha => (hlt a ha).symm) hb⟩

end Congr

end SFT

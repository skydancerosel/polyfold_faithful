import SFT.Invariance.BlockDiscField
import SFT.Invariance.SpherePieces
import SFT.Invariance.SphereStepStatement

/-!
# Blocks and the replacement of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 18.

Let `α` be a building with one floor and a marked sphere `c`, and let `r_q α` be the building with the constant map with the value `q` on `c`. If the data of the parts `b_i ⊔ c` do not depend on the map on the marked sphere, then the statements on blocks hold for `r_q α` if and only if they hold for `α`.

* `isBlockSol_setSphere`: the parts of `α` are solutions if and only if `∂̄α = 0` on the marked sphere and the parts of `r_q α` are solutions.
* `isBlockProductFor_viaSphere`: if `Λ` is at `r_q α` the product of the values at the parts, then so is `Λ ∘ r_q` at `α`.
* `isBlockDiscsFor_discVia`: if the discs `d` at `r_q α` are those of the parts, then so are the discs `d ∘ r_q` at `α`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

local instance pieceIdxFintypeVia (X : NodedSurface) : Fintype X.PieceIdx := Fintype.ofFinite _

namespace Building

variable {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx) (q : Q)

/-- The class of a part does not change. -/
theorem cls_comp_setSphere : (comp (h.setSphere q) ht i).cls = (comp h ht i).cls := by
  obtain ⟨f, -⟩ := comp_setSphere h ht i q (h.setSphere q)
  exact (cls_eq_of_iso f).symm.trans (cls_setSphere _ _)

/-- The part of `r_q α` is `r_q` of the part of `α`. -/
theorem buildingClass_comp_setSphere : buildingClass δ (comp (h.setSphere q) ht i) = buildingClass δ ((comp h ht i).setSphere (comp_isMarked h ht i) q) :=
  let ⟨f, _⟩ := comp_setSphere h ht i q (h.setSphere q); buildingClass_eq.2 ⟨f⟩

/-- **The restriction to a part commutes with the replacement of the marked sphere**, for forms. -/
theorem formClass_resComp_setSphere (e : α.Forms) : formClass (comp (h.setSphere q) ht i) (resComp (h.setSphere q) ht i (α.setSphereForm h q e)) =
    formClass ((comp h ht i).setSphere (comp_isMarked h ht i) q) ((comp h ht i).setSphereForm (comp_isMarked h ht i) q (resComp h ht i e)) := by
  obtain ⟨f, hf⟩ := comp_setSphere h ht i q (h.setSphere q)
  rw [← formClass_iso f]
  refine congrArg _ (Forms.ext_eval fun z w => ?_)
  obtain ⟨y, rfl⟩ := f.φ.surjective z
  have hA := agree_part (isPart_withSphere h ht i)
  have hi : ∀ z v, tm _ _ (compIncl h ht i) z v = v := fun z v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl α.dom (isPart_withSphere h ht i).clopen z)
  have hi' : ∀ z v, tm _ _ (compIncl (h.setSphere q) ht i) z v = v := fun z v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl α.dom (isPart_withSphere (h.setSphere q) ht i).clopen z)
  have h3 : ∀ v, f.φ.D y v = v := fun v => by
    have h4 : ∀ k : (comp (h.setSphere q) ht i).dom.S → α.dom.S, k = compIncl (h.setSphere q) ht i → tm (comp (h.setSphere q) ht i).dom α.dom k y v = v := by rintro _ rfl; exact hi' y v
    have h5 := h4 (fun y => compIncl h ht i (f.φ.φ y)) (funext hf)
    exact ((hi _ _).symm.trans (hA.emb.tm_comp (NodedSurface.isEmb_iso f.φ) y v).symm).trans h5
  have h5 : (f.actCLE (resComp (h.setSphere q) ht i (α.setSphereForm h q e))).eval (f.φ.φ y) w = (resComp (h.setSphere q) ht i (α.setSphereForm h q e)).eval y w := by
    have h6 := f.act_apply_φ (resComp (h.setSphere q) ht i (α.setSphereForm h q e)).down y w
    rw [h3 w] at h6
    exact h6
  refine h5.trans ((resPart_eval (isPart_withSphere (h.setSphere q) ht i) _ y w).trans ?_)
  have h7 : partIncl (isPart_withSphere (h.setSphere q) ht i) y = compIncl h ht i (f.φ.φ y) := (hf y).symm
  by_cases hs : f.φ.φ y ∈ (comp h ht i).sphereSet
  · have h8 : partIncl (isPart_withSphere (h.setSphere q) ht i) y ∈ α.sphereSet := h7 ▸ (mem_sphereSet_comp h ht i _).2 hs
    exact (congrArg (fun L : E2 →L[ℝ] ℝ × E => L w) (setSphereForm_mem h e h8)).trans (congrArg (fun L : E2 →L[ℝ] ℝ × E => L w) (setSphereForm_mem (comp_isMarked h ht i) (resComp h ht i e) hs)).symm
  · have h8 : partIncl (isPart_withSphere (h.setSphere q) ht i) y ∉ α.sphereSet := fun h9 => hs ((mem_sphereSet_comp h ht i _).1 (h7 ▸ h9))
    refine (congrArg (fun L : E2 →L[ℝ] ℝ × E => L w) (setSphereForm_notMem h e h8)).trans (Eq.trans ?_ (congrArg (fun L : E2 →L[ℝ] ℝ × E => L w) (setSphereForm_notMem (comp_isMarked h ht i) (resComp h ht i e) hs)).symm)
    refine Eq.trans ?_ (resPart_eval (isPart_withSphere h ht i) e (f.φ.φ y) w).symm
    exact congrArg (fun z => e.eval z w) h7

end Building

/-- Products over two subtypes with the same elements. -/
theorem prod_subtype_congr {ι : Type*} {p p' : ι → Prop} (hp : ∀ i, p i ↔ p' i) (i₁ : Fintype {i // p i}) (i₂ : Fintype {i // p' i}) (f g : ι → ℚ≥0) (h : ∀ i, p' i → f i = g i) :
    (@Finset.prod _ _ _ (@Finset.univ _ i₁) fun i => f i.1) = @Finset.prod _ _ _ (@Finset.univ _ i₂) fun i => g i.1 :=
  Fintype.prod_equiv (Equiv.subtypeEquivRight hp) _ _ fun i => h i.1 ((hp _).1 i.2)

section Block

variable {𝒟 : Position × BClass H → ClassData δ} {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (q : Q)

/-- **The parts of `α` and those of `r_q α` are solutions at the same time**, if `∂̄α = 0` on the marked sphere and the data of the parts do not depend on the map on the marked sphere. -/
theorem isBlockSol_setSphere (hD : ∀ i, i ≠ sphereIdx h → (𝒟 (.block, (comp h ht i).cls)).SphereFree ∧ (𝒟 (.block, (comp h ht i).cls)).SphereVanish ∧ (𝒟 (.block, (comp h ht i).cls)).U ⊆ (𝒟 (.block, (comp h ht i).cls)).Up) {t : ℝ} :
    IsBlockSol 𝒟 h ht t ↔ SphereZero α.cr ∧ IsBlockSol 𝒟 (h.setSphere q) ht t := by
  have key : ∀ i, i ≠ sphereIdx h → ((buildingClass δ (comp h ht i), t) ∈ (𝒟 (.block, (comp h ht i).cls)).sols ↔ SphereZero (comp h ht i).cr ∧ (buildingClass δ (comp (h.setSphere q) ht i), t) ∈ (𝒟 (.block, (comp (h.setSphere q) ht i).cls)).sols) := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := hD i hi
    rw [buildingClass_comp_setSphere, cls_comp_setSphere]
    exact h1.mem_sols_setSphere h2 h3 (comp_isMarked h ht i) q
  have hz : SphereZero (α.setSphere h q).cr := by rw [← setSphereForm_cr h]; exact sphereZero_setSphereForm h _
  have hz' : ∀ i, SphereZero (comp h ht i).cr ↔ SphereZero α.cr := fun i => by
    rw [← resPart_cr (isPart_withSphere h ht i)]
    exact sphereZero_resPart _ ((mark_subset_sphereIdx h).trans subset_union_right) _
  have hs : sphereIdx (h.setSphere q) = sphereIdx h := sphereIdx_setSphere h q _
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, hz, fun i hi => ((key i fun h4 => hi (h4.trans hs.symm)).1 (h3 i fun h4 => hi (h4.trans hs.symm))).2⟩
  · rintro ⟨h2, h1, -, h3⟩
    exact ⟨h1, h2, fun i hi => (key i hi).2 ⟨(hz' i).2 h2, h3 i fun h4 => hi (h4.trans hs)⟩⟩

/-- The value of the data of a part does not change under the replacement of the marked sphere. -/
theorem value_comp_setSphere (i : α.dom.PieceIdx) (h1 : (𝒟 (.block, (comp h ht i).cls)).SphereFree) (h2 : buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up) {e : α.Forms} (hz : SphereZero e) :
    (𝒟 (.block, (comp (h.setSphere q) ht i).cls)).Λ (formClass (comp (h.setSphere q) ht i) (resComp (h.setSphere q) ht i (α.setSphereForm h q e))) =
      (𝒟 (.block, (comp h ht i).cls)).Λ (formClass (comp h ht i) (resComp h ht i e)) := by
  classical
  have h3 := h1.value (formClass (comp h ht i) (resComp h ht i e)) h2 q
  have h4 : SphereZero (resComp h ht i e) := (sphereZero_resPart (isPart_withSphere h ht i) ((mark_subset_sphereIdx h).trans subset_union_right) e).2 hz
  have h5 := viaSphere_formClass (q := q) (Λ := (𝒟 (.block, (comp h ht i).cls)).Λ) (comp_isMarked h ht i) (resComp h ht i e)
  rw [if_pos h4] at h5
  rw [formClass_resComp_setSphere, cls_comp_setSphere]
  exact h5.symm.trans h3

/-- **The product formula for `Λ ∘ r_q`** at `α` follows from that for `Λ` at `r_q α`, if the data of the parts do not depend on the map on the marked sphere. -/
theorem isBlockProductFor_viaSphere {Λ : FormSpace δ → ℚ≥0} (hD : ∀ i, i ≠ sphereIdx h → (𝒟 (.block, (comp h ht i).cls)).SphereFree ∧ buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up)
    (hΛ : IsBlockProductFor 𝒟 Λ (h.setSphere q) ht) : IsBlockProductFor 𝒟 (viaSphere q Λ) h ht := by
  intro e
  by_cases hz : SphereZero e
  · have h1 := (hΛ (α.setSphereForm h q e)).trans (if_pos (sphereZero_setSphereForm (q := q) h e))
    exact (((viaSphere_formClass h e).trans (if_pos hz)).trans (h1.trans (prod_subtype_congr (ι := α.dom.PieceIdx) (fun i => iff_of_eq (congrArg (fun j : α.dom.PieceIdx => i ≠ j) (sphereIdx_setSphere h q (h.setSphere q)))) _ _
      (fun i => (𝒟 (.block, (comp (h.setSphere q) ht i).cls)).Λ (formClass (comp (h.setSphere q) ht i) (resComp (h.setSphere q) ht i (α.setSphereForm h q e))))
      (fun i => (𝒟 (.block, (comp h ht i).cls)).Λ (formClass (comp h ht i) (resComp h ht i e))) fun i hi => value_comp_setSphere h ht q i (hD i hi).1 (hD i hi).2 hz))).trans (if_pos hz).symm
  · exact ((viaSphere_formClass h e).trans (if_neg hz)).trans (if_neg hz).symm

/-- **The discs `d ∘ r_q`** at `α` are those of the parts, if this holds for `d` at `r_q α` and if the discs of the parts do not depend on the map on the marked sphere. -/
theorem isBlockDiscsFor_discVia {d : DiscFam δ} {V : BClass H → Set (Building H 3 (δ.δ 0).δ)} (hV : ∀ i, i ≠ sphereIdx h → comp h ht i ∈ V (comp h ht i).cls ∧ IsDiscField (V (comp h ht i).cls) (𝒟 (.block, (comp h ht i).cls)).d ∧
      ∀ β ∈ V (comp h ht i).cls, ∀ (hβ : β.IsMarked) (q : Q), β.setSphere hβ q ∈ V (comp h ht i).cls ∧ ∀ ζ ∈ β.data.neg ∪ β.data.pos, (𝒟 (.block, (comp h ht i).cls)).d (β.setSphere hβ q) ζ = (𝒟 (.block, (comp h ht i).cls)).d β ζ)
    (hd : IsBlockDiscsFor 𝒟 d (h.setSphere q) ht) : IsBlockDiscsFor 𝒟 (discVia q d) h ht := fun i hi x hx => by
  have hs : sphereIdx (h.setSphere q) = sphereIdx h := sphereIdx_setSphere h q _
  obtain ⟨h1, h2, h3⟩ := hV i hi
  obtain ⟨h4, h5⟩ := h3 _ h1 (comp_isMarked h ht i) q
  obtain ⟨f, hf⟩ := comp_setSphere h ht i q (h.setSphere q)
  obtain ⟨y, rfl⟩ := f.φ.surjective x
  have hy : y ∈ (comp (h.setSphere q) ht i).data.neg ∪ (comp (h.setSphere q) ht i).data.pos := (f.mem_free y).1 hx
  have h6 := hd i (fun h7 => hi (h7.trans hs)) y hy
  rw [cls_comp_setSphere] at h6
  rw [discVia_apply q d h, ← h5 _ hx]
  exact DiscAlong.of_iso (agree_part (isPart_withSphere h ht i)).emb f.φ hf (h2.natural _ _ f (h2.invariant _ _ ⟨f.symm⟩ h4) y hy) h6 _ rfl

end Block

end SFT

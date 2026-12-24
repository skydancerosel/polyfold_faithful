import GWMemoir.General.StabilizationMapGerm
import GWMemoir.General.StabilizationLabels

/-!
# Forgetting several marked points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Lemma 2.17 and Proposition 2.18.
The stabilization in families after forgetting finitely many marked points is the composition of the stabilizations after
forgetting one point at a time.  The arithmetic genus and the numbers of the other marked points do not change under
stabilization, so that the condition `2g + m ≥ 3` holds at every step.

## Main results

* `MarkedSurface.StabilizesTo.ncard_marks_eq`: the number of marked points of a stabilization.
* `HasStabilizationGerm.exists_stabilizesTo_center`: the centre `γ` is a stabilization of the centre `α`.
* **`stabilizationInFamilies_of_single`**: stabilization in families from the case of one marked point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology

noncomputable section

namespace GWMemoir.General

open MarkedSurface LocalFamily

variable {L : Type}

/-- A stabilization has the same number of marked points. -/
theorem MarkedSurface.StabilizesTo.ncard_marks_eq {α γ : MarkedSurface L} {E : γ.X.S → α.X.S} (h : StabilizesTo α γ E)
    (hα : α.Admissible) : γ.marks.ncard = α.marks.ncard := by
  induction h with
  | iso g => exact g.ncard_marks
  | step h _ ih => exact (ih (h.admissible hα)).trans (h.invariants hα).2.2.1

/-- **The centre `γ` is a stabilization of the centre `α`** without the marked points with labels in `S`. -/
theorem HasStabilizationGerm.exists_stabilizesTo_center {κ : GluingProfile} {α γ : MarkedSurface L} {F : LocalFamily α}
    {F' : LocalFamily γ} {S : Set L} (h : HasStabilizationGerm κ F F' S) :
    ∃ E : γ.X.S → α.X.S, StabilizesTo (α.eraseSet S) γ E := by
  obtain ⟨μ, E, h0, h1⟩ := h
  have h2 : ∃ E₁, StabilizesTo ((F.surf κ 0).eraseSet S) (F'.surf κ 0) E₁ := by
    rw [← h0]; exact ⟨_, h1.self_of_nhds.2.2.1⟩
  obtain ⟨E₁, h3⟩ := h2
  exact ⟨_, (h3.iso_left ((F.isoZero κ).symm.eraseSet S)).iso_right (F'.isoZero κ)⟩

/-- **Stabilization in families** from the case of one marked point. -/
theorem stabilizationInFamilies_of_single
    (h1 : ∀ (α : MarkedSurface L) (l : L) (z : α.X.S), α.Admissible → α.IsStable → α.P l = {z} →
      3 ≤ 2 * α.X.arithGenus + (α.eraseSet {l}).marks.ncard → ∀ F : LocalFamily α,
        ∃ (γ : MarkedSurface L) (F' : LocalFamily γ), IsUniversalFamily .logarithmic F' ∧
          HasStabilizationGerm .logarithmic F F' {l})
    (hU : HasUniversalFamilies L .logarithmic) : StabilizationInFamilies L := by
  -- the statement for all families, by induction over the number of labels
  have key : ∀ S : Set L, S.Finite → ∀ α : MarkedSurface L, α.Admissible → α.IsStable → (∀ l ∈ S, ∃ x, α.P l = {x}) →
      3 ≤ 2 * α.X.arithGenus + (α.eraseSet S).marks.ncard → ∀ F : LocalFamily α,
        ∃ (γ : MarkedSurface L) (F' : LocalFamily γ), IsUniversalFamily .logarithmic F' ∧
          HasStabilizationGerm .logarithmic F F' S := fun S hS => by
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      intro α hα hst _ _ F
      obtain ⟨F', hF'⟩ := hU (α.eraseSet ∅) (hα.eraseSet ∅) (by rw [eraseSet_empty]; exact hst)
      exact ⟨_, F', hF', hasStabilizationGerm_of_isStable hα hF'.universal⟩
    | @insert l S hl _ ih =>
      intro α hα hst hP h3 F
      have hu : ({l} ∪ S : Set L) = insert l S := singleton_union
      have hle : (α.eraseSet (insert l S)).marks.ncard ≤ (α.eraseSet {l}).marks.ncard := by
        rw [← hu, ← eraseSet_eraseSet]
        exact ncard_le_ncard marks_eraseSet_subset (hα.eraseSet {l}).finite
      obtain ⟨z, hz⟩ := hP l (mem_insert l S)
      obtain ⟨β, F₁, hF₁, hG₁⟩ := h1 α l z hα hst hz (by omega) F
      obtain ⟨E, hE⟩ := hG₁.exists_stabilizesTo_center
      have hα' := hα.eraseSet {l}
      -- the numbers for the new centre
      have hg : β.X.arithGenus = α.X.arithGenus := hE.arithGenus_eq hα'
      have hm : (β.eraseSet S).marks.ncard = (α.eraseSet (insert l S)).marks.ncard := by
        rw [← hu, ← eraseSet_eraseSet]
        exact (hE.eraseSet hα'.finite S).ncard_marks_eq (hα'.eraseSet S)
      have hP' : ∀ l' ∈ S, ∃ x, β.P l' = {x} := fun l' hl' => by
        obtain ⟨x, hx⟩ := hP l' (mem_insert_of_mem l hl')
        have hne : l' ∉ ({l} : Set L) := fun h => hl (mem_singleton_iff.1 h ▸ hl')
        refine ncard_eq_one.1 ((hE.ncard_eq hα' l').trans ?_)
        rw [eraseSet_P_of_notMem hne, hx]; exact ncard_singleton x
      obtain ⟨γ, F₂, hF₂, hG₂⟩ := ih β hF₁.adm hF₁.stable_center hP' (by rw [hg, hm]; exact h3) F₁
      exact ⟨γ, F₂, hF₂, hu ▸ hG₁.comp hα hG₂⟩
  intro α S hα hst hP h3 F _
  refine key S ?_ α hα hst hP h3 F
  -- the labels in `S` belong to different marked points
  choose x hx using hP
  have hx' : ∀ l hl, x l hl ∈ α.P l := fun l hl => by rw [hx l hl]; rfl
  have hfin : Finite α.marks := hα.finite
  let f : S → α.marks := fun l => ⟨x l.1 l.2, mem_iUnion_of_mem l.1 (hx' l.1 l.2)⟩
  have hf : Function.Injective f := fun l l' h => Subtype.ext (by_contra fun hll =>
    disjoint_left.1 (hα.disjoint l.1 l'.1 hll) (hx' l.1 l.2) (by
      have h4 : x l.1 l.2 = x l'.1 l'.2 := congrArg Subtype.val h
      rw [h4]; exact hx' l'.1 l'.2))
  exact Finite.of_injective f hf

end GWMemoir.General

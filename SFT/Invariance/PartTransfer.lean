import SFT.Invariance.MarkedBlock
import SFT.Perturbation.EndDepth
import SFT.Building.CylPlus

/-!
# Isomorphisms of domains and their restrictions to parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 13.

Let `α` be a building with one floor, `W` a part of it, and `Φ : α|_W ≅ β`.

* `Building.incOf hp Φ : β → α`: the inclusion of the part, read in `β`; `Building.resOf hp Φ`: the restriction of the forms, as a form along `β`.
* **`Building.exists_transfer`**: an isomorphism `e` of the domains of `α` and `α'` which maps the part `W` onto the part `W'` gives an isomorphism of the domains of `β` and `β'` over the inclusions.
* **`Building.agreesAlong_transfer`**: if `α` and `α'` agree along `e` off a set `S`, then `β` and `β'` agree along the restriction off the preimage of `S`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

variable {α α' β β' : Building H 3 (δ.δ 0).δ} {W : Set α.dom.S} {W' : Set α'.dom.S} {l l' : ℕ}

/-- **The inclusion of the part `W`**, read in the building `β ≅ α|_W`. -/
def incOf (hp : α.data.IsPart W l l) (Φ : (part hp).Iso β) (ζ : β.dom.S) : α.dom.S := partIncl hp (Φ.φ.symm.φ ζ)

variable (hp : α.data.IsPart W l l) (Φ : (part hp).Iso β) (hp' : α'.data.IsPart W' l' l') (Φ' : (part hp').Iso β')

theorem incOf_apply (x : (part hp).dom.S) : incOf hp Φ (Φ.φ.φ x) = partIncl hp x := congrArg (partIncl hp) (Φ.φ.symm_φ_apply x)

theorem isEmb_incOf : NodedSurface.IsEmb (X := α.dom) (Y := β.dom) (incOf hp Φ) := (agree_part hp).emb.comp (NodedSurface.isEmb_iso Φ.φ.symm)

theorem range_incOf : range (incOf hp Φ) = W :=
   (Φ.φ.symm.φ.surjective.range_comp (partIncl hp)).trans (α.dom.range_incl hp.clopen)

theorem tm_incOf (ζ : β.dom.S) (v : E2) : tm β.dom α.dom (incOf hp Φ) ζ v = Φ.φ.symm.D ζ v := by
  refine ((agree_part hp).emb.tm_comp (NodedSurface.isEmb_iso Φ.φ.symm) ζ v).trans ?_
  exact congrArg (fun L : E2 →L[ℝ] E2 => L (Φ.φ.symm.D ζ v)) (NodedSurface.tm_incl α.dom hp.clopen (Φ.φ.symm.φ ζ))

theorem nodes_incOf (ζ ζ' : β.dom.S) : s(incOf hp Φ ζ, incOf hp Φ ζ') ∈ α.dom.nodes ↔ s(ζ, ζ') ∈ β.dom.nodes := ((agree_part hp).nodes _ _).trans (Φ.φ.symm.mem_nodes_iff ζ ζ')

section Flat

variable (hα : α.data.IsFlat)
include hα

include hp Φ in
theorem isFlat_of_iso_part : β.data.IsFlat := by
  have h0 : l = 0 := by
    obtain ⟨x, -, hx, -⟩ := hp.nontrivial l le_rfl le_rfl
    exact hx.symm.trans (hα.floor x)
  subst h0
  exact β.isBuilding.isFlat (Φ.top.trans (Nat.sub_self _))

theorem neg_incOf (ζ : β.dom.S) : incOf hp Φ ζ ∈ α.data.neg ↔ ζ ∈ β.data.neg := by
  have h1 := (agree_part hp).neg (Φ.φ.symm.φ ζ)
  rw [hα.negAll, ((part hp).isBuilding.isFlat (Nat.sub_self _)).negAll] at h1
  refine h1.trans ?_
  rw [← Φ.neg]
  exact ⟨fun h => ⟨_, h, Φ.φ.symm.symm_φ_apply ζ⟩, fun ⟨x, h, h2⟩ => by rw [← h2, Φ.φ.symm_φ_apply]; exact h⟩

theorem pos_incOf (ζ : β.dom.S) : incOf hp Φ ζ ∈ α.data.pos ↔ ζ ∈ β.data.pos := by
  have h1 := (agree_part hp).pos (Φ.φ.symm.φ ζ)
  rw [hα.posAll, ((part hp).isBuilding.isFlat (Nat.sub_self _)).posAll] at h1
  refine h1.trans ?_
  rw [← Φ.pos]
  exact ⟨fun h => ⟨_, h, Φ.φ.symm.symm_φ_apply ζ⟩, fun ⟨x, h, h2⟩ => by rw [← h2, Φ.φ.symm_φ_apply]; exact h⟩

theorem punct_incOf (ζ : β.dom.S) : incOf hp Φ ζ ∈ α.data.punct ↔ ζ ∈ β.data.punct := by
  rw [BuildingData.punct, BuildingData.punct, hα.posAll, hα.negAll, (isFlat_of_iso_part hp Φ hα).posAll, (isFlat_of_iso_part hp Φ hα).negAll]
  exact or_congr (pos_incOf hp Φ hα ζ) (neg_incOf hp Φ hα ζ)

end Flat

theorem mark_incOf (ζ : β.dom.S) : incOf hp Φ ζ ∈ α.data.mark ↔ ζ ∈ β.data.mark := by
  refine ((agree_part hp).mark _).trans ?_
  rw [← Φ.mark]
  exact ⟨fun h => ⟨_, h, Φ.φ.symm.symm_φ_apply ζ⟩, fun ⟨x, h, h2⟩ => by rw [← h2, Φ.φ.symm_φ_apply]; exact h⟩

theorem orbit_incOf (ζ : β.dom.S) : α.data.orbit (incOf hp Φ ζ) = β.data.orbit ζ := by
  refine ((agree_part hp).orbit _).symm.trans ?_
  exact (Φ.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt _).symm.trans (congrArg _ (Φ.φ.symm.symm_φ_apply ζ))

theorem u_incOf (hα : α.data.IsFlat) {ζ : β.dom.S} (hζ : ζ ∉ β.data.punct) : α.data.u (incOf hp Φ ζ) = β.data.u ζ := by
  have h0 : Φ.φ.φ (Φ.φ.symm.φ ζ) = ζ := Φ.φ.symm.symm_φ_apply ζ
  have h1 : Φ.φ.symm.φ ζ ∉ (part hp).data.punct := fun h => hζ ((punct_incOf hp Φ hα ζ).1 (((agree_part hp).punct _).2 h))
  exact ((agree_part hp).u _).symm.trans ((Φ.comm_u _ h1).symm.trans (congrArg _ h0))

theorem a_incOf (hα : α.data.IsFlat) : ∃ c : ℝ, ∀ ζ ∉ β.data.punct, α.data.a (incOf hp Φ ζ) = β.data.a ζ + c := by
  obtain ⟨c, hc⟩ := Φ.comm_a
  refine ⟨-c 0, fun ζ hζ => ?_⟩
  have h0 : Φ.φ.φ (Φ.φ.symm.φ ζ) = ζ := Φ.φ.symm.symm_φ_apply ζ
  have h1 : Φ.φ.symm.φ ζ ∉ (part hp).data.punct := fun h => hζ ((punct_incOf hp Φ hα ζ).1 (((agree_part hp).punct _).2 h))
  have h2 := hc _ h1
  rw [h0, ((part hp).isBuilding.isFlat (Nat.sub_self _)).floor] at h2
  have h3 : α.data.a (incOf hp Φ ζ) = (part hp).data.a (Φ.φ.symm.φ ζ) := ((agree_part hp).a _).symm
  rw [h3, h2]; ring

/-! ## 2. Restrictions of isomorphisms of the domains -/

/-- **The restriction of an isomorphism of the domains to the parts.** -/
theorem exists_transfer (e : α.dom.Iso α'.dom) (he : ∀ x, e.φ x ∈ W' ↔ x ∈ W) : ∃ e₁ : β.dom.Iso β'.dom, ∀ ζ, incOf hp' Φ' (e₁.φ ζ) = e.φ (incOf hp Φ ζ) := by
  have h1 := isEmb_incOf hp Φ
  have h2 := isEmb_incOf hp' Φ'
  have h3 : ∀ ζ, ∃ ζ', incOf hp' Φ' ζ' = e.φ (incOf hp Φ ζ) := fun ζ => (range_incOf hp' Φ').superset ((he _).2 ((range_incOf hp Φ).subset ⟨ζ, rfl⟩))
  choose σ hσ using h3
  have h4 : NodedSurface.IsEmb (X := β'.dom) (Y := β.dom) σ := h2.factor ((NodedSurface.isEmb_iso e).comp h1) hσ
  refine ⟨h4.iso (fun ζ' => ?_) fun ζ ζ' => ?_, hσ⟩
  · obtain ⟨x, hx⟩ := e.φ.surjective (incOf hp' Φ' ζ')
    obtain ⟨ζ, rfl⟩ := (range_incOf hp Φ).superset ((he x).1 (hx ▸ (range_incOf hp' Φ').subset ⟨ζ', rfl⟩))
    exact ⟨ζ, h2.injective ((hσ ζ).trans hx)⟩
  · rw [← nodes_incOf hp' Φ', hσ, hσ, e.mem_nodes_iff, nodes_incOf]

variable {hp Φ hp' Φ'} {e : α.dom.Iso α'.dom} {e₁ : β.dom.Iso β'.dom}

theorem D_transfer (h : ∀ ζ, incOf hp' Φ' (e₁.φ ζ) = e.φ (incOf hp Φ ζ)) (ζ : β.dom.S) (v : E2) : tm β'.dom α'.dom (incOf hp' Φ') (e₁.φ ζ) (e₁.D ζ v) = e.D (incOf hp Φ ζ) (tm β.dom α.dom (incOf hp Φ) ζ v) := by
  have h1 := (isEmb_incOf hp' Φ').tm_comp (NodedSurface.isEmb_iso e₁) ζ v
  have h2 := (NodedSurface.isEmb_iso e).tm_comp (isEmb_incOf hp Φ) ζ v
  rw [show (fun z => incOf hp' Φ' (e₁.φ z)) = fun z => e.φ (incOf hp Φ z) from funext h] at h1
  exact h1.symm.trans h2

/-- **If the buildings agree along `e` off `S`, then the parts agree along the restriction off the preimage of `S`.** -/
theorem agreesAlong_transfer (hα : α.data.IsFlat) (hα' : α'.data.IsFlat) (h : ∀ ζ, incOf hp' Φ' (e₁.φ ζ) = e.φ (incOf hp Φ ζ)) {S : Set α.dom.S} (hS : BuildingData.AgreesAlong e α.data α'.data S) :
    BuildingData.AgreesAlong e₁ β.data β'.data (incOf hp Φ ⁻¹' S) := by
  have hβ := isFlat_of_iso_part hp Φ hα
  have hβ' := isFlat_of_iso_part hp' Φ' hα'
  have hP : ∀ ζ, e₁.φ ζ ∈ β'.data.punct ↔ ζ ∈ β.data.punct := fun ζ => by rw [← punct_incOf hp' Φ' hα', h, hS.punct, punct_incOf hp Φ hα]
  refine ⟨fun ζ => ?_, fun ζ => ?_, fun ζ => ?_, fun ζ => ?_, fun ζ => ?_, fun ζ ζ' => ?_, fun ζ h1 h2 => ?_, ?_⟩
  · rw [← neg_incOf hp' Φ' hα', h, hS.neg, neg_incOf hp Φ hα]
  · rw [← mark_incOf hp' Φ', h, hS.mark, mark_incOf hp Φ]
  · rw [← pos_incOf hp' Φ' hα', h, hS.pos, pos_incOf hp Φ hα]
  · rw [hβ.floor, hβ'.floor]
  · rw [← orbit_incOf hp' Φ', h, hS.orbit, orbit_incOf hp Φ]
  · rw [β.isBuilding.angle_empty _ _ (hβ.not_isIface _ _), β'.isBuilding.angle_empty _ _ (hβ'.not_isIface _ _), image_empty]
  · rw [← u_incOf hp' Φ' hα' (fun h3 => h1 ((hP ζ).1 h3)), h, hS.comm_u _ (fun h3 => h1 ((punct_incOf hp Φ hα ζ).1 h3)) h2, u_incOf hp Φ hα h1]
  · obtain ⟨c, hc⟩ := hS.comm_a
    obtain ⟨c₁, h₁⟩ := a_incOf hp Φ hα
    obtain ⟨c₂, h₂⟩ := a_incOf hp' Φ' hα'
    refine ⟨fun _ => c₁ + c 0 - c₂, fun ζ h1 h2 => ?_⟩
    have h3 := h₂ _ fun h3 => h1 ((hP ζ).1 h3)
    have h4 := hc _ (fun h3 => h1 ((punct_incOf hp Φ hα ζ).1 h3)) h2
    rw [h, h4, h₁ ζ h1, hα.floor] at h3
    linarith

end Building

end SFT

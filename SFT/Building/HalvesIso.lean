/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.StackHalves
import SFT.Building.StackIso

/-!
# The recognition of a stacked building, up to isomorphisms of the two parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2.3 and 8.4.

* `Building.HalvesUpTo`: the lower part of `G` is isomorphic to `α`, the upper part to `β`; the maps `a`, `b` are the embeddings of the surfaces.
* **`HalvesUpTo.exists_matching`**, **`HalvesUpTo.nonempty_iso`**: the matching given by `G`, and `G` is the stacked building of every matching with the same interface pairs and angles.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {k : ℕ} {δ : OrbitsStar H → ℝ}
  {α β G : Building H k δ}

/-- **The lower part of `G` is isomorphic to `α`, the upper part to `β`.** -/
structure HalvesUpTo (G : Building H k δ) (a : α.dom.S → G.dom.S) (b : β.dom.S → G.dom.S) where
  (α' β' : Building H k δ)
  a' : α'.dom.S → G.dom.S
  b' : β'.dom.S → G.dom.S
  halves : Halves G a' b'
  f : Iso α' α
  g : Iso β' β
  eqa : ∀ x, a (f.φ.φ x) = a' x
  eqb : ∀ x, b (g.φ.φ x) = b' x

namespace HalvesUpTo

variable {a : α.dom.S → G.dom.S} {b : β.dom.S → G.dom.S} (h : HalvesUpTo G a b)
include h

theorem emb_a : NodedSurface.IsEmb (X := G.dom) (Y := α.dom) a := by
  have h1 : a = fun x => h.a' (h.f.φ.symm.φ x) := funext fun x => (congrArg a (h.f.φ.φ.apply_symm_apply x)).symm.trans (h.eqa _)
  rw [h1]
  exact h.halves.low.emb.comp (NodedSurface.isEmb_iso h.f.φ.symm)

theorem emb_b : NodedSurface.IsEmb (X := G.dom) (Y := β.dom) b := by
  have h1 : b = fun x => h.b' (h.g.φ.symm.φ x) := funext fun x => (congrArg b (h.g.φ.φ.apply_symm_apply x)).symm.trans (h.eqb _)
  rw [h1]
  exact h.halves.upp.emb.comp (NodedSurface.isEmb_iso h.g.φ.symm)

theorem tm_a (x : h.α'.dom.S) (v : E2) : tm α.dom G.dom a (h.f.φ.φ x) (h.f.φ.D x v) = tm h.α'.dom G.dom h.a' x v := by
  rw [show h.a' = fun x => a (h.f.φ.φ x) from funext fun x => (h.eqa x).symm]
  exact (h.emb_a.tm_comp (NodedSurface.isEmb_iso h.f.φ) x v).symm

theorem tm_b (x : h.β'.dom.S) (v : E2) : tm β.dom G.dom b (h.g.φ.φ x) (h.g.φ.D x v) = tm h.β'.dom G.dom h.b' x v := by
  rw [show h.b' = fun x => b (h.g.φ.φ x) from funext fun x => (h.eqb x).symm]
  exact (h.emb_b.tm_comp (NodedSurface.isEmb_iso h.g.φ) x v).symm

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)
include hk hδ hδ'

/-- **The matching given by `G`.** -/
theorem exists_matching : ∃ M : Matching α β, (∀ z, G.data.IsIface (a z.1) (b (M.e z).1)) ∧
    (∀ z, M.angle z = Prod.map (tm α.dom G.dom a z.1) (tm β.dom G.dom b (M.e z).1) ⁻¹' G.data.angle (a z.1) (b (M.e z).1)) ∧ Nonempty (Iso (stack hk hδ M) G) := by
  obtain ⟨M', h1, h2⟩ := h.halves.exists_matching
  have hm := Matching.isMap_map hk hδ hδ' h.f h.g M'
  refine ⟨M'.map hk hδ hδ' h.f h.g, fun z => ?_, fun z => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := h.f.posE.surjective z
    rw [hm.e, Iso.posE_coe, Iso.negE_coe, h.eqa, h.eqb]
    exact h1 z
  · obtain ⟨z, rfl⟩ := h.f.posE.surjective z
    rw [hm.angle, hm.e, Iso.posE_coe, Iso.negE_coe, h.eqa, h.eqb, h2]
    ext ⟨v, w⟩
    constructor
    · rintro ⟨⟨v, w⟩, h3, h4⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      change (_, _) ∈ G.data.angle _ _
      rw [h.tm_a, h.tm_b]
      exact h3
    · intro h3
      refine ⟨(h.f.φ.symm.D (h.f.φ.φ z.1) v, h.g.φ.symm.D (h.g.φ.φ (M'.e z).1) w), ?_, Prod.ext (h.f.φ.D_apply_symm _ _) (h.g.φ.D_apply_symm _ _)⟩
      change (_, _) ∈ G.data.angle _ _
      rw [← h.tm_a, ← h.tm_b, h.f.φ.D_apply_symm, h.g.φ.D_apply_symm]
      exact h3
  · obtain ⟨Θ⟩ := h.halves.nonempty_iso h1 h2 hk hδ
    exact ⟨(stackMap hm hk hδ).symm.trans Θ⟩

/-- **`G` is the stacked building** of every matching with the interface pairs and the angles of `G`. -/
theorem nonempty_iso {M : Matching α β} (hM : ∀ z, G.data.IsIface (a z.1) (b (M.e z).1)) (hA : ∀ z, M.angle z = Prod.map (tm α.dom G.dom a z.1) (tm β.dom G.dom b (M.e z).1) ⁻¹' G.data.angle (a z.1) (b (M.e z).1)) :
    Nonempty (Iso (stack hk hδ M) G) := by
  obtain ⟨M₁, h1, h2, h3⟩ := h.exists_matching hk hδ hδ'
  have he : M = M₁ := by
    have he : ∀ z, M.e z = M₁.e z := fun z => Subtype.ext (h.emb_b.injective (BuildingData.eq_of_nodes (hM z).1 (h1 z).1))
    exact Matching.ext' (Equiv.ext he) fun z => by rw [hA, h2, he z]
  rw [he]; exact h3

end HalvesUpTo

end Building

end SFT

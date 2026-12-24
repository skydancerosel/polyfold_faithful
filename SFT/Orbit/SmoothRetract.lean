import SFT.Orbit.ImprintingTame
import Polyfold.Chapter7.LocalDiffeo

/-!
# The image of an sc-smooth retraction of an open subset

Used for Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.28.

Let `𝒪 ⊆ X` be open, `A ⊆ 𝒪`, and let `ρ : X → X` be sc-smooth on `𝒪` with `ρ(𝒪) ⊆ A` and `ρ = id` on `A`.

* `isSubMPolyfold_of_retraction`: `A` is a sub-M-polyfold of `X`.
* `isImprintedStructure_of_retraction`: `ρ : 𝒪 → A` is an imprinting, with the inclusion as section.
* **`retract_of_isSubmersive`**: let `p : X → S` be submersive, `X` and `S` tame, `d_S(p(x)) = d_X(x)`, `p ∘ ρ = p` on `𝒪` and
  `p(A) = S`.  Then `p|A` is submersive, `A` is tame, and `d_A(a) = d_X(a)`.  In general a retraction neither preserves tameness nor the
  degeneracy index.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open Polyfold Polyfold.MPolyfold

noncomputable section

namespace SFT

variable {X V : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [TopologicalSpace V] [T2Space V] [ParacompactSpace V]
  {P : MPolyfold X} {S : MPolyfold V} {𝒪 A : Set X} {ρ : X → X}

/-- **The image of an sc-smooth retraction of an open subset is a sub-M-polyfold.** -/
theorem isSubMPolyfold_of_retraction (h𝒪 : IsOpen 𝒪) (hρ : P.IsScSmoothOn P ρ 𝒪) (hm : MapsTo ρ 𝒪 A) (hA : A ⊆ 𝒪)
    (hfix : ∀ x ∈ A, ρ x = x) : P.IsSubMPolyfold A := fun _ ha =>
  ⟨𝒪, h𝒪, hA ha, ρ, fun _ hx => hA (hm hx), hρ, fun _ hx => hfix _ (hm hx),
    Subset.antisymm (image_subset_iff.2 fun _ hx => ⟨hm hx, hA (hm hx)⟩) fun x hx => ⟨x, hx.2, hfix x hx.1⟩⟩

variable [ParacompactSpace 𝒪] [ParacompactSpace A]

/-- The retraction `𝒪 → A` is an imprinting. -/
theorem isImprintedStructure_of_retraction (h𝒪 : IsOpen 𝒪) (hρ : P.IsScSmoothOn P ρ 𝒪) (hm : MapsTo ρ 𝒪 A) (hA : A ⊆ 𝒪)
    (hfix : ∀ x ∈ A, ρ x = x) (hs : P.IsSubMPolyfold A) :
    IsImprintedStructure (subPolyfold (isSubMPolyfold_of_isOpen P h𝒪)) (fun x : 𝒪 => (⟨ρ x, hm x.2⟩ : A)) (subPolyfold hs) where
  isScSmoothMap := by
    have h1 : (subPolyfold (isSubMPolyfold_of_isOpen P h𝒪)).IsScSmoothMap P (fun x : 𝒪 => ρ x) :=
      IsScSmoothOn.comp hρ (subPolyfold_inclusion_isScSmooth (isSubMPolyfold_of_isOpen P h𝒪)) fun x _ => x.2
    exact isScSmoothOn_subPolyfold_of_val hs h1
  exists_section := fun _ => ⟨univ, fun a => ⟨a, hA a.2⟩, mem_univ _,
    isScSmoothOn_subPolyfold_of_val _ (subPolyfold_inclusion_isScSmooth hs), fun a _ => Subtype.ext (hfix a a.2)⟩

variable [ParacompactSpace (𝒪 × V)] [ParacompactSpace (A × V)] [ParacompactSpace (X × V)] {p : X → V}

/-- **Submersion, tameness and degeneracy index of the image of a retraction over `S`.** -/
theorem retract_of_isSubmersive (h𝒪 : IsOpen 𝒪) (hρ : P.IsScSmoothOn P ρ 𝒪) (hm : MapsTo ρ 𝒪 A) (hA : A ⊆ 𝒪)
    (hfix : ∀ x ∈ A, ρ x = x) (hs : P.IsSubMPolyfold A) (hP : P.IsTame) (hS : S.IsTame) (hp : IsSubmersive P S p)
    (hd : ∀ x, S.degIndex (p x) = P.degIndex x) (hpρ : ∀ x ∈ 𝒪, p (ρ x) = p x) (hsurj : ∀ s, ∃ a ∈ A, p a = s) :
    IsSubmersive (subPolyfold hs) S (fun a : A => p a) ∧ (subPolyfold hs).IsTame ∧
      ∀ a : A, (subPolyfold hs).degIndex a = P.degIndex a := by
  have h1 := isImprintedStructure_of_retraction h𝒪 hρ hm hA hfix hs
  have hloc := isLocalScDiffeo_val_of_isOpen h𝒪 (isSubMPolyfold_of_isOpen P h𝒪)
  have h2 : IsSubmersive (subPolyfold (isSubMPolyfold_of_isOpen P h𝒪)) S ((fun a : A => p a) ∘ fun x : 𝒪 => (⟨ρ x, hm x.2⟩ : A)) := by
    have e : ((fun a : A => p a) ∘ fun x : 𝒪 => (⟨ρ x, hm x.2⟩ : A)) = fun x : 𝒪 => p x := funext fun x => hpρ x x.2
    rw [e]
    exact hp.restrict_isOpen h𝒪 fun s => (hsurj s).imp fun a h => ⟨hA h.1, h.2⟩
  have h3 := h1.isTame_of_isSubmersive (IsLocalScDiffeo.isTame hloc hP) hS (p' := fun a : A => p a) h2 fun x => by
    change S.degIndex (p (ρ x)) = _
    rw [hpρ x x.2, hd, IsLocalScDiffeo.degIndex_eq hloc x]
  refine ⟨h1.isSubmersive_of_comp h2, h3.1, fun a => ?_⟩
  rw [← h3.2.1 a, hd]

end SFT

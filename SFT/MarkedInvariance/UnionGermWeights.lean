import SFT.MarkedInvariance.UnionGermLinear
import SFT.MarkedInvariance.UnionBranchesStatement
import SFT.Marked.BranchFrames

/-!
# The oriented tangent spaces of the sheets at a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3 and 9.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3.

* `linOr_dim_carrier_of_ne`: an oriented kernel which is not empty has the dimension of the kernel and consists of its vectors.
* `IsSheetMap.isFrame_imageSheet`: the image of a basis of `T_aN` is a frame of the image sheet, with the sign of the basis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid Polyfold.SBLocalization Polyfold.Linearization15 Polyfold.StrongBundle SFT.Orientation
open scoped NNRat

noncomputable section

universe u

namespace SFT

section Kernel

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}}

/-- **An oriented kernel which is not empty** has the dimension of `ker L` and the carrier `ker L`. -/
theorem linOr_dim_carrier_of_ne (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys) (h : linOr hf hys o L ≠ ⟨0, ∅, ∅⟩) :
    (linOr hf hys o L).dim = finrank ℝ (LinearMap.ker L) ∧ (linOr hf hys o L).carrier = Subtype.val '' (LinearMap.ker L : Set (A.X.PObj.tangentFiber x)) := by
  by_cases h1 : ∃ S : (orPt A.B _ hys).linSet f, SBLocalization.Reads (orPt A.B _ hys) L S.1
  · obtain ⟨S, hS⟩ := h1
    by_cases h2 : Surjective S.1
    · exact linOr_dim_carrier hf hys o S.2 hS h2
    · exact absurd ((linOr_eq hf hys o _ S.2 hS).trans (linOrTangent_eq_junk hf _ _ _ h2)) h
  · exact absurd (dif_neg h1) h

/-- If the oriented kernel is the oriented tangent space of a submanifold, then `ker L` is its tangent space. -/
theorem ker_of_sheet {hf : A.B.IsScFredholmSection f} {hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {o : Orx f hf (A.X.PObj.levelVal 1 x) hys} {N : Set A.Obj} {n : ℕ} (hN : A.X.PObj.IsSubmanifoldOfDim N n) (oN : A.X.PObj.SubmanifoldOrientation N n)
    (hx : A.X.PObj.levelVal 1 x ∈ N) (h : oN.tangent (A.X.PObj.levelVal 1 x) = linOr hf hys o L) : finrank ℝ (LinearMap.ker L) = n ∧ ∀ α : A.X.PObj.tangentFiber x, L α = 0 ↔ α.1 ∈ A.X.PObj.submanifoldTangent N (A.X.PObj.levelVal 1 x) := by
  have h0 : (A.X.PObj.submanifoldTangent N (A.X.PObj.levelVal 1 x)).Nonempty := by
    obtain ⟨V, hV, hxV, ⟨c⟩⟩ := exists_graphChart hN hx
    have h1 : (0 : c.φ.model.E 0) ∈ A.X.PObj.chartTangent c.isChart (N ∩ V) (A.X.PObj.levelVal 1 x) := (c.range_L _ ⟨hx, hxV⟩).subset ⟨0, map_zero _⟩
    obtain ⟨α, hα, -⟩ := h1
    rw [submanifoldTangent_inter_isOpen hV hxV] at hα
    exact ⟨α, hα⟩
  have h1 : linOr hf hys o L ≠ ⟨0, ∅, ∅⟩ := fun e => by
    rw [← h] at e
    have h2 : A.X.PObj.submanifoldTangent N (A.X.PObj.levelVal 1 x) = ∅ := congrArg OrTangent.carrier e
    exact h0.ne_empty h2
  obtain ⟨h2, h3⟩ := linOr_dim_carrier_of_ne hf hys o h1
  rw [← h] at h2 h3
  refine ⟨h2.symm, fun α => ⟨fun hα => ?_, fun hα => ?_⟩⟩
  · exact h3.symm.subset ⟨α, hα, rfl⟩
  · obtain ⟨β, hβ, hβα⟩ := h3.subset hα
    exact Subtype.ext hβα ▸ hβ

end Kernel

section Frame

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n l : ℕ} {N : Set X} {F : X → G} {T : P.TangentSpace → G}

/-- **The image of a basis of `T_aN` is a frame of the image sheet**, with the sign of the basis. -/
theorem IsSheetMap.isFrame_imageSheet {c : P.GraphChart n N} (h : IsSheetMap c F T) (o : P.SubmanifoldOrientation N n) {a : X} (ha : a ∈ N) (hl : l = n) {v : Fin l → P.TangentSpace} (hv : ∀ i, v i ∈ P.submanifoldTangent N a) (hli : LinearIndependent ℝ fun i => T (v i)) :
    (h.imageSheet o.tangent).IsFrame (F a) (fun i => T (v i)) (frameSign (o.tangent a) v : ℝ) := by
  classical
  subst hl
  let S := h.imageSheet o.tangent
  let u := c.coord a
  have hu : u ∈ S.dom := c.coord_mem_dom ha
  have hφ : S.φ u = F a := h.φ_imageSheet _ ha
  have hi : Injective (S.dφ u) := h.injective_dφ_imageSheet _ ha
  choose w hw using fun i => (h.mem_range_iff o.tangent ha (T (v i))).2 ⟨_, hv i, rfl⟩
  let L : Par l →L[ℝ] Par l := LinearMap.toContinuousLinearMap ((parBasis l).constr ℝ w)
  have hL : ∀ i, L (parBasis l i) = w i := fun i => (parBasis l).constr_basis ℝ w i
  have hd : L.det ≠ 0 := by
    have h1 : LinearIndependent ℝ w := LinearIndependent.of_comp (S.dφ u : Par l →ₗ[ℝ] G) (by
      rw [show (S.dφ u : Par l →ₗ[ℝ] G) ∘ w = fun i => T (v i) from funext hw]; exact hli)
    have h2 : Injective (L : Par l →ₗ[ℝ] Par l) := LinearMap.ker_eq_bot.1 (by
      refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
      have h3 : ∑ i, (parBasis l).repr x i • w i = 0 := by
        rw [← hx]
        conv_rhs => rw [← (parBasis l).sum_repr x]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg _ (hL i).symm
      have h4 := Fintype.linearIndependent_iff.1 h1 _ h3
      exact (parBasis l).repr.map_eq_zero_iff.1 (Finsupp.ext h4))
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ h2)).ne_zero
  have hT : ∀ i, T (v i) = S.dφ u (L (parBasis l i)) := fun i => by rw [hL]; exact (hw i).symm
  have hs : frameSign (o.tangent a) v = if v ∈ o.frames a then 1 else -1 := frameSign_mk _ _ _
  have hmem : v ∈ o.frames a ↔ 0 < S.sgn u * L.det := by
    rw [← S.mem_posFrames_iff hu hi L, hφ, h.posFrames_imageSheet o ha]
    refine ⟨fun hf => ⟨v, hf, funext hT⟩, fun ⟨g, hg, hgf⟩ => ?_⟩
    have h3 : g = v := funext fun i => h.inj _ ha ((o.isOrientedAt _ ha).mem_carrier hg i) (hv i) ((congrFun hgf i).trans (hT i).symm)
    exact h3 ▸ hg
  refine ⟨rfl, u, hu, hφ, L, ?_, hT⟩
  rw [hs]
  split_ifs with hf
  · rw [Rat.cast_one, one_mul]; exact hmem.1 hf
  · have h1 : S.sgn u * L.det ≠ 0 := mul_ne_zero (by rcases S.sgn_eq u hu with h | h <;> rw [h] <;> norm_num) hd
    have h2 : S.sgn u * L.det < 0 := lt_of_le_of_ne (not_lt.1 fun h => hf (hmem.2 h)) h1
    push_cast
    linarith

end Frame

end SFT

import Mathlib

/-!
# Two lemmas for the uniqueness of the decompositions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

* **`eq_of_fixedPar`**: if `h(λ, q, f)` is of class `C¹` and constant for `f = 0`, then near `(λ₀, 0, 0)` the equation `h(λ, q, f) = q` has at most one solution `q` for given `λ` and `f`.
* **`subset_image_of_isOpenMap`**: a continuous open map on a compact set, for which the image of the boundary does not meet a connected set `M`, covers `M` if it meets it.
-/

set_option autoImplicit false

open Set Filter Topology Function Metric

namespace SFT.Perturbation

/-- **At most one solution of `h(λ, q, f) = q`.** -/
theorem eq_of_fixedPar {Λ Q F : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup F] [NormedSpace ℝ F] {h : (Λ × Q) × F → Q} {l₀ : Λ}
    (hh : ContDiffAt ℝ 1 h ((l₀, 0), 0)) (h0 : ∀ᶠ τ in 𝓝 (l₀, (0 : Q)), h (τ, 0) = h ((l₀, 0), 0)) :
    ∃ C ∈ 𝓝 l₀, ∃ W ∈ 𝓝 (0 : Q), ∃ V ∈ 𝓝 (0 : F), ∀ l ∈ C, ∀ q ∈ W, ∀ q' ∈ W, ∀ f ∈ V, h ((l, q), f) = q → h ((l, q'), f) = q' → q = q' := by
  have hs := hh.hasStrictFDerivAt one_ne_zero
  set A := fderiv ℝ h ((l₀, 0), 0) with hA
  -- the derivative in the direction of `q` is zero
  have hA0 : ∀ q : Q, A ((0, q), 0) = 0 := fun q => by
    have h1 : HasFDerivAt (fun q : Q => h ((l₀, q), 0)) (A.comp ((ContinuousLinearMap.inl ℝ (Λ × Q) F).comp (ContinuousLinearMap.inr ℝ Λ Q))) 0 := by
      have h2 : HasFDerivAt (fun q : Q => (((l₀, q), (0 : F)) : (Λ × Q) × F)) ((ContinuousLinearMap.inl ℝ (Λ × Q) F).comp (ContinuousLinearMap.inr ℝ Λ Q)) 0 := by
        have h3 := (((ContinuousLinearMap.inl ℝ (Λ × Q) F).comp (ContinuousLinearMap.inr ℝ Λ Q)).hasFDerivAt (x := (0 : Q))).const_add ((l₀, (0 : Q)), (0 : F))
        exact h3.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp)
      exact HasFDerivAt.comp (g := h) (f := fun q : Q => (((l₀, q), (0 : F)) : (Λ × Q) × F)) 0 hs.hasFDerivAt h2
    have h3 : ∀ᶠ q in 𝓝 (0 : Q), h ((l₀, q), 0) = h ((l₀, 0), 0) := ((Continuous.prodMk_right l₀).tendsto (0 : Q)).eventually h0
    have h4 := h1.unique ((hasFDerivAt_const (h ((l₀, (0 : Q)), (0 : F))) (0 : Q)).congr_of_eventuallyEq h3)
    simpa using DFunLike.congr_fun h4 q
  have h1 := hs.isLittleO.def (half_pos one_pos)
  rw [nhds_prod_eq] at h1
  obtain ⟨S, hS, hS'⟩ := mem_prod_self_iff.1 h1
  rw [nhds_prod_eq, nhds_prod_eq] at hS
  obtain ⟨S₁, hS₁, V, hV, h2⟩ := mem_prod_iff.1 hS
  obtain ⟨C, hC, W, hW, h3⟩ := mem_prod_iff.1 hS₁
  refine ⟨C, hC, W, hW, V, hV, fun l hl q hq q' hq' f hf e e' => ?_⟩
  have h5 : ‖h ((l, q), f) - h ((l, q'), f) - A (((l, q), f) - ((l, q'), f))‖ ≤ 1 / 2 * ‖(((l, q), f) : (Λ × Q) × F) - ((l, q'), f)‖ :=
    hS' (mk_mem_prod (h2 (mk_mem_prod (h3 (mk_mem_prod hl hq)) hf)) (h2 (mk_mem_prod (h3 (mk_mem_prod hl hq')) hf)))
  have h6 : (((l, q), f) : (Λ × Q) × F) - ((l, q'), f) = ((0, q - q'), 0) := by simp
  have h7 : ‖(((0 : Λ), q - q'), (0 : F))‖ = ‖q - q'‖ := by simp [Prod.norm_def]
  rw [h6, hA0, sub_zero, e, e', h7] at h5
  have := norm_nonneg (q - q')
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))

/-- **The image of an open map covers a connected set** which it meets and which does not meet the image of the boundary. -/
theorem subset_image_of_isOpenMap {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T2Space T] {K U : Set S} {f : S → T} (hK : IsCompact K) (hf : ContinuousOn f K) (hU : U ⊆ K) (ho : IsOpen (f '' U)) {M : Set T} (hM : IsPreconnected M)
    (hb : ∀ x ∈ K, x ∉ U → f x ∉ M) (hm : (M ∩ f '' U).Nonempty) : M ⊆ f '' U := by
  have hc : IsClosed (f '' K) := (hK.image_of_continuousOn hf).isClosed
  by_contra hn
  obtain ⟨y, hy, hy'⟩ := not_subset.1 hn
  have h1 : M ⊆ f '' U ∪ (f '' K)ᶜ := fun x hx => by
    by_cases h : x ∈ f '' K
    · obtain ⟨x, h1, rfl⟩ := h
      exact Or.inl ⟨x, by_contra fun h2 => hb x h1 h2 hx, rfl⟩
    · exact Or.inr h
  have h2 : y ∉ f '' K := fun ⟨x, hx, e⟩ => hy' ⟨x, by_contra fun h2 => hb x hx h2 (by rw [e]; exact hy), e⟩
  obtain ⟨z, -, hz1, hz2⟩ := hM _ _ ho hc.isOpen_compl h1 hm ⟨y, hy, h2⟩
  exact hz2 (image_mono hU hz1)

example : (Ioo (-1) 1 : Set ℝ) ⊆ (fun x : ℝ => x) '' Ioo (-1) 1 := subset_image_of_isOpenMap (K := Icc (-1) 1) isCompact_Icc continuousOn_id Ioo_subset_Icc_self (by simpa using isOpen_Ioo) isPreconnected_Ioo (fun x _ h => h) ⟨0, by norm_num, 0, by norm_num, rfl⟩

end SFT.Perturbation

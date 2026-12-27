import Polyfold.Chapter15.RestrictedSeedsPre

/-!
# Parameter families with values in a dense set of vectors

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), proof of Theorem 15.3.7 (pp. 694–696): at a solution `x` finitely many vectors `v_j ∈ W_x` complement the image of `T^R_xX` under the operators of `T(f, Λ₀)(x)`.

* `exists_fin_dense_of_onto`: if the image of a bounded operator and finitely many vectors span a Banach space, then the image and finitely many vectors of a given dense subspace span it.
* **`exists_isParamOntoVecRel_of_dense`**: the vectors can be taken in every dense subspace of the fibre `W_x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace Polyfold

universe u

/-- **Finitely many vectors of a dense subspace suffice**: if `f u + Σ τ_j v_j` runs through the Banach space `K`, then there are finitely many vectors `d_i` in the dense subspace `D` with the same property. -/
theorem exists_fin_dense_of_onto {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] (f : E →L[ℝ] K) {ℓ : ℕ} (v : Fin ℓ → K)
    (hv : ∀ w, ∃ (u : E) (τ : Fin ℓ → ℝ), f u + ∑ j, τ j • v j = w) {D : Submodule ℝ K} (hD : Dense (D : Set K)) :
    ∃ (k : ℕ) (d : Fin k → K), (∀ i, d i ∈ D) ∧ ∀ w, ∃ (u : E) (τ : Fin k → ℝ), f u + ∑ j, τ j • d j = w := by
  classical
  have hsup : f.range ⊔ Submodule.span ℝ (range v) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨u, τ, rfl⟩ := hv w
    exact Submodule.add_mem_sup ⟨u, rfl⟩ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hco : (f.range).CoFG := by
    have h1 : FiniteDimensional ℝ (Submodule.span ℝ (range v)) := FiniteDimensional.span_of_finite ℝ (finite_range v)
    have h2 : Surjective (f.range.mkQ.comp (Submodule.span ℝ (range v)).subtype) := by
      intro q
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w ∈ f.range ⊔ Submodule.span ℝ (range v))
      refine ⟨⟨s, hs⟩, ?_⟩
      change f.range.mkQ s = f.range.mkQ (r + s)
      rw [map_add, (Submodule.Quotient.mk_eq_zero _).2 hr |> fun h => (h : f.range.mkQ r = 0), zero_add]
    exact Module.Finite.of_surjective _ h2
  have hcl : IsClosed (f.range : Set K) := by
    obtain ⟨G, hG⟩ := Submodule.exists_isCompl f.range
    have hGf : FiniteDimensional ℝ G := .of_fg <| Submodule.CoFG.fg_of_isCompl hG hco
    have hk : IsClosed (f.ker : Set E) := f.isClosed_ker
    let g : (E ⧸ f.ker) →L[ℝ] K := f.ker.liftQL f le_rfl
    have hgr : g.range = f.range := by
      ext w; constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ q
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨f.ker.mkQ u, rfl⟩
    have hgk : g.ker = ⊥ := by
      refine eq_bot_iff.2 fun q hq => ?_
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ q
      exact (Submodule.Quotient.mk_eq_zero _).2 hq
    rw [← hgr]
    exact ContinuousLinearMap.closed_complemented_range_of_isCompl_of_ker_eq_bot g G (hgr ▸ hG) G.closed_of_finiteDimensional hgk
  have hcc : (f.range).ClosedComplemented := by
    have : FiniteDimensional ℝ (K ⧸ f.range) := hco
    exact Submodule.ClosedComplemented.of_finiteDimensional_quotient hcl
  obtain ⟨k, d, hd, h⟩ := exists_fin_mem_of_dense_of_closedComplemented hcc hco hD
  refine ⟨k, d, hd, fun w => ?_⟩
  obtain ⟨_, ⟨u, rfl⟩, τ, rfl⟩ := h w
  exact ⟨u, τ, rfl⟩

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15

variable {A : SEP.{u}}

/-- The fibre of a strong bundle chart is closed in `F`. -/
theorem isClosed_range_fiberLin (c : StrongBundleChart A.X.PObj A.P) {y : A.Obj} (hy : y ∈ c.φ.source) : IsClosed (LinearMap.range (c.fiberLin hy) : Set (c.F 0)) := by
  have hO : c.φ y ∈ c.φ.model.O := c.φ.mapsTo_model _ hy
  have hU : c.φ y ∈ c.U := mem_U_of_mem_O c.isRetraction (by rw [c.r_image]; exact hO)
  have h : (LinearMap.range (c.fiberLin hy) : Set (c.F 0)) = {k | ρCLM c.isRetraction hU k = k} := by
    ext k
    constructor
    · rintro ⟨v, rfl⟩
      have hK : (c.φ y, c.fiberLin hy v) ∈ c.K := by
        rw [← c.apply_fiberLin hy v, ← c.image_source]; exact ⟨_, c.fiberLin_src hy v, rfl⟩
      exact ρ_eq_self_of_mem_K c.isRetraction hU hK
    · intro hk
      refine c.mem_range_fiberLin hy ?_
      rw [← (hk : ρ c.R _ k = k)]
      exact c.mem_K_ρ hO k
  rw [h]
  exact isClosed_eq (ρCLM c.isRetraction hU).continuous continuous_id

/-- **The vectors of (15.1) can be taken in a dense subspace of the fibre.** If (15.1) relative to `Λ₀` holds at `x` for the vectors `v_j ∈ W_x`, and `D` is a dense subspace of `W_x`, then it holds for finitely many vectors of `D`. -/
theorem exists_isParamOntoVecRel_of_dense {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) {Λ₀ : A.W → ℚ≥0} (hΛ₀ : IsScPlusMultisection A Λ₀) {x : A.X.PObj.Level 1} {ℓ : ℕ}
    {v : Fin ℓ → A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (h : IsParamOntoVecRel f Λ₀ x v) {D : Submodule ℝ (A.P ⁻¹' {A.X.PObj.levelVal 1 x})} (hD : ∀ w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, (w : A.W) ∈ closure (Subtype.val '' (D : Set (A.P ⁻¹' {A.X.PObj.levelVal 1 x})))) :
    ∃ (k : ℕ) (d : Fin k → A.P ⁻¹' {A.X.PObj.levelVal 1 x}), (∀ i, d i ∈ D) ∧ IsParamOntoVecRel f Λ₀ x d := by
  classical
  obtain ⟨d₀⟩ := nonempty_localLinData hΛ₀ x
  have hsecf : IsSection A.P f := hf.1.1.1
  set c := d₀.c with hcdef
  have hx : A.X.PObj.levelVal 1 x ∈ c.φ.source := d₀.mem
  obtain ⟨n, Wq, T, hT⟩ := c.φ.model.isPartialQuadrant
  -- the reduced tangent space and the fibre in the chart
  set M : Submodule ℝ (c.φ.model.E 0) := tangentFiberModel c.isChart hx ⊓ minimalSubspaceWith T (c.φ (A.X.PObj.levelVal 1 x)) with hM
  have hMcl : IsClosed (M : Set (c.φ.model.E 0)) := (isClosed_tangentSubmodule _ _).inter (isClosed_minimalSubspaceWith T _)
  have : CompleteSpace M := hMcl.completeSpace_coe
  set K : Submodule ℝ (c.F 0) := LinearMap.range (c.fiberLin hx) with hK
  have : CompleteSpace K := (isClosed_range_fiberLin c hx).completeSpace_coe
  let e : A.P ⁻¹' {A.X.PObj.levelVal 1 x} ≃ₗ[ℝ] K := LinearEquiv.ofInjective (c.fiberLin hx) (c.fiberLin_injective hx)
  have he : ∀ w, ((e w : K) : c.F 0) = c.fiberLin hx w := fun w => rfl
  have hDK : Dense ((D.map e.toLinearMap : Submodule ℝ K) : Set K) := by
    intro k
    obtain ⟨w, rfl⟩ := e.surjective k
    rw [closure_subtype]
    have hw : (w : A.W) ∈ c.toPartialEquiv.source := c.fiberLin_src hx w
    have h1 : ContinuousWithinAt (fun w' : A.W => (c w').2) (Subtype.val '' (D : Set (A.P ⁻¹' {A.X.PObj.levelVal 1 x}))) w :=
      ((c.continuousOn_toFun w hw).continuousAt ((c.isOpen_source A.B.continuous).mem_nhds hw)).snd.continuousWithinAt
    refine closure_mono ?_ (h1.mem_closure_image (hD w))
    rintro _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
    exact ⟨e w', ⟨w', hw', rfl⟩, rfl⟩
  -- the operators of the formal sum
  have key : ∀ L ∈ (linearization f Λ₀ x).support, ∃ g : M →L[ℝ] K, ∀ (α : A.X.PObj.tangentFiber x) (hα : fiberCoord c.isChart hx α ∈ M), g ⟨_, hα⟩ = e (L α) := by
    intro L hL
    rw [linearization_eq hf d₀] at hL
    obtain ⟨i, hi, rfl⟩ := (mem_support_linSumIntr_iff hsecf d₀.rep.1 (fun b => (d₀.rep.2.1 b).1) d₀.sub hx L).1 hL
    have h1 := fun α => fiberLin_toIntr_subDeriv hf.1.1 (d₀.rep.2.1 i) d₀.isChart d₀.sub hx hi.symm α
    set S := subDeriv c f (d₀.s i) (levelLift c.φ 1 (A.X.PObj.levelVal 1 x))
    have h2 : ∀ u : M, S u ∈ K := fun u => by
      have h3 := h1 ((tangentFiberEquiv c.isChart hx).symm ⟨u, u.2.1⟩)
      rw [Equiv.apply_symm_apply] at h3
      exact ⟨_, h3⟩
    refine ⟨(S.comp M.subtypeL).codRestrict K h2, fun α hα => Subtype.ext ?_⟩
    rw [he]
    exact (h1 α).symm
  have hon : ∀ L ∈ (linearization f Λ₀ x).support, ∃ (k : ℕ) (d : Fin k → K), (∀ i, d i ∈ D.map e.toLinearMap) ∧
      ∀ w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, ∃ u ∈ reducedTangentFiber c.isChart hx T, ∃ τ : Fin k → ℝ, L u + ∑ j, τ j • e.symm (d j) = w := by
    intro L hL
    obtain ⟨g, hg⟩ := key L hL
    obtain ⟨k, d, hd, hd'⟩ := exists_fin_dense_of_onto g (fun j => e (v j)) (fun w => by
      obtain ⟨u, hu, τ, hτ⟩ := h L hL c.φ c.isChart hx n Wq T hT (e.symm w)
      have hu' : fiberCoord c.isChart hx u ∈ M := ⟨(tangentFiberEquiv c.isChart hx u).2, hu⟩
      refine ⟨⟨_, hu'⟩, τ, ?_⟩
      refine (congrArg (· + ∑ j, τ j • e (v j)) (hg u hu')).trans ?_
      conv_rhs => rw [← e.apply_symm_apply w, ← hτ, map_add, map_sum]
      simp only [map_smul]) hDK
    refine ⟨k, d, hd, fun w => ?_⟩
    obtain ⟨u, τ, hτ⟩ := hd' (e w)
    have h4 : fiberCoord c.isChart hx ((tangentFiberEquiv c.isChart hx).symm ⟨u, u.2.1⟩) = u := by
      rw [fiberCoord_eq_coe, Equiv.apply_symm_apply]
    refine ⟨(tangentFiberEquiv c.isChart hx).symm ⟨u, u.2.1⟩, ?_, τ, e.injective ?_⟩
    · rw [reducedTangentFiber, Submodule.mem_comap, h4]; exact u.2.2
    · rw [← hτ, map_add, map_sum]
      simp only [map_smul, LinearEquiv.apply_symm_apply]
      congr 1
      rw [← hg _ (h4.symm ▸ u.2)]
      exact congrArg g (Subtype.ext h4)
  choose k d hd hd' using hon
  -- all vectors together
  let ι := Σ L : (linearization f Λ₀ x).support, Fin (k L.1 L.2)
  let q := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => e.symm (d _ (q.symm j).1.2 (q.symm j).2), fun j => ?_, fun L hL φ hφ hxφ m V Tφ hTφ w => ?_⟩
  · obtain ⟨w, hw, hwe⟩ := hd _ (q.symm j).1.2 (q.symm j).2
    change e.symm (d _ (q.symm j).1.2 (q.symm j).2) ∈ D
    rw [← hwe]
    change e.symm (e w) ∈ D
    rwa [e.symm_apply_apply]
  obtain ⟨u, hu, τ, hτ⟩ := hd' L hL w
  let t : ∀ L' : (linearization f Λ₀ x).support, Fin (k L'.1 L'.2) → ℝ := Function.update (fun _ => 0) ⟨L, hL⟩ τ
  refine ⟨u, ?_, fun j => t (q.symm j).1 (q.symm j).2, ?_⟩
  · rw [reducedTangentFiber_eq (hφ := hφ) (hx := hxφ) (T := Tφ) (hψ := c.isChart) (hx' := hx) (T' := T) hTφ hT]
    exact hu
  let G : ι → A.P ⁻¹' {A.X.PObj.levelVal 1 x} := fun s => t s.1 s.2 • e.symm (d _ s.1.2 s.2)
  have h1 : ∑ j, G (q.symm j) = ∑ j, τ j • e.symm (d L hL j) := by
    rw [q.symm.sum_comp G, Fintype.sum_sigma, Finset.sum_eq_single (⟨L, hL⟩ : (linearization f Λ₀ x).support)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      change t ⟨L, hL⟩ j • _ = _
      rw [show t ⟨L, hL⟩ = τ from Function.update_self _ _ _]
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => ?_
      change t b j • _ = _
      rw [show t b = 0 from Function.update_of_ne hb _ _]
      exact zero_smul _ _
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [← hτ, ← h1]

end SBLocalization

end Polyfold

import SFT.Perturbation.ParamOntoDense

/-!
# Vectors in a subspace which is dense modulo the ranges of the operators

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 14; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §15.3.

* **`SBLocalization.exists_isParamOntoVecRel_of_closure`**: the vectors of (15.1) can be taken in a subspace `D` of the fibre if `D` is dense modulo the range of every operator. `exists_isParamOntoVecRel_of_dense` is the case of a dense subspace.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace Polyfold

universe u

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15

variable {A : SEP.{u}}

/-- **The vectors of (15.1) can be taken in a subspace `D` of the fibre, if `D` is dense modulo the ranges of the operators**: for every operator `L` of `T(f, Λ₀)(x)`, every vector of `W_x` is the sum of a vector `L u`, `u` in the reduced tangent space, and a vector of the closure of `D`. -/
theorem exists_isParamOntoVecRel_of_closure {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) {Λ₀ : A.W → ℚ≥0} (hΛ₀ : IsScPlusMultisection A Λ₀) {x : A.X.PObj.Level 1} {ℓ : ℕ}
    {v : Fin ℓ → A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (h : IsParamOntoVecRel f Λ₀ x v) {D : Submodule ℝ (A.P ⁻¹' {A.X.PObj.levelVal 1 x})}
    (hD : ∀ L ∈ (linearization f Λ₀ x).support, ∀ (φ : MChart A.Obj) (hφ : A.X.PObj.IsChart φ) (hx : A.X.PObj.levelVal 1 x ∈ φ.source) (m : ℕ) (V : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin m → ℝ)).prod V)), φ.model.C = T 0 ⁻¹' quadrant m V 0 →
      ∀ w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, ∃ u ∈ reducedTangentFiber hφ hx T, ((w - L u : A.P ⁻¹' {A.X.PObj.levelVal 1 x}) : A.W) ∈ closure (Subtype.val '' (D : Set (A.P ⁻¹' {A.X.PObj.levelVal 1 x})))) :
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
  have hDK : ∀ w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, (w : A.W) ∈ closure (Subtype.val '' (D : Set (A.P ⁻¹' {A.X.PObj.levelVal 1 x}))) → e w ∈ closure ((D.map e.toLinearMap : Submodule ℝ K) : Set K) := by
    intro w hDw
    rw [closure_subtype]
    have hw : (w : A.W) ∈ c.toPartialEquiv.source := c.fiberLin_src hx w
    have h1 : ContinuousWithinAt (fun w' : A.W => (c w').2) (Subtype.val '' (D : Set (A.P ⁻¹' {A.X.PObj.levelVal 1 x}))) w :=
      ((c.continuousOn_toFun w hw).continuousAt ((c.isOpen_source A.B.continuous).mem_nhds hw)).snd.continuousWithinAt
    refine closure_mono ?_ (h1.mem_closure_image hDw)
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
    have hdense : Dense (((D.map e.toLinearMap : Submodule ℝ K) ⊔ LinearMap.range g.toLinearMap : Submodule ℝ K) : Set K) := by
      intro k
      obtain ⟨w, rfl⟩ := e.surjective k
      obtain ⟨u, hu, huw⟩ := hD L hL c.φ c.isChart hx n Wq T hT w
      have hu' : fiberCoord c.isChart hx u ∈ M := ⟨(tangentFiberEquiv c.isChart hx u).2, hu⟩
      have h5 : e w = e (w - L u) + g ⟨_, hu'⟩ := by rw [hg u hu', map_sub, sub_add_cancel]
      rw [h5, ← Submodule.topologicalClosure_coe]
      exact Submodule.add_mem _ (closure_mono (SetLike.coe_subset_coe.2 le_sup_left) (hDK _ huw)) (Submodule.le_topologicalClosure _ (Submodule.mem_sup_right ⟨_, rfl⟩))
    obtain ⟨k, d₁, hd₁, hd₁'⟩ := exists_fin_dense_of_onto g (fun j => e (v j)) (fun w => by
      obtain ⟨u, hu, τ, hτ⟩ := h L hL c.φ c.isChart hx n Wq T hT (e.symm w)
      have hu' : fiberCoord c.isChart hx u ∈ M := ⟨(tangentFiberEquiv c.isChart hx u).2, hu⟩
      refine ⟨⟨_, hu'⟩, τ, ?_⟩
      refine (congrArg (· + ∑ j, τ j • e (v j)) (hg u hu')).trans ?_
      conv_rhs => rw [← e.apply_symm_apply w, ← hτ, map_add, map_sum]
      simp only [map_smul]) hdense
    choose d hd r₁ hr₁ hdr using fun i => Submodule.mem_sup.1 (hd₁ i)
    choose r hr using hr₁
    have hd' : ∀ w : K, ∃ (u : M) (τ : Fin k → ℝ), g u + ∑ j, τ j • d j = w := fun w => by
      obtain ⟨u, τ, hτ⟩ := hd₁' w
      refine ⟨u + ∑ j, τ j • r j, τ, ?_⟩
      rw [← hτ, map_add, map_sum, add_assoc, ← Finset.sum_add_distrib]
      refine congrArg (g u + ·) (Finset.sum_congr rfl fun j _ => ?_)
      rw [← hdr j, smul_add, map_smul, add_comm]
      exact congrArg (τ j • d j + τ j • ·) (hr j)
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

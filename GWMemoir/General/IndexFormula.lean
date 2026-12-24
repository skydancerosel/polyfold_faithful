import GWMemoir.General.IndexDegree
import GWMemoir.General.IndexGenus
import GWMemoir.General.IndexOperatorIndex
import GWMemoir.General.SectionClassRep
import GWMemoir.General.LinearCRIndexFormula

/-!
# The index formula

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 and Theorem 1.11: the
index of an operator of Cauchy–Riemann type along a map from a closed noded surface is
`2 c₁(A) + dim_ℝ Q · (1 - g_a)`.  The memoir refers for it to the literature; here it is proved.

* **`finite_funSys`**: the space of the holomorphic functions and the cokernel of `∂̄` on the functions of
  a closed noded surface are finite dimensional.
* **`index_funSys`**: `ind ∂̄ = 1 + #D - g_a` on the functions of the normalization.
* **`index_frameSystem`**: Riemann–Roch for a holomorphic bundle with a meromorphic frame.
* **`classicalIndexFormula`**: the statement `ClassicalIndexFormula E Q` holds for every closed `Q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} (X : NodalSurface m)

/-- An increasing sequence of weights. -/
lemma exists_weights : ∃ δ : ℕ → ℝ, 0 < δ 0 ∧ StrictMono δ ∧ ∀ n, δ n < 2 * π := by
  refine ⟨fun n => 1 - 1 / ((n : ℝ) + 2), by norm_num, strictMono_nat_of_lt_succ fun n => ?_,
    fun n => ?_⟩
  · have h : 1 / (((n + 1 : ℕ) : ℝ) + 2) < 1 / ((n : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    linarith
  · have h : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have := Real.pi_gt_three
    linarith

/-- **`∂̄` on the functions of a closed surface has a finite index.** -/
theorem finite_funSys : (funSys X).IsFinite := by
  obtain ⟨q⟩ := X.connected.toNonempty
  obtain ⟨x₀, -⟩ := Quot.exists_rep q
  let u : X.S → X.S := fun _ => x₀
  have hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u := contMDiff_const
  obtain ⟨A, hA, -⟩ := HolAtlas.exists_separated (E := E2) (X := X) hu.continuous (fun _ _ _ => rfl)
    (fun _ => univ) fun _ => univ_mem
  obtain ⟨δ, h0, h1, h2⟩ := exists_weights
  have h : IsCentre A δ := ⟨hu, fun _ _ _ => rfl, hA, h0, h1, h2⟩
  obtain ⟨g, -⟩ := exists_metric_isFlatOver (E := E2) (Q := X.S) ∅ (fun q => chartAt E2 q)
    (by simp) (by simp) (by simp) 1
  obtain ⟨L, -⟩ := exists_localAddition (E := E2) (Q := X.S) ∅ (fun q => chartAt E2 q)
    (by simp) (by simp) (by simp) g 1 1
  obtain ⟨O, hO, -⟩ := exists_system_index ℂ (linearizedCR X.j L hu) (by simp) h
  obtain ⟨T', M, Q, d, -, h3, -⟩ := O.𝔤.exists_meroFrame_index hO
  exact (constSys_index (X := X) (W := ℂ) T').2 (by simp) h3

/-- **`ind ∂̄ = 1 + #D - g_a`** on the functions of the normalization. -/
theorem index_funSys : (funSys X).index = 1 + X.nodes.ncard - X.arithGenus :=
  index_functions (finite_funSys X)

variable {X}

/-- **Riemann–Roch** for a holomorphic bundle on the normalization: the index is
`rk · (1 + #D - g_a)` plus the sum of the orders of a meromorphic frame. -/
theorem index_frameSystem {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (𝔤 : FrameSystem X W) (h : 𝔤.IsFinite) :
    ∃ T' M Q d, MeroFrame 𝔤 T' M Q d ∧
      𝔤.index = finrank ℂ W * (1 + X.nodes.ncard - X.arithGenus) + ∑ σ ∈ T', d σ := by
  obtain ⟨T', M, Q, d, h1, h2, h3⟩ := 𝔤.exists_meroFrame_index h
  refine ⟨T', M, Q, d, h1, ?_⟩
  rw [h3, ((constSys_index (X := X) (W := W) T').1 (finite_funSys X)).2, index_funSys]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The dimension of a space with a complex structure is even. -/
lemma even_finrank_of_sq {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) : Even (finrank ℝ E) := by
  have h1 : (J : E →ₗ[ℝ] E) * (J : E →ₗ[ℝ] E) = (-1 : ℝ) • LinearMap.id := by
    ext v; simpa using hJ v
  have h2 := congrArg LinearMap.det h1
  rw [_root_.map_mul, LinearMap.det_smul, LinearMap.det_id, mul_one] at h2
  by_contra h
  rw [(Nat.not_even_iff_odd.1 h).neg_one_pow] at h2
  nlinarith [mul_self_nonneg (LinearMap.det (J : E →ₗ[ℝ] E))]

variable (E Q) in
/-- **The index formula** `ind D = 2 c₁(J; [u]) + dim_ℝ Q · (1 - g_a)`. -/
theorem classicalIndexFormula [CompactSpace Q] [T2Space Q] : ClassicalIndexFormula E Q := by
  intro m X u J A δ h D
  obtain ⟨q⟩ := X.connected.toNonempty
  obtain ⟨x₀, -⟩ := Quot.exists_rep q
  obtain ⟨n, hn⟩ := even_finrank_of_sq ((ComplexAlong.of J h.smooth).sq x₀)
  have hd : finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin, hn]; ring
  obtain ⟨O, hO, h1⟩ := exists_system_index (EuclideanSpace ℂ (Fin n)) D hd h
  obtain ⟨T', M, R, d, F, h2⟩ := index_frameSystem O.𝔤 hO
  rw [O.chernNumber_eq h.punctAdm F, h1, h2, finrank_euclideanSpace_fin]
  push_cast
  rw [hn]
  push_cast
  ring

end GWMemoir.General

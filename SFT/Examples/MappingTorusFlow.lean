import SFT.Examples.MappingTorusJ
import SFT.PeriodicOrbit

/-!
# The Reeb flow on the mapping torus of a hyperbolic matrix

On the mapping torus `Q_A` of `A ∈ SL(2, ℤ)` with the structure `(dt, dx ∧ dy)` the Reeb field is `∂_t`, and its flow is `(t, X) ↦ (t + s, X)`. The return map of a periodic orbit of period `T` is `A^{-T}`, and `T` is an integer. If `tr A > 2`, then `1` is not an eigenvalue of `A^k`, `k ≠ 0`, so all periodic orbits, with all their covers, are non-degenerate (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Definition 18.9).

* `exists_hasMFDerivAt_proj`: the derivative of the projection `ℝ³ → Q_A`.
* `fl s`: the flow; `flowMap_eq`: it is the flow of the Reeb field; `hasMFDerivAt_fl`: its derivative.
* **`exists_linReturn`**: the return map.
* **`EigenBasis.isNondegenerate`**: `(dt, dx ∧ dy)` is non-degenerate on `Q_A`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open MulAction QuotientMfd E3

/-- The derivative of the projection at the point over `q` in the chart at `q` is the identity. -/
theorem QuotientMfd.hasMFDerivAt_proj_lift {Γ : Type*} [Group Γ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MulAction Γ E]
    [ProperlyDiscontinuousSMul Γ E] [ContinuousConstSMul Γ E] [IsCancelSMul Γ E] [IsSmoothAction Γ E] (q : Quot Γ E) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (proj Γ) (lift q) (ContinuousLinearMap.id ℝ E : E →L[ℝ] E) := by
  have h1 := hasMFDerivAt_chart_symm (E := E) (mem_chart_source E q)
  have h4 : frameAt (E := E) q q = ContinuousLinearMap.id ℝ E := by
    ext1 v; exact tangentCoordChange_self (mem_extChartAt_source _)
  rw [h4] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z => (chart_symm q z).symm)

variable {A : SL(2, ℤ)}

namespace MappingTorus

/-- **The derivative of the projection** `ℝ³ → Q_A` at `v`, read in the chart at the image of `v`, is a power of `A`. -/
theorem exists_hasMFDerivAt_proj (v : E3) : ∃ g : DeckGroup A, lift (proj (DeckGroup A) v) = g • v ∧ HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (proj (DeckGroup A)) v (mapL (A ^ g.k)) := by
  obtain ⟨g, hg⟩ := proj_eq_iff.1 (proj_lift (proj (DeckGroup A) v))
  refine ⟨g, hg.symm, ?_⟩
  have h1 := hasMFDerivAt_proj_lift (proj (DeckGroup A) v)
  rw [← hg] at h1
  have h5 : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun x : E3 => g • x) v (mapL (A ^ g.k)) := (DeckGroup.hasFDerivAt_smul g v).hasMFDerivAt
  exact (HasMFDerivAt.comp v h1 h5).congr_of_eventuallyEq (Eventually.of_forall fun x => (proj_smul g x).symm)

/-- The vector `∂_t`. -/
abbrev dt : E3 := bas 1 none

theorem t_dt : t dt = 1 := by change coordL 1 none (bas 1 none) = 1; rw [coordL_bas]; simp
theorem x_dt : x dt = 0 := by change coordL 1 (some (0, 0)) (bas 1 none) = 0; rw [coordL_bas]; simp
theorem y_dt : y dt = 0 := by change coordL 1 (some (0, 1)) (bas 1 none) = 0; rw [coordL_bas]; simp

theorem mapL_dt (B : SL(2, ℤ)) : mapL B dt = dt := by
  refine ext' rfl ?_ ?_
  · rw [x_mapL, x_dt, y_dt]; ring
  · rw [y_mapL, x_dt, y_dt]; ring

theorem smul_add_dt (g : DeckGroup A) (v : E3) (s : ℝ) : g • (v + s • dt) = g • v + s • dt := by
  rw [DeckGroup.smul_def, DeckGroup.smul_def, map_add, map_smul, mapL_dt]; abel

/-! ## 1. The flow -/

/-- **The flow** `(t, X) ↦ (t + s, X)`. -/
def fl (s : ℝ) (q : MappingTorus A) : MappingTorus A := proj _ (lift q + s • dt)

theorem fl_proj (s : ℝ) (v : E3) : fl s (proj (DeckGroup A) v) = proj _ (v + s • dt) := by
  obtain ⟨g, hg⟩ := proj_eq_iff.1 (proj_lift (proj (DeckGroup A) v))
  rw [fl, ← hg, ← smul_add_dt, proj_smul]

/-- `t ↦ (t₀ + t, X)` is an integral curve of the Reeb field. -/
theorem isCurveOn_line (v : E3) : IsCurveOn (mappingTorusSH A).reeb (fun s : ℝ => proj (DeckGroup A) (v + s • dt)) univ := fun s _ => by
  obtain ⟨g, -, h1⟩ := exists_hasMFDerivAt_proj (A := A) (v + s • dt)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (fun s : ℝ => v + s • dt) s ((1 : ℝ →L[ℝ] ℝ).smulRight dt : ℝ →L[ℝ] E3) := by
    have h3 : HasDerivAt (fun s : ℝ => v + s • dt) ((1 : ℝ) • dt) s := ((hasDerivAt_id s).smul_const dt).const_add v
    rw [one_smul] at h3
    exact h3.hasFDerivAt.hasMFDerivAt
  refine ((HasMFDerivAt.comp s h1 h2).congr_mfderiv ?_).hasMFDerivWithinAt
  ext1
  change mapL (A ^ g.k) ((1 : ℝ) • dt) = (1 : ℝ) • (mappingTorusSH A).reeb _
  rw [mappingTorusSH_reeb, one_smul, mapL_dt]

/-- A loop `γ` with `γ' = τ R(γ)` is the image of a line in the direction `∂_t`. -/
theorem eq_line {γ : S¹ → MappingTorus A} {τ : ℝ} (hτ : 0 < τ) (hγ : SolvesReeb (mappingTorusSH A) γ τ) (s : ℝ) : γ s = proj _ (lift (γ 0) + (τ * s) • dt) := by
  have hEq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (I := 𝓘(ℝ, E3)) (t₀ := 0)
    ((mappingTorusSH A).isSmoothField_reeb.section.of_le (by norm_cast))
    (isMIntegralCurve_iff_isMIntegralCurveOn.2 (hγ.curve hτ)) (isMIntegralCurve_iff_isMIntegralCurveOn.2 (isCurveOn_line (A := A) (lift (γ 0)))) (by
      change γ ((0 / τ : ℝ) : S¹) = proj _ (lift (γ 0) + (0 : ℝ) • dt)
      rw [zero_div, zero_smul, add_zero]; exact (proj_lift _).symm)
  have h1 : γ ((τ * s / τ : ℝ) : S¹) = proj _ (lift (γ 0) + (τ * s) • dt) := congrFun hEq (τ * s)
  rwa [mul_div_cancel_left₀ _ hτ.ne'] at h1

/-- **The flow of the Reeb field.** -/
theorem flowMap_eq {s : ℝ} (hs : 0 ≤ s) : flowMap (mappingTorusSH A).reeb s = fl s := funext fun q => by
  have h1 := (isCurveOn_line (A := A) (lift q)).isTraj isOpen_univ hs (subset_univ _)
  rw [sub_zero, zero_smul, add_zero, proj_lift] at h1
  exact h1.flowMap_eq (mappingTorusSH A).isSmoothField_reeb hs

/-- **The derivative of the flow** at `q` is a power of `A`. -/
theorem hasMFDerivAt_fl (s : ℝ) (q : MappingTorus A) :
    ∃ g : DeckGroup A, lift (fl s q) = g • (lift q + s • dt) ∧ HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fl s) q (mapL (A ^ g.k)) := by
  obtain ⟨g, h0, h1⟩ := exists_hasMFDerivAt_proj (A := A) (lift q + s • dt)
  refine ⟨g, h0, ?_⟩
  have h2 := hasMFDerivAt_chart (E := E3) (mem_chart_source E3 q)
  have h3 : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun v : E3 => v + s • dt) (extChartAt 𝓘(ℝ, E3) q q) (ContinuousLinearMap.id ℝ E3) :=
    ((hasFDerivAt_id _).add_const _).hasMFDerivAt
  have h4 := HasMFDerivAt.comp q h3 h2
  have h5 := HasMFDerivAt.comp q (g := proj (DeckGroup A)) h1 h4
  have h6 : coframeAt (E := E3) q q = ContinuousLinearMap.id ℝ E3 := by
    ext1 v; exact tangentCoordChange_self (mem_extChartAt_source _)
  refine (h5.congr_mfderiv ?_).congr_of_eventuallyEq ?_
  · rw [h6]; rfl
  · filter_upwards [(chartAt E3 q).open_source.mem_nhds (mem_chart_source E3 q)] with p hp
    change fl s p = proj _ (chartAt E3 q p + s • dt)
    rw [← fl_proj, proj_chart hp]

/-! ## 2. The return map -/

/-- An element which maps `v + s ∂_t` to `v` shifts `t` by `-s`. -/
theorem k_eq_of_smul {g : DeckGroup A} {v : E3} {s : ℝ} (h : g • (v + s • dt) = v) : s = -g.k := by
  have h1 : t v + s * t dt + g.k = t v := congrArg t h
  rw [t_dt] at h1; linarith

/-- **The return map** of a periodic orbit of period `T` is `A^{-T}`, and `T` is an integer. -/
theorem exists_linReturn {P : PeriodicOrbit E3 (MappingTorus A)} (hP : IsReebOrbit (mappingTorusSH A) P) {γ : EmbeddedLoop E3 (MappingTorus A)} (hγ : γ ∈ P.reps) (s : S¹) :
    ∃ k : ℤ, P.T = -k ∧ ∀ v, (linReturn (mappingTorusSH A) P γ.1 s v : E3) = mapL (A ^ k) (v : E3) := by
  obtain ⟨-, hfix, -, hD, -⟩ := linReturn_apply hP hγ s
  obtain ⟨g, h1, h2⟩ := hasMFDerivAt_fl P.T (γ.1 s)
  rw [flowMap_eq P.T_pos.le] at hfix hD
  rw [hfix] at h1
  refine ⟨g.k, k_eq_of_smul h1.symm, fun v => (hD v).trans ?_⟩
  exact congrArg (fun L : E3 →L[ℝ] E3 => L v) h2.mfderiv

end MappingTorus

open MappingTorus

namespace EigenBasis

variable (e : EigenBasis A)

include e in
/-- `A^k` has only the eigenvalues `e^{±kμ}` on the vectors with `t = 0`. -/
theorem eigenvalue {k : ℤ} {v : E3} (hv : t v = 0) (hv0 : v ≠ 0) {r : ℝ} (h : mapL (A ^ k) v = r • v) : r = Real.exp (k * e.μ) ∨ r = Real.exp (-(k * e.μ)) := by
  have h1 := congrArg e.U h
  have h2 := congrArg e.S h
  rw [U_map, map_smul, smul_eq_mul] at h1
  rw [S_map, map_smul, smul_eq_mul] at h2
  by_cases hU : e.U v = 0
  · have hS : e.S v ≠ 0 := fun hS => hv0 (by rw [e.eq_of_t_eq_zero hv, hU, hS]; simp)
    exact Or.inr (mul_right_cancel₀ hS h2).symm
  · exact Or.inl (mul_right_cancel₀ hU h1).symm

include e in
/-- **All periodic orbits are non-degenerate.** -/
theorem isNondegenerate : (mappingTorusSH A).IsNondegenerate := fun P hP γ hγ s hspec => by
  obtain ⟨k, hk, hD⟩ := exists_linReturn hP hγ s
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.2 hspec).exists_hasEigenvector
  have hv1 : mapL (A ^ k) (v : E3) = (1 : ℝ) • (v : E3) := (hD v).symm.trans (congrArg Subtype.val hv.apply_eq_smul)
  have hk0 : (k : ℝ) * e.μ ≠ 0 := mul_ne_zero (fun h => P.T_pos.ne' (by rw [hk, h, neg_zero])) e.pos.ne'
  rcases e.eigenvalue ((mem_xi_mappingTorusSH A).1 v.2) (fun h => hv.2 (Subtype.ext h)) hv1 with h | h
  · exact hk0 (Real.exp_eq_one_iff _ |>.1 h.symm)
  · exact hk0 (neg_eq_zero.1 (Real.exp_eq_one_iff _ |>.1 h.symm))

end EigenBasis

end SFT

import SFT.Orbit.CauchyRiemannGluedOrbit
import SFT.PeriodicOrbit
import SFT.StableHamiltonianExamples

/-!
# A Reeb orbit with covering number two and a proper embedding

A witness for the assumptions of `SFT.IsReebOrbit.exists_isHol` and `SFT.IsReebOrbit.exists_glueZ_crGlueOrbit` (Fish–Hofer, Notes II,
Section 3; blueprint 15.4): the torus `T^{2m+1} = ℝ^{2m+1}/ℤ^{2m+1}` with the stable Hamiltonian structure `(dz, Σ dx_i ∧ dy_i)`, its
standard compatible `J`, and the closed orbits of `∂_z`.

* `exists_cover`: with an orbit `([γ], T, k)` also `([γ], j·T/k, j)` is a periodic orbit of the Reeb vector field, for all `j ≥ 1`.
* **`exists_orbit_torus`**: for all `j ≥ 1` the Reeb vector field of `T^{2m+1}` has a periodic orbit with covering number `j`;
  `exists_embedding_torus`: `T^{2m+1}` has a proper embedding into some `ℝᴺ`.
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Manifold
open Set Filter Topology MeasureTheory
open GWMemoir

noncomputable section

namespace SFT.Orbit

/-- **Multiple covers**: with `([γ], T, k)` also `([γ], j·T/k, j)` is a periodic orbit of `R`. -/
theorem exists_cover {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Q]
    [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {P : PeriodicOrbit E Q}
    (hP : IsReebOrbit H P) {j : ℕ} (hj : 1 ≤ j) :
    ∃ P' : PeriodicOrbit E Q, IsReebOrbit H P' ∧ P'.cls = P.cls ∧ P'.k = j ∧ P'.T = j * P.minPeriod := by
  obtain ⟨γ, hγ⟩ := P.reps_nonempty
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hk : (0 : ℝ) < P.k := by exact_mod_cast P.one_le
  have hT : 0 < j * P.minPeriod := mul_pos hj' (div_pos P.T_pos hk)
  refine ⟨PeriodicOrbit.mk' γ (j * P.minPeriod) j hT hj, isReebOrbit_of (γ := γ) rfl ?_, hγ, rfl, rfl⟩
  have h : (PeriodicOrbit.mk' γ (j * P.minPeriod) j hT hj).minPeriod = P.minPeriod := mul_div_cancel_left₀ _ hj'.ne'
  rw [h]
  exact hP γ hγ

/-- **The closed orbits of `∂_z` on `T^{2m+1}`**, with every covering number `j ≥ 1`. -/
theorem exists_orbit_torus (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ P : PeriodicOrbit (Ehat m) (IntTorus (Option (Fin m × Fin 2))), IsReebOrbit (torusSH m) P ∧ P.k = j := by
  let L := intLattice (Option (Fin m × Fin 2))
  let x : ℝ → IntTorus (Option (Fin m × Fin 2)) := fun t => torusPi L (t • bas m none)
  have hx : IsCurveOn (torusSH m).reeb x univ := fun t _ => by
    have h1 : HasFDerivAt (fun t : ℝ => t • bas m none) (ContinuousLinearMap.toSpanSingleton ℝ (bas m none)) t :=
      (ContinuousLinearMap.toSpanSingleton ℝ (bas m none)).hasFDerivAt
    have h2 := HasMFDerivAt.comp t (torus_hasMFDerivAt_pi L (t • bas m none)) h1.hasMFDerivAt
    refine (h2.congr_mfderiv ?_).hasMFDerivWithinAt
    rw [torusSH_reeb]
    rfl
  have hper : x 1 = x 0 := by
    have h1 : torusPi L (bas m none) = 0 := (torus_pi_eq_zero_iff L _).2 fun p => by
      classical
      rcases p with _ | p
      · exact ⟨1, by rw [← coordL_apply, coordL_bas]; simp⟩
      · exact ⟨0, by rw [← coordL_apply, coordL_bas]; simp⟩
    simp only [x, one_smul, zero_smul, h1, map_zero]
  obtain ⟨P, hP, -⟩ := remark_18_8 (torusSH m) hx one_pos hper
  obtain ⟨P', h1, -, h2, -⟩ := exists_cover hP hj
  exact ⟨P', h1, h2⟩

/-- `T^{2m+1}` has a proper embedding into some `ℝᴺ`. -/
theorem exists_embedding_torus (m : ℕ) :
    ∃ (N : ℕ) (φ : IntTorus (Option (Fin m × Fin 2)) → Fin N → ℝ), IsProperEmbedding (Ehat m) φ := by
  obtain ⟨N, e, h1, h2, h3⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, Ehat m))
    (M := IntTorus (Option (Fin m × Fin 2)))
  exact ⟨N, _, (IsProperEmbedding.of_compactSpace h1 h2.injective h3).linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ)⟩

/-- All assumptions of `IsReebOrbit.exists_glueZ_crGlueOrbit` hold together, with the covering number `2`. -/
example : ∃ (N : ℕ) (φ : IntTorus (Option (Fin 1 × Fin 2)) → Fin N → ℝ) (_ : (torusSH 1).CompatibleJ)
    (P : PeriodicOrbit (Ehat 1) (IntTorus (Option (Fin 1 × Fin 2)))),
    IsProperEmbedding (Ehat 1) φ ∧ IsReebOrbit (torusSH 1) P ∧ P.k = 2 := by
  obtain ⟨N, φ, hφ⟩ := exists_embedding_torus 1
  obtain ⟨P, hP, hk⟩ := exists_orbit_torus 1 one_le_two
  exact ⟨N, φ, torusSHJ 1, P, hφ, hP, hk⟩

end SFT.Orbit

import SFT.SectionIndex.IndexSummary
import SFT.Orientation.BuildingFrames
import SFT.Invariance.ProductCount
import SFT.Building.IndexAddConst

/-!
# The index of a constant sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* **`Building.hasIndexNumber_const`**: the number of the index formula for the constant sphere with three marked points is `(n - 3) · 2 + 2 · 3 = 2 n`, since `c₁ = 0` for a constant map (`OrbitData.c1_const`); so **`isIndexAt_constSphere`**: on the space of stable buildings, where the shift is divided out, the section `∂̄_J̃` has the index `2 n - 1 = dim Q` there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.EndSystem.EndBundle
open SFT.Fredholm (Ambient SumV sumCS SmLoop)
open SFT.Node (eq_zero_of_mem_specSet)

noncomputable section

namespace SFT

/-! ## The constant sphere -/

namespace Building

open NodedSurface Polyfold.SBLocalization SFT.Perturbation StrongPolyfoldBundle Polyfold.GroupoidalCategory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} [T2Space Q]

/-- **The constant sphere** with the value `q₀` and with the three marked points `P`. -/
def constSphere (q₀ : Q) {P : Set S2} (hP : P.ncard = 3) (δ : OrbitsStar H → ℝ) : Building H 3 δ := ⟨spheres Unit, constData H q₀ P, isBuilding_const q₀ hP⟩

section Const

variable (q₀ : Q) {P : Set S2} (hP : P.ncard = 3)

include hP in
/-- The constant sphere is a building of every class `k ≥ 3`. -/
theorem isBuilding_const_all {k : ℕ} (hk : 3 ≤ k) {δ : OrbitsStar H → ℝ} : (constData H q₀ P).IsBuilding k δ := by
  have h := isBuilding_const (H := H) q₀ hP (δ := δ)
  have hpos := constData_posAll (H := H) q₀ (P := P)
  have hneg := constData_negAll (H := H) q₀ (P := P)
  exact ⟨h.finite_neg, h.finite_mark, h.finite_pos, h.neg_mark, h.neg_pos, h.mark_pos, h.free_nodal, h.floor_const, h.floor_le, h.floor_node, h.floor_neg, h.floor_pos, h.orbit_none, h.orbit_iface, h.continuousOn_a, h.continuousOn_u,
    fun x _ _ => ⟨isHlocNear_of_contMDiffAt hk (Eventually.of_forall fun _ => contMDiffAt_const), isHlocNear_of_contMDiffAt hk (Eventually.of_forall fun _ => contMDiffAt_const)⟩,
    fun x y h => by have h1 := h.1; rw [nodes_spheres] at h1; exact absurd h1 (notMem_empty _),
    fun z hz => by rw [hpos] at hz; exact absurd hz (notMem_empty _), fun z hz => by rw [hneg] at hz; exact absurd hz (notMem_empty _),
    h.angle_iface, h.angle_empty, h.angle_match, h.area_nonneg, h.stable, h.nontrivial⟩

variable {J : H.CompatibleJ} (δ : WeightSequence J)

theorem isLevel_constSphere (m : ℕ) : (constSphere q₀ hP (δ.δ 0).δ).IsLevel δ m := isBuilding_const_all q₀ hP (by omega)

theorem isHolomorphic_constSphere : (constSphere q₀ hP (δ.δ 0).δ).IsHolomorphic (J := J) := fun x _ _ v => by
  have h1 : ((spheres Unit).tmap (fun _ => (0 : ℝ)) (fun _ => q₀) x : E2 →L[ℝ] ℝ × E) = 0 := by
    have h2 : (spheres Unit).d (fun _ => (0 : ℝ)) x = 0 := mfderiv_const
    have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun _ : (spheres Unit).S => q₀) x = 0 := mfderiv_const
    exact (congrArg₂ (fun (A : E2 →L[ℝ] ℝ) (B : E2 →L[ℝ] E) => A.prod B) h2 h3).trans rfl
  change ((spheres Unit).tmap (fun _ => (0 : ℝ)) (fun _ => q₀) x : E2 →L[ℝ] ℝ × E) _ = J.Jtilde q₀ (((spheres Unit).tmap (fun _ => (0 : ℝ)) (fun _ => q₀) x : E2 →L[ℝ] ℝ × E) v)
  rw [h1]
  exact (map_zero (J.Jtilde q₀)).symm

variable [CompactSpace Q]

theorem nodalEuler_sphere : (spheres Unit).nodalEuler univ = 2 := by
  have : Nonempty (spheres Unit).S := ⟨sp () zeroS⟩
  have hc : ∀ x : (spheres Unit).S, connectedComponent x = univ := fun x => by
    obtain ⟨i, p, rfl⟩ := sp_surj x
    rw [component_sp]
    exact eq_univ_of_forall fun y => ⟨y.2, rfl⟩
  have h3 : halfEuler (univ : Set (spheres Unit).S) = 1 := by
    have h4 : ∀ C : ConnectedComponents (spheres Unit).S, C = ConnectedComponents.mk (sp () zeroS) := fun C => by
      rw [← mk_out C, ConnectedComponents.coe_eq_coe', hc]; exact mem_univ _
    rw [halfEuler, finsum_mem_def, finsum_eq_single _ (ConnectedComponents.mk (sp () zeroS)) fun C hC => absurd (h4 C) hC]
    refine (indicator_of_mem (mem_univ _) _).trans ?_
    obtain ⟨i, p, h⟩ := sp_surj ((ConnectedComponents.mk (sp () zeroS)).out : (spheres Unit).S)
    rw [h]; exact NodedSurface.compWeight_of_simplyConnected (simplyConnected_component i p)
  rw [NodedSurface.nodalEuler, h3, nodalPts_spheres, empty_inter, ncard_empty]; norm_num

/-- **The number of the index formula for the constant sphere** is `(n - 3) · 2 + 2 · 3 = 2 n`. -/
theorem hasIndexNumber_const : (constSphere q₀ hP (δ.δ 0).δ).HasIndexNumber (isLevel_constSphere q₀ hP δ) (2 * n) := by
  obtain ⟨γ, ψ, hψ⟩ := SFT.Glue.exists_trivs J
  obtain ⟨N, Φ, ⟨𝒜⟩⟩ := exists_ambient_some J
  obtain ⟨𝒪, h𝒪⟩ := Building.exists_hasTriv (isLevel_constSphere q₀ hP δ) hψ
  refine ⟨γ, ψ, 𝒪, N, Φ, 𝒜, hψ, h𝒪, ?_⟩
  have hΓ : ((constSphere q₀ hP (δ.δ 0).δ).ends δ).Γ = ∅ := by
    change (constData H q₀ P).posAll ∪ (constData H q₀ P).negAll = ∅
    rw [constData_negAll, constData_posAll, union_empty]
  have : Nonempty (constSphere q₀ hP (δ.δ 0).δ).dom.S := ⟨sp () zeroS⟩
  rw [indNum, 𝒪.c1_const 𝒜 _ (.const 0) (.const q₀) hΓ]
  have e1 : (constSphere q₀ hP (δ.δ 0).δ).dom.nodalEuler univ = 2 := nodalEuler_sphere
  have e2 : (constSphere q₀ hP (δ.δ 0).δ).data.pos = ∅ := rfl
  have e3 : (constSphere q₀ hP (δ.δ 0).δ).data.neg = ∅ := rfl
  have e4 : (constSphere q₀ hP (δ.δ 0).δ).data.mark.ncard = 3 := (ncard_image_of_injective _ fun a b h => (sp_inj.1 h).2).trans hP
  rw [e1, e2, e3, e4, ncard_empty, _root_.finsum_mem_empty]
  push_cast; ring

variable [HasProperEmbedding E Q] {R : CRRep δ}

/-- **`ind D = 2 n` at the constant sphere.** -/
theorem hasInd_constSphere (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : HasInd R (constSphere q₀ hP (δ.δ 0).δ) (2 * n) :=
  (index_formula hn hR).2 ⟨_, hasIndexNumber_const q₀ hP δ⟩

/-- **The index of `∂̄_J̃` at an object over the constant sphere** is `2 n - 1`, the dimension of `Q`. -/
theorem isIndexAt_constSphere (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ (constSphere q₀ hP (δ.δ 0).δ)) : R.S.A.B.IsIndexAt R.F x (2 * n - 1) := by
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  obtain ⟨γ, ψ, 𝒪, N, Φ, 𝒜, hψ, h𝒪, h⟩ := hasIndexNumber_const (J := J) q₀ hP δ
  rw [h]
  exact (isIndexAt_iff hn hR hF (isLevel_constSphere q₀ hP δ) hψ h𝒪 𝒜 hx).2 rfl

end Const

end Building

end SFT

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Reading a manifold near a compact set by finitely many functions

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), 5.8: conditions on maps into a manifold `Q` do not depend on the
embedding `Q ⊂ ℝᴺ`. Near a compact set no embedding of `Q` is needed.

* **`exists_reading`**: for a compact set `K ⊆ Q` there are a smooth map `e : Q → (E × ℝ)^ι`, `ι` finite, a neighbourhood
  `U` of `K` and an open set `O ⊇ e(U)` such that every smooth function `f` on `Q` is on `U` of the form `F ∘ e`, `F` smooth
  on `O`. The sets `U`, `O` and the map `e` do not depend on `f`.
* `exists_bump_mem`: for a neighbourhood `U` of a point there is a smooth function with values in `[0, 1]`, equal to `1` near
  the point and `0` off `U`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q]
  [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
variable (E) in
theorem exists_bump_mem [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q} {U : Set Q} (hU : U ∈ 𝓝 q) :
    ∃ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ᶠ y in 𝓝 q, f y = 1) ∧ (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧
      ∀ y, f y ≠ 0 → y ∈ U := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E)) hU).mem_iff.1 hU
  exact ⟨f, f.contMDiff, f.eventuallyEq_one, fun y => f.mem_Icc, fun y hy => hf hy⟩

/-- **Reading `Q` near a compact set by finitely many functions.** -/
theorem exists_reading {K : Set Q} (hK : IsCompact K) :
    ∃ (ι : Type) (_ : Fintype ι) (e : Q → ι → E × ℝ) (U : Set Q) (O : Set (ι → E × ℝ)),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ι → E × ℝ) ∞ e ∧ IsOpen U ∧ K ⊆ U ∧ IsOpen O ∧ (∀ q ∈ U, e q ∈ O) ∧
      ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : Q → G), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ f →
        ∃ F : (ι → E × ℝ) → G, ContDiffOn ℝ ∞ F O ∧ ∀ q ∈ U, F (e q) = f q := by
  classical
  let b : ∀ q : Q, SmoothBumpFunction 𝓘(ℝ, E) q := fun q => Classical.arbitrary _
  have hb : ∀ q ∈ K, interior {y | b q y = 1} ∈ 𝓝 q := fun q _ =>
    interior_mem_nhds.2 (b q).eventuallyEq_one
  obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover (fun q => interior {y | b q y = 1}) hb
  let θ : ℝ → ℝ := fun x => Real.smoothTransition (4 * x - 2)
  have hθs : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hθ0 : ∀ x, x ≤ 1 / 2 → θ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθ1 : θ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hθn : ∀ x, 0 ≤ θ x := fun x => Real.smoothTransition.nonneg _
  let e : Q → t → E × ℝ := fun q i => (b i q • extChartAt 𝓘(ℝ, E) (i : Q) q, b i q)
  set U : Set Q := ⋃ q ∈ t, interior {y | b q y = 1} with hU
  let T : t → Set (E × ℝ) := fun i => {y | y.2 ≠ 0 ∧ y.2⁻¹ • y.1 ∈ (extChartAt 𝓘(ℝ, E) (i : Q)).target}
  have hT : ∀ i, IsOpen (T i) := fun i => by
    have h1 : ContinuousOn (fun y : E × ℝ => y.2⁻¹ • y.1) {y | y.2 ≠ 0} :=
      (continuousOn_snd.inv₀ fun _ h => h).smul continuousOn_fst
    exact h1.isOpen_inter_preimage (isOpen_ne_fun continuous_snd continuous_const)
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (i : Q))
  let O : Set (t → E × ℝ) := (⋂ i, {y | (y i).2 < 1 / 2} ∪ {y | y i ∈ T i}) ∩ {y | 1 / 2 < ∑ i, θ (y i).2}
  have hO : IsOpen O := by
    refine (isOpen_iInter_of_finite fun i => ?_).inter ?_
    · exact (isOpen_lt (by fun_prop) continuous_const).union ((hT i).preimage (continuous_apply i))
    · refine isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => ?_)
      exact hθs.continuous.comp (by fun_prop)
  have hcoord : ∀ (i : t) (q : Q), 1 / 2 ≤ b i q → q ∈ (extChartAt 𝓘(ℝ, E) (i : Q)).source ∧ e q i ∈ T i ∧
      (e q i).2⁻¹ • (e q i).1 = extChartAt 𝓘(ℝ, E) (i : Q) q := fun i q h => by
    have h0 : b i q ≠ 0 := by linarith
    have h1 : q ∈ (extChartAt 𝓘(ℝ, E) (i : Q)).source := by
      rw [extChartAt_source]; exact (b i).support_subset_source h0
    have h2 : (e q i).2⁻¹ • (e q i).1 = extChartAt 𝓘(ℝ, E) (i : Q) q := inv_smul_smul₀ h0 _
    exact ⟨h1, ⟨h0, by rw [h2]; exact (extChartAt 𝓘(ℝ, E) (i : Q)).map_source h1⟩, h2⟩
  refine ⟨t, inferInstance, e, U, O, ?_, ?_, fun q hq => ?_, hO, fun q hq => ⟨mem_iInter.2 fun i => ?_, ?_⟩,
    fun {G} _ _ f hf => ?_⟩
  · refine contMDiff_pi_space.2 fun i => ?_
    exact ((b i).contMDiff_smul contMDiffOn_extChartAt).prodMk_space (b i).contMDiff
  · exact isOpen_biUnion fun _ _ => isOpen_interior
  · exact htK hq
  · by_cases h : b i q < 1 / 2
    · exact Or.inl h
    · exact Or.inr (hcoord i q (not_lt.1 h)).2.1
  · obtain ⟨c, hc, hq'⟩ := mem_iUnion₂.1 hq
    have h1 : b c q = 1 := interior_subset (s := {y | b c y = 1}) hq'
    have h2 : θ (e q ⟨c, hc⟩).2 = 1 := by change θ (b c q) = 1; rw [h1, hθ1]
    have h3 : θ (e q ⟨c, hc⟩).2 ≤ ∑ i, θ (e q i).2 :=
      Finset.single_le_sum (f := fun i => θ (e q i).2) (fun i _ => hθn _) (Finset.mem_univ _)
    change (1 : ℝ) / 2 < ∑ i, θ (e q i).2
    linarith
  · let g : t → E → G := fun i => f ∘ (extChartAt 𝓘(ℝ, E) (i : Q)).symm
    have hg : ∀ i, ContDiffOn ℝ ∞ (g i) (extChartAt 𝓘(ℝ, E) (i : Q)).target := fun i =>
      contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (i : Q)))
    refine ⟨fun y => (∑ i, θ (y i).2)⁻¹ • ∑ i, θ (y i).2 • g i ((y i).2⁻¹ • (y i).1), fun y hy => ?_, fun q hq => ?_⟩
    · refine ContDiffAt.contDiffWithinAt (ContDiffAt.smul (ContDiffAt.inv ?_ ?_) (ContDiffAt.sum fun i _ => ?_))
      · exact ContDiffAt.sum fun i _ => (hθs.comp (by fun_prop : ContDiff ℝ ∞ fun y : t → E × ℝ => (y i).2)).contDiffAt
      · have : (1 : ℝ) / 2 < ∑ i, θ (y i).2 := hy.2
        linarith
      · rcases mem_iInter.1 hy.1 i with h | h
        · have h1 : (fun y : t → E × ℝ => θ (y i).2 • g i ((y i).2⁻¹ • (y i).1)) =ᶠ[𝓝 y] fun _ => 0 := by
            filter_upwards [(isOpen_lt (by fun_prop : Continuous fun y : t → E × ℝ => (y i).2)
              continuous_const).mem_nhds h] with z hz
            have hz' : (z i).2 < 1 / 2 := hz
            rw [hθ0 _ hz'.le, zero_smul]
          exact contDiffAt_const.congr_of_eventuallyEq h1
        · have h1 : ContDiffAt ℝ ∞ (fun y : t → E × ℝ => (y i).2⁻¹ • (y i).1) y :=
            ((by fun_prop : ContDiffAt ℝ ∞ (fun y : t → E × ℝ => (y i).2) y).inv h.1).smul (by fun_prop)
          exact (hθs.comp (by fun_prop : ContDiff ℝ ∞ fun y : t → E × ℝ => (y i).2)).contDiffAt.smul
            (ContDiffAt.comp (g := g i) (f := fun y : t → E × ℝ => (y i).2⁻¹ • (y i).1) y
              ((hg i).contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (i : Q)).mem_nhds h.2)) h1)
    · have h1 : ∀ i, θ (e q i).2 • g i ((e q i).2⁻¹ • (e q i).1) = θ (e q i).2 • f q := fun i => by
        by_cases h : b i q < 1 / 2
        · rw [hθ0 (e q i).2 h.le, zero_smul, zero_smul]
        · obtain ⟨h2, -, h3⟩ := hcoord i q (not_lt.1 h)
          rw [h3]
          change _ • f ((extChartAt 𝓘(ℝ, E) (i : Q)).symm (extChartAt 𝓘(ℝ, E) (i : Q) q)) = _
          rw [PartialEquiv.left_inv _ h2]
      have h2 : (0 : ℝ) < ∑ i, θ (e q i).2 := by
        obtain ⟨c, hc, hq'⟩ := mem_iUnion₂.1 hq
        have h1 : b c q = 1 := interior_subset (s := {y | b c y = 1}) hq'
        have h2 : θ (e q ⟨c, hc⟩).2 = 1 := by change θ (b c q) = 1; rw [h1, hθ1]
        have h3 : θ (e q ⟨c, hc⟩).2 ≤ ∑ i, θ (e q i).2 :=
          Finset.single_le_sum (f := fun i => θ (e q i).2) (fun i _ => hθn _) (Finset.mem_univ _)
        linarith
      dsimp only
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_smul, inv_smul_smul₀ h2.ne']

end SFT

import SFT.MarkedInvariance.ShiftInvariance
import SFT.MarkedInvariance.SphereSheets
import SFT.Marked.LocalValue
import SFT.Marked.FaceIndex

/-!
# The dimension of the solutions with a marked sphere is at least `dim Q`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

Near a solution `b ⊔ c` with one floor the value of the constant sphere `c` can be changed. So the solutions near it, whose dimension is `ind - 1`, contain a family with `dim Q` parameters.

* **`PerturbationOver.le_dim`**: if the dimension at a solution with one floor is `p`, then `dim Q ≤ p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

/-- If the points near `(t₀, g₀)` with the second part `g₀` lie on finitely many sheets and one of the sheets is regular at `(t₀, g₀)`, then the dimension of the sheets is at least that of the first factor. -/
theorem le_of_shift {k p : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace (Par k × G)] [BorelSpace (Par k × G)] {κ : Type*} [Countable κ] (S : κ → Sheet (Par k × G) p) (i : κ) {t₀ : Par k} {g₀ : G} (hr : (S i).RegularAt (t₀, g₀))
    (hS : ∃ W₁ ∈ 𝓝 t₀, ∃ W₂ ∈ 𝓝 g₀, ∀ j, ∀ t ∈ W₁, ∀ t' ∈ W₁, ∀ v ∈ W₂, (t, v) ∈ (S j).carrier → (t', v) ∈ (S j).carrier) : k ≤ p := by
  obtain ⟨u₀, hu, h1, h2, h3⟩ := hr
  obtain ⟨W₁, hW₁, W₂, hW₂, hsh⟩ := hS
  have hφ : ContinuousAt (S i).φ u₀ := ((S i).hasFDerivWithinAt u₀ hu).continuousWithinAt.continuousAt h2
  have key : ∀ t : Par k, ∃ x, (S i).dφ u₀ x = (t, 0) := fun t => by
    refine Sheet.mem_range_of_shift (S i) S h2 h3 ?_
    have c1 : Tendsto (fun z : Par p × ℝ => (S i).φ z.1) (𝓝 (u₀, 0)) (𝓝 (t₀, g₀)) := h1 ▸ hφ.tendsto.comp continuousAt_fst.tendsto
    have c2 : Tendsto (fun z : Par p × ℝ => (S i).φ z.1 + z.2 • ((t, 0) : Par k × G)) (𝓝 (u₀, 0)) (𝓝 (t₀, g₀)) := by
      have h4 : Tendsto (fun z : Par p × ℝ => z.2 • ((t, 0) : Par k × G)) (𝓝 (u₀, 0)) (𝓝 ((0 : ℝ) • ((t, 0) : Par k × G))) := (continuous_snd.smul continuous_const).tendsto _
      simpa using c1.add h4
    have h5 : W₁ ×ˢ W₂ ∈ 𝓝 (t₀, g₀) := prod_mem_nhds hW₁ hW₂
    have h6 : ∀ᶠ z : Par p × ℝ in 𝓝 (u₀, 0), z.1 ∈ (S i).dom := continuousAt_fst.eventually h2
    filter_upwards [c1.eventually h5, c2.eventually h5, h6] with z z1 z2 z3
    have h7 : (S i).φ z.1 + z.2 • ((t, 0) : Par k × G) = (((S i).φ z.1).1 + z.2 • t, ((S i).φ z.1).2) := Prod.ext rfl (by simp)
    rw [h7] at z2 ⊢
    exact mem_iUnion.2 ⟨i, hsh i _ z1.1 _ z2.1 _ z1.2 ⟨z.1, z3, rfl⟩⟩
  let l : Par p →ₗ[ℝ] Par k := (LinearMap.fst ℝ (Par k) G).comp ((S i).dφ u₀ : Par p →ₗ[ℝ] Par k × G)
  have hl : Surjective l := fun t => (key t).imp fun x hx => congrArg Prod.fst hx
  simpa using LinearMap.finrank_le_finrank_of_surjective hl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

set_option maxHeartbeats 1600000 in
-- the types of the structures are large
/-- **The dimension at a solution with one floor and a marked sphere is at least `dim Q`.** -/
theorem PerturbationOver.le_dim (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀)
    (hx₀ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₀)) {a : BClass H} {p : ℕ} {o : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 a p) o) (hxi : R.S.A.X.PObj.levelVal 1 x₀ ∈ indexClassPart R 𝒰 a p) : k ≤ p := by
  let P := R.S.A.X.PObj
  have hoc : IsContOver (indexClassPart R 𝒰 a p) o := by
    have h1 := ho.isContOn
    unfold IsContOver
    with_reducible exact h1
  have hpos : 0 < modelTheta R Λ (P.levelVal 1 x₀) := by
    obtain ⟨γ, h1, -, h3⟩ := hx₀
    exact h.modelTheta_pos hn hR h3 h1
  obtain ⟨C, hC⟩ := h.exists_localStructure hoc subset_rfl subset_rfl hxi hpos
  obtain ⟨i₀, -⟩ := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure C.mem_U).1 (show 0 < (indexClassPart R 𝒰 a p).indicator (modelTheta R Λ) _ by rw [indicator_of_mem hxi]; exact hpos)
  have : Finite C.ι := Finite.of_fintype _
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- in the dimension `0` the solutions near `x₀` are one point
    by_contra hk
    have hk : 0 < k := Nat.pos_of_ne_zero fun h1 => hk h1.le
    obtain ⟨V, hV, hxV, -, hc⟩ := exists_sheets_chart (X := R.S.A.X) (N := C.M) C.isSubmanifoldOfDim K.isChart K.mem_source
    have hnear : (V ∩ C.U) ∩ indexClassPart R 𝒰 a ((0 : ℕ) : ℤ) ∈ 𝓝 (P.levelVal 1 x₀) := inter_mem (inter_mem (hV.mem_nhds hxV) (C.isOpen_U.mem_nhds C.mem_U)) ((h.isOpen_indexClassPart _).mem_nhds hxi)
    obtain ⟨W, hW, W₁, hW₁, hsh⟩ := K.shift _ hnear
    have : Nontrivial (Par k) := by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      infer_instance
    obtain ⟨t, ht, hne⟩ : ∃ t ∈ W₁, t ≠ (K.h (K.ψ (P.levelVal 1 x₀))).1 := by
      have h1 : (𝓝[≠] (K.h (K.ψ (P.levelVal 1 x₀))).1).NeBot := Module.punctured_nhds_neBot ℝ (Par k) _
      obtain ⟨t, h2, h3⟩ := h1.nonempty_of_mem (inter_mem_nhdsWithin _ hW₁)
      exact ⟨t, h3, h2⟩
    obtain ⟨y, hy, -, -, hys, hyF⟩ := hsh _ (mem_of_mem_nhds hW) hx₀ t ht
    obtain ⟨j, hj⟩ : ∃ j, y ∈ C.M j := by
      obtain ⟨γ, h1, -, h3⟩ := hys
      refine (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure hy.1.2).1 ?_
      change 0 < (indexClassPart R 𝒰 a ((0 : ℕ) : ℤ)).indicator (modelTheta R Λ) y
      rw [indicator_of_mem hy.2]
      exact h.modelTheta_pos hn hR h3 h1
    obtain ⟨c, -⟩ := hc j (C.mem_M j)
    have h1 : y = P.levelVal 1 x₀ := eq_of_graphChart_zero c ⟨hj, hy.1.1⟩ ⟨C.mem_M j, hxV⟩
    exact hne ((congrArg Prod.fst hyF).symm.trans (by rw [h1]))
  · obtain ⟨V, hV, c, hc, hbV, -, hVK, -, hVr, -⟩ := h.exists_sphere_sheets hn hR K hx₀ hp C hC.represents (fun i => FormEval.sheets_subset_msheets (hC.sheets i)) (U := univ) univ_mem
    obtain ⟨W₁, hW₁, W₂, hW₂, hsh⟩ := h.hasShiftInvariance hn hR e q₁ q₀ x₀ K _ _ hx₀ C V hV hbV hVK c hc
    let _ : MeasurableSpace (Par k × K.G) := borel _
    have : BorelSpace (Par k × K.G) := ⟨rfl⟩
    exact le_of_shift (fun i => (hc i).imageSheet ((C.orient i).restrict hV).tangent) i₀ (hVr i₀ _ ⟨C.mem_M i₀, hbV⟩) ⟨W₁, hW₁, W₂, hW₂, fun j t ht t' ht' v hv => (hsh j t ht t' ht' v hv).1.1⟩

end SFT

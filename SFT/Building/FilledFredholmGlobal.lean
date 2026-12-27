import SFT.Building.FilledFredholmAll
import SFT.Filler.SectionFredholmGlobal

/-!
# The Cauchy–Riemann section over the space of buildings, from the estimate on the core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.4 and §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7, 3.1.11, 3.6.3.

* `HasAllCoreEstimates δ`: the estimate `HasCoreEstimates` on the core, for every full chart at a building of all classes and every map `f` with the property `IsReadSection`.
* **`exists_isConjugateToBasicGerm_tgtInv`**: for a filled section `f` and the change `Θ` of the target, `v ↦ Θ'(c + v) f(c + v) - Θ'(c) f(c)` is conjugate to a basic germ.
* **`hasBasicGerms_of_core`**: `HasAllCoreEstimates δ` implies `HasBasicGerms δ`; the sc⁺-section is the constant `f(c)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- **The filled section after the change of the target.** For a filled section `f` and the change `Θ` of the target on the necks, `v ↦ Θ'(c + v) f(c + v) - Θ'(c) f(c)` is conjugate to a basic germ near `0`, given the estimate on the
core for the maps with the property `IsReadSection`. -/
theorem exists_isConjugateToBasicGerm_tgtInv (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsFilledSection Fc D f W s₂) (G : GaugeOps Fc)
    (hcore : ∀ (g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W' : Set ((KSrc X 𝒜 h) 0)) (s : ℝ), IsReadSection Fc D g W' s → HasCoreEstimates 𝒜 h g) :
    ∃ W₀ : Set ((KSrc X 𝒜 h) 0), IsOpen W₀ ∧ kcen X 𝒜 h ∈ W₀ ∧ W₀ ⊆ W ∧
      IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h)
        fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h)) := by
  obtain ⟨W', hW', S, -, -, h1, -⟩ := exists_isReadSection hf G
  obtain ⟨W₀, a1, a2, a3, a4⟩ := exists_isConjugateToBasicGerm_kcen hB h1 (hcore _ _ _ h1)
  exact ⟨W₀, a1, a2, a3.trans hW', a4⟩

variable (δ) in
/-- **The estimates on the core**, for every full chart at a building of all classes with coordinates by sections, and every `f` with the property `IsReadSection`. -/
def HasAllCoreEstimates : Prop :=
  ∀ (X : ChartData δ) (_ : X.IsFull) (_ : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (C : SecCoord X 𝒜 h) (_ : LinkNear C) (D : X.CRData)
    (Fc : FibreChange C) (g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc X 𝒜 h) 0)) (s : ℝ), IsReadSection Fc D g W s → HasCoreEstimates 𝒜 h g

/-- **From the estimate on the core to the hypothesis on the filled sections.** -/
theorem hasBasicGerms_of_core (hc : HasAllCoreEstimates δ) : HasBasicGerms δ := fun X hX hB 𝒜 h C hL D => by
  obtain ⟨Fc⟩ := exists_fibreChange (C := C) (rest_smooth hB)
  obtain ⟨f, W, s₂, hf⟩ := exists_isFilledSection hL Fc D
  obtain ⟨G⟩ := nonempty_gaugeOps Fc
  obtain ⟨W', -, S, -, -, h1, -⟩ := exists_isReadSection hf G
  obtain ⟨W₀, a1, a2, -, a4⟩ := exists_isConjugateToBasicGerm_tgtInv hB hf G (hc X hX hB 𝒜 h C hL D Fc)
  have e0 : G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h)) = f (kcen X 𝒜 h) := (G.tgt_kcen 0 _).2
  have hs : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := by
    have h2 := (h1.smooth 0).mem_smooth ⟨h1.cen_mem, fun _ => le_refl (0 : ℝ)⟩ (kcen_smooth X 𝒜 h)
    exact e0 ▸ h2
  obtain ⟨w, hw⟩ := ((mapBundle 𝒜 h).sp 2 le_rfl).mem_smooth_iff.1 hs 1
  have hws : (w : ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).shift.smooth := by
    refine (ScScale.mem_smooth_iff _).2 fun m => ?_
    obtain ⟨z, hz⟩ := ((mapBundle 𝒜 h).sp 2 le_rfl).mem_smooth_iff.1 hs (m + 1)
    refine ⟨z, ((mapBundle 𝒜 h).sp 2 le_rfl).toBase_injective 1 ?_⟩
    exact (((mapBundle 𝒜 h).sp 2 le_rfl).shift_toBase m z).symm.trans (hz.trans hw.symm)
  refine ⟨Fc, f, W, W₀, s₂, G, fun _ => w, hf, a1, a2, isScSmooth_const_of_mem_smooth (G := KSrc X 𝒜 h) (isRelOpen_kquad (a1.preimage (continuous_const.add continuous_id))).isScDomain hws, hw, ?_⟩
  have e1 : (fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h))) =
      fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 w := by rw [e0, hw]
  exact e1 ▸ a4

/-- **`∂̄_J̃` is an sc-Fredholm section over the space of stable buildings** in a closed manifold of dimension `2 n - 1`, `n ≥ 2`, given the estimate on the core, the regularity in the charts and that the smooth points of the charts are
buildings of all classes. -/
theorem isFredholm_dbarJ_of_core [CompactSpace Q] (hn : 2 ≤ n) (hc : HasAllCoreEstimates δ) (hreg : IsRegularizingInCharts δ fun _ => True) (hsm : SmoothPointsAreSmooth δ fun _ => True) :
    (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).IsFredholm := isFredholm_dbarJ_of_hasBasicGerms hn (hasBasicGerms_of_core hc) hreg hsm

end SFT.Filler

import SFT.Building.BuildingFredholm
import SFT.Filler.SectionFredholmCR

/-!
# The germ at a building from a basic germ of the filled section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.4 and §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7, 3.1.11, 3.6.3.

* `HasBasicGerms δ`: the hypothesis on the filled sections: in every full chart around a building of all classes, with coordinates by sections, some filled section is conjugate to a basic germ after subtraction of an sc⁺-section.
* **`hasCentredGerm_of_hasBasicGerms`**: then every building of all classes has the property `HasCentredGerm` of `BuildingFredholm.lean`, for `n ≥ 2`.
* **`isFredholm_dbarJ_of_hasBasicGerms`**: the Cauchy–Riemann section is sc-Fredholm under this hypothesis and the two on the regularity.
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

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable (δ) in
/-- **The hypothesis on the filled sections**: for every full chart `X` at a building of all classes with coordinates by sections `C`, there are a filled section `f`, a change of the target `Θ`, a neighbourhood `W₀` of the centre `c` and an
sc⁺-section `s₁` with `s₁(0) = f(c)` for which `v ↦ Θ'(c + v) f(c + v) - s₁(v)` is conjugate to a basic germ. -/
def HasBasicGerms : Prop :=
  ∀ (X : ChartData δ) (_ : X.IsFull) (_ : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (C : SecCoord X 𝒜 h) (_ : LinkNear C) (D : X.CRData),
    ∃ (Fc : FibreChange C) (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W W₀ : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ) (G : GaugeOps Fc) (s₁ : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0),
      IsFilledSection Fc D f W s₂ ∧ IsOpen W₀ ∧ kcen X 𝒜 h ∈ W₀ ∧
      IsScSmooth (E := KSrc X 𝒜 h) (F := ((mapBundle 𝒜 h).sp 2 le_rfl).shift) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) s₁ ∧ ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ 0) = f (kcen X 𝒜 h) ∧
      IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h)
        fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ v)

/-- **Every building of all classes has a chart in which the germ at the centre is tame sc-Fredholm**, if the filled sections are conjugate to basic germs. -/
theorem hasCentredGerm_of_hasBasicGerms [CompactSpace Q] (hn : 2 ≤ n) (hb : HasBasicGerms δ) (α : Building H 3 (δ.δ 0).δ) (hl : ∀ m, α.IsLevel δ m) : HasCentredGerm δ (fun _ => True) α := by
  obtain ⟨X, ⟨hX, -, ⟨D⟩⟩, -, ⟨e⟩⟩ := (holdsForSmall_true.and holdsForSmall_crData).exists_chart α
  have hl' : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ := fun m => e.isLevel (hl m)
  have h := BuildingData.IsBuilding.isSmoothCylMap hl' X.hB.finite_punct
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC X.L)
  obtain ⟨C, hC⟩ := SFT.Filler.exists_secCoord_near hn X 𝒜 h hl'
  obtain ⟨Fc, f, W, W₀, s₂, G, s₁, h1, h2, h3, h4, h5, h6⟩ := hb X hX hl' 𝒜 h C hC D
  exact ⟨⟨X, hX, trivial, D⟩, ⟨e⟩, h1.isScFredholmGermTame_model_of_scPlus G h2 h3 h4 h5 h6 ⟨_, X.center_mem⟩⟩

/-- **`∂̄_J̃` is an sc-Fredholm section over the space of stable buildings** in a closed manifold of dimension `2 n - 1`, `n ≥ 2`, if the filled sections are conjugate to basic germs, the section is regularizing in the charts and the smooth
points of the charts are buildings of all classes. -/
theorem isFredholm_dbarJ_of_hasBasicGerms [CompactSpace Q] (hn : 2 ≤ n) (hb : HasBasicGerms δ) (hreg : IsRegularizingInCharts δ fun _ => True) (hsm : SmoothPointsAreSmooth δ fun _ => True) :
    (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).IsFredholm := isFredholm_dbarJ_closed hreg hsm (hasCentredGerm_of_hasBasicGerms hn hb)

end SFT.Filler

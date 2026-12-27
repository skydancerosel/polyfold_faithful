import SFT.Building.TransitionMember

/-!
# The transition from a family into a chart, with smoothness

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3.

`ChartData.HasFamilyTransition` gives, for a uniformizing family `𝓕` of the domain of a building and a chart `X'`, a map `f` of the parameters which is continuous at one point. Here `f` is sc-smooth on a neighbourhood in `{r ≥ 0}`.

* `ChartData.HasSmoothFamilyTransition`: the statement.
* **`ChartData.hasSmoothFamilyTransition`**: it holds for every chart on the right side.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

/-- **The sc-smooth transition map from a family into a chart**. `𝓕` is a uniformizing family of the domain of a building `B`, with ambient loops `L` and a cut-off function `β`; `Ψ(p)` is the glued building. For every isomorphism
`Φ₀ : Ψ(p₀) → Ψ'(p₀')`, `p₀' ∈ O'`, there are an open `O ∋ p₀` and a map `f`, `f(p₀) = p₀'`, sc-smooth on `O ∩ {r ≥ 0}`, such that for all `p ∈ O` with `r ≥ 0` for which `Ψ(p)` is a building with values in the hypersurface, `f(p) ∈ O'` and
`Ψ(p)` is isomorphic to `Ψ'(f(p))`. -/
def HasSmoothFamilyTransition (X' : ChartData δ) : Prop :=
  ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F₀) {N : ℕ}
    (L : BaseLoops B N) {β : ℝ → ℝ}, IsCutoff β → ∀ {p₀ : (𝓕.PSp N hB) 0}, p₀.1 ∈ glueDom hB → (∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) →
    ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).IsBuilding 3 (δ.δ 0).δ,
    (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1 ζ).2 ∈ range L.emb) →
    ∀ {p₀' : X'.Sp 0} (hp' : p₀' ∈ X'.O), Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued p₀' hp') →
    ∃ (O : Set ((𝓕.PSp N hB) 0)) (f : (𝓕.PSp N hB) 0 → X'.Sp 0), IsOpen O ∧ p₀ ∈ O ∧ f p₀ = p₀' ∧ IsScSmooth (E := 𝓕.PSp N hB) (F := X'.Sp) (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f ∧
      ∀ p ∈ O, (∀ m, 0 ≤ p.1.1 m) → ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
        (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) →
        ∃ hp' : f p ∈ X'.O, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued (f p) hp'))

/-- **The transition map is sc-smooth**, for every chart on the right side. -/
theorem hasSmoothFamilyTransition [CompactSpace Q] (X' : ChartData δ) : X'.HasSmoothFamilyTransition := by
  intro I _ Y B hB P F₀ 𝓕 N L β hβ p₀ hp hO hb hv p₀' hp' Φ₀
  let _ : ∀ c, Fintype (markedPieces X'.B X'.P c).marks := fun c => Fintype.ofFinite _
  obtain ⟨Θ, -, h1, -, h2, -⟩ := exists_contDiff_change (IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion : IsProperEmbedding E L.emb) X'.isProperEmbedding
  obtain ⟨S, h3⟩ := BuildingFamily.exists_startIso hβ X'.hβ h2 hp (mem_glueDom hp') hO (goodAt hp').param hb (isBuilding hp') hv (mem_range hp') Φ₀
  obtain ⟨D⟩ := BuildingFamily.exists_moveData S
  obtain ⟨M, -⟩ := D.exists_movedPoints X'.pts_subset hβ X'.hβ h1 (.of_mem hp) hO (.of_mem (mem_glueDom hp')) (goodAt hp') X'.anchor_off (sat hp') (G := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨T⟩ := M.exists_heights X'.lam hβ X'.hβ h1 (.of_mem hp) hO (.of_mem (mem_glueDom hp')) (r_nonneg hp') (goodAt hp') Φ₀.top.symm X'.anchor_off (level_eq hp')
  obtain ⟨O, f, h4⟩ := X'.hasTransitionMap 𝓕 L hβ hp hO hb hv hp' Φ₀ h1 h2 h3 T
  obtain ⟨O₁, n1, n2, n3, n4⟩ := h4.exists_iso hβ h2 hp
  refine ⟨O₁, f, n1, n2, h4.start, h4.smooth.of_subset (BuildingFamily.isScDomain_inter 𝓕 n1) (inter_subset_inter_left _ n3), fun p h5 h6 h7 h8 => ?_⟩
  obtain ⟨a1, Ψ, -⟩ := n4 p h5 h6 h7 h8
  exact ⟨a1, ⟨Ψ⟩⟩

end ChartData

end SFT

import SFT.Building.FilledClassical
import SFT.Building.PlaneExample
import SFT.Filler.SectionFredholmGlobal

/-!
# Charts in which the linearized Cauchy–Riemann operator is continuous in the norm

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3 and §18.3.

* **`exists_chart_contDiffOn`**: over a closed manifold every building of all classes, of height one and without nodal pairs, is the centre of a full chart with all the data of `IsFilledSection.exists_contDiffOn`.
* **`exists_chart_contDiffOn_plane`**: an example with a puncture: the plane over an ellipsoid. It has height one, no nodal pairs, and is asymptotic to a cylinder over a closed Reeb orbit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-- **Every building of all classes, of height one and without nodal pairs, is the centre of a full chart in which the linearized Cauchy–Riemann operator is continuous in the norm**, over a closed manifold of dimension `2 n - 1`, `n ≥ 2`. For the filled section `f` of this chart
there is a neighbourhood `W'` of the centre on which `f` is the Cauchy–Riemann section in the coordinates and is `C^∞` in the classical sense; `Df` at the points of level `1` is the classical derivative, and it is continuous for the norm of the bounded operators. -/
theorem exists_chart_contDiffOn [CompactSpace Q] (hn : 2 ≤ n) (α : Building H 3 (δ.δ 0).δ) (hl : ∀ m, α.IsLevel δ m) (hT : α.data.top = 0) (hN : α.dom.nodes = ∅) :
    ∃ (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (C : SecCoord X 𝒜 h) (Fc : FibreChange C) (D : X.CRData) (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ),
      X.IsFull ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = 0 ∧ IsEmpty (FloorNode X.B) ∧ IsFilledSection Fc D f W s₂ ∧
      ∃ W' : Set ((KSrc X 𝒜 h) 0), IsOpen W' ∧ kcen X 𝒜 h ∈ W' ∧ W' ⊆ W ∩ kquad X 𝒜 h ∧ ContDiffOn ℝ ∞ f W' ∧
        (∀ p ∈ W', f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p)))) ∧
        (∀ x ∈ (KSrc X 𝒜 h).lvlSet W' 1, scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (W ∩ kquad X 𝒜 h) f x = fderiv ℝ f ((KSrc X 𝒜 h).toBase 1 x)) ∧
        ContinuousOn (fderiv ℝ f) W' ∧
        ContinuousOn (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (W ∩ kquad X 𝒜 h) f) ((KSrc X 𝒜 h).lvlSet W' 1) := by
  obtain ⟨X, ⟨hX, -, ⟨D⟩⟩, -, ⟨e⟩⟩ := (holdsForSmall_true.and holdsForSmall_crData).exists_chart α
  have hl' : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ := fun m => e.isLevel (hl m)
  have h := BuildingData.IsBuilding.isSmoothCylMap hl' X.hB.finite_punct
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC X.L)
  obtain ⟨C, hC⟩ := SFT.Filler.exists_secCoord_near hn X 𝒜 h hl'
  obtain ⟨Fc⟩ := SFT.Filler.exists_fibreChange (C := C) (rest_smooth hl')
  obtain ⟨f, W, s₂, hf⟩ := exists_isFilledSection hC Fc D
  have hT' : X.B.top = 0 := e.top.symm.trans hT
  have hN' : IsEmpty (FloorNode X.B) := ⟨fun z => by
    have h1 : Sym2.map e.φ.φ z.1 ∈ α.dom.nodes := e.φ.nodes ▸ mem_image_of_mem _ z.2.1
    rw [hN] at h1; exact h1⟩
  exact ⟨X, 𝒜, h, C, Fc, D, f, W, s₂, hX, ⟨e⟩, hT', hN', hf, hf.exists_contDiffOn hl' hT'⟩

open Ellipsoid in
/-- **An example with a puncture**: the plane over the ellipsoid `S³` with an irrational parameter. The building has one positive puncture and satisfies the hypotheses of `exists_chart_contDiffOn`. -/
theorem exists_chart_contDiffOn_plane {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (δ.δ 0).δ), (∀ m, α.IsLevel δ m) ∧ α.data.top = 0 ∧ α.dom.nodes = ∅ ∧ α.data.pos.Nonempty ∧
      ∃ (X : ChartData δ) (𝒜 : Ambient (ellCJ hb) (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap (ellCJ hb).Jtilde X.B.a X.B.u) (C : SecCoord X 𝒜 h) (Fc : FibreChange C) (D : X.CRData) (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0)
        (W W' : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ), X.IsFull ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ IsFilledSection Fc D f W s₂ ∧ IsOpen W' ∧ kcen X 𝒜 h ∈ W' ∧ ContDiffOn ℝ ∞ f W' ∧
        ContinuousOn (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (W ∩ kquad X 𝒜 h) f) ((KSrc X 𝒜 h).lvlSet W' 1) := by
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let α : Building (ellSH hb) 3 (δ.δ 0).δ := ⟨spheres Unit, planeData hb, isBuilding_plane hb le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt⟩
  have hl : ∀ m, α.IsLevel δ m := fun m => isBuilding_plane hb (by omega) (fun o => ((δ.δ m).pos o).le) (δ.δ m).lt
  obtain ⟨X, 𝒜, h, C, Fc, D, f, W, s₂, h1, h2, -, -, h3, W', h4, h5, -, h6, -, -, -, h7⟩ := exists_chart_contDiffOn le_rfl α hl rfl (nodes_spheres (I := Unit))
  exact ⟨δ, α, hl, rfl, nodes_spheres (I := Unit), singleton_nonempty _, X, 𝒜, h, C, Fc, D, f, W, W', s₂, h1, h2, h3, h4, h5, h6, h7⟩

end SFT.Filler

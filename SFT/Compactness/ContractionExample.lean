import SFT.Compactness.ContractionBuildings
import SFT.Building.OrderedBreaking

/-!
# An example for contracted limit data

The sequence of planes of `Ellipsoid.exists_orderedBreaking`, which breaks into a building of height two, satisfies the hypotheses of `exists_contracted`.  So `LimitData` and `Contracted` occur together for a sequence of holomorphic curves which are not constant.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT.Compactness

open Ellipsoid

/-- **An example**: a sequence of planes for the ellipsoid with weights `1` and `√2`, which breaks, has a subsequence with contracted limit data on the planes with their punctures. -/
theorem exists_contracted_breaking : ∃ (b : ℝ) (hb : 1 ≤ b) (F : ℕ → OrderedBuilding (ellSH hb) (ellCJ hb)) (F₀ : OrderedBuilding (ellSH hb) (ellCJ hb)),
    (∀ i, (F i).HasSignature 0 0) ∧ F₀.B.top = 1 ∧ F₀.LimitOf F ∧
      ∃ κ, StrictMono κ ∧ ∃ (M M' : ℕ) (T : ∀ i, List (F (κ i)).X.S) (hT : ∀ i, (F (κ i)).IsAdded (T i) M) (ι : Fin M' ↪ Fin M) (D : GluedSeq fun i => NodalSurface.keepMarks ((F (κ i)).toNodal (hT i)) ι) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → S3),
        (∀ i, (NodalSurface.keepMarks ((F (κ i)).toNodal (hT i)) ι).special = (F (κ i)).B.special) ∧
          LimitData (E := E3) D (fun i => (F (κ i)).B.a) (fun i => (F (κ i)).B.u) (fun i => (F (κ i)).areaOn (hT i)) σ a₀ u₀ ∧ Contracted D fun i => (F (κ i)).areaOn (hT i) := by
  obtain ⟨b, hb, Λ, F, F₀, hN, hF, -, h1, -, h2⟩ := exists_orderedBreaking
  exact ⟨b, hb, F, F₀, fun i => (hF i).1, h1, h2, exists_contracted (ellCJ hb) le_rfl hN 0 0 Λ F fun i => ⟨(hF i).1, (hF i).2.1⟩⟩

end SFT.Compactness

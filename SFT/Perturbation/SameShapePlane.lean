import SFT.Perturbation.SameShapeEnds
import SFT.Perturbation.StraightMembers

/-!
# A decomposition near the identity at the plane

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.3, D1.4.

**`exists_isNearDec_ellipsoid`**: at the plane in the symplectization of the ellipsoid, which has one positive puncture, there are a chart, a field of discs and a decomposition with one end which satisfy `IsNearDec`. The straightened members come from `hasStraightMembers`. The end is not paired.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData Ellipsoid

/-- **`IsNearDec` with a free puncture**: the plane over the ellipsoid `S³` with an irrational parameter. -/
theorem exists_isNearDec_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (p : Building (ellSH hb) 3 (δ.δ 0).δ) (X : ChartData δ) (V : Set (Building (ellSH hb) 3 (δ.δ 0).δ)) (d : DiscFam δ) (Φ : Building.Iso p (X.glued X.center X.center_mem))
      (Φb : ∀ b : p.floorPieces, Building.Iso (p.piece b) (X.glued X.center X.center_mem)) (σ ε₀ L : ℝ) (q : X.Sp 0) (hq : q ∈ X.O)
      (D : Decomposition stdRho L (fun _ : p.floorPieces => d) (fun _ => X.glued q hq) (X.glued X.center X.center_mem)),
      p.data.pos.Nonempty ∧ X.IsFull ∧ IsDiscField V d ∧ p ∈ V ∧
        IsNearDec (Xb := fun _ => X) (q := fun _ => q) (hq := fun _ => hq) Φ Φb σ ε₀ D (Building.Iso.refl _) (fun _ => Building.Iso.refl _) fun _ => normDiscs X d σ q hq :=
  exists_isNearDec_plane hb hirr fun _ X d => hasStraightMembers X d

end SFT

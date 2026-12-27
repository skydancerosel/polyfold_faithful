import SFT.Building.InterleaveChain
import SFT.Building.InterleaveRetarget
import SFT.Perturbation.ColumnGluing
import SFT.Building.PiecesLink

/-!
# Interleaving: maps on the glued surfaces of the limit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapter 9.

* **`InterleaveData.IsRead`**: maps `(a₂, u₂)` on the glued surfaces over the building `B` which are the maps of the sequences `z_c`, up to a constant, on the parts over `W_c`, and trivial cylinders over the columns `U_s`.
* `InterleaveData.IsRead.rdH_eq`: on the part over `W_c` the reading of `(a₂, u₂)` in the family of `B` is the reading of `z_c` in the family of `C_c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev _root_.Polyfold.GroupoidalCategory
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler MarkedSurface

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData CylEnd Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace InterleaveData

variable {K S : Type} [Finite K] {𝒰 : Ultrafilter ℕ} {z : K → ℕ → Building H 3 (δ.δ 0).δ} {col : S → orbits H} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (D : InterleaveData 𝒰 z col hβ) {βs : ℕ → Building H 3 (δ.δ 0).δ} (C₀ : FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) βs)

/-- **The maps `(a₂, u₂)` on the glued surfaces are put together from the `z_c` and trivial cylinders.** The parametrization of the orbit and the height of the cylinder over `U_s` are given by `γ` and `τ`; they may depend on the coordinates of the cylinders. -/
structure IsRead (γ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → EmbeddedLoop E Q) (τ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → ℝ) (a₂ : ∀ i, (C₀.srf i).S → ℝ) (u₂ : ∀ i, (C₀.srf i).S → Q) : Prop where
  r : ∀ i, C₀.r i = D.r i
  par : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), ∀ p, (D.conv c).a i p = C₀.a i ((D.removal c).resNode p)
  glue : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), DropGluing D.B (D.W c) 0 D.B.top D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) (D.C c) (D.𝓕' c).𝔅 (gluePar ((D.conv c).pp i).1) (D.str' c i) (D.ε c) D.Λ
  /-- over `W_c`: the maps of `z_c`, up to the constant `t` -/
  part : ∀ c, ∀ᶠ i in (𝒰 : Filter ℕ), ∃ Φ : ((D.conv c).srf i).S → (C₀.srf i).S, FamConv.IsLink C₀ (D.conv c) (D.ε c) i Φ ∧ (∀ ζ ζ', s(Φ ζ, Φ ζ') ∈ (C₀.srf i).nodes ↔ s(ζ, ζ') ∈ ((D.conv c).srf i).nodes) ∧
    ∃ t : ℝ, (∀ y, gluedShift (C₀.r i) (flo D.hB (D.ε c y)) = gluedShift ((D.conv c).r i) (flo (D.hC c) y) + t) ∧
      ∀ ζ ∉ ((D.𝓕' c).gluedData ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i)).punct, a₂ i (Φ ζ) = (D.conv c).a' i ζ + t ∧ u₂ i (Φ ζ) = (D.conv c).u' i ζ
  /-- over `U_s`: a trivial cylinder over the orbit `col s` -/
  column : ∀ s, ∀ᶠ i in (𝒰 : Filter ℕ), ∃ T : ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i), T.q 0 ∈ D.B.neg ∧ D.B.orbit (T.q 0) = some (col s) ∧ (∀ j ≤ D.B.top, T.d₁ j * T.d₂ j = D.Λ (T.q j) (T.p j)) ∧
    ∀ j ≤ D.B.top, ∀ (w : ℂ) (p : ℝ × ℝ), T.m j * w = expPolar p → (T.φ' j).symm w ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (C₀.pp i).1) →
      a₂ i (D.𝓕.prP (C₀.pp i) ((T.φ' j).symm w)) = (col s).1.T * p.1 + τ s i T ∧ u₂ i (D.𝓕.prP (C₀.pp i) ((T.φ' j).symm w)) = coverCurve (γ s i T) (col s).1.k p.2

variable {D C₀}

/-- **The reading of the maps on the part over `W_c`.** -/
theorem rdH_eq {c : K} {i : ℕ} {a₂ : (C₀.srf i).S → ℝ} {u₂ : (C₀.srf i).S → Q} {Φ : ((D.conv c).srf i).S → (C₀.srf i).S} {t : ℝ}
    (ht : ∀ y, gluedShift (C₀.r i) (flo D.hB (D.ε c y)) = gluedShift ((D.conv c).r i) (flo (D.hC c) y) + t)
    (ha : ∀ ζ ∉ ((D.𝓕' c).gluedData ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i)).punct, a₂ (Φ ζ) = (D.conv c).a' i ζ + t ∧ u₂ (Φ ζ) = (D.conv c).u' i ζ)
    {y : (NodedSurface.sigma (D.Y' c)).S} {x : (NodedSurface.sigma D.Y).S} (h : Φ ((D.𝓕' c).prP ((D.conv c).pp i) y) = D.𝓕.prP (C₀.pp i) x) (hx : flo D.hB (D.ε c y) = flo D.hB x)
    (hp : (D.𝓕' c).prP ((D.conv c).pp i) y ∉ ((D.𝓕' c).gluedData ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i)).punct) :
    C₀.rdH i (C₀.r i) a₂ u₂ x = (D.𝓕' c).readMap (δ := δ) (hB := D.hC c) (D.L.restr D.hL (D.hR c) (D.hC c)) ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i) y := by
  obtain ⟨h1, h2⟩ := ha _ hp
  unfold FamConv.rdH
  rw [← h, ← hx, ht, h1, h2]
  refine Prod.ext ?_ rfl
  exact add_sub_add_right_eq_sub _ _ _

end InterleaveData

end SFT

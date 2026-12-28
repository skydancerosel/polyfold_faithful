import SFT.Invariance.PartsRange

/-!
# Visible identifications of a part with a member of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3.

Let `X` be a chart at `p`, `P` a part of `p` and `Y` a chart at `P.y`.

* `hiddenT x ℓ`: the points of `Ψ(x)` which come only from points of depth `> ℓ` at the punctures and from points of trivial cylinders of the centre.
* `IsVisibleAlong`: an isomorphism `e` of the domain of a member of `Y` with the part of `Ψ(x)` over `P`, along which the data agree up to the depth `ℓ'`, and which is near the inclusion for a test.
* **`partsVisibleAlong`**: near the centre every part with one floor has such an identification.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q]

/-- The points of `Ψ(x)` which come only from points of depth `> ℓ` at the punctures and from points of trivial cylinders of the centre. -/
def hiddenT {X : ChartData δ} (x : X.Sp 0) (ℓ : ℝ) := ChartData.deep x (discPart (X := X.Srf) X.𝓕.𝔅.chart X.B.punct ℓ ∪ {y | X.B.IsTrivialCyl y})

theorem hidden_subset_hiddenT {X : ChartData δ} (x : X.Sp 0) (ℓ : ℝ) : ChartData.hidden x ℓ ⊆ hiddenT x ℓ := ChartData.deep_mono x subset_union_left

theorem hiddenT_anti {X : ChartData δ} (x : X.Sp 0) {ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') : hiddenT x ℓ' ⊆ hiddenT x ℓ := ChartData.deep_mono x (union_subset_union_left _ (discPart_anti _ _ h))

variable {p : Building H 3 (δ.δ 0).δ} {X Y : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (P : PartData p) (Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem))

/-- **`e` identifies a member of `Y` with the part `S` of `Ψ(x)` over `P`**: the data agree up to the depth `ℓ'`, and `e` is near the inclusion for the test `𝒩₁`. -/
structure IsVisibleAlong (𝒩₁ : PartTest Φ P Ψ) (ℓ' : ℝ) {x : X.Sp 0} (hx : x ∈ X.O) {S : Set (X.glued x hx).dom.S} {m : ℕ} (hS : (X.glued x hx).data.IsPart S m m) {r : Y.Sp 0} (hr : r ∈ Y.O)
    (e : (Y.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom) : Prop where
  mem_iff : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x y ∈ S ↔ y ∈ partSet Φ P
  agrees : BuildingData.AgreesAlong e (Y.glued r hr).data ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).data (ChartData.hidden r ℓ')
  near : ∀ j, ∀ z ∈ 𝒩₁.C () j, ∃ s ∈ 𝒩₁.V () j, (X.glued x hx).dom.incl hS.clopen (e.φ (Y.pr r z)) = X.pr x s

variable {Φ}

/-- **Near the centre every part with one floor is identified with a member of the chart at a part of the cover.** -/
theorem partsVisibleAlong (hcyl : p.CylHolomorphic) {a : BClass H} (𝒞 : PartCover Φ a) (ℓ : ℝ) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ∀ (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m),
      ∃ i, ((X.glued x hx).data.sphereMark ⊆ S → p.data.sphereMark ⊆ (𝒞.P i).W) ∧ ∃ r ∈ 𝒞.U i, ∃ (hr : r ∈ (𝒞.Xc i).O) (e : ((𝒞.Xc i).glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom), IsVisibleAlong Φ (𝒞.P i) (𝒞.Φc i) (𝒞.𝒩 i) ℓ hx hS hr e := by
  filter_upwards [partsVisiblyNear_range hcyl 𝒞 ℓ] with x h hx S m hS
  obtain ⟨i, a1, a2, -, ⟨r, hr, e, b1, b2, b3⟩, -⟩ := h hx S m hS
  exact ⟨i, a1, r, b1, hr, e, a2, b2, b3⟩

end SFT

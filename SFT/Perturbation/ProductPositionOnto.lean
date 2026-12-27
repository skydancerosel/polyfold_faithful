import SFT.Perturbation.ProductPositionReduced
import SFT.Perturbation.ProductPositionCylVar

/-!
# Products of solutions are in general position, from the product formula

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

* **`productsReducedOnto_of_productFormulaNear`**: `ProductsReducedOnto R` follows from `ProductFormulaNear R`; the variations on the trivial cylinders exist by `ontoCylStatement`;
* **`exists_faceGerm'`**: the germ of variations of a smooth object with all pieces, without a hypothesis on the trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **Products of solutions are in general position** (`ProductsReducedOnto K R`), if the product formula holds near the products of solutions. -/
theorem productsReducedOnto_of_productFormulaNear {K : Type} [DataKeys δ K] {R : CRRep δ} (hK : KeysAlongFaces K R) (h : ProductFormulaNear K R) : ProductsReducedOnto K R := productsReducedOnto (fun 𝒜 => ontoCylStatement (δ := δ) (𝒜 := 𝒜)) hK h

/-- **At every smooth object there is a germ of variations which parametrizes its stratum with all pieces**; it satisfies the conditions of `PieceVariations` if the building over the object is holomorphic on its trivial cylinders. -/
theorem exists_faceGerm' {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
    (𝒜 : Ambient J Φ) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {x : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) :
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → a.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm a.S.A x xb fun _ : CylPt (T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι),
      IsFaceGerm T xb Tb 𝔤 ∧ ((∀ z, (T.bld (a.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z → (T.bld (a.S.A.X.PObj.levelVal 1 x)).crSection δ z = 0) → PieceVariations T xb Tb 𝒜 𝔤) :=
  exists_faceGerm 𝒜 (ontoCylStatement (δ := δ) (𝒜 := 𝒜)) ha hF hx

end SFT

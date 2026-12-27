import SFT.Lift.DecoratedBuildings
import SFT.Lift.TotalProperties

/-!
# The polyfold class of the decorated buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 17; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definition 17.1.22 and Theorem 17.1.26.

* `decoratedPolyfold_isZhou`, `decoratedPolyfold_isEffective`: the polyfold structure of the decorated buildings satisfies the Zhou condition and is effective. So it defines a polyfold class on the orbit space.
* **`decorated_centred_class`**: this class is also given by the uniformizers `p ↦ (Ψ(p), T_p d)` for which `Ψ` is centred at the object, which are the ones used in the proper polyfold covering functor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] (bp : orbits H → Q)
  {𝒞 : ChartData δ → Prop} (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞))

/-- **The polyfold structure of the decorated buildings satisfies the Zhou condition** (Definition 17.1.22). -/
theorem decoratedPolyfold_isZhou : (decoratedPolyfold bp 𝒬).IsZhou := (decoSystem bp 𝒬).totalPolyfold_isZhou _ 𝒬.isZhou_isEffective.2.1

/-- **The polyfold structure of the decorated buildings is effective.** -/
theorem decoratedPolyfold_isEffective : (decoratedPolyfold bp 𝒬).IsEffective := (decoSystem bp 𝒬).totalPolyfold_isEffective _ 𝒬.isZhou_isEffective.2.2.1

/-- The polyfold structure of the decorated buildings with the uniformizers `p ↦ (Ψ(p), T_p d)` in `F(α, d')` for which `Ψ` is centred at `α`. -/
def decoratedCentred : (decorated bp 𝒬).PolyfoldConstruction :=
  (decoratedPolyfold bp 𝒬).restrictF ((decoSystem bp 𝒬).restrictTotalF (F' := centredF 𝒬.construction) (buildings_hcov 𝒬)) ((decoSystem bp 𝒬).restrictTotalF_subset centredF_subset _)

/-- **The centred uniformizers define the same polyfold class on the space of decorated buildings.** -/
theorem decorated_centred_class (h𝒞 : HoldsForSmall 𝒞) : ∃ h' : (decoratedCentred bp 𝒬).IsZhou, (decoratedCentred bp 𝒬).polyfoldClass h' = (decoratedPolyfold bp 𝒬).polyfoldClass (decoratedPolyfold_isZhou bp 𝒬) :=
  (decoSystem bp 𝒬).totalPolyfold_restrictF_class centredF_subset (hasCentredClasses 𝒬 h𝒞).hcov _ _

end SFT

import GWMemoir.General.DeformationFlow
import GWMemoir.General.DeligneMumford

/-!
# Propositions 2.5, 2.7 and 2.8 for stable noded Riemann surfaces

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 15–16.

## Main results

* **`prop_2_7`**: Proposition 2.7, in the form `Prop_2_7` in which it is used in the other files.
* **`prop_2_8`**: Proposition 2.8, for every stable `α`.
* `DimensionFormula`: the value of `dim_ℂ H¹(α)` in Proposition 2.5, a consequence of the theorem of
  Riemann and Roch; **`prop_2_5_iff`**: the other parts of Proposition 2.5 hold.
-/

set_option autoImplicit false

open Set

noncomputable section

namespace GWMemoir.General

open MarkedSurface

/-- **Proposition 2.7** holds. -/
theorem prop_2_7 (L : Type) : Prop_2_7 L := exists_goodDeformation_of_stable

/-- **Proposition 2.8**: a stable `α` has a good complex deformation and an invariant small disk structure
such that `j(v) = j` on the discs. -/
theorem prop_2_8 {L : Type} (α : MarkedSurface L) (h : α.Admissible) (hst : α.IsStable) :
    ∃ 𝔡 : GoodDeformation α, 𝔡.IsStronglyComplex ∧ ∃ 𝒟 : SmallDiskStructure α.X,
      𝒟.IsInvariant (α.Aut : Set (α.X.Iso α.X)) ∧
        ∀ v ∈ 𝔡.V, ∀ x ∈ 𝒟.union, (𝔡.j v).J x = α.X.j.J x := by
  have : Finite α.Aut := hst
  obtain ⟨𝔡, h𝔡⟩ := exists_goodDeformation_of_stable α h hst
  exact ⟨𝔡, h𝔡, exists_smallDisk_of_goodDeformation 𝔡⟩

/-- **The dimension formula** `dim_ℂ H¹(α) = 3 g_a + #M - #D - 3` (p. 15) for a stable connected `α`. -/
def DimensionFormula (L : Type) : Prop := ∀ α : MarkedSurface L, α.Admissible → α.IsStable →
  (Module.finrank ℂ α.H1 : ℤ) = 3 * α.X.arithGenus + α.marks.ncard - α.X.nodes.ncard - 3

/-- **Proposition 2.5** is equivalent to the dimension formula: `∂̄` is injective on `Γ₀(α)` and
`H¹(α)` is finite-dimensional. -/
theorem prop_2_5_iff (L : Type) : Prop_2_5 L ↔ DimensionFormula L :=
  ⟨fun H α h hst => (H α h hst).2.2, fun H α h hst =>
    ⟨fun _ hξ hd => dbar_injective_of_stable hst hξ hd, finiteDimensional_H1_of_stable h hst,
      H α h hst⟩⟩

end GWMemoir.General

import GWMemoir.General.DomainFamilyTheorem
import GWMemoir.General.DomainFamilyTheoremLogarithmic
import GWMemoir.General.DomainFamilyContinuity

/-!
# Theorem 2.13: good uniformizing families

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Definition 2.12 and Theorem 2.13, pp. 20–24.

For a good deformation and a small disk structure the family `(a, v) ↦ α_{(a, v)}` over a small invariant
neighbourhood `O` of `0` satisfies the conditions of Definition 2.12: the map `p(a, v) = [α_{(a, v)}]` is continuous in
the DM-topology, it is open by the local universal property, isomorphisms between members are canonical, and the
partial Kodaira differentials are bijective.

For the logarithmic profile, Definition 2.12 asks also for complex linear partial Kodaira differentials when the
deformation is complex.  This is proved for the strongly complex deformations of Proposition 2.7, for which the
differential of `v ↦ j(v)` is complex linear at every `v` and not only modulo the image of `∂̄`.

## Main results

* `continuousClasses`: the maps `p` are continuous.
* **`theorem_2_13`**: Theorem 2.13 for the exponential gluing profile.
* **`theorem_2_13_of_isStronglyComplex`**: Theorem 2.13 for both gluing profiles and strongly complex deformations.
-/

set_option autoImplicit false

noncomputable section

namespace GWMemoir.General

variable {L : Type}

variable (L) in
/-- **The maps `p(a, v) = [α_{(a, v)}]` are continuous**, for both gluing profiles. -/
theorem continuousClasses (κ : GluingProfile) : ContinuousClasses L κ := fun _ hα F hst hs =>
  F.continuous_cls hα hst hs

variable (L) in
/-- **Memoir Theorem 2.13** for the exponential gluing profile. -/
theorem theorem_2_13 : Theorem_2_13 L .exponential := theorem_2_13_of_continuous (continuousClasses L _)

/-- **Memoir Theorem 2.13** for both gluing profiles and strongly complex deformations, with short parameters. -/
theorem theorem_2_13_of_isStronglyComplex (κ : GluingProfile) {α : MarkedSurface L} (hα : α.Admissible)
    (hst : α.IsStable) (G : GluingData α) (hG : G.𝔡.IsStronglyComplex) :
    ∃ F : LocalFamily α, F.toGluingData = G ∧ F.Short κ ∧ IsUniformizing κ F := by
  cases κ with
  | exponential => exact exists_isUniformizing (continuousClasses L _) hα hst G fun h => nomatch h
  | logarithmic => exact exists_isUniformizing_logarithmic (continuousClasses L _) hα hst G hG

end GWMemoir.General

import GWMemoir.General.DomainFamilyTheorem
import GWMemoir.General.DomainFamilyComplexLinear

/-!
# Good uniformizing families for the logarithmic gluing profile

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorem 2.13, pp. 20–24.

For the logarithmic gluing profile Definition 2.12 asks for complex linear partial Kodaira differentials.  They are
complex linear for the deformations of Proposition 2.7, for which `Dj(v)(iδ) = j(v) ∘ Dj(v)δ`.  The continuity of the map
`p(a, v) = [α_{(a, v)}]` enters as the hypothesis `ContinuousClasses`.

## Main results

* **`exists_isUniformizing_logarithmic`**: a short good uniformizing family for the logarithmic gluing profile.
-/

set_option autoImplicit false

noncomputable section

namespace GWMemoir.General

variable {L : Type}

/-- **Memoir Theorem 2.13 for the logarithmic gluing profile** and the deformations of Proposition 2.7, from the
continuity of the maps `p`. -/
theorem exists_isUniformizing_logarithmic (hc : ContinuousClasses L .logarithmic) {α : MarkedSurface L}
    (hα : α.Admissible) (hst : α.IsStable) (G : GluingData α) (hG : G.𝔡.IsStronglyComplex) :
    ∃ F : LocalFamily α, F.toGluingData = G ∧ F.Short .logarithmic ∧ IsUniformizing .logarithmic F :=
  exists_isUniformizing hc hα hst G fun _ _ F hF hs o₀ w =>
    LocalFamily.pks_frozenFamily_smul_I hs o₀ (by subst hF; exact hG) w

end GWMemoir.General

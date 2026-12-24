import GWMemoir.General.DomainFamilyCenter
import GWMemoir.General.DomainFamilyOpen

/-!
# Good uniformizing families, up to the continuity of `p`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Definition 2.12 and Theorem 2.13, pp. 20–24.

For a good deformation and a small disk structure the family `(a, v) ↦ α_{(a, v)}` over the neighbourhood `O` of
`GluingData.exists_isGood` satisfies the conditions of Definition 2.12: the map `p(a, v) = [α_{(a, v)}]` is open by the local
universal property, isomorphisms between members are canonical, and the partial Kodaira differentials are
bijective.  The continuity of `p` in the DM-topology enters as the hypothesis `ContinuousClasses`.

## Main results

* `ContinuousClasses`: the maps `p` are continuous.
* **`exists_isUniformizing`**: a short good uniformizing family for given data, for both gluing profiles; complex linearity
  is a hypothesis for the logarithmic profile.
* **`theorem_2_13_of_continuous`**: Theorem 2.13 for the exponential gluing profile.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {L : Type}

variable (L) in
/-- **The maps `p(a, v) = [α_{(a, v)}]` are continuous** in the DM-topology. -/
def ContinuousClasses (κ : GluingProfile) : Prop := ∀ (α : MarkedSurface L) (hα : α.Admissible) (F : LocalFamily α)
  (hst : ∀ o, (F.surf κ o).IsStable), F.Short κ → Continuous (F.cls κ hα hst)

/-- **A short good uniformizing family for given data.** -/
theorem exists_isUniformizing {κ : GluingProfile} (hc : ContinuousClasses L κ) {α : MarkedSurface L}
    (hα : α.Admissible) (hst : α.IsStable) (G : GluingData α)
    (hlin : κ = .logarithmic → G.𝔡.IsComplex → ∀ (F : LocalFamily α), F.toGluingData = G → ∀ (hs : F.Short κ)
      (o₀ : F.O) (w), (LocalFamily.frozenFamily hs o₀).pks (Complex.I • w) =
        Complex.I • (LocalFamily.frozenFamily hs o₀).pks w) :
    ∃ F : LocalFamily α, F.toGluingData = G ∧ F.Short κ ∧ IsUniformizing κ F := by
  obtain ⟨F, hF, h⟩ := G.exists_isGood hα hst κ
  refine ⟨F, hF, h.short, h.isUniformizing (hc α h.adm F h.stable h.short)
    (F.isOpenMap_cls h.adm h.stable h.localUniversal) fun h1 h2 o₀ w => ?_⟩
  exact hlin h1 (by rw [← hF]; exact h2) F hF h.short o₀ w

/-- **Memoir Theorem 2.13** for the exponential gluing profile, from the continuity of the maps `p`. -/
theorem theorem_2_13_of_continuous (hc : ContinuousClasses L .exponential) : Theorem_2_13 L .exponential :=
  fun _ hα hst G => by
    obtain ⟨F, h1, -, h2⟩ := exists_isUniformizing hc hα hst G fun h => nomatch h
    exact ⟨F, h1, h2⟩

end GWMemoir.General

import GWMemoir.General.GenusTorus
import GWMemoir.General.GoodFamilyClass
import GWMemoir.General.EveryStableMap

/-!
# The invariants of the good uniformizing families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1, §2.1 and §3.1.  The
arithmetic genus of a noded surface does not change under gluing (`arithGenus_gluedC`), and
the condition `TorusConstituents` on the closed surfaces without marked points always holds
(`torusConstituents`).  Therefore:

* `exists_unstable_constituent_of_glued`: if a component of `S_a` is not stable, then one of its
  constituents is not stable, for all `m`.
* `LocalFamily.arithGenus_of_surf`: the families `α_{(a, v)}` of Section 2.1 have constant arithmetic
  genus.
* **`GoodData.arithGenus_of_family`**, **`GoodData.hasInvariants_of_family`**: the good uniformizing
  family of a stable map in `Z_{g,m,A}` stays in `Z_{g,m,A}`, without the cited theorems of Chapter 2.
* **`inGoodFamily_all`**, **`hasClassUniformizers_all`**: Theorem 3.8 and Proposition 3.10 for all
  `g`, `m`, with the memoir's Theorem 2.13 as the only hypothesis on the Deligne–Mumford theory.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

section Surfaces

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {β : ℝ → ℝ}
  {k : AlmostComplexStructure E2 X.S} {hk : 𝒟.AgreesOn k}

/-- **If a component of the glued surface is not stable, then one of its constituents is not
stable.** -/
theorem exists_unstable_constituent_of_glued (hβ : IsCutoff β) (hc : LongNecks c) (ζ : 𝒟.Glued c)
    (h : (𝒟.glueC c k hk).IsUnstableComponent ζ) : ∃ p ∈ 𝒟.part c ζ, X.IsUnstableComponent p :=
  SmallDiskStructure.exists_unstable_constituent (SmallDiskStructure.torusConstituents X) hβ hc ζ h

/-- The surfaces `α_{(a, v)}` have the arithmetic genus of `α`, for every gluing profile. -/
theorem LocalFamily.arithGenus_of_surf {L : Type} {α : MarkedSurface L} (F : LocalFamily α)
    (κ : GluingProfile) (o : F.O) : (F.surf κ o).X.arithGenus = α.X.arithGenus :=
  SmallDiskStructure.arithGenus_gluedC F.𝒟 (F.c κ o) _ (F.agreesOn o)

end Surfaces

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom) (q : D.params o hβ)

/-- **The arithmetic genus of the members of the good uniformizing family** of `α` is that of `α`. -/
theorem arithGenus_of_family : (fam hT q).dom.arithGenus = α.dom.arithGenus :=
  SmallDiskStructure.arithGenus_gluedC D.𝒟 (gl q).toPlumbing (str q) (agreesOn_str q)

/-- **The good uniformizing family of `α ∈ Z_{g,m,A}` stays in `Z_{g,m,A}`.** -/
theorem hasInvariants_of_family {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)} :
    HasInvariants D.centre.pos (D.centre.lt 0) g A (fam hT q) ↔
      HasInvariants D.centre.pos (D.centre.lt 0) g A α := by
  rw [HasInvariants, HasInvariants, arithGenus_of_family hT q, homologyClass_fam]

/-- A stable map which is isomorphic to a member of the family has the invariants of the centre. -/
theorem hasInvariants_of_iso_family {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)}
    {γ : StableMap om m 3 (δ 0)} (f : StableMap.Iso γ (fam hT q)) :
    HasInvariants D.centre.pos (D.centre.lt 0) g A γ ↔
      HasInvariants D.centre.pos (D.centre.lt 0) g A α :=
  (hasInvariants_iso f).trans (hasInvariants_of_family hT q)

end GoodData

/-- **Every stable map of class `(3, δ₀)` belongs to a good uniformizing family** (Theorem 3.8 and
Proposition 3.10), for all `m` and all arithmetic genera. -/
theorem inGoodFamily_all [CompactSpace Q] [T2Space Q] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (γ : StableMap om m 3 (δ 0)) : InGoodFamily γ :=
  inGoodFamily h213 h0 hmono hlt γ (SmallDiskStructure.torusConstituents _)

/-- **Proposition 3.10**: every class of stable maps has a uniformizer, among the good uniformizing
families, for all `m`. -/
theorem hasClassUniformizers_all [CompactSpace Q] [T2Space Q]
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) : (goodUniformizers om m δ).HasClassUniformizers :=
  hasClassUniformizers_goodUniformizers h213 h0 hmono hlt fun _ =>
    SmallDiskStructure.torusConstituents _

end GWMemoir.General

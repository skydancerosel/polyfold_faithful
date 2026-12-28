import SFT.Invariance.CompactnessTheoremCorollaries
import SFT.Invariance.GluedFloorsAll
import SFT.Orientation.OwnInputs

/-!
# The Hamiltonian of a closed stable Hamiltonian manifold, `H H = 0`, and the homology

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 to 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11 to 18; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Theorem 10.1.

Let `Q` be a closed manifold of dimension `2n - 1`, `2 ≤ n`, with a stable Hamiltonian structure whose periodic orbits are non-degenerate, and let `J` be a compatible complex structure on `ker λ`. The theorems of this file have no other hypotheses than these and the data which they name; for the homology `Q` is not empty.

* **`isGluedFloors_limDeco`**: the orientations of `∂̄_J̃` at two buildings with one floor and at the building which is joined from them satisfy the gluing relation, also for floors with nodes.
* **`ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self_eq_zero`**: `H H = 0` for every consistent perturbation.
* **`exists_hamiltonian_mul_self_eq_zero`**: for each weight sequence the data exist, and so there is a Hamiltonian with `H H = 0`.
* **`exists_homologyEquiv_perturbation`**: the homology rings of two perturbations which come from the induction (`PerturbationData`) are isomorphic. The powers of `ħ` are inverted in these rings; see below.

**The meaning of the signs.** `H` is the sum over the classes of the rigid curves `α`, that is of the connected solutions without marked points with `ind D = 1` (the translations are not divided out), of
`(1/#Aut α) σ(α) (-1)^{b(N)} q^N p^P ħ^{g-1} T^A`; curves with an end at a bad orbit are left out. Here `A` is the real number `∫ u*ω` of the curve, `g` is the arithmetic genus, and the curves may have nodes. The number `σ(α)` is the sum of `w s(L)` over the branches of the perturbation through `α`, where `w` is the weight of the branch and `L` its linearization, an isomorphism. The sign `s(L)` is `1` if the orientation
`o(x, d)` of `∂̄_J̃` at `x` is the canonical one of the isomorphism `L`, and `-1` if it is the opposite one (`isoSign`). The orientations `o(x, d)` are chosen before the perturbation, at all smooth objects `x` and for all decorations `d` of the building over `x`: at a curve without nodes `o(x, d)` comes from the orientations at its ends which are part of the frames `𝔉`, in the order of `d`, and it is continued along
paths to the other objects (`limDeco`; `repOr hn hR 𝔉` is this choice for `R`). The equation `S.sgn = signOf (repOr hn hR 𝔉)` says that the signs in `H` are these. So `H` is not a count with arbitrary signs for which `H H = 0` holds: `CountSigns.eq_of_sgn_eq` shows that `S`, and so `H`, is determined by this equation, and
`CountSigns.rigidCount_eq_branchSum` is the formula for `σ(α)`.

**What is not stated here.**
* Marked points and the variables `t` which belong to them do not occur: the curves in `H` have no marked points.
* `J`, the weight sequence `δ`, the representative `R` of `∂̄_J̃` and the frames `𝔉` are the same for the two perturbations in `exists_homologyEquiv_perturbation`. Their change is not treated.
* `exists_homologyEquiv_perturbation` asserts that an isomorphism exists, linear over the powers of `ħ` and of `T`. It does not name one, and says nothing on uniqueness, on compositions, or on gradings.
* There are no statements on symplectic cobordisms and the maps which they induce.

**Differences from Eliashberg–Givental–Hofer.**
* They take the homology of `[H, ·]` on an algebra with the powers `ħ^g`, `g ≥ 0`. Here `ħ` is invertible, in the algebra of `H` and in the completion in which the homology is taken. So `exists_homologyEquiv_perturbation` says nothing on elements which a power of `ħ` annihilates in their homology. The homology on the algebra with the powers `ħ^g`, `g ≥ 0`, and its invariance are in `HbarInvarianceTheorem` (`exists_hbarHomologyEquiv_perturbation`).
* Their algebra consists of all series `∑ f_{Γ,g}(q, z) p^Γ ħ^g` with polynomials in `q` and Laurent polynomials in `z` as coefficients, without a bound which is common to all terms. The homology here is taken in the completion `Weyl.WHat V K`, in which each series has one constant `c` with `T(N) ≤ T(P) + K A + c` for all its terms. Neither algebra contains the other. The version with the common bound holds for all stable Hamiltonian structures; the invariance on the algebra of the source, under a condition on `(λ, ω, J)`, is in `PaperInvarianceTheorem`.
* Their coefficients contain the group algebra of `H₂(Q)`, and a curve is recorded by its class. Here the variable `T` records only the number `A = ∫ u*ω`.
* The coefficients are rational.
* The factor `(-1)^{b(N)}` does not occur in their formula. It belongs to our choice of the order of the ends: with this choice of orientations it is the factor for which the gluing relation gives `H H = 0`. The substitution `q_γ ↦ (-1)^{|γ|} q_γ` removes it.
* `exists_homologyEquiv_perturbation` is stated for the perturbations of `PerturbationData`, and `H H = 0` for every `ConsistentPerturbation`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q]

section

variable {δ : WeightSequence J} {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **The gluing relation holds**, for all pairs of buildings with one floor, connected or not, with nodes or without, and all partial matchings of the upper ends of the lower one with the lower ends of the upper one. The orientations are `repOr hn hR 𝔉`, and the decorations and the sign `faceSign` are those of `IsGluedFloors`. -/
theorem isGluedFloors_limDeco (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) : IsGluedFloors 𝔉.orbPar (fun _ => True) (repOr hn hR 𝔉) :=
  fun {_ _} => isGluedFloors_limDeco_of_smooth hR (isTame_rep R) (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint
    (HasOwnInputs.isGluedFloors hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint
      (hasOwnInputs hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint))

/-- **The signs determine the structure `CountSigns`**: its other fields are properties. So the Hamiltonian is determined by `S.sgn`. -/
theorem CountSigns.eq_of_sgn_eq {par : orbits H → ZMod 2} {bp : orbits H → Q} {S S' : CountSigns R 𝒰 Λ par bp} (h : S.sgn = S'.sgn) : S = S' := by
  obtain ⟨⟨s, _, _, _, _⟩, _, _⟩ := S
  obtain ⟨⟨s', _, _, _, _⟩, _, _⟩ := S'
  obtain rfl : s = s' := h
  rfl

/-- **The signed weight of a rigid curve**, for the signs of the orientations `repOr hn hR 𝔉`. Let `x` be an object over the building which is identified with the rigid curve `α` by `f`. Then `σ(α, d)` is the sum over the linearizations `L` of the branches through `∂̄_J̃(x)` of their weights, each with the sign of `L` for the orientation at `x` which belongs to the image of `d`. -/
theorem CountSigns.rigidCount_eq_branchSum (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hN : H.IsNondegenerate) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
    {S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint} (hS : S.sgn = signOf (repOr hn hR 𝔉)) {α : Building H 3 (δ.δ 0).δ} (hα : IsRigid R 𝒰 Λ α) (d : Deco 𝔉.basePoint α)
    {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) :
    (S.rigidCount h hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).σ α d = ConsistentPerturbation.branchSum R Λ (signOf (repOr hn hR 𝔉) x T (d.map f)) := by
  rw [← hS]
  exact (S.rigidCount_apply h hn hR _ _ hN _ hα d).trans (S.count_eq (h.isCountable hR (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).1 (Or.inl hα) (Deco.Along.map f d))

/-- **`H H = 0`** in the completed Weyl algebra, for every consistent perturbation `(𝒰, Λ)` of `∂̄_J̃` and all frames `𝔉`.

There is a structure `S` of signs with `S.sgn = signOf (repOr hn hR 𝔉)`: the sign of a branch at a rigid curve is the comparison of the orientation of `∂̄_J̃` which is fixed by `𝔉` with the canonical orientation of its linearization, an isomorphism. The equation determines `S` and the Hamiltonian (`CountSigns.eq_of_sgn_eq`). The decorations `dec` are used to write the ends of the curves in some order; `H` does not depend on them (`Building.RigidCount.hamiltonian_indep`). -/
theorem ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self_eq_zero (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hN : H.IsNondegenerate) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
    (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) :
    ∃ S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint, S.sgn = signOf (repOr hn hR 𝔉) ∧ S.hamiltonian h hn hR (moduliCompact hn δ) hN dec * S.hamiltonian h hn hR (moduliCompact hn δ) hN dec = 0 :=
  h.exists_countSigns_hamiltonian_mul_self_of_gluedFloors hn hR hN 𝔉 dec (isGluedFloors_limDeco hn hR 𝔉)

end

/-- **There is a Hamiltonian with `H H = 0`**, for each weight sequence `δ`, if `Q` is closed, `2 ≤ n`, and the periodic orbits are non-degenerate. The theorem gives all data: a representative `R` of `∂̄_J̃`, a consistent perturbation `(𝒰, Λ)`, frames `𝔉` and decorations. The signs are those of the orientations of `∂̄_J̃` which are fixed by `𝔉`, as in `ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self_eq_zero`.

`H` may depend on the data. It may also be `0`: nothing is said on the existence of rigid curves. -/
theorem exists_hamiltonian_mul_self_eq_zero (hn : 2 ≤ n) (hN : H.IsNondegenerate) (δ : WeightSequence J) :
    ∃ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (h : ConsistentPerturbation R 𝒰 Λ) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
      (S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint), S.sgn = signOf (repOr hn hR 𝔉) ∧ S.hamiltonian h hn hR (moduliCompact hn δ) hN dec * S.hamiltonian h hn hR (moduliCompact hn δ) hN dec = 0 := by
  obtain ⟨R, hR, 𝒟, 𝔉, h𝒟, ⟨dec⟩⟩ := exists_homologyData hn δ
  obtain ⟨S, hS⟩ := (h𝒟.consistent hn hR).exists_countSigns_hamiltonian_mul_self_eq_zero hn hR hN 𝔉 dec
  exact ⟨R, hR, _, _, h𝒟.consistent hn hR, 𝔉, dec, S, hS⟩

/-- **The homology does not depend on the perturbation.** Let `𝒟₀`, `𝒟₁` be two results of the construction of the perturbations for the same `J`, weight sequence `δ` and representative `R` of `∂̄_J̃`, and let the frames `𝔉` be the same. Both Hamiltonians `H₀`, `H₁` have the signs of the orientations `repOr hn hR 𝔉`. They lie in the second completion of the Weyl algebra, with a constant `K` which depends only on `J`, and there
the homology rings of the differentials `[H₀, ·]`, `[H₁, ·]` are isomorphic, by an isomorphism which is linear over the powers of `ħ` and of `T` (`IsoOverHT`).

The theorem asserts that an isomorphism exists. It does not name one. The perturbations are those with the data `PerturbationData` of the induction over the classes; they exist by `exists_homologyData`. -/
theorem exists_homologyEquiv_perturbation [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α),
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (k₀ : S₀.hamiltonian (h₀.consistent hn hR) hn hR (moduliCompact hn δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K) (k₁ : S₁.hamiltonian (h₁.consistent hn hR) hn hR (moduliCompact hn δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
          ((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₀ b₀).IsoOverHT
            ((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₁ b₁) := by
  obtain ⟨K, hK⟩ := exists_homologyEquiv_of_gluedFloors J hn hN
  exact ⟨K, fun δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec => hK δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec (isGluedFloors_limDeco hn hR 𝔉)⟩

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["isGluedFloors_limDeco", "rigidCount_eq_branchSum", "exists_countSigns_hamiltonian_mul_self_eq_zero", "exists_hamiltonian_mul_self_eq_zero", "exists_homologyEquiv_perturbation"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n

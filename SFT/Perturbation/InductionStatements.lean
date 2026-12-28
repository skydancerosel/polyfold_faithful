import SFT.Perturbation.InductionTheorem
import SFT.Perturbation.StdStraightening

/-!
# The statements which the induction step uses

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, 5.4, 5.5, D1.4–D1.12, D3, E3, F1.3.

The induction step (`InductionStepProof.lean`) constructs the data of a class `a` from the data `𝒟` of the classes before `a`. Its inputs are separated here into statements about one product `p` of solutions, or about the set `𝒫̂_a` of these products:

* `EarlierGood R ρ 𝒟 a`: the data of the classes before `a` satisfy the conditions `IsGood`;
* **`CollarExists`**: near `p` there is a multisection of the class `ebClass` given by the collar formula, with *one* section structure near `p` which does not see the large depths, neither at the free punctures nor in the necks at the interfaces of `p`;
* **`CollarUnique`**: two functors given by the collar formula near `p` agree near `p`;
* **`CollarPropagates`**: a functor given by the collar formula near `p` is given by the collar formula near all products of solutions `q` near `p`;
* **`CollarSolutions`**: near `p` the solutions of a functor given by the collar formula are the products of solutions;
* **`ProductsCompact`**: `𝒫̂_a` is compact;
* **`ProductsReducedOnto`**: general position at the products of solutions with `t = 1`;
* **`CoherentDiscsExist`**: fields of discs near a compact set, coherent near the products of solutions;
* **`ProductFormulaNear`**: the product formula near `p`.

The families of end-blind multisections off the boundary, which the extension theorem needs too, are proved in `EndBlindFamilies.lean`.

*Hypotheses.* All statements assume `ModuliCompact δ`, which is proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean` (`moduliCompact`): then the heights of the classes are finite, and the classes of the pieces of a product of solutions `p ∈ 𝒫̂_a` come before `a`, so that `EarlierGood` gives their conditions (`EarlierGood.isGood_piece`, `InductionStepBasics.lean`); without a finite height `EarlierGood` says nothing about them. The straightening is `stdRho`; the proofs use that `ρ_L(w) = w` for `s ≤ L + 1`, that `ρ_L(w)` depends on `w` for `s ≤ L + 3` only, `ρ_L ∘ ρ_{L'} = ρ_L`, the shifts and the rotations, and that `ρ_L(w)` is near `w` for large `L`; for an arbitrary family of maps `ρ` the buildings `β_b` need not be near the pieces. `ProductsReducedOnto` is the only statement about the section `R.F`; it assumes that `R` represents `∂̄_J̃` and `2 ≤ n`.

These are definitions, used as names for the parts of a proof; they are not assumptions of the final theorem. *The order of choice* in `CollarExists` is the one of `IsCollarAt`: charts at the pieces of `p` and neighbourhoods of their centres, then a large `L`, then the neighbourhood of `p`. The functor does not depend on these choices.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The data of the classes before `a` -/

variable {K : Type} [DataKeys δ K]

/-- The classes without holomorphic buildings have the empty data, and the data of the other classes before `a` satisfy the conditions. -/
def EarlierGood (R : CRRep δ) (ρ : EndStraightening H) (𝒟 : K → ClassData δ) (a : K) : Prop :=
  (∀ b, DataKeys.IsEmpty (δ := δ) b → 𝒟 b = ClassData.empty) ∧ ∀ b, ¬ DataKeys.IsEmpty (δ := δ) b → DataKeys.Lt δ b a → IsGood R ρ 𝒟 b

/-- `Λ` is given near `p` by the collar formula with the data of the pieces of `p`. Isomorphic pieces have the same class, so their data are equal. -/
abbrev IsCollar (ρ : EndStraightening H) (𝒟 : K → ClassData δ) (a : K) (p : Building H 3 (δ.δ 0).δ) (Λ : FormSpace δ → ℚ≥0) : Prop :=
  letI := DataKeys.part a p; IsCollarAt ρ p (fun b => (𝒟 (DataKeys.key a p b)).d) (fun b => (𝒟 (DataKeys.key a p b)).Λ) Λ

/-- `d` is coherent near `p` with the fields of discs of the pieces of `p`. -/
abbrev IsCoherent (ρ : EndStraightening H) (𝒟 : K → ClassData δ) (a : K) (p : Building H 3 (δ.δ 0).δ) (d : DiscFam δ) : Prop :=
  letI := DataKeys.part a p; IsCoherentAt ρ p (fun b => (𝒟 (DataKeys.key a p b)).d) d

/-- **`Λ` has near `z` one section structure which does not see the large depths**: there are an object `x` over `z`, a trivialization near `x` with `x` as the centre of the chart, discs at the punctures of the centre, a depth `L`, and a neighbourhood `O` of `x` with a section structure whose sections vanish at depth `> L - 1` and on the trivial cylinders of the centre, and
depend on the point to depth `L` only, at the free punctures and in the necks at the interfaces. -/
def HasNeckRep (R : CRRep δ) (Λ : FormSpace δ → ℚ≥0) (z : BldSpace δ) : Prop :=
  ∃ (x : R.S.A.Obj) (T : ChartTriv R x) (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ) (L : ℝ) (O : Set R.S.A.Obj), R.g x = z ∧ T.ψ x = T.i.X.centerPt ∧ (∀ z ∈ T.i.X.B.punct, T.i.X.Srf.IsHolChart (d z) z) ∧ IsOpen O ∧ x ∈ O ∧ O ⊆ T.V ∧
    ∃ (k : ℕ) (s : Fin k → R.S.A.Obj → R.S.A.W) (σ : Fin k → ℚ≥0), IsLocalRepOn R.S.A (pullΛ R Λ) O s σ ∧ ∀ j, IsNeckBlind T d L O (s j)

/-! ## 2. The collar formula near one product of solutions -/

/-- **The collar formula gives a multisection** (D1.4). Near every product of solutions `p` there is a functor `Λ` given by the collar formula which is an end-blind sc⁺-multisection over a neighbourhood of `p`, and which has near `p` one section structure that does not see the large depths, in the necks at the interfaces of `p` as well. *Used for*: the multisection near `𝒫_a`, and (EB) at the points of `𝒫_a`.

*What the proof uses.* The existence of the decompositions with the maps `(α, e) ↦ (β_b, e|_b)` near `p` in the charts (B3, κ4), so that the branches `θ_L · s^b_i ∘ κ_b` of the products are sc⁺-sections; `multi` for the pieces; `stdRho_of_le`, `stdRho_congr`, and that `ρ_L(w)` is near `w`. `blind` for the pieces is used already for the existence of `Λ`: `IsCollar` asks for the formula for all isomorphisms `Φ` of `p` with the centre of the chart; for `Φ` and `Φ ∘ g`, where `g` is an automorphism of `p` which permutes pieces, the depths of the two decompositions of the same building differ by a bounded amount, and the two values agree because the `Λ_b` are end-blind. -/
def CollarExists (K : Type) [DataKeys δ K] (R : CRRep δ) : Prop :=
  ModuliCompact δ → ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∃ (V : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), IsOpen V ∧ buildingClass δ p ∈ V ∧ (ebClass R).IsOver (R.over V) (pullΛ R Λ) ∧ IsCollar stdRho 𝒟 a p Λ ∧ HasNeckRep R Λ (buildingClass δ p)

/-- **The collar formula determines the functor near `p`** (D1.C3, uniqueness of the decomposition). *Used for*: the gluing of the functors near `𝒫_a`.

*What the proof uses.* The existence of a decomposition of each building near `p`, and the uniqueness (U) of exact decompositions near the identity (D1.C3, `UniqueNearId`), in one chart at `p` and charts at the pieces. No permutation of the pieces and no automorphism of `p` occurs, since the decompositions are near the identity (`collarUnique_of_uniqueNearId`). -/
def CollarUnique (K : Type) [DataKeys δ K] (R : CRRep δ) : Prop :=
  ModuliCompact δ → ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∀ Λ Λ' : FormSpace δ → ℚ≥0, IsCollar stdRho 𝒟 a p Λ → IsCollar stdRho 𝒟 a p Λ' → ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧ ∀ w, formBase w ∈ V → Λ w = Λ' w

/-- **Comparison** (D1.7): a functor given by the collar formula near `p` is given by the collar formula of `q` near `q`, for all products of solutions `q` near `p`. *Used for*: the gluing of the functors near `𝒫_a`.

*What the proof uses.* The pieces `q_c` tend to the parts `p|_c` of `p` (`compact` for the pieces, uniqueness of visible limits); `collar` and `coherent` for the class of `q_c` at `p|_c`; the existence of decompositions near `q`; the composition of nested decompositions, with `stdRho_stdRho`; `blind`, since forms below the depth `L` have the value `0` on both sides; and the uniqueness (U) of exact decompositions near the identity (D1.C3, `UniqueNearId`). -/
def CollarPropagates (K : Type) [DataKeys δ K] (R : CRRep δ) : Prop :=
  ModuliCompact δ → ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∀ Λ : FormSpace δ → ℚ≥0, IsCollar stdRho 𝒟 a p Λ → ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧
      ∀ (q : Building H 3 (δ.δ 0).δ) (s : ℝ), (buildingClass δ q, s) ∈ prodSols 𝒟 a → buildingClass δ q ∈ V → IsCollar stdRho 𝒟 a q Λ

/-- **The solutions near `p`** (D1.8): for a functor given by the collar formula near `p`, the solutions near `p`, with at least two floors if `a` is connected, are the products of solutions, with the same `t`. *Used for*: (I3).

*What the proof uses.* The existence of the decompositions near `p`; for "→" exponential decay on long necks (D2.3, D2.4), so that `(β_b, e|_b)` with `Λ_b(β_b, e|_b) > 0` gives a solution near the piece, which lies in the open set `U_b`; for "←" `ProductFormulaNear`, or its proof, with the forms `e_c` of the pieces and `0` on the trivial cylinders. -/
def CollarSolutions (K : Type) [DataKeys δ K] (R : CRRep δ) : Prop :=
  ModuliCompact δ → ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∀ Λ : FormSpace δ → ℚ≥0, IsCollar stdRho 𝒟 a p Λ → ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧
      ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V → (DataKeys.free (δ := δ) a → 1 ≤ α.data.top) → ∀ s ∈ Icc (0 : ℝ) 1, (∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e) ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 a

/-- **The product formula near `p`** (D1.11, D1.12): if `Λ` is given by the collar formula near `p`, then for `α` near `p`, with at least two floors if `a` is connected, whose pieces lie in the sets `U_c` of their classes, `Λ(α, e) = ∏_c Λ_c(α_c, e|_c)` if `e = 0` on the trivial cylinders, and `Λ(α, e) = 0` otherwise. *Used for*: (I5).

*What the proof uses.* The visible limits (`visibleLimitsNear`; D1.10) and `blind`: a piece `α_c` in `U_c` is near `p|_c` up to large depths only, not in the norm of `Q`-valued maps on the ends; then `collar` for the class of `α_c`, the composition of nested decompositions as for `CollarPropagates`, and the uniqueness (U) of exact decompositions near the identity (D1.C3, `UniqueNearId`). -/
def ProductFormulaNear (K : Type) [DataKeys δ K] (R : CRRep δ) : Prop :=
  ModuliCompact δ → ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∀ Λ : FormSpace δ → ℚ≥0, IsCollar stdRho 𝒟 a p Λ → ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧
      ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V → (DataKeys.free (δ := δ) a → 1 ≤ α.data.top) → letI := DataKeys.part a α; (∀ c : α.floorPieces, buildingClass δ (α.piece c) ∈ (𝒟 (DataKeys.key a α c)).U) →
        ∀ e : α.Forms, IsProductAt (Λ (formClass α e)) (fun c => (𝒟 (DataKeys.key a α c)).Λ) e

/-- **Products of solutions are in general position** (E3, with E1 on the trivial cylinders): for a functor given by the collar formula near `p`, `(p, 1) ∈ 𝒫̂_a`, and in the class `ebClass` over a neighbourhood of `p`, all operators of `T(∂̄_J̃, Λ)(x)` are onto on the reduced tangent space, `x` an object over `p`. *Used for*: the hypothesis on the boundary in the extension theorem, and (I1) for the classes which are not connected.

*What the proof uses.* On the reduced tangent space the gluing parameters of the interfaces are `0`, and the angles and the shifts of the floors are free, so that the linearization is block-diagonal: `generalPos` for the pieces, and E1 for the trivial cylinders, where the operator is onto without a perturbation; `multi`, and `R.F` as `∂̄_J̃`. -/
def ProductsReducedOnto (K : Type) [DataKeys δ K] (R : CRRep δ) : Prop :=
  ModuliCompact δ → 2 ≤ n → ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions → ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → ∀ p : Building H 3 (δ.δ 0).δ, (buildingClass δ p, (1 : ℝ)) ∈ prodSols 𝒟 a →
    ∀ (Λ : FormSpace δ → ℚ≥0) (V : Set (BldSpace δ)), IsOpen V → buildingClass δ p ∈ V → (ebClass R).IsOver (R.over V) (pullΛ R Λ) → IsCollar stdRho 𝒟 a p Λ →
      ∀ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ p → IsReducedOntoAtPt R.F (pullΛ R Λ) x

/-! ## 3. The set of all products of solutions -/

/-- **The set `𝒫̂_a` is compact** (F1.3, from D3). *Used for*: the gluing near `𝒫_a`, the extension theorem, and (I2) for the classes which are not connected.

*What the proof uses.* Finitely many patterns of pieces (`ModuliCompact`); `compact` for the pieces; the interleaving of the limits (D3); limits of pieces which break are products of solutions by `sols_conn`. Decompositions are not used. -/
def ProductsCompact (K : Type) [DataKeys δ K] (R : CRRep δ) : Prop :=
  ModuliCompact δ → ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → IsCompact (prodSols 𝒟 a)

/-- **Coherent fields of discs** (D1.C5): for a connected class `a` and a compact set `K` of buildings of the class there is a field of discs near `K` which is coherent near every product of solutions in `K`. *Used for*: (I6).

The set `K` contains the products of solutions, and its buildings with at least two floors are products of solutions, as for the set of all solutions of the class (I3): the cut-off functions for the extension are constant near the buildings with interfaces, so the field has to be given near all of these.

*What the proof uses.* The existence of the decompositions near `p`, with coordinates on the glued surface, which are `d_b` at the ends of the pieces and tend to the coordinate of the cylinder at its free punctures; `disc` and `coherent` for the pieces; (U); and the extension of fields of discs from a neighbourhood of the compact set of the products (`DiscFieldFactor.lean`). -/
def CoherentDiscsExist (K : Type) [DataKeys δ K] (R : CRRep δ) : Prop :=
  ModuliCompact δ → ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → DataKeys.free (δ := δ) a → ∀ K₀ : Set (BldSpace δ), IsCompact K₀ → K₀ ⊆ DataKeys.memSet a → Prod.fst '' prodSols 𝒟 a ⊆ K₀ →
    (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ K₀ → 1 ≤ α.data.top → ∃ t : ℝ, (buildingClass δ α, t) ∈ prodSols 𝒟 a) →
    ∃ (V : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField V d ∧ (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ K₀ → α ∈ V) ∧
      ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCoherent stdRho 𝒟 a p d

end SFT

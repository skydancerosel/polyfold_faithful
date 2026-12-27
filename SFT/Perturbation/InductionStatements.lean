import SFT.Perturbation.InductionTheorem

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
* **`ProductFormulaNear`**: the product formula near `p`;
* **`EndBlindFamilies`**: the class `ebClass` has families off the boundary.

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

/-- The classes without holomorphic buildings have the empty data, and the data of the other classes before `a` satisfy the conditions. -/
def EarlierGood (R : CRRep δ) (ρ : EndStraightening H) (𝒟 : BClass H → ClassData δ) (a : BClass H) : Prop :=
  (∀ b ∈ emptyClasses δ, 𝒟 b = ClassData.empty) ∧ ∀ b ∉ emptyClasses δ, BClass.Lt δ b a → IsGood R ρ 𝒟 b

/-- `Λ` is given near `p` by the collar formula with the data of the pieces of `p`. Isomorphic pieces have the same class, so their data are equal. -/
abbrev IsCollar (ρ : EndStraightening H) (𝒟 : BClass H → ClassData δ) (p : Building H 3 (δ.δ 0).δ) (Λ : FormSpace δ → ℚ≥0) : Prop :=
  IsCollarAt ρ p (fun b => (𝒟 (p.piece b).cls).d) (fun b => (𝒟 (p.piece b).cls).Λ) Λ

/-- `d` is coherent near `p` with the fields of discs of the pieces of `p`. -/
abbrev IsCoherent (ρ : EndStraightening H) (𝒟 : BClass H → ClassData δ) (p : Building H 3 (δ.δ 0).δ) (d : DiscFam δ) : Prop :=
  IsCoherentAt ρ p (fun b => (𝒟 (p.piece b).cls).d) d

/-- **`Λ` has near `z` one section structure which does not see the large depths**: there are an object `x` over `z`, a trivialization near `x`, discs at the punctures of the centre, a depth `L`, and a neighbourhood `O` of `x` with a section structure whose sections vanish at depth `> L - 1` and
depend on the point to depth `L` only, at the free punctures and in the necks at the interfaces. -/
def HasNeckRep (R : CRRep δ) (Λ : FormSpace δ → ℚ≥0) (z : BldSpace δ) : Prop :=
  ∃ (x : R.S.A.Obj) (T : ChartTriv R x) (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ) (L : ℝ) (O : Set R.S.A.Obj), R.g x = z ∧ (∀ z ∈ T.i.X.B.punct, T.i.X.Srf.IsHolChart (d z) z) ∧ IsOpen O ∧ x ∈ O ∧ O ⊆ T.V ∧
    ∃ (k : ℕ) (s : Fin k → R.S.A.Obj → R.S.A.W) (σ : Fin k → ℚ≥0), IsLocalRepOn R.S.A (pullΛ R Λ) O s σ ∧ ∀ j, IsNeckBlind T d L O (s j)

/-! ## 2. The collar formula near one product of solutions -/

/-- **The collar formula gives a multisection** (D1.4). Near every product of solutions `p` there is a functor `Λ` given by the collar formula which is an end-blind sc⁺-multisection over a neighbourhood of `p`, and which has near `p` one section structure that does not see the large depths, in the necks at the interfaces of `p` as well. *Used for*: the multisection near `𝒫_a`, and (EB) at the points of `𝒫_a`. -/
def CollarExists (R : CRRep δ) (ρ : EndStraightening H) : Prop :=
  ∀ (𝒟 : BClass H → ClassData δ) (a : BClass H), EarlierGood R ρ 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∃ (V : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), IsOpen V ∧ buildingClass δ p ∈ V ∧ (ebClass R).IsOver (R.over V) (pullΛ R Λ) ∧ IsCollar ρ 𝒟 p Λ ∧ HasNeckRep R Λ (buildingClass δ p)

/-- **The collar formula determines the functor near `p`** (D1.C3, uniqueness of the decomposition). *Used for*: the gluing of the functors near `𝒫_a`. -/
def CollarUnique (R : CRRep δ) (ρ : EndStraightening H) : Prop :=
  ∀ (𝒟 : BClass H → ClassData δ) (a : BClass H), EarlierGood R ρ 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∀ Λ Λ' : FormSpace δ → ℚ≥0, IsCollar ρ 𝒟 p Λ → IsCollar ρ 𝒟 p Λ' → ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧ ∀ w, formBase w ∈ V → Λ w = Λ' w

/-- **Comparison** (D1.7): a functor given by the collar formula near `p` is given by the collar formula of `q` near `q`, for all products of solutions `q` near `p`. *Used for*: the gluing of the functors near `𝒫_a`. -/
def CollarPropagates (R : CRRep δ) (ρ : EndStraightening H) : Prop :=
  ∀ (𝒟 : BClass H → ClassData δ) (a : BClass H), EarlierGood R ρ 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∀ Λ : FormSpace δ → ℚ≥0, IsCollar ρ 𝒟 p Λ → ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧
      ∀ (q : Building H 3 (δ.δ 0).δ) (s : ℝ), (buildingClass δ q, s) ∈ prodSols 𝒟 a → buildingClass δ q ∈ V → IsCollar ρ 𝒟 q Λ

/-- **The solutions near `p`** (D1.8): for a functor given by the collar formula near `p`, the solutions near `p`, with at least two floors if `a` is connected, are the products of solutions, with the same `t`. *Used for*: (I3). -/
def CollarSolutions (R : CRRep δ) (ρ : EndStraightening H) : Prop :=
  ∀ (𝒟 : BClass H → ClassData δ) (a : BClass H), EarlierGood R ρ 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∀ Λ : FormSpace δ → ℚ≥0, IsCollar ρ 𝒟 p Λ → ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧
      ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V → (a.IsConn → 1 ≤ α.data.top) → ∀ s ∈ Icc (0 : ℝ) 1, (∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e) ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 a

/-- **The product formula near `p`** (D1.11, D1.12): if `Λ` is given by the collar formula near `p`, then for `α` near `p`, with at least two floors if `a` is connected, whose pieces lie in the sets `U_c` of their classes, `Λ(α, e) = ∏_c Λ_c(α_c, e|_c)` if `e = 0` on the trivial cylinders, and `Λ(α, e) = 0` otherwise. *Used for*: (I5). -/
def ProductFormulaNear (R : CRRep δ) (ρ : EndStraightening H) : Prop :=
  ∀ (𝒟 : BClass H → ClassData δ) (a : BClass H), EarlierGood R ρ 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∀ Λ : FormSpace δ → ℚ≥0, IsCollar ρ 𝒟 p Λ → ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧
      ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V → (a.IsConn → 1 ≤ α.data.top) → (∀ c, buildingClass δ (α.piece c) ∈ (𝒟 (α.piece c).cls).U) →
        ∀ e : α.Forms, IsProductAt (Λ (formClass α e)) (fun c => (𝒟 (α.piece c).cls).Λ) e

/-- **Products of solutions are in general position** (E3, with E1 on the trivial cylinders): for a functor given by the collar formula near `p`, `(p, 1) ∈ 𝒫̂_a`, and in the class `ebClass` over a neighbourhood of `p`, all operators of `T(∂̄_J̃, Λ)(x)` are onto on the reduced tangent space, `x` an object over `p`. *Used for*: the hypothesis on the boundary in the extension theorem, and (I1) for the classes which are not connected. -/
def ProductsReducedOnto (R : CRRep δ) (ρ : EndStraightening H) : Prop :=
  ∀ (𝒟 : BClass H → ClassData δ) (a : BClass H), EarlierGood R ρ 𝒟 a → ∀ p : Building H 3 (δ.δ 0).δ, (buildingClass δ p, (1 : ℝ)) ∈ prodSols 𝒟 a →
    ∀ (Λ : FormSpace δ → ℚ≥0) (V : Set (BldSpace δ)), IsOpen V → buildingClass δ p ∈ V → (ebClass R).IsOver (R.over V) (pullΛ R Λ) → IsCollar ρ 𝒟 p Λ →
      ∀ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ p → IsReducedOntoAtPt R.F (pullΛ R Λ) x

/-! ## 3. The set of all products of solutions -/

/-- **The set `𝒫̂_a` is compact** (F1.3, from D3). *Used for*: the gluing near `𝒫_a`, the extension theorem, and (I2) for the classes which are not connected. -/
def ProductsCompact (R : CRRep δ) (ρ : EndStraightening H) : Prop :=
  ∀ (𝒟 : BClass H → ClassData δ) (a : BClass H), EarlierGood R ρ 𝒟 a → IsCompact (prodSols 𝒟 a)

/-- **Coherent fields of discs** (D1.C5): for a connected class `a` and a compact set `K` of buildings of the class there is a field of discs near `K` which is coherent near every product of solutions in `K`. *Used for*: (I6). -/
def CoherentDiscsExist (R : CRRep δ) (ρ : EndStraightening H) : Prop :=
  ∀ (𝒟 : BClass H → ClassData δ) (a : BClass H), EarlierGood R ρ 𝒟 a → a.IsConn → ∀ K : Set (BldSpace δ), IsCompact K → K ⊆ classSet δ a → Prod.fst '' prodSols 𝒟 a ⊆ K →
    ∃ (V : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField V d ∧ (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ K → α ∈ V) ∧
      ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCoherent ρ 𝒟 p d

/-! ## 4. Families of end-blind multisections -/

/-- **The class `ebClass` has families off the boundary** (C2): variations of an end-blind multisection near a solution with one floor, by end-blind sections, which are onto. *Used for*: the extension theorem. -/
def EndBlindFamilies (R : CRRep δ) : Prop := (ebClass R).HasFamilies R.F R.S.A.X.PObj.boundary

end SFT

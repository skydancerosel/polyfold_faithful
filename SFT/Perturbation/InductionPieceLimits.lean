import SFT.Perturbation.InductionStatements
import SFT.Perturbation.InductionCylOrbit
import SFT.Building.DropCylinderDrop
import SFT.Building.PartTransitionNat

/-!
# The pieces of buildings near a product of solutions, together with their inclusions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 7 and 8; blueprint for the consistent perturbations, D1.10, D2.3, D2.4.

Let `X` be a chart at the building `p`, and `q = Ψ(x)` with `x` near the centre. Every piece `q_c` of `q` comes from a part `p|_c` of `p`: a range of floors `W`, without the floors on which `W` has trivial cylinders only.

* `PartData p`: a part `p|_c` with the inclusion `ε`; `PartTest`: finitely many compact sets of `p|_c`, off the special points, with neighbourhoods of their images in `p`.
* `PartData.VisiblyNear`, `PartData.StronglyNear`: `q_c` is near `p|_c`, in a chart `X_c` at `p|_c`, and the inclusion `q_c → q` is near `ε`, for one and the same identification of `q_c` with a member of `X_c`; up to large depths only, or in the space of buildings.
* `PartCover`: a finite family of parts which contains all ranges of floors, with charts, neighbourhoods and tests.
  **`exists_partCover`**: for given neighbourhoods and tests there is such a family, if `p` is holomorphic on its trivial cylinders, as the products of solutions are.
* **`PiecesVisiblyNear p`** (D1.10), **`PiecesNearOfHolomorphic p`** (D2.3, D2.4 (i)), **`PiecesNearOfSolutions`** (D2.4 (ii)): the statements which the comparison (D1.7), the solutions of the formula (D1.8) and the product formula (D1.11) use. They are definitions, used as names for the parts of a proof.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Parts of a building -/

/-- **A part `y = p|_c` of `p`**: the building of the kept floors of a range of floors `W`, with the inclusion `ε`. -/
structure PartData (p : Building H 3 (δ.δ 0).δ) where
  W : Set p.dom.S
  l : ℕ
  h : ℕ
  y : Building H 3 (δ.δ 0).δ
  ε : y.dom.S → p.dom.S
  range : p.data.IsRange W l h
  drop : BuildingData.IsDrop p.data W h y.data ε

variable {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem))

/-- **The place of the part `p|_c` in `p`**, in the charts `X` at `p` and `X_c` at `p|_c`: the point `s` of the surface of `X` belongs to the point `z` of the surface of `X_c`, if `[s] = Φ(ε(Φ_c⁻¹([z])))` at the centres. -/
def partRel (P : PartData p) {Xc : ChartData δ} (Φc : Building.Iso P.y (Xc.glued Xc.center Xc.center_mem)) (z : (NodedSurface.sigma Xc.Y).S) (s : (NodedSurface.sigma X.Y).S) : Prop :=
  X.pr X.center s = Φ.φ.φ (P.ε (Φc.φ.symm.φ (Xc.pr Xc.center z)))

/-- **The tests on `p|_c`**, in the form of `NearTest`: finitely many pairs `(C_i, V_i)` of a compact set `C_i` of the surface of a chart `X_c` at `p|_c`, disjoint from the punctures and the nodal points, and an open set `V_i` of the surface of `X` which contains the points belonging to the points of `C_i` under the inclusion `ε`. -/
abbrev PartTest (P : PartData p) {Xc : ChartData δ} (Φc : Building.Iso P.y (Xc.glued Xc.center Xc.center_mem)) : Type :=
  NearTest (fun _ : Unit => NodedSurface.sigma Xc.Y) (NodedSurface.sigma X.Y) (fun _ => Xc.B.punct ∪ (NodedSurface.sigma Xc.Y).nodalPts) (fun _ => partRel Φ P Φc)

/-- **A finite family of parts which contains every range of floors** `[l, h]`, `h ≤ top` (without this bound a range without unpaired positive punctures would occur for all large `h`), with a full chart `X_i` at every part, a neighbourhood `U_i` of its centre, and a test. -/
structure PartCover where
  ι : Type
  fin : Finite ι
  P : ι → PartData p
  all : ∀ W l h, h ≤ p.data.top → p.data.IsRange W l h → (∃ x ∈ W, ¬ p.data.IsTrivialCyl x) → ∃ i, (P i).W = W ∧ (P i).l = l ∧ (P i).h = h
  Xc : ι → ChartData δ
  full : ∀ i, (Xc i).IsFull
  Φc : ∀ i, Building.Iso (P i).y ((Xc i).glued (Xc i).center (Xc i).center_mem)
  U : ∀ i, Set ((Xc i).Sp 0)
  mem_U : ∀ i, U i ∈ 𝓝 (Xc i).center
  𝒩 : ∀ i, PartTest Φ (P i) (Φc i)

/-- **There are finite families of parts**, with charts, for all neighbourhoods and tests which are given for every part and every chart, if `p` is holomorphic on its trivial cylinders. -/
theorem exists_partCover [CompactSpace Q] (hp : p.CylHolomorphic) (U : ∀ (P : PartData p) (Xc : ChartData δ), Building.Iso P.y (Xc.glued Xc.center Xc.center_mem) → Set (Xc.Sp 0)) (hU : ∀ P Xc Φc, U P Xc Φc ∈ 𝓝 Xc.center)
    (𝒩 : ∀ (P : PartData p) (Xc : ChartData δ) (Φc : Building.Iso P.y (Xc.glued Xc.center Xc.center_mem)), PartTest Φ P Φc) :
    ∃ 𝒞 : PartCover Φ, ∀ i, 𝒞.U i = U (𝒞.P i) (𝒞.Xc i) (𝒞.Φc i) ∧ 𝒞.𝒩 i = 𝒩 (𝒞.P i) (𝒞.Xc i) (𝒞.Φc i) := by
  have : Finite (ConnectedComponents p.dom.S) := inferInstance
  have := finite_isClopen (S := p.dom.S)
  let T := {W : Set p.dom.S // IsClopen W} × Fin (p.data.top + 1) × Fin (p.data.top + 1)
  let ι := {t : T // p.data.IsRange t.1.1 t.2.1 t.2.2 ∧ ∃ x ∈ t.1.1, ¬ p.data.IsTrivialCyl x}
  have h1 : ∀ i : ι, ∃ (y : Building H 3 (δ.δ 0).δ) (ε : y.dom.S → p.dom.S), BuildingData.IsDrop p.data i.1.1.1 i.1.2.2 y.data ε := fun i =>
    Building.exists_drop le_rfl (δ.δ 0).pos p i.2.1 (fun z z' _ _ h => hp.isOrbitCyl z z' h) i.2.2
  choose y ε hε using h1
  let P : ι → PartData p := fun i => ⟨i.1.1.1, i.1.2.1, i.1.2.2, y i, ε i, i.2.1, hε i⟩
  choose Xc hf hi using fun i => SFT.Perturbation.exists_center (P i).y
  refine ⟨⟨ι, inferInstance, P, fun W l h hh hW hne => ?_, Xc, hf, fun i => (hi i).some, fun i => U _ _ (hi i).some, fun i => hU _ _ _, fun i => 𝒩 _ _ (hi i).some⟩, fun i => ⟨rfl, rfl⟩⟩
  obtain ⟨x, hx, -⟩ := id hne
  have hl : l ≤ p.data.top := (hW.floor_ge x hx).trans (p.isBuilding.floor_le x)
  exact ⟨⟨⟨⟨W, hW.clopen⟩, ⟨l, Nat.lt_succ_of_le hl⟩, ⟨h, Nat.lt_succ_of_le hh⟩⟩, hW, hne⟩, rfl, rfl, rfl⟩

variable {Φ}

/-! ## 2. Nearness of a piece, with its inclusion -/

namespace PartCover

variable (𝒞 : PartCover Φ) (i : 𝒞.ι) {x : X.Sp 0} (hx : x ∈ X.O) (c : (X.glued x hx).floorPieces)

/-- **The identification `e` of the member `r` of `X_i` with the piece `q_c` is compatible with the inclusions** for the test: every point `z` of a set `C_j`, as a point `[z]` of the member `r`, is mapped by `e` and by the inclusion `q_c → q` to a point `[s]`, `s ∈ V_j`. So `e` followed by the inclusion is near `ε` in the compact-open topology, off the special points. -/
def Compat {r : (𝒞.Xc i).Sp 0} (hr : r ∈ (𝒞.Xc i).O) (e : ((𝒞.Xc i).glued r hr).dom.Iso ((X.glued x hx).piece c).dom) : Prop :=
  ∀ j, ∀ z ∈ (𝒞.𝒩 i).C () j, ∃ s ∈ (𝒞.𝒩 i).V () j, (X.glued x hx).pieceIncl c (e.φ ((𝒞.Xc i).pr r z)) = X.pr x s

/-- **`q_c` is visibly near `p|_c`**: it agrees with a member of `X_i` with parameter in `U_i` up to the depth `ℓ`, by an identification which is compatible with the inclusions. -/
def VisiblyNear (ℓ : ℝ) : Prop :=
  ∃ (r : (𝒞.Xc i).Sp 0) (hr : r ∈ (𝒞.Xc i).O) (e : ((𝒞.Xc i).glued r hr).dom.Iso ((X.glued x hx).piece c).dom), r ∈ 𝒞.U i ∧
    BuildingData.AgreesAlong e ((𝒞.Xc i).glued r hr).data ((X.glued x hx).piece c).data (ChartData.hidden r ℓ) ∧ 𝒞.Compat i hx c hr e

/-- **`q_c` is near `p|_c`**: it is isomorphic to a member of `X_i` with parameter in `U_i`, by an isomorphism which is compatible with the inclusions. -/
def StronglyNear : Prop :=
  ∃ (r : (𝒞.Xc i).Sp 0) (hr : r ∈ (𝒞.Xc i).O) (Ψ : Building.Iso ((𝒞.Xc i).glued r hr) ((X.glued x hx).piece c)), r ∈ 𝒞.U i ∧ 𝒞.Compat i hx c hr Ψ.φ

/-- **All pieces of `q` are near parts of `p`**, with the relation `G`; every piece of `p` belongs to the part of exactly one piece of `q`. -/
def AllNear (G : 𝒞.ι → (X.glued x hx).floorPieces → Prop) : Prop :=
  ∃ i : (X.glued x hx).floorPieces → 𝒞.ι, (∀ c, G (i c) c) ∧ ∀ b : p.floorPieces, ∃! c, Building.pieceSet b ⊆ (𝒞.P (i c)).W

end PartCover

/-! ## 3. The statements -/

/-- **The pieces of the parts are the pieces of `p`**, compatible with the inclusions. -/
def PartData.PiecesOfPart (P : PartData p) : Prop :=
  ∃ f : P.y.floorPieces → p.floorPieces, Injective f ∧ Set.range f = {b | Building.pieceSet b ⊆ P.W} ∧
    ∀ b', ∃ Ψ : Building.Iso (P.y.piece b') (p.piece (f b')), ∀ z, p.pieceIncl (f b') (Ψ.φ.φ z) = P.ε (P.y.pieceIncl b' z)

variable (p)

/-- **Visible convergence of the pieces with their inclusions** (D1.10). Let the trivial cylinders of `p` be orbit cylinders. For every full chart `X` at `p`, every cover by parts with charts, neighbourhoods and tests, and every depth `ℓ`: for `x` near the centre all pieces of `Ψ(x)` are visibly near parts of `p`. -/
def PiecesVisiblyNear : Prop :=
  p.CylHolomorphic → ∀ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull → ∀ (𝒞 : PartCover Φ) (ℓ : ℝ),
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, 𝒞.AllNear hx fun i c => 𝒞.VisiblyNear i hx c ℓ

variable [HasProperEmbedding E Q]

/-- **Convergence of the pieces with their inclusions, for buildings which are holomorphic at large depths** (D2.3, D2.4 (i)): for every `ℓ₀`, and `x` near the centre such that `∂̄_J̃` vanishes on `Ψ(x)` at the depth `> ℓ₀`, in the discs at the punctures and at the nodal points, and at the points of the trivial cylinders of the centre, all pieces of `Ψ(x)` are near parts of `p`. -/
def PiecesNearOfHolomorphic : Prop :=
  p.CylHolomorphic → ∀ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull → ∀ (𝒞 : PartCover Φ) (ℓ₀ : ℝ),
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.B.punct ℓ₀ ∪ {y | X.B.IsTrivialCyl y}) (X.glued x hx).cr.down →
      ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ₀) (X.glued x hx).cr.down → 𝒞.AllNear hx fun i c => 𝒞.StronglyNear i hx c

variable [CompactSpace Q]

variable (δ) in
/-- **Convergence of the pieces with their inclusions, for products of solutions** (D2.4 (ii)): the same for the products of solutions `Ψ(x)` near a product of solutions `p`. -/
def PiecesNearOfSolutions (R : CRRep δ) : Prop :=
  ModuliCompact δ → ∀ (𝒟 : BClass H → ClassData δ) (a : BClass H), EarlierGood R stdRho 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a →
    ∀ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull → ∀ 𝒞 : PartCover Φ,
      ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, (∃ s, (buildingClass δ (X.glued x hx), s) ∈ prodSols 𝒟 a) → 𝒞.AllNear hx fun i c => 𝒞.StronglyNear i hx c

end SFT

import SFT.Perturbation.DecompositionEquiv
import SFT.Perturbation.LevelSmooth

/-!
# The uniqueness of the decompositions: the parts of the proof

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

`UniqueSurfacesNearId` (`DecompositionEquiv.lean`) is the uniqueness of the surfaces of the pieces. Its proof has parts which do not depend on each other. Here are the statements of two of them.

* `pieceAt`: the point of the piece `β_b` with the coordinate `z` of the chart `X_b`.
* `Joined`: two free punctures of pieces of `p` which are joined in `p` by an interface or a chain of trivial cylinders.
* `Decomposition.IsAdapted`: the ends of `D` are paired as in `p`, and the discs contain no punctures but their centres.
* `Decomposition.SameShape`: two decompositions have the same image, the same glued pairs, and the same special and additional points.
* **`SameShapeNearId`**: this holds near the centre and near the identity, a statement.
* `C1Near`, **`IsDomC1Open`**: a set which is open along `C¹` families contains all maps which are `C¹`-near on a neighbourhood of the compact set, a statement.
* `NearTest.union`: two tests together.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

/-! ## 1. Two tests together -/

/-- **Two tests together.** -/
def Perturbation.NearTest.union {K : Type} {Z : K → NodedSurface} {S : NodedSurface} {N : ∀ b, Set (Z b).S} {r : ∀ b, (Z b).S → S.S → Prop} (A B : NearTest Z S N r) : NearTest Z S N r where
  m b := A.m b + B.m b
  C b := Fin.append (A.C b) (B.C b)
  V b := Fin.append (A.V b) (B.V b)
  compact b i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact A.compact b i
    · rw [Fin.append_right]; exact B.compact b i
  off b i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact A.off b i
    · rw [Fin.append_right]; exact B.off b i
  isOpen b i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact A.isOpen b i
    · rw [Fin.append_right]; exact B.isOpen b i
  mem b i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact A.mem b i
    · rw [Fin.append_right, Fin.append_right]; exact B.mem b i

/-! ## 2. The shape of a decomposition -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {ρ : EndStraightening H} {L : ℝ} {α α' : Building H 3 (δ.δ 0).δ}

section Shape

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {d : p.floorPieces → DiscFam δ} {β β' : p.floorPieces → Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)}
  {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}

section Tests

variable {D : Decomposition ρ L d β α} {x : X.Sp 0} {hx : x ∈ X.O} {Ψ₀ : Building.Iso α (X.glued x hx)} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {A B : PieceTest Φ Φb}

theorem Decomposition.IsNearId.left (h : D.IsNearId Φ Φb (A.union B) Ψ₀ Ψ) : D.IsNearId Φ Φb A Ψ₀ Ψ := fun b i => by
  have h1 := h b (Fin.castAdd _ i)
  rwa [show (A.union B).C b (Fin.castAdd _ i) = A.C b i from Fin.append_left _ _ i, show (A.union B).V b (Fin.castAdd _ i) = A.V b i from Fin.append_left _ _ i] at h1

theorem Decomposition.IsNearId.right (h : D.IsNearId Φ Φb (A.union B) Ψ₀ Ψ) : D.IsNearId Φ Φb B Ψ₀ Ψ := fun b i => by
  have h1 := h b (Fin.natAdd _ i)
  rwa [show (A.union B).C b (Fin.natAdd _ i) = B.C b i from Fin.append_right _ _ i, show (A.union B).V b (Fin.natAdd _ i) = B.V b i from Fin.append_right _ _ i] at h1

end Tests

/-- The point `[z]` of the piece `β_b ≅ Ψ_b(q_b)`, for a point `z` of the surface of the chart `X_b`. -/
def pieceAt {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (b : p.floorPieces) (z : (NodedSurface.sigma (Xb b).Y).S) : Σ b, (β b).dom.S :=
  ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) z)⟩

/-- The point of `p` which belongs to the point `z` of the surface of `X_b`. -/
def ptAt (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (b : p.floorPieces) (z : (NodedSurface.sigma (Xb b).Y).S) : p.dom.S := p.pieceIncl b ((Φb b).φ.symm.φ ((Xb b).pr (Xb b).center z))

/-- The free punctures of the pieces, in the charts `X_b`. -/
def chartEnds (Xb : p.floorPieces → ChartData δ) : Set (Σ b, (NodedSurface.sigma (Xb b).Y).S) := {e | e.2 ∈ (Xb e.1).B.neg ∪ (Xb e.1).B.pos}

/-- **The free punctures `z` of `b` and `z'` of `b'` are joined in `p`**, by an interface or by a chain of interfaces and trivial cylinders. -/
def Joined (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (e e' : Σ b, (NodedSurface.sigma (Xb b).Y).S) : Prop := e ≠ e' ∧ CylJoined p.data (ptAt Φb e.1 e.2) (ptAt Φb e'.1 e'.2)

/-- **The ends of `D` are paired as in `p`**, and the discs contain no punctures of `α` but the images of their centres. -/
structure Decomposition.IsAdapted (D : Decomposition ρ L d β α) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) : Prop where
  mem : ∀ e ∈ chartEnds Xb, (pieceAt Ψ e.1 e.2 ∈ D.𝔓.A ↔ ∃ e' ∈ chartEnds Xb, Joined Φb e e')
  partner : ∀ e ∈ chartEnds Xb, ∀ e' ∈ chartEnds Xb, Joined Φb e e' → D.𝔓.σ (pieceAt Ψ e.1 e.2) = pieceAt Ψ e'.1 e'.2
  punct : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → y ∉ (β b).data.punct → D.Θ ⟨b, y⟩ ∉ α.data.punct

/-- **Two decompositions have the same shape**: the same image in `α ≅ α'`, the same glued pairs, the same punctures, and the marked and the additional points of the charts `X_b` at the same places. The depths and the fields of discs may be different. -/
structure Decomposition.SameShape {L' : ℝ} {d' : p.floorPieces → DiscFam δ} (D : Decomposition ρ L d β α) (D' : Decomposition ρ L' d' β' α') (Ξ : Building.Iso α α') {q q' : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {hq' : ∀ b, q' b ∈ (Xb b).O}
    (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) : Prop where
  image : ∀ y, Ξ.φ.φ y ∈ D'.R ↔ y ∈ D.R
  zero : ∀ e ∈ chartEnds Xb, pieceAt Ψ e.1 e.2 ∈ D.𝔓.A → (D'.𝔓.c (pieceAt Ψ' e.1 e.2) = 0 ↔ D.𝔓.c (pieceAt Ψ e.1 e.2) = 0)
  center : ∀ e ∈ chartEnds Xb, (pieceAt Ψ e.1 e.2 ∈ D.𝔓.A → D.𝔓.c (pieceAt Ψ e.1 e.2) = 0) → D'.Θ (pieceAt Ψ' e.1 e.2) = Ξ.φ.φ (D.Θ (pieceAt Ψ e.1 e.2))
  points : ∀ b, ∀ z ∈ (Xb b).B.mark ∪ (Xb b).P, D'.Θ (pieceAt Ψ' b z) = Ξ.φ.φ (D.Θ (pieceAt Ψ b z))

variable [HasProperEmbedding E Q] [CompactSpace Q]

/-- **Near the centre and near the identity two decompositions have the same shape, that of `p`**, a statement; the quantifiers are those of `UniqueSurfacesNearId`. -/
def SameShapeNearId (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : Prop :=
  ∀ V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) →
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α)
        (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x hx)) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L db β' α'),
        (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) →
        D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → D'.IsNearId Φ Φb 𝒩 Ψ₀' Ψ' → D.IsAdapted Φb Ψ ∧ D'.IsAdapted Φb Ψ' ∧ D.SameShape D' (Ψ₀.trans Ψ₀'.symm) Ψ Ψ'

end Shape

/-! ## 3. Sets which are open along families -/

section C1

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- **`u` is `C¹`-near `u₀`** on the discs of radius `r_x` in the preferred charts at the finitely many points `x ∈ T`. -/
def C1Near (T : Finset S) (r : S → ℝ) (ε : ℝ) (u u₀ : S → M) : Prop := ∀ x ∈ T, ContDiffOn ℝ 1 (fun w => u ((chartAt E2 x).symm w)) (ball (chartAt E2 x x) (r x)) ∧
  ∀ w ∈ ball (chartAt E2 x x) (r x), ‖u ((chartAt E2 x).symm w) - u₀ ((chartAt E2 x).symm w)‖ < ε ∧ ‖fderiv ℝ (fun w => u ((chartAt E2 x).symm w)) w - fderiv ℝ (fun w => u₀ ((chartAt E2 x).symm w)) w‖ < ε

end C1

/-- **A set which is open along `C¹` families contains all `C¹`-near maps**, a statement: if `𝒰` is a domain for the compact set `K` (`IsDom`), `(b₀, u₀) ∈ 𝒰` and `u₀` is of class `C¹` near `K`, then for every open `G ⊇ K` there are finitely many discs in `G` and `ε > 0` such that `(b, u) ∈ 𝒰` if `|b - b₀| < ε` and `u` is `C¹`-near `u₀` on these discs, up to `ε`. -/
def IsDomC1Open : Prop :=
  ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {K : Set S} {𝒰 : Set (B × (S → M))} {b₀ : B} {u₀ : S → M}, IsCompact K → IsDom K 𝒰 → (b₀, u₀) ∈ 𝒰 → (∀ x ∈ K, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, M) 1 u₀ x) → ∀ G : Set S, IsOpen G → K ⊆ G →
      ∃ (T : Finset S) (r : S → ℝ), (∀ x ∈ T, 0 < r x ∧ closedBall (chartAt E2 x x) (r x) ⊆ (chartAt E2 x).target ∧ (chartAt E2 x).symm '' closedBall (chartAt E2 x x) (r x) ⊆ G) ∧
        ∃ ε > 0, ∀ (b : B) (u : S → M), ‖b - b₀‖ < ε → C1Near T r ε u u₀ → (b, u) ∈ 𝒰

end SFT

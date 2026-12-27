import SFT.Perturbation.DecompositionUnique
import SFT.Perturbation.DecompositionCoherent
import SFT.Perturbation.DecompositionTransport
import SFT.Perturbation.InductionStatements

/-!
# The inputs for the existence of the collar formula

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4, D1.C3.

* `Decomposition.IsPushForm D b ℓ η θ`: the form `θ` on `α` is the form `η` on the piece `β_b`, cut off near the boundary of the core: `θ = η` at the points of depth `≤ ℓ`, `θ` is a multiple of `η` at the points of the core, and `θ = 0` off the image of the core.
* **`HasPieceForms p db`** (κ4), a statement: the pieces of the buildings near `p` are given by sc-smooth maps `κ_{L, b}` into charts at the pieces of `p`, and the forms on the pieces are carried to forms on the building by strong bundle maps over `κ_{L, b}`.
* **`HasStraightMembers X d`** (κ6), a statement: the building of a member of `X`, straightened at the depth `L` at the free punctures, is a member with the same domain, which agrees with the first one up to a given depth.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {K : Type}

/-! ## 1. Forms on a piece as forms on the building -/

section Push

variable [HasProperEmbedding E Q] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}

/-- The points of `β_b` of depth `≤ M` in the discs at the free punctures; for `M = L` this is the core. -/
def Decomposition.depthLE (D : Decomposition ρ L d β α) (M : ℝ) (b : K) : Set (β b).dom.S :=
  {y | ∀ e ∈ freeEnds β, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e → Real.exp (-2 * Real.pi * M) ≤ ‖(endDiscs D.φ).h e ⟨b, y⟩‖}

theorem Decomposition.depthLE_self (D : Decomposition ρ L d β α) (b : K) : D.depthLE L b = D.core b := rfl

theorem Decomposition.depthLE_mono (D : Decomposition ρ L d β α) {M M' : ℝ} (h : M ≤ M') (b : K) : D.depthLE M b ⊆ D.depthLE M' b := fun _ hy e he hp =>
  (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])).trans (hy e he hp)

/-- **The form `θ` on `α` is the form `η` on the piece `β_b`, cut off in the core**: `θ ∘ TΘ = η` at the points of depth `≤ ℓ`, `θ ∘ TΘ` is a multiple of `η` at the points of the core, and `θ` vanishes off the image of the core. -/
structure Decomposition.IsPushForm (D : Decomposition ρ L d β α) (b : K) (ℓ : ℝ) (η : (β b).Forms) (θ : α.Forms) : Prop where
  eq : ∀ y ∈ D.depthLE ℓ b, ∀ v, θ.eval (D.Θ ⟨b, y⟩) (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y v) = η.eval y v
  mul : ∀ y ∈ D.core b, ∃ c : ℝ, ∀ v, θ.eval (D.Θ ⟨b, y⟩) (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y v) = c • η.eval y v
  off : ∀ x, (∀ y ∈ D.core b, D.Θ ⟨b, y⟩ ≠ x) → ∀ v, θ.eval x v = 0

/-- **Example**: a building without free punctures is its own piece, and every form is its own push-forward. -/
theorem Decomposition.isPushForm_single (ρ : EndStraightening H) (L ℓ : ℝ) (d : DiscFam δ) (α : Building H 3 (δ.δ 0).δ) (h0 : α.data.neg ∪ α.data.pos = ∅) (η : α.Forms) : (Decomposition.single ρ L d α h0).IsPushForm () ℓ η η := by
  have h1 : ∀ y v, tm α.dom α.dom (fun y => (Decomposition.single ρ L d α h0).Θ ⟨(), y⟩) y v = v := fun y v => by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) id y v = v
    rw [mfderiv_id]; rfl
  refine ⟨fun y _ v => congrArg (η.eval y) (h1 y v), fun y _ => ⟨1, fun v => (congrArg (η.eval y) (h1 y v)).trans (one_smul _ _).symm⟩, fun x hx => absurd rfl (hx x fun e he => ?_)⟩
  have h2 : e.2 ∈ α.data.neg ∪ α.data.pos := he
  rw [h0] at h2; exact h2.elim

end Push

/-! ## 2. The transport of forms as a strong bundle map -/

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- The form along `Ψ(p)` which belongs to a point `ξ` of the fibre over `p`. -/
def ChartData.FormData.formOf {X : ChartData δ} (D : X.FormData) (p : X.O) (ξ : X.Fm 0) (h : ξ ∈ D.model.fib p) : (X.glued p.1 p.2).Forms :=
  Building.Forms.up _ (D.fibreEquiv₀ p (m := 0) (Nat.zero_le 1) ⟨ξ, by rw [ScBanach.levelSub_zero]; exact h⟩)

/-- **The transport of forms from the pieces to the buildings near `p`** (κ4), a statement. Let `d_b` be fields of discs near the pieces of `p`, `X` a full chart at `p` and `X_b` full charts at the pieces, with the data for the bundles of forms. For all large `σ` there are maps `κ_{L, b}` from `X` into `X_b`, such that for all `ℓ`, all neighbourhoods `U_b` of the centres,
all tests and all large `L` there are a neighbourhood `N` of the centre of `X` and linear maps `A_b(x)`, `x ∈ N`, with the following properties.

* `κ_{L, b}` is sc-smooth on `N ∩ {r ≥ 0}`, and `A_b` is sc-smooth there for both filtrations (`ScFibMap`).
* For `x ∈ N` the building `Ψ(x)` has an exact decomposition `D` into buildings `β_b ≅ Ψ_b(κ_{L, b}(x))`, as in `exists_coherentDecomposition`.
* `A_b(x)` maps the fibre over `κ_{L, b}(x)` to the fibre over `x`, and the form of `A_b(x) ξ` is the form of `ξ`, carried from `β_b` to `Ψ(x)` by the map `Θ` of `D` and cut off in the core beyond the depth `ℓ`.

It is not proved here. Without the last item this is `exists_coherentDecomposition`. -/
def Perturbation.HasPieceForms (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : Prop :=
  ∀ V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) →
  ∀ (X : ChartData δ) (DX : X.FormData) (Xb : p.floorPieces → ChartData δ) (DXb : ∀ b, (Xb b).FormData) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∃ κ : ℝ → ∀ b, X.Sp 0 → (Xb b).Sp 0, ∀ (ℓ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop,
      ∃ (N : Set (X.Sp 0)) (A : ∀ b, X.Sp 0 → (Xb b).Fm 0 →L[ℝ] X.Fm 0), IsOpen N ∧ X.center ∈ N ∧
        (∀ b, IsScSmooth (E := X.Sp) (F := (Xb b).Sp) (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) (κ L b) ∧ ScFibMap (E := X.Sp) (F := (Xb b).Fm) (F' := X.Fm) (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) (A b)) ∧
        ∀ x ∈ N, ∀ hx : x ∈ X.O, ∃ (hq : ∀ b, κ L b x ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (κ L b x) (hq b))), (∀ b, κ L b x ∈ U b) ∧
          ∃ D : Decomposition stdRho L db β (X.glued x hx), D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (κ L b x) (hq b))) ∧ D.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) Ψ ∧
            ∀ (b) (ξ : (Xb b).Fm 0) (hξ : ξ ∈ (DXb b).model.fib ⟨κ L b x, hq b⟩), ∃ h : A b x ξ ∈ DX.model.fib ⟨x, hx⟩,
              D.IsPushForm b ℓ ((Ψ b).symm.actCLE ((DXb b).formOf ⟨κ L b x, hq b⟩ ξ hξ)) (DX.formOf ⟨x, hx⟩ (A b x ξ) h)

/-- **The straightened members** (κ6), a statement about a chart `X` whose centre has one floor and no trivial cylinders, and a field of discs `d` near the centre. For all large `σ`, all `ℓ`, all neighbourhoods `U` of the centre and all large `L`, and for `q` near the centre there is a member `q' ∈ U` with the same domain, `[y] ↦ [y]`, whose map is that of `q`,
straightened at the depth `L` at the free punctures in the coordinates of `q'` of the class `d`, normalized with the scale `σ`; `q` and `q'` agree up to the depth `ℓ` in the discs of the chart. It is not proved here. -/
def Perturbation.HasStraightMembers (X : ChartData δ) (d : DiscFam δ) : Prop :=
  ∀ V : Set (Building H 3 (δ.δ 0).δ), IsDiscField V d → X.glued X.center X.center_mem ∈ V → (X.glued X.center X.center_mem).IsPlain →
    ∀ᶠ σ in atTop, ∀ (ℓ : ℝ), ∀ U ∈ 𝓝 X.center, ∀ᶠ L in atTop, ∀ᶠ q in 𝓝 X.center, ∀ hq : q ∈ X.O, ∃ (q' : X.Sp 0) (hq' : q' ∈ X.O), q' ∈ U ∧
      ChartData.AgreesToDepth X.𝓕.𝔅.chart ℓ ⟨q, hq⟩ ⟨q', hq'⟩ ∧
      ∃ D : Decomposition stdRho L (fun _ : Unit => d) (fun _ => X.glued q' hq') (X.glued q hq), D.IsExact (fun _ => normDiscs X d σ q' hq') ∧
        ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1), D.Θ ⟨(), X.pr q' y⟩ = X.pr q y

/-- **Example**: if the centre has no free punctures, every member is its own straightened member. -/
theorem Perturbation.hasStraightMembers_of_closed (X : ChartData δ) (d : DiscFam δ) (h0 : X.B.neg ∪ X.B.pos = ∅) : HasStraightMembers X d := fun _ _ _ _ =>
  Eventually.of_forall fun σ ℓ U hU => Eventually.of_forall fun L => by
    filter_upwards [hU] with q hqU hq
    have h1 : (X.glued q hq).data.neg ∪ (X.glued q hq).data.pos = ∅ := by
      have h2 := CenterFam.free_glued (A := X.toFam) (mem_toFam hq).choose
      rw [show X.toFam.B.neg ∪ X.toFam.B.pos = ∅ from h0, image_empty] at h2; exact h2
    exact ⟨q, hq, hqU, ChartData.AgreesOff.refl _ _, Decomposition.single stdRho L d _ h1, Decomposition.single_isExact stdRho L d _ h1 _, fun _ _ => rfl⟩

end SFT

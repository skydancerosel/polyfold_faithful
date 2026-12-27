import SFT.Perturbation.InductionForms
import SFT.Perturbation.DiscField
import SFT.Perturbation.EndDepth
import SFT.Building.StraightenSplitEnds

/-!
# The collar formula

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, 4.2 and D1.C3.

Let `p` be a building with the pieces `b`, and let `Λ_b` be functors and `d_b` fields of discs near the `b`. A building `α` near `p` is glued from buildings `β_b` near `b`, by the discs `d_b(β_b)`, and the maps of the `β_b` are those of `α`, straightened at the depth `L`. The collar formula is
`Λ^p(α, e) = ∏_b Λ_b(β_b, e|_b)` for forms `e` with support in the cores, and `0` otherwise.

* `Straightening Q`: a rule `(L, w) ↦ ρ_L(w)` for maps `w` from a half-cylinder to `ℝ × Q`. It is a parameter here.
* **`Decomposition ρ L d β α`**: `α` is glued from the `β_b`; `Decomposition.single` is the trivial example.
* `Decomposition.IsCoreForm`: the forms `e_b` on the `β_b` which belong to a form `e` on `α` with support in the cores.
* **`IsCollarAt`**: `Λ` is given near `p` by the collar formula. The `β_b` can be asked to lie in any neighbourhoods of the pieces, and the formula holds for all large `L`.
* **`IsCoherentAt`**: the field of discs `d` is given near `p` by the fields `d_b`.

These are definitions. The existence and the uniqueness of the decomposition are not proved here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}

/-! ## 1. Buildings glued from other buildings -/

/-- A straightening on the half-cylinder: `(L, w) ↦ ρ_L(w)`, `w(s, t) ∈ ℝ × Q`. -/
abbrev Straightening (Q : Type) : Type := ℝ → (ℝ × ℝ → ℝ × Q) → ℝ × ℝ → ℝ × Q

open Classical in
/-- The discs `|φ_e| < 1` at the points `e = ⟨b, ζ⟩` of the disjoint union of the surfaces `Y_b`. -/
def endDiscs {K : Type} {Y : K → NodedSurface} (φ : ∀ e : (Σ b, (Y b).S), OpenPartialHomeomorph (Y e.1).S ℂ) : EndDiscs (Σ b, (Y b).S) (Σ b, (Y b).S) :=
  ⟨fun e => Sigma.mk e.1 '' {y : (Y e.1).S | y ∈ (φ e).source ∧ ‖φ e y‖ < 1}, fun e y => if h : y.1 = e.1 then φ e (h ▸ y.2) else 0⟩

variable {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {K : Type}

/-- **`α` is glued from the buildings `β_b` with the discs `d_b(β_b)`**, up to trivial cylinders, and the map of `β_b` is that of `α`, straightened at the depth `L`. Ends of the `β_b` which are joined through trivial cylinders to a free puncture of `α` are not in `𝔓.A`; there the map is not straightened. -/
structure Decomposition (ρ : Straightening Q) (L : ℝ) (d : K → DiscFam δ) (β : K → Building H 3 (δ.δ 0).δ) (α : Building H 3 (δ.δ 0).δ) where
  r : ℝ
  r_pos : 0 < r
  r_lt : r < 1
  /-- the discs at the ends, that is at the points `⟨b, ζ⟩`, `ζ` a free puncture of `β_b` -/
  φ : ∀ e : (Σ b, (β b).dom.S), OpenPartialHomeomorph (β e.1).dom.S ℂ
  𝔓 : EndPairs (Σ b, (β b).dom.S)
  Θ : (Σ b, (β b).dom.S) → α.dom.S
  R : Set α.dom.S
  ends : ∀ e ∈ 𝔓.A, e.2 ∈ (β e.1).data.neg ∪ (β e.1).data.pos
  isDisc : ∀ e ∈ 𝔓.A, ∃ h : (β e.1).dom.IsHolChart (φ e) e.2, d e.1 (β e.1) e.2 = DiscAt.mk (CoordAt.ofChart h)
  /-- `Θ` is onto, up to trivial cylinders, and identifies exactly the points `φ_e(p) φ_{σ e}(q) = c_e ≠ 0` -/
  gluing : IsEndGluing r univ (endDiscs φ) 𝔓 Θ R
  rest : ∀ x ∉ R, α.data.IsTrivialCyl x
  hol : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ 𝔓.dom (endDiscs φ) r univ → Intertwines (β b).dom.j α.dom.j (fun y => Θ ⟨b, y⟩) y
  free : ∀ b, ∀ ζ ∈ (β b).data.neg ∪ (β b).data.pos, (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∉ 𝔓.A → Θ ⟨b, ζ⟩ ∈ α.data.punct
  /-- the shifts of the floors -/
  c : K → ℝ
  /-- the maps off the ends -/
  map : ∀ b y, y ∉ (β b).data.punct → (∀ e ∈ 𝔓.A, (⟨b, y⟩ : Σ b, (β b).dom.S) ∉ (endDiscs φ).D e) → (β b).data.u y = α.data.u (Θ ⟨b, y⟩) ∧ (β b).data.a y = α.data.a (Θ ⟨b, y⟩) + c b
  /-- the maps on the ends -/
  map_end : ∀ e ∈ 𝔓.A, ∀ s t : ℝ, 0 < s → ((β e.1).data.a ((β e.1).dom.polar (φ e) (s, t)), (β e.1).data.u ((β e.1).dom.polar (φ e) (s, t))) =
    ρ L (fun z => (α.data.a (Θ ⟨e.1, (β e.1).dom.polar (φ e) z⟩) + c e.1, α.data.u (Θ ⟨e.1, (β e.1).dom.polar (φ e) z⟩))) (s, t)

namespace Decomposition

variable {ρ : Straightening Q} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}

/-- **The trivial example**: `α` is glued from `α` alone, without necks. -/
def single (ρ : Straightening Q) (L : ℝ) (d : DiscFam δ) (α : Building H 3 (δ.δ 0).δ) : Decomposition ρ L (fun _ : Unit => d) (fun _ => α) α where
  r := 1 / 2
  r_pos := by norm_num
  r_lt := by norm_num
  φ e := (α.dom.exists_isHolChart e.2).choose
  𝔓 := ⟨∅, id, fun _ => 0⟩
  Θ x := x.2
  R := univ
  ends _ h := h.elim
  isDisc _ h := h.elim
  gluing := by
    refine ⟨⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩, ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩, fun t => ?_, ?_⟩
    · exact iff_of_true (mem_univ _) ⟨⟨(), t⟩, ⟨mem_univ _, fun _ h => h.elim⟩, rfl⟩
    · rintro ⟨-, p⟩ - ⟨-, q⟩ -
      refine ⟨fun h => Or.inl (congrArg (Sigma.mk ()) h), ?_⟩
      rintro (h | ⟨_, h, -⟩)
      · exact eq_of_heq (Sigma.mk.inj h).2
      · exact h.elim
  rest x h := absurd (mem_univ x) h
  hol _ _ _ := intertwines_id
  free b ζ h _ := h.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  c _ := 0
  map _ _ _ _ := ⟨rfl, (add_zero _).symm⟩
  map_end _ h := h.elim

variable (D : Decomposition ρ L d β α)

/-- The core of `β_b`: the points at which the depth in the discs at the ends is at most `L`. -/
def core (b : K) : Set (β b).dom.S := {y | ∀ e ∈ D.𝔓.A, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e → Real.exp (-2 * Real.pi * L) ≤ ‖(endDiscs D.φ).h e ⟨b, y⟩‖}

variable [HasProperEmbedding E Q]

/-- **The forms `e_b = e|_b`**: `e` vanishes off the images of the cores, `e_b` is the pull-back of `e` on the core and `0` off the core. For given `e` there is at most one family `(e_b)`; if there is none, then `e` does not have support in the cores. -/
structure IsCoreForm (e : α.Forms) (eb : ∀ b, (β b).Forms) : Prop where
  core : ∀ b, ∀ y ∈ D.core b, ∀ v, (eb b).eval y v = e.eval (D.Θ ⟨b, y⟩) (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y v)
  zero : ∀ b, ∀ y ∉ D.core b, ∀ v, (eb b).eval y v = 0
  off : ∀ x, (∀ b, ∀ y ∈ D.core b, D.Θ ⟨b, y⟩ ≠ x) → ∀ v, e.eval x v = 0

/-- The forms `e_b` are determined by `e`. -/
theorem IsCoreForm.unique {e : α.Forms} {eb eb' : ∀ b, (β b).Forms} (h : D.IsCoreForm e eb) (h' : D.IsCoreForm e eb') : eb = eb' := funext fun b => Building.Forms.ext_eval fun y v => by
  by_cases hy : y ∈ D.core b
  · rw [h.core b y hy, h'.core b y hy]
  · rw [h.zero b y hy, h'.zero b y hy]

theorem isCoreForm_zero : D.IsCoreForm 0 fun _ => 0 := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The collar formula at `(α, e)`**, for the value `x`. -/
def IsCollarValue [Fintype K] (Λ : K → FormSpace δ → ℚ≥0) (e : α.Forms) (x : ℚ≥0) : Prop :=
  (∀ eb, D.IsCoreForm e eb → x = ∏ b, Λ b (formClass (β b) (eb b))) ∧ ((¬ ∃ eb, D.IsCoreForm e eb) → x = 0)

/-- The formula has exactly one value. -/
theorem existsUnique_collarValue [Fintype K] (Λ : K → FormSpace δ → ℚ≥0) (e : α.Forms) : ∃! x, D.IsCollarValue Λ e x := by
  by_cases h : ∃ eb, D.IsCoreForm e eb
  · obtain ⟨eb, h⟩ := h
    exact ⟨_, ⟨fun eb' h' => by rw [h.unique D h'], fun h' => absurd ⟨eb, h⟩ h'⟩, fun y hy => hy.1 eb h⟩
  · exact ⟨0, ⟨fun eb h' => absurd ⟨eb, h'⟩ h, fun _ => rfl⟩, fun y hy => hy.2 h⟩

/-- The class of coordinates at the free punctures of `β_b` which are free punctures of `α` is mapped by `Θ` to the class `d'` on `α`. -/
def CarriesDiscs (d' : DiscFam δ) : Prop :=
  ∀ b, ∀ ζ ∈ (β b).data.neg ∪ (β b).data.pos, (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∉ D.𝔓.A → D.Θ ⟨b, ζ⟩ ∈ α.data.neg ∪ α.data.pos →
    ∃ (h : CoordAt (β b).dom ζ) (h' : CoordAt α.dom (D.Θ ⟨b, ζ⟩)), d b (β b) ζ = DiscAt.mk h ∧ d' α (D.Θ ⟨b, ζ⟩) = DiscAt.mk h' ∧ ∀ᶠ y in 𝓝 ζ, h'.1 (D.Θ ⟨b, y⟩) = h.1 y

end Decomposition

/-! ## 2. Coordinates on the trivial cylinders -/

/-- **The coordinate `w` of a cylinder** at the puncture `x`: a holomorphic coordinate which is a bijection of the component of `x`, without one other puncture, onto `ℂ`. Up to a constant factor there is only one. -/
def IsCylDisc (α : Building H 3 (δ.δ 0).δ) (x : α.dom.S) (D : DiscAt α.dom x) : Prop :=
  ∃ (φ : OpenPartialHomeomorph α.dom.S ℂ) (h : α.dom.IsHolChart φ x), φ.target = univ ∧ (∃ x' ∈ α.data.punct, x' ≠ x ∧ φ.source = connectedComponent x \ {x'}) ∧ D = DiscAt.mk (CoordAt.ofChart h)

/-! ## 3. The formula near a building -/

section Collar

variable [CompactSpace Q] (ρ : Straightening Q) (p : Building H 3 (δ.δ 0).δ) (db : p.floorPieces → DiscFam δ)

/-- For all neighbourhoods `N_b` of the pieces `b` of `p` and all large `L` there is a neighbourhood `W` of `p`, all of whose buildings `α` have a decomposition into buildings `β_b ∈ N_b`, at the depth `L`, with the property `G`. -/
def NearDecomposition (G : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition ρ L db β α → Prop) : Prop :=
  ∀ N : p.floorPieces → Set (buildingsData δ).gct.toGroupoidStr.OrbitSpace, (∀ b, IsOpen (N b) ∧ buildingClass δ (p.piece b) ∈ N b) → ∀ᶠ L in atTop,
    ∃ W : Set (buildingsData δ).gct.toGroupoidStr.OrbitSpace, IsOpen W ∧ buildingClass δ p ∈ W ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ W →
      ∃ β : p.floorPieces → Building H 3 (δ.δ 0).δ, (∀ b, buildingClass δ (β b) ∈ N b) ∧ ∃ D : Decomposition ρ L db β α, G D

/-- **`Λ` is given near `p` by the collar formula** `Λ(α, e) = ∏_b Λ_b(β_b, e|_b)`, that is `Λ = Λ^p` near `p`. -/
def IsCollarAt [HasProperEmbedding E Q] (Λb : p.floorPieces → FormSpace δ → ℚ≥0) (Λ : FormSpace δ → ℚ≥0) : Prop :=
  NearDecomposition ρ p db fun {_ _ α} D => ∀ e : α.Forms, D.IsCollarValue Λb e (Λ (formClass α e))

/-- **The field `d` is coherent near `p`**: at a free puncture on a piece `β_b` it is given by `d_b`, and at a free puncture on a trivial cylinder it is the coordinate `w` of the cylinder. -/
def IsCoherentAt (d : DiscFam δ) : Prop :=
  NearDecomposition ρ p db fun {_ _ α} D => D.CarriesDiscs d ∧ ∀ x ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl x → IsCylDisc α x (d α x)

end Collar

end SFT

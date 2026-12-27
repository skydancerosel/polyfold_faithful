import SFT.Perturbation.InductionForms
import SFT.Perturbation.DiscField
import SFT.Perturbation.EndDepth
import SFT.Building.StraightenSplitEnds
import SFT.Building.DropCylinderChain

/-!
# The collar formula

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, 4.2 and D1.C3.

Let `p` be a building with the pieces `b`, and let `Λ_b` be functors and `d_b` fields of discs near the `b`. A building `α` near `p` is glued from buildings `β_b` near `b`, by the discs `d_b(β_b)`, and the maps of the `β_b` are those of `α`, straightened at the depth `L` at all free punctures of the `β_b`. The collar formula is
`Λ^p(α, e) = ∏_b Λ_b(β_b, e|_b)` for forms `e` with support in the cores, and `0` otherwise.

* `Straightening Q`: a rule `(L, w) ↦ ρ_L(w)` for maps `w` from a half-cylinder to `ℝ × Q`; `EndStraightening H`: such a rule for every orbit and every sign. It is a parameter here; see `stdRho`.
* **`Decomposition ρ L d β α`**: `α` is glued from the `β_b`. `Decomposition.ofStraight`: one piece, the surface of `α` with the straightened map, if this map gives a building; `Decomposition.single`: the case without free punctures, where `β = α`.
* **`Decomposition.IsExact D N`**: the conditions with which `α` determines the `β_b`: the coordinates are taken out of given sets `N`, unique up to factors of absolute value `1`, and free punctures, interfaces, marked points and
  nodes of `α` are those of the `β_b`. `normDiscs X d σ p`: such sets for a chart `X`, a field of discs `d` and a scale `σ`.
* `Decomposition.IsCoreForm`: the forms `e_b` on the `β_b` which belong to a form `e` on `α` with support in the cores.
* **`IsCollarAt`**: `Λ` is given near `p` by the collar formula. The order of choice is: charts at the pieces, a large scale `σ` of the coordinates, neighbourhoods of the centres, which contain the `β_b`, and tests; then a large `L`; then the neighbourhood of `p`.
  The decompositions are near the identity (`Decomposition.IsNearId`): `Θ` is near the inclusions of the pieces in the compact-open topology on the cores. So for two decompositions over the same point of a chart no permutation of the pieces and no automorphism of `p` occurs.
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

/-- A straightening for every orbit and both signs of the end; the concrete one is `stdRho`. -/
abbrev EndStraightening (H : StableHamiltonian E Q n) : Type _ := OrbitsStar H → ℤ → Straightening Q

open Classical in
/-- The sign of a free puncture: `-1` at the negative, `1` at the positive punctures. -/
def endSign {H : StableHamiltonian E Q n} {X : NodedSurface} (B : BuildingData H X) (z : X.S) : ℤ := if z ∈ B.neg then -1 else 1

open Classical in
/-- The discs `|φ_e| < 1` at the points `e = ⟨b, ζ⟩` of the disjoint union of the surfaces `Y_b`. -/
def endDiscs {K : Type} {Y : K → NodedSurface} (φ : ∀ e : (Σ b, (Y b).S), OpenPartialHomeomorph (Y e.1).S ℂ) : EndDiscs (Σ b, (Y b).S) (Σ b, (Y b).S) :=
  ⟨fun e => Sigma.mk e.1 '' {y : (Y e.1).S | y ∈ (φ e).source ∧ ‖φ e y‖ < 1}, fun e y => if h : y.1 = e.1 then φ e (h ▸ y.2) else 0⟩

variable {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {K : Type}

/-- **The ends of the buildings `β_b`**: the points `⟨b, ζ⟩`, `ζ` a free puncture of `β_b`. -/
def freeEnds (β : K → Building H 3 (δ.δ 0).δ) : Set (Σ b, (β b).dom.S) := {e | e.2 ∈ (β e.1).data.neg ∪ (β e.1).data.pos}

/-- **`α` is glued from the buildings `β_b` with the discs `d_b(β_b)`**, up to trivial cylinders, and the map of `β_b` is that of `α`, straightened at the depth `L` at **all** free punctures of `β_b`.
The ends in `𝔓.A` are paired: they are glued, or joined in `α` by an interface or a chain of interfaces and trivial cylinders. The other ends are joined through trivial cylinders to a free puncture of `α`, or are free punctures of `α` themselves.
The map is straightened there too: if `β_b` is joined through a glued interface to a map near a trivial cylinder, which is not holomorphic, then `α` is close to the orbit cylinder near this end only up to a finite depth, which tends to `∞` for `α → p`; without the straightening `β_b` would not converge to `b`. -/
structure Decomposition (ρ : EndStraightening H) (L : ℝ) (d : K → DiscFam δ) (β : K → Building H 3 (δ.δ 0).δ) (α : Building H 3 (δ.δ 0).δ) where
  r : ℝ
  r_pos : 0 < r
  r_lt : r < 1
  /-- the discs at the ends, that is at the points `⟨b, ζ⟩`, `ζ` a free puncture of `β_b` -/
  φ : ∀ e : (Σ b, (β b).dom.S), OpenPartialHomeomorph (β e.1).dom.S ℂ
  𝔓 : EndPairs (Σ b, (β b).dom.S)
  Θ : (Σ b, (β b).dom.S) → α.dom.S
  R : Set α.dom.S
  ends : 𝔓.A ⊆ freeEnds β
  /-- the discs at the free punctures are disjoint, and the coordinates map them onto `{|z| < 1}` -/
  discs : (endDiscs φ).IsDiscs univ (freeEnds β)
  isDisc : ∀ e ∈ freeEnds β, ∃ h : (β e.1).dom.IsHolChart (φ e) e.2, d e.1 (β e.1) e.2 = DiscAt.mk (CoordAt.ofChart h)
  /-- `Θ` is onto, up to trivial cylinders, and identifies exactly the points `φ_e(p) φ_{σ e}(q) = c_e ≠ 0` -/
  gluing : IsEndGluing r univ (endDiscs φ) 𝔓 Θ R
  rest : ∀ x ∉ R, α.data.IsTrivialCyl x
  hol : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ 𝔓.dom (endDiscs φ) r univ → Intertwines (β b).dom.j α.dom.j (fun y => Θ ⟨b, y⟩) y
  free : ∀ b, ∀ ζ ∈ (β b).data.neg ∪ (β b).data.pos, (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∉ 𝔓.A → Θ ⟨b, ζ⟩ ∈ α.data.punct
  /-- the shifts of the floors -/
  c : K → ℝ
  /-- the maps off the ends -/
  map : ∀ b y, y ∉ (β b).data.punct → (∀ e ∈ freeEnds β, (⟨b, y⟩ : Σ b, (β b).dom.S) ∉ (endDiscs φ).D e) → (β b).data.u y = α.data.u (Θ ⟨b, y⟩) ∧ (β b).data.a y = α.data.a (Θ ⟨b, y⟩) + c b
  /-- the maps on the ends, with a partner or without -/
  map_end : ∀ e ∈ freeEnds β, ∀ s t : ℝ, 0 < s → ((β e.1).data.a ((β e.1).dom.polar (φ e) (s, t)), (β e.1).data.u ((β e.1).dom.polar (φ e) (s, t))) =
    ρ ((β e.1).data.orbit e.2) (endSign (β e.1).data e.2) L (fun z => (α.data.a (Θ ⟨e.1, (β e.1).dom.polar (φ e) z⟩) + c e.1, α.data.u (Θ ⟨e.1, (β e.1).dom.polar (φ e) z⟩))) (s, t)

namespace Decomposition

variable {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}

/-- **One piece**: `β` is a building on the surface of `α`, with the same punctures, orbits, floors, marked points and angles, whose map `(a', u')` is that of `α`, straightened at the depth `L` at all free punctures. That this map gives a building is the assumption `h`. -/
def ofStraight (ρ : EndStraightening H) (L : ℝ) (d : DiscFam δ) (α : Building H 3 (δ.δ 0).δ) (a' : α.dom.S → ℝ) (u' : α.dom.S → Q) (h : ({ α.data with a := a', u := u' } : BuildingData H α.dom).IsBuilding 3 (δ.δ 0).δ)
    (φ : α.dom.S → OpenPartialHomeomorph α.dom.S ℂ) (hd : (endDiscs (K := Unit) (Y := fun _ => α.dom) fun e => φ e.2).IsDiscs univ {e | e.2 ∈ α.data.neg ∪ α.data.pos})
    (hφ : ∀ z ∈ α.data.neg ∪ α.data.pos, ∃ hz : α.dom.IsHolChart (φ z) z, d ⟨α.dom, _, h⟩ z = DiscAt.mk (CoordAt.ofChart hz))
    (hmap : ∀ y ∉ α.data.punct, (∀ z ∈ α.data.neg ∪ α.data.pos, ¬ (y ∈ (φ z).source ∧ ‖φ z y‖ < 1)) → u' y = α.data.u y ∧ a' y = α.data.a y)
    (hend : ∀ z ∈ α.data.neg ∪ α.data.pos, ∀ s t : ℝ, 0 < s → (a' (α.dom.polar (φ z) (s, t)), u' (α.dom.polar (φ z) (s, t))) =
      ρ (α.data.orbit z) (endSign α.data z) L (fun p => (α.data.a (α.dom.polar (φ z) p), α.data.u (α.dom.polar (φ z) p))) (s, t)) :
    Decomposition ρ L (fun _ : Unit => d) (fun _ => ⟨α.dom, _, h⟩) α where
  r := 1 / 2
  r_pos := by norm_num
  r_lt := by norm_num
  φ e := φ e.2
  𝔓 := ⟨∅, id, fun _ => 0⟩
  Θ x := x.2
  R := univ
  ends _ h := h.elim
  discs := hd
  isDisc e he := hφ e.2 he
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
  map _ y hy h := by
    obtain ⟨h1, h2⟩ := hmap y hy fun z hz h' => h ⟨(), z⟩ hz ⟨y, h', rfl⟩
    exact ⟨h1, h2.trans (add_zero _).symm⟩
  map_end e he s t hs := by
    simp only [add_zero]
    exact hend e.2 he s t hs

/-- **`α` is glued from `α` alone**, if `α` has no free punctures: nothing is straightened. -/
def single (ρ : EndStraightening H) (L : ℝ) (d : DiscFam δ) (α : Building H 3 (δ.δ 0).δ) (h0 : α.data.neg ∪ α.data.pos = ∅) : Decomposition ρ L (fun _ : Unit => d) (fun _ => α) α :=
  have h1 : ∀ z, z ∉ α.data.neg ∪ α.data.pos := fun z hz => by rw [h0] at hz; exact hz
  ofStraight ρ L d α α.data.a α.data.u α.isBuilding (fun z => (α.dom.exists_isHolChart z).choose)
    ⟨fun e he => (h1 _ he).elim, fun e he => (h1 _ he).elim, fun e he => (h1 _ he).elim, fun e he => (h1 _ he).elim, fun e he => (h1 _ he).elim⟩ (fun z hz => (h1 z hz).elim) (fun _ _ _ => ⟨rfl, rfl⟩) fun z hz => (h1 z hz).elim

variable (D : Decomposition ρ L d β α)

/-- The core of `β_b`: the points at which the depth in the discs at the free punctures is at most `L`. -/
def core (b : K) : Set (β b).dom.S := {y | ∀ e ∈ freeEnds β, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e → Real.exp (-2 * Real.pi * L) ≤ ‖(endDiscs D.φ).h e ⟨b, y⟩‖}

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

/-! ## 2. Exact decompositions -/

/-- **Two points of a building are joined** by a chain of interface pairs and of pairs of punctures of trivial cylinders. -/
def Perturbation.CylJoined {X : NodedSurface} (B : BuildingData H X) : X.S → X.S → Prop :=
  Relation.ReflTransGen fun x y => (B.IsIface x y ∨ B.IsIface y x) ∨ B.IsCylPair x y ∨ B.IsCylPair y x

/-- **The coordinates of the class `d`** at the free punctures `[z]` of the member `p` of the chart `X`, with leading coefficient of absolute value `e^σ` in the disc `h_z` of the chart.
The depth of a straightening refers to these coordinates; `σ` shifts it by `σ / 2π`. For large `σ` the coordinates map discs onto `{|z| < 1}`. -/
def Perturbation.normDiscs (X : ChartData δ) (d : DiscFam δ) (σ : ℝ) (p : X.Sp 0) (hp : p ∈ X.O) (x : (X.glued p hp).dom.S) : Set (CoordAt (X.glued p hp).dom x) :=
  {h | d (X.glued p hp) x = DiscAt.mk h ∧ ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), X.pr p z = x → Tendsto (fun y => ‖h.1 (X.pr p y)‖ / ‖X.𝓕.𝔅.free z hz y‖) (𝓝[≠] z) (𝓝 (Real.exp σ))}

/-- Coordinates which correspond to each other under an isomorphism, as germs. -/
def Perturbation.pullDiscs {α β : Building H 3 (δ.δ 0).δ} (Ψ : Building.Iso α β) (D : ∀ x : β.dom.S, Set (CoordAt β.dom x)) (x : α.dom.S) : Set (CoordAt α.dom x) :=
  {h | ∃ h' ∈ D (Ψ.φ.φ x), ∀ᶠ y in 𝓝 x, h.1 y = h'.1 (Ψ.φ.φ y)}

/-- **An exact decomposition**, with coordinates out of `N`. `Decomposition` fixes the discs up to a constant factor, but the depth `L` refers to the coordinates themselves; so `N` is a set of coordinates which is unique up to factors of absolute value `1`. -/
structure Decomposition.IsExact {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L d β α)
    (N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)) : Prop where
  coord : ∀ e ∈ freeEnds β, ∃ h : (β e.1).dom.IsHolChart (D.φ e) e.2, CoordAt.ofChart h ∈ N e.1 e.2
  /-- the necks which are glued are long compared to the depth `L` and to the radius `r` -/
  long : ∀ e ∈ D.𝔓.A, ‖D.𝔓.c e‖ < (D.r * Real.exp (-2 * Real.pi * (L + 4))) ^ 2
  /-- the discs contain no nodes, no marked points and no other punctures -/
  clean : ∀ e ∈ freeEnds β, ∀ y ∈ (β e.1).data.special, (⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e → y = e.2
  /-- pairs of ends which are not glued belong to interfaces of `α`, up to trivial cylinders -/
  joined : ∀ e ∈ D.𝔓.A, D.𝔓.c e = 0 → CylJoined α.data (D.Θ e) (D.Θ (D.𝔓.σ e))
  /-- the other free punctures are free punctures of `α`, up to trivial cylinders -/
  free : ∀ b, ∀ ζ ∈ (β b).data.neg ∪ (β b).data.pos, (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∉ D.𝔓.A → ∃ x ∈ α.data.neg ∪ α.data.pos, CylJoined α.data (D.Θ ⟨b, ζ⟩) x
  /-- every free puncture of `α` is joined to one of these, or, if it lies on a chain which consists of trivial cylinders only, to the free puncture at the other end of the chain -/
  exists_free : ∀ x ∈ α.data.neg ∪ α.data.pos, (∃ b, ∃ ζ ∈ (β b).data.neg ∪ (β b).data.pos, (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∉ D.𝔓.A ∧ CylJoined α.data (D.Θ ⟨b, ζ⟩) x) ∨
    ∃ x' ∈ α.data.neg ∪ α.data.pos, x' ≠ x ∧ CylJoined α.data x x'
  mark : ∀ x, x ∈ α.data.mark ↔ ∃ b, ∃ y ∈ (β b).data.mark, D.Θ ⟨b, y⟩ = x
  node : ∀ b y y', s(y, y') ∈ (β b).dom.nodes → s(D.Θ ⟨b, y⟩, D.Θ ⟨b, y'⟩) ∈ α.dom.nodes
  exists_node : ∀ x x', α.data.IsNode x x' → ∃ b y y', s(y, y') ∈ (β b).dom.nodes ∧ D.Θ ⟨b, y⟩ = x ∧ D.Θ ⟨b, y'⟩ = x'

/-- The decomposition of a building without free punctures into itself is exact. -/
theorem Decomposition.single_isExact (ρ : EndStraightening H) (L : ℝ) (d : DiscFam δ) (α : Building H 3 (δ.δ 0).δ) (h0 : α.data.neg ∪ α.data.pos = ∅) (N : ∀ _ : Unit, ∀ x : α.dom.S, Set (CoordAt α.dom x)) :
    (Decomposition.single ρ L d α h0).IsExact N where
  coord e h := by
    have h1 : e.2 ∈ α.data.neg ∪ α.data.pos := h
    rw [h0] at h1; exact h1.elim
  long _ h := h.elim
  clean e h := by
    have h1 : e.2 ∈ α.data.neg ∪ α.data.pos := h
    rw [h0] at h1; exact h1.elim
  exists_free x h := Or.inl ⟨(), x, h, fun h => h.elim, .refl⟩
  joined _ h := h.elim
  free _ ζ h _ := ⟨ζ, h, .refl⟩
  mark x := ⟨fun h => ⟨(), x, h, rfl⟩, fun ⟨_, _, h, e⟩ => e ▸ h⟩
  node _ _ _ h := h
  exists_node x x' h := ⟨(), x, x', h.1, rfl, rfl⟩

/-! ## 3. Coordinates on the trivial cylinders -/

/-- **The coordinate `w` of a cylinder** at the puncture `x`: a holomorphic coordinate which is a bijection of the component of `x`, without one other puncture, onto `ℂ`. Up to a constant factor there is only one. -/
def IsCylDisc (α : Building H 3 (δ.δ 0).δ) (x : α.dom.S) (D : DiscAt α.dom x) : Prop :=
  ∃ (φ : OpenPartialHomeomorph α.dom.S ℂ) (h : α.dom.IsHolChart φ x), φ.target = univ ∧ (∃ x' ∈ α.data.punct, x' ≠ x ∧ φ.source = connectedComponent x \ {x'}) ∧ D = DiscAt.mk (CoordAt.ofChart h)

/-! ## 4. The formula near a building -/

namespace Perturbation

/-- **A test for maps of the pieces**, in the compact-open topology: for every piece `b` finitely many pairs `(C_i, V_i)` of a compact set `C_i` of the surface `Z_b`, disjoint from the exceptional set `N_b`, and an open set `V_i` of `S` which contains the points belonging to the points of `C_i` under the relation `r_b`. -/
structure NearTest {K : Type} (Z : K → NodedSurface) (S : NodedSurface) (N : ∀ b, Set (Z b).S) (r : ∀ b, (Z b).S → S.S → Prop) where
  m : K → ℕ
  C : ∀ b, Fin (m b) → Set (Z b).S
  V : ∀ b, Fin (m b) → Set S.S
  compact : ∀ b i, IsCompact (C b i)
  off : ∀ b i, ∀ y ∈ C b i, y ∉ N b
  isOpen : ∀ b i, IsOpen (V b i)
  mem : ∀ b i, ∀ y ∈ C b i, ∀ s, r b y s → s ∈ V b i

/-- The empty test. -/
def NearTest.empty {K : Type} (Z : K → NodedSurface) (S : NodedSurface) (N : ∀ b, Set (Z b).S) (r : ∀ b, (Z b).S → S.S → Prop) : NearTest Z S N r :=
  ⟨fun _ => 0, fun _ i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0⟩

section Place

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

/-- **The place of the piece `b` in `p`**, in the charts `X` at `p` and `X_b` at `b`: the point `s` of the surface of `X` belongs to the point `y` of the surface of `X_b`, if `[s] = Φ(Φ_b⁻¹([y]))` at the centres. -/
def pieceRel (b : p.floorPieces) (y : (NodedSurface.sigma (Xb b).Y).S) (s : (NodedSurface.sigma X.Y).S) : Prop :=
  X.pr X.center s = Φ.φ.φ (p.pieceIncl b ((Φb b).φ.symm.φ ((Xb b).pr (Xb b).center y)))

/-- The tests for the charts `X` at `p` and `X_b` at the pieces; the compact sets are disjoint from the punctures and the nodal points. -/
abbrev PieceTest : Type := NearTest (fun b => NodedSurface.sigma (Xb b).Y) (NodedSurface.sigma X.Y) (fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) (pieceRel Φ Φb)

/-- **The decomposition is near the identity** for the test `𝒩`: every point `y` of a set `C_i` of the piece `b`, as a point `[y]` of `β_b`, is mapped by `Θ` to a point `[s]` of the member `x` of `X`, `s ∈ V_i`. So `Θ` is near the inclusions of the pieces in the compact-open topology on the cores. -/
def _root_.SFT.Decomposition.IsNearId {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L d β α) (𝒩 : PieceTest Φ Φb)
    {x : X.Sp 0} {hx : x ∈ X.O} (Ψ₀ : Building.Iso α (X.glued x hx)) {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) : Prop :=
  ∀ b i, ∀ y ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, Ψ₀.φ.φ (D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)⟩) = X.pr x s

end Place

end Perturbation

section Collar

variable [CompactSpace Q] (ρ : EndStraightening H) (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ)

/-- **Decompositions near `p`, near the identity.** For all full charts `X` at `p` and `X_b` at the pieces, with given isomorphisms `Φ`, `Φ_b`, all large scales `σ`, all neighbourhoods `U_b` of the centres, all tests `𝒩` and all large `L`: for every point `x` of `X` near the centre a building `α ≅ Ψ(x)` has an exact
decomposition with the property `G`, at the depth `L`, into buildings `β_b`, isomorphic to members of `X_b` with parameters in `U_b`, and `Θ` is near the inclusions of the pieces on compact parts of the cores, in the sense of `𝒩`; the coordinates are those of `d_b`, normalized in `X_b` with the scale `σ`.
An isomorphism may shift the floors separately, so the decomposition is asked for one representative `α`.

*The isomorphisms `Φ`, `Φ_b` are arbitrary.* If `g` is an automorphism of `p`, then the condition is asked for `Φ` and for `Φ ∘ g`; if `g` maps the piece `b` to another piece `b'`, then the field `d_b` is used at the place of `b` and at the place of `b'`. So with independent data `d_b`, `d_{b'}` for isomorphic pieces the condition cannot be
satisfied in general. It is used only with data which depend on the class of the piece, `d_b = d_{[b]}` (`IsCollar`, `IsCoherent`), and for these it is no restriction. -/
def NearDecompositionId (G : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition ρ L db β α → Prop) : Prop :=
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∃ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), (∀ b, q b ∈ U b) ∧
        ∃ D : Decomposition ρ L db β α, D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ ∧ G D

/-- **`Λ` is given near `p` by the collar formula** `Λ(α, e) = ∏_b Λ_b(β_b, e|_b)`, that is `Λ = Λ^p` near `p`. For isomorphic pieces the data `d_b`, `Λ_b` have to be equal, see `NearDecompositionId`; in `IsCollar` they depend on the class of the piece only. -/
def IsCollarAt [HasProperEmbedding E Q] (Λb : p.floorPieces → FormSpace δ → ℚ≥0) (Λ : FormSpace δ → ℚ≥0) : Prop :=
  NearDecompositionId ρ p db fun {_ _ α} D => ∀ e : α.Forms, D.IsCollarValue Λb e (Λ (formClass α e))

/-- **The field `d` is coherent near `p`**: at a free puncture on a piece `β_b` it is given by `d_b`, and at a free puncture on a trivial cylinder it is the coordinate `w` of the cylinder. For isomorphic pieces the fields `d_b` have to be equal, see `NearDecompositionId`; in `IsCoherent` they depend on the class of the piece only. -/
def IsCoherentAt (d : DiscFam δ) : Prop :=
  NearDecompositionId ρ p db fun {_ _ α} D => D.CarriesDiscs d ∧ ∀ x ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl x → IsCylDisc α x (d α x)

end Collar

end SFT

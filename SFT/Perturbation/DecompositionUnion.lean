import SFT.Perturbation.DecompositionUnionChain
import SFT.Perturbation.DecompositionValue

/-!
# The union of decompositions of the pieces, 2: the decomposition

Blueprint for the consistent perturbations, D1.11. Fish–Hofer, arXiv 1808.07147, §18.3.

Every piece `α_c` of a building `α` is decomposed into buildings `β_{c,b}`, straightened at the depth `L`. Then `α` is decomposed into all the `β_{c,b}`.

* `PieceDecs`: exact decompositions of the pieces, at one depth `L`, with a common radius.
* `PieceDecs.isEndGluing`: the gluings of the pieces together are a gluing onto the part of `α` off the trivial cylinders. The new pairs, with the constant `0`, are the ends at punctures which are joined by a chain of interfaces and trivial cylinders.
* **`PieceDecs.union`**, **`PieceDecs.union_isExact`**: the decomposition of `α`, and it is exact.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation
open NestedPair (Pt ix ix_injective inner)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- An open holomorphic embedding intertwines the complex structures. -/
theorem NodedSurface.IsEmb.intertwines {X Y : NodedSurface} {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) (y : Y.S) : Intertwines Y.j X.j ι y :=
  ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι y, (h.mdiff y).hasMFDerivAt, h.holo y⟩

/-- **Exact decompositions of the pieces of `α`**, at the depth `L`. -/
structure PieceDecs (ρ : EndStraightening H) (L : ℝ) (α : Building H 3 (δ.δ 0).δ) [α.Partition] {K : α.floorPieces → Type} (d : ∀ c, K c → DiscFam δ) (β : ∀ c, K c → Building H 3 (δ.δ 0).δ) where
  inn : ∀ c, Decomposition ρ L (d c) (β c) (α.piece c)
  Ninn : ∀ c b, ∀ x : (β c b).dom.S, Set (CoordAt (β c b).dom x)
  inn_exact : ∀ c, (inn c).IsExact (Ninn c)
  hρ : IsStraightening ρ
  hL : 0 < L
  /-- a common radius -/
  r : ℝ
  r_pos : 0 < r
  r_lt : r < 1
  inn_le : ∀ c, (inn c).r ≤ r

/-- Exact decompositions of the pieces have a common radius. -/
theorem PieceDecs.exists_of {ρ : EndStraightening H} {L : ℝ} {α : Building H 3 (δ.δ 0).δ} [α.Partition] {K : α.floorPieces → Type} {d : ∀ c, K c → DiscFam δ} {β : ∀ c, K c → Building H 3 (δ.δ 0).δ} (D : ∀ c, Decomposition ρ L (d c) (β c) (α.piece c))
    {N : ∀ c b, ∀ x : (β c b).dom.S, Set (CoordAt (β c b).dom x)} (hD : ∀ c, (D c).IsExact (N c)) (hρ : IsStraightening ρ) (hL : 0 < L) : ∃ P : PieceDecs ρ L α d β, P.inn = D ∧ P.Ninn = N := by
  obtain ⟨r, h1, h2⟩ := Set.exists_max_image (insert (1 / 2 : ℝ) (range fun c => (D c).r)) id ((finite_range _).insert _) (insert_nonempty _ _)
  have h3 : 0 < r ∧ r < 1 := by
    rcases h1 with rfl | ⟨c, rfl⟩
    · norm_num
    · exact ⟨(D c).r_pos, (D c).r_lt⟩
  exact ⟨⟨D, N, hD, hρ, hL, r, h3.1, h3.2, fun c => h2 _ (Or.inr ⟨c, rfl⟩)⟩, rfl, rfl⟩

variable [HasProperEmbedding E Q]

namespace PieceDecs

variable {ρ : EndStraightening H} {L : ℝ} {α : Building H 3 (δ.δ 0).δ} [α.Partition] {K : α.floorPieces → Type} {d : ∀ c, K c → DiscFam δ} {β : ∀ c, K c → Building H 3 (δ.δ 0).δ} (P : PieceDecs ρ L α d β)

/-! ## 1. The pieces of `α` -/

section Pieces

variable (α) in
theorem not_iface (c : α.floorPieces) (x x' : (α.piece c).dom.S) : ¬ (α.piece c).data.IsIface x x' := fun h => by
  have h1 := (α.piece c).isBuilding.floor_le x'
  have h2 : (α.piece c).data.top = 0 := Building.top_pieceBuilding _ _ c
  have h3 := h.2
  omega

theorem cylJoined_eq {c : α.floorPieces} {x x' : (α.piece c).dom.S} (h : CylJoined (α.piece c).data x x') : x = x' := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    rcases h with (h | h) | h | h
    · exact absurd h (not_iface α _ _ _)
    · exact absurd h (not_iface α _ _ _)
    · exact absurd h.2.2.2 (Building.not_isTrivialCyl_piece _ _)
    · exact absurd h.2.2.2 (Building.not_isTrivialCyl_piece _ _)

/-- The punctures of a piece are free. -/
theorem mem_free_piece {c : α.floorPieces} {x : (α.piece c).dom.S} : x ∈ (α.piece c).data.punct ↔ x ∈ (α.piece c).data.neg ∪ (α.piece c).data.pos :=
  ⟨fun h => BuildingData.mem_free_of h fun _ h => h.elim (not_iface α _ _ _) (not_iface α _ _ _), fun h => h.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)⟩

theorem not_trivial_incl (c : α.floorPieces) (x : (α.piece c).dom.S) : ¬ α.data.IsTrivialCyl (α.pieceIncl c x) := Building.not_isTrivialCyl_of_mem_pieceSet (α.dom.incl_mem _ x)

theorem exists_incl {x : α.dom.S} (hx : ¬ α.data.IsTrivialCyl x) : ∃ (c : α.floorPieces) (y : (α.piece c).dom.S), α.pieceIncl c y = x := by
  obtain ⟨c, hc⟩ := Building.exists_pieceSet hx
  have h1 : x ∈ range (α.pieceIncl c) := (α.dom.range_incl _).superset hc
  exact ⟨c, h1⟩

/-- The pieces are disjoint. -/
theorem incl_eq {c c' : α.floorPieces} {x : (α.piece c).dom.S} {x' : (α.piece c').dom.S} (h : α.pieceIncl c x = α.pieceIncl c' x') : (⟨c, x⟩ : Σ c : α.floorPieces, (α.piece c).dom.S) = ⟨c', x'⟩ := by
  by_cases hc : c = c'
  · subst hc
    exact congrArg (Sigma.mk c) ((α.agree_piece c).emb.injective h)
  · have h1 : α.pieceIncl c x ∈ Building.pieceSet c := α.dom.incl_mem _ x
    have h2 : α.pieceIncl c' x' ∈ Building.pieceSet c' := α.dom.incl_mem _ x'
    exact absurd (h ▸ h2) (disjoint_left.1 (Building.pieceSet_disjoint hc) h1)

end Pieces

/-! ## 2. The gluings of the pieces together -/

/-- The coordinates. -/
def φ (e : Pt β) : OpenPartialHomeomorph (NestedPair.piece β e.1).dom.S ℂ := (P.inn e.1.1).φ (inner e)

/-- The gluing of `α_c`, continued to the common radius. -/
def Θc (c : α.floorPieces) : (Σ b, (β c b).dom.S) → (α.piece c).dom.S := deepMap (P.inn c).𝔓 (endDiscs (P.inn c).φ) (P.inn c).r (P.inn c).Θ

def π (p : Pt β) : Σ c : α.floorPieces, (α.piece c).dom.S := ⟨p.1.1, P.Θc p.1.1 (inner p)⟩

/-- The map to `α`. -/
def Θ (p : Pt β) : α.dom.S := α.pieceIncl p.1.1 (P.Θc p.1.1 (inner p))

/-- The pairs in the pieces. -/
def pin : EndPairs (Pt β) := ⟨{e | inner e ∈ (P.inn e.1.1).𝔓.A}, fun e => ix e.1.1 ((P.inn e.1.1).𝔓.σ (inner e)), fun e => (P.inn e.1.1).𝔓.c (inner e)⟩

theorem endDiscs_ix (c : α.floorPieces) (e : Σ b, (β c b).dom.S) : (endDiscs P.φ).D (ix c e) = ix c '' (endDiscs (P.inn c).φ).D e := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨e.1, x⟩, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem mem_disc_iff {c : α.floorPieces} {e p : Σ b, (β c b).dom.S} : (ix c p : Pt β) ∈ (endDiscs P.φ).D (ix c e) ↔ p ∈ (endDiscs (P.inn c).φ).D e := by
  rw [endDiscs_ix]
  exact (ix_injective c).mem_set_image

theorem endDiscs_h_ix (c : α.floorPieces) (e p : Σ b, (β c b).dom.S) : (endDiscs P.φ).h (ix c e) (ix c p) = (endDiscs (P.inn c).φ).h e p := by
  obtain ⟨b, x⟩ := e
  obtain ⟨b', x'⟩ := p
  by_cases h : b' = b
  · subst h
    exact (Perturbation.endDiscs_h P.φ (ix c ⟨b', x⟩) x').trans (Perturbation.endDiscs_h (P.inn c).φ ⟨b', x⟩ x').symm
  · have h' : (⟨c, b'⟩ : Σ c, K c) ≠ ⟨c, b⟩ := fun h1 => h (eq_of_heq (Sigma.mk.inj h1).2)
    rw [show (endDiscs P.φ).h (ix c ⟨b, x⟩) (ix c ⟨b', x'⟩) = 0 from dif_neg h', show (endDiscs (P.inn c).φ).h ⟨b, x⟩ ⟨b', x'⟩ = 0 from dif_neg h]

theorem isDiscs : (endDiscs P.φ).IsDiscs univ (freeEnds (NestedPair.piece β)) := by
  have h : ∀ c, _ := fun c => (P.inn c).discs
  have key : ∀ e p : Pt β, p ∈ (endDiscs P.φ).D e → ∃ (c : α.floorPieces) (e' p' : Σ b, (β c b).dom.S), e = ix c e' ∧ p = ix c p' ∧ p' ∈ (endDiscs (P.inn c).φ).D e' := by
    rintro ⟨⟨c, b⟩, x⟩ p hp
    rw [show (⟨⟨c, b⟩, x⟩ : Pt β) = ix c ⟨b, x⟩ from rfl, endDiscs_ix] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    exact ⟨c, ⟨b, x⟩, p', rfl, rfl, hp'⟩
  refine ⟨fun _ _ => subset_univ _, fun e he p hp => ?_, fun e he z hz => ?_, fun e he p hp q hq hpq => ?_, fun e he e' he' p hp hp' => ?_⟩
  · obtain ⟨c, e, p, rfl, rfl, h1⟩ := key e p hp
    rw [endDiscs_h_ix P c e p]; exact (h c).lt e he p h1
  · obtain ⟨p, hp, h1⟩ := (h e.1.1).onto (inner e) he z hz
    exact ⟨ix e.1.1 p, (P.mem_disc_iff (e := inner e)).2 hp, (P.endDiscs_h_ix _ (inner e) p).trans h1⟩
  · obtain ⟨c, e, p, rfl, rfl, h1⟩ := key e p hp
    rw [endDiscs_ix] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    rw [endDiscs_h_ix P c e p, endDiscs_h_ix P c e q] at hpq
    rw [(h c).inj e he h1 hq hpq]
  · obtain ⟨c, e, p, rfl, rfl, h1⟩ := key e p hp
    obtain ⟨c', e', p', rfl, h2, h3⟩ := key e' _ hp'
    obtain rfl : c = c' := congrArg (fun p : Pt β => p.1.1) h2
    obtain rfl := ix_injective _ h2
    rw [(h c).disj e he e' he' p h1 h3]

theorem inn_R (c : α.floorPieces) : (P.inn c).R = univ := eq_univ_of_forall fun x => by
  by_contra h
  exact Building.not_isTrivialCyl_piece c x ((P.inn c).rest x h)

theorem pin_sub : P.pin.A ⊆ freeEnds (NestedPair.piece β) := fun e he => (P.inn e.1.1).ends he

/-- A free puncture lies in its disc. -/
theorem self_mem_disc {e : Pt β} (he : e ∈ freeEnds (NestedPair.piece β)) : e ∈ (endDiscs P.φ).D e ∧ (endDiscs P.φ).h e e = 0 := by
  obtain ⟨h1, -⟩ := (P.inn e.1.1).isDisc (inner e) he
  have h2 : P.φ e e.2 = 0 := h1.2.1
  exact ⟨mem_endDiscs.2 ⟨h1.1, by rw [h2, norm_zero]; exact one_pos⟩, (Perturbation.endDiscs_h P.φ e e.2).trans h2⟩

theorem eq_of_mem_disc {e e' : Pt β} (he : e ∈ freeEnds (NestedPair.piece β)) (he' : e' ∈ freeEnds (NestedPair.piece β)) (h : e ∈ (endDiscs P.φ).D e') : e = e' :=
  P.isDiscs.disj e he e' he' e (P.self_mem_disc he).1 h

/-- Off the discs the gluing is not changed. -/
theorem Θc_of_notMem {p : Pt β} (h : ∀ e ∈ P.pin.A, p ∉ (endDiscs P.φ).D e) : P.Θc p.1.1 (inner p) = (P.inn p.1.1).Θ (inner p) :=
  IsEndGluing.deepMap_of_notMem fun e he hp => h (ix p.1.1 e) he (P.mem_disc_iff.2 hp)

/-- **The gluings of the pieces together.** -/
theorem gluing_inn : IsEndGluing P.r univ (endDiscs P.φ) P.pin P.π univ := by
  have h : ∀ c, IsEndGluing P.r univ (endDiscs (P.inn c).φ) (P.inn c).𝔓 (P.Θc c) univ := fun c => by
    have := (P.inn c).gluing.enlarge (P.inn c).r_pos (P.inn_le c) P.r_lt.le
    rwa [P.inn_R c] at this
  refine IsEndGluing.sigma (M := fun c b => (β c b).dom.S) h (fun _ _ => Iff.rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun c e _ => P.endDiscs_ix c e) fun c e _ p => P.endDiscs_h_ix c e p

theorem Θ_eq_iff {p q : Pt β} : P.Θ p = P.Θ q ↔ P.π p = P.π q := ⟨incl_eq, fun h => congrArg (fun t : Σ c : α.floorPieces, (α.piece c).dom.S => α.pieceIncl t.1 t.2) h⟩

/-! ## 3. The ends at the punctures of the pieces -/

/-- The free punctures which are not in a pair of a piece. -/
def F : Set (Pt β) := freeEnds (NestedPair.piece β) \ P.pin.A

variable {P}

theorem F_notMem {e p : Pt β} (he : e ∈ P.F) (hp : p ∈ (endDiscs P.φ).D e) : ∀ e' ∈ P.pin.A, p ∉ (endDiscs P.φ).D e' := fun e' he' hp' =>
  he.2 (P.isDiscs.disj e he.1 e' (P.pin_sub he') p hp hp' ▸ he')

theorem F_dom {e p : Pt β} (he : e ∈ P.F) (hp : p ∈ (endDiscs P.φ).D e) : p ∈ P.pin.dom (endDiscs P.φ) P.r univ := ⟨mem_univ _, fun e' he' _ hp' => absurd hp' (F_notMem he hp e' he')⟩

theorem Θ_F {e : Pt β} (he : e ∈ P.F) : P.Θ e = α.pieceIncl e.1.1 ((P.inn e.1.1).Θ (inner e)) := congrArg (α.pieceIncl e.1.1) (P.Θc_of_notMem (F_notMem he (P.self_mem_disc he.1).1))

theorem not_trivial_Θ (p : Pt β) : ¬ α.data.IsTrivialCyl (P.Θ p) := not_trivial_incl _ _

/-- The ends in `F` lie at punctures of `α`. -/
theorem Θ_mem {e : Pt β} (he : e ∈ P.F) : P.Θ e ∈ α.data.punct := by
  obtain ⟨x, hx, h⟩ := (P.inn_exact e.1.1).free (inner e).1 (inner e).2 he.1 he.2
  rw [Θ_F he, (α.agree_piece _).punct, mem_free_piece]
  have h2 : (P.inn e.1.1).Θ (inner e) = x := cylJoined_eq h
  rw [h2]; exact hx

theorem Θ_injOn : InjOn P.Θ P.F := fun e he e' he' h => by
  rcases (P.gluing_inn.eq_iff e (F_dom he (P.self_mem_disc he.1).1) e' (F_dom he' (P.self_mem_disc he'.1).1)).1 (P.Θ_eq_iff.1 h) with h | ⟨e₂, he₂, h1⟩
  · exact h
  · exact absurd h1.2.1.1 (F_notMem he (P.self_mem_disc he.1).1 _ he₂)

/-- Every puncture off the trivial cylinders is the place of an end in `F`. -/
theorem exists_F {x : α.dom.S} (hx : x ∈ α.data.punct) (ht : ¬ α.data.IsTrivialCyl x) : ∃ e ∈ P.F, P.Θ e = x := by
  obtain ⟨c, y, rfl⟩ := exists_incl ht
  have hy := mem_free_piece.1 (((α.agree_piece c).punct y).1 hx)
  rcases (P.inn_exact c).exists_free y hy with ⟨b, ζ, hζ, h1, h2⟩ | ⟨x', -, h1, h2⟩
  · have h3 : (ix c ⟨b, ζ⟩ : Pt β) ∈ P.F := ⟨hζ, h1⟩
    exact ⟨_, h3, (Θ_F h3).trans (congrArg (α.pieceIncl c) (cylJoined_eq h2))⟩
  · exact absurd (cylJoined_eq h2).symm h1

/-! ## 4. The new pairs -/

variable (P)

/-- The ends which are joined to another end by a chain. -/
def B : Set (Pt β) := {e | e ∈ P.F ∧ ∃ e' ∈ P.F, e' ≠ e ∧ CylJoined α.data (P.Θ e) (P.Θ e')}

open Classical in
/-- The partner. -/
def τ (e : Pt β) : Pt β := if h : ∃ e' ∈ P.F, e' ≠ e ∧ CylJoined α.data (P.Θ e) (P.Θ e') then h.choose else e

open Classical in
/-- **All the pairs**: the pairs of the pieces, and the pairs of the ends which are joined by a chain, with the constant `0`. -/
def pairs : EndPairs (Pt β) := ⟨P.pin.A ∪ P.B, fun e => if e ∈ P.pin.A then P.pin.σ e else P.τ e, fun e => if e ∈ P.pin.A then P.pin.c e else 0⟩

variable {P}

theorem τ_spec {e : Pt β} (he : e ∈ P.B) : P.τ e ∈ P.F ∧ P.τ e ≠ e ∧ CylJoined α.data (P.Θ e) (P.Θ (P.τ e)) := by
  rw [τ, dif_pos he.2]
  exact he.2.choose_spec

theorem τ_mem {e : Pt β} (he : e ∈ P.B) : P.τ e ∈ P.B := by
  obtain ⟨h1, h2, h3⟩ := τ_spec he
  exact ⟨h1, e, he.1, h2.symm, h3.symm⟩

theorem τ_τ {e : Pt β} (he : e ∈ P.B) : P.τ (P.τ e) = e := by
  obtain ⟨h1, h2, h3⟩ := τ_spec he
  obtain ⟨h4, h5, h6⟩ := τ_spec (τ_mem he)
  refine Θ_injOn h4 he.1 ?_
  exact CylJoined.eq α.isBuilding (not_trivial_Θ (P.τ e)) (not_trivial_Θ _) (not_trivial_Θ e) h6 h3.symm (fun h => h5 (Θ_injOn h4 h1 h)) fun h => h2 (Θ_injOn he.1 h1 h).symm

theorem B_notMem {e : Pt β} (he : e ∈ P.B) : e ∉ P.pin.A := he.1.2

theorem pairs_σ_pin {e : Pt β} (he : e ∈ P.pin.A) : P.pairs.σ e = P.pin.σ e := if_pos he
theorem pairs_c_pin {e : Pt β} (he : e ∈ P.pin.A) : P.pairs.c e = P.pin.c e := if_pos he
theorem pairs_σ_B {e : Pt β} (he : e ∈ P.B) : P.pairs.σ e = P.τ e := if_neg (B_notMem he)
theorem pairs_c_B {e : Pt β} (he : e ∈ P.B) : P.pairs.c e = 0 := if_neg (B_notMem he)

theorem pairs_sub : P.pairs.A ⊆ freeEnds (NestedPair.piece β) := union_subset P.pin_sub fun _ he => he.1.1

/-- The new pairs do not change the domain. -/
theorem dom_eq : P.pairs.dom (endDiscs P.φ) P.r univ = P.pin.dom (endDiscs P.φ) P.r univ := by
  ext p
  constructor
  · refine fun h => ⟨mem_univ _, fun e he hc hp => ?_⟩
    have h1 := h.2 e (Or.inl he) (by rw [pairs_c_pin he]; exact hc) hp
    rwa [pairs_c_pin he] at h1
  · refine fun h => ⟨mem_univ _, fun e he hc hp => ?_⟩
    rcases he with he | he
    · rw [pairs_c_pin he] at hc ⊢; exact h.2 e he hc hp
    · exact absurd (pairs_c_B he) hc

theorem isPairing : P.pairs.IsPairing P.r := by
  have h := P.gluing_inn.pairs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro e (he | he)
  · rw [pairs_σ_pin he]; exact Or.inl (h.mem e he)
  · rw [pairs_σ_B he]; exact Or.inr (τ_mem he)
  · rw [pairs_σ_pin he, pairs_σ_pin (h.mem e he)]; exact h.invol e he
  · rw [pairs_σ_B he, pairs_σ_B (τ_mem he)]; exact τ_τ he
  · rw [pairs_σ_pin he]; exact h.ne e he
  · rw [pairs_σ_B he]; exact (τ_spec he).2.1
  · rw [pairs_σ_pin he, pairs_c_pin (h.mem e he), pairs_c_pin he]; exact h.c_σ e he
  · rw [pairs_σ_B he, pairs_c_B (τ_mem he), pairs_c_B he]
  · rw [pairs_c_pin he]; exact h.c_lt e he
  · rw [pairs_c_B he, norm_zero]; exact pow_pos P.r_pos 2

theorem isEndGluing : IsEndGluing P.r univ (endDiscs P.φ) P.pairs P.Θ {x | ¬ α.data.IsTrivialCyl x} where
  discs := P.isDiscs.mono pairs_sub
  pairs := isPairing
  onto t := by
    rw [dom_eq]
    constructor
    · intro ht
      obtain ⟨c, y, rfl⟩ := exists_incl ht
      obtain ⟨p, hp, h⟩ := (P.gluing_inn.onto ⟨c, y⟩).1 (mem_univ _)
      exact ⟨p, hp, congrArg (fun t : Σ c : α.floorPieces, (α.piece c).dom.S => α.pieceIncl t.1 t.2) h⟩
    · rintro ⟨p, -, rfl⟩
      exact not_trivial_Θ p
  eq_iff p hp q hq := by
    rw [dom_eq] at hp hq
    rw [Θ_eq_iff, P.gluing_inn.eq_iff p hp q hq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨e, he, h1, h2, h3, h4⟩
      refine ⟨e, Or.inl he, ?_⟩
      rw [EndPairs.Rel, pairs_c_pin he, pairs_σ_pin he]
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨e, he | he, h⟩
      · rw [EndPairs.Rel, pairs_c_pin he, pairs_σ_pin he] at h
        exact ⟨e, he, h⟩
      · exact absurd (pairs_c_B he) h.1

/-! ## 5. The maps -/

/-- A point of depth `≤ L + 3` in the disc at an end. -/
theorem polar_mem {e : Pt β} (he : e ∈ freeEnds (NestedPair.piece β)) {z : ℝ × ℝ} (h0 : 0 < z.1) (hz : z.1 ≤ L + 3) :
    P.Θ ⟨e.1, (NestedPair.piece β e.1).dom.polar (P.φ e) z⟩ = α.pieceIncl e.1.1 ((P.inn e.1.1).Θ (inner ⟨e.1, (NestedPair.piece β e.1).dom.polar (P.φ e) z⟩)) := by
  have hL := P.hL
  have h1 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  obtain ⟨h2, h3⟩ := symm_mem_endDiscs P.isDiscs he h1
  have h4 : Real.exp (-2 * Real.pi * (L + 4)) ≤ ‖expPolar z‖ := by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  refine congrArg (α.pieceIncl e.1.1) (IsEndGluing.deepMap_of_dom (U := univ) ⟨mem_univ _, fun e' he' _ hp => ?_⟩)
  have h5 : (⟨e.1, (NestedPair.piece β e.1).dom.polar (P.φ e) z⟩ : Pt β) ∈ (endDiscs P.φ).D (ix e.1.1 e') := P.mem_disc_iff.2 hp
  have h6 : e = ix e.1.1 e' := P.isDiscs.disj e he _ ((P.inn e.1.1).ends he') _ h2 h5
  have h7 : inner e = e' := ix_injective (β := β) e.1.1 h6
  subst h7
  have h8 : (endDiscs (P.inn e.1.1).φ).h (inner e) (inner ⟨e.1, (NestedPair.piece β e.1).dom.polar (P.φ e) z⟩) = expPolar z :=
    (P.endDiscs_h_ix e.1.1 (inner e) (inner ⟨e.1, (NestedPair.piece β e.1).dom.polar (P.φ e) z⟩)).symm.trans h3
  rw [h8]
  exact ((P.inn_exact e.1.1).long_aux hL he').1.trans_le (mul_le_mul_of_nonneg_left h4 (P.inn e.1.1).r_pos.le)

variable [∀ c, Finite (K c)]

/-- **The gluings of the pieces are holomorphic.** -/
theorem hol_Θ {i : Σ c, K c} {x : (NestedPair.piece β i).dom.S} (h : (⟨i, x⟩ : Pt β) ∈ P.pin.dom (endDiscs P.φ) P.r univ) : Intertwines (NestedPair.piece β i).dom.j α.dom.j (fun x => P.Θ ⟨i, x⟩) x := by
  obtain ⟨c, b⟩ := i
  have h1 : Intertwines (β c b).dom.j (α.piece c).dom.j (fun x => P.Θc c ⟨b, x⟩) x := by
    refine intertwines_deepMap (π := id) (W := univ) (ε := id) (P.inn c).gluing (P.inn c).r_pos (P.inn c).r_lt P.r_lt.le (P.inn c).gluing.discs ((finite_freeEnds (β c)).subset (P.inn c).ends) (fun e he => ((P.inn c).isDisc e ((P.inn c).ends he)).choose)
      isOpen_univ (fun _ _ => mem_univ _) (fun _ _ => subset_univ _) (fun e he => ⟨he, (P.inn c).gluing.pairs.mem e he, rfl⟩) (fun e he => ⟨e, he, rfl⟩) (fun e he p hp => ⟨hp, rfl⟩) (fun _ _ _ _ hp => hp) (fun i y _ hy => (P.inn c).hol i y hy) (mem_univ _) ?_
    refine ⟨mem_univ _, fun e he hce hp => ?_⟩
    have := h.2 (ix c e) he hce (P.mem_disc_iff.2 hp)
    rwa [show (⟨⟨c, b⟩, x⟩ : Pt β) = ix c ⟨b, x⟩ from rfl, P.endDiscs_h_ix c e _] at this
  exact Intertwines.comp (θ := fun x => P.Θc c ⟨b, x⟩) ((α.agree_piece c).emb.intertwines _) h1

variable (P)

/-- **The union**: the decomposition of `α` into the buildings `β_{c,b}`, at the depth `L`. -/
def union : Decomposition ρ L (fun i : Σ c, K c => d i.1 i.2) (NestedPair.piece β) α where
  r := P.r
  r_pos := P.r_pos
  r_lt := P.r_lt
  φ := P.φ
  𝔓 := P.pairs
  Θ := P.Θ
  R := {x | ¬ α.data.IsTrivialCyl x}
  ends := pairs_sub
  discs := P.isDiscs
  isDisc e he := (P.inn e.1.1).isDisc (inner e) he
  gluing := isEndGluing
  rest x h := not_not.1 h
  hol i x h := hol_Θ (P := P) (i := i) (x := x) (by rw [← dom_eq]; exact h)
  free i ζ hζ h := Θ_mem (P := P) (e := ⟨i, ζ⟩) ⟨hζ, fun h2 => h (Or.inl h2)⟩
  c i := (P.inn i.1).c i.2
  map i x hx h := by
    obtain ⟨h2, h3⟩ := (P.inn i.1).map i.2 x hx fun e he hp => h (ix i.1 e) he (P.mem_disc_iff.2 hp)
    have h4 : P.Θ ⟨i, x⟩ = α.pieceIncl i.1 ((P.inn i.1).Θ ⟨i.2, x⟩) := congrArg (α.pieceIncl i.1) (P.Θc_of_notMem (p := ⟨i, x⟩) fun e he => h e (P.pin_sub he))
    rw [h4]
    exact ⟨h2.trans ((α.agree_piece i.1).u _), h3.trans (congrArg (· + (P.inn i.1).c i.2) ((α.agree_piece i.1).a _))⟩
  map_end e he s t hs := by
    refine ((P.inn e.1.1).map_end (inner e) he s t hs).trans ?_
    refine P.hρ.congr _ _ _ _ _ P.hL (fun z h0 hz => ?_) (s, t) hs
    have h1 := P.polar_mem he h0 hz
    refine Prod.ext ?_ ?_
    · exact congrArg (· + (P.inn e.1.1).c e.1.2) (((α.agree_piece e.1.1).a _).trans (congrArg α.data.a h1).symm)
    · exact ((α.agree_piece e.1.1).u _).trans (congrArg α.data.u h1).symm

/-! ## 6. Exactness -/

variable {P}

/-- A marked or nodal point of a building lies in no disc. -/
theorem notMem_disc {i : Σ c, K c} {z : (NestedPair.piece β i).dom.S} (hz : z ∈ (NestedPair.piece β i).data.mark ∪ (NestedPair.piece β i).dom.nodalPts) : ∀ e ∈ freeEnds (NestedPair.piece β), (⟨i, z⟩ : Pt β) ∉ (endDiscs P.φ).D e := by
  intro e he hp
  obtain ⟨x, h1, -⟩ := exists_of_mem_endDiscs hp
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
  obtain rfl := eq_of_heq h1
  have hsp : z ∈ (NestedPair.piece β e.1).data.special := hz.elim (fun h => Or.inl (Or.inl (Or.inr h))) Or.inr
  have h2 : z = e.2 := (P.inn_exact e.1.1).clean (inner e) he z hsp ((P.mem_disc_iff (e := inner e) (p := ⟨e.1.2, z⟩)).1 hp)
  have hB := (NestedPair.piece β e.1).isBuilding
  rw [h2] at hz
  rcases hz with hz | hz
  · rcases he with he | he
    · exact disjoint_left.1 hB.neg_mark he hz
    · exact disjoint_left.1 hB.mark_pos hz he
  · exact disjoint_left.1 hB.free_nodal (he.elim (fun h => Or.inl (Or.inl h)) Or.inr) hz

theorem Θ_special {i : Σ c, K c} {z : (NestedPair.piece β i).dom.S} (hz : z ∈ (NestedPair.piece β i).data.mark ∪ (NestedPair.piece β i).dom.nodalPts) : P.Θ ⟨i, z⟩ = α.pieceIncl i.1 ((P.inn i.1).Θ ⟨i.2, z⟩) :=
  congrArg (α.pieceIncl i.1) (P.Θc_of_notMem (p := ⟨i, z⟩) fun e he => notMem_disc hz e (P.pin_sub he))

/-- **The pairs of the pieces are glued**: a piece has no interfaces. -/
theorem pin_c_ne {e : Pt β} (he : e ∈ P.pin.A) : P.pin.c e ≠ 0 := by
  intro h0
  have hG := (P.inn e.1.1).gluing
  have he1 : inner e ∈ (P.inn e.1.1).𝔓.A := he
  have hσ := hG.pairs.mem _ he1
  have hd : ∀ e' ∈ (P.inn e.1.1).𝔓.A, (P.inn e.1.1).𝔓.c e' = 0 → e' ∈ (P.inn e.1.1).𝔓.dom (endDiscs (P.inn e.1.1).φ) (P.inn e.1.1).r univ ∧ ∀ e₂ ∈ (P.inn e.1.1).𝔓.A, (P.inn e.1.1).𝔓.c e₂ ≠ 0 → e' ∉ (endDiscs (P.inn e.1.1).φ).D e₂ := fun e' he' h1 => by
    have h2 : ∀ e₂ ∈ (P.inn e.1.1).𝔓.A, (P.inn e.1.1).𝔓.c e₂ ≠ 0 → e' ∉ (endDiscs (P.inn e.1.1).φ).D e₂ := fun e₂ he₂ hc hp => by
      have h3 := P.eq_of_mem_disc (e := ix e.1.1 e') (e' := ix e.1.1 e₂) ((P.inn _).ends he') ((P.inn _).ends he₂) (P.mem_disc_iff.2 hp)
      obtain rfl := ix_injective _ h3
      exact hc h1
    exact ⟨⟨mem_univ _, fun e₂ he₂ hc hp => absurd hp (h2 e₂ he₂ hc)⟩, h2⟩
  have h1 := cylJoined_eq ((P.inn_exact e.1.1).joined _ he1 h0)
  rcases (hG.eq_iff _ (hd _ he1 h0).1 _ (hd _ hσ ((hG.pairs.c_σ _ he1).trans h0)).1).1 h1 with h2 | ⟨e₂, he₂, h2, h3, -⟩
  · exact hG.pairs.ne _ he1 h2.symm
  · exact (hd _ he1 h0).2 e₂ he₂ h2 h3.1

/-- A marked point does not lie on a trivial cylinder. -/
theorem not_trivial_mark {x : α.dom.S} (hx : x ∈ α.data.mark) : ¬ α.data.IsTrivialCyl x := by
  rintro ⟨-, z, hz, z', hz', -, h1, -⟩
  have h2 : x ∈ ({z, z'} : Set α.dom.S) := h1 ▸ ⟨Or.inl (Or.inl (Or.inr hx)), mem_connectedComponent⟩
  refine disjoint_left.1 α.isBuilding.disjoint_mark_punct hx ?_
  rcases h2 with rfl | rfl
  exacts [Or.inl hz, Or.inr hz']

/-- **The union is exact**, for the coordinates of the decompositions of the pieces. -/
theorem union_isExact : P.union.IsExact fun i => P.Ninn i.1 i.2 where
  coord e he := (P.inn_exact e.1.1).coord (inner e) he
  long e he := by
    have h0 := Real.exp_pos (-2 * Real.pi * (L + 4))
    rcases he with he | he
    · have h1 := (P.inn_exact e.1.1).long (inner e) he
      have h2 : P.union.𝔓.c e = (P.inn e.1.1).𝔓.c (inner e) := pairs_c_pin he
      rw [h2]
      exact h1.trans_le (pow_le_pow_left₀ (mul_nonneg (P.inn e.1.1).r_pos.le h0.le) (mul_le_mul_of_nonneg_right (P.inn_le _) h0.le) 2)
    · have h2 : P.union.𝔓.c e = 0 := pairs_c_B he
      rw [h2, norm_zero]
      exact pow_pos (mul_pos P.r_pos h0) 2
  clean e he x hx hp := (P.inn_exact e.1.1).clean (inner e) he x hx ((P.mem_disc_iff (e := inner e) (p := ⟨e.1.2, x⟩)).1 hp)
  joined e he hc := by
    rcases he with he | he
    · exact absurd ((pairs_c_pin he).symm.trans hc) (pin_c_ne he)
    · change CylJoined α.data (P.Θ e) (P.Θ (P.pairs.σ e))
      rw [pairs_σ_B he]; exact (τ_spec he).2.2
  free i ζ hζ h := by
    have h1 : (⟨i, ζ⟩ : Pt β) ∈ P.F := ⟨hζ, fun h2 => h (Or.inl h2)⟩
    rcases α.isBuilding.exists_end_of_not_trivial (Θ_mem h1) (not_trivial_Θ _) with ⟨y, hy, h2, h3, h4⟩ | ⟨y, hy, h4⟩
    · obtain ⟨e, he, rfl⟩ := exists_F (P := P) hy h2
      exact absurd (Or.inr ⟨h1, e, he, fun h5 => h3 (h5 ▸ rfl), h4⟩) h
    · exact ⟨y, hy, h4⟩
  exists_free x hx := by
    rcases α.isBuilding.exists_end_of_free hx with ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩
    · exact Or.inr ⟨y, hy, h1, h2⟩
    · obtain ⟨e, he, rfl⟩ := exists_F (P := P) hy h1
      refine Or.inl ⟨e.1, e.2, he.1, ?_, h2.symm⟩
      rintro (h | ⟨-, e', he', h3, h4⟩)
      · exact he.2 h
      · exact h3 (Θ_injOn he' he (α.isBuilding.joined_free h1 hx (not_trivial_Θ e') h2.symm h4))
  mark x := by
    constructor
    · intro hx
      obtain ⟨c, y, rfl⟩ := exists_incl (not_trivial_mark hx)
      obtain ⟨b, w, hw, rfl⟩ := ((P.inn_exact c).mark y).1 (((α.agree_piece c).mark y).1 hx)
      exact ⟨⟨c, b⟩, w, hw, Θ_special (i := ⟨c, b⟩) (Or.inl hw)⟩
    · rintro ⟨⟨c, b⟩, w, hw, rfl⟩
      change P.Θ ⟨⟨c, b⟩, w⟩ ∈ _
      rw [Θ_special (i := ⟨c, b⟩) (Or.inl hw)]
      exact ((α.agree_piece c).mark _).2 (((P.inn_exact c).mark _).2 ⟨b, w, hw, rfl⟩)
  node i z z' h := by
    change s(P.Θ ⟨i, z⟩, P.Θ ⟨i, z'⟩) ∈ _
    rw [Θ_special (Or.inr ⟨_, h, Sym2.mem_mk_left _ _⟩), Θ_special (Or.inr ⟨_, h, Sym2.mem_mk_right _ _⟩)]
    exact ((α.agree_piece i.1).nodes _ _).2 ((P.inn_exact i.1).node _ _ _ h)
  exists_node x x' h := by
    obtain ⟨c, y, rfl⟩ := exists_incl (α.isBuilding.not_isTrivialCyl_of_isNode h)
    obtain ⟨y', rfl⟩ := (α.agree_piece c).node_mem y x' h
    obtain ⟨b, w, w', h3, rfl, rfl⟩ := (P.inn_exact c).exists_node y y' (((α.agree_piece c).isNode_iff _ _).1 h)
    exact ⟨⟨c, b⟩, w, w', h3, Θ_special (i := ⟨c, b⟩) (Or.inr ⟨_, h3, Sym2.mem_mk_left _ _⟩), Θ_special (i := ⟨c, b⟩) (Or.inr ⟨_, h3, Sym2.mem_mk_right _ _⟩)⟩

end PieceDecs

end SFT

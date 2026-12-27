import SFT.Perturbation.DecompositionForms
import SFT.Perturbation.DecompositionUnique
import SFT.Building.StackIso

/-!
# Decompositions under isomorphisms, and with other names of the pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7.

* **`Decomposition.mapIso`**: an exact decomposition of a building `α` with one floor and without trivial cylinders, followed by an isomorphism `α ≅ α'`. An isomorphism may shift the floors separately, so this is not possible for several floors.
  `mapIso_isExact`, **`mapIso_isCollarValue`**: it is exact, and the collar formula has the same values.
* **`Decomposition.reindex`**: the same decomposition, with the pieces numbered by another set; `reindex_isExact`, **`reindex_isCollarValue`**.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {K : Type}
  {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}

/-- **A building with one floor and without trivial cylinders.** -/
structure Building.IsPlain (α : Building H 3 (δ.δ 0).δ) : Prop where
  top : α.data.top = 0
  not_cyl : ∀ x, ¬ α.data.IsTrivialCyl x

namespace Building.IsPlain

theorem not_iface (h : α.IsPlain) (x x' : α.dom.S) : ¬ α.data.IsIface x x' := fun h1 => by
  have h2 := α.isBuilding.floor_le x
  have h3 := α.isBuilding.floor_le x'
  have h4 := h.top
  have h5 := h1.2
  omega

theorem punct (h : α.IsPlain) : α.data.punct = α.data.neg ∪ α.data.pos := by
  ext x
  constructor
  · rintro ((h1 | ⟨_, h1⟩) | (h1 | ⟨_, h1⟩))
    · exact Or.inr h1
    · exact absurd h1 (h.not_iface _ _)
    · exact Or.inl h1
    · exact absurd h1 (h.not_iface _ _)
  · exact fun h1 => h1.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)

theorem floor (h : α.IsPlain) (x : α.dom.S) : α.data.floor x = 0 := Nat.le_zero.1 ((α.isBuilding.floor_le x).trans_eq h.top)

theorem cylJoined_eq (h : α.IsPlain) {x x' : α.dom.S} (h' : CylJoined α.data x x') : x = x' := by
  induction h' with
  | refl => rfl
  | tail _ h1 ih =>
    rcases h1 with (h1 | h1) | h1 | h1
    · exact absurd h1 (h.not_iface _ _)
    · exact absurd h1 (h.not_iface _ _)
    · exact absurd h1.2.2.2 (h.not_cyl _)
    · exact absurd h1.2.2.2 (h.not_cyl _)

theorem iso (h : α.IsPlain) (f : Building.Iso α α') : α'.IsPlain := ⟨f.top.trans h.top, fun x' hx => by
  obtain ⟨x, rfl⟩ := f.φ.surjective x'
  exact h.not_cyl x ((f.isTrivialCyl le_rfl (δ.δ 0).pos (δ.δ 0).lt x).1 hx)⟩

end Building.IsPlain

namespace Decomposition

variable {D : Decomposition ρ L d β α} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

/-! ## 1. Isomorphisms -/

/-- Points of the pieces which go to a free puncture of `α` are free punctures. -/
theorem IsExact.eq_of_Θ_mem (hD : D.IsExact N) (hα : α.IsPlain) {p : Σ b, (β b).dom.S} (hp : p ∈ D.𝔓.dom (endDiscs D.φ) D.r univ) (h : D.Θ p ∈ α.data.punct) : p ∈ freeEnds β := by
  rw [hα.punct] at h
  rcases hD.exists_free _ h with ⟨b, ζ, hζ, h1, h2⟩ | ⟨x', -, h1, h2⟩
  · have h3 := hα.cylJoined_eq h2
    have h4 : (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∈ freeEnds β := hζ
    have h5 : ∀ e ∈ D.𝔓.A, (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∉ (endDiscs D.φ).D e := fun e he h5 => by
      obtain ⟨hφ, -⟩ := D.isDisc _ h4
      have h6 := D.discs.disj _ h4 e (D.ends he) _ (mem_endDiscs.2 ⟨hφ.1, by rw [hφ.2.1, norm_zero]; exact one_pos⟩) h5
      exact h1 (h6 ▸ he)
    rcases (D.gluing.eq_iff p hp _ ⟨mem_univ _, fun e he _ hpe => absurd hpe (h5 e he)⟩).1 h3.symm with h6 | ⟨e, he, h6⟩
    · exact h6 ▸ h4
    · exact absurd h6.2.2.1.1 (h5 _ (D.gluing.pairs.mem e he))
  · exact absurd (hα.cylJoined_eq h2).symm h1

/-- The shift of an isomorphism on the only floor. -/
def isoShift (f : Building.Iso α α') : ℝ := f.comm_a.choose 0

theorem isoShift_spec (hα : α.IsPlain) (f : Building.Iso α α') {x : α.dom.S} (hx : x ∉ α.data.punct) : α'.data.a (f.φ.φ x) = α.data.a x + isoShift f := by
  rw [f.comm_a.choose_spec x hx, hα.floor]; rfl

variable [Finite K]

/-- **An exact decomposition followed by an isomorphism.** -/
def mapIso (D : Decomposition ρ L d β α) (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hα : α.IsPlain) (f : Building.Iso α α') : Decomposition ρ L d β α' where
  r := D.r
  r_pos := D.r_pos
  r_lt := D.r_lt
  φ := D.φ
  𝔓 := D.𝔓
  Θ p := f.φ.φ (D.Θ p)
  R := f.φ.φ '' D.R
  ends := D.ends
  discs := D.discs
  isDisc := D.isDisc
  gluing := ⟨D.gluing.discs, D.gluing.pairs, fun t => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (D.gluing.onto x).1 hx
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (D.gluing.onto _).2 ⟨p, hp, rfl⟩, rfl⟩, fun p hp q hq => f.φ.φ.injective.eq_iff.trans (D.gluing.eq_iff p hp q hq)⟩
  rest x' hx' := by
    obtain ⟨x, rfl⟩ := f.φ.surjective x'
    exact absurd (D.rest x fun h => hx' ⟨x, h, rfl⟩) (hα.not_cyl x)
  hol b y hy := (show Intertwines α.dom.j α'.dom.j f.φ.φ (D.Θ ⟨b, y⟩) from ⟨f.φ.D _, (f.φ.mdiff _).hasMFDerivAt, f.φ.D_J _⟩).comp (θ := fun y => D.Θ ⟨b, y⟩) (D.hol b y hy)
  free b ζ hζ h := by
    have h1 := D.free b ζ hζ h
    rw [hα.punct] at h1
    rw [(hα.iso f).punct]
    exact h1.imp (f.mem_neg _).2 (f.mem_pos _).2
  c b := D.c b - isoShift f
  map b y hy h := by
    have h0 : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := ⟨mem_univ _, fun e he _ hp => absurd hp (h e (D.ends he))⟩
    have h1 : D.Θ ⟨b, y⟩ ∉ α.data.punct := fun h1 => hy ((hD.eq_of_Θ_mem hα h0 h1).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))
    obtain ⟨h2, h3⟩ := D.map b y hy h
    refine ⟨h2.trans (f.comm_u _ h1).symm, ?_⟩
    rw [h3, isoShift_spec hα f h1]; ring
  map_end e he s t hs := by
    refine (D.map_end e he s t hs).trans (hρ.congr _ _ _ _ _ hL (fun z h0 hz => ?_) (s, t) hs)
    have h1 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    obtain ⟨h2, h3⟩ := symm_mem_endDiscs D.discs he h1
    have h4 : (⟨e.1, (β e.1).dom.polar (D.φ e) z⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun e' he' hp => by
      obtain rfl := D.discs.disj e he e' he' _ h2 hp
      refine lt_of_lt_of_eq ?_ (congrArg norm h3).symm
      rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    have h5 : D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩ ∉ α.data.punct := fun h5 => by
      have h6 := hD.eq_of_Θ_mem hα (hD.shallow_dom hL h4) h5
      obtain ⟨hφ, -⟩ := D.isDisc _ h6
      have h7 := D.discs.disj _ h6 e he _ (mem_endDiscs.2 ⟨hφ.1, by rw [hφ.2.1, norm_zero]; exact one_pos⟩) h2
      have h8 : (endDiscs D.φ).h e e = 0 := (endDiscs_h D.φ e e.2).trans (D.isDisc e he).choose.2.1
      refine expPolar_ne_zero z (h3.symm.trans ?_)
      exact (congrArg ((endDiscs D.φ).h e) h7).trans h8
    refine Prod.ext ?_ (f.comm_u _ h5).symm
    change α.data.a _ + D.c e.1 = α'.data.a (f.φ.φ _) + (D.c e.1 - isoShift f)
    rw [isoShift_spec hα f h5]; ring


theorem mapIso_isExact (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hα : α.IsPlain) (f : Building.Iso α α') : (D.mapIso hD hL hρ hα f).IsExact N where
  coord := hD.coord
  long := hD.long
  clean := hD.clean
  joined e he h := by
    change CylJoined α'.data (f.φ.φ _) (f.φ.φ _)
    rw [hα.cylJoined_eq (hD.joined e he h)]; exact .refl
  free b ζ hζ h := by
    obtain ⟨x, hx, h1⟩ := hD.free b ζ hζ h
    refine ⟨f.φ.φ x, hx.imp (f.mem_neg _).2 (f.mem_pos _).2, ?_⟩
    change CylJoined α'.data (f.φ.φ _) (f.φ.φ _)
    rw [hα.cylJoined_eq h1]; exact .refl
  exists_free x' hx' := by
    obtain ⟨x, rfl⟩ := f.φ.surjective x'
    refine (hD.exists_free x (hx'.imp (f.mem_neg _).1 (f.mem_pos _).1)).imp ?_ ?_
    · rintro ⟨b, ζ, h1, h2, h3⟩
      refine ⟨b, ζ, h1, h2, ?_⟩
      change CylJoined α'.data (f.φ.φ _) (f.φ.φ _)
      rw [hα.cylJoined_eq h3]; exact .refl
    · rintro ⟨y, h1, h2, h3⟩
      exact absurd (hα.cylJoined_eq h3).symm h2
  mark x' := by
    obtain ⟨x, rfl⟩ := f.φ.surjective x'
    rw [f.mem_mark, hD.mark]
    exact ⟨fun ⟨b, y, h1, h2⟩ => ⟨b, y, h1, congrArg f.φ.φ h2⟩, fun ⟨b, y, h1, h2⟩ => ⟨b, y, h1, f.φ.φ.injective h2⟩⟩
  node b y y' h := by
    rw [← f.φ.nodes]
    exact ⟨_, hD.node b y y' h, rfl⟩
  exists_node x₁ x₂ h := by
    obtain ⟨x, rfl⟩ := f.φ.surjective x₁
    obtain ⟨x', rfl⟩ := f.φ.surjective x₂
    have h1 : α.data.IsNode x x' := by
      refine ⟨?_, by rw [← f.floor, ← f.floor]; exact h.2⟩
      have h2 := h.1
      rw [← f.φ.nodes] at h2
      obtain ⟨z, h3, h4⟩ := h2
      have h5 : Sym2.map f.φ.φ z = Sym2.map f.φ.φ s(x, x') := h4
      rwa [Sym2.map.injective f.φ.φ.injective h5] at h3
    obtain ⟨b, y, y', h2, h3, h4⟩ := hD.exists_node x x' h1
    exact ⟨b, y, y', h2, congrArg f.φ.φ h3, congrArg f.φ.φ h4⟩

/-- The decomposition `f ∘ Θ` is equivalent to `Θ` over `f`. -/
def mapIsoEquiv (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hα : α.IsPlain) (f : Building.Iso α α') : D.Equiv (D.mapIso hD hL hρ hα f) f where
  Φ b := Building.Iso.refl _
  core _ _ := Iff.rfl
  comp _ _ _ := Eventually.of_forall fun _ => rfl

/-- **The collar formula and isomorphisms of the glued building.** -/
theorem mapIso_isCollarValue [HasProperEmbedding E Q] [Fintype K] (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hα : α.IsPlain) (f : Building.Iso α α') {Λ : K → FormSpace δ → ℚ≥0} {e : α.Forms} {x : ℚ≥0}
    (h : D.IsCollarValue Λ e x) : (D.mapIso hD hL hρ hα f).IsCollarValue Λ (f.actCLE e) x :=
  (mapIsoEquiv hD hL hρ hα f).isCollarValue (hD.mdifferentiableAt hL.le) ((mapIso_isExact hD hL hρ hα f).mdifferentiableAt hL.le) h

/-! ## 2. Other names of the pieces -/

section Reindex

variable {K' : Type} (ε : K' ≃ K)

/-- The points of the pieces, with the other names. -/
def reindexPt (β : K → Building H 3 (δ.δ 0).δ) : (Σ k, (β (ε k)).dom.S) ≃ Σ b, (β b).dom.S := Equiv.sigmaCongrLeft (β := fun b => (β b).dom.S) ε

theorem reindexPt_mk (k : K') (y : (β (ε k)).dom.S) : reindexPt ε β ⟨k, y⟩ = ⟨ε k, y⟩ := rfl

theorem mem_reindex_D (φ : ∀ e : (Σ b, (β b).dom.S), OpenPartialHomeomorph (β e.1).dom.S ℂ) (e p : Σ k, (β (ε k)).dom.S) :
    p ∈ (endDiscs (Y := fun k => (β (ε k)).dom) fun e => φ (reindexPt ε β e)).D e ↔ reindexPt ε β p ∈ (endDiscs φ).D (reindexPt ε β e) := by
  constructor
  · rintro ⟨y, h, rfl⟩
    exact ⟨y, h, rfl⟩
  · rintro ⟨y, h, h1⟩
    exact ⟨y, h, (reindexPt ε β).injective h1⟩

theorem reindex_h (φ : ∀ e : (Σ b, (β b).dom.S), OpenPartialHomeomorph (β e.1).dom.S ℂ) {e p : Σ k, (β (ε k)).dom.S} (h : p ∈ (endDiscs (Y := fun k => (β (ε k)).dom) fun e => φ (reindexPt ε β e)).D e) :
    (endDiscs (Y := fun k => (β (ε k)).dom) fun e => φ (reindexPt ε β e)).h e p = (endDiscs φ).h (reindexPt ε β e) (reindexPt ε β p) := by
  obtain ⟨y, h, rfl⟩ := h
  exact (endDiscs_h (Y := fun k => (β (ε k)).dom) (fun e => φ (reindexPt ε β e)) e y).trans (endDiscs_h φ (reindexPt ε β e) y).symm

/-- The pairs, with the other names. -/
def reindexPairs (𝔓 : EndPairs (Σ b, (β b).dom.S)) : EndPairs (Σ k, (β (ε k)).dom.S) :=
  ⟨reindexPt ε β ⁻¹' 𝔓.A, fun e => (reindexPt ε β).symm (𝔓.σ (reindexPt ε β e)), fun e => 𝔓.c (reindexPt ε β e)⟩

theorem mem_reindex_dom (𝔓 : EndPairs (Σ b, (β b).dom.S)) (φ : ∀ e : (Σ b, (β b).dom.S), OpenPartialHomeomorph (β e.1).dom.S ℂ) (r : ℝ) (p : Σ k, (β (ε k)).dom.S) :
    p ∈ (reindexPairs ε 𝔓).dom (endDiscs (Y := fun k => (β (ε k)).dom) fun e => φ (reindexPt ε β e)) r univ ↔ reindexPt ε β p ∈ 𝔓.dom (endDiscs φ) r univ := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨mem_univ _, fun e he hc hp => ?_⟩
    obtain ⟨e, rfl⟩ := (reindexPt ε β).surjective e
    have h1 := (mem_reindex_D ε φ e p).2 hp
    rw [← reindex_h ε φ h1]
    exact h e he hc h1
  · rintro ⟨-, h⟩
    refine ⟨mem_univ _, fun e he hc hp => ?_⟩
    rw [reindex_h ε φ hp]
    exact h _ he hc ((mem_reindex_D ε φ e p).1 hp)

theorem reindex_rel (𝔓 : EndPairs (Σ b, (β b).dom.S)) (φ : ∀ e : (Σ b, (β b).dom.S), OpenPartialHomeomorph (β e.1).dom.S ℂ) (r : ℝ) (e p q : Σ k, (β (ε k)).dom.S) :
    (reindexPairs ε 𝔓).Rel (endDiscs (Y := fun k => (β (ε k)).dom) fun e => φ (reindexPt ε β e)) r e p q ↔ 𝔓.Rel (endDiscs φ) r (reindexPt ε β e) (reindexPt ε β p) (reindexPt ε β q) := by
  have h1 : reindexPt ε β ((reindexPairs ε 𝔓).σ e) = 𝔓.σ (reindexPt ε β e) := (reindexPt ε β).apply_symm_apply _
  constructor
  · rintro ⟨a, ⟨b1, b2⟩, ⟨c1, c2⟩, d⟩
    have c3 := (mem_reindex_D ε φ _ q).1 c1
    rw [reindex_h ε φ c1, h1] at c2 d
    rw [h1] at c3
    rw [reindex_h ε φ b1] at b2 d
    exact ⟨a, ⟨(mem_reindex_D ε φ e p).1 b1, b2⟩, ⟨c3, c2⟩, d⟩
  · rintro ⟨a, ⟨b1, b2⟩, ⟨c1, c2⟩, d⟩
    have b3 := (mem_reindex_D ε φ e p).2 b1
    have c3 := (mem_reindex_D ε φ ((reindexPairs ε 𝔓).σ e) q).2 (by rw [h1]; exact c1)
    refine ⟨a, ⟨b3, ?_⟩, ⟨c3, ?_⟩, ?_⟩
    · rw [reindex_h ε φ b3]; exact b2
    · rw [reindex_h ε φ c3, h1]; exact c2
    · rw [reindex_h ε φ b3, reindex_h ε φ c3, h1]; exact d

/-- **The same decomposition, the pieces have other names.** -/
def reindex (D : Decomposition ρ L d β α) : Decomposition ρ L (fun k => d (ε k)) (fun k => β (ε k)) α where
  r := D.r
  r_pos := D.r_pos
  r_lt := D.r_lt
  φ e := D.φ (reindexPt ε β e)
  𝔓 := reindexPairs ε D.𝔓
  Θ p := D.Θ (reindexPt ε β p)
  R := D.R
  ends e he := D.ends he
  discs := ⟨fun _ _ => subset_univ _, fun e he p hp => by rw [reindex_h ε D.φ hp]; exact D.discs.lt _ he _ ((mem_reindex_D ε D.φ e p).1 hp), fun e he z hz => by
    obtain ⟨p, h1, h2⟩ := D.discs.onto (reindexPt ε β e) he z hz
    obtain ⟨p, rfl⟩ := (reindexPt ε β).surjective p
    have h3 := (mem_reindex_D ε D.φ e p).2 h1
    exact ⟨p, h3, by rw [reindex_h ε D.φ h3]; exact h2⟩, fun e he p hp q hq h => by
    rw [reindex_h ε D.φ hp, reindex_h ε D.φ hq] at h
    exact (reindexPt ε β).injective (D.discs.inj _ he ((mem_reindex_D ε D.φ e p).1 hp) ((mem_reindex_D ε D.φ e q).1 hq) h), fun e he e' he' p h h' =>
    (reindexPt ε β).injective (D.discs.disj _ he _ he' _ ((mem_reindex_D ε D.φ e p).1 h) ((mem_reindex_D ε D.φ e' p).1 h'))⟩
  isDisc e he := D.isDisc (reindexPt ε β e) he
  gluing := by
    have hc : EndDiscs.IsDiscs (endDiscs (Y := fun k => (β (ε k)).dom) fun e => D.φ (reindexPt ε β e)) univ (reindexPairs ε D.𝔓).A := by
      refine ⟨fun _ _ => subset_univ _, fun e he p hp => by rw [reindex_h ε D.φ hp]; exact D.gluing.discs.lt _ he _ ((mem_reindex_D ε D.φ e p).1 hp), fun e he z hz => ?_, fun e he p hp q hq h => ?_, fun e he e' he' p h h' =>
        (reindexPt ε β).injective (D.gluing.discs.disj _ he _ he' _ ((mem_reindex_D ε D.φ e p).1 h) ((mem_reindex_D ε D.φ e' p).1 h'))⟩
      · obtain ⟨p, h1, h2⟩ := D.gluing.discs.onto (reindexPt ε β e) he z hz
        obtain ⟨p, rfl⟩ := (reindexPt ε β).surjective p
        have h3 := (mem_reindex_D ε D.φ e p).2 h1
        exact ⟨p, h3, by rw [reindex_h ε D.φ h3]; exact h2⟩
      · rw [reindex_h ε D.φ hp, reindex_h ε D.φ hq] at h
        exact (reindexPt ε β).injective (D.gluing.discs.inj _ he ((mem_reindex_D ε D.φ e p).1 hp) ((mem_reindex_D ε D.φ e q).1 hq) h)
    have h1 : ∀ e, reindexPt ε β ((reindexPairs ε D.𝔓).σ e) = D.𝔓.σ (reindexPt ε β e) := fun e => (reindexPt ε β).apply_symm_apply _
    refine ⟨hc, ⟨fun e he => ?_, fun e he => ?_, fun e he h => ?_, fun e he => ?_, fun e he => D.gluing.pairs.c_lt _ he⟩, fun t => ?_, fun p hp q hq => ?_⟩
    · exact (congrArg (· ∈ D.𝔓.A) (h1 e)).mpr (D.gluing.pairs.mem _ he)
    · exact (reindexPt ε β).injective (by rw [h1, h1, D.gluing.pairs.invol _ he])
    · exact D.gluing.pairs.ne _ he ((h1 e).symm.trans (congrArg (reindexPt ε β) h))
    · exact (congrArg D.𝔓.c (h1 e)).trans (D.gluing.pairs.c_σ _ he)
    · rw [D.gluing.onto]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨p, rfl⟩ := (reindexPt ε β).surjective p
        exact ⟨p, (mem_reindex_dom ε D.𝔓 D.φ D.r p).2 hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, (mem_reindex_dom ε D.𝔓 D.φ D.r p).1 hp, rfl⟩
    · refine (D.gluing.eq_iff _ ((mem_reindex_dom ε D.𝔓 D.φ D.r p).1 hp) _ ((mem_reindex_dom ε D.𝔓 D.φ D.r q).1 hq)).trans (or_congr (reindexPt ε β).injective.eq_iff ?_)
      constructor
      · rintro ⟨e, he, h⟩
        obtain ⟨e, rfl⟩ := (reindexPt ε β).surjective e
        exact ⟨e, he, (reindex_rel ε D.𝔓 D.φ D.r e p q).2 h⟩
      · rintro ⟨e, he, h⟩
        exact ⟨_, he, (reindex_rel ε D.𝔓 D.φ D.r e p q).1 h⟩
  rest := D.rest
  hol k y hy := D.hol (ε k) y ((mem_reindex_dom ε D.𝔓 D.φ D.r ⟨k, y⟩).1 hy)
  free k ζ hζ h := D.free (ε k) ζ hζ h
  c k := D.c (ε k)
  map k y hy h := D.map (ε k) y hy fun e he hp => by
    obtain ⟨e, rfl⟩ := (reindexPt ε β).surjective e
    exact h e he ((mem_reindex_D ε D.φ e ⟨k, y⟩).2 hp)
  map_end e he := D.map_end (reindexPt ε β e) he

variable (D) in
theorem mem_reindex_core (k : K') (y : (β (ε k)).dom.S) : y ∈ (D.reindex ε).core k ↔ y ∈ D.core (ε k) := by
  constructor
  · intro h e he hp
    obtain ⟨e, rfl⟩ := (reindexPt ε β).surjective e
    have h1 := (mem_reindex_D ε D.φ e ⟨k, y⟩).2 hp
    exact (h e he h1).trans_eq (congrArg norm (reindex_h ε D.φ h1))
  · intro h e he hp
    exact (h (reindexPt ε β e) he ((mem_reindex_D ε D.φ e ⟨k, y⟩).1 hp)).trans_eq (congrArg norm (reindex_h ε D.φ hp)).symm

theorem reindex_isExact (hD : D.IsExact N) : (D.reindex ε).IsExact fun k => N (ε k) where
  coord e he := hD.coord (reindexPt ε β e) he
  long e he := hD.long _ he
  clean e he y hy h := hD.clean (reindexPt ε β e) he y hy ((mem_reindex_D ε D.φ e ⟨e.1, y⟩).1 h)
  joined e he h := by
    have h1 := hD.joined _ he h
    change CylJoined α.data _ (D.Θ (reindexPt ε β ((reindexPt ε β).symm _)))
    rwa [(reindexPt ε β).apply_symm_apply]
  free k ζ hζ h := hD.free (ε k) ζ hζ h
  exists_free x hx := (hD.exists_free x hx).imp_left fun ⟨b, ζ, h1, h2, h3⟩ => by
    obtain ⟨k, rfl⟩ := ε.surjective b
    exact ⟨k, ζ, h1, h2, h3⟩
  mark x := (hD.mark x).trans ⟨fun ⟨b, y, h1, h2⟩ => by
    obtain ⟨k, rfl⟩ := ε.surjective b
    exact ⟨k, y, h1, h2⟩, fun ⟨k, y, h1, h2⟩ => ⟨ε k, y, h1, h2⟩⟩
  node k y y' h := hD.node (ε k) y y' h
  exists_node x x' h := by
    obtain ⟨b, y, y', h1, h2, h3⟩ := hD.exists_node x x' h
    obtain ⟨k, rfl⟩ := ε.surjective b
    exact ⟨k, y, y', h1, h2, h3⟩

variable [HasProperEmbedding E Q]

theorem reindex_isCoreForm {e : α.Forms} {eb : ∀ b, (β b).Forms} : (D.reindex ε).IsCoreForm e (fun k => eb (ε k)) ↔ D.IsCoreForm e eb := by
  constructor
  · intro h
    refine ⟨fun b y hy v => ?_, fun b y hy v => ?_, fun x hx v => h.off x (fun k y hy => hx (ε k) y ((D.mem_reindex_core ε k y).1 hy)) v⟩ <;> obtain ⟨k, rfl⟩ := ε.surjective b
    · exact h.core k y ((D.mem_reindex_core ε k y).2 hy) v
    · exact h.zero k y (fun h1 => hy ((D.mem_reindex_core ε k y).1 h1)) v
  · intro h
    refine ⟨fun k y hy v => h.core (ε k) y ((D.mem_reindex_core ε k y).1 hy) v, fun k y hy v => h.zero (ε k) y (fun h1 => hy ((D.mem_reindex_core ε k y).2 h1)) v, fun x hx v => h.off x (fun b y hy => ?_) v⟩
    obtain ⟨k, rfl⟩ := ε.surjective b
    exact hx k y ((D.mem_reindex_core ε k y).2 hy)

/-- **The collar formula does not depend on the names of the pieces.** -/
theorem reindex_isCollarValue [Fintype K] [Fintype K'] {Λ : K → FormSpace δ → ℚ≥0} {e : α.Forms} {x : ℚ≥0} : (D.reindex ε).IsCollarValue (fun k => Λ (ε k)) e x ↔ D.IsCollarValue Λ e x := by
  have h0 : ∀ eb : ∀ k, (β (ε k)).Forms, ∃ eb' : ∀ b, (β b).Forms, (fun k => eb' (ε k)) = eb := fun eb => ⟨(Equiv.piCongrLeft (fun b => (β b).Forms) ε) eb, funext fun k => Equiv.piCongrLeft_apply_apply (fun b => (β b).Forms) ε eb k⟩
  have h1 : (∃ eb, (D.reindex ε).IsCoreForm e eb) ↔ ∃ eb, D.IsCoreForm e eb := by
    constructor
    · rintro ⟨eb, h⟩
      obtain ⟨eb, rfl⟩ := h0 eb
      exact ⟨eb, (reindex_isCoreForm ε).1 h⟩
    · rintro ⟨eb, h⟩
      exact ⟨_, (reindex_isCoreForm ε).2 h⟩
  refine and_congr ⟨fun h eb hb => ?_, fun h eb hb => ?_⟩ (by rw [h1])
  · exact (h _ ((reindex_isCoreForm ε).2 hb)).trans (ε.prod_comp fun b => Λ b (formClass (β b) (eb b)))
  · obtain ⟨eb, rfl⟩ := h0 eb
    exact (h eb ((reindex_isCoreForm ε).1 hb)).trans (ε.prod_comp fun b => Λ b (formClass (β b) (eb b))).symm

end Reindex

end Decomposition

end SFT

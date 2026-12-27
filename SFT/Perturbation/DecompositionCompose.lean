import SFT.Perturbation.DecompositionNested

/-!
# Nested decompositions, 2: two decompositions compose

Blueprint for the consistent perturbations, D1.C4, D1.7, D1.11.

`α` is decomposed into buildings `y_c`, straightened at the depth `L'`, and every `y_c` into buildings `β_{c,b}`, straightened at the smaller depth `L ≤ L' - 2`. The `y_c` have one floor and no trivial cylinders. Then `α` is decomposed into the buildings `β_{c,b}` at the depth `L`.

* `NestedPair`: the two decompositions and the constants `κ` between the coordinates at a free puncture of `y_c`: `φ' ∘ Θ_c = κ ψ`, `1 ≤ |κ| ≤ e^{2π(L' - L)}`. The coordinates of a chart at `y_c` are taken with a larger scale than those of the charts at the `β_{c,b}`, so `|κ| ≥ 1`; `L'` is chosen last.
* `NestedPair.isEndGluing`: `Θ' ∘ Θ_c`, continued to the common radius, is the gluing at all pairs of ends.
* **`NestedPair.comp`**: the composed decomposition. The map of `β_{c,b}` is `ρ_L(y_c ∘ Θ_c)` at the ends, and `y_c = ρ_{L'}(α ∘ Θ')`; as `ρ_L` depends on the depth `≤ L + 3` only, where `ρ_{L'}(w) = w`, this is `ρ_L(α ∘ Θ' ∘ Θ_c)`.
* **`NestedPair.comp_isExact`**: it is exact, for the coordinates of the inner decompositions.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The free punctures of finitely many buildings are finite in number. -/
theorem finite_freeEnds {K : Type} [Finite K] (β : K → Building H 3 (δ.δ 0).δ) : (freeEnds β).Finite := by
  have : freeEnds β ⊆ ⋃ b, Sigma.mk b '' ((β b).data.neg ∪ (β b).data.pos) := fun e he => mem_iUnion.2 ⟨e.1, e.2, he, rfl⟩
  exact (finite_iUnion fun b => ((β b).isBuilding.finite_neg.union (β b).isBuilding.finite_pos).image _).subset this

/-- **Two nested decompositions.** -/
structure NestedPair {C : Type} {K : C → Type} (ρ : EndStraightening H) (L L' : ℝ) (d' : C → DiscFam δ) (d : ∀ c, K c → DiscFam δ) (β : ∀ c, K c → Building H 3 (δ.δ 0).δ) (y : C → Building H 3 (δ.δ 0).δ) (α : Building H 3 (δ.δ 0).δ) where
  out : Decomposition ρ L' d' y α
  inn : ∀ c, Decomposition ρ L (d c) (β c) (y c)
  Nout : ∀ c, ∀ x : (y c).dom.S, Set (CoordAt (y c).dom x)
  Ninn : ∀ c b, ∀ x : (β c b).dom.S, Set (CoordAt (β c b).dom x)
  out_exact : out.IsExact Nout
  inn_exact : ∀ c, (inn c).IsExact (Ninn c)
  hρ : IsStraightening ρ
  hL : 0 < L
  hLL : L + 2 ≤ L'
  /-- the buildings between have one floor and no trivial cylinders -/
  not_cyl : ∀ c x, ¬ (y c).data.IsTrivialCyl x
  not_iface : ∀ c x x', ¬ (y c).data.IsIface x x'
  /-- a common radius -/
  r : ℝ
  r_lt : r < 1
  out_le : out.r ≤ r
  inn_le : ∀ c, (inn c).r ≤ r
  /-- the constants between the coordinates at the free punctures of `y_c` -/
  κ : (Σ c, (y c).dom.S) → ℂ
  one_le : ∀ e ∈ freeEnds y, 1 ≤ ‖κ e‖
  κ_le : ∀ e ∈ freeEnds y, ‖κ e‖ ≤ Real.exp (2 * Real.pi * (L' - L))
  germ : ∀ c, ∀ e ∈ freeEnds (β c), e ∉ (inn c).𝔓.A → ∀ᶠ x in 𝓝 e.2, out.φ ⟨c, (inn c).Θ e⟩ ((inn c).Θ ⟨e.1, x⟩) = κ ⟨c, (inn c).Θ e⟩ * (inn c).φ e x

namespace NestedPair

variable {C : Type} {K : C → Type} {ρ : EndStraightening H} {L L' : ℝ} {d' : C → DiscFam δ} {d : ∀ c, K c → DiscFam δ} {β : ∀ c, K c → Building H 3 (δ.δ 0).δ} {y : C → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  (P : NestedPair ρ L L' d' d β y α)

/-! ## 1. The inner gluing -/

/-- The pieces, with one index. -/
abbrev piece (β : ∀ c, K c → Building H 3 (δ.δ 0).δ) (i : Σ c, K c) : Building H 3 (δ.δ 0).δ := β i.1 i.2

/-- The points of the pieces. -/
abbrev Pt (β : ∀ c, K c → Building H 3 (δ.δ 0).δ) : Type := Σ i : (Σ c, K c), (piece β i).dom.S

/-- The inclusion of the pieces of `y_c`. -/
abbrev ix (c : C) (p : Σ b, (β c b).dom.S) : Pt β := idxMk (M := fun c b => (β c b).dom.S) c p

theorem ix_injective (c : C) : Injective (ix (β := β) c) := idxMk_injective (M := fun c b => (β c b).dom.S) c

/-- The index `b` and the point. -/
abbrev inner (p : Pt β) : Σ b, (β p.1.1 b).dom.S := ⟨p.1.2, p.2⟩

/-- The inner coordinates. -/
def φ (e : Pt β) : OpenPartialHomeomorph (piece β e.1).dom.S ℂ := (P.inn e.1.1).φ (inner e)

/-- The inner gluing, continued to the common radius. -/
def Θc (c : C) : (Σ b, (β c b).dom.S) → (y c).dom.S := deepMap (P.inn c).𝔓 (endDiscs (P.inn c).φ) (P.inn c).r (P.inn c).Θ

def π (p : Pt β) : Σ c, (y c).dom.S := ⟨p.1.1, P.Θc p.1.1 (inner p)⟩

/-- The inner pairs. -/
def pin : EndPairs (Pt β) := ⟨{e | inner e ∈ (P.inn e.1.1).𝔓.A}, fun e => ix e.1.1 ((P.inn e.1.1).𝔓.σ (inner e)), fun e => (P.inn e.1.1).𝔓.c (inner e)⟩

theorem mem_freeEnds {e : Pt β} : e ∈ freeEnds (piece β) ↔ inner e ∈ freeEnds (β e.1.1) := Iff.rfl

theorem endDiscs_ix (c : C) (e : Σ b, (β c b).dom.S) : (endDiscs P.φ).D (ix c e) = ix c '' (endDiscs (P.inn c).φ).D e := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨e.1, x⟩, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem mem_disc_iff {c : C} {e p : Σ b, (β c b).dom.S} : (ix c p : Pt β) ∈ (endDiscs P.φ).D (ix c e) ↔ p ∈ (endDiscs (P.inn c).φ).D e := by
  rw [endDiscs_ix]
  exact (ix_injective c).mem_set_image

theorem endDiscs_h_ix (c : C) (e p : Σ b, (β c b).dom.S) : (endDiscs P.φ).h (ix c e) (ix c p) = (endDiscs (P.inn c).φ).h e p := by
  obtain ⟨b, x⟩ := e
  obtain ⟨b', x'⟩ := p
  by_cases h : b' = b
  · subst h
    exact (Perturbation.endDiscs_h P.φ (ix c ⟨b', x⟩) x').trans (Perturbation.endDiscs_h (P.inn c).φ ⟨b', x⟩ x').symm
  · have h' : (⟨c, b'⟩ : Σ c, K c) ≠ ⟨c, b⟩ := fun h1 => h (eq_of_heq (Sigma.mk.inj h1).2)
    rw [show (endDiscs P.φ).h (ix c ⟨b, x⟩) (ix c ⟨b', x'⟩) = 0 from dif_neg h', show (endDiscs (P.inn c).φ).h ⟨b, x⟩ ⟨b', x'⟩ = 0 from dif_neg h]

theorem isDiscs : (endDiscs P.φ).IsDiscs univ (freeEnds (piece β)) := by
  have h : ∀ c, _ := fun c => (P.inn c).discs
  have key : ∀ e p : Pt β, p ∈ (endDiscs P.φ).D e → ∃ (c : C) (e' p' : Σ b, (β c b).dom.S), e = ix c e' ∧ p = ix c p' ∧ p' ∈ (endDiscs (P.inn c).φ).D e' := by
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

theorem inn_R (c : C) : (P.inn c).R = univ := eq_univ_of_forall fun x => by
  by_contra h
  exact P.not_cyl c x ((P.inn c).rest x h)

theorem pin_sub : P.pin.A ⊆ freeEnds (piece β) := fun e he => (P.inn e.1.1).ends he

/-- A free puncture lies in no disc of another free puncture. -/
theorem eq_of_mem_disc {e e' : Pt β} (he : e ∈ freeEnds (piece β)) (he' : e' ∈ freeEnds (piece β)) (h : e ∈ (endDiscs P.φ).D e') : e = e' := by
  obtain ⟨h1, -⟩ := (P.inn e.1.1).isDisc (inner e) he
  refine P.isDiscs.disj e he e' he' e ?_ h
  exact mem_endDiscs.2 ⟨h1.1, by rw [show P.φ e e.2 = 0 from h1.2.1, norm_zero]; exact one_pos⟩

theorem self_mem_disc {e : Pt β} (he : e ∈ freeEnds (piece β)) : e ∈ (endDiscs P.φ).D e ∧ (endDiscs P.φ).h e e = 0 := by
  obtain ⟨h1, -⟩ := (P.inn e.1.1).isDisc (inner e) he
  have h2 : P.φ e e.2 = 0 := h1.2.1
  exact ⟨mem_endDiscs.2 ⟨h1.1, by rw [h2, norm_zero]; exact one_pos⟩, (Perturbation.endDiscs_h P.φ e e.2).trans h2⟩

/-- Off the inner discs the inner gluing is not changed. -/
theorem Θc_of_notMem {p : Pt β} (h : ∀ e ∈ P.pin.A, p ∉ (endDiscs P.φ).D e) : P.Θc p.1.1 (inner p) = (P.inn p.1.1).Θ (inner p) :=
  IsEndGluing.deepMap_of_notMem fun e he hp => h (ix p.1.1 e) he (P.mem_disc_iff.2 hp)

theorem r_pos : 0 < P.r := P.out.r_pos.trans_le P.out_le

/-- **The inner gluings together.** -/
theorem gluing_inn : IsEndGluing P.r univ (endDiscs P.φ) P.pin P.π univ := by
  have h : ∀ c, IsEndGluing P.r univ (endDiscs (P.inn c).φ) (P.inn c).𝔓 (P.Θc c) univ := fun c => by
    have := (P.inn c).gluing.enlarge (P.inn c).r_pos (P.inn_le c) P.r_lt.le
    rwa [P.inn_R c] at this
  refine IsEndGluing.sigma (M := fun c b => (β c b).dom.S) h (fun _ _ => Iff.rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun c e _ => P.endDiscs_ix c e) fun c e _ p => P.endDiscs_h_ix c e p

/-- The free punctures which are not in an inner pair. -/
def F : Set (Pt β) := freeEnds (piece β) \ P.pin.A

variable {P}

theorem F_notMem {e p : Pt β} (he : e ∈ P.F) (hp : p ∈ (endDiscs P.φ).D e) : ∀ e' ∈ P.pin.A, p ∉ (endDiscs P.φ).D e' := fun e' he' hp' =>
  he.2 (P.isDiscs.disj e he.1 e' (P.pin_sub he') p hp hp' ▸ he')

theorem F_dom {e p : Pt β} (he : e ∈ P.F) (hp : p ∈ (endDiscs P.φ).D e) : p ∈ P.pin.dom (endDiscs P.φ) P.r univ := ⟨mem_univ _, fun e' he' _ hp' => absurd hp' (F_notMem he hp e' he')⟩

theorem π_F {e : Pt β} (he : e ∈ P.F) : P.π e = ⟨e.1.1, (P.inn e.1.1).Θ (inner e)⟩ := congrArg (Sigma.mk e.1.1) (P.Θc_of_notMem (F_notMem he (P.self_mem_disc he.1).1))

include P in
theorem cylJoined_eq {c : C} {x x' : (y c).dom.S} (h : CylJoined (y c).data x x') : x = x' := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    rcases h with (h | h) | h | h
    · exact absurd h (P.not_iface _ _ _)
    · exact absurd h (P.not_iface _ _ _)
    · exact absurd h.2.2.2 (P.not_cyl _ _)
    · exact absurd h.2.2.2 (P.not_cyl _ _)

theorem π_mem {e : Pt β} (he : e ∈ P.F) : P.π e ∈ freeEnds y := by
  obtain ⟨x, hx, h⟩ := (P.inn_exact e.1.1).free (inner e).1 (inner e).2 he.1 he.2
  rw [π_F he]
  have h2 : (P.inn e.1.1).Θ (inner e) = x := cylJoined_eq (P := P) h
  change (P.inn e.1.1).Θ (inner e) ∈ (y e.1.1).data.neg ∪ (y e.1.1).data.pos
  rw [h2]; exact hx

/-- `π` is injective on the discs at the free punctures which are not in an inner pair. -/
theorem π_eq {e p q : Pt β} (he : e ∈ P.F) (hp : p ∈ P.pin.dom (endDiscs P.φ) P.r univ) (hq : q ∈ (endDiscs P.φ).D e) (h : P.π p = P.π q) : p = q := by
  rcases (P.gluing_inn.eq_iff p hp q (F_dom he hq)).1 h with h | ⟨e', he', h1⟩
  · exact h
  · exact absurd h1.2.2.1.1 (F_notMem he hq _ (P.gluing_inn.pairs.mem e' he'))

theorem π_injOn : InjOn P.π P.F := fun _ he _ he' h => π_eq he' (F_dom he (P.self_mem_disc he.1).1) (P.self_mem_disc he'.1).1 h

theorem exists_F {e' : Σ c, (y c).dom.S} (he' : e' ∈ freeEnds y) : ∃ e ∈ P.F, P.π e = e' := by
  obtain ⟨c, x⟩ := e'
  rcases (P.inn_exact c).exists_free x he' with ⟨b, ζ, hζ, h1, h2⟩ | ⟨x', -, h1, h2⟩
  · have h3 : (ix c ⟨b, ζ⟩ : Pt β) ∈ P.F := ⟨hζ, h1⟩
    exact ⟨_, h3, (π_F h3).trans (congrArg (Sigma.mk c) (cylJoined_eq (P := P) h2))⟩
  · exact absurd (cylJoined_eq (P := P) h2).symm h1

variable [Finite C] [∀ c, Finite (K c)]

/-- **The inner gluing is holomorphic.** -/
theorem hol_π {i : Σ c, K c} {x : (piece β i).dom.S} (h : (⟨i, x⟩ : Pt β) ∈ P.pin.dom (endDiscs P.φ) P.r univ) : Intertwines (piece β i).dom.j (y i.1).dom.j (fun x => P.Θc i.1 ⟨i.2, x⟩) x := by
  obtain ⟨c, b⟩ := i
  have hD := P.inn c
  refine intertwines_deepMap (π := id) (W := univ) (ε := id) (P.inn c).gluing (P.inn c).r_pos (P.inn c).r_lt P.r_lt.le (P.inn c).gluing.discs ((finite_freeEnds (β c)).subset (P.inn c).ends) (fun e he => ((P.inn c).isDisc e ((P.inn c).ends he)).choose)
    isOpen_univ (fun _ _ => mem_univ _) (fun _ _ => subset_univ _) (fun e he => ⟨he, (P.inn c).gluing.pairs.mem e he, rfl⟩) (fun e he => ⟨e, he, rfl⟩) (fun e he p hp => ⟨hp, rfl⟩) (fun _ _ _ _ hp => hp) (fun i y _ hy => (P.inn c).hol i y hy) (mem_univ _) ?_
  refine ⟨mem_univ _, fun e he hce hp => ?_⟩
  have := h.2 (ix c e) he hce (P.mem_disc_iff.2 hp)
  rwa [show (⟨⟨c, b⟩, x⟩ : Pt β) = ix c ⟨b, x⟩ from rfl, P.endDiscs_h_ix c e _] at this

/-! ## 2. The outer gluing in the inner coordinates -/

/-- **The coordinates at the free punctures of `y_c`** agree up to the constant `κ` in the whole disc. -/
theorem π_symm {e : Pt β} (he : e ∈ P.F) {w : ℂ} (hw : ‖w‖ < 1) : P.π ⟨e.1, (P.φ e).symm (w / P.κ (P.π e))⟩ = ⟨e.1.1, (P.out.φ (P.π e)).symm w⟩ := by
  have h0 := π_mem he
  refine congrArg (Sigma.mk e.1.1) ?_
  refine symm_eq_of_germ (Θ := fun x => P.Θc e.1.1 ⟨e.1.2, x⟩) ((P.inn e.1.1).isDisc (inner e) he.1).choose (P.out.isDisc _ h0).choose (fun z hz => mem_target_of_isDiscs P.isDiscs he.1 (mem_ball_zero_iff.1 hz)) (fun z hz => mem_target_of_isDiscs P.out.discs h0 (mem_ball_zero_iff.1 hz)) (P.one_le _ h0)
    (fun x hx hx' => hol_π (F_dom he (mem_endDiscs.2 ⟨hx, hx'⟩))) ?_ hw
  have h1 : ∀ᶠ x in 𝓝 e.2, (⟨e.1, x⟩ : Pt β) ∈ (endDiscs P.φ).D e := continuous_sigmaMk.continuousAt.preimage_mem_nhds (((isTop_endDiscs P.isDiscs).isOpen e he.1).mem_nhds (P.self_mem_disc he.1).1)
  filter_upwards [P.germ e.1.1 (inner e) he.1 he.2, h1] with x a1 a2
  have a3 : P.Θc e.1.1 ⟨e.1.2, x⟩ = (P.inn e.1.1).Θ ⟨e.1.2, x⟩ := P.Θc_of_notMem (p := ⟨e.1, x⟩) (F_notMem he a2)
  have a4 : P.Θc e.1.1 (inner e) = (P.inn e.1.1).Θ (inner e) := P.Θc_of_notMem (F_notMem he (P.self_mem_disc he.1).1)
  change P.out.φ ⟨e.1.1, P.Θc e.1.1 (inner e)⟩ (P.Θc e.1.1 ⟨e.1.2, x⟩) = P.κ ⟨e.1.1, P.Θc e.1.1 (inner e)⟩ * P.φ e x
  rw [a3, a4]; exact a1

variable (P)

/-- The discs at the free punctures of the `y_c`, with the inner coordinates. -/
def dOut : EndDiscs (Σ c, (y c).dom.S) (Σ c, (y c).dom.S) where
  D e' := {t | ∃ e ∈ P.F, P.π e = e' ∧ ∃ p ∈ (endDiscs P.φ).D e, P.π p = t}
  h e' t := open Classical in if h : ∃ q : Pt β × Pt β, q.1 ∈ P.F ∧ P.π q.1 = e' ∧ q.2 ∈ (endDiscs P.φ).D q.1 ∧ P.π q.2 = t then (endDiscs P.φ).h h.choose.1 h.choose.2 else 0

variable {P}

theorem mem_dOut {e : Pt β} (he : e ∈ P.F) {t : Σ c, (y c).dom.S} : t ∈ P.dOut.D (P.π e) ↔ ∃ p ∈ (endDiscs P.φ).D e, P.π p = t := by
  constructor
  · rintro ⟨e₁, he₁, h1, h2⟩
    obtain rfl := π_injOn he₁ he h1
    exact h2
  · exact fun h => ⟨e, he, rfl, h⟩

theorem dOut_h {e p : Pt β} (he : e ∈ P.F) (hp : p ∈ (endDiscs P.φ).D e) : P.dOut.h (P.π e) (P.π p) = (endDiscs P.φ).h e p := by
  have h : ∃ q : Pt β × Pt β, q.1 ∈ P.F ∧ P.π q.1 = P.π e ∧ q.2 ∈ (endDiscs P.φ).D q.1 ∧ P.π q.2 = P.π p := ⟨(e, p), he, rfl, hp, rfl⟩
  refine (dif_pos h).trans ?_
  obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
  have h5 := π_injOn h1 he h2
  rw [h5] at h3 ⊢
  rw [π_eq he (F_dom he h3) hp h4]

theorem back_F {e p : Pt β} (he : e ∈ P.F) (hp : p ∈ P.pin.dom (endDiscs P.φ) P.r univ) (h : P.π p ∈ P.dOut.D (P.π e)) : p ∈ (endDiscs P.φ).D e := by
  obtain ⟨q, hq, h1⟩ := (mem_dOut he).1 h
  rwa [π_eq he hp hq h1.symm]

theorem isDiscs_dOut : P.dOut.IsDiscs univ (freeEnds y) := by
  have hd := P.isDiscs
  refine ⟨fun _ _ => subset_univ _, fun e' he' t ht => ?_, fun e' he' z hz => ?_, fun e' he' t ht t' ht' h => ?_, fun e₁ h₁ e₂ h₂ t ht ht' => ?_⟩
  · obtain ⟨e, he, rfl⟩ := exists_F (P := P) he'
    obtain ⟨p, hp, rfl⟩ := (mem_dOut he).1 ht
    rw [dOut_h he hp]; exact hd.lt e he.1 p hp
  · obtain ⟨e, he, rfl⟩ := exists_F (P := P) he'
    obtain ⟨p, hp, h⟩ := hd.onto e he.1 z hz
    exact ⟨_, (mem_dOut he).2 ⟨p, hp, rfl⟩, by rw [dOut_h he hp, h]⟩
  · obtain ⟨e, he, rfl⟩ := exists_F (P := P) he'
    obtain ⟨p, hp, rfl⟩ := (mem_dOut he).1 ht
    obtain ⟨q, hq, rfl⟩ := (mem_dOut he).1 ht'
    rw [dOut_h he hp, dOut_h he hq] at h
    rw [hd.inj e he.1 hp hq h]
  · obtain ⟨e₁, he₁, rfl⟩ := exists_F (P := P) h₁
    obtain ⟨e₂, he₂, rfl⟩ := exists_F (P := P) h₂
    obtain ⟨p, hp, rfl⟩ := (mem_dOut he₁).1 ht
    have h := back_F he₂ (F_dom he₁ hp) ht'
    rw [hd.disj e₁ he₁.1 e₂ he₂.1 p hp h]

/-- The outer coordinate is `κ` times the inner one. -/
theorem out_of_dOut {e' : Σ c, (y c).dom.S} (he' : e' ∈ freeEnds y) {t : Σ c, (y c).dom.S} (ht : t ∈ P.dOut.D e') (h : ‖P.κ e' * P.dOut.h e' t‖ < 1) :
    t ∈ (endDiscs P.out.φ).D e' ∧ (endDiscs P.out.φ).h e' t = P.κ e' * P.dOut.h e' t := by
  obtain ⟨e, he, rfl⟩ := exists_F (P := P) he'
  obtain ⟨p, hp, rfl⟩ := (mem_dOut he).1 ht
  rw [dOut_h he hp] at h ⊢
  obtain ⟨x, rfl, h1, h2⟩ := exists_of_mem_endDiscs hp
  rw [Perturbation.endDiscs_h] at h ⊢
  have hκ : P.κ (P.π e) ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le (P.one_le _ he'))
  have h3 := π_symm he h
  rw [mul_div_cancel_left₀ _ hκ, (P.φ e).left_inv h1] at h3
  rw [h3]
  exact symm_mem_endDiscs P.out.discs he' h

theorem dOut_of_out {e' : Σ c, (y c).dom.S} (he' : e' ∈ freeEnds y) {t : Σ c, (y c).dom.S} (ht : t ∈ (endDiscs P.out.φ).D e') :
    t ∈ P.dOut.D e' ∧ (endDiscs P.out.φ).h e' t = P.κ e' * P.dOut.h e' t := by
  obtain ⟨e, he, rfl⟩ := exists_F (P := P) he'
  obtain ⟨x, rfl, h1, h2⟩ := exists_of_mem_endDiscs ht
  have hκ1 := P.one_le _ he'
  have hκ : P.κ (P.π e) ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hκ1)
  have h3 := π_symm he h2
  rw [(P.out.φ (P.π e)).left_inv h1] at h3
  have h4 : ‖P.out.φ (P.π e) x / P.κ (P.π e)‖ < 1 := by rw [norm_div]; exact (div_le_self (norm_nonneg _) hκ1).trans_lt h2
  obtain ⟨h5, h6⟩ := symm_mem_endDiscs P.isDiscs he.1 h4
  have h7 : (⟨(P.π e).1, x⟩ : Σ c, (y c).dom.S) = P.π ⟨e.1, (P.φ e).symm (P.out.φ (P.π e) x / P.κ (P.π e))⟩ := h3.symm
  refine ⟨(mem_dOut he).2 ⟨_, h5, h3⟩, ?_⟩
  rw [Perturbation.endDiscs_h, h7, dOut_h he h5, h6, mul_div_cancel₀ _ hκ]

variable (P)

/-- The small radius for the outer gluing. -/
def s : ℝ := P.out.r * Real.exp (-2 * Real.pi * (L' - L))

theorem s_pos : 0 < P.s := mul_pos P.out.r_pos (Real.exp_pos _)

theorem s_le : P.s ≤ P.out.r := mul_le_of_le_one_right P.out.r_pos.le (Real.exp_le_one_iff.2 (by have := P.hLL; nlinarith [Real.pi_pos]))

theorem s_lt : P.s < 1 := P.s_le.trans_lt P.out.r_lt

variable {P}

theorem κ_ne {e' : Σ c, (y c).dom.S} (he' : e' ∈ freeEnds y) : P.κ e' ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le (P.one_le _ he'))

theorem s_mul_exp : P.s * Real.exp (-2 * Real.pi * (L + 4)) = P.out.r * Real.exp (-2 * Real.pi * (L' + 4)) := by
  rw [s, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- The glued necks are short in the inner coordinates as well. -/
theorem scale_c_le {e' : Σ c, (y c).dom.S} (he' : e' ∈ P.out.𝔓.A) : ‖(P.out.𝔓.scale P.κ).c e'‖ ≤ ‖P.out.𝔓.c e'‖ := by
  change ‖P.out.𝔓.c e' / (P.κ e' * P.κ (P.out.𝔓.σ e'))‖ ≤ _
  rw [norm_div, norm_mul]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (P.one_le _ (P.out.ends he')) (P.one_le _ (P.out.ends (P.out.gluing.pairs.mem _ he'))))

theorem scale_c_lt {e' : Σ c, (y c).dom.S} (he' : e' ∈ P.out.𝔓.A) : ‖(P.out.𝔓.scale P.κ).c e'‖ < P.s * Real.exp (-2 * Real.pi * (L + 4)) := by
  have h1 := P.out_exact.long e' he'
  have h2 : Real.exp (-2 * Real.pi * (L' + 4)) ≤ 1 := Real.exp_le_one_iff.2 (by have := P.hLL; have := P.hL; nlinarith [Real.pi_pos])
  have h3 := P.out.r_pos
  have h4 := P.out.r_lt
  have h5 := Real.exp_pos (-2 * Real.pi * (L' + 4))
  rw [s_mul_exp]
  refine (scale_c_le he').trans_lt (h1.trans_le ?_)
  rw [pow_two]
  exact mul_le_of_le_one_left (by positivity) (by nlinarith)

theorem c_lt_scale {e' : Σ c, (y c).dom.S} (he' : e' ∈ P.out.𝔓.A) : ‖P.out.𝔓.c e'‖ < P.s ^ 2 * ‖P.κ e'‖ * ‖P.κ (P.out.𝔓.σ e')‖ := by
  have h1 := P.out_exact.long e' he'
  have h2 : Real.exp (-2 * Real.pi * (L' + 4)) ≤ Real.exp (-2 * Real.pi * (L' - L)) := Real.exp_le_exp.2 (by have := P.hL; nlinarith [Real.pi_pos])
  have h3 : (P.out.r * Real.exp (-2 * Real.pi * (L' + 4))) ^ 2 ≤ P.s ^ 2 := pow_le_pow_left₀ (mul_nonneg P.out.r_pos.le (Real.exp_pos _).le) (mul_le_mul_of_nonneg_left h2 P.out.r_pos.le) 2
  have h4 := one_le_mul_of_one_le_of_one_le (P.one_le _ (P.out.ends he')) (P.one_le _ (P.out.ends (P.out.gluing.pairs.mem _ he')))
  refine (h1.trans_le h3).trans_le ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_right (sq_nonneg _) h4

theorem s_mul_κ {e' : Σ c, (y c).dom.S} (he' : e' ∈ freeEnds y) : P.s * ‖P.κ e'‖ ≤ P.out.r := by
  have h1 := P.κ_le _ he'
  calc P.s * ‖P.κ e'‖ ≤ P.s * Real.exp (2 * Real.pi * (L' - L)) := mul_le_mul_of_nonneg_left h1 P.s_pos.le
    _ = P.out.r * (Real.exp (-2 * Real.pi * (L' - L)) * Real.exp (2 * Real.pi * (L' - L))) := by rw [s, mul_assoc]
    _ = P.out.r := by rw [← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]

/-- **The outer gluing in the inner coordinates**, with a small radius. -/
theorem gluing_s : IsEndGluing P.s univ P.dOut (P.out.𝔓.scale P.κ) P.out.Θ P.out.R :=
  P.out.gluing.rescale P.out.r_lt.le (isDiscs_dOut.mono P.out.ends) P.s_pos P.s_lt.le (fun _ he => κ_ne (P.out.ends he)) (fun _ he => s_mul_κ (P.out.ends he)) (fun _ he _ ht h => out_of_dOut (P.out.ends he) ht h) (fun _ he _ ht _ => dOut_of_out (P.out.ends he) ht) fun _ he => c_lt_scale he

theorem dom_s : (P.out.𝔓.scale P.κ).dom P.dOut P.s univ ⊆ P.out.𝔓.dom (endDiscs P.out.φ) P.out.r univ :=
  P.out.gluing.rescale_dom P.s_pos P.s_lt.le (fun _ he => κ_ne (P.out.ends he)) (fun _ he => s_mul_κ (P.out.ends he)) (fun _ he _ ht _ => dOut_of_out (P.out.ends he) ht) fun _ he => c_lt_scale he

/-! ## 3. All pairs -/

variable (P)

/-- The free punctures of the pieces which belong to the outer pairs. -/
def B : Set (Pt β) := {e | e ∈ P.F ∧ P.π e ∈ P.out.𝔓.A}

open Classical in
/-- All pairs of ends of the pieces. -/
def pairs : EndPairs (Pt β) :=
  ⟨P.pin.A ∪ P.B, fun e => if e ∈ P.pin.A then P.pin.σ e else if h : ∃ e₂ ∈ P.F, P.π e₂ = P.out.𝔓.σ (P.π e) then h.choose else e, fun e => if e ∈ P.pin.A then P.pin.c e else (P.out.𝔓.scale P.κ).c (P.π e)⟩

/-- `Θ' ∘ Θ_c`, continued to the common radius. -/
def Θ (p : Pt β) : α.dom.S := deepMap (P.out.𝔓.scale P.κ) P.dOut P.s P.out.Θ (P.π p)

variable {P}

theorem pairs_σ_B {e : Pt β} (he : e ∈ P.B) : P.pairs.σ e ∈ P.B ∧ P.π (P.pairs.σ e) = P.out.𝔓.σ (P.π e) := by
  have h1 := P.out.gluing.pairs.mem _ he.2
  have h : ∃ e₂ ∈ P.F, P.π e₂ = P.out.𝔓.σ (P.π e) := exists_F (P.out.ends h1)
  have h2 : P.pairs.σ e = h.choose := (if_neg he.1.2).trans (dif_pos h)
  obtain ⟨h3, h4⟩ := h.choose_spec
  rw [h2]
  exact ⟨⟨h3, by rw [h4]; exact h1⟩, h4⟩

theorem pairs_c_B {e : Pt β} (he : e ∈ P.B) : P.pairs.c e = (P.out.𝔓.scale P.κ).c (P.π e) := if_neg he.1.2

theorem pairs_sub : P.pairs.A ⊆ freeEnds (piece β) := union_subset P.pin_sub fun _ he => he.1.1

theorem exists_B {e' : Σ c, (y c).dom.S} (he' : e' ∈ P.out.𝔓.A) : ∃ e ∈ P.B, P.π e = e' := by
  obtain ⟨e, he, rfl⟩ := exists_F (P := P) (P.out.ends he')
  exact ⟨e, ⟨he, he'⟩, rfl⟩

/-- **The gluing at all pairs.** -/
theorem isEndGluing : IsEndGluing P.r univ (endDiscs P.φ) P.pairs P.Θ P.out.R :=
  P.gluing_inn.nest (𝔓 := P.pairs) (B := P.B) (ε := P.π) (gluing_s.enlarge P.s_pos (P.s_le.trans P.out_le) P.r_lt.le) rfl (P.isDiscs.mono pairs_sub) (fun _ he => he.1.2) (fun _ he => ⟨if_pos he, if_pos he⟩)
    (fun _ he => ⟨he.2, (pairs_σ_B he).1, (pairs_σ_B he).2, pairs_c_B he⟩) (π_injOn.mono fun _ he => he.1) (fun _ he' => exists_B he') fun _ he p hp => ⟨(mem_dOut he.1).2 ⟨p, hp, rfl⟩, dOut_h he.1 hp⟩

/-- At the centres of the discs and at points of small depth nothing is continued. -/
theorem Θ_eq {p : Pt β} (hp : p ∈ P.pin.dom (endDiscs P.φ) P.r univ) (h : ∀ e ∈ P.F, p ∈ (endDiscs P.φ).D e → p = e ∨ Real.exp (-2 * Real.pi * (L + 4)) ≤ ‖(endDiscs P.φ).h e p‖) : P.Θ p = P.out.Θ (P.π p) := by
  refine IsEndGluing.deepMap_of_not_deep fun e' ⟨he', h1, h2, h3, h4⟩ => ?_
  obtain ⟨e, he, rfl⟩ := exists_F (P := P) (P.out.ends he')
  have h5 := back_F he hp h2
  rw [dOut_h he h5] at h3 h4
  rcases h e he h5 with rfl | h6
  · rw [(P.self_mem_disc he.1).2, norm_zero, mul_zero] at h3
    exact h1 (norm_le_zero_iff.1 h3)
  · exact absurd (scale_c_lt he') (not_lt.2 ((mul_le_mul_of_nonneg_left h6 P.s_pos.le).trans h4))

theorem Θ_F {e : Pt β} (he : e ∈ P.F) : P.Θ e = P.out.Θ (P.π e) :=
  Θ_eq (F_dom he (P.self_mem_disc he.1).1) fun _ he' h => Or.inl (P.eq_of_mem_disc he.1 he'.1 h)

theorem mem_dom {p : Pt β} (hp : p ∈ P.pairs.dom (endDiscs P.φ) P.r univ) : p ∈ P.pin.dom (endDiscs P.φ) P.r univ ∧ P.π p ∈ (P.out.𝔓.scale P.κ).dom P.dOut P.r univ := by
  have h1 : p ∈ P.pin.dom (endDiscs P.φ) P.r univ := ⟨mem_univ _, fun e he hc hpe => by
    have h2 : P.pairs.c e = P.pin.c e := if_pos he
    rw [← h2] at hc ⊢
    exact hp.2 e (Or.inl he) hc hpe⟩
  refine ⟨h1, mem_univ _, fun e' he' hc hpe => ?_⟩
  obtain ⟨e, he, rfl⟩ := exists_B he'
  have h2 := back_F he.1 h1 hpe
  rw [dOut_h he.1 h2, ← pairs_c_B he]
  exact hp.2 e (Or.inr he) (by rw [pairs_c_B he]; exact hc) h2

theorem isOpen_dom_pin : IsOpen (P.pin.dom (endDiscs P.φ) P.r univ) :=
  isOpen_dom_endDiscs P.gluing_inn.discs ((finite_freeEnds _).subset P.pin_sub) P.r_pos P.r_lt.le P.gluing_inn.pairs.c_lt

theorem holChart_φ {e : Pt β} (he : e ∈ freeEnds (piece β)) : (piece β e.1).dom.IsHolChart (P.φ e) e.2 := ((P.inn e.1.1).isDisc (inner e) he).choose

theorem hol_Θ {i : Σ c, K c} {x : (piece β i).dom.S} (h : (⟨i, x⟩ : Pt β) ∈ P.pairs.dom (endDiscs P.φ) P.r univ) : Intertwines (piece β i).dom.j α.dom.j (fun x => P.Θ ⟨i, x⟩) x := by
  obtain ⟨h1, h2⟩ := mem_dom h
  exact intertwines_deepMap (π := P.π) (ε := P.π) (B := P.B) (σ := P.pairs.σ) gluing_s P.s_pos P.s_lt P.r_lt.le (P.isDiscs.mono fun _ he => he.1.1) ((finite_freeEnds _).subset fun _ he => he.1.1) (fun _ he => holChart_φ he.1.1) isOpen_dom_pin
    (fun _ _ => mem_univ _) (fun _ he _ hp => F_dom he.1 hp) (fun _ he => ⟨he.2, pairs_σ_B he⟩) (fun _ he' => exists_B he') (fun _ he p hp => ⟨(mem_dOut he.1).2 ⟨p, hp, rfl⟩, dOut_h he.1 hp⟩) (fun _ he _ hp h => back_F he.1 hp h)
    (fun i x hx hx' => Intertwines.comp (θ := fun x => P.Θc i.1 ⟨i.2, x⟩) (P.out.hol _ _ (dom_s hx')) (hol_π hx)) h1 h2

/-! ## 4. The maps -/

/-- The map of `y_c` off the coordinate discs of the outer decomposition. -/
theorem map_out {p : Pt β} (hp : p ∈ P.pin.dom (endDiscs P.φ) P.r univ) (h1 : ∀ e ∈ P.F, p ≠ e) (h2 : ∀ e ∈ P.F, p ∈ (endDiscs P.φ).D e → 1 ≤ ‖P.κ (P.π e) * (endDiscs P.φ).h e p‖) :
    (y p.1.1).data.u (P.Θc p.1.1 (inner p)) = α.data.u (P.out.Θ (P.π p)) ∧ (y p.1.1).data.a (P.Θc p.1.1 (inner p)) = α.data.a (P.out.Θ (P.π p)) + P.out.c p.1.1 := by
  refine P.out.map p.1.1 (P.Θc p.1.1 (inner p)) (fun h => ?_) fun e' he' h => ?_
  · have h3 : P.π p ∈ freeEnds y := by
      rcases h with (h | ⟨z, h⟩) | (h | ⟨z, h⟩)
      · exact Or.inr h
      · exact absurd h (P.not_iface _ _ _)
      · exact Or.inl h
      · exact absurd h (P.not_iface _ _ _)
    obtain ⟨e, he, h4⟩ := exists_F (P := P) h3
    exact h1 e he (π_eq he hp (P.self_mem_disc he.1).1 h4.symm)
  · obtain ⟨e, he, rfl⟩ := exists_F (P := P) he'
    obtain ⟨h3, h4⟩ := dOut_of_out he' h
    have h5 := back_F he hp h3
    have h6 := P.out.discs.lt _ he' _ h
    change ‖(endDiscs P.out.φ).h (P.π e) (P.π p)‖ < 1 at h6
    change (endDiscs P.out.φ).h (P.π e) (P.π p) = P.κ (P.π e) * P.dOut.h (P.π e) (P.π p) at h4
    rw [h4, dOut_h he h5] at h6
    exact absurd h6 (not_lt.2 (h2 e he h5))

/-- A point of depth `≤ L + 3` in the disc at an end. -/
theorem polar_mem {e : Pt β} (he : e ∈ freeEnds (piece β)) {z : ℝ × ℝ} (h0 : 0 < z.1) (hz : z.1 ≤ L + 3) :
    (⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩ : Pt β) ∈ (endDiscs P.φ).D e ∧ (endDiscs P.φ).h e ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩ = expPolar z ∧ Real.exp (-2 * Real.pi * (L + 4)) ≤ ‖expPolar z‖ ∧ expPolar z ≠ 0 ∧
      P.Θc e.1.1 (inner ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩) = (P.inn e.1.1).Θ (inner ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩) ∧ (⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩ : Pt β) ∈ P.pin.dom (endDiscs P.φ) P.r univ := by
  have h1 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  obtain ⟨h2, h3⟩ := symm_mem_endDiscs P.isDiscs he h1
  have h4 : Real.exp (-2 * Real.pi * (L + 4)) ≤ ‖expPolar z‖ := by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  -- the necks at `e` are long
  have h5 : ∀ e' ∈ P.pin.A, (⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩ : Pt β) ∈ (endDiscs P.φ).D e' → e = e' ∧ ‖P.pin.c e'‖ < (P.inn e.1.1).r * ‖(endDiscs P.φ).h e' ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩‖ := fun e' he' hp => by
    obtain rfl := P.isDiscs.disj e he e' (P.pin_sub he') _ h2 hp
    refine ⟨rfl, ?_⟩
    have h6 := (P.inn_exact e.1.1).long (inner e) he'
    have h7 : (endDiscs P.φ).h e ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩ = expPolar z := h3
    rw [h7]
    have h8 : Real.exp (-2 * Real.pi * (L + 4)) ≤ 1 := Real.exp_le_one_iff.2 (by have := P.hL; nlinarith [Real.pi_pos])
    have h9 := (P.inn e.1.1).r_pos
    have h10 := (P.inn e.1.1).r_lt
    have h11 := Real.exp_pos (-2 * Real.pi * (L + 4))
    refine lt_of_lt_of_le h6 ?_
    rw [pow_two]
    calc _ ≤ 1 * ((P.inn e.1.1).r * Real.exp (-2 * Real.pi * (L + 4))) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h4 h9.le
  refine ⟨h2, h3, h4, expPolar_ne_zero z, ?_, mem_univ _, fun e' he' _ hp => ?_⟩
  · refine IsEndGluing.deepMap_of_dom (U := univ) ⟨mem_univ _, fun e' he' _ hp => ?_⟩
    have h6 := (h5 (ix e.1.1 e') he' (P.mem_disc_iff.2 hp)).2
    exact h6.trans_eq (congrArg (fun w : ℂ => (P.inn e.1.1).r * ‖w‖) (P.endDiscs_h_ix e.1.1 e' (inner ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩)))
  · exact (h5 e' he' hp).2.trans_le (mul_le_mul_of_nonneg_right (P.inn_le _) (norm_nonneg _))

/-- **The map of `y_c` at depth `≤ L + 3`** in the discs of the pieces is that of `α`. -/
theorem map_polar {e : Pt β} (he : e ∈ freeEnds (piece β)) {z : ℝ × ℝ} (h0 : 0 < z.1) (hz : z.1 ≤ L + 3) :
    (y e.1.1).data.a ((P.inn e.1.1).Θ ⟨e.1.2, (piece β e.1).dom.polar (P.φ e) z⟩) = α.data.a (P.Θ ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩) + P.out.c e.1.1 ∧
      (y e.1.1).data.u ((P.inn e.1.1).Θ ⟨e.1.2, (piece β e.1).dom.polar (P.φ e) z⟩) = α.data.u (P.Θ ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.polar_mem he h0 hz
  have hu : ∀ e₂ ∈ P.F, (⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩ : Pt β) ∈ (endDiscs P.φ).D e₂ → e = e₂ := fun e₂ he₂ hp => P.isDiscs.disj e he e₂ he₂.1 _ h1 hp
  have hne : ∀ e₂ ∈ P.F, (⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩ : Pt β) ≠ e₂ := fun e₂ he₂ h => by
    obtain rfl := hu e₂ he₂ (by rw [h]; exact (P.self_mem_disc he₂.1).1)
    exact h4 (by rw [← h2, h]; exact (P.self_mem_disc he).2)
  rw [Θ_eq h6 fun e₂ he₂ hp => Or.inr (by obtain rfl := hu e₂ he₂ hp; rw [h2]; exact h3)]
  change (y e.1.1).data.a ((P.inn e.1.1).Θ (inner ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩)) = _ ∧ (y e.1.1).data.u ((P.inn e.1.1).Θ (inner ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩)) = _
  rw [← h5]
  by_cases hF : e ∈ P.F ∧ ‖P.κ (P.π e) * expPolar z‖ < 1
  · obtain ⟨heF, hlt⟩ := hF
    have he' := π_mem heF
    have hκ := κ_ne (P := P) he'
    obtain ⟨z', hz', -⟩ := exists_expPolar_eq (mul_ne_zero hκ h4)
    have h7 := π_symm heF hlt
    rw [mul_div_cancel_left₀ _ hκ, ← hz'] at h7
    rw [← hz', GWMemoir.norm_expPolar] at hlt
    have h8 : 0 < z'.1 := by
      have := Real.exp_lt_one_iff.1 hlt
      nlinarith [Real.pi_pos]
    have h9 : z'.1 ≤ L' + 1 := by
      have h10 : ‖expPolar z‖ ≤ ‖expPolar z'‖ := by
        rw [hz', norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) (P.one_le _ he')
      rw [GWMemoir.norm_expPolar, GWMemoir.norm_expPolar] at h10
      have := Real.exp_le_exp.1 h10
      have h11 : z'.1 ≤ z.1 := by nlinarith [Real.pi_pos]
      have := P.hLL
      linarith
    have h12 := P.out.map_end (P.π e) he' z'.1 z'.2 h8
    rw [P.hρ.of_le _ _ _ _ _ h9] at h12
    obtain ⟨h13, h14⟩ := Prod.mk.inj h12
    have h15 : P.π ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩ = ⟨e.1.1, (y e.1.1).dom.polar (P.out.φ (P.π e)) z'⟩ := h7
    have h16 : P.Θc e.1.1 (inner ⟨e.1, (piece β e.1).dom.polar (P.φ e) z⟩) = (y e.1.1).dom.polar (P.out.φ (P.π e)) z' := eq_of_heq (Sigma.mk.inj h15).2
    rw [h15]
    exact ⟨(congrArg (y e.1.1).data.a h16).trans h13, (congrArg (y e.1.1).data.u h16).trans h14⟩
  · obtain ⟨h7, h8⟩ := map_out h6 hne fun e₂ he₂ hp => by
      obtain rfl := hu e₂ he₂ hp
      rw [h2]; exact not_lt.1 fun h => hF ⟨he₂, h⟩
    exact ⟨h8, h7⟩

variable (P)

/-- **The composed decomposition** of `α` into the buildings `β_{c,b}`, at the depth `L`. -/
def comp : Decomposition ρ L (fun i : Σ c, K c => d i.1 i.2) (piece β) α where
  r := P.r
  r_pos := P.r_pos
  r_lt := P.r_lt
  φ := P.φ
  𝔓 := P.pairs
  Θ := P.Θ
  R := P.out.R
  ends := pairs_sub
  discs := P.isDiscs
  isDisc e he := (P.inn e.1.1).isDisc (inner e) he
  gluing := isEndGluing
  rest := P.out.rest
  hol _ _ h := hol_Θ h
  free i ζ hζ h := by
    have h1 : (⟨i, ζ⟩ : Pt β) ∈ P.F := ⟨hζ, fun h2 => h (Or.inl h2)⟩
    rw [Θ_F h1]
    exact P.out.free _ _ (π_mem h1) fun h2 => h (Or.inr ⟨h1, h2⟩)
  c i := (P.inn i.1).c i.2 + P.out.c i.1
  map i x hx h := by
    have h1 : (⟨i, x⟩ : Pt β) ∈ P.pin.dom (endDiscs P.φ) P.r univ := ⟨mem_univ _, fun e he _ hp => absurd hp (h e (P.pin_sub he))⟩
    obtain ⟨h2, h3⟩ := (P.inn i.1).map i.2 x hx fun e he hp => h (ix i.1 e) he (P.mem_disc_iff.2 hp)
    obtain ⟨h4, h5⟩ := map_out h1 (fun e he h6 => h e he.1 (h6 ▸ (P.self_mem_disc he.1).1)) fun e he hp => absurd hp (h e he.1)
    have h6 : P.Θc i.1 ⟨i.2, x⟩ = (P.inn i.1).Θ ⟨i.2, x⟩ := P.Θc_of_notMem (p := ⟨i, x⟩) fun e he => h e (P.pin_sub he)
    rw [Θ_eq h1 fun e he hp => absurd hp (h e he.1)]
    change (y i.1).data.u (P.Θc i.1 ⟨i.2, x⟩) = _ at h4
    change (y i.1).data.a (P.Θc i.1 ⟨i.2, x⟩) = _ at h5
    rw [h6] at h4 h5
    exact ⟨h2.trans h4, by rw [h3, h5]; ring⟩
  map_end e he s t hs := by
    refine ((P.inn e.1.1).map_end (inner e) he s t hs).trans ?_
    refine P.hρ.congr _ _ _ _ _ P.hL (fun z h0 hz => ?_) (s, t) hs
    obtain ⟨h1, h2⟩ := P.map_polar he h0 hz
    refine Prod.ext ?_ h2
    change (y e.1.1).data.a ((P.inn e.1.1).Θ ⟨e.1.2, (piece β e.1).dom.polar (P.φ e) z⟩) + (P.inn e.1.1).c e.1.2 = _
    rw [h1]; ring

/-! ## 5. Exactness -/

variable {P}

/-- A marked or nodal point of a piece lies in no disc. -/
theorem notMem_disc {i : Σ c, K c} {z : (piece β i).dom.S} (hz : z ∈ (piece β i).data.mark ∪ (piece β i).dom.nodalPts) : ∀ e ∈ freeEnds (piece β), (⟨i, z⟩ : Pt β) ∉ (endDiscs P.φ).D e := by
  intro e he hp
  obtain ⟨x, h1, -⟩ := exists_of_mem_endDiscs hp
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
  obtain rfl := eq_of_heq h1
  have hsp : z ∈ (piece β e.1).data.special := hz.elim (fun h => Or.inl (Or.inl (Or.inr h))) Or.inr
  have h2 : z = e.2 := (P.inn_exact e.1.1).clean (inner e) he z hsp ((P.mem_disc_iff (e := inner e) (p := ⟨e.1.2, z⟩)).1 hp)
  have hB := (piece β e.1).isBuilding
  rw [h2] at hz
  rcases hz with hz | hz
  · rcases he with he | he
    · exact disjoint_left.1 hB.neg_mark he hz
    · exact disjoint_left.1 hB.mark_pos hz he
  · exact disjoint_left.1 hB.free_nodal (he.elim (fun h => Or.inl (Or.inl h)) Or.inr) hz

theorem Θ_special {i : Σ c, K c} {z : (piece β i).dom.S} (hz : z ∈ (piece β i).data.mark ∪ (piece β i).dom.nodalPts) : P.Θ ⟨i, z⟩ = P.out.Θ ⟨i.1, (P.inn i.1).Θ ⟨i.2, z⟩⟩ := by
  have h := notMem_disc (P := P) hz
  rw [Θ_eq ⟨mem_univ _, fun e he _ hp => absurd hp (h e (P.pin_sub he))⟩ fun e he hp => absurd hp (h e he.1)]
  exact congrArg (fun x => P.out.Θ ⟨i.1, x⟩) (P.Θc_of_notMem (p := ⟨i, z⟩) fun e he => h e (P.pin_sub he))

/-- **The inner pairs are glued**: a building with one floor and without trivial cylinders has no interfaces. -/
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
  have h1 := cylJoined_eq (P := P) ((P.inn_exact e.1.1).joined _ he1 h0)
  rcases (hG.eq_iff _ (hd _ he1 h0).1 _ (hd _ hσ ((hG.pairs.c_σ _ he1).trans h0)).1).1 h1 with h2 | ⟨e₂, he₂, h2, h3, -⟩
  · exact hG.pairs.ne _ he1 h2.symm
  · exact (hd _ he1 h0).2 e₂ he₂ h2 h3.1

/-- **The composed decomposition is exact**, for the coordinates of the inner decompositions. -/
theorem comp_isExact : P.comp.IsExact fun i => P.Ninn i.1 i.2 where
  coord e he := (P.inn_exact e.1.1).coord (inner e) he
  long e he := by
    have h0 := Real.exp_pos (-2 * Real.pi * (L + 4))
    rcases he with he | he
    · have h1 := (P.inn_exact e.1.1).long (inner e) he
      have h2 : P.comp.𝔓.c e = (P.inn e.1.1).𝔓.c (inner e) := if_pos he
      rw [h2]
      exact h1.trans_le (pow_le_pow_left₀ (mul_nonneg (P.inn e.1.1).r_pos.le h0.le) (mul_le_mul_of_nonneg_right (P.inn_le _) h0.le) 2)
    · have h2 : P.comp.𝔓.c e = (P.out.𝔓.scale P.κ).c (P.π e) := pairs_c_B he
      rw [h2]
      refine ((scale_c_le he.2).trans_lt (P.out_exact.long _ he.2)).trans_le (pow_le_pow_left₀ (mul_nonneg P.out.r_pos.le (Real.exp_pos _).le) ?_ 2)
      exact mul_le_mul P.out_le (Real.exp_le_exp.2 (by have := P.hLL; nlinarith [Real.pi_pos])) (Real.exp_pos _).le P.r_pos.le
  clean e he x hx hp := (P.inn_exact e.1.1).clean (inner e) he x hx ((P.mem_disc_iff (e := inner e) (p := ⟨e.1.2, x⟩)).1 hp)
  joined e he hc := by
    rcases he with he | he
    · exact absurd ((if_pos he).symm.trans hc) (pin_c_ne he)
    · have h1 : P.out.𝔓.c (P.π e) = 0 := by
        have h2 : (P.out.𝔓.scale P.κ).c (P.π e) = 0 := (pairs_c_B he).symm.trans hc
        exact (div_eq_zero_iff.1 h2).resolve_right (mul_ne_zero (κ_ne (P.out.ends he.2)) (κ_ne (P.out.ends (P.out.gluing.pairs.mem _ he.2))))
      obtain ⟨h2, h3⟩ := pairs_σ_B he
      change CylJoined α.data (P.Θ e) (P.Θ (P.pairs.σ e))
      rw [Θ_F he.1, Θ_F h2.1, h3]
      exact P.out_exact.joined _ he.2 h1
  free i ζ hζ h := by
    have h1 : (⟨i, ζ⟩ : Pt β) ∈ P.F := ⟨hζ, fun h2 => h (Or.inl h2)⟩
    change ∃ x ∈ _, CylJoined α.data (P.Θ ⟨i, ζ⟩) x
    rw [Θ_F h1]
    exact P.out_exact.free _ _ (π_mem h1) fun h2 => h (Or.inr ⟨h1, h2⟩)
  exists_free x hx := by
    refine (P.out_exact.exists_free x hx).imp_left ?_
    rintro ⟨c, ζ, hζ, h1, h2⟩
    obtain ⟨e, he, h3⟩ := exists_F (P := P) (e' := ⟨c, ζ⟩) hζ
    refine ⟨e.1, e.2, he.1, fun h => h.elim he.2 fun h => h1 (h3 ▸ h.2), ?_⟩
    change CylJoined α.data (P.Θ e) x
    rwa [Θ_F he, h3]
  mark x := by
    rw [P.out_exact.mark x]
    constructor
    · rintro ⟨c, z, hz, rfl⟩
      obtain ⟨b, w, hw, rfl⟩ := ((P.inn_exact c).mark z).1 hz
      exact ⟨⟨c, b⟩, w, hw, Θ_special (i := ⟨c, b⟩) (Or.inl hw)⟩
    · rintro ⟨⟨c, b⟩, w, hw, rfl⟩
      exact ⟨c, _, ((P.inn_exact c).mark _).2 ⟨b, w, hw, rfl⟩, (Θ_special (i := ⟨c, b⟩) (Or.inl hw)).symm⟩
  node i z z' h := by
    change s(P.Θ ⟨i, z⟩, P.Θ ⟨i, z'⟩) ∈ _
    rw [Θ_special (Or.inr ⟨_, h, Sym2.mem_mk_left _ _⟩), Θ_special (Or.inr ⟨_, h, Sym2.mem_mk_right _ _⟩)]
    exact P.out_exact.node _ _ _ ((P.inn_exact i.1).node _ _ _ h)
  exists_node x x' h := by
    obtain ⟨c, z, z', h1, rfl, rfl⟩ := P.out_exact.exists_node x x' h
    have h2 : (y c).data.IsNode z z' := ⟨h1, ((y c).isBuilding.floor_node z z' h1).resolve_right fun h => h.elim (P.not_iface _ _ _) (P.not_iface _ _ _)⟩
    obtain ⟨b, w, w', h3, rfl, rfl⟩ := (P.inn_exact c).exists_node z z' h2
    exact ⟨⟨c, b⟩, w, w', h3, Θ_special (i := ⟨c, b⟩) (Or.inr ⟨_, h3, Sym2.mem_mk_left _ _⟩), Θ_special (i := ⟨c, b⟩) (Or.inr ⟨_, h3, Sym2.mem_mk_right _ _⟩)⟩

end NestedPair

end SFT

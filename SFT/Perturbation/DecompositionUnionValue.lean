import SFT.Perturbation.DecompositionUnion

/-!
# The union of decompositions of the pieces, 3: the value

Blueprint for the consistent perturbations, D1.11. Fish–Hofer, arXiv 1808.07147, §18.3.

* `PieceDecs.Θ_shallow`: at the points of small depth the map of the union is the map of the decomposition of the piece.
* `PieceDecs.isCoreForm_inn`, `PieceDecs.isCoreForm_union`: a form `e` of `α` has forms on the cores of the union if and only if it vanishes on the trivial cylinders and its restrictions `e|_c` have forms on the cores of the decompositions of the pieces.
* **`PieceDecs.isCollarValue_union`**: if `v_c` is the value of the collar formula at `(α_c, e|_c)`, then the value at `(α, e)` is `∏_c v_c` for `e = 0` on the trivial cylinders, and `0` otherwise.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q]

namespace PieceDecs

variable {ρ : EndStraightening H} {L : ℝ} {α : Building H 3 (δ.δ 0).δ} [α.Partition] {K : α.floorPieces → Type} {d : ∀ c, K c → DiscFam δ} {β : ∀ c, K c → Building H 3 (δ.δ 0).δ} {P : PieceDecs ρ L α d β}
  [∀ c, Finite (K c)]

theorem mem_shallow_iff {M : ℝ} {c : α.floorPieces} {p : Σ b, (β c b).dom.S} : (ix c p : Pt β) ∈ P.union.shallow M ↔ p ∈ (P.inn c).shallow M := by
  constructor
  · intro h e he hp
    have h1 := h (ix c e) he (P.mem_disc_iff.2 hp)
    rwa [show (endDiscs P.union.φ).h (ix c e) (ix c p) = _ from P.endDiscs_h_ix c e p] at h1
  · intro h e he hp
    obtain ⟨x, h1, -⟩ := exists_of_mem_endDiscs hp
    obtain rfl : c = e.1.1 := congrArg (fun p : Pt β => p.1.1) h1
    have h2 := h (inner e) he (P.mem_disc_iff.1 hp)
    exact h2.trans_eq (congrArg norm (P.endDiscs_h_ix e.1.1 (inner e) p).symm)

theorem mem_core_iff {c : α.floorPieces} {b : K c} {x : (β c b).dom.S} : x ∈ P.union.core ⟨c, b⟩ ↔ x ∈ (P.inn c).core b := by
  constructor
  · intro h e he hp
    have h1 := h (ix c e) he (P.mem_disc_iff.2 hp)
    rwa [show (endDiscs P.union.φ).h (ix c e) ⟨⟨c, b⟩, x⟩ = _ from P.endDiscs_h_ix c e ⟨b, x⟩] at h1
  · intro h e he hp
    obtain ⟨x', h1, -⟩ := exists_of_mem_endDiscs hp
    obtain rfl : c = e.1.1 := congrArg (fun p : Pt β => p.1.1) h1
    have h2 := h (inner e) he ((P.mem_disc_iff (p := ⟨b, x⟩)).1 hp)
    exact h2.trans_eq (congrArg norm (P.endDiscs_h_ix e.1.1 (inner e) ⟨b, x⟩).symm)

/-- **At the points of small depth** the map of the union is that of the piece. -/
theorem Θ_shallow {c : α.floorPieces} {p : Σ b, (β c b).dom.S} (hp : p ∈ (P.inn c).shallow (L + 4)) : P.union.Θ (ix c p) = α.pieceIncl c ((P.inn c).Θ p) :=
  congrArg (α.pieceIncl c) (IsEndGluing.deepMap_of_dom ((P.inn_exact c).shallow_dom P.hL hp))

theorem Θ_core {c : α.floorPieces} {b : K c} {x : (β c b).dom.S} (hx : x ∈ (P.inn c).core b) : P.union.Θ ⟨⟨c, b⟩, x⟩ = α.pieceIncl c ((P.inn c).Θ ⟨b, x⟩) :=
  Θ_shallow (p := ⟨b, x⟩) (Decomposition.core_shallow (by linarith) hx)

/-- The differential of the map of the union. -/
theorem tm_Θ {c : α.floorPieces} {b : K c} {x : (β c b).dom.S} (hx : x ∈ (P.inn c).core b) (v : E2) :
    tm (NestedPair.piece β ⟨c, b⟩).dom α.dom (fun x => P.union.Θ ⟨⟨c, b⟩, x⟩) x v = tm (β c b).dom (α.piece c).dom (fun x => (P.inn c).Θ ⟨b, x⟩) x v := by
  have hL := P.hL
  have h1 : (⟨b, x⟩ : Σ b, (β c b).dom.S) ∈ (P.inn c).shallow (L + 4) := Decomposition.core_shallow (by linarith) hx
  have h2 : (fun x => P.union.Θ ⟨⟨c, b⟩, x⟩) =ᶠ[𝓝 x] fun x => α.pieceIncl c ((P.inn c).Θ ⟨b, x⟩) := by
    filter_upwards [((Decomposition.isOpen_shallow (D := P.inn c) (M := L + 4) (by linarith)).preimage continuous_sigmaMk).mem_nhds h1] with z hz using Θ_shallow (p := ⟨b, z⟩) hz
  have h3 := tm_comp (X := (β c b).dom) (Y := (α.piece c).dom) (Z := α.dom) (g := α.pieceIncl c) (f := fun x => (P.inn c).Θ ⟨b, x⟩) (x := x) ((α.agree_piece c).emb.mdiff _) ((P.inn_exact c).isLocalHolIso hL h1).mdifferentiableAt v
  refine (congrArg (fun L : E2 →L[ℝ] E2 => L v) h2.mfderiv_eq).trans (h3.trans ?_)
  exact congrArg (fun L : E2 →L[ℝ] E2 => L _) (NodedSurface.tm_incl α.dom (Building.isPart_pieceSet c).clopen _)

/-! ## Forms -/

/-- **The forms on the cores of a piece.** -/
theorem isCoreForm_inn {e : α.Forms} {eb : ∀ i, (NestedPair.piece β i).Forms} (hb : P.union.IsCoreForm e eb) (c : α.floorPieces) : (P.inn c).IsCoreForm (α.resForm c e) fun b => eb ⟨c, b⟩ where
  core b x hx v := by
    refine (hb.core ⟨c, b⟩ x (mem_core_iff.2 hx) v).trans ?_
    rw [tm_Θ hx, Building.resForm_eval, Θ_core hx]
  zero b x hx v := hb.zero ⟨c, b⟩ x (fun h => hx (mem_core_iff.1 h)) v
  off x hx v := by
    rw [Building.resForm_eval]
    refine hb.off _ (fun i y hy h => ?_) v
    obtain ⟨c', b⟩ := i
    rw [Θ_core (mem_core_iff.1 hy)] at h
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj (incl_eq h)
    exact hx b y (mem_core_iff.1 hy) (eq_of_heq h1)

/-- A form with forms on the cores vanishes on the trivial cylinders. -/
theorem vanishesOnCyl_of {e : α.Forms} {eb : ∀ i, (NestedPair.piece β i).Forms} (hb : P.union.IsCoreForm e eb) : Building.VanishesOnCyl e := fun x hx =>
  ContinuousLinearMap.ext fun v => hb.off x (fun i y _ h => not_trivial_Θ (P := P) ⟨i, y⟩ (show α.data.IsTrivialCyl (P.union.Θ ⟨i, y⟩) by rw [h]; exact hx)) v

/-- **The forms on the cores of the union.** -/
theorem isCoreForm_union {e : α.Forms} (he : Building.VanishesOnCyl e) {eb : ∀ i, (NestedPair.piece β i).Forms} (hb : ∀ c, (P.inn c).IsCoreForm (α.resForm c e) fun b => eb ⟨c, b⟩) : P.union.IsCoreForm e eb where
  core i x hx v := by
    obtain ⟨c, b⟩ := i
    have hx' := mem_core_iff.1 hx
    refine ((hb c).core b x hx' v).trans ?_
    rw [tm_Θ hx', Building.resForm_eval, Θ_core hx']
  zero i x hx v := (hb i.1).zero i.2 x (fun h => hx (mem_core_iff.2 h)) v
  off x hx v := by
    by_cases ht : α.data.IsTrivialCyl x
    · exact congrArg (fun L : E2 →L[ℝ] ℝ × E => L v) (he x ht)
    · obtain ⟨c, y, rfl⟩ := exists_incl ht
      rw [← Building.resForm_eval]
      exact (hb c).off y (fun b z hz h => hx ⟨c, b⟩ z (mem_core_iff.2 hz) ((Θ_core hz).trans (congrArg _ h))) v

open Classical in
/-- **The value of the collar formula for the union** is the product of the values of the pieces if `e` vanishes on the trivial cylinders, and `0` otherwise. -/
theorem isCollarValue_union [∀ c, Fintype (K c)] {Λ : ∀ c, K c → FormSpace δ → ℚ≥0} {e : α.Forms} {v : α.floorPieces → ℚ≥0} (hv : ∀ c, (P.inn c).IsCollarValue (Λ c) (α.resForm c e) (v c)) :
    P.union.IsCollarValue (fun i : Σ c, K c => Λ i.1 i.2) e (if Building.VanishesOnCyl e then ∏ c, v c else 0) := by
  constructor
  · intro eb hb
    rw [if_pos (vanishesOnCyl_of hb), Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun c _ => (hv c).1 _ (isCoreForm_inn hb c)
  · intro h
    split_ifs with he
    · by_contra h0
      have h1 : ∀ c, ∃ eb, (P.inn c).IsCoreForm (α.resForm c e) eb := fun c => by
        by_contra h2
        exact h0 (Finset.prod_eq_zero (Finset.mem_univ c) ((hv c).2 h2))
      choose eb heb using h1
      exact h ⟨fun i => eb i.1 i.2, isCoreForm_union he heb⟩
    · rfl

end PieceDecs

end SFT

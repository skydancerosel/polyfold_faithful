import SFT.Perturbation.UniqueSurfacesTest
import SFT.Perturbation.StraightMembersPoint
import SFT.Perturbation.OneFloorNear

/-!
# The maps of two pieces on the cores

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 4 (d).

Two exact decompositions, of depths which may be different, with isomorphisms `F_b` of the surfaces of the pieces such that `F_b[y] = [y]` and `Θ' ∘ F_b = Ξ ∘ Θ`.

* `uOf_eq_of_shift`: two points of a chart with one floor, whose maps differ on a set which contains the anchors by one shift, have the same `ũ` on this set: the shift is `0`, since the levels at the anchors are the same.
* **`exists_eqOn_uOf`**: the maps `ũ` of the parameters `q_b`, `q'_b` agree on given compact parts of the cores, if `Θ` maps every part into one floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData BuildingFamily BuildingDisks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {ρ : EndStraightening H}

/-! ## 1. The shift -/

/-- **The shift is `0`**: the points `q`, `q'` of a chart with one floor have the same levels at the anchors. -/
theorem uOf_eq_of_shift {X : ChartData δ} (hr : X.B.top = 0) {q q' : X.Sp 0} (hq : q ∈ X.O) (hq' : q' ∈ X.O) {C : Set (NodedSurface.sigma X.Y).S} (hA : (⋃ i, (X.A.Υ i : Set _)) ⊆ C) (hC : ∀ y ∈ C, y ∉ X.B.punct)
    (hv : ∀ y ∈ C, y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1) ∧ repVal X.𝓕.𝔅 X.L X.β q.1 y = tShift (gluedShift q.1.1 (flo X.hB y)) (uOf q y))
    (hv' : ∀ y ∈ C, y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1) ∧ repVal X.𝓕.𝔅 X.L X.β q'.1 y = tShift (gluedShift q'.1.1 (flo X.hB y)) (uOf q' y))
    {s : ℝ} (hs : ∀ y ∈ C, mval q' hq' y = ((mval q hq y).1 + s, (mval q hq y).2)) : EqOn (uOf q) (uOf q') C := by
  have hsh : ∀ (r : Fin X.B.top → ℝ) (i : Fin (X.B.top + 1)), gluedShift r i = 0 := fun r i => gluedShift_of_zero (fun j => absurd j.2 (by omega)) i
  have h1 : ∀ y ∈ C, uOf q' y = ((uOf q y).1 + s, (uOf q y).2) := fun y hy => by
    obtain ⟨a1, a2⟩ := hv y hy
    obtain ⟨b1, b2⟩ := hv' y hy
    rw [hsh, repVal_eq_mval hq a1 (hC y hy)] at a2
    rw [hsh, repVal_eq_mval hq' b1 (hC y hy), hs y hy] at b2
    have a3 : ((mval q hq y).1, X.L.emb (mval q hq y).2) = ((uOf q y).1 + 0, (uOf q y).2) := a2
    have b3 : ((mval q hq y).1 + s, X.L.emb (mval q hq y).2) = ((uOf q' y).1 + 0, (uOf q' y).2) := b2
    obtain ⟨a4, a5⟩ := Prod.mk.inj a3
    obtain ⟨b4, b5⟩ := Prod.mk.inj b3
    exact Prod.ext (by change (uOf q' y).1 = (uOf q y).1 + s; linarith) (b5.symm.trans a5)
  have h2 : X.level q' 0 = X.level q 0 := congrFun ((level_eq hq').trans (level_eq hq).symm) 0
  have h3 : X.level q' 0 = X.level q 0 + s := by
    have h4 : ∑ x ∈ X.A.Υ 0, (uOf q' x).1 = ∑ x ∈ X.A.Υ 0, (uOf q x).1 + (X.A.Υ 0).card * s := by
      rw [Finset.sum_congr rfl fun x hx => congrArg Prod.fst (h1 x (hA (mem_iUnion.2 ⟨0, hx⟩))), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h5 : ((X.A.Υ 0).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X.A.nonempty 0))
    change ((X.A.Υ 0).card : ℝ)⁻¹ * ∑ x ∈ X.A.Υ 0, (uOf q' x).1 = ((X.A.Υ 0).card : ℝ)⁻¹ * ∑ x ∈ X.A.Υ 0, (uOf q x).1 + s
    rw [h4, mul_add, inv_mul_cancel_left₀ h5]
  have h6 : s = 0 := by linarith
  subst h6
  exact fun y hy => Prod.ext (by rw [h1 y hy]; exact (add_zero _).symm) (by rw [h1 y hy])

/-! ## 2. The maps on the cores -/

variable [HasProperEmbedding E Q] [CompactSpace Q] {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ}

/-- **The maps `ũ` of the pieces of two exact decompositions agree on compact parts of the cores**, if there are isomorphisms `F_b` of the surfaces of the pieces with `F_b[y] = [y]` and `Θ' ∘ F_b = Ξ ∘ Θ`. The depths and the fields of discs may be different. It is used that `Θ` maps every part into one floor. -/
theorem exists_eqOn_uOf (hρ : IsStraightening ρ) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (hXb : ∀ b, (Xb b).IsFull) {C : ∀ b, Set (NodedSurface.sigma (Xb b).Y).S} (hC : ∀ b, Core (Xb b) (C b)) :
    ∀ᶠ σ : ℝ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∀ (L L' : ℝ), 0 < L → 0 < L' → ∀ (α α' : Building H 3 (δ.δ 0).δ) (Ξ : Building.Iso α α')
      (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (d : p.floorPieces → DiscFam δ) (D : Decomposition ρ L d β α)
      (N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y))
      (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (d' : p.floorPieces → DiscFam δ) (D' : Decomposition ρ L' d' β' α')
      (N' : ∀ b, ∀ y : (β' b).dom.S, Set (CoordAt (β' b).dom y)) (F : ∀ b, (β b).dom.Iso (β' b).dom),
      (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) → D.HasRatio Ψ σ → D'.HasRatio Ψ' σ → D.IsExact N → D'.IsExact N' → D.OneFloor → (∀ b z, (F b).φ (pieceAt Ψ b z).2 = (pieceAt Ψ' b z).2) →
      (∀ b (s : (β b).dom.S), (⟨b, s⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) D.r univ → (⟨b, (F b).φ s⟩ : Σ b, (β' b).dom.S) ∈ D'.𝔓.dom (endDiscs D'.φ) D'.r univ → D'.Θ ⟨b, (F b).φ s⟩ = Ξ.φ.φ (D.Θ ⟨b, s⟩)) →
      ∀ b, EqOn (uOf (q b)) (uOf (q' b)) (C b) := by
  have hC₁ : ∀ b, Core (Xb b) (C b ∪ ctrPts (Xb b)) := fun b => (hC b).union core_ctrPts
  choose η hη h1 using fun b => exists_free_lower (Xb b) (hC₁ b)
  filter_upwards [eventually_all.2 fun b => (Real.tendsto_exp_atTop.atTop_mul_const (hη b)).eventually_ge_atTop 2] with σ hσ
  refine ⟨fun b => {q | ∀ y ∈ C b ∪ ctrPts (Xb b), y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar q.1) ∧ repVal (Xb b).𝓕.𝔅 (Xb b).L (Xb b).β q.1 y = tShift (gluedShift q.1.1 (flo (Xb b).hB y)) (uOf q y)} ∩ {q | ∀ (hq : q ∈ (Xb b).O) {γ : Building H 3 (δ.δ 0).δ}, Building.Iso γ ((Xb b).glued q hq) → γ.IsPlain},
    fun b => inter_mem (visible_center' (hC₁ b)) ((hXb b).eventually_isPlain ((Building.isPlain_piece b).iso (Φb b))), ?_⟩
  intro L L' hL hL' α α' Ξ q hq β Ψ d D N q' hq' β' Ψ' d' D' N' F hqU₁ hqU₁' hr hr' hD hD' hfl hF hcomp b
  have hqU := fun b => (hqU₁ b).1
  have hqU' := fun b => (hqU₁' b).1
  have hp : ∀ y ∈ C b ∪ ctrPts (Xb b), y ∉ (Xb b).B.punct := fun y hy h => (hC₁ b).2 y hy (Or.inl h)
  have pl := (hqU₁ b).2 (hq b) (Ψ b)
  have pl' := (hqU₁' b).2 (hq' b) (Ψ' b)
  obtain ⟨i, hi⟩ := hfl b
  obtain ⟨c, hc⟩ := Ξ.comm_a
  obtain ⟨c₁, hc₁⟩ := (Ψ b).comm_a
  obtain ⟨c₂, hc₂⟩ := (Ψ' b).comm_a
  refine EqOn.mono subset_union_left (uOf_eq_of_shift (top_eq_zero Φb b) (hq b) (hq' b) (fun y hy => Or.inr (Or.inr hy)) hp (hqU b) (hqU' b) (s := c i + D'.c b - D.c b + c₂ 0 - c₁ 0) fun y hy => ?_)
  -- the point `[y]` of both pieces
  set z := (pieceAt Ψ b y).2 with hz
  have e1 : (Ψ b).φ.φ z = (Xb b).pr (q b) y := apply_pieceAt Ψ b y
  have e2 : (Ψ' b).φ.φ ((F b).φ z) = (Xb b).pr (q' b) y := (congrArg _ (hF b y)).trans (apply_pieceAt Ψ' b y)
  have hoff := hr.pieceAt_notMem (h1 b) (hσ b) hy (hqU b y hy).1
  have hoff' : ∀ e ∈ freeEnds β', (⟨b, (F b).φ z⟩ : Σ b, (β' b).dom.S) ∉ (endDiscs D'.φ).D e := by
    rw [hF b y]; exact hr'.pieceAt_notMem (h1 b) (hσ b) hy (hqU' b y hy).1
  have np : z ∉ (β b).data.punct := fun h => pr_notMem_punct (hq b) (hqU b y hy).1 (hp y hy) (by
    rw [← e1]; exact ((Ψ b).punct_iff z).2 h)
  have np' : (F b).φ z ∉ (β' b).data.punct := fun h => pr_notMem_punct (hq' b) (hqU' b y hy).1 (hp y hy) (by
    rw [← e2]; exact ((Ψ' b).punct_iff _).2 h)
  have sh : ∀ M, (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := fun M e he h => absurd h (hoff e he)
  have sh' : ∀ M, (⟨b, (F b).φ z⟩ : Σ b, (β' b).dom.S) ∈ D'.shallow M := fun M e he h => absurd h (hoff' e he)
  have nα := hD.notMem_punct hL hρ (sh _) np
  have hΘ := hcomp b z (hD.shallow_dom hL (sh _)) (hD'.shallow_dom hL' (sh' _))
  obtain ⟨a1, a2⟩ := D.map b z np hoff
  obtain ⟨b1, b2⟩ := D'.map b _ np' hoff'
  rw [hΘ, Ξ.comm_u _ nα] at b1
  rw [hΘ, hc _ nα, hi z (sh _)] at b2
  have a3 := (Ψ b).comm_u z np
  have b3 := (Ψ' b).comm_u _ np'
  have a4 := (hc₁ z np).trans (congrArg (fun m => (β b).data.a z + c₁ m) (pl.floor z))
  have b4 := (hc₂ _ np').trans (congrArg (fun m => (β' b).data.a ((F b).φ z) + c₂ m) (pl'.floor _))
  rw [e1] at a4
  rw [e2] at b4
  rw [e1] at a3
  rw [e2] at b3
  refine Prod.ext ?_ ?_
  · change ((Xb b).glued (q' b) (hq' b)).data.a _ = ((Xb b).glued (q b) (hq b)).data.a _ + _
    rw [a4, b4, a2, b2]; ring
  · change ((Xb b).glued (q' b) (hq' b)).data.u _ = ((Xb b).glued (q b) (hq b)).data.u _
    rw [a3, b3, a1, b1]

end SFT

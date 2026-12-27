import SFT.Perturbation.UniqueSurfacesTest
import SFT.Perturbation.StraightMembersPoint
import SFT.Perturbation.DecompositionEquiv

/-!
# The maps of two pieces on the cores

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 4 (d).

Two exact decompositions, of depths which may be different, with isomorphisms `F_b` of the surfaces of the pieces such that `F_b[y] = [y]` and `Θ' ∘ F_b = Ξ ∘ Θ`.

* **`Decomposition.IsExact.exists_floor`**: `Θ` maps the part of a connected piece above the depth `L + 1` into one floor of `α`. Here the connectedness of the piece is used, through its nodes too.
* `uOf_eq_of_shift`: two points of a chart with one floor, whose maps differ on a set which contains the anchors by one shift, have the same `ũ` on this set: the shift is `0`, since the levels at the anchors are the same.
* **`exists_eqOn_uOf`**: the maps `ũ` of the parameters `q_b`, `q'_b` agree on given compact parts of the cores.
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

/-! ## 1. One floor -/

section Floor

variable {K : Type} [Finite K] {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

/-- The floor of `Θ` is the same at all points of the disc at an end above the depth `L + 4`. -/
theorem Decomposition.IsExact.floor_disc (hD : D.IsExact N) (hL : 0 < L) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) {y : (β e.1).dom.S} (hy : (⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e)
    (hs : (⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4)) : α.data.floor (D.Θ ⟨e.1, y⟩) = α.data.floor (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) (1, 0)⟩) := by
  have ht : ball (0 : ℂ) 1 ⊆ (D.φ e).target := fun z hz => mem_target_of_isDiscs D.discs he (mem_ball_zero_iff.1 hz)
  have hm : ∀ z : ℝ × ℝ, 0 < z.1 → z.1 < L + 4 → (⟨e.1, (β e.1).dom.polar (D.φ e) z⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun z h0 hz => by
    have h1 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    obtain ⟨h2, h3⟩ := symm_mem_endDiscs D.discs he h1
    intro e' he'' hp
    obtain rfl := D.discs.disj e he e' he'' _ h2 hp
    refine lt_of_lt_of_eq ?_ (congrArg norm h3).symm
    rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  let S : Set (ℝ × ℝ) := Ioo 0 (L + 4) ×ˢ univ
  have hS : IsPreconnected S := isPreconnected_Ioo.prod isPreconnected_univ
  have hfl : ∀ z ∈ S, ∀ z' ∈ S, α.data.floor (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩) = α.data.floor (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z'⟩) := by
    intro z hz z' hz'
    refine hS.constant (f := fun z => α.data.floor (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩)) (fun w hw => ContinuousAt.continuousWithinAt ?_) hz hz'
    have h1 : ‖expPolar w‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos, hw.1.1])
    have h2 : ContinuousAt (fun z => (β e.1).dom.polar (D.φ e) z) w := ContinuousAt.comp (g := (D.φ e).symm) ((D.φ e).continuousAt_symm (ht (mem_ball_zero_iff.2 h1))) continuous_expPolar.continuousAt
    have h3 := (hD.isLocalHolIso hL (hm w hw.1.1 hw.1.2)).mdifferentiableAt.continuousAt
    have h4 : ContinuousAt (fun z => D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩) w := ContinuousAt.comp (g := fun y => D.Θ ⟨e.1, y⟩) h3 h2
    exact ContinuousAt.comp (g := α.data.floor) α.isBuilding.floor_const.continuous.continuousAt h4
  obtain ⟨h1, h2⟩ := mem_endDiscs.1 hy
  have h5 : Real.exp (-2 * Real.pi * (L + 4)) < ‖D.φ e y‖ := lt_of_lt_of_eq (hs e he hy) (congrArg norm (endDiscs_h D.φ e y))
  have h3 : D.φ e y ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans h5)
  obtain ⟨⟨s, t⟩, hz, -⟩ := exists_expPolar_eq h3
  have h4 : (β e.1).dom.polar (D.φ e) (s, t) = y := by rw [NodedSurface.polar, hz, (D.φ e).left_inv h1]
  rw [← hz, GWMemoir.norm_expPolar] at h2 h5
  have h6 := Real.exp_lt_one_iff.1 h2
  have h7 := Real.exp_lt_exp.1 h5
  have h8 := hfl (s, t) ⟨⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, mem_univ _⟩ (1, 0) ⟨⟨one_pos, by linarith⟩, mem_univ _⟩
  rwa [h4] at h8

/-- **A connected piece goes to one floor of `α`**, above the depth `L + 1`. Without the connectedness different components of the piece could go to different floors; at the nodes of the piece the floor does not change, since `Θ` maps no nodal point to an interface puncture. -/
theorem Decomposition.IsExact.exists_floor (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) {b : K} (pl : (β b).IsPlain) (hc : (β b).cls.IsConn) :
    ∃ i, ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 1) → α.data.floor (D.Θ ⟨b, y⟩) = i := by
  classical
  let g : (β b).dom.S → ℕ := fun y => if h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩ then
    α.data.floor (D.Θ ⟨b, (β b).dom.polar (D.φ ⟨b, h.choose.1⟩) (1, 0)⟩) else α.data.floor (D.Θ ⟨b, y⟩)
  have hdisc : ∀ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩ → g y = α.data.floor (D.Θ ⟨b, (β b).dom.polar (D.φ ⟨b, e.1⟩) (1, 0)⟩) := fun e y hy => by
    have h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩ := ⟨e, hy⟩
    have h1 : h.choose = e := Subtype.ext (eq_of_heq (Sigma.mk.inj (D.discs.disj _ h.choose.2 _ e.2 _ h.choose_spec hy)).2)
    refine (dif_pos h).trans ?_
    rw [h1]
  have hsh : ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → g y = α.data.floor (D.Θ ⟨b, y⟩) := fun y hy => by
    by_cases h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩
    · obtain ⟨e, he⟩ := h
      exact (hdisc e y he).trans (hD.floor_disc hL (e := ⟨b, e.1⟩) e.2 he hy).symm
    · exact dif_neg h
  have hoff : ∀ y, (¬ ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩) → ∀ M, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := fun y h M => by
    rintro ⟨a, z⟩ he h1
    obtain ⟨_, h2, -, -⟩ := exists_of_mem_endDiscs h1
    obtain rfl : b = a := congrArg Sigma.fst h2
    exact absurd ⟨⟨z, he⟩, h1⟩ h
  have hloc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    by_cases h : ∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩
    · obtain ⟨e, he⟩ := h
      filter_upwards [(((isTop_endDiscs D.discs).isOpen _ e.2).preimage (continuous_sigmaMk (i := b))).mem_nhds he] with y' hy'
      rw [hdisc e y' hy', hdisc e y he]
    · have h1 := hoff y h (L + 4)
      filter_upwards [((isOpen_shallow (D := D) (M := L + 4) (by linarith)).preimage (continuous_sigmaMk (i := b))).mem_nhds h1,
        (hD.isLocalHolIso hL h1).mdifferentiableAt.continuousAt.eventually ((IsLocallyConstant.iff_eventually_eq _).1 α.isBuilding.floor_const _)] with y' k1 k2
      rw [hsh y' k1, hsh y h1, k2]
  have hnode : ∀ x y, s(x, y) ∈ (β b).dom.nodes → g x = g y := fun x y hxy => by
    have k : ∀ z ∈ (β b).dom.nodalPts, z ∉ (β b).data.punct ∧ ∀ M, (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := fun z hz => by
      have k1 : z ∉ (β b).data.punct := fun h => by
        rw [pl.punct] at h
        exact disjoint_left.1 (β b).isBuilding.isShape.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) hz
      refine ⟨k1, hoff z ?_⟩
      rintro ⟨e, h⟩
      have := hD.clean ⟨b, e.1⟩ e.2 z (Or.inr hz) h
      exact k1 (by rw [pl.punct, this]; exact e.2)
    obtain ⟨k1, k2⟩ := k x ⟨_, hxy, Sym2.mem_mk_left _ _⟩
    obtain ⟨-, k4⟩ := k y ⟨_, hxy, Sym2.mem_mk_right _ _⟩
    rw [hsh x (k2 _), hsh y (k4 _)]
    have m1 := hD.notMem_punct hL hρ (k2 _) k1
    rcases α.isBuilding.floor_node _ _ (hD.node b x y hxy) with h | h | h
    · exact h
    · exact absurd (Or.inl (Or.inr ⟨_, h⟩)) m1
    · exact absurd (Or.inr (Or.inr ⟨_, h⟩)) m1
  by_cases h : Nonempty (β b).dom.S
  · obtain ⟨x₀⟩ := h
    exact ⟨g x₀, fun y hy => (hsh y (shallow_mono (by linarith) hy)).symm.trans (eq_of_locallyConstant hloc hnode (Building.pieceOf_eq_of_isConn hc y x₀))⟩
  · exact ⟨0, fun y => (h ⟨y⟩).elim⟩

end Floor

/-! ## 2. The shift -/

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

/-! ## 3. The maps on the cores -/

variable [HasProperEmbedding E Q] [CompactSpace Q] {p : Building H 3 (δ.δ 0).δ} {Xb : p.floorPieces → ChartData δ}

/-- **The maps `ũ` of the pieces of two exact decompositions agree on compact parts of the cores**, if there are isomorphisms `F_b` of the surfaces of the pieces with `F_b[y] = [y]` and `Θ' ∘ F_b = Ξ ∘ Θ`. The depths and the fields of discs may be different. -/
theorem exists_eqOn_uOf (hρ : IsStraightening ρ) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) {C : ∀ b, Set (NodedSurface.sigma (Xb b).Y).S} (hC : ∀ b, Core (Xb b) (C b)) :
    ∀ᶠ σ : ℝ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∀ (L L' : ℝ), 0 < L → 0 < L' → ∀ (α α' : Building H 3 (δ.δ 0).δ) (Ξ : Building.Iso α α')
      (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (d : p.floorPieces → DiscFam δ) (D : Decomposition ρ L d β α)
      (N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y))
      (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (d' : p.floorPieces → DiscFam δ) (D' : Decomposition ρ L' d' β' α')
      (N' : ∀ b, ∀ y : (β' b).dom.S, Set (CoordAt (β' b).dom y)) (F : ∀ b, (β b).dom.Iso (β' b).dom),
      (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) → D.HasRatio Ψ σ → D'.HasRatio Ψ' σ → D.IsExact N → D'.IsExact N' → (∀ b z, (F b).φ (pieceAt Ψ b z).2 = (pieceAt Ψ' b z).2) →
      (∀ b (s : (β b).dom.S), (⟨b, s⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) D.r univ → (⟨b, (F b).φ s⟩ : Σ b, (β' b).dom.S) ∈ D'.𝔓.dom (endDiscs D'.φ) D'.r univ → D'.Θ ⟨b, (F b).φ s⟩ = Ξ.φ.φ (D.Θ ⟨b, s⟩)) →
      ∀ b, EqOn (uOf (q b)) (uOf (q' b)) (C b) := by
  have hcn : ∀ b, ((Xb b).glued (Xb b).center (Xb b).center_mem).cls.IsConn := fun b => by
    rw [cls_eq_of_iso (Φb b)]; exact Building.cls_pieceBuilding_isConn b
  have ht : ∀ b, ((Xb b).glued (Xb b).center (Xb b).center_mem).data.top = 0 := fun b => (Φb b).top.trans (Building.top_pieceBuilding _ _ b)
  have hC₁ : ∀ b, Core (Xb b) (C b ∪ ctrPts (Xb b)) := fun b => (hC b).union core_ctrPts
  choose η hη h1 using fun b => exists_free_lower (Xb b) (hC₁ b)
  filter_upwards [eventually_all.2 fun b => (Real.tendsto_exp_atTop.atTop_mul_const (hη b)).eventually_ge_atTop 2] with σ hσ
  refine ⟨fun b => {q | ∀ y ∈ C b ∪ ctrPts (Xb b), y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar q.1) ∧ repVal (Xb b).𝓕.𝔅 (Xb b).L (Xb b).β q.1 y = tShift (gluedShift q.1.1 (flo (Xb b).hB y)) (uOf q y)}, fun b => visible_center' (hC₁ b), ?_⟩
  -- the compact sets lie off the discs
  have key : ∀ {L : ℝ} {α : Building H 3 (δ.δ 0).δ} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {d : p.floorPieces → DiscFam δ}
      (D : Decomposition ρ L d β α), D.HasRatio Ψ σ → ∀ b y, y ∈ C b ∪ ctrPts (Xb b) → y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1) → ∀ e ∈ freeEnds β, pieceAt Ψ b y ∉ (endDiscs D.φ).D e := by
    intro L α q hq β Ψ d D hr b y hy hd e he h
    obtain ⟨e, rfl⟩ := exists_endAt Ψ he
    obtain ⟨s, k1, k2, k3⟩ := exists_of_mem_endDiscs h
    obtain ⟨ζ, k4, k5, k6, -⟩ := hr e _ k3
    have k7 : (⟨e.1.1, (D.φ (endAt Ψ e)).symm (D.φ (endAt Ψ e) s)⟩ : Σ b, (β b).dom.S) = ⟨e.1.1, s⟩ := congrArg (Sigma.mk _) ((D.φ (endAt Ψ e)).left_inv k2)
    have k8 : pieceAt Ψ b y = endPt Ψ e ζ := k1.trans (k7.symm.trans k5)
    obtain ⟨⟨b', w⟩, hw⟩ := e
    obtain rfl : b = b' := congrArg Sigma.fst k8
    have hw : w ∈ (Xb b).B.neg ∪ (Xb b).B.pos := hw
    have k10 : (Xb b).pr (q b) y = (Xb b).pr (q b) (((Xb b).𝓕.𝔅.free w hw).symm ζ) := (Ψ b).φ.symm.φ.injective (eq_of_heq (Sigma.mk.inj k8).2)
    have k11 : ((Xb b).𝓕.𝔅.free w hw).symm ζ = y := MultiDisks.eq_of_proj_eq _ (free_symm_dom hw k4.le (q b)) hd k10.symm
    have k12 := h1 b w hw ζ (by rw [k11]; exact hy)
    have k13 := mul_le_mul_of_nonneg_left k12 (Real.exp_pos σ).le
    linarith [hσ b]
  intro L L' hL hL' α α' Ξ q hq β Ψ d D N q' hq' β' Ψ' d' D' N' F hqU hqU' hr hr' hD hD' hF hcomp b
  have hp : ∀ y ∈ C b ∪ ctrPts (Xb b), y ∉ (Xb b).B.punct := fun y hy h => (hC₁ b).2 y hy (Or.inl h)
  obtain ⟨pl, cn⟩ := ChartData.isPlain_of_iso (hcn b) (ht b) (hq b) (Ψ b)
  obtain ⟨pl', -⟩ := ChartData.isPlain_of_iso (hcn b) (ht b) (hq' b) (Ψ' b)
  obtain ⟨i, hi⟩ := hD.exists_floor hL hρ pl cn
  obtain ⟨c, hc⟩ := Ξ.comm_a
  obtain ⟨c₁, hc₁⟩ := (Ψ b).comm_a
  obtain ⟨c₂, hc₂⟩ := (Ψ' b).comm_a
  refine EqOn.mono subset_union_left (uOf_eq_of_shift (top_eq_zero Φb b) (hq b) (hq' b) (fun y hy => Or.inr (Or.inr hy)) hp (hqU b) (hqU' b) (s := c i + D'.c b - D.c b + c₂ 0 - c₁ 0) fun y hy => ?_)
  -- the point `[y]` of both pieces
  set z := (pieceAt Ψ b y).2 with hz
  have e1 : (Ψ b).φ.φ z = (Xb b).pr (q b) y := apply_pieceAt Ψ b y
  have e2 : (Ψ' b).φ.φ ((F b).φ z) = (Xb b).pr (q' b) y := (congrArg _ (hF b y)).trans (apply_pieceAt Ψ' b y)
  have hoff := key D hr b y hy (hqU b y hy).1
  have hoff' : ∀ e ∈ freeEnds β', (⟨b, (F b).φ z⟩ : Σ b, (β' b).dom.S) ∉ (endDiscs D'.φ).D e := by
    rw [hF b y]; exact key D' hr' b y hy (hqU' b y hy).1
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

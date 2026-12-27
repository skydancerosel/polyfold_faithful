import SFT.Perturbation.DecompositionTransport
import SFT.Perturbation.DecompositionForms

/-!
# The floors in which the parts of a decomposition lie

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

Let `D` be an exact decomposition of `α` into buildings `β_b` with one floor. The shift of the floors of `α` acts on the map of `β_b` as one shift only if `Θ` maps `β_b` into one floor of `α`, up to the points of large depth.

* `eq_of_locallyConstant`: a locally constant function which agrees at nodal pairs is constant on a connected building.
* `Decomposition.IsExact.exists_floorFun`: the floor of `Θ` is a locally constant function on `β_b` which agrees at nodal pairs.
* **`Decomposition.OneFloor`**: `Θ` maps every `β_b` into one floor. **`Decomposition.IsExact.oneFloor_of_isConn`**: this holds if the `β_b` are connected.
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

/-- **A locally constant function which agrees at nodal pairs is constant**, if all points belong to one piece. -/
theorem eq_of_locallyConstant {X : NodedSurface} {A : Type} {g : X.S → A} (hg : IsLocallyConstant g) (hn : ∀ x y, s(x, y) ∈ X.nodes → g x = g y) {x y : X.S} (h : X.pieceOf x = X.pieceOf y) : g x = g y := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let G : X.Quo → A := Quot.lift g hn
  have hG : Continuous G := continuous_quot_lift hn hg.continuous
  have h1 : connectedComponent (Quot.mk _ x : X.Quo) = connectedComponent (Quot.mk _ y) := ConnectedComponents.coe_eq_coe.1 h
  have h2 := hG.image_connectedComponent_eq_singleton (Quot.mk _ x : X.Quo)
  have h3 : G (Quot.mk _ y) ∈ G '' connectedComponent (Quot.mk _ x : X.Quo) := ⟨_, by rw [h1]; exact mem_connectedComponent, rfl⟩
  rw [h2] at h3
  exact (mem_singleton_iff.1 h3).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {ρ : EndStraightening H}
  {K : Type} [Finite K] {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

namespace Perturbation

/-- The point `(s, t)`, `0 < s < M`, of a disc has depth `< M`. -/
theorem polar_shallow {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) {z : ℝ × ℝ} (h0 : 0 < z.1) {M : ℝ} (hz : z.1 < M) : (⟨e.1, (β e.1).dom.polar (D.φ e) z⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := by
  have h1 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  obtain ⟨h2, h3⟩ := symm_mem_endDiscs D.discs he h1
  intro e' he'' hp
  obtain rfl := D.discs.disj e he e' he'' _ h2 hp
  refine lt_of_lt_of_eq ?_ (congrArg norm h3).symm
  rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

theorem self_notMem_shallow {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (M : ℝ) : e ∉ D.shallow M := fun h => by
  have h1 := (D.isDisc _ he).choose
  have h2 : e ∈ (endDiscs D.φ).D e := mem_endDiscs.2 ⟨h1.1, by rw [h1.2.1, norm_zero]; exact one_pos⟩
  have h3 := h e he h2
  rw [show (endDiscs D.φ).h e e = 0 from (endDiscs_h D.φ e e.2).trans h1.2.1, norm_zero] at h3
  exact absurd h3 (Real.exp_pos _).not_gt

end Perturbation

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

/-- **The floor of `Θ` as a function on the piece**: there is a locally constant function on `β_b`, equal at the two points of each nodal pair, which is the floor of `Θ(y)` at all points `y` of small depth. At the nodes the floor does not change, since `Θ` maps no nodal point to an interface puncture. -/
theorem Decomposition.IsExact.exists_floorFun (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) {b : K} (pl : (β b).IsPlain) :
    ∃ g : (β b).dom.S → ℕ, IsLocallyConstant g ∧ (∀ x y, s(x, y) ∈ (β b).dom.nodes → g x = g y) ∧ ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → g y = α.data.floor (D.Θ ⟨b, y⟩) := by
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
  exact ⟨g, hloc, hnode, hsh⟩

/-- **`Θ` maps every part `β_b` into one floor of `α`**, at the points of small depth. For connected parts this always holds (`Decomposition.IsExact.oneFloor_of_isConn`); for a part which is not connected it follows if `Θ` is near the identity at one point of each component (`exists_oneFloorTest`). -/
def Decomposition.OneFloor (D : Decomposition ρ L d β α) : Prop := ∀ b, ∃ i : ℕ, ∀ y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → α.data.floor (D.Θ ⟨b, y⟩) = i

/-- **A connected piece goes to one floor of `α`.** Its connectedness is used through its nodes too. -/
theorem Decomposition.IsExact.oneFloor_of_isConn (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (pl : ∀ b, (β b).IsPlain) (hc : ∀ b, (β b).cls.IsConn) : D.OneFloor := fun b => by
  obtain ⟨g, hloc, hnode, hsh⟩ := hD.exists_floorFun hL hρ (pl b)
  by_cases h : Nonempty (β b).dom.S
  · obtain ⟨x₀⟩ := h
    exact ⟨g x₀, fun y hy => (hsh y hy).symm.trans (eq_of_locallyConstant hloc hnode (Building.pieceOf_eq_of_isConn (hc b) y x₀))⟩
  · exact ⟨0, fun y => (h ⟨y⟩).elim⟩

end SFT

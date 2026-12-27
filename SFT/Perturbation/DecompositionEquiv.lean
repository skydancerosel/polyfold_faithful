import SFT.Perturbation.DecompositionUnique
import SFT.Perturbation.DecompositionTransport
import SFT.Perturbation.DecompositionFloor
import SFT.Perturbation.JoinedBuildings
import SFT.Perturbation.ProductPositionPiece

/-!
# Decompositions with the same gluing maps are equivalent

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3 (last step of the uniqueness).

Let `D`, `D'` be exact decompositions of `α` and `α'`, `Ξ : α ≅ α'`, and let `Φ_b` be isomorphisms of the surfaces of the pieces `β_b`, `β'_b`, with `Θ' ∘ Φ_b = Ξ ∘ Θ` on the points of small depth, which carry the coordinates at the free punctures to each other, up to factors of absolute value `1`.

* `symm_unit`, `mem_disc_unit`: the coordinates agree up to the factor on the whole discs, by the identity theorem.
* `polar_unit`: in polar coordinates `Φ` is a rotation.
* `ChartData.isPlain_of_iso`: the members of a chart at a connected building with one floor have one floor and no trivial cylinders.
* **`Decomposition.exists_equiv`**: if `Θ` maps every `β_b` into one floor of `α` (`Decomposition.OneFloor`), then the `Φ_b` are isomorphisms of buildings, and the decompositions are equivalent. The factors at the two ends of a neck are independent of each other: the map is straightened at each end in the coordinate of this end, and the straightening commutes with rotations and shifts.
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

/-! ## 1. Coordinates which agree up to a factor of absolute value `1` -/

section Unit

variable {X Y : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {φ' : OpenPartialHomeomorph Y.S ℂ} {x : X.S} {f : X.Iso Y} {u : ℂ}

theorem Iso_intertwines (f : X.Iso Y) (y : X.S) : Intertwines X.j Y.j f.φ y := ⟨f.D y, (f.mdiff y).hasMFDerivAt, f.D_J y⟩

theorem symm_unit (hφ : X.IsHolChart φ x) (hφ' : Y.IsHolChart φ' (f.φ x)) (ht : ball 0 1 ⊆ φ.target) (ht' : ball 0 1 ⊆ φ'.target) (hu : ‖u‖ = 1) (hg : ∀ᶠ y in 𝓝 x, φ' (f.φ y) = u * φ y) {w : ℂ} (hw : ‖w‖ < 1) :
    f.φ (φ.symm w) = φ'.symm (u * w) := by
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  have h := symm_eq_of_germ (Θ := f.φ) hφ hφ' ht ht' hu.ge (fun y _ _ => Iso_intertwines f y) hg (w := u * w) (by rwa [norm_mul, hu, one_mul])
  rwa [mul_div_cancel_left₀ _ hu0] at h

/-- The disc of `φ` is carried onto that of `φ'`. -/
theorem mem_disc_unit (hφ : X.IsHolChart φ x) (hφ' : Y.IsHolChart φ' (f.φ x)) (ht : ball 0 1 ⊆ φ.target) (ht' : ball 0 1 ⊆ φ'.target) (hu : ‖u‖ = 1) (hg : ∀ᶠ y in 𝓝 x, φ' (f.φ y) = u * φ y) (y : X.S) :
    ((f.φ y ∈ φ'.source ∧ ‖φ' (f.φ y)‖ < 1) ↔ (y ∈ φ.source ∧ ‖φ y‖ < 1)) ∧ (y ∈ φ.source → ‖φ y‖ < 1 → φ' (f.φ y) = u * φ y) := by
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  have h1 : y ∈ φ.source → ‖φ y‖ < 1 → f.φ y ∈ φ'.source ∧ φ' (f.φ y) = u * φ y := fun h h' => by
    have h2 := symm_unit hφ hφ' ht ht' hu hg h'
    rw [φ.left_inv h] at h2
    have h3 : u * φ y ∈ φ'.target := ht' (by rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact h')
    rw [h2]; exact ⟨φ'.map_target h3, φ'.right_inv h3⟩
  refine ⟨⟨fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_⟩, fun h h' => (h1 h h').2⟩
  · have h2 : ‖u⁻¹ * φ' (f.φ y)‖ < 1 := by rw [norm_mul, norm_inv, hu, inv_one, one_mul]; exact h'
    have h3 := symm_unit hφ hφ' ht ht' hu hg h2
    rw [mul_inv_cancel_left₀ hu0, φ'.left_inv h] at h3
    have h4 := f.φ.injective h3
    have h5 := ht (mem_ball_zero_iff.2 h2)
    rw [← h4]
    exact ⟨φ.map_target h5, by rw [φ.right_inv h5]; exact h2⟩
  · obtain ⟨a, b⟩ := h1 h h'
    exact ⟨a, by rw [b, norm_mul, hu, one_mul]; exact h'⟩

theorem expPolar_rot (s t θ : ℝ) : expPolar (0, θ) * expPolar (s, t) = expPolar (s, t + θ) := by
  simp only [expPolar, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem exists_expPolar_unit (hu : ‖u‖ = 1) : ∃ θ : ℝ, expPolar (0, θ) = u := by
  obtain ⟨⟨s, t⟩, h1, h2⟩ := exists_expPolar_eq (norm_pos_iff.1 (by rw [hu]; exact one_pos) : u ≠ 0)
  have h3 : s = 0 := by have : s = -Real.log ‖u‖ / (2 * Real.pi) := h2; rw [this, hu, Real.log_one]; simp
  exact ⟨t, h3 ▸ h1⟩

/-- **In polar coordinates `f` is a rotation.** -/
theorem polar_unit (hφ : X.IsHolChart φ x) (hφ' : Y.IsHolChart φ' (f.φ x)) (ht : ball 0 1 ⊆ φ.target) (ht' : ball 0 1 ⊆ φ'.target) {θ : ℝ} (hg : ∀ᶠ y in 𝓝 x, φ' (f.φ y) = expPolar (0, θ) * φ y) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    f.φ (X.polar φ (s, t)) = Y.polar φ' (s, t + θ) := by
  rw [NodedSurface.polar, NodedSurface.polar, ← expPolar_rot]
  refine symm_unit hφ hφ' ht ht' ?_ hg ?_
  · rw [GWMemoir.norm_expPolar, mul_zero, Real.exp_zero]
  · rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])

end Unit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {K : Type} [Finite K]
  {ρ : EndStraightening H} {L : ℝ} {d d' : K → DiscFam δ} {β β' : K → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}

/-- The straightening commutes with rotations. -/
def CommutesRotation (ρ : EndStraightening H) : Prop := ∀ o ε L w (τ : ℝ) (p : ℝ × ℝ), ρ o ε L (fun p => w (p.1, p.2 - τ)) p = ρ o ε L w (p.1, p.2 - τ)

theorem commutesRotation_stdRho [CompactSpace Q] [HasProperEmbedding E Q] : CommutesRotation (stdRho : EndStraightening H) := fun o ε L w τ p => stdRho_rotate o ε L w τ p

/-- **Isomorphisms of the surfaces of the pieces which are compatible with the gluing maps and the coordinates.** The two decompositions may belong to different fields of discs. -/
structure Decomposition.SurfaceIso (D : Decomposition ρ L d β α) (D' : Decomposition ρ L d' β' α') (Ξ : Building.Iso α α') (Φ : ∀ b, (β b).dom.Iso (β' b).dom) : Prop where
  neg : ∀ b, (Φ b).φ '' (β b).data.neg = (β' b).data.neg
  mark : ∀ b, (Φ b).φ '' (β b).data.mark = (β' b).data.mark
  pos : ∀ b, (Φ b).φ '' (β b).data.pos = (β' b).data.pos
  orbit : ∀ e ∈ freeEnds β, (β' e.1).data.orbit ((Φ e.1).φ e.2) = (β e.1).data.orbit e.2
  comp : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → D'.Θ ⟨b, (Φ b).φ y⟩ = Ξ.φ.φ (D.Θ ⟨b, y⟩)
  /-- the images of the discs contain no punctures of `α` but the images of the centres, up to the depth `L + 4` -/
  punct : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → y ∉ (β b).data.punct → D.Θ ⟨b, y⟩ ∉ α.data.punct
  coord : ∀ e ∈ freeEnds β, ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ᶠ y in 𝓝 e.2, D'.φ ⟨e.1, (Φ e.1).φ e.2⟩ ((Φ e.1).φ y) = u * D.φ e y

/-- **Example**: an exact decomposition of a building with one floor and without trivial cylinders, and the identity. -/
theorem Decomposition.SurfaceIso.refl {D : Decomposition ρ L d β α} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} (hD : D.IsExact N) (hL : 0 < L) (hα : α.IsPlain) :
    D.SurfaceIso D (Building.Iso.refl α) fun b => NodedSurface.Iso.refl (β b).dom where
  neg _ := image_id _
  mark _ := image_id _
  pos _ := image_id _
  orbit _ _ := rfl
  comp _ _ _ := rfl
  punct b y hy hp h := by
    have h1 := hD.eq_of_Θ_mem hα (hD.shallow_dom hL hy) h
    exact hp (h1.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))
  coord e _ := ⟨1, norm_one, Eventually.of_forall fun y => (one_mul _).symm⟩

namespace Decomposition.SurfaceIso

variable {D : Decomposition ρ L d β α} {D' : Decomposition ρ L d' β' α'} {Ξ : Building.Iso α α'} {Φ : ∀ b, (β b).dom.Iso (β' b).dom} (T : D.SurfaceIso D' Ξ Φ) {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}
include T

theorem mem_neg (b : K) (z : (β b).dom.S) : (Φ b).φ z ∈ (β' b).data.neg ↔ z ∈ (β b).data.neg := by rw [← T.neg b]; exact (Φ b).φ.injective.mem_set_image
theorem mem_pos (b : K) (z : (β b).dom.S) : (Φ b).φ z ∈ (β' b).data.pos ↔ z ∈ (β b).data.pos := by rw [← T.pos b]; exact (Φ b).φ.injective.mem_set_image

theorem mem_freeEnds {b : K} {z : (β b).dom.S} : (⟨b, (Φ b).φ z⟩ : Σ b, (β' b).dom.S) ∈ freeEnds β' ↔ (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β := or_congr (T.mem_neg b z) (T.mem_pos b z)

theorem sign (b : K) (z : (β b).dom.S) : endSign (β' b).data ((Φ b).φ z) = endSign (β b).data z := by
  classical
  simp only [endSign, T.mem_neg]

/-- **The discs correspond to each other.** -/
theorem disc {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (y : (β e.1).dom.S) :
    ((⟨e.1, (Φ e.1).φ y⟩ : Σ b, (β' b).dom.S) ∈ (endDiscs D'.φ).D ⟨e.1, (Φ e.1).φ e.2⟩ ↔ (⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e) ∧
      ((⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e → ‖(endDiscs D'.φ).h ⟨e.1, (Φ e.1).φ e.2⟩ ⟨e.1, (Φ e.1).φ y⟩‖ = ‖(endDiscs D.φ).h e ⟨e.1, y⟩‖) := by
  have he' : (⟨e.1, (Φ e.1).φ e.2⟩ : Σ b, (β' b).dom.S) ∈ freeEnds β' := T.mem_freeEnds.2 he
  obtain ⟨u, hu, hg⟩ := T.coord e he
  obtain ⟨h1, h2⟩ := mem_disc_unit (D.isDisc e he).choose (D'.isDisc _ he').choose (fun z hz => mem_target_of_isDiscs D.discs he (mem_ball_zero_iff.1 hz)) (fun z hz => mem_target_of_isDiscs D'.discs he' (mem_ball_zero_iff.1 hz)) hu hg y
  refine ⟨(mem_endDiscs (φ := D'.φ) (e := ⟨e.1, (Φ e.1).φ e.2⟩)).trans (h1.trans mem_endDiscs.symm), fun h => ?_⟩
  obtain ⟨h3, h4⟩ := mem_endDiscs.1 h
  rw [endDiscs_h, endDiscs_h, h2 h3 h4, norm_mul, hu, one_mul]

/-- The points of depth `< M` correspond to each other. -/
theorem mem_shallow {M : ℝ} {b : K} {y : (β b).dom.S} (h : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M) : (⟨b, (Φ b).φ y⟩ : Σ b, (β' b).dom.S) ∈ D'.shallow M := by
  rintro ⟨c, z'⟩ he hy
  obtain ⟨_, h1, -, -⟩ := exists_of_mem_endDiscs hy
  obtain rfl : b = c := congrArg Sigma.fst h1
  obtain ⟨z, rfl⟩ := (Φ b).φ.surjective z'
  have he' : (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β := T.mem_freeEnds.1 he
  obtain ⟨h2, h3⟩ := T.disc he' y
  exact (h _ he' (h2.1 hy)).trans_eq (h3 (h2.1 hy)).symm

theorem mem_core (b : K) (y : (β b).dom.S) : (Φ b).φ y ∈ D'.core b ↔ y ∈ D.core b := by
  constructor
  · rintro h ⟨c, z⟩ he hy
    obtain ⟨y', h1, -, -⟩ := exists_of_mem_endDiscs hy
    obtain rfl : b = c := congrArg Sigma.fst h1
    obtain ⟨h2, h3⟩ := T.disc he y
    rw [← h3 hy]
    exact h ⟨b, (Φ b).φ z⟩ (T.mem_freeEnds.2 he) (h2.2 hy)
  · rintro h ⟨c, z'⟩ he hy
    obtain ⟨y', h1, -, -⟩ := exists_of_mem_endDiscs hy
    obtain rfl : b = c := congrArg Sigma.fst h1
    obtain ⟨z, rfl⟩ := (Φ b).φ.surjective z'
    have he' : (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β := T.mem_freeEnds.1 he
    obtain ⟨h2, h3⟩ := T.disc he' y
    have h4 := h2.1 hy
    refine (h ⟨b, z⟩ he' h4).trans_eq (h3 h4).symm

/-- **The maps on the discs** agree up to a shift: the straightening commutes with the rotation by `u_e` and with shifts, and depends on `Θ` only up to the depth `L + 3`. -/
theorem exists_shift_disc (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hr : CommutesRotation ρ) (pl : ∀ b, (β b).IsPlain) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) :
    ∃ C : ℝ, ∀ y : (β e.1).dom.S, y ≠ e.2 → (⟨e.1, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e →
      (β' e.1).data.u ((Φ e.1).φ y) = (β e.1).data.u y ∧ (β' e.1).data.a ((Φ e.1).φ y) = (β e.1).data.a y + C := by
  have he' : (⟨e.1, (Φ e.1).φ e.2⟩ : Σ b, (β' b).dom.S) ∈ freeEnds β' := T.mem_freeEnds.2 he
  obtain ⟨u, hu, hg⟩ := T.coord e he
  obtain ⟨θ, rfl⟩ := exists_expPolar_unit hu
  have ht : ball (0 : ℂ) 1 ⊆ (D.φ e).target := fun z hz => mem_target_of_isDiscs D.discs he (mem_ball_zero_iff.1 hz)
  have ht' : ball (0 : ℂ) 1 ⊆ (D'.φ ⟨e.1, (Φ e.1).φ e.2⟩).target := fun z hz => mem_target_of_isDiscs D'.discs he' (mem_ball_zero_iff.1 hz)
  have hφ := (D.isDisc e he).choose
  have hp : ∀ s t : ℝ, 0 < s → (Φ e.1).φ ((β e.1).dom.polar (D.φ e) (s, t)) = (β' e.1).dom.polar (D'.φ ⟨e.1, (Φ e.1).φ e.2⟩) (s, t + θ) := fun s t hs =>
    polar_unit hφ (D'.isDisc _ he').choose ht ht' hg hs t
  -- the points of the disc up to the depth `L + 4`
  have hm : ∀ z : ℝ × ℝ, 0 < z.1 → z.1 < L + 4 → (⟨e.1, (β e.1).dom.polar (D.φ e) z⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun z h0 hz => by
    have h1 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    obtain ⟨h2, h3⟩ := symm_mem_endDiscs D.discs he h1
    intro e' he'' hp
    obtain rfl := D.discs.disj e he e' he'' _ h2 hp
    refine lt_of_lt_of_eq ?_ (congrArg norm h3).symm
    rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have hne : ∀ z : ℝ × ℝ, 0 < z.1 → (β e.1).dom.polar (D.φ e) z ∉ (β e.1).data.punct := fun z h0 h1 => by
    have h2 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    obtain ⟨h3, h4⟩ := symm_mem_endDiscs D.discs he h2
    have h5 := hD.clean e he _ (show (β e.1).dom.polar (D.φ e) z ∈ (β e.1).data.special by
      rw [(pl e.1).punct] at h1; exact Or.inl (h1.elim (fun h => Or.inl (Or.inl h)) Or.inr)) h3
    have h6 : (endDiscs D.φ).h e ⟨e.1, (D.φ e).symm (expPolar z)⟩ = 0 := by
      rw [endDiscs_h]; exact (congrArg (D.φ e) h5).trans hφ.2.1
    exact expPolar_ne_zero z (h4.symm.trans h6)
  have hnp : ∀ z : ℝ × ℝ, 0 < z.1 → z.1 < L + 4 → D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩ ∉ α.data.punct := fun z h0 hz => T.punct _ _ (hm z h0 hz) (hne z h0)
  -- the floor is constant on the disc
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
  obtain ⟨c, hc⟩ := Ξ.comm_a
  set k : ℝ := c (α.data.floor (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) (1, 0)⟩)) with hk
  refine ⟨k + D'.c e.1 - D.c e.1, fun y hy hyD => ?_⟩
  obtain ⟨h1, h2⟩ := mem_endDiscs.1 hyD
  have h3 : D.φ e y ≠ 0 := fun h0 => hy ((D.φ e).injOn h1 hφ.1 (h0.trans hφ.2.1.symm))
  obtain ⟨⟨s, t⟩, hz, -⟩ := exists_expPolar_eq h3
  have h4 : (β e.1).dom.polar (D.φ e) (s, t) = y := by rw [NodedSurface.polar, hz, (D.φ e).left_inv h1]
  have hs : 0 < s := by
    rw [← hz, GWMemoir.norm_expPolar] at h2
    have := Real.exp_lt_one_iff.1 h2; nlinarith [Real.pi_pos]
  set w : ℝ × ℝ → ℝ × Q := fun z => (α.data.a (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩) + D.c e.1, α.data.u (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩)) with hw
  have a1 := D.map_end e he s t hs
  have a2 := D'.map_end _ he' s (t + θ) hs
  rw [← hp s t hs, h4, T.sign, T.orbit e he] at a2
  rw [h4] at a1
  have a3 : ∀ z : ℝ × ℝ, 0 < z.1 → z.1 ≤ L + 3 →
      (α'.data.a (D'.Θ ⟨e.1, (β' e.1).dom.polar (D'.φ ⟨e.1, (Φ e.1).φ e.2⟩) z⟩) + D'.c e.1, α'.data.u (D'.Θ ⟨e.1, (β' e.1).dom.polar (D'.φ ⟨e.1, (Φ e.1).φ e.2⟩) z⟩)) = ((w (z.1, z.2 - θ)).1 + (k + D'.c e.1 - D.c e.1), (w (z.1, z.2 - θ)).2) := fun z h0 hz' => by
    have b1 := hp z.1 (z.2 - θ) h0
    rw [sub_add_cancel] at b1
    have hz4 : z.1 < L + 4 := by linarith
    have b2 := T.comp e.1 _ (hm (z.1, z.2 - θ) h0 hz4)
    rw [b1] at b2
    have b3 := hnp (z.1, z.2 - θ) h0 hz4
    have b4 := hfl (z.1, z.2 - θ) ⟨⟨h0, hz4⟩, mem_univ _⟩ (1, 0) ⟨⟨one_pos, by linarith⟩, mem_univ _⟩
    refine Prod.ext ?_ ?_
    · change α'.data.a _ + _ = _
      rw [b2, hc _ b3, b4]; simp only [hw]; ring
    · change α'.data.u _ = _
      rw [b2, Ξ.comm_u _ b3]
  have a4 := a2.trans (hρ.congr _ _ _ _ _ hL a3 (s, t + θ) hs)
  rw [hρ.shift _ _ _ (fun z => w (z.1, z.2 - θ)), hr _ _ _ w θ, add_sub_cancel_right, ← a1] at a4
  obtain ⟨a5, a6⟩ := Prod.mk.inj a4
  exact ⟨a6, a5⟩

/-- The maps at the points of small depth agree up to a shift which depends on the floor of `α`. -/
theorem shift_shallow (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) {c : ℕ → ℝ} (hc : ∀ x, x ∉ α.data.punct → α'.data.a (Ξ.φ.φ x) = α.data.a x + c (α.data.floor x))
    {b : K} {y : (β b).dom.S} (hy : ∀ e ∈ freeEnds β, (⟨b, y⟩ : Σ b, (β b).dom.S) ∉ (endDiscs D.φ).D e) (hp : y ∉ (β b).data.punct) (hp' : (Φ b).φ y ∉ (β' b).data.punct) :
    (β' b).data.u ((Φ b).φ y) = (β b).data.u y ∧ (β' b).data.a ((Φ b).φ y) = (β b).data.a y + (c (α.data.floor (D.Θ ⟨b, y⟩)) + D'.c b - D.c b) := by
  have h1 : ∀ M, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := fun M e he h => absurd h (hy e he)
  have h2 : ∀ e ∈ freeEnds β', (⟨b, (Φ b).φ y⟩ : Σ b, (β' b).dom.S) ∉ (endDiscs D'.φ).D e := by
    rintro ⟨a, z'⟩ he h
    obtain ⟨_, h3, -, -⟩ := exists_of_mem_endDiscs h
    obtain rfl : b = a := congrArg Sigma.fst h3
    obtain ⟨z, rfl⟩ := (Φ b).φ.surjective z'
    have he' : (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β := T.mem_freeEnds.1 he
    exact hy _ he' ((T.disc he' y).1.1 h)
  obtain ⟨a1, a2⟩ := D.map b y hp hy
  obtain ⟨b1, b2⟩ := D'.map b _ hp' h2
  have h4 := hD.notMem_punct hL hρ (h1 _) hp
  rw [T.comp b y (h1 _)] at b1 b2
  rw [Ξ.comm_u _ h4] at b1
  rw [hc _ h4] at b2
  exact ⟨b1.trans a1.symm, by rw [b2, a2]; ring⟩

theorem punct_iff (pl : ∀ b, (β b).IsPlain) (pl' : ∀ b, (β' b).IsPlain) (b : K) (z : (β b).dom.S) : (Φ b).φ z ∈ (β' b).data.punct ↔ z ∈ (β b).data.punct := by
  rw [(pl b).punct, (pl' b).punct]; exact T.mem_freeEnds

/-- **The `Φ_b` are isomorphisms of buildings**, if `Θ` maps every part `β_b` into one floor of `α`. The shift of the first component is then one number for `β_b`: it is `c_i + c'_b - c_b` at the points of small depth, where `c_i` is the shift of `Ξ` on the floor `i` of the part, and it is constant on each disc. -/
theorem exists_iso (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hr : CommutesRotation ρ) (pl : ∀ b, (β b).IsPlain) (pl' : ∀ b, (β' b).IsPlain) (hfl : D.OneFloor) (b : K) :
    ∃ f : Building.Iso (β b) (β' b), f.φ = Φ b := by
  obtain ⟨c, hcΞ⟩ := Ξ.comm_a
  obtain ⟨i, hi⟩ := hfl b
  choose C hC using fun e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β} => T.exists_shift_disc hD hL hρ hr pl e.2
  -- a point is in a disc, or in none
  have hcase : ∀ y, y ∉ (β b).data.punct → (∃ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, e.1⟩) ∨ ∀ e ∈ freeEnds β, (⟨b, y⟩ : Σ b, (β b).dom.S) ∉ (endDiscs D.φ).D e := fun y _ => by
    by_cases h : ∃ e ∈ freeEnds β, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e
    · obtain ⟨⟨a, z⟩, he, h1⟩ := h
      obtain ⟨_, h2, -, -⟩ := exists_of_mem_endDiscs h1
      obtain rfl : b = a := congrArg Sigma.fst h2
      exact Or.inl ⟨⟨z, he⟩, h1⟩
    · push Not at h; exact Or.inr h
  have hne : ∀ y, y ∉ (β b).data.punct → ∀ e : {z : (β b).dom.S // (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ freeEnds β}, y ≠ e.1 := fun y hy e h => hy (by rw [(pl b).punct, h]; exact e.2)
  -- the shift at the points of depth `< L + 1`
  have key : ∀ y', (⟨b, y'⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 1) → y' ∉ (β b).data.punct → (⟨b, (Φ b).φ y'⟩ : Σ b, (β' b).dom.S) ∈ D'.shallow (L + 1) →
      (β' b).data.a ((Φ b).φ y') = (β b).data.a y' + (c i + D'.c b - D.c b) := fun y' k1 k2 k3 => by
    have k4 : (Φ b).φ y' ∉ (β' b).data.punct := fun h => k2 ((T.punct_iff pl pl' b _).1 h)
    have k5 := shallow_mono (D := D) (show L + 1 ≤ L + 4 by linarith) k1
    rw [(D'.map_shallow hL hρ k3 k4).2, (D.map_shallow hL hρ k1 k2).2, T.comp b y' k5, hcΞ _ (T.punct b y' k5 k2), hi y' k5]; ring
  -- the shift on a disc
  have hdisc : ∀ e, C e = c i + D'.c b - D.c b := fun e => by
    have h1 : ‖expPolar ((1 : ℝ), (0 : ℝ))‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    obtain ⟨h2, -⟩ := symm_mem_endDiscs D.discs e.2 h1
    have h3 : (⟨b, (β b).dom.polar (D.φ ⟨b, e.1⟩) (1, 0)⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 1) := polar_shallow (e := ⟨b, e.1⟩) e.2 one_pos (by linarith)
    set y := (β b).dom.polar (D.φ ⟨b, e.1⟩) (1, 0) with hy
    have h4 : y ≠ e.1 := fun h => self_notMem_shallow e.2 (L + 1) (h ▸ h3)
    have h5 : y ∉ (β b).data.punct := fun h => by
      rw [(pl b).punct] at h
      exact self_notMem_shallow (e := ⟨b, y⟩) h (L + 1) h3
    have h6 : (⟨b, (Φ b).φ y⟩ : Σ b, (β' b).dom.S) ∈ D'.shallow (L + 1) := T.mem_shallow h3
    have h7 := (hC e y h4 h2).2.symm.trans (key y h3 h5 h6)
    linarith
  refine ⟨{ φ := Φ b, neg := T.neg b, mark := T.mark b, pos := T.pos b, floor := fun x => by rw [(pl b).floor, (pl' b).floor], angle := fun z z' => ?_, comm_u := fun x hx => ?_, comm_a := ⟨fun _ => c i + D'.c b - D.c b, fun x hx => ?_⟩ }, rfl⟩
  · rw [(β b).isBuilding.angle_empty _ _ ((pl b).not_iface _ _), (β' b).isBuilding.angle_empty _ _ ((pl' b).not_iface _ _)]; exact (image_empty _).symm
  · rcases hcase x hx with ⟨e, he⟩ | h
    · exact (hC e x (hne x hx e) he).1
    · exact (T.shift_shallow hD hL hρ hcΞ h hx fun h => hx ((T.punct_iff pl pl' b _).1 h)).1
  · rcases hcase x hx with ⟨e, he⟩ | h
    · rw [(hC e x (hne x hx e) he).2, hdisc e]
    · rw [(T.shift_shallow hD hL hρ hcΞ h hx fun h => hx ((T.punct_iff pl pl' b _).1 h)).2, hi x fun e he h' => absurd h' (h e he)]

end Decomposition.SurfaceIso

/-- **The decompositions are equivalent**, by the isomorphisms `Φ_b`. -/
theorem Decomposition.exists_equiv {D : Decomposition ρ L d β α} {D' : Decomposition ρ L d β' α'} {Ξ : Building.Iso α α'} {Φ : ∀ b, (β b).dom.Iso (β' b).dom} (T : D.SurfaceIso D' Ξ Φ) {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hr : CommutesRotation ρ) (pl : ∀ b, (β b).IsPlain) (pl' : ∀ b, (β' b).IsPlain) (hfl : D.OneFloor) :
    Nonempty (D.Equiv D' Ξ) := by
  choose f hf using T.exists_iso hD hL hρ hr pl pl' hfl
  refine ⟨⟨f, fun b y => by rw [hf]; exact T.mem_core b y, fun b y hy => ?_⟩⟩
  filter_upwards [((isOpen_shallow (D := D) (M := L + 4) (by linarith)).preimage (continuous_sigmaMk (i := b))).mem_nhds (core_shallow (show L < L + 4 by linarith) hy)] with y' hy'
  rw [hf]; exact T.comp b y' hy'

/-! ## 3. Buildings near a connected building with one floor -/

/-- **The members of a chart at a connected building with one floor** are connected and have one floor, and no trivial cylinders; so have the buildings isomorphic to them. No restriction to a neighbourhood of the centre is needed. -/
theorem ChartData.isPlain_of_iso [CompactSpace Q] [HasProperEmbedding E Q] {X : ChartData δ} (hc : (X.glued X.center X.center_mem).cls.IsConn) (ht : (X.glued X.center X.center_mem).data.top = 0) {q : X.Sp 0} (hq : q ∈ X.O) {γ : Building H 3 (δ.δ 0).δ} (Ψ : Building.Iso γ (X.glued q hq)) :
    γ.IsPlain ∧ γ.cls.IsConn := by
  -- at the centre all interface pairs are interfaces, so `X.B` has one floor
  have h1 : X.B.top = 0 := by
    have h2 := ChartData.glued_top X.center_mem
    have h3 : (Finset.univ.filter fun m => X.center.1.1 m = 0) = Finset.univ := Finset.filter_true_of_mem fun m _ => rfl
    rw [ht, h3, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  have h4 : (ChartData.glued q hq).data.top = 0 := by
    rw [ChartData.glued_top hq]
    refine Nat.le_zero.1 ((Finset.card_le_univ _).trans ?_)
    rw [Fintype.card_fin, h1]
  have h5 : (ChartData.glued q hq).cls.IsConn := by
    have h6 : (ChartData.glued q hq).cls.1 = (ChartData.glued X.center X.center_mem).cls.1 := (ChartData.type_glued hq).trans (ChartData.type_glued X.center_mem).symm
    rw [BClass.IsConn, h6]; exact hc
  have h7 : γ.cls.IsConn := by rw [← cls_eq_of_iso Ψ]; exact h5
  have h8 : γ.data.top = 0 := Ψ.top.symm.trans h4
  exact ⟨⟨h8, Building.not_isTrivialCyl_of_isConn h7 h8⟩, h7⟩


end SFT

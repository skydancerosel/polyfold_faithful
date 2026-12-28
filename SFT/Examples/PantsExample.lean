import SFT.Examples.PantsBuilding

/-!
# The holomorphic sphere with three ends in the mapping torus of `(1 1; 3 4)`

In the mapping torus of `B = (1 1; 3 4)` there are the periodic orbits of period `1` through `(0, 0)` and `(0, 1/3, 0)` and the periodic orbit of period `2` through `(0, 2/21, 1/7)`. They are simple, and for every
weight sequence there is a holomorphic building with one floor, without nodes and marked points, with these ends: a sphere with the area `1/21`. The buildings are those of Fish–Hofer, *Lectures on Polyfolds and
Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2.

* `IsLineOrbit P N x y`: the period of `P` is `N`, and `P` passes through `(0, x, y)`; `existsUnique_lineOrbit`.
* `simple_one`, `simple_two`: the three orbits are simple.
* **`exists_pantsBuilding_mat1134`**, `exists_threePointSphere_mat1134`: the building, on all levels.
* `hasIndexNumber_pants`, **`isInGeneralPosition_pants`**: the index number is `1`, and the building is in general position.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open Pants hiding dt pt
open MappingTorus E3 QuotientMfd
open MulAction NodedSurface Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT ChartData SFT.Perturbation StrongPolyfoldBundle

variable {A : SL(2, ℤ)}

/-! ## 1. The periodic orbits -/

/-- The periodic orbit `P` has the period `N` and passes through `(0, x, y)`. -/
def IsLineOrbit (P : orbits (mappingTorusSH A)) (N : ℕ) (x y : ℝ) : Prop := P.1.T = N ∧ ∃ γ ∈ P.1.reps, ∃ c, γ.1 c = proj (DeckGroup A) (E3.mk 0 x y)

/-- There is exactly one such orbit for a fixed point `(x, y)` of `B^N`. -/
theorem existsUnique_lineOrbit {N : ℕ} (hN : 0 < N) {x y : ℝ} (h : IsFix A N x y) : ∃! P : orbits (mappingTorusSH A), IsLineOrbit P N x y := by
  obtain ⟨P, h1, h2, γ, h3, h4⟩ := exists_orbit_of_isFix hN h
  refine ⟨⟨P, h1⟩, ⟨h2, γ, h3, 0, h4⟩, ?_⟩
  rintro ⟨P', h1'⟩ ⟨h2', γ', h3', c, h4'⟩
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  refine Subtype.ext (eq_of_common_point h1 h1' h3 h3' (σ := P'.minPeriod * c) ?_ (h2'.trans h2.symm))
  rw [h4, ← h4']
  change γ'.1 ((P'.minPeriod * c / P'.minPeriod : ℝ) : S¹) = _
  rw [mul_div_cancel_left₀ _ P'.minPeriod_pos.ne']

/-- The line closes after the minimal period, which is an integer. -/
theorem IsLineOrbit.exists_minPeriod {P : orbits (mappingTorusSH A)} {N : ℕ} {x y : ℝ} (h : IsLineOrbit P N x y) : ∃ j : ℕ, 0 < j ∧ P.1.minPeriod = j ∧ P.1.k * j = N ∧ IsFix A j x y := by
  obtain ⟨hT, γ, hγ, c, hc⟩ := h
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hm := P.1.minPeriod_pos
  have h3 := eq_line hm (P.2 γ hγ)
  have h4 : proj (DeckGroup A) (E3.mk 0 x y + P.1.minPeriod • dt) = proj _ (E3.mk 0 x y) := by
    rw [← fl_proj, ← hc]
    change MappingTorus.fl _ (γ.1 ((c : ℝ) : S¹)) = γ.1 ((c : ℝ) : S¹)
    conv_rhs => rw [← AddCircle.coe_add_period (1 : ℝ) c, h3]
    rw [h3, fl_proj, add_assoc, ← add_smul, mul_add, mul_one]
  obtain ⟨g, hg⟩ := proj_eq_iff.1 h4.symm
  have h5 := k_eq_of_smul hg
  obtain ⟨j, hj⟩ : ∃ j : ℕ, -g.k = j := Int.eq_ofNat_of_zero_le (by
    have : (0 : ℝ) < ((-g.k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this.le)
  have h6 : P.1.minPeriod = j := by rw [h5]; exact_mod_cast hj
  refine ⟨j, ?_, h6, ?_, ?_⟩
  · rw [h6] at hm; exact_mod_cast hm
  · have := P.1.k_mul_minPeriod
    rw [hT, h6] at this; exact_mod_cast this
  · rw [isFix_iff, ← h6]; exact h4

/-- Orbits of period `1` are simple. -/
theorem IsLineOrbit.simple_one {P : orbits (mappingTorusSH A)} {x y : ℝ} (h : IsLineOrbit P 1 x y) : P.1.k = 1 := by
  obtain ⟨j, -, -, h1, -⟩ := h.exists_minPeriod
  exact Nat.eq_one_of_mul_eq_one_right h1

/-- Orbits of period `2` through a point which is not a fixed point of `B` are simple. -/
theorem IsLineOrbit.simple_two {P : orbits (mappingTorusSH A)} {x y : ℝ} (h : IsLineOrbit P 2 x y) (hn : ¬ IsFix A 1 x y) : P.1.k = 1 := by
  obtain ⟨j, h0, -, h1, h2⟩ := h.exists_minPeriod
  have h3 : j ≠ 1 := fun h => hn (h ▸ h2)
  have h4 : j ∣ 2 := Dvd.intro_left _ h1
  have h5 : j = 2 := ((Nat.dvd_prime Nat.prime_two).1 h4).resolve_left h3
  rw [h5] at h1; omega

/-! ## 2. The fixed points for `(1 1; 3 4)` -/

theorem isFix_zero : IsFix mat1134 1 0 0 := ⟨0, 0, by simp, by simp⟩

theorem isFix_third : IsFix mat1134 1 (1 / 3) 0 := ⟨0, -1, by rw [pow_one]; simp [mat1134], by rw [pow_one]; simp [mat1134]⟩

theorem not_isFix_two : ¬ IsFix mat1134 1 (2 / 21) (1 / 7) := by
  rintro ⟨m, -, h, -⟩
  rw [pow_one] at h
  have h1 : ((1 : ℤ) : ℝ) * (2 / 21) + ((1 : ℤ) : ℝ) * (1 / 7) + m = 2 / 21 := h
  have h2 : (7 * m : ℝ) = -1 := by push_cast at h1; linarith
  have h3 : 7 * m = -1 := by exact_mod_cast h2
  omega

theorem isFix_two : IsFix mat1134 2 (2 / 21) (1 / 7) := by
  have h : ((mat1134 ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![4, 5; 15, 19] := by decide
  refine ⟨-1, -4, ?_, ?_⟩ <;> rw [h] <;> norm_num

/-- **The three periodic orbits** exist, are unique, and are simple. -/
theorem lineOrbits_mat1134 :
    (∃! P : orbits (mappingTorusSH mat1134), IsLineOrbit P 1 0 0) ∧ (∃! P : orbits (mappingTorusSH mat1134), IsLineOrbit P 1 (1 / 3) 0) ∧ (∃! P : orbits (mappingTorusSH mat1134), IsLineOrbit P 2 (2 / 21) (1 / 7)) ∧
      (∀ P : orbits (mappingTorusSH mat1134), IsLineOrbit P 1 0 0 → P.1.k = 1) ∧ (∀ P : orbits (mappingTorusSH mat1134), IsLineOrbit P 1 (1 / 3) 0 → P.1.k = 1) ∧
        ∀ P : orbits (mappingTorusSH mat1134), IsLineOrbit P 2 (2 / 21) (1 / 7) → P.1.k = 1 :=
  ⟨existsUnique_lineOrbit one_pos isFix_zero, existsUnique_lineOrbit one_pos isFix_third, existsUnique_lineOrbit two_pos isFix_two, fun _ h => h.simple_one, fun _ h => h.simple_one, fun _ h => h.simple_two not_isFix_two⟩

/-! ## 3. The building -/

open EigenBasis EigenBasis.PantsLift in
/-- **The holomorphic sphere with three ends**: for every weight sequence there is a holomorphic building of height one, of all levels, without nodes and marked points, on a sphere with three punctures; the negative ends
are the orbits of period `1` through `(0, 0)` and `(0, 1/3, 0)`, the positive end is the orbit of period `2` through `(0, 2/21, 1/7)`, and the area is `1/21`. -/
theorem exists_pantsBuilding_mat1134 (e : EigenBasis mat1134) (δ : WeightSequence e.mappingTorusJ) {P₀ P₁ P₂ : orbits (mappingTorusSH mat1134)} (h₀ : IsLineOrbit P₀ 1 0 0) (h₁ : IsLineOrbit P₁ 1 (1 / 3) 0)
    (h₂ : IsLineOrbit P₂ 2 (2 / 21) (1 / 7)) :
    ∃ (L : e.PantsLift) (O : L.Orb) (h : ∀ m, HasEnds L O (3 + m) (δ.δ m).δ) (hA : 0 ≤ Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ)),
      L.v = E3.mk 0 (1 / 3) 0 ∧ O.P₀ = P₀ ∧ O.P₁ = P₁ ∧ O.P₂ = P₂ ∧ (∀ m, (building O h hA).IsLevel δ m) ∧ (building O h hA).IsHolomorphic (J := e.mappingTorusJ) ∧ (building O h hA).IsThreePointSphere ∧
        ∀ x, (building O h hA).data.area x = 1 / 21 := by
  have a1 : mat1134 0 0 = 1 := rfl
  have a2 : mat1134 0 1 = 1 := rfl
  have a3 : mat1134 1 0 = 3 := rfl
  have a4 : mat1134 1 1 = 4 := rfl
  have b : ∀ x y : ℝ, E3.x (E3.mk 0 x y) = x ∧ E3.y (E3.mk 0 x y) = y := fun x y => ⟨rfl, rfl⟩
  have h3 : stdOm 1 ![E3.mk 0 (1 / 3) 0, mapL mat1134 (E3.mk 0 (1 / 3) 0)] = 1 / 3 := by
    rw [stdOm_eq, x_mapL, y_mapL, a1, a2, a3, a4, (b _ _).1, (b _ _).2]; norm_num
  have hz : E3.mk 0 0 0 = 0 := ext' rfl rfl rfl
  obtain ⟨L, O, h, hA, c1, c2, c3, c4, c5⟩ := e.exists_pantsBuilding δ (v := E3.mk 0 (1 / 3) 0) (W := E3.mk 0 (2 / 21) (1 / 7)) rfl
    (by have := isFix_iff.1 isFix_third; simpa using this) (by rw [h3]; norm_num) rfl
    (ext' (by change (0 : ℝ) + t (mapL mat1134 _) = t (mapL mat1134 _); rw [t_mapL, t_mapL]; exact add_zero _)
      (by change (2 / 21 : ℝ) + E3.x (mapL mat1134 _) = E3.x (mapL mat1134 _); rw [x_mapL, x_mapL, a1, a2, (b _ _).1, (b _ _).2, (b _ _).1, (b _ _).2]; norm_num)
      (by change (1 / 7 : ℝ) + E3.y (mapL mat1134 _) = E3.y (mapL mat1134 _); rw [y_mapL, y_mapL, a3, a4, (b _ _).1, (b _ _).2, (b _ _).1, (b _ _).2]; norm_num))
    (h₀.1.trans Nat.cast_one) (h₁.1.trans Nat.cast_one) (h₂.1.trans (by norm_num)) (hz ▸ h₀.2) h₁.2 h₂.2
  refine ⟨L, O, h, hA, c1, c2, c3, c4, isLevel_building O h hA, isHolomorphic_building O h hA, isThreePointSphere_building O h hA, fun x => (c5 x).trans ?_⟩
  rw [h3, a1, a4]; norm_num

/-- **There are such structures**: an almost complex structure, a weight sequence and the three orbits exist, so there is a holomorphic sphere with three punctures and the area `1/21`. -/
theorem exists_threePointSphere_mat1134 : ∃ (e : EigenBasis mat1134) (δ : WeightSequence e.mappingTorusJ) (α : Building (mappingTorusSH mat1134) 3 (δ.δ 0).δ),
    (∀ m, α.IsLevel δ m) ∧ α.IsHolomorphic ∧ α.IsThreePointSphere ∧ α.data.mark = ∅ ∧ α.data.top = 0 ∧ α.data.neg.ncard = 2 ∧ α.data.pos.ncard = 1 ∧ ∀ x, α.data.area x = 1 / 21 := by
  obtain ⟨e⟩ := nonempty_eigenBasis_mat1134
  obtain ⟨δ⟩ := e.nonempty_weightSequence
  obtain ⟨⟨P₀, h₀, -⟩, ⟨P₁, h₁, -⟩, ⟨P₂, h₂, -⟩, -⟩ := lineOrbits_mat1134
  obtain ⟨L, O, h, hA, -, -, -, -, c1, c2, c3, c4⟩ := exists_pantsBuilding_mat1134 e δ h₀ h₁ h₂
  exact ⟨e, δ, EigenBasis.PantsLift.building O h hA, c1, c2, c3, rfl, rfl, ncard_pair EigenBasis.PantsLift.pt01.symm, ncard_singleton _, c4⟩

open EigenBasis EigenBasis.PantsLift in
/-- The number of the index formula at the building is `1`. -/
theorem hasIndexNumber_pants (e : EigenBasis A) {δ : WeightSequence e.mappingTorusJ} {L : e.PantsLift} (O : L.Orb) (h : ∀ m, HasEnds L O (3 + m) (δ.δ m).δ)
    (hA : 0 ≤ Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ)) : (building O h hA).HasIndexNumber (isLevel_building O h hA) 1 :=
  e.hasIndexNumber_one (isThreePointSphere_building O h hA) rfl _

open EigenBasis EigenBasis.PantsLift in
/-- **The building is in general position** for the Cauchy–Riemann section, if its area is not `0`. -/
theorem isInGeneralPosition_pants (e : EigenBasis A) {δ : WeightSequence e.mappingTorusJ} [HasProperEmbedding E3 (MappingTorus A)] {R : CRRep δ} (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    {L : e.PantsLift} (O : L.Orb) (h : ∀ m, HasEnds L O (3 + m) (δ.δ m).δ) (hA : 0 ≤ Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ)) {x₀ : dom.S}
    (harea : (building O h hA).data.area x₀ ≠ 0) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (building O h hA)) :
    IsInGeneralPositionAt R.F (zeroMultisection R.S.A) (R.S.A.X.PObj.levelVal 1 x) :=
  e.isInGeneralPositionAt_threePunctures hR (isThreePointSphere_building O h hA) rfl rfl (isLevel_building O h hA) (isHolomorphic_building O h hA) harea hx

end SFT

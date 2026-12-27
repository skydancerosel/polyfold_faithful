import SFT.Orientation.FloorPoints
import SFT.Orientation.SurfaceExchange

/-!
# The orientation of the operator of a floor, from the operator on the sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*.

The operator `crF` acts on the sections which decay at the punctures. The operator `floorMapOp` has in addition the asymptotic constants `b ∂_a + λ q'` at every puncture, `q` the limit loop. If `(a, u)` is asymptotic to `(A s + c, q (t))`, then
`q' = A R` with the Reeb vector field `R`. The complex structure of the constants is `∂_a ↦ R`, that is `(b, λ) ↦ (-A λ, b / A)`; the number `A` is negative at the negative punctures.

* `slope_ne_zero_of_orbit`: `A ≠ 0`, if the ends are ends over periodic orbits.
* `constRot`: the complex structure of the constants; `constRot_partial`: it takes `∂_a` to `R = A⁻¹ q'`.
* **`floorConstOr`**: an orientation of `crF` defines one of `floorMapOp`: the constants stand first, with their complex orientation, and are taken as additional columns.
* **`floorSecOr`**: so an orientation of the operator on the sections alone defines the orientation of the operator of a floor on `{e = 0, ℓ = 0}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem.EndBundle Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

/-! ## 1. The slope at the punctures -/

/-- Two asymptotic forms of the same function: if one slope is zero, so is the other. -/
theorem slope_eq_zero {x : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} {A A' c c' : ℝ} {q q' : ℝ → Q} (h1 : CylEndAt W J.Jtilde a u x φ A c q) (h2 : CylEndAt W J.Jtilde a u x φ' A' c' q') (hA : A = 0) : A' = 0 := by
  by_contra hA'
  have near : ∀ {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}, CylEndAt W J.Jtilde a u x φ A c q → ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → |a (X.polar φ p) - (A * p.1 + c)| < 1 := fun {φ A c q} h1 => by
    have e1 := tendsto_of_end le_rfl (W.w_pos 0 x) (h1.a_cls 2 0)
    obtain ⟨t, ht, e2⟩ := (e1.eventually (ball_mem_nhds (0 : ℝ) one_pos)).exists_mem
    obtain ⟨t', ht', e3⟩ := mem_comap.1 ht
    obtain ⟨s, hs⟩ := mem_atTop_sets.1 ht'
    refine ⟨s, fun p hp => ?_⟩
    have e4 := e2 p (e3 (hs p.1 hp))
    rwa [dist_zero_right, Real.norm_eq_abs] at e4
  obtain ⟨s, hs⟩ := near h1
  obtain ⟨s', hs'⟩ := near h2
  have h4 : ∀ᶠ y in 𝓝[≠] x, |a y - c| < 1 := h1.hol.eventually_of_polar_ge (s := s) fun p hp => by
    have h5 := hs p hp
    rwa [hA, zero_mul, zero_add] at h5
  obtain ⟨r, hr⟩ := h2.hol.exists_polar_mem h4
  let T := max (max r s') ((|c| + |c'| + 2) / |A'|)
  have h5 : |a (X.polar φ' (T, 0)) - c| < 1 := (hr (T, 0) ((le_max_left _ _).trans (le_max_left _ _))).2
  have h6 : |a (X.polar φ' (T, 0)) - (A' * T + c')| < 1 := hs' (T, 0) ((le_max_right _ _).trans (le_max_left _ _))
  have hpos : 0 < |A'| := abs_pos.2 hA'
  have h7 : |c| + |c'| + 2 ≤ |A' * T| := by
    have h8 : (|c| + |c'| + 2) / |A'| ≤ T := le_max_right _ _
    rw [div_le_iff₀ hpos] at h8
    have h9 : T * |A'| ≤ |A' * T| := by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self T) (abs_nonneg A')
    exact h8.trans h9
  have h10 : |A' * T| ≤ |a (X.polar φ' (T, 0)) - c| + |a (X.polar φ' (T, 0)) - (A' * T + c')| + |c| + |c'| := by
    have e : A' * T = (a (X.polar φ' (T, 0)) - c) - (a (X.polar φ' (T, 0)) - (A' * T + c')) + c - c' := by ring
    calc |A' * T| = |(a (X.polar φ' (T, 0)) - c) - (a (X.polar φ' (T, 0)) - (A' * T + c')) + c - c'| := congrArg _ e
      _ ≤ _ := (abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)) _)
  linarith

include ho in
/-- **The slope at a puncture is not zero**, for ends over periodic orbits. -/
theorem slope_ne_zero_of_orbit (x : W.Γ) : (D₀ x).A ≠ 0 := fun hA => by
  obtain ⟨φ, ε, c, P, γ, h1⟩ := ho x x.2
  have h2 := slope_eq_zero (D₀ x).end_ h1.end_ hA
  have h3 : ε ≠ 0 := by
    rcases h1.sign with h | h <;> rw [h] <;> norm_num
  exact mul_ne_zero h3 P.T_pos.ne' h2

/-! ## 2. The complex structure of the constants -/

/-- **The complex structure `∂_a ↦ R`** of the constants, in the coordinates `(b, λ)` of `b ∂_a + λ q'`, `q' = A R`. -/
def constRot : (W.Γ → ℝ × ℝ) →L[ℝ] (W.Γ → ℝ × ℝ) := ContinuousLinearMap.pi fun x =>
  ((-(D₀ x).A • ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((D₀ x).A⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)) ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W.Γ => ℝ × ℝ) x

theorem constRot_apply (c : W.Γ → ℝ × ℝ) (x : W.Γ) : constRot D₀ c x = (-(D₀ x).A * (c x).2, (D₀ x).A⁻¹ * (c x).1) := rfl

include ho in
theorem constRot_sq (c : W.Γ → ℝ × ℝ) : constRot D₀ (constRot D₀ c) = -c := funext fun x => by
  have hA := slope_ne_zero_of_orbit ho D₀ x
  rw [constRot_apply, constRot_apply]
  refine Prod.ext ?_ ?_
  · change -(D₀ x).A * ((D₀ x).A⁻¹ * (c x).1) = -(c x).1
    field_simp
  · change (D₀ x).A⁻¹ * (-(D₀ x).A * (c x).2) = -(c x).2
    field_simp

/-- **It is `∂_a ↦ R`**: with `q' = A R` the constants `(1, 0)`, which stand for `∂_a`, go to `(0, 1/A)`, which stand for `A⁻¹ q' = R`. -/
theorem constRot_partial (x x' : W.Γ) [DecidableEq W.Γ] : constRot D₀ (Pi.single x (1, 0)) x' = Pi.single (M := fun _ => ℝ × ℝ) x (0, (D₀ x).A⁻¹) x' := by
  rw [constRot_apply]
  by_cases h : x' = x
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; exact Prod.ext (mul_zero _) (mul_one _)
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; exact Prod.ext (mul_zero _) (mul_zero _)

/-! ## 3. The constants as columns -/

include ho in
theorem exists_mapFrame : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle 𝒜 h) (mapTerm 𝒜 a u) U := (isAsymptotic_mapBundle 𝒜 h ho).exists_frame (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h)

/-- **The linearized operator on the sections alone.** -/
def floorSec : FredholmOp ((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((mapBundle 𝒜 h).sp ℓ hℓ m) := crF m (isMatched_mapBundle 𝒜 h) hℓ (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h ho)

/-- The columns of the constants. -/
def constCol : (W.Γ → ℝ × ℝ) →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m := (floorMapOp 𝒜 h ho D₀ hℓ m).1 ∘L .inl ℝ (W.Γ → ℝ × ℝ) _

/-- **`floorMapOp` is `floorSec` with the columns of the constants.** -/
theorem floorMapOp_eq (w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) :
    (floorMapOp 𝒜 h ho D₀ hℓ m).1 (ContinuousLinearEquiv.refl ℝ _ w) = ContinuousLinearEquiv.refl ℝ _ ((colsOp (constCol 𝒜 h ho D₀ hℓ m) (floorSec 𝒜 h ho hℓ m)).1 w) := by
  change (floorMapOp 𝒜 h ho D₀ hℓ m).1 w = (floorMapOp 𝒜 h ho D₀ hℓ m).1 (w.1, 0) + (floorSec 𝒜 h ho hℓ m).1 w.2
  have h1 : (floorMapOp 𝒜 h ho D₀ hℓ m).1 (0, w.2) = (floorSec 𝒜 h ho hℓ m).1 w.2 := EndSystem.EndBundle.ev_inj (B := mapBundle 𝒜 h) fun y => by
    refine ((D₀.fields 𝒜 h).crFull_ev (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m 0 w.2 y).trans (Eq.trans ?_ (crF_apply (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h ho) w.2 y).symm)
    refine congrArg ((mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) · y) (funext fun z => ?_)
    rw [map_zero]; exact add_zero _
  rw [← h1, ← map_add]
  exact congrArg _ (Prod.ext (add_zero _).symm (zero_add _).symm)

/-- **The orientation of `floorMapOp` from an orientation of the operator on the sections alone**: the constants stand first, with the complex orientation `∂_a ∧ R` at every puncture. -/
def floorConstOr (o : Or (floorSec 𝒜 h ho hℓ m)) : Or (floorMapOp 𝒜 h ho D₀ hℓ m) := conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (floorMapOp_eq 𝒜 h ho D₀ hℓ m) (colsOr _ (vcx (constRot_sq ho D₀)) o)

theorem floorConstOr_sgn (o : Or (floorSec 𝒜 h ho hℓ m)) (k : ℕ) : floorConstOr 𝒜 h ho D₀ hℓ m (sgn k o) = sgn k (floorConstOr 𝒜 h ho D₀ hℓ m o) := by rw [floorConstOr, colsOr_sgn, conjOr_sgn, floorConstOr]

/-! ## 4. The orientation of a floor -/

variable {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hJ : IsHolAmb W 𝒜 a u)

/-- **The orientation of the operator of a floor from `o (D)` alone**, `D` the operator on the sections which decay at the punctures: on the space `{e = 0, ℓ = 0}` of the variations of `j`, the constants and the sections. The order is:
the shifts of the floors, the variations of `j`, the constants, the sections. -/
def floorSecOr (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (τ : Or (zK (I → ℝ)))
    (o : Or (floorSec 𝒜 h ho hℓ m)) : Or (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hJ hW c).op := floorLevelOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hJ hW ht c τ (floorConstOr 𝒜 h ho D₀ hℓ m o)

end SFT

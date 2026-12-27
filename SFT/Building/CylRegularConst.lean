import SFT.Building.IndexOrbitExample
import SFT.Building.IndexOrbitClosed

/-!
# The fields of asymptotic constants and the Reeb field

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. The asymptotic constants at a puncture are given by a choice
of a coordinate, of a cut-off function and of a parametrization of the limit orbit. Up to sections which decay they do not depend on the choices.

* `constSec c`: the field `b ∂_a + λ R` along `(a, u)`, for `c = (b, λ)`.
* **`PunctData.end_sub_constSec`**: near the puncture the constant `(b, λ)` differs from `b ∂_a + λ A R` by a section which decays, if `a ~ A s + c`.
* `mem_secs_of_smooth`: smooth sections which decay at the punctures are sections of every level.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {x : X.S}

/-- Smooth sections which vanish at the punctures and decay there are sections of every level, if there are no nodal pairs. -/
theorem mem_secs_of_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} (hN : W.D = ∅) {r : X.S → F}
    (h1 : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ r y) (h2 : ∀ y ∉ W.pts, B.P y (r y) = r y) (h3 : ∀ y ∈ W.pts, r y = 0)
    (h4 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ ∀ k m, P1WiEnd k (W.w m x) fun p => r (X.polar φ p)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) : r ∈ B.secs ℓ hℓ m := by
  have c1 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass (ℓ + m) (W.w m x) (fun p => r (X.polar φ p)) (r x) := fun x hx => by
    obtain ⟨φ, hφ, h5⟩ := h4 x hx
    exact ⟨φ, hφ, (h5 (ℓ + m) m).congr (s₁ := 0) fun p _ => by rw [h3 x hx, sub_zero]⟩
  have c2 : ∀ x ∉ W.pts, SobInvHloc (ℓ + m) r x := fun x hx => hloc_of_contMDiff _ ((EndSystem.eventually_notMem hx).mono fun z hz => h1 z hz)
  exact ⟨EndSystem.mem_maps.2 ⟨EndSystem.continuous_of_classes hℓ c1 c2, fun x hx => h3 x (Or.inl hx), fun x y hxy => by rw [hN] at hxy; exact hxy.elim, c1, c2⟩, h2⟩

variable (Φ H u) in
/-- **The field `b ∂_a + λ R` along `(a, u)`.** -/
def constSec (c : ℝ × ℝ) (y : X.S) : ℝ × (ι → ℝ) := (c.1, c.2 • tanMap E Φ (u y) (H.reeb (u y)))

include 𝒜 in
lemma constSec_eq (c : ℝ × ℝ) (y : X.S) : constSec H Φ u c y = (c.1, c.2 • (𝒜.A (Φ (u y)) (1, 0)).2) := by rw [𝒜.A_one, constSec]

lemma constSec_add (c c' : ℝ × ℝ) (y : X.S) : constSec H Φ u (c + c') y = constSec H Φ u c y + constSec H Φ u c' y := Prod.ext rfl (add_smul _ _ _)

lemma constSec_smul (r : ℝ) (c : ℝ × ℝ) (y : X.S) : constSec H Φ u (r • c) y = r • constSec H Φ u c y := Prod.ext rfl (mul_smul _ _ _)

lemma proj_constSec (c : ℝ × ℝ) (y : X.S) : 𝒜.aP (Φ (u y)) (constSec H Φ u c y) = constSec H Φ u c y := by
  have h := 𝒜.aP_tv (q := u y) c.1 (c.2 • H.reeb (u y))
  rwa [Ambient.tv, map_smul] at h

include 𝒜 in
lemma smooth_constSec {y : X.S} (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y) (c : ℝ × ℝ) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (constSec H Φ u c) y := by
  have e : constSec H Φ u c = fun y => (c.1, c.2 • (𝒜.A (Φ (u y)) (1, 0)).2) := funext (constSec_eq 𝒜 c)
  have h1 : ContDiff ℝ ∞ fun v : ι → ℝ => (c.1, c.2 • (𝒜.A v (1, 0)).2) :=
    contDiff_const.prodMk ((contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const)).const_smul c.2)
  rw [e]
  exact h1.contMDiff.contMDiffAt.comp y (smooth_emb 𝒜 hu)

include 𝒜 in
/-- The derivative of the limit loop is a multiple of the Reeb field. -/
theorem CylEndAt.deriv_eq {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q} (h : CylEndAt W J.Jtilde a u x φ A c q) (t : ℝ) :
    deriv (fun t => Φ (q t)) t = A • tanMap E Φ (q t) (H.reeb (q t)) := by
  have h1 := h.eq_amb 𝒜 t
  obtain ⟨b, ξ, h2⟩ := 𝒜.exists_tv_of (h.tan_deriv 𝒜 t)
  have h3 := congrArg (𝒜.A (Φ (q t))) h1
  rw [map_add, map_zero, h2, 𝒜.A_A_tv, ← h2, show ((A, 0) : ℝ × (ι → ℝ)) = A • ((1 : ℝ), (0 : ι → ℝ)) by simp, map_smul, 𝒜.A_one, ← sub_eq_add_neg, sub_eq_zero] at h3
  exact (congrArg Prod.snd h3).symm

/-- **Near the puncture the constant `(b, λ)` differs from `b ∂_a + λ A R` by a section which decays.** -/
theorem PunctData.end_sub_constSec (D : PunctData W J a u x) (h : W.IsSmoothCylMap J.Jtilde a u) (z : ℝ × ℝ) (k m : ℕ) :
    P1WiEnd k (W.w m x) fun p => constSec H Φ u (z.1, z.2 * D.A) (X.polar D.φ p) - D.field 𝒜 z (X.polar D.φ p) := by
  have h1 := D.end_.asy_emb 𝒜 (h.eventually x).2
  have h2 : ContDiff ℝ ∞ fun v : ι → ℝ => (z.1, (z.2 * D.A) • (𝒜.A v (1, 0)).2) :=
    contDiff_const.prodMk ((contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const)).const_smul _)
  have h3 := h1.comp_loop (w := fun t => Φ (D.q t)) (D.end_.smooth_loop 𝒜) D.end_.per_loop h2
  refine ((h3.sub (D.asy_field 𝒜 h z)).cls k m).congr (s₁ := 0) fun p _ => ?_
  rw [constSec_eq 𝒜, D.end_.deriv_eq 𝒜, 𝒜.A_one (D.q p.2), smul_smul]
  simp

end SFT

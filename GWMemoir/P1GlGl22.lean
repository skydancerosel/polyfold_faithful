import GWMemoir.P1GlGl21

/-!
# A family of maps of the plane, locally invertible uniformly in the parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 72–75) and Theorem 1.12 (p. 9), for genus `0`, three marked points and `Q = S²`.

For the inverse of the one-node chart into the model at a smooth centre, the point `y♯` solves
`W_ξ(x) = t` with `W_ξ` the map `ex(u, ξ)` read in charts.  Away from `ξ = 0` the derivative of
`W_ξ` is not close to the identity; it is close to the invertible derivative `L` of `W_{ξ₀}` at the
base point `x₀`.  This file gives the finite-dimensional statement used there:

* **`p1g22_local_inv`**: for a family `F ξ : ℝ² → ℝ²` with derivatives `F' ξ x` near `(ξ₀, x₀)`,
  `F' ξ x → L` as `(ξ, x) → (ξ₀, x₀)` and `L` invertible, there are `e > 0` and a neighbourhood
  `N` of `ξ₀` such that for `ξ ∈ N`, `F ξ` is injective on `closedBall x₀ e` and its image
  contains `closedBall (F ξ x₀) (κ e)`, `κ = 1 / (2‖L⁻¹‖)`; `e` may be taken below the radius
  of the ball where the derivatives exist;
* `p1g22_local_inv_witness`: the hypotheses hold for the constant family `F ξ = L`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology NNReal
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

section Gen

variable {X : Type*} [TopologicalSpace X] {ξ₀ : X} {F : X → E2 → E2} {F' : X → E2 → E2 →L[ℝ] E2}
  {x₀ : E2} (L : E2 ≃L[ℝ] E2)

/-- The constant `κ = 1 / (2‖L⁻¹‖)` of `p1g22_local_inv`. -/
def p1g22K : ℝ := ((L.toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ)⁻¹ / 2

lemma p1g22K_pos : 0 < p1g22K L := by
  have h : 0 < ((L.toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ) := by
    change 0 < ((‖(L.symm : E2 →L[ℝ] E2)‖₊ : ℝ≥0) : ℝ)
    rw [coe_nnnorm, norm_pos_iff]
    intro h0
    have h1 := L.symm.apply_symm_apply (EuclideanSpace.single 0 1)
    have h2 : (L.symm : E2 →L[ℝ] E2) (L (EuclideanSpace.single 0 1)) = 0 := by rw [h0]; rfl
    rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h2
    have := congrArg (fun v : E2 => v 0) h2
    simp at this
  unfold p1g22K
  positivity

/-- **Local invertibility, uniformly in the parameter.** -/
theorem p1g22_local_inv {e₀ : ℝ} (he₀ : 0 < e₀)
    (hd : ∀ᶠ ξ in 𝓝 ξ₀, ∀ x ∈ ball x₀ e₀, HasFDerivAt (F ξ) (F' ξ x) x)
    (hc : ∀ ε > 0, ∀ᶠ p in 𝓝 ξ₀ ×ˢ 𝓝 x₀, ‖F' p.1 p.2 - (L : E2 →L[ℝ] E2)‖ < ε) :
    ∃ e > 0, e < e₀ ∧ ∀ᶠ ξ in 𝓝 ξ₀, InjOn (F ξ) (closedBall x₀ e) ∧
      SurjOn (F ξ) (closedBall x₀ e) (closedBall (F ξ x₀) (p1g22K L * e)) := by
  set n : ℝ := ((L.toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ) with hn
  have hκ := p1g22K_pos L
  have hn0 : 0 < n := by
    have : 0 < n⁻¹ := by unfold p1g22K at hκ; linarith
    exact inv_pos.1 this
  set c : ℝ≥0 := ⟨n⁻¹ / 2, by positivity⟩ with hcdef
  have hc0 : (0 : ℝ) < c := by change 0 < n⁻¹ / 2; positivity
  obtain ⟨P₁, hN₁, V, hV, hNV⟩ := eventually_prod_iff.1 (hc c hc0)
  obtain ⟨e₁, he₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hV
  set e := min (e₀ / 2) (e₁ / 2) with hedef
  have he : 0 < e := lt_min (by linarith) (by linarith)
  refine ⟨e, he, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  filter_upwards [hd, hN₁] with ξ hdξ hξ
  have hsub0 : closedBall x₀ e ⊆ ball x₀ e₀ :=
    closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hsub1 : closedBall x₀ e ⊆ ball x₀ e₁ :=
    closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have happ : ApproximatesLinearOn (F ξ) (L : E2 →L[ℝ] E2) (closedBall x₀ e) c := by
    intro a ha b hb
    have h := (convex_closedBall x₀ e).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => F ξ x - (L : E2 →L[ℝ] E2) x) (f' := fun x => F' ξ x - (L : E2 →L[ℝ] E2))
      (C := c)
      (fun y hy => ((hdξ y (hsub0 hy)).sub (L : E2 →L[ℝ] E2).hasFDerivAt).hasFDerivWithinAt)
      (fun y hy => (hNV hξ (hball y (hsub1 hy))).le) hb ha
    have e' : F ξ a - F ξ b - (L : E2 →L[ℝ] E2) (a - b) =
        (F ξ a - (L : E2 →L[ℝ] E2) a) - (F ξ b - (L : E2 →L[ℝ] E2) b) := by
      rw [map_sub]; abel
    rw [e']
    exact h
  refine ⟨?_, ?_⟩
  · have hlt : c < (L.toNonlinearRightInverse.nnnorm)⁻¹ := by
      rw [← NNReal.coe_lt_coe, hcdef, NNReal.coe_inv]
      change n⁻¹ / 2 < n⁻¹
      have : 0 < n⁻¹ := inv_pos.2 hn0
      linarith
    have hinj := (happ.antilipschitz (Or.inr (by
      change c < ‖(L.symm : E2 →L[ℝ] E2)‖₊⁻¹
      exact hlt))).injective
    intro a ha b hb hab
    exact congrArg Subtype.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  · have h := happ.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse he.le
      subset_rfl
    have e' : ((((L.toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ))⁻¹ - (c : ℝ)) * e =
        p1g22K L * e := by
      change (n⁻¹ - n⁻¹ / 2) * e = n⁻¹ / 2 * e
      ring
    rwa [e'] at h

/-- **Witness for `p1g22_local_inv`**: the constant family `F ξ = L`, `F' ξ x = L`. -/
theorem p1g22_local_inv_witness :
    ∃ e > 0, e < 1 ∧ ∀ᶠ ξ in 𝓝 ξ₀, InjOn (fun x => L x) (closedBall x₀ e) ∧
      SurjOn (fun x => L x) (closedBall x₀ e) (closedBall (L x₀) (p1g22K L * e)) :=
  p1g22_local_inv (F := fun _ x => L x) (F' := fun _ _ => (L : E2 →L[ℝ] E2)) L one_pos
    (Eventually.of_forall fun _ x _ => (L : E2 →L[ℝ] E2).hasFDerivAt)
    fun ε hε => Eventually.of_forall fun _ => by simpa using hε

end Gen

end GWMemoir

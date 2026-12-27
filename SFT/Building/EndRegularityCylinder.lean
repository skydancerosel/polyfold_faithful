import GWMemoir.General.RegularityEquation
import SFT.Fredholm.MapIndexWeights

/-!
# Regularity at an end of a cylinder: the weight and the derivative

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3 and §18.3; HWZ, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, §4.4, Proposition 4.18 (the case of the nodal points).

* **`cylClass_weight`**: if `Y` is of class `(n + 1, δ)` on `ℝ × S¹` and `∂_s Y + J ∂_t Y + S(t) Y` is of class `(n, δ')`, `0 < δ ≤ δ'`, and
  `-J ∂_t - S` has no eigenvalue `μ ≠ 0` with `|μ| < Δ`, `δ' < Δ`, then `Y` is of class `(n + 1, δ')`.
* **`end_weight`**: the same at the end `s → ∞`.
* **`cylClass_succ_of_matrix`**: if `∂_s w + (J + X) ∂_t w = F`, `(J + X)² = -1`, with `w`, `F`, `X` of class `(k, 0)`, `X` small, then `w` is of class `(k + 1, 0)`.
* **`end_succ`**: the same at the end, with a weight: the class `(k, δ')` of `y` improves to `(k + 1, δ')`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Fredholm

noncomputable section

local notation "β" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. The weight -/

section Weight

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

lemma inner_clm_basis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V) (A : V →L[ℝ] V) (v : V) (i : Fin n) :
    ∑ l, ⟪b i, A (b l)⟫ * ⟪b l, v⟫ = ⟪b i, A v⟫ := by
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, b.repr_apply_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- **The weight of a solution on the cylinder**: the case of constant coefficients in `s`. -/
theorem cylClass_weight {Δ δ δ' : ℝ} (hg : GapEnds J Δ S S) {n : ℕ} (hn : 2 ≤ n) (h0 : 0 < δ) (hδ : δ ≤ δ') (hΔ : δ' < Δ)
    {Y H : ℝ × ℝ → V} (hY : CylClass (n + 1) δ Y) (hH : CylClass n δ' H)
    (heq : ∀ p : ℝ × ℝ, fderiv ℝ Y p (1, 0) + J.J (fderiv ℝ Y p (0, 1)) + S (p.2 : S¹) (Y p) = H p) : CylClass (n + 1) δ' Y := by
  let b := stdOrthonormalBasis ℝ V
  have hS : ContDiff ℝ ∞ fun t : ℝ => S (t : S¹) := hg.smooth_p
  have hE : HasEnds b S S (matE b fun x : ℝ × ℝ => S (x.2 : S¹)) :=
    endLim_hasEnds (δ := fun _ => 1) (fun s t => by simp only [AddCircle.coe_add_period]) (EndLim.of_t (fun _ => one_pos) hS) (EndLim.of_t (fun _ => one_pos) hS)
  have hd0 : 0 ≤ δ := h0.le
  have hd1 : 0 ≤ δ' := h0.le.trans hδ
  have hw' : ∀ i, ∃ w : Polyfold.CylinderSobolev.H (n + 1) hd0, (w.val : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => ⟪b i, Y p⟫ := fun i => (hY.cls (innerSL ℝ (b i))).choose_spec
  have hf' : ∀ i, ∃ f : Polyfold.CylinderSobolev.H n hd1, (f.val : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => ⟪b i, H p⟫ := fun i => (hH.cls (innerSL ℝ (b i))).choose_spec
  choose w hw using hw'
  choose f hf using hf'
  have hC := hY.contDiff_one (by omega)
  have hW : ∀ i, (Polyfold.CylinderSobolev.H.val (dsH n hd0 (w i)) : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun p => ⟪b i, fderiv ℝ Y p (1, 0)⟫) ∧
      (Polyfold.CylinderSobolev.H.val (dtH n hd0 (w i)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => ⟪b i, fderiv ℝ Y p (0, 1)⟫ := fun i => by
    have h := CylClass.fderiv_aux hn (hY.clm (innerSL ℝ (b i))) hd0 (w i) (hw i)
    exact ⟨h.1.trans (.of_forall fun p => (hY.fderiv_clm (by omega) (innerSL ℝ (b i)) p _).symm),
      h.2.trans (.of_forall fun p => (hY.fderiv_clm (by omega) (innerSL ℝ (b i)) p _).symm)⟩
  have key : Cl n δ' (vl (dOp n hd0 (matJ b J) (matE b fun x : ℝ × ℝ => S (x.2 : S¹)) hE.coef w)) := by
    refine ⟨hd1, f, ?_⟩
    filter_upwards [vl_dOp (J' := matJ b J) hE.coef w, ae_all_iff.2 hf, ae_all_iff.2 hw, ae_all_iff.2 fun i => (hW i).1, ae_all_iff.2 fun i => (hW i).2]
      with y e1 e2 e3 e4 e5
    rw [e1]
    funext i
    have a1 : vl (hd := hd1) f y i = ⟪b i, H y⟫ := e2 i
    have a2 : ∀ l, vl w y l = ⟪b l, Y y⟫ := e3
    have a3 : vl (dsN (Fin _) n hd0 w) y i = ⟪b i, fderiv ℝ Y y (1, 0)⟫ := e4 i
    have a4 : ∀ l, vl (dtN (Fin _) n hd0 w) y l = ⟪b l, fderiv ℝ Y y (0, 1)⟫ := e5
    simp only [Pi.add_apply]
    rw [a1, a3]
    simp only [a2, a4, matJ, matE]
    rw [inner_clm_basis b J.J, inner_clm_basis b (S (y.2 : S¹)), ← heq y, inner_add_right, inner_add_right, add_assoc]
  obtain ⟨_, v, hv⟩ := two_weights_regular hE hg (by omega : 1 ≤ n) h0 hd0 hδ hΔ key
  refine ⟨hY.cont, hY.per, fun ℓ => ?_⟩
  have h1 : ∀ i, P1WiH (n + 1) δ' fun p => ⟪b i, Y p⟫ := fun i => ⟨hd1, v i, by
    filter_upwards [hv, hw i] with y e1 e2
    exact (congrFun e1 i).trans e2⟩
  refine (P1WiH.sum (k := n + 1) Finset.univ hd1 fun i _ => (h1 i).smul (ℓ (b i))).congr' fun p => ?_
  conv_rhs => rw [← b.sum_repr (Y p)]
  simp only [map_sum, map_smul, b.repr_apply_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The weight of a solution at the end** `s → ∞`. -/
theorem end_weight {Δ δ δ' : ℝ} (hg : GapEnds J Δ S S) {n : ℕ} (hn : 2 ≤ n) (h0 : 0 < δ) (hδ : δ ≤ δ') (hΔ : δ' < Δ)
    {y f : ℝ × ℝ → V} (hy : P1WiEnd (n + 1) δ y) (hf : P1WiEnd n δ' f)
    (heq : ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → fderiv ℝ y p (1, 0) + J.J (fderiv ℝ y p (0, 1)) + S (p.2 : S¹) (y p) = f p) : P1WiEnd (n + 1) δ' y := by
  have hδ' : 0 ≤ δ' := h0.le.trans hδ
  obtain ⟨a₁, k1⟩ := cylClass_cut hy
  obtain ⟨a₂, k2⟩ := cylClass_cut hf
  obtain ⟨a₃, k3⟩ := differentiableAt_of_end (by omega) hy
  obtain ⟨a₄, k4⟩ := heq
  obtain ⟨a, l1, l2, l3, l4⟩ : ∃ a, a₁ ≤ a ∧ a₂ ≤ a ∧ a₃ ≤ a ∧ a₄ ≤ a := ⟨max a₁ (max a₂ (max a₃ a₄)), by simp⟩
  have d1 := fderiv_cut (y := y) (s₀ := a) (s₁ := a + 1) (by linarith) fun p hp => k3 p (by linarith)
  refine endClass_of_cut (s := a + 1) (cylClass_weight hg hn h0 hδ hΔ (k1 _ (by linarith))
    (H := fun p => β (p.1 - (a + 1)) • f p + dcut (a + 1) p.1 • β (p.1 - a) • y p)
    ((k2 _ (by linarith)).add (cylClass_dcut ((k1 a l1).mono (by omega) h0.le le_rfl) hδ')) fun p => ?_)
  rw [(d1 p).1, (d1 p).2, dcut_smul_beta le_rfl, map_smul, map_smul]
  by_cases hp : p.1 ≤ a + 1
  · rw [Real.smoothTransition.zero_of_nonpos (show p.1 - (a + 1) ≤ 0 by linarith)]; simp
  · push Not at hp
    rw [← k4 p (by linarith)]
    module

end Weight

/-! ## 2. The derivative -/

section Derivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- **Elliptic regularity on the cylinder** for `∂_s w + (J + X) ∂_t w = F`, where `(J + X)² = -1` on `∂_t w` and `X` is small. -/
theorem cylClass_succ_of_matrix (hk : 3 ≤ k) {J₀ : E →L[ℝ] E} (hJ : ∀ v, J₀ (J₀ v) = -v) : ∃ r > 0,
    ∀ {X : ℝ × ℝ → E →L[ℝ] E} {w F : ℝ × ℝ → E} {a : ℝ}, CylClass k 0 X → (∀ p : ℝ × ℝ, p.1 ≤ a → X p = 0) → (∀ p, ‖X p‖ < r) →
      (∀ p, (J₀ + X p) ((J₀ + X p) (fderiv ℝ w p (0, 1))) = -fderiv ℝ w p (0, 1)) → CylClass k 0 w → CylClass k 0 F →
      (∀ p, fderiv ℝ w p (1, 0) + (J₀ + X p) (fderiv ℝ w p (0, 1)) = F p) → CylClass (k + 1) 0 w := by
  set c : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := (-(1 / 2 : ℝ)) • ContinuousLinearMap.compL ℝ E E E J₀ with hc
  have hca : ∀ A v, c A v = -(1 / 2 : ℝ) • J₀ (A v) := fun A v => rfl
  have hu : ∀ᶠ A in 𝓝 (0 : E →L[ℝ] E), IsUnit (1 + c A) := by
    have h1 : ContinuousAt (fun A : E →L[ℝ] E => 1 + c A) 0 := by fun_prop
    exact h1.eventually (by simp only [map_zero, add_zero]; exact Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hu
  refine ⟨r, hr, fun {X w F a} hX hX0 hXr hsq hw hF heq => ?_⟩
  have hb : ∀ p, X p ∈ Metric.ball (0 : E →L[ℝ] E) r := fun p => mem_ball_zero_iff.2 (hXr p)
  have h0b : (0 : E →L[ℝ] E) ∈ Metric.ball (0 : E →L[ℝ] E) r := Metric.mem_ball_self hr
  have hs2 : ContDiffOn ℝ ∞ (fun A => Ring.inverse (1 + c A)) (Metric.ball 0 r) := fun A hA => by
    obtain ⟨e, he⟩ := hball A hA
    have h2 : ContDiffAt ℝ ∞ Ring.inverse (1 + c A) := by rw [← he]; exact contDiffAt_ringInverse ℝ e
    have h3 : ContDiffAt ℝ ∞ (fun A : E →L[ℝ] E => 1 + c A) A := by fun_prop
    exact (h2.comp A h3).contDiffWithinAt
  have k1 : CylClass k 0 fun p => (1 + c (X p)) - 1 := by simpa using hX.clm c
  have k2 := hX.comp_sub hk hX0 Metric.isOpen_ball h0b hs2 hb
  simp only [map_zero, add_zero, Ring.inverse_one] at k2
  have hCF : CylClass k 0 fun p => (1 + c (X p)) (F p) := by
    have h := ((hX.clm c).bilin hk (by omega) le_rfl hF (ContinuousLinearMap.id ℝ (E →L[ℝ] E))).mono le_rfl le_rfl (by simp) |>.add hF
    have e : (fun p => (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (c (X p)) (F p) + F p) = fun p => (1 + c (X p)) (F p) := by
      funext p
      change c (X p) (F p) + F p = F p + c (X p) (F p)
      exact add_comm _ _
    rwa [e] at h
  refine cylClass_succ_of_equation hk hJ k1 k2 (fun p => Ring.mul_inverse_cancel _ (hball _ (hb p)))
    (fun p => Ring.inverse_mul_cancel _ (hball _ (hb p))) hw hCF fun p => ?_
  rw [← heq p, map_add]
  congr 1
  have h3 := hsq p
  set v := fderiv ℝ w p (0, 1)
  have h4 : J₀ (X p v) + X p (J₀ v) + X p (X p v) = 0 := by
    simp only [_root_.add_apply, map_add, hJ] at h3
    have h5 := sub_eq_zero.2 h3
    rw [← h5]; abel
  have h5 : X p (J₀ v) + X p (X p v) = -J₀ (X p v) := by
    rw [eq_neg_iff_add_eq_zero, ← h4]; abel
  simp only [_root_.add_apply, one_apply_eq_self, map_add, hca, map_smul, hJ]
  have h6 : J₀ (X p (J₀ v)) + J₀ (X p (X p v)) = X p v := by rw [← map_add, h5, map_neg, hJ, neg_neg]
  rw [smul_neg, ← sub_eq_zero]
  have h7 : (1 / 2 : ℝ) • (J₀ (X p (J₀ v)) + J₀ (X p (X p v)) - X p v) = 0 := by rw [h6, sub_self, smul_zero]
  rw [← h7]
  module

/-- **The derivative of a solution at the end**: for `∂_s y + (J + X) ∂_t y = F` with `(J + X)² = -1` and `X → 0`, the class `(k, δ')` of `y`, `F` gives the class
`(k + 1, δ')` of `y`. -/
theorem end_succ (hk : 3 ≤ k) {J₀ : E →L[ℝ] E} (hJ : ∀ v, J₀ (J₀ v) = -v) {ρ δ' : ℝ} (hρ : 0 < ρ) (hδ' : 0 ≤ δ') {X : ℝ × ℝ → E →L[ℝ] E} {y F : ℝ × ℝ → E}
    (hX : P1WiEnd k ρ X) (hy : P1WiEnd k δ' y) (hF : P1WiEnd k δ' F) (hsq : ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ∀ v, (J₀ + X p) ((J₀ + X p) v) = -v)
    (heq : ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → fderiv ℝ y p (1, 0) + (J₀ + X p) (fderiv ℝ y p (0, 1)) = F p) : P1WiEnd (k + 1) δ' y := by
  obtain ⟨r, hr, hreg⟩ := cylClass_succ_of_matrix hk hJ
  have hX0 : EndClass k ρ X 0 := hX.congr (s₁ := 0) fun p _ => (sub_zero _).symm
  obtain ⟨a₁, k1⟩ := cylClass_cut hy
  obtain ⟨a₂, k2⟩ := hX0.eventually hk (Metric.ball_mem_nhds 0 hr)
  obtain ⟨a₃, k3⟩ := cylClass_cut hF
  obtain ⟨a₄, k4⟩ := differentiableAt_of_end hk hy
  obtain ⟨a₅, k5⟩ := heq
  obtain ⟨a₆, k6⟩ := cylClass_cut hX
  obtain ⟨a₇, k7⟩ := hsq
  obtain ⟨a, l0, l1, l2, l3, l4, l5, l6, l7⟩ : ∃ a, 0 ≤ a ∧ a₁ ≤ a ∧ a₂ ≤ a ∧ a₃ ≤ a ∧ a₄ ≤ a ∧ a₅ ≤ a ∧ a₆ ≤ a ∧ a₇ ≤ a :=
    ⟨max 0 (max a₁ (max a₂ (max a₃ (max a₄ (max a₅ (max a₆ a₇)))))), by simp⟩
  set D : ℝ × ℝ → E →L[ℝ] E := fun p => β (p.1 - (a + 1)) • X p with hD
  set Y : ℝ × ℝ → E := fun p => β (p.1 - (a + 2)) • y p with hY
  have m1 : CylClass k δ' Y := k1 _ (by linarith)
  have d1 := fderiv_cut (y := y) (s₀ := a) (s₁ := a + 2) (by linarith) fun p hp => k4 p (by linarith)
  have hY0 : ∀ p : ℝ × ℝ, p.1 ≤ a + 2 → Y p = 0 := fun p hp => by
    simp only [hY]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have hD0 : ∀ p : ℝ × ℝ, p.1 ≤ a + 1 → D p = 0 := fun p hp => by
    simp only [hD]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have hD1 : ∀ p : ℝ × ℝ, a + 2 ≤ p.1 → D p = X p := fun p hp => by
    simp only [hD]; rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have hDr : ∀ p, ‖D p‖ < r := fun p => by
    by_cases hp : p.1 ≤ a + 1
    · rw [hD0 p hp, norm_zero]; exact hr
    · push Not at hp
      have h3 := k2 p (by linarith)
      rw [mem_ball_zero_iff] at h3
      refine lt_of_le_of_lt ?_ h3
      simp only [hD]
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  set W : ℝ × ℝ → E := fun p => Real.exp (δ' * p.1) • Y p with hW
  have hWc : CylClass k 0 W := m1.exp_smul fun p hp => hY0 p (by linarith)
  set R : ℝ × ℝ → E := fun p => β (p.1 - (a + 2)) • F p + dcut (a + 2) p.1 • y p with hR
  have hRc : CylClass k δ' R := (k3 _ (by linarith)).add (by
    have h := cylClass_dcut (s := a + 2) (k1 (a + 1) (by linarith)) hδ'
    have e : (fun p : ℝ × ℝ => dcut (a + 2) p.1 • β (p.1 - (a + 1)) • y p) = fun p => dcut (a + 2) p.1 • y p := funext fun p => dcut_smul_beta (by linarith) _
    rwa [e] at h)
  have hR0 : ∀ p : ℝ × ℝ, p.1 ≤ 0 → R p = 0 := fun p hp => by
    simp only [hR]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), dcut_of_le (by linarith), zero_smul, zero_smul, add_zero]
  have hFc : CylClass k 0 fun p => Real.exp (δ' * p.1) • R p + δ' • W p := (hRc.exp_smul hR0).add (hWc.const_smul δ')
  have hYd : ∀ p, DifferentiableAt ℝ Y p := fun p => (m1.contDiff_one hk).differentiable (by simp) p
  have hWd : ∀ p : ℝ × ℝ, fderiv ℝ W p (1, 0) = Real.exp (δ' * p.1) • fderiv ℝ Y p (1, 0) + δ' • W p ∧
      fderiv ℝ W p (0, 1) = Real.exp (δ' * p.1) • fderiv ℝ Y p (0, 1) := fun p => by
    have e1 : HasDerivAt (fun s => Real.exp (δ' * s)) (Real.exp (δ' * p.1) * δ') p.1 := by simpa using ((hasDerivAt_id p.1).const_mul δ').exp
    have e2 : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (δ' * p.1)) ((Real.exp (δ' * p.1) * δ') • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      e1.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have e3 : fderiv ℝ W p = _ := (e2.smul (hYd p).hasFDerivAt).fderiv
    rw [e3]
    constructor
    · simp only [hW]; simp [mul_comm, mul_smul]
    · simp
  have hW2 : ∀ p : ℝ × ℝ, p.1 ≤ a + 2 → fderiv ℝ W p (0, 1) = 0 := fun p hp => by
    rw [(hWd p).2, (d1 p).2, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, smul_zero]
  have hWreg := hreg ((k6 (a + 1) (by linarith)).mono le_rfl le_rfl hρ.le) hD0 hDr (fun p => by
    rcases le_total p.1 (a + 2) with hp | hp
    · rw [hW2 p hp]; simp
    · change (J₀ + D p) ((J₀ + D p) _) = _
      rw [hD1 p hp]; exact k7 p (by linarith) _) hWc hFc fun p => by
    change _ + (J₀ + D p) _ = _
    rw [(hWd p).1, (hWd p).2, map_smul, (d1 p).1, (d1 p).2]
    simp only [hR]
    rcases le_total p.1 (a + 2) with hp | hp
    · rw [Real.smoothTransition.zero_of_nonpos (show p.1 - (a + 2) ≤ 0 by linarith), dcut_of_le hp]; simp
    · rw [hD1 p hp, ← k5 p (by linarith), map_smul]
      module
  refine endClass_of_cut (s := a + 2) (y := y) ?_
  have h4 := hWreg.exp_neg_smul hδ' fun p hp => by
    simp only [hW]; rw [hY0 p (by linarith), smul_zero]
  have h5 : (fun p : ℝ × ℝ => Real.exp (-δ' * p.1) • W p) = Y := by
    funext p
    simp only [hW]
    rw [smul_smul, ← Real.exp_add]; simp
  rwa [h5] at h4

end Derivative

end SFT

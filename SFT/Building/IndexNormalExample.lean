import SFT.Building.IndexNormalAll
import SFT.Building.EndCylinderIndex

/-!
# Exchange of the loops by scalars: examples

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The loop `S' = 2πn`, `n ∈ ℤ`, is admissible at every puncture, since the eigenvalues of `-J ∂_t - 2πn` are the numbers `2πk` and the weights are below `2π`. If the loop at the puncture is `0`, the
exchange with `2πn` changes the index by `2n dim_ℂ V`.

* `not_mem_specSet_scalar`: the condition on the eigenvalues; `czE_scalar`: the number `μ(Φ_{S - ε})` of this loop.
* **`exists_scalar_exchange`**: for the trivial bundle with fibre `F` over an arbitrary surface with weights, and integers `n_x` at the punctures, there is a term `A'` with
  `ind (∂̄ + A') = ind ∂̄ + Σ_x n_x dim_ℝ F`.
* **`exists_exchange_sphere`**: on the sphere with two punctures and with fibre `ℂ` there is a term `A'` with `ind (∂̄ + A') = ind ∂̄ + 2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop scalarLoop isFundamental_scalar cz_scalar scalar_ne)
open SFT.Node (isSymm_zero isLoopSmooth_zero eq_zero_of_mem_specSet)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Scalar loops -/

section Scalar

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma scalarLoop_shift (c d : ℝ) : (scalarLoop V c).shift d = scalarLoop V (c + d) := Subtype.ext (ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => by
  change c • v - (-d) • v = (c + d) • v
  rw [neg_smul, sub_neg_eq_add, add_smul])

lemma scalarLoop_zero : scalarLoop V 0 = Mdl.zeroLoop V := Subtype.ext (ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => by
  change (0 : ℝ) • v = (0 : V)
  rw [zero_smul])

lemma ne_mul_two_pi (n : ℤ) {μ : ℝ} (h0 : μ < 0) (h1 : -(2 * Real.pi) < μ) (k : ℤ) : 2 * Real.pi * n + μ ≠ k * (2 * Real.pi) := fun h => by
  have hπ := Real.two_pi_pos
  have h2 : (k : ℝ) < n := by nlinarith
  have h3 : (n : ℝ) < k + 1 := by nlinarith
  have h4 : k < n := by exact_mod_cast h2
  have h5 : n < k + 1 := by exact_mod_cast h3
  omega

/-- **The loop `2πn` has no eigenvalue between `-2π` and `0`.** -/
theorem not_mem_specSet_scalar (J : ComplexStr V) (n : ℤ) {μ : ℝ} (h0 : μ < 0) (h1 : -(2 * Real.pi) < μ) :
    μ ∉ specSet (SFT.Fredholm.asymOp J (scalarLoop V (2 * Real.pi * n)).1) := by
  refine Fredholm.SmLoop.nd_shift.1 ?_
  rw [scalarLoop_shift]
  exact Fredholm.SmLoop.nd_of_arc (isFundamental_scalar J (ne_mul_two_pi n h0 h1))

/-- The number `μ(Φ_{S - ε})` for `S = 2πn` is `(2n - 1) dim_ℂ V`. -/
theorem czE_scalar (J : ComplexStr V) (n : ℤ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * Real.pi) : czE J (scalarLoop V (2 * Real.pi * n)) ε = J.cdim * (2 * n - 1) := by
  have hc := ne_mul_two_pi n (neg_lt_zero.2 hε) (neg_lt_neg hε')
  have h2 := isFundamental_scalar J hc
  rw [← scalarLoop_shift] at h2
  have hπ := Real.two_pi_pos
  have hf : ⌊(2 * Real.pi * n + -ε) / (2 * Real.pi)⌋ = n - 1 := by
    rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
    push_cast
    constructor <;> nlinarith
  rw [czE_eq (Fredholm.SmLoop.nd_of_arc h2), Fredholm.SmLoop.cz_eq _ h2, cz_scalar J hc, hf]; ring

end Scalar

namespace EndSystem.EndBundle

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The fibre of a frame of the trivial bundle has the dimension of `F`. -/
lemma finrank_const {W : EndSystem X} {J₀ : F →L[ℝ] F} {hJ : ∀ v, J₀ (J₀ v) = -v} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (Φ : (EndBundle.const W J₀ hJ).Frame V A) (hU : Φ.x ∈ Φ.U) : finrank ℝ V = finrank ℝ F := by
  obtain ⟨s, hs⟩ := Φ.exists_ge (Φ.isOpen.mem_nhds hU)
  obtain ⟨-, h1, h2⟩ := hs (s, 0) le_rfl
  exact (LinearEquiv.ofLinearMap (Φ.Λ (X.polar Φ.φ (s, 0))).toLinearMap (Φ.Λ' (X.polar Φ.φ (s, 0))).toLinearMap (LinearMap.ext fun v => Φ.proj _ h1 h2 v)
    (LinearMap.ext fun v => Φ.inv _ h1 h2 v)).finrank_eq

/-- **The asymptotic form of the trivial bundle** with `A = 0`: the loop is `0`. -/
lemma exists_asymForm_const (W : EndSystem X) (J₀ : F →L[ℝ] F) (hJ : ∀ v, J₀ (J₀ v) = -v) (x : X.S) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V) (Ψ : (EndBundle.const W J₀ hJ).AsymForm V 0 x), Ψ.S = 0 := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  obtain ⟨k, T, hT⟩ := exists_cxE J₀ hJ
  have hz : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] k m, P1WiEnd k (W.w m x) fun _ : ℝ × ℝ => (0 : E) := fun _ m => end_zero (W.w_pos m x).le
  exact ⟨CxE k, inferInstance, inferInstance, inferInstance, {
    φ := φ
    hφ := hφ
    J₀ := cxE k
    S := 0
    symm := isSymm_zero
    smooth_S := isLoopSmooth_zero
    gap := fun m μ hμ h => h.2.ne (eq_zero_of_mem_specSet hμ (by rw [abs_of_neg h.2]; linarith [h.1, W.lt m x]))
    G := fun _ => T
    L := fun _ => T.symm
    a := fun _ => 0
    smooth_G := contDiff_const
    smooth_L := contDiff_const
    smooth_a := contDiff_const
    per_G := fun _ => rfl
    per_L := fun _ => rfl
    per_a := fun _ => rfl
    inv := fun _ => T.symm_apply_apply
    lim_P := fun k m => (hz k m).congr (s₁ := 0) fun p _ => by
      ext1 v; change 0 = v - T (T.symm v); rw [T.apply_symm_apply, sub_self]
    lim_K := fun k m => (hz k m).congr (s₁ := 0) fun p _ => by
      ext1 v; change 0 = J₀ v - T ((cxE _).J (T.symm v)); rw [← hT, T.apply_symm_apply, sub_self]
    lim_A := fun k m => (hz k m).congr (s₁ := 0) fun p _ => by ext1 v; simp
    eq_S := fun t v => by simp }, rfl⟩

/-- **Frames of the trivial bundle at the punctures**, with the loops `0`. -/
theorem exists_punctureFrames_const (W : EndSystem X) (J₀ : F →L[ℝ] F) (hJ : ∀ v, J₀ (J₀ v) = -v) :
    ∃ 𝓕 : (EndBundle.const W J₀ hJ).PunctureFrames 0, ∀ x, (𝓕.Φ x).loop = Mdl.zeroLoop (𝓕.V x) := by
  choose V i₁ i₂ i₃ Ψ h0 using fun x : W.Γ => exists_asymForm_const W J₀ hJ x.1
  choose Φ h1 h2 h3 h4 using fun x : W.Γ => (Ψ x).exists_frame (isZeroOrder_zero _) (Or.inl x.2)
  exact ⟨⟨V, Φ, h1, h2⟩, fun x => Subtype.ext ((h4 x).trans (h0 x))⟩

/-- **Exchange with the loops `2πn_x`** for the trivial bundle: the index grows by `Σ_x n_x dim_ℝ F`. -/
theorem exists_scalar_exchange (W : EndSystem X) [Fintype W.Γ] (J₀ : F →L[ℝ] F) (hJ : ∀ v, J₀ (J₀ v) = -v) (n : W.Γ → ℤ) {N : Set X.S} (hN : ∀ x ∈ W.Γ, N ∈ 𝓝 x) :
    ∃ A' : X.S → F →L[ℝ] E2 →L[ℝ] F, (EndBundle.const W J₀ hJ).IsZeroOrder A' ∧ (∀ y ∉ N, A' y = 0) ∧
      ∀ {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ) {D D' : ScOperator (sec (isMatched_const W J₀ hJ) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((EndBundle.const W J₀ hJ).sp ℓ hℓ)},
        (∀ m v y, (EndBundle.const W J₀ hJ).ev hℓ m y (D m v) = (EndBundle.const W J₀ hJ).cr 0 (fun z => sev (isMatched_const W J₀ hJ) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) →
        (∀ m v y, (EndBundle.const W J₀ hJ).ev hℓ m y (D' m v) = (EndBundle.const W J₀ hJ).cr A' (fun z => sev (isMatched_const W J₀ hJ) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) →
        (D m).IsFredholm ∧ (D' m).IsFredholm ∧ fredholmIndex (D' m) = fredholmIndex (D m) + ∑ x, n x * (finrank ℝ F : ℤ) := by
  classical
  have hA := isZeroOrder_zero (EndBundle.const W J₀ hJ)
  have hE := (isAsymptotic_const W J₀ hJ).exists_frame (isMatched_const W J₀ hJ) hA
  obtain ⟨𝓕, h0⟩ := exists_punctureFrames_const W J₀ hJ
  obtain ⟨A', a1, a2, -, -, a5⟩ := 𝓕.exists_exchange_all (fun x => scalarLoop (𝓕.V x) (2 * Real.pi * n x))
    (fun x m μ hμ h => not_mem_specSet_scalar _ (n x) h.2 (by linarith [h.1, W.lt m (𝓕.Φ x).x]) hμ) hA hE hN
  refine ⟨A', a1, a2, fun {ℓ hℓ} m D D' hD hD' => ?_⟩
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : W.Γ, ε < W.w (m + 1) x := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : W.Γ, ε < W.w (m + 1) x :=
      Filter.eventually_all.2 fun x => nhdsWithin_le_nhds (gt_mem_nhds (W.w_pos (m + 1) x))
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  obtain ⟨h1, h2⟩ := a5 _ m hD hD' ε hε fun x hx => hε' ⟨x, hx⟩
  refine ⟨((isScFredholm_cr _ hA hℓ hE hD).2 m).1, h1, h2.trans (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))⟩
  have h3 : ε < 2 * Real.pi := (hε' x).trans (W.lt _ _)
  have h4 : (finrank ℝ F : ℤ) = 2 * (𝓕.Φ x).J₀.cdim := by
    rw [← finrank_const (𝓕.Φ x) (𝓕.mem x), (𝓕.Φ x).J₀.finrank_eq]; push_cast; ring
  rw [h0, czE_scalar _ _ hε h3, czE_zero _ hε h3, h4]; ring

/-! ## 3. The sphere with two punctures -/

/-- Weights below `1` at both punctures. -/
lemma exWeights : CylEnd.Weights (fun m : ℕ => 1 - 1 / ((m : ℝ) + 2)) fun m : ℕ => 1 - 1 / ((m : ℝ) + 2) := by
  have h1 : ∀ m : ℕ, 0 < 1 - 1 / ((m : ℝ) + 2) := fun m => by
    rw [sub_pos, div_lt_one (by positivity)]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have h2 : StrictMono fun m : ℕ => 1 - 1 / ((m : ℝ) + 2) := strictMono_nat_of_lt_succ fun m => by
    have h := one_div_lt_one_div_of_lt (a := (m : ℝ) + 2) (b := ((m + 1 : ℕ) : ℝ) + 2) (by positivity) (by push_cast; linarith)
    linarith
  have h3 : ∀ m : ℕ, 1 - 1 / ((m : ℝ) + 2) < 2 * Real.pi := fun m => by
    have : 0 < 1 / ((m : ℝ) + 2) := by positivity
    linarith [Real.pi_gt_three]
  exact ⟨h1, h1, h2, h2, h3, h3⟩

/-- The multiplication by `i` on `ℂ`. -/
def mulI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I

lemma mulI_mulI (v : ℂ) : mulI (mulI v) = -v := by
  change Complex.I * (Complex.I * v) = -v
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- **A change of the index on the sphere with two punctures**, fibre `ℂ`: there are a term `A'` of order zero, equal to `0` off a given neighbourhood of the punctures, and Fredholm operators `D = ∂̄`,
`D' = ∂̄ + A'` with `ind D' = ind D + 2` on every level. -/
theorem exists_exchange_sphere {N : Set CylEnd.Sp.S} (hN : ∀ x ∈ (CylEnd.sphEnd exWeights).Γ, N ∈ 𝓝 x) :
    let B := EndBundle.const (CylEnd.sphEnd exWeights) mulI mulI_mulI
    let hB := isMatched_const (CylEnd.sphEnd exWeights) mulI mulI_mulI
    ∃ (A' : CylEnd.Sp.S → ℂ →L[ℝ] E2 →L[ℝ] ℂ) (D D' : ScOperator (sec hB (2 + 1) (by omega)) (B.sp 2 le_rfl)), B.IsZeroOrder A' ∧ (∀ y ∉ N, A' y = 0) ∧
      (∀ m v y, B.ev le_rfl m y (D m v) = B.cr 0 (fun z => sev hB (by omega) m z v) y) ∧
      (∀ m v y, B.ev le_rfl m y (D' m v) = B.cr A' (fun z => sev hB (by omega) m z v) y) ∧
      ∀ m, (D m).IsFredholm ∧ (D' m).IsFredholm ∧ fredholmIndex (D' m) = fredholmIndex (D m) + 2 := by
  classical
  intro B hB
  let _ : Fintype (CylEnd.sphEnd exWeights).Γ := (CylEnd.sphEnd exWeights).finite.fintype
  have h0 : CylEnd.p0 ∈ (CylEnd.sphEnd exWeights).Γ := Or.inl rfl
  obtain ⟨A', a1, a2, a3⟩ := exists_scalar_exchange (CylEnd.sphEnd exWeights) mulI mulI_mulI (Pi.single ⟨CylEnd.p0, h0⟩ 1) hN
  obtain ⟨D, hD⟩ := exists_crOp hB (isZeroOrder_zero B) (ℓ := 2) le_rfl
  obtain ⟨D', hD'⟩ := exists_crOp hB a1 (ℓ := 2) le_rfl
  refine ⟨A', D, D', a1, a2, hD, hD', fun m => ?_⟩
  obtain ⟨h1, h2, h3⟩ := a3 m hD hD'
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [← Finset.sum_mul, Finset.sum_pi_single', if_pos (Finset.mem_univ _), Complex.finrank_real_complex]; rfl

end EndSystem.EndBundle

end SFT

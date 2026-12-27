import SFT.Orientation.ConstGlue
import SFT.Fredholm.Examples

/-!
# An example for the transport with asymptotic constants

* `isFredholm_coprod`, `isFredholm_of_coprod`, `isFredholm_of_prodMap`: finitely many columns and a second summand do not change the Fredholm property.
* `isFredholm_gluedL`: the operator on the glued cylinder is a Fredholm operator for `R ≥ 6`; so the statement of `const_neck_transport` is not empty.
* **`const_example`**, `exists_const_example`: for every smooth symmetric loop `S`, with an arbitrary kernel, all hypotheses of `const_neck_transport` hold for a weight `δ > 0`, the mean value `avgL`, the matrix `(β, 1 - β)` and two trivial cylinders, with one common constant at the neck and one constant at the other end of the first cylinder.

The gluing map is that of Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

/-- The cut-off function `β`. -/
local notation "β₀" => stdCutoff

noncomputable section

namespace SFT.Orientation

universe v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}
variable {k m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hs : IsLoopSmooth S)

/-! ## 1. Fredholm operators and further columns -/

section Alg

variable {E F E' F' W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

open scoped LinearMap.FiniteRangeSetoid in
theorem equiv_mid {A₁ A₂ A₃ A₄ : Type*} [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂] [AddCommGroup A₃] [Module ℝ A₃] [AddCommGroup A₄] [Module ℝ A₄] {f g : A₂ →ₗ[ℝ] A₃} (h : f ≈ g) (p : A₃ →ₗ[ℝ] A₄) (q : A₁ →ₗ[ℝ] A₂) : p ∘ₗ (f ∘ₗ q) ≈ p ∘ₗ (g ∘ₗ q) :=
  LinearMap.FiniteRangeSetoid.equiv_comp_left (LinearMap.FiniteRangeSetoid.equiv_comp_right h)

open scoped LinearMap.FiniteRangeSetoid in
theorem equiv_of_eq {A₁ A₂ : Type*} [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂] {f g : A₁ →ₗ[ℝ] A₂} (h : f = g) : f ≈ g := h ▸ Setoid.refl f

open scoped LinearMap.FiniteRangeSetoid in
/-- Two maps on `E × W` which agree on `E` differ by a map of finite rank. -/
theorem equiv_of_eq_inl {f g : (E × W) →ₗ[ℝ] F} (h : ∀ x, f (x, 0) = g (x, 0)) : f ≈ g := by
  have h1 : IsNoetherian ℝ ((E × W) ⧸ LinearMap.ker (LinearMap.snd ℝ E W)) := isNoetherian_of_linearEquiv (LinearMap.quotKerEquivRange (LinearMap.snd ℝ E W)).symm
  refine LinearMap.FiniteRangeSetoid.equiv_of_eqOn_of_isNoetherian (LinearMap.ker (LinearMap.snd ℝ E W)) fun v hv => ?_
  obtain ⟨x, w⟩ := v
  obtain rfl : w = 0 := hv
  exact h x

open scoped LinearMap.FiniteRangeSetoid in
/-- If `T ⊕ Q` is a Fredholm operator, then so is `T`. -/
theorem isFredholm_of_prodMap {T : E →L[ℝ] F} {Q : E' →L[ℝ] F'} (h : (T.prodMap Q).IsFredholm) : T.IsFredholm := by
  obtain ⟨v, h1, h2⟩ := h.exists_isQuasiInverse
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := ContinuousLinearMap.fst ℝ E E' ∘L v ∘L ContinuousLinearMap.inl ℝ F F') (And.symm ⟨?_, ?_⟩)
  · exact equiv_mid h2 (LinearMap.fst ℝ F F') (LinearMap.inl ℝ F F')
  · refine Setoid.trans (equiv_of_eq (LinearMap.ext fun x => ?_)) (equiv_mid h1 (LinearMap.fst ℝ E E') (LinearMap.inl ℝ E E'))
    change (v (T x, 0)).1 = (v (T x, Q 0)).1
    rw [map_zero]

open scoped LinearMap.FiniteRangeSetoid in
/-- With finitely many further columns a Fredholm operator stays a Fredholm operator. -/
theorem isFredholm_coprod {T : E →L[ℝ] F} (h : T.IsFredholm) (C : W →L[ℝ] F) : (T.coprod C).IsFredholm := by
  obtain ⟨v, h1, h2⟩ := h.exists_isQuasiInverse
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := ContinuousLinearMap.inl ℝ E W ∘L v) (And.symm ⟨?_, ?_⟩)
  · refine Setoid.trans (equiv_of_eq (LinearMap.ext fun y => ?_)) h2
    change T (v y) + C 0 = T (v y)
    rw [map_zero, add_zero]
  · refine Setoid.trans (equiv_of_eq_inl fun x => ?_) (Setoid.trans (equiv_mid h1 (LinearMap.inl ℝ E W) (LinearMap.fst ℝ E W)) (equiv_of_eq_inl fun x => rfl))
    change (v (T x + C 0), (0 : W)) = (v (T x), 0)
    rw [map_zero, add_zero]

open scoped LinearMap.FiniteRangeSetoid in
/-- Conversely, finitely many columns can be omitted. -/
theorem isFredholm_of_coprod {T : E →L[ℝ] F} {C : W →L[ℝ] F} (h : (T.coprod C).IsFredholm) : T.IsFredholm := by
  obtain ⟨v, h1, h2⟩ := h.exists_isQuasiInverse
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := ContinuousLinearMap.fst ℝ E W ∘L v) (And.symm ⟨?_, ?_⟩)
  · refine Setoid.trans ?_ h2
    refine LinearMap.FiniteRangeSetoid.equiv_comp_right (u := (v : F →ₗ[ℝ] E × W)) (v := (T : E →ₗ[ℝ] F) ∘ₗ LinearMap.fst ℝ E W) (v' := (T.coprod C : (E × W) →ₗ[ℝ] F)) (equiv_of_eq_inl fun x => ?_)
    change T x = T x + C 0
    rw [map_zero, add_zero]
  · refine Setoid.trans (equiv_of_eq (LinearMap.ext fun x => ?_)) (equiv_mid h1 (LinearMap.fst ℝ E W) (LinearMap.inl ℝ E W))
    change (v (T x)).1 = (v (T x + C 0)).1
    rw [map_zero, add_zero]

end Alg

/-! ## 2. The operators -/

section Ops

variable [FiniteDimensional ℝ (kerLoops J S)] {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) {μ : (ℝ → ℝ) → ℝ} {Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ} (c : NeckCoef Z₁ Z₂ (matS b S))
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] {T : FredholmOp (P n (k + 1) hδ × (kerLoops J S × U)) (P n k hδ)} {C' : U →L[ℝ] P n k hδ}

/-- **The operator on the glued cylinder is a Fredholm operator.** -/
theorem isFredholm_gluedL (hS : IsSymm S) {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (hT : IsNeckOp J c (colC hs c C') T) (hC' : ∀ u, eta₂ n k hδ (C' u) = C' u) {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R) : (gluedL J c C' h R).IsFredholm := by
  let Θ := totE hs h hl U hR4
  let Γ := (B n k hδ R).trans (mulM n k hδ h)
  have e : (gluedL J c C' h R).prodMap (dAnti b J k hδ hS hs isCutoff_stdCutoff) = (Γ : _ →L[ℝ] _) ∘L (neckOp (b := b) T hs h lam R).1 ∘L (Θ.symm : _ →L[ℝ] _) := ContinuousLinearMap.ext fun x => by
    obtain ⟨v, rfl⟩ := Θ.surjective x
    change _ = Γ ((neckOp (b := b) T hs h lam R).1 (Θ.symm (Θ v)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact tot_intertwines hs h c hS hT hC' lam hR v
  exact isFredholm_of_prodMap (Q := dAnti b J k hδ hS hs isCutoff_stdCutoff) (by rw [e]; exact (conjOp Θ Γ (neckOp (b := b) T hs h lam R)).2)

/-- `D_S` on the maps with weight `δ` at both ends is a Fredholm operator. -/
theorem isFredholm_matS (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S) : (dOp (n := n) k hδ (matJ b J) (matS b S) (isCoef_matS hs)).IsFredholm := by
  refine isFredholm_of_coprod (W := kerLoops J S) (C := dAnti b J k hδ hS hs isCutoff_stdCutoff ∘L ContinuousLinearMap.inr ℝ _ _) ?_
  have e : (dOp (n := n) k hδ (matJ b J) (matS b S) (isCoef_matS hs)).coprod (dAnti b J k hδ hS hs isCutoff_stdCutoff ∘L ContinuousLinearMap.inr ℝ _ _) = dAnti b J k hδ hS hs isCutoff_stdCutoff := ContinuousLinearMap.ext fun v => by
    have e1 : dAnti b J k hδ hS hs isCutoff_stdCutoff v = dAnti b J k hδ hS hs isCutoff_stdCutoff (v.1, 0) + dAnti b J k hδ hS hs isCutoff_stdCutoff (0, v.2) := by rw [← map_add]; exact congrArg _ (Prod.ext (add_zero _).symm (zero_add _).symm)
    have e2 : dAnti b J k hδ hS hs isCutoff_stdCutoff (v.1, 0) = dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) v.1 + cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) (-(0 : kerLoops J S) - 0) := rfl
    rw [neg_zero, sub_zero, map_zero, add_zero] at e2
    rw [e1, e2]; rfl
  rw [e]
  exact (antiOp b k hδ hs hδ0 h0 hS).2

end Ops

/-! ## 3. Two trivial cylinders -/

theorem neckCoef_triv (hs : IsLoopSmooth S) : NeckCoef (matS b S) (matS b S) (matS b S) := ⟨isCoef_matS hs, isCoef_matS hs, isCoef_matS hs, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem test_far : IsTest1 fun s => deriv β₀ (s - (-10)) := isTest1_of (L := 11) ((contDiff_infty_iff_deriv.1 isCutoff_stdCutoff.smooth).2.comp (contDiff_id.sub contDiff_const)) fun s h => deriv_zero' (by
  rcases lt_abs.1 h with h | h
  · exact lt_abs.2 (Or.inl (by linarith))
  · exact lt_abs.2 (Or.inr (by linarith)))

/-- `u ↦ (D_S(β(s + 10) u), 0)`: the constants at the other end of the first cylinder. -/
def farC (b : OrthonormalBasis (Fin n) ℝ V) (J : ComplexStr V) (k : ℕ) (hδ : 0 ≤ δ) (hs : IsLoopSmooth S) [FiniteDimensional ℝ (kerLoops J S)] : kerLoops J S →L[ℝ] P n k hδ := (cutC b J k hδ hs test_far).prod 0

theorem farC_eta [FiniteDimensional ℝ (kerLoops J S)] (u : kerLoops J S) : eta₂ n k hδ (farC b J k hδ hs u) = farC b J k hδ hs u :=
  Prod.ext (cutN_cutL hs test_far test_far (mult_cutM isCutoff_stdCutoff (-2)) (fun s => by
    rcases le_or_gt s 1 with h | h
    · rw [isCutoff_stdCutoff.one_of_le (-2 + s) (by linarith), one_mul]
    · rw [deriv_zero' (s := s - (-10)) (lt_abs.2 (Or.inl (by linarith))), mul_zero]) u) (map_zero (cutN n k hδ _ (mult_cutP isCutoff_stdCutoff (-2))))

section Ex

variable [FiniteDimensional ℝ (kerLoops J S)] (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S)

/-- The operator on two trivial cylinders, with a common constant at the neck and a constant at the other end of the first cylinder. -/
def trivOp (b : OrthonormalBasis (Fin n) ℝ V) (k : ℕ) (hδ : 0 ≤ δ) (hs : IsLoopSmooth S) (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S) : FredholmOp (P n (k + 1) hδ × (kerLoops J S × kerLoops J S)) (P n k hδ) :=
  ⟨_, isFredholm_coprod (isFredholm_prodMap _ _ (isFredholm_matS (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) (isFredholm_matS (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) (colC hs (neckCoef_triv (b := b) hs) (farC b J k hδ hs))⟩

theorem isNeckOp_trivOp : IsNeckOp J (neckCoef_triv (b := b) hs) (colC hs (neckCoef_triv (b := b) hs) (farC b J k hδ hs)) (trivOp b k hδ hs hδ0 h0 hS) := fun _ => rfl

/-- **All hypotheses of `const_neck_transport` can be met**, for every smooth symmetric loop `S`: with a weight `δ > 0`, two trivial cylinders, a common constant at the neck and a constant at the other end. The glued operator is a Fredholm operator for every large `R`. -/
theorem const_example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (𝒮 : Stab (P n (k + 1) hδ × (kerLoops J S × kerLoops J S)) (P n k hδ) X Y) (h𝒮 : 𝒮.Good (trivOp b k hδ hs hδ0 h0 hS)) :
    ∀ᶠ R in atTop, ∃ (hR4 : 4 ≤ R) (hR : 6 ≤ R) (h' : 𝒮.Good (neckOp (b := b) (trivOp b k hδ hs hδ0 h0 hS) hs (neckMatrix_cut isCutoff_stdCutoff) (avgL b (k + 1) hδ hs) R)) (F₃ : (gluedL J (neckCoef_triv (b := b) hs) (farC b J k hδ hs) (neckMatrix_cut isCutoff_stdCutoff) R).IsFredholm), ∀ r : Or (trivOp b k hδ hs hδ0 h0 hS),
      conjOr (T' := prodOp ⟨_, F₃⟩ (antiOp b k hδ hs hδ0 h0 hS)) (totE hs (neckMatrix_cut isCutoff_stdCutoff) (isAverage_avgL hs) (kerLoops J S) hR4) ((B n k hδ R).trans (mulM n k hδ (neckMatrix_cut isCutoff_stdCutoff)))
          (tot_intertwines hs (neckMatrix_cut isCutoff_stdCutoff) (neckCoef_triv (b := b) hs) hS (isNeckOp_trivOp hs hδ0 h0 hS) (farC_eta hs) (avgL b (k + 1) hδ hs) hR) (Stab.move h𝒮 h' r) =
        sumRay (constGlueOr hs (neckMatrix_cut isCutoff_stdCutoff) (neckCoef_triv (b := b) hs) hδ0 h0 hS (isAverage_avgL hs) (isNeckOp_trivOp hs hδ0 h0 hS) (farC_eta hs) hR4 hR F₃ r) (unitOr (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) := by
  filter_upwards [const_neck_transport hs (neckMatrix_cut isCutoff_stdCutoff) (neckCoef_triv (b := b) hs) hδ0 h0 hS (isAverage_avgL hs) (isNeckOp_trivOp hs hδ0 h0 hS) (farC_eta hs) 𝒮 h𝒮] with R ⟨hR4, hR, h', e⟩
  have F₃ := isFredholm_gluedL (k := k) (hδ := hδ) hs (neckMatrix_cut isCutoff_stdCutoff) (neckCoef_triv (b := b) hs) hS (isAverage_avgL hs) (isNeckOp_trivOp hs hδ0 h0 hS) (farC_eta hs) hR4 hR
  exact ⟨hR4, hR, h', F₃, e F₃⟩

end Ex

/-- The weight, the finite dimension of `ker A` and the stabilization in `const_example` exist for every smooth symmetric loop. -/
theorem exists_const_example (hS : IsSymm S) (b : OrthonormalBasis (Fin n) ℝ V) (k : ℕ) : ∃ (δ : ℝ) (hδ : 0 ≤ δ) (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (_ : FiniteDimensional ℝ (kerLoops J S)) (N : ℕ)
    (𝒮 : Stab (P n (k + 1) hδ × (kerLoops J S × kerLoops J S)) (P n k hδ) (Fin N → ℝ) (Ker (trivOp b k hδ hs hδ0 h0 hS))), 𝒮.Good (trivOp b k hδ hs hδ0 h0 hS) := by
  obtain ⟨δ, hδ0, h0⟩ := SFT.Fredholm.exists_admissible J hS
  have hf : FiniteDimensional ℝ (kerLoops J S) := finiteDimensional_kerLoops hS
  obtain ⟨N, 𝒮, h𝒮⟩ := Stab.exists_good (trivOp b k hδ0.le hs hδ0 h0 hS)
  exact ⟨δ, hδ0.le, hδ0, h0, hf, N, 𝒮, h𝒮⟩

end SFT.Orientation

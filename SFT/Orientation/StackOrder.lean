import SFT.Orientation.MatchNeck
import SFT.Orientation.SignExamples

/-!
# The upper floor first

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definition 3.1 and §15.

At an interface the lower floor `v` has a positive puncture and the upper floor `u` a negative one. So the operator of the lower floor has its neck at `s → +∞`, it is `T₁` in `sepGlueOr` and in `glueOr`, and the operator of the upper floor is `T₂`. In the orientation of a boundary face the upper floor comes first.
The statements of this file are for the order `o(D_u) ⊕ o(D_v)`.

* `stackDiffE`: `((x_u, b_u), (x_v, b_v)) ↦ (b_u - b_v, ((x_v, x_u), b_v + t (b_u - b_v)))`.
* `stackMatchOr κ o_u o_v`, **`stackMatchOr_spec`**: `κ_{b_u - b_v} ⊕ stackMatchOr κ o_u o_v = o_u ⊕ o_v`.
* **`stackGlueOr κ o_u o_v`**: the glued orientation; `stackGlueOr_eq`: it is `(-1)^{ind D_u ind D_v + dim K} sepGlueOr κ o_v o_u`; **`stackGlueOr_spec`**: its characterization by `o_u ⊕ o_v`; **`stack_neck_transport`**: it is the transport through a long neck.
* `stackOr`: the same for the gluing without constants, `stackOr o_u o_v = (-1)^{ind D_u ind D_v} glueOr o_v o_u`.
* `stackOr_two_lines`, `stackMatchOr_two_lines`: two operators onto with the kernels `ℝ f` (lower floor) and `ℝ g` (upper floor): the result is `g ∧ f`, and `glueOr` gives `f ∧ g`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. The matching of the constants -/

section Match

variable {X₁ X₂ Y₁ Y₂ K : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

variable (X₁ X₂ K) in
/-- `((x_u, b_u), (x_v, b_v)) ↦ (b_u - b_v, ((x_v, x_u), b_v + t (b_u - b_v)))`. -/
def stackDiffE (t : ℝ) : ((X₂ × K) × (X₁ × K)) ≃L[ℝ] (K × ((X₁ × X₂) × K)) :=
  ((ContinuousLinearEquiv.prodComm ℝ (X₂ × K) (X₁ × K)).trans (diffE X₁ X₂ K (1 - t))).trans ((ContinuousLinearEquiv.neg ℝ (M := K)).prodCongr (ContinuousLinearEquiv.refl ℝ ((X₁ × X₂) × K)))

theorem stackDiffE_apply (t : ℝ) (v : (X₂ × K) × (X₁ × K)) : stackDiffE X₁ X₂ K t v = (v.1.2 - v.2.2, ((v.2.1, v.1.1), v.2.2 + t • (v.1.2 - v.2.2))) := by
  refine Prod.ext (neg_sub v.2.2 v.1.2) (Prod.ext rfl ?_)
  change v.1.2 + (1 - t) • (v.2.2 - v.1.2) = v.2.2 + t • (v.1.2 - v.2.2); module

variable (Y₁ Y₂) in
/-- `(y_u, y_v) ↦ (0, (y_v, y_u))`. -/
def stackValE : (Y₂ × Y₁) ≃L[ℝ] (PUnit.{1} × (Y₁ × Y₂)) :=
  ((ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁).trans (punitE (Y₁ × Y₂))).trans ((ContinuousLinearEquiv.neg ℝ (M := PUnit.{1})).prodCongr (ContinuousLinearEquiv.refl ℝ (Y₁ × Y₂)))

theorem stackValE_apply (y : Y₂ × Y₁) : stackValE Y₁ Y₂ y = (0, (y.2, y.1)) := rfl

theorem swap_sum (T₁ : FredholmOp (X₁ × K) Y₁) (T₂ : FredholmOp (X₂ × K) Y₂) (v : (X₂ × K) × (X₁ × K)) : (prodOp T₁ T₂).1 (ContinuousLinearEquiv.prodComm ℝ (X₂ × K) (X₁ × K) v) = ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁ ((prodOp T₂ T₁).1 v) := rfl

theorem neg_const (T : FredholmOp ((X₁ × X₂) × K) (Y₁ × Y₂)) (v : K × ((X₁ × X₂) × K)) : (prodOp (zK K) T).1 ((ContinuousLinearEquiv.neg ℝ (M := K)).prodCongr (ContinuousLinearEquiv.refl ℝ ((X₁ × X₂) × K)) v) =
    (ContinuousLinearEquiv.neg ℝ (M := PUnit.{1})).prodCongr (ContinuousLinearEquiv.refl ℝ (Y₁ × Y₂)) ((prodOp (zK K) T).1 v) := rfl

theorem near_stackDiff (T₁ : FredholmOp (X₁ × K) Y₁) (T₂ : FredholmOp (X₂ × K) Y₂) (t : ℝ) : Near (stackDiffE X₁ X₂ K t) (stackValE Y₁ Y₂) (prodOp T₂ T₁) (prodOp (zK K) (matchOp T₁ T₂)) :=
  ((near_of_eq (swap_sum T₁ T₂)).trans (near_diff T₁ T₂ (1 - t))).trans (near_of_eq (neg_const (matchOp T₁ T₂)))

variable {T₁ : FredholmOp (X₁ × K) Y₁} {T₂ : FredholmOp (X₂ × K) Y₂}

/-- **The orientation of the matched operator, the upper floor first.** `T₁` is the operator of the lower floor, `T₂` the one of the upper floor. -/
def stackMatchOr (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) : Or (matchOp T₁ T₂) := sgn (par T₂ * par T₁ + finrank ℝ K) (matchOr κ o_v o_u)

/-- **The characterization**: `κ_d ⊕ stackMatchOr κ o_u o_v = o_u ⊕ o_v`, `d = b_u - b_v` the first variable; the common constant can be any `b_v + t (b_u - b_v)`. -/
theorem stackMatchOr_spec (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) (t : ℝ) : sumRay κ (stackMatchOr κ o_u o_v) = glue (near_stackDiff T₁ T₂ t) (sumRay o_u o_v) := by
  have n0 := near_of_eq (swap_sum T₁ T₂)
  have n1 := near_diff T₁ T₂ (1 - t)
  have n2 := near_of_eq (neg_const (matchOp T₁ T₂))
  have e1 : glue (near_stackDiff T₁ T₂ t) (sumRay o_u o_v) = glue n2 (glue n1 (glue n0 (sumRay o_u o_v))) := by
    rw [glue_glue n0 n1 (n0.trans n1), glue_glue (n0.trans n1) n2 (near_stackDiff T₁ T₂ t)]; rfl
  rw [e1, glue_eq_conjOr n0 (swap_sum T₁ T₂), sumRay_swap, glue_sgn, glue_sgn, ← matchOr_spec_at κ o_v o_u (1 - t), glue_eq_conjOr n2 (neg_const (matchOp T₁ T₂)), conjOr_neg_left, par_zK, sgn_sgn, stackMatchOr, sumRay_sgn_right]

theorem stackMatchOr_eq_of {κ : Or (zK K)} {o_u : Or T₂} {o_v : Or T₁} {q : Or (matchOp T₁ T₂)} (t : ℝ) (e : sumRay κ q = glue (near_stackDiff T₁ T₂ t) (sumRay o_u o_v)) : stackMatchOr κ o_u o_v = q :=
  (exists_unique_sumRay_right κ (glue (near_stackDiff T₁ T₂ t) (sumRay o_u o_v))).unique (stackMatchOr_spec κ o_u o_v t) e

/-- The characterization after a further gluing map for the matched operator. -/
theorem sumRay_glue_stackMatchOr {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {A : ((X₁ × X₂) × K) ≃L[ℝ] G} {Γ : (Y₁ × Y₂) ≃L[ℝ] H} {T : FredholmOp G H} (h : Near A Γ (matchOp T₁ T₂) T)
    (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) (t : ℝ) : sumRay κ (glue h (stackMatchOr κ o_u o_v)) = glue ((near_stackDiff T₁ T₂ t).trans ((near_id (zK K)).sum h)) (sumRay o_u o_v) := by
  rw [← glue_glue (near_stackDiff T₁ T₂ t) ((near_id (zK K)).sum h), ← stackMatchOr_spec, glue_sum (near_id (zK K)) h, glue_refl]

theorem stackMatchOr_sgn_upper (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) (m : ℕ) : stackMatchOr κ (sgn m o_u) o_v = sgn m (stackMatchOr κ o_u o_v) := by rw [stackMatchOr, matchOr_sgn_right, sgn_sgn, add_comm, ← sgn_sgn]; rfl
theorem stackMatchOr_sgn_lower (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) (m : ℕ) : stackMatchOr κ o_u (sgn m o_v) = sgn m (stackMatchOr κ o_u o_v) := by rw [stackMatchOr, matchOr_sgn_left, sgn_sgn, add_comm, ← sgn_sgn]; rfl
theorem stackMatchOr_sgn_const (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁) (m : ℕ) : stackMatchOr (sgn m κ) o_u o_v = sgn m (stackMatchOr κ o_u o_v) := by rw [stackMatchOr, matchOr_sgn_const, sgn_sgn, add_comm, ← sgn_sgn]; rfl

end Match

/-! ## 2. The gluing -/

section Glue

universe v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}
variable {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hs : IsLoopSmooth S) [FiniteDimensional ℝ (kerLoops J S)]
variable {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) {μ : (ℝ → ℝ) → ℝ} {Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ} (c : NeckCoef Z₁ Z₂ (matS b S))
variable {U₁ U₂ : Type*} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [CompleteSpace U₂]
variable {T₁ : FredholmOp (((Fin n → H (k + 1) hδ) × U₁) × kerLoops J S) (Fin n → H k hδ)} {T₂ : FredholmOp (((Fin n → H (k + 1) hδ) × U₂) × kerLoops J S) (Fin n → H k hδ)}
variable {C₁ : U₁ →L[ℝ] (Fin n → H k hδ)} {C₂ : U₂ →L[ℝ] (Fin n → H k hδ)}

/-- The orientation of the operator with a common constant, the upper floor first. -/
def neckStackOr (κ : Or (zK (kerLoops J S))) (o_u : Or T₂) (o_v : Or T₁) : Or (neckMatchOp T₁ T₂) := conjOr _ _ (conjOp_spec _ _ _) (stackMatchOr κ o_u o_v)

theorem neckStackOr_eq (κ : Or (zK (kerLoops J S))) (o_u : Or T₂) (o_v : Or T₁) : neckStackOr κ o_u o_v = sgn (par T₂ * par T₁ + finrank ℝ (kerLoops J S)) (neckMatchOr κ o_v o_u) := conjOr_sgn _ _ _ _ _

variable (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S)
variable {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (h₁ : IsEndOp₁ hs c C₁ T₁) (h₂ : IsEndOp₂ hs c C₂ T₂) (hC : ∀ u, eta₂ n k hδ (C₁.prodMap C₂ u) = C₁.prodMap C₂ u)

/-- **The glued orientation, the upper floor first.** `T₁` is the operator of the lower floor `v`, with the neck at `s → +∞`, and `T₂` the one of the upper floor `u`, with the neck at `s → -∞`. -/
def stackGlueOr {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R) (F₃ : (gluedL J c (C₁.prodMap C₂) h R).IsFredholm) (κ : Or (zK (kerLoops J S))) (o_u : Or T₂) (o_v : Or T₁) : Or (⟨_, F₃⟩ : FredholmOp _ _) :=
  constGlueOr hs h c hδ0 h0 hS hl (isNeckOp_match hs c h₁ h₂) hC hR4 hR F₃ (neckStackOr κ o_u o_v)

variable {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R) (F₃ : (gluedL J c (C₁.prodMap C₂) h R).IsFredholm) (κ : Or (zK (kerLoops J S))) (o_u : Or T₂) (o_v : Or T₁)

/-- **The two orders**: `stackGlueOr κ o_u o_v = (-1)^{ind D_u ind D_v + dim K} sepGlueOr κ o_v o_u`. -/
theorem stackGlueOr_eq : stackGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o_u o_v = sgn (par T₂ * par T₁ + finrank ℝ (kerLoops J S)) (sepGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o_v o_u) := by
  rw [stackGlueOr, neckStackOr_eq, constGlueOr_sgn]; rfl

/-- If `ker A` has even dimension, then only the exchange of the two operators gives a sign. -/
theorem stackGlueOr_eq_of_even (hK : Even (finrank ℝ (kerLoops J S))) : stackGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o_u o_v = sgn (par T₂ * par T₁) (sepGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o_v o_u) := by
  rw [stackGlueOr_eq, ← sgn_sgn, sgn_of_even hK]

theorem stackGlueOr_sgn_upper (m : ℕ) : stackGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ (sgn m o_u) o_v = sgn m (stackGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o_u o_v) := by
  rw [stackGlueOr_eq, stackGlueOr_eq, sepGlueOr_sgn_right, sgn_sgn, sgn_sgn, add_comm _ m]
theorem stackGlueOr_sgn_lower (m : ℕ) : stackGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o_u (sgn m o_v) = sgn m (stackGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o_u o_v) := by
  rw [stackGlueOr_eq, stackGlueOr_eq, sepGlueOr_sgn_left, sgn_sgn, sgn_sgn, add_comm _ m]
theorem stackGlueOr_sgn_const (m : ℕ) : stackGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ (sgn m κ) o_u o_v = sgn m (stackGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o_u o_v) := by
  rw [stackGlueOr_eq, stackGlueOr_eq, sepGlueOr_sgn_const, sgn_sgn, sgn_sgn, add_comm _ m]

include h₁ h₂ hC hR in
/-- The matched operator is carried over to the glued operator, together with `D_{anti}`, up to compact operators. -/
theorem near_stackGlue : Near ((sortE (Fin n → H (k + 1) hδ) U₁ (Fin n → H (k + 1) hδ) U₂ (kerLoops J S)).trans (totE hs h hl (U₁ × U₂) hR4)) ((ContinuousLinearEquiv.refl ℝ (P n k hδ)).trans ((B n k hδ R).trans (mulM n k hδ h))) (matchOp T₁ T₂) (prodOp ⟨_, F₃⟩ (antiOp b k hδ hs hδ0 h0 hS)) :=
  (near_of_eq (conjOp_spec (sortE (Fin n → H (k + 1) hδ) U₁ (Fin n → H (k + 1) hδ) U₂ (kerLoops J S)) (ContinuousLinearEquiv.refl ℝ (P n k hδ)) (matchOp T₁ T₂))).trans (near_tot hs h c hδ0 h0 hS hl (isNeckOp_match hs c h₁ h₂) hC hR4 hR F₃)

/-- **The characterization by `o_u ⊕ o_v`**: first the difference `b_u - b_v` with the orientation `κ`, then the glued operator, then the isomorphism `D_{anti}` with `1 ⊗ 1*`. -/
theorem stackGlueOr_spec (t : ℝ) :
    sumRay κ (sumRay (stackGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o_u o_v) (unitOr (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS))) =
      glue ((near_stackDiff T₁ T₂ t).trans ((near_id (zK (kerLoops J S))).sum (near_stackGlue hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃))) (sumRay o_u o_v) := by
  have hN := near_stackGlue hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃
  refine (congrArg (sumRay κ) ((sumRay_constGlueOr hs h c hδ0 h0 hS hl (isNeckOp_match hs c h₁ h₂) hC hR4 hR F₃ _).trans ?_)).trans (sumRay_glue_stackMatchOr hN κ o_u o_v t)
  have n1 := near_of_eq (conjOp_spec (sortE (Fin n → H (k + 1) hδ) U₁ (Fin n → H (k + 1) hδ) U₂ (kerLoops J S)) (ContinuousLinearEquiv.refl ℝ (P n k hδ)) (matchOp T₁ T₂))
  exact (congrArg _ (glue_eq_conjOr n1 _ (stackMatchOr κ o_u o_v)).symm).trans (glue_glue n1 _ hN _)

/-- **The transport of orientations through a long neck, the upper floor first.** -/
theorem stack_neck_transport {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (𝒮 : Stab (P n (k + 1) hδ × (kerLoops J S × (U₁ × U₂))) (P n k hδ) X Y) (h𝒮 : 𝒮.Good (neckMatchOp T₁ T₂)) :
    ∀ᶠ R in atTop, ∃ (hR4 : 4 ≤ R) (hR : 6 ≤ R) (h' : 𝒮.Good (neckOp (b := b) (neckMatchOp T₁ T₂) hs h lam R)) (F₃ : (gluedL J c (C₁.prodMap C₂) h R).IsFredholm), ∀ (κ : Or (zK (kerLoops J S))) (o_u : Or T₂) (o_v : Or T₁),
      conjOr (T' := prodOp ⟨_, F₃⟩ (antiOp b k hδ hs hδ0 h0 hS)) (totE hs h hl (U₁ × U₂) hR4) ((B n k hδ R).trans (mulM n k hδ h)) (tot_intertwines hs h c hS (isNeckOp_match hs c h₁ h₂) hC lam hR) (Stab.move h𝒮 h' (neckStackOr κ o_u o_v)) =
        sumRay (stackGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o_u o_v) (unitOr (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) := by
  filter_upwards [const_neck_transport hs h c hδ0 h0 hS hl (isNeckOp_match hs c h₁ h₂) hC 𝒮 h𝒮] with R ⟨hR4, hR, h', e⟩
  have F₃ := isFredholm_gluedL (k := k) (hδ := hδ) hs h c hS hl (isNeckOp_match hs c h₁ h₂) hC hR4 hR
  exact ⟨hR4, hR, h', F₃, fun κ o_u o_v => e F₃ _⟩

end Glue

/-! ## 3. The gluing without constants -/

section NoConst

variable {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]
variable {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀}

/-- **The glued orientation without constants, the upper operator first**: `stackOr o_u o_v = (-1)^{ind D_u ind D_v} glueOr o_v o_u`. -/
def stackOr (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) (o_u : Or T₂) (o_v : Or T₁) : Or T₃ := sgn (par T₂ * par T₁) (glueOr h h₀ o_v o_u)

theorem swap_sum₀ (T₁ : FredholmOp X₁ Y₁) (T₂ : FredholmOp X₂ Y₂) (v : X₂ × X₁) : (prodOp T₁ T₂).1 (ContinuousLinearEquiv.prodComm ℝ X₂ X₁ v) = ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁ ((prodOp T₂ T₁).1 v) := rfl

/-- **The characterization by `o_u ⊕ o_v`**; the sign `(-1)^{ind T₂}` is the one in `spliceOr`, from the rotation of the cut-off maps. -/
theorem stackOr_spec (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) (o_u : Or T₂) (o_v : Or T₁) :
    sumRay (stackOr h h₀ o_u o_v) (unitOr h₀) = sgn (par T₂) (glue ((near_of_eq (swap_sum₀ T₁ T₂)).trans h.near) (sumRay o_u o_v)) := by
  rw [← glue_glue (near_of_eq (swap_sum₀ T₁ T₂)) h.near, glue_eq_conjOr _ (swap_sum₀ T₁ T₂), sumRay_swap, glue_sgn, stackOr, sumRay_sgn_left, sumRay_glueOr, spliceOr, sgn_sgn, sgn_sgn, add_comm]

end NoConst

/-! ## 4. Two operators with one-dimensional kernels -/

/-- The vectors `e₂`, `e₁`. -/
def planeVec' : Fin 2 → Ker zeroOp₂ := planeVec ∘ Equiv.swap 0 1

theorem linearIndependent_planeVec' : LinearIndependent ℝ planeVec' := linearIndependent_planeVec.comp _ (Equiv.injective _)

/-- The orientation `e₂ ∧ e₁` of `ℝ² → 0`. -/
def planeOr' : Or zeroOp₂ := rayOfNeZero ℝ _ (vec_ne_zero_of linearIndependent_planeVec' finrank_ker_zeroOp₂.symm (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker zeroOp₂))) finrank_coker_zeroOp₂.symm)

/-- `a₂ ∧ a₁ = - a₁ ∧ a₂` for the orientations of an operator which is onto, with a two-dimensional kernel. -/
theorem ray_swap_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : FredholmOp E F} {a a' : Fin 2 → Ker T} (e : a' = a ∘ Equiv.swap 0 1) (h2 : 2 = finrank ℝ (Ker T)) (h0 : 0 = finrank ℝ (Coker T))
    (n : vec T a h2 (Fin.elim0 : Fin 0 → Coker T) h0 ≠ 0) (n' : vec T a' h2 (Fin.elim0 : Fin 0 → Coker T) h0 ≠ 0) : rayOfNeZero ℝ _ n' = (sgn 1 (rayOfNeZero ℝ _ n : Or T) : Or T) := by
  have e1 : a' = Fin.append (fun _ : Fin 1 => a 1) (fun _ : Fin 1 => a 0) := e.trans (funext fun i => by fin_cases i <;> rfl)
  have e2 : Fin.append (fun _ : Fin 1 => a 0) (fun _ : Fin 1 => a 1) = a := funext fun i => by fin_cases i <;> rfl
  have e3 : (Fin.elim0 : Fin 0 → Coker T) = Fin.append (Fin.elim0 : Fin 0 → Coker T) (Fin.elim0 : Fin 0 → Coker T) := funext fun i => i.elim0
  have e4 := vec_swap (T := T) (fun _ : Fin 1 => a 1) (fun _ : Fin 1 => a 0) (Fin.elim0 : Fin 0 → Coker T) (Fin.elim0 : Fin 0 → Coker T) h2 h2 h0 h0
  rw [show 1 * 1 + 0 * 0 = 1 from rfl] at e4
  have e5 : vec T a' h2 (Fin.elim0 : Fin 0 → Coker T) h0 = (-1 : ℝ) ^ 1 • vec T a h2 (Fin.elim0 : Fin 0 → Coker T) h0 := by
    refine (vec_congr e1 e3 h2 h2 h0 h0).trans (e4.trans ?_)
    exact congrArg (fun x : DetFiber T => (-1 : ℝ) ^ 1 • x) (vec_congr e2 e3.symm h2 h2 h0 h0)
  exact (ray_congr e5 n' (smul_ne_zero (negOne_pow_ne 1) n)).trans (ray_sign_smul 1 n _)

/-- `e₂ ∧ e₁ = - e₁ ∧ e₂`. -/
theorem planeOr'_eq : planeOr' = sgn 1 planeOr := by
  have e : planeVec' = planeVec ∘ Equiv.swap 0 1 := rfl
  have z : LinearIndependent ℝ (Fin.elim0 : Fin 0 → Coker zeroOp₂) := linearIndependent_empty_type
  have n1 := vec_ne_zero_of linearIndependent_planeVec finrank_ker_zeroOp₂.symm z finrank_coker_zeroOp₂.symm
  have n2 := vec_ne_zero_of linearIndependent_planeVec' finrank_ker_zeroOp₂.symm z finrank_coker_zeroOp₂.symm
  have key := ray_swap_two e finrank_ker_zeroOp₂.symm finrank_coker_zeroOp₂.symm n1 n2
  exact key

/-- **The upper operator first gives `e₂ ∧ e₁`**, if `e₁` comes from the lower operator and `e₂` from the upper one; `glueOr` gives `e₁ ∧ e₂` (`glueOr_two_lines`). -/
theorem stackOr_two_lines : stackOr spliceCpt_lines isIso_ptOp lineOr lineOr = planeOr' := by
  have p : par zeroOp * par zeroOp = 1 := by rw [par, finrank_ker_zeroOp, finrank_coker_zeroOp]
  rw [stackOr, glueOr_two_lines, p, planeOr'_eq]

/-- With `d = dim K` constants: `(g ∧ κ_{b_u}) ⊕ (f ∧ κ_{b_v}) = κ_{b_u - b_v} ⊕ (-1)^{1 + d} (f ∧ g) ∧ κ`; the operators are `ℝ × K → 0`. For even `d` this is `(g ∧ f) ∧ κ`. -/
theorem stackMatchOr_two_lines {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (κ : Or (zK K)) (f g : Or (zK ℝ)) (e : IsExt (zK ℝ) (zK (ℝ × K))) :
    stackMatchOr κ (extOr e g κ) (extOr e f κ) = sgn (1 + finrank ℝ K) (extOr (isExt_match e e) (sumRay f g) κ) := by
  have p : finrank ℝ (ℝ × K) = 1 + finrank ℝ K := by rw [finrank_prod, finrank_self]
  rw [stackMatchOr, matchOr_ext, par_zK, par_zK, p, finrank_self, sgn_sgn]
  have q : (1 + finrank ℝ K) * (1 + finrank ℝ K) + finrank ℝ K + 1 * finrank ℝ K = (1 + finrank ℝ K) + (finrank ℝ K * (finrank ℝ K + 1) + (finrank ℝ K + finrank ℝ K)) := by ring
  rw [q, ← sgn_sgn, sgn_of_even ((Nat.even_mul_succ_self _).add (Even.add_self _))]

end SFT.Orientation

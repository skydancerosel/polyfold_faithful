import SFT.Orientation.GlueLaws
import Polyfold.Chapter6.DetNonOrientable

/-!
# Examples for the gluing of orientations

* `neckOne θ`, `neckTwo φ`: rotations at two different ends, for a space `V` at each end; `neck_assoc`: they commute as in `SpliceAssoc`; `neck_cpt₁`, `neck_cpt₂`: the identity operators satisfy `SpliceCpt`. So the hypotheses of
  `glueOr_flip` and `glueOr_assoc` can be met.
* **`not_isOrn_plain`**: the sign of `detSum` is needed. For `T_q : ℝ → ℝ`, `x ↦ q x`, and `S : ℝ → 0` the rays of `x ⊕ y`, with the map of Definition 6.4.16 of Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, are not
  an orientation along `q ↦ T_q ⊕ S` in the topology of the determinant bundle: at `q = 0` the cokernel of `T_q` has the dimension one, and the sign changes there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. Two rotations -/

section Neck

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem cos_sin_smul (θ : ℝ) (x : V) : Real.cos θ • Real.cos θ • x + Real.sin θ • Real.sin θ • x = x :=
  (by module : _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • x).trans (by rw [Real.cos_sq_add_sin_sq, one_smul])

/-- The rotation at the first end: the pieces `V`, `V × V` and `V × V`, `V`. -/
def neckOne (θ : ℝ) : Splice V (V × V) (V × V) V where
  c₁₃ := (Real.cos θ • ContinuousLinearMap.id ℝ V).prod 0
  s₂₃ := (Real.sin θ • ContinuousLinearMap.id ℝ V).prodMap (ContinuousLinearMap.id ℝ V)
  s₁₀ := Real.sin θ • ContinuousLinearMap.id ℝ V
  c₂₀ := Real.cos θ • ContinuousLinearMap.fst ℝ V V
  c₃₁ := Real.cos θ • ContinuousLinearMap.fst ℝ V V
  s₀₁ := Real.sin θ • ContinuousLinearMap.id ℝ V
  s₃₂ := (Real.sin θ • ContinuousLinearMap.id ℝ V).prodMap (ContinuousLinearMap.id ℝ V)
  c₀₂ := (Real.cos θ • ContinuousLinearMap.id ℝ V).prod 0
  one₁ x := cos_sin_smul V θ x
  one₂ y := Prod.ext ((add_comm _ _).trans (cos_sin_smul V θ y.1)) (add_zero y.2)
  one₃ z := Prod.ext (cos_sin_smul V θ z.1) (zero_add z.2)
  one₀ w := (add_comm _ _).trans (cos_sin_smul V θ w)
  comm₂₁ y := smul_comm (Real.cos θ) (Real.sin θ) y.1
  comm₁₂ x := Prod.ext (smul_comm (Real.sin θ) (Real.cos θ) x) rfl
  comm₀₃ w := Prod.ext (smul_comm (Real.cos θ) (Real.sin θ) w) rfl
  comm₃₀ z := smul_comm (Real.sin θ) (Real.cos θ) z.1

/-- The rotation at the second end: the pieces `V × V`, `V` and `V × V`, `V`. -/
def neckTwo (φ : ℝ) : Splice (V × V) V (V × V) V where
  c₁₃ := (ContinuousLinearMap.id ℝ V).prodMap (Real.cos φ • ContinuousLinearMap.id ℝ V)
  s₂₃ := (0 : V →L[ℝ] V).prod (Real.sin φ • ContinuousLinearMap.id ℝ V)
  s₁₀ := Real.sin φ • ContinuousLinearMap.snd ℝ V V
  c₂₀ := Real.cos φ • ContinuousLinearMap.id ℝ V
  c₃₁ := (ContinuousLinearMap.id ℝ V).prodMap (Real.cos φ • ContinuousLinearMap.id ℝ V)
  s₀₁ := (0 : V →L[ℝ] V).prod (Real.sin φ • ContinuousLinearMap.id ℝ V)
  s₃₂ := Real.sin φ • ContinuousLinearMap.snd ℝ V V
  c₀₂ := Real.cos φ • ContinuousLinearMap.id ℝ V
  one₁ x := Prod.ext (add_zero x.1) (cos_sin_smul V φ x.2)
  one₂ y := (add_comm _ _).trans (cos_sin_smul V φ y)
  one₃ z := Prod.ext (add_zero z.1) (cos_sin_smul V φ z.2)
  one₀ w := (add_comm _ _).trans (cos_sin_smul V φ w)
  comm₂₁ y := Prod.ext rfl (smul_comm (Real.cos φ) (Real.sin φ) y)
  comm₁₂ x := smul_comm (Real.sin φ) (Real.cos φ) x.2
  comm₀₃ w := Prod.ext rfl (smul_comm (Real.cos φ) (Real.sin φ) w)
  comm₃₀ z := smul_comm (Real.sin φ) (Real.cos φ) z.2

/-- **The rotations at the two ends commute.** -/
theorem neck_assoc (θ φ : ℝ) : SpliceAssoc (neckOne V θ) (neckTwo V φ) (neckTwo V φ) (neckOne V θ) where
  c_c _ := Prod.ext rfl (smul_zero (Real.cos φ))
  c_s _ := rfl
  s_s _ := Prod.ext (smul_zero (Real.sin θ)).symm rfl
  first₁ _ := rfl
  first₂ _ := rfl
  first₃ _ := smul_zero (Real.cos θ)
  second₁ _ := smul_zero (Real.sin φ)
  second₂ _ := rfl
  second₃ _ := rfl

/-- The identity as a Fredholm operator. -/
def idOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : FredholmOp E E := ⟨ContinuousLinearMap.id ℝ E, isFredholm_of_surjective_of_finite_ker Function.surjective_id (by
  rw [show LinearMap.ker ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = ⊥ from LinearMap.ker_id]; infer_instance)⟩

theorem isIso_idOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : IsIso (idOp E) := Function.bijective_id

theorem isCompactOperator_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : E →L[ℝ] F} (h : ∀ x, K x = 0) : IsCompactOperator K := by
  rw [show K = 0 from ContinuousLinearMap.ext h]; exact isCompactOperator_zero

/-- The identity operators satisfy the hypotheses. -/
theorem spliceCpt_id {X₁ X₂ X₃ X₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] (R : Splice X₁ X₂ X₃ X₀) :
    SpliceCpt R R (idOp X₁) (idOp X₂) (idOp X₃) (idOp X₀) := by
  exact ⟨isCompactOperator_of_eq_zero fun x => sub_self (R.c₁₃ x), isCompactOperator_of_eq_zero fun x => sub_self (R.s₂₃ x), isCompactOperator_of_eq_zero fun x => sub_self (R.s₁₀ x), isCompactOperator_of_eq_zero fun x => sub_self (R.c₂₀ x)⟩

/-- **The hypotheses of the associativity can be met**, with rotations by arbitrary angles. -/
example [CompleteSpace V] (θ φ : ℝ) (r₁ : Or (idOp V)) (r₂ : Or (idOp (V × V))) (r₃ : Or (idOp V)) :
    glueOr (spliceCpt_id (neckTwo V φ)) (isIso_idOp V) (glueOr (spliceCpt_id (neckOne V θ)) (isIso_idOp V) r₁ r₂) r₃ = glueOr (spliceCpt_id (neckOne V θ)) (isIso_idOp V) r₁ (glueOr (spliceCpt_id (neckTwo V φ)) (isIso_idOp V) r₂ r₃) :=
  glueOr_assoc _ _ _ _ (neck_assoc V θ φ) (neck_assoc V θ φ) _ _ r₁ r₂ r₃

end Neck

/-! ## 2. The sign of the direct sum is needed -/

section Plain

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']

/-- The direct sum of two vectors without the sign. -/
def plainVec {T : FredholmOp E F} {S : FredholmOp E' F'} (x : DetFiber T) (y : DetFiber S) : DetFiber (prodOp T S) := directSumDet T.2 S.2 ((show fredholmDet T.1 from x) ⊗ₜ (show fredholmDet S.1 from y))

theorem plainVec_ne_zero {T : FredholmOp E F} {S : FredholmOp E' F'} {x : DetFiber T} {y : DetFiber S} (hx : x ≠ 0) (hy : y ≠ 0) : plainVec x y ≠ 0 :=
  fun h => tmul_ne_zero_of_ne_zero hx hy ((directSumDet_bijective T.2 S.2).1 (h.trans (map_zero _).symm))

/-- The rays of the direct sum without the sign. -/
def plainRay {T : FredholmOp E F} {S : FredholmOp E' F'} (r : Or T) (r' : Or S) : Or (prodOp T S) :=
  rayOfNeZero ℝ (plainVec r.someVector r'.someVector) (plainVec_ne_zero r.someVector_ne_zero r'.someVector_ne_zero)

theorem sumRay_eq_plainRay {T : FredholmOp E F} {S : FredholmOp E' F'} (r : Or T) (r' : Or S) : sumRay r r' = sgn (sumExp T.1 S.1) (plainRay r r') :=
  ray_sign_smul (T := prodOp T S) (sumExp T.1 S.1) (plainVec_ne_zero r.someVector_ne_zero r'.someVector_ne_zero) (vecSum_ne_zero r.someVector_ne_zero r'.someVector_ne_zero)

/-- The operator `x ↦ q x` on `ℝ`. -/
def mulOp (q : ℝ) : FredholmOp ℝ ℝ := ⟨q • ContinuousLinearMap.id ℝ ℝ, isFredholm_of_finiteDimensional _⟩

/-- The operator `ℝ → 0`. -/
def zeroOp : FredholmOp ℝ PUnit.{1} := ⟨0, isFredholm_of_finiteDimensional _⟩

theorem continuous_mulOp : Continuous mulOp := Continuous.subtype_mk (continuous_id.smul continuous_const) _

theorem finrank_ker_zeroOp : finrank ℝ (Ker zeroOp) = 1 := by
  have : Ker zeroOp = ⊤ := LinearMap.ker_eq_top.2 (LinearMap.ext fun _ => rfl)
  rw [this, finrank_top, finrank_self]

theorem finrank_coker_zeroOp : finrank ℝ (Coker zeroOp) = 0 := by
  have : Subsingleton (Coker zeroOp) := Submodule.Quotient.subsingleton_iff.2 (Subsingleton.elim _ _)
  exact finrank_zero_of_subsingleton

theorem sumExp_zero : sumExp (mulOp 0).1 zeroOp.1 = 1 := by
  have h : LinearMap.range ((mulOp 0).1 : ℝ →ₗ[ℝ] ℝ) = ⊥ := LinearMap.range_eq_bot.2 (LinearMap.ext fun x => zero_mul x)
  have h1 : finrank ℝ (Coker (mulOp 0)) = 1 := by
    have := Submodule.finrank_quotient_add_finrank (LinearMap.range ((mulOp 0).1 : ℝ →ₗ[ℝ] ℝ))
    rw [h, finrank_bot, finrank_self] at this
    unfold Coker
    rw [h]; exact this
  change finrank ℝ (Coker (mulOp 0)) * (finrank ℝ (Ker zeroOp) + finrank ℝ (Coker zeroOp)) = 1
  rw [h1, finrank_ker_zeroOp, finrank_coker_zeroOp]

theorem sumExp_one : sumExp (mulOp 1).1 zeroOp.1 = 0 := by
  have h : IsIso (mulOp 1) := by
    have e : ⇑(mulOp 1).1 = id := funext fun x => one_mul x
    change Function.Bijective ⇑(mulOp 1).1
    rw [e]; exact Function.bijective_id
  change finrank ℝ (Coker (mulOp 1)) * _ = 0
  rw [← h.coker, zero_mul]

theorem isOrn_const {B : Type*} [TopologicalSpace B] {T : FredholmOp E F} (r : Or T) : IsOrn (fun _ : B => T) fun _ => r := by
  obtain ⟨o, ho, h⟩ := exists_ext T r
  have := IsOrn.comp (f := clIncl T) (o := o) ho (g := fun _ : B => Cl.base T) continuous_const
  rwa [h] at this

/-- The operators `x ↦ q x` have an orientation. -/
theorem exists_isOrn_mulOp : ∃ o : ∀ q, Or (mulOp q), IsOrn mulOp o := by
  have hc : ∀ q, Cpt (mulOp 0) (mulOp q) := fun q => isCompactOperator_of_locallyCompactSpace_dom ((mulOp q).1 - (mulOp 0).1)
  obtain ⟨o, ho, -⟩ := exists_ext (mulOp 0) (rayOfNeZero ℝ _ (stdVec_ne_zero _))
  exact ⟨fun q => o ⟨(mulOp q).1, hc q⟩, IsOrn.comp (f := clIncl (mulOp 0)) (o := o) ho (g := fun q => ⟨(mulOp q).1, hc q⟩) (Continuous.subtype_mk (continuous_subtype_val.comp continuous_mulOp) _)⟩

/-- **The direct sum without the sign is not an orientation** along `q ↦ T_q ⊕ S`, `T_q x = q x` and `S : ℝ → 0`; with the sign it is one by `IsOrn.sum`. -/
theorem not_isOrn_plain {o : ∀ q, Or (mulOp q)} (ho : IsOrn mulOp o) (r : Or zeroOp) : ¬ IsOrn (fun q => prodOp (mulOp q) zeroOp) fun q => plainRay (o q) r := fun h => by
  have hS : IsOrn (fun _ : ℝ => zeroOp) fun _ => r := isOrn_const r
  have h1 := IsOrn.sum continuous_mulOp continuous_const ho hS
  have hf : Continuous fun q => prodOp (mulOp q) zeroOp := continuous_prodOp.comp (continuous_mulOp.prodMk continuous_const)
  have e1 : sumRay (o 1) r = plainRay (o 1) r := by rw [sumRay_eq_plainRay, sumExp_one, sgn_of_even Even.zero]
  have e0 : sumRay (o 0) r = plainRay (o 0) r := h1.eq_of_eq hf h 1 e1 0
  rw [sumRay_eq_plainRay, sumExp_zero] at e0
  exact sgn_one_ne _ e0

end Plain

end SFT.Orientation

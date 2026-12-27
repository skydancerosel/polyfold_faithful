import SFT.Orientation.ConstExample

/-!
# The matching of two asymptotic constants

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`T₁ (x₁, b₁)`, `T₂ (x₂, b₂)` are two Fredholm operators with a constant in the same finite-dimensional space `K` as the last variable; `K` is the kernel of the asymptotic operator at the common end. The operator on the matched pairs is `(x₁, x₂, b) ↦ (T₁ (x₁, b), T₂ (x₂, b))`.
The difference `d = b₁ - b₂` is the first variable: `o₁ ⊕ o₂ = κ_d ⊕ o`, `κ` an orientation of `K`.

* `matchOp T₁ T₂`: the operator on the matched pairs, a Fredholm operator.
* **`matchOr κ o₁ o₂`**: its orientation; `matchOr_spec`: `κ ⊕ matchOr κ o₁ o₂` is the image of `o₁ ⊕ o₂` under `(b₁, b₂) ↦ (b₁ - b₂, b₂)`; **`matchOr_spec_at`**: the common constant may be any `b₂ + t (b₁ - b₂)`.
* **`matchOr_ext`**: if `o_i = r_i ⊕ κ_i`, for operators `A_i` without the constants, then the matched orientation is `(-1)^{ind A₁ · dim K} (r₁ ⊕ r₂) ⊕ κ₂`.
* **`matchOr_swap`**: the exchange of the two operators has the sign `(-1)^{ind T₁ · ind T₂ + dim K}`.
* **`conjOr_stack`**, `conjOr_stack_real`: the sign `(-1)^{ind D_u}` when the shifts of two floors are written as the common shift and the shift of the upper floor.
* `matchOr_tr`: the matching commutes with the transport along compact perturbations.

If `dim K` is even, for example for the kernel `ℝ ∂_a ⊕ ℝ R` of the asymptotic operator at a non-degenerate periodic orbit, no sign depends on `K`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {X₁ X₂ Y₁ Y₂ K : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-! ## 1. The matched operator -/

variable (K) in
/-- The operator `K → 0`. Its orientations are the orientations of `K`. -/
def zK : FredholmOp K PUnit.{1} := ⟨0, isFredholm_of_finiteDimensional _⟩

theorem par_zK : par (zK K) = finrank ℝ K := by
  have h1 : Ker (zK K) = ⊤ := LinearMap.ker_eq_top.2 (LinearMap.ext fun _ => rfl)
  have : Subsingleton (Coker (zK K)) := Submodule.Quotient.subsingleton_iff.2 (Subsingleton.elim _ _)
  rw [par, h1, finrank_top, finrank_zero_of_subsingleton (M := Coker (zK K)), add_zero]

/-- An orientation of the vector space `K` exists. -/
theorem exists_orK : Nonempty (Or (zK K)) := ⟨rayOfNeZero ℝ _ (stdVec_ne_zero (zK K))⟩

/-- `Y ≃ 0 × Y`. -/
def punitE (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Y ≃L[ℝ] (PUnit.{1} × Y) := ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.inr ℝ PUnit.{1} Y) (ContinuousLinearMap.snd ℝ PUnit.{1} Y) (fun _ => rfl) (fun _ => rfl)

/-- `Y × 0 ≃ Y`. -/
def unitE (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : (Y × PUnit.{1}) ≃L[ℝ] Y := ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.fst ℝ Y PUnit.{1}) (ContinuousLinearMap.inl ℝ Y PUnit.{1}) (fun _ => rfl) (fun _ => rfl)

/-- `(x₁, x₂, b) ↦ (T₁ (x₁, b), T₂ (x₂, b))`. -/
def matchL (T₁ : (X₁ × K) →L[ℝ] Y₁) (T₂ : (X₂ × K) →L[ℝ] Y₂) : ((X₁ × X₂) × K) →L[ℝ] (Y₁ × Y₂) :=
  (T₁ ∘L (ContinuousLinearMap.fst ℝ X₁ X₂).prodMap (ContinuousLinearMap.id ℝ K)).prod (T₂ ∘L (ContinuousLinearMap.snd ℝ X₁ X₂).prodMap (ContinuousLinearMap.id ℝ K))

theorem matchL_apply (T₁ : (X₁ × K) →L[ℝ] Y₁) (T₂ : (X₂ × K) →L[ℝ] Y₂) (v : (X₁ × X₂) × K) : matchL T₁ T₂ v = (T₁ (v.1.1, v.2), T₂ (v.1.2, v.2)) := rfl

variable (X₁ X₂ K) in
/-- `((x₁, b₁), (x₂, b₂)) ↦ (b₁ - b₂, ((x₁, x₂), b₂ + t (b₁ - b₂)))`. -/
def diffE (t : ℝ) : ((X₁ × K) × (X₂ × K)) ≃L[ℝ] (K × ((X₁ × X₂) × K)) :=
  let x₁ := ContinuousLinearMap.fst ℝ X₁ K ∘L ContinuousLinearMap.fst ℝ (X₁ × K) (X₂ × K)
  let b₁ := ContinuousLinearMap.snd ℝ X₁ K ∘L ContinuousLinearMap.fst ℝ (X₁ × K) (X₂ × K)
  let x₂ := ContinuousLinearMap.fst ℝ X₂ K ∘L ContinuousLinearMap.snd ℝ (X₁ × K) (X₂ × K)
  let b₂ := ContinuousLinearMap.snd ℝ X₂ K ∘L ContinuousLinearMap.snd ℝ (X₁ × K) (X₂ × K)
  let d := ContinuousLinearMap.fst ℝ K ((X₁ × X₂) × K)
  let y := ContinuousLinearMap.fst ℝ (X₁ × X₂) K ∘L ContinuousLinearMap.snd ℝ K ((X₁ × X₂) × K)
  let e := ContinuousLinearMap.snd ℝ (X₁ × X₂) K ∘L ContinuousLinearMap.snd ℝ K ((X₁ × X₂) × K)
  ContinuousLinearEquiv.equivOfInverse ((b₁ - b₂).prod ((x₁.prod x₂).prod (b₂ + t • (b₁ - b₂))))
    (((ContinuousLinearMap.fst ℝ X₁ X₂ ∘L y).prod (e + (1 - t) • d)).prod ((ContinuousLinearMap.snd ℝ X₁ X₂ ∘L y).prod (e - t • d)))
    (fun v => by
      refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
      · change v.2.2 + t • (v.1.2 - v.2.2) + (1 - t) • (v.1.2 - v.2.2) = v.1.2; module
      · change v.2.2 + t • (v.1.2 - v.2.2) - t • (v.1.2 - v.2.2) = v.2.2; module)
    (fun v => by
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · change v.2.2 + (1 - t) • v.1 - (v.2.2 - t • v.1) = v.1; module
      · change v.2.2 - t • v.1 + t • (v.2.2 + (1 - t) • v.1 - (v.2.2 - t • v.1)) = v.2.2; module)

theorem diffE_apply (t : ℝ) (v : (X₁ × K) × (X₂ × K)) : diffE X₁ X₂ K t v = (v.1.2 - v.2.2, ((v.1.1, v.2.1), v.2.2 + t • (v.1.2 - v.2.2))) := rfl

theorem isCompact_diff (T₁ : (X₁ × K) →L[ℝ] Y₁) (T₂ : (X₂ × K) →L[ℝ] Y₂) (t : ℝ) :
    IsCompactOperator (((0 : K →L[ℝ] PUnit.{1}).prodMap (matchL T₁ T₂)) ∘L (diffE X₁ X₂ K t : ((X₁ × K) × (X₂ × K)) →L[ℝ] (K × ((X₁ × X₂) × K))) - (punitE (Y₁ × Y₂) : (Y₁ × Y₂) →L[ℝ] (PUnit.{1} × (Y₁ × Y₂))) ∘L T₁.prodMap T₂) := by
  let d : ((X₁ × K) × (X₂ × K)) →L[ℝ] K := ContinuousLinearMap.fst ℝ K ((X₁ × X₂) × K) ∘L (diffE X₁ X₂ K t : ((X₁ × K) × (X₂ × K)) →L[ℝ] (K × ((X₁ × X₂) × K)))
  let g : K →L[ℝ] (PUnit.{1} × (Y₁ × Y₂)) := (0 : K →L[ℝ] PUnit.{1}).prod (((t - 1) • (T₁ ∘L ContinuousLinearMap.inr ℝ X₁ K)).prod (t • (T₂ ∘L ContinuousLinearMap.inr ℝ X₂ K)))
  have e : ((0 : K →L[ℝ] PUnit.{1}).prodMap (matchL T₁ T₂)) ∘L (diffE X₁ X₂ K t : ((X₁ × K) × (X₂ × K)) →L[ℝ] (K × ((X₁ × X₂) × K))) - (punitE (Y₁ × Y₂) : (Y₁ × Y₂) →L[ℝ] (PUnit.{1} × (Y₁ × Y₂))) ∘L T₁.prodMap T₂ = g ∘L d := ContinuousLinearMap.ext fun v => by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change T₁ (v.1.1, v.2.2 + t • (v.1.2 - v.2.2)) - T₁ v.1 = (t - 1) • T₁ (0, v.1.2 - v.2.2)
      rw [← map_sub, ← map_smul]
      refine congrArg T₁ (Prod.ext ?_ ?_)
      · change v.1.1 - v.1.1 = (t - 1) • (0 : X₁); rw [sub_self, smul_zero]
      · change v.2.2 + t • (v.1.2 - v.2.2) - v.1.2 = (t - 1) • (v.1.2 - v.2.2); module
    · change T₂ (v.2.1, v.2.2 + t • (v.1.2 - v.2.2)) - T₂ v.2 = t • T₂ (0, v.1.2 - v.2.2)
      rw [← map_sub, ← map_smul]
      refine congrArg T₂ (Prod.ext ?_ ?_)
      · change v.2.1 - v.2.1 = t • (0 : X₂); rw [sub_self, smul_zero]
      · change v.2.2 + t • (v.1.2 - v.2.2) - v.2.2 = t • (v.1.2 - v.2.2); module
  rw [e]
  exact (isCompactOperator_of_locallyCompactSpace_dom d).clm_comp g

theorem isFredholm_matchL (T₁ : FredholmOp (X₁ × K) Y₁) (T₂ : FredholmOp (X₂ × K) Y₂) : (matchL T₁.1 T₂.1).IsFredholm := by
  have h1 : ((0 : K →L[ℝ] PUnit.{1}).prodMap (matchL T₁.1 T₂.1)).IsFredholm := by
    have hk : IsCompactOperator ((((0 : K →L[ℝ] PUnit.{1}).prodMap (matchL T₁.1 T₂.1)) ∘L (diffE X₁ X₂ K 0 : ((X₁ × K) × (X₂ × K)) →L[ℝ] (K × ((X₁ × X₂) × K))) - (punitE (Y₁ × Y₂) : (Y₁ × Y₂) →L[ℝ] (PUnit.{1} × (Y₁ × Y₂))) ∘L T₁.1.prodMap T₂.1) ∘L
        ((diffE X₁ X₂ K 0).symm : (K × ((X₁ × X₂) × K)) →L[ℝ] ((X₁ × K) × (X₂ × K)))) := (isCompact_diff T₁.1 T₂.1 0).comp_clm _
    have h2 := isFredholm_add_isCompactOperator (conjOp (diffE X₁ X₂ K 0) (punitE (Y₁ × Y₂)) (prodOp T₁ T₂)).2 hk
    refine (congrArg ContinuousLinearMap.IsFredholm (ContinuousLinearMap.ext fun w => ?_)).mp h2
    obtain ⟨v, rfl⟩ := (diffE X₁ X₂ K 0).surjective w
    change (conjOp (diffE X₁ X₂ K 0) (punitE (Y₁ × Y₂)) (prodOp T₁ T₂)).1 (diffE X₁ X₂ K 0 v) + (((0 : K →L[ℝ] PUnit.{1}).prodMap (matchL T₁.1 T₂.1)) (diffE X₁ X₂ K 0 ((diffE X₁ X₂ K 0).symm (diffE X₁ X₂ K 0 v))) - punitE (Y₁ × Y₂) ((prodOp T₁ T₂).1 ((diffE X₁ X₂ K 0).symm (diffE X₁ X₂ K 0 v)))) = _
    rw [conjOp_spec, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  have e2 : (matchL T₁.1 T₂.1).prodMap (0 : K →L[ℝ] PUnit.{1}) = (ContinuousLinearEquiv.prodComm ℝ PUnit.{1} (Y₁ × Y₂) : _ →L[ℝ] _) ∘L ((0 : K →L[ℝ] PUnit.{1}).prodMap (matchL T₁.1 T₂.1)) ∘L (ContinuousLinearEquiv.prodComm ℝ ((X₁ × X₂) × K) K : _ →L[ℝ] _) := rfl
  exact isFredholm_of_prodMap (Q := (0 : K →L[ℝ] PUnit.{1})) (e2 ▸ (isFredholm_equiv_comp_equiv h1 _ _).1)

/-- **The operator on the matched pairs.** -/
def matchOp (T₁ : FredholmOp (X₁ × K) Y₁) (T₂ : FredholmOp (X₂ × K) Y₂) : FredholmOp ((X₁ × X₂) × K) (Y₁ × Y₂) := ⟨matchL T₁.1 T₂.1, isFredholm_matchL T₁ T₂⟩

theorem near_diff (T₁ : FredholmOp (X₁ × K) Y₁) (T₂ : FredholmOp (X₂ × K) Y₂) (t : ℝ) : Near (diffE X₁ X₂ K t) (punitE (Y₁ × Y₂)) (prodOp T₁ T₂) (prodOp (zK K) (matchOp T₁ T₂)) := near_of_isCompact (isCompact_diff T₁.1 T₂.1 t)

/-! ## 2. The orientation -/

/-- `r' ↦ r ⊕ r'` is a bijection. -/
theorem exists_unique_sumRay_right {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']
    {T : FredholmOp E F} {S : FredholmOp E' F'} (r : Or T) (q : Or (prodOp T S)) : ∃! r' : Or S, sumRay r r' = q := by
  have r₁ : Or S := rayOfNeZero ℝ _ (stdVec_ne_zero S)
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb => ?_
  · rcases eq_or_eq_sgn (sumRay r r₁) q with e | e
    · exact ⟨r₁, e.symm⟩
    · exact ⟨sgn 1 r₁, by rw [sumRay_sgn_right, e]⟩
  · rcases eq_or_eq_sgn b a with e | e
    · exact e
    · rw [e, sumRay_sgn_right, hb] at ha
      exact absurd ha (sgn_one_ne _)

variable {T₁ : FredholmOp (X₁ × K) Y₁} {T₂ : FredholmOp (X₂ × K) Y₂}

/-- **The orientation of the matched operator**: `κ_d ⊕ matchOr κ o₁ o₂ = o₁ ⊕ o₂`, `d = b₁ - b₂` the first variable. -/
def matchOr (κ : Or (zK K)) (o₁ : Or T₁) (o₂ : Or T₂) : Or (matchOp T₁ T₂) := (exists_unique_sumRay_right κ (glue (near_diff T₁ T₂ 0) (sumRay o₁ o₂))).choose

theorem matchOr_spec (κ : Or (zK K)) (o₁ : Or T₁) (o₂ : Or T₂) : sumRay κ (matchOr κ o₁ o₂) = glue (near_diff T₁ T₂ 0) (sumRay o₁ o₂) := (exists_unique_sumRay_right κ (glue (near_diff T₁ T₂ 0) (sumRay o₁ o₂))).choose_spec.1

theorem matchOr_eq_of {κ : Or (zK K)} {o₁ : Or T₁} {o₂ : Or T₂} {q : Or (matchOp T₁ T₂)} (e : sumRay κ q = glue (near_diff T₁ T₂ 0) (sumRay o₁ o₂)) : matchOr κ o₁ o₂ = q :=
  ((exists_unique_sumRay_right κ (glue (near_diff T₁ T₂ 0) (sumRay o₁ o₂))).choose_spec.2 q e).symm

theorem continuous_prodL {B E F G : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : B → E →L[ℝ] F} {g : B → E →L[ℝ] G} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun b => (f b).prod (g b) := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hf.prodMk hg)

theorem continuous_diffE : Continuous fun t : ℝ => (diffE X₁ X₂ K t : ((X₁ × K) × (X₂ × K)) →L[ℝ] (K × ((X₁ × X₂) × K))) := by
  exact continuous_prodL continuous_const (continuous_prodL continuous_const (continuous_const.add (continuous_id.smul continuous_const)))

theorem continuous_diffE_symm : Continuous fun t : ℝ => ((diffE X₁ X₂ K t).symm : (K × ((X₁ × X₂) × K)) →L[ℝ] ((X₁ × K) × (X₂ × K))) :=
  continuous_prodL (continuous_prodL continuous_const (continuous_const.add ((continuous_const.sub continuous_id).smul continuous_const))) (continuous_prodL continuous_const (continuous_const.sub (continuous_id.smul continuous_const)))

/-- **The common constant can be any point `b₂ + t (b₁ - b₂)`** between the two constants, for example `b₁`, `b₂` or the mean. -/
theorem matchOr_spec_at (κ : Or (zK K)) (o₁ : Or T₁) (o₂ : Or T₂) (t : ℝ) : sumRay κ (matchOr κ o₁ o₂) = glue (near_diff T₁ T₂ t) (sumRay o₁ o₂) := by
  have c : Continuous fun s : I => (s : ℝ) * t := continuous_subtype_val.mul continuous_const
  have h1 := glue_eq_of_path (T := prodOp T₁ T₂) (S := prodOp (zK K) (matchOp T₁ T₂)) (fun s : I => diffE X₁ X₂ K ((s : ℝ) * t)) (fun _ => punitE (Y₁ × Y₂)) (continuous_diffE.comp c) continuous_const (continuous_diffE_symm.comp c)
    (fun s => near_diff T₁ T₂ _) (sumRay o₁ o₂)
  rw [matchOr_spec]
  refine (glue_congr _ _ (fun v => ?_) (fun _ => rfl) _).trans (h1.trans (glue_congr _ _ (fun v => ?_) (fun _ => rfl) _))
  · change _ = diffE X₁ X₂ K (0 * t) v; rw [zero_mul]
  · change diffE X₁ X₂ K (1 * t) v = _; rw [one_mul]

theorem matchOr_sgn_left (κ : Or (zK K)) (o₁ : Or T₁) (o₂ : Or T₂) (m : ℕ) : matchOr κ (sgn m o₁) o₂ = sgn m (matchOr κ o₁ o₂) := matchOr_eq_of (by rw [sumRay_sgn_right, sumRay_sgn_left, glue_sgn, matchOr_spec])
theorem matchOr_sgn_right (κ : Or (zK K)) (o₁ : Or T₁) (o₂ : Or T₂) (m : ℕ) : matchOr κ o₁ (sgn m o₂) = sgn m (matchOr κ o₁ o₂) := matchOr_eq_of (by rw [sumRay_sgn_right, sumRay_sgn_right, glue_sgn, matchOr_spec])
theorem matchOr_sgn_const (κ : Or (zK K)) (o₁ : Or T₁) (o₂ : Or T₂) (m : ℕ) : matchOr (sgn m κ) o₁ o₂ = sgn m (matchOr κ o₁ o₂) := matchOr_eq_of (by rw [sumRay_sgn_right, sumRay_sgn_left, sgn_sgn, sgn_of_even (Even.add_self m), matchOr_spec])

/-! ## 3. Exchange -/

variable (X₁ X₂ K) in
/-- `((x₁, x₂), b) ↦ ((x₂, x₁), b)`. -/
def swapE : ((X₁ × X₂) × K) ≃L[ℝ] ((X₂ × X₁) × K) := (ContinuousLinearEquiv.prodComm ℝ X₁ X₂).prodCongr (ContinuousLinearEquiv.refl ℝ K)

theorem swap_intertwines (T₁ : FredholmOp (X₁ × K) Y₁) (T₂ : FredholmOp (X₂ × K) Y₂) (v : (X₁ × X₂) × K) : (matchOp T₂ T₁).1 (swapE X₁ X₂ K v) = ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂ ((matchOp T₁ T₂).1 v) := rfl

/-- **The exchange of the two operators**: the sign `(-1)^{ind T₁ · ind T₂ + dim K}`; the second summand comes from `b₁ - b₂ ↦ b₂ - b₁`. -/
theorem matchOr_swap (κ : Or (zK K)) (o₁ : Or T₁) (o₂ : Or T₂) :
    matchOr κ o₂ o₁ = sgn (par T₁ * par T₂ + finrank ℝ K) (conjOr (swapE X₁ X₂ K) (ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂) (swap_intertwines T₁ T₂) (matchOr κ o₁ o₂)) := by
  refine matchOr_eq_of ?_
  have s0 : ∀ v, (prodOp T₂ T₁).1 (ContinuousLinearEquiv.prodComm ℝ (X₁ × K) (X₂ × K) v) = ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂ ((prodOp T₁ T₂).1 v) := fun _ => rfl
  have n0 : ∀ v, (zK K).1 (ContinuousLinearEquiv.neg ℝ v) = ContinuousLinearEquiv.neg ℝ ((zK K).1 v) := fun _ => rfl
  have d0 : ∀ v, (prodOp (zK K) (matchOp T₂ T₁)).1 ((ContinuousLinearEquiv.neg ℝ (M := K)).prodCongr (swapE X₁ X₂ K) v) = (ContinuousLinearEquiv.neg ℝ (M := PUnit.{1})).prodCongr (ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂) ((prodOp (zK K) (matchOp T₁ T₂)).1 v) := fun _ => rfl
  have e1 := glue_glue (near_of_eq s0) (near_diff T₂ T₁ 0) ((near_of_eq s0).trans (near_diff T₂ T₁ 0)) (sumRay o₁ o₂)
  have e2 := glue_glue (near_diff T₁ T₂ 1) (near_of_eq d0) ((near_diff T₁ T₂ 1).trans (near_of_eq d0)) (sumRay o₁ o₂)
  have e3 : glue ((near_of_eq s0).trans (near_diff T₂ T₁ 0)) (sumRay o₁ o₂) = glue ((near_diff T₁ T₂ 1).trans (near_of_eq d0)) (sumRay o₁ o₂) := by
    refine glue_congr _ _ (fun v => ?_) (fun v => rfl) _
    refine Prod.ext (neg_sub v.1.2 v.2.2).symm (Prod.ext rfl ?_)
    change v.1.2 + (0 : ℝ) • (v.2.2 - v.1.2) = v.2.2 + (1 : ℝ) • (v.1.2 - v.2.2)
    module
  rw [e3] at e1
  have e4 := e1.trans e2.symm
  rw [glue_eq_conjOr _ s0, glue_eq_conjOr _ d0, sumRay_swap, glue_sgn, ← matchOr_spec_at κ o₁ o₂ 1, conj_sumRay _ _ n0 _ _ (swap_intertwines T₁ T₂) d0, conjOr_neg, sumRay_sgn_left, par_zK] at e4
  rw [sumRay_sgn_right, ← sgn_sgn, ← e4, sgn_sgn, sgn_of_even (Even.add_self _)]

/-! ## 4. Operators with a separate constant -/

/-- `T (x, b) = A x + C b` is glued from `A ⊕ (K → 0)`. -/
def IsExt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : FredholmOp X Y) (T : FredholmOp (X × K) Y) : Prop := ∀ x, T.1 (x, 0) = A.1 x

section Ext

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {A : FredholmOp X Y} {T : FredholmOp (X × K) Y}

theorem near_ext (h : IsExt A T) : Near (ContinuousLinearEquiv.refl ℝ (X × K)) (unitE Y) (prodOp A (zK K)) T := by
  refine near_of_isCompact ?_
  have e : T.1 ∘L (ContinuousLinearEquiv.refl ℝ (X × K) : (X × K) →L[ℝ] (X × K)) - (unitE Y : (Y × PUnit.{1}) →L[ℝ] Y) ∘L (prodOp A (zK K)).1 = (T.1 ∘L ContinuousLinearMap.inr ℝ X K) ∘L ContinuousLinearMap.snd ℝ X K := ContinuousLinearMap.ext fun v => by
    change T.1 v - A.1 v.1 = T.1 (0, v.2)
    rw [← h, ← map_sub]
    refine congrArg T.1 (Prod.ext ?_ ?_)
    · change v.1 - v.1 = 0; exact sub_self _
    · change v.2 - 0 = v.2; exact sub_zero _
  rw [e]
  exact (isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.snd ℝ X K)).clm_comp (T.1 ∘L ContinuousLinearMap.inr ℝ X K)

/-- **The orientation `r ⊕ κ`** of an operator with a constant in the last variable. -/
def extOr (h : IsExt A T) (r : Or A) (κ : Or (zK K)) : Or T := glue (near_ext h) (sumRay r κ)

end Ext

variable {A₁ : FredholmOp X₁ Y₁} {A₂ : FredholmOp X₂ Y₂}

theorem isExt_match (h₁ : IsExt A₁ T₁) (h₂ : IsExt A₂ T₂) : IsExt (prodOp A₁ A₂) (matchOp T₁ T₂) := fun x => Prod.ext (h₁ x.1) (h₂ x.2)

variable (X₁ X₂ K) in
/-- `((x₁, b₁), (x₂, b₂)) ↦ (b₁, ((x₁, x₂), b₂))`. -/
def pullE : ((X₁ × K) × (X₂ × K)) ≃L[ℝ] (K × ((X₁ × X₂) × K)) :=
  (((ContinuousLinearEquiv.prodAssoc ℝ (X₁ × K) X₂ K).symm.trans ((((ContinuousLinearEquiv.prodComm ℝ X₁ K).prodCongr (ContinuousLinearEquiv.refl ℝ X₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ K X₁ X₂)).prodCongr (ContinuousLinearEquiv.refl ℝ K))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ K (X₁ × X₂) K))

theorem pullE_apply (v : (X₁ × K) × (X₂ × K)) : pullE X₁ X₂ K v = (v.1.2, ((v.1.1, v.2.1), v.2.2)) := rfl

theorem pull_intertwines (A₁ : FredholmOp X₁ Y₁) (A₂ : FredholmOp X₂ Y₂) (v : (X₁ × K) × (X₂ × K)) : (prodOp (zK K) (prodOp (prodOp A₁ A₂) (zK K))).1 (pullE X₁ X₂ K v) = pullE Y₁ Y₂ PUnit.{1} ((prodOp (prodOp A₁ (zK K)) (prodOp A₂ (zK K))).1 v) := rfl

/-- **The order of the summands**: `(r₁ ⊕ κ₁) ⊕ (r₂ ⊕ κ₂) = (-1)^{ind A₁ · dim K} κ₁ ⊕ ((r₁ ⊕ r₂) ⊕ κ₂)`. -/
theorem conjOr_pull (r₁ : Or A₁) (r₂ : Or A₂) (κ₁ κ₂ : Or (zK K)) :
    conjOr (pullE X₁ X₂ K) (pullE Y₁ Y₂ PUnit.{1}) (pull_intertwines A₁ A₂) (sumRay (sumRay r₁ κ₁) (sumRay r₂ κ₂)) = sgn (par A₁ * finrank ℝ K) (sumRay κ₁ (sumRay (sumRay r₁ r₂) κ₂)) := by
  have a1 : ∀ v, (prodOp (prodOp A₁ (zK K)) (prodOp A₂ (zK K))).1 (ContinuousLinearEquiv.prodAssoc ℝ (X₁ × K) X₂ K v) = ContinuousLinearEquiv.prodAssoc ℝ (Y₁ × PUnit.{1}) Y₂ PUnit.{1} ((prodOp (prodOp (prodOp A₁ (zK K)) A₂) (zK K)).1 v) := fun _ => rfl
  have c1 : ∀ v, (prodOp (zK K) A₁).1 (ContinuousLinearEquiv.prodComm ℝ X₁ K v) = ContinuousLinearEquiv.prodComm ℝ Y₁ PUnit.{1} ((prodOp A₁ (zK K)).1 v) := fun _ => rfl
  have i2 : ∀ v, A₂.1 (ContinuousLinearEquiv.refl ℝ X₂ v) = ContinuousLinearEquiv.refl ℝ Y₂ (A₂.1 v) := fun _ => rfl
  have iK : ∀ v, (zK K).1 (ContinuousLinearEquiv.refl ℝ K v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK K).1 v) := fun _ => rfl
  have a2 : ∀ v, (prodOp (zK K) (prodOp A₁ A₂)).1 (ContinuousLinearEquiv.prodAssoc ℝ K X₁ X₂ v) = ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} Y₁ Y₂ ((prodOp (prodOp (zK K) A₁) A₂).1 v) := fun _ => rfl
  have a3 : ∀ v, (prodOp (zK K) (prodOp (prodOp A₁ A₂) (zK K))).1 (ContinuousLinearEquiv.prodAssoc ℝ K (X₁ × X₂) K v) = ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} (Y₁ × Y₂) PUnit.{1} ((prodOp (prodOp (zK K) (prodOp A₁ A₂)) (zK K)).1 v) := fun _ => rfl
  have b1 : ∀ v, (prodOp (prodOp (zK K) A₁) A₂).1 ((ContinuousLinearEquiv.prodComm ℝ X₁ K).prodCongr (ContinuousLinearEquiv.refl ℝ X₂) v) = (ContinuousLinearEquiv.prodComm ℝ Y₁ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ Y₂) ((prodOp (prodOp A₁ (zK K)) A₂).1 v) := fun _ => rfl
  have b2 : ∀ v, (prodOp (zK K) (prodOp A₁ A₂)).1 (((ContinuousLinearEquiv.prodComm ℝ X₁ K).prodCongr (ContinuousLinearEquiv.refl ℝ X₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ K X₁ X₂) v) = ((ContinuousLinearEquiv.prodComm ℝ Y₁ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ Y₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} Y₁ Y₂) ((prodOp (prodOp A₁ (zK K)) A₂).1 v) := fun _ => rfl
  have b3 : ∀ v, (prodOp (prodOp (zK K) (prodOp A₁ A₂)) (zK K)).1 ((((ContinuousLinearEquiv.prodComm ℝ X₁ K).prodCongr (ContinuousLinearEquiv.refl ℝ X₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ K X₁ X₂)).prodCongr (ContinuousLinearEquiv.refl ℝ K) v) =
      (((ContinuousLinearEquiv.prodComm ℝ Y₁ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ Y₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} Y₁ Y₂)).prodCongr (ContinuousLinearEquiv.refl ℝ PUnit.{1}) ((prodOp (prodOp (prodOp A₁ (zK K)) A₂) (zK K)).1 v) := fun _ => rfl
  have b4 : ∀ v, (prodOp (zK K) (prodOp (prodOp A₁ A₂) (zK K))).1 (((((ContinuousLinearEquiv.prodComm ℝ X₁ K).prodCongr (ContinuousLinearEquiv.refl ℝ X₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ K X₁ X₂)).prodCongr (ContinuousLinearEquiv.refl ℝ K)).trans (ContinuousLinearEquiv.prodAssoc ℝ K (X₁ × X₂) K) v) =
      ((((ContinuousLinearEquiv.prodComm ℝ Y₁ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ Y₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} Y₁ Y₂)).prodCongr (ContinuousLinearEquiv.refl ℝ PUnit.{1})).trans (ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} (Y₁ × Y₂) PUnit.{1}) ((prodOp (prodOp (prodOp A₁ (zK K)) A₂) (zK K)).1 v) := fun _ => rfl
  have b5 : ∀ v, (prodOp (zK K) (prodOp (prodOp A₁ A₂) (zK K))).1 (((ContinuousLinearEquiv.prodAssoc ℝ (X₁ × K) X₂ K).trans (pullE X₁ X₂ K)) v) = ((ContinuousLinearEquiv.prodAssoc ℝ (Y₁ × PUnit.{1}) Y₂ PUnit.{1}).trans (pullE Y₁ Y₂ PUnit.{1})) ((prodOp (prodOp (prodOp A₁ (zK K)) A₂) (zK K)).1 v) := fun _ => rfl
  rw [← sumRay_assoc a1 (sumRay r₁ κ₁) r₂ κ₂]
  refine (conjOr_conjOr _ _ a1 _ _ (pull_intertwines A₁ A₂) b5 _).trans ((conjOr_congr (fun _ => rfl) (fun _ => rfl) _ b4 _).trans ?_)
  rw [← conjOr_conjOr _ _ b3 _ _ a3 b4, conj_sumRay _ _ b2 _ _ iK b3, ← conjOr_conjOr _ _ b1 _ _ a2 b2, conj_sumRay _ _ c1 _ _ i2 b1, sumRay_swap c1, conjOr_refl, conjOr_refl, sumRay_sgn_left, conjOr_sgn, sumRay_sgn_left, conjOr_sgn, sumRay_assoc a2, sumRay_assoc a3, par_zK]

section Shear

variable (K) in
/-- `(d, (x, b)) ↦ (d + c b, (x, b))`. -/
def shearE (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℝ) : (K × (X × K)) ≃L[ℝ] (K × (X × K)) :=
  let d := ContinuousLinearMap.fst ℝ K (X × K)
  let y := ContinuousLinearMap.snd ℝ K (X × K)
  let e := ContinuousLinearMap.snd ℝ X K ∘L y
  ContinuousLinearEquiv.equivOfInverse ((d + c • e).prod y) ((d - c • e).prod y) (fun v => Prod.ext (add_sub_cancel_right v.1 (c • v.2.2)) rfl) (fun v => Prod.ext (sub_add_cancel v.1 (c • v.2.2)) rfl)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem near_shear (T : FredholmOp (X × K) Y) (c : ℝ) : Near (shearE K X c) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × Y)) (prodOp (zK K) T) (prodOp (zK K) T) := near_of_eq fun _ => rfl

/-- **Adding a multiple of the common constant to the difference** does not change orientations. -/
theorem glue_shear (T : FredholmOp (X × K) Y) (c : ℝ) (q : Or (prodOp (zK K) T)) : glue (near_shear T c) q = q := by
  have hc : Continuous fun s : I => (s : ℝ) * c := continuous_subtype_val.mul continuous_const
  have c1 : Continuous fun t : ℝ => (shearE K X t : (K × (X × K)) →L[ℝ] (K × (X × K))) := continuous_prodL (continuous_const.add (continuous_id.smul continuous_const)) continuous_const
  have c2 : Continuous fun t : ℝ => ((shearE K X t).symm : (K × (X × K)) →L[ℝ] (K × (X × K))) := continuous_prodL (continuous_const.sub (continuous_id.smul continuous_const)) continuous_const
  have h1 := glue_eq_of_path (T := prodOp (zK K) T) (S := prodOp (zK K) T) (fun s : I => shearE K X ((s : ℝ) * c)) (fun _ => ContinuousLinearEquiv.refl ℝ (PUnit.{1} × Y)) (c1.comp hc) continuous_const (c2.comp hc) (fun s => near_shear T _) q
  refine (glue_congr _ _ (fun v => ?_) (fun _ => rfl) _).trans (h1.symm.trans ((glue_congr _ (near_id _) (fun v => ?_) (fun _ => rfl) _).trans (glue_refl _ q)))
  · change _ = shearE K X (1 * c) v; rw [one_mul]
  · refine Prod.ext ?_ rfl
    change v.1 + ((0 : ℝ) * c) • v.2.2 = v.1
    rw [zero_mul, zero_smul, add_zero]

end Shear

/-- **The matching of `r₁ ⊕ κ₁` and `r₂ ⊕ κ₂`** is `(-1)^{ind A₁ · dim K} (r₁ ⊕ r₂) ⊕ κ₂`. -/
theorem matchOr_ext (h₁ : IsExt A₁ T₁) (h₂ : IsExt A₂ T₂) (r₁ : Or A₁) (r₂ : Or A₂) (κ₁ κ₂ : Or (zK K)) :
    matchOr κ₁ (extOr h₁ r₁ κ₁) (extOr h₂ r₂ κ₂) = sgn (par A₁ * finrank ℝ K) (extOr (isExt_match h₁ h₂) (sumRay r₁ r₂) κ₂) := by
  refine matchOr_eq_of ?_
  have n1 := near_ext h₁
  have n2 := near_ext h₂
  have n3 := near_ext (isExt_match h₁ h₂)
  have z := near_id (zK K)
  have p0 := near_of_eq (pull_intertwines (K := K) A₁ A₂)
  have e1 : glue p0 (sumRay (sumRay r₁ κ₁) (sumRay r₂ κ₂)) = sgn (par A₁ * finrank ℝ K) (sumRay κ₁ (sumRay (sumRay r₁ r₂) κ₂)) := (glue_eq_conjOr p0 (pull_intertwines A₁ A₂) _).trans (conjOr_pull r₁ r₂ κ₁ κ₂)
  have e2 : sumRay κ₁ (extOr (isExt_match h₁ h₂) (sumRay r₁ r₂) κ₂) = glue (z.sum n3) (sumRay κ₁ (sumRay (sumRay r₁ r₂) κ₂)) := by rw [glue_sum z n3 (z.sum n3), glue_refl]; rfl
  have e3 : sumRay (extOr h₁ r₁ κ₁) (extOr h₂ r₂ κ₂) = glue (n1.sum n2) (sumRay (sumRay r₁ κ₁) (sumRay r₂ κ₂)) := (glue_sum n1 n2 (n1.sum n2) _ _).symm
  rw [sumRay_sgn_right, e2, ← glue_sgn, ← e1, e3, glue_glue _ _ (p0.trans (z.sum n3)), glue_glue _ _ ((n1.sum n2).trans (near_diff T₁ T₂ 0)), ← glue_shear (matchOp T₁ T₂) 1 (glue ((n1.sum n2).trans (near_diff T₁ T₂ 0)) _),
    glue_glue _ _ (((n1.sum n2).trans (near_diff T₁ T₂ 0)).trans (near_shear (matchOp T₁ T₂) 1))]
  refine glue_congr _ _ (fun v => ?_) (fun v => rfl) _
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change v.1.2 = v.1.2 - v.2.2 + (1 : ℝ) • (v.2.2 + (0 : ℝ) • (v.1.2 - v.2.2)); module
  · change v.2.2 = v.2.2 + (0 : ℝ) • (v.1.2 - v.2.2); module

/-! ## 5. Transport -/

theorem cpt_match {S₁ : FredholmOp (X₁ × K) Y₁} {S₂ : FredholmOp (X₂ × K) Y₂} (k₁ : Cpt T₁ S₁) (k₂ : Cpt T₂ S₂) : Cpt (matchOp T₁ T₂) (matchOp S₁ S₂) := by
  have a := (k₁.comp_clm ((ContinuousLinearMap.fst ℝ X₁ X₂).prodMap (ContinuousLinearMap.id ℝ K))).clm_comp (ContinuousLinearMap.inl ℝ Y₁ Y₂)
  have b := (k₂.comp_clm ((ContinuousLinearMap.snd ℝ X₁ X₂).prodMap (ContinuousLinearMap.id ℝ K))).clm_comp (ContinuousLinearMap.inr ℝ Y₁ Y₂)
  refine (congrArg IsCompactOperator (funext fun v => ?_)).mp (a.add b)
  refine Prod.ext ?_ ?_
  · change S₁.1 (v.1.1, v.2) - T₁.1 (v.1.1, v.2) + 0 = S₁.1 (v.1.1, v.2) - T₁.1 (v.1.1, v.2); rw [add_zero]
  · change 0 + (S₂.1 (v.1.2, v.2) - T₂.1 (v.1.2, v.2)) = S₂.1 (v.1.2, v.2) - T₂.1 (v.1.2, v.2); rw [zero_add]

theorem tr_eq_glue {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {P Q : FredholmOp E F} (c : Cpt P Q) (n : Near (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) P Q) (r : Or P) : tr c r = glue n r :=
  ((glue_eq n (fun _ => rfl) c r).trans (congrArg (tr c) (conjOr_refl _ r))).symm

/-- **The matching commutes with the transport along compact perturbations.** -/
theorem matchOr_tr {S₁ : FredholmOp (X₁ × K) Y₁} {S₂ : FredholmOp (X₂ × K) Y₂} (k₁ : Cpt T₁ S₁) (k₂ : Cpt T₂ S₂) (k : Cpt (matchOp T₁ T₂) (matchOp S₁ S₂)) (κ : Or (zK K)) (o₁ : Or T₁) (o₂ : Or T₂) :
    matchOr κ (tr k₁ o₁) (tr k₂ o₂) = tr k (matchOr κ o₁ o₂) := by
  refine matchOr_eq_of ?_
  have kz := Cpt.refl (zK K)
  have q := tr_sum kz k (kz.sum k) κ (matchOr κ o₁ o₂)
  rw [tr_self] at q
  rw [← q, matchOr_spec, ← tr_sum k₁ k₂ (k₁.sum k₂)]
  have m1 : Near (ContinuousLinearEquiv.refl ℝ ((X₁ × K) × (X₂ × K))) (ContinuousLinearEquiv.refl ℝ (Y₁ × Y₂)) (prodOp T₁ T₂) (prodOp S₁ S₂) := k₁.sum k₂
  have m2 : Near (ContinuousLinearEquiv.refl ℝ (K × ((X₁ × X₂) × K))) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × (Y₁ × Y₂))) (prodOp (zK K) (matchOp T₁ T₂)) (prodOp (zK K) (matchOp S₁ S₂)) := kz.sum k
  rw [tr_eq_glue (k₁.sum k₂) m1, tr_eq_glue (kz.sum k) m2, glue_glue _ _ ((near_diff T₁ T₂ 0).trans m2), glue_glue _ _ (m1.trans (near_diff S₁ S₂ 0))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-! ## 6. The sign at two floors -/

theorem par_sum {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']
    (T : FredholmOp E F) (S : FredholmOp E' F') : par (prodOp T S) = par T + par S := by
  rw [par, par, par, ← kerSum_finrank, ← cokerSum_finrank]; ring

variable (X₁ X₂ K) in
/-- `((x, p), (y, q)) ↦ (y, (x, (p, q)))`. -/
def frontE : ((K × X₁) × (K × X₂)) ≃L[ℝ] (K × (K × (X₁ × X₂))) :=
  (ContinuousLinearEquiv.prodAssoc ℝ (K × X₁) K X₂).symm.trans ((((ContinuousLinearEquiv.prodComm ℝ (K × X₁) K).prodCongr (ContinuousLinearEquiv.refl ℝ X₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ K (K × X₁) X₂)).trans
    ((ContinuousLinearEquiv.refl ℝ K).prodCongr (ContinuousLinearEquiv.prodAssoc ℝ K X₁ X₂)))

theorem front_intertwines (A₁ : FredholmOp X₁ Y₁) (A₂ : FredholmOp X₂ Y₂) (v : (K × X₁) × (K × X₂)) : (prodOp (zK K) (prodOp (zK K) (prodOp A₁ A₂))).1 (frontE X₁ X₂ K v) = frontE Y₁ Y₂ PUnit.{1} ((prodOp (prodOp (zK K) A₁) (prodOp (zK K) A₂)).1 v) := rfl

theorem conjOr_front (r₁ : Or A₁) (r₂ : Or A₂) (κ₁ κ₂ : Or (zK K)) :
    conjOr (frontE X₁ X₂ K) (frontE Y₁ Y₂ PUnit.{1}) (front_intertwines A₁ A₂) (sumRay (sumRay κ₁ r₁) (sumRay κ₂ r₂)) = sgn (finrank ℝ K * par (prodOp (zK K) A₁)) (sumRay κ₂ (sumRay κ₁ (sumRay r₁ r₂))) := by
  have a1 : ∀ v, (prodOp (prodOp (zK K) A₁) (prodOp (zK K) A₂)).1 (ContinuousLinearEquiv.prodAssoc ℝ (K × X₁) K X₂ v) = ContinuousLinearEquiv.prodAssoc ℝ (PUnit.{1} × Y₁) PUnit.{1} Y₂ ((prodOp (prodOp (prodOp (zK K) A₁) (zK K)) A₂).1 v) := fun _ => rfl
  have c1 : ∀ v, (prodOp (zK K) (prodOp (zK K) A₁)).1 (ContinuousLinearEquiv.prodComm ℝ (K × X₁) K v) = ContinuousLinearEquiv.prodComm ℝ (PUnit.{1} × Y₁) PUnit.{1} ((prodOp (prodOp (zK K) A₁) (zK K)).1 v) := fun _ => rfl
  have i2 : ∀ v, A₂.1 (ContinuousLinearEquiv.refl ℝ X₂ v) = ContinuousLinearEquiv.refl ℝ Y₂ (A₂.1 v) := fun _ => rfl
  have iK : ∀ v, (zK K).1 (ContinuousLinearEquiv.refl ℝ K v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK K).1 v) := fun _ => rfl
  have a2 : ∀ v, (prodOp (zK K) (prodOp (prodOp (zK K) A₁) A₂)).1 (ContinuousLinearEquiv.prodAssoc ℝ K (K × X₁) X₂ v) = ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} (PUnit.{1} × Y₁) Y₂ ((prodOp (prodOp (zK K) (prodOp (zK K) A₁)) A₂).1 v) := fun _ => rfl
  have a3 : ∀ v, (prodOp (zK K) (prodOp A₁ A₂)).1 (ContinuousLinearEquiv.prodAssoc ℝ K X₁ X₂ v) = ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} Y₁ Y₂ ((prodOp (prodOp (zK K) A₁) A₂).1 v) := fun _ => rfl
  have b1 : ∀ v, (prodOp (prodOp (zK K) (prodOp (zK K) A₁)) A₂).1 ((ContinuousLinearEquiv.prodComm ℝ (K × X₁) K).prodCongr (ContinuousLinearEquiv.refl ℝ X₂) v) = (ContinuousLinearEquiv.prodComm ℝ (PUnit.{1} × Y₁) PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ Y₂) ((prodOp (prodOp (prodOp (zK K) A₁) (zK K)) A₂).1 v) := fun _ => rfl
  have b2 : ∀ v, (prodOp (zK K) (prodOp (prodOp (zK K) A₁) A₂)).1 (((ContinuousLinearEquiv.prodComm ℝ (K × X₁) K).prodCongr (ContinuousLinearEquiv.refl ℝ X₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ K (K × X₁) X₂) v) = ((ContinuousLinearEquiv.prodComm ℝ (PUnit.{1} × Y₁) PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ Y₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} (PUnit.{1} × Y₁) Y₂) ((prodOp (prodOp (prodOp (zK K) A₁) (zK K)) A₂).1 v) := fun _ => rfl
  have b3 : ∀ v, (prodOp (zK K) (prodOp (zK K) (prodOp A₁ A₂))).1 ((ContinuousLinearEquiv.refl ℝ K).prodCongr (ContinuousLinearEquiv.prodAssoc ℝ K X₁ X₂) v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} Y₁ Y₂) ((prodOp (zK K) (prodOp (prodOp (zK K) A₁) A₂)).1 v) := fun _ => rfl
  have b4 : ∀ v, (prodOp (zK K) (prodOp (zK K) (prodOp A₁ A₂))).1 ((((ContinuousLinearEquiv.prodComm ℝ (K × X₁) K).prodCongr (ContinuousLinearEquiv.refl ℝ X₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ K (K × X₁) X₂)).trans ((ContinuousLinearEquiv.refl ℝ K).prodCongr (ContinuousLinearEquiv.prodAssoc ℝ K X₁ X₂)) v) =
      (((ContinuousLinearEquiv.prodComm ℝ (PUnit.{1} × Y₁) PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ Y₂)).trans (ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} (PUnit.{1} × Y₁) Y₂)).trans ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} Y₁ Y₂)) ((prodOp (prodOp (prodOp (zK K) A₁) (zK K)) A₂).1 v) := fun _ => rfl
  have b5 : ∀ v, (prodOp (zK K) (prodOp (zK K) (prodOp A₁ A₂))).1 (((ContinuousLinearEquiv.prodAssoc ℝ (K × X₁) K X₂).trans (frontE X₁ X₂ K)) v) = ((ContinuousLinearEquiv.prodAssoc ℝ (PUnit.{1} × Y₁) PUnit.{1} Y₂).trans (frontE Y₁ Y₂ PUnit.{1})) ((prodOp (prodOp (prodOp (zK K) A₁) (zK K)) A₂).1 v) := fun _ => rfl
  rw [← sumRay_assoc a1 (sumRay κ₁ r₁) κ₂ r₂]
  refine (conjOr_conjOr _ _ a1 _ _ (front_intertwines A₁ A₂) b5 _).trans ((conjOr_congr (fun _ => rfl) (fun _ => rfl) _ b4 _).trans ?_)
  rw [← conjOr_conjOr _ _ b2 _ _ b3 b4, ← conjOr_conjOr _ _ b1 _ _ a2 b2, conj_sumRay _ _ c1 _ _ i2 b1, sumRay_swap c1, conjOr_refl, sumRay_sgn_left, conjOr_sgn, conjOr_sgn, sumRay_assoc a2, conj_sumRay _ _ iK _ _ a3 b3, conjOr_refl, sumRay_assoc a3, par_zK, mul_comm]

variable (K) in
/-- `(y, (x, w)) ↦ (y, (x + c y, w))`. -/
def shearE₂ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℝ) : (K × (K × X)) ≃L[ℝ] (K × (K × X)) :=
  let y := ContinuousLinearMap.fst ℝ K (K × X)
  let x := ContinuousLinearMap.fst ℝ K X ∘L ContinuousLinearMap.snd ℝ K (K × X)
  let w := ContinuousLinearMap.snd ℝ K X ∘L ContinuousLinearMap.snd ℝ K (K × X)
  ContinuousLinearEquiv.equivOfInverse (y.prod ((x + c • y).prod w)) (y.prod ((x - c • y).prod w)) (fun v => Prod.ext rfl (Prod.ext (add_sub_cancel_right v.2.1 (c • v.1)) rfl)) (fun v => Prod.ext rfl (Prod.ext (sub_add_cancel v.2.1 (c • v.1)) rfl))

theorem near_shear₂ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : FredholmOp X Y) (c : ℝ) :
    Near (shearE₂ K X c) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × (PUnit.{1} × Y))) (prodOp (zK K) (prodOp (zK K) T)) (prodOp (zK K) (prodOp (zK K) T)) := near_of_eq fun _ => rfl

theorem glue_shear₂ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : FredholmOp X Y) (c : ℝ) (q : Or (prodOp (zK K) (prodOp (zK K) T))) : glue (near_shear₂ T c) q = q := by
  have hc : Continuous fun s : I => (s : ℝ) * c := continuous_subtype_val.mul continuous_const
  have c1 : Continuous fun t : ℝ => (shearE₂ K X t : (K × (K × X)) →L[ℝ] (K × (K × X))) := continuous_prodL continuous_const (continuous_prodL (continuous_const.add (continuous_id.smul continuous_const)) continuous_const)
  have c2 : Continuous fun t : ℝ => ((shearE₂ K X t).symm : (K × (K × X)) →L[ℝ] (K × (K × X))) := continuous_prodL continuous_const (continuous_prodL (continuous_const.sub (continuous_id.smul continuous_const)) continuous_const)
  have h1 := glue_eq_of_path (T := prodOp (zK K) (prodOp (zK K) T)) (S := prodOp (zK K) (prodOp (zK K) T)) (fun s : I => shearE₂ K X ((s : ℝ) * c)) (fun _ => ContinuousLinearEquiv.refl ℝ (PUnit.{1} × (PUnit.{1} × Y))) (c1.comp hc) continuous_const (c2.comp hc) (fun s => near_shear₂ T _) q
  refine (glue_congr _ _ (fun v => ?_) (fun _ => rfl) _).trans (h1.symm.trans ((glue_congr _ (near_id _) (fun v => ?_) (fun _ => rfl) _).trans (glue_refl _ q)))
  · change _ = shearE₂ K X (1 * c) v; rw [one_mul]
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    change v.2.1 + ((0 : ℝ) * c) • v.1 = v.2.1
    rw [zero_mul, zero_smul, add_zero]

variable (X₁ X₂ K) in
/-- `((x, p), (y, q)) ↦ (y, (x - y, (p, q)))`: `x`, `y` are the coordinates of the shifts of the upper and of the lower floor, `y` the coordinate of the common shift, `x - y` the coordinate of the shift of the upper floor. -/
def stackE : ((K × X₁) × (K × X₂)) ≃L[ℝ] (K × (K × (X₁ × X₂))) := (frontE X₁ X₂ K).trans (shearE₂ K (X₁ × X₂) (-1))

theorem stackE_apply (v : (K × X₁) × (K × X₂)) : stackE X₁ X₂ K v = (v.2.1, (v.1.1 - v.2.1, (v.1.2, v.2.2))) := Prod.ext rfl (Prod.ext (by
  change v.1.1 + (-1 : ℝ) • v.2.1 = v.1.1 - v.2.1; module) rfl)

theorem stack_intertwines (A₁ : FredholmOp X₁ Y₁) (A₂ : FredholmOp X₂ Y₂) (v : (K × X₁) × (K × X₂)) : (prodOp (zK K) (prodOp (zK K) (prodOp A₁ A₂))).1 (stackE X₁ X₂ K v) = frontE Y₁ Y₂ PUnit.{1} ((prodOp (prodOp (zK K) A₁) (prodOp (zK K) A₂)).1 v) := rfl

/-- **The sign of the shifts at two floors.** `D_u = K ⊕ L_u`, `D_v = K ⊕ L_v`, `K` the shifts (`K = ℝ`). With the common shift first and then the shift of the upper floor, which is the outward direction,
`o(D_u) ⊕ o(D_v) = (-1)^{dim K · ind D_u} ε_a ⊕ (ε_h ⊕ (o(L_u) ⊕ o(L_v)))`. -/
theorem conjOr_stack (r₁ : Or A₁) (r₂ : Or A₂) (κ₁ κ₂ : Or (zK K)) :
    conjOr (stackE X₁ X₂ K) (frontE Y₁ Y₂ PUnit.{1}) (stack_intertwines A₁ A₂) (sumRay (sumRay κ₁ r₁) (sumRay κ₂ r₂)) = sgn (finrank ℝ K * par (prodOp (zK K) A₁)) (sumRay κ₂ (sumRay κ₁ (sumRay r₁ r₂))) := by
  have p := near_of_eq (front_intertwines (K := K) A₁ A₂)
  rw [← conjOr_front, ← glue_eq_conjOr p, ← glue_shear₂ (prodOp A₁ A₂) (-1) (glue p _), glue_glue _ _ (p.trans (near_shear₂ (prodOp A₁ A₂) (-1))), ← glue_eq_conjOr (near_of_eq (stack_intertwines A₁ A₂))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-- The same for `K = ℝ`: the sign is `(-1)^{ind D_u} = (-1)^{ind L_u + 1}`. -/
theorem conjOr_stack_real (r₁ : Or A₁) (r₂ : Or A₂) (ε : Or (zK ℝ)) :
    conjOr (stackE X₁ X₂ ℝ) (frontE Y₁ Y₂ PUnit.{1}) (stack_intertwines A₁ A₂) (sumRay (sumRay ε r₁) (sumRay ε r₂)) = sgn (par A₁ + 1) (sumRay ε (sumRay ε (sumRay r₁ r₂))) := by
  rw [conjOr_stack, finrank_self, one_mul, par_sum, par_zK, finrank_self, add_comm]

end SFT.Orientation

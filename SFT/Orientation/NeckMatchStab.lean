import SFT.Orientation.StabSplit
import SFT.Orientation.FiniteOrder
import SFT.Orientation.PathGlue
import SFT.Orientation.FloorTransit
import SFT.Orientation.MatchConst

/-!
# Stabilizations and subspaces of finite codimension

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `E ≃ G × N`, `N` of finite dimension, and let `T₀` be the restriction of `T : E → F` to `G`. The data `(c, π)` of a stabilization for `T₀` give the data `(c, (π, pr_N))` for `T`: the columns are the same, and the coordinates in `N` are added to the conditions.

* **`Stab.good_extK`**: `(c, (π, pr_N))` stabilizes `T` if and only if `(c, π)` stabilizes `T₀`. The values of `T` on the complement `N` do not enter.
* `cutOr κ`: the orientation `r ⊕ κ` of `T` for an orientation `r` of `T₀` and `κ` of `N`. **`Stab.read_extK`**: its reading is `condOr κ` of the reading of `r`, a map which does not depend on `T`.
* **`Stab.read_mapK`**, `Stab.read_mapK_of_det`: a change of the conditions by an isomorphism `U`; the reading does not change if `det U > 0`.
* `triK`: the block triangular `U`. **`det_triK_pos`**: the sign of its determinant is the one of the diagonal block.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## 1. The exchange of the summands in the middle -/

section Four

variable {E₁ E₂ E₃ E₄ F₁ F₂ F₃ F₄ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [CompleteSpace E₄]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃] [NormedAddCommGroup F₄] [NormedSpace ℝ F₄] [CompleteSpace F₄]

/-- **`(r₁ ⊕ r₂) ⊕ (r₃ ⊕ r₄) = (-1)^{ind T₂ · ind T₃} (r₁ ⊕ r₃) ⊕ (r₂ ⊕ r₄)`.** -/
theorem conjOr_middle {T₁ : FredholmOp E₁ F₁} {T₂ : FredholmOp E₂ F₂} {T₃ : FredholmOp E₃ F₃} {T₄ : FredholmOp E₄ F₄}
    (h : ∀ v, (prodOp (prodOp T₁ T₃) (prodOp T₂ T₄)).1 (ContinuousLinearEquiv.prodProdProdComm ℝ E₁ E₂ E₃ E₄ v) = ContinuousLinearEquiv.prodProdProdComm ℝ F₁ F₂ F₃ F₄ ((prodOp (prodOp T₁ T₂) (prodOp T₃ T₄)).1 v)) (r₁ : Or T₁) (r₂ : Or T₂) (r₃ : Or T₃) (r₄ : Or T₄) :
    conjOr _ _ h (sumRay (sumRay r₁ r₂) (sumRay r₃ r₄)) = sgn (par T₂ * par T₃) (sumRay (sumRay r₁ r₃) (sumRay r₂ r₄)) := by
  have a1 : ∀ v, (prodOp (prodOp T₁ T₂) (prodOp T₃ T₄)).1 (ContinuousLinearEquiv.prodAssoc ℝ (E₁ × E₂) E₃ E₄ v) = ContinuousLinearEquiv.prodAssoc ℝ (F₁ × F₂) F₃ F₄ ((prodOp (prodOp (prodOp T₁ T₂) T₃) T₄).1 v) := fun _ => rfl
  have a2 : ∀ v, (prodOp (prodOp T₁ T₃) (prodOp T₂ T₄)).1 (ContinuousLinearEquiv.prodAssoc ℝ (E₁ × E₃) E₂ E₄ v) = ContinuousLinearEquiv.prodAssoc ℝ (F₁ × F₃) F₂ F₄ ((prodOp (prodOp (prodOp T₁ T₃) T₂) T₄).1 v) := fun _ => rfl
  have p : ∀ v, (prodOp (prodOp T₁ T₃) T₂).1 (permE E₁ E₂ E₃ v) = permE F₁ F₂ F₃ ((prodOp (prodOp T₁ T₂) T₃).1 v) := fun _ => rfl
  have j : ∀ v, T₄.1 (ContinuousLinearEquiv.refl ℝ E₄ v) = ContinuousLinearEquiv.refl ℝ F₄ (T₄.1 v) := fun _ => rfl
  have p2 : ∀ v, (prodOp (prodOp (prodOp T₁ T₃) T₂) T₄).1 ((permE E₁ E₂ E₃).prodCongr (ContinuousLinearEquiv.refl ℝ E₄) v) = (permE F₁ F₂ F₃).prodCongr (ContinuousLinearEquiv.refl ℝ F₄) ((prodOp (prodOp (prodOp T₁ T₂) T₃) T₄).1 v) := fun _ => rfl
  have h2 := conj_sumRay _ _ p _ _ j p2 (sumRay (sumRay r₁ r₂) r₃) r₄
  rw [conjOr_perm, conjOr_refl, sumRay_sgn_left] at h2
  have h3 := congrArg (conjOr _ _ a2) h2
  rw [conjOr_sgn, sumRay_assoc a2] at h3
  rw [← h3, ← sumRay_assoc a1, conjOr_conjOr _ _ a1 _ _ h (fun _ => rfl), conjOr_conjOr _ _ p2 _ _ a2 (fun _ => rfl)]
  exact conjOr_congr (fun _ => rfl) (fun _ => rfl) _ _ _

end Four

variable {E F G C K K' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K'] [CompleteSpace K']
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N]

/-! ## 2. A change of the conditions -/

/-- An isomorphism `U` with positive determinant keeps the orientations of `0 : C → K`. -/
theorem conjOr_zeroCK_of_det (U : K ≃L[ℝ] K) (hU : 0 < LinearMap.det (U : K →ₗ[ℝ] K)) (e : ∀ v, (zeroCK C K).1 (ContinuousLinearEquiv.refl ℝ C v) = U ((zeroCK C K).1 v)) (q : Or (zeroCK C K)) : conjOr (ContinuousLinearEquiv.refl ℝ C) U e q = q := by
  refine (conjOr_self (m := 0) e ?_ q).trans (sgn_of_even Even.zero q)
  have h1 : (conjKerEquiv (ContinuousLinearEquiv.refl ℝ C) U e : Ker (zeroCK C K) →ₗ[ℝ] Ker (zeroCK C K)) = LinearMap.id := LinearMap.ext fun x => Subtype.ext rfl
  have h0 : LinearMap.range ((zeroCK C K).1 : C →ₗ[ℝ] K) = ⊥ := LinearMap.range_eq_bot.2 rfl
  let Q : K ≃ₗ[ℝ] Coker (zeroCK C K) := (Submodule.quotEquivOfEqBot _ h0).symm
  have h2 : (conjCokerEquiv (ContinuousLinearEquiv.refl ℝ C) U e : Coker (zeroCK C K) →ₗ[ℝ] Coker (zeroCK C K)) = (Q : K →ₗ[ℝ] Coker (zeroCK C K)) ∘ₗ (U : K →ₗ[ℝ] K) ∘ₗ (Q.symm : Coker (zeroCK C K) →ₗ[ℝ] K) := LinearMap.ext fun x => by
    obtain ⟨k, rfl⟩ := Q.surjective x
    change _ = Q (U (Q.symm (Q k)))
    rw [Q.symm_apply_apply]; rfl
  rw [h1, h2, LinearMap.det_id, LinearMap.det_conj, pow_zero, one_mul, one_mul]
  exact hU

namespace Stab

variable {𝒮 : Stab E F C K} {T : FredholmOp E F}

/-- The conditions `U ∘ π`. -/
def mapK (𝒮 : Stab E F C K) (U : K ≃L[ℝ] K') : Stab E F C K' := ⟨𝒮.c, (U : K →L[ℝ] K') ∘L 𝒮.π⟩

theorem op_mapK (U : K ≃L[ℝ] K') (T : FredholmOp E F) (v : E × C) : ((𝒮.mapK U).op T).1 v = (ContinuousLinearEquiv.refl ℝ F).prodCongr U ((𝒮.op T).1 v) := rfl

theorem good_mapK (U : K ≃L[ℝ] K') : (𝒮.mapK U).Good T ↔ 𝒮.Good T := by
  have h : ⇑((𝒮.mapK U).op T).1 = (ContinuousLinearEquiv.refl ℝ F).prodCongr U ∘ ⇑(𝒮.op T).1 := funext (op_mapK U T)
  change Function.Bijective ⇑((𝒮.mapK U).op T).1 ↔ Function.Bijective ⇑(𝒮.op T).1
  rw [h]; exact Function.Bijective.of_comp_iff' ((ContinuousLinearEquiv.refl ℝ F).prodCongr U).bijective _

/-- **The reading in the conditions `U ∘ π`** is the one in `π`, carried over by `U`. -/
theorem read_mapK (U : K ≃L[ℝ] K') (e : ∀ v, (zeroCK C K').1 (ContinuousLinearEquiv.refl ℝ C v) = U ((zeroCK C K).1 v)) (h : 𝒮.Good T) (h' : (𝒮.mapK U).Good T) (r : Or T) : read h' r = conjOr (ContinuousLinearEquiv.refl ℝ C) U e (read h r) := by
  have i : ∀ v, T.1 (ContinuousLinearEquiv.refl ℝ E v) = ContinuousLinearEquiv.refl ℝ F (T.1 v) := fun _ => rfl
  have e1 : ∀ v, (prodOp T (zeroCK C K')).1 ((ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.refl ℝ C) v) = (ContinuousLinearEquiv.refl ℝ F).prodCongr U ((prodOp T (zeroCK C K)).1 v) := fun v => Prod.ext rfl (e v.2)
  have e2 : ∀ v, ((𝒮.mapK U).op T).1 ((ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.refl ℝ C) v) = (ContinuousLinearEquiv.refl ℝ F).prodCongr U ((𝒮.op T).1 v) := fun _ => rfl
  refine read_eq_of h' ?_
  have h1 := conj_sumRay _ _ i _ _ e e1 r (read h r)
  rw [conjOr_refl] at h1
  rw [← h1, tr_conj _ _ e1 e2 (𝒮.cpt_op T), read_spec, conjOr_unitOr h h']

/-- **The reading does not change if `det U > 0`.** -/
theorem read_mapK_of_det (U : K ≃L[ℝ] K) (hU : 0 < LinearMap.det (U : K →ₗ[ℝ] K)) (h : 𝒮.Good T) (h' : (𝒮.mapK U).Good T) (r : Or T) : read h' r = read h r :=
  (read_mapK U (fun _ => (map_zero U).symm) h h' r).trans (conjOr_zeroCK_of_det U hU _ _)

end Stab

/-- **The block triangular change of the conditions**: `(k, n) ↦ (k + b n, A n)`. -/
def triK (A : N ≃L[ℝ] N) (b : N →L[ℝ] K) : (K × N) ≃L[ℝ] (K × N) := ContinuousLinearEquiv.equivOfInverse
  ((ContinuousLinearMap.fst ℝ K N + b ∘L ContinuousLinearMap.snd ℝ K N).prod ((A : N →L[ℝ] N) ∘L ContinuousLinearMap.snd ℝ K N))
  ((ContinuousLinearMap.fst ℝ K N - b ∘L (A.symm : N →L[ℝ] N) ∘L ContinuousLinearMap.snd ℝ K N).prod ((A.symm : N →L[ℝ] N) ∘L ContinuousLinearMap.snd ℝ K N))
  (fun v => Prod.ext (by change v.1 + b v.2 - b (A.symm (A v.2)) = v.1; rw [A.symm_apply_apply, add_sub_cancel_right]) (A.symm_apply_apply v.2))
  (fun v => Prod.ext (sub_add_cancel v.1 _) (A.apply_symm_apply v.2))

theorem triK_apply (A : N ≃L[ℝ] N) (b : N →L[ℝ] K) (v : K × N) : triK A b v = (v.1 + b v.2, A v.2) := rfl

/-- The determinant of `(k, n) ↦ (k + b n, n)` is positive: this map is a square. -/
theorem det_shear_pos (b : N →L[ℝ] K) : 0 < LinearMap.det (triK (ContinuousLinearEquiv.refl ℝ N) b : (K × N) →ₗ[ℝ] (K × N)) := by
  have h1 : (triK (ContinuousLinearEquiv.refl ℝ N) b : (K × N) →ₗ[ℝ] (K × N)) = (triK (ContinuousLinearEquiv.refl ℝ N) ((2 : ℝ)⁻¹ • b) : (K × N) →ₗ[ℝ] (K × N)) ∘ₗ (triK (ContinuousLinearEquiv.refl ℝ N) ((2 : ℝ)⁻¹ • b) : (K × N) →ₗ[ℝ] (K × N)) := LinearMap.ext fun v => by
    refine Prod.ext ?_ rfl
    change v.1 + b v.2 = v.1 + (2 : ℝ)⁻¹ • b v.2 + (2 : ℝ)⁻¹ • b v.2
    rw [add_assoc, ← add_smul]; norm_num
  rw [h1, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' (triK (ContinuousLinearEquiv.refl ℝ N) ((2 : ℝ)⁻¹ • b)).toLinearEquiv).ne_zero

/-- **The sign of the determinant of the block triangular change** is the one of the diagonal block `A`. -/
theorem det_triK_pos {A : N ≃L[ℝ] N} (hA : 0 < LinearMap.det (A : N →ₗ[ℝ] N)) (b : N →L[ℝ] K) : 0 < LinearMap.det (triK A b : (K × N) →ₗ[ℝ] (K × N)) := by
  have h1 : (triK A b : (K × N) →ₗ[ℝ] (K × N)) = (LinearMap.prodMap LinearMap.id (A : N →ₗ[ℝ] N)) ∘ₗ (triK (ContinuousLinearEquiv.refl ℝ N) b : (K × N) →ₗ[ℝ] (K × N)) := LinearMap.ext fun _ => rfl
  rw [h1, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  exact mul_pos hA (det_shear_pos b)

/-! ## 3. The restriction to a subspace of finite codimension -/

namespace Stab

variable (e : E ≃L[ℝ] (G × N)) {T : FredholmOp E F} {T₀ : FredholmOp G F}

/-- The same columns; the coordinates in `N` are added to the conditions. -/
def extK (𝒮 : Stab G F C K) : Stab E F C (K × N) := ⟨𝒮.c, (𝒮.π.prodMap (ContinuousLinearMap.id ℝ N)) ∘L (e : E →L[ℝ] (G × N))⟩

variable {𝒮 : Stab G F C K}

theorem extK_op_apply (v : E × C) : ((𝒮.extK e).op T).1 v = (T.1 v.1 + 𝒮.c v.2, 𝒮.π (e v.1).1, (e v.1).2) := rfl

variable {e} in
/-- **Goodness is a property of the restriction to `G`**: `(c, (π, pr_N))` stabilizes `T` if and only if `(c, π)` stabilizes `T₀`. -/
theorem good_extK (hT : ∀ x, T.1 (e.symm (x, 0)) = T₀.1 x) : (𝒮.extK e).Good T ↔ 𝒮.Good T₀ := by
  have h0 : ∀ (x : G) (a : C), ((𝒮.extK e).op T).1 (e.symm (x, 0), a) = (T₀.1 x + 𝒮.c a, 𝒮.π x, 0) := fun x a => by
    rw [extK_op_apply, hT, e.apply_symm_apply]
  have h1 : ∀ v : E, (e v).2 = 0 → v = e.symm ((e v).1, 0) := fun v hv => by
    rw [show ((e v).1, (0 : N)) = e v from Prod.ext rfl hv.symm, e.symm_apply_apply]
  constructor
  · intro h
    refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun y => ?_⟩
    · have h2 : ((𝒮.extK e).op T).1 (e.symm (w.1, 0), w.2) = 0 := by
        rw [h0]; exact Prod.ext (congrArg (fun z : F × K => z.1) hw) (Prod.ext (congrArg (fun z : F × K => z.2) hw) rfl)
      have h3 := h.1 (h2.trans (map_zero _).symm)
      have h4 : e.symm (w.1, 0) = 0 := congrArg Prod.fst h3
      exact Prod.ext (congrArg (fun z : G × N => z.1) (e.symm.injective (h4.trans (map_zero e.symm).symm))) (congrArg (fun z : E × C => z.2) h3)
    · obtain ⟨v, hv⟩ := h.2 (y.1, y.2, 0)
      have h2 : (e v.1).2 = 0 := congrArg (fun w : F × (K × N) => w.2.2) hv
      refine ⟨((e v.1).1, v.2), ?_⟩
      have h3 : ((𝒮.extK e).op T).1 (e.symm ((e v.1).1, 0), v.2) = (y.1, y.2, 0) := by rw [← h1 v.1 h2]; exact hv
      rw [h0] at h3
      exact Prod.ext (congrArg (fun w : F × (K × N) => w.1) h3) (congrArg (fun w : F × (K × N) => w.2.1) h3)
  · intro h
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun y => ?_⟩
    · have h2 : (e v.1).2 = 0 := congrArg (fun w : F × (K × N) => w.2.2) hv
      have h3 : ((𝒮.extK e).op T).1 (e.symm ((e v.1).1, 0), v.2) = 0 := by rw [← h1 v.1 h2]; exact hv
      rw [h0] at h3
      have h4 := h.1 (a₁ := ((e v.1).1, v.2)) (a₂ := 0) ((Prod.ext (congrArg (fun w : F × (K × N) => w.1) h3) (congrArg (fun w : F × (K × N) => w.2.1) h3) : (𝒮.op T₀).1 ((e v.1).1, v.2) = 0).trans (map_zero _).symm)
      have h5 : (e v.1).1 = 0 := congrArg Prod.fst h4
      refine Prod.ext ?_ (congrArg (fun z : G × C => z.2) h4)
      rw [h1 v.1 h2, h5]; exact map_zero e.symm
    · obtain ⟨w, hw⟩ := h.2 (y.1 - T.1 (e.symm (0, y.2.2)), y.2.1)
      have h2 : ((e.symm (w.1, 0) + e.symm (0, y.2.2) : E), w.2) = (e.symm (w.1, 0), w.2) + (e.symm (0, y.2.2), 0) := Prod.ext rfl (add_zero _).symm
      refine ⟨(e.symm (w.1, 0) + e.symm (0, y.2.2), w.2), ?_⟩
      rw [h2, map_add, h0, extK_op_apply, e.apply_symm_apply]
      have h3 : T₀.1 w.1 + 𝒮.c w.2 = y.1 - T.1 (e.symm (0, y.2.2)) := congrArg Prod.fst hw
      have h4 : 𝒮.π w.1 = y.2.1 := congrArg Prod.snd hw
      refine Prod.ext ?_ (Prod.ext ?_ (zero_add _))
      · change T₀.1 w.1 + 𝒮.c w.2 + (T.1 (e.symm (0, y.2.2)) + 𝒮.c 0) = y.1
        rw [h3, map_zero, add_zero, sub_add_cancel]
      · change 𝒮.π w.1 + 𝒮.π 0 = y.2.1
        rw [h4, map_zero, add_zero]

end Stab

variable (e : E ≃L[ℝ] (G × N)) {T : FredholmOp E F} {T₀ : FredholmOp G F}

variable {e} in
/-- `T₀ ⊕ 0` is `T` up to an operator of finite rank. -/
theorem near_ker (hT : ∀ x, T.1 (e.symm (x, 0)) = T₀.1 x) : Near e.symm (unitE F) (prodOp T₀ (zK N)) T := by
  refine near_of_isCompact (isCompactOperator_of_ker _ (LinearMap.snd ℝ G N) fun v hv => ?_)
  have hv' : v = (v.1, 0) := Prod.ext rfl hv
  change T.1 (e.symm v) - T₀.1 v.1 = 0
  rw [hv', hT, sub_self]

variable {e} in
/-- **The orientation `r ⊕ κ` of `T`**, for an orientation `r` of the restriction to `G` and an orientation `κ` of `N`. -/
def cutOr (hT : ∀ x, T.1 (e.symm (x, 0)) = T₀.1 x) (κ : Or (zK N)) (r : Or T₀) : Or T := glue (near_ker hT) (sumRay r κ)

/-- The identity of `N` as the stabilization of `N → 0`. -/
def idStab (N : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] : Stab N PUnit.{1} PUnit.{1} N := ⟨0, ContinuousLinearMap.id ℝ N⟩

theorem idStab_good : (idStab N).Good (zK N) := ⟨fun _ _ h => Prod.ext (congrArg Prod.snd h) rfl, fun y => ⟨(y.2, PUnit.unit), rfl⟩⟩

/-- `(c, *) ↦ c` on the domains. -/
theorem condOr_spec (v : C × PUnit.{1}) : (zeroCK C (K × N)).1 (unitE C v) = ContinuousLinearEquiv.refl ℝ (K × N) ((prodOp (zeroCK C K) (zeroCK PUnit.{1} N)).1 v) := rfl

/-- **The reading of `r ⊕ κ` from the reading of `r`**: `q ↦ (-1)^{dim N (dim C + dim K)} q ⊕ κ*`, where `κ ⊕ κ*` is `1 ⊗ 1*` for the identity of `N`. -/
def condOr (κ : Or (zK N)) (q : Or (zeroCK C K)) : Or (zeroCK C (K × N)) := sgn (par (zeroCK C K) * finrank ℝ N) (conjOr (unitE C) (ContinuousLinearEquiv.refl ℝ (K × N)) condOr_spec (sumRay q (Stab.read idStab_good κ)))

theorem condOr_sgn (κ : Or (zK N)) (n : ℕ) (q : Or (zeroCK C K)) : condOr κ (sgn n q) = sgn n (condOr κ q) := by
  rw [condOr, condOr, sumRay_sgn_left, conjOr_sgn, sgn_sgn, sgn_sgn, add_comm]

theorem condOr_injective (κ : Or (zK N)) : Function.Injective (condOr (C := C) (K := K) κ) := fun a b h => by
  rcases eq_or_eq_sgn b a with h1 | h1
  · exact h1
  · rw [h1, condOr_sgn] at h; exact absurd h (sgn_one_ne _)

variable {e} in
/-- **The reading of `r ⊕ κ`** in the data `(c, (π, pr_N))` is `condOr κ` of the reading of `r` in `(c, π)`; `condOr κ` does not depend on the operators. -/
theorem Stab.read_extK {𝒮 : Stab G F C K} (hT : ∀ x, T.1 (e.symm (x, 0)) = T₀.1 x) (κ : Or (zK N)) (h : (𝒮.extK e).Good T) (h₀ : 𝒮.Good T₀) (r : Or T₀) : read h (cutOr hT κ r) = condOr κ (read h₀ r) := by
  -- the operator which is `0` on the complement
  let T' : FredholmOp E F := conjOp e.symm (unitE F) (prodOp T₀ (zK N))
  have hT'v : ∀ v, T'.1 v = T₀.1 (e v).1 := fun _ => rfl
  have hT' : ∀ x, T'.1 (e.symm (x, 0)) = T₀.1 x := fun x => by rw [hT'v, e.apply_symm_apply]
  have h' : (𝒮.extK e).Good T' := (Stab.good_extK hT').2 h₀
  have k : Cpt T' T := near_ker hT
  have hk : IsCompactOperator (T.1 - T'.1) := k
  let S : I → FredholmOp E F := fun t => ⟨T'.1 + (t : ℝ) • (T.1 - T'.1), isFredholm_add_isCompactOperator T'.2 (hk.smul (t : ℝ))⟩
  have s0 : S 0 = T' := Subtype.ext (by change _ + (0 : ℝ) • _ = _; rw [zero_smul, add_zero])
  have s1 : S 1 = T := Subtype.ext (by change _ + (1 : ℝ) • _ = _; rw [one_smul, add_sub_cancel])
  have sg : ∀ t, (𝒮.extK e).Good (S t) := fun t => (Stab.good_extK (fun x => by
    change T'.1 _ + (t : ℝ) • (T.1 _ - T'.1 _) = _
    rw [hT, hT', sub_self, smul_zero, add_zero])).2 h₀
  have u : UnitTr ((𝒮.extK e).op T') ((𝒮.extK e).op T) := by
    have hc : ∀ t, Cpt (S 0) (S t) := fun t => by
      rw [s0]
      have : (S t).1 - T'.1 = (t : ℝ) • (T.1 - T'.1) := add_sub_cancel_left _ _
      unfold Cpt; rw [this]; exact hk.smul (t : ℝ)
    have := UnitTr.of_path (fun t => (𝒮.extK e).op (S t)) (Stab.continuous_op.comp (Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.smul continuous_const)) _)) sg fun t => Stab.cpt_op_op (hc t)
    rwa [s0, s1] at this
  have e1 : read h (cutOr hT κ r) = read h' (conjOr e.symm (unitE F) (conjOp_spec _ _ _) (sumRay r κ)) := by
    change read h (tr k _) = _
    rw [← Stab.move_eq_tr k u h' h, Stab.read_move]
  rw [e1]
  refine read_eq_of h' ?_
  -- the sum of the two stabilized operators
  let Z : ((G × C) × (N × PUnit.{1})) ≃L[ℝ] (E × C) := (ContinuousLinearEquiv.prodProdProdComm ℝ G C N PUnit.{1}).trans (e.symm.prodCongr (unitE C))
  let Z' : ((F × K) × (PUnit.{1} × N)) ≃L[ℝ] (F × (K × N)) := (ContinuousLinearEquiv.prodProdProdComm ℝ F K PUnit.{1} N).trans ((unitE F).prodCongr (ContinuousLinearEquiv.refl ℝ (K × N)))
  have z1 : ∀ v, ((𝒮.extK e).op T').1 (Z v) = Z' ((prodOp (𝒮.op T₀) ((idStab N).op (zK N))).1 v) := fun v => by
    change ((𝒮.extK e).op T').1 (e.symm (v.1.1, v.2.1), v.1.2) = (T₀.1 v.1.1 + 𝒮.c v.1.2, 𝒮.π v.1.1, v.2.1)
    rw [Stab.extK_op_apply, hT'v, e.apply_symm_apply]
  have z2 : ∀ v, (prodOp (prodOp T₀ (zK N)) (prodOp (zeroCK C K) (zeroCK PUnit.{1} N))).1 (ContinuousLinearEquiv.prodProdProdComm ℝ G C N PUnit.{1} v) = ContinuousLinearEquiv.prodProdProdComm ℝ F K PUnit.{1} N ((prodOp (prodOp T₀ (zeroCK C K)) (prodOp (zK N) (zeroCK PUnit.{1} N))).1 v) := fun _ => rfl
  have z3 : ∀ v, (prodOp T' (zeroCK C (K × N))).1 (e.symm.prodCongr (unitE C) v) = (unitE F).prodCongr (ContinuousLinearEquiv.refl ℝ (K × N)) ((prodOp (prodOp T₀ (zK N)) (prodOp (zeroCK C K) (zeroCK PUnit.{1} N))).1 v) := fun v =>
    Prod.ext (conjOp_spec e.symm (unitE F) (prodOp T₀ (zK N)) v.1) rfl
  have z4 : ∀ v, (prodOp T' (zeroCK C (K × N))).1 (Z v) = Z' ((prodOp (prodOp T₀ (zeroCK C K)) (prodOp (zK N) (zeroCK PUnit.{1} N))).1 v) := fun v => (z3 _).trans rfl
  have a1 := conjOr_middle z2 r (read h₀ r) κ (read idStab_good κ)
  have a2 := conj_sumRay _ _ (conjOp_spec e.symm (unitE F) (prodOp T₀ (zK N))) _ _ (condOr_spec (C := C) (K := K) (N := N)) z3 (sumRay r κ) (sumRay (read h₀ r) (read idStab_good κ))
  have a3 : conjOr Z Z' z4 (sumRay (sumRay r (read h₀ r)) (sumRay κ (read idStab_good κ))) = sumRay (conjOr e.symm (unitE F) (conjOp_spec _ _ _) (sumRay r κ)) (condOr κ (read h₀ r)) := by
    rw [← conjOr_conjOr _ _ z2 _ _ z3 z4, a1, conjOr_sgn, a2, condOr, sumRay_sgn_right, par_zK]
  have k₀ : Cpt (prodOp (prodOp T₀ (zeroCK C K)) (prodOp (zK N) (zeroCK PUnit.{1} N))) (prodOp (𝒮.op T₀) ((idStab N).op (zK N))) := (𝒮.cpt_op T₀).sum ((idStab N).cpt_op (zK N))
  have a4 := tr_conj Z Z' z4 z1 k₀ ((𝒮.extK e).cpt_op T') (sumRay (sumRay r (read h₀ r)) (sumRay κ (read idStab_good κ)))
  rw [a3, tr_sum (𝒮.cpt_op T₀) ((idStab N).cpt_op (zK N)), read_spec, read_spec, sumRay_unitOr h₀ idStab_good, conjOr_unitOr (IsIso.sum h₀ idStab_good) h'] at a4
  exact a4

end SFT.Orientation

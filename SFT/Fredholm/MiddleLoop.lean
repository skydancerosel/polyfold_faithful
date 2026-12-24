import SFT.Fredholm.CoefficientBounds
import SFT.Fredholm.NegativeWeight

/-!
# The average over the middle loop of a neck, with values in `ker A`

HWZ, *Applications of Polyfold Theory I*, §4.3: on a neck the constants are controlled by the average `[q]_a` over the
middle loop.  For the operator `A = -J ∂_t - S(t)` at a periodic orbit (Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, §18.3.2) the constants are the elements of `ker A`, and the average becomes the `L²(S¹)`-orthogonal projection
of the loop `q(c, ·)` to `ker A`.  For `S = 0` this is the usual average.

* `cstL`: the maps `κ(t)`, `κ ∈ ker A`, as elements of `H^{k+1,-δ}_0`.
* `midPair e u = ∫ ⟨e(t), u(0,t)⟩ dt` for `u ∈ H^{k+1,-δ}_0` (`midPair_test`, `midPair_cstL`).
* **`midAvg c`** `: H^{k+1,-δ}_c → ker A` with `∫ ⟨e, midAvg c u⟩ dt = ∫ ⟨e(t), u(c,t)⟩ dt` for all `e ∈ ker A`
  (`midAvg_spec`), and `midAvg (κ) = κ` for `κ ∈ ker A` (**`midAvg_cst`**).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-! ### Multiplication operators depend linearly on the coefficient -/

section Coef

variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {A B C : ℝ × ℝ → ℝ}

theorem mulF_add_coef (hA : IsCoef A) (hB : IsCoef B) (hC : IsCoef C) (h : ∀ x, C x = A x + B x) (u : H m hδ) :
    mulF m hδ C hC u = mulF m hδ A hA u + mulF m hδ B hB u := by
  refine H.ext_ae ?_
  rw [map_add]
  filter_upwards [val_mulF hA u, val_mulF hB u, val_mulF hC u,
    Lp.coeFn_add (valCLM m hδ (mulF m hδ A hA u)) (valCLM m hδ (mulF m hδ B hB u))] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3, h]; ring

theorem mulF_smul_coef (c : ℝ) (hA : IsCoef A) (hC : IsCoef C) (h : ∀ x, C x = c * A x) (u : H m hδ) :
    mulF m hδ C hC u = c • mulF m hδ A hA u := by
  refine H.ext_ae ?_
  rw [map_smul]
  filter_upwards [val_mulF hA u, val_mulF hC u, Lp.coeFn_smul c (valCLM m hδ (mulF m hδ A hA u))] with x h1 h3 h4
  rw [h4, Pi.smul_apply, h1, h3, h, smul_eq_mul]; ring

theorem mulF_mulF (hA : IsCoef A) (hB : IsCoef B) (hC : IsCoef C) (h : ∀ x, C x = A x * B x) (u : H m hδ) :
    mulF m hδ A hA (mulF m hδ B hB u) = mulF m hδ C hC u := by
  refine H.ext_ae ?_
  filter_upwards [val_mulF hA (mulF m hδ B hB u), val_mulF hB u, val_mulF hC u] with x h1 h2 h3
  rw [h1, h2, h3, h]; ring

end Coef

/-! ### Loops in `ker A` as functions on the cylinder -/

variable (b) in
/-- The components of `κ(t)`. -/
def kFun (κ : C(S¹, V)) (j : Fin n) (x : ℝ × ℝ) : ℝ := ⟪b j, κ (x.2 : S¹)⟫

theorem isCoef_kFun (hs : IsLoopSmooth S) {κ : C(S¹, V)} (hκ : κ ∈ kerLoops J S) (j : Fin n) :
    IsCoef (kFun b κ j) := by
  refine isCoef_of_t (f := fun t : ℝ => ⟪b j, κ (t : S¹)⟫) ?_ fun t => ?_
  · exact contDiff_const.inner ℝ (IsEigenLoop.contDiff (mem_kerLoops.1 hκ) hs)
  · simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem continuous_loop (κ : C(S¹, V)) : Continuous fun t : ℝ => κ (t : S¹) :=
  κ.continuous.comp continuous_quotient_mk'

theorem continuous_inner_loop (e κ : C(S¹, V)) : Continuous fun t : ℝ => ⟪e (t : S¹), κ (t : S¹)⟫ :=
  (continuous_loop e).inner (continuous_loop κ)

/-- `∑_j e_j κ_j = ⟨e, κ⟩`. -/
theorem sum_kFun (e κ : C(S¹, V)) (x : ℝ × ℝ) :
    ∑ j, kFun b e j x * kFun b κ j x = ⟪e (x.2 : S¹), κ (x.2 : S¹)⟫ := by
  rw [← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun j _ => by rw [kFun, kFun, real_inner_comm]

/-! ### The pairing on `ker A` -/

/-- A loop with `∫ |κ|² = 0` vanishes. -/
theorem loop_eq_zero {κ : C(S¹, V)} (h : ∫ t in Ioc (0 : ℝ) 1, ⟪κ (t : S¹), κ (t : S¹)⟫ = 0) : κ = 0 := by
  have hc := continuous_inner_loop κ κ
  have hnn : ∀ t : ℝ, 0 ≤ ⟪κ (t : S¹), κ (t : S¹)⟫ := fun t => real_inner_self_nonneg
  rw [← intervalIntegral.integral_of_le zero_le_one] at h
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, ⟪κ (t : S¹), κ (t : S¹)⟫ = 0 := fun t ht => by
    by_contra hne
    have hp : 0 < ⟪κ (t : S¹), κ (t : S¹)⟫ := lt_of_le_of_ne (hnn t) (Ne.symm hne)
    exact absurd h (intervalIntegral.integral_pos zero_lt_one hc.continuousOn (fun t _ => hnn t) ⟨t, ht, hp⟩).ne'
  ext x
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, (t : S¹) = x := by
    have h1 := AddCircle.coe_image_Icc_eq (1 : ℝ) 0
    rw [zero_add] at h1
    have h2 : x ∈ ((↑) : ℝ → S¹) '' Icc 0 1 := by rw [h1]; trivial
    obtain ⟨t, ht, h3⟩ := h2
    exact ⟨t, ht, h3⟩
  exact inner_self_eq_zero.1 (hz t ht)

variable (J S) in
/-- `κ ↦ (e ↦ ∫ ⟨e, κ⟩ dt)` on `ker A`. -/
def loopForm : kerLoops J S →ₗ[ℝ] Module.Dual ℝ (kerLoops J S) :=
  LinearMap.mk₂ ℝ (fun κ e : kerLoops J S => ∫ t in Ioc (0 : ℝ) 1, ⟪(e : C(S¹, V)) (t : S¹), (κ : C(S¹, V)) (t : S¹)⟫)
    (fun κ κ' e => by
      rw [← integral_add ((continuous_inner_loop _ _).integrableOn_Ioc) ((continuous_inner_loop _ _).integrableOn_Ioc)]
      simp only [Submodule.coe_add, ContinuousMap.add_apply, inner_add_right])
    (fun c κ e => by
      rw [smul_eq_mul, ← integral_const_mul]
      simp only [Submodule.coe_smul, ContinuousMap.smul_apply, real_inner_smul_right])
    (fun κ e e' => by
      rw [← integral_add ((continuous_inner_loop _ _).integrableOn_Ioc) ((continuous_inner_loop _ _).integrableOn_Ioc)]
      simp only [Submodule.coe_add, ContinuousMap.add_apply, inner_add_left])
    (fun c κ e => by
      rw [smul_eq_mul, ← integral_const_mul]
      simp only [Submodule.coe_smul, ContinuousMap.smul_apply, real_inner_smul_left])

theorem loopForm_apply (κ e : kerLoops J S) : loopForm J S κ e =
    ∫ t in Ioc (0 : ℝ) 1, ⟪(e : C(S¹, V)) (t : S¹), (κ : C(S¹, V)) (t : S¹)⟫ := rfl

theorem loopForm_injective : Injective (loopForm J S) := (injective_iff_map_eq_zero _).2 fun κ h =>
  Subtype.ext (loop_eq_zero (by have := LinearMap.congr_fun h κ; rwa [loopForm_apply] at this))

theorem loopForm_surjective (hS : IsSymm S) : Surjective (loopForm J S) := by
  have := finiteDimensional_kerLoops (J := J) hS
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := kerLoops J S)).symm).1 loopForm_injective

/-! ### The constants and the pairing with the middle loop -/

variable {k : ℕ} {δ : ℝ} {β : ℝ → ℝ}

variable (δ k b) in
/-- The maps `κ(t)`, `κ ∈ ker A`, as elements of `H^{k+1,-δ}_0`. -/
def cstL (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hδ : 0 < δ) : kerLoops J S →ₗ[ℝ] (Fin n → NegW (k + 1) δ 0) where
  toFun κ j := negW_E δ (k + 1) hβ (mulF (k + 1) zle (kFun b κ j) (isCoef_kFun hs κ.2 j) (negPsiH (k + 1) hβ hδ))
  map_add' κ κ' := funext fun j => by
    rw [Pi.add_apply, ← map_add, mulF_add_coef (isCoef_kFun hs κ.2 j) (isCoef_kFun hs κ'.2 j)]
    exact fun x => by simp only [kFun, Submodule.coe_add, ContinuousMap.add_apply, inner_add_right]
  map_smul' c κ := funext fun j => by
    rw [RingHom.id_apply, Pi.smul_apply, ← map_smul, mulF_smul_coef c (isCoef_kFun hs κ.2 j)]
    exact fun x => by simp only [kFun, Submodule.coe_smul, ContinuousMap.smul_apply, real_inner_smul_right]

theorem negW_fun_cstL (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hδ : 0 < δ) (κ : kerLoops J S) (j : Fin n) :
    negW_fun (cstL b k δ hs hβ hδ κ j) =ᵐ[cyl] kFun b κ j := by
  filter_upwards [negW_fun_E (δ := δ) hβ (mulF (k + 1) zle (kFun b κ j) (isCoef_kFun hs κ.2 j)
    (negPsiH (k + 1) hβ hδ)), val_mulF (isCoef_kFun hs κ.2 j) (negPsiH (k + 1) hβ hδ),
    val_negPsiH (m := k + 1) (hβ := hβ) (hδ := hδ)] with x h1 h2 h3
  refine h1.trans ?_
  rw [h2, h3, negPsi]
  have : Real.exp (δ * negH β x.1) * Real.exp (-(δ * negH β x.1)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (kFun b κ j x) * this

variable (δ k b) in
/-- **The pairing with the middle loop** `u ↦ ∫ ⟨e(t), u(0,t)⟩ dt` on `H^{k+1,-δ}_0`, `e ∈ ker A`. -/
def midPair (hs : IsLoopSmooth S) (hβ : IsCutoff β) (e : kerLoops J S) : (Fin n → NegW (k + 1) δ 0) →L[ℝ] ℝ :=
  ∑ j, (trH (Nat.le_add_left 1 k) 0).comp ((mulF (k + 1) zle (kFun b e j) (isCoef_kFun hs e.2 j)).comp
    ((negW_P δ (k + 1) hβ).comp (ContinuousLinearMap.proj j)))

theorem midPair_apply (hs : IsLoopSmooth S) (hβ : IsCutoff β) (e : kerLoops J S) (u : Fin n → NegW (k + 1) δ 0) :
    midPair b k δ hs hβ e u = ∑ j, trH (Nat.le_add_left 1 k) 0
      (mulF (k + 1) zle (kFun b e j) (isCoef_kFun hs e.2 j) (negW_P δ (k + 1) hβ (u j))) := by
  simp [midPair]

theorem midPair_add (hs : IsLoopSmooth S) (hβ : IsCutoff β) (e e' : kerLoops J S) (u : Fin n → NegW (k + 1) δ 0) :
    midPair b k δ hs hβ (e + e') u = midPair b k δ hs hβ e u + midPair b k δ hs hβ e' u := by
  simp only [midPair_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_add, mulF_add_coef (isCoef_kFun hs e.2 j) (isCoef_kFun hs e'.2 j)]
  exact fun x => by simp only [kFun, Submodule.coe_add, ContinuousMap.add_apply, inner_add_right]

theorem midPair_smul (hs : IsLoopSmooth S) (hβ : IsCutoff β) (c : ℝ) (e : kerLoops J S)
    (u : Fin n → NegW (k + 1) δ 0) : midPair b k δ hs hβ (c • e) u = c * midPair b k δ hs hβ e u := by
  simp only [midPair_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, mulF_smul_coef c (isCoef_kFun hs e.2 j)]
  exact fun x => by simp only [kFun, Submodule.coe_smul, ContinuousMap.smul_apply, real_inner_smul_right]

/-- The trace of an element which is given near `s = 0` by a smooth function. -/
theorem trH_of_smooth (hβ : IsCutoff β) {u : H (k + 1) zle} {F : ℝ × ℝ → ℝ} (hF : SmPer F)
    (hu : valCLM (k + 1) zle u =ᵐ[cyl] F) : trH (Nat.le_add_left 1 k) 0 u = ∫ t in Ioc (0 : ℝ) 1, F (0, t) := by
  have hT : IsTest fun x : ℝ × ℝ => bumpN β x.1 * F x := by
    have h := (isTest_of_s (contDiff_bumpN hβ) (R := 3) fun s hs => bumpN_vanish hβ hs).mul_smPer hF
    rwa [show (fun x : ℝ × ℝ => bumpN β x.1 * F x) = fun x => F x * bumpN β x.1 from funext fun x => mul_comm _ _]
  have e := trH_mulHL (Nat.le_add_left 1 k) 0 (mult_bumpN hβ (k + 1)) u
  rw [bumpN_zero hβ, one_mul] at e
  have e2 : mulHL (bumpN β) (mult_bumpN hβ (k + 1)) u = toH (k + 1) zle hT := H.ext_ae (by
    filter_upwards [val_mulHL (bumpN β) (mult_bumpN hβ (k + 1)) u, hu,
      Neck.val_toH (m := k + 1) (hδ := zle) hT] with x h1 h2 h3
    rw [h1, h2, h3])
  rw [← e, e2, trH_toH]
  simp only [bumpN_zero hβ, one_mul]

/-- **On test maps** `midPair` is the integral over the loop `s = 0`. -/
theorem midPair_test (hs : IsLoopSmooth S) (hβ : IsCutoff β) (e : kerLoops J S) (u : Fin n → NegW (k + 1) δ 0)
    {φ : Fin n → ℝ × ℝ → ℝ} (hφ : ∀ j, SmPer (φ j)) (hu : ∀ j, negW_fun (u j) =ᵐ[cyl] φ j) :
    midPair b k δ hs hβ e u = ∑ j, ∫ t in Ioc (0 : ℝ) 1, kFun b e j (0, t) * φ j (0, t) := by
  rw [midPair_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hk := (isCoef_kFun (b := b) hs e.2 j).smPer
  have hF : SmPer fun x : ℝ × ℝ => kFun b e j x * (negPsi δ β x.1 * φ j x) :=
    ⟨hk.1.mul (((contDiff_negPsi hβ).comp contDiff_fst).mul (hφ j).1), fun s t => by
      simp only [hk.2, (hφ j).2]⟩
  rw [trH_of_smooth hβ hF]
  · simp only [negPsi_zero, one_mul]
  · filter_upwards [val_mulF (isCoef_kFun (b := b) hs e.2 j) (negW_P δ (k + 1) hβ (u j)), val_negW_P hβ (u j), hu j]
      with x h1 h2 h3
    rw [h1, h2, h3, negPsi]

/-- `midPair e κ = ∫ ⟨e, κ⟩`. -/
theorem midPair_cstL (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hδ : 0 < δ) (e κ : kerLoops J S) :
    midPair b k δ hs hβ e (cstL b k δ hs hβ hδ κ) = loopForm J S κ e := by
  rw [midPair_test hs hβ e _ (fun j => (isCoef_kFun (b := b) hs κ.2 j).smPer) (negW_fun_cstL hs hβ hδ κ),
    loopForm_apply, ← integral_finsetSum _ fun j _ => ?_]
  · exact integral_congr_ae (ae_of_all _ fun t => sum_kFun (b := b) (e : C(S¹, V)) κ (0, t))
  · have h1 := (isCoef_kFun (b := b) hs e.2 j).smPer.1.continuous
    have h2 := (isCoef_kFun (b := b) hs κ.2 j).smPer.1.continuous
    exact ((h1.mul h2).comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))).integrableOn_Ioc

/-! ### The projection -/

/-- A basis `e_i` of `ker A` and the dual family `X_i`: `∫ ⟨e_j, X_i⟩ = δ_{ij}`. -/
theorem exists_dual_basis (hS : IsSymm S) : ∃ (d : ℕ) (e : Basis (Fin d) ℝ (kerLoops J S)) (X : Fin d → kerLoops J S),
    ∀ i, loopForm J S (X i) = e.coord i := by
  have := finiteDimensional_kerLoops (J := J) hS
  choose X hX using fun i => loopForm_surjective (J := J) hS ((finBasis ℝ (kerLoops J S)).coord i)
  exact ⟨_, finBasis ℝ (kerLoops J S), X, hX⟩

variable (δ k b J) in
/-- **The average over the middle loop** `s = c`: the projection of `u(c, ·)` to `ker A`. -/
def midAvg (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (c : ℝ) :
    (Fin n → NegW (k + 1) δ c) →L[ℝ] kerLoops J S :=
  (∑ i, (midPair b k δ hs hβ ((exists_dual_basis (J := J) hS).choose_spec.choose i)).smulRight
    ((exists_dual_basis (J := J) hS).choose_spec.choose_spec.choose i)).comp (negW_shTi δ (k + 1) n c)

/-- **`∫ ⟨e, midAvg u⟩ dt = ∫ ⟨e(t), u(c,t)⟩ dt`** for all `e ∈ ker A`; the right-hand side is `midPair` of the translate. -/
theorem midAvg_spec (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (c : ℝ) (u : Fin n → NegW (k + 1) δ c)
    (e : kerLoops J S) : loopForm J S (midAvg b J k δ hS hs hβ c u) e =
      midPair b k δ hs hβ e (negW_shTi δ (k + 1) n c u) := by
  set E := (exists_dual_basis (J := J) hS).choose_spec.choose
  set X := (exists_dual_basis (J := J) hS).choose_spec.choose_spec.choose
  have hX : ∀ i, loopForm J S (X i) = E.coord i := (exists_dual_basis (J := J) hS).choose_spec.choose_spec.choose_spec
  set u0 := negW_shTi δ (k + 1) n c u
  have h1 : midAvg b J k δ hS hs hβ c u = ∑ i, midPair b k δ hs hβ (E i) u0 • X i := by
    simp only [midAvg, ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply]; rfl
  let P : kerLoops J S →ₗ[ℝ] ℝ :=
    { toFun := fun e => midPair b k δ hs hβ e u0
      map_add' := fun e e' => midPair_add hs hβ e e' u0
      map_smul' := fun r e => midPair_smul hs hβ r e u0 }
  have h2 : loopForm J S (midAvg b J k δ hS hs hβ c u) = P := by
    rw [h1, map_sum]
    simp only [map_smul, hX]
    refine E.ext fun j => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  exact LinearMap.congr_fun h2 e

theorem midAvg_shift (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (c : ℝ) (u : Fin n → NegW (k + 1) δ 0) :
    midAvg b J k δ hS hs hβ c (negW_shT δ (k + 1) n c u) = midAvg b J k δ hS hs hβ 0 (negW_shT δ (k + 1) n 0 u) := by
  simp only [midAvg, ContinuousLinearMap.comp_apply, negW_shTi_shT]

/-- **`midAvg κ = κ`** for `κ ∈ ker A`, at every centre. -/
theorem midAvg_cst (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hδ : 0 < δ) (c : ℝ) (κ : kerLoops J S) :
    midAvg b J k δ hS hs hβ c (negW_shT δ (k + 1) n c (cstL b k δ hs hβ hδ κ)) = κ :=
  loopForm_injective (LinearMap.ext fun e => by
    rw [midAvg_spec, negW_shTi_shT, midPair_cstL])

end SFT.Fredholm

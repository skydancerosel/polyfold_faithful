import SFT.Fredholm.EndModel
import SFT.Fredholm.NeckPatching
import GWMemoir.SectionSpaces
import GWMemoir.LinearModelFredholm

/-!
# Operators on the cylinder which are patched from models at the ends

`T_p = ∂_s + J ∂_t + Z_p(s,t)`, `p ∈ P`, on `H^{ℓ+1+m,δ_m}(ℝ × S¹, ℝⁿ) → H^{ℓ+m,δ_m}(ℝ × S¹, ℝⁿ)`, `m = 0, 1, 2, …`.

* `scUpN`, `scDnN`: the two sc-Banach spaces; `cylOp`: the family `T_p` of sc-operators.
* `exists_pert_inverse`: the models `D + κ + N`, `N` small in `C^k`, are invertible, with uniform bounds.
* `EndModels`, `EndPatch`: finitely many models and cut-off functions such that `T_p` agrees with the `n`-th model where the `n`-th
  cut-off function does not vanish and `|s| > L`.
* **`EndModels.exists_neckModels`**: these data give `NeckModels` for `T_p` without a core, so that `NeckModels.left`, `NeckModels.right` apply.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight GWMemoir.General

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### Multiplication by a matrix -/

section Mat

variable {n k : ℕ} {δ δ' : ℝ} {hδ : 0 ≤ δ} {hδ' : 0 ≤ δ'}

variable (k hδ) in
/-- `(B u)_i = ∑_l B_{il} u_l`. -/
def mulMat (B : Fin n → Fin n → ℝ × ℝ → ℝ) (hB : IsCoefMat B) : (Fin n → H k hδ) →L[ℝ] (Fin n → H k hδ) :=
  ContinuousLinearMap.pi fun i => ∑ l, (mulF k hδ (B i l) (hB i l)).comp (ContinuousLinearMap.proj l)

theorem mulMat_apply {B : Fin n → Fin n → ℝ × ℝ → ℝ} (hB : IsCoefMat B) (u : Fin n → H k hδ) (i : Fin n) :
    mulMat k hδ B hB u i = ∑ l, mulF k hδ (B i l) (hB i l) (u l) := by simp [mulMat]

theorem norm_mulMat_le {B : Fin n → Fin n → ℝ × ℝ → ℝ} (hB : IsCoefMat B) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i l, CkLe k M (B i l)) : ‖mulMat k hδ B hB‖ ≤ n * (4 ^ k * M) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [mulMat_apply]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _l : Fin n, 4 ^ k * M * ‖u‖ := Finset.sum_le_sum fun l _ =>
        (norm_mulF_le k (hB i l) (h i l) (u l)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u l) (by positivity))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

variable (n k hδ) in
/-- `u ↦ χ(s) u` on tuples. -/
def cutN (χ : ℝ → ℝ) (hχ : ∀ l, Mult l χ) : (Fin n → H k hδ) →L[ℝ] (Fin n → H k hδ) :=
  ContinuousLinearMap.pi fun i => (mulF k hδ _ (isCoef_of_s hχ)).comp (ContinuousLinearMap.proj i)

theorem cutN_apply {χ : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (u : Fin n → H k hδ) (i : Fin n) :
    cutN n k hδ χ hχ u i = mulF k hδ _ (isCoef_of_s hχ) (u i) := rfl

theorem inclH_mulF {A : ℝ × ℝ → ℝ} (hA : IsCoef A) {k' : ℕ} (hk : k ≤ k') (hdd : δ ≤ δ') (u : H k' hδ') :
    inclH hδ hδ' hk hdd (mulF k' hδ' A hA u) = mulF k hδ A hA (inclH hδ hδ' hk hdd u) := by
  refine H.ext_ae ?_
  rw [valCLM_inclH]
  filter_upwards [val_mulF hA u, val_mulF hA (inclH hδ hδ' hk hdd u)] with x h1 h2
  rw [h1, h2, valCLM_inclH]

theorem lowH_eq_inclH (u : H (k + 1) hδ) : lowH k hδ u = inclH hδ hδ (Nat.le_succ k) le_rfl u :=
  valCLM_injective (by rw [val_lowH, valCLM_inclH])

/-- `∂_s + J ∂_t + Z` commutes with the inclusions, the weights included. -/
theorem inclH_dOp {J' : Fin n → Fin n → ℝ} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) (hdd : δ ≤ δ')
    (v : Fin n → H (k + 1 + 1) hδ') (i : Fin n) :
    inclH hδ hδ' (Nat.le_succ k) hdd (dOp (k + 1) hδ' J' Z hZ v i) =
      dOp k hδ J' Z hZ (fun l => inclH hδ hδ' (Nat.le_succ (k + 1)) hdd (v l)) i := by
  have e1 : ∀ u : H (k + 1 + 1) hδ', inclH hδ hδ' (Nat.le_succ k) hdd (dsH (k + 1) hδ' u) =
      dsH k hδ (inclH hδ hδ' (Nat.le_succ (k + 1)) hdd u) := fun u =>
    valCLM_injective ((val_dsH_eq (inclH hδ hδ' (Nat.le_succ (k + 1)) hdd u) u rfl).symm)
  have e2 : ∀ u : H (k + 1 + 1) hδ', inclH hδ hδ' (Nat.le_succ k) hdd (dtH (k + 1) hδ' u) =
      dtH k hδ (inclH hδ hδ' (Nat.le_succ (k + 1)) hdd u) := fun u =>
    valCLM_injective ((val_dtH_eq (inclH hδ hδ' (Nat.le_succ (k + 1)) hdd u) u rfl).symm)
  have e3 : ∀ u : H (k + 1 + 1) hδ', inclH hδ hδ' (Nat.le_succ k) hdd (lowH (k + 1) hδ' u) =
      lowH k hδ (inclH hδ hδ' (Nat.le_succ (k + 1)) hdd u) := fun u =>
    valCLM_injective (by rw [valCLM_inclH, val_lowH, val_lowH, valCLM_inclH])
  simp only [dOp_apply, tOp_apply, map_add, map_sum, map_smul, e1, e2, inclH_mulF, e3]

/-- The matrix of `χ (Z₁ - Z₂) + χ'`. -/
def commMat (χ : ℝ → ℝ) (Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ) (i l : Fin n) (x : ℝ × ℝ) : ℝ :=
  χ x.1 * (Z₁ i l x + -1 * Z₂ i l x) + (if i = l then 1 else 0) * Ds (fun x : ℝ × ℝ => χ x.1) x

theorem isCoef_commMat {χ : ℝ → ℝ} (hχ : ∀ l, Mult l χ) {Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ} (h₁ : IsCoefMat Z₁)
    (h₂ : IsCoefMat Z₂) : IsCoefMat (commMat χ Z₁ Z₂) := fun i l =>
  ((isCoef_of_s hχ).mul ((h₁ i l).add ((IsCoef.const (-1)).mul (h₂ i l)))).add
    ((IsCoef.const _).mul (isCoef_of_s hχ).ds)

/-- **The commutator with a cut-off function**: `(∂_s + J ∂_t + Z₁)(χ u) = χ (∂_s + J ∂_t + Z₂) u + (χ (Z₁ - Z₂) + χ') u`. -/
theorem dOp_cutN {J' : Fin n → Fin n → ℝ} {χ : ℝ → ℝ} (hχ : ∀ l, Mult l χ) {Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ}
    (h₁ : IsCoefMat Z₁) (h₂ : IsCoefMat Z₂) (u : Fin n → H (k + 1) hδ) :
    dOp k hδ J' Z₁ h₁ (cutN n (k + 1) hδ χ hχ u) = cutN n k hδ χ hχ (dOp k hδ J' Z₂ h₂ u) +
      mulMat k hδ _ (isCoef_commMat hχ h₁ h₂) fun l => lowH k hδ (u l) := by
  have h0 : ∀ v : H k hδ, mulF k hδ _ (isCoef_of_s hχ).dt v = 0 := fun v => by
    refine H.ext_ae ?_
    rw [map_zero]
    filter_upwards [val_mulF (isCoef_of_s hχ).dt v, Lp.coeFn_zero ℝ 2 cyl] with x h1 h2
    rw [h1, h2, Dt_fun_s ((hχ 0).smooth.differentiable (by simp))]
    simp
  funext i
  have e : ∀ l, mulF k hδ _ (isCoef_commMat hχ h₁ h₂ i l) (lowH k hδ (u l)) =
      mulF k hδ (Z₁ i l) (h₁ i l) (mulF k hδ _ (isCoef_of_s hχ) (lowH k hδ (u l))) -
        mulF k hδ _ (isCoef_of_s hχ) (mulF k hδ (Z₂ i l) (h₂ i l) (lowH k hδ (u l))) +
          (if i = l then (1 : ℝ) else 0) • mulF k hδ _ (isCoef_of_s hχ).ds (lowH k hδ (u l)) := fun l => by
    refine H.ext_ae ?_
    rw [map_add, map_sub, map_smul]
    set A := mulF k hδ (Z₁ i l) (h₁ i l) (mulF k hδ _ (isCoef_of_s hχ) (lowH k hδ (u l)))
    set B := mulF k hδ _ (isCoef_of_s hχ) (mulF k hδ (Z₂ i l) (h₂ i l) (lowH k hδ (u l)))
    set C := mulF k hδ _ (isCoef_of_s hχ).ds (lowH k hδ (u l))
    filter_upwards [val_mulF (isCoef_commMat hχ h₁ h₂ i l) (lowH k hδ (u l)),
      val_mulF (h₁ i l) (mulF k hδ _ (isCoef_of_s hχ) (lowH k hδ (u l))), val_mulF (isCoef_of_s hχ) (lowH k hδ (u l)),
      val_mulF (isCoef_of_s hχ) (mulF k hδ (Z₂ i l) (h₂ i l) (lowH k hδ (u l))), val_mulF (h₂ i l) (lowH k hδ (u l)),
      val_mulF (isCoef_of_s hχ).ds (lowH k hδ (u l)),
      Lp.coeFn_add (valCLM k hδ A - valCLM k hδ B) ((if i = l then (1 : ℝ) else 0) • valCLM k hδ C),
      Lp.coeFn_sub (valCLM k hδ A) (valCLM k hδ B), Lp.coeFn_smul (if i = l then (1 : ℝ) else 0) (valCLM k hδ C)]
      with x a1 a2 a3 a4 a5 a6 a7 a8 a9
    rw [a7, Pi.add_apply, a8, Pi.sub_apply, a9, Pi.smul_apply, a1, a2, a3, a4, a5, a6, smul_eq_mul, commMat]; ring
  rw [Pi.add_apply, cutN_apply, mulMat_apply]
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  simp only [dOp_apply, tOp_apply, cutN_apply, dsH_mulF, dtH_mulF, h0, add_zero, lowH_mulF, map_add, map_sum, map_smul,
    Finset.sum_add_distrib]
  abel

end Mat

/-! ### Multiplication by a function with compact support raises the weight -/

section Theta

variable {β : ℝ → ℝ}

/-- `θ = 1` for `|s| ≤ L`, `θ = 0` for `|s| ≥ L + 2`. -/
def theta (β : ℝ → ℝ) (L s : ℝ) : ℝ := β (s - L - 1) * β (-s - L - 1)

variable (hβ : IsCutoff β) (L : ℝ)
include hβ

theorem theta_eq_one {s : ℝ} (hs : |s| ≤ L) : theta β L s = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [theta, hβ.one_of_le _ (by linarith), hβ.one_of_le _ (by linarith), one_mul]

theorem theta_eq_zero {s : ℝ} (hs : L + 2 ≤ |s|) : theta β L s = 0 := by
  rcases le_abs.1 hs with h | h
  · rw [theta, hβ.zero_of_ge (by linarith), zero_mul]
  · rw [theta, hβ.zero_of_ge (s := -s - L - 1) (by linarith), mul_zero]

theorem contDiff_theta : ContDiff ℝ ∞ (theta β L) :=
  (hβ.smooth.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).mul
    (hβ.smooth.comp ((contDiff_neg.sub contDiff_const).sub contDiff_const))

theorem hasCompactSupport_theta (i : ℕ) : HasCompactSupport (iteratedDeriv i (theta β L)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(L + 2)) (b := L + 2)) fun s hs => ?_
  have h1 : L + 2 < |s| := by
    by_contra h
    exact hs (abs_le.1 (not_lt.1 h))
  have h2 : theta β L =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h1)] with t ht using theta_eq_zero hβ L ht.le
  rw [h2.iteratedDeriv_eq]
  rcases i with _ | i <;> simp

theorem theta_bound {ρ σ : ℝ → ℝ} (hρ : Continuous ρ) (hσ : Continuous σ) (hσ0 : ∀ s, 0 < σ s) (i : ℕ) :
    ∃ C, ∀ s, |ρ s * iteratedDeriv i (theta β L) s| ≤ C * σ s := by
  have hc : Continuous (iteratedDeriv i (theta β L)) :=
    (contDiff_theta hβ L).continuous_iteratedDeriv i (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := ((hasCompactSupport_theta hβ L i).mul_left (f := fun s => ρ s / σ s)).exists_bound_of_continuous
    ((hρ.div hσ fun s => (hσ0 s).ne').mul hc)
  refine ⟨C, fun s => ?_⟩
  have := hC s
  rw [Pi.mul_apply, Real.norm_eq_abs, div_mul_eq_mul_div, abs_div, abs_of_pos (hσ0 s), div_le_iff₀ (hσ0 s)] at this
  exact this

theorem mult_theta (l : ℕ) : Mult l (theta β L) := by
  refine ⟨contDiff_theta hβ L, ?_⟩
  choose C hC using fun i => theta_bound hβ L (ρ := fun _ => 1) (σ := fun _ => 1) continuous_const continuous_const
    (fun _ => one_pos) i
  refine ⟨∑ i ∈ Finset.range (l + 1), |C i|, fun i hi s => ?_⟩
  have := hC i s
  simp only [one_mul, mul_one] at this
  exact (this.trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega)))

variable {k : ℕ} {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')

theorem memH_theta (u : H k hδ) : MemH k δ' (mulLp _ (isCoef_of_s (mult_theta hβ L)) (valCLM k hδ u)) := fun a b hab => by
  obtain ⟨g, h1, h2⟩ := weighted_mul (m := k) (ρ := fun s => Real.exp (δ' * |s|)) (σ := fun s => Real.exp (δ * |s|))
    (locL_val u) (memLp_wt_val u) (fun p q hpq => by
      obtain ⟨g, h1, h2⟩ := memH_val u p q hpq
      exact ⟨g, locL_of_memLp (memLp_of_weighted hδ h2), h1, h2⟩) (contDiff_theta hβ L) (by fun_prop) (by fun_prop)
    (fun s => Real.exp_pos _) (theta_bound hβ L (by fun_prop) (by fun_prop) fun s => Real.exp_pos _) a b hab
  exact ⟨g, h1.congr_ae (coeFn_mulLp _ _).symm (ae_eq_refl _), h2⟩

variable (k) in
/-- **`u ↦ θ u`, from the weight `δ` to the weight `δ'`.** -/
def raise : H k hδ →L[ℝ] H k hδ' :=
  let A := mulLp _ (isCoef_of_s (mult_theta hβ L))
  let T : H k hδ →ₗ[ℝ] H k hδ' :=
    { toFun := fun u => (⟨A (valCLM k hδ u), memH_theta hβ L hδ u⟩ : Hsub k hδ')
      map_add' := fun u v => valCLM_injective (by
        change A (valCLM k hδ (u + v)) = A (valCLM k hδ u) + A (valCLM k hδ v)
        rw [map_add, map_add])
      map_smul' := fun c u => valCLM_injective (by
        change A (valCLM k hδ (c • u)) = c • A (valCLM k hδ u)
        rw [map_smul, map_smul]) }
  ⟨T, T.continuous_of_seq_closed_graph fun u x y hu hy => by
    apply valCLM_injective
    have h1 := ((valCLM k hδ').continuous.tendsto y).comp hy
    have h2 := ((A.comp (valCLM k hδ)).continuous.tendsto x).comp hu
    exact tendsto_nhds_unique h1 h2⟩

theorem val_raise (u : H k hδ) :
    valCLM k hδ' (raise hβ L k hδ hδ' u) =ᵐ[cyl] fun x => theta β L x.1 * valCLM k hδ u x :=
  coeFn_mulLp (isCoef_of_s (mult_theta hβ L)) _

variable (k) in
/-- `raise` on tuples. -/
def raiseN (n : ℕ) : (Fin n → H k hδ) →L[ℝ] (Fin n → H k hδ') :=
  ContinuousLinearMap.pi fun i => (raise hβ L k hδ hδ').comp (ContinuousLinearMap.proj i)

/-- **A matrix which vanishes for `|s| > L`**: `B u` has every weight. -/
theorem inclH_mulMat_raise {n k' : ℕ} {B : Fin n → Fin n → ℝ × ℝ → ℝ} (hB : IsCoefMat B)
    (h0 : ∀ i l x, L < |x.1| → B i l x = 0) (hk : k ≤ k') (hdd : δ ≤ δ') (u : Fin n → H k' hδ) (i : Fin n) :
    inclH hδ hδ' hk hdd (mulMat k' hδ' B hB (raiseN hβ L k' hδ hδ' n u) i) =
      mulMat k hδ B hB (fun l => inclH hδ hδ hk le_rfl (u l)) i := by
  rw [mulMat_apply, mulMat_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine H.ext_ae ?_
  rw [valCLM_inclH]
  filter_upwards [val_mulF (hB i l) (raiseN hβ L k' hδ hδ' n u l), val_raise hβ L hδ hδ' (u l),
    val_mulF (hB i l) (inclH hδ hδ hk le_rfl (u l))] with x h1 h2 h3
  rw [h1, h3, valCLM_inclH]
  change B i l x * (valCLM k' hδ' (raise hβ L k' hδ hδ' (u l)) x) = _
  rw [h2]
  rcases le_or_gt |x.1| L with h | h
  · rw [theta_eq_one hβ L h, one_mul]
  · rw [h0 i l x h, zero_mul, zero_mul]

end Theta

/-! ### The spaces and the operators -/

section Spaces

variable (n ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `E_m = H^{ℓ+m+1,δ_m}(ℝ × S¹)`: `scCylOff (ℓ+1)`, with the exponents written as `ℓ + m + 1`. -/
def scUp : ScBanach where
  lvl m := H (ℓ + m + 1) (δ_nonneg δ h0 hmono m)
  incl m := inclH _ _ (Nat.le_succ (ℓ + m + 1)) (hmono (Nat.lt_succ_self m)).le
  incl_injective _ := inclH_injective _ _ _ _
  incl_isCompactOperator m := isCompactOperator_inclH _ _ (hmono (Nat.lt_succ_self m))
  dense_smooth m := by
    set E : ScScale := ⟨fun m => H (ℓ + m + 1) (δ_nonneg δ h0 hmono m),
      fun m => inclH _ _ (Nat.le_succ (ℓ + m + 1)) (hmono (Nat.lt_succ_self m)).le, fun _ => inclH_injective _ _ _ _,
      fun m => isCompactOperator_inclH _ _ (hmono (Nat.lt_succ_self m))⟩ with hE
    have hv : ∀ (m : ℕ) (u : E m), H.val (E.toBase m u) = H.val u := fun m => by
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih => exact fun u => by rw [ScScale.toBase_succ, ih]; rfl
    have ht : ∀ {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (m : ℕ),
        E.toBase m (toH (ℓ + m + 1) (δ_nonneg δ h0 hmono m) hφ) = toH (ℓ + 0 + 1) (δ_nonneg δ h0 hmono 0) hφ :=
      fun hφ m => valCLM_injective (hv m _)
    refine (dense_test (ℓ + m + 1) (δ_nonneg δ h0 hmono m)).mono ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact E.mem_smoothLvl_iff.2 fun j => ⟨toH (ℓ + j + 1) (δ_nonneg δ h0 hmono j) hφ, by rw [ht, ht]⟩

/-- `E = (H^{ℓ+m+1,δ_m}(ℝ × S¹, ℝⁿ))_m`. -/
def scUpN : ScBanach := finPiSc fun _ : Fin n => scUp ℓ δ h0 hmono

/-- `F = (H^{ℓ+m,δ_m}(ℝ × S¹, ℝⁿ))_m`. -/
def scDnN : ScBanach := finPiSc fun _ : Fin n => scCylOff ℓ δ h0 hmono

variable {n}

/-- **`∂_s + J ∂_t + Z` as an sc-operator.** -/
def cylOp (J' : Fin n → Fin n → ℝ) (Z : Fin n → Fin n → ℝ × ℝ → ℝ) (hZ : IsCoefMat Z) :
    ScOperator (scUpN n ℓ δ h0 hmono) (scDnN n ℓ δ h0 hmono) where
  lvl m := dOp (ℓ + m) (δ_nonneg δ h0 hmono m) J' Z hZ
  incl_comm m v := funext fun i => inclH_dOp hZ (hmono (Nat.lt_succ_self m)).le v i

end Spaces

/-! ### The models -/

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V}
variable {β : ℝ → ℝ}

/-- **The models `D + κ + N` are invertible**, with uniform bounds, if `N` is small in `C^k`. -/
theorem exists_pert_inverse {S : C(S¹, V →L[ℝ] V)} {δ cm cp : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ a ∈ uIcc (-δ - cm) (δ - cp), -a ∉ specSet (asymOp J S)) (hS : IsSymm S) (hs : IsLoopSmooth S)
    (hβ : IsCutoff β) (k : ℕ) : ∃ ε C : ℝ, 0 < ε ∧ ∀ (N : Fin n → Fin n → ℝ × ℝ → ℝ) (_ : IsCoefMat N)
      (_ : ∀ i l, CkLe k ε (N i l)) (Z : Fin n → Fin n → ℝ × ℝ → ℝ) (hZ : IsCoefMat Z)
      (_ : ∀ i l x, Z i l x = matK b S β cm cp i l x + N i l x),
      ∃ G : (Fin n → H k hδ) →L[ℝ] (Fin n → H (k + 1) hδ), ‖G‖ ≤ C ∧ (∀ x, G (dOp k hδ (matJ b J) Z hZ x) = x) ∧
        ∀ y, dOp k hδ (matJ b J) Z hZ (G y) = y := by
  set E₀ := endIso b k hδ hgap hS hs hβ
  set K := ‖(E₀.symm : (Fin n → H k hδ) →L[ℝ] (Fin n → H (k + 1) hδ))‖
  have hK : 0 ≤ K := norm_nonneg _
  set Q := K * (2 * n * 4 ^ k) + 1 with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨1 / (2 * Q), 2 * K, by positivity, fun N hN hNs Z hZ hZN => ?_⟩
  set B := pOp hδ k (fun _ _ _ => 0) N (fun _ _ => IsCoef.const 0) hN
  have hB : ‖B‖ ≤ 2 * n * 4 ^ k * (1 / (2 * Q)) := norm_pOp_le (by positivity) (fun i l => by
    have := (hNs i l).mono_left (Nat.zero_le k)
    intro a b' hab x
    have e : pD a b' (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
      change Ds^[a] (Dt^[b'] _) = _
      rw [iterate_zero_fun Dt Dt_zero_fun, iterate_zero_fun Ds Ds_zero_fun]
    rw [e, abs_zero]; positivity) hNs
  have hsm : K * ‖B‖ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hB hK).trans ?_
    rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  obtain ⟨G, h1, h2, h3⟩ := exists_inverse_of_small E₀ B hsm
  have e : ∀ x, dOp k hδ (matJ b J) Z hZ x = E₀ x + B x := fun x => funext fun i => by
    rw [dOp_sub_dOp hZ (isCoef_matK hs hβ cm cp) hN hZN x i, Pi.add_apply, pOp_apply]
    have : ∀ v : H k hδ, mulF k hδ (fun _ => 0) (IsCoef.const 0) v = 0 := fun v => by
      refine H.ext_ae ?_
      rw [map_zero]
      filter_upwards [val_mulF (IsCoef.const 0) v, Lp.coeFn_zero ℝ 2 cyl] with x h1 h2
      rw [h1, h2, zero_mul]; rfl
    simp only [this, zero_add]
    rfl
  exact ⟨G, h1, fun x => by rw [e, h2], fun y => by rw [e, h3]⟩

variable (V J) in
/-- **Finitely many models** `∂_s + J ∂_t + S_n(t) + κ_n(s)`, invertible for all the weights `δ_m`. -/
structure EndModels (𝒩 : Type*) (δ : ℕ → ℝ) where
  /-- The loops. -/
  S : 𝒩 → C(S¹, V →L[ℝ] V)
  symm : ∀ i, IsSymm (S i)
  smooth : ∀ i, IsLoopSmooth (S i)
  /-- `κ` for `s ≤ -1`. -/
  cm : 𝒩 → ℝ
  /-- `κ` for `s ≥ 1`. -/
  cp : 𝒩 → ℝ
  gap : ∀ i m, ∀ a ∈ uIcc (-δ m - cm i) (δ m - cp i), -a ∉ specSet (asymOp J (S i))

/-- **Patching data** on the level `k` for the operators `∂_s + J ∂_t + Z_p`: perturbations `N_{n,p}` of the models, `ε`-small in `C^k`,
and cut-off functions `φ_n`, `ψ_n`, `∑ φ_n = 1`, `ψ_n φ_n = φ_n`, such that `Z_p = S_n + κ_n + N_{n,p}` on the support of `φ_n` and `ψ_n` if
`|s| > L`. -/
structure EndPatch {𝒩 : Type*} [Fintype 𝒩] {δ : ℕ → ℝ} (M : EndModels V J 𝒩 δ) (b : OrthonormalBasis (Fin n) ℝ V)
    (β : ℝ → ℝ) {P : Type*} (Z : P → Fin n → Fin n → ℝ × ℝ → ℝ) (k : ℕ) (ε : ℝ) where
  /-- The perturbations of the models. -/
  N : 𝒩 → P → Fin n → Fin n → ℝ × ℝ → ℝ
  isCoef_N : ∀ i p, IsCoefMat (N i p)
  small : ∀ i p j l, CkLe k ε (N i p j l)
  /-- The partition of unity. -/
  φ : 𝒩 → ℝ → ℝ
  /-- The larger cut-off functions. -/
  ψ : 𝒩 → ℝ → ℝ
  mult_φ : ∀ i l, Mult l (φ i)
  mult_ψ : ∀ i l, Mult l (ψ i)
  sum_φ : ∀ s, ∑ i, φ i s = 1
  ψ_φ : ∀ i s, ψ i s * φ i s = φ i s
  /-- The size of the core. -/
  L : ℝ
  eq_φ : ∀ i p j l (x : ℝ × ℝ), L < |x.1| → φ i x.1 * (matK b (M.S i) β (M.cm i) (M.cp i) j l x + N i p j l x - Z p j l x) = 0
  eq_ψ : ∀ i p j l (x : ℝ × ℝ), L < |x.1| → ψ i x.1 * (matK b (M.S i) β (M.cm i) (M.cp i) j l x + N i p j l x - Z p j l x) = 0
  dφ : ∀ i s, L < |s| → deriv (φ i) s = 0
  dψ : ∀ i s, L < |s| → deriv (ψ i) s = 0

theorem CkLe.add' {k : ℕ} {A B : ℝ × ℝ → ℝ} {M M' : ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (h : CkLe k M A)
    (h' : CkLe k M' B) : CkLe k (M + M') fun x => A x + B x := fun a b' hab x => by
  have : pD a b' (fun x => A x + B x) x = pD a b' A x + pD a b' B x :=
    congrFun (pD_add_fun hA hB a b') x
  rw [this]
  exact (abs_add_le _ _).trans (add_le_add (h a b' hab x) (h' a b' hab x))

theorem IsCoefMat.exists_ckLe {A : Fin n → Fin n → ℝ × ℝ → ℝ} (hA : IsCoefMat A) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i l, CkLe k C (A i l) := by
  choose C hC using fun i l => (hA i l).exists_ckLe k
  refine ⟨∑ i, ∑ l, |C i l|, by positivity, fun i l => (hC i l).mono ((le_abs_self _).trans ?_)⟩
  exact (Finset.single_le_sum (f := fun l => |C i l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun i => ∑ l, |C i l|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i))

/-- The commutator matrices are bounded if the coefficients are. -/
theorem exists_commMat_le {χ : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (k : ℕ) (C₁ C₂ : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ) (_ : IsCoefMat Z₁) (_ : IsCoefMat Z₂) (_ : ∀ i l, CkLe k C₁ (Z₁ i l))
      (_ : ∀ i l, CkLe k C₂ (Z₂ i l)) (i l : Fin n), CkLe k C (commMat χ Z₁ Z₂ i l) := by
  have c1 := isCoef_of_s hχ
  obtain ⟨A, hA⟩ := c1.exists_ckLe k
  obtain ⟨A', hA'⟩ := c1.ds.exists_ckLe k
  obtain ⟨O, hO⟩ := (IsCoef.const (-1)).exists_ckLe k
  obtain ⟨D, hD⟩ := (IsCoef.const 1).exists_ckLe k
  obtain ⟨D', hD'⟩ := (IsCoef.const 0).exists_ckLe k
  refine ⟨|2 ^ k * A * (C₁ + 2 ^ k * O * C₂)| + |2 ^ k * max D D' * A'|, by positivity,
    fun Z₁ Z₂ h₁ h₂ b₁ b₂ i l => ?_⟩
  have s1 := (IsCoef.const (-1)).mul (h₂ i l)
  have s2 := (h₁ i l).add s1
  have t1 := hA.mul c1.smPer.1 s2.smPer.1
    ((b₁ i l).add' (h₁ i l).smPer.1 s1.smPer.1 (hO.mul (IsCoef.const (-1)).smPer.1 (h₂ i l).smPer.1 (b₂ i l)))
  have t0 : CkLe k (max D D') fun _ : ℝ × ℝ => (if i = l then (1 : ℝ) else 0) := by
    split_ifs
    · exact hD.mono (le_max_left _ _)
    · exact hD'.mono (le_max_right _ _)
  have t2 := t0.mul (IsCoef.const _).smPer.1 c1.ds.smPer.1 hA'
  exact ((t1.add' (c1.mul s2).smPer.1 ((IsCoef.const _).mul c1.ds).smPer.1 t2)).mono
    (add_le_add (le_abs_self _) (le_abs_self _))

theorem exists_pos_le {𝒩 : Type*} [Fintype 𝒩] {f : 𝒩 → ℝ} (hf : ∀ i, 0 < f i) : ∃ ε, 0 < ε ∧ ∀ i, ε ≤ f i := by
  have h0 : 0 ≤ ∑ i, (f i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hf i)).le
  refine ⟨(1 + ∑ i, (f i)⁻¹)⁻¹, by positivity, fun i => inv_le_of_inv_le₀ (hf i) ?_⟩
  have := Finset.single_le_sum (f := fun i => (f i)⁻¹) (fun i _ => (inv_pos.2 (hf i)).le) (Finset.mem_univ i)
  linarith

theorem cutN_cutN {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {φ ψ : ℝ → ℝ} (hφ : ∀ l, Mult l φ) (hψ : ∀ l, Mult l ψ)
    (h : ∀ s, ψ s * φ s = φ s) (u : Fin n → H k hd) : cutN n k hd ψ hψ (cutN n k hd φ hφ u) = cutN n k hd φ hφ u :=
  funext fun i => by
    refine H.ext_ae ?_
    simp only [cutN_apply]
    filter_upwards [val_mulF (isCoef_of_s hψ) (mulF k hd _ (isCoef_of_s hφ) (u i)), val_mulF (isCoef_of_s hφ) (u i)]
      with x h1 h2
    rw [h1, h2, ← mul_assoc, h]

theorem sum_cutN {𝒩 : Type*} [Fintype 𝒩] {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {φ : 𝒩 → ℝ → ℝ} (hφ : ∀ i l, Mult l (φ i))
    (h : ∀ s, ∑ i, φ i s = 1) (u : Fin n → H k hd) : ∑ i, cutN n k hd (φ i) (hφ i) u = u := funext fun j => by
  refine H.ext_ae ?_
  simp only [Finset.sum_apply, cutN_apply, map_sum]
  filter_upwards [coeFn_sumLp Finset.univ fun i => valCLM k hd (mulF k hd _ (isCoef_of_s (hφ i)) (u j)),
    ae_all_iff.2 fun i => val_mulF (isCoef_of_s (hφ i)) (u j)] with x h1 h2
  rw [h1]
  simp only [h2]
  rw [← Finset.sum_mul, h, one_mul]

section Build

variable {𝒩 : Type*} [Fintype 𝒩] (ℓ : ℕ) {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {P : Type*} [TopologicalSpace P]

/-- **The patching data give the models of `NeckPatching`**, for every level `m`: there is `ε > 0` such that patching data with constant
`ε` for a family `Z_p` which is bounded in `C^{ℓ+m+1}` give `NeckModels` with the cut-off functions `σ = 1`. -/
theorem EndModels.exists_neckModels (M : EndModels V J 𝒩 δ) (b : OrthonormalBasis (Fin n) ℝ V) (hβ : IsCutoff β) (m : ℕ) :
    ∃ ε, 0 < ε ∧ ∀ (Z : P → Fin n → Fin n → ℝ × ℝ → ℝ) (hZ : ∀ p, IsCoefMat (Z p))
      (_ : ∃ C, ∀ p i l, CkLe (ℓ + m + 1) C (Z p i l)) (_ : EndPatch M b β Z (ℓ + m + 1) ε) (p₀ : P),
      Nonempty (NeckModels (fun p => cylOp ℓ δ h0 hmono (matJ b J) (Z p) (hZ p)) p₀ m
        (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _) 𝒩
        (fun _ => scUpN n ℓ δ h0 hmono m) (fun _ => scUpN n ℓ δ h0 hmono (m + 1))
        (fun _ => scDnN n ℓ δ h0 hmono m) fun _ => scDnN n ℓ δ h0 hmono (m + 1)) := by
  classical
  set d := δ m
  set d' := δ (m + 1)
  have hd : 0 ≤ d := δ_nonneg δ h0 hmono m
  have hd' : 0 ≤ d' := δ_nonneg δ h0 hmono (m + 1)
  have hdd : d ≤ d' := (hmono (Nat.lt_succ_self m)).le
  choose ε₁ C₁ e1 h1 using fun i => exists_pert_inverse (b := b) (S := M.S i) hd (M.gap i m) (M.symm i) (M.smooth i) hβ (ℓ + m)
  choose ε₂ C₂ e2 h2 using fun i =>
    exists_pert_inverse (b := b) (S := M.S i) hd' (M.gap i (m + 1)) (M.symm i) (M.smooth i) hβ (ℓ + m + 1)
  obtain ⟨ε, hε, hε'⟩ := exists_pos_le fun i => lt_min (e1 i) (e2 i)
  refine ⟨ε, hε, fun Z hZ ⟨C, hC⟩ D p₀ => ?_⟩
  -- the coefficients of the models
  let Zm : 𝒩 → P → Fin n → Fin n → ℝ × ℝ → ℝ := fun i p j l x => matK b (M.S i) β (M.cm i) (M.cp i) j l x + D.N i p j l x
  have hK := fun i => isCoef_matK (b := b) (M.smooth i) hβ (M.cm i) (M.cp i)
  have hZm : ∀ i p, IsCoefMat (Zm i p) := fun i p j l => (hK i j l).add (D.isCoef_N i p j l)
  choose G gb gl gr using fun i p => h1 i (D.N i p) (D.isCoef_N i p)
    (fun j l => ((D.small i p j l).mono_left (Nat.le_succ _)).mono ((hε' i).trans (min_le_left _ _)))
    (Zm i p) (hZm i p) fun _ _ _ => rfl
  choose G' gb' gl' gr' using fun i p => h2 i (D.N i p) (D.isCoef_N i p)
    (fun j l => (D.small i p j l).mono ((hε' i).trans (min_le_right _ _))) (Zm i p) (hZm i p) fun _ _ _ => rfl
  choose CK _ hCK using fun i => IsCoefMat.exists_ckLe (hK i) (ℓ + m + 1)
  have bZm : ∀ i p j l, CkLe (ℓ + m + 1) (CK i + ε) (Zm i p j l) := fun i p j l =>
    (hCK i j l).add' (hK i j l).smPer.1 (D.isCoef_N i p j l).smPer.1 (D.small i p j l)
  -- the commutators
  have hBa := fun i p => isCoef_commMat (D.mult_φ i) (hZm i p) (hZ p)
  have hBe := fun i p => isCoef_commMat (D.mult_ψ i) (hZ p) (hZm i p)
  have ds : ∀ {χ : ℝ → ℝ}, (∀ l, Mult l χ) → ∀ x : ℝ × ℝ, Ds (fun x : ℝ × ℝ => χ x.1) x = deriv χ x.1 := fun hχ x =>
    congrFun (iterate_Ds_fun_s (hχ 0).smooth 1) x |>.trans (by rw [iteratedDeriv_one])
  have za : ∀ i p j l (x : ℝ × ℝ), D.L < |x.1| → commMat (D.φ i) (Zm i p) (Z p) j l x = 0 := fun i p j l x hx => by
    rw [commMat, ds (D.mult_φ i), D.dφ i _ hx, mul_zero, add_zero, ← D.eq_φ i p j l x hx]; ring
  have ze : ∀ i p j l (x : ℝ × ℝ), D.L < |x.1| → commMat (D.ψ i) (Z p) (Zm i p) j l x = 0 := fun i p j l x hx => by
    rw [commMat, ds (D.mult_ψ i), D.dψ i _ hx, mul_zero, add_zero, ← neg_zero, ← D.eq_ψ i p j l x hx]; ring
  choose A nA hA using fun i => exists_commMat_le (n := n) (D.mult_φ i) (ℓ + m + 1) (CK i + ε) C
  choose A' nA' hA' using fun i => exists_commMat_le (n := n) (D.mult_ψ i) (ℓ + m + 1) C (CK i + ε)
  let Θ := raiseN hβ D.L (ℓ + m + 1) hd hd' n
  refine ⟨{
    ιX := fun _ => (scUpN n ℓ δ h0 hmono).incl m
    ιY := fun _ => (scDnN n ℓ δ h0 hmono).incl m
    M := fun i p => dOp (ℓ + m) hd (matJ b J) (Zm i p) (hZm i p)
    G := G
    G' := G'
    a := fun i _ => cutN n (ℓ + m + 1) hd (D.φ i) (D.mult_φ i)
    b := fun i _ => cutN n (ℓ + m) hd (D.φ i) (D.mult_φ i)
    b' := fun i _ => cutN n (ℓ + m + 1) hd' (D.φ i) (D.mult_φ i)
    e := fun i _ => cutN n (ℓ + m + 1) hd (D.ψ i) (D.mult_ψ i)
    e' := fun i _ => cutN n (ℓ + m + 1 + 1) hd' (D.ψ i) (D.mult_ψ i)
    f := fun i _ => cutN n (ℓ + m) hd (D.ψ i) (D.mult_ψ i)
    Ka := fun i p => (mulMat (ℓ + m + 1) hd' _ (hBa i p)).comp Θ
    Ke := fun i p => (mulMat (ℓ + m + 1) hd' _ (hBe i p)).comp Θ
    bdd_G := fun i => ⟨C₁ i, Eventually.of_forall (gb i)⟩
    bdd_G' := fun i => ⟨C₂ i, Eventually.of_forall (gb' i)⟩
    bdd_b := fun i => BddNear.const _
    bdd_b' := fun i => BddNear.const _
    bdd_e := fun i => BddNear.const _
    bdd_e' := fun i => BddNear.const _
    bdd_Ka := fun i => ?_
    bdd_Ke := fun i => ?_
    G_M := fun i => Eventually.of_forall (gl i)
    M_G := fun i => Eventually.of_forall (gr i)
    incl_G := fun i => Eventually.of_forall fun p y => ?_
    incl_b := fun i => Eventually.of_forall fun p y => ?_
    incl_e := fun i => Eventually.of_forall fun p x => ?_
    M_a := fun i => Eventually.of_forall fun p x => ?_
    T_e := fun i => Eventually.of_forall fun p x => ?_
    e_a := Eventually.of_forall fun p x => ?_
    f_b := Eventually.of_forall fun p y => ?_ }⟩
  · exact BddNear.comp ⟨n * (4 ^ (ℓ + m + 1) * A i), Eventually.of_forall fun p => norm_mulMat_le (hBa i p) (nA i)
      (hA i _ _ (hZm i p) (hZ p) (bZm i p) (hC p))⟩ (BddNear.const Θ)
  · exact BddNear.comp ⟨n * (4 ^ (ℓ + m + 1) * A' i), Eventually.of_forall fun p => norm_mulMat_le (hBe i p) (nA' i)
      (hA' i _ _ (hZ p) (hZm i p) (hC p) (bZm i p))⟩ (BddNear.const Θ)
  · have e : dOp (ℓ + m) hd (matJ b J) (Zm i p) (hZm i p) ((scUpN n ℓ δ h0 hmono).incl m (G' i p y)) =
        (scDnN n ℓ δ h0 hmono).incl m (dOp (ℓ + m + 1) hd' (matJ b J) (Zm i p) (hZm i p) (G' i p y)) :=
      funext fun j => (inclH_dOp (hZm i p) hdd (G' i p y) j).symm
    rw [gr' i p y] at e
    exact (gl i p ((scUpN n ℓ δ h0 hmono).incl m (G' i p y))).symm.trans (congrArg (G i p) e)
  · exact funext fun j => inclH_mulF (isCoef_of_s (D.mult_φ i)) (Nat.le_succ _) hdd (y j)
  · exact funext fun j => inclH_mulF (isCoef_of_s (D.mult_ψ i)) (Nat.le_succ _) hdd (x j)
  · refine (dOp_cutN (D.mult_φ i) (hZm i p) (hZ p) x).trans (congrArg₂ _ rfl (funext fun j => ?_))
    refine Eq.trans ?_ (inclH_mulMat_raise hβ D.L hd hd' (hBa i p) (za i p) (Nat.le_succ (ℓ + m)) hdd x j).symm
    exact congrFun (congrArg _ (funext fun l => lowH_eq_inclH (x l))) j
  · refine (dOp_cutN (D.mult_ψ i) (hZ p) (hZm i p) x).trans (congrArg₂ _ rfl (funext fun j => ?_))
    refine Eq.trans ?_ (inclH_mulMat_raise hβ D.L hd hd' (hBe i p) (ze i p) (Nat.le_succ (ℓ + m)) hdd x j).symm
    exact congrFun (congrArg _ (funext fun l => lowH_eq_inclH (x l))) j
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => cutN_cutN (D.mult_φ i) (D.mult_ψ i) (D.ψ_φ i) _) ?_
    exact sum_cutN D.mult_φ D.sum_φ _
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => cutN_cutN (D.mult_φ i) (D.mult_ψ i) (D.ψ_φ i) _) ?_
    exact sum_cutN D.mult_φ D.sum_φ _

end Build

end SFT.Fredholm

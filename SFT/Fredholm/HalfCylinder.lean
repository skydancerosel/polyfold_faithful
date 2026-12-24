import SFT.Fredholm.AsymptoticConstants

/-!
# The ends: `∂_s + J ∂_t + S(t)` with a cut-off

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11; *Polyfold and SFT Notes II*, Theorem G.4.  A map on a
half-cylinder is studied through its product with a function `χ(s)` which vanishes away from the end.
`A = -J ∂_t - S(t)`; `β` is a cut-off with `β = 1` for `s ≤ -1`, `β = 0` for `s ≥ 1`, and `χ(s) = β(-s) = 1 - β(s)`.

* `IsWeakSol.mul_s`: `D(χ u) = χ D u + χ' u`, weakly; `dOp_mul`: the same on `H^{m+1,δ}`.
* **`half_estimate`**: for `u ∈ H^{m+1,δ}` and `k ∈ ker A`, the norm of `χ u` and of the asymptotic constant `k` is bounded by
  the norm of `D(χ (u + k)) = χ D u + χ' (u + k)` in `H^{m,δ}`; only the values on `s > -1` enter.
* **`half_weight_improvement`**: if `e^{a s} χ u ∈ L²`, `D u = f`, and `χ f + χ' u` is of class `H^{m,a'}`, then `χ u` is of
  class `H^{m+1,a'}`, provided `σ(A)` does not meet `[-a', -a]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-- **`D(χ u) = χ D u + χ' u`** for a function `χ` of `s`. -/
theorem IsWeakSol.mul_s {J' : Fin n → Fin n → ℝ} {Z : Fin n → Fin n → ℝ × ℝ → ℝ}
    {u f : Fin n → ℝ × ℝ → ℝ} (h : IsWeakSol J' Z u f) (hZ : IsCoefMat Z) (hu : ∀ k, LocL (u k))
    (hf : ∀ k, LocL (f k)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    IsWeakSol J' Z (fun k x => χ x.1 * u k x) fun k x => χ x.1 * f k x + deriv χ x.1 * u k x :=
    fun r hr => by
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
  have hr' : ∀ k, IsTest fun x => χ x.1 * r k x := fun k => (hr k).mul_s hχ
  have hd : ∀ {φ : ℝ × ℝ → ℝ}, IsTest φ → Differentiable ℝ φ := fun h => h.smooth.differentiable (by simp)
  have d1 : ∀ k x, Ds (fun x => χ x.1 * r k x) x = deriv χ x.1 * r k x + χ x.1 * Ds (r k) x := fun k x =>
    (hasDerivAt_s (hd (hr' k)) x.1 x.2).unique
      ((hχ.differentiable (by simp) x.1).hasDerivAt.mul (hasDerivAt_s (hd (hr k)) x.1 x.2))
  have d2 : ∀ k x, Dt (fun x => χ x.1 * r k x) x = χ x.1 * Dt (r k) x := fun k x =>
    (hasDerivAt_t (hd (hr' k)) x.1 x.2).unique ((hasDerivAt_t (hd (hr k)) x.1 x.2).const_mul (χ x.1))
  have d3 : ∀ k x, tFun J' Z (fun k x => χ x.1 * r k x) k x = χ x.1 * tFun J' Z r k x := fun k x => by
    simp only [tFun, d2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have ht : ∀ k, IsTest fun x => (-1) * Ds (r k) x + tFun J' Z r k x := fun k =>
    ((hr k).ds.const_mul (-1)).add (isTest_tFun hZ hr k)
  have h1 := h _ hr'
  have e1 : ∀ k, ∫ x, u k x * ((-1) * Ds (fun x => χ x.1 * r k x) x +
      tFun J' Z (fun k x => χ x.1 * r k x) k x) ∂cyl =
      ∫ x, χ x.1 * u k x * ((-1) * Ds (r k) x + tFun J' Z r k x) ∂cyl -
        ∫ x, deriv χ x.1 * u k x * r k x ∂cyl := fun k => by
    rw [← integral_sub ((hu k).mul_s hχ _ (ht k)) ((hu k).mul_s hχ' _ (hr k))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [d1, d3]; ring
  have e2 : ∀ k, ∫ x, (χ x.1 * f k x + deriv χ x.1 * u k x) * r k x ∂cyl =
      ∫ x, f k x * (χ x.1 * r k x) ∂cyl + ∫ x, deriv χ x.1 * u k x * r k x ∂cyl := fun k => by
    rw [← integral_add (hf k _ (hr' k)) ((hu k).mul_s hχ' _ (hr k))]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  simp only [e1, Finset.sum_sub_distrib] at h1
  simp only [e2, Finset.sum_add_distrib]
  linarith

/-- **Improvement of the weight at an end.** -/
theorem half_weight_improvement (hS : IsSymm S) (hs : IsLoopSmooth S) {m : ℕ} {a a' : ℝ} (haa : a ≤ a')
    (hgap : ∀ μ ∈ specSet (asymOp J S), μ ∉ Icc (-a') (-a)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u f : Fin n → ℝ × ℝ → ℝ} (hul : ∀ k, LocL (u k)) (hfl : ∀ k, LocL (f k))
    (hu : ∀ k, MemLp (fun x => Real.exp (a * x.1) * (χ x.1 * u k x)) 2 cyl)
    (hf : ∀ k, MemW m a' fun x => χ x.1 * f k x + deriv χ x.1 * u k x)
    (h : IsWeakSol (matJ b J) (matS b S) u f) :
    ∃ v : Fin n → ℝ × ℝ → ℝ, (∀ k, MemW (m + 1) a' (v k)) ∧ ∀ k, (fun x => χ x.1 * u k x) =ᵐ[cyl] v k :=
  weight_improvement hS hs haa hgap hu hf (h.mul_s (isCoef_matS hs) hul hfl hχ)

/-! ### On `H^{m+1,δ}` -/

variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {β : ℝ → ℝ}

theorem mulF_comm {A B : ℝ × ℝ → ℝ} (hA : IsCoef A) (hB : IsCoef B) (u : H m hδ) :
    mulF m hδ A hA (mulF m hδ B hB u) = mulF m hδ B hB (mulF m hδ A hA u) := by
  refine H.ext_ae ?_
  filter_upwards [val_mulF hA (mulF m hδ B hB u), val_mulF hB u, val_mulF hB (mulF m hδ A hA u),
    val_mulF hA u] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring

/-- **`D(χ u) = χ D u + χ' u`** on `H^{m+1,δ}`. -/
theorem dOp_mul (hs : IsLoopSmooth S) {χ : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (u : Fin n → H (m + 1) hδ) :
    dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) (fun k => mulF (m + 1) hδ _ (isCoef_of_s hχ) (u k)) =
      fun k => mulF m hδ _ (isCoef_of_s hχ) (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) u k) +
        mulF m hδ _ (isCoef_of_s hχ).ds (lowH m hδ (u k)) := by
  have h0 : ∀ v : H m hδ, mulF m hδ _ (isCoef_of_s hχ).dt v = 0 := fun v => by
    refine H.ext_ae ?_
    rw [map_zero]
    filter_upwards [val_mulF (isCoef_of_s hχ).dt v, Lp.coeFn_zero ℝ 2 cyl] with x h1 h2
    rw [h1, h2, Dt_fun_s ((hχ 0).smooth.differentiable (by simp))]
    simp
  funext k
  simp only [dOp_apply, tOp_apply, dsH_mulF, dtH_mulF, h0, add_zero, lowH_mulF, map_add, map_sum, map_smul]
  simp only [fun l => mulF_comm (isCoef_matS (b := b) hs k l) (isCoef_of_s hχ) (lowH m hδ (u l))]
  abel

theorem mult_cut_neg (hβ : IsCutoff β) (l : ℕ) : Mult l fun s => β (-s) where
  smooth := hβ.smooth.comp contDiff_neg
  bdd := by
    obtain ⟨C, hC⟩ := (mult_cut hβ l).bdd
    refine ⟨C, fun i hi s => ?_⟩
    rw [iteratedDeriv_comp_neg, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hC i hi (-s)

/-- **The estimate at the positive end**, with asymptotic constant `k ∈ ker A`: with `χ(s) = β(-s)`,
`‖χ u‖_{m+1} + ‖k‖ ≤ C ‖χ D u + χ' (u + k)‖_m`. -/
theorem half_estimate (hδ0 : 0 < δ) (h0 : ∀ μ ∈ specSet (asymOp J S), |μ| ≤ δ → μ = 0) (hS : IsSymm S)
    (hs : IsLoopSmooth S) (hβ : IsCutoff β) (m : ℕ) : ∃ C, 0 ≤ C ∧
      ∀ (u : Fin n → H (m + 1) hδ0.le) (k : kerLoops J S),
        ‖fun j => mulF (m + 1) hδ0.le _ (isCoef_of_s (mult_cut_neg hβ)) (u j)‖ + ‖k‖ ≤
          C * ‖fun j => mulF m hδ0.le _ (isCoef_of_s (mult_cut_neg hβ))
              (dOp m hδ0.le (matJ b J) (matS b S) (isCoef_matS hs) u j) +
            mulF m hδ0.le _ (isCoef_of_s (mult_cut_neg hβ)).ds (lowH m hδ0.le (u j)) -
            toH m hδ0.le (isTest_cutK (b := b) hs hβ k.2 j)‖ := by
  let E := dIsoC b m hδ0 h0 hS hs hβ
  let G : (Fin n → H m hδ0.le) →L[ℝ] ((Fin n → H (m + 1) hδ0.le) × kerLoops J S) :=
    E.symm.toContinuousLinearMap
  refine ⟨2 * ‖G‖, by positivity, fun u k => ?_⟩
  set w := fun j => mulF (m + 1) hδ0.le _ (isCoef_of_s (mult_cut_neg hβ)) (u j) with hw
  have h1 : E (w, -k) = fun j => mulF m hδ0.le _ (isCoef_of_s (mult_cut_neg hβ))
        (dOp m hδ0.le (matJ b J) (matS b S) (isCoef_matS hs) u j) +
      mulF m hδ0.le _ (isCoef_of_s (mult_cut_neg hβ)).ds (lowH m hδ0.le (u j)) -
      toH m hδ0.le (isTest_cutK (b := b) hs hβ k.2 j) := by
    change dOpC b J m hδ0.le hS hs hβ (w, -k) = _
    rw [dOpC_apply, map_neg]
    simp only [hw]
    rw [dOp_mul hs (mult_cut_neg hβ)]
    funext j
    rw [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]; rfl
  have h2 := G.le_opNorm (E (w, -k))
  rw [show G (E (w, -k)) = (w, -k) from E.symm_apply_apply _] at h2
  rw [← h1]
  have h3 : ‖w‖ ≤ ‖(w, -k)‖ := norm_fst_le (w, -k)
  have h4 : ‖k‖ ≤ ‖(w, -k)‖ := by rw [← norm_neg k]; exact norm_snd_le (w, -k)
  linarith

end SFT.Fredholm

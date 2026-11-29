import GWMemoir.SobolevAlgebraH
import GWMemoir.LinearCR

/-!
# Products in the unweighted cylinder spaces `H^{k,0}(ℝ × S¹)` and the Leibniz rule

* `ncFR_mulL`: the product `H^{j,0} × H^{k,0} → H^{k,0}` (`3 ≤ j`, `2 ≤ k ≤ j`), the bilinear
  map `SobAlg.mulL` followed by the identification of the weight `0 + 0` with `0`.
* `ncFR_HasMul k`: a bounded product on `H^{k,0}`; it holds for `k ≥ 3` (`ncFR_hasMul_of_three`)
  and follows from a pointwise product with a norm bound (`ncFR_hasMul_of_exists`).
* `ncFR_leibniz_s`, `ncFR_leibniz_t`: `∂(a b) = (∂a) b + a (∂b)` for `a, b ∈ H^{k+1,0}`, `k ≥ 2`,
  from the classical product rule for test functions, by density.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Polyfold Polyfold.CylinderSobolev
open MeasureTheory Filter Set

noncomputable section

namespace GWMemoir

/-- `H.val` determines an element. -/
lemma ncFR_ext {k : ℕ} {a b : H k (le_refl (0:ℝ))}
    (h : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val b) : a = b :=
  valCLM_injective (Lp.ext h)

/-- The product `H^{j,0} × H^{k,0} → H^{k,0}` (`3 ≤ j`, `2 ≤ k ≤ j`). -/
def ncFR_mulL {j k : ℕ} (hj : 3 ≤ j) (hk : 2 ≤ k) (hkj : k ≤ j) :
    H j (le_refl (0:ℝ)) →L[ℝ] H k (le_refl (0:ℝ)) →L[ℝ] H k (le_refl (0:ℝ)) :=
  (ContinuousLinearMap.compL ℝ (H k (le_refl (0:ℝ)))
      (H k (add_nonneg (le_refl (0:ℝ)) (le_refl (0:ℝ)))) (H k (le_refl (0:ℝ)))
      (inclH (le_refl (0:ℝ)) (add_nonneg (le_refl (0:ℝ)) (le_refl (0:ℝ))) le_rfl
        (by norm_num))).comp
    (SobAlg.mulL hj hk hkj (le_refl (0:ℝ)) (le_refl (0:ℝ)))

lemma ncFR_val_mulL {j k : ℕ} (hj : 3 ≤ j) (hk : 2 ≤ k) (hkj : k ≤ j)
    (a : H j (le_refl (0:ℝ))) (b : H k (le_refl (0:ℝ))) :
    (H.val (ncFR_mulL hj hk hkj a b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x * H.val b x :=
  SobAlg.val_mulH hj hk hkj (le_refl (0:ℝ)) (le_refl (0:ℝ)) a b

/-- The product of two test functions. -/
lemma ncFR_mulL_toH {j k : ℕ} (hj : 3 ≤ j) (hk : 2 ≤ k) (hkj : k ≤ j)
    {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    ncFR_mulL hj hk hkj (toH j (le_refl (0:ℝ)) hφ) (toH k (le_refl (0:ℝ)) hψ) =
      toH k (le_refl (0:ℝ)) (SobAlg.isTest_mul hφ hψ) := by
  refine ncFR_ext ?_
  filter_upwards [ncFR_val_mulL hj hk hkj (toH j (le_refl (0:ℝ)) hφ) (toH k (le_refl (0:ℝ)) hψ),
    SobAlg.val_toH_ae (k := j) (le_refl (0:ℝ)) hφ, SobAlg.val_toH_ae (k := k) (le_refl (0:ℝ)) hψ,
    SobAlg.val_toH_ae (k := k) (le_refl (0:ℝ)) (SobAlg.isTest_mul hφ hψ)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- A bounded product on `H^{k,0}`. -/
def ncFR_HasMul (k : ℕ) : Prop :=
  ∃ P : H k (le_refl (0:ℝ)) →L[ℝ] H k (le_refl (0:ℝ)) →L[ℝ] H k (le_refl (0:ℝ)),
    ∀ a b, (H.val (P a b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x * H.val b x

theorem ncFR_hasMul_of_three {k : ℕ} (hk : 3 ≤ k) : ncFR_HasMul k :=
  ⟨ncFR_mulL hk (by omega) le_rfl, ncFR_val_mulL hk (by omega) le_rfl⟩

/-- From a pointwise product with a norm bound to a bounded bilinear map. -/
theorem ncFR_hasMul_of_exists {k : ℕ}
    (h : ∃ C : ℝ, ∀ a b : H k (le_refl (0:ℝ)), ∃ c : H k (le_refl (0:ℝ)),
      (H.val c : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => H.val a x * H.val b x) ∧ ‖c‖ ≤ C * ‖a‖ * ‖b‖) :
    ncFR_HasMul k := by
  obtain ⟨C, hC⟩ := h
  choose m hm hmC using hC
  have hu : ∀ {a b c : H k (le_refl (0:ℝ))},
      (H.val c : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => H.val a x * H.val b x) → c = m a b :=
    fun hc => ncFR_ext (hc.trans (hm _ _).symm)
  have hal : ∀ a a' b, m (a + a') b = m a b + m a' b := fun a a' b => by
    refine (hu ?_).symm
    filter_upwards [val_add_ae (m a b) (m a' b), hm a b, hm a' b, val_add_ae a a']
      with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]; ring
  have har : ∀ a b b', m a (b + b') = m a b + m a b' := fun a b b' => by
    refine (hu ?_).symm
    filter_upwards [val_add_ae (m a b) (m a b'), hm a b, hm a b', val_add_ae b b']
      with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]; ring
  have hsl : ∀ (r : ℝ) a b, m (r • a) b = r • m a b := fun r a b => by
    refine (hu ?_).symm
    filter_upwards [val_smul_ae r (m a b), hm a b, val_smul_ae r a] with x h1 h2 h3
    rw [h1, h2, h3, smul_eq_mul, smul_eq_mul]; ring
  have hsr : ∀ (r : ℝ) a b, m a (r • b) = r • m a b := fun r a b => by
    refine (hu ?_).symm
    filter_upwards [val_smul_ae r (m a b), hm a b, val_smul_ae r b] with x h1 h2 h3
    rw [h1, h2, h3, smul_eq_mul, smul_eq_mul]; ring
  exact ⟨(LinearMap.mk₂ ℝ m hal hsl har hsr).mkContinuous₂ C hmC, hm⟩

/-- The Leibniz rule for `∂_s` on the level of elements, `a, b ∈ H^{k+1,0}`, `k ≥ 2`. -/
theorem ncFR_dsH_mulL {k : ℕ} (hk : 2 ≤ k) (a b : H (k + 1) (le_refl (0:ℝ))) :
    dsH k (le_refl 0) (ncFR_mulL (by omega) (by omega) le_rfl a b) =
      ncFR_mulL (by omega) hk (by omega) b (dsH k (le_refl 0) a) +
        ncFR_mulL (by omega) hk (by omega) a (dsH k (le_refl 0) b) := by
  have h := Continuous.ext_on ((dense_test (k + 1) (le_refl (0:ℝ))).prod
      (dense_test (k + 1) (le_refl (0:ℝ))))
    (f := fun p : H (k + 1) (le_refl (0:ℝ)) × H (k + 1) (le_refl (0:ℝ)) =>
      dsH k (le_refl 0) (ncFR_mulL (j := k + 1) (k := k + 1) (by omega) (by omega) le_rfl
        p.1 p.2))
    (g := fun p : H (k + 1) (le_refl (0:ℝ)) × H (k + 1) (le_refl (0:ℝ)) =>
      ncFR_mulL (j := k + 1) (by omega) hk (by omega) p.2 (dsH k (le_refl 0) p.1) +
        ncFR_mulL (j := k + 1) (by omega) hk (by omega) p.1 (dsH k (le_refl 0) p.2))
    (by fun_prop) (by fun_prop)
    (by
      rintro ⟨_, _⟩ ⟨⟨φ, hφ, rfl⟩, ⟨ψ, hψ, rfl⟩⟩
      simp only [ncFR_mulL_toH, dsH_toH]
      refine SobAlg.toH_eq_add _ _ _ _ fun x => ?_
      rw [Ds_mul (hφ.smooth.differentiable (by simp)) (hψ.smooth.differentiable (by simp))]
      ring)
  exact congrFun h (a, b)

/-- The Leibniz rule for `∂_t` on the level of elements, `a, b ∈ H^{k+1,0}`, `k ≥ 2`. -/
theorem ncFR_dtH_mulL {k : ℕ} (hk : 2 ≤ k) (a b : H (k + 1) (le_refl (0:ℝ))) :
    dtH k (le_refl 0) (ncFR_mulL (by omega) (by omega) le_rfl a b) =
      ncFR_mulL (by omega) hk (by omega) b (dtH k (le_refl 0) a) +
        ncFR_mulL (by omega) hk (by omega) a (dtH k (le_refl 0) b) := by
  have h := Continuous.ext_on ((dense_test (k + 1) (le_refl (0:ℝ))).prod
      (dense_test (k + 1) (le_refl (0:ℝ))))
    (f := fun p : H (k + 1) (le_refl (0:ℝ)) × H (k + 1) (le_refl (0:ℝ)) =>
      dtH k (le_refl 0) (ncFR_mulL (j := k + 1) (k := k + 1) (by omega) (by omega) le_rfl
        p.1 p.2))
    (g := fun p : H (k + 1) (le_refl (0:ℝ)) × H (k + 1) (le_refl (0:ℝ)) =>
      ncFR_mulL (j := k + 1) (by omega) hk (by omega) p.2 (dtH k (le_refl 0) p.1) +
        ncFR_mulL (j := k + 1) (by omega) hk (by omega) p.1 (dtH k (le_refl 0) p.2))
    (by fun_prop) (by fun_prop)
    (by
      rintro ⟨_, _⟩ ⟨⟨φ, hφ, rfl⟩, ⟨ψ, hψ, rfl⟩⟩
      simp only [ncFR_mulL_toH, dtH_toH]
      refine SobAlg.toH_eq_add _ _ _ _ fun x => ?_
      rw [Dt_mul (hφ.smooth.differentiable (by simp)) (hψ.smooth.differentiable (by simp))]
      ring)
  exact congrFun h (a, b)

/-- The Leibniz rule for `∂_s` (`k ≥ 2`, so both factors are in `H^{≥3}`). -/
theorem ncFR_leibniz_s {k : ℕ} (hk : 2 ≤ k) (a b c : H (k + 1) (le_refl (0:ℝ)))
    (hc : (H.val c : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x * H.val b x) :
    (H.val (dsH k (le_refl 0) c) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      H.val (dsH k (le_refl 0) a) x * H.val b x + H.val a x * H.val (dsH k (le_refl 0) b) x := by
  have hc' : c = ncFR_mulL (j := k + 1) (k := k + 1) (by omega) (by omega) le_rfl a b :=
    ncFR_ext (hc.trans (ncFR_val_mulL _ _ _ a b).symm)
  rw [hc', ncFR_dsH_mulL hk a b]
  filter_upwards [val_add_ae (ncFR_mulL (j := k + 1) (by omega) hk (by omega) b
      (dsH k (le_refl 0) a)) (ncFR_mulL (j := k + 1) (by omega) hk (by omega) a
      (dsH k (le_refl 0) b)),
    ncFR_val_mulL (j := k + 1) (by omega) hk (by omega) b (dsH k (le_refl 0) a),
    ncFR_val_mulL (j := k + 1) (by omega) hk (by omega) a (dsH k (le_refl 0) b)]
    with x h1 h2 h3
  rw [h1, h2, h3, mul_comm (H.val b x)]

theorem ncFR_leibniz_t {k : ℕ} (hk : 2 ≤ k) (a b c : H (k + 1) (le_refl (0:ℝ)))
    (hc : (H.val c : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x * H.val b x) :
    (H.val (dtH k (le_refl 0) c) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      H.val (dtH k (le_refl 0) a) x * H.val b x + H.val a x * H.val (dtH k (le_refl 0) b) x := by
  have hc' : c = ncFR_mulL (j := k + 1) (k := k + 1) (by omega) (by omega) le_rfl a b :=
    ncFR_ext (hc.trans (ncFR_val_mulL _ _ _ a b).symm)
  rw [hc', ncFR_dtH_mulL hk a b]
  filter_upwards [val_add_ae (ncFR_mulL (j := k + 1) (by omega) hk (by omega) b
      (dtH k (le_refl 0) a)) (ncFR_mulL (j := k + 1) (by omega) hk (by omega) a
      (dtH k (le_refl 0) b)),
    ncFR_val_mulL (j := k + 1) (by omega) hk (by omega) b (dtH k (le_refl 0) a),
    ncFR_val_mulL (j := k + 1) (by omega) hk (by omega) a (dtH k (le_refl 0) b)]
    with x h1 h2 h3
  rw [h1, h2, h3, mul_comm (H.val b x)]

end GWMemoir

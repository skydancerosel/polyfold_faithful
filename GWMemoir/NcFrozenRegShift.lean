import GWMemoir.LinearCR
import GWMemoir.SobolevAlgebraH
import GWMemoir.NeckOperators

/-!
# Translations and difference quotients in `H^{j,0}(ℝ × S¹)`

A toolkit for the unweighted cylinder Sobolev spaces `H j (le_refl 0) = H^{j,0}(ℝ × S¹)`.

* `ncFR_sh h`: the translation `(s, t) ↦ (s + h, t)`, measure preserving for `cyl`
  (`ncFR_mp_sh`); `ncFR_T h` is the induced linear isometry of `L²`.
* `ncFR_tau j h`: the translation `u ↦ u(· + h, ·)` on `H^{j,0}`, an isometry
  (`ncFR_norm_tau`) commuting with `∂_s`, `∂_t` and the inclusions.
* `ncFR_dq j h = h⁻¹ (τ_h - 1)`: the difference quotient in `s`, with
  `‖D_h u‖_{H^j} ≤ ‖∂_s u‖_{H^j}` (`ncFR_norm_dq_le`).
* `ncFR_ds_mem`: if the difference quotients `D_{1/(n+1)} u` are bounded in `H^{j+1}`, then
  `∂_s u ∈ H^{j+1}` (weak limits in `L²` via the Riesz representation).
* `ncFR_up`: `u, ∂_s u, ∂_t u ∈ H^{j+1}` give `u ∈ H^{j+2}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology InnerProductSpace
open Polyfold Polyfold.CylinderSobolev
open MeasureTheory Filter Set

noncomputable section

namespace GWMemoir

/-! ## 1. The translation -/

/-- The translation `(s, t) ↦ (s + h, t)`. -/
def ncFR_sh (h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1 + h, x.2)

lemma ncFR_mp_sh (h : ℝ) : MeasurePreserving (ncFR_sh h) cyl cyl :=
  (measurePreserving_add_right (volume : Measure ℝ) h).prod (MeasurePreserving.id _)

lemma ncFR_comp_ae {h : ℝ} {f g : ℝ × ℝ → ℝ} (hfg : f =ᵐ[cyl] g) :
    (f ∘ ncFR_sh h) =ᵐ[cyl] (g ∘ ncFR_sh h) :=
  (ncFR_mp_sh h).quasiMeasurePreserving.ae_eq_comp hfg

lemma ncFR_sh_sh (a b : ℝ) (x : ℝ × ℝ) : ncFR_sh b (ncFR_sh a x) = ncFR_sh (a + b) x := by
  simp only [ncFR_sh, add_assoc]

lemma ncFR_sh_zero (x : ℝ × ℝ) : ncFR_sh 0 x = x := by simp [ncFR_sh]

lemma ncFR_shT_eq (h : ℝ) {x : ℝ × ℝ} (hx : x.2 ∈ Ioc (0 : ℝ) 1) :
    Neck.shT (-h) 0 x = ncFR_sh h x := by
  simp [Neck.shT, ncFR_sh, Neck.rot_of_mem hx]

/-- Weak derivatives are carried along by the translation. -/
theorem ncFR_hwd_comp {a b : ℕ} {u g : ℝ × ℝ → ℝ} (hu : AEStronglyMeasurable u cyl)
    (hg : AEStronglyMeasurable g cyl) (hw : HasWeakDeriv a b u g) (h : ℝ) :
    HasWeakDeriv a b (u ∘ ncFR_sh h) (g ∘ ncFR_sh h) := by
  refine (hw.comp_shT hu hg (-h) 0).congr_ae ?_ ?_ <;>
  · filter_upwards [Neck.ae_snd_mem] with x hx
    simp only [Function.comp, ncFR_shT_eq h hx]

/-- The translation on `L²`. -/
def ncFR_T (h : ℝ) : Lp ℝ 2 cyl →L[ℝ] Lp ℝ 2 cyl :=
  (Lp.compMeasurePreservingₗᵢ ℝ (ncFR_sh h) (ncFR_mp_sh h)).toContinuousLinearMap

lemma ncFR_coeFn_T (h : ℝ) (f : Lp ℝ 2 cyl) :
    ncFR_T h f =ᵐ[cyl] fun x => f (ncFR_sh h x) :=
  Lp.coeFn_compMeasurePreserving f (ncFR_mp_sh h)

lemma ncFR_norm_T (h : ℝ) (f : Lp ℝ 2 cyl) : ‖ncFR_T h f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (ncFR_mp_sh h)

lemma ncFR_T_T (a b : ℝ) (f : Lp ℝ 2 cyl) : ncFR_T a (ncFR_T b f) = ncFR_T (a + b) f := by
  apply Lp.ext
  filter_upwards [ncFR_coeFn_T a (ncFR_T b f),
    (ncFR_mp_sh a).quasiMeasurePreserving.ae_eq_comp (ncFR_coeFn_T b f),
    ncFR_coeFn_T (a + b) f] with x h1 h2 h3
  rw [h1, h3]
  simp only [Function.comp] at h2
  rw [h2, ncFR_sh_sh]

lemma ncFR_T_zero (f : Lp ℝ 2 cyl) : ncFR_T 0 f = f := by
  apply Lp.ext
  filter_upwards [ncFR_coeFn_T 0 f] with x h1
  rw [h1, ncFR_sh_zero]

lemma ncFR_inner_T (h : ℝ) (f w : Lp ℝ 2 cyl) : ⟪ncFR_T h f, w⟫_ℝ = ⟪f, ncFR_T (-h) w⟫_ℝ := by
  have e : w = ncFR_T h (ncFR_T (-h) w) := by rw [ncFR_T_T, add_neg_cancel, ncFR_T_zero]
  conv_lhs => rw [e]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, ncFR_norm_T, ncFR_norm_T, ncFR_norm_T]

lemma ncFR_inner_toLp {φ : ℝ × ℝ → ℝ} (hφ : MemLp φ 2 cyl) (f : Lp ℝ 2 cyl) :
    ⟪hφ.toLp φ, f⟫_ℝ = ∫ x, f x * φ x ∂cyl := by
  rw [← pairing_apply φ hφ f]; rfl

lemma ncFR_T_mem {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (h : ℝ) {f : Lp ℝ 2 cyl} (hf : f ∈ Hsub m hδ) :
    ncFR_T h f ∈ Hsub m hδ := by
  intro a b hab
  obtain ⟨g, hg, hgw⟩ := hf a b hab
  refine ⟨g ∘ ncFR_sh h, (ncFR_hwd_comp (Lp.aestronglyMeasurable f)
    (memLp_of_weighted hδ hgw).1 hg h).congr_ae (ncFR_coeFn_T h f).symm (ae_eq_refl _), ?_⟩
  refine (Neck.memLp_wt_comp_shT hδ hgw (-h) 0).ae_eq ?_
  filter_upwards [Neck.ae_snd_mem] with x hx
  simp only [Function.comp, ncFR_shT_eq h hx]

/-! ## 2. The translation on `H^{j,0}` -/

/-- Translation on `H^{j,0}`, a linear isometry. -/
def ncFR_tau (j : ℕ) (h : ℝ) : H j (le_refl (0:ℝ)) →L[ℝ] H j (le_refl (0:ℝ)) :=
  Neck.liftVal (ncFR_T h) fun u => ncFR_T_mem h (H.toSub u).2

lemma ncFR_valCLM_tau (j : ℕ) (h : ℝ) (u : H j (le_refl (0:ℝ))) :
    valCLM j (le_refl (0:ℝ)) (ncFR_tau j h u) = ncFR_T h (valCLM j (le_refl (0:ℝ)) u) := rfl

lemma ncFR_val_tau (j : ℕ) (h : ℝ) (u : H j (le_refl (0:ℝ))) :
    (H.val (ncFR_tau j h u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val u (ncFR_sh h x) :=
  ncFR_coeFn_T h _

lemma ncFR_dv_tau (j : ℕ) (h : ℝ) (u : H j (le_refl (0:ℝ))) (p : CylinderSobolev.idx j) :
    dv (H.toSub (ncFR_tau j h u)) p =ᵐ[cyl] fun x => dv (H.toSub u) p (ncFR_sh h x) :=
  dv_unique _ p ((ncFR_hwd_comp (Lp.aestronglyMeasurable _) (dv_memLp _ p).1
    (dv_spec (H.toSub u) p).1 h).congr_ae (ncFR_val_tau j h u).symm (ae_eq_refl _))
    ((dv_memLp _ p).comp_measurePreserving (ncFR_mp_sh h))

lemma ncFR_dvCLM_tau (j : ℕ) (h : ℝ) (u : H j (le_refl (0:ℝ))) (p : CylinderSobolev.idx j) :
    dvCLM j (le_refl (0:ℝ)) p (ncFR_tau j h u) = ncFR_T h (dvCLM j (le_refl (0:ℝ)) p u) := by
  apply Lp.ext
  filter_upwards [coeFn_dvCLM p (ncFR_tau j h u), ncFR_dv_tau j h u p,
    ncFR_coeFn_T h (dvCLM j (le_refl (0:ℝ)) p u), ncFR_comp_ae (h := h) (coeFn_dvCLM p u)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3]
  exact h4.symm

/-- With weight `0` the weighted derivative is the derivative. -/
lemma ncFR_wdv_eq {m : ℕ} (w : H m (le_refl (0:ℝ))) (p : CylinderSobolev.idx m) :
    wdv (H.toSub w) p = dvCLM m (le_refl (0:ℝ)) p w := by
  apply Lp.ext
  filter_upwards [coeFn_wdv (H.toSub w) p, coeFn_dvCLM p w] with x h1 h2
  rw [h1, h2]; simp [wt]

lemma ncFR_norm_sq {m : ℕ} (w : H m (le_refl (0:ℝ))) :
    ‖w‖ ^ 2 = ∑ p : CylinderSobolev.idx m, ‖dvCLM m (le_refl (0:ℝ)) p w‖ ^ 2 := by
  rw [norm_sq_H]
  exact Finset.sum_congr rfl fun p _ => by rw [ncFR_wdv_eq]

lemma ncFR_norm_dvCLM_le {m : ℕ} (w : H m (le_refl (0:ℝ))) (p : CylinderSobolev.idx m) :
    ‖dvCLM m (le_refl (0:ℝ)) p w‖ ≤ ‖w‖ := by
  rw [← ncFR_wdv_eq]; exact norm_wdv_le w p

lemma ncFR_norm_tau (j : ℕ) (h : ℝ) (u : H j (le_refl (0:ℝ))) : ‖ncFR_tau j h u‖ = ‖u‖ := by
  have hsq : ‖ncFR_tau j h u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [ncFR_norm_sq, ncFR_norm_sq]
    exact Finset.sum_congr rfl fun p _ => by rw [ncFR_dvCLM_tau, ncFR_norm_T]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

lemma ncFR_tau_dsH (j : ℕ) (h : ℝ) (u : H (j + 1) (le_refl (0:ℝ))) :
    ncFR_tau j h (dsH j (le_refl 0) u) = dsH j (le_refl 0) (ncFR_tau (j + 1) h u) := by
  apply valCLM_injective
  change ncFR_T h (dvCLM (j + 1) (le_refl (0:ℝ)) (idxS j) u) =
    dvCLM (j + 1) (le_refl (0:ℝ)) (idxS j) (ncFR_tau (j + 1) h u)
  rw [ncFR_dvCLM_tau]

lemma ncFR_tau_dtH (j : ℕ) (h : ℝ) (u : H (j + 1) (le_refl (0:ℝ))) :
    ncFR_tau j h (dtH j (le_refl 0) u) = dtH j (le_refl 0) (ncFR_tau (j + 1) h u) := by
  apply valCLM_injective
  change ncFR_T h (dvCLM (j + 1) (le_refl (0:ℝ)) (idxT j) u) =
    dvCLM (j + 1) (le_refl (0:ℝ)) (idxT j) (ncFR_tau (j + 1) h u)
  rw [ncFR_dvCLM_tau]

lemma ncFR_tau_inclH {j j' : ℕ} (hjj : j ≤ j') (h : ℝ) (u : H j' (le_refl (0:ℝ))) :
    ncFR_tau j h (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) hjj le_rfl u) =
      inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) hjj le_rfl (ncFR_tau j' h u) :=
  valCLM_injective rfl

/-! ## 3. The difference quotient -/

/-- The difference quotient `D_h u = h⁻¹ (τ_h u - u)`. -/
def ncFR_dq (j : ℕ) (h : ℝ) : H j (le_refl (0:ℝ)) →L[ℝ] H j (le_refl (0:ℝ)) :=
  h⁻¹ • (ncFR_tau j h - ContinuousLinearMap.id ℝ _)

lemma ncFR_dq_apply (j : ℕ) (h : ℝ) (u : H j (le_refl (0:ℝ))) :
    ncFR_dq j h u = h⁻¹ • (ncFR_tau j h u - u) := rfl

lemma ncFR_dvCLM_dq (j : ℕ) (h : ℝ) (u : H j (le_refl (0:ℝ))) (p : CylinderSobolev.idx j) :
    dvCLM j (le_refl (0:ℝ)) p (ncFR_dq j h u) =
      h⁻¹ • (ncFR_T h (dvCLM j (le_refl (0:ℝ)) p u) - dvCLM j (le_refl (0:ℝ)) p u) := by
  rw [ncFR_dq_apply, map_smul, map_sub, ncFR_dvCLM_tau]

lemma ncFR_dvCLM_inclH {j j' : ℕ} (hjj : j ≤ j') (u : H j' (le_refl (0:ℝ))) (p : CylinderSobolev.idx j) :
    dvCLM j (le_refl (0:ℝ)) p (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) hjj le_rfl u) =
      dvCLM j' (le_refl (0:ℝ)) ⟨p.1, mem_idx.2 ((mem_idx.1 p.2).trans hjj)⟩ u := by
  apply Lp.ext
  filter_upwards [coeFn_dvCLM p (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) hjj le_rfl u),
    dv_unique (H.toSub (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) hjj le_rfl u)) p
      (dv_spec (H.toSub u) ⟨p.1, mem_idx.2 ((mem_idx.1 p.2).trans hjj)⟩).1 (dv_memLp _ _),
    coeFn_dvCLM ⟨p.1, mem_idx.2 ((mem_idx.1 p.2).trans hjj)⟩ u] with x h1 h2 h3
  rw [h1, h2, h3]

lemma ncFR_dvCLM_dsH (j : ℕ) (u : H (j + 1) (le_refl (0:ℝ))) (p : CylinderSobolev.idx j) :
    dvCLM j (le_refl (0:ℝ)) p (dsH j (le_refl 0) u) =
      dvCLM (j + 1) (le_refl (0:ℝ)) ⟨shS p.1, mem_idx.2 (by
        have := mem_idx.1 p.2; change p.1.1 + 1 + p.1.2 ≤ j + 1; omega)⟩ u := by
  apply Lp.ext
  filter_upwards [coeFn_dvCLM p (dsH j (le_refl 0) u), dv_dsL u p,
    coeFn_dvCLM ⟨shS p.1, mem_idx.2 (by
        have := mem_idx.1 p.2; change p.1.1 + 1 + p.1.2 ≤ j + 1; omega)⟩ u] with x h1 h2 h3
  rw [h1, h3]; exact h2

/-! ## 4. Difference quotients of test functions -/

/-- The element of `L²` given by a test function. -/
abbrev ncFR_L {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : Lp ℝ 2 cyl := (hφ.memLp 2).toLp φ

lemma ncFR_hasDerivAt_shift {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (x : ℝ × ℝ) (r : ℝ) :
    HasDerivAt (fun r => F (x.1 + r, x.2)) (Ds F (x.1 + r, x.2)) r :=
  HasDerivAt.comp_const_add x.1 r (hasDerivAt_s hF (x.1 + r) x.2)

lemma ncFR_lip_s {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) {C : ℝ} (hC : ∀ y, |Ds F y| ≤ C)
    (x : ℝ × ℝ) (r : ℝ) : |F (x.1 + r, x.2) - F x| ≤ C * |r| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => F (x.1 + r, x.2))
    (f' := fun r => Ds F (x.1 + r, x.2)) (s := univ) (x := 0) (y := r)
    (fun r _ => (ncFR_hasDerivAt_shift hF x r).hasDerivWithinAt)
    (fun r _ => by rw [Real.norm_eq_abs]; exact hC _) convex_univ trivial trivial
  simpa [Real.norm_eq_abs] using this

lemma ncFR_taylor_s {ψ : ℝ × ℝ → ℝ} (hψ : IsTest ψ) {C : ℝ} (hC : ∀ y, |Ds (Ds ψ) y| ≤ C)
    (x : ℝ × ℝ) (c : ℝ) : |ψ (x.1 + c, x.2) - ψ x - c * Ds ψ x| ≤ C * |c| * |c| := by
  have hd : Differentiable ℝ ψ := hψ.smooth.differentiable (by simp)
  have hd' : Differentiable ℝ (Ds ψ) := hψ.ds.smooth.differentiable (by simp)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => ψ (x.1 + r, x.2) - r * Ds ψ x)
    (f' := fun r => Ds ψ (x.1 + r, x.2) - Ds ψ x) (s := uIcc 0 c) (x := 0) (y := c)
    (C := C * |c|)
    (fun r _ => ((ncFR_hasDerivAt_shift hd x r).sub (hasDerivAt_mul_const (Ds ψ x))).hasDerivWithinAt)
    (fun r hr => by
      rw [Real.norm_eq_abs]
      have h1 := ncFR_lip_s hd' hC x r
      have h2 : |r - 0| ≤ |c - 0| := Set.abs_sub_left_of_mem_uIcc hr
      simp only [sub_zero] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0))
    (convex_uIcc 0 c) left_mem_uIcc right_mem_uIcc
  simp only [add_zero, zero_mul, sub_zero, Real.norm_eq_abs, Prod.mk.eta] at this
  convert this using 2; ring

lemma ncFR_dq_test_bound {ψ : ℝ × ℝ → ℝ} (hψ : IsTest ψ) :
    ∃ K, 0 ≤ K ∧ ∀ c : ℝ, c ≠ 0 → |c| ≤ 1 →
      ‖c⁻¹ • (ncFR_T c (ncFR_L hψ) - ncFR_L hψ) - ncFR_L hψ.ds‖ ≤ K * |c| := by
  obtain ⟨R0, hR0⟩ := hψ.bddSupp
  obtain ⟨R1, hR1⟩ := hψ.ds.bddSupp
  obtain ⟨C, hC⟩ := hψ.ds.ds.bounded
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set R := max (max R0 R1) 0 + 1 with hRdef
  have hRR0 : R0 + 1 ≤ R := by
    have := le_max_left R0 R1; have := le_max_left (max R0 R1) 0; linarith
  have hRR1 : R1 + 1 ≤ R := by
    have := le_max_right R0 R1; have := le_max_left (max R0 R1) 0; linarith
  set S : Set (ℝ × ℝ) := Icc (-R) R ×ˢ (univ : Set ℝ)
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hμS : cyl S ≠ ⊤ := by rw [cyl_slab]; exact ENNReal.ofReal_ne_top
  set A := cyl.real S ^ (1 / (2 : ENNReal).toReal)
  have hA : 0 ≤ A := by positivity
  refine ⟨C * A, by positivity, fun c hc hc1 => ?_⟩
  have hI := norm_indicatorConstLp (p := 2) (hs := hS) (hμs := hμS) (c := C * |c|)
    (by norm_num) (by norm_num)
  calc ‖c⁻¹ • (ncFR_T c (ncFR_L hψ) - ncFR_L hψ) - ncFR_L hψ.ds‖
      ≤ ‖indicatorConstLp 2 hS hμS (C * |c|)‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [Lp.coeFn_sub (c⁻¹ • (ncFR_T c (ncFR_L hψ) - ncFR_L hψ)) (ncFR_L hψ.ds),
          Lp.coeFn_smul c⁻¹ (ncFR_T c (ncFR_L hψ) - ncFR_L hψ),
          Lp.coeFn_sub (ncFR_T c (ncFR_L hψ)) (ncFR_L hψ), ncFR_coeFn_T c (ncFR_L hψ),
          (hψ.memLp 2).coeFn_toLp, ncFR_comp_ae (h := c) (hψ.memLp 2).coeFn_toLp,
          (hψ.ds.memLp 2).coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hμS)
            (c := C * |c|)] with x e1 e2 e3 e4 e5 e6 e7 e8
        rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e8, e7]
        simp only [Function.comp] at e6
        rw [e6, e5, smul_eq_mul]
        obtain ⟨s, t⟩ := x
        simp only [ncFR_sh]
        by_cases hx : (s, t) ∈ S
        · rw [indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : 0 ≤ C * |c|)]
          have hT := ncFR_taylor_s hψ hC (s, t) c
          simp only at hT
          have e : c⁻¹ * (ψ (s + c, t) - ψ (s, t)) - Ds ψ (s, t) =
              c⁻¹ * (ψ (s + c, t) - ψ (s, t) - c * Ds ψ (s, t)) := by field_simp
          rw [e, abs_mul, abs_inv]
          have hcpos : 0 < |c| := abs_pos.2 hc
          rw [inv_mul_le_iff₀ hcpos]
          nlinarith [hT]
        · rw [indicator_of_notMem hx, norm_zero]
          have hs : R < |s| := by
            by_contra hc'
            push Not at hc'
            exact hx ⟨abs_le.1 hc', mem_univ _⟩
          have h1 : ψ (s, t) = 0 := hR0 s t (by linarith)
          have h2 : Ds ψ (s, t) = 0 := hR1 s t (by linarith)
          have h3 : ψ (s + c, t) = 0 := by
            refine hR0 _ t ?_
            have := abs_sub_abs_le_abs_sub s (-c)
            rw [abs_neg, sub_neg_eq_add] at this
            linarith
          rw [h1, h2, h3]; simp
    _ = C * A * |c| := by
        rw [hI, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ C * |c|)]; ring

lemma ncFR_tendsto_dq_test {ψ : ℝ × ℝ → ℝ} (hψ : IsTest ψ) {c : ℕ → ℝ} (hc0 : ∀ n, c n ≠ 0)
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => (c n)⁻¹ • (ncFR_T (c n) (ncFR_L hψ) - ncFR_L hψ)) atTop
      (𝓝 (ncFR_L hψ.ds)) := by
  obtain ⟨K, hK0, hK⟩ := ncFR_dq_test_bound hψ
  have habs : Tendsto (fun n => |c n|) atTop (𝓝 0) := by
    have := (continuous_abs.tendsto 0).comp hc
    rwa [abs_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (by
    simpa using habs.const_mul K)
  filter_upwards [habs.eventually (ge_mem_nhds one_pos)] with n hn
  exact hK (c n) (hc0 n) hn

lemma ncFR_sub_T_le (a b : ℝ) (f : Lp ℝ 2 cyl) :
    ‖ncFR_T (a + b) f - f‖ ≤ ‖ncFR_T a f - f‖ + ‖ncFR_T b f - f‖ := by
  have e : ncFR_T (a + b) f - f = ncFR_T a (ncFR_T b f - f) + (ncFR_T a f - f) := by
    rw [map_sub, ncFR_T_T]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [ncFR_norm_T, add_comm]

lemma ncFR_sub_T_nsmul (c : ℝ) (f : Lp ℝ 2 cyl) (n : ℕ) :
    ‖ncFR_T (n * c) f - f‖ ≤ n * ‖ncFR_T c f - f‖ := by
  induction n with
  | zero => simp [ncFR_T_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    refine (ncFR_sub_T_le _ _ f).trans ?_
    linarith

/-- `‖D_h ψ‖_{L²} ≤ ‖∂_s ψ‖_{L²}` for a test function `ψ`. -/
lemma ncFR_norm_dq_test {ψ : ℝ × ℝ → ℝ} (hψ : IsTest ψ) (h : ℝ) :
    ‖h⁻¹ • (ncFR_T h (ncFR_L hψ) - ncFR_L hψ)‖ ≤ ‖ncFR_L hψ.ds‖ := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  obtain ⟨K, hK0, hK⟩ := ncFR_dq_test_bound hψ
  set f := ncFR_L hψ
  set D := ‖ncFR_L hψ.ds‖
  have hb : ∀ n : ℕ, |h| ≤ n + 1 →
      ‖ncFR_T h f - f‖ ≤ |h| * D + K * |h| ^ 2 * (1 / ((n : ℝ) + 1)) := by
    intro n hn
    have hn0 : (0 : ℝ) < n + 1 := by positivity
    set c := h / (n + 1)
    have hc : c ≠ 0 := div_ne_zero hh hn0.ne'
    have hcabs : |c| = |h| / (n + 1) := by rw [abs_div, abs_of_pos hn0]
    have hc1 : |c| ≤ 1 := by rw [hcabs, div_le_one hn0]; exact hn
    have e : h = ((n + 1 : ℕ) : ℝ) * c := by simp only [c]; push_cast; field_simp
    have h1 : ‖ncFR_T h f - f‖ ≤ (n + 1) * ‖ncFR_T c f - f‖ := by
      have := ncFR_sub_T_nsmul c f (n + 1); rw [← e] at this; push_cast at this; exact this
    have h2 : ‖ncFR_T c f - f‖ ≤ |c| * (D + K * |c|) := by
      have hq : ncFR_T c f - f = c • (c⁻¹ • (ncFR_T c f - f)) := by
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [hq, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := norm_sub_norm_le (c⁻¹ • (ncFR_T c f - f)) (ncFR_L hψ.ds)
      have := hK c hc hc1
      linarith
    calc ‖ncFR_T h f - f‖ ≤ (n + 1) * (|c| * (D + K * |c|)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hn0.le)
      _ = |h| * D + K * |h| ^ 2 * (1 / ((n : ℝ) + 1)) := by
          rw [hcabs]; field_simp
  have hlim : Tendsto (fun n : ℕ => |h| * D + K * |h| ^ 2 * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (|h| * D)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K * |h| ^ 2)).const_add
      (|h| * D)
    simpa only [mul_zero, add_zero] using this
  have hN : ‖ncFR_T h f - f‖ ≤ |h| * D := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop ⌈|h|⌉₊] with n hn
    refine hb n ?_
    have := Nat.le_ceil |h|
    have : (⌈|h|⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hpos : 0 < |h| := abs_pos.2 hh
  rw [inv_mul_le_iff₀ hpos]
  exact hN

/-! ## 5. The bound `‖D_h u‖_{H^j} ≤ ‖∂_s u‖_{H^j}` -/

lemma ncFR_dvCLM_toH {m : ℕ} {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (p : CylinderSobolev.idx m) :
    dvCLM m (le_refl (0:ℝ)) p (toH m (le_refl (0:ℝ)) hφ) = ncFR_L (hφ.pD p.1.1 p.1.2) :=
  Lp.ext ((SobAlg.dvCLM_toH_ae (le_refl (0:ℝ)) hφ p).trans
    ((hφ.pD _ _).memLp 2).coeFn_toLp.symm)

/-- The `L²` form of the bound, for one multi-index. -/
lemma ncFR_dq_L2_le {m : ℕ} (p q : CylinderSobolev.idx m) (hq1 : q.1.1 = p.1.1 + 1)
    (hq2 : q.1.2 = p.1.2) (h : ℝ) (u : H m (le_refl (0:ℝ))) :
    ‖h⁻¹ • (ncFR_T h (dvCLM m (le_refl (0:ℝ)) p u) - dvCLM m (le_refl (0:ℝ)) p u)‖ ≤
      ‖dvCLM m (le_refl (0:ℝ)) q u‖ := by
  set F : H m (le_refl (0:ℝ)) →L[ℝ] Lp ℝ 2 cyl :=
    h⁻¹ • ((ncFR_T h).comp (dvCLM m (le_refl (0:ℝ)) p) - dvCLM m (le_refl (0:ℝ)) p)
  have hF : ∀ w, F w =
      h⁻¹ • (ncFR_T h (dvCLM m (le_refl (0:ℝ)) p w) - dvCLM m (le_refl (0:ℝ)) p w) :=
    fun w => rfl
  set S := {w : H m (le_refl (0:ℝ)) | ‖F w‖ ≤ ‖dvCLM m (le_refl (0:ℝ)) q w‖}
  have hcl : IsClosed S :=
    isClosed_le F.continuous.norm (dvCLM m (le_refl (0:ℝ)) q).continuous.norm
  have hsub : {w : H m (le_refl (0:ℝ)) | ∃ φ, ∃ hφ : IsTest φ, w = toH m (le_refl (0:ℝ)) hφ} ⊆
      S := by
    rintro _ ⟨φ, hφ, rfl⟩
    simp only [S, Set.mem_ofPred_eq]
    rw [hF, ncFR_dvCLM_toH, ncFR_dvCLM_toH]
    have e : ncFR_L (hφ.pD q.1.1 q.1.2) = ncFR_L (hφ.pD p.1.1 p.1.2).ds := by
      apply Lp.ext
      filter_upwards [((hφ.pD q.1.1 q.1.2).memLp 2).coeFn_toLp,
        ((hφ.pD p.1.1 p.1.2).ds.memLp 2).coeFn_toLp] with x h1 h2
      rw [h1, h2, hq1, hq2, SobAlg.Ds_pD]
    rw [e]
    exact ncFR_norm_dq_test _ h
  have hall := closure_minimal hsub hcl
  rw [(dense_test m (le_refl (0:ℝ))).closure_eq] at hall
  have := hall (mem_univ u)
  simp only [S, Set.mem_ofPred_eq, hF] at this
  exact this

/-- `‖D_h u‖_{H^j} ≤ ‖∂_s u‖_{H^j}`. -/
theorem ncFR_norm_dq_le (j : ℕ) {h : ℝ} (hh : h ≠ 0) (u : H (j + 1) (le_refl (0:ℝ))) :
    ‖ncFR_dq j h (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ j) le_rfl u)‖ ≤
      ‖dsH j (le_refl 0) u‖ := by
  have _hne : h ≠ 0 := hh
  have hsq : ‖ncFR_dq j h (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ j) le_rfl u)‖ ^ 2
      ≤ ‖dsH j (le_refl 0) u‖ ^ 2 := by
    rw [ncFR_norm_sq, ncFR_norm_sq]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [ncFR_dvCLM_dq, ncFR_dvCLM_inclH, ncFR_dvCLM_dsH]
    exact pow_le_pow_left₀ (norm_nonneg _) (ncFR_dq_L2_le _ _ (by rfl) (by rfl) h u) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-! ## 6. Weak limits in `L²` -/

lemma ncFR_memH_zero (v : Lp ℝ 2 cyl) : v ∈ Hsub 0 (le_refl (0:ℝ)) := by
  intro a b hab
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
  exact ⟨v, hasWeakDeriv_zero _, by simpa [wt] using Lp.memLp v⟩

/-- Test functions are dense in `L²(ℝ × S¹)`. -/
lemma ncFR_dense_L2 (v : Lp ℝ 2 cyl) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ, ∃ hφ : IsTest φ, ‖v - ncFR_L hφ‖ < ε := by
  set w : H 0 (le_refl (0:ℝ)) := (⟨v, ncFR_memH_zero v⟩ : Hsub 0 (le_refl (0:ℝ)))
  obtain ⟨y, ⟨φ, hφ, rfl⟩, hy⟩ := (dense_test 0 (le_refl (0:ℝ))).exists_dist_lt w hε
  refine ⟨φ, hφ, ?_⟩
  have e : v - ncFR_L hφ = valCLM 0 (le_refl (0:ℝ)) (w - toH 0 (le_refl (0:ℝ)) hφ) := by
    rw [map_sub]; rfl
  rw [e, valCLM_apply, val_eq_dvCLM]
  exact ((ncFR_norm_dvCLM_le _ _).trans_eq (dist_eq_norm _ _).symm).trans_lt hy

/-- A bounded sequence in `L²` whose pairings with every test function converge has a weak
limit. -/
lemma ncFR_weak_limit {g : ℕ → Lp ℝ 2 cyl} {M : ℝ} (hb : ∀ n, ‖g n‖ ≤ M)
    (hc : ∀ φ (hφ : IsTest φ), ∃ c, Tendsto (fun n => ⟪ncFR_L hφ, g n⟫_ℝ) atTop (𝓝 c)) :
    ∃ G : Lp ℝ 2 cyl, ∀ φ (hφ : IsTest φ),
      Tendsto (fun n => ⟪ncFR_L hφ, g n⟫_ℝ) atTop (𝓝 ⟪ncFR_L hφ, G⟫_ℝ) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hcau : ∀ v : Lp ℝ 2 cyl, CauchySeq (fun n => ⟪v, g n⟫_ℝ) := by
    intro v
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨φ, hφ, hv⟩ := ncFR_dense_L2 v (ε := ε / (3 * (M + 1))) (by positivity)
    obtain ⟨c, hc'⟩ := hc φ hφ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hc'.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq] at h1 ⊢
    have e : ⟪v, g n⟫_ℝ - ⟪v, g N⟫_ℝ = ⟪v - ncFR_L hφ, g n⟫_ℝ - ⟪v - ncFR_L hφ, g N⟫_ℝ +
        (⟪ncFR_L hφ, g n⟫_ℝ - ⟪ncFR_L hφ, g N⟫_ℝ) := by
      rw [inner_sub_left, inner_sub_left]; ring
    rw [e]
    have a1 := abs_le.1 (abs_real_inner_le_norm (v - ncFR_L hφ) (g n))
    have a2 := abs_le.1 (abs_real_inner_le_norm (v - ncFR_L hφ) (g N))
    have a3 := abs_lt.1 h1
    have b1 : ‖v - ncFR_L hφ‖ * ‖g n‖ ≤ ε / (3 * (M + 1)) * M :=
      mul_le_mul hv.le (hb n) (norm_nonneg _) (by positivity)
    have b2 : ‖v - ncFR_L hφ‖ * ‖g N‖ ≤ ε / (3 * (M + 1)) * M :=
      mul_le_mul hv.le (hb N) (norm_nonneg _) (by positivity)
    have b3 : ε / (3 * (M + 1)) * M ≤ ε / 3 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [abs_lt]; constructor <;> linarith
  have hlim : ∀ v : Lp ℝ 2 cyl, ∃ c, Tendsto (fun n => ⟪v, g n⟫_ℝ) atTop (𝓝 c) :=
    fun v => cauchySeq_tendsto_of_complete (hcau v)
  choose ℓ hℓ using hlim
  let L : Lp ℝ 2 cyl →ₗ[ℝ] ℝ :=
    { toFun := ℓ
      map_add' := fun v w => tendsto_nhds_unique (hℓ (v + w))
        (by simpa only [inner_add_left] using (hℓ v).add (hℓ w))
      map_smul' := fun r v => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact tendsto_nhds_unique (hℓ (r • v))
          (by simpa only [real_inner_smul_left] using (hℓ v).const_mul r) }
  have hbd : ∀ v, ‖L v‖ ≤ M * ‖v‖ := fun v => by
    refine le_of_tendsto' ((continuous_norm.tendsto _).comp (hℓ v)) fun n => ?_
    simp only [Function.comp]
    calc ‖⟪v, g n⟫_ℝ‖ ≤ ‖v‖ * ‖g n‖ := norm_inner_le_norm _ _
      _ ≤ M * ‖v‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)
  set Lc := L.mkContinuous M hbd
  refine ⟨(InnerProductSpace.toDual ℝ (Lp ℝ 2 cyl)).symm Lc, fun φ hφ => ?_⟩
  have e : ⟪ncFR_L hφ, (InnerProductSpace.toDual ℝ (Lp ℝ 2 cyl)).symm Lc⟫_ℝ =
      Lc (ncFR_L hφ) := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [e]
  exact hℓ _

/-! ## 7. Bounded difference quotients -/

lemma ncFR_inner_T' (h : ℝ) (f w : Lp ℝ 2 cyl) : ⟪w, ncFR_T h f⟫_ℝ = ⟪ncFR_T (-h) w, f⟫_ℝ :=
  calc ⟪w, ncFR_T h f⟫_ℝ = ⟪ncFR_T h f, w⟫_ℝ := real_inner_comm _ _
    _ = ⟪f, ncFR_T (-h) w⟫_ℝ := ncFR_inner_T h f w
    _ = ⟪ncFR_T (-h) w, f⟫_ℝ := real_inner_comm _ _

/-- Bounded difference quotients give `∂_s u ∈ H^{j+1}`. -/
theorem ncFR_ds_mem (j : ℕ) (u : H (j + 1) (le_refl (0:ℝ))) {M : ℝ}
    (hb : ∀ n : ℕ, ‖ncFR_dq (j + 1) (1 / ((n : ℝ) + 1)) u‖ ≤ M) :
    ∃ v : H (j + 1) (le_refl (0:ℝ)), H.val v = H.val (dsH j (le_refl 0) u) := by
  set hn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hndef
  have hn0 : ∀ n, hn n ≠ 0 := fun n => by simp only [hn]; positivity
  have hnt : Tendsto (fun n => -hn n) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    rw [neg_zero] at this
    exact this
  have key : ∀ p : CylinderSobolev.idx (j + 1), ∃ G : Lp ℝ 2 cyl,
      HasWeakDeriv 1 0 (dv (H.toSub u) p) G := by
    intro p
    set f := dvCLM (j + 1) (le_refl (0:ℝ)) p u
    set g : ℕ → Lp ℝ 2 cyl := fun n => dvCLM (j + 1) (le_refl (0:ℝ)) p (ncFR_dq (j + 1) (hn n) u)
    have hg : ∀ n, g n = (hn n)⁻¹ • (ncFR_T (hn n) f - f) := fun n => ncFR_dvCLM_dq _ _ _ _
    have hgb : ∀ n, ‖g n‖ ≤ M := fun n => (ncFR_norm_dvCLM_le _ p).trans (hb n)
    have hpair : ∀ φ (hφ : IsTest φ), Tendsto (fun n => ⟪ncFR_L hφ, g n⟫_ℝ) atTop
        (𝓝 (-⟪ncFR_L hφ.ds, f⟫_ℝ)) := by
      intro φ hφ
      have e : ∀ n, ⟪ncFR_L hφ, g n⟫_ℝ =
          -⟪(-hn n)⁻¹ • (ncFR_T (-hn n) (ncFR_L hφ) - ncFR_L hφ), f⟫_ℝ := by
        intro n
        rw [hg n, real_inner_smul_right, inner_sub_right, ncFR_inner_T', real_inner_smul_left,
          inner_sub_left, inv_neg]
        ring
      have ht := ncFR_tendsto_dq_test hφ (c := fun n => -hn n) (fun n => neg_ne_zero.2 (hn0 n)) hnt
      exact ((ht.inner tendsto_const_nhds).neg).congr fun n => (e n).symm
    obtain ⟨G, hG⟩ := ncFR_weak_limit hgb (fun φ hφ => ⟨_, hpair φ hφ⟩)
    refine ⟨G, fun φ hφ => ?_⟩
    have hval : ⟪ncFR_L hφ, G⟫_ℝ = -⟪ncFR_L hφ.ds, f⟫_ℝ :=
      tendsto_nhds_unique (hG φ hφ) (hpair φ hφ)
    rw [ncFR_inner_toLp, ncFR_inner_toLp] at hval
    simp only [pD, Function.iterate_one, Function.iterate_zero, id]
    have e2 : ∫ x, dv (H.toSub u) p x * Ds φ x ∂cyl = ∫ x, f x * Ds φ x ∂cyl :=
      integral_congr_ae (by filter_upwards [coeFn_dvCLM p u] with x hx; rw [hx])
    rw [e2, hval]; ring
  refine ⟨(⟨H.val (dsH j (le_refl 0) u), ?_⟩ : Hsub (j + 1) (le_refl (0:ℝ))), rfl⟩
  intro a b hab
  obtain ⟨G, hG⟩ := key ⟨(a, b), mem_idx.2 hab⟩
  refine ⟨G, ?_, by simpa [wt] using Lp.memLp G⟩
  have h1 : HasWeakDeriv (a + 1) b ((H.toSub u : Hsub (j + 1) (le_refl (0:ℝ))) : Lp ℝ 2 cyl) G :=
    (dv_spec (H.toSub u) ⟨(a, b), mem_idx.2 hab⟩).1.succ_s hG
  exact (HasWeakDeriv.shift_s (dv_spec (H.toSub u) (idxS j)).1 h1).congr_ae
    (coeFn_dsH u).symm (ae_eq_refl _)

/-! ## 8. Raising the regularity -/

lemma ncFR_hwd_s_first {a b : ℕ} {u g G : ℝ × ℝ → ℝ} (hg : HasWeakDeriv 1 0 u g)
    (hG : HasWeakDeriv a b g G) : HasWeakDeriv (a + 1) b u G := fun φ hφ => by
  have h1 := hg (pD a b φ) (hφ.pD a b)
  simp only [pD, Function.iterate_one, Function.iterate_zero, id] at h1
  rw [show Ds (Ds^[a] (Dt^[b] φ)) = pD (a + 1) b φ from SobAlg.Ds_pD φ a b] at h1
  rw [h1]
  change (-1) ^ (1 + 0) * ∫ x, g x * pD a b φ x ∂cyl = _
  rw [hG φ hφ]; ring

lemma ncFR_hwd_t_first {a b : ℕ} {u g G : ℝ × ℝ → ℝ} (hg : HasWeakDeriv 0 1 u g)
    (hG : HasWeakDeriv a b g G) : HasWeakDeriv a (b + 1) u G := fun φ hφ => by
  have h1 := hg (pD a b φ) (hφ.pD a b)
  simp only [pD, Function.iterate_one, Function.iterate_zero, id] at h1
  rw [show Dt (Ds^[a] (Dt^[b] φ)) = pD a (b + 1) φ from SobAlg.Dt_pD hφ.smooth a b] at h1
  rw [h1]
  change (-1) ^ (0 + 1) * ∫ x, g x * pD a b φ x ∂cyl = _
  rw [hG φ hφ]; ring

/-- `u, ∂_s u, ∂_t u ∈ H^{j+1}` give `u ∈ H^{j+2}`. -/
theorem ncFR_up (j : ℕ) (u : H (j + 1) (le_refl (0:ℝ)))
    (hs : ∃ v : H (j + 1) (le_refl (0:ℝ)), H.val v = H.val (dsH j (le_refl 0) u))
    (ht : ∃ v : H (j + 1) (le_refl (0:ℝ)), H.val v = H.val (dtH j (le_refl 0) u)) :
    ∃ w : H (j + 2) (le_refl (0:ℝ)), H.val w = H.val u := by
  obtain ⟨vs, hvs⟩ := hs
  obtain ⟨vt, hvt⟩ := ht
  have hS : HasWeakDeriv 1 0 (H.val u) (H.val vs) := by
    rw [hvs]
    exact (dv_spec (H.toSub u) (idxS j)).1.congr_ae (ae_eq_refl _) (coeFn_dsH u).symm
  have hT : HasWeakDeriv 0 1 (H.val u) (H.val vt) := by
    rw [hvt]
    exact (dv_spec (H.toSub u) (idxT j)).1.congr_ae (ae_eq_refl _) (coeFn_dtH u).symm
  refine ⟨(⟨H.val u, ?_⟩ : Hsub (j + 2) (le_refl (0:ℝ))), rfl⟩
  intro a b hab
  rcases a with _ | a
  · rcases b with _ | b
    · exact ⟨H.val u, hasWeakDeriv_zero _, by simpa [wt] using Lp.memLp (H.val u)⟩
    · have hp : (0, b) ∈ CylinderSobolev.idx (j + 1) := mem_idx.2 (by simp only; omega)
      refine ⟨dv (H.toSub vt) ⟨(0, b), hp⟩, ncFR_hwd_t_first hT (dv_spec (H.toSub vt) ⟨(0, b), hp⟩).1, ?_⟩
      simpa [wt] using dv_memLp (H.toSub vt) ⟨(0, b), hp⟩
  · have hp : (a, b) ∈ CylinderSobolev.idx (j + 1) := mem_idx.2 (by simp only; omega)
    refine ⟨dv (H.toSub vs) ⟨(a, b), hp⟩, ncFR_hwd_s_first hS (dv_spec (H.toSub vs) ⟨(a, b), hp⟩).1, ?_⟩
    simpa [wt] using dv_memLp (H.toSub vs) ⟨(a, b), hp⟩

end GWMemoir

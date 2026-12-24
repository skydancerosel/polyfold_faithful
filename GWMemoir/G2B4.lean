import GWMemoir.G2B3
import GWMemoir.G1XA2
import GWMemoir.EllipticEstimateSphere

/-!
# `∂̄_J` on the torus: the elliptic estimate, the kernel and the range on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1 (pp. 102–121), for the
operator `D_τ = ½ (∂_s + J ∂_t)` on the torus of shape `τ`, `Re τ > 0`, on sc-spaces `Y`, `Z` of
maps `S¹ × S¹ → E` with levels `H^{3+m}`, `H^{2+m}` (`GWMemoir.G2bRd`).

The flat coordinate `ζ = s + it` is `1`-periodic in `t`, so a cut-off in `s` places a map
`f : S¹ × S¹ → E` on the cylinder `ℝ × S¹`, where the estimate `GWMemoir.cyl_estimate` for
`∂_s + J ∂_t` holds.

* `g2b_F χ τ ℓ f (s, t) = χ(s) ℓ(f(π_τ(s + it)))`; **`G2bRd.exists_cut`**: a bounded operator
  from level `m` into `H^k(ℝ × S¹)`; `g2b_crOp_F`: `(∂_s + J ∂_t)` of it.
* `G2bCut.estimate`, **`g2b_closed`**: if `w_j → a` and `D_τ w_j → b` in `H^{2+m}`, then
  `a ∈ H^{3+m}` and `D_τ a = b`.
* **`g2b_estimate`**: `‖w‖_{3+m} ≤ C (‖w‖_{2+m} + ‖D_τ w‖_{2+m})`.
* **`g2b_onto`**: every `z` of level `m` is `D_τ w + v` with `w` of level `m` and `v ∈ E`.
* **`g2b_cok`**: the constants are the kernel of `D_τ` and a complement of its range
  (`GWMemoir.G1xaCok`).  Hence **`g2b_isScFredholm`**, `g2b_isRegularizing`,
  **`g2b_scIndex`** `= 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The flat coordinate on the cylinder -/

section Flat

/-- `(s, t) ↦` the coordinates `(p, q)` of `ζ = s + it = p τ + q i`, linear. -/
def g2b_ps (τ : ℂ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (g2b_uv τ).comp (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

/-- The inverse of `g2b_ps τ`. -/
def g2b_psi (τ : ℂ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * τ.re, p.2 + τ.im * p.1)

lemma g2b_ps_apply (τ : ℂ) (p : ℝ × ℝ) :
    g2b_ps τ p = (τ.re⁻¹ * p.1, p.2 - τ.im / τ.re * p.1) := rfl

lemma g2b_ps_mk (τ : ℂ) (p : ℝ × ℝ) : g1ya_mk (g2b_ps τ p) = g1ya_pi τ ⟨p.1, p.2⟩ :=
  g2b_uv_mk τ ⟨p.1, p.2⟩

lemma g2b_ps_psi {τ : ℂ} (hτ : 0 < τ.re) (p : ℝ × ℝ) : g2b_ps τ (g2b_psi τ p) = p := by
  rw [g2b_ps_apply, g2b_psi]
  refine Prod.ext ?_ ?_
  · change τ.re⁻¹ * (p.1 * τ.re) = p.1; field_simp
  · change p.2 + τ.im * p.1 - τ.im / τ.re * (p.1 * τ.re) = p.2; field_simp; ring

lemma g2b_psi_ps {τ : ℂ} (hτ : 0 < τ.re) (p : ℝ × ℝ) : g2b_psi τ (g2b_ps τ p) = p := by
  rw [g2b_ps_apply, g2b_psi]
  refine Prod.ext ?_ ?_
  · change τ.re⁻¹ * p.1 * τ.re = p.1; field_simp
  · change p.2 - τ.im / τ.re * p.1 + τ.im * (τ.re⁻¹ * p.1) = p.2; field_simp; ring

lemma g2b_psi_contDiff (τ : ℂ) : ContDiff ℝ ∞ (g2b_psi τ) := by unfold g2b_psi; fun_prop

lemma g2b_mk_add_int (p : ℝ × ℝ) (m n : ℤ) : g1ya_mk (p + ((m : ℝ), (n : ℝ))) = g1ya_mk p := by
  rw [g1ya_mk_add]
  have : g1ya_mk ((m : ℝ), (n : ℝ)) = 0 := Prod.ext
    (by change ((m : ℝ) : UnitAddCircle) = 0; exact (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simp⟩)
    (by change ((n : ℝ) : UnitAddCircle) = 0; exact (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩)
  rw [this, add_zero]

lemma g2b_ps_per (τ : ℂ) (s t : ℝ) (n : ℤ) :
    g1ya_mk (g2b_ps τ (s, t + n)) = g1ya_mk (g2b_ps τ (s, t)) := by
  rw [← g2b_mk_add_int (g2b_ps τ (s, t)) 0 n]
  congr 1
  rw [g2b_ps_apply, g2b_ps_apply]
  refine Prod.ext ?_ ?_
  · change _ = _ + ((0 : ℤ) : ℝ); simp
  · change t + n - _ = t - _ + (n : ℝ); ring

/-- **The coordinate `ℓ ∘ f` in the flat coordinate, cut off in `s`.** -/
def g2b_F (χ : ℝ → ℝ) (τ : ℂ) (l : E →L[ℝ] ℝ) (f : G1yaT → E) (p : ℝ × ℝ) : ℝ :=
  χ p.1 * l (f (g1ya_mk (g2b_ps τ p)))

variable {χ : ℝ → ℝ} {τ : ℂ} {l : E →L[ℝ] ℝ} {k : ℕ}

lemma g2b_F_per (f : G1yaT → E) (s t : ℝ) (n : ℤ) :
    g2b_F χ τ l f (s, t + n) = g2b_F χ τ l f (s, t) := by
  simp only [g2b_F, g2b_ps_per]

lemma g2b_F_per1 (f : G1yaT → E) (s t : ℝ) :
    g2b_F χ τ l f (s, t + 1) = g2b_F χ τ l f (s, t) := by
  simpa using g2b_F_per (χ := χ) (τ := τ) (l := l) f s t 1

lemma g2b_F_continuous (hχ : ContDiff ℝ ∞ χ) {f : G1yaT → E} (hf : Continuous f) :
    Continuous (g2b_F χ τ l f) :=
  (hχ.continuous.comp continuous_fst).mul (l.continuous.comp (hf.comp
    (g1ya_mk_continuous.comp (g2b_ps τ).continuous)))

lemma g2b_F_class (hχ : ContDiff ℝ ∞ χ) (hτ : 0 < τ.re) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E k)
    (z : ℝ × ℝ) : SobInvAt saGL k (g2b_F χ τ l f) z := by
  have h1 := (hf (g2b_ps τ z)).comp (L₁ := saGL) (ψ := g2b_ps τ) (φ := g2b_psi τ) rfl
    (Eventually.of_forall fun q => ⟨(g2b_ps τ).contDiff.contDiffAt, g2b_psi_ps hτ q,
      (g2b_psi_contDiff τ).differentiable (by simp) _⟩)
  exact (gwIsoIR_sobInvAt_clm h1 l).smul (h := fun p => χ p.1)
    (Eventually.of_forall fun _ => (hχ.comp contDiff_fst).contDiffAt)

/-- **The class of `f` from the classes of its cut-off coordinates**: `χ = 1` near `[0, Re τ]`. -/
theorem g2b_mem_of_F (hτ : 0 < τ.re) (h1 : ∀ s ∈ Ioo (-1) (τ.re + 1), χ s = 1) {f : G1yaT → E}
    (h : ∀ i z, SobInvAt saGL k (g2b_F χ τ (p1wiCo E i) f) z) : f ∈ g1ya_Hk E k := by
  intro q₀
  set n : ℤ := ⌊q₀.1⌋
  set θ : ℝ × ℝ → ℝ × ℝ := fun q => g2b_psi τ (q + (((-n : ℤ) : ℝ), ((0 : ℤ) : ℝ))) with hθ
  set z := θ q₀ with hz
  have hz1 : z.1 ∈ Ioo (-1) (τ.re + 1) := by
    have e : z.1 = Int.fract q₀.1 * τ.re := by
      rw [hz, hθ]
      change (q₀.1 + ((-n : ℤ) : ℝ)) * τ.re = _
      rw [Int.fract]; push_cast; ring
    have h2 := Int.fract_nonneg q₀.1
    have h3 := (Int.fract_lt_one q₀.1).le
    rw [e]
    exact ⟨by nlinarith, by nlinarith⟩
  have h2 : SobInvAt saGL k (fun p => f (g1ya_mk (g2b_ps τ p))) z := p1wi_of_coord fun i => by
    refine (h i z).congr ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz1)]
      with p hp
    rw [g2b_F, h1 _ hp, one_mul]
  have h3 := h2.comp (L₁ := saGL) (ψ := θ)
    (φ := fun p => g2b_ps τ p - (((-n : ℤ) : ℝ), ((0 : ℤ) : ℝ))) (w := q₀) rfl
    (Eventually.of_forall fun q => ⟨((g2b_psi_contDiff τ).comp
      (contDiff_id.add contDiff_const)).contDiffAt, by
        change g2b_ps τ (g2b_psi τ _) - _ = q
        rw [g2b_ps_psi hτ, add_sub_cancel_right],
      ((g2b_ps τ).differentiable _).sub_const _⟩)
  refine h3.congr (Eventually.of_forall fun q => ?_)
  change f (g1ya_mk (g2b_ps τ (g2b_psi τ _))) = f (g1ya_mk q)
  rw [g2b_ps_psi hτ, g2b_mk_add_int]

/-- The derivatives of the cut-off coordinates. -/
lemma g2b_F_hasFDerivAt (hχ : ContDiff ℝ ∞ χ) {f : G1yaT → E} (hf : G2bC1 f) (p : ℝ × ℝ) :
    HasFDerivAt (g2b_F χ τ l f)
      (χ p.1 • l.comp ((fderiv ℝ (fun q => f (g1ya_mk q)) (g2b_ps τ p)).comp (g2b_ps τ)) +
        l (f (g1ya_mk (g2b_ps τ p))) • (deriv χ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => χ p.1) (deriv χ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ((hχ.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_fst
  exact h1.mul (l.hasFDerivAt.comp p (g2b_D_lin hf (g2b_ps τ) p))

lemma g2b_ps_s (τ : ℂ) : g2b_ps τ (1, 0) = (τ.re⁻¹, -(τ.im / τ.re)) := by
  rw [g2b_ps_apply]; ext <;> simp

lemma g2b_ps_t (τ : ℂ) : g2b_ps τ (0, 1) = (0, 1) := by
  rw [g2b_ps_apply]; ext <;> simp

/-- **Classical and weak derivatives** of elements of `H^{k+1}`, `k ≥ 2`. -/
lemma g2b_val_d (hk : 2 ≤ k) (a : H (k + 1) (le_refl (0 : ℝ))) {F : ℝ × ℝ → ℝ}
    (ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] F) (hF : Continuous F) :
    ((H.val (dsH k (le_refl (0 : ℝ)) a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => fderiv ℝ F p (1, 0)) ∧
      ((H.val (dtH k (le_refl (0 : ℝ)) a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => fderiv ℝ F p (0, 1)) := by
  set b : H 3 (le_refl (0 : ℝ)) := inclH le_rfl le_rfl (by omega : 3 ≤ k + 1) le_rfl a
  have hd := p1wi_H3_d b (F := F) ha isOpen_openStrip subset_rfl hF.continuousOn
  constructor
  · rw [val_dsH_eq a b rfl]
    filter_upwards [gwIsoQ_repH_ae (dsH 2 (le_refl (0 : ℝ)) b), ae_openStrip] with p h1 h2
    rw [h1, (hd p h2).fderiv]
    simp
  · rw [val_dtH_eq a b rfl]
    filter_upwards [gwIsoQ_repH_ae (dtH 2 (le_refl (0 : ℝ)) b), ae_openStrip] with p h1 h2
    rw [h1, (hd p h2).fderiv]
    simp

/-- The matrix of `J` reproduces the coordinates of `J x`. -/
lemma g2b_Jm_sum (J : E →L[ℝ] E) (i : Fin (finrank ℝ E)) (x : E) :
    ∑ j, Jm J i j * p1wiCo E j x = p1wiCo E i (J x) := by
  conv_rhs => rw [← p1wiCo_sum x]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **`(∂_s + J ∂_t)` of the cut-off coordinates**: `2 χ · (D_τ f) + χ' · f`. -/
theorem g2b_crOp_F (hk : 2 ≤ k) (hχ : ContDiff ℝ ∞ χ) (J : E →L[ℝ] E) {f : G1yaT → E}
    (hf : G2bC1 f) (g : Fin (finrank ℝ E) → H (k + 1) (le_refl (0 : ℝ)))
    (hg : ∀ i, (H.val (g i) : ℝ × ℝ → ℝ) =ᵐ[cyl] g2b_F χ τ (p1wiCo E i) f)
    (i : Fin (finrank ℝ E)) :
    (H.val (crOp k (Jm J) g i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      2 * g2b_F χ τ (p1wiCo E i) (g2b_dbar τ J f) p + g2b_F (deriv χ) τ (p1wiCo E i) f p := by
  have hv : H.val (crOp k (Jm J) g i) = H.val (dsH k (le_refl (0 : ℝ)) (g i)) +
      ∑ j, Jm J i j • H.val (dtH k (le_refl (0 : ℝ)) (g j)) :=
    (map_add (valCLM k (le_refl (0 : ℝ))) _ _).trans (congrArg _
      ((map_sum (valCLM k (le_refl (0 : ℝ))) _ _).trans
        (Finset.sum_congr rfl fun j _ => map_smul (valCLM k (le_refl (0 : ℝ))) _ _)))
  have h1 := (g2b_val_d hk (g i) (hg i) (g2b_F_continuous hχ hf.cont)).1
  have h2 : ∀ᵐ p ∂cyl, ∀ j, (H.val (dtH k (le_refl (0 : ℝ)) (g j)) : ℝ × ℝ → ℝ) p =
      fderiv ℝ (g2b_F χ τ (p1wiCo E j) f) p (0, 1) := ae_all_iff.2 fun j =>
    (g2b_val_d hk (g j) (hg j) (g2b_F_continuous hχ hf.cont)).2
  have h3 : ∀ᵐ p ∂cyl, ∀ j,
      ((Jm J i j • H.val (dtH k (le_refl (0 : ℝ)) (g j)) : Lp ℝ 2 cyl) : ℝ × ℝ → ℝ) p =
        Jm J i j * (H.val (dtH k (le_refl (0 : ℝ)) (g j)) : ℝ × ℝ → ℝ) p := ae_all_iff.2 fun j => by
    filter_upwards [Lp.coeFn_smul (Jm J i j) (H.val (dtH k (le_refl (0 : ℝ)) (g j)))] with p hp
    rw [hp]; rfl
  rw [hv]
  filter_upwards [h1, h2, h3, Lp.coeFn_add (H.val (dsH k (le_refl (0 : ℝ)) (g i)))
    (∑ j, Jm J i j • H.val (dtH k (le_refl (0 : ℝ)) (g j))),
    Lp.coeFn_finsetSum Finset.univ fun j => Jm J i j • H.val (dtH k (le_refl (0 : ℝ)) (g j))]
    with p e1 e2 e3 e4 e5
  rw [e4, Pi.add_apply, e5, Finset.sum_apply, e1]
  simp only [e3, e2]
  have d : ∀ j v, fderiv ℝ (g2b_F χ τ (p1wiCo E j) f) p v = χ p.1 *
      p1wiCo E j (g2b_D (g2b_ps τ v) f (g1ya_mk (g2b_ps τ p))) +
        deriv χ p.1 * v.1 * p1wiCo E j (f (g1ya_mk (g2b_ps τ p))) := fun j v => by
    rw [(g2b_F_hasFDerivAt hχ hf p).fderiv, g2b_D_mk]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst']
    ring
  simp only [d, g2b_ps_s, g2b_ps_t, mul_zero, zero_mul, add_zero, mul_one]
  have e6 : ∑ j, Jm J i j * (χ p.1 * p1wiCo E j (g2b_D (0, 1) f (g1ya_mk (g2b_ps τ p)))) =
      χ p.1 * p1wiCo E i (J (g2b_D (0, 1) f (g1ya_mk (g2b_ps τ p)))) := by
    rw [← g2b_Jm_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e6, g2b_D_dir τ.re⁻¹]
  simp only [g2b_F, g2b_dbar, map_smul, map_add, map_sub, neg_smul, map_neg, smul_eq_mul]
  ring

end Flat

/-! ## 2. The cut-off operators -/

section Cut

variable {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}
  {τ : ℂ} (hτ : 0 < τ.re)

include hτ in
/-- **The cut-off coordinates as bounded operators** from level `m` into `H^k(ℝ × S¹)`,
`k ≤ r + m`. -/
theorem G2bRd.exists_cut {r : ℕ} (hY : G2bRd Y r R) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {a b : ℝ}
    (h0 : ∀ s ∉ Icc a b, χ s = 0) (l : E →L[ℝ] ℝ) {k m : ℕ} (hk : k ≤ r + m) :
    ∃ C : Y m →L[ℝ] H k (le_refl (0 : ℝ)), ∀ y,
      (H.val (C y) : ℝ × ℝ → ℝ) =ᵐ[cyl] g2b_F χ τ l (R (Y.toBase m y)) := by
  choose c hc using fun y : Y m => gwIsoIL_good_per (k := k) (a := a) (b := b)
    (F := g2b_F χ τ l (R (Y.toBase m y))) (g2b_F_per _)
    (fun x hx => by rw [g2b_F, h0 _ hx, zero_mul])
    (g2b_F_class hχ hτ (g2b_Hk_mono hk (hY.lvl m y))) (le_refl (0 : ℝ))
  let L : Y m →ₗ[ℝ] H k (le_refl (0 : ℝ)) :=
    { toFun := c
      map_add' := fun x y => valCLM_injective (Lp.ext (by
        rw [map_add]
        refine (hc (x + y)).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        filter_upwards [hc x, hc y] with p h1 h2
        change _ = (H.val (c x) : ℝ × ℝ → ℝ) p + (H.val (c y) : ℝ × ℝ → ℝ) p
        rw [h1, h2]
        simp only [g2b_F, map_add, Pi.add_apply]
        ring))
      map_smul' := fun r x => valCLM_injective (Lp.ext (by
        rw [RingHom.id_apply, map_smul]
        refine (hc (r • x)).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
        filter_upwards [hc x] with p h1
        change _ = r * (H.val (c x) : ℝ × ℝ → ℝ) p
        rw [h1]
        simp only [g2b_F, map_smul, Pi.smul_apply, smul_eq_mul]
        ring)) }
  exact ⟨gwIsoQ_clmOfAe L (fun y => g2b_F χ τ l (R (Y.toBase m y))) hc fun p =>
    continuous_const.mul (l.continuous.comp (hY.cont_lvl m _)), hc⟩

variable (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) (J : E →L[ℝ] E) (hJ : ∀ x, J (J x) = -x)

lemma g2b_isCxMat {J : E →L[ℝ] E} (hJ : ∀ x, J (J x) = -x) : IsCxMat (Jm J) := by
  have := isCxMat_Jc (J₀ := J) (ContinuousLinearMap.ext fun x => by simp [hJ]) (b := 1)
    (by norm_num)
  simp only [one_mul] at this
  exact this

/-- **The cut-off operators for one `τ`**: `M_i` on `Y_m` with values in `H^{3+m}`, `A_i` on `Z_m`
for the cut-off `χ` and `B_i` for `χ'`, with values in `H^{2+m}`, and
`(∂_s + J∂_t) (M_i w)_i = 2 A (D_τ w) + B w`. -/
structure G2bCut (τ : ℂ) (m : ℕ) where
  /-- the cut-off -/
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  one : ∀ s ∈ Ioo (-1) (τ.re + 1), χ s = 1
  /-- the operator on `Y_m` -/
  M : Fin (finrank ℝ E) → Y m →L[ℝ] H (2 + m + 1) (le_refl (0 : ℝ))
  /-- the operator on `Z_m` for `χ` -/
  A : Fin (finrank ℝ E) → Z m →L[ℝ] H (2 + m) (le_refl (0 : ℝ))
  /-- the operator on `Z_m` for `χ'` -/
  B : Fin (finrank ℝ E) → Z m →L[ℝ] H (2 + m) (le_refl (0 : ℝ))
  hM : ∀ i y, (H.val (M i y) : ℝ × ℝ → ℝ) =ᵐ[cyl] g2b_F χ τ (p1wiCo E i) (R (Y.toBase m y))
  hA : ∀ i z, (H.val (A i z) : ℝ × ℝ → ℝ) =ᵐ[cyl] g2b_F χ τ (p1wiCo E i) (S (Z.toBase m z))
  hB : ∀ i z, (H.val (B i z) : ℝ × ℝ → ℝ) =ᵐ[cyl]
    g2b_F (deriv χ) τ (p1wiCo E i) (S (Z.toBase m z))

include hτ hY hZ in
theorem g2b_exists_cut (m : ℕ) : Nonempty (G2bCut (Y := Y) (Z := Z) (R := R) (S := S) τ m) := by
  obtain ⟨χ, hχ, h0, h1, -⟩ := exists_cutoff (a := -2) (c := -1) (d := τ.re + 1) (b := τ.re + 2)
    (by norm_num) (by linarith) (by linarith)
  have hz : ∀ s ∉ Icc (-2) (τ.re + 2), χ s = 0 := fun s hs => h0 s (by
    by_contra h
    push Not at h
    exact hs ⟨h.1.le, h.2.le⟩)
  have hz' : ∀ s ∉ Icc (-2) (τ.re + 2), deriv χ s = 0 := fun s hs => by
    have : χ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with x hx using hz x hx
    rw [this.deriv_eq, deriv_const]
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
  choose M hM using fun i => hY.exists_cut hτ hχ hz (p1wiCo E i) (k := 2 + m + 1) (m := m)
    (by omega)
  choose A hA using fun i => hZ.exists_cut hτ hχ hz (p1wiCo E i) (k := 2 + m) (m := m) le_rfl
  choose B hB using fun i => hZ.exists_cut hτ hχ' hz' (p1wiCo E i) (k := 2 + m) (m := m) le_rfl
  exact ⟨⟨χ, hχ, fun s hs => (h1 s (Ioo_subset_Icc_self hs)).1, M, A, B, hM, hA, hB⟩⟩

namespace G2bCut

variable {m : ℕ} (C : G2bCut (Y := Y) (Z := Z) (R := R) (S := S) τ m)

/-- `(∂_s + J ∂_t) M w = 2 A (D_τ w) + B w`. -/
lemma crOp_M (y : Y m) (i : Fin (finrank ℝ E)) :
    crOp (2 + m) (Jm J) (fun i => C.M i y) i =
      (2 : ℝ) • C.A i (g2b_op hY hZ J τ m y) + C.B i (g2b_incl hY hZ m y) := by
  apply valCLM_injective
  refine Lp.ext ?_
  rw [map_add, map_smul]
  refine (g2b_crOp_F (by omega) C.smooth J (hY.c1 le_rfl (Y.toBase m y)) _
    (fun i => C.hM i y) i).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [C.hA i (g2b_op hY hZ J τ m y), C.hB i (g2b_incl hY hZ m y),
    Lp.coeFn_smul (2 : ℝ) (valCLM (2 + m) (le_refl (0 : ℝ)) (C.A i (g2b_op hY hZ J τ m y)))]
    with p h1 h2 h3
  rw [Pi.add_apply, h3]
  change _ = 2 * (H.val (C.A i _) : ℝ × ℝ → ℝ) p + (H.val (C.B i _) : ℝ × ℝ → ℝ) p
  rw [h1, h2, g2b_op_rd, g2b_incl_rd]

/-- `M w` and `A w` are the same function. -/
lemma val_M (y : Y m) (i : Fin (finrank ℝ E)) :
    valCLM _ (le_refl (0 : ℝ)) (C.M i y) = valCLM _ (le_refl (0 : ℝ))
      (C.A i (g2b_incl hY hZ m y)) := by
  refine Lp.ext ((C.hM i y).trans ?_)
  have := C.hA i (g2b_incl hY hZ m y)
  rw [g2b_incl_rd] at this
  exact this.symm

include hJ in
/-- **The estimate for `M`**: `‖M w‖_{3+m} ≤ K (‖w‖_{2+m} + ‖D_τ w‖_{2+m})`. -/
theorem estimate : ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : Y m) (i : Fin (finrank ℝ E)),
    ‖C.M i y‖ ≤ K * (‖g2b_incl hY hZ m y‖ + ‖g2b_op hY hZ J τ m y‖) := by
  obtain ⟨c, hc⟩ := cyl_estimate _ (g2b_isCxMat hJ) (2 + m)
  set a := ∑ i, ‖C.A i‖
  set b := ∑ i, ‖C.B i‖
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨|c| * (2 * a + b), by positivity, fun y i => ?_⟩
  set u := ‖g2b_incl hY hZ m y‖
  set v := ‖g2b_op hY hZ J τ m y‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have h1 : ∑ l, ‖H.val (C.M l y)‖ ≤ a * u := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    have e : ‖H.val (C.M l y)‖ = ‖valCLM _ (le_refl (0 : ℝ)) (C.A l (g2b_incl hY hZ m y))‖ :=
      congrArg norm (C.val_M hY hZ y l)
    rw [e]
    have h2 : ‖H.val (C.A l (g2b_incl hY hZ m y))‖ ≤ ‖C.A l (g2b_incl hY hZ m y)‖ :=
      ((valCLM (2 + m) (le_refl (0 : ℝ))).le_of_opNorm_le
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) _).trans (one_mul _).le
    exact h2.trans ((C.A l).le_opNorm _)
  have h2 : ∑ l, ‖crOp (2 + m) (Jm J) (fun i => C.M i y) l‖ ≤ 2 * a * v + b * u := by
    calc _ ≤ ∑ l, (2 * (‖C.A l‖ * v) + ‖C.B l‖ * u) := Finset.sum_le_sum fun l _ => by
          rw [C.crOp_M hY hZ J y l]
          refine (norm_add_le _ _).trans (add_le_add ?_ ((C.B l).le_opNorm _))
          rw [norm_smul, Real.norm_eq_abs, abs_two]
          exact mul_le_mul_of_nonneg_left ((C.A l).le_opNorm _) zero_le_two
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
          ring
  refine (hc (fun i => C.M i y) i).trans ?_
  calc c * (∑ l, ‖H.val (C.M l y)‖ + ∑ l, ‖crOp (2 + m) (Jm J) (fun i => C.M i y) l‖) ≤
        |c| * (∑ l, ‖H.val (C.M l y)‖ + ∑ l, ‖crOp (2 + m) (Jm J) (fun i => C.M i y) l‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ ≤ |c| * (a * u + (2 * a * v + b * u)) := by gcongr
    _ ≤ |c| * ((2 * a + b) * (u + v)) := by
        gcongr
        nlinarith [mul_nonneg ha hu, mul_nonneg hb hv]
    _ = _ := by ring

end G2bCut

include hτ hJ in
/-- **`D_τ` is closed from `H^{2+m}` to `H^{2+m}`, with domain `H^{3+m}`.** -/
theorem g2b_closed {m : ℕ} {y : ℕ → Y m} {a b : Z m}
    (ha : Tendsto (fun j => g2b_incl hY hZ m (y j)) atTop (𝓝 a))
    (hb : Tendsto (fun j => g2b_op hY hZ J τ m (y j)) atTop (𝓝 b)) :
    ∃ x : Y m, g2b_incl hY hZ m x = a ∧ g2b_op hY hZ J τ m x = b := by
  obtain ⟨C⟩ := g2b_exists_cut hτ hY hZ m
  obtain ⟨K, hK0, hK⟩ := C.estimate hY hZ J hJ
  -- the cut-off coordinates converge in `H^{3+m}`
  have hcau : ∀ i, CauchySeq fun j => C.M i (y j) := fun i => by
    have h1 := ha.cauchySeq
    have h2 := hb.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 h2 ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := h1 (ε / (2 * (K + 1))) (by positivity)
    obtain ⟨N₂, hN₂⟩ := h2 (ε / (2 * (K + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun p hp q hq => ?_⟩
    have a1 := hN₁ p ((le_max_left _ _).trans hp) q ((le_max_left _ _).trans hq)
    have a2 := hN₂ p ((le_max_right _ _).trans hp) q ((le_max_right _ _).trans hq)
    rw [dist_eq_norm, ← map_sub] at a1 a2 ⊢
    calc ‖C.M i (y p - y q)‖ ≤ K * (‖g2b_incl hY hZ m (y p - y q)‖ +
          ‖g2b_op hY hZ J τ m (y p - y q)‖) := hK _ i
      _ ≤ K * (ε / (2 * (K + 1)) + ε / (2 * (K + 1))) := by gcongr
      _ = ε * (K / (K + 1)) := by field_simp; ring
      _ < ε * 1 := by
          gcongr
          rw [div_lt_one (by positivity)]; linarith
      _ = ε := mul_one ε
  choose g hg using fun i => cauchySeq_tendsto_of_complete (hcau i)
  -- the limits are the cut-off coordinates of `a`
  have hval : ∀ i, valCLM _ (le_refl (0 : ℝ)) (g i) = valCLM _ (le_refl (0 : ℝ)) (C.A i a) := by
    intro i
    have t1 := ((valCLM (2 + m + 1) (le_refl (0 : ℝ))).continuous.tendsto _).comp (hg i)
    have t2 := (((valCLM (2 + m) (le_refl (0 : ℝ))).comp (C.A i)).continuous.tendsto a).comp ha
    refine tendsto_nhds_unique t1 (t2.congr fun j => ?_)
    exact (C.val_M hY hZ (y j) i).symm
  have hgF : ∀ i, (H.val (g i) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      g2b_F C.χ τ (p1wiCo E i) (S (Z.toBase m a)) := fun i => by
    have : H.val (g i) = H.val (C.A i a) := hval i
    rw [this]
    exact C.hA i a
  have hSa : Continuous (S (Z.toBase m a)) := g1ya_Hk_continuous (hZ.lvl m a)
  have hmem : S (Z.toBase m a) ∈ g1ya_Hk E (2 + m + 1) := g2b_mem_of_F hτ C.one fun i z =>
    gwIsoQOS_rep_sobInvAt (g i) (g2b_F_continuous C.smooth hSa) (g2b_F_per1 _) (hgF i) z
  obtain ⟨x, hx⟩ := hY.ex m _ (by rwa [show 3 + m = 2 + m + 1 by omega])
  have hxa : g2b_incl hY hZ m x = a := hZ.inj_lvl (by rw [g2b_incl_rd, hx])
  refine ⟨x, hxa, ?_⟩
  -- the limit of `(∂_s + J∂_t) M w_j`
  have hMx : ∀ i, C.M i x = g i := fun i => valCLM_injective (by
    rw [C.val_M hY hZ, hxa, hval])
  have hAb : ∀ i, C.A i (g2b_op hY hZ J τ m x) = C.A i b := fun i => by
    have t1 : Tendsto (fun j => crOp (2 + m) (Jm J) (fun i => C.M i (y j)) i) atTop
        (𝓝 (crOp (2 + m) (Jm J) g i)) := by
      unfold crOp
      exact (((dsH (2 + m) (le_refl (0 : ℝ))).continuous.tendsto _).comp (hg i)).add
        (tendsto_finsetSum _ fun l _ =>
          (((dtH (2 + m) (le_refl (0 : ℝ))).continuous.tendsto _).comp (hg l)).const_smul _)
    have t2 : Tendsto (fun j => (2 : ℝ) • C.A i (g2b_op hY hZ J τ m (y j)) +
        C.B i (g2b_incl hY hZ m (y j))) atTop (𝓝 ((2 : ℝ) • C.A i b + C.B i a)) :=
      ((((C.A i).continuous.tendsto _).comp hb).const_smul _).add
        (((C.B i).continuous.tendsto _).comp ha)
    have e := tendsto_nhds_unique t1 (t2.congr fun j => (C.crOp_M hY hZ J (y j) i).symm)
    have e2 := C.crOp_M hY hZ J x i
    rw [show (fun i => C.M i x) = g from funext hMx, e, hxa] at e2
    exact (smul_right_injective _ (two_ne_zero (α := ℝ)) (add_right_cancel e2)).symm
  refine hZ.inj_lvl ?_
  set f₁ := S (Z.toBase m (g2b_op hY hZ J τ m x)) with hf₁
  set f₂ := S (Z.toBase m b) with hf₂
  have hF : ∀ i, g2b_F C.χ τ (p1wiCo E i) f₁ = g2b_F C.χ τ (p1wiCo E i) f₂ := fun i => by
    refine gwIsoQ_rep_unique (g2b_F_continuous C.smooth (g1ya_Hk_continuous (hZ.lvl m _)))
      (g2b_F_continuous C.smooth (g1ya_Hk_continuous (hZ.lvl m _))) (g2b_F_per1 _)
      (g2b_F_per1 _) ((C.hA i _).symm.trans ?_)
    rw [hAb i]
    exact C.hA i b
  funext t
  obtain ⟨q, rfl⟩ := g1ya_mk_surjective t
  set p := g2b_psi τ (q + (((-⌊q.1⌋ : ℤ) : ℝ), ((0 : ℤ) : ℝ))) with hp
  have hp1 : p.1 ∈ Ioo (-1) (τ.re + 1) := by
    have e : p.1 = Int.fract q.1 * τ.re := by
      rw [hp]
      change (q.1 + ((-⌊q.1⌋ : ℤ) : ℝ)) * τ.re = _
      rw [Int.fract]; push_cast; ring
    have h2 := Int.fract_nonneg q.1
    have h3 := (Int.fract_lt_one q.1).le
    rw [e]
    exact ⟨by nlinarith, by nlinarith⟩
  have hpq : g1ya_mk (g2b_ps τ p) = g1ya_mk q := by
    rw [hp, g2b_ps_psi hτ, g2b_mk_add_int]
  rw [← p1wiCo_sum (f₁ (g1ya_mk q)), ← p1wiCo_sum (f₂ (g1ya_mk q))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 := congrFun (hF i) p
  rw [g2b_F, g2b_F, C.one _ hp1, one_mul, one_mul, hpq] at h4
  rw [h4]

lemma g2b_incl_injective (m : ℕ) : Injective (g2b_incl hY hZ m) := fun y y' h =>
  hY.inj_lvl (by rw [← g2b_incl_rd hY hZ, h, g2b_incl_rd])

include hτ hJ in
/-- **The elliptic estimate for `D_τ`** on every level:
`‖w‖_{3+m} ≤ K (‖w‖_{2+m} + ‖D_τ w‖_{2+m})`. -/
theorem g2b_estimate (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Y m,
    ‖y‖ ≤ K * (‖g2b_incl hY hZ m y‖ + ‖g2b_op hY hZ J τ m y‖) := by
  set Φ : Y m →L[ℝ] Z m × Z m := (g2b_incl hY hZ m).prod (g2b_op hY hZ J τ m)
  have hinj : Injective Φ := fun y y' h => g2b_incl_injective hY hZ m (congrArg Prod.fst h)
  have hcl : IsClosed (range Φ) := by
    refine isClosed_of_closure_subset fun q hq => ?_
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hq
    choose y hy using hu
    have h1 : Tendsto (fun j => g2b_incl hY hZ m (y j)) atTop (𝓝 q.1) :=
      ((continuous_fst.tendsto q).comp hlim).congr fun j => by rw [comp_apply, ← hy j]; rfl
    have h2 : Tendsto (fun j => g2b_op hY hZ J τ m (y j)) atTop (𝓝 q.2) :=
      ((continuous_snd.tendsto q).comp hlim).congr fun j => by rw [comp_apply, ← hy j]; rfl
    obtain ⟨x, hx1, hx2⟩ := g2b_closed hτ hY hZ J hJ h1 h2
    exact ⟨x, Prod.ext hx1 hx2⟩
  obtain ⟨K, hK⟩ := Φ.antilipschitz_of_injective_of_isClosed_range hinj hcl
  refine ⟨K, K.2, fun y => ?_⟩
  have h1 := hK.le_mul_dist y 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-! ## 3. Constants, the kernel and the range -/

/-- The constant maps on level `m`. -/
theorem G2bRd.exists_const {r : ℕ} (hY : G2bRd Y r R) (m : ℕ) :
    ∃ c : E →ₗ[ℝ] Y m, ∀ e, R (Y.toBase m (c e)) = fun _ => e := by
  choose f hf using fun e : E => hY.ex m (fun _ => e) (g2b_const_mem e)
  exact ⟨{ toFun := f
           map_add' := fun x y => hY.inj_lvl (by rw [map_add, map_add, hf, hf, hf]; rfl)
           map_smul' := fun a x => hY.inj_lvl (by
             rw [map_smul, map_smul, hf, hf, RingHom.id_apply]; rfl) }, hf⟩

/-- The constant maps on level `m`, linear. -/
def G2bRd.cst {r : ℕ} (hY : G2bRd Y r R) (m : ℕ) : E →ₗ[ℝ] Y m := (hY.exists_const m).choose

lemma G2bRd.cst_rd {r : ℕ} (hY : G2bRd Y r R) (m : ℕ) (e : E) :
    R (Y.toBase m (hY.cst m e)) = fun _ => e := (hY.exists_const m).choose_spec e

lemma G2bRd.cst_incl {r : ℕ} (hY : G2bRd Y r R) (m : ℕ) (e : E) :
    Y.incl m (hY.cst (m + 1) e) = hY.cst m e :=
  hY.inj_lvl (by rw [← Y.toBase_succ, hY.cst_rd, hY.cst_rd])

/-- The inclusion `H^{3+m} ⊂ H^{2+m}` is compact. -/
theorem g2b_incl_compact (m : ℕ) : IsCompactOperator (g2b_incl hY hZ m) := by
  choose f hf using fun y : Y m => hZ.ex (m + 1) (R (Y.toBase m y))
    (by have := hY.lvl m y; rwa [show 3 + m = 2 + (m + 1) by omega] at this)
  let L : Y m →ₗ[ℝ] Z (m + 1) :=
    { toFun := f
      map_add' := fun x y => hZ.inj_lvl (by rw [map_add, map_add, hf, hf, hf, map_add, map_add])
      map_smul' := fun c x => hZ.inj_lvl (by
        rw [map_smul, map_smul, hf, hf, map_smul, map_smul, RingHom.id_apply]) }
  have hL : Continuous L := gwIsoQ_continuous_of_sep (hZ.ev (m + 1))
    (fun y y' h => hZ.inj_lvl (funext fun t => h t)) L fun t => by
      have : (fun y => hZ.ev (m + 1) t (L y)) = fun y => R (Y.toBase m y) t :=
        funext fun y => congrFun (hf y) t
      rw [this]; exact hY.cont_lvl m t
  have e : (g2b_incl hY hZ m : Y m → Z m) = Z.incl m ∘ (⟨L, hL⟩ : Y m →L[ℝ] Z (m + 1)) :=
    funext fun y => hZ.inj_lvl (by
      rw [g2b_incl_rd]
      exact (hf y).symm)
  rw [e]
  exact (Z.incl_isCompactOperator m).comp_clm _

include hτ hJ in
/-- **`D_τ w + v = 0` only for `v = 0` and `w` constant.** -/
theorem g2b_op_ker (m : ℕ) {y : Y m} {v : E} (h : g2b_op hY hZ J τ m y + hZ.cst m v = 0) :
    v = 0 ∧ ∃ e, y = hY.cst m e := by
  have h1 := congrArg (fun z => S (Z.toBase m z)) h
  simp only [map_add, map_zero, g2b_op_rd, hZ.cst_rd] at h1
  obtain ⟨hv, hc⟩ := g2b_ker J hJ hτ (hY.c1 le_rfl (Y.toBase m y)) (v := v) fun t => congrFun h1 t
  exact ⟨hv, R (Y.toBase m y) 0, hY.inj_lvl (by
    rw [hY.cst_rd]; exact funext fun t => hc t 0)⟩

include hτ hJ in
/-- **Every form is `D_τ w + v`** with `v ∈ E` constant, on every level. -/
theorem g2b_onto (m : ℕ) (z : Z m) :
    ∃ (y : Y m) (v : E), g2b_op hY hZ J τ m y + hZ.cst m v = z := by
  set W : E →L[ℝ] Z m := LinearMap.toContinuousLinearMap (hZ.cst m)
  set A : Y m × E →L[ℝ] Z m := (g2b_op hY hZ J τ m).comp (ContinuousLinearMap.fst ℝ _ _) +
    W.comp (ContinuousLinearMap.snd ℝ _ _) with hA
  have hAa : ∀ p, A p = g2b_op hY hZ J τ m p.1 + hZ.cst m p.2 := fun p => rfl
  set K : Y m × E →L[ℝ] Z m × E := (g2b_incl hY hZ m).prodMap (ContinuousLinearMap.id ℝ E)
  have hK : IsCompactOperator K := by
    have h1 : IsCompactOperator (((ContinuousLinearMap.inl ℝ (Z m) E).comp
        (g2b_incl hY hZ m)).comp (ContinuousLinearMap.fst ℝ (Y m) E)) :=
      ((g2b_incl_compact hY hZ m).clm_comp (ContinuousLinearMap.inl ℝ (Z m) E)).comp_clm
        (ContinuousLinearMap.fst ℝ (Y m) E)
    have h2 : IsCompactOperator (((ContinuousLinearMap.inr ℝ (Z m) E).comp
        (ContinuousLinearMap.id ℝ E)).comp (ContinuousLinearMap.snd ℝ (Y m) E)) :=
      (((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := E)).2
        inferInstance).clm_comp (ContinuousLinearMap.inr ℝ (Z m) E)).comp_clm
          (ContinuousLinearMap.snd ℝ (Y m) E)
    have h3 := h1.add h2
    have e : (K : Y m × E → Z m × E) = _ := funext fun p =>
      (Prod.ext (add_zero _).symm (zero_add _).symm : K p =
        (g2b_incl hY hZ m p.1, (0 : E)) + ((0 : Z m), p.2))
    rw [e]
    exact h3
  obtain ⟨c, hc0, hc⟩ := g2b_estimate hτ hY hZ J hJ m
  have hker : FiniteDimensional ℝ A.ker := by
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range
      ((hY.cst m).prod (0 : E →ₗ[ℝ] E))) fun p hp => ?_
    obtain ⟨h1, e, he⟩ := g2b_op_ker hτ hY hZ J hJ m (y := p.1) (v := p.2) hp
    exact ⟨e, Prod.ext he.symm h1.symm⟩
  have hest : ∀ p, ‖p‖ ≤ ((c + 1) * (2 + ‖W‖)) * (‖A p‖ + ‖K p‖) := fun p => by
    have k1 : ‖g2b_incl hY hZ m p.1‖ ≤ ‖K p‖ := norm_fst_le (K p)
    have k2 : ‖p.2‖ ≤ ‖K p‖ := norm_snd_le (K p)
    have k3 : ‖g2b_op hY hZ J τ m p.1‖ ≤ ‖A p‖ + ‖W‖ * ‖K p‖ := by
      have e : g2b_op hY hZ J τ m p.1 = A p - W p.2 := (add_sub_cancel_right _ _).symm
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ((W.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left k2 (norm_nonneg _))))
    have n1 := norm_nonneg (A p)
    have n2 := norm_nonneg (K p)
    have n3 := norm_nonneg W
    have k4 : ‖p.1‖ ≤ c * ((2 + ‖W‖) * (‖A p‖ + ‖K p‖)) := (hc p.1).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg n3 n1]) hc0)
    have k5 : ‖K p‖ ≤ (2 + ‖W‖) * (‖A p‖ + ‖K p‖) := by
      nlinarith [mul_nonneg n3 n1, mul_nonneg n3 n2]
    have k6 : 0 ≤ c * ((2 + ‖W‖) * (‖A p‖ + ‖K p‖)) := by positivity
    refine max_le ?_ ?_ <;> nlinarith
  have hcl := isClosed_range_of_estimate hK hker hest
  have hdense : Dense (A.range : Set (Z m)) := (Z.dense_smooth m).mono fun z hz => by
    have h1 : ∀ j, S (Z.toBase m z) ∈ g1ya_Hk E j := fun j => by
      obtain ⟨z', hz'⟩ := Z.mem_smoothLvl_iff.1 hz j
      rw [← hz']
      exact g2b_Hk_mono (by omega) (hZ.lvl j z')
    obtain ⟨f, v, hf, hfv⟩ := g2b_solve J hJ hτ (g2b_lift_contDiff h1)
    obtain ⟨y, hy⟩ := hY.ex m f (g2b_mem_of_smooth hf _)
    refine ⟨(y, v), hZ.inj_lvl ?_⟩
    change S (Z.toBase m (g2b_op hY hZ J τ m y + hZ.cst m v)) = _
    rw [map_add, map_add, g2b_op_rd, hZ.cst_rd, hy]
    exact funext hfv
  have huniv : (A.range : Set (Z m)) = univ := by rw [← hcl.closure_eq, hdense.closure_eq]
  obtain ⟨p, hp⟩ : z ∈ (A.range : Set (Z m)) := huniv ▸ mem_univ z
  exact ⟨p.1, p.2, hp⟩

/-- **`D_τ` with the constants as kernel and as complement of the range**, on every level. -/
def g2b_cok : G1xaCok (g2b_op hY hZ J τ) E E where
  c := hY.cst
  W := hZ.cst
  ell := hY.ev 0 0
  c_incl := hY.cst_incl
  W_incl := hZ.cst_incl
  ell_c e := congrFun (hY.cst_rd 0 e) 0
  T_c e := hZ.inj_lvl (m := 0) (by
    rw [g2b_op_rd, hY.cst_rd, g2b_dbar_const, map_zero, map_zero])
  onto := g2b_onto hτ hY hZ J hJ
  ker x v h := g2b_op_ker hτ hY hZ J hJ 0 h

include hτ hJ in
/-- **`D_τ` is sc-Fredholm.** -/
theorem g2b_isScFredholm : IsScFredholm (g2b_op hY hZ J τ) :=
  (g2b_cok hτ hY hZ J hJ).isScFredholm

include hτ hJ in
/-- **`D_τ` is regularizing.** -/
theorem g2b_isRegularizing : (g2b_op hY hZ J τ).IsRegularizing :=
  (g2b_cok hτ hY hZ J hJ).isRegularizing

include hτ hJ in
/-- **The index of `D_τ` is `0`**: kernel and cokernel are both `E`. -/
theorem g2b_scIndex : scIndex (g2b_op hY hZ J τ) = 0 := by
  rw [(g2b_cok hτ hY hZ J hJ).scIndex_eq, sub_self]

end Cut

end GWMemoir

import SFT.Building.EllipsoidPlane
import SFT.Building.PubBuilding
import SFT.Building.IndexGlueOrbitChart

/-!
# Ends of holomorphic curves in the symplectization of the ellipsoid

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Proposition 5.6 and Section 5; the target is `ℝ × S³` for the ellipsoid with weights `1` and `b`, identified with `ℂ² ∖ 0` as in
`SFT.Building.EllipsoidPlane`.

The conditions of `PubEnd` at a puncture are proved for maps of the following form: in polar coordinates `(s, t)` the map into `ℂ² ∖ 0` is `(e^τ z₁, e^{bτ} z₂)` with `τ = τ(s)` and `(z₁, z₂) = ζ(p(s), t)`, where `ζ` is smooth in `(p, t)`, `p(s) = (c₁ e^{-k₁ s}, c₂ e^{-k₂ s})`,
and `t ↦ ζ(0, t)` parametrizes the orbit.

* `EndModel`: the data; `EndModel.exists_ne`: `ζ` has no zeros for small `p`.
* `unif_of_jets`: convergence of the jets at each `t` gives uniform convergence of the derivatives, for functions with period `1` in `t`.
* `EndModel.endLimit`, `EndModel.exists_area_le`: the asymptotics, and the bound for the area of the end.
* **`EndModel.pubEnd`**; `EndModel.isDirLimit`: the limits along rays.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Uniform convergence of the derivatives -/

/-- A property which has period `1` holds for all `t` if it holds on `[0, 1]`. -/
theorem forall_of_period {P : ℝ → Prop} (hp : ∀ t (n : ℤ), P t → P (t + n)) (h : ∀ t ∈ Icc (0 : ℝ) 1, P t) (t : ℝ) : P t := by
  have h1 := hp _ ⌊t⌋ (h (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
  rwa [Int.fract_add_floor] at h1

theorem unif_of_jets {K : ℝ → ℝ → ℝ} (hper : ∀ s t, K s (t + 1) = K s t) (h : ∀ t₀, PointJetConv ⊤ atTop K (fun _ => 0) t₀) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∀ s, S ≤ s → ∀ t, |iteratedDeriv j (K s) t| ≤ ε := by
  have h1 : ∀ t₀ ∈ Icc (0 : ℝ) 1, {p : ℝ × ℝ | |iteratedDeriv j (K p.1) p.2| ≤ ε} ∈ atTop ×ˢ 𝓝 t₀ := fun t₀ _ => by
    have h2 := ((h t₀).tendsto j le_top).norm
    have h3 : iteratedFDeriv ℝ j (fun _ : ℝ => (0 : ℝ)) t₀ = 0 := by
      have := iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := j)
      exact congrFun this t₀
    rw [h3, norm_zero] at h2
    filter_upwards [h2.eventually (gt_mem_nhds hε)] with p hp
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hp
    exact hp.le
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (isCompact_Icc.mem_prod_nhdsSet_of_forall h1)
  obtain ⟨S, hS⟩ := mem_atTop_sets.1 hU
  refine ⟨S, fun s hs => forall_of_period (fun t n ht => ?_) fun t ht => hUV (mk_mem_prod (hS s hs) (subset_of_mem_nhdsSet hV ht))⟩
  have h4 : ∀ (n : ℤ) t, K s (t + n) = K s t := fun n t => by
    have := (show Function.Periodic (K s) 1 from hper s).int_mul n t
    rwa [mul_one] at this
  have h5 := congrFun (iteratedDeriv_comp_add_const (n := j) (f := K s) (s := (n : ℝ))) t
  rw [show (fun z => K s (z + (n : ℝ))) = K s from funext (h4 n)] at h5
  rwa [← h5]

namespace Ellipsoid

variable {b : ℝ}

/-! ## 2. The model of an end -/

/-- **An end**: `ζ` and `p(s) = (c₁ e^{-k₁ s}, c₂ e^{-k₂ s})`; the curve `t ↦ ζ(0, t)` lies over the loop `γ`, with `k` turns in the direction `σ = ± 1`. -/
structure EndModel (b σ : ℝ) (k : ℕ) (γ : S¹ → S3) where
  ζ : (ℝ × ℝ) × ℝ → ℂ × ℂ
  smooth : ContDiff ℝ ∞ ζ
  per : ∀ p t, ζ (p, t + 1) = ζ (p, t)
  ne : ∀ t, ζ (0, t) ≠ 0
  loop : ∀ t, sph b (ζ (0, t)) = γ ((σ * k * t : ℝ) : S¹)
  c : ℝ × ℝ
  k₁ : ℝ
  k₂ : ℝ
  k₁_pos : 0 < k₁
  k₂_pos : 0 < k₂

namespace EndModel

variable {σ : ℝ} {k : ℕ} {γ : S¹ → S3} (M : EndModel b σ k γ)

/-- `p(s)`. -/
def p (s : ℝ) : ℝ × ℝ := (M.c.1 * Real.exp (-M.k₁ * s), M.c.2 * Real.exp (-M.k₂ * s))

theorem per_int (p : ℝ × ℝ) (t : ℝ) (n : ℤ) : M.ζ (p, t + n) = M.ζ (p, t) := by
  have := (show Function.Periodic (fun t => M.ζ (p, t)) 1 from M.per p).int_mul n t
  rwa [mul_one] at this

theorem tendsto_p : Tendsto M.p atTop (𝓝 0) := by
  have h : ∀ (c : ℝ) {k : ℝ}, 0 < k → Tendsto (fun s => c * Real.exp (-k * s)) atTop (𝓝 0) := fun c k hk => by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-k * s)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)).congr fun s => ?_
      simp
    simpa using h1.const_mul c
  exact (h M.c.1 M.k₁_pos).prodMk_nhds (h M.c.2 M.k₂_pos)

/-- `ζ` has no zeros for small `p`. -/
theorem exists_ne : ∃ r : ℝ, 0 < r ∧ ∀ p : ℝ × ℝ, ‖p‖ ≤ r → ∀ t, M.ζ (p, t) ≠ 0 := by
  have h1 : ∀ t₀ ∈ Icc (0 : ℝ) 1, {q : (ℝ × ℝ) × ℝ | M.ζ q ≠ 0} ∈ 𝓝 (0 : ℝ × ℝ) ×ˢ 𝓝 t₀ := fun t₀ _ => by
    rw [← nhds_prod_eq]
    exact M.smooth.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (M.ne t₀))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (isCompact_Icc.mem_prod_nhdsSet_of_forall h1)
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  refine ⟨r, hr, fun p hp => forall_of_period (fun t n ht => by rwa [M.per_int]) fun t ht => ?_⟩
  exact hUV (mk_mem_prod (hrU (mem_closedBall_zero_iff.2 hp)) (subset_of_mem_nhdsSet hV ht))

theorem exists_ne_p : ∃ S : ℝ, 0 ≤ S ∧ ∃ r : ℝ, 0 < r ∧ (∀ p : ℝ × ℝ, ‖p‖ ≤ r → ∀ t, M.ζ (p, t) ≠ 0) ∧ ∀ s, S ≤ s → ‖M.p s‖ ≤ r := by
  obtain ⟨r, hr, h⟩ := M.exists_ne
  obtain ⟨S, hS⟩ := eventually_atTop.1 (M.tendsto_p.eventually (Metric.closedBall_mem_nhds 0 hr))
  exact ⟨max S 0, le_max_right _ _, r, hr, h, fun s hs => mem_closedBall_zero_iff.1 (hS s ((le_max_left _ _).trans hs))⟩

theorem eventually_ne (t₀ : ℝ) : ∀ᶠ q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ in 𝓝 ((0, 0), t₀), M.ζ (q.1.1, q.2) ≠ 0 := by
  have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => M.ζ (q.1.1, q.2) := M.smooth.continuous.comp (by fun_prop)
  exact h1.continuousAt.eventually (isOpen_ne.mem_nhds (show M.ζ ((((0 : ℝ × ℝ), (0 : ℝ × ℝ)), t₀).1.1, (((0 : ℝ × ℝ), (0 : ℝ × ℝ)), t₀).2) ≠ 0 from M.ne t₀))

/-- **The jets of a smooth function of `(p(s), x(s), t)`.** -/
theorem jets {G : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ} {t₀ : ℝ} (hG : ∀ᶠ q in 𝓝 ((0, 0), t₀), ContDiffAt ℝ ∞ G q) (hG0 : ∀ t, G ((0, 0), t) = 0) {x : ℝ → ℝ × ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    PointJetConv ⊤ atTop (fun s t => G ((M.p s, x s), t)) (fun _ => 0) t₀ := by
  have hid : PointJetConv ⊤ atTop (fun (_ : ℝ) (t : ℝ) => t) (fun t => t) t₀ := PointJetConv.const (Eventually.of_forall fun _ => contDiffAt_id)
  have h0 := M.tendsto_p.prodMk_nhds hx
  have h1 := PointJetConv.smooth_comp (g₂ := G) (g := fun t : ℝ => (((0 : ℝ × ℝ), (0 : ℝ × ℝ)), t)) hG ((PointJetConv.of_const h0).prodMk hid)
  exact h1.congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun t => (hG0 t).symm)

/-- **The asymptotics.** -/
theorem endLimit (hb : 1 ≤ b) {β : Bool} {P : PeriodicOrbit R3 S3} (M : EndModel b (sgn β) P.k γ) {τ : ℝ → ℝ} (hτ : Tendsto (fun s => τ s / s) atTop (𝓝 (sgn β * P.T))) {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → S3}
    (ha : ∀ s t, a (s, t) = τ s + lev b (M.ζ (M.p s, t))) (hu : ∀ s t, u (s, t) = sph b (M.ζ (M.p s, t))) : EndLimit β P γ a u where
  lim_u f hf j ε hε := by
    refine unif_of_jets (K := fun s t => f (u (s, t)) - f (γ ((sgn β * P.k * t : ℝ) : S¹))) (fun s t => ?_) (fun t₀ => ?_) j hε
    · beta_reduce
      rw [← M.loop, ← M.loop, hu, hu, M.per, M.per]
    · have h1 : ∀ q, M.ζ q ≠ 0 → ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => f (sph b (M.ζ q))) q := fun q hq =>
        contMDiffAt_iff_contDiffAt.1 ((hf _).comp _ ((contMDiffAt_sph hb hq).comp _ M.smooth.contDiffAt.contMDiffAt))
      have h2 : ∀ᶠ q in 𝓝 ((0, 0), t₀), ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => f (sph b (M.ζ (q.1.1, q.2))) - f (sph b (M.ζ (0, q.2)))) q := by
        filter_upwards [M.eventually_ne t₀] with q hq
        have a1 : ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => (q.1.1, q.2)) q := by fun_prop
        have a2 : ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => ((0 : ℝ × ℝ), q.2)) q := by fun_prop
        exact (ContDiffAt.comp (g := fun q : (ℝ × ℝ) × ℝ => f (sph b (M.ζ q))) q (h1 _ hq) a1).sub
          (ContDiffAt.comp (g := fun q : (ℝ × ℝ) × ℝ => f (sph b (M.ζ q))) q (h1 _ (M.ne q.2)) a2)
      refine (M.jets h2 (fun t => sub_self _) (x := fun _ => 0) tendsto_const_nhds).congr (Eventually.of_forall fun q => ?_) EventuallyEq.rfl
      beta_reduce
      rw [hu, M.loop]
  lim_a j ε hε := by
    refine unif_of_jets (K := fun s t => a (s, t) / s - sgn β * P.T) (fun s t => ?_) (fun t₀ => ?_) j hε
    · beta_reduce
      rw [ha, ha, M.per]
    · have h2 : ∀ᶠ q in 𝓝 ((0, 0), t₀), ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => q.1.2.1 + q.1.2.2 * lev b (M.ζ (q.1.1, q.2))) q := by
        filter_upwards [M.eventually_ne t₀] with q hq
        have a1 : ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => (q.1.1, q.2)) q := by fun_prop
        have a2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => lev b (M.ζ q)) (q.1.1, q.2) := (contDiffAt_lev hb hq).comp _ M.smooth.contDiffAt
        have a3 : ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => q.1.2.1) q := by fun_prop
        have a4 : ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => q.1.2.2) q := by fun_prop
        exact a3.add (a4.mul (ContDiffAt.comp (g := fun q : (ℝ × ℝ) × ℝ => lev b (M.ζ q)) q a2 a1))
      have h3 : Tendsto (fun s : ℝ => (τ s / s - sgn β * P.T, s⁻¹)) atTop (𝓝 0) := by
        have := hτ.sub_const (sgn β * P.T)
        rw [sub_self] at this
        exact this.prodMk_nhds tendsto_inv_atTop_zero
      refine (M.jets h2 (fun t => by simp) h3).congr (Eventually.of_forall fun q => ?_) EventuallyEq.rfl
      beta_reduce
      rw [ha]; ring

/-! ## 3. The area -/

theorem abs_ambD_le (hb : 1 ≤ b) : ∃ C, 0 ≤ C ∧ ∀ (q : S3) (v w : R4), |ambD b (incl q) v w| ≤ C * (‖v‖ * ‖w‖) := by
  have hc : ∀ (v : R4) i, |v i| ≤ ‖v‖ := fun v i => by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
  have h1 : ∀ (q : S3), |gf b (incl q)| ≤ 1 := fun q => by
    rw [abs_of_pos (gf_pos hb _), gf]
    refine inv_le_one_of_one_le₀ ?_
    have := mul_nonneg (sub_nonneg.2 hb) (add_nonneg (sq_nonneg (incl q 2)) (sq_nonneg (incl q 3)))
    linarith
  have hq : ∀ (q : S3) i, |incl q i| ≤ 1 := fun q i => (hc _ i).trans (norm_eq_of_mem_sphere q).le
  have two : ∀ (v w : R4) i j, |v i * w j| ≤ ‖v‖ * ‖w‖ := fun v w i j => by rw [abs_mul]; exact mul_le_mul (hc v i) (hc w j) (abs_nonneg _) (norm_nonneg _)
  have one : ∀ (q : S3) (v : R4) i j, |incl q i * v j| ≤ ‖v‖ := fun q v i j => by
    rw [abs_mul]; exact (mul_le_mul (hq q i) (hc v j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hs : ∀ (q : S3) (v : R4), |sig (incl q) v| ≤ 4 * ‖v‖ := fun q v => by
    have a0 := abs_le.1 (one q v 0 1); have a1 := abs_le.1 (one q v 1 0); have a2 := abs_le.1 (one q v 2 3); have a3 := abs_le.1 (one q v 3 2)
    rw [sig, abs_le]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hr : ∀ (q : S3) (v : R4), |incl q 2 * v 2 + incl q 3 * v 3| ≤ 2 * ‖v‖ := fun q v => by
    have a0 := abs_le.1 (one q v 2 2); have a1 := abs_le.1 (one q v 3 3)
    rw [abs_le]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]
  refine ⟨8 + 2 * (b - 1) * 16, by nlinarith, fun q v w => ?_⟩
  have e1 : |v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2| ≤ 4 * (‖v‖ * ‖w‖) := by
    have a0 := abs_le.1 (two v w 0 1); have a1 := abs_le.1 (two v w 1 0); have a2 := abs_le.1 (two v w 2 3); have a3 := abs_le.1 (two v w 3 2)
    rw [abs_le]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have e2 : |(incl q 2 * v 2 + incl q 3 * v 3) * sig (incl q) w - (incl q 2 * w 2 + incl q 3 * w 3) * sig (incl q) v| ≤ 16 * (‖v‖ * ‖w‖) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul (hr q v) (hs q w) (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul (hr q w) (hs q v) (abs_nonneg _) (by positivity)
    linarith
  rw [ambD]
  refine (abs_sub _ _).trans ?_
  have hb0 : 0 ≤ 2 * (b - 1) := by linarith
  have e3 : |gf b (incl q) * (2 * (v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2))| ≤ 8 * (‖v‖ * ‖w‖) := by
    rw [abs_mul, abs_mul, abs_two]
    refine (mul_le_mul (h1 q) (mul_le_mul_of_nonneg_left e1 zero_le_two) (by positivity) zero_le_one).trans ?_
    linarith
  have e4 : |2 * (b - 1) * gf b (incl q) ^ 2 * ((incl q 2 * v 2 + incl q 3 * v 3) * sig (incl q) w - (incl q 2 * w 2 + incl q 3 * w 3) * sig (incl q) v)| ≤ 2 * (b - 1) * (16 * (‖v‖ * ‖w‖)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_pow]
    refine mul_le_mul ?_ e2 (abs_nonneg _) hb0
    exact mul_le_of_le_one_right hb0 (pow_le_one₀ (abs_nonneg _) (h1 q))
  linarith

/-- The derivative of `p`. -/
theorem hasDerivAt_p (s : ℝ) : HasDerivAt M.p (M.c.1 * (Real.exp (-M.k₁ * s) * -M.k₁), M.c.2 * (Real.exp (-M.k₂ * s) * -M.k₂)) s := by
  have h : ∀ k : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-k * s)) (Real.exp (-k * s) * -k) s := fun k => by
    simpa using ((hasDerivAt_id s).const_mul (-k)).exp
  exact ((h M.k₁).const_mul M.c.1).prodMk ((h M.k₂).const_mul M.c.2)

/-- The bound for `|p'(s)|`. -/
def dens (s : ℝ) : ℝ := |M.c.1| * (M.k₁ * Real.exp (-M.k₁ * s)) + |M.c.2| * (M.k₂ * Real.exp (-M.k₂ * s))

theorem continuous_dens : Continuous M.dens := by unfold dens; fun_prop

theorem dens_nonneg (s : ℝ) : 0 ≤ M.dens s := by
  have := M.k₁_pos; have := M.k₂_pos; unfold dens; positivity

theorem norm_deriv_p (s : ℝ) : ‖(M.c.1 * (Real.exp (-M.k₁ * s) * -M.k₁), M.c.2 * (Real.exp (-M.k₂ * s) * -M.k₂))‖ ≤ M.dens s := by
  have h1 := M.k₁_pos; have h2 := M.k₂_pos
  have e : ∀ (c : ℝ) {k : ℝ}, 0 < k → ‖c * (Real.exp (-k * s) * -k)‖ = |c| * (k * Real.exp (-k * s)) := fun c k hk => by
    rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hk.le]; ring
  rw [Prod.norm_mk, e _ h1, e _ h2, dens]
  have a1 : 0 ≤ |M.c.1| * (M.k₁ * Real.exp (-M.k₁ * s)) := by positivity
  have a2 : 0 ≤ |M.c.2| * (M.k₂ * Real.exp (-M.k₂ * s)) := by positivity
  exact max_le (by linarith) (by linarith)

theorem integral_dens_le {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) : ∫ s in s₁..s₂, M.dens s ≤ |M.c.1| + |M.c.2| := by
  have h : ∀ (k s : ℝ), HasDerivAt (fun s : ℝ => -Real.exp (-k * s)) (k * Real.exp (-k * s)) s := fun k s => by
    refine ((((hasDerivAt_id s).const_mul (-k)).exp).neg).congr_deriv ?_
    simp [mul_comm]
  have h1 : ∀ s, HasDerivAt (fun s => |M.c.1| * -Real.exp (-M.k₁ * s) + |M.c.2| * -Real.exp (-M.k₂ * s)) (M.dens s) s := fun s =>
    ((h M.k₁ s).const_mul _).add ((h M.k₂ s).const_mul _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s) (M.continuous_dens.intervalIntegrable _ _)]
  have e : ∀ {k : ℝ}, 0 < k → Real.exp (-k * s₁) ≤ 1 := fun hk => Real.exp_le_one_iff.2 (by nlinarith)
  have a1 := mul_le_mul_of_nonneg_left (e M.k₁_pos) (abs_nonneg M.c.1)
  have a2 := mul_le_mul_of_nonneg_left (e M.k₂_pos) (abs_nonneg M.c.2)
  have a3 : 0 ≤ |M.c.1| * Real.exp (-M.k₁ * s₂) := by positivity
  have a4 : 0 ≤ |M.c.2| * Real.exp (-M.k₂ * s₂) := by positivity
  nlinarith

/-- **The area of the end is bounded.** -/
theorem exists_area_le (hb : 1 ≤ b) {u : ℝ × ℝ → S3} (hu : ∀ s t, u (s, t) = sph b (M.ζ (M.p s, t))) :
    ∃ A S : ℝ, ∀ s₁ s₂ τ, S ≤ s₁ → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm (ellSH hb) u q ≤ A := by
  obtain ⟨S, hS0, r, hr, hne, hpS⟩ := M.exists_ne_p
  obtain ⟨C, hC, hCb⟩ := abs_ambD_le hb
  -- the map into `ℝ⁴`
  let U : (ℝ × ℝ) × ℝ → R4 := fun q => scl b (-lev b (M.ζ q)) (vec (M.ζ q))
  have hU : ∀ q : (ℝ × ℝ) × ℝ, ‖q.1‖ ≤ r → ContDiffAt ℝ ∞ U q := fun q hq => (contDiffAt_scl hb (hne q.1 hq q.2)).comp q M.smooth.contDiffAt
  have hUp : ∀ p t (n : ℤ), fderiv ℝ U (p, t + n) = fderiv ℝ U (p, t) := fun p t n => by
    have h1 : ∀ q : (ℝ × ℝ) × ℝ, U (q + (0, (n : ℝ))) = U q := fun q => by
      have h2 : q + (0, (n : ℝ)) = (q.1, q.2 + n) := by ext <;> simp
      simp only [U]; rw [h2, M.per_int]
    have h2 : fderiv ℝ U ((p, t) + (0, (n : ℝ))) = fderiv ℝ U (p, t) := by rw [← fderiv_comp_add_right]; exact congrArg (fun f => fderiv ℝ f (p, t)) (funext h1)
    rwa [show ((p, t) + (0, (n : ℝ)) : (ℝ × ℝ) × ℝ) = (p, t + n) by ext <;> simp] at h2
  obtain ⟨D, hD⟩ : ∃ D, ∀ p : ℝ × ℝ, ‖p‖ ≤ r → ∀ t, ‖fderiv ℝ U (p, t)‖ ≤ D := by
    have h1 : ContinuousOn (fderiv ℝ U) (closedBall (0 : ℝ × ℝ) r ×ˢ Icc (0 : ℝ) 1) := fun q hq =>
      ((hU q (mem_closedBall_zero_iff.1 hq.1)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    obtain ⟨D, hD⟩ := ((isCompact_closedBall (0 : ℝ × ℝ) r).prod isCompact_Icc).exists_bound_of_continuousOn h1
    exact ⟨D, fun p hp => forall_of_period (fun t n ht => by rwa [hUp]) fun t ht => hD _ ⟨mem_closedBall_zero_iff.2 hp, ht⟩⟩
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by rw [norm_zero]; exact hr.le) 0)
  have key : ∀ s, S ≤ s → ∀ t, ‖cylOm (ellSH hb) u (s, t)‖ ≤ C * (D * D) * M.dens s := fun s hs t => by
    have hn := hne _ (hpS s hs) t
    have hu' : u = fun q => sph b (M.ζ (M.p q.1, q.2)) := funext fun q => hu q.1 q.2
    let F : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q => (M.p q.1, q.2)
    have hF : HasFDerivAt F ((ContinuousLinearMap.prod (((1 : ℝ →L[ℝ] ℝ).smulRight (M.c.1 * (Real.exp (-M.k₁ * s) * -M.k₁), M.c.2 * (Real.exp (-M.k₂ * s) * -M.k₂))).comp (.fst ℝ ℝ ℝ)) (.snd ℝ ℝ ℝ))) (s, t) := by
      have a0 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := hasFDerivAt_fst
      have a1 := HasFDerivAt.comp (s, t) (M.hasDerivAt_p s).hasFDerivAt a0
      have a2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) := hasFDerivAt_snd
      exact a1.prodMk a2
    have hsm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R3) u (s, t) := by
      rw [hu']
      have a1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) (fun q => M.ζ (F q)) (s, t) := ((M.smooth.differentiable (by simp) _).comp (s, t) hF.differentiableAt).mdifferentiableAt
      exact MDifferentiableAt.comp (s, t) ((contMDiffAt_sph hb hn).mdifferentiableAt (by simp)) a1
    have h1 : HasFDerivAt (fun q => incl (u q)) ((inc (u (s, t))).comp (dPl u (s, t)) : ℝ × ℝ →L[ℝ] R4) (s, t) :=
      hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (s, t) (hasMFDerivAt_incl _) hsm.hasMFDerivAt)
    have h0 : HasFDerivAt U (fderiv ℝ U (M.p s, t)) (F (s, t)) := ((hU (M.p s, t) (hpS s hs)).differentiableAt (by simp)).hasFDerivAt
    have h2 := HasFDerivAt.comp (s, t) h0 hF
    have h3 : (fun q => incl (u q)) =ᶠ[𝓝 (s, t)] fun q => U (F q) := by
      have a1 : ∀ᶠ q in 𝓝 (s, t), M.ζ (F q) ≠ 0 :=
        (M.smooth.continuous.continuousAt.comp hF.continuousAt).eventually (isOpen_ne.mem_nhds hn)
      filter_upwards [a1] with q hq
      rw [hu']; exact incl_sph hb hq
    have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
    have h5 : ∀ v, inc (u (s, t)) (dPl u (s, t) v) = _ := fun v => DFunLike.congr_fun h4 v
    have h6 : cylOm (ellSH hb) u (s, t) = ambD b (incl (u (s, t))) (inc (u (s, t)) (dPl u (s, t) (1, 0))) (inc (u (s, t)) (dPl u (s, t) (0, 1))) := dForm_ell hb _ _ _
    have e1 : ‖inc (u (s, t)) (dPl u (s, t) (1, 0))‖ ≤ D * M.dens s := by
      rw [h5, ContinuousLinearMap.comp_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hD _ (hpS s hs) t) ?_ (norm_nonneg _) hD0)
      refine le_trans (le_of_eq ?_) (M.norm_deriv_p s)
      simp [Prod.norm_def]
      exact Or.inl (by positivity)
    have e2 : ‖inc (u (s, t)) (dPl u (s, t) (0, 1))‖ ≤ D * 1 := by
      rw [h5, ContinuousLinearMap.comp_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hD _ (hpS s hs) t) ?_ (norm_nonneg _) hD0)
      simp [Prod.norm_def]
    rw [h6, Real.norm_eq_abs]
    refine (hCb _ _ _).trans ?_
    have e3 := mul_le_mul e1 e2 (norm_nonneg _) (mul_nonneg hD0 (M.dens_nonneg s))
    calc C * _ ≤ C * (D * M.dens s * (D * 1)) := mul_le_mul_of_nonneg_left e3 hC
      _ = _ := by ring
  refine ⟨C * (D * D) * (|M.c.1| + |M.c.2|), S, fun s₁ s₂ τ hs => ?_⟩
  have hC2 : 0 ≤ C * (D * D) := by positivity
  rcases lt_or_ge s₂ s₁ with hlt | hle
  · rw [Icc_eq_empty (not_le.2 hlt), empty_prod, Measure.restrict_empty, integral_zero_measure]; positivity
  have hτ : τ ≤ τ + 1 := by linarith
  have hc : Continuous fun q : ℝ × ℝ => C * (D * D) * M.dens q.1 := continuous_const.mul (M.continuous_dens.comp continuous_fst)
  have hi : IntegrableOn (fun q : ℝ × ℝ => C * (D * D) * M.dens q.1) (Icc s₁ s₂ ×ˢ Icc τ (τ + 1)) := hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1 := norm_integral_le_of_norm_le hi (f := cylOm (ellSH hb) u) (by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
    exact key q.1 (hs.trans hq.1.1) q.2)
  refine (Real.le_norm_self _).trans (h1.trans ?_)
  rw [← integral_rect hle hτ hc.continuousOn]
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (M.integral_dens_le (hS0.trans hs)) hC2

/-! ## 4. The end -/

/-- **The conditions of `PubEnd`** for a map which has the form of the model in polar coordinates. -/
theorem pubEnd (hb : 1 ≤ b) {β : Bool} {P : PeriodicOrbit R3 S3} {γ : EmbeddedLoop R3 S3} (hγ : γ ∈ P.reps) (M : EndModel b (sgn β) P.k γ.1) {τ : ℝ → ℝ} (hτ : Tendsto (fun s => τ s / s) atTop (𝓝 (sgn β * P.T)))
    {X : NodedSurface} {a : X.S → ℝ} {u : X.S → S3} {z : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z)
    (ha : ∀ s t, a (X.polar φ (s, t)) = τ s + lev b (M.ζ (M.p s, t))) (hu : ∀ s t, u (X.polar φ (s, t)) = sph b (M.ζ (M.p s, t))) : PubEnd X (ellSH hb) β P a u z :=
  ⟨φ, hφ, γ, hγ, M.endLimit hb hτ (a := fun p => a (X.polar φ p)) (u := fun p => u (X.polar φ p)) ha hu, M.exists_area_le hb hu⟩

/-- **The limits along rays**: for `dφ(v) ∈ ℝ_{>0} e^{-2πiθ}` the limit is the point `ζ(0, θ)` of the orbit. -/
theorem isDirLimit (hb : 1 ≤ b) {X : NodedSurface} {u : X.S → S3} {z : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z) (hu : ∀ s t, u (X.polar φ (s, t)) = sph b (M.ζ (M.p s, t))) {v : E2} {r θ : ℝ} (hr : 0 < r)
    (hv : X.dφ φ z v = r * Complex.exp (-2 * Real.pi * θ * Complex.I)) : X.IsDirLimit u z v (sph b (M.ζ (0, θ))) := by
  refine ⟨Glue.rotChart θ φ, Glue.isHolChart_rotChart hφ θ, ⟨r, hr, ?_⟩, ?_⟩
  · refine ((hφ.mulChart _).2 v).trans ?_
    rw [hv]
    change Complex.exp (2 * Real.pi * (θ * Complex.I)) * _ = _
    rw [mul_left_comm, ← Complex.exp_add, show (2 * Real.pi * (θ * Complex.I) + -2 * Real.pi * θ * Complex.I : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
  · have h1 : Tendsto (fun s : ℝ => sph b (M.ζ (M.p s, θ))) atTop (𝓝 (sph b (M.ζ (0, θ)))) :=
      ((contMDiffAt_sph hb (M.ne θ)).continuousAt.tendsto.comp (M.smooth.continuous.tendsto (0, θ))).comp (M.tendsto_p.prodMk_nhds tendsto_const_nhds)
    refine h1.congr fun s => ?_
    rw [Glue.polar_rotChart, ← hu, zero_add]

end EndModel

end Ellipsoid

end SFT

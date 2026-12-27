import SFT.Building.StraightenDomain
import SFT.Building.DecoratedNodes

/-!
# The gluing constants at the nodes after a change of the coordinates

Source: HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.3 and §2.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), 8.2.

Let `ϑ_y` be the maps of `VaryGluing`, `a` the gluing parameters of the surface and `b(y)` those for the coordinates `h_x`.

* `exists_neckSolve`: the equation `v = U(w, (t e^{-v}, κ e^v))` has a smooth solution near `(w₀, (0, 0))`.
* **`VaryGluing.exists_neckConst`**: at a node at which `h_x = z_x`, `h_{x'} = z_{x'}` one has `c(a_x) = c(b_x(y)) e^{B(y)}` with a smooth function `B`.
* `VaryGluing.partPar`, `VaryGluing.partMap`: the surface which is glued only at a set `A` of nodes, with the constants `c(b_x(y))`, and `ϑ_y` as a function on it; `partMap_proj`.
* **`VaryGluing.neckFactorAt`**: these maps have the normal form which is used for the transition at a node.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SmallDiskStructure

/-- **A smooth solution of** `v = U(w, (t e^{-v}, κ e^v))`, for `U(w₀, 0) = 0`. -/
theorem exists_neckSolve {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {U : W × (ℂ × ℂ) → ℂ} {w₀ : W} (hU : ∀ᶠ q in 𝓝 (w₀, ((0 : ℂ), (0 : ℂ))), ContDiffAt ℝ ∞ U q) (h0 : U (w₀, (0, 0)) = 0) :
    ∃ v : W × (ℂ × ℂ) → ℂ, v (w₀, (0, 0)) = 0 ∧ (∀ᶠ q in 𝓝 (w₀, ((0 : ℂ), (0 : ℂ))), ContDiffAt ℝ ∞ v q) ∧
      ∀ᶠ q : W × (ℂ × ℂ) in 𝓝 (w₀, ((0 : ℂ), (0 : ℂ))), v q = U (q.1, (q.2.1 * Complex.exp (-v q), q.2.2 * Complex.exp (v q))) := by
  set q₀ : W × (ℂ × ℂ) := (w₀, (0, 0)) with hq₀
  let g : (W × (ℂ × ℂ)) × ℂ → W × (ℂ × ℂ) := fun p => (p.1.1, (p.1.2.1 * Complex.exp (-p.2), p.1.2.2 * Complex.exp p.2))
  have hexp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  have hg : ContDiff ℝ ∞ g := (contDiff_fst.comp contDiff_fst).prodMk
    (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul (hexp.comp contDiff_snd.neg)).prodMk ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).mul (hexp.comp contDiff_snd)))
  have g0 : g (q₀, 0) = q₀ := by simp [g, q₀]
  -- the derivative of `g` at the base point is the projection
  have dg : HasFDerivAt g (ContinuousLinearMap.fst ℝ (W × (ℂ × ℂ)) ℂ) (q₀, 0) := by
    have e1 : HasFDerivAt (fun p : (W × (ℂ × ℂ)) × ℂ => p.1.2.1) ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((ContinuousLinearMap.snd ℝ W (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℝ (W × (ℂ × ℂ)) ℂ))) (q₀, 0) := ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((ContinuousLinearMap.snd ℝ W (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℝ (W × (ℂ × ℂ)) ℂ))).hasFDerivAt
    have e2 : HasFDerivAt (fun p : (W × (ℂ × ℂ)) × ℂ => p.1.2.2) ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((ContinuousLinearMap.snd ℝ W (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℝ (W × (ℂ × ℂ)) ℂ))) (q₀, 0) := ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((ContinuousLinearMap.snd ℝ W (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℝ (W × (ℂ × ℂ)) ℂ))).hasFDerivAt
    have e3 : HasFDerivAt (fun p : (W × (ℂ × ℂ)) × ℂ => p.1.1) ((ContinuousLinearMap.fst ℝ W (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℝ (W × (ℂ × ℂ)) ℂ)) (q₀, 0) := ((ContinuousLinearMap.fst ℝ W (ℂ × ℂ)).comp (ContinuousLinearMap.fst ℝ (W × (ℂ × ℂ)) ℂ)).hasFDerivAt
    have x1 := ((hexp.comp contDiff_snd.neg : ContDiff ℝ ∞ fun p : (W × (ℂ × ℂ)) × ℂ => Complex.exp (-p.2)).differentiable (by simp) (q₀, 0)).hasFDerivAt
    have x2 := ((hexp.comp contDiff_snd : ContDiff ℝ ∞ fun p : (W × (ℂ × ℂ)) × ℂ => Complex.exp p.2).differentiable (by simp) (q₀, 0)).hasFDerivAt
    refine (e3.prodMk ((e1.mul x1).prodMk (e2.mul x2))).congr_fderiv ?_
    ext p <;> simp [q₀]
  let Ψ : (W × (ℂ × ℂ)) × ℂ → (W × (ℂ × ℂ)) × ℂ := fun p => (p.1, p.2 - U (g p))
  have cΨ : ∀ᶠ p in 𝓝 (q₀, (0 : ℂ)), ContDiffAt ℝ ∞ Ψ p := by
    have h1 : Tendsto g (𝓝 (q₀, 0)) (𝓝 q₀) := by have := hg.continuous.tendsto (q₀, 0); rwa [g0] at this
    filter_upwards [h1.eventually hU] with p hp using contDiffAt_fst.prodMk (contDiffAt_snd.sub (ContDiffAt.comp p hp hg.contDiffAt))
  have hUd : HasFDerivAt U (fderiv ℝ U q₀) (g (q₀, 0)) := by rw [g0]; exact (hU.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  let A : (W × (ℂ × ℂ)) →L[ℝ] ℂ := fderiv ℝ U q₀
  let e : ((W × (ℂ × ℂ)) × ℂ) ≃L[ℝ] ((W × (ℂ × ℂ)) × ℂ) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ _ ℂ).prod (ContinuousLinearMap.snd ℝ _ ℂ - A.comp (ContinuousLinearMap.fst ℝ _ ℂ)))
    ((ContinuousLinearMap.fst ℝ _ ℂ).prod (ContinuousLinearMap.snd ℝ _ ℂ + A.comp (ContinuousLinearMap.fst ℝ _ ℂ))) (fun p => by simp) fun p => by simp
  have dΨ : HasFDerivAt Ψ (e : _ →L[ℝ] _) (q₀, 0) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (hUd.comp _ dg))
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let Φ := cΨ.self_of_nhds.toOpenPartialHomeomorph Ψ dΨ hn
  have hs : (q₀, (0 : ℂ)) ∈ Φ.source := cΨ.self_of_nhds.mem_toOpenPartialHomeomorph_source dΨ hn
  have hΨ0 : Ψ (q₀, 0) = (q₀, 0) := by simp only [Ψ, g0]; rw [show U q₀ = 0 from h0, sub_zero]
  have ht : (q₀, (0 : ℂ)) ∈ Φ.target := by have := Φ.map_source hs; rwa [show Φ (q₀, 0) = Ψ (q₀, 0) from rfl, hΨ0] at this
  have hi0 : Φ.symm (q₀, 0) = (q₀, 0) := by have := Φ.left_inv hs; rwa [show Φ (q₀, 0) = Ψ (q₀, 0) from rfl, hΨ0] at this
  have ct : Tendsto (fun q : W × (ℂ × ℂ) => (q, (0 : ℂ))) (𝓝 q₀) (𝓝 (q₀, 0)) := (Continuous.prodMk_left (0 : ℂ)).tendsto q₀
  refine ⟨fun q => (Φ.symm (q, 0)).2, by change (Φ.symm (q₀, 0)).2 = 0; rw [hi0], ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ Φ.symm (q₀, 0) := by
      refine Φ.contDiffAt_symm (f₀' := e) ht ?_ ?_
      · rw [hi0]; exact dΨ
      · rw [hi0]; exact cΨ.self_of_nhds
    have c1 : Tendsto Φ.symm (𝓝 (q₀, 0)) (𝓝 (q₀, 0)) := by have := Φ.continuousAt_symm ht; rwa [ContinuousAt, hi0] at this
    have inv : ∀ᶠ p in 𝓝 (q₀, (0 : ℂ)), ∃ e' : ((W × (ℂ × ℂ)) × ℂ) ≃L[ℝ] ((W × (ℂ × ℂ)) × ℂ), HasFDerivAt Ψ (e' : _ →L[ℝ] _) p := by
      have h2 : ContinuousAt (fderiv ℝ Ψ) (q₀, 0) := (cΨ.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
      have h3 : fderiv ℝ Ψ (q₀, 0) ∈ range ((↑) : (((W × (ℂ × ℂ)) × ℂ) ≃L[ℝ] ((W × (ℂ × ℂ)) × ℂ)) → _) := ⟨e, dΨ.fderiv.symm⟩
      filter_upwards [h2.eventually (ContinuousLinearEquiv.isOpen.mem_nhds h3), cΨ] with p ⟨e', he'⟩ hp
      exact ⟨e', by rw [he']; exact (hp.differentiableAt (by simp)).hasFDerivAt⟩
    filter_upwards [ct.eventually (c1.eventually (inv.and cΨ)), ct.eventually (Φ.open_target.mem_nhds ht)] with q ⟨⟨e', he'⟩, hq⟩ hq'
    exact ContDiffAt.comp q contDiffAt_snd (ContDiffAt.comp q (Φ.contDiffAt_symm (f₀' := e') hq' he' hq) (contDiffAt_id.prodMk contDiffAt_const))
  · filter_upwards [ct.eventually (Φ.open_target.mem_nhds ht)] with q hq
    have h1 : Ψ (Φ.symm (q, 0)) = (q, 0) := Φ.right_inv hq
    have h2 : (Φ.symm (q, 0)).1 = q := congrArg Prod.fst h1
    have h3 : (Φ.symm (q, 0)).2 - U (g (Φ.symm (q, 0))) = 0 := congrArg Prod.snd h1
    have h4 := sub_eq_zero.1 h3
    simp only [g, h2] at h4
    exact h4

section Const

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P}

/-- **The constants `c(a_x)` and `c(b_x)` differ by a smooth factor**, at a node at which the coordinates are the fixed ones. -/
theorem VaryGluing.exists_neckConst (S : VaryGluing F B τ₀) (x : nodalPts α.X) (hx : ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z) (hx' : ∀ w ∈ O, ∀ z, (B.Γ (partner x)).G (w, z) = z) :
    ∃ β : P × F.Param → ℂ, (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ β y) ∧
      ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), gluingConst (y.2.1 (nodeOf x)) = gluingConst (S.b y (nodeOf x)) * Complex.exp (β y) := by
  obtain ⟨v, v0, v1, v2⟩ := exists_neckSolve (S.smooth_U x) (S.U_zero x)
  obtain ⟨u, u0, u1, u2⟩ := exists_neckSolve (S.smooth_U (partner x)) (S.U_zero (partner x))
  set y₀ : P × F.Param := (τ₀, 0) with hy₀
  have small : ∀ v : (P × F.Param) × (ℂ × ℂ) → ℂ, v (y₀, (0, 0)) = 0 → (∀ᶠ q in 𝓝 (y₀, ((0 : ℂ), (0 : ℂ))), ContDiffAt ℝ ∞ v q) →
      ∀ᶠ q in 𝓝 (y₀, ((0 : ℂ), (0 : ℂ))), ‖Complex.exp (-v q)‖ < 2 ∧ ‖Complex.exp (v q)‖ < 2 := fun v v0 v1 => by
    have c1 := v1.self_of_nhds.continuousAt
    have c2 : ContinuousAt (fun q => ‖Complex.exp (-v q)‖) (y₀, ((0 : ℂ), (0 : ℂ))) := (Complex.continuous_exp.continuousAt.comp c1.neg).norm
    have c3 : ContinuousAt (fun q => ‖Complex.exp (v q)‖) (y₀, ((0 : ℂ), (0 : ℂ))) := (Complex.continuous_exp.continuousAt.comp c1).norm
    exact (c2.eventually (gt_mem_nhds (by simp [v0]))).and (c3.eventually (gt_mem_nhds (by simp [v0])))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((v1.and (v2.and (small v v0 v1))).and (u1.and (u2.and (small u u0 u1))))
  have hρ := S.ρ_pos
  have hρ1 := S.ρ_lt
  set t : ℝ := min ε S.ρ / 4 with ht
  have hm : 0 < min ε S.ρ := lt_min hε hρ
  have ht0 : 0 < t := by positivity
  have htε : t < ε := by have := min_le_left ε S.ρ; linarith
  have htρ : 2 * t < S.ρ := by have := min_le_right ε S.ρ; linarith
  have ht1 : t < 1 := by linarith
  have tn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have tc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  let κ : P × F.Param → ℂ := fun y => gluingConst (y.2.1 (nodeOf x)) / t
  have hκ : ContDiff ℝ ∞ κ := by
    have h1 : ContDiff ℝ ∞ fun y : P × F.Param => y.2.1 (nodeOf x) := (contDiff_apply ℝ ℂ (nodeOf x)).comp (contDiff_fst.comp contDiff_snd)
    exact (contDiff_gluingConst.comp h1).div_const _
  have κ0 : κ y₀ = 0 := by change gluingConst 0 / _ = 0; rw [gluingConst_zero, zero_div]
  have near : ∀ᶠ y in 𝓝 y₀, dist y y₀ < ε ∧ ‖κ y‖ < t := by
    have h1 : ∀ᶠ y in 𝓝 y₀, dist y y₀ < ε := Metric.ball_mem_nhds _ hε
    refine h1.and (hκ.continuous.norm.continuousAt.eventually (gt_mem_nhds ?_))
    change ‖κ y₀‖ < t
    rw [κ0, norm_zero]; exact ht0
  have m1 : ∀ y, dist y y₀ < ε ∧ ‖κ y‖ < t → (y, ((t : ℂ), κ y)) ∈ ball (y₀, ((0 : ℂ), (0 : ℂ))) ε ∧ (y, (κ y, (t : ℂ))) ∈ ball (y₀, ((0 : ℂ), (0 : ℂ))) ε := fun y hy => by
    simp only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, tn]
    exact ⟨max_lt hy.1 (max_lt htε (hy.2.trans htε)), max_lt hy.1 (max_lt (hy.2.trans htε) htε)⟩
  refine ⟨fun y => v (y, ((t : ℂ), κ y)) + u (y, (κ y, (t : ℂ))), ?_, ?_⟩
  · filter_upwards [near] with y hy
    exact (ContDiffAt.comp (g := v) y (hball _ (m1 y hy).1).1.1 (contDiffAt_id.prodMk (contDiffAt_const.prodMk hκ.contDiffAt))).add
      (ContDiffAt.comp (g := u) y (hball _ (m1 y hy).2).2.1 (contDiffAt_id.prodMk (hκ.contDiffAt.prodMk contDiffAt_const)))
  · filter_upwards [near, S.neck, S.eq_iff, S.o_val, S.b_eq_zero_iff, S.mem] with y hy hn he ho hb hw
    by_cases h0 : y.2.1 (nodeOf x) = 0
    · rw [h0, (hb _).2 h0, gluingConst_zero, zero_mul]
    set a := gluingConst (y.2.1 (nodeOf x)) with ha
    have ha0 : a ≠ 0 := fun h => h0 (gluingConst_eq_zero_iff.1 h)
    obtain ⟨-, b2, b3, b4⟩ := (hball _ (m1 y hy).1).1
    obtain ⟨-, d2, d3, d4⟩ := (hball _ (m1 y hy).2).2
    set V := v (y, ((t : ℂ), κ y)) with hV
    set U := u (y, (κ y, (t : ℂ))) with hU
    simp only at b2 d2
    have hak : a = t * κ y := by simp only [κ, ← ha]; field_simp
    have k0 : κ y ≠ 0 := fun h => ha0 (by rw [hak, h, mul_zero])
    set z : ℂ := t * Complex.exp (-V) with hz
    set w : ℂ := κ y * Complex.exp (-U) with hw'
    have z0 : z ≠ 0 := mul_ne_zero tc (Complex.exp_ne_zero _)
    have w0 : w ≠ 0 := mul_ne_zero k0 (Complex.exp_ne_zero _)
    have az : a / z = κ y * Complex.exp V := by
      rw [div_eq_iff z0, hz, hak]
      have := Complex.exp_add V (-V); rw [add_neg_cancel, Complex.exp_zero] at this
      linear_combination (t * κ y) * this
    have aw : a / w = t * Complex.exp U := by
      rw [div_eq_iff w0, hw', hak]
      have := Complex.exp_add U (-U); rw [add_neg_cancel, Complex.exp_zero] at this
      linear_combination (t * κ y) * this
    have zρ : ‖z‖ < S.ρ := by rw [hz, norm_mul, tn]; nlinarith
    have wρ : ‖w‖ < S.ρ := by rw [hw', norm_mul]; nlinarith [norm_nonneg (κ y), norm_nonneg (Complex.exp (-U)), hy.2]
    have lz : ‖a‖ / S.ρ < ‖z‖ := by
      rw [div_lt_iff₀ hρ, ← div_lt_iff₀' (norm_pos_iff.2 z0), ← norm_div, az, norm_mul]
      nlinarith [norm_nonneg (κ y), norm_nonneg (Complex.exp V), hy.2]
    have lw : ‖a‖ / S.ρ < ‖w‖ := by
      rw [div_lt_iff₀ hρ, ← div_lt_iff₀' (norm_pos_iff.2 w0), ← norm_div, aw, norm_mul, tn]
      nlinarith
    obtain ⟨n1, -, -, n4⟩ := hn x z zρ fun _ => lz
    have hnp : nodeOf (partner x) = nodeOf x := nodeOf_partner x
    obtain ⟨p1, -, -, p4⟩ := hn (partner x) w wρ (fun _ => by rw [hnp]; exact lw)
    rw [hnp, ← ha, aw, ← d2] at p4
    rw [← ha, az, ← b2] at n4
    have ez : z * Complex.exp V = t := by
      rw [hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have ew : w * Complex.exp U = κ y := by
      rw [hw', mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [ez] at n4
    rw [ew] at p4
    have hat : (F.c .exponential (S.o y)).at' x = a := congrArg (fun o : F.Param => gluingConst (o.1 (nodeOf x))) ho
    have hat0 : ‖a‖ < ‖(t : ℂ)‖ := by
      rw [hak, norm_mul, tn]; nlinarith [hy.2, norm_nonneg (κ y)]
    have hp := proj_pt_partner (𝒟 := F.𝒟) (c := F.c .exponential (S.o y)) (x := x) (z := t) (by rw [hat]; exact ha0) (by rw [tn]; exact ht1) (by rw [hat]; exact hat0)
    have hk : (F.c .exponential (S.o y)).at' x / t = κ y := by rw [hat]
    rw [hk] at hp
    have hz1 : ‖z‖ < 1 := zρ.trans hρ1
    have hw1 : ‖w‖ < 1 := wρ.trans hρ1
    have mz : F.𝒟.pt x z ∈ F.𝒟.disk x 1 := pt_mem_disk hz1.le hz1
    have mw : F.𝒟.pt (partner x) w ∈ F.𝒟.disk (partner x) 1 := pt_mem_disk hw1.le hw1
    rcases (he _ n1 _ p1).1 (n4.trans (hp.2.trans p4.symm)) with h | ⟨x', h⟩
    · exact absurd (eq_of_mem (disk_subset_cdisk _ _ mz) (h ▸ disk_subset_cdisk _ _ mw)) (partner_ne x).symm
    · obtain ⟨-, ⟨h2, -⟩, -, h4⟩ := h
      obtain rfl : x' = x := eq_of_mem (disk_subset_cdisk _ _ h2) (disk_subset_cdisk _ _ mz)
      have e1 : B.coord F.𝒟 (y.1, S.v y) x' (F.𝒟.pt x' z) = z := (hx _ hw.1 _).trans (chart_pt hz1.le)
      have e2 : B.coord F.𝒟 (y.1, S.v y) (partner x') (F.𝒟.pt (partner x') w) = w := (hx' _ hw.1 _).trans (chart_pt hw1.le)
      rw [e1, e2] at h4
      rw [← h4, hak, ← ez, ← ew, Complex.exp_add]
      ring

/-! ## 2. The surface glued at a part of the nodes -/

variable (S : VaryGluing F B τ₀) (A : Set α.X.nodes)

open Classical in
/-- **The gluing constants `c(b_x(y))` at the nodes in `A`**, and `0` at the other nodes. -/
def VaryGluing.partPar (y : P × F.Param) : PlumbingPar α.X := ⟨fun e => if e ∈ A ∧ ‖gluingConst (S.b y e)‖ < 1 then gluingConst (S.b y e) else 0, fun e => by
  beta_reduce
  split_ifs with h
  · exact h.2
  · simp⟩

open Classical in
/-- **The map `ϑ_y` on the surface which is glued at the nodes in `A`.** -/
def VaryGluing.partMap (y : P × F.Param) (ζ : F.𝒟.Glued (S.partPar A y)) : F.𝒟.Glued (F.c .exponential (S.o y)) :=
  haveI := α.X.nonempty
  if h : ∃ p ∈ B.dom F.𝒟 S.r (S.b y) (y.1, S.v y), p ∈ F.𝒟.dom (S.partPar A y) ∧ F.𝒟.proj (S.partPar A y) p = ζ then S.map y h.choose else S.map y (Classical.arbitrary _)

variable {S A}

/-- The conditions on `y`; they hold near `(τ₀, 0)`. -/
structure VaryGluing.PartGood (S : VaryGluing F B τ₀) (y : P × F.Param) : Prop where
  mem : (y.1, S.v y) ∈ O
  lt : ∀ e, ‖gluingConst (S.b y e)‖ < S.r ^ 2
  eq_iff : ∀ p ∈ B.dom F.𝒟 S.r (S.b y) (y.1, S.v y), ∀ q ∈ B.dom F.𝒟 S.r (S.b y) (y.1, S.v y),
    (S.map y p = S.map y q ↔ p = q ∨ ∃ x, B.Rel F.𝒟 S.r (S.b y) (y.1, S.v y) x p q)

theorem VaryGluing.eventually_partGood (S : VaryGluing F B τ₀) : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), S.PartGood y := by
  filter_upwards [S.mem, S.const_lt, S.eq_iff] with y h1 h2 h3 using ⟨h1.1, h2, h3⟩

namespace VaryGluing.PartGood

variable {y : P × F.Param} (h : S.PartGood y)
include h

lemma lt_one (e : α.X.nodes) : ‖gluingConst (S.b y e)‖ < 1 := (h.lt e).trans (by have := S.r_pos; have := S.r_lt; nlinarith)

lemma at_of_mem {x : nodalPts α.X} (hx : nodeOf x ∈ A) : (S.partPar A y).at' x = gluingConst (S.b y (nodeOf x)) := if_pos ⟨hx, h.lt_one _⟩

omit h in
lemma _root_.SFT.VaryGluing.mem_of_at_ne {x : nodalPts α.X} (hx : (S.partPar A y).at' x ≠ 0) : nodeOf x ∈ A := by
  by_contra h1
  exact hx (if_neg fun h2 => h1 h2.1)

variable (hA : ∀ x : nodalPts α.X, nodeOf x ∈ A → ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z)
include hA

theorem mem_dom {p : α.X.S} (hp : p ∈ B.dom F.𝒟 S.r (S.b y) (y.1, S.v y)) : p ∈ F.𝒟.dom (S.partPar A y) := fun x hx hd => by
  have hxA := S.mem_of_at_ne hx
  have h1 := cdisk_subset_disk ((S.partPar A y).norm_lt x) hd
  have h2 := hp x (fun h0 => hx (by rw [h.at_of_mem hxA, h0, gluingConst_zero])) h1
  have h3 : B.coord F.𝒟 (y.1, S.v y) x p = F.𝒟.chart x p := hA x hxA _ h.mem _
  have h4 : ‖F.𝒟.chart x p‖ ≤ ‖(S.partPar A y).at' x‖ := hd.2
  rw [h3] at h2
  rw [h.at_of_mem hxA] at h4
  nlinarith [S.r_lt, S.r_pos, norm_nonneg (F.𝒟.chart x p)]

/-- **`ϑ_y` on the glued surface.** -/
theorem partMap_proj {p : α.X.S} (hp : p ∈ B.dom F.𝒟 S.r (S.b y) (y.1, S.v y)) : S.partMap A y (F.𝒟.proj (S.partPar A y) p) = S.map y p := by
  have hd := h.mem_dom hA hp
  have hex : ∃ q ∈ B.dom F.𝒟 S.r (S.b y) (y.1, S.v y), q ∈ F.𝒟.dom (S.partPar A y) ∧ F.𝒟.proj (S.partPar A y) q = F.𝒟.proj (S.partPar A y) p := ⟨p, hp, hd, rfl⟩
  rw [VaryGluing.partMap, dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  set q := hex.choose
  rcases (proj_eq_iff h2 hd).1 h3 with h4 | ⟨x, h4, h5, h6, h7⟩
  · rw [h4]
  · have hxA := S.mem_of_at_ne h4
    have hxA' : nodeOf (partner x) ∈ A := by rwa [nodeOf_partner]
    rw [h.at_of_mem hxA] at h4 h7
    have b0 : S.b y (nodeOf x) ≠ 0 := fun h0 => h4 (by rw [h0, gluingConst_zero])
    have e1 : B.coord F.𝒟 (y.1, S.v y) x q = F.𝒟.chart x q := hA x hxA _ h.mem _
    have e2 : B.coord F.𝒟 (y.1, S.v y) (partner x) p = F.𝒟.chart (partner x) p := hA _ hxA' _ h.mem _
    have c1 := h1 x b0 h5
    have c2 := hp (partner x) (by rwa [nodeOf_partner]) h6
    rw [e1] at c1
    rw [e2, nodeOf_partner] at c2
    have h8 := congrArg norm h7
    rw [norm_mul] at h8
    have hr := S.r_pos
    have n1 : 0 < ‖F.𝒟.chart x q‖ := by by_contra h9; nlinarith [norm_nonneg (gluingConst (S.b y (nodeOf x)))]
    have n2 : 0 < ‖F.𝒟.chart (partner x) p‖ := by by_contra h9; nlinarith [norm_nonneg (gluingConst (S.b y (nodeOf x)))]
    refine (h.eq_iff _ h1 _ hp).2 (Or.inr ⟨x, b0, ⟨h5, ?_⟩, ⟨h6, ?_⟩, by rw [e1, e2]; exact h7⟩)
    · rw [e1]; rw [← h8] at c2; exact lt_of_mul_lt_mul_right c2 n2.le
    · rw [e2]; rw [← h8, mul_comm] at c1; exact lt_of_mul_lt_mul_right c1 n1.le

end VaryGluing.PartGood

/-- **The normal form of `ϑ_y` at a node in `A`.** -/
theorem VaryGluing.neckFactorAt (S : VaryGluing F B τ₀) (hA : ∀ x : nodalPts α.X, nodeOf x ∈ A → ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z) (x : nodalPts α.X) (hx : nodeOf x ∈ A) :
    NeckFactorAt F.𝒟 F.𝒟 (id : P × F.Param → P × F.Param) (S.partPar A) (fun y => F.c .exponential (S.o y)) (S.partMap A) (τ₀, 0) x x := by
  have hx' : nodeOf (partner x) ∈ A := by rwa [nodeOf_partner]
  obtain ⟨β, b1, b2⟩ := S.exists_neckConst x (hA x hx) (hA _ hx')
  set y₀ : P × F.Param := (τ₀, 0) with hy₀
  have hρ := S.ρ_pos
  have hr := S.r_pos
  have cexp : ContinuousAt (fun y => ‖Complex.exp (β y)‖) y₀ := (Complex.continuous_exp.continuousAt.comp b1.self_of_nhds.continuousAt).norm
  set M : ℝ := ‖Complex.exp (β y₀)‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  have cU0 : Tendsto (fun y : P × F.Param => (y, ((0 : ℂ), (0 : ℂ)))) (𝓝 y₀) (𝓝 (y₀, (0, 0))) := (Continuous.prodMk_left _).tendsto y₀
  have hU0 : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ (fun y => S.U x (y, (0, 0))) y := by
    filter_upwards [cU0.eventually (S.smooth_U x)] with y hy using ContDiffAt.comp y hy (contDiffAt_id.prodMk contDiffAt_const)
  have hgood0 : S.b y₀ (nodeOf x) = 0 := (S.b_eq_zero_iff.self_of_nhds _).2 rfl
  refine ⟨fun y => S.U x (y, (0, 0)), β, fun q => S.U x (q.1, (q.2.1, Complex.exp (β q.1) * q.2.2)) - S.U x (q.1, (0, 0)), S.ρ / (M + 1), by positivity, ?_, hU0, b1, ?_, fun w => by simp, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith [S.ρ_lt]
  · have c1 : Tendsto (fun q : (P × F.Param) × (ℂ × ℂ) => q.1) (𝓝 (y₀, 0)) (𝓝 y₀) := continuous_fst.tendsto _
    have c2 : Tendsto (fun q : (P × F.Param) × (ℂ × ℂ) => (q.1, (q.2.1, Complex.exp (β q.1) * q.2.2))) (𝓝 (y₀, 0)) (𝓝 (y₀, (0, 0))) := by
      have h1 : ContinuousAt (fun q : (P × F.Param) × (ℂ × ℂ) => Complex.exp (β q.1)) (y₀, 0) :=
        Complex.continuous_exp.continuousAt.comp (ContinuousAt.comp (g := β) (f := Prod.fst) b1.self_of_nhds.continuousAt continuousAt_fst)
      have h2 : ContinuousAt (fun q : (P × F.Param) × (ℂ × ℂ) => (q.1, (q.2.1, Complex.exp (β q.1) * q.2.2))) (y₀, 0) :=
        continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk (h1.mul continuousAt_snd.snd))
      have h3 := h2.tendsto
      simpa using h3
    filter_upwards [c1.eventually b1, c1.eventually hU0, c2.eventually (S.smooth_U x)] with q a1 a2 a3
    have h1 : ContDiffAt ℝ ∞ (fun q : (P × F.Param) × (ℂ × ℂ) => Complex.exp (β q.1)) q := Complex.contDiff_exp.contDiffAt.comp q (ContDiffAt.comp (g := β) (f := Prod.fst) q a1 contDiffAt_fst)
    exact (ContDiffAt.comp q a3 (contDiffAt_fst.prodMk ((contDiffAt_fst.comp q contDiffAt_snd).prodMk (h1.mul (contDiffAt_snd.comp q contDiffAt_snd))))).sub
      (ContDiffAt.comp (g := fun y => S.U x (y, (0, 0))) (f := Prod.fst) q a2 contDiffAt_fst)
  · rw [S.eventually_partGood.self_of_nhds.at_of_mem hx, hgood0, gluingConst_zero]
  · filter_upwards [b2, cexp.eventually (gt_mem_nhds (lt_add_one _)), S.eventually_partGood, S.neck, S.o_val, S.b_eq_zero_iff] with y h1 h2 hg hn ho hb
    have hat : (F.c .exponential (S.o y)).at' x = gluingConst (y.2.1 (nodeOf x)) := congrArg (fun o : F.Param => gluingConst (o.1 (nodeOf x))) ho
    rw [hat, hg.at_of_mem hx]
    refine ⟨h1, fun z hz hz' => ?_⟩
    have hz1 : ‖z‖ < S.ρ := hz.trans_le (div_le_self hρ.le (by linarith))
    obtain ⟨n1, n2, n3, n4⟩ := hn x z hz1 fun h0 => by
      have h3 := hz' fun h4 => h0 ((hb _).1 (gluingConst_eq_zero_iff.1 h4))
      rw [h1, norm_mul]
      rw [div_lt_iff₀ (by positivity)] at h3 ⊢
      have h5 : ‖gluingConst (S.b y (nodeOf x))‖ * (M + 1) < ‖z‖ * S.ρ := by
        have := mul_lt_mul_of_pos_right h3 (show 0 < M + 1 by linarith)
        rwa [mul_assoc, div_mul_cancel₀ _ (show (M + 1) ≠ 0 by linarith)] at this
      nlinarith [norm_nonneg (gluingConst (S.b y (nodeOf x)))]
    have e : neckFactor (fun y => S.U x (y, (0, 0))) (fun q => S.U x (q.1, (q.2.1, Complex.exp (β q.1) * q.2.2)) - S.U x (q.1, (0, 0))) (id y) (gluingConst (S.b y (nodeOf x))) z =
        z * Complex.exp (S.U x (y, (z, gluingConst (y.2.1 (nodeOf x)) / z))) := by
      simp only [neckFactor, id]
      rw [add_sub_cancel, h1, mul_comm (gluingConst _), mul_div_assoc]
    rw [e]
    exact ⟨hg.mem_dom hA n1, n2, n3, (hg.partMap_proj hA n1).trans n4⟩

end Const

end SFT

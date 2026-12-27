import SFT.Building.StraightenNodeConst
import SFT.Building.StraightenSplit

/-!
# The maps onto the glued surfaces have continuous lifts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 and D1.7.

The surfaces near a centre are glued from the surface `S` of the centre with coordinates at the nodal points which depend on parameters (`VaryGluing`). The maps `ϑ_y` from `S` are controlled off fixed discs at the nodal points, and by a normal form in the necks. Here the two are joined.

* `DiscFamily.exists_bounds`: the coordinates `h_x` are bounded from below and above by the given ones.
* `VaryGluing.exists_const_le`: the constant of the neck for the given coordinates is bounded by a multiple of the constant for the coordinates `h_x`.
* **`VaryGluing.eventually_liftsAt`**: for all `y` near `(τ₀, 0)`, and all points `p` of the domain which are not nodal, `ϑ` has a continuous lift near `(y, p)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SmallDiskStructure

/-! ## 1. Bounds for the coordinates and the constants -/

/-- **The coordinates `G(w, z)` are bounded from below and above by multiples of `|z|`.** -/
theorem DiscFamily.exists_bounds {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {O : Set W} (hO : IsOpen O) (Γ : DiscFamily W O) {w₀ : W} (hw₀ : w₀ ∈ O) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ w in 𝓝 w₀, ∀ z : ℂ, ‖z‖ ≤ 1 → c * ‖z‖ ≤ ‖Γ.G (w, z)‖ ∧ ‖Γ.G (w, z)‖ ≤ C * ‖z‖ := by
  obtain ⟨V, h1, -, h3⟩ := Γ.exists_log hO hw₀
  set A : ℝ := ‖Complex.exp (V (w₀, 0))‖ with hA
  have hA0 : 0 < A := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have c1 : ContinuousAt (fun y => ‖Complex.exp (V y)‖) (w₀, (0 : ℂ)) := (Complex.continuous_exp.continuousAt.comp h1.self_of_nhds.continuousAt).norm
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and ((c1.eventually (lt_mem_nhds (half_lt_self hA0))).and (c1.eventually (gt_mem_nhds (by linarith : A < 2 * A)))))
  have hK : IsCompact (closedBall (0 : ℂ) 1 ∩ {z | ε / 2 ≤ ‖z‖}) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hG : ∀ w ∈ O, ∀ z : ℂ, ContinuousAt (fun q : W × ℂ => ‖Γ.G q‖) (w, z) := fun w hw z => (Γ.smooth w hw z).continuousAt.norm
  obtain ⟨m, hm, hm'⟩ := hK.exists_forall_le' (f := fun z => ‖Γ.G (w₀, z)‖) (a := 0) (fun z _ => ((hG w₀ hw₀ z).comp (f := fun z : ℂ => (w₀, z)) (by fun_prop)).continuousWithinAt)
    fun z hz => norm_pos_iff.2 (Γ.ne_zero _ hw₀ _ (norm_pos_iff.1 ((half_pos hε).trans_le hz.2)))
  have key : ∀ᶠ w in 𝓝 w₀, ∀ z ∈ closedBall (0 : ℂ) 1 ∩ {z | ε / 2 ≤ ‖z‖}, m / 2 < ‖Γ.G (w, z)‖ :=
    hK.eventually_forall_of_forall_eventually (P := fun w z => m / 2 < ‖Γ.G (w, z)‖) fun z hz => (hG w₀ hw₀ z).eventually (lt_mem_nhds ((half_lt_self hm).trans_le (hm' z hz)))
  refine ⟨min (A / 2) (m / 2), max (2 * A) (2 / ε), lt_min (half_pos hA0) (half_pos hm), lt_max_of_lt_left (by positivity), ?_⟩
  filter_upwards [key, Metric.ball_mem_nhds _ hε, hO.mem_nhds hw₀] with w a1 a2 a3 z hz
  rcases lt_or_ge ‖z‖ (ε / 2) with h | h
  · obtain ⟨b1, b2, b3⟩ := hb (w, z) (by rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]; exact max_lt a2 (h.trans (half_lt_self hε)))
    rw [b1, norm_mul, mul_comm ‖z‖]
    exact ⟨mul_le_mul_of_nonneg_right ((min_le_left _ _).trans b2.le) (norm_nonneg _), mul_le_mul_of_nonneg_right (b3.le.trans (le_max_left _ _)) (norm_nonneg _)⟩
  · refine ⟨?_, (Γ.norm_le_one a3 hz).trans ?_⟩
    · calc min (A / 2) (m / 2) * ‖z‖ ≤ (m / 2) * 1 := mul_le_mul (min_le_right _ _) hz (norm_nonneg _) (half_pos hm).le
        _ ≤ _ := by rw [mul_one]; exact (a1 z ⟨mem_closedBall_zero_iff.2 hz, h⟩).le
    · calc (1 : ℝ) = 2 / ε * (ε / 2) := by field_simp
        _ ≤ _ := mul_le_mul (le_max_right _ _) h (by positivity) (le_max_of_le_left (by positivity))

namespace VaryGluing

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P} (S : VaryGluing F B τ₀)

include S in
theorem mem_base : (τ₀, (0 : F.𝔡.E)) ∈ O := by
  have h := S.mem.self_of_nhds.1
  rwa [show S.v (τ₀, 0) = 0 from (S.ident.self_of_nhds rfl).2] at h

theorem tendsto_w : Tendsto S.w (𝓝 (τ₀, 0)) (𝓝 (τ₀, 0)) := by
  have h1 : ContinuousAt S.w (τ₀, 0) := continuousAt_fst.prodMk (contDiffAt_snd.comp _ S.smooth.self_of_nhds).continuousAt
  have h2 : S.w (τ₀, 0) = (τ₀, 0) := Prod.ext rfl (S.ident.self_of_nhds rfl).2
  have := h1.tendsto; rwa [h2] at this

/-- **The constants `c(a_x)` are bounded by multiples of the constants `c(b_x)`.** -/
theorem exists_const_le (hO : IsOpen O) (x : nodalPts α.X) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ‖gluingConst (y.2.1 (nodeOf x))‖ ≤ C * ‖S.cst y (nodeOf x)‖ := by
  obtain ⟨c₁, _, hc₁, _, hb₁⟩ := (B.Γ x).exists_bounds hO S.mem_base
  obtain ⟨c₂, _, hc₂, _, hb₂⟩ := (B.Γ (partner x)).exists_bounds hO S.mem_base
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
  refine ⟨4 / (c₁ * c₂), by positivity, ?_⟩
  · filter_upwards [near, S.neck, S.eq_iff, S.o_val, S.b_eq_zero_iff, S.mem, (S.tendsto_w).eventually (hb₁.and hb₂)] with y hy hn he ho hb hw hbd
    by_cases h0 : y.2.1 (nodeOf x) = 0
    · rw [h0, gluingConst_zero, norm_zero]; positivity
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
      have e1 : c₁ * ‖z‖ ≤ ‖B.coord F.𝒟 (y.1, S.v y) x' (F.𝒟.pt x' z)‖ := (hbd.1 z hz1.le).1.trans_eq (congrArg (fun u => ‖(B.Γ x').G (S.w y, u)‖) (chart_pt hz1.le).symm)
      have e2 : c₂ * ‖w‖ ≤ ‖B.coord F.𝒟 (y.1, S.v y) (partner x') (F.𝒟.pt (partner x') w)‖ := (hbd.2 w hw1.le).1.trans_eq (congrArg (fun u => ‖(B.Γ (partner x')).G (S.w y, u)‖) (chart_pt hw1.le).symm)
      have e3 : ‖S.cst y (nodeOf x')‖ = ‖B.coord F.𝒟 (y.1, S.v y) x' (F.𝒟.pt x' z)‖ * ‖B.coord F.𝒟 (y.1, S.v y) (partner x') (F.𝒟.pt (partner x') w)‖ := by rw [← norm_mul, h4]; rfl
      have e4 : (c₁ * ‖z‖) * (c₂ * ‖w‖) ≤ ‖S.cst y (nodeOf x')‖ := by rw [e3]; exact mul_le_mul e1 e2 (by positivity) (norm_nonneg _)
      have e5 : ‖(t : ℂ)‖ ≤ 2 * ‖z‖ := by rw [← ez, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right b4.le (norm_nonneg _)
      have e6 : ‖κ y‖ ≤ 2 * ‖w‖ := by rw [← ew, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right d4.le (norm_nonneg _)
      have e7 : ‖a‖ ≤ (2 * ‖z‖) * (2 * ‖w‖) := by rw [hak, norm_mul]; exact mul_le_mul e5 e6 (norm_nonneg _) (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left e7 (by positivity : 0 ≤ c₁ * c₂)]

/-! ## 2. Continuous lifts -/

/-- **`ϑ` has a continuous lift near `(y₀, p₀)`**: `ϑ_y(p) = [θ(y, p)]` with a function `θ` which is continuous at `(y₀, p₀)`. -/
def LiftsAt (y₀ : P × F.Param) (p₀ : α.X.S) : Prop :=
  ∃ θ : (P × F.Param) × α.X.S → α.X.S, ContinuousAt θ (y₀, p₀) ∧ ∀ᶠ w in 𝓝 (y₀, p₀), θ w ∈ F.𝒟.dom (F.c .exponential (S.o w.1)) ∧ F.𝒟.proj (F.c .exponential (S.o w.1)) (θ w) = S.map w.1 w.2

/-- Lifts off the discs `|z_x| < r₀`. -/
theorem liftsAt_core {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) : ∀ᶠ y₀ in 𝓝 (τ₀, (0 : F.Param)), ∀ p₀, (∀ x, p₀ ∉ F.𝒟.disk x r₀) → S.LiftsAt y₀ p₀ := by
  obtain ⟨θ, h1, -, -⟩ := S.core (r₀ / 2) (half_pos hr₀) ((half_le_self hr₀.le).trans hr₁)
  filter_upwards [h1.eventually_nhds] with y₀ h p₀ hp₀
  have hU : IsOpen (⋂ x, (F.𝒟.cdisk x (r₀ / 2))ᶜ) := isOpen_iInter_of_finite fun x => (isClosed_cdisk x ((half_le_self hr₀.le).trans hr₁)).isOpen_compl
  have hp : p₀ ∈ ⋂ x, (F.𝒟.cdisk x (r₀ / 2))ᶜ := mem_iInter.2 fun x hx => hp₀ x (cdisk_subset_disk (half_lt_self hr₀) hx)
  have key : ∀ {p}, p ∈ ⋂ x, (F.𝒟.cdisk x (r₀ / 2))ᶜ → ∀ x, p ∉ F.𝒟.disk x (r₀ / 2) := fun hp x hx => mem_iInter.1 hp x (disk_subset_cdisk _ _ hx)
  refine ⟨θ, (h.self_of_nhds p₀ (key hp)).1.continuousAt, ?_⟩
  filter_upwards [(continuous_fst.tendsto (y₀, p₀)).eventually h, (continuous_snd.tendsto (y₀, p₀)).eventually (hU.mem_nhds hp)] with w a1 a2
  exact ⟨(a1 _ (key a2)).2.2.1, (a1 _ (key a2)).2.2.2.1⟩

theorem continuous_const (e : α.X.nodes) : Continuous fun y : P × F.Param => gluingConst (y.2.1 e) := contDiff_gluingConst.continuous.comp ((continuous_apply e).comp (continuous_fst.comp continuous_snd))

/-- Lifts in the necks. -/
theorem liftsAt_neck : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ y₀ in 𝓝 (τ₀, (0 : F.Param)), ∀ x, ∀ z₀ : ℂ, z₀ ≠ 0 → ‖z₀‖ < ε → ‖gluingConst (y₀.2.1 (nodeOf x))‖ / ε < ‖z₀‖ → S.LiftsAt y₀ (F.𝒟.pt x z₀) := by
  obtain ⟨ε₀, hε₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 S.smooth_U).and (Eventually.of_forall fun _ => trivial) : ∀ᶠ q in 𝓝 ((τ₀, (0 : F.Param)), ((0 : ℂ), (0 : ℂ))), (∀ x, ContDiffAt ℝ ∞ (S.U x) q) ∧ True)
  set ε := min ε₀ S.ρ with hε
  have hε0 : 0 < ε := lt_min hε₀ S.ρ_pos
  have hερ : ε ≤ S.ρ := min_le_right _ _
  have hε1 : ε ≤ 1 := hερ.trans S.ρ_lt.le
  refine ⟨ε, hε0, hε1, ?_⟩
  filter_upwards [S.neck.eventually_nhds, Metric.ball_mem_nhds _ hε₀] with y₀ hn hy x z₀ hz₀ hz₀ε hlt
  let a : P × F.Param → ℂ := fun y => gluingConst (y.2.1 (nodeOf x))
  have ha : Continuous a := continuous_const _
  have hz1 : ‖z₀‖ ≤ 1 := hz₀ε.le.trans hε1
  let ch : (P × F.Param) × α.X.S → ℂ := fun w => F.𝒟.chart x w.2
  have hs : F.𝒟.pt x z₀ ∈ (F.𝒟.chart x).source := pt_mem_source hz1
  have hch0 : ch (y₀, F.𝒟.pt x z₀) = z₀ := chart_pt hz1
  have hch : ContinuousAt ch (y₀, F.𝒟.pt x z₀) := ContinuousAt.comp (g := F.𝒟.chart x) (f := Prod.snd) (x := (y₀, F.𝒟.pt x z₀)) ((F.𝒟.chart x).continuousAt hs) continuous_snd.continuousAt
  have hac : ContinuousAt (fun w : (P × F.Param) × α.X.S => a w.1) (y₀, F.𝒟.pt x z₀) := (ha.comp continuous_fst).continuousAt
  let q : (P × F.Param) × α.X.S → (P × F.Param) × (ℂ × ℂ) := fun w => (w.1, (ch w, a w.1 / ch w))
  have hqc : ContinuousAt q (y₀, F.𝒟.pt x z₀) := continuous_fst.continuousAt.prodMk (hch.prodMk (hac.div hch (by rw [hch0]; exact hz₀)))
  have hq0 : q (y₀, F.𝒟.pt x z₀) = (y₀, (z₀, a y₀ / z₀)) := by change (y₀, (ch _, _ / ch _)) = _; rw [hch0]
  have hz₀' := norm_pos_iff.2 hz₀
  have hUc : ContinuousAt (S.U x) (q (y₀, F.𝒟.pt x z₀)) := by
    rw [hq0]
    refine ((hb _ ?_).1 x).continuousAt
    change max (dist y₀ (τ₀, 0)) (max (dist z₀ 0) (dist (a y₀ / z₀) 0)) < ε₀
    rw [dist_zero_right, dist_zero_right]
    refine max_lt hy (max_lt (hz₀ε.trans_le (min_le_left _ _)) (lt_of_lt_of_le ?_ (min_le_left ε₀ S.ρ)))
    change ‖a y₀ / z₀‖ < ε
    rw [norm_div, div_lt_iff₀ hz₀']; rwa [div_lt_iff₀ hε0, mul_comm] at hlt
  let ζ : (P × F.Param) × α.X.S → ℂ := fun w => ch w * Complex.exp (S.U x (q w))
  have hζ : ContinuousAt ζ (y₀, F.𝒟.pt x z₀) := hch.mul (Complex.continuous_exp.continuousAt.comp (hUc.comp hqc))
  have hneck : ∀ {y : P × F.Param}, ‖a y‖ / ε < ‖z₀‖ → ‖a y‖ / S.ρ < ‖z₀‖ := fun h => (div_le_div_of_nonneg_left (norm_nonneg _) hε0 hερ).trans_lt h
  have h0 := hn.self_of_nhds x z₀ (hz₀ε.trans_le hερ) fun _ => hneck hlt
  have hζ1 : ‖ζ (y₀, F.𝒟.pt x z₀)‖ < 1 := by
    change ‖ch _ * Complex.exp (S.U x (q _))‖ < 1
    rw [hq0, hch0]; exact h0.2.1
  refine ⟨fun w => F.𝒟.pt x (ζ w), ContinuousAt.comp (g := F.𝒟.pt x) (f := ζ) ((F.𝒟.chart x).continuousAt_symm (mem_target hζ1.le)) hζ, ?_⟩
  have e1 : ∀ᶠ w in 𝓝 (y₀, F.𝒟.pt x z₀), ‖ch w‖ < ε := hch.norm.eventually (gt_mem_nhds (by change ‖ch _‖ < ε; rw [hch0]; exact hz₀ε))
  have e2 : ∀ᶠ w in 𝓝 (y₀, F.𝒟.pt x z₀), ‖a w.1‖ / ε < ‖ch w‖ := (hac.norm.div_const ε).eventually_lt hch.norm (by change _ < ‖ch _‖; rw [hch0]; exact hlt)
  filter_upwards [(continuous_fst.tendsto (y₀, F.𝒟.pt x z₀)).eventually hn, e1, e2, (continuous_snd.tendsto (y₀, F.𝒟.pt x z₀)).eventually ((F.𝒟.chart x).open_source.mem_nhds hs)] with w a1 a2 a3 a4
  obtain ⟨-, -, b1, b2⟩ := a1 x (ch w) (a2.trans_le hερ) fun _ => (div_le_div_of_nonneg_left (norm_nonneg _) hε0 hερ).trans_lt a3
  have b3 : F.𝒟.pt x (ch w) = w.2 := pt_chart a4
  rw [b3] at b2
  exact ⟨b1, b2.symm⟩

/-- **The point on the other side of the neck at `x`** which is identified with `p`: `h_{x'} = c(b_x)/h_x(p)`. -/
def other (x : nodalPts α.X) (w : (P × F.Param) × α.X.S) : α.X.S := F.𝒟.pt (partner x) ((B.Γ' (partner x)).G (S.w w.1, S.cst w.1 (nodeOf x) / B.coord F.𝒟 (S.w w.1) x w.2))

variable {S} in
/-- The two points have the same image. -/
theorem map_other {y : P × F.Param} (he : ∀ p ∈ B.dom F.𝒟 S.r (S.b y) (y.1, S.v y), ∀ q ∈ B.dom F.𝒟 S.r (S.b y) (y.1, S.v y), (S.map y p = S.map y q ↔ p = q ∨ ∃ x, B.Rel F.𝒟 S.r (S.b y) (y.1, S.v y) x p q)) (hw : S.w y ∈ O)
    {x : nodalPts α.X} {p : α.X.S} (hp : p ∈ F.𝒟.disk x 1) (hb : S.b y (nodeOf x) ≠ 0) (h1 : ‖B.coord F.𝒟 (S.w y) x p‖ < S.r) (h2 : ‖S.cst y (nodeOf x)‖ < S.r * ‖B.coord F.𝒟 (S.w y) x p‖) : S.map y (S.other x (y, p)) = S.map y p := by
  have hc : S.cst y (nodeOf x) ≠ 0 := S.cst_ne.2 hb
  set h : ℂ := B.coord F.𝒟 (S.w y) x p with hh
  have hw0 : h ≠ 0 := fun h' => by rw [h', norm_zero, mul_zero] at h2; exact absurd h2 (not_lt.2 (norm_nonneg _))
  set k : ℂ := S.cst y (nodeOf x) / h with hk
  have k1 : ‖k‖ < S.r := by rw [hk, norm_div, div_lt_iff₀ (norm_pos_iff.2 hw0)]; exact h2
  set ζ : ℂ := (B.Γ' (partner x)).G (S.w y, k) with hζ
  have b0 : ‖ζ‖ < 1 := (B.Γ' (partner x)).norm_lt_one hw (k1.trans S.r_lt)
  have hg : S.other x (y, p) = F.𝒟.pt (partner x) ζ := rfl
  have b1 : S.other x (y, p) ∈ F.𝒟.disk (partner x) 1 := hg ▸ pt_mem_disk b0.le b0
  have b2 : B.coord F.𝒟 (S.w y) (partner x) (S.other x (y, p)) = k := by
    refine (congrArg (fun u => (B.Γ (partner x)).G (S.w y, u)) ?_).trans (B.right (partner x) _ hw k)
    rw [hg, chart_pt b0.le]
  have b3 : h * k = S.cst y (nodeOf x) := mul_div_cancel₀ _ hw0
  have b4 : p ∈ B.dom F.𝒟 S.r (S.b y) (y.1, S.v y) := fun x' _ hx' => by
    obtain rfl : x' = x := eq_of_mem (disk_subset_cdisk _ _ hx') (disk_subset_cdisk _ _ hp)
    exact h2
  have b5 : S.other x (y, p) ∈ B.dom F.𝒟 S.r (S.b y) (y.1, S.v y) := fun x' _ hx' => by
    obtain rfl : x' = partner x := eq_of_mem (disk_subset_cdisk _ _ hx') (disk_subset_cdisk _ _ b1)
    rw [nodeOf_partner]
    refine lt_of_lt_of_eq ?_ (congrArg (fun u => S.r * ‖u‖) b2.symm)
    change ‖S.cst y (nodeOf x)‖ < _
    rw [← b3, norm_mul]
    exact mul_lt_mul_of_pos_right h1 (norm_pos_iff.2 (div_ne_zero hc hw0))
  exact ((he _ b4 _ b5).2 (Or.inr ⟨x, hb, ⟨hp, h1⟩, ⟨b1, (congrArg norm b2).trans_lt k1⟩, (congrArg (fun u => h * u) b2).trans b3⟩)).symm

variable {S} in
theorem continuousAt_other {y₀ : P × F.Param} (hs : ContDiffAt ℝ ∞ (fun y => (S.b y, S.v y)) y₀) (hw₀ : S.w y₀ ∈ O) {x : nodalPts α.X} {p₀ : α.X.S} (hp₀ : p₀ ∈ F.𝒟.disk x 1) (h2 : ‖S.cst y₀ (nodeOf x)‖ < S.r * ‖B.coord F.𝒟 (S.w y₀) x p₀‖) :
    ContinuousAt (S.other x) (y₀, p₀) ∧ ContinuousAt (fun w : (P × F.Param) × α.X.S => S.cst w.1 (nodeOf x)) (y₀, p₀) ∧ ContinuousAt (fun w : (P × F.Param) × α.X.S => B.coord F.𝒟 (S.w w.1) x w.2) (y₀, p₀) := by
  have cb : ContinuousAt (fun y => S.b y (nodeOf x)) y₀ := (continuousAt_pi.1 (contDiffAt_fst.comp _ hs).continuousAt) _
  have cc : ContinuousAt (fun y => S.cst y (nodeOf x)) y₀ := continuous_gluingConst.continuousAt.comp cb
  have cw : ContinuousAt S.w y₀ := continuousAt_fst.prodMk (contDiffAt_snd.comp _ hs).continuousAt
  have t1 : Tendsto (Prod.fst : (P × F.Param) × α.X.S → _) (𝓝 (y₀, p₀)) (𝓝 y₀) := continuous_fst.tendsto (y₀, p₀)
  have hch : ContinuousAt (fun w : (P × F.Param) × α.X.S => F.𝒟.chart x w.2) (y₀, p₀) := ContinuousAt.comp (g := F.𝒟.chart x) (f := Prod.snd) (x := (y₀, p₀)) ((F.𝒟.chart x).continuousAt hp₀.1) continuous_snd.continuousAt
  have hh : ContinuousAt (fun w : (P × F.Param) × α.X.S => B.coord F.𝒟 (S.w w.1) x w.2) (y₀, p₀) :=
    ContinuousAt.comp (g := (B.Γ x).G) (f := fun w : (P × F.Param) × α.X.S => (S.w w.1, F.𝒟.chart x w.2)) (x := (y₀, p₀)) ((B.Γ x).smooth _ hw₀ _).continuousAt ((cw.tendsto.comp t1).prodMk_nhds hch)
  have hc : ContinuousAt (fun w : (P × F.Param) × α.X.S => S.cst w.1 (nodeOf x)) (y₀, p₀) := cc.tendsto.comp t1
  refine ⟨?_, hc, hh⟩
  have h0 : B.coord F.𝒟 (S.w y₀) x p₀ ≠ 0 := fun h' => by
    rw [h', norm_zero, mul_zero] at h2; exact absurd h2 (not_lt.2 (norm_nonneg _))
  have hk := hc.div hh h0
  have hk1 : ‖S.cst y₀ (nodeOf x) / B.coord F.𝒟 (S.w y₀) x p₀‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]; exact h2.trans_le (mul_le_of_le_one_left (norm_nonneg _) S.r_lt.le)
  have hζ : ContinuousAt (fun w : (P × F.Param) × α.X.S => (B.Γ' (partner x)).G (S.w w.1, S.cst w.1 (nodeOf x) / B.coord F.𝒟 (S.w w.1) x w.2)) (y₀, p₀) :=
    ContinuousAt.comp (g := (B.Γ' (partner x)).G) (f := fun w : (P × F.Param) × α.X.S => (S.w w.1, S.cst w.1 (nodeOf x) / B.coord F.𝒟 (S.w w.1) x w.2)) (x := (y₀, p₀)) ((B.Γ' (partner x)).smooth _ hw₀ _).continuousAt ((cw.tendsto.comp t1).prodMk_nhds hk)
  have hζ1 : ‖(B.Γ' (partner x)).G (S.w y₀, S.cst y₀ (nodeOf x) / B.coord F.𝒟 (S.w y₀) x p₀)‖ ≤ 1 := (B.Γ' (partner x)).norm_le_one hw₀ hk1.le
  exact ContinuousAt.comp (g := F.𝒟.pt (partner x)) (f := fun w : (P × F.Param) × α.X.S => (B.Γ' (partner x)).G (S.w w.1, S.cst w.1 (nodeOf x) / B.coord F.𝒟 (S.w w.1) x w.2)) (x := (y₀, p₀)) ((F.𝒟.chart (partner x)).continuousAt_symm (mem_target hζ1)) hζ

/-- **From one side of a neck to the other**: a lift near the point which is identified with `p₀` gives a lift near `p₀`. -/
theorem liftsAt_of_partner : ∀ᶠ y₀ in 𝓝 (τ₀, (0 : F.Param)), ∀ x, ∀ p₀ ∈ F.𝒟.disk x 1, S.b y₀ (nodeOf x) ≠ 0 → ‖B.coord F.𝒟 (S.w y₀) x p₀‖ < S.r → ‖S.cst y₀ (nodeOf x)‖ < S.r * ‖B.coord F.𝒟 (S.w y₀) x p₀‖ →
    S.LiftsAt y₀ (S.other x (y₀, p₀)) → S.LiftsAt y₀ p₀ := by
  filter_upwards [S.eq_iff.eventually_nhds, S.smooth, S.mem.eventually_nhds] with y₀ he hs hm x p₀ hp₀ hb h1 h2 ⟨θ, hθ, hθ'⟩
  obtain ⟨hg, hc, hh⟩ := continuousAt_other hs hm.self_of_nhds.1 hp₀ h2
  have t1 : Tendsto (Prod.fst : (P × F.Param) × α.X.S → _) (𝓝 (y₀, p₀)) (𝓝 y₀) := continuous_fst.tendsto (y₀, p₀)
  have tg : Tendsto (fun w : (P × F.Param) × α.X.S => (w.1, S.other x w)) (𝓝 (y₀, p₀)) (𝓝 (y₀, S.other x (y₀, p₀))) := t1.prodMk_nhds hg
  refine ⟨fun w => θ (w.1, S.other x w), ContinuousAt.comp (g := θ) (f := fun w : (P × F.Param) × α.X.S => (w.1, S.other x w)) (x := (y₀, p₀)) hθ tg, ?_⟩
  have e1 := hc.norm.eventually_lt (hh.norm.const_mul S.r) h2
  have e2 := hc.eventually_ne (S.cst_ne.2 hb)
  have e3 := hh.norm.eventually (gt_mem_nhds h1)
  filter_upwards [tg.eventually hθ', t1.eventually he, t1.eventually hm, e2, e3, e1, (continuous_snd.tendsto (y₀, p₀)).eventually ((isOpen_disk x 1).mem_nhds hp₀)] with w a1 a2 a3 a4 a5 a6 a7
  exact ⟨a1.1, a1.2.trans (map_other a2 a3.1 a7 (S.cst_ne.1 a4) a5 a6)⟩

/-- **`ϑ` has continuous lifts at all points which are used and not nodal**, for all `y₀` near `(τ₀, 0)`. A point in a neck lies far from the end of the neck, or the point on the other side which is identified with it does. -/
theorem eventually_liftsAt (hO : IsOpen O) : ∀ᶠ y₀ in 𝓝 (τ₀, (0 : F.Param)), ∀ p₀ ∈ B.dom F.𝒟 S.r (S.b y₀) (y₀.1, S.v y₀), p₀ ∉ nodalPts α.X → S.LiftsAt y₀ p₀ := by
  obtain ⟨ε, hε, hε1, hneck⟩ := S.liftsAt_neck
  choose C hC hCb using S.exists_const_le hO
  choose c₁ C₁ hc₁ hC₁ hb₁ using fun x => (B.Γ x).exists_bounds hO S.mem_base
  -- the radius, such that `|h_x| < r` on the discs
  obtain ⟨r₁, hr₁, hr₁'⟩ : ∃ r₁ > 0, r₁ ≤ ε ∧ ∀ x, C₁ x * r₁ < S.r := by
    have h : ∀ᶠ r₁ in 𝓝[>] (0 : ℝ), r₁ ≤ ε ∧ ∀ x, C₁ x * r₁ < S.r := nhdsWithin_le_nhds (((eventually_lt_nhds hε).mono fun _ a => a.le).and
      (eventually_all.2 fun x => (show Tendsto (fun r₁ : ℝ => C₁ x * r₁) (𝓝 0) (𝓝 (C₁ x * 0)) from (continuous_const_mul _).tendsto 0).eventually (gt_mem_nhds (by rw [mul_zero]; exact S.r_pos))))
    obtain ⟨r₁, a, b⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨r₁, b, a⟩
  have hsm : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ x, ‖gluingConst (y.2.1 (nodeOf x))‖ / ε < ε / (C₁ x * C x * C₁ (partner x)) := eventually_all.2 fun x => by
    have h := ((continuous_const (P := P) (F := F) (nodeOf x)).norm.div_const ε).tendsto (τ₀, 0)
    exact h.eventually (gt_mem_nhds (by
      change ‖gluingConst 0‖ / ε < _
      have := hC₁ x; have := hC x; have := hC₁ (partner x)
      rw [gluingConst_zero, norm_zero, zero_div]; positivity))
  filter_upwards [hneck, S.liftsAt_core hr₁ (hr₁'.1.trans hε1), S.liftsAt_of_partner, eventually_all.2 hCb, S.tendsto_w.eventually (eventually_all.2 hb₁), hsm, S.b_eq_zero_iff, S.mem] with y₀ d1 d2 d3 d4 d5 d6 d7 d8 p₀ hp₀ hn
  by_cases hcore : ∀ x, p₀ ∉ F.𝒟.disk x r₁
  · exact d2 p₀ hcore
  push Not at hcore
  obtain ⟨x, hx⟩ := hcore
  have hr1 : r₁ ≤ 1 := hr₁'.1.trans hε1
  set z₀ := F.𝒟.chart x p₀ with hz₀
  have hzr : ‖z₀‖ < r₁ := hx.2
  have hz1 : ‖z₀‖ ≤ 1 := (hzr.trans_le hr1).le
  have hpz : F.𝒟.pt x z₀ = p₀ := pt_chart hx.1
  have hz0 : z₀ ≠ 0 := fun h => hn (by rw [← hpz, h, pt_zero]; exact x.2)
  by_cases hlt : ‖gluingConst (y₀.2.1 (nodeOf x))‖ / ε < ‖z₀‖
  · rw [← hpz]; exact d1 x z₀ hz0 (hzr.trans_le hr₁'.1) hlt
  -- the other side
  set a := gluingConst (y₀.2.1 (nodeOf x)) with ha
  have ha0 : a ≠ 0 := fun h => hlt (by rw [h, norm_zero, zero_div]; exact norm_pos_iff.2 hz0)
  have hb : S.b y₀ (nodeOf x) ≠ 0 := fun h => ha0 (by rw [ha, (d7 _).1 h, gluingConst_zero])
  have hx1 : p₀ ∈ F.𝒟.disk x 1 := disk_mono hr1 hx
  have hcoord : B.coord F.𝒟 (S.w y₀) x p₀ = (B.Γ x).G (S.w y₀, z₀) := rfl
  have g1 : ‖B.coord F.𝒟 (S.w y₀) x p₀‖ ≤ C₁ x * ‖z₀‖ := (d5 x z₀ hz1).2
  have g2 : ‖B.coord F.𝒟 (S.w y₀) x p₀‖ < S.r := g1.trans_lt ((mul_le_mul_of_nonneg_left hzr.le (hC₁ x).le).trans_lt (hr₁'.2 x))
  have g3 : ‖S.cst y₀ (nodeOf x)‖ < S.r * ‖B.coord F.𝒟 (S.w y₀) x p₀‖ := hp₀ x hb hx1
  refine d3 x p₀ hx1 hb g2 g3 ?_
  set k := S.cst y₀ (nodeOf x) / B.coord F.𝒟 (S.w y₀) x p₀ with hk
  have hh0 : 0 < ‖B.coord F.𝒟 (S.w y₀) x p₀‖ := by
    by_contra h
    rw [le_antisymm (not_lt.1 h) (norm_nonneg _), mul_zero] at g3; exact absurd g3 (not_lt.2 (norm_nonneg _))
  have hk1 : ‖k‖ < 1 := by rw [hk, norm_div, div_lt_one hh0]; exact g3.trans_le (mul_le_of_le_one_left (norm_nonneg _) S.r_lt.le)
  set z' := (B.Γ' (partner x)).G (S.w y₀, k) with hz'
  have hz'1 : ‖z'‖ < 1 := (B.Γ' (partner x)).norm_lt_one d8.1 hk1
  have hkz : ‖k‖ ≤ C₁ (partner x) * ‖z'‖ := by
    have h := (d5 (partner x) z' hz'1.le).2
    rwa [show (B.Γ (partner x)).G (S.w y₀, z') = k from B.right _ _ d8.1 _] at h
  -- `|z'|` is bounded from below
  have p1 := hC₁ x; have p2 := hC x; have p3 := hC₁ (partner x)
  have hbig : ε / (C₁ x * C x * C₁ (partner x)) ≤ ‖z'‖ := by
    have q1 : ‖z₀‖ * ε ≤ C x * ‖S.cst y₀ (nodeOf x)‖ := ((le_div_iff₀ hε).1 (not_lt.1 hlt)).trans (d4 x)
    have q2 : ‖S.cst y₀ (nodeOf x)‖ = ‖k‖ * ‖B.coord F.𝒟 (S.w y₀) x p₀‖ := by rw [hk, norm_div, div_mul_cancel₀ _ hh0.ne']
    have q3 : ‖S.cst y₀ (nodeOf x)‖ ≤ (C₁ (partner x) * ‖z'‖) * (C₁ x * ‖z₀‖) := by rw [q2]; exact mul_le_mul hkz g1 (norm_nonneg _) (by positivity)
    have q4 : ‖z₀‖ * ε ≤ ‖z₀‖ * (C x * (C₁ (partner x) * ‖z'‖ * C₁ x)) := q1.trans ((mul_le_mul_of_nonneg_left q3 p2.le).trans_eq (by ring))
    have q5 := le_of_mul_le_mul_left q4 (norm_pos_iff.2 hz0)
    rw [div_le_iff₀ (by positivity)]
    exact q5.trans_eq (by ring)
  have hz'0 : 0 < ‖z'‖ := lt_of_lt_of_le (by positivity) hbig
  rcases lt_or_ge ‖z'‖ r₁ with h | h
  · refine d1 (partner x) z' (norm_pos_iff.1 hz'0) (h.trans_le hr₁'.1) ?_
    rw [nodeOf_partner]; exact (d6 x).trans_le hbig
  · refine d2 _ fun x' hx' => ?_
    obtain rfl : x' = partner x := eq_of_mem (disk_subset_cdisk _ _ (disk_mono hr1 hx')) (disk_subset_cdisk _ _ (pt_mem_disk hz'1.le hz'1))
    have h1 := hx'.2
    exact absurd ((congrArg norm (chart_pt hz'1.le)).symm.trans_lt h1) (not_lt.2 h)

end VaryGluing

end SFT

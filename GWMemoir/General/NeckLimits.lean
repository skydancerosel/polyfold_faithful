import GWMemoir.General.CylinderEmbeddings
import GWMemoir.AreaQInj

/-!
# Limits of holomorphic embeddings of necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 2.59 (p. 58),
first part: the sequence of holomorphic embeddings `φ_k` of the necks converges in `C^∞_loc`, in
finite distance to the boundary, to a holomorphic embedding of the disc.

The lift of `φ_k`, in the coordinates `z = s + i t` counted from one end of the neck, is
`F_k : {0 < Re z < R_k} → ℂ`, a `NeckEmbedding (R k)`.

`BoundaryConv ρ F G₀`: near the boundary circle `s = 0` the maps `F_k` converge uniformly with all
derivatives, on `0 < s < ρ`, to `G₀`; the derivatives of `G₀` are bounded there and `|G₀'|` is
bounded from below (`G₀` is an immersion up to the boundary circle).

## Main results

* `eventually_mem_image_of_tendsto`: values of a limit are values of the approximating functions
  (a form of the theorem of Hurwitz).
* `injModI_of_tendsto`: limits of functions injective modulo `i ℤ` are so, unless constant near a
  point.
* **`exists_neck_limit`**: under `BoundaryConv` and `R_k → ∞` there is a holomorphic embedding `G` of
  the half-cylinder with `F_k → G` uniformly with all derivatives on `0 < s < S`, for every `S`.
* **`neck_uniform_bounds`**: `|F_k'| ≥ c`, `|∂^{j+1} F_k| ≤ B`, `|Re F_k(z) - Re z| ≤ M` on
  `0 < s ≤ R_k - S`, for all large `k`.
* `exists_neck_limit_decay`: `‖∂^j (G(z) - z - c)‖ ≤ C_j e^{-2π s}` for `s ≥ 1`.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped Real

noncomputable section

namespace GWMemoir.General

/-! ## 1. Values of limits -/

/-- **Hurwitz**: if `F_k → G` uniformly on a closed disc about `x`, `G ≠ G(x)` on the boundary
circle and `w_k → G(x)`, then `w_k` is a value of `F_k` on the disc for all large `k`. -/
theorem eventually_mem_image_of_tendsto {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (closedBall x r))
    (hG : ContinuousOn G (closedBall x r)) (hne : ∀ z ∈ sphere x r, G z ≠ G x)
    (hc : TendstoUniformlyOn F G atTop (closedBall x r)) {w : ℕ → ℂ}
    (hw : Tendsto w atTop (𝓝 (G x))) : ∀ᶠ k in atTop, w k ∈ F k '' closedBall x r := by
  -- the distance of `G(x)` to the values on the circle
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_sphere x r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) (f := fun z => ‖G z - G x‖)
    (((hG.mono sphere_subset_closedBall).sub continuousOn_const).norm)
  set ε := ‖G z₁ - G x‖ with hε
  have hε0 : 0 < ε := norm_pos_iff.2 (sub_ne_zero.2 (hne z₁ hz₁))
  have hmin' : ∀ z ∈ sphere x r, ε ≤ ‖G z - G x‖ := fun z hz => hmin hz
  have h1 := Metric.tendstoUniformlyOn_iff.1 hc (ε / 16) (by positivity)
  have h2 := Metric.tendsto_nhds.1 hw (ε / 16) (by positivity)
  filter_upwards [hF, h1, h2] with k k0 k1 k2
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hsph : ∀ z ∈ sphere x r, ε / 2 ≤ ‖F k z - F k x‖ := fun z hz => by
    have a1 := k1 z (sphere_subset_closedBall hz)
    have a2 := k1 x hx
    rw [dist_eq_norm] at a1 a2
    have a3 := hmin' z hz
    have a4 : G z - G x = (G z - F k z) + (F k z - F k x) - (G x - F k x) := by ring
    have a5 := norm_sub_le ((G z - F k z) + (F k z - F k x)) (G x - F k x)
    have a6 := norm_add_le (G z - F k z) (F k z - F k x)
    rw [← a4] at a5
    linarith
  have hdc : DiffContOnCl ℂ (F k) (ball x r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hr.ne']; exact k0
  have hfreq : ∃ᶠ z in 𝓝 x, F k z ≠ F k x := by
    intro hev
    simp only [not_not] at hev
    have han : AnalyticOnNhd ℂ (F k) (ball x r) :=
      (k0.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
    have hE : EqOn (F k) (fun _ => F k x) (ball x r) :=
      han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball x r).isPreconnected (mem_ball_self hr) hev
    have hE' : EqOn (F k) (fun _ => F k x) (closedBall x r) := by
      rw [← closure_ball _ hr.ne'] at k0 ⊢
      exact hE.of_subset_closure k0.continuousOn continuousOn_const subset_closure le_rfl
    have := hsph z₁ hz₁
    rw [hE' (sphere_subset_closedBall hz₁), sub_self, norm_zero] at this
    linarith
  apply hdc.ball_subset_image_closedBall hr hsph hfreq
  have a2 := k1 x hx
  rw [mem_ball]
  calc dist (w k) (F k x) ≤ dist (w k) (G x) + dist (G x) (F k x) := dist_triangle _ _ _
    _ < ε / 2 / 2 := by linarith

/-- The open half-cylinder, as a half-plane. -/
def halfPlane : Set ℂ := {z | 0 < z.re}

lemma isOpen_halfPlane : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_re

lemma convex_halfPlane : Convex ℝ halfPlane := convex_halfSpace_re_gt 0

lemma neckStrip_subset_halfPlane (R : ℝ) : neckStrip R ⊆ halfPlane := fun _ h => h.1

lemma neckStrip_mono {R R' : ℝ} (h : R ≤ R') : neckStrip R ⊆ neckStrip R' := fun _ hz =>
  ⟨hz.1, hz.2.trans_le h⟩

/-- **Limits of embeddings are embeddings.**  `F_k → G` locally uniformly on the open connected set
`Ω`, `F_k` injective modulo `i ℤ` on compact subsets for large `k`, `G` not constant. -/
theorem injModI_of_tendsto {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G Ω)
    (hGn : ¬ ∃ c, EqOn G (fun _ => c) Ω)
    (hF : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) K ∧ InjModI K (F k))
    (hc : TendstoLocallyUniformlyOn F G atTop Ω) : InjModI Ω G := by
  intro x hx y hy m hxy
  by_contra hno
  push Not at hno
  -- `G` is not constant near `x`
  have hev : ∀ᶠ z in 𝓝[≠] x, G z ≠ G x := by
    rcases (hG.analyticOnNhd hΩ x hx).eventually_eq_or_eventually_ne analyticAt_const
      (g := fun _ => G x) with h | h
    · exact absurd ⟨G x, (hG.analyticOnNhd hΩ).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const hΩc hx h⟩ hGn
    · exact h
  -- a small disc about `x` which does not meet `y + i ℤ`
  have hZ : ∃ ε > 0, ∀ z ∈ ball x ε, ∀ n : ℤ, z ≠ y + n * Complex.I := by
    by_cases hre : x.re = y.re
    · -- distance from `x.im - y.im` to the integers
      have hfr : ∀ n : ℤ, (x.im - y.im) ≠ n := fun n hn => hno n (by
        apply Complex.ext
        · simp [hre]
        · simp [← hn])
      set a := x.im - y.im with ha
      have hf0 : 0 < Int.fract a := lt_of_le_of_ne (Int.fract_nonneg a) fun h =>
        hfr ⌊a⌋ (by have := Int.self_sub_floor a; rw [← h] at this; linarith)
      refine ⟨min (Int.fract a) (1 - Int.fract a), lt_min hf0 (by linarith [Int.fract_lt_one a]),
        fun z hz n hn => ?_⟩
      have h1 : |z.im - x.im| < min (Int.fract a) (1 - Int.fract a) := by
        refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hz)
        rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
      have h2 : z.im = y.im + n := by rw [hn]; simp
      have h3 := abs_lt.1 (h1.trans_le (min_le_left _ _))
      have h4 := abs_lt.1 (h1.trans_le (min_le_right _ _))
      have h5 := Int.self_sub_floor a
      have h6 : (⌊a⌋ : ℝ) < n := by linarith [h3.1]
      have h7 : (n : ℝ) < ⌊a⌋ + 1 := by linarith [h4.2]
      have h6' : ⌊a⌋ < n := by exact_mod_cast h6
      have h7' : n < ⌊a⌋ + 1 := by exact_mod_cast h7
      omega
    · refine ⟨|x.re - y.re|, abs_pos.2 (sub_ne_zero.2 hre), fun z hz n hn => ?_⟩
      have h1 : |z.re - x.re| < |x.re - y.re| := by
        refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hz)
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have h2 : z.re = y.re := by rw [hn]; simp
      rw [h2, abs_sub_comm] at h1
      exact lt_irrefl _ h1
  obtain ⟨ε₁, hε₁, hball⟩ := hZ
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.1 hΩ x hx
  obtain ⟨ε₃, hε₃, hball₃⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set r := min ε₁ (min ε₂ ε₃) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrlt : r < min ε₁ (min ε₂ ε₃) := half_lt_self (by positivity)
  have hrΩ : closedBall x r ⊆ Ω := (closedBall_subset_ball
    (hrlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).trans hball₂
  have hK : IsCompact (closedBall x r ∪ {y}) := (isCompact_closedBall x r).union isCompact_singleton
  have hKs : closedBall x r ∪ {y} ⊆ Ω := union_subset hrΩ (singleton_subset_iff.2 hy)
  have hFK := hF _ hKs hK
  have hw : Tendsto (fun k => F k y + m * Complex.I) atTop (𝓝 (G x)) := by
    rw [hxy]
    exact (hc.tendsto_at hy).add_const _
  have hmem := eventually_mem_image_of_tendsto hr0 (hFK.mono fun k hk => hk.1.mono
    subset_union_left) (hG.continuousOn.mono hrΩ) (fun z hz => by
      refine hball₃ ⟨?_, ?_⟩
      · rw [mem_ball]
        have : dist z x = r := hz
        rw [this]
        exact hrlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      · rintro rfl
        have : dist z z = r := hz
        rw [dist_self] at this
        exact hr0.ne this)
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hc _ hrΩ (isCompact_closedBall x r)) hw
  obtain ⟨k, hk1, hk2⟩ := (hFK.and hmem).exists
  obtain ⟨z, hz, hzk⟩ := hk2
  obtain ⟨n, hn⟩ := hk1.2 z (Or.inl hz) y (Or.inr rfl) m hzk
  exact hball z (closedBall_subset_ball (hrlt.trans_le (min_le_left _ _)) hz) n hn

/-! ## 2. Iterated derivatives of holomorphic functions on open sets -/

section Iterate

variable {U : Set ℂ} {f g : ℂ → ℂ}

lemma differentiableOn_iterate_deriv (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ∀ j, DifferentiableOn ℂ (deriv^[j] f) U
  | 0 => hf
  | j + 1 => by
    rw [Function.iterate_succ_apply']; exact (differentiableOn_iterate_deriv hU hf j).deriv hU

lemma iterate_deriv_congr (hU : IsOpen U) (h : EqOn f g U) : ∀ j, EqOn (deriv^[j] f) (deriv^[j] g) U
  | 0 => h
  | j + 1 => fun x hx => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ((iterate_deriv_congr hU h j).eventuallyEq_of_mem (hU.mem_nhds hx)).deriv_eq

lemma iterate_deriv_sub (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    ∀ j, EqOn (deriv^[j] fun z => f z - g z) (fun z => deriv^[j] f z - deriv^[j] g z) U
  | 0 => fun _ _ => rfl
  | j + 1 => fun x hx => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ((iterate_deriv_sub hU hf hg j).eventuallyEq_of_mem (hU.mem_nhds hx)).deriv_eq]
    exact deriv_fun_sub
      ((differentiableOn_iterate_deriv hU hf j).differentiableAt (hU.mem_nhds hx))
      ((differentiableOn_iterate_deriv hU hg j).differentiableAt (hU.mem_nhds hx))

/-- The Cauchy estimates for the iterated derivatives. -/
lemma norm_iterate_deriv_le_of_bound {z : ℂ} {r C : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall z r)) (hC : ∀ y ∈ closedBall z r, ‖f y‖ ≤ C) (j : ℕ) :
    ‖deriv^[j] f z‖ ≤ j.factorial * C / r ^ j := by
  rw [← iteratedDeriv_eq_iterate]
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr ?_ fun y hy =>
    hC y (sphere_subset_closedBall hy)
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball _ hr.ne']; exact hf

lemma abs_re_sub_le {z y : ℂ} {r : ℝ} (hy : y ∈ closedBall z r) : |y.re - z.re| ≤ r := by
  refine le_trans ?_ (mem_closedBall_iff_norm.1 hy)
  rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _

end Iterate

/-! ## 3. Convergence near the boundary circle, and the limit -/

/-- **`F_k → G₀` in `C^∞` near the boundary circle** `s = 0`, up to the boundary, and `G₀` is an
immersion up to the boundary. -/
structure BoundaryConv (ρ : ℝ) (F : ℕ → ℂ → ℂ) (G₀ : ℂ → ℂ) : Prop where
  pos : 0 < ρ
  conv : ∀ j, TendstoUniformlyOn (fun k => deriv^[j] (F k)) (deriv^[j] G₀) atTop (neckStrip ρ)
  bdd : ∀ j, ∃ B, ∀ z ∈ neckStrip ρ, ‖deriv^[j + 1] G₀ z‖ ≤ B
  immersive : ∃ c > 0, ∀ z ∈ neckStrip ρ, c ≤ ‖deriv G₀ z‖

/-- **A holomorphic embedding of degree one of the half-cylinder `(0, ∞) × S¹` into `ℝ × S¹`**,
given by a lift. -/
structure HalfEmbedding (f : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ f halfPlane
  per : ∀ z ∈ halfPlane, f (z + Complex.I) = f z + Complex.I
  inj : InjModI halfPlane f

namespace HalfEmbedding

variable {f : ℂ → ℂ}

lemma add_int (h : HalfEmbedding f) {z : ℂ} (hz : z ∈ halfPlane) (n : ℤ) :
    f (z + n * Complex.I) = f z + n * Complex.I := by
  have hn : ∀ n : ℕ, ∀ z ∈ halfPlane, f (z + n * Complex.I) = f z + n * Complex.I := fun n => by
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have hz' : z + n * Complex.I ∈ halfPlane := by simpa [halfPlane] using hz
      have e : z + ((n + 1 : ℕ) : ℂ) * Complex.I = (z + n * Complex.I) + Complex.I := by
        push_cast; ring
      rw [e, h.per _ hz', ih z hz]; push_cast; ring
  rcases Int.eq_nat_or_neg n with ⟨n, rfl | rfl⟩
  · exact_mod_cast hn n z hz
  · have hz' : z + ((-(n : ℤ) : ℤ) : ℂ) * Complex.I ∈ halfPlane := by simpa [halfPlane] using hz
    have h1 := hn n _ hz'
    have e : z + ((-(n : ℤ) : ℤ) : ℂ) * Complex.I + n * Complex.I = z := by push_cast; ring
    rw [e] at h1
    rw [h1]; push_cast; ring

lemma deriv_add_int (h : HalfEmbedding f) {z : ℂ} (hz : z ∈ halfPlane) (n : ℤ) :
    deriv f (z + n * Complex.I) = deriv f z := by
  have h1 : (fun w => f (w + n * Complex.I)) =ᶠ[𝓝 z] fun w => f w + n * Complex.I :=
    Filter.eventually_of_mem (isOpen_halfPlane.mem_nhds hz) fun w hw => h.add_int hw n
  have h2 := h1.deriv_eq
  rwa [deriv_comp_add_const, deriv_add_const] at h2

/-- The derivative of an embedding has no zeros. -/
lemma deriv_ne_zero (h : HalfEmbedding f) {z : ℂ} (hz : z ∈ halfPlane) : deriv f z ≠ 0 := by
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_halfPlane z hz
  set r' := min r (1 / 2) with hr'
  have hr'0 : 0 < r' := lt_min hr (by norm_num)
  have hinj : InjOn f (ball z r') := by
    intro x hx y hy hxy
    obtain ⟨m, hm⟩ := h.inj x (hrs (ball_subset_ball (min_le_left _ _) hx)) y
      (hrs (ball_subset_ball (min_le_left _ _) hy)) 0 (by simp [hxy])
    have h1 : ‖x - y‖ < 1 := by
      rw [← dist_eq_norm]
      calc dist x y ≤ dist x z + dist y z := dist_triangle_right _ _ _
        _ < 1 := by
          have h2 : dist x z < r' := hx
          have h3 : dist y z < r' := hy
          have h4 : r' ≤ 1 / 2 := min_le_right _ _
          linarith
    rw [hm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast] at h1
    have h5 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hm, h5]; simp
  exact GWMemoir.areaQ_deriv_ne_zero (h.holo.analyticAt (isOpen_halfPlane.mem_nhds hz))
    (ball_mem_nhds z hr'0) hinj

end HalfEmbedding

section Limit

variable {R : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {G₀ : ℂ → ℂ} {ρ : ℝ}

/-- The sequence is uniformly Cauchy in finite distance to the boundary. -/
lemma cauchy_middle (hR : Tendsto R atTop atTop) (hF : ∀ k, NeckEmbedding (R k) (F k))
    (hB : BoundaryConv ρ F G₀) (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ k ≥ N, ∀ l ≥ N, ∀ z : ℂ, ρ / 2 ≤ z.re → z.re ≤ S → ‖F k z - F l z‖ ≤ ε := by
  have hρ := hB.pos
  have hpi := Real.pi_gt_three
  set E₁ := 1 / (Real.exp (π * ρ / 2) - 1) with hE₁
  have hexp : 1 < Real.exp (π * ρ / 2) := Real.one_lt_exp_iff.2 (by positivity)
  have hE₁0 : 0 < E₁ := one_div_pos.2 (by linarith)
  set ε' := ε / (8 * (1 + E₁)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' * (1 + E₁) = ε / 8 := by rw [hε']; field_simp
  set T := 8 * 514 / ε with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 (hB.conv 0) (ε' / 2) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hR.eventually_ge_atTop (max S (ρ / 2) + T + 1))
  refine ⟨max N₁ N₂, fun k hk l hl z hz1 hz2 => ?_⟩
  have hSm : max S (ρ / 2) + T + 1 ≤ min (R k) (R l) :=
    le_min (hN₂ k ((le_max_right _ _).trans hk)) (hN₂ l ((le_max_right _ _).trans hl))
  set Rm := min (R k) (R l) with hRm
  have hS1 := le_max_left S (ρ / 2)
  have hS2 := le_max_right S (ρ / 2)
  have hsubk : neckStrip Rm ⊆ neckStrip (R k) := neckStrip_mono (min_le_left _ _)
  have hsubl : neckStrip Rm ⊆ neckStrip (R l) := neckStrip_mono (min_le_right _ _)
  have hin : ∀ w : ℂ, ρ / 4 ≤ w.re → w.re ≤ Rm - 1 / 2 → w ∈ neckStrip Rm := fun w h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hsm : ∀ w ∈ neckStrip ρ, ‖F k w - F l w‖ ≤ ε' := fun w hw => by
    have h1 := hN₁ k ((le_max_left _ _).trans hk) w hw
    have h2 := hN₁ l ((le_max_left _ _).trans hl) w hw
    simp only [Function.iterate_zero, id] at h1 h2
    rw [← dist_eq_norm]
    calc dist (F k w) (F l w) ≤ dist (F k w) (G₀ w) + dist (G₀ w) (F l w) := dist_triangle _ _ _
      _ ≤ ε' := by rw [dist_comm (F k w)]; linarith
  obtain ⟨c, hc⟩ := cylinder_estimate (s₀ := ρ / 4) (s₁ := Rm - 1 / 2) (by linarith)
    (h := fun z => F k z - F l z) (isOpen_neckStrip Rm) hin
    (((hF k).holo.mono hsubk).sub ((hF l).holo.mono hsubl)) fun w h1 h2 => by
      rw [(hF k).per w (hsubk (hin w h1 h2)), (hF l).per w (hsubl (hin w h1 h2))]; ring
  set s₁ := Rm - 1 / 2 with hs₁
  have hc' := hc 0 ((F k s₁ - s₁) - (F l s₁ - s₁)) ε' 514
    (fun w hw => by rw [sub_zero]; exact hsm w ⟨by linarith, by linarith⟩) fun w hw => by
      have o1 := (hF k).osc_le (s := s₁) (by linarith) (by linarith [min_le_left (R k) (R l)]) w hw
      have o2 := (hF l).osc_le (s := s₁) (by linarith) (by linarith [min_le_right (R k) (R l)]) w hw
      have e : F k w - F l w - ((F k s₁ - s₁) - (F l s₁ - s₁)) =
          ((F k w - w) - (F k s₁ - s₁)) - ((F l w - w) - (F l s₁ - s₁)) := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
  have hbd : ∀ w : ℂ, ρ / 2 ≤ w.re → w.re ≤ max S (ρ / 2) → ‖F k w - F l w - c‖ ≤ ε / 4 :=
    fun w h1 h2 => by
      refine (hc' w (by linarith) (by linarith)).trans ?_
      have a1 : ε' / (Real.exp (2 * π * (w.re - ρ / 4)) - 1) ≤ ε' * E₁ := by
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) ?_) hε'0.le
        have : Real.exp (π * ρ / 2) ≤ Real.exp (2 * π * (w.re - ρ / 4)) :=
          Real.exp_le_exp.2 (by nlinarith)
        linarith
      have a2 : 514 / (Real.exp (2 * π * (s₁ - w.re)) - 1) ≤ ε / 8 := by
        have b1 : T ≤ Real.exp (2 * π * (s₁ - w.re)) - 1 := by
          have := Real.add_one_le_exp (2 * π * (s₁ - w.re))
          have b2 : T ≤ s₁ - w.re := by linarith
          nlinarith
        calc 514 / (Real.exp (2 * π * (s₁ - w.re)) - 1) ≤ 514 / T :=
              div_le_div_of_nonneg_left (by norm_num) hT0 b1
          _ = ε / 8 := by rw [hT]; field_simp
      nlinarith
  have hcn : ‖c‖ ≤ ε / 4 + ε' := by
    have h1 := hbd ((ρ / 2 : ℝ) : ℂ) (by simp) (by simp)
    have h2 := hsm ((ρ / 2 : ℝ) : ℂ) ⟨by simp; linarith, by simp; linarith⟩
    have e : c = (F k ((ρ / 2 : ℝ) : ℂ) - F l ((ρ / 2 : ℝ) : ℂ)) -
      (F k ((ρ / 2 : ℝ) : ℂ) - F l ((ρ / 2 : ℝ) : ℂ) - c) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have h3 := hbd z hz1 (hz2.trans hS1)
  have h4 : ε' ≤ ε / 8 := by nlinarith
  calc ‖F k z - F l z‖ = ‖(F k z - F l z - c) + c‖ := by congr 1; ring
    _ ≤ ε / 4 + (ε / 4 + ε / 8) := (norm_add_le _ _).trans (by linarith)
    _ ≤ ε := by linarith

/-- **The limit of a sequence of embeddings of necks** (Proposition 2.59, first part): a
holomorphic embedding `G` of the half-cylinder with `F_k → G` uniformly with all derivatives on
`{0 < s < S}`, for every `S`. -/
theorem exists_neck_limit (hR : Tendsto R atTop atTop) (hF : ∀ k, NeckEmbedding (R k) (F k))
    (hB : BoundaryConv ρ F G₀) : ∃ G : ℂ → ℂ, HalfEmbedding G ∧ EqOn G G₀ (neckStrip ρ) ∧
      ∀ (S : ℝ) (j : ℕ), TendstoUniformlyOn (fun k => deriv^[j] (F k)) (deriv^[j] G) atTop
        (neckStrip S) := by
  have hρ := hB.pos
  set G : ℂ → ℂ := fun z => limUnder atTop fun k => F k z with hG
  have hlim : ∀ z ∈ halfPlane, Tendsto (fun k => F k z) atTop (𝓝 (G z)) := fun z hz => by
    refine CauchySeq.tendsto_limUnder ?_
    by_cases h : z.re < ρ
    · exact ((hB.conv 0).tendsto_at (show z ∈ neckStrip ρ from ⟨hz, h⟩)).cauchySeq
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := cauchy_middle hR hF hB z.re (half_pos hε)
      refine ⟨N, fun k hk l hl => ?_⟩
      rw [dist_eq_norm]
      exact (hN k hk l hl z (by linarith) le_rfl).trans_lt (half_lt_self hε)
  have hEq : EqOn G G₀ (neckStrip ρ) := fun z hz =>
    tendsto_nhds_unique (hlim z hz.1) ((hB.conv 0).tendsto_at hz)
  have hunif : ∀ (S : ℝ) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ z : ℂ, 0 < z.re → z.re ≤ S →
      ‖F k z - G z‖ ≤ ε := by
    intro S ε hε
    obtain ⟨N, hN⟩ := cauchy_middle hR hF hB S hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hB.conv 0) ε hε, eventually_ge_atTop N]
      with k h1 h2 z hz1 hz2
    by_cases h : z.re < ρ
    · have h3 := h1 z ⟨hz1, h⟩
      simp only [Function.iterate_zero, id] at h3
      rw [hEq ⟨hz1, h⟩, ← dist_eq_norm, dist_comm]
      exact h3.le
    · have h3 : Tendsto (fun l => ‖F k z - F l z‖) atTop (𝓝 ‖F k z - G z‖) :=
        (tendsto_const_nhds.sub (hlim z hz1)).norm
      exact le_of_tendsto h3 ((eventually_ge_atTop N).mono fun l hl =>
        hN k h2 l hl z (by linarith) hz2)
  have hloc : TendstoLocallyUniformlyOn F G atTop halfPlane := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_halfPlane]
    intro K hK hKc
    obtain ⟨S, hS⟩ := (hKc.image Complex.continuous_re).bddAbove
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hunif S (ε / 2) (half_pos hε)] with k hk z hz
    rw [dist_comm, dist_eq_norm]
    exact (hk z (hK hz) (hS ⟨z, hz, rfl⟩)).trans_lt (half_lt_self hε)
  have hcomp : ∀ K ⊆ halfPlane, IsCompact K → ∀ᶠ k in atTop, K ⊆ neckStrip (R k) := by
    intro K hK hKc
    obtain ⟨S, hS⟩ := (hKc.image Complex.continuous_re).bddAbove
    filter_upwards [hR.eventually_gt_atTop S] with k hk z hz
    exact ⟨hK hz, (hS ⟨z, hz, rfl⟩).trans_lt hk⟩
  have hGd : DifferentiableOn ℂ G halfPlane := by
    intro z hz
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_halfPlane z hz
    have hrs' : closedBall z (r / 2) ⊆ halfPlane :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrs
    have h1 := (hloc.mono (ball_subset_closedBall.trans hrs')).differentiableOn
      ((hcomp _ hrs' (isCompact_closedBall z (r / 2))).mono fun k hk =>
        (hF k).holo.mono (ball_subset_closedBall.trans hk)) isOpen_ball
    exact (h1.differentiableAt (ball_mem_nhds z (half_pos hr))).differentiableWithinAt
  have hGp : ∀ z ∈ halfPlane, G (z + Complex.I) = G z + Complex.I := fun z hz => by
    have hz' : z + Complex.I ∈ halfPlane := by simpa [halfPlane] using hz
    refine tendsto_nhds_unique (hlim _ hz') (((hlim z hz).add_const Complex.I).congr' ?_)
    filter_upwards [hR.eventually_gt_atTop z.re] with k hk
    exact ((hF k).per z ⟨hz, hk⟩).symm
  have hGi : InjModI halfPlane G := by
    refine injModI_of_tendsto isOpen_halfPlane convex_halfPlane.isPreconnected hGd ?_
      (fun K hK hKc => (hcomp K hK hKc).mono fun k hk =>
        ⟨(hF k).holo.mono hk, (hF k).inj.mono hk⟩) hloc
    rintro ⟨c, hc⟩
    have h1 : (1 : ℂ) ∈ halfPlane := by simp [halfPlane]
    have h2 : (1 : ℂ) + Complex.I ∈ halfPlane := by simp [halfPlane]
    have h3 := hGp 1 h1
    rw [hc h1, hc h2] at h3
    simp at h3
  refine ⟨G, ⟨hGd, hGp, hGi⟩, hEq, fun S j => ?_⟩
  -- the derivatives
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set r := ρ / 4 with hr
  have hr0 : 0 < r := by positivity
  set η := ε * r ^ j / (2 * j.factorial) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hB.conv j) ε hε, hunif (S + r) η hη0,
    hR.eventually_gt_atTop (S + r)] with k h1 h2 h3 z hz
  by_cases h : z.re < ρ
  · rw [iterate_deriv_congr (isOpen_neckStrip ρ) hEq j ⟨hz.1, h⟩]
    exact h1 z ⟨hz.1, h⟩
  · have hcb : ∀ y ∈ closedBall z r, 0 < y.re ∧ y.re ≤ S + r := fun y hy => by
      have h4 := abs_le.1 (abs_re_sub_le hy)
      have h5 := hz.2
      exact ⟨by linarith, by linarith⟩
    have hzk : z ∈ neckStrip (R k) := ⟨hz.1, by linarith [hz.2]⟩
    have hsub : closedBall z r ⊆ neckStrip (R k) := fun y hy =>
      ⟨(hcb y hy).1, (hcb y hy).2.trans_lt h3⟩
    have h6 := norm_iterate_deriv_le_of_bound (f := fun z => F k z - G z) hr0
      (((hF k).holo.mono hsub).sub (hGd.mono fun y hy => (hcb y hy).1))
      (fun y hy => h2 y (hcb y hy).1 (hcb y hy).2) j
    rw [iterate_deriv_sub (isOpen_neckStrip (R k)) (hF k).holo
      (hGd.mono (neckStrip_subset_halfPlane _)) j hzk] at h6
    rw [dist_comm, dist_eq_norm]
    refine h6.trans_lt ?_
    have : (j.factorial : ℝ) * η / r ^ j = ε / 2 := by rw [hη]; field_simp
    rw [this]; exact half_lt_self hε

/-- **Uniform bounds on the necks**: for all large `k`, on `0 < s ≤ R_k - S`, the derivative of
`F_k` is bounded from below, the derivatives of orders `1, …, n + 1` are bounded, and `Re F_k`
differs from `s` by at most `M`. -/
theorem neck_uniform_bounds (hR : Tendsto R atTop atTop) (hF : ∀ k, NeckEmbedding (R k) (F k))
    (hB : BoundaryConv ρ F G₀) : ∃ c > 0, ∃ M S : ℝ, 0 ≤ M ∧ 0 ≤ S ∧ ∀ n : ℕ, ∃ B, 0 ≤ B ∧
      ∀ᶠ k in atTop, ∀ z : ℂ, 0 < z.re → z.re ≤ R k - S →
        c ≤ ‖deriv (F k) z‖ ∧ (∀ j ≤ n, ‖deriv^[j + 1] (F k) z‖ ≤ B) ∧ |(F k z).re - z.re| ≤ M := by
  obtain ⟨G, hG, hGE, hGc⟩ := exists_neck_limit hR hF hB
  have hρ := hB.pos
  have hpi := Real.pi_gt_three
  -- the derivative is close to `1` far from both ends
  obtain ⟨S₁, hS₁1, hS₁⟩ : ∃ S₁ : ℝ, 1 ≤ S₁ ∧
      neckConst 1 * (Real.exp (-(2 * π * S₁)) + Real.exp (-(2 * π * S₁))) ≤ 1 / 2 := by
    have h1 : Tendsto (fun s : ℝ => neckConst 1 * (Real.exp (-(2 * π * s)) +
        Real.exp (-(2 * π * s)))) atTop (𝓝 (neckConst 1 * (0 + 0))) := by
      have h2 : Tendsto (fun s : ℝ => Real.exp (-(2 * π * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))
      exact (h2.add h2).const_mul _
    rw [add_zero, mul_zero] at h1
    obtain ⟨S₁, h3, h4⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_ge_atTop 1)).exists
    exact ⟨S₁, h4, h3.le⟩
  -- the bounds of the derivatives
  have hbd : ∀ n : ℕ, ∃ B, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ z : ℂ, 0 < z.re → z.re ≤ R k - 1 →
      ∀ j ≤ n, ‖deriv^[j + 1] (F k) z‖ ≤ B := by
    have hj : ∀ j : ℕ, ∃ B, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ z : ℂ, 0 < z.re → z.re ≤ R k - 1 →
        ‖deriv^[j + 1] (F k) z‖ ≤ B := by
      intro j
      obtain ⟨B₀, hB₀⟩ := hB.bdd j
      set r := min (ρ / 4) (1 / 2) with hr
      have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
      have hr1 : r ≤ ρ / 4 := min_le_left _ _
      have hr2 : r ≤ 1 / 2 := min_le_right _ _
      refine ⟨|B₀| + 1 + j.factorial * (128 / r) / r ^ j, by positivity, ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hB.conv (j + 1)) 1 one_pos] with k h1 z hz1 hz2
      by_cases h : z.re < ρ
      · have h2 := h1 z ⟨hz1, h⟩
        rw [dist_comm, dist_eq_norm] at h2
        have h3 := hB₀ z ⟨hz1, h⟩
        have h4 := norm_le_norm_add_norm_sub (deriv^[j + 1] G₀ z) (deriv^[j + 1] (F k) z)
        have h5 : 0 ≤ (j.factorial : ℝ) * (128 / r) / r ^ j := by positivity
        rw [norm_sub_rev] at h4
        linarith [le_abs_self B₀]
      · have h2 := (hF k).norm_iterate_deriv_le hr0 hr2 j (z := z) (by linarith) (by linarith)
        linarith [abs_nonneg B₀]
    intro n
    induction n with
    | zero =>
      obtain ⟨B, hB0, hB1⟩ := hj 0
      exact ⟨B, hB0, hB1.mono fun k hk z h1 h2 j hj0 => by
        obtain rfl : j = 0 := by omega
        exact hk z h1 h2⟩
    | succ n ih =>
      obtain ⟨B, hB0, hB1⟩ := ih
      obtain ⟨B', hB0', hB1'⟩ := hj (n + 1)
      refine ⟨max B B', le_max_of_le_left hB0, ?_⟩
      filter_upwards [hB1, hB1'] with k k1 k2 z h1 h2 j hjn
      rcases Nat.lt_or_ge n j with h | h
      · obtain rfl : j = n + 1 := by omega
        exact (k2 z h1 h2).trans (le_max_right _ _)
      · exact (k1 z h1 h2 j h).trans (le_max_left _ _)
  -- the lower bound in the compact part
  obtain ⟨c₀, hc₀, hc₀'⟩ := hB.immersive
  obtain ⟨c₁, hc₁, hc₁'⟩ : ∃ c₁ > 0, ∀ z : ℂ, ρ / 2 ≤ z.re → z.re ≤ S₁ → c₁ ≤ ‖deriv G z‖ := by
    set K : Set ℂ := Icc (ρ / 2) S₁ ×ℂ Icc 0 1 with hK
    have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hKs : K ⊆ halfPlane := fun z hz => by
      have := (Complex.mem_reProdIm.1 hz).1.1
      change 0 < z.re; linarith
    have hred : ∀ z : ℂ, ρ / 2 ≤ z.re → z.re ≤ S₁ → ∃ y ∈ K, deriv G z = deriv G y := by
      intro z h1 h2
      refine ⟨z + ((-⌊z.im⌋ : ℤ) : ℂ) * Complex.I, ?_, ?_⟩
      · rw [hK, Complex.mem_reProdIm]
        have e1 : (z + ((-⌊z.im⌋ : ℤ) : ℂ) * Complex.I).re = z.re := by simp
        have e2 : (z + ((-⌊z.im⌋ : ℤ) : ℂ) * Complex.I).im = Int.fract z.im := by
          rw [← Int.self_sub_floor]; simp [sub_eq_add_neg]
        rw [e1, e2]
        exact ⟨⟨h1, h2⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · exact (hG.deriv_add_int (show 0 < z.re by linarith) _).symm
    rcases K.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z h1 h2 => ?_⟩
      obtain ⟨y, hy, -⟩ := hred z h1 h2
      rw [h] at hy; exact absurd hy (notMem_empty _)
    · obtain ⟨y₀, hy₀, hmin⟩ := hKc.exists_isMinOn h (f := fun z => ‖deriv G z‖)
        ((hG.holo.deriv isOpen_halfPlane).continuousOn.mono hKs).norm
      refine ⟨‖deriv G y₀‖, norm_pos_iff.2 (hG.deriv_ne_zero (hKs hy₀)), fun z h1 h2 => ?_⟩
      obtain ⟨y, hy, e⟩ := hred z h1 h2
      rw [e]; exact hmin hy
  obtain ⟨B₀, hB₀0, hB₀⟩ := hbd 0
  set M₁ := ‖G 1‖ + 2 + 4 * neckConst 0 with hM₁
  have hN0 := neckConst_nonneg 0
  refine ⟨min (min (c₀ / 2) (c₁ / 2)) (1 / 2), by positivity, M₁ + B₀ + 1, S₁, by positivity,
    by linarith, fun n => ?_⟩
  obtain ⟨B, hB0, hBn⟩ := hbd n
  refine ⟨B, hB0, ?_⟩
  have hu1 := Metric.tendstoUniformlyOn_iff.1 (hB.conv 1) (c₀ / 2) (by positivity)
  have hu2 := Metric.tendstoUniformlyOn_iff.1 (hGc (S₁ + 1) 1) (c₁ / 2) (by positivity)
  have hu3 := Metric.tendstoUniformlyOn_iff.1 (hGc 2 0) 1 one_pos
  filter_upwards [hBn, hB₀, hu1, hu2, hu3, hR.eventually_ge_atTop (2 * S₁ + 2)]
    with k k1 k2 k3 k4 k5 k6 z hz1 hz2
  obtain ⟨c, hc⟩ := exists_const_norm_sub_le (by linarith : 2 ≤ R k) (hF k)
  have hFd : ∀ w : ℂ, w ∈ neckStrip (R k) → HasDerivAt (F k) (deriv (F k) w) w := fun w hw =>
    ((hF k).holo.differentiableAt ((isOpen_neckStrip _).mem_nhds hw)).hasDerivAt
  refine ⟨?_, fun j hj => k1 z hz1 (by linarith) j hj, ?_⟩
  · by_cases h1 : z.re < ρ
    · have h2 := k3 z ⟨hz1, h1⟩
      simp only [Function.iterate_one] at h2
      rw [dist_eq_norm] at h2
      have h3 := hc₀' z ⟨hz1, h1⟩
      have h4 := norm_sub_norm_le (deriv G₀ z) (deriv (F k) z)
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
    · by_cases h2 : z.re ≤ S₁
      · have h3 := k4 z ⟨hz1, by linarith⟩
        simp only [Function.iterate_one] at h3
        rw [dist_eq_norm] at h3
        have h4 := hc₁' z (by linarith) h2
        have h5 := norm_sub_norm_le (deriv G z) (deriv (F k) z)
        exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith)
      · have h3 := hc 1 z (by linarith) (by linarith)
        simp only [Function.iterate_one] at h3
        have h4 : HasDerivAt (fun z => F k z - z - c) (deriv (F k) z - 1) z :=
          ((hFd z ⟨hz1, by linarith⟩).fun_sub (hasDerivAt_id' z)).sub_const c
        rw [h4.deriv] at h3
        have h5 : Real.exp (-(2 * π * z.re)) + Real.exp (-(2 * π * (R k - z.re))) ≤
            Real.exp (-(2 * π * S₁)) + Real.exp (-(2 * π * S₁)) :=
          add_le_add (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_le_exp.2 (by nlinarith))
        have h6 := (h3.trans (mul_le_mul_of_nonneg_left h5 (neckConst_nonneg 1))).trans hS₁
        have h7 := norm_sub_norm_le (1 : ℂ) (deriv (F k) z)
        rw [norm_one, norm_sub_rev] at h7
        exact (min_le_right _ _).trans (by linarith)
  · -- the displacement
    have hfar : ∀ w : ℂ, 1 ≤ w.re → w.re ≤ R k - 1 → |(F k w).re - w.re| ≤ M₁ := by
      have hE : ∀ w : ℂ, 1 ≤ w.re → w.re ≤ R k - 1 → ‖F k w - w - c‖ ≤ 2 * neckConst 0 :=
        fun w h1 h2 => by
          have h3 := hc 0 w h1 h2
          simp only [Function.iterate_zero, id] at h3
          have e1 : Real.exp (-(2 * π * w.re)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
          have e2 : Real.exp (-(2 * π * (R k - w.re))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
          nlinarith
      intro w h1 h2
      have h3 := hE 1 (by simp) (by simp; linarith)
      have h4 := k5 1 ⟨by simp, by simp⟩
      simp only [Function.iterate_zero, id] at h4
      rw [dist_comm, dist_eq_norm] at h4
      have h5 : ‖F k 1‖ ≤ ‖G 1‖ + 1 := by
        have := norm_le_norm_add_norm_sub (G 1) (F k 1)
        rw [norm_sub_rev] at this
        linarith
      have h6 : ‖c‖ ≤ ‖G 1‖ + 2 + 2 * neckConst 0 := by
        have e : c = F k 1 - 1 - (F k 1 - 1 - c) := by ring
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have := norm_sub_le (F k 1) 1
        rw [norm_one] at this
        linarith
      have h7 := hE w h1 h2
      calc |(F k w).re - w.re| = |(F k w - w).re| := by rw [Complex.sub_re]
        _ ≤ ‖F k w - w‖ := Complex.abs_re_le_norm _
        _ = ‖(F k w - w - c) + c‖ := by congr 1; ring
        _ ≤ ‖F k w - w - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ M₁ := by rw [hM₁]; linarith
    by_cases h1 : 1 ≤ z.re
    · exact (hfar z h1 (by linarith)).trans (by linarith)
    · rw [not_le] at h1
      -- move to the circle `s = 1`
      set y : ℂ := z + ((1 - z.re : ℝ) : ℂ) with hy
      have hyre : y.re = 1 := by simp [hy]
      have h2 := hfar y hyre.ge (by linarith)
      have hconv : Convex ℝ {w : ℂ | 0 < w.re ∧ w.re ≤ 1} :=
        (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_le 1)
      have h3 := hconv.norm_image_sub_le_of_norm_deriv_le (f := F k) (C := B₀)
        (fun w hw => (hFd w ⟨hw.1, by linarith [hw.2]⟩).differentiableAt)
        (fun w hw => k2 w hw.1 (by linarith [hw.2]) 0 le_rfl) (x := z) (y := y) ⟨hz1, h1.le⟩
        ⟨by rw [hyre]; exact one_pos, hyre.le⟩
      have h4 : ‖y - z‖ ≤ 1 := by
        rw [hy, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have h5 : |(F k y).re - (F k z).re| ≤ B₀ := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (h3.trans (by nlinarith))
      rw [hyre] at h2
      rw [abs_le] at h2 h5 ⊢
      constructor <;> linarith

/-- **The decay of the limit** to a translation and rotation. -/
theorem exists_neck_limit_decay (hR : Tendsto R atTop atTop) (hF : ∀ k, NeckEmbedding (R k) (F k))
    {G : ℂ → ℂ} (hG : HalfEmbedding G) (hGc : ∀ (S : ℝ) (j : ℕ),
      TendstoUniformlyOn (fun k => deriv^[j] (F k)) (deriv^[j] G) atTop (neckStrip S)) :
    ∃ c : ℂ, ∀ (j : ℕ) (z : ℂ), 1 ≤ z.re →
      ‖deriv^[j] (fun z => G z - z - c) z‖ ≤ neckConst j * Real.exp (-(2 * π * z.re)) := by
  have hpi := Real.pi_gt_three
  have hex : ∀ k, ∃ c : ℂ, 2 ≤ R k → ∀ (j : ℕ) (z : ℂ), 1 ≤ z.re → z.re ≤ R k - 1 →
      ‖deriv^[j] (fun z => F k z - z - c) z‖ ≤
        neckConst j * (Real.exp (-(2 * π * z.re)) + Real.exp (-(2 * π * (R k - z.re)))) := by
    intro k
    by_cases h : 2 ≤ R k
    · obtain ⟨c, hc⟩ := exists_const_norm_sub_le h (hF k); exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hex
  -- the constants are bounded
  have h1 : Tendsto (fun k => F k 1) atTop (𝓝 (G 1)) :=
    (hGc 2 0).tendsto_at (show (1 : ℂ) ∈ neckStrip 2 from ⟨by simp, by simp⟩)
  have hbdd : ∀ᶠ k in atTop, c k ∈ closedBall (0 : ℂ) (‖G 1‖ + 2 + 2 * neckConst 0) := by
    filter_upwards [hR.eventually_ge_atTop 2, Metric.tendsto_nhds.1 h1 1 one_pos] with k k1 k2
    have h3 := hc k k1 0 1 (by simp) (by simp; linarith)
    simp only [Function.iterate_zero, id] at h3
    have e1 : Real.exp (-(2 * π * (1 : ℂ).re)) ≤ 1 := Real.exp_le_one_iff.2 (by simp; linarith)
    have e2 : Real.exp (-(2 * π * (R k - (1 : ℂ).re))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by simp; nlinarith)
    have h4 : ‖F k 1 - 1 - c k‖ ≤ 2 * neckConst 0 := by nlinarith [neckConst_nonneg 0]
    rw [mem_closedBall_zero_iff]
    have e : c k = (F k 1 - G 1) + G 1 - 1 - (F k 1 - 1 - c k) := by ring
    rw [e]
    rw [dist_eq_norm] at k2
    have h5 := norm_sub_le ((F k 1 - G 1) + G 1 - 1) (F k 1 - 1 - c k)
    have h6 := norm_sub_le ((F k 1 - G 1) + G 1) 1
    have h7 := norm_add_le (F k 1 - G 1) (G 1)
    rw [norm_one] at h6
    linarith
  obtain ⟨c₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq' hbdd.frequently
  refine ⟨c₀, fun j z hz => ?_⟩
  have hz0 : z ∈ halfPlane := by change 0 < z.re; linarith
  have hzS : z ∈ neckStrip (z.re + 1) := ⟨hz0, by linarith⟩
  have hφt := hφ.tendsto_atTop
  have hsplit : ∀ (f : ℂ → ℂ) (U : Set ℂ) (a : ℂ), IsOpen U → DifferentiableOn ℂ f U → z ∈ U →
      deriv^[j] (fun z => f z - z - a) z = deriv^[j] f z - deriv^[j] (fun z => z + a) z := by
    intro f U a hU hf hzU
    have h2 := iterate_deriv_sub hU hf
      (g := fun z => z + a) (by fun_prop) j hzU
    have e : (fun z => f z - z - a) = fun z => f z - (z + a) := by funext w; ring
    simp only at h2
    rw [e, h2]
  have hcont : Continuous fun a : ℂ => deriv^[j] (fun z => z + a) z := by
    cases j with
    | zero => exact continuous_const.add continuous_id
    | succ j =>
      have : ∀ a : ℂ, deriv^[j + 1] (fun z => z + a) z = deriv^[j] (fun _ : ℂ => (1 : ℂ)) z :=
        fun a => by
          have e : deriv (fun z : ℂ => z + a) = fun _ => 1 := by funext w; simp
          rw [Function.iterate_succ_apply, e]
      simp only [this]; exact continuous_const
  have t1 : Tendsto (fun k => ‖deriv^[j] (fun z => F (φ k) z - z - c (φ k)) z‖) atTop
      (𝓝 ‖deriv^[j] (fun z => G z - z - c₀) z‖) := by
    rw [hsplit G halfPlane c₀ isOpen_halfPlane hG.holo hz0]
    refine (((((hGc _ j).tendsto_at hzS).comp hφt).sub
      ((hcont.tendsto c₀).comp hlim)).norm).congr' ?_
    filter_upwards [hφt.eventually (hR.eventually_gt_atTop z.re)] with k hk
    rw [hsplit (F (φ k)) (neckStrip (R (φ k))) (c (φ k)) (isOpen_neckStrip _) (hF _).holo ⟨hz0, hk⟩]
    rfl
  have t2 : Tendsto (fun k => neckConst j * (Real.exp (-(2 * π * z.re)) +
      Real.exp (-(2 * π * (R (φ k) - z.re))))) atTop
      (𝓝 (neckConst j * (Real.exp (-(2 * π * z.re)) + 0))) := by
    refine (tendsto_const_nhds.add ?_).const_mul _
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact (tendsto_atTop_add_const_right _ (-z.re) (hR.comp hφt)).const_mul_atTop
      (by positivity : (0 : ℝ) < 2 * π)
  rw [add_zero] at t2
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [hφt.eventually (hR.eventually_ge_atTop (z.re + 2))] with k hk
  exact hc (φ k) (by linarith) j z hz (by linarith)

end Limit

end GWMemoir.General

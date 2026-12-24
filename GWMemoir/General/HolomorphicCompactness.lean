import GWMemoir.General.HolomorphicPlanes
import GWMemoir.General.CylinderEmbeddings

/-!
# Limits of holomorphic functions along ultrafilters, and the choice of the scale

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.2 (pp. 146–149).
Subsequences are replaced by an ultrafilter `𝒰` on the index set: a sequence in a compact space has a
limit along `𝒰`, and at the end a property which holds along `𝒰` holds for infinitely many indices.

* `ContConv 𝒰 g G Ω`: `g_n(ζ_n) → G(z)` whenever `ζ_n → z ∈ Ω` (continuous convergence, which for
  continuous limits is locally uniform convergence: `ContConv.tendstoLocallyUniformlyOn`).
* **`exists_contConv`** (Montel): holomorphic functions with a common bound have a holomorphic limit.
* **`exists_tendsto_eq`** (Hurwitz): a value `G(a)` of a limit which is not constant near `a` is
  approximated by solutions of `g_n(a_n) = w_n`, for all `w_n → G(a)`.
* `eq_zero_or_ne_zero`: the limit of functions without zeros has no zeros, or vanishes.
* **`exists_rescaling`** (the choice of the scale, in place of Hofer's lemma): for a positive
  function `r` on the unit disc with `|r(z) - r(w)| ≤ |z - w|` there is `z*` such that
  `r ≥ ½ r(z*)` on the disc about `z*` of radius `R r(z*)`, `R ≥ 1 / (4 r(0))`.
-/

set_option autoImplicit false

open Set Filter Topology Metric Function

noncomputable section

namespace GWMemoir.General

variable {ι : Type*} {𝒰 : Ultrafilter ι}

/-! ## 1. Continuous convergence -/

/-- **Continuous convergence** of functions on `ℂ` along `𝒰`. -/
def ContConv (𝒰 : Ultrafilter ι) (g : ι → ℂ → ℂ) (G : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → Tendsto (fun n => g n (ζ n)) 𝒰 (𝓝 (G z))

/-- A bounded family has a limit along an ultrafilter. -/
lemma exists_tendsto_of_mem_compact {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {t : ι → Y} (ht : ∀ᶠ n in 𝒰, t n ∈ K) : ∃ y ∈ K, Tendsto t 𝒰 (𝓝 y) :=
  hK.ultrafilter_le_nhds' (𝒰.map t) ht

/-- A property which holds eventually for every family in a compact set which avoids it holds
uniformly. -/
lemma eventually_forall_of_seq {Y : Type*} {A : Set Y} [Nonempty Y] {p : ι → Y → Prop}
    (h : ∀ t : ι → Y, (∀ᶠ n in 𝒰, t n ∈ A) → ∀ᶠ n in 𝒰, p n (t n)) :
    ∀ᶠ n in 𝒰, ∀ y ∈ A, p n y := by
  classical
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  let t : ι → Y := fun n => if hn : ∃ y ∈ A, ¬ p n y then hn.choose else Classical.arbitrary Y
  have ht : ∀ᶠ n in 𝒰, t n ∈ A ∧ ¬ p n (t n) := by
    filter_upwards [h1] with n hn
    push Not at hn
    have : t n = hn.choose := dif_pos hn
    rw [this]; exact hn.choose_spec
  obtain ⟨n, h2, h3⟩ := (ht.and (h t (ht.mono fun _ h => h.1))).exists
  exact h2.2 h3

namespace ContConv

variable {g : ι → ℂ → ℂ} {G : ℂ → ℂ} {Ω : Set ℂ}

lemma mono (h : ContConv 𝒰 g G Ω) {Ω' : Set ℂ} (hs : Ω' ⊆ Ω) : ContConv 𝒰 g G Ω' :=
  fun z hz => h z (hs hz)

lemma tendsto (h : ContConv 𝒰 g G Ω) {z : ℂ} (hz : z ∈ Ω) :
    Tendsto (fun n => g n z) 𝒰 (𝓝 (G z)) := h z hz _ tendsto_const_nhds

lemma tendstoUniformlyOn (h : ContConv 𝒰 g G Ω) (hG : ContinuousOn G Ω) {K : Set ℂ}
    (hK : IsCompact K) (hs : K ⊆ Ω) : TendstoUniformlyOn g G 𝒰 K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine eventually_forall_of_seq fun t ht => ?_
  obtain ⟨z, hz, htz⟩ := exists_tendsto_of_mem_compact hK ht
  have h1 := h z (hs hz) t htz
  have h2 : Tendsto (fun n => G (t n)) 𝒰 (𝓝 (G z)) :=
    (hG z (hs hz)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨htz, ht.mono fun _ h => hs h⟩)
  have h3 := h2.dist h1
  rw [dist_self] at h3
  exact h3.eventually (gt_mem_nhds hε)

lemma tendstoLocallyUniformlyOn (h : ContConv 𝒰 g G Ω) (hΩ : IsOpen Ω) (hG : ContinuousOn G Ω) :
    TendstoLocallyUniformlyOn g G 𝒰 Ω :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).2 fun _ hs hK => h.tendstoUniformlyOn hG hK hs

end ContConv

/-- **Montel's theorem along an ultrafilter.** -/
theorem exists_contConv {g : ι → ℂ → ℂ} {a : ℂ} {r : ℝ} {B : ℝ}
    (hg : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (g n) (ball a r) ∧ ∀ z ∈ ball a r, ‖g n z‖ ≤ B) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball a r) ∧ ContConv 𝒰 g G (ball a r) ∧
      ∀ z ∈ ball a r, ‖G z‖ ≤ B := by
  classical
  -- the pointwise limits
  have h1 : ∀ z ∈ ball a r, ∃ y ∈ closedBall (0 : ℂ) B, Tendsto (fun n => g n z) 𝒰 (𝓝 y) :=
    fun z hz => exists_tendsto_of_mem_compact (isCompact_closedBall _ _)
      (hg.mono fun n hn => mem_closedBall_zero_iff.2 (hn.2 z hz))
  choose! G hGB hG using h1
  -- a common Lipschitz constant near every point
  have hlip : ∀ z ∈ ball a r, ∃ δ > 0, ball z δ ⊆ ball a r ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in 𝒰,
      ∀ v ∈ ball z δ, ∀ w ∈ ball z δ, ‖g n v - g n w‖ ≤ L * ‖v - w‖ := by
    intro z hz
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
    refine ⟨ε / 2, by positivity, (ball_subset_ball (by linarith)).trans hεs, |B| / (ε / 4),
      by positivity, ?_⟩
    filter_upwards [hg] with n hn v hv w hw
    refine (convex_ball z (ε / 2)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun y hy => (hn.1.differentiableAt (isOpen_ball.mem_nhds
        (hεs (ball_subset_ball (by linarith) hy))))) (fun y hy => ?_) hw hv
    have hsub : closedBall y (ε / 4) ⊆ ball a r := fun x hx => hεs (by
      rw [mem_ball] at hy ⊢; rw [mem_closedBall] at hx
      linarith [dist_triangle x y z])
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      ((hn.1.mono hsub).diffContOnCl_ball le_rfl)
      fun x hx => (hn.2 x (hsub (sphere_subset_closedBall hx))).trans (le_abs_self B)
  have hcc : ContConv 𝒰 g G (ball a r) := by
    intro z hz ζ hζ
    obtain ⟨δ, hδ, hδs, L, hL, h2⟩ := hlip z hz
    have h3 : Tendsto (fun n => g n (ζ n) - g n z) 𝒰 (𝓝 0) := by
      have h4 : Tendsto (fun n => L * ‖ζ n - z‖) 𝒰 (𝓝 0) := by
        have := (tendsto_iff_norm_sub_tendsto_zero.1 hζ).const_mul L
        rwa [mul_zero] at this
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [h2, hζ.eventually (ball_mem_nhds z hδ)] with n hn hn'
      exact hn _ hn' _ (mem_ball_self hδ)
    simpa using h3.add (hG z hz)
  have hcont : ContinuousOn G (ball a r) := by
    intro z hz
    obtain ⟨δ, hδ, hδs, L, hL, h2⟩ := hlip z hz
    have h3 : ∀ w ∈ ball z δ, ‖G w - G z‖ ≤ L * ‖w - z‖ := fun w hw =>
      le_of_tendsto ((hG w (hδs hw)).sub (hG z hz)).norm
        (h2.mono fun n hn => hn w hw z (mem_ball_self hδ))
    refine ContinuousAt.continuousWithinAt (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.eventually_of_mem (ball_mem_nhds z hδ) h3) ?_
    have : Tendsto (fun w => L * ‖w - z‖) (𝓝 z) (𝓝 (L * ‖z - z‖)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto z
    simpa using this
  refine ⟨G, ?_, hcc, fun z hz => mem_closedBall_zero_iff.1 (hGB z hz)⟩
  exact (hcc.tendstoLocallyUniformlyOn isOpen_ball hcont).differentiableOn
    (hg.mono fun n hn => hn.1) isOpen_ball

/-! ## 2. Values of the limits -/

/-- **Hurwitz's theorem along an ultrafilter**: solutions of `G(a) = w` are limits of solutions of
`g_n(a_n) = w_n`. -/
theorem exists_tendsto_eq {g : ι → ℂ → ℂ} {G : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (g n) (ball a r)) (hG : DifferentiableOn ℂ G (ball a r))
    (hc : ContConv 𝒰 g G (ball a r)) (hne : ¬ ∀ᶠ z in 𝓝 a, G z = G a) {w : ι → ℂ}
    (hw : Tendsto w 𝒰 (𝓝 (G a))) :
    ∃ s : ι → ℂ, Tendsto s 𝒰 (𝓝 a) ∧ ∀ᶠ n in 𝒰, g n (s n) = w n := by
  classical
  -- solutions in every small disc
  have key : ∀ ε > 0, ∃ ρ > 0, ρ < ε ∧ ρ < r ∧ ∀ᶠ n in 𝒰, ∃ z ∈ closedBall a ρ, g n z = w n := by
    intro ε hε
    have h1 : ∀ᶠ z in 𝓝[≠] a, G z ≠ G a := by
      have han : AnalyticAt ℂ (fun z => G z - G a) a :=
        (hG.analyticAt (ball_mem_nhds a hr)).sub analyticAt_const
      rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
      · exact absurd (h.mono fun z hz => sub_eq_zero.1 hz) hne
      · exact h.mono fun z hz => sub_ne_zero.1 hz
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h1)
    set ρ := min (min ε r) δ / 2 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ < min (min ε r) δ := half_lt_self (by positivity)
    have hρr : ρ < r := hρ1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hsub : closedBall a ρ ⊆ ball a r := closedBall_subset_ball hρr
    refine ⟨ρ, hρ0, hρ1.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hρr, ?_⟩
    have hsne : ∀ z ∈ sphere a ρ, G z ≠ G a := fun z hz =>
      hδs z (sphere_subset_closedBall.trans (closedBall_subset_ball
        (hρ1.trans_le (min_le_right _ _))) hz) fun h => by
          rw [mem_singleton_iff.1 h, mem_sphere, dist_self] at hz; exact hρ0.ne hz
    obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_sphere a ρ).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hρ0.le) (f := fun z => ‖G z - G a‖)
      (((hG.continuousOn.mono (sphere_subset_closedBall.trans hsub)).sub continuousOn_const).norm)
    set e := ‖G z₁ - G a‖ with he
    have he0 : 0 < e := norm_pos_iff.2 (sub_ne_zero.2 (hsne z₁ hz₁))
    have h2 := Metric.tendstoUniformlyOn_iff.1 (hc.tendstoUniformlyOn hG.continuousOn
      (isCompact_closedBall a ρ) hsub) (e / 16) (by positivity)
    filter_upwards [hg, h2, Metric.tendsto_nhds.1 hw (e / 16) (by positivity)] with n k0 k1 k2
    have ha := mem_closedBall_self (x := a) hρ0.le
    have hsph : ∀ z ∈ sphere a ρ, e / 2 ≤ ‖g n z - g n a‖ := fun z hz => by
      have a1 := k1 z (sphere_subset_closedBall hz)
      have a2 := k1 a ha
      rw [dist_eq_norm] at a1 a2
      have a3 : e ≤ ‖G z - G a‖ := hmin hz
      have a5 := norm_sub_le ((G z - g n z) + (g n z - g n a)) (G a - g n a)
      have a6 := norm_add_le (G z - g n z) (g n z - g n a)
      rw [show (G z - g n z) + (g n z - g n a) - (G a - g n a) = G z - G a by ring] at a5
      linarith
    have hdc : DiffContOnCl ℂ (g n) (ball a ρ) := (k0.mono hsub).diffContOnCl_ball le_rfl
    have hfreq : ∃ᶠ z in 𝓝 a, g n z ≠ g n a := by
      intro hev
      simp only [not_not] at hev
      have hE : EqOn (g n) (fun _ => g n a) (ball a r) :=
        (k0.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_ball a r).isPreconnected (mem_ball_self hr) hev
      have := hsph z₁ hz₁
      rw [hE (hsub (sphere_subset_closedBall hz₁)), sub_self, norm_zero] at this
      linarith
    refine hdc.ball_subset_image_closedBall hρ0 hsph hfreq ?_
    have a2 := k1 a ha
    rw [mem_ball]
    calc dist (w n) (g n a) ≤ dist (w n) (G a) + dist (G a) (g n a) := dist_triangle _ _ _
      _ < e / 2 / 2 := by linarith
  -- a solution closest to `a`
  obtain ⟨ρ₀, hρ₀, -, hρ₀r, h0⟩ := key 1 one_pos
  have hsel : ∀ n, ∃ s : ℂ, (∃ z ∈ closedBall a ρ₀, g n z = w n) → DifferentiableOn ℂ (g n)
      (ball a r) → g n s = w n ∧ ∀ z ∈ closedBall a ρ₀, g n z = w n → dist s a ≤ dist z a := by
    intro n
    by_cases h1 : (∃ z ∈ closedBall a ρ₀, g n z = w n) ∧ DifferentiableOn ℂ (g n) (ball a r)
    · obtain ⟨⟨z, hz, hzw⟩, hd⟩ := h1
      have hcl : IsCompact (closedBall a ρ₀ ∩ g n ⁻¹' {w n}) :=
        (isCompact_closedBall a ρ₀).of_isClosed_subset
          ((hd.continuousOn.mono (closedBall_subset_ball hρ₀r)).preimage_isClosed_of_isClosed
            isClosed_closedBall isClosed_singleton) inter_subset_left
      obtain ⟨s, hs, hmin⟩ := hcl.exists_isMinOn ⟨z, hz, hzw⟩
        (f := fun z => dist z a) (continuous_id.dist continuous_const).continuousOn
      exact ⟨s, fun _ _ => ⟨hs.2, fun z hz hzw => hmin ⟨hz, hzw⟩⟩⟩
    · exact ⟨0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose s hs using hsel
  refine ⟨s, Metric.tendsto_nhds.2 fun ε hε => ?_, ?_⟩
  · obtain ⟨ρ, -, hρε, -, h1⟩ := key (min ε ρ₀) (lt_min hε hρ₀)
    filter_upwards [h0, hg, h1] with n n0 n1 ⟨z, hz, hzw⟩
    have hz' : dist z a < min ε ρ₀ := (mem_closedBall.1 hz).trans_lt hρε
    exact ((hs n n0 n1).2 z (mem_closedBall.2 (hz'.le.trans (min_le_right _ _))) hzw).trans_lt
      (hz'.trans_le (min_le_left _ _))
  · filter_upwards [h0, hg] with n n0 n1 using (hs n n0 n1).1

/-- The limit of functions without zeros has no zeros, or it vanishes identically. -/
theorem eq_zero_or_ne_zero {g : ι → ℂ → ℂ} {G : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hg : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (g n) (ball a r)) (hG : DifferentiableOn ℂ G (ball a r))
    (hc : ContConv 𝒰 g G (ball a r)) (h0 : ∀ᶠ n in 𝒰, ∀ z ∈ ball a r, g n z ≠ 0) :
    (∀ z ∈ ball a r, G z = 0) ∨ ∀ z ∈ ball a r, G z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨z₁, hz₁, h1⟩, z₀, hz₀, h2⟩ := hcon
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 isOpen_ball z₀ hz₀
  have hne : ¬ ∀ᶠ z in 𝓝 z₀, G z = G z₀ := fun h => h1 (by
    have hE := (hG.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := G z₀)) (convex_ball a r).isPreconnected hz₀ h
    rw [hE hz₁, h2])
  obtain ⟨s, hs, hsw⟩ := exists_tendsto_eq (𝒰 := 𝒰) hε (hg.mono fun n hn => hn.mono hεs)
    (hG.mono hεs) (hc.mono hεs) hne (w := fun _ => 0) (by rw [h2]; exact tendsto_const_nhds)
  obtain ⟨n, h3, h4, h5⟩ := (h0.and (hsw.and (hs.eventually (ball_mem_nhds z₀ hε)))).exists
  exact h3 _ (hεs h5) h4

/-! ## 3. The choice of the scale -/

/-- **The choice of the scale.**  A positive function on the closed disc of radius `1/2` with
Lipschitz constant `1`. -/
theorem exists_rescaling {r : ℂ → ℝ} (h0 : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), 0 < r z)
    (hl : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ∀ w ∈ closedBall (0 : ℂ) (1 / 2), r z ≤ r w + ‖z - w‖) :
    ∃ z ∈ closedBall (0 : ℂ) (1 / 2), ∃ R, 1 / (4 * r 0) ≤ R ∧ R * r z ≤ 1 / 4 ∧
      closedBall z (R * r z) ⊆ closedBall 0 (1 / 2) ∧ ∀ w ∈ closedBall z (R * r z), r z / 2 ≤ r w := by
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := mem_closedBall_self (by norm_num)
  have hc : ContinuousOn r (closedBall 0 (1 / 2)) := by
    refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
    have h1 := hl z hz w hw
    have h2 := hl w hw z hz
    rw [norm_sub_rev] at h2
    constructor <;> linarith
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn ⟨0, h00⟩
    (f := fun w => (1 / 2 - ‖w‖) / r w)
    ((continuousOn_const.sub continuous_norm.continuousOn).div hc fun w hw => (h0 w hw).ne')
  have hrz := h0 z hz
  have hr0 := h0 0 h00
  have hz' : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hz
  have hle : ∀ w ∈ closedBall (0 : ℂ) (1 / 2), (1 / 2 - ‖w‖) / r w ≤ (1 / 2 - ‖z‖) / r z :=
    fun w hw => hmax hw
  have hle0 := hle 0 h00
  rw [norm_zero, sub_zero] at hle0
  have hpos : 0 < 1 / 2 - ‖z‖ := by
    have h1 : 0 < (1 / 2 - ‖z‖) / r z := lt_of_lt_of_le (by positivity) hle0
    exact (div_pos_iff_of_pos_right hrz).1 h1
  have hRr : (1 / 2 - ‖z‖) / r z / 2 * r z = (1 / 2 - ‖z‖) / 2 := by field_simp
  have hsub : closedBall z ((1 / 2 - ‖z‖) / 2) ⊆ closedBall 0 (1 / 2) := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' w z
    linarith
  refine ⟨z, hz, (1 / 2 - ‖z‖) / r z / 2, ?_, ?_, ?_, ?_⟩
  · calc 1 / (4 * r 0) = 1 / 2 / r 0 / 2 := by field_simp; norm_num
      _ ≤ _ := by linarith
  · rw [hRr]; linarith [norm_nonneg z]
  · rw [hRr]; exact hsub
  · rw [hRr]
    intro w hw
    have hw' := hsub hw
    have h1 := hle w hw'
    rw [mem_closedBall, dist_eq_norm] at hw
    have h2 := norm_le_norm_add_norm_sub' w z
    rw [div_le_div_iff₀ (h0 w hw') hrz] at h1
    have h3 : (1 / 2 - ‖z‖) / 2 * r z ≤ (1 / 2 - ‖w‖) * r z :=
      mul_le_mul_of_nonneg_right (by linarith) hrz.le
    have h4 : (1 / 2 - ‖z‖) * (r z / 2) ≤ (1 / 2 - ‖z‖) * r w := by linarith
    exact le_of_mul_le_mul_left h4 hpos

end GWMemoir.General

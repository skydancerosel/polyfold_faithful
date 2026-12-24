import GWMemoir.General.Degeneration

/-!
# Bubbling off does not occur for injective holomorphic maps into stable objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.2 (pp. 146–149).
Holomorphic embeddings `g_n` of a disc into a family of noded surfaces `Y_n` which degenerates to
`X` (`Degeneration`) are considered.  If the gradients were not bounded near the centre, a
rescaled sequence would have as limit a holomorphic embedding `h : ℂ → X` into the complement of the
nodal points, so that a component of `X` were a sphere with at most two special points, on which the
map `u` of the stable map would be constant.

* `goodRadius g n z`: the radius of the largest disc about `z` which `g_n` maps into one of the
  coordinate discs; it plays the role of `1 / |∇g_n(z)|`.
* **`exists_good_disc`**: under the stability condition a fixed disc about the centre is mapped into
  one coordinate disc; `alternative_of_stable`: hence `g_n` converges near the centre or escapes
  into a neck.
* `StableWith X u`: on a component which is not stable the map `u` is not constant.
-/

set_option autoImplicit false

open Set Filter Topology Metric Function

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X : NodalSurface m}

/-- **Stability by components** of a noded surface with a map `u`: `u` is not constant on a component
which is not stable. -/
def StableWith {Q : Type*} (X : NodalSurface m) (u : X.S → Q) : Prop :=
  ∀ p, X.IsUnstableComponent p → ∃ y ∈ connectedComponent p, u y ≠ u p

/-- A map which is constant on the image of an embedding of `ℂ \ {0}` which omits the special points
does not satisfy the stability condition. -/
theorem StableWith.false_of_plane {Q : Type*} [TopologicalSpace Q] [T2Space Q] {u : X.S → Q}
    (hst : StableWith X u) (hu : Continuous u) {h : ℂ → X.S} (hh : ∀ z ≠ 0, HolInto X h z)
    (hi : InjOn h {0}ᶜ) (hs : ∀ z ≠ 0, h z ∉ X.special) (hc : ∀ z ≠ 0, u (h z) = u (h 1)) :
    False := by
  have hpc : IsPreconnected (h '' {0}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected.image _
      fun z hz => (hh z hz).1.continuousWithinAt
  have hm : MapsTo h {0}ᶜ (connectedComponent (h 1)) := fun z hz =>
    hpc.subset_connectedComponent (mem_image_of_mem h (show (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) from
      one_ne_zero)) (mem_image_of_mem h hz)
  obtain ⟨h1, h2⟩ := isUnstable_of_punctured_plane hh hi hm hs
  obtain ⟨y, hy, hne⟩ := hst _ h1
  exact hne (h2 u hu hc y hy)

namespace Degeneration

variable {𝒟 : SmallDiskStructure X} {Y : ι → NodalSurface m} (Φ : Degeneration 𝒰 𝒟 Y)

/-! ## 1. The good radius -/

/-- The radii `≤ 1/4` of the discs about `z` which are mapped into one coordinate disc. -/
def goodRadii (g : ∀ n, ℂ → (Y n).S) (n : ι) (z : ℂ) : Set ℝ :=
  {ρ | 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ∃ i, MapsTo (g n) (ball z ρ) (Φ.goodSet i n)}

/-- **The good radius.** -/
def goodRadius (g : ∀ n, ℂ → (Y n).S) (n : ι) (z : ℂ) : ℝ := sSup (Φ.goodRadii g n z)

variable {Φ} {g : ∀ n, ℂ → (Y n).S} {n : ι} {z w : ℂ} {ρ : ℝ}

lemma bddAbove_goodRadii : BddAbove (Φ.goodRadii g n z) := ⟨1 / 4, fun _ h => h.2.1⟩

lemma le_goodRadius (h : ρ ∈ Φ.goodRadii g n z) : ρ ≤ Φ.goodRadius g n z :=
  le_csSup bddAbove_goodRadii h

lemma exists_good (h : ρ < Φ.goodRadius g n z) (h0 : 0 < ρ) :
    ∃ i, MapsTo (g n) (ball z ρ) (Φ.goodSet i n) := by
  have hne : (Φ.goodRadii g n z).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    rw [goodRadius, hcon, Real.sSup_empty] at h
    linarith
  obtain ⟨ρ', ⟨-, -, i, hi⟩, hlt⟩ := exists_lt_of_lt_csSup hne h
  exact ⟨i, hi.mono_left (ball_subset_ball hlt.le)⟩

lemma goodRadii_nonempty (hcov : ∀ t : (Y n).S, ∃ i, t ∈ Φ.goodSet i n) (hc : ContinuousAt (g n) z) :
    (Φ.goodRadii g n z).Nonempty := by
  obtain ⟨i, hi⟩ := hcov (g n z)
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.eventually ((Φ.isOpen_goodSet i n).mem_nhds hi))
  exact ⟨min ε (1 / 4), by positivity, min_le_right _ _, i, fun w hw =>
    h1 w (ball_subset_ball (min_le_left _ _) hw)⟩

lemma goodRadius_pos (h : (Φ.goodRadii g n z).Nonempty) : 0 < Φ.goodRadius g n z := by
  obtain ⟨ρ, hρ⟩ := h; exact hρ.1.trans_le (le_goodRadius hρ)

lemma goodRadius_lipschitz (hz : (Φ.goodRadii g n z).Nonempty) (hw : (Φ.goodRadii g n w).Nonempty) :
    Φ.goodRadius g n z ≤ Φ.goodRadius g n w + ‖z - w‖ := by
  refine csSup_le hz fun ρ hρ => ?_
  rcases le_or_gt ρ ‖z - w‖ with h | h
  · linarith [goodRadius_pos hw]
  · obtain ⟨h1, h2, i, h3⟩ := hρ
    have : ρ - ‖z - w‖ ∈ Φ.goodRadii g n w := ⟨by linarith, by linarith [norm_nonneg (z - w)], i,
      h3.mono_left fun y hy => by
        rw [mem_ball] at hy ⊢
        have := dist_triangle y w z
        rw [dist_comm w z, dist_eq_norm z w] at this
        linarith⟩
    linarith [le_goodRadius this]

/-! ## 2. No bubbles -/

variable (Φ)

/-- **Bubbling off does not occur** for holomorphic embeddings `g_n` of the unit disc into `Y_n` which
avoid the nodal points and hit at most one marked point, if maps `U_n → u` are given with
`U_n ∘ g_n → v` and `(X, u)` is stable by components. -/
theorem exists_good_disc (g : ∀ n, ℂ → (Y n).S)
    (hg : ∀ᶠ n in 𝒰, ∀ z ∈ ball (0 : ℂ) 1, HolInto (Y n) (g n) z ∧ g n z ∉ nodalPts (Y n))
    (hinj : ∀ᶠ n in 𝒰, InjOn (g n) (ball 0 1))
    (hm : ∀ i i', (∀ᶠ n in 𝒰, (Y n).marked i ∈ g n '' ball 0 1) →
      (∀ᶠ n in 𝒰, (Y n).marked i' ∈ g n '' ball 0 1) → i = i')
    {Q : Type*} [TopologicalSpace Q] [T2Space Q] {U : ∀ n, (Y n).S → Q} {u : X.S → Q}
    (hu : Continuous u)
    (hU : ∀ t q, Φ.Lim t q → Tendsto (fun n => U n (t n)) 𝒰 (𝓝 (u q))) {v : ℂ → Q}
    (hv : ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) →
      Tendsto (fun n => U n (g n (ζ n))) 𝒰 (𝓝 (v z)))
    (hst : StableWith X u) :
    ∃ r > 0, ∃ i, ∀ᶠ n in 𝒰, MapsTo (g n) (ball 0 r) (Φ.goodSet i n) := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  -- the good radius at the centre tends to zero
  have hne : ∀ᶠ n in 𝒰, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), (Φ.goodRadii g n z).Nonempty := by
    filter_upwards [hg, Φ.eventually_cover] with n h1 h2 z hz
    exact goodRadii_nonempty h2 (h1 z (hsub hz)).1.1
  have hr0 : Tendsto (fun n => Φ.goodRadius g n 0) 𝒰 (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 : ∀ᶠ n in 𝒰, ¬ ε / 2 < Φ.goodRadius g n 0 := by
      refine Ultrafilter.eventually_not.2 fun h1 => ?_
      obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1
        (h1.mono fun n hn => exists_good hn (half_pos hε))
      obtain ⟨n, h2, h3⟩ := (hi.and (hcon (ε / 2) (half_pos hε) i)).exists
      exact h3 h2
    filter_upwards [h1, hne] with n h2 h3
    have h4 := goodRadius_pos (h3 0 (mem_closedBall_self (by norm_num)))
    rw [Real.dist_eq, sub_zero, abs_of_pos h4]
    linarith
  -- the choice of the scale
  have hsc : ∀ n, ∃ zs : ℂ, ∃ R : ℝ, (∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      (Φ.goodRadii g n z).Nonempty) → zs ∈ closedBall (0 : ℂ) (1 / 2) ∧
      1 / (4 * Φ.goodRadius g n 0) ≤ R ∧ R * Φ.goodRadius g n zs ≤ 1 / 4 ∧
      closedBall zs (R * Φ.goodRadius g n zs) ⊆ closedBall 0 (1 / 2) ∧
      ∀ w ∈ closedBall zs (R * Φ.goodRadius g n zs),
        Φ.goodRadius g n zs / 2 ≤ Φ.goodRadius g n w := fun n => by
    by_cases h : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), (Φ.goodRadii g n z).Nonempty
    · obtain ⟨z, hz, R, h1⟩ := exists_rescaling (r := Φ.goodRadius g n)
        (fun z hz => goodRadius_pos (h z hz))
        fun z hz w hw => goodRadius_lipschitz (h z hz) (h w hw)
      exact ⟨z, R, fun _ => ⟨hz, h1⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose zs R hsc using hsc
  set ρ : ι → ℝ := fun n => Φ.goodRadius g n (zs n) with hρ
  have hS := hne.mono fun n hn => hsc n hn
  have hρ0 : ∀ᶠ n in 𝒰, 0 < ρ n := by
    filter_upwards [hS, hne] with n h1 h2 using goodRadius_pos (h2 _ h1.1)
  have hr0' : ∀ᶠ n in 𝒰, 0 < Φ.goodRadius g n 0 :=
    hne.mono fun n h => goodRadius_pos (h 0 (mem_closedBall_self (by norm_num)))
  have hRtop : Tendsto R 𝒰 atTop := by
    have h1 : Tendsto (fun n => 1 / (4 * Φ.goodRadius g n 0)) 𝒰 atTop := by
      have h2 : Tendsto (fun n => 4 * Φ.goodRadius g n 0) 𝒰 (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hr0.const_mul 4, ?_⟩
        filter_upwards [hr0'] with n h using mem_Ioi.2 (by positivity)
      exact h2.inv_tendsto_nhdsGT_zero.congr fun n => (one_div _).symm
    exact tendsto_atTop_mono' _ (hS.mono fun n h => h.2.1) h1
  have hρlim : Tendsto ρ 𝒰 (𝓝 0) := by
    refine squeeze_zero' (hρ0.mono fun _ h => h.le) ?_ hr0
    filter_upwards [hS, hr0', hρ0] with n ⟨_, h1, h2, _⟩ h3 h4
    have h5 : 1 / (4 * Φ.goodRadius g n 0) * ρ n ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right h1 h4.le).trans h2
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)] at h5
    linarith
  -- the rescaled maps
  set f : ∀ n, ℂ → (Y n).S := fun n ζ => g n (zs n + ρ n * ζ) with hf
  have hin : ∀ K : ℝ, ∀ᶠ n in 𝒰, ∀ ζ : ℂ, ‖ζ‖ ≤ K → zs n + ρ n * ζ ∈
      closedBall (zs n) (R n * ρ n) ∧ zs n + ρ n * ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
    intro K
    filter_upwards [hS, hρ0, hRtop.eventually (eventually_ge_atTop K)] with n h1 h2 h3 ζ hζ
    have h4 : zs n + ρ n * ζ ∈ closedBall (zs n) (R n * ρ n) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos h2, mul_comm]
      exact mul_le_mul_of_nonneg_right (hζ.trans h3) h2.le
    exact ⟨h4, h1.2.2.2.1 h4⟩
  have hfhol : ∀ K : ℝ, ∀ᶠ n in 𝒰, ∀ ζ : ℂ, ‖ζ‖ ≤ K →
      HolInto (Y n) (f n) ζ ∧ f n ζ ∉ nodalPts (Y n) := by
    intro K
    filter_upwards [hin K, hg] with n h1 h2 ζ hζ
    have h3 := h2 _ (hsub (h1 ζ hζ).2)
    exact ⟨h3.1.comp_analytic (τ := fun ζ => zs n + ρ n * ζ)
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)), h3.2⟩
  -- no fixed disc of radius more than one is mapped into a coordinate disc
  have hA : ∀ i, ¬ ∀ᶠ n in 𝒰, MapsTo (f n) (closedBall 0 (3 / 2)) (Φ.goodSet i n) := by
    intro i hi
    obtain ⟨n, h1, h2, h3⟩ := (hi.and (hρ0.and (hρlim.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))))).exists
    have h4 : 3 / 2 * ρ n ∈ Φ.goodRadii g n (zs n) := by
      refine ⟨by positivity, by linarith, i, fun y hy => ?_⟩
      have h5 : (ρ n : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
      have h6 : f n ((y - zs n) / ρ n) = g n y := by
        simp only [hf]; rw [mul_div_cancel₀ _ h5, add_sub_cancel]
      rw [← h6]
      refine h1 (mem_closedBall_zero_iff.2 ?_)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2, div_le_iff₀ h2]
      exact (mem_ball_iff_norm.1 hy).le
    have h7 := le_goodRadius h4
    change 3 / 2 * ρ n ≤ ρ n at h7
    linarith
  -- the local alternative for the rescaled maps
  have halt : ∀ a ∈ (univ : Set ℂ), Φ.Alternative f a := by
    intro a _
    have h1 : ∀ᶠ n in 𝒰, ∃ i, MapsTo (f n) (ball a (1 / 4)) (Φ.goodSet i n) := by
      filter_upwards [hin ‖a‖, hS, hρ0] with n h1 h2 h3
      have h4 := h2.2.2.2.2 _ (h1 a le_rfl).1
      obtain ⟨i, hi⟩ := exists_good (ρ := ρ n / 4) (lt_of_lt_of_le (by linarith) h4) (by positivity)
      refine ⟨i, fun y hy => hi ?_⟩
      rw [mem_ball, dist_eq_norm] at hy ⊢
      rw [show zs n + ρ n * y - (zs n + ρ n * a) = ρ n * (y - a) by ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3]
      calc ρ n * ‖y - a‖ < ρ n * (1 / 4) := mul_lt_mul_of_pos_left hy h3
        _ = ρ n / 4 := by ring
    obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h1
    refine ⟨1 / 4, by norm_num, Φ.exists_limit_or_escape (i := i) ?_ hi⟩
    filter_upwards [hfhol (‖a‖ + 1 / 4)] with n h1 z hz
    refine h1 z ?_
    have := norm_le_norm_add_norm_sub' z a
    rw [mem_ball, dist_eq_norm] at hz
    linarith
  rcases Φ.limit_or_escape isOpen_univ isPreconnected_univ univ_nonempty halt with
    ⟨h, hh⟩ | ⟨x, hx⟩
  swap
  · refine hA (.inr x) (eventually_forall_of_seq fun ζ hζ => ?_)
    obtain ⟨z, -, hz⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall _ _) hζ
    exact Φ.good_of_esc (hx z trivial ζ hz)
  by_cases hconst : ∀ a b, h a = h b
  · obtain ⟨i, hi⟩ := Φ.exists_good_of_lim (Φ.lim_notMem ((hh 0 trivial).2 _ tendsto_const_nhds))
    refine hA i (eventually_forall_of_seq fun ζ hζ => ?_)
    obtain ⟨z, -, hz⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall _ _) hζ
    exact hi _ (hconst z 0 ▸ (hh z trivial).2 ζ hz)
  push Not at hconst
  obtain ⟨a₁, b₁, hab⟩ := hconst
  -- injectivity of the rescaled maps and of the limit
  have hfinj : ∀ K : ℝ, ∀ᶠ n in 𝒰, InjOn (f n) (closedBall 0 K) := by
    intro K
    filter_upwards [hin K, hinj, hρ0] with n h1 h2 h3 a ha b hb hab
    have h4 := h2 (hsub (h1 a (mem_closedBall_zero_iff.1 ha)).2)
      (hsub (h1 b (mem_closedBall_zero_iff.1 hb)).2) hab
    exact mul_left_cancel₀ (by exact_mod_cast h3.ne') (add_left_cancel h4)
  have hsep : ∀ a b : ℂ, ∀ ζ ζ' : ι → ℂ, Tendsto ζ 𝒰 (𝓝 a) → Tendsto ζ' 𝒰 (𝓝 b) →
      (∀ᶠ n in 𝒰, f n (ζ n) = f n (ζ' n)) → a = b := by
    intro a b ζ ζ' hζ hζ' he
    refine tendsto_nhds_unique hζ (hζ'.congr' ?_)
    have h1 := hζ.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖))
    have h2 := hζ'.norm.eventually (gt_mem_nhds (lt_add_one ‖b‖))
    filter_upwards [he, h1, h2, hfinj (max (‖a‖ + 1) (‖b‖ + 1))] with n k1 k2 k3 k4
    exact (k4 (mem_closedBall_zero_iff.2 (k2.le.trans (le_max_left _ _)))
      (mem_closedBall_zero_iff.2 (k3.le.trans (le_max_right _ _))) k1).symm
  have hnlc : ∀ a, ¬ LocalConst h a := fun a h1 => hab
    ((eq_of_localConst isPreconnected_univ (fun z hz => (hh z hz).1) (mem_univ a) (mem_univ a₁)
      h1).trans (eq_of_localConst isPreconnected_univ (fun z hz => (hh z hz).1) (mem_univ a)
        (mem_univ b₁) h1).symm)
  have hseq : ∀ a, ∀ t, Φ.Lim t (h a) → ∃ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 a) ∧
      ∀ᶠ n in 𝒰, f n (ζ n) = t n := fun a t ht => by
    refine Φ.exists_seq_eq one_pos ?_ (hh.mono (subset_univ (ball a 1))) (hnlc a) ht
    filter_upwards [hfhol (‖a‖ + 1)] with n h1 z hz
    refine (h1 z ?_).1
    have := norm_le_norm_add_norm_sub' z a
    rw [mem_ball, dist_eq_norm] at hz
    linarith
  have hhinj : Injective h := fun a b hab => by
    obtain ⟨ζ, hζ, he⟩ := hseq a (fun n => f n b) (hab ▸ (hh b trivial).2 _ tendsto_const_nhds)
    exact hsep a b ζ _ hζ tendsto_const_nhds he
  -- at most one marked point
  have hmark : ∃ a₀ : ℂ, ∀ a ≠ a₀, h a ∉ range X.marked := by
    have key : ∀ a i, X.marked i = h a → ∃ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 a) ∧
        (∀ᶠ n in 𝒰, f n (ζ n) = (Y n).marked i) ∧
        ∀ᶠ n in 𝒰, (Y n).marked i ∈ g n '' ball 0 1 := by
      intro a i hi
      obtain ⟨ζ, hζ, he⟩ := hseq a _ (hi ▸ Φ.lim_marked i)
      refine ⟨ζ, hζ, he, ?_⟩
      filter_upwards [he, hin (‖a‖ + 1), hζ.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖))]
        with n k1 k2 k3
      exact ⟨_, hsub (k2 _ k3.le).2, k1⟩
    by_cases h1 : ∃ a₀, h a₀ ∈ range X.marked
    · obtain ⟨a₀, i₀, h0⟩ := h1
      refine ⟨a₀, fun a ha => ?_⟩
      rintro ⟨i, hi⟩
      obtain ⟨ζ, k1, k2, k3⟩ := key a i hi
      obtain ⟨ζ', k1', k2', k3'⟩ := key a₀ i₀ h0
      obtain rfl := hm i i₀ k3 k3'
      refine ha (hsep a a₀ ζ ζ' k1 k1' ?_)
      filter_upwards [k2, k2'] with n l1 l2 using l1.trans l2.symm
    · push Not at h1
      exact ⟨0, fun a _ => h1 a⟩
  obtain ⟨a₀, ha₀⟩ := hmark
  -- the map is constant on the bubble
  obtain ⟨z₀, hz₀, hzs⟩ := exists_tendsto_of_mem_compact (𝒰 := 𝒰) (isCompact_closedBall (0 : ℂ) (1 / 2))
    (hS.mono fun n h => h.1)
  have hval : ∀ a, u (h a) = v z₀ := fun a => by
    refine tendsto_nhds_unique (hU _ _ ((hh a trivial).2 _ tendsto_const_nhds))
      (hv z₀ (hsub hz₀) _ ?_)
    have h1 : Tendsto (fun n => (ρ n : ℂ)) 𝒰 (𝓝 0) := by
      exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp hρlim
    simpa using hzs.add (h1.mul_const a)
  refine hst.false_of_plane hu (h := fun z => h (z + a₀)) (fun z _ => ?_) (fun a _ b _ hab => ?_)
    (fun z hz => ?_) fun z _ => by rw [hval, hval]
  · exact (hh (z + a₀) trivial).1.comp_analytic (τ := fun z => z + a₀)
      (analyticAt_id.add analyticAt_const)
  · exact add_right_cancel (hhinj hab)
  · rintro (h1 | h1)
    · exact ha₀ (z + a₀) (fun h2 => hz (add_eq_right.1 h2)) h1
    · exact Φ.lim_notMem ((hh (z + a₀) trivial).2 _ tendsto_const_nhds) h1

/-- **The maps `g_n` converge near the centre, or escape into a neck.** -/
theorem alternative_of_stable (g : ∀ n, ℂ → (Y n).S)
    (hg : ∀ᶠ n in 𝒰, ∀ z ∈ ball (0 : ℂ) 1, HolInto (Y n) (g n) z ∧ g n z ∉ nodalPts (Y n))
    (hinj : ∀ᶠ n in 𝒰, InjOn (g n) (ball 0 1))
    (hm : ∀ i i', (∀ᶠ n in 𝒰, (Y n).marked i ∈ g n '' ball 0 1) →
      (∀ᶠ n in 𝒰, (Y n).marked i' ∈ g n '' ball 0 1) → i = i')
    {Q : Type*} [TopologicalSpace Q] [T2Space Q] {U : ∀ n, (Y n).S → Q} {u : X.S → Q}
    (hu : Continuous u)
    (hU : ∀ t q, Φ.Lim t q → Tendsto (fun n => U n (t n)) 𝒰 (𝓝 (u q))) {v : ℂ → Q}
    (hv : ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) →
      Tendsto (fun n => U n (g n (ζ n))) 𝒰 (𝓝 (v z)))
    (hst : StableWith X u) : Φ.Alternative g 0 := by
  obtain ⟨r, hr, i, hi⟩ := Φ.exists_good_disc g hg hinj hm hu hU hv hst
  have hs : ball (0 : ℂ) (min r 1) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  exact ⟨min r 1, lt_min hr one_pos, Φ.exists_limit_or_escape (i := i)
    (hg.mono fun n h z hz => h z (ball_subset_ball (min_le_right _ _) hz))
    (hi.mono fun n h => h.mono_left hs)⟩

end Degeneration

end GWMemoir.General

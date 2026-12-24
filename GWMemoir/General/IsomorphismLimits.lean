import GWMemoir.General.BubbleExclusion
import GWMemoir.General.HolomorphicIsomorphism

/-!
# Sequences of isomorphisms between degenerating families converge away from the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.4 (p. 64) and
Appendix 5.2 (pp. 146–149).  `Y_n` and `Y'_n` are families of noded surfaces which degenerate to `X`
and `X'`, with maps `U_n → u`, `U'_n → u'`, and `φ_n : Y_n → Y'_n` are isomorphisms with
`U'_n ∘ φ_n = U_n`.  `(X, u)` and `(X', u')` are stable by components.

* `exists_exp_of_injOn`: a holomorphic function without zeros, injective on a disc, satisfies
  `f(z) = f(0) e^w` with `|w| ≤ C |z|`, `C` independent of `f`.
* `MapsTend Φ U u`: the maps `U_n` converge to `u` in `C⁰`, on the core and on the necks.
* `IsoData`: the isomorphisms with these data; `IsoData.symm`.
* `IsoData.alternative`: near a point which is not nodal `φ_n` converges or escapes into a neck.
* **`IsoData.not_escape`**: it does not escape.
* **`IsoData.exists_lim`**: `φ_n` converges near every point of `X` which is not nodal.
-/

set_option autoImplicit false

open Set Filter Topology Metric Function

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X X' : NodalSurface m}

/-! ## 1. Functions without zeros -/

/-- **The distortion of a holomorphic function without zeros which is injective on a disc.** -/
theorem exists_exp_of_injOn {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hf : DifferentiableOn ℂ f (ball 0 ρ)) (h0 : ∀ z ∈ ball (0 : ℂ) ρ, f z ≠ 0)
    (hi : InjOn f (ball 0 ρ)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (ρ / 2)) :
    ∃ w : ℂ, f z = f 0 * Complex.exp w ∧ ‖w‖ ≤ 2 * Real.pi * (256 / ρ) * ‖z‖ := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball 0 ρ) :=
    (hf.deriv isOpen_ball).div hf h0
  obtain ⟨L, hL0, hL⟩ := hd.isExactOn_ball.with_val_at 0 0
  have hexp : ∀ z ∈ ball (0 : ℂ) ρ, f z = f 0 * Complex.exp (L z) := by
    intro z hz
    have h1 : ∀ w ∈ ball (0 : ℂ) ρ, HasDerivAt (fun w => f w * Complex.exp (-L w)) 0 w :=
      fun w hw => by
        have h2 := (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.mul (hL w hw).neg.cexp
        refine HasDerivAt.congr_deriv h2 ?_
        have := h0 w hw
        have e : f w * (Complex.exp (-L w) * -(deriv f w / f w)) =
            -(deriv f w * Complex.exp (-L w)) := by field_simp
        exact (congrArg (fun x => deriv f w * Complex.exp (-L w) + x) e).trans (add_neg_cancel _)
    have h2 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) ρ).isPreconnected
      (fun w hw => (h1 w hw).differentiableAt.differentiableWithinAt) (fun w hw => (h1 w hw).deriv)
      hz h00
    simp only [hL0, neg_zero, Complex.exp_zero, mul_one] at h2
    rw [← h2, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    exact_mod_cast mul_ne_zero two_ne_zero this
  set F : ℂ → ℂ := fun z => L z / (2 * Real.pi) with hF
  have hFd : DifferentiableOn ℂ F (ball 0 ρ) := fun z hz =>
    ((hL z hz).differentiableAt.div_const _).differentiableWithinAt
  have hFi : InjModI (ball 0 ρ) F := by
    intro x hx y hy k hk
    refine ⟨0, ?_⟩
    have h1 : L x = L y + k * (2 * Real.pi * Complex.I) := by
      simp only [hF] at hk
      field_simp at hk
      linear_combination hk
    have h2 : f x = f y := by
      rw [hexp x hx, hexp y hy, h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [hi hx hy h2]
  have hbd : ∀ w ∈ ball (0 : ℂ) (ρ / 2), ‖deriv F w‖ ≤ 256 / ρ := by
    intro w hw
    have hs : ball w (ρ / 2) ⊆ ball 0 ρ := fun y hy => by
      rw [mem_ball] at hy hw ⊢
      linarith [dist_triangle y w 0]
    refine (norm_deriv_le_of_injModI (ρ := ρ / 2) (by positivity) (by linarith) (hFd.mono hs)
      (hFi.mono hs)).trans (le_of_eq ?_)
    field_simp; norm_num
  have hs : ball (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have h1 := (convex_ball (0 : ℂ) (ρ / 2)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun w hw => hFd.differentiableAt (isOpen_ball.mem_nhds (hs hw))) hbd
    (mem_ball_self (by positivity)) hz
  refine ⟨L z, hexp z (hs hz), ?_⟩
  simp only [hF, hL0, zero_div, sub_zero, norm_div] at h1
  have h2 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
  rw [h2, div_le_iff₀ (by positivity)] at h1
  linarith

/-! ## 2. Isomorphisms between degenerating families -/

variable {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'} {Y Y' : ι → NodalSurface m}

/-- **`U_n → u` in `C⁰`**: at a finite distance to the core and along the necks. -/
structure MapsTend {Q : Type*} [TopologicalSpace Q] (Φ : Degeneration 𝒰 𝒟 Y)
    (U : ∀ n, (Y n).S → Q) (u : X.S → Q) : Prop where
  cont : Continuous u
  lim : ∀ t q, Φ.Lim t q → Tendsto (fun n => U n (t n)) 𝒰 (𝓝 (u q))
  esc : ∀ t x, Φ.Esc x t → Tendsto (fun n => U n (t n)) 𝒰 (𝓝 (u x.1))

/-- **Isomorphisms `φ_n : Y_n → Y'_n` with `U'_n ∘ φ_n = U_n`** between families which degenerate to
objects `(X, u)`, `(X', u')` stable by components. -/
structure IsoData {Q : Type*} [TopologicalSpace Q] (Φ : Degeneration 𝒰 𝒟 Y)
    (Φ' : Degeneration 𝒰 𝒟' Y') (U : ∀ n, (Y n).S → Q) (u : X.S → Q) (U' : ∀ n, (Y' n).S → Q)
    (u' : X'.S → Q) where
  φ : ∀ n, (Y n).Iso (Y' n)
  comm : ∀ᶠ n in 𝒰, ∀ t, U' n ((φ n).φ t) = U n t
  maps : MapsTend Φ U u
  maps' : MapsTend Φ' U' u'
  stable : StableWith X u
  stable' : StableWith X' u'

namespace IsoData

variable {Q : Type*} [TopologicalSpace Q] {Φ : Degeneration 𝒰 𝒟 Y}
  {Φ' : Degeneration 𝒰 𝒟' Y'} {U : ∀ n, (Y n).S → Q} {u : X.S → Q} {U' : ∀ n, (Y' n).S → Q}
  {u' : X'.S → Q}

lemma symm_φ_apply {Z Z' : NodalSurface m} (f : Z.Iso Z') (x : Z.S) :
    f.symm.φ (f.φ x) = x := f.φ.symm_apply_apply x

lemma φ_symm_apply {Z Z' : NodalSurface m} (f : Z.Iso Z') (x : Z'.S) :
    f.φ (f.symm.φ x) = x := f.φ.apply_symm_apply x

/-- The inverse isomorphisms. -/
def symm (I : IsoData Φ Φ' U u U' u') : IsoData Φ' Φ U' u' U u where
  φ n := (I.φ n).symm
  comm := I.comm.mono fun n h t => by rw [← h, φ_symm_apply]
  maps := I.maps'
  maps' := I.maps
  stable := I.stable'
  stable' := I.stable

variable (I : IsoData Φ Φ' U u U' u')

/-- The map `φ_n` in the coordinates at `q`. -/
def read (q : X.S) (n : ι) (z : ℂ) : (Y' n).S := (I.φ n).φ ((Φ.coords q n).symm z)

/-- **Near a point which is not nodal, `φ_n` converges or escapes into a neck.** -/
theorem alternative [T2Space Q] {q : X.S} (hq : q ∉ nodalPts X) : Φ'.Alternative (I.read q) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := Φ.coord_hol q hq
  have hs0 : (Φ.coord q).symm 0 = q := by rw [← h3, (Φ.coord q).left_inv h2]
  -- a small disc which contains no marked point besides `q`
  obtain ⟨s, hs, hs1, hsm⟩ : ∃ s > 0, s < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) s, ∀ i, (Φ.coord q).symm z = X.marked i → X.marked i = q := by
    have h5 : (range X.marked \ {q})ᶜ ∈ 𝓝 q :=
      ((finite_range X.marked).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have h6 : ContinuousAt (Φ.coord q).symm 0 :=
      (Φ.coord q).continuousAt_symm (h4 (mem_ball_self one_pos))
    obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 (h6.eventually (hs0.symm ▸ h5))
    refine ⟨min (r / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    intro z hz i hi
    by_contra hne
    exact hrs z (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith)) hz)
      ⟨⟨i, hi.symm⟩, by rw [hi, hs0]; exact hne⟩
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsz : ∀ z : ℂ, ‖(s : ℂ) * z‖ = s * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hsb : ∀ z ∈ closedBall (0 : ℂ) 1, (s : ℂ) * z ∈ closedBall (0 : ℂ) s := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [hsz]; exact mul_le_of_le_one_right hs.le hz
  have hsb1 : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs1
  have hmul : ∀ {ζ : ι → ℂ} {z : ℂ}, Tendsto ζ 𝒰 (𝓝 z) →
      Tendsto (fun n => (s : ℂ) * ζ n) 𝒰 (𝓝 (s * z)) := fun h => h.const_mul _
  have hnod : ∀ᶠ n in 𝒰, ∀ z ∈ closedBall (0 : ℂ) s, (Φ.coords q n).symm z ∉ nodalPts (Y n) := by
    refine eventually_forall_of_seq fun ζ hζ => ?_
    obtain ⟨z, hz, hz'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall _ _) hζ
    exact Ultrafilter.eventually_not.2 fun h => Φ.not_lim_of_nodal h _
      (Φ.lim_coords q hq z (hsb1 hz) ζ hz')
  obtain ⟨r, hr, halt⟩ := Φ'.alternative_of_stable (fun n z => I.read q n (s * z)) (by
      filter_upwards [Φ.coords_hol q hq, hnod] with n k1 k2 z hz
      have hz' := hsb z (ball_subset_closedBall hz)
      refine ⟨HolInto.comp_iso (HolInto.of_chart k1.1 (analyticAt_const.mul analyticAt_id)
        (k1.2 (hsb1 hz'))) (I.φ n), ?_⟩
      rw [read, mem_nodalPts_iso]; exact k2 _ hz') (by
      filter_upwards [Φ.coords_hol q hq] with n k1 a ha b hb hab
      have h5 := (I.φ n).φ.injective hab
      have h6 := (Φ.coords q n).symm.injOn (k1.2 (hsb1 (hsb a (ball_subset_closedBall ha))))
        (k1.2 (hsb1 (hsb b (ball_subset_closedBall hb)))) h5
      exact mul_left_cancel₀ hsc h6) (by
      have key : ∀ i, (∀ᶠ n in 𝒰, (Y' n).marked i ∈ (fun z => I.read q n (s * z)) '' ball 0 1) →
          X.marked i = q := by
        intro i hi
        have hi' : ∀ᶠ n in 𝒰, ∃ z ∈ ball (0 : ℂ) 1, (Φ.coords q n).symm (s * z) =
            (Y n).marked i := by
          filter_upwards [hi] with n ⟨z, hz, hzi⟩
          refine ⟨z, hz, (I.φ n).φ.injective ?_⟩
          exact hzi.trans ((I.φ n).marked i).symm
        obtain ⟨ζ, hζ⟩ := hi'.choice
        obtain ⟨z, hz, hz'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall (0 : ℂ) 1)
          (hζ.mono fun n h => ball_subset_closedBall h.1)
        have h5 := Φ.lim_congr (Φ.lim_coords q hq _ (hsb1 (hsb z hz)) _ (hmul hz'))
          (hζ.mono fun n h => h.2)
        exact hsm _ (hsb z hz) i (Φ.lim_unique h5 (Φ.lim_marked i))
      intro i i' hi hi'
      exact X.marked.injective ((key i hi).trans (key i' hi').symm))
    I.maps'.cont I.maps'.lim (v := fun z => u ((Φ.coord q).symm (s * z))) (by
      intro z hz ζ hζ
      refine (I.maps.lim _ _ (Φ.lim_coords q hq _ (hsb1 (hsb z (ball_subset_closedBall hz))) _
        (hmul hζ))).congr' ?_
      filter_upwards [I.comm] with n k1
      exact (k1 _).symm) I.stable'
  -- back to the coordinate at `q`
  have hsub : ∀ z ∈ ball (0 : ℂ) (s * r), z / s ∈ ball (0 : ℂ) r := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_lt_iff₀ hs]; linarith
  have hdiv : ∀ z : ℂ, (s : ℂ) * (z / s) = z := fun z => mul_div_cancel₀ z hsc
  refine ⟨s * r, by positivity, ?_⟩
  rcases halt with ⟨h, hh⟩ | ⟨x, hx⟩
  · refine Or.inl ⟨fun z => h (z / s), fun z hz => ⟨?_, fun ζ hζ => ?_⟩⟩
    · exact (hh _ (hsub z hz)).1.comp_analytic (τ := fun z => z / s) analyticAt_id.div_const
    · have h5 := (hh _ (hsub z hz)).2 (fun n => ζ n / s) (hζ.div_const _)
      simpa only [hdiv] using h5
  · refine Or.inr ⟨x, fun z hz ζ hζ => ?_⟩
    have h5 := hx _ (hsub z hz) (fun n => ζ n / s) (hζ.div_const _)
    simpa only [hdiv] using h5

/-- **`φ_n` does not escape into a neck** near a point which is not nodal: otherwise the maps
`φ_n⁻¹` on the necks have as limit a holomorphic embedding of the cylinder into a component of `X`. -/
theorem not_escape [T2Space Q] {q : X.S} (hq : q ∉ nodalPts X) {x : nodalPts X'} {r : ℝ}
    (hr : 0 < r) (h : Φ'.EscTo (I.read q) x (ball 0 r)) : False := by
  have h0r := mem_ball_self (x := (0 : ℂ)) hr
  have hesc := h 0 h0r _ tendsto_const_nhds
  set a : ι → ℂ := fun n => Φ'.W x n (I.read q n 0) with ha
  have ha0 : ∀ᶠ n in 𝒰, a n ≠ 0 := by
    have h1 : ∀ᶠ n in 𝒰, (Φ.coords q n).symm 0 ∉ nodalPts (Y n) :=
      Ultrafilter.eventually_not.2 fun h => Φ.not_lim_of_nodal h _ (Φ.lim_coord_self hq)
    filter_upwards [hesc.1, Φ'.W_ne_zero x, h1] with n k1 k2 k3
    exact k2 _ k1 fun h => k3 ((mem_nodalPts_iso (I.φ n)).1 h)
  -- the points `a_n e^ζ` of the neck
  have hexp0 : ∀ {ζ : ι → ℂ} {z : ℂ}, Tendsto ζ 𝒰 (𝓝 z) →
      Tendsto (fun n => a n * Complex.exp (ζ n)) 𝒰 (𝓝 0) := fun {ζ z} hζ => by
    have := hesc.2.1.mul ((Complex.continuous_exp.tendsto z).comp hζ)
    rwa [zero_mul] at this
  have hexp1 : ∀ {ζ : ι → ℂ} {z : ℂ}, Tendsto ζ 𝒰 (𝓝 z) →
      Tendsto (fun n => Φ'.c x n / (a n * Complex.exp (ζ n))) 𝒰 (𝓝 0) := fun {ζ z} hζ => by
    have := hesc.2.2.mul (((Complex.continuous_exp.comp continuous_neg).tendsto z).comp hζ)
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    simp only [comp_apply, Complex.exp_neg]
    rw [← div_div, div_eq_mul_inv (Φ'.c x n / a n)]
  have htar : ∀ K : ℝ, ∀ᶠ n in 𝒰, ∀ ζ ∈ closedBall (0 : ℂ) K,
      a n * Complex.exp ζ ∈ (Φ'.W x n).target := by
    intro K
    refine eventually_forall_of_seq fun ζ hζ => ?_
    obtain ⟨z, -, hz⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall _ _) hζ
    have h1 := (hexp0 hz).norm
    have h2 := (hexp1 hz).norm
    rw [norm_zero] at h1 h2
    filter_upwards [h1.eventually (gt_mem_nhds one_pos), h2.eventually (gt_mem_nhds one_pos),
      Φ'.W_target x, ha0] with n k1 k2 k3 k4
    have h3 : 0 < ‖a n * Complex.exp (ζ n)‖ :=
      norm_pos_iff.2 (mul_ne_zero k4 (Complex.exp_ne_zero _))
    rw [norm_div, div_lt_one h3] at k2
    exact (k3 _).2 ⟨k1, Or.inr k2⟩
  have hin : ∀ {ζ : ι → ℂ} {z : ℂ}, Tendsto ζ 𝒰 (𝓝 z) →
      ∀ᶠ n in 𝒰, ζ n ∈ closedBall (0 : ℂ) (‖z‖ + 1) := fun {ζ z} hζ => by
    filter_upwards [hζ.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with n hn
    exact mem_closedBall_zero_iff.2 hn.le
  set k : ∀ n, ℂ → (Y' n).S := fun n ζ => (Φ'.W x n).symm (a n * Complex.exp ζ) with hk
  have hkesc : ∀ {ζ : ι → ℂ} {z : ℂ}, Tendsto ζ 𝒰 (𝓝 z) → Φ'.Esc x fun n => k n (ζ n) :=
    fun {ζ z} hζ => by
      have h1 : ∀ᶠ n in 𝒰, k n (ζ n) ∈ (Φ'.W x n).source ∧
          Φ'.W x n (k n (ζ n)) = a n * Complex.exp (ζ n) := by
        filter_upwards [htar _, hin hζ] with n k1 k2
        exact ⟨(Φ'.W x n).map_target (k1 _ k2), (Φ'.W x n).right_inv (k1 _ k2)⟩
      refine ⟨h1.mono fun _ h => h.1, (hexp0 hζ).congr' (h1.mono fun _ h => h.2.symm),
        (hexp1 hζ).congr' (h1.mono fun n h => ?_)⟩
      simp only [h.2]
  -- points of the neck with coordinate different from zero are not nodal
  have hnn : ∀ᶠ n in 𝒰, ∀ t ∈ (Φ'.W x n).source, Φ'.W x n t ≠ 0 → t ∉ nodalPts (Y' n) := by
    have hd := eventually_all.2 fun y => Φ'.W_disjoint x y
    have ht := eventually_all.2 fun y => Φ'.W_target y
    filter_upwards [Φ'.W_nodes, hd, ht] with n k1 k2 k3 t ht hne ⟨p, hp, htp⟩
    obtain ⟨y, hy, htw⟩ : ∃ y, Φ'.c y n = 0 ∧ t = (Φ'.W y n).symm 0 := by
      obtain ⟨y, hy, rfl⟩ := (k1 p).1 hp
      rcases Sym2.mem_iff.1 htp with h3 | h3
      · exact ⟨y, hy, h3⟩
      · exact ⟨partner y, by rw [Φ'.c_partner, hy], h3⟩
    have h0t : (0 : ℂ) ∈ (Φ'.W y n).target := (k3 y 0).2 ⟨by simp, Or.inl hy⟩
    rcases k2 y t ht (htw ▸ (Φ'.W y n).map_target h0t) with rfl | ⟨rfl, h3⟩
    · exact hne (by rw [htw, (Φ'.W y n).right_inv h0t])
    · exact h3 (by rwa [Φ'.c_partner] at hy)
  -- the maps `φ_n⁻¹` in the coordinate `ζ`
  set G : ∀ n, ℂ → (Y n).S := fun n ζ => (I.φ n).symm.φ (k n ζ) with hG
  have hφG : ∀ n ζ, (I.φ n).φ (G n ζ) = k n ζ := fun n ζ => φ_symm_apply _ _
  have hG0 : ∀ᶠ n in 𝒰, G n 0 = (Φ.coords q n).symm 0 := by
    filter_upwards [hesc.1] with n k1
    refine (I.φ n).φ.injective ((hφG n 0).trans ?_)
    simp only [hk, Complex.exp_zero, mul_one, ha]
    exact (Φ'.W x n).left_inv k1
  have hGhol : ∀ K : ℝ, ∀ᶠ n in 𝒰, ∀ ζ ∈ closedBall (0 : ℂ) K,
      HolInto (Y n) (G n) ζ ∧ G n ζ ∉ nodalPts (Y n) := by
    intro K
    filter_upwards [htar K, Φ'.W_hol x, hnn, ha0] with n k1 k2 k3 k4 ζ hζ
    refine ⟨HolInto.comp_iso (HolInto.of_chart k2 (w := fun ζ => a n * Complex.exp ζ)
      (analyticAt_const.mul analyticAt_cexp) (k1 ζ hζ)) _, fun h1 => ?_⟩
    refine k3 (k n ζ) ((Φ'.W x n).map_target (k1 ζ hζ)) ?_ ((mem_nodalPts_iso _).1 h1)
    simp only [hk]
    rw [(Φ'.W x n).right_inv (k1 ζ hζ)]
    exact mul_ne_zero k4 (Complex.exp_ne_zero _)
  have hGinj : ∀ K : ℝ, ∀ᶠ n in 𝒰, ∀ ζ ∈ closedBall (0 : ℂ) K, ∀ ζ' ∈ closedBall (0 : ℂ) K,
      G n ζ = G n ζ' → Complex.exp ζ = Complex.exp ζ' := by
    intro K
    filter_upwards [htar K, ha0] with n k1 k4 ζ hζ ζ' hζ' he
    have h1 := (Φ'.W x n).symm.injOn (k1 ζ hζ) (k1 ζ' hζ') ((I.φ n).symm.φ.injective he)
    exact mul_left_cancel₀ k4 h1
  have hnomark : ∀ i, ∀ {ζ : ι → ℂ} {z : ℂ}, Tendsto ζ 𝒰 (𝓝 z) →
      ¬ ∀ᶠ n in 𝒰, G n (ζ n) = (Y n).marked i := by
    intro i ζ z hζ hi
    refine Φ'.not_esc (Φ'.lim_marked i) x (Φ'.esc_congr (hkesc hζ) ?_)
    filter_upwards [hi] with n hn
    rw [← hφG, hn, (I.φ n).marked]
  -- the alternative
  have halt : ∀ b ∈ (univ : Set ℂ), Φ.Alternative G b := by
    intro b _
    have hb : ∀ z ∈ ball (0 : ℂ) 1, b + z ∈ closedBall (0 : ℂ) (‖b‖ + 1) := fun z hz => by
      rw [mem_ball_zero_iff] at hz
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le b z]
    obtain ⟨r, hr, h1⟩ := Φ.alternative_of_stable (fun n z => G n (b + z)) (by
        filter_upwards [hGhol (‖b‖ + 1)] with n k1 z hz
        exact ⟨(k1 _ (hb z hz)).1.comp_analytic (τ := fun z => b + z)
          (analyticAt_const.add analyticAt_id), (k1 _ (hb z hz)).2⟩) (by
        filter_upwards [hGinj (‖b‖ + 1)] with n k1 z hz z' hz' he
        have h2 := k1 _ (hb z hz) _ (hb z' hz') he
        obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
        rw [mem_ball_zero_iff] at hz hz'
        have h3 : z - z' = j * (2 * Real.pi * Complex.I) := by linear_combination hj
        have h4 : ‖z - z'‖ < 2 := (norm_sub_le _ _).trans_lt (by linarith)
        have h5 : ‖(j : ℂ) * (2 * Real.pi * Complex.I)‖ = |(j : ℝ)| * (2 * Real.pi) := by
          simp [abs_of_pos Real.pi_pos]
        rw [h3, h5] at h4
        have h6 : j = 0 := by
          by_contra hj0
          have : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
          nlinarith [Real.pi_gt_three]
        rw [h6, Int.cast_zero, zero_mul] at h3
        exact sub_eq_zero.1 h3) (by
        intro i _ hi
        exfalso
        obtain ⟨ζ, hζ⟩ := hi.choice
        obtain ⟨z, -, hz'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall (0 : ℂ) 1)
          (hζ.mono fun n h => ball_subset_closedBall h.1)
        exact hnomark i (tendsto_const_nhds.add hz') (hζ.mono fun n h => h.2))
      I.maps.cont I.maps.lim (v := fun _ => u' x.1) (by
        intro z hz ζ hζ
        refine (I.maps'.esc _ x (hkesc (tendsto_const_nhds.add hζ : Tendsto (fun n => b + ζ n) 𝒰
          (𝓝 (b + z))))).congr' ?_
        filter_upwards [I.comm] with n k1
        rw [← hφG]; exact k1 _) I.stable
    have hsub : ∀ z ∈ ball b r, z - b ∈ ball (0 : ℂ) r := fun z hz => by
      rw [mem_ball_zero_iff]; exact mem_ball_iff_norm.1 hz
    refine ⟨r, hr, ?_⟩
    rcases h1 with ⟨h1, hh⟩ | ⟨y, hy⟩
    · refine Or.inl ⟨fun z => h1 (z - b), fun z hz => ⟨?_, fun ζ hζ => ?_⟩⟩
      · exact (hh _ (hsub z hz)).1.comp_analytic (τ := fun z => z - b)
          (analyticAt_id.sub analyticAt_const)
      · have h5 := (hh _ (hsub z hz)).2 (fun n => ζ n - b) (hζ.sub_const b)
        simpa only [add_sub_cancel] using h5
    · refine Or.inr ⟨y, fun z hz ζ hζ => ?_⟩
      have h5 := hy _ (hsub z hz) (fun n => ζ n - b) (hζ.sub_const b)
      simpa only [add_sub_cancel] using h5
  have hlim0 : Φ.Lim (fun n => G n 0) q :=
    Φ.lim_congr (Φ.lim_coord_self hq) (hG0.mono fun _ h => h.symm)
  rcases Φ.limit_or_escape isOpen_univ isPreconnected_univ univ_nonempty halt with
    ⟨H, hH⟩ | ⟨y, hy⟩
  swap
  · exact Φ.not_esc hlim0 y (hy 0 trivial _ tendsto_const_nhds)
  have hHq : H 0 = q := Φ.lim_unique ((hH 0 trivial).2 _ tendsto_const_nhds) hlim0
  -- the limit is not constant
  have hH1 : H 1 ≠ q := by
    intro h1
    have hL := (hH 1 trivial).2 _ tendsto_const_nhds
    rw [h1] at hL
    obtain ⟨-, m2, m3, -⟩ := Φ.coord_hol q hq
    have hs0 : (Φ.coord q).symm 0 = q := by rw [← m3, (Φ.coord q).left_inv m2]
    obtain ⟨h2, h3⟩ := Φ.coords_lim q hq 0 (mem_ball_self one_pos) _ (hs0.symm ▸ hL)
    set ζ : ι → ℂ := fun n => Φ.coords q n (G n 1) with hζ
    -- the functions `W ∘ φ_n` in the coordinate at `q`
    set ρ := min (r / 2) (1 / 2) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρr : closedBall (0 : ℂ) ρ ⊆ ball 0 r :=
      closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
    have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
    have hρ2 : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hsrc : ∀ᶠ n in 𝒰, ∀ z ∈ closedBall (0 : ℂ) ρ, I.read q n z ∈ (Φ'.W x n).source ∧
        (Φ.coords q n).symm z ∉ nodalPts (Y n) := by
      refine eventually_forall_of_seq fun ξ hξ => ?_
      obtain ⟨z, hz, hz'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall _ _) hξ
      refine (h z (hρr hz) ξ hz').1.and (Ultrafilter.eventually_not.2 fun h4 =>
        Φ.not_lim_of_nodal h4 _ (Φ.lim_coords q hq z ?_ ξ hz'))
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff]; linarith
    set C := 2 * Real.pi * (256 / ρ) with hC
    have key : ∀ᶠ n in 𝒰, ∃ w : ℂ, Complex.exp 1 = Complex.exp w ∧ ‖w‖ ≤ C * ‖ζ n‖ := by
      filter_upwards [hsrc, Φ.coords_hol q hq, Φ'.W_hol x, Φ'.W_ne_zero x, h2, h3.eventually
        (ball_mem_nhds (0 : ℂ) (half_pos hρ0)), ha0, htar 1] with n k1 k2 k3 k4 k5 k6 k7 k8
      obtain ⟨w, hw, hwb⟩ := exists_exp_of_injOn (f := fun z => Φ'.W x n (I.read q n z)) hρ0
        (by linarith) (fun z hz => by
          have hz' := ball_subset_closedBall hz
          exact (((HolInto.of_chart k2.1 analyticAt_id (k2.2 (hρ2 hz))).comp_iso (I.φ n)).read k3
            (k1 z hz').1).differentiableAt.differentiableWithinAt)
        (fun z hz => k4 _ (k1 z (ball_subset_closedBall hz)).1 fun h4 =>
          (k1 z (ball_subset_closedBall hz)).2 ((mem_nodalPts_iso (I.φ n)).1 h4))
        (fun z hz z' hz' he => (Φ.coords q n).symm.injOn (k2.2 (hρ2 hz)) (k2.2 (hρ2 hz'))
          ((I.φ n).φ.injective ((Φ'.W x n).injOn (k1 z (ball_subset_closedBall hz)).1
            (k1 z' (ball_subset_closedBall hz')).1 he))) k6
      refine ⟨w, mul_left_cancel₀ k7 ?_, hwb⟩
      have h5 : I.read q n (ζ n) = k n 1 := by
        rw [read, hζ, (Φ.coords q n).left_inv k5]; exact hφG n 1
      simp only [h5] at hw
      rw [← hw]
      simp only [hk]
      rw [(Φ'.W x n).right_inv (k8 1 (by simp))]
    obtain ⟨w, hw⟩ := key.choice
    have hw0 : Tendsto w 𝒰 (𝓝 0) := by
      refine squeeze_zero_norm' (hw.mono fun n h => h.2) ?_
      have := (h3.norm).const_mul C
      rwa [norm_zero, mul_zero] at this
    have h6 : Tendsto (fun n => Complex.exp (w n)) 𝒰 (𝓝 (Complex.exp 0)) :=
      (Complex.continuous_exp.tendsto 0).comp hw0
    have h7 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hw.mono fun n h => h.1)) h6
    have h8 : Real.exp 1 = 1 := by
      have := congrArg norm h7
      rwa [Complex.norm_exp, Complex.norm_exp, Complex.one_re, Complex.zero_re, Real.exp_zero]
        at this
    linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  -- the limit is a function of `e^ζ`, injective
  have hper : ∀ b b', Complex.exp b = Complex.exp b' → H b = H b' := by
    intro b b' he
    refine Φ.lim_unique ((hH b trivial).2 _ tendsto_const_nhds) (Φ.lim_congr
      ((hH b' trivial).2 _ tendsto_const_nhds) (Eventually.of_forall fun n => ?_))
    simp only [hG, hk, he]
  have hnlc : ∀ b, ¬ Degeneration.LocalConst H b := fun b h1 => hH1 (by
    have hh := fun z hz => (hH z hz).1
    rw [← hHq]
    exact (Degeneration.eq_of_localConst isPreconnected_univ hh (mem_univ b) (mem_univ 1) h1).trans
      (Degeneration.eq_of_localConst isPreconnected_univ hh (mem_univ b) (mem_univ 0) h1).symm)
  have hseq : ∀ b, ∀ t, Φ.Lim t (H b) → ∃ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 b) ∧
      ∀ᶠ n in 𝒰, G n (ζ n) = t n := fun b t ht => by
    refine Φ.exists_seq_eq one_pos ?_ (hH.mono (subset_univ (ball b 1))) (hnlc b) ht
    filter_upwards [hGhol (‖b‖ + 1)] with n h1 z hz
    refine (h1 z ?_).1
    have := norm_le_norm_add_norm_sub' z b
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall_zero_iff]; linarith
  have hHinj : ∀ b b', H b = H b' → Complex.exp b = Complex.exp b' := by
    intro b b' he
    obtain ⟨ζ, hζ, h1⟩ := hseq b (fun n => G n b') (he ▸ (hH b' trivial).2 _ tendsto_const_nhds)
    refine tendsto_nhds_unique ((Complex.continuous_exp.tendsto b).comp hζ)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1, hin hζ, hGinj (max (‖b‖ + 1) ‖b'‖)] with n k1 k2 k3
    exact (k3 _ (closedBall_subset_closedBall (le_max_left _ _) k2) _
      (mem_closedBall_zero_iff.2 (le_max_right _ _)) k1).symm
  have hval : ∀ b, u (H b) = u' x.1 := fun b => by
    refine tendsto_nhds_unique (I.maps.lim _ _ ((hH b trivial).2 _ tendsto_const_nhds))
      ((I.maps'.esc _ x (hkesc (tendsto_const_nhds (x := b)))).congr' ?_)
    filter_upwards [I.comm] with n k1
    rw [← hφG]; exact k1 _
  refine I.stable.false_of_plane I.maps.cont (h := fun z => H (Complex.log z)) (fun z hz => ?_)
    (fun z hz z' hz' he => ?_) (fun z hz => ?_) fun z _ => by rw [hval, hval]
  · have h1 : HolInto X (fun w => H (Complex.log z + Complex.log (w / z))) z := by
      refine HolInto.comp_analytic (τ := fun w => Complex.log z + Complex.log (w / z))
        (hH _ trivial).1 (analyticAt_const.add ?_)
      refine AnalyticAt.clog analyticAt_id.div_const ?_
      rw [div_self hz]; exact Complex.one_mem_slitPlane
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    refine hper _ _ ?_
    rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_log (div_ne_zero hw hz),
      Complex.exp_log hw, mul_div_cancel₀ _ hz]
  · have h1 := hHinj _ _ he
    rwa [Complex.exp_log hz, Complex.exp_log hz'] at h1
  · rintro (⟨i, hi⟩ | h1)
    · obtain ⟨ζ, hζ, h2⟩ := hseq (Complex.log z) _ (hi ▸ Φ.lim_marked i)
      exact hnomark i hζ h2
    · exact Φ.lim_notMem ((hH _ trivial).2 _ tendsto_const_nhds) h1

/-- **`φ_n` converges near every point which is not nodal**, in the coordinate at the point. -/
theorem exists_convTo [T2Space Q] {q : X.S} (hq : q ∉ nodalPts X) :
    ∃ r > 0, r ≤ 1 ∧ ∃ h, Φ'.ConvTo (I.read q) h (ball 0 r) := by
  obtain ⟨r, hr, ⟨h, hh⟩ | ⟨x, hx⟩⟩ := I.alternative hq
  · exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _, h,
      hh.mono (ball_subset_ball (min_le_left _ _))⟩
  · exact (I.not_escape hq hr hx).elim

/-- **The limit of `φ_n`** at a point which is not nodal. -/
theorem exists_lim [T2Space Q] {q : X.S} (hq : q ∉ nodalPts X) :
    ∃ q', ∀ t, Φ.Lim t q → Φ'.Lim (fun n => (I.φ n).φ (t n)) q' := by
  obtain ⟨r, hr, -, h, hh⟩ := I.exists_convTo hq
  obtain ⟨-, m2, m3, -⟩ := Φ.coord_hol q hq
  have hs0 : (Φ.coord q).symm 0 = q := by rw [← m3, (Φ.coord q).left_inv m2]
  refine ⟨h 0, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := Φ.coords_lim q hq 0 (mem_ball_self one_pos) t (hs0.symm ▸ ht)
  refine Φ'.lim_congr ((hh 0 (mem_ball_self hr)).2 _ h2) ?_
  filter_upwards [h1] with n k1
  rw [read, (Φ.coords q n).left_inv k1]

end IsoData

end GWMemoir.General

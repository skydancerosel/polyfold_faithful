import SFT.Building.LevelFunctions
import GWMemoir.General.LimitIsomorphism

/-!
# Isomorphisms between degenerating families which escape into a neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.2; used for Fish–Hofer, *Lectures on Polyfolds and
Symplectic Field Theory* (arXiv 1808.07147), Lecture 10.1.

`Y_n`, `Y'_n` are families of noded surfaces with marked points which degenerate to `X`, `X'`, and `φ_n : Y_n → Y'_n` are isomorphisms.
In the memoir the maps into the target converge in `C⁰` on the whole surface; then `φ_n` does not escape into a neck, `IsoData.not_escape`. For
buildings this does not hold on the trivial cylinders. The two steps of the proof are given here with weaker assumptions.

* **`alternative_near`**: near a point `q` which is not nodal `φ_n` converges or escapes into a neck of `X'`, if the maps `U'_n ∘ φ_n` converge near `q`.
* **`exists_plane_of_escape`**: if `φ_n` escapes near `q` into a coordinate disc `W_n` of `Y'_n`, the maps `φ_n⁻¹` on this disc, in the coordinate
  `ζ`, `W_n = a_n e^ζ`, converge to a holomorphic map `H : ℂ → X`, `H(0) = q`, with `H(b) = H(b')` if and only if `e^b = e^{b'}`, which avoids the
  marked and nodal points.
* `isUnstable_of_plane`: then the component of `q` is not stable, and a continuous function which is constant along `H` is constant on it.
-/

set_option autoImplicit false

open Set Filter Topology Metric Function
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure IsoData

noncomputable section

namespace SFT

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X X' : NodalSurface m} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'}
  {Y Y' : ι → NodalSurface m} {Φ : Degeneration 𝒰 𝒟 Y} {Φ' : Degeneration 𝒰 𝒟' Y'} {Q : Type*} [TopologicalSpace Q]
  (φ : ∀ n, (Y n).Iso (Y' n))

variable (Φ) in
/-- The map `φ_n` in the coordinates at `q`. -/
def isoRead (q : X.S) (n : ι) (z : ℂ) : (Y' n).S := (φ n).φ ((Φ.coords q n).symm z)

/-- **Near a point which is not nodal, `φ_n` converges or escapes into a neck**, if `U'_n ∘ φ_n` converges near this point. -/
theorem alternative_near [T2Space Q] {U' : ∀ n, (Y' n).S → Q} {u' : X'.S → Q} (hu' : Continuous u')
    (hU' : ∀ t q, Φ'.Lim t q → Tendsto (fun n => U' n (t n)) 𝒰 (𝓝 (u' q))) (hst : StableWith X' u') {q : X.S} (hq : q ∉ General.nodalPts X)
    {V : Set X.S} (hV : V ∈ 𝓝 q) {v : X.S → Q}
    (hv : ∀ p ∈ V, ∀ t, Φ.Lim t p → Tendsto (fun n => U' n ((φ n).φ (t n))) 𝒰 (𝓝 (v p))) : Φ'.Alternative (isoRead Φ φ q) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := Φ.coord_hol q hq
  have hs0 : (Φ.coord q).symm 0 = q := by rw [← h3, (Φ.coord q).left_inv h2]
  -- a small disc which contains no marked point besides `q`
  obtain ⟨s, hs, hs1, hsm⟩ : ∃ s > 0, s < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) s, (∀ i, (Φ.coord q).symm z = X.marked i → X.marked i = q) ∧ (Φ.coord q).symm z ∈ V := by
    have h5 : (range X.marked \ {q})ᶜ ∈ 𝓝 q :=
      ((finite_range X.marked).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have h6 : ContinuousAt (Φ.coord q).symm 0 :=
      (Φ.coord q).continuousAt_symm (h4 (mem_ball_self one_pos))
    obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 (h6.eventually (hs0.symm ▸ Filter.inter_mem h5 hV))
    refine ⟨min (r / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    intro z hz
    have h7 := hrs z (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith)) hz)
    refine ⟨fun i hi => ?_, h7.2⟩
    by_contra hne
    exact h7.1 ⟨⟨i, hi.symm⟩, by rw [hi, hs0]; exact hne⟩
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsz : ∀ z : ℂ, ‖(s : ℂ) * z‖ = s * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hsb : ∀ z ∈ closedBall (0 : ℂ) 1, (s : ℂ) * z ∈ closedBall (0 : ℂ) s := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [hsz]; exact mul_le_of_le_one_right hs.le hz
  have hsb1 : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs1
  have hmul : ∀ {ζ : ι → ℂ} {z : ℂ}, Tendsto ζ 𝒰 (𝓝 z) →
      Tendsto (fun n => (s : ℂ) * ζ n) 𝒰 (𝓝 (s * z)) := fun h => h.const_mul _
  have hnod : ∀ᶠ n in 𝒰, ∀ z ∈ closedBall (0 : ℂ) s, (Φ.coords q n).symm z ∉ General.nodalPts (Y n) := by
    refine eventually_forall_of_seq fun ζ hζ => ?_
    obtain ⟨z, hz, hz'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall _ _) hζ
    exact Ultrafilter.eventually_not.2 fun h => Φ.not_lim_of_nodal h _
      (Φ.lim_coords q hq z (hsb1 hz) ζ hz')
  obtain ⟨r, hr, halt⟩ := Φ'.alternative_of_stable (fun n z => isoRead Φ φ q n (s * z)) (by
      filter_upwards [Φ.coords_hol q hq, hnod] with n k1 k2 z hz
      have hz' := hsb z (ball_subset_closedBall hz)
      refine ⟨HolInto.comp_iso (HolInto.of_chart k1.1 (analyticAt_const.mul analyticAt_id)
        (k1.2 (hsb1 hz'))) (φ n), ?_⟩
      rw [isoRead, mem_nodalPts_iso]; exact k2 _ hz') (by
      filter_upwards [Φ.coords_hol q hq] with n k1 a ha b hb hab
      have h5 := (φ n).φ.injective hab
      have h6 := (Φ.coords q n).symm.injOn (k1.2 (hsb1 (hsb a (ball_subset_closedBall ha))))
        (k1.2 (hsb1 (hsb b (ball_subset_closedBall hb)))) h5
      exact mul_left_cancel₀ hsc h6) (by
      have key : ∀ i, (∀ᶠ n in 𝒰, (Y' n).marked i ∈ (fun z => isoRead Φ φ q n (s * z)) '' ball 0 1) →
          X.marked i = q := by
        intro i hi
        have hi' : ∀ᶠ n in 𝒰, ∃ z ∈ ball (0 : ℂ) 1, (Φ.coords q n).symm (s * z) =
            (Y n).marked i := by
          filter_upwards [hi] with n ⟨z, hz, hzi⟩
          refine ⟨z, hz, (φ n).φ.injective ?_⟩
          exact hzi.trans ((φ n).marked i).symm
        obtain ⟨ζ, hζ⟩ := hi'.choice
        obtain ⟨z, hz, hz'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall (0 : ℂ) 1)
          (hζ.mono fun n h => ball_subset_closedBall h.1)
        have h5 := Φ.lim_congr (Φ.lim_coords q hq _ (hsb1 (hsb z hz)) _ (hmul hz'))
          (hζ.mono fun n h => h.2)
        exact (hsm _ (hsb z hz)).1 i (Φ.lim_unique h5 (Φ.lim_marked i))
      intro i i' hi hi'
      exact X.marked.injective ((key i hi).trans (key i' hi').symm))
    hu' hU' (v := fun z => v ((Φ.coord q).symm (s * z))) (by
      intro z hz ζ hζ
      have hz' := hsb z (ball_subset_closedBall hz)
      exact hv _ (hsm _ hz').2 _ (Φ.lim_coords q hq _ (hsb1 hz') _ (hmul hζ))) hst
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

/-- **The limit of the maps `φ_n⁻¹` on a neck or at a puncture**: `W_n` are holomorphic coordinates on `Y'_n`, such that `φ_n`, near `q`, has values in the domain of
`W_n`, with `a_n = W_n(φ_n(q)) → 0`; the points with coordinates `a_n e^ζ`, `ζ` in a bounded set, exist and are neither marked nor nodal. The maps `U_n ∘ φ_n⁻¹` converge in the
coordinate `ζ`. -/
theorem exists_plane_of_escape [T2Space Q] {U : ∀ n, (Y n).S → Q} {u : X.S → Q} (hu : Continuous u)
    (hU : ∀ t q, Φ.Lim t q → Tendsto (fun n => U n (t n)) 𝒰 (𝓝 (u q))) (hst : StableWith X u) {q : X.S} (hq : q ∉ General.nodalPts X)
    {W : ∀ n, OpenPartialHomeomorph (Y' n).S ℂ} (hW : ∀ᶠ n in 𝒰, P1soHolChart (Y' n) (W n)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hsrc : ∀ᶠ n in 𝒰, ∀ z ∈ closedBall (0 : ℂ) ρ, isoRead Φ φ q n z ∈ (W n).source ∧ W n (isoRead Φ φ q n z) ≠ 0) {a : ι → ℂ}
    (ha : ∀ n, a n = W n (isoRead Φ φ q n 0))
    (htar : ∀ K : ℝ, ∀ᶠ n in 𝒰, ∀ ζ ∈ closedBall (0 : ℂ) K, a n * Complex.exp ζ ∈ (W n).target ∧ (W n).symm (a n * Complex.exp ζ) ∉ (Y' n).special)
    {v : ℂ → Q} (hv : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) →
      Tendsto (fun n => U n ((φ n).symm.φ ((W n).symm (a n * Complex.exp (ζ n))))) 𝒰 (𝓝 (v z))) :
    ∃ H : ℂ → X.S, H 0 = q ∧ (∀ z, HolInto X H z) ∧
      (∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → Φ.Lim (fun n => (φ n).symm.φ ((W n).symm (a n * Complex.exp (ζ n)))) (H z)) ∧
      (∀ b b', H b = H b' ↔ Complex.exp b = Complex.exp b') ∧ ∀ b, H b ∉ X.special := by
  have h0ρ : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ0.le
  have ha0 : ∀ᶠ n in 𝒰, a n ≠ 0 := hsrc.mono fun n h => ha n ▸ (h 0 h0ρ).2
  have hin : ∀ {ζ : ι → ℂ} {z : ℂ}, Tendsto ζ 𝒰 (𝓝 z) →
      ∀ᶠ n in 𝒰, ζ n ∈ closedBall (0 : ℂ) (‖z‖ + 1) := fun {ζ z} hζ => by
    filter_upwards [hζ.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with n hn
    exact mem_closedBall_zero_iff.2 hn.le
  set k : ∀ n, ℂ → (Y' n).S := fun n ζ => (W n).symm (a n * Complex.exp ζ) with hk
  -- the maps `φ_n⁻¹` in the coordinate `ζ`
  set G : ∀ n, ℂ → (Y n).S := fun n ζ => (φ n).symm.φ (k n ζ) with hG
  have hφG : ∀ n ζ, (φ n).φ (G n ζ) = k n ζ := fun n ζ => φ_symm_apply _ _
  have hG0 : ∀ᶠ n in 𝒰, G n 0 = (Φ.coords q n).symm 0 := by
    filter_upwards [hsrc] with n k1
    refine (φ n).φ.injective ((hφG n 0).trans ?_)
    simp only [hk, Complex.exp_zero, mul_one, ha]
    exact (W n).left_inv (k1 0 h0ρ).1
  have hGhol : ∀ K : ℝ, ∀ᶠ n in 𝒰, ∀ ζ ∈ closedBall (0 : ℂ) K,
      HolInto (Y n) (G n) ζ ∧ G n ζ ∉ General.nodalPts (Y n) := by
    intro K
    filter_upwards [htar K, hW] with n k1 k2 ζ hζ
    refine ⟨HolInto.comp_iso (HolInto.of_chart k2 (w := fun ζ => a n * Complex.exp ζ)
      (analyticAt_const.mul analyticAt_cexp) (k1 ζ hζ).1) _, fun h1 => ?_⟩
    exact (k1 ζ hζ).2 (Or.inr ((mem_nodalPts_iso _).1 h1))
  have hGinj : ∀ K : ℝ, ∀ᶠ n in 𝒰, ∀ ζ ∈ closedBall (0 : ℂ) K, ∀ ζ' ∈ closedBall (0 : ℂ) K,
      G n ζ = G n ζ' → Complex.exp ζ = Complex.exp ζ' := by
    intro K
    filter_upwards [htar K, ha0] with n k1 k4 ζ hζ ζ' hζ' he
    have h1 := (W n).symm.injOn (k1 ζ hζ).1 (k1 ζ' hζ').1 ((φ n).symm.φ.injective he)
    exact mul_left_cancel₀ k4 h1
  have hnomark : ∀ i, ∀ {ζ : ι → ℂ} {z : ℂ}, Tendsto ζ 𝒰 (𝓝 z) →
      ¬ ∀ᶠ n in 𝒰, G n (ζ n) = (Y n).marked i := by
    intro i ζ z hζ hi
    obtain ⟨n, h1, h2, h3⟩ := (hi.and ((htar (‖z‖ + 1)).and (hin hζ))).exists
    refine (h2 _ h3).2 (Or.inl ⟨i, ?_⟩)
    rw [← (φ n).marked, ← h1, hφG]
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
      hu hU (v := fun z => v (b + z)) (fun z hz ζ hζ => hv _ _ (tendsto_const_nhds.add hζ)) hst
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
  · exact absurd (hy 0 trivial _ tendsto_const_nhds) (Φ.not_esc hlim0 y)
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
    have hρ2 : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball (by linarith)
    set C := 2 * Real.pi * (256 / ρ) with hC
    have key : ∀ᶠ n in 𝒰, ∃ w : ℂ, Complex.exp 1 = Complex.exp w ∧ ‖w‖ ≤ C * ‖ζ n‖ := by
      filter_upwards [hsrc, Φ.coords_hol q hq, hW, h2, h3.eventually
        (ball_mem_nhds (0 : ℂ) (half_pos hρ0)), ha0, htar 1] with n k1 k2 k3 k5 k6 k7 k8
      obtain ⟨w, hw, hwb⟩ := exists_exp_of_injOn (f := fun z => W n (isoRead Φ φ q n z)) hρ0
        (by linarith) (fun z hz => by
          have hz' := ball_subset_closedBall hz
          exact (((HolInto.of_chart k2.1 analyticAt_id (k2.2 (hρ2 hz))).comp_iso (φ n)).read k3
            (k1 z hz').1).differentiableAt.differentiableWithinAt)
        (fun z hz => (k1 z (ball_subset_closedBall hz)).2)
        (fun z hz z' hz' he => (Φ.coords q n).symm.injOn (k2.2 (hρ2 hz)) (k2.2 (hρ2 hz'))
          ((φ n).φ.injective ((W n).injOn (k1 z (ball_subset_closedBall hz)).1
            (k1 z' (ball_subset_closedBall hz')).1 he))) k6
      refine ⟨w, mul_left_cancel₀ (k7) ?_, hwb⟩
      have h5 : isoRead Φ φ q n (ζ n) = k n 1 := by
        rw [isoRead, hζ, (Φ.coords q n).left_inv k5]; exact hφG n 1
      simp only [h5] at hw
      have h9 : W n (k n 1) = a n * Complex.exp 1 := (W n).right_inv (k8 1 (by simp)).1
      rw [← h9, hw, ← ha]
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
  refine ⟨H, hHq, fun z => (hH z trivial).1, fun ζ z hζ => (hH z trivial).2 ζ hζ, fun b b' => ⟨hHinj b b', hper b b'⟩, ?_⟩
  rintro z (⟨i, hi⟩ | h1)
  · obtain ⟨ζ, hζ, h2⟩ := hseq z _ (hi ▸ Φ.lim_marked i)
    exact hnomark i hζ h2
  · exact Φ.lim_notMem ((hH _ trivial).2 _ tendsto_const_nhds) h1

/-- **A component which contains such a limit is not stable**, and a function which is constant along it is constant on the component. -/
theorem isUnstable_of_plane {H : ℂ → X.S} (hH : ∀ z, HolInto X H z) (hi : ∀ b b', H b = H b' ↔ Complex.exp b = Complex.exp b')
    (hs : ∀ b, H b ∉ X.special) : X.IsUnstableComponent (H 0) ∧
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] (f : X.S → P), Continuous f → (∀ z, f (H z) = f (H 0)) → ∀ y ∈ connectedComponent (H 0), f y = f (H 0) := by
  have hh : ∀ z : ℂ, z ≠ 0 → HolInto X (fun z => H (Complex.log z)) z := fun z hz => by
    have h1 : HolInto X (fun w => H (Complex.log z + Complex.log (w / z))) z := by
      refine HolInto.comp_analytic (τ := fun w => Complex.log z + Complex.log (w / z))
        (hH _) (analyticAt_const.add ?_)
      refine AnalyticAt.clog analyticAt_id.div_const ?_
      rw [div_self hz]; exact Complex.one_mem_slitPlane
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    refine (hi _ _).2 ?_
    rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_log (div_ne_zero hw hz),
      Complex.exp_log hw, mul_div_cancel₀ _ hz]
  have hpc : IsPreconnected (range H) := isPreconnected_range (continuous_iff_continuousAt.2 fun z => (hH z).1)
  have hm : ∀ z, H z ∈ connectedComponent (H 0) := fun z => hpc.subset_connectedComponent ⟨0, rfl⟩ ⟨z, rfl⟩
  obtain ⟨h1, h2⟩ := isUnstable_of_punctured_plane (h := fun z => H (Complex.log z)) (p := H 0) (fun z hz => hh z hz) (fun z hz z' hz' he => by
    have h1 := (hi _ _).1 he
    rwa [Complex.exp_log hz, Complex.exp_log hz'] at h1) (fun z _ => hm _) fun z _ => hs _
  exact ⟨h1, fun f hf hc => h2 f hf fun z _ => (hc _).trans (hc _).symm⟩

end SFT

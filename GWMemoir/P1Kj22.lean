import GWMemoir.P1Kj21

/-!
# The charts at the smooth maps for a general local addition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6 and 3.9, for
the domain `S²` with three marked points: the domain is stable, there is no node and no gluing, and
the chart at a smooth map `u` is `η ↦ exp_u(η)`.  Here `exp` is any local addition `L` of `S²`, for
instance the exponential map of a metric.

* `p1kjs_small`: `L.ex(q, v)` is near `q` for small `v`, uniformly in `q`;
* `p1kjs_pair`, **`p1kjs_fam`**: for two local additions `L`, `L'` there are smooth
  `G, G' : S² × S² → S²` with `G(y, L.ex(u(y), v)) = L'.ex(u(y), v)` for small `v`, inverse to each
  other near the graph of `u`;
* `p1kjs_step`: the operator `GWMemoir.p1kjsF` on the maps `ex(u, η)`;
* **`p1kjs_emb`**: for small `r` the map `η ↦ η'` with `ex(u, η') = L.ex(u, η)` is an
  sc-diffeomorphism of the ball of radius `r` onto an open subset of the ball of radius `R`;
* **`p1kjS_exists`**: the chart `η ↦ L.ex(u, η)`, `‖η‖ < r`, as a uniformizer (`P1kjChartS`), and
  **`p1kjS_sub`**: it is compatible with the family of the space of all stable maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Bundle
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

/-! ## 1. The global families for two local additions -/

/-- **`L.ex(q, v)` is near `q`** for small `v`, uniformly in `q`. -/
theorem p1kjs_small (L : LocalAddition E2 S2) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ (q : S2) (v : E2), ‖incD q v‖ < ρ → dist (L.ex ⟨q, v⟩) q < r := by
  set f : S2 × E3 → TangentBundle 𝐈 S2 := fun p => ⟨p.1, retrD p.1 p.2⟩ with hf
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun p =>
    (p1kj_tot (IM := 𝐈.prod 𝓘(ℝ, E3)) (x := p) contMDiffAt_fst contMDiffAt_snd).continuousAt
  have hO : IsOpen (f ⁻¹' L.O) := L.isOpen.preimage hfc
  have hV : IsOpen (f ⁻¹' L.O ∩ {p | dist (L.ex (f p)) p.1 < r}) :=
    ContinuousOn.isOpen_inter_preimage (f := fun p : S2 × E3 => dist (L.ex (f p)) p.1)
      (fun p hp => ContinuousAt.continuousWithinAt
        (((L.smooth.continuousOn.continuousAt (L.isOpen.mem_nhds hp)).comp
          (f := f) hfc.continuousAt).dist continuousAt_fst)) hO (isOpen_Iio (a := r))
  have h0 : ∀ q : S2, f (q, 0) = ⟨q, 0⟩ := fun q => by simp only [hf, map_zero]; rfl
  have hsub : (univ : Set S2) ×ˢ ({0} : Set E3) ⊆
      f ⁻¹' L.O ∩ {p | dist (L.ex (f p)) p.1 < r} := by
    rintro ⟨q, w⟩ ⟨-, hw⟩
    rw [mem_singleton_iff] at hw
    subst hw
    refine ⟨?_, ?_⟩
    · change f (q, 0) ∈ L.O; rw [h0]; exact L.zero_mem q
    · change dist (L.ex (f (q, 0))) q < r
      rw [h0, L.ex_zero, dist_self]; exact hr
  obtain ⟨U, V, -, hVo, hU, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hV hsub
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hVo 0 (h0V rfl)
  refine ⟨ρ, hρ, fun q v hv => ?_⟩
  have h1 := (hUV (⟨hU trivial, hb (mem_ball_zero_iff.2 hv)⟩ : (q, incD q v) ∈ U ×ˢ V)).2
  change dist (L.ex ⟨q, retrD q (incD q v)⟩) q < r at h1
  rwa [retrD_incD] at h1

lemma p1kjs_ex0 (L : LocalAddition E2 S2) (q : S2) : L.ex ⟨q, (0 : E2)⟩ = q := L.ex_zero q

/-- The data of `GWMemoir.P1kjCmp` without nodal points: `Θ = id`, `e = 0`. -/
lemma p1kjs_cmp (L : LocalAddition E2 S2) {u : S2 → S2} (hu : ContMDiff 𝐈 𝐈 ∞ u) :
    P1kjCmp L u u (fun _ => ContinuousLinearMap.id ℝ E2) (fun _ => 0) ∅
      (fun _ => chartAt E2 (pt 2 : S2)) (fun _ => 0) where
  b_smooth := hu
  u_smooth := hu
  frame_smooth := by
    simp only [p1wiHat_id]
    exact contDiff_p1wiP.contMDiff.comp ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hu)
  frame_inj _ := injective_id
  sec_smooth := by simp only [map_zero]; exact contMDiff_const
  node p hp := absurd hp (Finset.notMem_empty p)
  chart p hp := absurd hp (Finset.notMem_empty p)
  affine p hp := absurd hp (Finset.notMem_empty p)
  near p hp := absurd hp (Finset.notMem_empty p)

/-- **The families for one local addition**, relative to `p1NLoc`. -/
theorem p1kjs_pair (L : LocalAddition E2 S2) {u : S2 → S2} (hu : ContMDiff 𝐈 𝐈 ∞ u) :
    ∃ G Gi : S2 → S2 → S2,
      ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => G p.1 p.2) ∧
      ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => Gi p.1 p.2) ∧
      (∃ r > 0, (∀ y z, dist z (u y) < r → Gi y (G y z) = z) ∧
        ∀ y w, dist w (u y) < r → G y (Gi y w) = w) ∧
      ∃ ρ > 0, ∀ y v, ‖incD (u y) v‖ < ρ → G y (p1NLoc.ex ⟨u y, v⟩) = L.ex ⟨u y, v⟩ ∧
        Gi y (L.ex ⟨u y, v⟩) = p1NLoc.ex ⟨u y, v⟩ := by
  obtain ⟨ε₀, hε₀, H⟩ := (p1kjs_cmp L hu).maps (t := fun _ => p1Std) contMDiff_const
    (fun p hp => absurd hp (Finset.notMem_empty p))
  obtain ⟨G, Gi, hG, hGi, ⟨r, hr, h1, h2⟩, -⟩ := H ε₀ hε₀ le_rfl
  simp only [p1Mob_std] at h1 h2
  have hc : ∀ y, p1kjc u (fun _ => 0) y = u y := fun y => p1NLoc.ex_zero (u y)
  obtain ⟨ρ, hρ, h3⟩ := p1kjs_small p1NLoc hr
  refine ⟨G, Gi, hG, hGi, ⟨r, hr, fun y z hz => (h1 y z (by rwa [hc])).2, h2⟩, ρ, hρ,
    fun y v hv => ?_⟩
  obtain ⟨a1, a2⟩ := h1 y (p1NLoc.ex ⟨u y, v⟩) (by rw [hc]; exact h3 _ _ hv)
  have a3 := p1kjF_ex (L := L) (b := u) (u := u) (Θ := fun _ => ContinuousLinearMap.id ℝ E2)
    (e := fun _ => 0) y v
  have a4 : G y (p1NLoc.ex ⟨u y, v⟩) = L.ex ⟨u y, v⟩ := by
    rw [a1]; rw [add_zero] at a3; exact a3
  exact ⟨a4, by rw [← a4]; exact a2⟩

/-- **The families for two local additions**: smooth `G`, `G'` with
`G(y, L.ex(u(y), v)) = L'.ex(u(y), v)` for small `v`, inverse to each other near the graph of
`u`. -/
theorem p1kjs_fam (L L' : LocalAddition E2 S2) {u : S2 → S2} (hu : ContMDiff 𝐈 𝐈 ∞ u) :
    ∃ G G' : S2 → S2 → S2,
      ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => G p.1 p.2) ∧
      ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => G' p.1 p.2) ∧
      (∀ y, G y (u y) = u y) ∧ (∀ y, G' y (u y) = u y) ∧
      (∃ r > 0, ∀ y w, dist w (u y) < r → G' y (G y w) = w ∧ G y (G' y w) = w) ∧
      ∃ ρ > 0, ∀ y v, ‖incD (u y) v‖ < ρ → G y (L.ex ⟨u y, v⟩) = L'.ex ⟨u y, v⟩ := by
  obtain ⟨A, Ai, hA, hAi, ⟨r, hr, a1, a2⟩, ρ, hρ, a3⟩ := p1kjs_pair L hu
  obtain ⟨B, Bi, hB, hBi, ⟨r', hr', b1, b2⟩, ρ', hρ', b3⟩ := p1kjs_pair L' hu
  have hAi0 : ∀ y, Ai y (u y) = u y := fun y => by
    have h := (a3 y 0 (by rw [map_zero, norm_zero]; exact hρ)).2
    rwa [p1kjs_ex0, p1kjs_ex0] at h
  have hBi0 : ∀ y, Bi y (u y) = u y := fun y => by
    have h := (b3 y 0 (by rw [map_zero, norm_zero]; exact hρ')).2
    rwa [p1kjs_ex0, p1kjs_ex0] at h
  have hA0 : ∀ y, A y (u y) = u y := fun y => by
    have h := (a3 y 0 (by rw [map_zero, norm_zero]; exact hρ)).1
    rwa [p1kjs_ex0, p1kjs_ex0] at h
  have hB0 : ∀ y, B y (u y) = u y := fun y => by
    have h := (b3 y 0 (by rw [map_zero, norm_zero]; exact hρ')).1
    rwa [p1kjs_ex0, p1kjs_ex0] at h
  have hcomp : ∀ {P Q : S2 → S2 → S2}, ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => P p.1 p.2) →
      ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => Q p.1 p.2) →
      ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => P p.1 (Q p.1 p.2)) := fun hP hQ =>
    hP.comp (contMDiff_fst.prodMk hQ)
  have hun : ∀ {P : S2 → S2 → S2}, ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => P p.1 p.2) →
      (∀ y, P y (u y) = u y) → ∀ {s : ℝ}, 0 < s → ∃ ε > 0, ∀ y w, dist w (u y) < ε →
        dist (P y w) (u y) < s := fun {P} hP hP0 {s} hs =>
    p1kj_unif hu.continuous (D := {p | dist (P p.1 p.2) (u p.1) < s})
      (isOpen_lt (hP.continuous.dist (hu.continuous.comp continuous_fst)) continuous_const)
      fun y => by change dist (P y (u y)) (u y) < s; rw [hP0, dist_self]; exact hs
  obtain ⟨ε₁, hε₁, c1⟩ := hun hAi hAi0 hr'
  obtain ⟨ε₂, hε₂, c2⟩ := hun hBi hBi0 hr
  refine ⟨fun y w => B y (Ai y w), fun y w => A y (Bi y w), hcomp hB hAi, hcomp hA hBi,
    fun y => by simp only [hAi0, hB0], fun y => by simp only [hBi0, hA0],
    ⟨min (min r r') (min ε₁ ε₂), by positivity, fun y w hw => ⟨?_, ?_⟩⟩,
    min ρ ρ', lt_min hρ hρ', fun y v hv => ?_⟩
  · change A y (Bi y (B y (Ai y w))) = w
    rw [b1 y _ (c1 y w (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))),
      a2 y w (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
  · change B y (Ai y (A y (Bi y w))) = w
    rw [a1 y _ (c2 y w (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))),
      b2 y w (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
  · change B y (Ai y (L.ex ⟨u y, v⟩)) = _
    rw [(a3 y v (hv.trans_le (min_le_left _ _))).2, (b3 y v (hv.trans_le (min_le_right _ _))).1]

/-! ## 2. The change of the local addition on the section space -/

section Emb

variable (C : P1ggCentre)

lemma p1kjs_margin {p q : S2} (h : dist p q < 1) : (1 / 2 : ℝ) ≤ inner ℝ (q : E3) (p : E3) := by
  have h1 : ‖(p : E3) - (q : E3)‖ < 1 := by rw [← dist_eq_norm]; exact h
  have h2 := norm_sub_sq_real (p : E3) (q : E3)
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, real_inner_comm] at h2
  nlinarith [norm_nonneg ((p : E3) - (q : E3))]

variable {C} in
/-- **The operator on the maps**: `ex(u, F x) = G(·, ex(u, x))` when this map is within distance
`1` of `u`. -/
theorem p1kjs_step {G : S2 → S2 → S2}
    (hG : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => G p.1 p.2) {x : C.W 0}
    (h : ∀ y, dist (G y (p1hsU C x y)) (C.u y) < 1) (y : S2) :
    p1hsU C (p1kjsF C hG one_half_pos x) y = G y (p1hsU C x y) := by
  obtain ⟨hc, hr⟩ := p1g20Sec_spec C x
  obtain ⟨h1, h2⟩ := p1kjsF_isRep C hG one_half_pos hc hr fun y => p1kjs_margin (h y)
  rw [p1hsU_eq C h1 h2]
  exact ncM_ex_exInv (lt_of_lt_of_le one_half_pos (p1kjs_margin (h y)))

/-- The maps `ex(u, x)` are near `u` and the vectors `x(y)` are small, uniformly, for small `x`. -/
lemma p1kjs_near {r : ℝ} (hr : 0 < r) : ∃ δ > 0, ∀ x : C.W 0, ‖x‖ < δ → ∀ y,
    dist (p1hsU C x y) (C.u y) < r ∧ ‖incD (C.u y) (p1g20Sec C x y)‖ < r := by
  obtain ⟨ρ, hρ, h1⟩ := p1kjs_small ncM_localAddition hr
  have hK := p1g10K_nonneg C.hu C.A C.hA
  refine ⟨min ρ r / (p1g10K C.hu C.A C.hA + 1), by positivity, fun x hx y => ?_⟩
  obtain ⟨hc, hrp⟩ := p1g20Sec_spec C x
  have h2 := p1g10_incD_le C.hu C.hA hc hrp y
  have h3 : ‖incD (C.u y) (p1g20Sec C x y)‖ < min ρ r := by
    rw [lt_div_iff₀ (by positivity)] at hx
    refine h2.trans_lt ?_
    change _ * ‖x‖ < _
    nlinarith [norm_nonneg x]
  exact ⟨h1 _ _ (h3.trans_le (min_le_left _ _)), h3.trans_le (min_le_right _ _)⟩

/-- **The change of the local addition is an sc-diffeomorphism** of a small ball onto an open subset
of the ball of radius `R`: `ex(u, τ x) = L.ex(u, x)`. -/
theorem p1kjs_emb (L : LocalAddition E2 S2) {R : ℝ} (hR : 0 < R) :
    ∃ ε > 0, ∀ r, ∀ hr : 0 < r, r ≤ ε →
      ∃ (τ : p1ggcO C.W r → p1ggcO C.W R) (g : p1ggcO C.W R → p1ggcO C.W r),
        (∀ x y, p1hsU C (τ x).down.1 y = L.ex ⟨C.u y, p1g20Sec C x.down.1 y⟩) ∧
        (p1ggcPoly C.W hr).IsScDiffeoOn (p1ggcPoly C.W hR) τ g univ (τ '' univ) := by
  obtain ⟨G, G', hG, hG', hG0, hG'0, ⟨r₀, hr₀, h1⟩, ρ, hρ, h2⟩ :=
    p1kjs_fam ncM_localAddition L C.hu
  have hun : ∀ {P : S2 → S2 → S2}, ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => P p.1 p.2) →
      (∀ y, P y (C.u y) = C.u y) → ∃ ε > 0, ∀ y w, dist w (C.u y) < ε →
        dist (P y w) (C.u y) < 1 := fun {P} hP hP0 =>
    p1kj_unif C.hu.continuous (D := {p | dist (P p.1 p.2) (C.u p.1) < 1})
      (isOpen_lt (hP.continuous.dist (C.hu.continuous.comp continuous_fst)) continuous_const)
      fun y => by change dist (P y (C.u y)) (C.u y) < 1; rw [hP0, dist_self]; exact one_pos
  obtain ⟨ε₁, hε₁, c1⟩ := hun hG hG0
  obtain ⟨ε₂, hε₂, c2⟩ := hun hG' hG'0
  obtain ⟨δ, hδ, h3⟩ := p1kjs_near C (r := min (min r₀ ρ) (min 1 (min ε₁ ε₂))) (by positivity)
  set F := p1kjsF C hG one_half_pos with hF
  set F' := p1kjsF C hG' one_half_pos with hF'
  have hFs : IsScSmooth univ F := isScSmooth_p1kjsF C hG one_half_pos
  have hF's : IsScSmooth univ F' := isScSmooth_p1kjsF C hG' one_half_pos
  have hFc : Continuous F := (contDiff_p1kjsFn C hG one_half_pos 0).continuous
  have hF'c : Continuous F' := (contDiff_p1kjsFn C hG' one_half_pos 0).continuous
  -- the maps on the ball of radius `δ`
  have k1 : ∀ x : C.W 0, ‖x‖ < δ → ∀ y : S2, p1hsU C (F x) y = G y (p1hsU C x y) := fun x hx =>
    p1kjs_step hG fun y => c1 _ _ ((h3 x hx y).1.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have k2 : ∀ x : C.W 0, ‖x‖ < δ → ∀ y : S2, p1hsU C (F' x) y = G' y (p1hsU C x y) := fun x hx =>
    p1kjs_step hG' fun y => c2 _ _ ((h3 x hx y).1.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have k0 : ∀ x : C.W 0, ‖x‖ < δ → ∀ y, dist (p1hsU C x y) (C.u y) < r₀ := fun x hx y =>
    (h3 x hx y).1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have k3 : ∀ x : C.W 0, ‖x‖ < δ → ∀ y, dist (p1hsU C x y) (C.u y) < 1 := fun x hx y =>
    (h3 x hx y).1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have l1 : ∀ x : C.W 0, ‖x‖ < δ → F' (F x) = x := fun x hx => by
    refine p1hsU_injective C (funext fun y => ?_)
    have e : ∀ y : S2, G' y (p1hsU C (F x) y) = p1hsU C x y := fun y => by
      exact (congrArg (G' y) (k1 x hx y)).trans (h1 y _ (k0 x hx y)).1
    exact (p1kjs_step hG' (fun y =>
      (congrArg (fun w : S2 => dist w (C.u y)) (e y)).trans_lt (k3 x hx y)) y).trans (e y)
  have l2 : ∀ x : C.W 0, ‖x‖ < δ → F (F' x) = x := fun x hx => by
    refine p1hsU_injective C (funext fun y => ?_)
    have e : ∀ y : S2, G y (p1hsU C (F' x) y) = p1hsU C x y := fun y => by
      exact (congrArg (G y) (k2 x hx y)).trans (h1 y _ (k0 x hx y)).2
    exact (p1kjs_step hG (fun y =>
      (congrArg (fun w : S2 => dist w (C.u y)) (e y)).trans_lt (k3 x hx y)) y).trans (e y)
  have hF0 : F 0 = 0 := by
    refine p1hsU_injective C (funext fun y => ?_)
    have e := k1 0 (by rw [norm_zero]; exact hδ) y
    rw [p1hsU_zero] at e ⊢
    exact e.trans (hG0 y)
  obtain ⟨ε, hε, h4⟩ :=
    Metric.continuousAt_iff.1 (hFc.continuousAt (x := 0)) (min δ R) (lt_min hδ hR)
  simp only [hF0, dist_zero_right] at h4
  refine ⟨min ε δ, lt_min hε hδ, fun r hr hle => ?_⟩
  have hb : ∀ x ∈ p1ggcB C.W r, ‖x‖ < ε ∧ ‖x‖ < δ := fun x hx => by
    have := (mem_ball_zero_iff.1 hx).trans_le hle
    exact lt_min_iff.1 this
  have m1 : ∀ x ∈ p1ggcB C.W r, F x ∈ p1ggcB C.W R ∧ F x ∈ {x | ‖x‖ < δ ∧ ‖F' x‖ < r} :=
    fun x hx => by
      have h5 := lt_min_iff.1 (h4 (hb x hx).1)
      exact ⟨mem_ball_zero_iff.2 h5.2, h5.1, by
        rw [l1 x (hb x hx).2]; exact mem_ball_zero_iff.1 hx⟩
  have hVo : IsOpen {x : C.W 0 | ‖x‖ < δ ∧ ‖F' x‖ < r} :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hF'c.norm continuous_const)
  have hVd : IsScDomain C.W {x : C.W 0 | ‖x‖ < δ ∧ ‖F' x‖ < r} := by
    have h := (isScDomain_univ C.W).inter_isOpen hVo
    rwa [univ_inter] at h
  have hF'V : IsScSmooth {x : C.W 0 | ‖x‖ < δ ∧ ‖F' x‖ < r} F' :=
    hF's.comp hVd (isScDomain_univ _) (isScSmooth_id hVd) (mapsTo_univ _ _)
  obtain ⟨τ, g, hτ, hd⟩ := p1kj_emb (p1ggc_isScRetract_ball C.W r) ⟨0, mem_ball_self hr⟩
    (p1ggc_isScRetract_ball C.W R) ⟨0, mem_ball_self hR⟩ rfl rfl isOpen_univ hFs
    hVo hF'V
    (subset_univ _) (fun x hx => m1 x hx) (fun x hx _ => mem_ball_zero_iff.2 hx.2)
    (fun x hx => l1 x (hb x hx).2) (fun x hx _ => l2 x hx.1)
  refine ⟨τ, g, fun x y => ?_, hd⟩
  have hx := hb _ x.down.2
  rw [hτ]
  refine (k1 _ hx.2 y).trans ?_
  exact h2 y _ ((h3 _ hx.2 y).2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))

end Emb

/-! ## 3. The charts -/

section Fam

variable {B : P1hiBase} {Q : P1hiExt B}

variable (Q) in
/-- **The memoir's chart at a smooth map** `u : S² → S²` with the radius `r`, for the local addition
`L`, as a uniformizer with trivial group: the point `η`, `‖η‖ < r`, goes to `(S², L.ex(u, η))` with
the marked points `e₀, e₁, e₂`. -/
def P1kjChartS (L : LocalAddition E2 S2) (u : P1hsSm) (r : ℝ) (Ψ : p1hmZCat.Uniformizer) : Prop :=
  ∃ (R : ℝ) (hR : 0 < R) (hr : 0 < r)
    (τ : p1ggcO (p1hiCen u).C.W r → (p1hiFam (Q := Q) (.sm u R hR)).O) (hτ : Injective τ),
    Ψ = p1kjPull (p1hiFam (Q := Q) (.sm u R hR)) (p1ggcPoly (p1hiCen u).C.W hr) τ hτ ∧
    (∃ g, (p1ggcPoly (p1hiCen u).C.W hr).IsScDiffeoOn (p1hiFam (Q := Q) (.sm u R hR)).P τ g univ
      (τ '' univ)) ∧
    ∀ q : p1ggcO (p1hiCen u).C.W r,
      ((p1hiFam (Q := Q) (.sm u R hR)).obj (τ q)).1.dom = sphere3 ∧
      HEq ((p1hiFam (Q := Q) (.sm u R hR)).obj (τ q)).1.u
        (fun y : S2 => L.ex ⟨u.1 y, p1g20Sec (p1hiCen u).C q.down.1 y⟩)

/-- **The memoir's chart at a smooth map is compatible with the family.** -/
theorem p1kjS_sub {L : LocalAddition E2 S2} {u : P1hsSm} {r : ℝ} {Ψ : p1hmZCat.Uniformizer}
    (h : P1kjChartS Q L u r Ψ) : P1kjSub (p1hiFam (B := B) (Q := Q)) Ψ := by
  obtain ⟨R, hR, hr, τ, hτ, rfl, ⟨g, hd⟩, -⟩ := h
  exact p1kjPull_isSub hd

/-- **The memoir's charts exist at all smooth maps**, for every local addition and all small
radii. -/
theorem p1kjS_exists (L : LocalAddition E2 S2) (u : P1hsSm) :
    ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → ∃ Ψ, P1kjChartS Q L u r Ψ := by
  obtain ⟨ε, hε, H⟩ := p1kjs_emb (p1hiCen u).C L one_pos
  refine ⟨ε, hε, fun r hr hle => ?_⟩
  obtain ⟨τ, g, h1, hd⟩ := H r hr hle
  have hτ : Injective τ := fun a b hab => by
    rw [← hd.left_inv a (mem_univ a), ← hd.left_inv b (mem_univ b), hab]
  exact ⟨_, 1, one_pos, hr, τ, hτ, rfl, ⟨g, hd⟩, fun q => ⟨rfl, heq_of_eq (funext fun y => h1 q y)⟩⟩

end Fam

end GWMemoir

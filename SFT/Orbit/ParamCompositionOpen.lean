import SFT.Orbit.ParamCompositionScale
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Composition with parameters, for `Ψ` defined on an open set

Fish–Hofer, Notes II, Lemma C.1, Lemma 3.50, (3.41); blueprint 3.11, where the parameter set is an
open subset of a finite-dimensional space.  Here `Ψ` is defined and smooth on an open set
`U ⊆ P × ℝ × ℝ^ι`, invariant under `t ↦ t + 1` (`NemOn U Ψ`).  This contains the case `U = O × ℝ × ℝ^ι`,
`O ⊆ P` open, and the case of `h` near a given `h₀`.

* `SobModel.adm U m`: the set of `(p, h) ∈ P × (E_m)^ι` such that `U` contains the `ε`-balls around the
  points `(p, t, 0)` and `(p, t, h(s, t))`, `(s, t) ∈ I × S¹`, for some `ε > 0`; it is open
  (`SobModel.isOpen_adm`).
* `SobModel.compOn`: `(p, h) ↦ Ψ(p, t, h(s, t))` on this set (`SobModel.fn_compOn`).
* **`SobModel.contDiffOn_compOn`**: it is `C^∞` there; **`SobModel.isScSmooth_compOnSc`**: it is
  sc-smooth.
* `SobModel.adm_prod`: for `U = O × ℝ × ℝ^ι` the set is `O × (E_m)^ι`.

The proof multiplies `Ψ` by a smooth function `χ(p, t, z)` which is `1` near the given values and is
supported in `U`; `χ` is the convolution of an indicator function with a bump function, hence again
`1`-periodic in `t` (`exists_cutoff`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Convolution
open Set Filter Topology MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg

noncomputable section

namespace SFT.Orbit

/-! ## 1. A cut-off function -/

/-- A smooth function supported in `U`, equal to `1` on the `ε/4`-balls around the points whose
`ε`-ball is contained in `U`, with all translation symmetries of `U`. -/
theorem exists_cutoff {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (U : Set G) {ε : ℝ} (hε : 0 < ε) : ∃ χ : G → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, ball x ε ⊆ U → ∀ y ∈ ball x (ε / 4), χ y = 1) ∧ tsupport χ ⊆ U ∧
      ∀ v, (∀ x, x + v ∈ U ↔ x ∈ U) → ∀ x, χ (x + v) = χ x := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  set μ : Measure G := Measure.addHaar
  set T : Set G := {x | ball x (ε / 2) ⊆ U} with hT
  have hTc : IsClosed T := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    obtain ⟨y, hy, hyU⟩ := Set.not_subset.1 hx
    refine ⟨ε / 2 - dist y x, by rw [mem_ball] at hy; linarith, fun z hz hzT => hyU (hzT ?_)⟩
    rw [mem_ball] at hz ⊢
    have := dist_triangle y x z
    rw [dist_comm x z] at this
    linarith
  let φ : ContDiffBump (0 : G) := ⟨ε / 8, ε / 4, by linarith, by linarith⟩
  set g : G → ℝ := T.indicator fun _ => 1
  have hg : LocallyIntegrable g μ :=
    (locallyIntegrable_const (1 : ℝ)).indicator hTc.measurableSet
  set χ : G → ℝ := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hsupp : ∀ x, χ x ≠ 0 → ball x (ε / 4) ⊆ U := by
    intro x hx
    by_contra hcon
    refine hx ?_
    have h1 : ∀ y ∈ ball x φ.rOut, g y = 0 := by
      intro y hy
      refine Set.indicator_of_notMem (fun hyT : ball y (ε / 2) ⊆ U => hcon fun z hz => hyT ?_) _
      rw [mem_ball] at hy hz ⊢
      have h2 : dist y x < ε / 4 := hy
      have := dist_triangle z x y
      rw [dist_comm x y] at this
      linarith
    have h0 : g x = 0 := h1 x (mem_ball_self φ.rOut_pos)
    have := φ.normed_convolution_eq_right (μ := μ) (g := g) (x₀ := x)
      fun y hy => (h1 y hy).trans h0.symm
    exact this.trans h0
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hg
  · intro x hx y hy
    have h1 : ∀ z ∈ ball y φ.rOut, g z = 1 := by
      intro z hz
      refine Set.indicator_of_mem (show ball z (ε / 2) ⊆ U from fun w hw => hx ?_) _
      rw [mem_ball] at hy hz hw ⊢
      have h2 : dist z y < ε / 4 := hz
      have := dist_triangle w z x
      have := dist_triangle z y x
      linarith
    have h0 : g y = 1 := h1 y (mem_ball_self φ.rOut_pos)
    have := φ.normed_convolution_eq_right (μ := μ) (g := g) (x₀ := y)
      fun z hz => (h1 z hz).trans h0.symm
    exact this.trans h0
  · intro x hx
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx (ε / 4) (by linarith)
    exact hsupp y hy (mem_ball.2 hd)
  · intro v hv x
    have hTv : ∀ y, y + v ∈ T ↔ y ∈ T := by
      intro y
      constructor
      · intro h z hz
        refine (hv z).1 (h ?_)
        rw [mem_ball] at hz ⊢; rwa [dist_add_right]
      · intro h z hz
        have h1 : z - v ∈ U := h (by
          rw [mem_ball] at hz ⊢; rwa [← dist_add_right _ _ v, sub_add_cancel])
        have := (hv (z - v)).2 h1
        rwa [sub_add_cancel] at this
    simp only [χ, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h2 : g (x + v - y) = g (x - y) := by
      rw [show x + v - y = x - y + v by abel]
      by_cases h : x - y ∈ T
      · simp only [g]; rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hTv _).2 h)]
      · simp only [g]
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hTv _).1 h)]
    simp only [h2]

/-! ## 2. The class of functions -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- `Ψ` is smooth on the open set `U`, which is invariant under `t ↦ t + 1`, is `1`-periodic in `t`,
and `Ψ(p, t, 0) = 0` where defined. -/
structure NemOn (U : Set (P × ℝ × (ι → ℝ))) (Ψ : P × ℝ × (ι → ℝ) → ℝ) : Prop where
  isOpen : IsOpen U
  periodic_dom : ∀ p t z, (p, t + 1, z) ∈ U ↔ (p, t, z) ∈ U
  smooth : ContDiffOn ℝ ∞ Ψ U
  periodic : ∀ p t z, (p, t, z) ∈ U → Ψ (p, t + 1, z) = Ψ (p, t, z)
  zero : ∀ p t, (p, t, 0) ∈ U → Ψ (p, t, 0) = 0

lemma Nem.nemOn {Ψ : P × ℝ × (ι → ℝ) → ℝ} (h : Nem Ψ) : NemOn univ Ψ where
  isOpen := isOpen_univ
  periodic_dom _ _ _ := Iff.rfl
  smooth := h.smooth.contDiffOn
  periodic p t z _ := h.periodic p t z
  zero p t _ := h.zero p t

/-- A function in the class on all of `P × ℝ × ℝ^ι` which agrees with `Ψ` on the `ε/4`-balls around
the points whose `ε`-ball is contained in `U`. -/
theorem NemOn.exists_ext {U : Set (P × ℝ × (ι → ℝ))} {Ψ : P × ℝ × (ι → ℝ) → ℝ} (h : NemOn U Ψ)
    {ε : ℝ} (hε : 0 < ε) : ∃ Φ : P × ℝ × (ι → ℝ) → ℝ, Nem Φ ∧
      ∀ x, ball x ε ⊆ U → ∀ y ∈ ball x (ε / 4), Φ y = Ψ y := by
  obtain ⟨χ, hχ, h1, hs, hv⟩ := exists_cutoff U hε
  have h0 : ∀ x, x ∉ U → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
  have hper : ∀ p t z, χ (p, t + 1, z) = χ (p, t, z) := by
    intro p t z
    have := hv ((0 : P), (1 : ℝ), (0 : ι → ℝ)) (fun x => by
      have := h.periodic_dom x.1 x.2.1 x.2.2
      simpa only [Prod.add_def, add_zero] using this) (p, t, z)
    simpa only [Prod.mk_add_mk, add_zero] using this
  refine ⟨fun x => χ x * Ψ x, ⟨⟨?_, fun p t z => ?_⟩, fun p t => ?_⟩, fun x hx y hy => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.mul (h.smooth.contDiffAt (h.isOpen.mem_nhds (hs hx)))
    · have : (fun x => χ x * Ψ x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        rw [hy]; simp
      exact contDiffAt_const.congr_of_eventuallyEq this
  · rw [hper]
    by_cases hx : (p, t, z) ∈ U
    · rw [h.periodic p t z hx]
    · rw [h0 _ hx, zero_mul, zero_mul]
  · by_cases hx : (p, t, (0 : ι → ℝ)) ∈ U
    · rw [h.zero p t hx, mul_zero]
    · rw [h0 _ hx, zero_mul]
  · change χ y * Ψ y = Ψ y
    rw [h1 x hx y hy, one_mul]

/-- An open subset of `S₀` is an sc-domain. -/
lemma isScDomain_of_isOpen {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U) : IsScDomain S U :=
  (show IsRelOpenInQuadrant S univ U from
    ⟨isPartialQuadrant_univ S, U, hU, (inter_univ _).symm⟩).isScDomain

/-! ## 3. The sup norm on `I × S¹` -/

lemma exists_sup_bound {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hδ : 0 ≤ δ) :
    ∃ C, 0 ≤ C ∧ ∀ u : H k hδ, ∀ᵐ y ∂cyl, |H.val u y| ≤ C * ‖u‖ := by
  refine ⟨Real.sqrt (Csup δ * (idx 2).card), Real.sqrt_nonneg _, fun u => ?_⟩
  obtain ⟨g, -, hg, hb⟩ := exists_continuous_rep_wt hk hδ u
  filter_upwards [hg] with y hy
  have h1 : |g y| ≤ |wt δ y * g y| := by
    rw [abs_mul]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    refine le_trans ?_ (le_abs_self _)
    simp only [wt]
    exact Real.one_le_exp (by positivity)
  rw [hy]
  refine h1.trans ?_
  have h2 := Real.sqrt_le_sqrt (hb y)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2

namespace SobModel

variable {I : Set ℝ} {E : ScBanach} (M : SobModel I E)

lemma fn_sub {m : ℕ} (w w' : E m) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn (w - w') y = M.fn w y - M.fn w' y := by
  have h : M.π m (M.lift (w - w')) = M.π m (M.lift w - M.lift w') := by
    rw [map_sub, π_lift, π_lift, π_lift]
  filter_upwards [(M.π_eq_iff _ _).1 h, val_sub_ae (M.lift w) (M.lift w')] with y e1 e2 hy
  exact (e1 hy).trans e2

lemma exists_sup_bound {m : ℕ} (hk : 2 ≤ M.k m) :
    ∃ C, 0 ≤ C ∧ ∀ w : E m, ∀ᵐ y ∂cyl, y.1 ∈ I → |M.fn w y| ≤ C * ‖w‖ := by
  obtain ⟨C, hC0, hC⟩ := SFT.Orbit.exists_sup_bound hk (M.δ_nonneg m)
  obtain ⟨D, hD0, hD⟩ := (M.π m).exists_preimage_norm_le (M.surj m)
  refine ⟨C * D, by positivity, fun w => ?_⟩
  obtain ⟨u, rfl, hu⟩ := hD w
  filter_upwards [M.fn_π u, hC u] with y e1 e2 hy
  rw [e1 hy, mul_assoc]
  exact e2.trans (mul_le_mul_of_nonneg_left hu hC0)

/-! ## 4. The domain -/

/-- The set of `(p, h)` such that `U` contains the `ε`-balls around `(p, t, 0)` and
`(p, t, h(s, t))` for some `ε > 0`. -/
def adm (U : Set (P × ℝ × (ι → ℝ))) (m : ℕ) : Set (P × (ι → E m)) :=
  {x | ∃ ε > 0, (∀ t, ball (x.1, t, 0) ε ⊆ U) ∧
    ∀ᵐ y ∂cyl, y.1 ∈ I → ball (x.1, y.2, fun i => M.fn (x.2 i) y) ε ⊆ U}

/-- Near `x₀` the values are uniformly close to those of `x₀`. -/
lemma eventually_close {m : ℕ} (hk : 2 ≤ M.k m) (x₀ : P × (ι → E m)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, dist x.1 x₀.1 < ε ∧ ∀ᵐ y ∂cyl, y.1 ∈ I →
      ((x.1, y.2, fun i => M.fn (x.2 i) y) : P × ℝ × (ι → ℝ)) ∈
        ball (x₀.1, y.2, fun i => M.fn (x₀.2 i) y) ε := by
  obtain ⟨C, hC0, hC⟩ := M.exists_sup_bound hk
  have hr : 0 < ε / (C + 1) := by positivity
  filter_upwards [ball_mem_nhds x₀ (lt_min hε hr)] with x hx
  rw [mem_ball, lt_min_iff] at hx
  have h1 : dist x.1 x₀.1 < ε := lt_of_le_of_lt (le_max_left _ _) hx.1
  have h2 : dist x.2 x₀.2 < ε / (C + 1) := lt_of_le_of_lt (le_max_right _ _) hx.2
  refine ⟨h1, ?_⟩
  have h3 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → |M.fn (x.2 i - x₀.2 i) y| ≤ C * ‖x.2 i - x₀.2 i‖ :=
    ae_all_iff.2 fun i => hC _
  have h4 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → M.fn (x.2 i - x₀.2 i) y =
      M.fn (x.2 i) y - M.fn (x₀.2 i) y := ae_all_iff.2 fun i => M.fn_sub _ _
  filter_upwards [h3, h4] with y e3 e4 hy
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self]
  refine max_lt h1 (max_lt hε ((dist_pi_lt_iff hε).2 fun i => ?_))
  rw [Real.dist_eq, ← e4 i hy]
  refine (e3 i hy).trans_lt ?_
  have h5 : ‖x.2 i - x₀.2 i‖ < ε / (C + 1) := by
    rw [← dist_eq_norm]; exact (dist_le_pi_dist x.2 x₀.2 i).trans_lt h2
  calc C * ‖x.2 i - x₀.2 i‖ ≤ (C + 1) * ‖x.2 i - x₀.2 i‖ := by
        gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := by gcongr
    _ = ε := by field_simp

theorem isOpen_adm (U : Set (P × ℝ × (ι → ℝ))) {m : ℕ} (hk : 2 ≤ M.k m) :
    IsOpen (M.adm U m) := by
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨ε, hε, h0, h1⟩
  filter_upwards [M.eventually_close hk x₀ (half_pos hε)] with x hx
  refine ⟨ε / 2, half_pos hε, fun t => ?_, ?_⟩
  · refine (ball_subset_ball' ?_).trans (h0 t)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    linarith [hx.1]
  · filter_upwards [hx.2, h1] with y e1 e2 hy
    refine (ball_subset_ball' ?_).trans (e2 hy)
    linarith [mem_ball.1 (e1 hy)]

/-- For `U = O × ℝ × ℝ^ι`, `O` open, the domain is `O × (E_m)^ι`. -/
theorem adm_prod {O : Set P} (hO : IsOpen O) (m : ℕ) :
    M.adm (ι := ι) (O ×ˢ univ) m = O ×ˢ univ := by
  ext x
  constructor
  · rintro ⟨ε, hε, h0, -⟩
    exact ⟨(h0 0 (mem_ball_self hε)).1, mem_univ _⟩
  · rintro ⟨hx, -⟩
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO _ hx
    have : ∀ a : ℝ × (ι → ℝ), ball (x.1, a) ε ⊆ O ×ˢ univ := fun a z hz =>
      ⟨h (lt_of_le_of_lt (le_max_left _ _) (mem_ball.1 hz)), mem_univ _⟩
    exact ⟨ε, hε, fun t => this _, ae_of_all _ fun y _ => this _⟩

/-- The condition depends on the values only, so it is the same on all levels. -/
lemma toBase_mem_adm (U : Set (P × ℝ × (ι → ℝ))) {m : ℕ} (p : P) (h : ι → E m) :
    (p, fun i => E.toBase m (h i)) ∈ M.adm U 0 ↔ (p, h) ∈ M.adm U m := by
  have h1 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → M.fn (m := 0) (E.toBase m (h i)) y = M.fn (h i) y :=
    ae_all_iff.2 fun i => M.fn_toBase (h i)
  refine exists_congr fun ε => and_congr_right fun _ => and_congr_right fun _ =>
    eventually_congr (h1.mono fun y e => imp_congr_right fun hy => ?_)
  have : (fun i => M.fn (m := 0) (E.toBase m (h i)) y) = fun i => M.fn (h i) y :=
    funext fun i => e i hy
  simp only [this]

/-! ## 5. The composition -/

section CompOn

variable {U : Set (P × ℝ × (ι → ℝ))} {Ψ : P × ℝ × (ι → ℝ) → ℝ} (hΨ : NemOn U Ψ)

include hΨ in
/-- Locally the composition is the composition with a function defined everywhere. -/
lemma exists_local {m : ℕ} (hk : 2 ≤ M.k m) {x₀ : P × (ι → E m)} (hx₀ : x₀ ∈ M.adm U m) :
    ∃ (Φ : P × ℝ × (ι → ℝ) → ℝ) (hΦ : Nem Φ), ∀ᶠ x in 𝓝 x₀, ∀ᵐ y ∂cyl, y.1 ∈ I →
      M.fn (M.comp hΦ hk x) y = Ψ (x.1, y.2, fun i => M.fn (x.2 i) y) := by
  obtain ⟨ε, hε, -, h1⟩ := hx₀
  obtain ⟨Φ, hΦ, hE⟩ := hΨ.exists_ext hε
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [M.eventually_close hk x₀ (show 0 < ε / 4 by linarith)] with x hx
  filter_upwards [hx.2, h1, M.fn_comp hΦ hk x] with y e1 e2 e3 hy
  rw [e3 hy]
  exact hE _ (e2 hy) _ (e1 hy)

open Classical in
/-- **`(p, h) ↦ Ψ(p, t, h(s, t))`** for `Ψ` defined on `U`; the value is `0` where the function
`Ψ(p, t, h)` is not in the space. -/
def compOn (Ψ : P × ℝ × (ι → ℝ) → ℝ) (m : ℕ) (x : P × (ι → E m)) : E m :=
  if h : ∃ w : E m, ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn w y = Ψ (x.1, y.2, fun i => M.fn (x.2 i) y)
  then h.choose else 0

lemma eq_compOn {m : ℕ} {x : P × (ι → E m)} {w : E m}
    (h : ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn w y = Ψ (x.1, y.2, fun i => M.fn (x.2 i) y)) :
    w = M.compOn Ψ m x := by
  have hex : ∃ w : E m, ∀ᵐ y ∂cyl, y.1 ∈ I →
    M.fn w y = Ψ (x.1, y.2, fun i => M.fn (x.2 i) y) := ⟨w, h⟩
  rw [compOn, dif_pos hex, M.ext_iff]
  filter_upwards [h, hex.choose_spec] with y e1 e2 hy
  rw [e1 hy, e2 hy]

include hΨ in
/-- The values of the composition on its domain. -/
theorem fn_compOn {m : ℕ} (hk : 2 ≤ M.k m) {x : P × (ι → E m)} (hx : x ∈ M.adm U m) :
    ∀ᵐ y ∂cyl, y.1 ∈ I →
      M.fn (M.compOn Ψ m x) y = Ψ (x.1, y.2, fun i => M.fn (x.2 i) y) := by
  obtain ⟨Φ, hΦ, h⟩ := M.exists_local hΨ hk hx
  have h1 := h.self_of_nhds
  rwa [← M.eq_compOn h1]

include hΨ in
/-- **Blueprint 3.11 for `Ψ` defined on an open set**: `(p, h) ↦ Ψ(p, t, h(s, t))` is `C^∞`, jointly,
on the open set `adm U m ⊆ P × (E_m)^ι`. -/
theorem contDiffOn_compOn {m : ℕ} (hk : 2 ≤ M.k m) :
    ContDiffOn ℝ ∞ (M.compOn Ψ m) (M.adm U m) := by
  intro x hx
  obtain ⟨Φ, hΦ, h⟩ := M.exists_local hΨ hk hx
  refine ContDiffAt.contDiffWithinAt ?_
  exact (M.contDiff_comp hΦ hk).contDiffAt.congr_of_eventuallyEq
    (h.mono fun z hz => (M.eq_compOn hz).symm)

end CompOn

section Sc

variable {U : κ → Set (P × ℝ × (ι → ℝ))} {Ψ : κ → P × ℝ × (ι → ℝ) → ℝ}

lemma prod_pi_toBase (m : ℕ) (x : ((ScBanach.const P).prod (finPiSc fun _ : ι => E)) m) :
    ((ScBanach.const P).prod (finPiSc fun _ : ι => E)).toBase m x =
      (x.1, fun i => E.toBase m (x.2 i)) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  exact congrArg (Prod.mk x.1) (finPiScale_toBase (fun _ : ι => E.toScScale) m x.2)

/-- The domain in `P ⊕ E^ι`, for `ℝ^κ`-valued `Ψ`. -/
def admSc (U : κ → Set (P × ℝ × (ι → ℝ))) :
    Set (((ScBanach.const P).prod (finPiSc fun _ : ι => E)) 0) :=
  {x | ∀ j, x ∈ M.adm (U j) 0}

/-- `(p, h) ↦ Ψ(p, t, h(s, t))` as a map from `P ⊕ E^ι` to `E^κ`. -/
def compOnSc (Ψ : κ → P × ℝ × (ι → ℝ) → ℝ)
    (x : ((ScBanach.const P).prod (finPiSc fun _ : ι => E)) 0) : (finPiSc fun _ : κ => E) 0 :=
  fun j => M.compOn (Ψ j) 0 x

theorem isOpen_admSc (U : κ → Set (P × ℝ × (ι → ℝ))) (hk : ∀ m, 2 ≤ M.k m) :
    IsOpen (M.admSc U) := by
  have : M.admSc U = ⋂ j, M.adm (U j) 0 := by
    ext x; exact Set.mem_iInter.symm
  rw [this]
  exact isOpen_iInter_of_finite fun j => M.isOpen_adm (U j) (hk 0)

lemma mem_adm_of_lvlSet {m : ℕ} {x : ((ScBanach.const P).prod (finPiSc fun _ : ι => E)) m}
    (hx : x ∈ ((ScBanach.const P).prod (finPiSc fun _ : ι => E)).lvlSet (M.admSc U) m) (j : κ) :
    (x : P × (ι → E m)) ∈ M.adm (U j) m := by
  have h1 : ((ScBanach.const P).prod (finPiSc fun _ : ι => E)).toBase m x ∈ M.adm (U j) 0 := hx j
  rw [prod_pi_toBase] at h1
  exact (M.toBase_mem_adm (U j) x.1 x.2).1 h1

lemma toBase_compOn (hΨ : ∀ j, NemOn (U j) (Ψ j)) (hk : ∀ m, 2 ≤ M.k m) (m : ℕ)
    (x : ((ScBanach.const P).prod (finPiSc fun _ : ι => E)) m)
    (hx : x ∈ ((ScBanach.const P).prod (finPiSc fun _ : ι => E)).lvlSet (M.admSc U) m) :
    (finPiSc fun _ : κ => E).toBase m (fun j => M.compOn (Ψ j) m x) =
      M.compOnSc Ψ (((ScBanach.const P).prod (finPiSc fun _ : ι => E)).toBase m x) := by
  refine (finPiScale_toBase (fun _ : κ => E.toScScale) m _).trans (funext fun j => ?_)
  rw [prod_pi_toBase]
  refine M.eq_compOn ?_
  filter_upwards [M.fn_toBase (M.compOn (Ψ j) m x),
    M.fn_compOn (hΨ j) (hk m) (M.mem_adm_of_lvlSet hx j),
    (ae_all_iff.2 fun i => M.fn_toBase (x.2 i) :
      ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → M.fn (m := 0) (E.toBase m (x.2 i)) y = M.fn (x.2 i) y)]
    with y e1 e2 e3 hy
  refine (e1 hy).trans ((e2 hy).trans ?_)
  have : (fun i => M.fn (m := 0) (E.toBase m (x.2 i)) y) = fun i => M.fn (x.2 i) y :=
    funext fun i => e3 i hy
  simp only [this]

/-- The composition is `C^∞` on every level of its domain. -/
theorem contDiffOn_levelMap_compOnSc (hΨ : ∀ j, NemOn (U j) (Ψ j)) (hk : ∀ m, 2 ≤ M.k m) (m : ℕ) :
    ContDiffOn ℝ ∞ (levelMap (M.compOnSc Ψ) m)
      (((ScBanach.const P).prod (finPiSc fun _ : ι => E)).lvlSet (M.admSc U) m) := by
  have h1 : ContDiffOn ℝ ∞ (fun x : P × (ι → E m) => fun j => M.compOn (Ψ j) m x)
      (((ScBanach.const P).prod (finPiSc fun _ : ι => E)).lvlSet (M.admSc U) m) :=
    contDiffOn_pi.2 fun j => (M.contDiffOn_compOn (hΨ j) (hk m)).mono fun x hx =>
      M.mem_adm_of_lvlSet hx j
  exact h1.congr fun x hx => levelMap_eq_of_toBase_eq (M.toBase_compOn hΨ hk m x hx)

/-- **Sc-smoothness for `Ψ` defined on an open set.** -/
theorem isScSmooth_compOnSc (hΨ : ∀ j, NemOn (U j) (Ψ j)) (hk : ∀ m, 2 ≤ M.k m) :
    IsScSmooth (M.admSc U) (M.compOnSc Ψ) := by
  exact IsScSmooth.of_contDiffOn_levels (isScDomain_of_isOpen (M.isOpen_admSc U hk)) (fun m x hx => ⟨_, M.toBase_compOn hΨ hk m x hx⟩)
    (M.contDiffOn_levelMap_compOnSc hΨ hk)

end Sc

end SobModel

end SFT.Orbit

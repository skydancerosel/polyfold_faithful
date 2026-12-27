import SFT.Building.FilledCoreCoef

/-!
# The estimate near a point after a substitution

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* **`CoreLocalAt.of_chart_subst`**: `CoreLocalAt` for a map `f_b(c, x)` whose value on `∂_s` in one holomorphic coordinate is a smooth function of the parameters `c'` and of the values and the derivative of `x'`, where `(c', x') = r_b(c, x)`. The map is not required to be the restriction of a map of all `(c', x')`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold SFT.Fredholm

noncomputable section

namespace SFT

open EndSystem NodedSurface

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {G C E : Type*} [TopologicalSpace G] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E] {b₀ : G} {y : X.S}

/-- **The estimate near a point from the values on `∂_s`, after a substitution.** -/
theorem CoreLocalAt.of_chart_subst {Λ C' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] {hB : B.IsMatched} {θ : G → Λ} (hθ : ContinuousAt θ b₀)
    {f : G → C × E → (B.sp ℓ hℓ) m} (hyW : y ∉ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} (hφ : X.IsHolChart φ c) (hys : y ∈ φ.source) (h0 : φ y ≠ 0)
    {O : Set (Λ × C')} (hO : IsOpen O) (hO0 : (θ b₀, 0) ∈ O) {r : ℝ} (hr : 0 < r) {V : Set ℂ} (hV : IsOpen V) (hyV : φ y ∈ V) {G₀ : (Λ × C') × ℂ × F × (ℂ →L[ℝ] F) → F} (hG : ContDiffOn ℝ ∞ G₀ (O ×ˢ V ×ˢ ball 0 r ×ˢ univ))
    {s : G → C × E → C' × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {R : C × E →L[ℝ] C' × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hs : Contracts s (fun _ => R) b₀) (hs0 : Tendsto (fun b => s b 0) (𝓝 b₀) (𝓝 0))
    {U : Set X.S} (hU : IsOpen U) (hy : y ∈ U)
    (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × E, ‖x‖ < ε → ∀ z ∈ U, z ∉ W.pts →
      B.ev hℓ m z (f b x) (X.ds φ z) = G₀ ((θ b, (s b x).1), φ z, EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (s b x).2, (X.d (fun z => EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (s b x).2) z) ∘L (X.vec φ z : ℂ →L[ℝ] E2))) :
    CoreLocalAt B hℓ m b₀ f y := by
  have hℓ' : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  have hφc : ContinuousAt φ y := φ.continuousAt hys
  have hN : {z | z ∈ U ∧ z ∈ φ.source ∧ φ z ≠ 0 ∧ z ∉ W.pts ∧ φ z ∈ V} ∈ 𝓝 y := by
    filter_upwards [hU.mem_nhds hy, φ.open_source.mem_nhds hys, hφc.eventually_ne h0, W.finite_pts.isClosed.isOpen_compl.mem_nhds hyW, hφc.eventually (hV.mem_nhds hyV)] with z a1 a2 a3 a4 a5 using ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨ζ, -, hζ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y).mem_iff.1 hN
  obtain ⟨V', hV1, hV2, hV3⟩ := _root_.mem_nhds_iff.1 ζ.eventuallyEq_one
  have hVU : ∀ z ∈ V', z ∈ tsupport ζ := fun z hz => subset_tsupport _ (by rw [mem_support, hV1 hz]; exact one_ne_zero)
  have hg := isSmoothCoef_of_local B hφ ζ.contMDiff hV (fun z hz => (hζ hz).2) hO isOpen_ball hG
  have ha : ∀ p ∈ O, ∀ z ∉ W.pts, ∀ u ∈ ball (0 : F) r, ∀ D v, (ζ z • B.antiForm φ z (G₀ (p, φ z, u, D ∘L (X.vec φ z : ℂ →L[ℝ] E2)))) (X.j.J z v) = -B.K z ((ζ z • B.antiForm φ z (G₀ (p, φ z, u, D ∘L (X.vec φ z : ℂ →L[ℝ] E2)))) v) :=
    fun p _ z hz u _ D v => antiForm_coef B hφ (fun z hz => (hζ hz).2.1) hz _ v
  obtain ⟨N, hN, hNv⟩ := exists_coreSmooth_local B hℓ ζ.contMDiff (Set.disjoint_left.2 fun z hz => (hζ hz).2.2.2.1) hO hr hg ha
  obtain ⟨M, hM⟩ := W.exists_bound F (ℓ + 1) hℓ' m
  let I := EndBundle.incS hB hℓ' m
  -- the values of `N` for small `(c', x')`
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO _ hO0
  have key : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C' × (EndBundle.sec hB (ℓ + 1) hℓ') m, ‖x‖ < ε → ∀ z ∈ V', z ∉ W.pts →
      B.ev hℓ m z (N m ((θ b, x.1), I x.2)) = ζ z • B.antiForm φ z (G₀ ((θ b, x.1), φ z, EndBundle.sev hB hℓ' m z x.2, (X.d (fun z => EndBundle.sev hB hℓ' m z x.2) z) ∘L (X.vec φ z : ℂ →L[ℝ] E2))) := by
    refine ⟨min ρ (r / 2 / ((|M| + 1) * (‖I‖ + 1))), by positivity, ?_⟩
    filter_upwards [hθ.eventually (Metric.ball_mem_nhds _ hρ)] with b hbρ x hx z hz hzW
    have h2 := hx.trans_le (min_le_left _ _)
    have h3 := hx.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    have hp : (θ b, x.1) ∈ O := hρO (by
      rw [mem_ball, Prod.dist_eq]; exact max_lt hbρ (by rw [dist_zero_right]; exact (norm_fst_le x).trans_lt h2))
    have h4 : ‖W.ev F hℓ' m z (I x.2)‖ ≤ r / 2 := by
      have a1 : ‖W.ev F hℓ' m z (I x.2)‖ ≤ M * ‖I x.2‖ := hM (I x.2) z
      have a2 : ‖I x.2‖ ≤ (‖I‖ + 1) * ‖x‖ := (I.le_opNorm x.2).trans (mul_le_mul (by linarith) (norm_snd_le x) (norm_nonneg _) (by positivity))
      have a3 : M * ‖I x.2‖ ≤ (|M| + 1) * ((‖I‖ + 1) * ‖x‖) := mul_le_mul (by linarith [le_abs_self M]) a2 (norm_nonneg _) (by positivity)
      nlinarith
    rw [hNv m _ hp (I x.2) z hzW h4, show ζ z = 1 from hV1 hz, one_smul]
    rfl
  have h1 : CoreLocalAt B hℓ m b₀ (fun b (x : C' × (EndBundle.sec hB (ℓ + 1) hℓ') m) => N m ((θ b, x.1), I x.2)) y :=
    CoreLocalAt.of_coef (r := r) hθ hyW hO hO0 hr hg ha hV2 hV3 key
  obtain ⟨ε, hε, he⟩ := e
  obtain ⟨ε', hε', he'⟩ := key
  -- `s_b(x)` is small
  obtain ⟨ρ₁, hρ₁, r1⟩ := hs 1 one_pos
  refine CoreLocalAt.comp_fin h1 hs hs0 (hV2.inter W.finite_pts.isClosed.isOpen_compl) ⟨hV3, hyW⟩ ⟨min ε (min ρ₁ (ε' / 2 / (‖R‖ + 1))), by positivity, ?_⟩
  filter_upwards [he, he', r1, (tendsto_zero_iff_norm_tendsto_zero.1 hs0).eventually (gt_mem_nhds (half_pos hε'))] with b hb hb' c1 c2 x hx z hz
  have d1 := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have d2 := (lt_div_iff₀ (by positivity)).1 (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have d3 := c1 x 0 d1 (by simpa using hρ₁)
  rw [sub_zero] at d3
  have d4 : ‖s b x‖ < ε' := by
    have k1 := norm_le_norm_sub_add (s b x) (s b 0)
    have k2 := norm_le_norm_sub_add (s b x - s b 0) (R x)
    have k3 := R.le_opNorm x
    nlinarith
  have k1 := hζ (hVU z hz.1)
  rw [hb' _ d4 z hz.1 hz.2, show ζ z = 1 from hV1 hz.1, one_smul, ← hb x (hx.trans_le (min_le_left _ _)) z k1.1 hz.2, EndBundle.antiForm_eq (B.ev_mem_forms _).1 hz.2 hφ k1.2.1 k1.2.2.1]

end SFT

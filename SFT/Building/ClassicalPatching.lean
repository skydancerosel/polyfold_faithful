import SFT.Building.CoreEstimate
import SFT.Building.FilledCoreCoef

/-!
# Patching maps which are smooth in the classical sense

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4. On a fixed surface, where no parameter of a gluing occurs, the Cauchy–Riemann operator is a
smooth map between the spaces of one level.

* `SmoothFormAt`: near the point `y` of the surface the forms `f(x)`, `x` near `0` in a normed space, are the values of a map `N` which is `C^∞` in the classical sense.
* **`exists_contDiffOn_of_smoothFormAt`**: a map with this property at every point of the surface is `C^∞` on a ball around `0`.
* **`SmoothFormAt.of_chart`**: the property off the ends, if the value on `∂_s` in one holomorphic coordinate is a smooth function of finitely many parameters, of the values and of the derivative of a section which depends linearly on `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open EndSystem NodedSurface

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Classical smoothness near the point `y`**: for `x` near `0` and `z` near `y` the value of `f(x)` at `z` is that of `N(x)`, for a `C^∞` map `N` from a ball around `0` to the forms of the level `m`. -/
def SmoothFormAt (B : W.EndBundle F) (hℓ : 2 ≤ ℓ) (m : ℕ) (f : E → (B.sp ℓ hℓ) m) (y : X.S) : Prop :=
  ∃ U : Set X.S, IsOpen U ∧ y ∈ U ∧ ∃ (N : E → (B.sp ℓ hℓ) m) (ε : ℝ), 0 < ε ∧ ContDiffOn ℝ ∞ N (ball 0 ε) ∧ ∀ x ∈ ball (0 : E) ε, ∀ z ∈ U, B.ev hℓ m z (f x) = B.ev hℓ m z (N x)

variable {f : E → (B.sp ℓ hℓ) m} {y : X.S}

/-- A map which is smooth near `0` has the property at all points. -/
theorem SmoothFormAt.of_contDiffOn {ε : ℝ} (hε : 0 < ε) (h : ContDiffOn ℝ ∞ f (ball 0 ε)) (y : X.S) : SmoothFormAt B hℓ m f y := ⟨univ, isOpen_univ, mem_univ _, f, ε, hε, h, fun _ _ _ _ => rfl⟩

/-- **The patching theorem**: with a finite partition of unity `χ_i` one has `f = Σ_i χ_i N_i` near `0`, and the multiplication with `χ_i` is a bounded operator. -/
theorem exists_contDiffOn_of_smoothFormAt (h : ∀ y, SmoothFormAt B hℓ m f y) : ∃ ε > 0, ContDiffOn ℝ ∞ f (ball 0 ε) := by
  classical
  choose U hU hy N ε hε hN he using h
  obtain ⟨ι, _, a, χ, hχ⟩ := exists_patch W hU hy
  choose μ hμ using fun i => exists_fnForm (B := B) (hχ.smooth i) hℓ
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ i, r ≤ ε (a i) := by
    obtain ⟨M, hM⟩ := Finite.exists_le fun i => (ε (a i))⁻¹
    refine ⟨(max M 1)⁻¹, by positivity, fun i => ?_⟩
    rw [inv_le_comm₀ (by positivity) (hε _)]
    exact (hM i).trans (le_max_left _ _)
  have h1 : ContDiffOn ℝ ∞ (fun x => ∑ i, μ i m (N (a i) x)) (ball 0 r) := ContDiffOn.sum fun i _ => (μ i m).contDiff.comp_contDiffOn ((hN (a i)).mono (ball_subset_ball (hr' i)))
  refine ⟨r, hr, h1.congr fun x hx => EndBundle.ev_inj (B := B) fun z => ?_⟩
  have h2 : ∀ i, B.ev hℓ m z (μ i m (N (a i) x)) = χ i z • B.ev hℓ m z (f x) := fun i => by
    rw [hμ]
    by_cases hz : z ∈ U (a i)
    · rw [he (a i) x (ball_subset_ball (hr' i) hx) z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hχ.sub i h), zero_smul, zero_smul]
  rw [map_sum, Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_smul, hχ.sum, one_smul]

/-- **Smoothness near a point off the ends, from the values on `∂_s`** in one holomorphic coordinate `φ`: they are `G₀(p₀ + p, φ(z), ξ(z), Dξ(z))` with a smooth function `G₀`, where `(p, ξ) = R x`, and `R` is a bounded linear map. -/
theorem SmoothFormAt.of_chart {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {hB : B.IsMatched} (hyW : y ∉ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} (hφ : X.IsHolChart φ c) (hys : y ∈ φ.source) (h0 : φ y ≠ 0)
    {O : Set P} (hO : IsOpen O) {p₀ : P} (hO0 : p₀ ∈ O) {r : ℝ} (hr : 0 < r) {V : Set ℂ} (hV : IsOpen V) (hyV : φ y ∈ V) {G₀ : P × ℂ × F × (ℂ →L[ℝ] F) → F} (hG : ContDiffOn ℝ ∞ G₀ (O ×ˢ V ×ˢ ball 0 r ×ˢ univ))
    (R : E →L[ℝ] P × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) {U : Set X.S} (hU : IsOpen U) (hy : y ∈ U)
    (e : ∃ ε > 0, ∀ x : E, ‖x‖ < ε → ∀ z ∈ U, z ∉ W.pts →
      B.ev hℓ m z (f x) (X.ds φ z) = G₀ (p₀ + (R x).1, φ z, EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (R x).2, (X.d (fun z => EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (R x).2) z) ∘L (X.vec φ z : ℂ →L[ℝ] E2))) :
    SmoothFormAt B hℓ m f y := by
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
  let A : E → P × (W.sp F (ℓ + 1) hℓ') m := fun x => (p₀ + (R x).1, I (R x).2)
  have hA : ContDiff ℝ ∞ A := (contDiff_const.add R.contDiff.fst).prodMk (I.contDiff.comp R.contDiff.snd)
  -- the arguments are in the domain of the formula for small `x`
  have hs : ∀ᶠ x : E in 𝓝 0, p₀ + (R x).1 ∈ O ∧ M * ‖I (R x).2‖ < r / 2 := by
    have c1 : Continuous fun x : E => p₀ + (R x).1 := continuous_const.add R.continuous.fst
    have c2 : Continuous fun x : E => M * ‖I (R x).2‖ := continuous_const.mul (I.continuous.comp R.continuous.snd).norm
    refine (c1.continuousAt.eventually (hO.mem_nhds ?_)).and (c2.continuousAt.eventually (gt_mem_nhds ?_))
    · beta_reduce; rw [map_zero, Prod.fst_zero, add_zero]; exact hO0
    · beta_reduce; rw [map_zero, Prod.snd_zero, map_zero, norm_zero, mul_zero]; exact half_pos hr
  obtain ⟨ε, hε, he⟩ := e
  obtain ⟨ε', hε', hs⟩ := Metric.eventually_nhds_iff_ball.1 hs
  refine ⟨V' ∩ W.ptsᶜ, hV2.inter W.finite_pts.isClosed.isOpen_compl, ⟨hV3, hyW⟩, fun x => N m (A x), min ε ε', lt_min hε hε', ?_, fun x hx z hz => ?_⟩
  · exact (hN.contDiffOn m).comp hA.contDiffOn fun x hx => ⟨(hs x (ball_subset_ball (min_le_right _ _) hx)).1, mem_univ _⟩
  obtain ⟨k0, k1⟩ := hs x (ball_subset_ball (min_le_right _ _) hx)
  have k2 := hζ (hVU z hz.1)
  have k3 : ‖W.ev F hℓ' m z (I (R x).2)‖ ≤ r / 2 := (hM _ z).trans k1.le
  have k4 := hNv m _ k0 (I (R x).2) z hz.2 k3
  have k5 := he x ((mem_ball_zero_iff.1 hx).trans_le (min_le_left _ _)) z k2.1 hz.2
  refine Eq.trans ?_ k4.symm
  rw [show ζ z = 1 from hV1 hz.1, one_smul]
  refine Eq.trans ?_ (one_smul ℝ _).symm
  rw [← EndBundle.antiForm_eq (B.ev_mem_forms (f x)).1 hz.2 hφ k2.2.1 k2.2.2.1]
  exact congrArg (B.antiForm φ z) k5

end SFT

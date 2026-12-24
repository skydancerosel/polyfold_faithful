import SFT.Building.Building
import GWMemoir.General.SymplecticPoints

/-!
# Components of positive area: visible points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1 and §7: if `∫_C u*ω > 0` then there are points of the
component `C`, not special, at which `u` is an immersion transversal to the Reeb vector field, and whose image does not lie on
the periodic orbits. They are used to stabilize `C`.

* `IsPosAt j ω u z`: `ω(Tu v, Tu jv) > 0` for all `v ≠ 0` in `T_zS`. Then `Tu(z)` is injective (`IsPosAt.injective`), and its
  image is transversal to the Reeb vector field (`IsPosAt.transversal`).
  The condition is open: `IsPosAt.eventually`.
* `exists_isPosAt`: such points exist if the integral of `u*ω` over a set is positive.
* **`exists_regular_near_loops`**: near a point where `Tu` is injective there are points `y` such that `Tu` is injective on the
  whole fibre through `y`, and `u(y)` avoids finitely many points and countably many smooth curves. This is Sard's theorem;
  compare `GWMemoir.General.exists_regular_near`.
* **`IsBuilding.exists_visible`**: a component of positive area contains a non-empty open set of points as above.
* **`IsBuilding.exists_finite_fibre`**: near such a point there are points with finite fibre, all of whose points are not special.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

/-! ## 1. Points at which `u*ω` is positive -/

section Positive

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]

/-- `ω(Tu v, Tu jv) > 0` for all tangent vectors `v ≠ 0` at `z`. -/
def IsPosAt (j : AlmostComplexStructure E2 S) (om : Form E Q 2) (u : S → Q) (z : S) : Prop :=
  ∀ v : E2, v ≠ 0 → 0 < pullOm om u z v (j.J z v)

variable {j : AlmostComplexStructure E2 S} {om : Form E Q 2} {u : S → Q} {z : S}

omit [IsManifold 𝓘(ℝ, E2) ∞ S] in
theorem pullOm_dAt (a b : E2) : pullOm om u z a b = om (u z) ![(dAt u z : E2 →L[ℝ] E) a, (dAt u z : E2 →L[ℝ] E) b] :=
  twoL_apply (om (u z)) ((dAt u z : E2 →L[ℝ] E) a) ((dAt u z : E2 →L[ℝ] E) b)

theorem IsPosAt.injective (h : IsPosAt j om u z) : Injective (dAt u z : E2 →L[ℝ] E) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra h0
  have h1 := h v h0
  rw [pullOm_dAt, hv, ← twoL_apply, map_zero] at h1
  exact lt_irrefl _ h1

/-- `Tu(z)` meets the kernel of `ω` in `0`. -/
theorem IsPosAt.not_mem_ker (h : IsPosAt j om u z) {v : E2} (hv : v ≠ 0) :
    ¬ ∀ w, om (u z) ![(dAt u z : E2 →L[ℝ] E) v, w] = 0 := fun h0 => by
  have h1 := h v hv
  rw [pullOm_dAt] at h1
  exact h1.ne' (h0 _)

/-- **`Tu(z)` is transversal to the Reeb vector field.** -/
theorem IsPosAt.transversal [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
    (h : IsPosAt j H.om u z) {v : E2} {c : ℝ} (hv : (dAt u z : E2 →L[ℝ] E) v = c • H.reeb (u z)) : v = 0 := by
  by_contra h0
  refine h.not_mem_ker h0 fun w => ?_
  have h1 : twoL E (H.om (u z)) (H.reeb (u z)) w = 0 := (twoL_apply _ _ _).trans (H.om_reeb _ w)
  rw [← twoL_apply, hv, map_smul, _root_.smul_apply, h1, smul_zero]

/-- An alternating form on the plane with `B(a, Ja) > 0` for one vector is positive on all pairs `(v, Jv)`. -/
theorem alt_pos {B : E2 →L[ℝ] E2 →L[ℝ] ℝ} (hB : ∀ a, B a a = 0) {J : E2 →L[ℝ] E2} (hJ : ∀ v, J (J v) = -v) {a : E2}
    (ha : 0 < B a (J a)) {v : E2} (hv : v ≠ 0) : 0 < B v (J v) := by
  set c := B (areaE 0) (areaE 1) with hc
  have h10 : B (areaE 1) (areaE 0) = -c := by
    have := hB (areaE 0 + areaE 1)
    simp only [map_add, _root_.add_apply, hB] at this
    linarith
  have hBf : ∀ v w : E2, B v w = c * (v 0 * w 1 - v 1 * w 0) := fun v w => by
    conv_lhs => rw [area_decomp v, area_decomp w]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hB, h10, ← hc]
    ring
  set p := J (areaE 0) 0
  set s := J (areaE 0) 1
  set r := J (areaE 1) 0
  set t := J (areaE 1) 1
  have hJf : ∀ v : E2, J v 0 = v 0 * p + v 1 * r ∧ J v 1 = v 0 * s + v 1 * t := fun v => by
    have h1 : J v = v 0 • J (areaE 0) + v 1 • J (areaE 1) := by
      conv_lhs => rw [area_decomp v]
      rw [map_add, map_smul, map_smul]
    rw [h1]
    constructor <;> rfl
  have e00 : (areaE 0 : E2) 0 = 1 ∧ (areaE 0 : E2) 1 = 0 := by constructor <;> simp [areaE]
  have h1 : p * p + s * r = -1 := by
    have := congrArg (fun w : E2 => w 0) (hJ (areaE 0))
    simp only [(hJf (J (areaE 0))).1, PiLp.neg_apply, e00.1] at this
    exact this
  have h2 : p * s + s * t = 0 := by
    have := congrArg (fun w : E2 => w 1) (hJ (areaE 0))
    simp only [(hJf (J (areaE 0))).2, PiLp.neg_apply, e00.2, neg_zero] at this
    exact this
  have hs : s ≠ 0 := fun h => by rw [h] at h1; nlinarith [mul_self_nonneg p]
  have ht : t = -p := by
    have : s * (p + t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs
    · linarith
  have hq : ∀ v : E2, B v (J v) = c * (s * v 0 ^ 2 - 2 * p * (v 0 * v 1) - r * v 1 ^ 2) := fun v => by
    rw [hBf, (hJf v).1, (hJf v).2, ht]; ring
  have hsq : ∀ v : E2, s * (s * v 0 ^ 2 - 2 * p * (v 0 * v 1) - r * v 1 ^ 2) = (s * v 0 - p * v 1) ^ 2 + v 1 ^ 2 :=
    fun v => by linear_combination (-(v 1 ^ 2)) * h1
  have hpos : ∀ v : E2, v ≠ 0 → 0 < s * (s * v 0 ^ 2 - 2 * p * (v 0 * v 1) - r * v 1 ^ 2) := fun v hv => by
    rw [hsq]
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := fun h0 => hv (by ext i; fin_cases i <;> simp [h0, h1])
      have h5 := mul_ne_zero hs h0
      have h6 : 0 < (s * v 0) ^ 2 := by positivity
      rw [h1]; simpa using h6
    · positivity
  have ha0 : a ≠ 0 := fun h => by rw [h, map_zero, map_zero] at ha; exact lt_irrefl _ ha
  rw [hq] at ha ⊢
  have h3 := hpos a ha0
  have h4 := hpos v hv
  generalize (s * a 0 ^ 2 - 2 * p * (a 0 * a 1) - r * a 1 ^ 2) = x at ha h3
  generalize (s * v 0 ^ 2 - 2 * p * (v 0 * v 1) - r * v 1 ^ 2) = y at h4 ⊢
  rcases lt_or_gt_of_ne hs with h | h
  · have hx : x < 0 := by by_contra hx; nlinarith
    have hy : y < 0 := by by_contra hy; nlinarith
    have hc0 : c < 0 := by by_contra hc0; nlinarith
    exact mul_pos_of_neg_of_neg hc0 hy
  · have hx : 0 < x := by by_contra hx; nlinarith
    have hy : 0 < y := by by_contra hy; nlinarith
    have hc0 : 0 < c := by by_contra hc0; nlinarith
    exact mul_pos hc0 hy

theorem isPosAt_of_one {a : E2} (h : 0 < pullOm om u z a (j.J z a)) : IsPosAt j om u z := fun _ hv =>
  alt_pos (B := pullOm om u z) (fun _ => pullOm_self _) (J := j.J z) (DFunLike.congr_fun (j.sq z)) h hv

end Positive

section Density

variable {m : ℕ} {X : NodalSurface m} {om : Form E Q 2} {u : X.S → Q}

/-- The density in a chart is positive exactly where `u*ω` is. -/
theorem isPosAt_iff_dens {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    IsPosAt X.j om u (X.areaPt i y) ↔ 0 < X.areaDens i (pullOm om u) y := by
  set B := pullOm om u (X.areaPt i y) with hB
  have h1 : B (X.areaT i y (areaE 0)) (X.j.J (X.areaPt i y) (X.areaT i y (areaE 0))) =
      X.areaJ i y (areaE 0) 1 * B (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1)) := by
    rw [p1na_J_frame X hy, map_add, map_smul, map_smul, show B (X.areaT i y (areaE 0)) (X.areaT i y (areaE 0)) = 0 from
      pullOm_self _, smul_zero, zero_add, smul_eq_mul]
  constructor
  · intro h
    have h2 := h _ (p1na_areaT_ne X hy)
    rw [← hB, h1] at h2
    exact p1na_sign_mul_pos h2
  · intro h
    refine isPosAt_of_one (a := X.areaT i y (areaE 0)) ?_
    rw [← hB, h1]
    have h2 : 0 < (SignType.sign (X.areaJ i y (areaE 0) 1) : ℝ) * B (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1)) := h
    rcases lt_trichotomy (X.areaJ i y (areaE 0) 1) 0 with hc | hc | hc
    · rw [sign_neg hc] at h2
      simp only [SignType.coe_neg, SignType.coe_one] at h2
      nlinarith
    · rw [hc, sign_zero] at h2; simp at h2
    · rw [sign_pos hc] at h2
      simp only [SignType.coe_one, one_mul] at h2
      positivity

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The density of `u*ω` is continuous where `u` is `C¹`. -/
theorem continuousAt_density [T2Space Q] (hom : IsSmoothForm om) {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u (X.areaPt i y)) : ContinuousAt (X.areaDens i (pullOm om u)) y := by
  obtain ⟨V, f, M, hV, hqV, hf, -, hVf⟩ := exists_local_chart (E := E) hom (u (X.areaPt i y))
  set q := u (X.areaPt i y) with hq
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f := hf.of_le (by simp)
  set v : X.S → E := fun z => f (u z) with hv
  have hform : ∀ y', y' ∈ (extChartAt 𝓘(ℝ, E2) i).target → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u (X.areaPt i y') →
      u (X.areaPt i y') ∈ V → X.areaDens i (pullOm om u) y' = X.areaSgn i y' *
        twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q (u (X.areaPt i y'))))
          (fderiv ℝ (v ∘ X.areaPt i) y' (areaE 0)) (fderiv ℝ (v ∘ X.areaPt i) y' (areaE 1)) := by
    intro y' h1' h2' h3'
    have hvd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (X.areaPt i y') :=
      ((hf1 _).comp _ h2').mdifferentiableAt one_ne_zero
    rw [NodalSurface.areaDens, pullOm_chart q (h2'.mdifferentiableAt one_ne_zero) (hVf _ h3').1
      (h2'.continuousAt.eventually (hVf _ h3').2.1)]
    rw [← NodalSurface.fderiv_comp_areaPt h1' hvd, ← NodalSurface.fderiv_comp_areaPt h1' hvd]
    rfl
  have hc1 : ContDiffAt ℝ 1 (v ∘ X.areaPt i) y := NodalSurface.contDiffAt_comp_areaPt hy ((hf1 _).comp _ hu)
  have hc2 : ContinuousAt (fderiv ℝ (v ∘ X.areaPt i)) y := (hc1.fderiv_right (m := 0) (by simp)).continuousAt
  have hc0 : ContinuousAt (X.areaPt i) y := NodalSurface.continuousAt_areaPt hy
  have hc3 : ContinuousAt (fun y' => twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q (u (X.areaPt i y'))))) y := by
    refine (twoL E).continuous.continuousAt.comp ?_
    have hq := (hVf _ hqV).1
    refine ContinuousAt.comp (g := formChart om q) (hom.contDiffAt q (extChartAt_mem_target hq)).continuousAt ?_
    exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) q) (continuousAt_extChartAt' (by rwa [extChartAt_source]))
      (ContinuousAt.comp (g := u) hu.continuousAt hc0)
  have hc4 : ContinuousAt (X.areaSgn i) y :=
    (NodalSurface.continuousOn_areaSgn i).continuousAt ((isOpen_extChartAt_target i).mem_nhds hy)
  refine (hc4.mul ((hc3.clm_apply (hc2.clm_apply (continuousAt_const (y := areaE 0)))).clm_apply
    (hc2.clm_apply (continuousAt_const (y := areaE 1))))).congr ?_
  filter_upwards [(isOpen_extChartAt_target i).mem_nhds hy,
    hc0.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hu), (ContinuousAt.comp (g := u) hu.continuousAt hc0).eventually
      (hV.mem_nhds hqV)] with y' e1 e2 e3
  exact (hform y' e1 e2 e3).symm

/-- **Positivity of `u*ω` is an open condition.** -/
theorem IsPosAt.eventually [T2Space Q] (hom : IsSmoothForm om) {z : X.S} (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u z)
    (h : IsPosAt X.j om u z) : ∀ᶠ y in 𝓝 z, IsPosAt X.j om u y := by
  have hz := mem_extChartAt_target (I := 𝓘(ℝ, E2)) z
  have hpt : X.areaPt z (extChartAt 𝓘(ℝ, E2) z z) = z := extChartAt_to_inv z
  have h1 : 0 < X.areaDens z (pullOm om u) (extChartAt 𝓘(ℝ, E2) z z) :=
    (isPosAt_iff_dens hz).1 (by rw [hpt]; exact h)
  have h2 := (continuousAt_density (X := X) hom hz (by rw [hpt]; exact hu)).eventually (lt_mem_nhds h1)
  filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℝ, E2)) z).eventually h2, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) z]
    with y h3 h4
  have h5 := (isPosAt_iff_dens ((extChartAt 𝓘(ℝ, E2) z).map_source h4)).2 h3
  rwa [NodalSurface.areaPt_extChartAt h4] at h5

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- **If the integral of `u*ω` over `C` is positive then `u*ω` is positive at a point of `C`**, off a given finite set. -/
theorem exists_isPosAt {C N : Set X.S} (hN : N.Finite) (h : 0 < X.surfaceIntegral (C.indicator (pullOm om u))) :
    ∃ z ∈ C, z ∉ N ∧ IsPosAt X.j om u z := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : X.surfaceIntegral (C.indicator (pullOm om u)) = X.surfaceIntegral ((C \ N).indicator (pullOm om u)) :=
    surfaceIntegral_congr_finite hN fun x hx => by
      by_cases hC : x ∈ C
      · rw [indicator_of_mem hC, indicator_of_mem (show x ∈ C \ N from ⟨hC, hx⟩)]
      · rw [indicator_of_notMem hC, indicator_of_notMem fun h : x ∈ C \ N => hC h.1]
  obtain ⟨ρ, s, -, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  rw [h1, hsum] at h
  refine h.not_ge (Finset.sum_nonpos fun i _ => ?_)
  rw [NodalSurface.chartIntegral_eq_areaDens]
  refine setIntegral_nonpos (isOpen_extChartAt_target i).measurableSet fun y hy => ?_
  rw [show X.areaDens i (fun z => ρ i z • (C \ N).indicator (pullOm om u) z) y =
    ρ i (X.areaPt i y) * X.areaDens i ((C \ N).indicator (pullOm om u)) y by
      simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]; ring]
  refine mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg i _) ?_
  by_cases hz : X.areaPt i y ∈ C \ N
  · have h2 : X.areaDens i ((C \ N).indicator (pullOm om u)) y = X.areaDens i (pullOm om u) y := by
      simp only [NodalSurface.areaDens, indicator_of_mem hz]
    rw [h2]
    exact not_lt.1 fun h3 => hcon _ hz.1 hz.2 ((isPosAt_iff_dens hy).2 h3)
  · simp [NodalSurface.areaDens, indicator_of_notMem hz]

/-! ## 2. Regular values off finitely many curves -/

/-- **Sard's theorem for maps of a surface.** Let `u` be `C¹` off the finite set `P`, `z ∉ P`, and let `Tu(z)` be injective. In
every neighbourhood of `z` there is a point `y` such that `Tu` is injective at all points of the fibre through `y`, and `u(y)` is not in
`Z`, not a value of `u` on `P`, and not on the `C¹` curves `γ_i`. The values of `u` on `P` are arbitrary. -/
theorem exists_regular_near_loops {P : Set X.S} (hP : P.Finite)
    (hu : ∀ y ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) {z : X.S} (hz : z ∉ P)
    (hinj : Injective (dAt u z : E2 →L[ℝ] E)) {N : Set X.S} (hN : N ∈ 𝓝 z) {Z : Set Q} (hZ : Z.Finite)
    {ι : Type} [Countable ι] {γ : ι → ℝ → Q} (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (γ i)) :
    ∃ y ∈ N, y ∉ P ∧ u y ∉ Z ∪ u '' P ∧ (∀ i, u y ∉ range (γ i)) ∧
      ∀ y', u y' = u y → Injective (dAt u y' : E2 →L[ℝ] E) := by
  classical
  obtain ⟨κ, hκ, hzκ, hκ0, hκt, hκs⟩ := exists_centred_chart (E := E2) z
    (inter_mem hN (hP.isClosed.isOpen_compl.mem_nhds hz))
  set ψ := chartAt E (u z) with hψdef
  have hψ : IsSmoothChart E ψ := isSmoothChart_chartAt (V := E) (u z)
  have hzψ : u z ∈ ψ.source := mem_chart_source E (u z)
  have h0t : (0 : E2) ∈ κ.target := hκt ▸ mem_univ _
  have hs0 : κ.symm 0 = z := by rw [← hκ0, κ.left_inv hzκ]
  set f : E2 → E := fun y => ψ (u (κ.symm y)) with hf
  have hc : ContDiffAt ℝ 1 f 0 :=
    contDiffAt_reading hκ hψ h0t (hs0.symm ▸ hu z hz) (hs0.symm ▸ hzψ)
  have hi : Injective (fderiv ℝ f 0) := (injective_fderiv_reading hκ hψ h0t
    (hs0.symm ▸ (hu z hz).mdifferentiableAt one_ne_zero) (hs0.symm ▸ hzψ)).2 (hs0.symm ▸ hinj)
  -- a projection `p : E → ℝ²` with `p ∘ Df(0) = id`
  obtain ⟨p₀, hp₀⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ f 0 : E2 →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 hi)
  set p : E →L[ℝ] E2 := LinearMap.toContinuousLinearMap p₀ with hp
  have hpid : p.comp (fderiv ℝ f 0) = ContinuousLinearMap.id ℝ E2 :=
    ContinuousLinearMap.ext fun v => congrArg (fun T : E2 →ₗ[ℝ] E2 => T v) hp₀
  set π : Q → E2 := fun q => p (ψ q) with hπ
  -- the critical values of `π ∘ u` over the chart of `Q`, and the values of `π` on the curves
  obtain ⟨ρ, s, hsupp, h1, -⟩ := p1na_surfaceIntegral_eq_sum X
  set K : X.S → Set E2 := fun i => {v | v ∈ (extChartAt 𝓘(ℝ, E2) i).target ∧ X.areaPt i v ∉ P ∧
    u (X.areaPt i v) ∈ ψ.source ∧ ¬ Injective (dAt u (X.areaPt i v) : E2 →L[ℝ] E)} with hK
  set L : Set E2 := ⋃ i, (fun v : E2 => π (γ i (v 0))) '' {v | γ i (v 0) ∈ ψ.source} with hL
  set B : Set E2 := (⋃ i ∈ s, (fun v => π (u (X.areaPt i v))) '' K i) ∪ π '' (Z ∪ u '' P) ∪ L with hB
  have hL0 : volume L = 0 := by
    refine measure_iUnion_null fun i => ?_
    set pr : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2) with hpr
    have hd : ∀ v ∈ {v : E2 | γ i (v 0) ∈ ψ.source}, HasFDerivAt (fun v : E2 => π (γ i (v 0)))
        ((fderiv ℝ (fun t => π (γ i t)) (v 0)).comp pr) v := by
      intro v hv
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => π (γ i t)) (v 0) :=
        (p.differentiableAt.mdifferentiableAt).comp _ ((hψ.mdiff hv).comp _ ((hγ i _).mdifferentiableAt one_ne_zero))
      exact HasFDerivAt.comp v h2.differentiableAt.hasFDerivAt pr.hasFDerivAt
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun v hv => (hd v hv).hasFDerivWithinAt) fun v hv => ?_
    by_contra hdet
    have h3 := injective_of_det_ne_zero hdet (a₁ := areaE 1) (a₂ := 0) (by
      simp only [ContinuousLinearMap.comp_apply, map_zero]
      rw [show pr (areaE 1) = 0 by simp [hpr, areaE], map_zero])
    have h4 := congrArg (fun w : E2 => w 1) h3
    simp [areaE] at h4
  have hB0 : volume B = 0 := by
    refine measure_union_null (measure_union_null ((measure_biUnion_null_iff s.countable_toSet).2 fun i _ => ?_)
      (((hZ.union (hP.image u)).image π).measure_zero volume)) hL0
    have hd : ∀ v ∈ K i, HasFDerivAt (fun v => π (u (X.areaPt i v)))
        ((dAt (fun y => π (u y)) (X.areaPt i v) : E2 →L[ℝ] E2).comp (X.areaT i v)) v := by
      intro v hv
      have h1 := ((hψ.mdiff hv.2.2.1).comp _ ((hu _ hv.2.1).mdifferentiableAt one_ne_zero))
      exact NodalSurface.hasFDerivAt_comp_areaPt hv.1
        ((p.differentiableAt.mdifferentiableAt).comp _ h1)
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun v hv => (hd v hv).hasFDerivWithinAt) fun v hv => ?_
    by_contra hdet
    refine hv.2.2.2 fun a b hab => ?_
    have hsurj : Surjective (X.areaT i v) := fun w => ⟨_, (p1na_areaT_inv X hv.1 w).1⟩
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    have hum := (hu _ hv.2.1).mdifferentiableAt one_ne_zero
    have hch : (dAt (fun y => π (u y)) (X.areaPt i v) : E2 →L[ℝ] E2) =
        (dAt π (u (X.areaPt i v)) : E →L[ℝ] E2).comp (dAt u (X.areaPt i v) : E2 →L[ℝ] E) :=
      dAt_comp ((p.differentiableAt.mdifferentiableAt).comp _ (hψ.mdiff hv.2.2.1)) hum
    refine congrArg (X.areaT i v) (injective_of_det_ne_zero hdet ?_)
    rw [hch]
    simp only [ContinuousLinearMap.comp_apply, hab]
  -- the values of `π ∘ u` near `z` fill a neighbourhood
  have hst : HasStrictFDerivAt (fun y => p (f y)) (ContinuousLinearMap.id ℝ E2) 0 := by
    have := p.hasStrictFDerivAt.comp (0 : E2) (hc.hasStrictFDerivAt one_ne_zero)
    rwa [hpid] at this
  have hψs : ∀ᶠ y in 𝓝 (0 : E2), u (κ.symm y) ∈ ψ.source := by
    have h2 : ContinuousAt (fun y => u (κ.symm y)) 0 :=
      ContinuousAt.comp (g := u) (hs0.symm ▸ (hu z hz).continuousAt) (κ.continuousAt_symm h0t)
    exact h2.eventually (ψ.open_source.mem_nhds (by beta_reduce; rw [hs0]; exact hzψ))
  have himg : (fun y => p (f y)) '' {y | u (κ.symm y) ∈ ψ.source} ∈ 𝓝 (p (f 0)) := by
    rw [← hst.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 surjective_id)]
    exact image_mem_map hψs
  obtain ⟨w, ⟨y, hyψ, rfl⟩, hwB⟩ :
      ((fun y => p (f y)) '' {y | u (κ.symm y) ∈ ψ.source} \ B).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    exact (Measure.measure_pos_of_mem_nhds volume himg).ne' (measure_mono_null hne hB0)
  have hys : κ.symm y ∈ κ.source := κ.map_target (hκt ▸ mem_univ y)
  have hZP : u (κ.symm y) ∉ Z ∪ u '' P := fun h => hwB (Or.inl (Or.inr ⟨_, h, rfl⟩))
  refine ⟨κ.symm y, (hκs hys).1, (hκs hys).2, hZP, ?_, fun y' hy' => ?_⟩
  · rintro i ⟨t, ht⟩
    refine hwB (Or.inr (mem_iUnion.2 ⟨i, t • areaE 0, ?_, ?_⟩))
    · have : (t • areaE 0 : E2) 0 = t := by simp [areaE]
      simp only [Set.mem_ofPred_eq, this, ht]; exact hyψ
    · have : (t • areaE 0 : E2) 0 = t := by simp [areaE]
      simp only [this, ht]; rfl
  by_contra hni
  obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, ρ i y' ≠ 0 := by
    by_contra h
    push Not at h
    have := h1 y'
    rw [Finset.sum_eq_zero h] at this
    exact zero_ne_one this
  have hyi : y' ∈ (extChartAt 𝓘(ℝ, E2) i).source := hsupp i (subset_tsupport _ hne)
  have e := NodalSurface.areaPt_extChartAt (X := X) hyi
  refine hwB (Or.inl (Or.inl (mem_iUnion₂.2 ⟨i, hi, extChartAt 𝓘(ℝ, E2) i y',
    ⟨(extChartAt 𝓘(ℝ, E2) i).map_source hyi, ?_, ?_, ?_⟩, ?_⟩)))
  · rw [e]; exact fun hP' => hZP (Or.inr ⟨y', hP', hy'⟩)
  · rw [e, hy']; exact hyψ
  · rw [e]; exact hni
  · change π (u (X.areaPt i _)) = p (f y)
    rw [e, hy']

omit [FiniteDimensional ℝ E] in
/-- A point at which `Tu` is injective is isolated in its fibre. -/
theorem eventually_ne_of_injective {z : X.S} (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u z)
    (hinj : Injective (dAt u z : E2 →L[ℝ] E)) (q : Q) : ∀ᶠ y in 𝓝[≠] z, u y ≠ q := by
  obtain ⟨κ, hκ, hzκ, hκ0, hκt, -⟩ := exists_centred_chart (E := E2) z univ_mem
  have hψ : IsSmoothChart E (chartAt E (u z)) := isSmoothChart_chartAt (V := E) (u z)
  have hzψ : u z ∈ (chartAt E (u z)).source := mem_chart_source E (u z)
  have h0t : (0 : E2) ∈ κ.target := hκt ▸ mem_univ _
  have hs0 : κ.symm 0 = z := by rw [← hκ0, κ.left_inv hzκ]
  have hc := contDiffAt_reading hκ hψ h0t (hs0.symm ▸ hu) (hs0.symm ▸ hzψ)
  have hi := (injective_fderiv_reading hκ hψ h0t (hs0.symm ▸ hu.mdifferentiableAt one_ne_zero) (hs0.symm ▸ hzψ)).2
    (hs0.symm ▸ hinj)
  obtain ⟨C, -, hC⟩ := (fderiv ℝ (fun y => chartAt E (u z) (u (κ.symm y))) 0 : E2 →ₗ[ℝ] E).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hi)
  have h1 := (hc.differentiableAt one_ne_zero).hasFDerivAt.eventually_ne (c := chartAt E (u z) q) ⟨C, hC⟩
  have h2 : Tendsto κ (𝓝[≠] z) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (κ.continuousAt hzκ).tendsto
      rw [hκ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (κ.open_source.mem_nhds hzκ), self_mem_nhdsWithin] with y hy hne h
      exact hne (κ.injOn hy hzκ (h.trans hκ0.symm))
  filter_upwards [h2.eventually h1, nhdsWithin_le_nhds (κ.open_source.mem_nhds hzκ)] with y h3 h4 h5
  refine h3 ?_
  rw [κ.left_inv h4, h5]

end Density

/-! ## 3. Visible points of a building -/

theorem NodedSurface.IsHolChart.eventually_of_polar {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}
    (hφ : X.IsHolChart φ x) {p : X.S → Prop} (h : ∃ s : ℝ, ∀ q : ℝ × ℝ, s ≤ q.1 → p (X.polar φ q)) : ∀ᶠ y in 𝓝[≠] x, p y := by
  obtain ⟨s, hs⟩ := h
  have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), p (φ.symm w) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
      (Real.exp_pos (-2 * Real.pi * s)))] with w hw hwr
    rw [mem_ball_zero_iff] at hwr
    have := hs _ (areaPPre_fst_gt hw hwr).le
    rwa [NodedSurface.polar, expPolar_areaPPre hw] at this
  have hφt : Tendsto φ (𝓝[≠] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (φ.continuousAt hφ.1).tendsto
      rw [hφ.2.1] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ.1)] with y hy hys h0
      exact hy (φ.injOn hys hφ.1 (h0.trans hφ.2.1.symm))
  filter_upwards [hφt.eventually h1, nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ.1)] with y h2 h3
  rwa [φ.left_inv h3] at h2

namespace BuildingData

variable {n : ℕ} [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] {H : StableHamiltonian E Q n} {X : NodedSurface}
  {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

variable (B) in
/-- The union of the periodic orbits of the punctures, as subsets of `Q`. -/
def circles : Set Q := {q | ∃ z P, B.orbit z = some P ∧ ∃ γ ∈ P.1.reps, q ∈ range γ.1}

/-- The orbits are finitely many embedded circles. -/
theorem IsBuilding.exists_circles (h : B.IsBuilding k δ) : ∃ γ : B.punct → EmbeddedLoop E Q,
    (∀ z : B.punct, ∃ P, B.orbit z = some P ∧ γ z ∈ P.1.reps) ∧ B.circles = ⋃ z, range (γ z).1 := by
  have h1 : ∀ z : B.punct, ∃ γ : EmbeddedLoop E Q, ∃ P, B.orbit z = some P ∧ γ ∈ P.1.reps := fun z => by
    obtain ⟨P, hP⟩ := h.exists_orbit z.2
    obtain ⟨γ, hγ⟩ := P.1.reps_nonempty
    exact ⟨γ, P, hP, hγ⟩
  choose γ hγ using h1
  refine ⟨γ, hγ, ?_⟩
  ext q
  simp only [mem_iUnion]
  constructor
  · rintro ⟨z, P, hP, γ', hγ', t, rfl⟩
    have hz : z ∈ B.punct := by
      by_contra hz
      rw [(h.orbit_none z).2 hz] at hP; cases hP
    obtain ⟨P', hP', h2⟩ := hγ ⟨z, hz⟩
    obtain rfl : P = P' := by rw [hP] at hP'; exact Option.some_injective _ hP'
    obtain ⟨θ, rfl⟩ := exists_loopRot h2 hγ'
    exact ⟨⟨z, hz⟩, _, rfl⟩
  · rintro ⟨z, t, rfl⟩
    obtain ⟨P, hP, h2⟩ := hγ z
    exact ⟨z, P, hP, _, h2, _, rfl⟩

theorem IsBuilding.isCompact_circles (h : B.IsBuilding k δ) : IsCompact B.circles := by
  obtain ⟨γ, -, h2⟩ := h.exists_circles
  have := h.finite_punct.to_subtype
  rw [h2]
  exact isCompact_iUnion fun z => isCompact_range (γ z).2.continuous

/-- **`u` accumulates at a puncture on the orbit only.** -/
theorem IsBuilding.eventually_mem_punct [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) {z : X.S}
    (hz : z ∈ B.punct) {U : Set Q} (hU : IsOpen U) (hBU : B.circles ⊆ U) : ∀ᶠ y in 𝓝[≠] z, B.u y ∈ U := by
  have ha : ∀ᶠ y in 𝓝[≠] z, ContinuousAt B.a y ∧ ContinuousAt B.u y :=
    (h.eventually_punct z).mono fun y hy => h.continuousAt hy.1
  obtain ⟨P, hP⟩ := h.exists_orbit hz
  obtain ⟨ε, hε, he⟩ : ∃ ε, IsEndSign ε ∧ X.HasEnd k (δ (some P)) ε P.1 B.a B.u z := by
    rcases hz with hz | hz
    · exact ⟨1, Or.inl rfl, h.end_pos z hz P hP⟩
    · exact ⟨-1, Or.inr rfl, h.end_neg z hz P hP⟩
  obtain ⟨φ, hφ, c, γ, hγ, hr⟩ := he.exists_rep hε (hδ _) (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2)
  exact hφ.eventually_of_polar (hr.eventually_mem hk (W := fun _ => U) (hU.preimage continuous_snd) (fun _ => rfl)
    fun t => hBU ⟨z, P, hP, γ, hγ, _, rfl⟩)

/-- **Fibres over regular values off the orbits are finite.** -/
theorem IsBuilding.finite_fibre [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) {q : Q} (hq : q ∉ B.circles)
    (hreg : ∀ y, y ∉ B.punct → B.u y = q → y ∉ X.nodalPts ∧ Injective (dAt B.u y : E2 →L[ℝ] E)) :
    {y | y ∉ B.punct ∧ B.u y = q}.Finite := by
  have key : ∀ x : X.S, ∃ N ∈ 𝓝 x, ∀ y ∈ N, y ∉ B.punct → B.u y = q → y = x := by
    intro x
    have : Nonempty X.S := ⟨x⟩
    have h1 : ∀ᶠ y in 𝓝[≠] x, y ∉ B.punct → B.u y ≠ q := by
      by_cases hx : x ∈ B.punct
      · exact (h.eventually_mem_punct hk hδ hx isOpen_compl_singleton (subset_compl_singleton_iff.2 hq)).mono fun y hy _ => hy
      · by_cases hxq : B.u x = q
        · obtain ⟨h2, h3⟩ := hreg x hx hxq
          exact (eventually_ne_of_injective (X := X.conn) (h.contMDiffAt_u hk hx h2) h3 q).mono fun y hy _ => hy
        · exact nhdsWithin_le_nhds (((h.continuousAt hx).2.eventually_ne hxq).mono fun y hy _ => hy)
    refine ⟨_, eventually_nhdsWithin_iff.1 h1, fun y hy hyp hyq => ?_⟩
    by_contra hne
    exact hy hne hyp hyq
  choose N hN hN' using key
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover N fun x _ => hN x
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  rw [hN' x y hyx hy.1 hy.2]; exact hx

/-- **Components of positive area are visible.** If `A(C) > 0` there is a non-empty open set of points `z` of `C` which are
not special, at which `ω(Tu v, Tu jv) > 0` for all `v ≠ 0`, and for which `u(z)` lies neither on the periodic orbits of the punctures nor
among the values of `u` at the special points. By `IsPosAt.injective` and `IsPosAt.transversal`, `Tu(z)` has rank `2` and its image is
transversal to the Reeb vector field. -/
theorem IsBuilding.exists_visible [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) {x : X.S} (hx : 0 < B.area x) :
    ∃ U : Set X.S, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, z ∈ connectedComponent x ∧ z ∉ B.special ∧ IsPosAt X.j H.om B.u z ∧
      B.u z ∉ B.circles ∧ B.u z ∉ B.u '' B.special := by
  have : Nonempty X.S := ⟨x⟩
  have hC1 : ∀ y, y ∉ B.special → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 B.u y := fun y hy =>
    h.contMDiffAt_u hk (fun h => hy (punct_subset_special h)) fun h => hy (Or.inr h)
  obtain ⟨z, hzC, hzs, hzp⟩ := exists_isPosAt (X := X.conn) h.finite_special (show 0 < X.conn.surfaceIntegral _ from hx)
  set N : Set X.S := {y | y ∈ connectedComponent x ∧ y ∉ B.special ∧ IsPosAt X.j H.om B.u y} with hN
  have hNe : ∀ y ∈ N, N ∈ 𝓝 y := fun y hy => by
    filter_upwards [isOpen_connectedComponent.mem_nhds hy.1, h.finite_special.isClosed.isOpen_compl.mem_nhds hy.2.1,
      IsPosAt.eventually (X := X.conn) H.smooth_om (hC1 y hy.2.1) hy.2.2] with y' h1 h2 h3 using ⟨h1, h2, h3⟩
  have hNo : IsOpen N := isOpen_iff_mem_nhds.2 hNe
  obtain ⟨γ, -, hγ⟩ := h.exists_circles
  have := h.finite_punct.to_subtype
  obtain ⟨y, hyN, -, hy1, hy2, -⟩ := exists_regular_near_loops (X := X.conn) h.finite_special (u := B.u) hC1 hzs hzp.injective
    (hNe z ⟨hzC, hzs, hzp⟩) (Set.finite_empty (α := Q)) (ι := B.punct) (γ := fun i t => (γ i).1 (t : AddCircle (1 : ℝ)))
    fun i => (γ i).2.smooth.of_le (by simp)
  have hyc : B.u y ∉ B.circles := by
    rw [hγ, mem_iUnion]
    rintro ⟨i, t, ht⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact hy2 i ⟨t, ht⟩
  have hF : IsClosed (B.circles ∪ B.u '' B.special) :=
    h.isCompact_circles.isClosed.union (h.finite_special.image _).isClosed
  have hco : ContinuousOn B.u N := fun y hy => (hC1 y hy.2.1).continuousAt.continuousWithinAt
  refine ⟨N ∩ B.u ⁻¹' (B.circles ∪ B.u '' B.special)ᶜ, hco.isOpen_inter_preimage hNo hF.isOpen_compl, ⟨y, hyN, ?_⟩, ?_⟩
  · rintro (h1 | h1)
    · exact hyc h1
    · exact hy1 (Or.inr h1)
  · exact fun z hz => ⟨hz.1.1, hz.1.2.1, hz.1.2.2, fun h1 => hz.2 (Or.inl h1), fun h1 => hz.2 (Or.inr h1)⟩

/-- **Points with finite fibre.** Near every point `z`, not special, with `Tu(z)` injective there is a point `y` with `u(y)` not in the
finite set `Z`, such that the fibre through `y` is finite and contains no special point. -/
theorem IsBuilding.exists_finite_fibre [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) {z : X.S}
    (hz : z ∉ B.special) (hinj : Injective (dAt B.u z : E2 →L[ℝ] E)) {N : Set X.S} (hN : N ∈ 𝓝 z) {Z : Set Q}
    (hZ : Z.Finite) : ∃ y ∈ N, y ∉ B.special ∧ B.u y ∉ Z ∧ B.u y ∉ B.u '' B.special ∧ B.u y ∉ B.circles ∧
      {y' | y' ∉ B.punct ∧ B.u y' = B.u y}.Finite := by
  have : Nonempty X.S := ⟨z⟩
  have hC1 : ∀ y, y ∉ B.special → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 B.u y := fun y hy =>
    h.contMDiffAt_u hk (fun h => hy (punct_subset_special h)) fun h => hy (Or.inr h)
  obtain ⟨γ, -, hγ⟩ := h.exists_circles
  have := h.finite_punct.to_subtype
  obtain ⟨y, hyN, hys, hy1, hy2, hy3⟩ := exists_regular_near_loops (X := X.conn) h.finite_special (u := B.u) hC1 hz hinj hN hZ
    (ι := B.punct) (γ := fun i t => (γ i).1 (t : AddCircle (1 : ℝ))) fun i => (γ i).2.smooth.of_le (by simp)
  have hyc : B.u y ∉ B.circles := by
    rw [hγ, mem_iUnion]
    rintro ⟨i, t, ht⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact hy2 i ⟨t, ht⟩
  refine ⟨y, hyN, hys, fun h1 => hy1 (Or.inl h1), fun h1 => hy1 (Or.inr h1), hyc, h.finite_fibre hk hδ hyc fun y' hy' hq => ?_⟩
  exact ⟨fun hn => hy1 (Or.inr ⟨y', Or.inr hn, hq⟩), hy3 y' hq⟩

end BuildingData

end SFT

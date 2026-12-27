import SFT.Building.NeckAction
import SFT.Building.NeckOscillation
import SFT.Building.EndRate

/-!
# Holomorphic cylinders which converge on finite parts

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 5.4 and 10.2; HWZ, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002).

`J̃`-holomorphic cylinders `(a_n, u_n)` on `(0, l_n)`, `l_n → ∞` or `l_n = ∞`, converge locally to a half-cylinder `(a, u)`, after translations by `s_n`.

* `CylLim`: the local convergence; `CylLim.uniform_a`, `CylLim.uniform_u`, `CylLim.tendsto_ds`: it is uniform on circles, and the derivative `∂_s a_n` converges.
* **`CylLim.exists_near_end`**, **`CylLim.exists_near_neck`**: if `(a, u)` is asymptotic to an orbit and the `u_n` stay near the orbit away from the ends, then the `(a_n, u_n)` are near trivial cylinders, uniformly in `n`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler SFT.Fredholm

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

variable {ι : Type} {𝒰 : Ultrafilter ι}

/-- **Uniform convergence on compact sets** from the convergence along sequences of points. -/
theorem eventually_dist_lt_of_seq {T R : Type} [TopologicalSpace T] [Nonempty T] [PseudoMetricSpace R] {f : ι → T → R} {g : T → R} {K : Set T} (hK : IsCompact K) (hg : ContinuousOn g K)
    (h : ∀ p ∈ K, ∀ ζ : ι → T, Tendsto ζ 𝒰 (𝓝 p) → Tendsto (fun n => f n (ζ n)) 𝒰 (𝓝 (g p))) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in 𝒰, ∀ y ∈ K, dist (f n y) (g y) < ε := by
  refine eventually_forall_of_section (A := fun _ => K) fun t ht => ?_
  obtain ⟨p, hp, hp'⟩ := hK.ultrafilter_le_nhds (𝒰.map t) (le_principal_iff.2 ht)
  have hp' : Tendsto t 𝒰 (𝓝 p) := hp'
  have h1 := h p hp t hp'
  have h2 : Tendsto (fun n => g (t n)) 𝒰 (𝓝 (g p)) := (hg p hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp', ht⟩)
  have h3 := h1.dist h2
  rw [dist_self] at h3
  exact h3.eventually (gt_mem_nhds hε)

/-- The points with values in an open set. -/
theorem eventually_mem_of_seq {T R : Type} [TopologicalSpace T] [Nonempty T] [TopologicalSpace R] {f : ι → T → R} {g : T → R} {K : Set T} (hK : IsCompact K) {U : Set R} (hU : IsOpen U) (hg : ∀ p ∈ K, g p ∈ U)
    (h : ∀ p ∈ K, ∀ ζ : ι → T, Tendsto ζ 𝒰 (𝓝 p) → Tendsto (fun n => f n (ζ n)) 𝒰 (𝓝 (g p))) : ∀ᶠ n in 𝒰, ∀ y ∈ K, f n y ∈ U := by
  refine eventually_forall_of_section (A := fun _ => K) fun t ht => ?_
  obtain ⟨p, hp, hp'⟩ := hK.ultrafilter_le_nhds (𝒰.map t) (le_principal_iff.2 ht)
  exact (h p hp t hp').eventually (hU.mem_nhds (hg p hp))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **Local convergence of cylinders** to a half-cylinder. -/
structure CylLim (𝒰 : Ultrafilter ι) (J : H.CompatibleJ) (an : ι → ℝ × ℝ → ℝ) (un : ι → ℝ × ℝ → Q) (σ : ι → ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) : Prop where
  lim_a : ∀ p : ℝ × ℝ, 0 < p.1 → ∀ ζ : ι → ℝ × ℝ, Tendsto ζ 𝒰 (𝓝 p) → Tendsto (fun i => an i (ζ i) - σ i) 𝒰 (𝓝 (a p))
  lim_u : ∀ p : ℝ × ℝ, 0 < p.1 → ∀ ζ : ι → ℝ × ℝ, Tendsto ζ 𝒰 (𝓝 p) → Tendsto (fun i => un i (ζ i)) 𝒰 (𝓝 (u p))
  hol : IsJCyl J (Ioi 0) a u
  hol_n : ∀ S : ℝ, ∀ᶠ i in 𝒰, IsJCyl J (Ioo 0 S) (an i) (un i)

/-- A pointwise bound gives a bound of the integral over a circle. -/
private theorem circle_le {f : ℝ → ℝ} {L : ℝ} (h : ∀ t, |f t| ≤ L) (τ : ℝ) : ∫ t in τ..τ + 1, |f t| ≤ L := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := τ + 1) (f := fun t => |f t|) (C := L) fun t _ => by rw [Real.norm_eq_abs, abs_abs]; exact h t
  rw [add_sub_cancel_left, abs_one, mul_one] at h1
  exact (le_abs_self _).trans h1

namespace CylLim

variable {an : ι → ℝ × ℝ → ℝ} {un : ι → ℝ × ℝ → Q} {σ : ι → ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (C : CylLim 𝒰 J an un σ a u)
include C

theorem pos_mem {S : ℝ} (hS : 0 < S) {p : ℝ × ℝ} (hp : p.1 ∈ Icc S S) : 0 < p.1 := hS.trans_le hp.1

theorem reduce {f : ℝ × ℝ → Prop} (hf : ∀ s t, f (s, t + 1) ↔ f (s, t)) {s : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, f (s, t)) (t : ℝ) : f (s, t) := by
  have h1 : Function.Periodic (fun t => f (s, t)) 1 := fun t => propext (hf s t)
  have h2 : f (s, t - ⌊t⌋ * 1) = f (s, t) := h1.sub_int_mul_eq ⌊t⌋
  rw [← h2, mul_one]
  exact h _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

theorem uniform_a {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in 𝒰, ∀ t, |an i (s, t) - σ i - a (s, t)| ≤ ε := by
  have hK : IsCompact ({s} ×ˢ Icc (0 : ℝ) 1) := isCompact_singleton.prod isCompact_Icc
  have h1 := eventually_dist_lt_of_seq (𝒰 := 𝒰) (f := fun i p => an i p - σ i) (g := a) hK (fun p hp => ((C.hol.smooth_a.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨by rw [show p.1 = s from hp.1]; exact hs, mem_univ _⟩)).continuousAt).continuousWithinAt)
    (fun p hp ζ h => C.lim_a p (by rw [show p.1 = s from hp.1]; exact hs) ζ h) hε
  filter_upwards [h1, C.hol_n (s + 1)] with i h2 h3 t
  refine C.reduce (f := fun p => |an i p - σ i - a p| ≤ ε) (fun s t => by simp only [h3.per_a, C.hol.per_a]) (fun t ht => ?_) t
  have := h2 (s, t) ⟨rfl, ht⟩
  rw [Real.dist_eq] at this; exact this.le

theorem uniform_u {N : ℕ} {Φ : Q → RN N} (hΦ : Continuous Φ) {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in 𝒰, ∀ t, ‖Φ (un i (s, t)) - Φ (u (s, t))‖ ≤ ε := by
  have hK : IsCompact ({s} ×ˢ Icc (0 : ℝ) 1) := isCompact_singleton.prod isCompact_Icc
  have h1 := eventually_dist_lt_of_seq (𝒰 := 𝒰) (f := fun i p => Φ (un i p)) (g := fun p => Φ (u p)) hK (fun p hp => (hΦ.continuousAt.comp ((C.hol.smooth_u.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨by rw [show p.1 = s from hp.1]; exact hs, mem_univ _⟩)).continuousAt)).continuousWithinAt)
    (fun p hp ζ h => (hΦ.tendsto _).comp (C.lim_u p (by rw [show p.1 = s from hp.1]; exact hs) ζ h)) hε
  filter_upwards [h1, C.hol_n (s + 1)] with i h2 h3 t
  refine C.reduce (f := fun p => ‖Φ (un i p) - Φ (u p)‖ ≤ ε) (fun s t => by simp only [h3.per_u, C.hol.per_u]) (fun t ht => ?_) t
  have := h2 (s, t) ⟨rfl, ht⟩
  rw [dist_eq_norm] at this; exact this.le

/-- **The derivatives `∂_s a_n` converge.** -/
theorem tendsto_ds {p : ℝ × ℝ} (hp : 0 < p.1) {ζ : ι → ℝ × ℝ} (hζ : Tendsto ζ 𝒰 (𝓝 p)) : Tendsto (fun i => fderiv ℝ (an i) (ζ i) (1, 0)) 𝒰 (𝓝 (fderiv ℝ a p (1, 0))) := by
  set q₀ := u p with hq₀
  set T := (extChartAt 𝓘(ℝ, E) q₀).target with hT
  let L : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
  let M : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hLM : ∀ x, L (M x) = x := fun x => Complex.equivRealProdCLM.apply_symm_apply x
  have hL1 : L 1 = (1, 0) := rfl
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have huc : ∀ x : ℝ × ℝ, 0 < x.1 → ContinuousAt u x := fun x hx => (C.hol.smooth_u.contMDiffAt (hO.mem_nhds ⟨hx, mem_univ _⟩)).continuousAt
  have hsrc : IsOpen (chartAt E q₀).source := (chartAt E q₀).open_source
  -- a disc
  have hev : ∀ᶠ z in 𝓝 (M p), 0 < (L z).1 ∧ u (L z) ∈ (chartAt E q₀).source := by
    have h1 : Tendsto L (𝓝 (M p)) (𝓝 p) := by have := L.continuous.tendsto (M p); rwa [hLM] at this
    exact (h1.eventually ((isOpen_Ioi.preimage continuous_fst).mem_nhds hp)).and (h1.eventually ((huc p hp).eventually (hsrc.mem_nhds (mem_chart_source E q₀))))
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  have hK : IsCompact (closedBall (M p) R) := isCompact_closedBall _ _
  have hmem := eventually_mem_of_seq (𝒰 := 𝒰) (f := fun i z => un i (L z)) (g := fun z => u (L z)) hK hsrc (fun z hz => (hsub hz).2) fun z hz ξ hξ => C.lim_u _ (hsub hz).1 _ ((L.continuous.tendsto z).comp hξ)
  set S := p.1 + R + 1 with hS
  have hre : ∀ z ∈ closedBall (M p) R, z.re < S := fun z hz => by
    have h1 := (Complex.abs_re_le_norm (z - M p)).trans (mem_closedBall_iff_norm.1 hz)
    have h2 : (M p).re = p.1 := rfl
    rw [Complex.sub_re, h2] at h1
    have := (abs_le.1 h1).2; linarith
  set f : ι → ℂ → ℝ × E := fun i z => (an i (z.re, z.im), extChartAt 𝓘(ℝ, E) q₀ (un i (z.re, z.im))) - (σ i, 0) with hf
  set g : ℂ → ℝ × E := fun z => (a (z.re, z.im), extChartAt 𝓘(ℝ, E) q₀ (u (z.re, z.im))) with hg
  have hfc : ∀ᶠ i in (𝒰 : Filter ι), IsLocalCurve (fun w : ℝ × E => cylChart J.Jtilde q₀ w.2) (ball (M p) R) (f i) := by
    filter_upwards [hmem, C.hol_n S] with i h1 h2
    exact isLocalCurve_sub (K := cylChart J.Jtilde q₀) isOpen_ball (h2.chartCurve_of isOpen_Ioo (fun z hz => ⟨(hsub (ball_subset_closedBall hz)).1, hre z (ball_subset_closedBall hz)⟩) fun z hz => h1 z (ball_subset_closedBall hz)) _
  have hgc : IsLocalCurve (fun w : ℝ × E => cylChart J.Jtilde q₀ w.2) (ball (M p) R) g :=
    C.hol.chartCurve_of isOpen_Ioi (fun z hz => (hsub (ball_subset_closedBall hz)).1) fun z hz => (hsub (ball_subset_closedBall hz)).2
  have hgat : ∀ z ∈ closedBall (M p) R, ContinuousAt g z := fun z hz => by
    have h1 : ContinuousAt (fun z : ℂ => L z) z := L.continuous.continuousAt
    have h2 : ContinuousAt a (L z) := (C.hol.smooth_a.contDiffAt (hO.mem_nhds ⟨(hsub hz).1, mem_univ _⟩)).continuousAt
    have h3 : ContinuousAt (extChartAt 𝓘(ℝ, E) q₀) (u (L z)) := continuousAt_extChartAt' (by rw [extChartAt_source]; exact (hsub hz).2)
    exact (h2.comp h1).prodMk (ContinuousAt.comp (f := fun z => u (L z)) h3 ((huc _ (hsub hz).1).comp h1))
  have hseq : ∀ z ∈ closedBall (M p) R, ∀ ξ : ι → ℂ, Tendsto ξ 𝒰 (𝓝 z) → Tendsto (fun i => f i (ξ i)) 𝒰 (𝓝 (g z)) := fun z hz ξ hξ => by
    have h1 := C.lim_a (L z) (hsub hz).1 _ ((L.continuous.tendsto z).comp hξ)
    have h3 : ContinuousAt (extChartAt 𝓘(ℝ, E) q₀) (u (L z)) := continuousAt_extChartAt' (by rw [extChartAt_source]; exact (hsub hz).2)
    have h2 := h3.tendsto.comp (C.lim_u (L z) (hsub hz).1 _ ((L.continuous.tendsto z).comp hξ))
    refine (h1.prodMk_nhds h2).congr fun i => ?_
    rw [hf]; exact Prod.ext rfl (sub_zero _).symm
  have hprod : ∀ z ∈ ball (M p) R, Tendsto (fun x : ι × ℂ => f x.1 x.2) ((𝒰 : Filter ι) ×ˢ 𝓝 z) (𝓝 (g z)) := fun z hz => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := eventually_dist_lt_of_seq (𝒰 := 𝒰) hK (fun z hz => (hgat z hz).continuousWithinAt) hseq (half_pos hε)
    have h2 : ∀ᶠ y in 𝓝 z, dist (g y) (g z) < ε / 2 ∧ y ∈ ball (M p) R := ((hgat z (ball_subset_closedBall hz)).eventually (ball_mem_nhds _ (half_pos hε))).and (isOpen_ball.mem_nhds hz)
    filter_upwards [h1.prod_mk h2] with x hx
    have := dist_triangle (f x.1 x.2) (g x.2) (g z)
    have := hx.1 x.2 (ball_subset_closedBall hx.2.2)
    linarith [hx.2.1]
  have hTo : IsOpen T := isOpen_extChartAt_target _
  have hJ := pointJetConv_of_local (Jc := fun w : ℝ × E => cylChart J.Jtilde q₀ w.2) (W := (univ : Set ℝ) ×ˢ T) ((J.toCylJ.smooth q₀).comp contDiffOn_snd fun w hw => hw.2) (isOpen_univ.prod hTo)
    (fun w hw v => cylChart_sq J.toCylJ.sq hw.2 v) hR hfc hgc ⟨mem_univ _, by
      have h1 := (hsub (mem_closedBall_self hR.le)).2
      rw [← extChartAt_source 𝓘(ℝ, E)] at h1
      exact (extChartAt 𝓘(ℝ, E) q₀).map_source h1⟩ hprod
  have h1 := (hJ.tendsto 1 le_top).comp (tendsto_id.prodMk ((M.continuous.tendsto p).comp hζ))
  have h2 : Tendsto (fun i => (fderiv ℝ (f i) (M (ζ i)) 1).1) 𝒰 (𝓝 (fderiv ℝ g (M p) 1).1) := by
    have h3 := (continuous_fst.tendsto _).comp (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℂ) (ℝ × E) fun _ => 1).continuous.tendsto _).comp h1)
    simpa [Function.comp_def, iteratedFDeriv_one_apply] using h3
  -- the first components
  have hfst : ∀ (F : ℂ → ℝ × E) (b : ℝ × ℝ → ℝ) (c : ℝ) (z : ℂ), DifferentiableAt ℝ F z → DifferentiableAt ℝ b (L z) → (∀ z, (F z).1 = b (L z) - c) → (fderiv ℝ F z 1).1 = fderiv ℝ b (L z) (1, 0) := fun F b c z hF hb h => by
    have h3 := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp z hF.hasFDerivAt
    have h4 : HasFDerivAt (fun z => b (L z) - c) ((fderiv ℝ b (L z)).comp L) z := (hb.hasFDerivAt.comp z L.hasFDerivAt).sub_const c
    have h5 : ((ContinuousLinearMap.fst ℝ ℝ E : ℝ × E → ℝ) ∘ F) = fun z => b (L z) - c := funext h
    rw [h5] at h3
    exact congrArg (fun K : ℂ →L[ℝ] ℝ => K 1) (h3.unique h4)
  have hzn : ∀ᶠ i in 𝒰, M (ζ i) ∈ ball (M p) R := ((M.continuous.tendsto p).comp hζ).eventually (ball_mem_nhds _ hR)
  have e0 : (fderiv ℝ g (M p) 1).1 = fderiv ℝ a p (1, 0) := by
    have := hfst g a 0 (M p) ((hgc.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).differentiableAt (by simp)) (by rw [hLM]; exact (C.hol.smooth_a.contDiffAt (hO.mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt (by simp)) fun z => (sub_zero _).symm
    rwa [hLM] at this
  rw [← e0]
  refine h2.congr' ?_
  filter_upwards [hfc, hzn, C.hol_n S] with i h1 h2 h3
  have h4 := hfst (f i) (an i) (σ i) (M (ζ i)) ((h1.smooth.contDiffAt (isOpen_ball.mem_nhds h2)).differentiableAt (by simp))
    ((h3.smooth_a.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨(hsub (ball_subset_closedBall h2)).1, hre _ (ball_subset_closedBall h2)⟩, mem_univ _⟩)).differentiableAt (by simp)) fun z => rfl
  rwa [hLM] at h4

theorem uniform_ds {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in 𝒰, ∀ t, |fderiv ℝ (an i) (s, t) (1, 0) - fderiv ℝ a (s, t) (1, 0)| ≤ ε := by
  have hK : IsCompact ({s} ×ˢ Icc (0 : ℝ) 1) := isCompact_singleton.prod isCompact_Icc
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have h1 := eventually_dist_lt_of_seq (𝒰 := 𝒰) (f := fun i p => fderiv ℝ (an i) p (1, 0)) (g := fun p => fderiv ℝ a p (1, 0)) hK (fun p hp => by
      have h0 : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨by rw [show p.1 = s from hp.1]; exact hs, mem_univ _⟩
      have h1 := (C.hol.smooth_a.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds h0)
      exact (h1.clm_apply continuousAt_const).continuousWithinAt)
    (fun p hp ζ h => C.tendsto_ds (by rw [show p.1 = s from hp.1]; exact hs) h) hε
  have hper : ∀ (b : ℝ × ℝ → ℝ), (∀ s t, b (s, t + 1) = b (s, t)) → ∀ s t, fderiv ℝ b (s, t + 1) = fderiv ℝ b (s, t) := fun b hb s t => by
    have h2 : ∀ p : ℝ × ℝ, b (p + (0, 1)) = b p := fun p => by
      have h2 : p + (0, 1) = (p.1, p.2 + 1) := by ext <;> simp
      rw [h2, hb]
    have h3 : ((s, t) + (0, 1) : ℝ × ℝ) = (s, t + 1) := by ext <;> simp
    rw [← h3, ← fderiv_comp_add_right]; exact congrArg (fun f => fderiv ℝ f (s, t)) (funext h2)
  filter_upwards [h1, C.hol_n (s + 1)] with i h2 h3 t
  refine C.reduce (f := fun p => |fderiv ℝ (an i) p (1, 0) - fderiv ℝ a p (1, 0)| ≤ ε) (fun s t => by simp only [hper _ h3.per_a, hper _ C.hol.per_a]) (fun t ht => ?_) t
  have := h2 (s, t) ⟨rfl, ht⟩
  rw [Real.dist_eq] at this; exact this.le

/-! ## 2. Cylinders near an orbit -/

variable [T2Space Q] [CompactSpace Q] {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} {b : Bool} {N : ℕ} {Φ : Q → RN N}

/-- The loops at a large depth. -/
theorem exists_loop (hE : EndLimit b P γ.1 a u) (hΦ : IsProperEmbedding E Φ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ S : ℝ, 0 < S ∧ ∀ s, S ≤ s → ∀ᶠ i in 𝒰, ∀ t : ℝ, ‖Φ (un i (s, t)) - Φ (γ.1 ((sgn b * P.k * (t + 0) : ℝ) : S¹))‖ ≤ ρ := by
  obtain ⟨S, hS⟩ := hE.exists_near hΦ.contMDiff (half_pos hρ)
  refine ⟨max 1 S, lt_max_of_lt_left one_pos, fun s hs => ?_⟩
  filter_upwards [C.uniform_u hΦ.contMDiff.continuous (one_pos.trans_le ((le_max_left _ _).trans hs)) (half_pos hρ)] with i hi t
  have h1 := hS s ((le_max_right _ _).trans hs) t
  rw [add_zero]
  calc _ = ‖(Φ (un i (s, t)) - Φ (u (s, t))) + (Φ (u (s, t)) - Φ (γ.1 ((sgn b * P.k * t : ℝ) : S¹)))‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by linarith [hi t])

/-- The derivatives at a large depth. -/
theorem exists_ds (hE : EndLimit b P γ.1 a u) (hΦ : IsProperEmbedding E Φ) : ∃ L S : ℝ, 0 < S ∧ ∀ s, S ≤ s → ∀ᶠ i in 𝒰, ∀ t : ℝ, |fderiv ℝ (an i) (s, t) (1, 0)| ≤ L := by
  obtain ⟨L, S, hS⟩ := hE.exists_ds_bound C.hol hΦ
  refine ⟨L + 1, max 1 S, lt_max_of_lt_left one_pos, fun s hs => ?_⟩
  filter_upwards [C.uniform_ds (one_pos.trans_le ((le_max_left _ _).trans hs)) one_pos] with i hi t
  have h1 := hS s ((le_max_right _ _).trans hs) t
  have h2 := abs_sub_abs_le_abs_sub (fderiv ℝ (an i) (s, t) (1, 0)) (fderiv ℝ a (s, t) (1, 0))
  linarith [hi t]

/-- **Half-cylinders near an orbit.** -/
theorem exists_near_end (hn : 2 ≤ n) (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (hE : EndLimit b P γ.1 a u) (hΦ : IsProperEmbedding E Φ) {A L₀ : ℝ} (hJ : ∀ᶠ i in 𝒰, IsJCyl J (Ioi 0) (an i) (un i))
    (hA : ∀ᶠ i in 𝒰, ∀ s₁ s₂ τ, 0 < s₁ → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H (un i) q ≤ A) (hr : ∀ᶠ i in 𝒰, ∃ᶠ s₁ in atTop, ∀ t : ℝ, |fderiv ℝ (an i) (s₁, t) (1, 0)| ≤ L₀)
    (hd : ∀ U : Set Q, IsOpen U → (∀ t, γ.1 t ∈ U) → ∃ S : ℝ, ∀ᶠ i in 𝒰, ∀ p : ℝ × ℝ, S ≤ p.1 → un i p ∈ U) :
    ∃ B, 0 ≤ B ∧ ∀ ρ, 0 < ρ → ∃ S : ℝ, 0 < S ∧ ∀ᶠ i in 𝒰, NearCyl J P Φ γ.1 b B ρ (Ioi S) (an i) (un i) := by
  obtain ⟨L₁, S₁, hS₁, h1⟩ := C.exists_ds hE hΦ
  obtain ⟨B, hB, ρ₁, hρ₁, h2⟩ := exists_nearCyl J hn hP hγ hΦ.contMDiff hΦ.injective (max A (max L₀ L₁))
  refine ⟨B, hB, fun ρ hρ => ?_⟩
  obtain ⟨U, hU, hγU, ℓ, hℓ, -, h3⟩ := h2 ρ hρ
  obtain ⟨S₂, h4⟩ := hd U hU hγU
  obtain ⟨S₃, hS₃, h5⟩ := C.exists_loop hE hΦ hρ₁
  set S := max S₁ (max S₂ S₃) with hS
  have s1 : S₁ ≤ S := le_max_left _ _
  have s2 : S₂ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have s3 : S₃ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have s0 : 0 < S := hS₁.trans_le s1
  refine ⟨S + ℓ, by positivity, ?_⟩
  filter_upwards [hJ, hA, hr, h1 S s1, h4, h5 (S + ℓ) (by linarith)] with i a1 a2 a3 a4 a5 a6
  exact h3 b (Ioi 0) _ _ S isOpen_Ioi a1 (fun s hs => s0.trans_le hs) (fun s hs t => a5 (s, t) (s2.trans hs)) (fun s₁ τ => (a2 _ _ _ s0).trans (le_max_left _ _))
    (circle_le fun t => (a4 t).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (a3.mono fun s hs => circle_le fun t => (hs t).trans ((le_max_left _ _).trans (le_max_right _ _))) (S + ℓ) le_rfl 0 a6

/-- **Long necks near an orbit.** -/
theorem exists_near_neck (hn : 2 ≤ n) (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (hE : EndLimit b P γ.1 a u) (hΦ : IsProperEmbedding E Φ) {A L₀ S₀ : ℝ} {l : ι → ℝ} (hl : Tendsto l 𝒰 atTop)
    (hJ : ∀ᶠ i in 𝒰, IsJCyl J (Ioo 0 (l i)) (an i) (un i))
    (hA : ∀ᶠ i in 𝒰, ∀ s₁ s₂ τ, 0 < s₁ → s₂ < l i → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H (un i) q ≤ A) (hr : ∀ S, S₀ ≤ S → ∀ᶠ i in 𝒰, ∀ t : ℝ, |fderiv ℝ (an i) (l i - S, t) (1, 0)| ≤ L₀)
    (hd : ∀ U : Set Q, IsOpen U → (∀ t, γ.1 t ∈ U) → ∃ S : ℝ, ∀ᶠ i in 𝒰, ∀ p : ℝ × ℝ, S ≤ p.1 → p.1 ≤ l i - S → un i p ∈ U) :
    ∃ B, 0 ≤ B ∧ ∀ ρ, 0 < ρ → ∃ S : ℝ, 0 < S ∧ ∀ᶠ i in 𝒰, NearCyl J P Φ γ.1 b B ρ (Ioo S (l i - S)) (an i) (un i) := by
  obtain ⟨L₁, S₁, hS₁, h1⟩ := C.exists_ds hE hΦ
  obtain ⟨B, hB, ρ₁, hρ₁, h2⟩ := exists_nearCyl J hn hP hγ hΦ.contMDiff hΦ.injective (max A (max L₀ L₁))
  refine ⟨B, hB, fun ρ hρ => ?_⟩
  obtain ⟨U, hU, hγU, ℓ, hℓ, h3, -⟩ := h2 ρ hρ
  obtain ⟨S₂, h4⟩ := hd U hU hγU
  obtain ⟨S₃, hS₃, h5⟩ := C.exists_loop hE hΦ hρ₁
  set S := max (max S₁ S₀) (max S₂ S₃) with hS
  have s1 : S₁ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have s4 : S₀ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have s2 : S₂ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have s3 : S₃ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have s0 : 0 < S := hS₁.trans_le s1
  refine ⟨S + ℓ, by positivity, ?_⟩
  filter_upwards [hJ, hA, hr S s4, h1 S s1, h4, h5 (S + ℓ) (by linarith), hl.eventually_gt_atTop (2 * (S + ℓ))] with i a1 a2 a3 a4 a5 a6 a7
  have h6 := h3 b (Ioo 0 (l i)) _ _ S (l i - S) isOpen_Ioo a1 (fun s hs => ⟨s0.trans_le hs.1, by linarith [hs.2]⟩) (fun s hs t => a5 (s, t) (s2.trans hs.1) (by linarith [hs.2])) (fun τ => (a2 _ _ _ s0 (by linarith)).trans (le_max_left _ _))
    (circle_le fun t => (a4 t).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (circle_le fun t => (a3 t).trans ((le_max_left _ _).trans (le_max_right _ _))) (S + ℓ) ⟨le_rfl, by linarith⟩ 0 a6
  rwa [show l i - S - ℓ = l i - (S + ℓ) by ring] at h6

end CylLim

end SFT

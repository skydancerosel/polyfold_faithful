import SFT.Compactness.LoopNear
import SFT.Compactness.PlaneLimit
import SFT.Compactness.ZeroArea

/-!
# Loops on a cylinder of small area

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.7, the compactness part of the proof.

* `IsJCyl.isPlaneCurve`: a holomorphic cylinder, read in the coordinate `z = s + i t` and shifted, is a holomorphic map on a part of `ℂ`, and the densities of `u^*ω` agree.
* `omDens_eq_zero_of_limit`: a limit of holomorphic cylinders whose areas tend to `0` has no area.
* **`exists_loops_near`**: for `B` and `ρ > 0` there are `ħ > 0` and `L > 0` such that the middle loop of every holomorphic cylinder of length `2 L` with gradient at most `B` and area less than `ħ` is `ρ`-near, with first derivatives, to
  the loop of a trivial cylinder over a periodic orbit of period at most `B`, or to a point.

The periodic orbits may be degenerate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. Cylinders as maps of the plane -/

/-- The point `(σ + s, t)` of the cylinder for `z = s + i t`. -/
def cylPt (σ : ℝ) (z : ℂ) : ℝ × ℝ := (σ + z.re, z.im)

/-- The derivative of `cylPt σ`. -/
def cylL : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap

theorem cylL_apply (z : ℂ) : cylL z = (z.re, z.im) := rfl

theorem norm_cylL_le : ‖cylL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
  rw [one_mul, cylL_apply, Prod.norm_def]
  exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem cylPt_eq (σ : ℝ) (z : ℂ) : cylPt σ z = (σ, 0) + cylL z := by rw [cylL_apply, cylPt, Prod.mk_add_mk, zero_add]

theorem hasFDerivAt_cylPt (σ : ℝ) (z : ℂ) : HasFDerivAt (cylPt σ) cylL z := by
  rw [show cylPt σ = _ from funext (cylPt_eq σ)]
  exact cylL.hasFDerivAt.const_add _

theorem contDiff_cylPt (σ : ℝ) : ContDiff ℝ ∞ (cylPt σ) := by
  rw [show cylPt σ = _ from funext (cylPt_eq σ)]
  exact contDiff_const.add cylL.contDiff

theorem cylPt_add_I (σ : ℝ) (z : ℂ) : cylPt σ (z + Complex.I) = ((cylPt σ z).1, (cylPt σ z).2 + 1) := by simp [cylPt]

/-- **A holomorphic cylinder read in the plane.** -/
theorem IsJCyl.isPlaneCurve {I : Set ℝ} (hI : IsOpen I) {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (hu : IsJCyl J I a u) (σ : ℝ) :
    IsPlaneCurve J {z | σ + z.re ∈ I} (fun z => a (cylPt σ z)) (fun z => u (cylPt σ z)) ∧ ∀ z : ℂ, σ + z.re ∈ I → omDens H (fun z => u (cylPt σ z)) z = cylOm H u (cylPt σ z) := by
  have hop : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hm : MapsTo (cylPt σ) {z | σ + z.re ∈ I} (I ×ˢ univ) := fun z hz => ⟨hz, mem_univ _⟩
  have hd : ∀ z : ℂ, σ + z.re ∈ I → ∀ v, dQ E (fun z => u (cylPt σ z)) z v = dPl u (cylPt σ z) (cylL v) := fun z hz v => by
    have h1 := (hasMFDerivAt_dPl ((hu.smooth_u.contMDiffAt (hop.mem_nhds (hm hz))).mdifferentiableAt (by simp))).comp z (hasFDerivAt_cylPt σ z).hasMFDerivAt
    exact congrArg (fun L : ℂ →L[ℝ] E => L v) h1.mfderiv
  refine ⟨⟨hu.smooth_a.comp (contDiff_cylPt σ).contDiffOn hm, hu.smooth_u.comp (contDiff_cylPt σ).contMDiff.contMDiffOn hm, fun z hz => ?_⟩, fun z hz => ?_⟩
  · have h1 : fderiv ℝ (fun z => a (cylPt σ z)) z = (fderiv ℝ a (cylPt σ z)).comp cylL :=
      (((hu.smooth_a.contDiffAt (hop.mem_nhds (hm hz))).differentiableAt (by simp)).hasFDerivAt.comp z (hasFDerivAt_cylPt σ z)).fderiv
    have h2 := hu.eq _ (hm hz)
    have h3 : cylT E a u (cylPt σ z) (0, 1) = J.Jtilde (u (cylPt σ z)) (cylT E a u (cylPt σ z) (1, 0)) := by
      rw [eq_neg_of_add_eq_zero_left h2, map_neg, J.Jtilde_Jtilde, neg_neg]
    rw [hd z hz, hd z hz, h1]
    exact h3
  · rw [omDens, hd z hz, hd z hz]; rfl

/-! ## 2. Limits of cylinders whose area tends to zero -/

theorem periodic_fderiv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℂ → W} {c : ℂ} (h : Function.Periodic f c) : Function.Periodic (fderiv ℝ f) c := fun z => by
  rw [← fderiv_comp_add_right]
  exact congrArg (fun g => fderiv ℝ g z) (funext h)

/-- The density of a periodic map is periodic. -/
theorem periodic_omDens [CompactSpace Q] {u : ℂ → Q} {c : ℂ} (hu : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u) (h : Function.Periodic u c) : Function.Periodic (omDens H u) c := fun z => by
  have h1 : HasFDerivAt (fun z : ℂ => z + c) (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).add_const c
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (z + c) (dQ E u (z + c)) := (hu _).hasMFDerivAt
  have h3 := (h2.comp z h1.hasMFDerivAt).mfderiv
  have h4 : u ∘ (fun z => z + c) = u := funext h
  rw [h4] at h3
  have h5 : dQ E u z = dQ E u (z + c) := h3
  rw [omDens, omDens, h5, h z]

/-- A periodic holomorphic map without area on the strip `0 < t < 1` has no area. -/
theorem omDens_eq_zero_of_strip [CompactSpace Q] {u : ℂ → Q} (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u) (hp : Function.Periodic u Complex.I) (h : ∀ z : ℂ, z.im ∈ Ioo (0 : ℝ) 1 → omDens H u z = 0) (z : ℂ) :
    omDens H u z = 0 := by
  have hc : Continuous (omDens H u) := continuousOn_univ.1 (continuousOn_omDens isOpen_univ hu.contMDiffOn)
  have hper := periodic_omDens (H := H) (fun z => (hu z).mdifferentiableAt (by simp)) hp
  have h1 : Complex.im ⁻¹' Icc 0 1 ⊆ {z | omDens H u z = 0} := by
    rw [← closure_Ioo (zero_ne_one' ℝ), ← Complex.closure_preimage_im]
    exact closure_minimal (fun z hz => h z hz) (isClosed_eq hc continuous_const)
  have h2 : omDens H u (z - ⌊z.im⌋ • Complex.I) = 0 := h1 (by
    change (z - ⌊z.im⌋ • Complex.I).im ∈ Icc (0 : ℝ) 1
    have : (z - ⌊z.im⌋ • Complex.I).im = Int.fract z.im := by simp
    rw [this]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  rwa [hper.sub_zsmul_eq] at h2

/-- **The area of the limit**: cylinders of lengths `2 L_n → ∞` with areas `≤ ε_n → 0`, whose densities converge at every point, have a limit without area on the strip `0 < t < 1`. -/
theorem omDens_eq_zero_of_limit [CompactSpace Q] {a : ℕ → ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → Q} {σ L : ℕ → ℝ} {ε : ℕ → ℝ≥0∞} (hL : Tendsto L atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, IsJCyl J (Ioo (σ n - L n) (σ n + L n)) (a n) (u n)) (hA : ∀ n, ∫⁻ p in Ioo (σ n - L n) (σ n + L n) ×ˢ Ioc (0 : ℝ) 1, ENNReal.ofReal (cylOm H (u n) p) ≤ ε n)
    {a' : ℂ → ℝ} {u' : ℂ → Q} (h' : IsPlaneCurve J univ a' u') (hlim : ∀ z, Tendsto (fun n => omDens H (fun z => u n (cylPt (σ n) z)) z) atTop (𝓝 (omDens H u' z))) {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    omDens H u' z = 0 := by
  set R : ℝ := |z.re| + 1 with hR
  set W : Set (ℝ × ℝ) := Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1 with hW
  have hWo : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  let e : ℝ × ℝ → ℂ := Complex.equivRealProdCLM.symm
  have he : Continuous e := Complex.equivRealProdCLM.symm.continuous
  have hre : ∀ p, (e p).re = p.1 := fun p => rfl
  have him : ∀ p, (e p).im = p.2 := fun p => rfl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop R)
  let G : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n p => ENNReal.ofReal (omDens H (fun z => u (n + N) (cylPt (σ (n + N)) z)) (e p))
  have hin : ∀ n, ∀ p ∈ W, σ (n + N) + (e p).re ∈ Ioo (σ (n + N) - L (n + N)) (σ (n + N) + L (n + N)) := fun n p hp => by
    have h1 := hN (n + N) (Nat.le_add_left _ _)
    have h2 := hp.1
    rw [hre]
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hGc : ∀ n, AEMeasurable (G n) (volume.restrict W) := fun n => by
    have h1 := ((h (n + N)).isPlaneCurve isOpen_Ioo (σ (n + N))).1
    have h2 : IsOpen {z : ℂ | σ (n + N) + z.re ∈ Ioo (σ (n + N) - L (n + N)) (σ (n + N) + L (n + N))} := isOpen_Ioo.preimage (continuous_const.add Complex.continuous_re)
    have h3 := (continuousOn_omDens (H := H) h2 h1.smooth_u).comp he.continuousOn fun p hp => hin n p hp
    exact (ENNReal.continuous_ofReal.comp_continuousOn h3).aemeasurable hWo.measurableSet
  have hGA : ∀ n, ∫⁻ p in W, G n p ≤ ε (n + N) := fun n => by
    refine le_trans ?_ (hA (n + N))
    set v : ℝ × ℝ := (σ (n + N), 0) with hv
    set S : Set (ℝ × ℝ) := Ioo (σ (n + N) - L (n + N)) (σ (n + N) + L (n + N)) ×ˢ Ioc (0 : ℝ) 1 with hS
    have h1 := (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) v).setLIntegral_comp_preimage_emb (MeasurableEquiv.addLeft v).measurableEmbedding (fun p => ENNReal.ofReal (cylOm H (u (n + N)) p)) S
    rw [← h1]
    have h2 : W ⊆ (fun p => v + p) ⁻¹' S := fun p hp => ⟨hin n p hp, by change 0 + p.2 ∈ Ioc (0 : ℝ) 1; rw [zero_add]; exact Ioo_subset_Ioc_self hp.2⟩
    refine le_trans (le_of_eq ?_) (lintegral_mono_set h2)
    refine setLIntegral_congr_fun hWo.measurableSet fun p hp => ?_
    change ENNReal.ofReal _ = ENNReal.ofReal _
    rw [((h (n + N)).isPlaneCurve isOpen_Ioo (σ (n + N))).2 (e p) (hin n p hp), cylPt_eq]
    rfl
  have hGl : ∀ p, Tendsto (fun n => G n p) atTop (𝓝 (ENNReal.ofReal (omDens H u' (e p)))) := fun p =>
    (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_add_atTop_iff_nat (f := fun n => omDens H (fun z => u n (cylPt (σ n) z)) (e p)) N).2 (hlim (e p)))
  have h1 : ∫⁻ p in W, ENNReal.ofReal (omDens H u' (e p)) = 0 := by
    refine le_antisymm ?_ zero_le
    calc ∫⁻ p in W, ENNReal.ofReal (omDens H u' (e p)) = ∫⁻ p in W, liminf (fun n => G n p) atTop := lintegral_congr fun p => (hGl p).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ p in W, G n p) atTop := lintegral_liminf_le' hGc
      _ ≤ liminf (fun n => ε (n + N)) atTop := liminf_le_liminf (Eventually.of_forall hGA)
      _ = 0 := ((tendsto_add_atTop_iff_nat (f := ε) N).2 hε).liminf_eq
  have hc : Continuous fun p => ENNReal.ofReal (omDens H u' (e p)) :=
    ENNReal.continuous_ofReal.comp ((continuousOn_univ.1 (continuousOn_omDens isOpen_univ h'.smooth_u)).comp he)
  have h2 := (lintegral_eq_zero_iff' hc.aemeasurable).1 h1
  have h3 := Measure.eqOn_open_of_ae_eq h2 hWo hc.continuousOn continuousOn_const
  have h4 : (z.re, z.im) ∈ W := ⟨⟨by linarith [neg_abs_le z.re], by linarith [le_abs_self z.re]⟩, hz⟩
  have h5 : ENNReal.ofReal (omDens H u' z) = 0 := h3 h4
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h5) (h'.omDens_nonneg (mem_univ z))

/-! ## 3. Comparison on the cylinder and on the plane -/

section Transfer

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `(s, t) ↦ (s - σ) + i t`. -/
def planePt (σ : ℝ) (p : ℝ × ℝ) : ℂ := ⟨p.1 - σ, p.2⟩

theorem hasFDerivAt_planePt (σ : ℝ) (p : ℝ × ℝ) : HasFDerivAt (planePt σ) (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p := by
  have h : planePt σ = fun p => (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p + (-σ : ℂ) := funext fun p => by
    apply Complex.ext <;> simp [planePt, sub_eq_add_neg]
  rw [h]
  exact (ContinuousLinearMap.hasFDerivAt _).add_const _

theorem norm_planeL_le : ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun p => by
  have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.equivRealProdCLM.symm p)
  have h2 : |(Complex.equivRealProdCLM.symm p).re| ≤ ‖p‖ := norm_fst_le p
  have h3 : |(Complex.equivRealProdCLM.symm p).im| ≤ ‖p‖ := norm_snd_le p
  change ‖Complex.equivRealProdCLM.symm p‖ ≤ _
  linarith

/-- Two maps of the cylinder are near at `(σ, t)` if they are near in the coordinate of the plane. -/
theorem near_of_plane {f g : ℝ × ℝ → W} {h k : ℂ → W} {σ t ε : ℝ} {v : W} (hf : ∀ p, f p = h (planePt σ p) + v) (hg : ∀ p, g p = k (planePt σ p) + v) (hh : DifferentiableAt ℝ h ⟨0, t⟩) (hk : DifferentiableAt ℝ k ⟨0, t⟩)
    (h0 : ‖h ⟨0, t⟩ - k ⟨0, t⟩‖ ≤ ε) (h1 : ‖fderiv ℝ h ⟨0, t⟩ - fderiv ℝ k ⟨0, t⟩‖ ≤ ε) : ‖f (σ, t) - g (σ, t)‖ ≤ ε ∧ ‖fderiv ℝ f (σ, t) - fderiv ℝ g (σ, t)‖ ≤ 2 * ε := by
  have e : planePt σ (σ, t) = ⟨0, t⟩ := by rw [planePt, sub_self]
  have key : ∀ {f : ℝ × ℝ → W} {h : ℂ → W}, (∀ p, f p = h (planePt σ p) + v) → DifferentiableAt ℝ h ⟨0, t⟩ → fderiv ℝ f (σ, t) = (fderiv ℝ h ⟨0, t⟩).comp (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) := fun {f h} hf hh => by
    rw [show f = fun p => h (planePt σ p) + v from funext hf]
    rw [← e] at hh
    have := ((hh.hasFDerivAt.comp (σ, t) (hasFDerivAt_planePt σ (σ, t))).add_const v).fderiv
    rw [e] at this
    exact this
  refine ⟨by rw [hf, hg, e, add_sub_add_right_eq_sub]; exact h0, ?_⟩
  rw [key hf hh, key hg hk, ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have := mul_le_mul h1 norm_planeL_le (norm_nonneg _) ((norm_nonneg _).trans h1)
  linarith

/-- Convergence with first derivatives of periodic maps on the segment `{0} × [0, 1]` is uniform on the line `{0} × ℝ`. -/
theorem eventually_near_of_limit {h : ℕ → ℂ → W} {k : ℂ → W} (hp : ∀ n, Function.Periodic (h n) Complex.I) (hk : Function.Periodic k Complex.I)
    (hl : ∀ K : Set ℂ, IsCompact K → ∀ i : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (h n)) (iteratedFDeriv ℝ i k) atTop K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, ‖h n ⟨0, t⟩ - k ⟨0, t⟩‖ ≤ ε ∧ ‖fderiv ℝ (h n) ⟨0, t⟩ - fderiv ℝ k ⟨0, t⟩‖ ≤ ε := by
  have hc : Continuous fun t : ℝ => (⟨0, t⟩ : ℂ) := by
    have : (fun t : ℝ => (⟨0, t⟩ : ℂ)) = fun t : ℝ => (Complex.equivRealProdCLM.symm (0, t)) := rfl
    rw [this]; exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  have hK : IsCompact ((fun t : ℝ => (⟨0, t⟩ : ℂ)) '' Icc 0 1) := isCompact_Icc.image hc
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hl _ hK 0) ε hε, Metric.tendstoUniformlyOn_iff.1 (hl _ hK 1) ε hε] with n h0 h1 t
  have hz : (⟨0, t⟩ : ℂ) = ⟨0, Int.fract t⟩ + ⌊t⌋ • Complex.I := by apply Complex.ext <;> simp [Int.fract_add_floor]
  have per : ∀ {X : Type} [AddGroup X] {f : ℂ → X}, Function.Periodic f Complex.I → f ⟨0, t⟩ = f ⟨0, Int.fract t⟩ := fun {X _ f} hf => by rw [hz]; exact hf.zsmul ⌊t⌋ _
  have hm : (⟨0, Int.fract t⟩ : ℂ) ∈ (fun t : ℝ => (⟨0, t⟩ : ℂ)) '' Icc 0 1 := ⟨_, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩
  rw [per (hp n), per hk, per (periodic_fderiv (hp n)), per (periodic_fderiv hk)]
  have a0 := (h0 _ hm).le
  have a1 := (h1 _ hm).le
  have c1 : ∀ (f : ℂ → W) z, continuousMultilinearCurryFin1 ℝ ℂ W (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z := fun f z => by
    ext v; simp [iteratedFDeriv_one_apply]
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, comp_apply, comp_apply, LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm] at a0
  rw [← (continuousMultilinearCurryFin1 ℝ ℂ W).dist_map, c1, c1, dist_comm, dist_eq_norm] at a1
  exact ⟨a0, a1⟩

end Transfer

/-! ## 4. The theorem -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Loops on a cylinder of small area**: for `B` and `ρ > 0` there are `ħ > 0` and `L > 0` such that for every holomorphic cylinder over `(s₀ - L, s₀ + L)` with gradient at most `B` and area less than `ħ` the loop at `s₀` is
`ρ`-near to the loop of a trivial cylinder over a periodic orbit with period at most `B`, or to a point. -/
theorem exists_loops_near [CompactSpace Q] (J : H.CompatibleJ) {Φ : Q → V} (hΦ : IsProperEmbedding E Φ) (B : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ħ, 0 < ħ ∧ ∃ L, 0 < L ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₀ : ℝ), IsJCyl J (Ioo (s₀ - L) (s₀ + L)) a u →
      (∀ p ∈ Ioo (s₀ - L) (s₀ + L) ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun x => ((a x, Φ (u x)) : ℝ × V)) p‖ ≤ B) →
      ∫⁻ p in Ioo (s₀ - L) (s₀ + L) ×ˢ Ioc (0 : ℝ) 1, ENNReal.ofReal (cylOm H u p) < ENNReal.ofReal ħ →
      LoopNearOrbit H Φ a u B ρ s₀ ∨ LoopNearPoint Φ a u ρ s₀ := by
  by_contra hcon
  have hcon' : ∀ m : ℕ, ∃ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₀ : ℝ), IsJCyl J (Ioo (s₀ - (m + 1)) (s₀ + (m + 1))) a u ∧
      (∀ p ∈ Ioo (s₀ - (m + 1)) (s₀ + (m + 1)) ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun x => ((a x, Φ (u x)) : ℝ × V)) p‖ ≤ B) ∧
      ∫⁻ p in Ioo (s₀ - (m + 1)) (s₀ + (m + 1)) ×ˢ Ioc (0 : ℝ) 1, ENNReal.ofReal (cylOm H u p) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) ∧
      ¬(LoopNearOrbit H Φ a u B ρ s₀ ∨ LoopNearPoint Φ a u ρ s₀) := fun m => by
    by_contra h1
    refine hcon ⟨1 / ((m : ℝ) + 1), by positivity, m + 1, by positivity, fun a u s₀ h2 h3 h4 => ?_⟩
    by_contra h5
    exact h1 ⟨a, u, s₀, h2, h3, h4, h5⟩
  choose a u σ hu hB hA hno using hcon'
  -- the maps on the plane
  have hdom : ∀ (m : ℕ) (z : ℂ), |z.re| < m + 1 → σ m + z.re ∈ Ioo (σ m - (m + 1)) (σ m + (m + 1)) := fun m z hz => ⟨by linarith [(abs_lt.1 hz).1], by linarith [(abs_lt.1 hz).2]⟩
  have hcur : ∀ m, IsPlaneCurve J {z | σ m + z.re ∈ Ioo (σ m - (m + 1)) (σ m + (m + 1))} (fun z => a m (cylPt (σ m) z)) (fun z => u m (cylPt (σ m) z)) := fun m => ((hu m).isPlaneCurve isOpen_Ioo (σ m)).1
  have hbd : ∀ (m : ℕ) (z : ℂ), |z.re| < m + 1 → ‖fderiv ℝ (ambC Φ (fun z => a m (cylPt (σ m) z)) fun z => u m (cylPt (σ m) z)) z‖ ≤ B := fun m z hz => by
    have hm : cylPt (σ m) z ∈ Ioo (σ m - (m + 1)) (σ m + (m + 1)) ×ˢ (univ : Set ℝ) := ⟨hdom m z hz, mem_univ _⟩
    have h1 : DifferentiableAt ℝ (fun x => ((a m x, Φ (u m x)) : ℝ × V)) (cylPt (σ m) z) :=
      (((hu m).smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn (hu m).smooth_u).contDiffOn).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hm)).differentiableAt (by simp)
    have h2 : fderiv ℝ (ambC Φ (fun z => a m (cylPt (σ m) z)) fun z => u m (cylPt (σ m) z)) z = (fderiv ℝ (fun x => ((a m x, Φ (u m x)) : ℝ × V)) (cylPt (σ m) z)).comp cylL :=
      (h1.hasFDerivAt.comp z (hasFDerivAt_cylPt (σ m) z)).fderiv
    rw [h2]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h3 := mul_le_mul (hB m _ hm) norm_cylL_le (norm_nonneg _) ((norm_nonneg _).trans (hB m _ hm))
    rwa [mul_one] at h3
  have hev : ∀ z : ℂ, ∀ᶠ m : ℕ in atTop, ∀ w ∈ ball z 1, |w.re| < m + 1 := fun z => by
    filter_upwards [eventually_ge_atTop ⌈|z.re|⌉₊] with m hm w hw
    have h1 : |z.re| ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have h2 : |w.re - z.re| < 1 := by
      have := Complex.abs_re_le_norm (w - z)
      rw [Complex.sub_re] at this
      rw [mem_ball, dist_eq_norm] at hw
      linarith
    have h3 := abs_add_le (w.re - z.re) z.re
    rw [sub_add_cancel] at h3; linarith
  obtain ⟨φ, hφ, a', u', h', ha0, hl⟩ := exists_planeCurve_limit J hΦ isOpen_univ isPreconnected_univ (mem_univ (0 : ℂ)) (a := fun m z => a m (cylPt (σ m) z)) (u := fun m z => u m (cylPt (σ m) z)) fun z _ =>
    ⟨1, B, one_pos, subset_univ _, (hev z).mono fun m hm => ⟨(hcur m).mono fun w hw => hdom m w (hm w hw), fun w hw => hbd m w (hm w hw)⟩⟩
  -- the shifted maps
  set A : ℕ → ℂ → ℝ := fun m z => a (φ m) (cylPt (σ (φ m)) z) - a (φ m) (cylPt (σ (φ m)) 0) with hAdef
  set U : ℕ → ℂ → Q := fun m z => u (φ m) (cylPt (σ (φ m)) z) with hUdef
  have hcurA : ∀ m, IsPlaneCurve J {z | σ (φ m) + z.re ∈ Ioo (σ (φ m) - ((φ m : ℕ) + 1)) (σ (φ m) + ((φ m : ℕ) + 1))} (A m) (U m) := fun m => by
    have h1 := (hcur (φ m)).affine (O' := {z | σ (φ m) + z.re ∈ Ioo (σ (φ m) - ((φ m : ℕ) + 1)) (σ (φ m) + ((φ m : ℕ) + 1))}) (isOpen_Ioo.preimage (continuous_const.add Complex.continuous_re)) (x := 0) (t := 1)
      (fun z hz => by simpa using hz) (a (φ m) (cylPt (σ (φ m)) 0))
    simpa only [zero_add, one_smul] using h1
  have hfd : ∀ m z, fderiv ℝ (ambC Φ (A m) (U m)) z = fderiv ℝ (ambC Φ (fun z => a (φ m) (cylPt (σ (φ m)) z)) (U m)) z := fun m z => by
    have : ambC Φ (A m) (U m) = fun z => ambC Φ (fun z => a (φ m) (cylPt (σ (φ m)) z)) (U m) z - (a (φ m) (cylPt (σ (φ m)) 0), 0) := funext fun z => by
      refine Prod.ext rfl ?_
      change Φ _ = Φ _ - 0; rw [sub_zero]
    rw [this, fderiv_sub_const]
  have hlim := fun z : ℂ => tendsto_omDens_of_limit hΦ isOpen_univ h' (a := A) (u := U) (fun z _ => (hφ.tendsto_atTop.eventually (hev z)).mono fun m hm => ⟨1, one_pos, (hcurA m).mono fun w hw => hdom (φ m) w (hm w hw)⟩) hl (mem_univ z)
  -- pointwise limits, periodicity and the bound of the gradient
  have hlu : ∀ z, Tendsto (fun m => ambC Φ (A m) (U m) z) atTop (𝓝 (ambC Φ a' u' z)) := fun z => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (ℝ × V) (fun _ => 0)).continuous.tendsto _).comp ((hl {z} (subset_univ _) isCompact_singleton 0).tendsto_at (mem_singleton z))
    simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
  have hperA : ∀ m, Function.Periodic (ambC Φ (A m) (U m)) Complex.I := fun m z => by
    simp only [ambC, hAdef, hUdef, cylPt_add_I, (hu (φ m)).per_a, (hu (φ m)).per_u]
  have hperC : Function.Periodic (ambC Φ a' u') Complex.I := fun z => tendsto_nhds_unique (hlu (z + Complex.I)) (by simp only [hperA _ z]; exact hlu z)
  have hpa : ∀ z, a' (z + Complex.I) = a' z := fun z => congrArg Prod.fst (hperC z)
  have hpu : ∀ z, u' (z + Complex.I) = u' z := fun z => hΦ.injective (congrArg Prod.snd (hperC z))
  have hCd : Differentiable ℝ (ambC Φ a' u') := by
    have h1 : ContDiffOn ℝ ∞ (ambC Φ a' u') univ := h'.smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn h'.smooth_u).contDiffOn
    exact (contDiffOn_univ.1 h1).differentiable (by simp)
  have hB' : ∀ z, ‖fderiv ℝ a' z‖ ≤ B := fun z => by
    have h1 : ‖fderiv ℝ (ambC Φ a' u') z‖ ≤ B := le_of_tendsto (hlim z).1.norm (by
      filter_upwards [hφ.tendsto_atTop.eventually (hev z)] with m hm
      rw [hfd]; exact hbd (φ m) z (hm z (mem_ball_self one_pos)))
    have h2 : fderiv ℝ a' z = (ContinuousLinearMap.fst ℝ ℝ V).comp (fderiv ℝ (ambC Φ a' u') z) :=
      HasFDerivAt.fderiv (f := a') ((ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp z (hCd z).hasFDerivAt)
    rw [h2]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h1) fun w => ?_
    exact (norm_fst_le (fderiv ℝ (ambC Φ a' u') z w)).trans ((fderiv ℝ (ambC Φ a' u') z).le_of_opNorm_le h1 w)
  -- the limit has no area
  have h0 : ∀ z, omDens H u' z = 0 := by
    refine omDens_eq_zero_of_strip (contMDiffOn_univ.1 h'.smooth_u) hpu fun z hz => ?_
    have t1 : Tendsto (fun m : ℕ => ((φ m : ℕ) : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    have t2 : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / (((φ m : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      rwa [ENNReal.ofReal_zero] at this
    exact omDens_eq_zero_of_limit t1 t2 (fun m => hu (φ m)) (fun m => (hA (φ m)).le) h' (fun z => (hlim z).2.2) hz
  -- the comparison of the loops
  obtain ⟨m, hm1, hm2⟩ := ((eventually_near_of_limit hperA hperC (fun K => hl K (subset_univ _)) (half_pos hρ)).and (hφ.tendsto_atTop.eventually (hev 0))).exists
  have hd1 : ∀ t : ℝ, DifferentiableAt ℝ (ambC Φ (A m) (U m)) ⟨0, t⟩ := fun t => by
    have h1 : ContDiffOn ℝ ∞ (ambC Φ (A m) (U m)) _ := (hcurA m).smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn (hcurA m).smooth_u).contDiffOn
    refine (h1.contDiffAt ((isOpen_Ioo.preimage (continuous_const.add Complex.continuous_re)).mem_nhds (hdom (φ m) _ ?_))).differentiableAt (by simp)
    simpa using hm2 0 (mem_ball_self one_pos)
  have hf : ∀ p : ℝ × ℝ, ((a (φ m) p, Φ (u (φ m) p)) : ℝ × V) = ambC Φ (A m) (U m) (planePt (σ (φ m)) p) + (a (φ m) (cylPt (σ (φ m)) 0), 0) := fun p => by
    have e : cylPt (σ (φ m)) (planePt (σ (φ m)) p) = p := Prod.ext (add_sub_cancel _ _) rfl
    refine Prod.ext ?_ ?_
    · change _ = a (φ m) (cylPt (σ (φ m)) (planePt (σ (φ m)) p)) - _ + _
      rw [e, sub_add_cancel]
    · change _ = Φ (u (φ m) (cylPt (σ (φ m)) (planePt (σ (φ m)) p))) + 0
      rw [e, add_zero]
  refine hno (φ m) ?_
  rcases h'.const_or_cylinder_of_om h0 hB' hpa hpu with h1 | ⟨P, hP, hPB, b, h1⟩
  · refine Or.inr fun t => ?_
    have hk : ambC Φ a' u' = fun _ => ambC Φ a' u' 0 := funext fun z => Prod.ext (h1 z).1 (congrArg Φ (h1 z).2)
    have h2 := fun t => near_of_plane (v := (a (φ m) (cylPt (σ (φ m)) 0), 0)) (g := fun _ => ambC Φ a' u' 0 + (a (φ m) (cylPt (σ (φ m)) 0), 0)) hf (fun p => by rw [hk]) (hd1 t) (hCd _) (hm1 t).1 (hm1 t).2
    refine ⟨?_, ?_⟩
    · have h3 := norm_sub_le_norm_sub_add_norm_sub ((a (φ m) (σ (φ m), t), Φ (u (φ m) (σ (φ m), t))) : ℝ × V) (ambC Φ a' u' 0 + (a (φ m) (cylPt (σ (φ m)) 0), 0)) (a (φ m) (σ (φ m), 0), Φ (u (φ m) (σ (φ m), 0)))
      have h4 := (h2 t).1
      have h5 := (h2 0).1
      rw [norm_sub_rev] at h5
      linarith
    · have h3 := (h2 t).2
      rw [fderiv_const_apply, sub_zero] at h3
      linarith
  · refine Or.inl ⟨P, hP, hPB, b, fun γ hγ => ?_⟩
    obtain ⟨c, hc⟩ := h1 γ hγ
    refine ⟨(c.1 + a (φ m) (cylPt (σ (φ m)) 0) - sgn b * P.T * σ (φ m), c.2), fun t => ?_⟩
    have h2 := near_of_plane (v := (a (φ m) (cylPt (σ (φ m)) 0), 0)) (g := stdCyl b P Φ γ.1 (c.1 + a (φ m) (cylPt (σ (φ m)) 0) - sgn b * P.T * σ (φ m), c.2)) hf (fun p => by
      obtain ⟨h3, h4⟩ := hc (p.1 - σ (φ m)) p.2
      refine Prod.ext ?_ ?_
      · change sgn b * P.T * p.1 + (c.1 + a (φ m) (cylPt (σ (φ m)) 0) - sgn b * P.T * σ (φ m)) = a' ⟨p.1 - σ (φ m), p.2⟩ + _
        rw [h3]; ring
      · change Φ (γ.1 ((sgn b * P.k * (p.2 + c.2) : ℝ) : S¹)) = Φ (u' ⟨p.1 - σ (φ m), p.2⟩) + 0
        rw [h4, add_zero]) (hd1 t) (hCd _) (hm1 t).1 (hm1 t).2
    exact ⟨h2.1.trans (by linarith), h2.2.trans (by linarith)⟩

/-! ## 5. The hypotheses can be met -/

/-- **Trivial cylinders satisfy the hypotheses** of `exists_loops_near` for every length, with one bound for the gradient and with area `0`. -/
theorem trivial_smallArea {N : ℕ} {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (b : Bool) :
    ∃ B, ∀ s₀ L a₀ : ℝ, IsJCyl J (Ioo (s₀ - L) (s₀ + L)) (fun p => sgn b * P.T * p.1 + a₀) (fun p => γ.1 ((sgn b * P.k * p.2 : ℝ) : S¹)) ∧
      (∀ p ∈ Ioo (s₀ - L) (s₀ + L) ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun x : ℝ × ℝ => ((sgn b * P.T * x.1 + a₀, Φ (γ.1 ((sgn b * P.k * x.2 : ℝ) : S¹))) : ℝ × RN N)) p‖ ≤ B) ∧
      ∫⁻ p in Ioo (s₀ - L) (s₀ + L) ×ˢ Ioc (0 : ℝ) 1, ENNReal.ofReal (cylOm H (fun p => γ.1 ((sgn b * P.k * p.2 : ℝ) : S¹)) p) = 0 := by
  obtain ⟨B, hB⟩ := exists_nearCyl_trivial (J := J) hP hγ hΦ b
  refine ⟨B, fun s₀ L a₀ => ?_⟩
  have h1 := hB 0 le_rfl ⊥ ⊤ a₀
  have hI : ∀ s : ℝ, s ∈ cylI ⊥ ⊤ := fun s => ⟨WithBot.bot_lt_coe s, WithTop.coe_lt_top s⟩
  refine ⟨h1.hol.mono fun s _ => hI s, fun p _ => h1.grad p ⟨hI _, mem_univ _⟩, ?_⟩
  have h2 : ∀ p : ℝ × ℝ, cylOm H (fun p => γ.1 ((sgn b * P.k * p.2 : ℝ) : S¹)) p = 0 := fun p => by
    let g : ℝ → Q := fun t => γ.1 ((sgn b * P.k * t : ℝ) : S¹)
    have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g := γ.2.smooth.comp (contDiff_const.mul contDiff_id).contMDiff
    obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] E, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g p.2 D := ⟨_, ((hg p.2).mdifferentiableAt (by simp)).hasMFDerivAt⟩
    have h3 := (hD.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).hasMFDerivAt).mfderiv
    have h4 : dPl (E := E) (fun p : ℝ × ℝ => γ.1 ((sgn b * P.k * p.2 : ℝ) : S¹)) p (1, 0) = 0 := (congrArg (fun K : ℝ × ℝ →L[ℝ] E => K (1, 0)) h3).trans (map_zero D)
    rw [cylOm, h4, ← twoL_apply, map_zero]; rfl
  simp only [h2, ENNReal.ofReal_zero, lintegral_zero]

end SFT

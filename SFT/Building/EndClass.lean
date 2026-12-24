import SFT.Building.SurfaceClasses
import SFT.Building.TargetReading
import SFT.Orbit.ParamCompositionLevel
import SFT.PeriodicOrbit

/-!
# Maps of class `(k, δ)` at a puncture, asymptotic to a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.1 and *Polyfold and SFT
Notes II* (arXiv 1808.04939), Definition 3.1 and 5.8: the maps `ũ = (a, u) : S ∖ Γ → ℝ × Q`, which in polar coordinates at a
puncture `z` have the form `(ε T s + c, γ(ε k t)) + h`, `h` of class `H^{3,δ}`, `ε = 1` at a positive, `ε = -1` at a negative
puncture. (Positive polar coordinates are used in both cases.)

* `NodedSurface.HasEnd X k δ ε P a u x`: this condition, for `u` read by all smooth functions `f : Q → ℝ`.
* `NodedSurface.EndRep X k δ ε P a u φ c γ`: the condition in one holomorphic coordinate `φ`, with the constant `c` and the
  parametrization `γ` of the orbit, for large `s`.
* **`HasEnd.read`**: the condition does not depend on the holomorphic coordinate; **`EndRep.change`** gives the constant and
  the parametrization for another coordinate.
* **`EndRep.exists_uniform`**, `EndRep.hasEnd`: the cut-off may be chosen the same for all functions `f`.
* `EndRep.tendsto_a`, `EndRep.endConst_eq`, **`EndRep.eventually_mem`**: `a - (ε T s + c) → 0`, `u → γ(ε k t)`,
  uniformly in `t`.
* **`HasEnd.unique`**: the sign `ε` and the periodic orbit `P` are determined by the map.
* `HasEnd.congr`, `HasEnd.comp_iso`, `HasEnd.add_const`.

The bound `δ < 2π` is used for the change of the coordinate: the terms `O(e^{-2πs})` have to lie in `H^{k,δ}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. Cut-offs and smooth functions on the end of a cylinder -/

section Cylinder

variable {k : ℕ} {δ : ℝ} {F G : ℝ × ℝ → ℝ}

/-- `MemH` depends on the integrals against test functions only. -/
theorem memH_of_pairing (h : MemH k δ G) (e : ∀ φ, IsTest φ → ∫ x, F x * φ x ∂cyl = ∫ x, G x * φ x ∂cyl) :
    MemH k δ F := fun a b hab => by
  obtain ⟨g, h1, h2⟩ := h a b hab
  exact ⟨g, fun φ hφ => (e _ (hφ.pD a b)).trans (h1 φ hφ), h2⟩

/-- **The cut-off may be moved to the right**, without assumptions on the function. -/
theorem memH_cut (hδ : 0 ≤ δ) (h : MemH k δ F) (s₁ : ℝ) : MemH k δ fun p => β (p.1 - s₁) * F p := by
  obtain ⟨g, hg, hgL⟩ := h 0 0 (Nat.zero_le _)
  have hFg : ∀ φ, IsTest φ → ∫ x, F x * φ x ∂cyl = ∫ x, g x * φ x ∂cyl := fun φ hφ => by
    simpa [pD] using hg φ hφ
  have hgH : P1WiH k δ g := p1wi_H_of hδ (memLp_of_weighted hδ hgL) (memH_of_pairing h fun φ hφ => (hFg φ hφ).symm)
  refine memH_of_pairing (hgH.cut s₁).memH fun φ hφ => ?_
  have hsm : SmPer (fun x : ℝ × ℝ => β (x.1 - s₁)) :=
    ⟨Real.smoothTransition.contDiff.comp (by fun_prop), fun _ _ => rfl⟩
  calc ∫ x, β (x.1 - s₁) * F x * φ x ∂cyl = ∫ x, F x * (β (x.1 - s₁) * φ x) ∂cyl := by congr 1; funext x; ring
    _ = ∫ x, g x * (β (x.1 - s₁) * φ x) ∂cyl := hFg _ (hφ.mul_smPer hsm)
    _ = _ := by congr 1; funext x; ring

/-- The class at the end from one cut-off, for a function which is continuous for large `s`. -/
theorem end_of_memH (hδ : 0 ≤ δ) {s₀ s₁ : ℝ} (h : MemH k δ fun p => β (p.1 - s₀) * F p)
    (hc : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ContinuousAt F p) (hp : ∀ s t, s₁ ≤ s → F (s, t + 1) = F (s, t)) : P1WiEnd k δ F := by
  set s := max (s₀ + 1) s₁
  have hs : s₁ ≤ s := le_max_right _ _
  have h1 : MemH k δ fun p => β (p.1 - s) * F p := by
    have := memH_cut hδ h s
    refine (congrArg (MemH k δ) (funext fun p => ?_)).mp this
    exact p1wi_beta_mul (le_max_left _ _) _
  have h2 : P1WiH k δ fun p => β (p.1 - s) * F p := by
    refine p1wi_H_of_cont hδ (p1wi_rd_cont hc hs) (fun a t => ?_) h1
    exact p1wi_rd_per (F := F) hp hs (ContinuousLinearMap.id ℝ ℝ) a t
  refine p1wi_end_of hδ (s₀ := s) (fun p hps => hc p (hs.trans hps)) (fun a t ha => hp a t (hs.trans ha)) fun ℓ => ?_
  refine ((h2.smul (ℓ 1)).congr' fun p => ?_).memH
  have : ℓ (F p) = F p * ℓ 1 := by
    conv_lhs => rw [← mul_one (F p), ← smul_eq_mul, map_smul, smul_eq_mul]
  rw [this]; ring

/-- A cut-off of a function of this class is of class `MemH`. -/
theorem exists_memH_of_end (h : P1WiEnd k δ F) :
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → MemH k δ fun p => β (p.1 - s) * F p := by
  obtain ⟨s₀, -, -, h3⟩ := h
  exact ⟨s₀, fun s hs => (h3 s hs (ContinuousLinearMap.id ℝ ℝ)).memH⟩

/-- Functions of this class tend to `0`, uniformly in `t`. -/
theorem eventually_lt_of_end (hk : 3 ≤ k) (h : P1WiEnd k δ F) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → |F p| < η := by
  have h1 : EndClass k δ F 0 := P1WiEnd.congr h (s₁ := 0) fun p _ => (sub_zero _).symm
  obtain ⟨s, hs⟩ := h1.eventually hk (Metric.ball_mem_nhds 0 hη)
  exact ⟨s, fun p hp => by simpa using hs p hp⟩

/-- **A smooth function `G(t, e^{-2π(s+it)})`, `1`-periodic in `t`, with `G(t, 0) = 0`**, is of class `H^{k,δ}` for large `s`,
for `k ≥ 2` and `0 ≤ δ < 2π`. -/
theorem end_of_smooth (hk : 2 ≤ k) (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) {g : ℝ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t w, g (t + 1, w) = g (t, w)) (h0 : ∀ t, g (t, 0) = 0) : P1WiEnd k δ fun p => g (p.2, expPolar p) := by
  -- the coordinates of `β(s) e^{-2π(s+it)}`
  have hw : ∀ L : ℂ →L[ℝ] ℝ, P1WiH k δ fun p => β p.1 * L (expPolar p) := fun L => by
    have h1 := nodeSec_memH_neck (E := ℂ) (f := id) contDiff_id L k hδ'
    refine p1wi_H_of_cont hδ (by have := continuous_expPolar; fun_prop) (fun s t => ?_) ?_
    · simp only [expPolar_add_one]
    · simpa using h1
  obtain ⟨_, u₀, hu₀⟩ := hw Complex.reCLM
  obtain ⟨_, u₁, hu₁⟩ := hw Complex.imCLM
  set Ψ : ℝ × ℝ × (Fin 2 → ℝ) → ℝ := fun x => g (x.2.1, (x.2.2 0 : ℂ) + (x.2.2 1 : ℂ) * Complex.I) with hΨ
  have hN : SFT.Orbit.Nem Ψ := by
    refine ⟨⟨hg.comp ?_, fun p t z => hp t _⟩, fun p t => by simpa [hΨ] using h0 t⟩
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × (Fin 2 → ℝ) => x.2.1 := by fun_prop
    have h2 : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ × (Fin 2 → ℝ) => (x.2.2 i : ℂ) := fun i =>
      Complex.ofRealCLM.contDiff.comp (by fun_prop)
    exact h1.prodMk ((h2 0).add ((h2 1).mul contDiff_const))
  have hH : P1WiH k δ fun p => g (p.2, (β p.1 : ℂ) * expPolar p) := by
    refine ⟨hδ, SFT.Orbit.nem hk hδ hN ((0 : ℝ), ![u₀, u₁]), ?_⟩
    filter_upwards [SFT.Orbit.val_nem hk hδ hN ((0 : ℝ), ![u₀, u₁]), hu₀, hu₁] with p e1 e2 e3
    rw [e1]
    simp only [hΨ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e2, e3]
    congr 2
    apply Complex.ext <;> simp
  refine ⟨1, fun p _ => (hg.continuous.comp (continuous_snd.prodMk continuous_expPolar)).continuousAt, fun s t _ => ?_,
    fun s hs ℓ => ?_⟩
  · simp only [expPolar_add_one, hp]
  · refine ((hH.cut s).smul (ℓ 1)).congr' fun p => ?_
    have e : ∀ x : ℝ, ℓ x = x * ℓ 1 := fun x => by
      conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul]
    rw [e (g (p.2, expPolar p))]
    by_cases hps : p.1 ≤ s
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
    · push Not at hps
      rw [show β p.1 = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
      simp only [Complex.ofReal_one, one_mul]
      ring

/-- A holomorphic coordinate change `ψ(w) = w e^{-2π g(w)}`: in polar coordinates `(s, t) ↦ (s, t) + g(e^{-2π(s+it)})`. -/
theorem exists_log {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (h0 : ψ 0 = 0) (hd : deriv ψ 0 ≠ 0) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ᶠ w in 𝓝 0, ψ w = w * Complex.exp (-2 * Real.pi * g w)) ∧
      deriv ψ 0 = Complex.exp (-2 * Real.pi * g 0) := by
  set h := dslope ψ 0 with hh
  have hha : AnalyticAt ℂ h 0 := by
    obtain ⟨p, hp⟩ := hψ
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hh0 : h 0 = deriv ψ 0 := dslope_same ψ 0
  have hψh : ∀ w, ψ w = w * h w := fun w => by
    have := sub_smul_dslope ψ 0 w
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  set g₀ : ℂ → ℂ := fun w => (Complex.log (deriv ψ 0) + Complex.log (h w / deriv ψ 0)) / (-2 * Real.pi) with hg₀
  have hq : AnalyticAt ℂ (fun w => h w / deriv ψ 0) 0 := hha.div analyticAt_const hd
  have hga : AnalyticAt ℂ g₀ 0 := by
    have h2 : AnalyticAt ℂ (fun w => Complex.log (h w / deriv ψ 0)) 0 := by
      refine hq.clog ?_
      rw [hh0, div_self hd]
      exact Complex.one_mem_slitPlane
    exact (analyticAt_const.add h2).div analyticAt_const (by simp [hπ])
  have hexp : ∀ w, h w ≠ 0 → Complex.exp (-2 * Real.pi * g₀ w) = h w := fun w hw => by
    have e : -2 * Real.pi * g₀ w = Complex.log (deriv ψ 0) + Complex.log (h w / deriv ψ 0) := by
      rw [hg₀]; field_simp
    rw [e, Complex.exp_add, Complex.exp_log hd, Complex.exp_log (div_ne_zero hw hd), mul_div_cancel₀ _ hd]
  obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff_ball.1
    (hga.eventually_analyticAt.mono fun w hw => (hw.contDiffAt (n := ∞)).restrict_scalars ℝ)
  let b : ContDiffBump (0 : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsm : ContDiff ℝ ∞ fun w => b w • g₀ w := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ Metric.ball (0 : ℂ) r
    · exact b.contDiff.contDiffAt.smul (hrg w hw)
    · have hz : (fun w => b w • g₀ w) =ᶠ[𝓝 w] fun _ => 0 := by
        have h1 : w ∈ (Metric.closedBall (0 : ℂ) (r / 2))ᶜ := fun h2 =>
          hw (Metric.closedBall_subset_ball (by linarith) h2)
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with z hz
        rw [b.zero_of_le_dist (by
          rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hz; exact hz.le), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hb1 : ∀ᶠ w in 𝓝 (0 : ℂ), b w = 1 := b.eventuallyEq_one
  have hh1 : ∀ᶠ w in 𝓝 (0 : ℂ), h w ≠ 0 := hha.continuousAt.eventually_ne (by rw [hh0]; exact hd)
  refine ⟨fun w => b w • g₀ w, hsm, ?_, ?_⟩
  · filter_upwards [hb1, hh1] with w h1 h2
    rw [h1, one_smul, hexp w h2, hψh]
  · dsimp only
    rw [hb1.self_of_nhds, one_smul, hexp 0 (by rw [hh0]; exact hd), hh0]

lemma expPolar_mul_exp (p : ℝ × ℝ) (z : ℂ) :
    expPolar p * Complex.exp (-2 * Real.pi * z) = expPolar (p.1 + z.re, p.2 + z.im) := by
  rw [expPolar, expPolar, ← Complex.exp_add]
  congr 1
  have : z = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
  conv_lhs => rw [this]
  push_cast
  ring

/-- The class of a vector valued function from the class of its coordinates. -/
theorem end_of_coords {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hδ : 0 ≤ δ)
    {h : ℝ × ℝ → V} (hh : ∀ ℓ : V →L[ℝ] ℝ, P1WiEnd k δ fun p => ℓ (h p)) : P1WiEnd k δ h := by
  have h1 : EndClass k δ (fun p => ∑ i, p1wiCo V i (h p) • Module.finBasis ℝ V i) (∑ _i : Fin (Module.finrank ℝ V), (0 : V)) := by
    refine EndClass.sum _ hδ fun i _ => ?_
    have h2 : EndClass k δ (fun p => p1wiCo V i (h p)) 0 :=
      P1WiEnd.congr (hh (p1wiCo V i)) (s₁ := 0) fun p _ => (sub_zero _).symm
    have h3 := h2.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (Module.finBasis ℝ V i))
    simpa using h3
  refine P1WiEnd.congr h1 (s₁ := 0) fun p _ => ?_
  simp only [p1wiCo_sum, Finset.sum_const_zero, sub_zero]

/-- **Composition with a smooth map along a loop**: if `h` is of class `H^{k,δ}` for large `s`, then so is
`F(w(t) + h) - F(w(t))`, and the cut-off depends on `h` only. -/
theorem end_comp_loop {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hk : 2 ≤ k)
    {h : ℝ × ℝ → V} (hh : P1WiEnd k δ h) {w : ℝ → V} (hw : ContDiff ℝ ∞ w) (hwp : ∀ t, w (t + 1) = w t) :
    ∃ s₀ : ℝ, ∀ F : V → ℝ, ContDiff ℝ ∞ F → ∀ s, s₀ ≤ s →
      P1WiH k δ fun p => β (p.1 - s) * (F (w p.2 + h p) - F (w p.2)) := by
  have hδ := hh.nonneg
  obtain ⟨s₀, -, -, h3⟩ := hh
  refine ⟨s₀ + 1, fun F hF s hs => ?_⟩
  choose hδ' v hv using fun i : Fin (Module.finrank ℝ V) => h3 s₀ le_rfl (p1wiCo V i)
  set Ψ : ℝ × ℝ × (Fin (Module.finrank ℝ V) → ℝ) → ℝ := fun x =>
    F (w x.2.1 + ∑ i, x.2.2 i • Module.finBasis ℝ V i) - F (w x.2.1) with hΨ
  have hN : SFT.Orbit.Nem Ψ := by
    refine ⟨⟨(hF.comp ((hw.comp (by fun_prop)).add (by fun_prop))).sub (hF.comp (hw.comp (by fun_prop))),
      fun p t z => ?_⟩, fun p t => ?_⟩
    · simp only [hΨ, hwp]
    · simp [hΨ]
  have hH : P1WiH k δ fun p => Ψ (0, p.2, fun i => β (p.1 - s₀) * p1wiCo V i (h p)) := by
    refine ⟨hδ, SFT.Orbit.nem hk hδ hN ((0 : ℝ), v), ?_⟩
    filter_upwards [SFT.Orbit.val_nem hk hδ hN ((0 : ℝ), v), ae_all_iff.2 hv] with p e1 e2
    rw [e1]
    simp only [e2]
  refine (hH.cut s).congr' fun p => ?_
  by_cases hps : p.1 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hps
    have e : β (p.1 - s₀) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [hΨ, e, one_mul, p1wiCo_sum]

end Cylinder

/-! ## 2. Parametrizations of an orbit -/

section Loops

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

/-- `t ↦ γ(t + θ)`. -/
def loopRot (γ : EmbeddedLoop E Q) (θ : S¹) : EmbeddedLoop E Q := by
  refine ⟨fun t => γ.1 (t + θ), ?_⟩
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have e : (fun t : ℝ => γ.1 ((t : S¹) + (θ : S¹))) = (fun t : ℝ => γ.1 (t : S¹)) ∘ fun t : ℝ => t + θ := by
    funext t; rfl
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t + θ :=
    contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
  refine ⟨?_, fun t t' h => add_right_cancel (γ.2.inj h), fun t => ?_⟩
  · exact (congrArg (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞) e).mpr (γ.2.smooth.comp hsm)
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + θ) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).add_const θ).hasMFDerivAt
    have h2 := (γ.2.smooth.mdifferentiable (by simp) (t + θ)).hasMFDerivAt.comp t h1
    intro h0
    refine γ.2.immersion (t + θ) ?_
    have h3 := h2.mfderiv
    rw [← e] at h3
    have h4 := h3.symm.trans h0
    exact h4

@[simp] lemma loopRot_apply (γ : EmbeddedLoop E Q) (θ t : S¹) : (loopRot γ θ).1 t = γ.1 (t + θ) := rfl

theorem loopRot_mem {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (h : γ ∈ P.reps) (θ : S¹) : loopRot γ θ ∈ P.reps :=
  (P.mem_reps_iff h).2 ⟨θ, fun _ => rfl⟩

theorem exists_loopRot {P : PeriodicOrbit E Q} {γ γ' : EmbeddedLoop E Q} (h : γ ∈ P.reps) (h' : γ' ∈ P.reps) :
    ∃ θ, γ' = loopRot γ θ := by
  obtain ⟨θ, hθ⟩ := (P.mem_reps_iff h).1 h'
  exact ⟨θ, Subtype.ext (funext hθ)⟩

theorem _root_.SFT.IsEmbeddedLoop.continuous {γ : S¹ → Q} (h : IsEmbeddedLoop E γ) : Continuous γ :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 h.smooth.continuous

/-- The sign of a puncture. -/
def IsEndSign (ε : ℝ) : Prop := ε = 1 ∨ ε = -1

lemma IsEndSign.mul_self {ε : ℝ} (h : IsEndSign ε) : ε * ε = 1 := by rcases h with rfl | rfl <;> norm_num

lemma IsEndSign.exists_int {ε : ℝ} (h : IsEndSign ε) (k : ℕ) : ∃ n : ℤ, ε * k = n := by
  rcases h with rfl | rfl
  · exact ⟨k, by simp⟩
  · exact ⟨-k, by simp⟩

lemma IsEndSign.coe_add {ε : ℝ} (h : IsEndSign ε) (k : ℕ) (t : ℝ) (n : ℤ) :
    ((ε * k * (t + n) : ℝ) : S¹) = ((ε * k * t : ℝ) : S¹) := by
  obtain ⟨m, hm⟩ := h.exists_int k
  rw [hm, show (m : ℝ) * (t + n) = m * t + ((m * n : ℤ) : ℝ) by push_cast; ring, AddCircle.coe_add]
  have : (((m * n : ℤ) : ℝ) : S¹) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨m * n, by simp⟩
  rw [this, add_zero]

lemma IsEndSign.coe_add_one {ε : ℝ} (h : IsEndSign ε) (k : ℕ) (t : ℝ) :
    ((ε * k * (t + 1) : ℝ) : S¹) = ((ε * k * t : ℝ) : S¹) := by
  have := h.coe_add k t 1
  simpa using this

end Loops

/-! ## 3. The condition at a puncture -/

section Ends

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

/-- `(a, u)` is of class `(k, δ)` at the puncture `x`, asymptotic to `P`; `ε = 1` at a positive, `ε = -1` at a
negative puncture. Positive polar coordinates are used in both cases. -/
def NodedSurface.HasEnd (X : NodedSurface) (k : ℕ) (δ ε : ℝ) (P : PeriodicOrbit E Q) (a : X.S → ℝ) (u : X.S → Q)
    (x : X.S) : Prop :=
  ∃ φ s₀, X.IsPolar φ s₀ x ∧ ∃ c : ℝ, ∃ γ ∈ P.reps,
    (MemH k δ fun p => Real.smoothTransition (p.1 - s₀) * (a (X.polar φ p) - (ε * P.T * p.1 + c))) ∧
    ∀ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → MemH k δ fun p => Real.smoothTransition (p.1 - s₀) *
      (f (u (X.polar φ p)) - f (γ.1 ((ε * P.k * p.2 : ℝ) : AddCircle (1 : ℝ))))

/-- The asymptotic constant in the polar coordinates of `φ`. -/
def NodedSurface.endConst (X : NodedSurface) (φ : OpenPartialHomeomorph X.S ℂ) (ε T : ℝ) (a : X.S → ℝ) : ℝ :=
  limUnder atTop fun s : ℝ => a (X.polar φ (s, 0)) - ε * T * s

/-- **The condition in the holomorphic coordinate `φ`**, with the constant `c` and the parametrization `γ`, for large `s`. -/
structure NodedSurface.EndRep (X : NodedSurface) (k : ℕ) (δ ε : ℝ) (P : PeriodicOrbit E Q) (a : X.S → ℝ) (u : X.S → Q)
    (φ : OpenPartialHomeomorph X.S ℂ) (c : ℝ) (γ : EmbeddedLoop E Q) : Prop where
  a_cls : P1WiEnd k δ fun p => a (X.polar φ p) - (ε * P.T * p.1 + c)
  u_cls : ∀ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    P1WiEnd k δ fun p => f (u (X.polar φ p)) - f (γ.1 ((ε * P.k * p.2 : ℝ) : S¹))

namespace NodedSurface

variable {X : NodedSurface} {k : ℕ} {δ ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q} {x : X.S}
  {φ φ' : OpenPartialHomeomorph X.S ℂ} {c : ℝ} {γ : EmbeddedLoop E Q}

/-- For a punctured neighbourhood `U` of `x` the points `σ(s, t)` lie in `U` for large `s`. -/
theorem IsHolChart.exists_polar_mem (hφ : X.IsHolChart φ x) {U : Set X.S} (hU : U ∈ 𝓝[≠] x) :
    ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ φ.target ∧ X.polar φ p ∈ U := by
  have : Nonempty X.S := ⟨x⟩
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  obtain ⟨s, hs⟩ := GWMemoir.General.exists_polar_mem (X := X.conn) hφ.1 hφ.2.1 hV
  refine ⟨s, fun p hp => ⟨(hs p hp).1, hVU ⟨(hs p hp).2, fun h => expPolar_ne_zero p ?_⟩⟩⟩
  have h1 : φ (φ.symm (expPolar p)) = φ x := congrArg φ h
  rw [φ.right_inv (hs p hp).1, hφ.2.1] at h1
  exact h1

theorem IsHolChart.holChart [Nonempty X.S] (hφ : X.IsHolChart φ x) : P1soHolChart X.conn φ :=
  p1jc_holChart (X := X.conn) hφ

/-- There is a holomorphic chart at every point. -/
theorem exists_isHolChart (X : NodedSurface) (x : X.S) : ∃ φ, X.IsHolChart φ x := by
  have : Nonempty X.S := ⟨x⟩
  obtain ⟨φ, h1, h2, h3⟩ := p1so_exists_holChart X.conn x
  exact ⟨φ, h1.isHolChart h2 h3⟩

/-- The change of two holomorphic coordinates. -/
theorem IsHolChart.analytic_change (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) :
    AnalyticAt ℂ (fun w => φ (φ'.symm w)) 0 ∧ φ (φ'.symm 0) = 0 ∧ deriv (fun w => φ (φ'.symm w)) 0 ≠ 0 := by
  have : Nonempty X.S := ⟨x⟩
  exact GWMemoir.General.analytic_change (X := X.conn) hφ.holChart hφ'.holChart hφ.1 hφ.2.1 hφ'.1 hφ'.2.1

/-- Readings in polar coordinates are continuous for large `s`. -/
theorem IsHolChart.continuousAt_read (hφ : X.IsHolChart φ x) {R : Type*} [TopologicalSpace R] {f : X.S → R}
    (hf : ∀ᶠ y in 𝓝[≠] x, ContinuousAt f y) :
    ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → ContinuousAt (fun q => f (X.polar φ q)) p := by
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem hf
  refine ⟨s, fun p hp => ContinuousAt.comp (g := f) (hs p hp).2 ?_⟩
  exact ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm (hs p hp).1) continuous_expPolar.continuousAt

theorem contDiff_loop (γ : EmbeddedLoop E Q) (m : ℝ) {f : Q → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiff ℝ ∞ fun t : ℝ => f (γ.1 ((m * t : ℝ) : S¹)) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => f (γ.1 (t : S¹)) := contMDiff_iff_contDiff.1 (hf.comp γ.2.smooth)
  exact h1.comp (contDiff_const.mul contDiff_id)

/-- `HasEnd` gives the condition for large `s`, in some holomorphic coordinate. -/
theorem HasEnd.exists_rep (hε : IsEndSign ε) (hδ : 0 ≤ δ) (ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt a y)
    (hu : ∀ᶠ y in 𝓝[≠] x, ContinuousAt u y) (h : X.HasEnd k δ ε P a u x) :
    ∃ φ, X.IsHolChart φ x ∧ ∃ c, ∃ γ ∈ P.reps, X.EndRep k δ ε P a u φ c γ := by
  obtain ⟨φ, s₀, hφ, c, γ, hγ, h1, h2⟩ := h
  obtain ⟨s₁, hs₁⟩ := hφ.1.continuousAt_read ha
  obtain ⟨s₂, hs₂⟩ := hφ.1.continuousAt_read hu
  refine ⟨φ, hφ.1, c, γ, hγ, ?_, fun f hf => ?_⟩
  · refine end_of_memH hδ h1 (s₁ := s₁) (fun p hp => (hs₁ p hp).sub (by fun_prop)) fun s t _ => ?_
    simp only [polar_add_one]
  · refine end_of_memH hδ (h2 f hf) (s₁ := s₂) (fun p hp => ?_) fun s t _ => ?_
    · exact (hf.continuous.continuousAt.comp (hs₂ p hp)).sub
        ((contDiff_loop γ _ hf).continuous.comp continuous_snd).continuousAt
    · simp only [polar_add_one, hε.coe_add_one]

/-- **The change of the holomorphic coordinate**: with `ψ = φ ∘ φ'⁻¹`, `ψ'(0) = e^{-2πz}`, the constant becomes
`c + ε T Re z`, and the parametrization of the orbit becomes `γ(· + ε k Im z)`. -/
theorem EndRep.change (hε : IsEndSign ε) (hk : 2 ≤ k) (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) (hφ : X.IsHolChart φ x)
    (hφ' : X.IsHolChart φ' x) (h : X.EndRep k δ ε P a u φ c γ) :
    ∃ z : ℂ, deriv (fun w => φ (φ'.symm w)) 0 = Complex.exp (-2 * Real.pi * z) ∧
      X.EndRep k δ ε P a u φ' (c + ε * P.T * z.re) (loopRot γ ((ε * P.k * z.im : ℝ) : S¹)) := by
  obtain ⟨hψ, hψ0, hd⟩ := hφ.analytic_change hφ'
  obtain ⟨g, hg, hgψ, hg0⟩ := exists_log hψ hψ0 hd
  refine ⟨g 0, hg0, ?_, fun f hf => ?_⟩
  all_goals
    obtain ⟨s₁, hs₁⟩ := hφ'.exists_polar_mem (mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hφ.1))
    obtain ⟨s₂, hs₂⟩ := AreaR.areaR_exists_s_mem hgψ
    have hpt : ∀ p : ℝ × ℝ, max s₁ s₂ ≤ p.1 →
        X.polar φ (p.1 + (g (expPolar p)).re, p.2 + (g (expPolar p)).im) = X.polar φ' p := fun p hp => by
      have e1 := hs₂ p ((le_max_right _ _).trans hp)
      have e2 := (hs₁ p ((le_max_left _ _).trans hp)).2
      rw [polar, ← expPolar_mul_exp, ← e1]
      exact φ.left_inv e2
    have hre : ContDiff ℝ ∞ fun w => (g w).re := Complex.reCLM.contDiff.comp hg
    have him : ContDiff ℝ ∞ fun w => (g w).im := Complex.imCLM.contDiff.comp hg
  · have h1 := p1wi_end_transfer h.a_cls hψ hψ0 hd (s₂ := s₂)
      (F' := fun p => a (X.polar φ (p.1 + (g (expPolar p)).re, p.2 + (g (expPolar p)).im)) -
        (ε * P.T * (p.1 + (g (expPolar p)).re) + c)) fun p q hp hq => by
      have e1 : expPolar q = expPolar (p.1 + (g (expPolar p)).re, p.2 + (g (expPolar p)).im) := by
        rw [← expPolar_mul_exp, hq]; exact hs₂ p hp
      simp only [polar, e1, (expPolar_injOn e1).1]
    have h2 : P1WiEnd k δ fun p => ε * P.T * (g (expPolar p)).re - ε * P.T * (g 0).re :=
      EndClass.of_smooth (g := fun w => ε * P.T * (g w).re) hδ hδ' (Eventually.of_forall fun w =>
        (contDiff_const.mul hre).contDiffAt)
    refine (h1.add h2).congr (s₁ := max s₁ s₂) fun p hp => ?_
    rw [hpt p hp]; ring
  · have h1 := p1wi_end_transfer (h.u_cls f hf) hψ hψ0 hd (s₂ := s₂)
      (F' := fun p => f (u (X.polar φ (p.1 + (g (expPolar p)).re, p.2 + (g (expPolar p)).im))) -
        f (γ.1 ((ε * P.k * (p.2 + (g (expPolar p)).im) : ℝ) : S¹))) fun p q hp hq => by
      have e1 : expPolar q = expPolar (p.1 + (g (expPolar p)).re, p.2 + (g (expPolar p)).im) := by
        rw [← expPolar_mul_exp, hq]; exact hs₂ p hp
      obtain ⟨-, n, hn⟩ := expPolar_injOn e1
      simp only [polar, e1, hn, hε.coe_add]
    have hl : ContDiff ℝ ∞ fun t : ℝ => f (γ.1 ((ε * P.k * t : ℝ) : S¹)) := contDiff_loop γ _ hf
    have h2 : P1WiEnd k δ fun p : ℝ × ℝ => f (γ.1 ((ε * P.k * (p.2 + (g (expPolar p)).im) : ℝ) : S¹)) -
        f (γ.1 ((ε * P.k * (p.2 + (g 0).im) : ℝ) : S¹)) := by
      refine end_of_smooth hk hδ hδ' (g := fun q : ℝ × ℂ => f (γ.1 ((ε * P.k * (q.1 + (g q.2).im) : ℝ) : S¹)) -
        f (γ.1 ((ε * P.k * (q.1 + (g 0).im) : ℝ) : S¹))) ?_ (fun t w => ?_) fun t => sub_self _
      · exact (hl.comp (contDiff_fst.add (him.comp contDiff_snd))).sub (hl.comp (contDiff_fst.add contDiff_const))
      · have e : ∀ x : ℝ, t + 1 + x = t + x + 1 := fun x => by ring
        simp only [e, hε.coe_add_one]
    refine (h1.add h2).congr (s₁ := max s₁ s₂) fun p hp => ?_
    rw [hpt p hp, loopRot_apply, ← AddCircle.coe_add, ← mul_add]
    ring

theorem continuous_param (γ : EmbeddedLoop E Q) (m : ℝ) : Continuous fun t : ℝ => γ.1 ((m * t : ℝ) : S¹) :=
  γ.2.continuous.comp ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))

section Finite

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]

/-- **`u(σ(s, t)) → γ(ε k t)` for `s → ∞`, uniformly in `t`.** -/
theorem EndRep.eventually_mem (hk : 3 ≤ k) (h : X.EndRep k δ ε P a u φ c γ) {W : ℝ → Set Q}
    (hW : IsOpen {z : ℝ × Q | z.2 ∈ W z.1}) (hp : ∀ t, W (t + 1) = W t)
    (hγ : ∀ t : ℝ, γ.1 ((ε * P.k * t : ℝ) : S¹) ∈ W t) :
    ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → u (X.polar φ p) ∈ W p.2 := by
  have key : ∀ t₀ : ℝ, ∃ I ∈ 𝓝 t₀, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → p.2 ∈ I → u (X.polar φ p) ∈ W p.2 := by
    intro t₀
    obtain ⟨I, hI, V, hV, hIV⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds (show (t₀, _) ∈ {z : ℝ × Q | z.2 ∈ W z.1} from hγ t₀))
    obtain ⟨f, hf, hf1, -, hf0⟩ := exists_bump_mem E hV
    have h1 : ∀ᶠ t in 𝓝 t₀, 1 / 2 < f (γ.1 ((ε * P.k * t : ℝ) : S¹)) := by
      refine (hf.continuous.comp (continuous_param γ _)).continuousAt.eventually (lt_mem_nhds ?_)
      change (1 : ℝ) / 2 < f (γ.1 ((ε * P.k * t₀ : ℝ) : S¹))
      rw [hf1.self_of_nhds]; norm_num
    obtain ⟨s, hs⟩ := eventually_lt_of_end hk (h.u_cls f hf) (show (0 : ℝ) < 1 / 2 by norm_num)
    refine ⟨I ∩ {t | 1 / 2 < f (γ.1 ((ε * P.k * t : ℝ) : S¹))}, inter_mem hI h1, s, fun p hps ht => ?_⟩
    have h2 := (abs_lt.1 (hs p hps)).1
    have h3 : 1 / 2 < f (γ.1 ((ε * P.k * p.2 : ℝ) : S¹)) := ht.2
    exact hIV (show (p.2, u (X.polar φ p)) ∈ I ×ˢ V from ⟨ht.1, hf0 _ (by linarith)⟩)
  choose I hI s hs using key
  obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover I fun x _ => hI x
  obtain ⟨S, hS⟩ := (t.finite_toSet.image s).bddAbove
  refine ⟨S, fun p hp' => ?_⟩
  have h0 : Int.fract p.2 ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨x, hx, hxI⟩ := mem_iUnion₂.1 (ht h0)
  have h1 := hs x (p.1, Int.fract p.2) ((hS ⟨x, hx, rfl⟩).trans hp') hxI
  have hWp : Function.Periodic W 1 := hp
  have h2 : W (Int.fract p.2) = W p.2 := by
    have := hWp.sub_int_mul_eq (x := p.2) ⌊p.2⌋
    rwa [mul_one] at this
  have h3 : X.polar φ (p.1, Int.fract p.2) = X.polar φ p := by
    have hpp : Function.Periodic (fun t => X.polar φ (p.1, t)) 1 := fun t => X.polar_add_one φ p.1 t
    have := hpp.sub_int_mul_eq (x := p.2) ⌊p.2⌋
    rwa [mul_one] at this
  rw [h3] at h1
  exact h2 ▸ h1

theorem EndRep.tendsto_u (hk : 3 ≤ k) (h : X.EndRep k δ ε P a u φ c γ) (t : ℝ) :
    Tendsto (fun s : ℝ => u (X.polar φ (s, t))) atTop (𝓝 (γ.1 ((ε * P.k * t : ℝ) : S¹))) := by
  intro U hU
  obtain ⟨f, hf, hf1, -, hf0⟩ := exists_bump_mem E hU
  obtain ⟨s, hs⟩ := eventually_lt_of_end hk (h.u_cls f hf) one_pos
  refine mem_map.2 (mem_of_superset (Ici_mem_atTop s) fun r hr => hf0 _ fun h0 => ?_)
  have := hs (r, t) hr
  rw [h0, hf1.self_of_nhds] at this
  norm_num at this

/-- **One cut-off for all functions `f`.** -/
theorem EndRep.exists_uniform (hε : IsEndSign ε) (hk : 3 ≤ k) (h : X.EndRep k δ ε P a u φ c γ) :
    ∃ s₀ : ℝ, ∀ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → ∀ s, s₀ ≤ s → MemH k δ fun p => β (p.1 - s) *
      (f (u (X.polar φ p)) - f (γ.1 ((ε * P.k * p.2 : ℝ) : S¹))) := by
  have hδ := h.a_cls.nonneg
  obtain ⟨ι, _, e, U, O, he, hU, hKU, hO, heO, hread⟩ := exists_reading (E := E) (isCompact_range γ.2.continuous)
  set w : ℝ → ι → E × ℝ := fun t => e (γ.1 ((ε * P.k * t : ℝ) : S¹)) with hw
  have hwc : ContDiff ℝ ∞ w := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => e (γ.1 (t : S¹)) := contMDiff_iff_contDiff.1 (he.comp γ.2.smooth)
    exact h1.comp (contDiff_const.mul contDiff_id)
  have hwp : ∀ t, w (t + 1) = w t := fun t => by simp only [hw, hε.coe_add_one]
  have hh : P1WiEnd k δ fun p : ℝ × ℝ => e (u (X.polar φ p)) - w p.2 := by
    refine end_of_coords hδ fun ℓ => ?_
    simp only [map_sub]
    exact h.u_cls (fun q => ℓ (e q)) (ℓ.contDiff.contMDiff.comp he)
  obtain ⟨s₁, hs₁⟩ := end_comp_loop (by omega) hh hwc hwp
  obtain ⟨s₂, hs₂⟩ := h.eventually_mem hk (W := fun _ => U) (hU.preimage continuous_snd) (fun _ => rfl)
    fun t => hKU ⟨_, rfl⟩
  -- a neighbourhood of the loop in `O`
  have hC : IsCompact (range fun t : S¹ => e (γ.1 t)) := isCompact_range (he.continuous.comp γ.2.continuous)
  have hCO : (range fun t : S¹ => e (γ.1 t)) ⊆ O := by
    rintro _ ⟨t, rfl⟩; exact heO _ (hKU ⟨t, rfl⟩)
  obtain ⟨r, hr, hrO⟩ := hC.exists_cthickening_subset_open hO hCO
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ι → E × ℝ) (n := (⊤ : ℕ∞))
    (s := (Metric.thickening r (range fun t : S¹ => e (γ.1 t)))ᶜ)
    (t := Metric.cthickening (r / 2) (range fun t : S¹ => e (γ.1 t)))
    Metric.isOpen_thickening.isClosed_compl Metric.isClosed_cthickening
    (disjoint_compl_left_iff_subset.2 (Metric.cthickening_subset_thickening' hr (by linarith) _))
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  have hχO : ∀ y, y ∉ O → (χ : (ι → E × ℝ) → ℝ) =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [Metric.isClosed_cthickening.isOpen_compl.mem_nhds fun h => hy (hrO h)] with z hz
    exact hχ0 fun h => hz (Metric.thickening_subset_cthickening _ _ h)
  obtain ⟨s₃, hs₃⟩ := (show EndClass k δ (fun p : ℝ × ℝ => e (u (X.polar φ p)) - w p.2) 0 from
    P1WiEnd.congr hh (s₁ := 0) fun p _ => (sub_zero _).symm).eventually hk
      (Metric.ball_mem_nhds 0 (show 0 < r / 2 by positivity))
  refine ⟨max s₁ (max s₂ s₃), fun f hf s hs => ?_⟩
  obtain ⟨F, hF, hFe⟩ := hread f hf
  have hFs : ContDiff ℝ ∞ fun y => χ y * F y := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ O
    · exact hχs.contDiffAt.mul (hF.contDiffAt (hO.mem_nhds hy))
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [hχO y hy] with z hz
      rw [hz, zero_mul]
  refine ((hs₁ _ hFs s ((le_max_left _ _).trans hs)).congr' fun p => ?_).memH
  by_cases hps : p.1 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hps
    have h2 := hs₂ p (((le_max_left _ _).trans (le_max_right _ _)).trans (hs.trans hps.le))
    have h3 := hs₃ p (((le_max_right _ _).trans (le_max_right _ _)).trans (hs.trans hps.le))
    have hwm : w p.2 ∈ range fun t : S¹ => e (γ.1 t) := ⟨_, rfl⟩
    have h4 : χ (w p.2) = 1 := hχ1 (Metric.self_subset_cthickening _ hwm)
    have h5 : χ (e (u (X.polar φ p))) = 1 := by
      refine hχ1 (Metric.mem_cthickening_of_dist_le _ _ _ _ hwm ?_)
      rw [dist_eq_norm]; exact (mem_ball_zero_iff.1 h3).le
    rw [add_sub_cancel, h4, h5, one_mul, one_mul, hFe _ h2, hFe _ (hKU ⟨_, rfl⟩)]

/-- **The condition for large `s` gives `HasEnd`.** -/
theorem EndRep.hasEnd (hε : IsEndSign ε) (hk : 3 ≤ k) (hφ : X.IsHolChart φ x) (hγ : γ ∈ P.reps)
    (h : X.EndRep k δ ε P a u φ c γ) : X.HasEnd k δ ε P a u x := by
  obtain ⟨s₀, h0⟩ := h.exists_uniform hε hk
  obtain ⟨s₁, h1⟩ := exists_memH_of_end h.a_cls
  obtain ⟨s₂, h2⟩ := hφ.exists_polar_mem univ_mem
  set s := max (max s₀ s₁) s₂
  exact ⟨φ, s, ⟨hφ, fun p hp => (h2 p ((le_max_right _ _).trans hp)).1⟩, c, γ, hγ,
    h1 s ((le_max_right _ _).trans (le_max_left _ _)), fun f hf => h0 f hf s ((le_max_left _ _).trans (le_max_left _ _))⟩

end Finite

/-- **The condition does not depend on the holomorphic coordinate**: it holds in every one, for large `s`. -/
theorem HasEnd.read (hε : IsEndSign ε) (hk : 2 ≤ k) (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi)
    (ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt a y) (hu : ∀ᶠ y in 𝓝[≠] x, ContinuousAt u y) (h : X.HasEnd k δ ε P a u x)
    (hφ' : X.IsHolChart φ' x) : ∃ c, ∃ γ ∈ P.reps, X.EndRep k δ ε P a u φ' c γ := by
  obtain ⟨φ, hφ, c, γ, hγ, h1⟩ := h.exists_rep hε hδ ha hu
  obtain ⟨z, -, h2⟩ := h1.change hε hk hδ hδ' hφ hφ'
  exact ⟨_, _, loopRot_mem hγ _, h2⟩

/-- The class does not depend on the values at `x`, nor on those away from `x`. -/
theorem EndRep.congr (hφ : X.IsHolChart φ x) (h : X.EndRep k δ ε P a u φ c γ) {a' : X.S → ℝ} {u' : X.S → Q}
    (ha : ∀ᶠ y in 𝓝[≠] x, a' y = a y) (hu : ∀ᶠ y in 𝓝[≠] x, u' y = u y) : X.EndRep k δ ε P a' u' φ c γ := by
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem ha
  obtain ⟨s', hs'⟩ := hφ.exists_polar_mem hu
  refine ⟨h.a_cls.congr (s₁ := s) fun p hp => ?_, fun f hf => (h.u_cls f hf).congr (s₁ := s') fun p hp => ?_⟩
  · rw [show a' _ = a _ from (hs p hp).2]
  · rw [show u' _ = u _ from (hs' p hp).2]

theorem HasEnd.congr (hδ : 0 ≤ δ) (h : X.HasEnd k δ ε P a u x) {a' : X.S → ℝ} {u' : X.S → Q}
    (ha : ∀ᶠ y in 𝓝[≠] x, a' y = a y) (hu : ∀ᶠ y in 𝓝[≠] x, u' y = u y) : X.HasEnd k δ ε P a' u' x := by
  obtain ⟨φ, s₀, hφ, c, γ, hγ, h1, h2⟩ := h
  obtain ⟨s₁, hs₁⟩ := hφ.1.exists_polar_mem (ha.and hu)
  set s := max (s₀ + 1) s₁
  refine ⟨φ, s, ⟨hφ.1, fun p hp => hφ.2 p (by linarith [le_max_left (s₀ + 1) s₁])⟩, c, γ, hγ, ?_, fun f hf => ?_⟩
  · refine (congrArg (MemH k δ) (funext fun p => ?_)).mp (memH_cut hδ h1 s)
    refine (p1wi_beta_mul (le_max_left _ _) _).trans ?_
    by_cases hp : p.1 ≤ s
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
    · rw [show a' _ = a _ from (hs₁ p ((le_max_right _ _).trans (not_le.1 hp).le)).2.1]
  · refine (congrArg (MemH k δ) (funext fun p => ?_)).mp (memH_cut hδ (h2 f hf) s)
    refine (p1wi_beta_mul (le_max_left _ _) _).trans ?_
    by_cases hp : p.1 ≤ s
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
    · rw [show u' _ = u _ from (hs₁ p ((le_max_right _ _).trans (not_le.1 hp).le)).2.2]

/-- A shift of `a` changes the constant. -/
theorem HasEnd.add_const (h : X.HasEnd k δ ε P a u x) (d : ℝ) : X.HasEnd k δ ε P (fun y => a y + d) u x := by
  obtain ⟨φ, s₀, hφ, c, γ, hγ, h1, h2⟩ := h
  refine ⟨φ, s₀, hφ, c + d, γ, hγ, ?_, h2⟩
  refine (congrArg (MemH k δ) (funext fun p => ?_)).mp h1
  ring

/-- **Invariance under isomorphisms.** -/
theorem HasEnd.comp_iso {Y : NodedSurface} (e : X.Iso Y) {b : Y.S → ℝ} {v : Y.S → Q} (h : Y.HasEnd k δ ε P b v (e.φ x)) :
    X.HasEnd k δ ε P (fun y => b (e.φ y)) (fun y => v (e.φ y)) x := by
  obtain ⟨φ, s₀, hφ, c, γ, hγ, h1, h2⟩ := h
  refine ⟨e.chart φ, s₀, hφ.comp_iso e, c, γ, hγ, ?_, fun f hf => ?_⟩
  · simp only [e.φ_polar]; exact h1
  · simp only [e.φ_polar]; exact h2 f hf

/-! ## 4. The constant, and uniqueness of the orbit -/

theorem EndRep.tendsto_a (hk : 3 ≤ k) (h : X.EndRep k δ ε P a u φ c γ) (t : ℝ) :
    Tendsto (fun s : ℝ => a (X.polar φ (s, t)) - ε * P.T * s) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨s, hs⟩ := eventually_lt_of_end hk h.a_cls hη
  refine ⟨s, fun r hr => ?_⟩
  have := hs (r, t) hr
  rw [Real.dist_eq]
  convert this using 2
  ring

/-- **The asymptotic constant converges**, and is the constant `c` of the coordinate. -/
theorem EndRep.endConst_eq (hk : 3 ≤ k) (h : X.EndRep k δ ε P a u φ c γ) : X.endConst φ ε P.T a = c :=
  (h.tendsto_a hk 0).limUnder_eq

/-- Two embedded loops with `γ(kt) = γ'(k't)` for all `t`, `k, k' ≥ 1`, are equal, and `k = k'`. -/
theorem loop_eq_of_cover {γ γ' : EmbeddedLoop E Q} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (h : ∀ t : ℝ, γ.1 ((k * t : ℝ) : S¹) = γ'.1 ((k' * t : ℝ) : S¹)) : k = k' ∧ γ = γ' := by
  have key : ∀ {γ γ' : EmbeddedLoop E Q} {k k' : ℕ}, 1 ≤ k → 1 ≤ k' →
      (∀ t : ℝ, γ.1 ((k * t : ℝ) : S¹) = γ'.1 ((k' * t : ℝ) : S¹)) → k ∣ k' := by
    intro γ γ' k k' hk hk' h
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have h1 := h (1 / k)
    have h0 := h 0
    rw [mul_one_div_cancel hk0, show ((1 : ℝ) : S¹) = 0 from AddCircle.coe_period 1] at h1
    rw [mul_zero, mul_zero, AddCircle.coe_zero, h1] at h0
    have h2 := γ'.2.inj h0
    rw [AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    have h3 : (k' : ℝ) = n * k := by
      rw [zsmul_eq_mul, mul_one] at hn; rw [hn]; field_simp
    have h4 : (k' : ℤ) = n * k := by exact_mod_cast h3
    exact Int.natCast_dvd_natCast.1 ⟨n, by rw [h4, mul_comm]⟩
  have e : k = k' := Nat.dvd_antisymm (key hk hk' h) (key hk' hk fun t => (h t).symm)
  subst e
  refine ⟨rfl, Subtype.ext (funext fun t => ?_)⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have := h (t / k)
  rwa [mul_div_cancel₀ _ hk0] at this

/-- **The sign, the periodic orbit, the constant and the parametrization are determined by the map and the coordinate.** -/
theorem EndRep.unique [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] (hk : 3 ≤ k) {ε' δ' : ℝ} {k' : ℕ}
    (hk' : 3 ≤ k') {P' : PeriodicOrbit E Q} {c' : ℝ} {γ' : EmbeddedLoop E Q} (hε : IsEndSign ε) (hε' : IsEndSign ε')
    (hγ : γ ∈ P.reps) (hγ' : γ' ∈ P'.reps) (h : X.EndRep k δ ε P a u φ c γ) (h' : X.EndRep k' δ' ε' P' a u φ c' γ') :
    ε = ε' ∧ P = P' ∧ c = c' ∧ γ = γ' := by
  have h1 : Tendsto (fun s : ℝ => (ε' * P'.T - ε * P.T) * s) atTop (𝓝 (c - c')) := by
    refine ((h.tendsto_a hk 0).sub (h'.tendsto_a hk' 0)).congr fun s => ?_
    ring
  have h2 : ε' * P'.T - ε * P.T = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · exact not_tendsto_nhds_of_tendsto_atBot (tendsto_id.const_mul_atTop_of_neg h0) _ h1
    · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_id.const_mul_atTop h0) _ h1
  have hεε : ε = ε' := by
    have hT := P.T_pos
    have hT' := P'.T_pos
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> first | rfl | (exfalso; linarith)
  subst hεε
  have hTT : P.T = P'.T := by rcases hε with rfl | rfl <;> linarith
  have hcc : c = c' := by
    rw [h2] at h1
    simp only [zero_mul] at h1
    linarith [tendsto_nhds_unique h1 tendsto_const_nhds]
  have hu : ∀ t : ℝ, γ.1 ((ε * P.k * t : ℝ) : S¹) = γ'.1 ((ε * P'.k * t : ℝ) : S¹) := fun t =>
    tendsto_nhds_unique (h.tendsto_u hk t) (h'.tendsto_u hk' t)
  obtain ⟨hkk, hγγ⟩ := loop_eq_of_cover P.one_le P'.one_le (γ := γ) (γ' := γ') fun t => by
    have := hu (ε * t)
    have e : ∀ x : ℝ, ε * x * (ε * t) = x * t := fun x => by
      calc ε * x * (ε * t) = ε * ε * (x * t) := by ring
        _ = _ := by rw [hε.mul_self, one_mul]
    rwa [e, e] at this
  subst hγγ
  refine ⟨rfl, ?_, hcc, rfl⟩
  obtain ⟨cls, T, k, _, _⟩ := P
  obtain ⟨cls', T', k', _, _⟩ := P'
  obtain rfl : cls = cls' := (show ⟦γ⟧ = cls from hγ).symm.trans hγ'
  obtain rfl : T = T' := hTT
  obtain rfl : k = k' := hkk
  rfl

/-- **The sign of a puncture and its periodic orbit are determined by the map.** -/
theorem HasEnd.unique [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] (hk : 3 ≤ k) (hδ : 0 ≤ δ)
    (hδ' : δ < 2 * Real.pi) {ε' δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₁' : δ₁ < 2 * Real.pi) {P' : PeriodicOrbit E Q}
    (hε : IsEndSign ε) (hε' : IsEndSign ε') (ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt a y) (hu : ∀ᶠ y in 𝓝[≠] x, ContinuousAt u y)
    (h : X.HasEnd k δ ε P a u x) (h' : X.HasEnd k δ₁ ε' P' a u x) : ε = ε' ∧ P = P' := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  obtain ⟨c, γ, hγ, h1⟩ := h.read hε (by omega) hδ hδ' ha hu hφ
  obtain ⟨c', γ', hγ', h1'⟩ := h'.read hε' (by omega) hδ₁ hδ₁' ha hu hφ
  have := h1.unique hk hk hε hε' hγ hγ' h1'
  exact ⟨this.1, this.2.1⟩

end NodedSurface

end Ends

end SFT

import GWMemoir.General.LiftedFormRecovery

/-!
# From the surface to the blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.4 (the spaces of `(0,1)`-forms)
and the proof of Proposition 3.39.  Let `ξ(x)` be a family of forms along `u` which is sc-smooth near every point of `S`
which is not nodal.  The functions which represent `ξ(x)` on the discs of the atlas, and on the compact parts
of the necks, are sc-smooth in `x`.

* **`exists_isScCyl_of_periodic`**: a function on the cylinder which is sc-smooth near every point is sc-smooth after
  multiplication by a function `b(s)` with compact support;
* `SurfFormAt.scFormAt_paramRead`: the reading of the forms in a parametrization of a holomorphic chart;
* **`exists_isScCyl_discBlock`**, **`exists_isScCyl_neck_compact`**: the statements above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart

private instance finrankE2''' : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩

/-! ## 1. Functions on the cylinder -/

section Cylinder

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : ScBanach} {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ} {x₀ : X 0} {U : Set (X 0)}

/-- A smooth function of `t` which is `1` on `[1/6, 5/6]` and carried by `[1/12, 11/12]`. -/
private def midCut (t : ℝ) : ℝ := Real.smoothTransition (12 * t - 1) * Real.smoothTransition (11 - 12 * t)

private lemma contDiff_midCut : ContDiff ℝ ∞ midCut :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private lemma midCut_eq_one {t : ℝ} (h : t ∈ Icc (1 / 6 : ℝ) (5 / 6)) : midCut t = 1 := by
  rw [midCut, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (by linarith [h.2]), one_mul]

private lemma midCut_eq_zero {t : ℝ} (h : t ∉ Icc (1 / 12 : ℝ) (11 / 12)) : midCut t = 0 := by
  rw [midCut]
  by_cases h1 : t < 1 / 12
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h2 : 11 / 12 < t := by by_contra h2; exact h ⟨not_lt.1 h1, not_lt.1 h2⟩
    rw [Real.smoothTransition.zero_of_nonpos (x := 11 - 12 * t) (by linarith), mul_zero]

/-- A smooth function of period one which vanishes near the integers; `perCut t + perCut (t + 1/2)` is positive. -/
private def perCut (t : ℝ) : ℝ := Real.smoothTransition (1 / 2 - Real.cos (2 * Real.pi * t))

private lemma contDiff_perCut : ContDiff ℝ ∞ perCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

private lemma perCut_add_one (t : ℝ) : perCut (t + 1) = perCut t := by
  rw [perCut, perCut, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma half_le_cos {y : ℝ} (h : |y| ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos y := by
  rw [← Real.cos_pi_div_three, ← Real.cos_abs y]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [Real.pi_pos]) h

private lemma perCut_eq_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : t ∉ Icc (1 / 6 : ℝ) (5 / 6)) : perCut t = 0 := by
  have hpi := Real.pi_pos
  refine Real.smoothTransition.zero_of_nonpos ?_
  have key : 1 / 2 ≤ Real.cos (2 * Real.pi * t) := by
    by_cases h2 : t < 1 / 6
    · refine half_le_cos ?_
      rw [abs_of_nonneg (by positivity)]; nlinarith
    · have h3 : 5 / 6 < t := by by_contra h3; exact h ⟨not_lt.1 h2, not_lt.1 h3⟩
      rw [← Real.cos_sub_two_pi]
      refine half_le_cos ?_
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
  linarith

private lemma perCut_half (t : ℝ) : perCut (t + 1 / 2) = Real.smoothTransition (1 / 2 + Real.cos (2 * Real.pi * t)) := by
  rw [perCut, show 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi by ring, Real.cos_add_pi]
  ring_nf

private lemma perCut_sum (t : ℝ) : perCut t + perCut (t + 1 / 2) = 1 := by
  have e : ∀ y : ℝ, Real.smoothTransition (1 / 2 - y) + Real.smoothTransition (1 / 2 + y) = 1 := fun y => by
    have h1 := Real.smoothTransition.pos_denom (1 / 2 - y)
    have e1 : 1 - (1 / 2 - y) = 1 / 2 + y := by ring
    have e2 : 1 - (1 / 2 + y) = 1 / 2 - y := by ring
    rw [Real.smoothTransition, Real.smoothTransition, e2, e1]
    rw [e1] at h1
    rw [add_comm (expNegInvGlue (1 / 2 + y)), ← add_div, div_self h1.ne']
  rw [perCut_half]; exact e _

/-- **Functions on the cylinder which are sc-smooth near every point** are sc-smooth, for `x` near `x₀`, after the
multiplication by a smooth function `b(s)` with compact support. -/
theorem exists_isScCyl_of_periodic {F : X 0 → ℝ × ℝ → V} (hper : ∀ x s t, F x (s, t + 1) = F x (s, t)) {a c : ℝ}
    (hF : ∀ p : ℝ × ℝ, p.1 ∈ Icc a c → ScFormAt k δ h0 hmono (fun x z => F x (z.re, z.im)) x₀ (p.1 + p.2 * Complex.I))
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbs : ∀ s, s ∉ Icc a c → b s = 0) :
    ∃ N : Set (X 0), IsOpen N ∧ x₀ ∈ N ∧ IsScCyl δ h0 hmono k N fun x p => b p.1 • F x p := by
  let K : Set (ℝ × ℝ) := Icc a c ×ˢ Icc (1 / 12 : ℝ) (11 / 12)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKs : K ⊆ openStrip := fun p hp => ⟨mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  let g : ℝ × ℝ → ℝ := fun p => b p.1 * perCut p.2 * midCut p.2
  have hg : ContDiff ℝ ∞ g :=
    ((hb.comp contDiff_fst).mul (contDiff_perCut.comp contDiff_snd)).mul (contDiff_midCut.comp contDiff_snd)
  have hg0 : ∀ p, p ∉ K → g p = 0 := fun p hp => by
    by_cases h1 : p.1 ∈ Icc a c
    · have h2 : p.2 ∉ Icc (1 / 12 : ℝ) (11 / 12) := fun h2 => hp ⟨h1, h2⟩
      simp only [g, midCut_eq_zero h2, mul_zero]
    · simp only [g, hbs _ h1, zero_mul]
  have key : ∀ {G : X 0 → ℝ × ℝ → V}, (∀ p : ℝ × ℝ, p.1 ∈ Icc a c → ScFormAt k δ h0 hmono
      (fun x z => G x (z.re, z.im)) x₀ (p.1 + p.2 * Complex.I)) →
      ∃ N : Set (X 0), IsOpen N ∧ x₀ ∈ N ∧ IsScCyl δ h0 hmono k N fun x p => (b p.1 * perCut p.2) • G x p := by
    intro G hG
    obtain ⟨N, h1, h2, h3⟩ := exists_isScCyl_of_scFormAt hK hKs (fun p hp => hG p hp.1) hg hg0
    refine ⟨N, h1, h2, h3.congr_ae fun x _ => ?_⟩
    filter_upwards [ae_snd_mem] with p hp
    by_cases h4 : p.2 ∈ Icc (1 / 6 : ℝ) (5 / 6)
    · simp only [g, midCut_eq_one h4, mul_one]
    · simp only [g, perCut_eq_zero hp.1.le hp.2 h4, mul_zero, zero_mul]
  obtain ⟨N₁, a1, a2, a3⟩ := key hF
  obtain ⟨N₂, b1, b2, b3⟩ := key (G := fun x p => F x (p.1, p.2 - 1 / 2)) fun p hp => by
    have h1 := hF (p.1, p.2 - 1 / 2) hp
    refine (h1.comp (P := ℝ) isOpen_univ (mem_univ x₀) (θ := fun _ => 0) (isScSmooth_const_val (isScDomain_univ _) (0 : ℝ))
      (G := fun y : ℝ × ℂ => y.2 - (1 / 2 : ℝ) * Complex.I) (z₀ := p.1 + p.2 * Complex.I)
      (Eventually.of_forall fun y => contDiffAt_snd.sub contDiffAt_const) (by push_cast; ring) ?_).congr
      (Eventually.of_forall fun y => ?_)
    · rw [fderiv_sub_const, fderiv_fun_id]; exact fun v w h => h
    · simp
  refine ⟨N₁ ∩ N₂, a1.inter b1, ⟨a2, b2⟩, ?_⟩
  have hD := isScDomain_open (X := X) (a1.inter b1)
  have b4 := (b3.restrict hD inter_subset_right).rotate hD (fun x _ s t => by
    simp only
    rw [perCut_add_one, show t + 1 - 1 / 2 = t - 1 / 2 + 1 by ring, hper]) (1 / 2)
  refine ((a3.restrict hD inter_subset_left).add hD b4).congr fun x _ => funext fun p => ?_
  simp only [add_sub_cancel_right]
  rw [← add_smul, ← mul_add, perCut_sum, mul_one]

end Cylinder

/-! ## 2. The readings of the forms in the blocks -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {S : NodalSurface m} {u : S.S → Q} {A : HolAtlas (E := E) S u} {X : ScBanach}
  {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {x₀ : X 0}

/-- **The reading of the forms in a parametrization** `p ↦ κ⁻¹(e(p))` of a holomorphic chart, on the vectors with
the coordinate `c(κ⁻¹(e(p)))`. -/
theorem SurfFormAt.scFormAt_paramRead (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    {f : X 0 → Form E S} {κ : OpenPartialHomeomorph S.S ℂ} (hκ : P1soHolChart S κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {e : ℝ × ℝ → ℂ} (he : ContDiff ℝ ∞ e) {p : ℝ × ℝ}
    (hp : e p ∈ κ.target) (hinj : Function.Injective (fderiv ℝ e p)) (hs : u (κ.symm (e p)) ∈ ψ.source)
    (hF : SurfFormAt k δ h0 hmono (fun _ => u) f x₀ (κ.symm (e p))) {c : ℂ → ℂ} (hc : ContDiff ℝ ∞ c) :
    ScFormAt k δ h0 hmono (fun x z => GWMemoir.General.paramRead u κ ψ e (fun q => c (e q)) (f x) (z.re, z.im)) x₀
      (p.1 + p.2 * Complex.I) := by
  set y₀ := κ.symm (e p) with hy₀
  have hyκ : y₀ ∈ κ.source := κ.map_target hp
  have hθ : IsScSmooth (F := ScBanach.const ℝ) (univ : Set (X 0)) fun _ => (0 : ℝ) :=
    isScSmooth_const_val (isScDomain_univ _) (0 : ℝ)
  have hconst : SurfScAt (A := E2) (E := E) δ h0 hmono (fun _ : X 0 => u) x₀ y₀ :=
    surfScAt_const (Φ := fun w : ℝ × S.S => u w.2) isOpen_univ (mem_univ _) hθ (Eventually.of_forall fun w =>
      ContMDiffAt.comp w hu.contMDiffAt contMDiffAt_snd)
  have k1 := hF.value hk2 hk3 hconst isOpen_univ (mem_univ _) hθ hκ hyκ (c := fun w : ℝ × S.S => c (κ w.2)) (by
    have t : Tendsto (fun w : ℝ × S.S => w.2) (𝓝 ((0 : ℝ), y₀)) (𝓝 y₀) := continuousAt_snd
    filter_upwards [t.eventually (κ.open_source.mem_nhds hyκ)] with w h1
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := c) w hc.contMDiff.contMDiffAt
      (ContMDiffAt.comp w (hκ.smooth _ h1) contMDiffAt_snd)) hψ hs
  -- the change of coordinates
  let L : ℂ → ℝ × ℝ := fun z => (z.re, z.im)
  have hL : ContDiff ℝ ∞ L := Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
  have e0 : L (p.1 + p.2 * Complex.I) = p := by simp [L]
  have hn : ∀ᶠ z in 𝓝 ((p.1 : ℂ) + p.2 * Complex.I), e (L z) ∈ κ.target ∧
      κ.symm (e (L z)) ∈ (chartAt E2 y₀).source ∧ ContDiffAt ℝ ∞ (fun z => toPlane (A := E2) y₀ (κ.symm (e (L z)))) z := by
    have c1 : ContinuousAt (fun z => e (L z)) (p.1 + p.2 * Complex.I) := (he.comp hL).continuous.continuousAt
    have h1 : ∀ᶠ z in 𝓝 ((p.1 : ℂ) + p.2 * Complex.I), e (L z) ∈ κ.target :=
      c1.eventually (κ.open_target.mem_nhds (by simp only [e0]; exact hp))
    have c2 : ContinuousAt (fun z => κ.symm (e (L z))) (p.1 + p.2 * Complex.I) :=
      ContinuousAt.comp (g := κ.symm) (κ.continuousAt_symm (by rw [e0]; exact hp)) c1
    have e1 : κ.symm (e (L (p.1 + p.2 * Complex.I))) = y₀ := by rw [e0]
    have h2 : ∀ᶠ z in 𝓝 ((p.1 : ℂ) + p.2 * Complex.I), κ.symm (e (L z)) ∈ (chartAt E2 y₀).source :=
      c2.eventually ((chartAt E2 y₀).open_source.mem_nhds (by simp only [e1]; exact mem_chart_source E2 y₀))
    have h3 : ∀ᶠ z in 𝓝 ((p.1 : ℂ) + p.2 * Complex.I), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (toPlane (A := E2) y₀)
        (κ.symm (e (L z))) :=
      c2.eventually (by simp only [e1]; exact contMDiffAt_toPlane (A := E2) y₀)
    filter_upwards [h1, h2, h3] with z g1 g2 g3
    refine ⟨g1, g2, contMDiffAt_iff_contDiffAt.1 ?_⟩
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := toPlane (A := E2) y₀) z g3 (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ))
      (g := κ.symm) z (hκ.smooth_symm _ g1)
      (he.comp hL).contMDiff.contMDiffAt)
  have hpl : ∀ᶠ z in 𝓝 ((p.1 : ℂ) + p.2 * Complex.I),
      ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ (κ.symm (e (L z)))) = κ.symm (e (L z)) := by
    filter_upwards [hn] with z ⟨_, h2, _⟩
    rw [ofPlane, toPlane, ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt 𝓘(ℝ, E2) y₀).left_inv (by rw [extChartAt_source]; exact h2)
  have k2 := k1.comp (P := ℝ) isOpen_univ (mem_univ x₀) hθ
    (G := fun y : ℝ × ℂ => toPlane (A := E2) y₀ (κ.symm (e (L y.2)))) (z₀ := p.1 + p.2 * Complex.I) (by
      have t : Tendsto (fun w : ℝ × ℂ => w.2) (𝓝 ((0 : ℝ), (p.1 : ℂ) + p.2 * Complex.I))
        (𝓝 ((p.1 : ℂ) + p.2 * Complex.I)) := continuousAt_snd
      filter_upwards [t.eventually hn] with w hw
      exact hw.2.2.comp w contDiffAt_snd) (by simp only [e0]; rfl) (by
      -- the left inverse `z ↦ κ(ofPlane z)`
      have a1 := hn.self_of_nhds
      have b1 : DifferentiableAt ℝ (fun w => κ (ofPlane (A := E2) y₀ w)) (toPlane (A := E2) y₀ (κ.symm (e (L (p.1 + p.2 * Complex.I))))) := by
        rw [e0, ← hy₀]
        have c1 := (contMDiffAt_ofPlane (A := E2) y₀).self_of_nhds
        have c2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ κ (ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ y₀)) := by
          rw [ofPlane_toPlane_self]; exact hκ.smooth _ hyκ
        exact (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ c2 c1)).differentiableAt (by simp)
      have b2 := fderiv_comp ((p.1 : ℂ) + p.2 * Complex.I) b1 (a1.2.2.differentiableAt (by simp))
      have b3 : ((fun w => κ (ofPlane (A := E2) y₀ w)) ∘ fun z => toPlane (A := E2) y₀ (κ.symm (e (L z)))) =ᶠ[
          𝓝 ((p.1 : ℂ) + p.2 * Complex.I)] fun z => e (L z) := by
        filter_upwards [hn, hpl] with z g1 g2
        change κ (ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ _)) = _
        rw [g2, κ.right_inv g1.1]
      rw [b3.fderiv_eq] at b2
      have b4 : Function.Injective (fderiv ℝ (fun z => e (L z)) ((p.1 : ℂ) + p.2 * Complex.I)) := by
        have b5 := fderiv_comp ((p.1 : ℂ) + p.2 * Complex.I) (g := e) (f := L)
          ((he.differentiable (by simp)) _) ((hL.differentiable (by simp)) _)
        have b6 : fderiv ℝ L ((p.1 : ℂ) + p.2 * Complex.I) = Complex.reCLM.prod Complex.imCLM :=
          (Complex.reCLM.prod Complex.imCLM).fderiv
        change Function.Injective (fderiv ℝ (e ∘ L) _)
        rw [b5, b6, e0]
        refine hinj.comp fun v w hvw => ?_
        exact Complex.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw)
      intro v w hvw
      refine b4 ?_
      have d1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) b2
      have d2 := congrArg (fun T : ℂ →L[ℝ] ℂ => T w) b2
      exact d1.trans ((congrArg _ hvw).trans d2.symm))
  refine k2.congr ?_
  have t : Tendsto (fun y : X 0 × ℂ => y.2) (𝓝 (x₀, (p.1 : ℂ) + p.2 * Complex.I))
    (𝓝 ((p.1 : ℂ) + p.2 * Complex.I)) := continuousAt_snd
  filter_upwards [t.eventually hn, t.eventually hpl] with y g1 g2
  simp only [g2]
  rw [κ.right_inv g1.1]
  rfl

variable (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {f : X 0 → Form E S}
  (hF : ∀ y ∉ nodalPts S, SurfFormAt k δ h0 hmono (fun _ => u) f x₀ y)

include hk2 hk3 hu hF

/-- **The blocks on the discs are sc-smooth.** -/
theorem exists_isScCyl_discBlock (i : A.ι) : ∃ N : Set (X 0), IsOpen N ∧ x₀ ∈ N ∧
    IsScCyl δ h0 hmono k N fun x => discBlock A i (f x) := by
  refine exists_isScCyl_of_scFormAt isCompact_closedDisc closedDisc_sub (fun p hp => ?_) contDiff_discCut
    fun p hp => discCut_eq_zero hp
  have ht : stripDisc p ∈ (A.disc i).target := A.disc_target i (mem_closedBall_zero_iff.2
    (norm_stripDisc_le_two (by have : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hp; linarith)))
  have hsrc := (A.disc i).map_target ht
  have hd : fderiv ℝ stripDisc p = (4 : ℝ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I) := by
    have e : stripDisc = fun p : ℝ × ℝ => ((4 : ℝ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I)) p + -2 * Complex.I :=
      funext fun p => by simp [stripDisc]; ring
    rw [e, fderiv_add_const, ContinuousLinearMap.fderiv]
  refine SurfFormAt.scFormAt_paramRead hk2 hk3 hu (A.disc_hol i) (A.discQ_mem i) contDiff_stripDisc ht ?_
    (A.disc_image i _ hsrc) (hF _ fun hn => (A.disc_avoid i).le_bot ⟨hsrc, hn⟩) (c := fun _ => 4) contDiff_const
  rw [hd]
  intro v w hvw
  have h1 := congrArg Complex.re hvw
  have h2 := congrArg Complex.im hvw
  simp at h1 h2
  exact Prod.ext h1 h2

/-- **The forms on a compact part of a neck are sc-smooth**: after the multiplication by a smooth function `b(s)`
carried by an interval in `s > 0`. -/
theorem exists_isScCyl_neck_compact (hS : A.IsSeparated) (x : nodalPts S) {a c : ℝ} (ha : 0 ≤ a) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbs : ∀ s, s ∉ Icc a c → b s = 0) : ∃ N : Set (X 0), IsOpen N ∧ x₀ ∈ N ∧
      IsScCyl δ h0 hmono k N fun y p => b p.1 • A.formVal (f y) x p := by
  refine exists_isScCyl_of_periodic (fun y s t => ?_) (fun p hp => ?_) hb hbs
  · have h1 : expPolar (s, t + 1) = expPolar (s, t) := expPolar_add_one s t
    rw [formVal, polarRead, GWMemoir.General.paramRead, GWMemoir.General.paramRead, dPolar, dPolar, h1]
  · have h1 : 0 ≤ p.1 := ha.trans hp.1
    have ht := A.mem_neck_target (x := x) h1
    refine SurfFormAt.scFormAt_paramRead hk2 hk3 hu (A.neck_hol x) (A.neckQ_mem x) contDiff_polarCoord ht ?_
      (A.neck_image x _ ((A.neck x).map_target ht)) (hF _ fun hn => ?_)
      (c := fun z => -2 * Real.pi * z) (contDiff_const.mul contDiff_id)
    · rw [(areaP_hasFDerivAt_expPolar p).fderiv]
      intro v w hvw
      have h2 : areaPLin v = areaPLin w := mul_left_cancel₀ (expPolar_ne_zero p) hvw
      rw [areaPLin_apply, areaPLin_apply] at h2
      have h3 : ((v.1 : ℂ) + v.2 * Complex.I) = w.1 + w.2 * Complex.I :=
        mul_left_cancel₀ neg_two_pi_ne_zero (by linear_combination h2)
      have h4 := congrArg Complex.re h3
      have h5 := congrArg Complex.im h3
      simp at h4 h5
      exact Prod.ext h4 h5
    · exact A.neckPt_off hS h1 hn

end GWMemoir.General

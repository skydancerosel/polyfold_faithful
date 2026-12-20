import GWMemoir.P1NN57

/-!
# Two ghost-bubble charts of one stratum: the hypotheses of the neck data hold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(data (1)–(3)), Lemmas 3.14–3.17, for the transition between the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

For a smooth `Z : W → ℂ` (the value `z = χ(Q)` of the Möbius data as a function of the chart
coordinate `v`) and `z₀` with `z₀ ≠ 0`, `λ(0, z₀) ≠ 0` in the slit plane and
`1 + (λ(0, z₀) − 1)i ≠ 0`, the neck maps of the transition are the maps of `GWMemoir.P1NN56`
with

* the new gluing parameter `b(a, v) = a′(a, Z(v))` (`p1ncLfB`, `GWMemoir.P1NN48`),
* the coefficients `κ₁, κ₂, d₊, d₋` of `GWMemoir.P1NN55` at `(c(a), Z(v))`, cut off by the bump
  around `(0, z₀)` (`p1ncLfKc`).

**`p1nc_lf_hyp`**: there are `r > 0`, `M ≥ 0`, `δ > 0` such that for every open `V` with
`|Z(v) − z₀| < δ` on `V` and every `h ≥ 3M + 1` there is `ε > 0` for which all hypotheses
`p1ncLfHyp` hold; so `p1ncLfData` gives data of Theorem 2.57 (`p1nc_lf_data_exists`).

## Main results

* **`p1nc_lf_b_ev`**: near `(0, z₀)`, `a′(a, z)` is `C^∞`, `|a′| < 1/2`, `a′ ≠ 0` for `a ≠ 0` and
  `c(a′) = Λ̃(c(a), z) c(a)`.
* **`p1nc_lf_hyp`**, **`p1nc_lf_data_exists`**, `p1nc_lf_hyp_witness` (`z₀ = i`, `Z` constant).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist)
open Neck.Trans257

/-! ## 1. The new gluing parameter near `(0, z₀)` -/

section B

variable {z₀ : ℂ}

/-- **The new gluing parameter near `(0, z₀)`.** -/
theorem p1nc_lf_b_ev (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 ((0 : ℂ), z₀), ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1ncLfA q.1 q.2) q ∧
      ‖p1ncLfA q.1 q.2‖ < 1 / 2 ∧ (q.1 ≠ 0 → p1ncLfA q.1 q.2 ≠ 0) ∧
      sdnl_cZ (p1ncLfA q.1 q.2) = p1ncLfCt (sdnl_cZ q.1) q.2 * sdnl_cZ q.1 := by
  obtain ⟨-, hCt, -, -, -⟩ := p1nc_lf_coef_analyticAt (E := ℂ × ℂ) (x := ((0 : ℂ), z₀))
    analyticAt_fst analyticAt_snd rfl hz0 hD hl
  obtain ⟨hCt0, -, -, -⟩ := p1nc_lf_coef_zero hD hl
  let ι : ℂ × ℂ → ℂ × ℂ := fun q => (sdnl_cZ q.1, q.2)
  have hιs : ContDiff ℝ ∞ ι := (sdnl_contDiff_cZ.comp contDiff_fst).prodMk contDiff_snd
  have hι0 : ι ((0 : ℂ), z₀) = ((0 : ℂ), z₀) := by simp [ι, sdnl_cZ_zero]
  have ht : Tendsto ι (𝓝 ((0 : ℂ), z₀)) (𝓝 ((0 : ℂ), z₀)) := by
    have := hιs.continuous.tendsto ((0 : ℂ), z₀)
    rwa [hι0] at this
  have e1 : ∀ᶠ q in 𝓝 ((0 : ℂ), z₀), AnalyticAt ℂ (fun x : ℂ × ℂ => p1ncLfCt x.1 x.2) (ι q) :=
    ht.eventually hCt.eventually_analyticAt
  have hjc : ContinuousAt (fun q : ℂ × ℂ => (p1ncLfCt (sdnl_cZ q.1) q.2, q.1)) ((0 : ℂ), z₀) := by
    have h1 : ContinuousAt (fun x : ℂ × ℂ => p1ncLfCt x.1 x.2) (ι ((0 : ℂ), z₀)) := by
      rw [hι0]; exact hCt.continuousAt
    exact (h1.comp hιs.continuous.continuousAt).prodMk continuousAt_fst
  have hmem : (p1ncLfCt (sdnl_cZ ((0 : ℂ), z₀).1) ((0 : ℂ), z₀).2, ((0 : ℂ), z₀).1) ∈ p1pmDom := by
    simp only [sdnl_cZ_zero]
    rw [hCt0]
    exact ⟨hl, by simp [sdnl_cZ_zero, p1pm_η_pos]⟩
  have e2 := hjc.preimage_mem_nhds (p1pm_isOpen_dom.mem_nhds hmem)
  filter_upwards [e1, e2] with q hq1 hq2
  have hq2' : (p1ncLfCt (sdnl_cZ q.1) q.2, q.1) ∈ p1pmDom := hq2
  have e : (fun q : ℂ × ℂ => p1ncLfA q.1 q.2) =
      fun q : ℂ × ℂ => p1pm (p1ncLfCt (sdnl_cZ q.1) q.2) q.1 := rfl
  refine ⟨?_, ?_, fun ha => (p1pm_spec hq2' ha).1, p1pm_cZ hq2'⟩
  · rw [e]
    have hpm : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p1pm p.1 p.2)
        (p1ncLfCt (sdnl_cZ q.1) q.2, q.1) :=
      p1pm_contDiffOn.contDiffAt (p1pm_isOpen_dom.mem_nhds hq2')
    have hC : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1ncLfCt (sdnl_cZ q.1) q.2) q :=
      (hq1.contDiffAt.restrict_scalars ℝ).comp q hιs.contDiffAt
    exact hpm.comp q (hC.prodMk contDiffAt_fst)
  · by_cases ha : q.1 = 0
    · rw [ha, p1ncLfA_zero, norm_zero]; norm_num
    · exact (p1pm_spec hq2' ha).2.1

end B

/-! ## 2. The hypotheses -/

section Hyp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The new gluing parameter `b(a, v) = a′(a, Z(v))`. -/
def p1ncLfB (Z : W → ℂ) (p : ℂ × W) : ℂ := p1ncLfA p.1 (Z p.2)

/-- A coefficient at `(c(a), Z(v))`, cut off around `(0, z₀)`. -/
def p1ncLfKc (z₀ : ℂ) (r : ℝ) (f : ℂ × ℂ → ℂ) (Z : W → ℂ) (p : ℂ × W) : ℂ :=
  p1ncLfGl z₀ r f (sdnl_cZ p.1, Z p.2)

variable {z₀ : ℂ}

lemma p1nc_lf_contDiff_Kc {r : ℝ} (hr : 0 < r) {f : ℂ × ℂ → ℂ}
    (hf : ∀ x, dist x (0, z₀) < r → ContDiffAt ℝ ∞ f x) {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (p1ncLfKc z₀ r f Z) :=
  (p1nc_lf_contDiff_Gl hr hf).comp ((sdnl_contDiff_cZ.comp contDiff_fst).prodMk
    (hZ.comp contDiff_snd))

lemma p1nc_lf_lam_den_ev (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, p1ncLfDen 0 z ≠ 0 ∧ p1ncLfLam 0 z ≠ 0 := by
  have hc : ContinuousAt (fun z => p1ncLfLam 0 z) z₀ :=
    ((p1nc_contDiffAt_lfLam hz0).continuousAt).comp (f := fun z : ℂ => ((0 : ℂ), z))
      (continuousAt_const.prodMk continuousAt_id)
  have hd : ContinuousAt (fun z => p1ncLfDen 0 z) z₀ :=
    continuousAt_const.add ((hc.sub continuousAt_const).mul continuousAt_const)
  exact (hd.eventually_ne hD).and (hc.eventually_ne hl)

/-- **The hypotheses of the neck data hold** for the transition between the ghost-bubble
charts: given `z₀` and a smooth `Z`, there are `r`, `M`, `δ` such that for every open `V` with
`|Z − z₀| < δ` on `V` and every `h ≥ 3M + 1` some `ε > 0` works. -/
theorem p1nc_lf_hyp (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z) :
    ∃ r > 0, (∀ x : ℂ × ℂ, dist x (0, z₀) < r →
        AnalyticAt ℂ p1ncLfK1 x ∧ AnalyticAt ℂ p1ncLfK2 x ∧ AnalyticAt ℂ p1ncLfSp x ∧
        AnalyticAt ℂ p1ncLfSm x) ∧
      ∃ M, 0 ≤ M ∧ ∃ δ > 0, δ ≤ r / 4 ∧ ∀ V : Set W, IsOpen V → (∀ v ∈ V, ‖Z v - z₀‖ < δ) →
      ∀ h, 3 * M + 1 ≤ h → ∃ ε > 0,
        p1ncLfHyp ε V h (p1ncLfB Z) (p1ncLfKc z₀ r p1ncLfK1 Z) (p1ncLfKc z₀ r p1ncLfK2 Z)
          (p1ncLfKc z₀ r p1ncLfSp Z) (p1ncLfKc z₀ r p1ncLfSm Z) M := by
  obtain ⟨r, hr, hball⟩ := p1nc_lf_K_ball hz0 hD hl hslit
  have hsm : ∀ f : ℂ × ℂ → ℂ, (∀ x : ℂ × ℂ, dist x (0, z₀) < r → AnalyticAt ℂ f x) →
      ∀ x, dist x (0, z₀) < r → ContDiffAt ℝ ∞ f x :=
    fun f hf x hx => (hf x hx).contDiffAt.restrict_scalars ℝ
  have h1s := hsm _ fun x hx => (hball x hx).1
  have h2s := hsm _ fun x hx => (hball x hx).2.1
  have hps := hsm _ fun x hx => (hball x hx).2.2.1
  have hms := hsm _ fun x hx => (hball x hx).2.2.2.1
  obtain ⟨M1, hM1, hB1⟩ := p1nc_lf_Gl_bound hr h1s
  obtain ⟨M2, hM2, hB2⟩ := p1nc_lf_Gl_bound hr h2s
  obtain ⟨M3, hM3, hB3⟩ := p1nc_lf_Gl_bound hr hps
  obtain ⟨M4, hM4, hB4⟩ := p1nc_lf_Gl_bound hr hms
  set M := max (max M1 M2) (max M3 M4) with hMdef
  have hM0 : 0 ≤ M := le_max_of_le_left (le_max_of_le_left hM1)
  have hle1 : M1 ≤ M := le_max_of_le_left (le_max_left _ _)
  have hle2 : M2 ≤ M := le_max_of_le_left (le_max_right _ _)
  have hle3 : M3 ≤ M := le_max_of_le_right (le_max_left _ _)
  have hle4 : M4 ≤ M := le_max_of_le_right (le_max_right _ _)
  obtain ⟨ρb, hρb, hb⟩ := Metric.eventually_nhds_iff.1 (p1nc_lf_b_ev hz0 hD hl)
  obtain ⟨ρz, hρz, hz⟩ := Metric.eventually_nhds_iff.1 (p1nc_lf_lam_den_ev hz0 hD hl)
  set δ := min (min (r / 4) ρb) ρz with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by positivity) hρb) hρz
  have hδr : δ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ ρb := (min_le_left _ _).trans (min_le_right _ _)
  have hδz : δ ≤ ρz := min_le_right _ _
  refine ⟨r, hr, fun x hx => ⟨(hball x hx).1, (hball x hx).2.1, (hball x hx).2.2.1,
    (hball x hx).2.2.2.1⟩, M, hM0, δ, hδ, hδr, fun V hV hZV h hh => ?_⟩
  -- the radius in `a`
  obtain ⟨εc, hεc, hcz⟩ := Metric.eventually_nhds_iff.1
    ((sdnl_contDiff_cZ.continuous.tendsto 0).eventually
      (Metric.closedBall_mem_nhds (sdnl_cZ 0) (show 0 < r / 4 by positivity)))
  have hh0 : 0 < h := by linarith
  set ε := min (h257_ρ h) (min ρb εc) with hεdef
  have hε : 0 < ε := lt_min (h257_ρ_pos hh0.le) (lt_min hρb hεc)
  refine ⟨ε, hε, ?_⟩
  -- facts on the domain
  have hdom : ∀ p ∈ tr257_dom ε V, ‖p.1‖ < ρb ∧ ‖sdnl_cZ p.1‖ ≤ r / 4 ∧ ‖Z p.2 - z₀‖ < δ := by
    intro p hp
    have h1 : ‖p.1‖ < ε := hp.1
    refine ⟨lt_of_lt_of_le h1 ((min_le_right _ _).trans (min_le_left _ _)), ?_, hZV _ hp.2⟩
    have := hcz (show dist p.1 0 < εc by
      rw [dist_zero_right]; exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (min_le_right _ _)))
    simpa [mem_closedBall, sdnl_cZ_zero, dist_zero_right] using this
  have hbq : ∀ p ∈ tr257_dom ε V, dist (p.1, Z p.2) ((0 : ℂ), z₀) < ρb := by
    intro p hp
    obtain ⟨h1, -, h3⟩ := hdom p hp
    rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
    exact max_lt h1 (lt_of_lt_of_le h3 hδb)
  have hxq : ∀ p ∈ tr257_dom ε V, ‖(sdnl_cZ p.1, Z p.2).1‖ ≤ r / 4 ∧
      ‖(sdnl_cZ p.1, Z p.2).2 - z₀‖ ≤ r / 4 := fun p hp =>
    ⟨(hdom p hp).2.1, ((hdom p hp).2.2.le.trans hδr)⟩
  have hxr : ∀ p ∈ tr257_dom ε V, dist (sdnl_cZ p.1, Z p.2) ((0 : ℂ), z₀) < r := by
    intro p hp
    obtain ⟨h1, h2⟩ := hxq p hp
    rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
    exact max_lt (by linarith) (by linarith)
  have hKc : ∀ f : ℂ × ℂ → ℂ, ∀ p ∈ tr257_dom ε V,
      p1ncLfKc z₀ r f Z p = f (sdnl_cZ p.1, Z p.2) := fun f p hp =>
    p1nc_lf_Gl_eq hr (hxq p hp).1 (hxq p hp).2
  have hZ0 : ∀ v ∈ V, p1ncLfDen 0 (Z v) ≠ 0 ∧ p1ncLfLam 0 (Z v) ≠ 0 := fun v hv =>
    hz (show dist (Z v) z₀ < ρz by rw [dist_eq_norm]; exact lt_of_lt_of_le (hZV v hv) hδz)
  have hpi := Real.pi_pos
  refine
    { h_pos := hh0
      ε_pos := hε
      ε_le := min_le_left _ _
      isOpen_V := hV
      b_smooth := fun p hp => ?_
      b_zero := fun v _ => p1ncLfA_zero _
      b_lt := fun p hp => (hb (hbq p hp)).2.1
      b_ne := fun p hp ha => (hb (hbq p hp)).2.2.1 ha
      k1_smooth := p1nc_lf_contDiff_Kc hr h1s hZ
      k2_smooth := p1nc_lf_contDiff_Kc hr h2s hZ
      dp_smooth := p1nc_lf_contDiff_Kc hr hps hZ
      dm_smooth := p1nc_lf_contDiff_Kc hr hms hZ
      cb := fun p hp => ?_
      k1_zero := fun v hv => ?_
      dm_zero := fun v hv => ?_
      M_nonneg := hM0
      k1_le := fun p _ => (hB1 _).trans hle1
      k2_le := fun p _ => (hB2 _).trans hle2
      dp_le := fun p _ => (hB3 _).trans hle3
      dm_le := fun p _ => (hB4 _).trans hle4
      small := ?_
      big := hh }
  · have hA := (hb (hbq p hp)).1
    have hin : ContDiffAt ℝ ∞ (fun p : ℂ × W => (p.1, Z p.2)) p :=
      contDiffAt_fst.prodMk (hZ.contDiffAt.comp p contDiffAt_snd)
    exact (hA.comp p hin).contDiffWithinAt
  · obtain ⟨-, -, -, hcz'⟩ := hb (hbq p hp)
    obtain ⟨-, -, -, -, hN, hDn, hQp, hQm, -⟩ := hball _ (hxr p hp)
    change sdnl_cZ (p1ncLfA p.1 (Z p.2)) = _
    rw [hcz', hKc _ p hp, hKc _ p hp]
    have e : Complex.exp (2 * Real.pi * (p1ncLfSm (sdnl_cZ p.1, Z p.2) -
        p1ncLfSp (sdnl_cZ p.1, Z p.2))) = Complex.exp (2 * Real.pi *
        p1ncLfSm (sdnl_cZ p.1, Z p.2)) * Complex.exp (-2 * Real.pi *
        p1ncLfSp (sdnl_cZ p.1, Z p.2)) := by rw [← Complex.exp_add]; congr 1; ring
    rw [e, p1nc_lf_exp_Sm hQm, p1nc_lf_exp_Sp hQp, mul_comm (p1ncLfQm _),
      p1nc_lf_QpQm hN hDn]
  · obtain ⟨hD', hl'⟩ := hZ0 v hv
    rw [p1ncLfKc, p1ncLfGl, sdnl_cZ_zero, (p1nc_lf_K_zero hD' hl').1, mul_zero]
  · obtain ⟨hD', hl'⟩ := hZ0 v hv
    rw [p1ncLfKc, p1ncLfGl, sdnl_cZ_zero, (p1nc_lf_K_zero hD' hl').2.2.2.2, mul_zero]
  · -- `M e^{−2π(1 + h)} ≤ 1/8` from `h ≥ 3M + 1`
    have h1 := Real.add_one_le_exp (2 * Real.pi * (1 + h))
    have hpi3 := Real.pi_gt_three
    have hE : Real.exp (-2 * Real.pi * (1 + h)) * Real.exp (2 * Real.pi * (1 + h)) = 1 := by
      rw [← Real.exp_add]; simp
    have hEp := Real.exp_pos (-2 * Real.pi * (1 + h))
    have hEp' := Real.exp_pos (2 * Real.pi * (1 + h))
    have key : 8 * M ≤ Real.exp (2 * Real.pi * (1 + h)) := by nlinarith
    calc M * Real.exp (-2 * Real.pi * (1 + h))
        ≤ Real.exp (2 * Real.pi * (1 + h)) / 8 * Real.exp (-2 * Real.pi * (1 + h)) :=
          mul_le_mul_of_nonneg_right (by linarith) hEp.le
      _ = 1 / 8 := by rw [div_mul_eq_mul_div, mul_comm, hE]

/-- **The neck data of the transition exist**: for every open `V` with `|Z − z₀| < δ` and every
`h ≥ 3M + 1`, `p1ncLfData` is data of Theorem 2.57 for `h > 0` with `b = a′(a, Z(v))`,
`Fp = N₊`, `Fm = N₋`. -/
theorem p1nc_lf_data_exists [FiniteDimensional ℝ W] (hz0 : z₀ ≠ 0)
    (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z) :
    ∃ r > 0, ∃ M, 0 ≤ M ∧ ∃ δ > 0, ∀ V : Set W, IsOpen V → (∀ v ∈ V, ‖Z v - z₀‖ < δ) →
      ∀ h, 3 * M + 1 ≤ h → ∃ D : h257_Data W h, D.V = V ∧ D.b = p1ncLfB Z ∧
        D.Fp = p1ncLfNp (p1ncLfKc z₀ r p1ncLfK1 Z) (p1ncLfKc z₀ r p1ncLfK2 Z)
          (p1ncLfKc z₀ r p1ncLfSp Z) ∧
        D.Fm = p1ncLfNm (p1ncLfKc z₀ r p1ncLfK1 Z) (p1ncLfKc z₀ r p1ncLfK2 Z)
          (p1ncLfKc z₀ r p1ncLfSm Z) := by
  obtain ⟨r, hr, -, M, hM, δ, hδ, -, hall⟩ := p1nc_lf_hyp hz0 hD hl hslit hZ
  refine ⟨r, hr, M, hM, δ, hδ, fun V hV hZV h hh => ?_⟩
  obtain ⟨ε, -, H⟩ := hall V hV hZV h hh
  exact ⟨p1ncLfData H, rfl, rfl, rfl, rfl⟩

/-- **The hypotheses on `z₀` hold at `z₀ = i`**, and then `V = ℂ` works for the constant
`Z = i`. -/
theorem p1nc_lf_hyp_witness :
    ∃ r > 0, ∃ M, 0 ≤ M ∧ ∀ h, 3 * M + 1 ≤ h → ∃ ε > 0,
      p1ncLfHyp ε (univ : Set ℂ) h (p1ncLfB (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I r p1ncLfK1 (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I r p1ncLfK2 (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I r p1ncLfSp (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I r p1ncLfSm (fun _ : ℂ => Complex.I)) M := by
  obtain ⟨h0, hD, hl, hs⟩ := p1nc_lf_G_witness
  obtain ⟨r, hr, -, M, hM, δ, hδ, -, hall⟩ :=
    p1nc_lf_hyp (W := ℂ) h0 hD hl hs (Z := fun _ => Complex.I) contDiff_const
  exact ⟨r, hr, M, hM, fun h hh => hall univ isOpen_univ (fun v _ => by simpa using hδ) h hh⟩

end Hyp

end GWMemoir

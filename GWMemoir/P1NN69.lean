import GWMemoir.P1NN68

/-!
# Two ghost-bubble charts of one stratum: the hypotheses of the inverse neck data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(data (1)–(3)) and Lemmas 3.14–3.17, for the transition between the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

For the implicit function `h` of `GWMemoir.P1NN68` (`p1nexIB z₀ h ρ`) and a smooth `Z : W → ℂ`
the inverse neck data have

* the gluing parameter `B(a′, v) = a′(L′(c(a′), Z v), a′)` (`p1nexB`), so that
  `c(B) = L′ c(a′) = c(a′)/Λ̃`;
* the coefficients `κ′₁, κ′₂, d′₊, d′₋` of `GWMemoir.P1NN68` at `(c(a′), Z(v))`, cut off by the
  bump around `(0, z₀)` (`p1ncLfKc`).

## Main results

* **`p1nex_b_ev`**: near `(0, z₀)`, `B` is `C^∞`, `|B| < 1/2`, `B ≠ 0` for `a′ ≠ 0`.
* **`p1nex_b_inv`**: `B(a′(a, z), z) = a` near `(0, z₀)`: the inverse data return the gluing
  parameter of the first chart.
* **`p1nex_hyp`**: the hypotheses `p1ncLfHyp` of `GWMemoir.P1NN57` for the inverse data, so
  `p1ncLfData` gives data of Theorem 2.57 (`p1nex_data_exists`); witness `p1nex_hyp_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist)
open Neck.Trans257

/-! ## 1. The inverse gluing parameter -/

section B

variable {z₀ : ℂ} {h : ℂ × ℂ → ℂ} {ρ : ℝ}

/-- **The inverse gluing parameter** `B(a′, z) = a′(L′(c(a′), z), a′)`. -/
def p1nexBq (h : ℂ × ℂ → ℂ) (q : ℂ × ℂ) : ℂ := p1pm (p1nexL h (sdnl_cZ q.1, q.2)) q.1

lemma p1nex_Bq_zero (z : ℂ) : p1nexBq h (0, z) = 0 := p1pm_zero _

lemma p1nex_tendsto_cZ :
    Tendsto (fun q : ℂ × ℂ => (sdnl_cZ q.1, q.2)) (𝓝 ((0 : ℂ), z₀)) (𝓝 ((0 : ℂ), z₀)) := by
  have hι : Continuous (fun q : ℂ × ℂ => (sdnl_cZ q.1, q.2)) :=
    (sdnl_contDiff_cZ.continuous.comp continuous_fst).prodMk continuous_snd
  have := hι.tendsto ((0 : ℂ), z₀)
  simpa [sdnl_cZ_zero] using this

/-- **The inverse gluing parameter near `(0, z₀)`.** -/
theorem p1nex_b_ev (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 ((0 : ℂ), z₀), ContDiffAt ℝ ∞ (p1nexBq h) q ∧
      ‖p1nexBq h q‖ < 1 / 2 ∧ (q.1 ≠ 0 → p1nexBq h q ≠ 0) ∧
      (p1nexL h (sdnl_cZ q.1, q.2), q.1) ∈ p1pmDom ∧
      sdnl_cZ (p1nexBq h q) = p1nexL h (sdnl_cZ q.1, q.2) * sdnl_cZ q.1 := by
  have h00 : dist ((0 : ℂ), z₀) ((0 : ℂ), z₀) < ρ := by simpa using hρ
  obtain ⟨⟨-, -, -, -, -, -, -, hCt0, -, -, -, -, -, hLa, -⟩, -⟩ := hIB _ h00
  have ht := p1nex_tendsto_cZ (z₀ := z₀)
  have e1 : ∀ᶠ q in 𝓝 ((0 : ℂ), z₀), dist (sdnl_cZ q.1, q.2) ((0 : ℂ), z₀) < ρ :=
    ht.eventually (Metric.ball_mem_nhds _ hρ)
  have hjc : ContinuousAt (fun q : ℂ × ℂ => (p1nexL h (sdnl_cZ q.1, q.2), q.1))
      ((0 : ℂ), z₀) :=
    ContinuousAt.prodMk (by
      have := hLa.continuousAt.tendsto.comp ht
      simpa [ContinuousAt, sdnl_cZ_zero, Function.comp_def] using this) continuousAt_fst
  have hmem : (p1nexL h (sdnl_cZ ((0 : ℂ), z₀).1, ((0 : ℂ), z₀).2), ((0 : ℂ), z₀).1) ∈
      p1pmDom := by
    simp only [sdnl_cZ_zero]
    exact p1pm_W_sub_dom (p1pm_mem_W_zero (inv_ne_zero hCt0))
  have e2 := hjc.preimage_mem_nhds (p1pm_isOpen_dom.mem_nhds hmem)
  filter_upwards [e1, e2] with q hq1 hq2
  have hq2' : (p1nexL h (sdnl_cZ q.1, q.2), q.1) ∈ p1pmDom := hq2
  refine ⟨?_, ?_, fun ha => (p1pm_spec hq2' ha).1, hq2', p1pm_cZ hq2'⟩
  · obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩, -⟩ := hIB _ hq1
    have hpm : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p1pm p.1 p.2)
        (p1nexL h (sdnl_cZ q.1, q.2), q.1) :=
      p1pm_contDiffOn.contDiffAt (p1pm_isOpen_dom.mem_nhds hq2')
    have hι : ContDiff ℝ ∞ (fun q : ℂ × ℂ => (sdnl_cZ q.1, q.2)) :=
      (sdnl_contDiff_cZ.comp contDiff_fst).prodMk contDiff_snd
    have hC : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1nexL h (sdnl_cZ q.1, q.2)) q :=
      ContDiffAt.comp (g := p1nexL h) q (hL.contDiffAt.restrict_scalars ℝ) hι.contDiffAt
    exact hpm.comp q (hC.prodMk contDiffAt_fst)
  · by_cases ha : q.1 = 0
    · rw [p1nexBq, ha, p1pm_zero, norm_zero]; norm_num
    · exact (p1pm_spec hq2' ha).2.1

/-- **The inverse gluing parameter returns the first one**: `B(a′(a, z), z) = a` near
`(0, z₀)`. -/
theorem p1nex_b_inv (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 ((0 : ℂ), z₀), p1nexBq h (p1ncLfA q.1 q.2, q.2) = q.1 := by
  have hA := p1nc_contDiffAt_lfA hz0 hl hD
  have hAt : Tendsto (fun q : ℂ × ℂ => (p1ncLfA q.1 q.2, q.2)) (𝓝 ((0 : ℂ), z₀))
      (𝓝 ((0 : ℂ), z₀)) := by
    have := (hA.continuousAt.prodMk continuousAt_snd).tendsto
    simpa [p1ncLfA_zero] using this
  have e1 := hAt.eventually (p1nex_b_ev hρ hIB)
  have e2 := hAt.eventually ((p1nex_tendsto_cZ (z₀ := z₀)).eventually
    (Metric.ball_mem_nhds ((0 : ℂ), z₀) hρ))
  have e3 : ∀ᶠ q : ℂ × ℂ in 𝓝 ((0 : ℂ), z₀), ‖sdnl_cZ q.1‖ < ρ := by
    have := (p1nex_tendsto_cZ (z₀ := z₀)).eventually (Metric.ball_mem_nhds ((0 : ℂ), z₀) hρ)
    filter_upwards [this] with q hq
    have hq' : dist (sdnl_cZ q.1, q.2) ((0 : ℂ), z₀) < ρ := hq
    rw [Prod.dist_eq, dist_zero_right] at hq'
    exact lt_of_le_of_lt (le_max_left _ _) hq'
  filter_upwards [e1, e2, e3, p1nc_lf_b_ev hz0 hD hl] with q hq1 hq2 hq3 hq4
  obtain ⟨-, -, -, hdom, -⟩ := hq1
  have hq2' : dist (sdnl_cZ (p1ncLfA q.1 q.2), q.2) ((0 : ℂ), z₀) < ρ := hq2
  obtain ⟨⟨-, huniq, -, -, -, -, -, hCt, -⟩, -⟩ := hIB _ hq2'
  obtain ⟨-, -, -, hcA⟩ := hq4
  have hh : h (sdnl_cZ (p1ncLfA q.1 q.2), q.2) = sdnl_cZ q.1 :=
    huniq _ hq3 (by rw [hcA, mul_comm])
  rw [hh] at hCt
  change p1pm (p1nexL h (sdnl_cZ (p1ncLfA q.1 q.2), q.2)) (p1ncLfA q.1 q.2) = q.1
  rw [p1pm_eq_iff hdom, p1nexL, hh, hcA, ← mul_assoc, inv_mul_cancel₀ hCt, one_mul]

end B

/-! ## 2. The hypotheses -/

section Hyp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The inverse gluing parameter `B(a′, v) = B(a′, Z(v))`. -/
def p1nexB (h : ℂ × ℂ → ℂ) (Z : W → ℂ) (p : ℂ × W) : ℂ := p1nexBq h (p.1, Z p.2)

variable {z₀ : ℂ}

/-- **The hypotheses of the inverse neck data hold**: given `p1nexIB z₀ h ρ` and a smooth `Z`,
there are `M`, `δ` such that for every open `V` with `|Z − z₀| < δ` on `V` and every
`h₁ ≥ 3M + 1` some `ε > 0` works. -/
theorem p1nex_hyp {h : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z) :
    ∃ M, 0 ≤ M ∧ ∃ δ > 0, δ ≤ ρ / 4 ∧ ∀ V : Set W, IsOpen V → (∀ v ∈ V, ‖Z v - z₀‖ < δ) →
      ∀ h₁, 3 * M + 1 ≤ h₁ → ∃ ε > 0,
        p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
          (p1ncLfKc z₀ ρ (p1nexSm h) Z) M := by
  have hsm : ∀ f : ℂ × ℂ → ℂ, (∀ x : ℂ × ℂ, dist x (0, z₀) < ρ → AnalyticAt ℂ f x) →
      ∀ x, dist x (0, z₀) < ρ → ContDiffAt ℝ ∞ f x :=
    fun f hf x hx => (hf x hx).contDiffAt.restrict_scalars ℝ
  have h1s := hsm _ fun x hx => (hIB x hx).1.2.2.2.2.2.2.2.2.2.1
  have h2s := hsm _ fun x hx => (hIB x hx).1.2.2.2.2.2.2.2.2.2.2.1
  have hps := hsm _ fun x hx => (hIB x hx).1.2.2.2.2.2.2.2.2.2.2.2.1
  have hms := hsm _ fun x hx => (hIB x hx).1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨M1, hM1, hB1⟩ := p1nc_lf_Gl_bound hρ h1s
  obtain ⟨M2, hM2, hB2⟩ := p1nc_lf_Gl_bound hρ h2s
  obtain ⟨M3, hM3, hB3⟩ := p1nc_lf_Gl_bound hρ hps
  obtain ⟨M4, hM4, hB4⟩ := p1nc_lf_Gl_bound hρ hms
  set M := max (max M1 M2) (max M3 M4) with hMdef
  have hM0 : 0 ≤ M := le_max_of_le_left (le_max_of_le_left hM1)
  have hle1 : M1 ≤ M := le_max_of_le_left (le_max_left _ _)
  have hle2 : M2 ≤ M := le_max_of_le_left (le_max_right _ _)
  have hle3 : M3 ≤ M := le_max_of_le_right (le_max_left _ _)
  have hle4 : M4 ≤ M := le_max_of_le_right (le_max_right _ _)
  obtain ⟨ρb, hρb, hb⟩ := Metric.eventually_nhds_iff.1 (p1nex_b_ev hρ hIB)
  set δ := min (ρ / 4) ρb with hδdef
  have hδ : 0 < δ := lt_min (by positivity) hρb
  have hδr : δ ≤ ρ / 4 := min_le_left _ _
  have hδb : δ ≤ ρb := min_le_right _ _
  refine ⟨M, hM0, δ, hδ, hδr, fun V hV hZV h₁ hh => ?_⟩
  obtain ⟨εc, hεc, hcz⟩ := Metric.eventually_nhds_iff.1
    ((sdnl_contDiff_cZ.continuous.tendsto 0).eventually
      (Metric.closedBall_mem_nhds (sdnl_cZ 0) (show 0 < ρ / 4 by positivity)))
  have hh0 : 0 < h₁ := by linarith
  set ε := min (h257_ρ h₁) (min ρb εc) with hεdef
  have hε : 0 < ε := lt_min (h257_ρ_pos hh0.le) (lt_min hρb hεc)
  refine ⟨ε, hε, ?_⟩
  have hdom : ∀ p ∈ tr257_dom ε V, ‖p.1‖ < ρb ∧ ‖sdnl_cZ p.1‖ ≤ ρ / 4 ∧ ‖Z p.2 - z₀‖ < δ := by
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
  have hxq : ∀ p ∈ tr257_dom ε V, ‖(sdnl_cZ p.1, Z p.2).1‖ ≤ ρ / 4 ∧
      ‖(sdnl_cZ p.1, Z p.2).2 - z₀‖ ≤ ρ / 4 := fun p hp =>
    ⟨(hdom p hp).2.1, ((hdom p hp).2.2.le.trans hδr)⟩
  have hxr : ∀ p ∈ tr257_dom ε V, dist (sdnl_cZ p.1, Z p.2) ((0 : ℂ), z₀) < ρ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hxq p hp
    rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
    exact max_lt (by linarith) (by linarith)
  have hKc : ∀ f : ℂ × ℂ → ℂ, ∀ p ∈ tr257_dom ε V,
      p1ncLfKc z₀ ρ f Z p = f (sdnl_cZ p.1, Z p.2) := fun f p hp =>
    p1nc_lf_Gl_eq hρ (hxq p hp).1 (hxq p hp).2
  have hZ0 : ∀ v ∈ V, dist ((0 : ℂ), Z v) ((0 : ℂ), z₀) < ρ := fun v hv => by
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_lt hρ (by linarith [hZV v hv])
  have hpi := Real.pi_pos
  refine
    { h_pos := hh0
      ε_pos := hε
      ε_le := min_le_left _ _
      isOpen_V := hV
      b_smooth := fun p hp => ?_
      b_zero := fun v _ => p1nex_Bq_zero _
      b_lt := fun p hp => (hb (hbq p hp)).2.1
      b_ne := fun p hp ha => (hb (hbq p hp)).2.2.1 ha
      k1_smooth := p1nc_lf_contDiff_Kc hρ h1s hZ
      k2_smooth := p1nc_lf_contDiff_Kc hρ h2s hZ
      dp_smooth := p1nc_lf_contDiff_Kc hρ hps hZ
      dm_smooth := p1nc_lf_contDiff_Kc hρ hms hZ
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
  · obtain ⟨-, -, -, -, hcz'⟩ := hb (hbq p hp)
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hLe⟩, -⟩ := hIB _ (hxr p hp)
    change sdnl_cZ (p1nexBq h (p.1, Z p.2)) = _
    rw [hcz', hKc _ p hp, hKc _ p hp]
    exact congrArg (· * sdnl_cZ p.1) hLe
  · obtain ⟨-, hz⟩ := hIB _ (hZ0 v hv)
    rw [p1ncLfKc, p1ncLfGl, sdnl_cZ_zero, (hz rfl).2.1, mul_zero]
  · obtain ⟨-, hz⟩ := hIB _ (hZ0 v hv)
    rw [p1ncLfKc, p1ncLfGl, sdnl_cZ_zero, (hz rfl).2.2, mul_zero]
  · have h1 := Real.add_one_le_exp (2 * Real.pi * (1 + h₁))
    have hpi3 := Real.pi_gt_three
    have hE : Real.exp (-2 * Real.pi * (1 + h₁)) * Real.exp (2 * Real.pi * (1 + h₁)) = 1 := by
      rw [← Real.exp_add]; simp
    have hEp := Real.exp_pos (-2 * Real.pi * (1 + h₁))
    have key : 8 * M ≤ Real.exp (2 * Real.pi * (1 + h₁)) := by nlinarith
    calc M * Real.exp (-2 * Real.pi * (1 + h₁))
        ≤ Real.exp (2 * Real.pi * (1 + h₁)) / 8 * Real.exp (-2 * Real.pi * (1 + h₁)) :=
          mul_le_mul_of_nonneg_right (by linarith) hEp.le
      _ = 1 / 8 := by rw [div_mul_eq_mul_div, mul_comm, hE]

/-- **The inverse neck data exist**: for every open `V` with `|Z − z₀| < δ` and every
`h₁ ≥ 3M + 1`, `p1ncLfData` is data of Theorem 2.57 with `b = B(a′, Z(v))` and the neck maps of
the inverse coefficients. -/
theorem p1nex_data_exists [FiniteDimensional ℝ W] {h : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hIB : p1nexIB z₀ h ρ)
    {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z) :
    ∃ M, 0 ≤ M ∧ ∃ δ > 0, ∀ V : Set W, IsOpen V → (∀ v ∈ V, ‖Z v - z₀‖ < δ) →
      ∀ h₁, 3 * M + 1 ≤ h₁ → ∃ D : h257_Data W h₁, D.V = V ∧ D.b = p1nexB h Z ∧
        D.Fp = p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z) (p1ncLfKc z₀ ρ (p1nexK2 h) Z)
          (p1ncLfKc z₀ ρ (p1nexSp h) Z) ∧
        D.Fm = p1ncLfNm (p1ncLfKc z₀ ρ (p1nexK1 h) Z) (p1ncLfKc z₀ ρ (p1nexK2 h) Z)
          (p1ncLfKc z₀ ρ (p1nexSm h) Z) := by
  obtain ⟨M, hM, δ, hδ, -, hall⟩ := p1nex_hyp hρ hIB hZ
  refine ⟨M, hM, δ, hδ, fun V hV hZV h₁ hh => ?_⟩
  obtain ⟨ε, -, H⟩ := hall V hV hZV h₁ hh
  exact ⟨p1ncLfData H, rfl, rfl, rfl, rfl⟩

/-- **The hypotheses hold at `z₀ = i`** with `V = ℂ` and the constant `Z = i`. -/
theorem p1nex_hyp_witness :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧ ∃ M, 0 ≤ M ∧ ∀ h₁, 3 * M + 1 ≤ h₁ →
      ∃ ε > 0, p1ncLfHyp ε (univ : Set ℂ) h₁ (p1nexB h (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSm h) (fun _ : ℂ => Complex.I)) M := by
  obtain ⟨h0, hD, hl, hs⟩ := p1nc_lf_G_witness
  obtain ⟨h, ρ, hρ, hIB⟩ := p1nex_inv_ball h0 hD hl hs
  obtain ⟨M, hM, δ, hδ, -, hall⟩ := p1nex_hyp (W := ℂ) hρ hIB (Z := fun _ => Complex.I)
    contDiff_const
  exact ⟨h, ρ, hρ, hIB, M, hM, fun h₁ hh =>
    hall univ isOpen_univ (fun v _ => by simpa using hδ) h₁ hh⟩

end Hyp

end GWMemoir

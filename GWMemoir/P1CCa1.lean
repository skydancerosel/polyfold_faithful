import GWMemoir.P1NN73
import GWMemoir.P1ParMap

/-!
# Neck data of Theorem 2.57 from smooth coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(data (1)–(3)), for the transitions between the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`
(Lemmas 3.14–3.17), where two necks occur and each is treated with the other gluing parameter as
part of the parameter `v`.

Let `W` be finite-dimensional, `U ⊆ ℂ × W` open with `(0, v₀) ∈ U`, and let
`κ₁, κ₂, Q₊, Q₋ : ℂ × W → ℂ` be smooth on `U` with `Q₊, Q₋ ≠ 0` at `(0, v₀)` and `κ₁(0, v) = 0`,
`Q₋(0, v) = 1` on `U` (`p1ccNk`).  The new gluing parameter is `b(a, v) = a′(Q₊ Q₋, a)`
(`p1pm`), so `c(b) = Q₊ Q₋ c(a)`, and `d₊ = −(1/2π) log Q₊`, `d₋ = (1/2π) log Q₋` near `(0, v₀)`.

## Main results

* `p1cc_cutoff`: a smooth function on a ball agrees near the centre with a bounded global one.
* **`p1cc_hyp`**: there are global smooth `κ₁, κ₂, d₊, d₋`, equal to the given ones on a ball
  `B` of radius `r` around `(0, v₀)`, and `M` such that for every open `V ⊆ B(v₀, r)` and every
  `h ≥ 3M + 1` the hypotheses `p1ncLfHyp` hold for some `ε ≤ r`.
* **`p1cc_theorem_2_57_sol`**: Theorem 2.57 with its equations for these data.
* `p1cc_hyp_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist IsCutoff famDom scPair)
open Neck.Trans257

/-! ## 1. Cutting off -/

/-- **A smooth function on a ball agrees near the centre with a bounded global smooth one.** -/
theorem p1cc_cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {c : E} {R : ℝ} (hR : 0 < R) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f (ball c R)) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ (∀ x ∈ ball c (R / 4), g x = f x) ∧
      ∃ M, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := by
  let φ : ContDiffBump c := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hg : ContDiff ℝ ∞ fun x => φ x • f x := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball c R
    · exact φ.contDiffAt.smul (hf.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hc : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℂ)) x := contDiffAt_const
      refine hc.congr_of_eventuallyEq ?_
      have hx' : x ∉ closedBall c (R / 2) := fun h =>
        hx (closedBall_subset_ball (by linarith) h)
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      have : φ y = 0 := φ.zero_of_le_dist (by
        have : R / 2 < dist y c := by simpa [mem_closedBall] using hy
        exact this.le)
      rw [this, zero_smul]
  have hsupp : HasCompactSupport fun x => φ x • f x := φ.hasCompactSupport.smul_right
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hg.continuous
  refine ⟨_, hg, fun x hx => ?_, max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩
  have : φ x = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hx)
  simp only [this, one_smul]

/-! ## 2. The hypotheses -/

section Hyp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Coefficients of a neck near `(0, v₀)`**: smooth on the open `U ∋ (0, v₀)`, with
`Q₊, Q₋ ≠ 0` at the centre, and over `a = 0` the ghost side is the identity. -/
structure p1ccNk (U : Set (ℂ × W)) (v₀ : W) (k1 k2 Qp Qm : ℂ × W → ℂ) : Prop where
  isOpen : IsOpen U
  mem : ((0 : ℂ), v₀) ∈ U
  k1_smooth : ContDiffOn ℝ ∞ k1 U
  k2_smooth : ContDiffOn ℝ ∞ k2 U
  Qp_smooth : ContDiffOn ℝ ∞ Qp U
  Qm_smooth : ContDiffOn ℝ ∞ Qm U
  Qp_ne : Qp (0, v₀) ≠ 0
  k1_zero : ∀ v, ((0 : ℂ), v) ∈ U → k1 (0, v) = 0
  Qm_zero : ∀ v, ((0 : ℂ), v) ∈ U → Qm (0, v) = 1

/-- **The new gluing parameter** `b(p) = a′(Q₊(p) Q₋(p), a)`. -/
def p1ccB (Qp Qm : ℂ × W → ℂ) (p : ℂ × W) : ℂ := p1pm (Qp p * Qm p) p.1

lemma p1ccB_zero (Qp Qm : ℂ × W → ℂ) (v : W) : p1ccB Qp Qm (0, v) = 0 := p1pm_zero _

lemma p1cc_exp_small {M h : ℝ} (hM : 0 ≤ M) (hh : 3 * M + 1 ≤ h) :
    M * Real.exp (-2 * Real.pi * (1 + h)) ≤ 1 / 8 := by
  have h1 := Real.add_one_le_exp (2 * Real.pi * (1 + h))
  have hpi3 := Real.pi_gt_three
  have hE : Real.exp (-2 * Real.pi * (1 + h)) * Real.exp (2 * Real.pi * (1 + h)) = 1 := by
    rw [← Real.exp_add]; simp
  have hEp := Real.exp_pos (-2 * Real.pi * (1 + h))
  have key : 8 * M ≤ Real.exp (2 * Real.pi * (1 + h)) := by nlinarith
  calc M * Real.exp (-2 * Real.pi * (1 + h))
      ≤ Real.exp (2 * Real.pi * (1 + h)) / 8 * Real.exp (-2 * Real.pi * (1 + h)) :=
        mul_le_mul_of_nonneg_right (by linarith) hEp.le
    _ = 1 / 8 := by rw [div_mul_eq_mul_div, mul_comm, hE]

variable [FiniteDimensional ℝ W] {U : Set (ℂ × W)} {v₀ : W} {k1 k2 Qp Qm : ℂ × W → ℂ}

/-- **The local form of the logarithms and the new parameter** on a ball around `(0, v₀)`. -/
theorem p1ccNk.exists_ball (N : p1ccNk U v₀ k1 k2 Qp Qm) :
    ∃ R > 0, ball ((0 : ℂ), v₀) R ⊆ U ∧
      (∀ p ∈ ball ((0 : ℂ), v₀) R, Qp p ≠ 0 ∧ Qm p ≠ 0 ∧ (Qp p * Qm p, p.1) ∈ p1pmW) ∧
      ∃ dp dm : ℂ × W → ℂ, ContDiffOn ℝ ∞ dp (ball ((0 : ℂ), v₀) R) ∧
        ContDiffOn ℝ ∞ dm (ball ((0 : ℂ), v₀) R) ∧
        (∀ p ∈ ball ((0 : ℂ), v₀) R, Complex.exp (-2 * Real.pi * dp p) = Qp p ∧
          Complex.exp (2 * Real.pi * dm p) = Qm p) ∧
        ∀ v, ((0 : ℂ), v) ∈ ball ((0 : ℂ), v₀) R → dm (0, v) = 0 := by
  have hUn := N.isOpen.mem_nhds N.mem
  have hcp : ContinuousAt Qp (0, v₀) := (N.Qp_smooth.contDiffAt hUn).continuousAt
  have hcm : ContinuousAt Qm (0, v₀) := (N.Qm_smooth.contDiffAt hUn).continuousAt
  have hm0 := N.Qm_zero v₀ N.mem
  set q₀ := Qp (0, v₀) with hq₀
  have hq0 : q₀ ≠ 0 := N.Qp_ne
  have e1 : ∀ᶠ p in 𝓝 ((0 : ℂ), v₀), Qp p / q₀ ∈ Complex.slitPlane :=
    (hcp.div_const q₀).preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by
      rw [← hq₀, div_self hq0]; exact Complex.one_mem_slitPlane))
  have e2 : ∀ᶠ p in 𝓝 ((0 : ℂ), v₀), Qm p ∈ Complex.slitPlane :=
    hcm.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by
      rw [hm0]; exact Complex.one_mem_slitPlane))
  have e3 : ∀ᶠ p in 𝓝 ((0 : ℂ), v₀), (Qp p * Qm p, p.1) ∈ p1pmW :=
    ((hcp.mul hcm).prodMk continuousAt_fst).preimage_mem_nhds (p1pm_isOpen_W.mem_nhds (by
      change (q₀ * Qm (0, v₀), (0 : ℂ)) ∈ p1pmW
      rw [hm0, mul_one]; exact p1pm_mem_W_zero hq0))
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((((eventually_mem_nhds_iff.2 hUn).and e1).and e2).and e3)
  have hsub : ball ((0 : ℂ), v₀) R ⊆ U := fun p hp => mem_of_mem_nhds (hball p hp).1.1.1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hne : ∀ p ∈ ball ((0 : ℂ), v₀) R, Qp p ≠ 0 ∧ Qm p ≠ 0 := fun p hp => by
    obtain ⟨⟨⟨-, h1⟩, h2⟩, -⟩ := hball p hp
    refine ⟨fun h => ?_, Complex.slitPlane_ne_zero h2⟩
    exact Complex.slitPlane_ne_zero h1 (by rw [h, zero_div])
  refine ⟨R, hR, hsub, fun p hp => ⟨(hne p hp).1, (hne p hp).2, (hball p hp).2⟩,
    fun p => -(Complex.log (Qp p / q₀) + Complex.log q₀) / (2 * Real.pi),
    fun p => Complex.log (Qm p) / (2 * Real.pi), ?_, ?_, fun p hp => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · intro p hp
    have hl : ContDiffAt ℝ ∞ Complex.log (Qp p / q₀) :=
      (Complex.contDiffAt_log (hball p hp).1.1.2).restrict_scalars ℝ
    have hQ : ContDiffAt ℝ ∞ (fun p => Qp p / q₀) p :=
      (N.Qp_smooth.contDiffAt (hball p hp).1.1.1).div_const q₀
    have h1 : ContDiffAt ℝ ∞ (fun p => Complex.log (Qp p / q₀)) p :=
      ContDiffAt.comp (g := Complex.log) (f := fun p => Qp p / q₀) p hl hQ
    exact ((h1.add contDiffAt_const).neg.div_const _).contDiffWithinAt
  · intro p hp
    have hl : ContDiffAt ℝ ∞ Complex.log (Qm p) :=
      (Complex.contDiffAt_log (hball p hp).1.2).restrict_scalars ℝ
    have h1 : ContDiffAt ℝ ∞ (fun p => Complex.log (Qm p)) p :=
      ContDiffAt.comp (g := Complex.log) (f := Qm) p hl
        (N.Qm_smooth.contDiffAt (hball p hp).1.1.1)
    exact (h1.div_const _).contDiffWithinAt
  · have e : -2 * (Real.pi : ℂ) * (-(Complex.log (Qp p / q₀) + Complex.log q₀) / (2 * Real.pi)) =
        Complex.log (Qp p / q₀) + Complex.log q₀ := by field_simp
    rw [e, Complex.exp_add, Complex.exp_log (div_ne_zero (hne p hp).1 hq0),
      Complex.exp_log hq0, div_mul_cancel₀ _ hq0]
  · have e : 2 * (Real.pi : ℂ) * (Complex.log (Qm p) / (2 * Real.pi)) = Complex.log (Qm p) := by
      field_simp
    rw [e, Complex.exp_log (hne p hp).2]
  · simp only
    rw [N.Qm_zero v (hsub hv), Complex.log_one, zero_div]

/-- **The hypotheses of the neck data hold** near `(0, v₀)`. -/
theorem p1cc_hyp (N : p1ccNk U v₀ k1 k2 Qp Qm) :
    ∃ K1 K2 Dp Dm : ℂ × W → ℂ, ContDiff ℝ ∞ K1 ∧ ContDiff ℝ ∞ K2 ∧ ContDiff ℝ ∞ Dp ∧
      ContDiff ℝ ∞ Dm ∧ ∃ M, 0 ≤ M ∧ ∃ r > 0, ball ((0 : ℂ), v₀) r ⊆ U ∧
      (∀ p ∈ ball ((0 : ℂ), v₀) r, K1 p = k1 p ∧ K2 p = k2 p ∧
        Complex.exp (-2 * Real.pi * Dp p) = Qp p ∧ Complex.exp (2 * Real.pi * Dm p) = Qm p ∧
        (Qp p * Qm p, p.1) ∈ p1pmW) ∧
      ∀ V : Set W, IsOpen V → V ⊆ ball v₀ r → ∀ h, 3 * M + 1 ≤ h → ∃ ε > 0, ε ≤ r ∧
        p1ncLfHyp ε V h (p1ccB Qp Qm) K1 K2 Dp Dm M := by
  obtain ⟨R, hR, hsub, hne, dp, dm, hdp, hdm, hexp, hdm0⟩ := N.exists_ball
  obtain ⟨K1, hK1, e1, M1, hM1, b1⟩ := p1cc_cutoff hR (N.k1_smooth.mono hsub)
  obtain ⟨K2, hK2, e2, M2, hM2, b2⟩ := p1cc_cutoff hR (N.k2_smooth.mono hsub)
  obtain ⟨Dp, hDp, e3, M3, hM3, b3⟩ := p1cc_cutoff hR hdp
  obtain ⟨Dm, hDm, e4, M4, hM4, b4⟩ := p1cc_cutoff hR hdm
  have hrR : ball ((0 : ℂ), v₀) (R / 4) ⊆ ball ((0 : ℂ), v₀) R := ball_subset_ball (by linarith)
  refine ⟨K1, K2, Dp, Dm, hK1, hK2, hDp, hDm, M1 + M2 + M3 + M4, by positivity, R / 4,
    by positivity, hrR.trans hsub, fun p hp => ⟨e1 p hp, e2 p hp, ?_, ?_, (hne p (hrR hp)).2.2⟩,
    fun V hV hVr h hh => ?_⟩
  · rw [e3 p hp]; exact (hexp p (hrR hp)).1
  · rw [e4 p hp]; exact (hexp p (hrR hp)).2
  have hM0 : 0 ≤ M1 + M2 + M3 + M4 := by positivity
  have hh0 : 0 < h := by linarith
  have hε : 0 < min (h257_ρ h) (R / 4) := lt_min (h257_ρ_pos hh0.le) (by positivity)
  refine ⟨min (h257_ρ h) (R / 4), hε, min_le_right _ _, ?_⟩
  have hdom : ∀ p ∈ tr257_dom (min (h257_ρ h) (R / 4)) V, p ∈ ball ((0 : ℂ), v₀) (R / 4) := by
    intro p hp
    rw [mem_ball, Prod.dist_eq, dist_zero_right]
    exact max_lt (hp.1.trans_le (min_le_right _ _)) (hVr hp.2)
  have hz : ∀ v ∈ V, ((0 : ℂ), v) ∈ ball ((0 : ℂ), v₀) (R / 4) := fun v hv =>
    hdom (0, v) ⟨by simpa using hε, hv⟩
  refine
    { h_pos := hh0
      ε_pos := hε
      ε_le := min_le_left _ _
      isOpen_V := hV
      b_smooth := fun p hp => ?_
      b_zero := fun v _ => p1ccB_zero _ _ v
      b_lt := fun p hp => ?_
      b_ne := fun p hp ha => (p1pm_spec (hne p (hrR (hdom p hp))).2.2.1 ha).1
      k1_smooth := hK1
      k2_smooth := hK2
      dp_smooth := hDp
      dm_smooth := hDm
      cb := fun p hp => ?_
      k1_zero := fun v hv => ?_
      dm_zero := fun v hv => ?_
      M_nonneg := hM0
      k1_le := fun p _ => (b1 p).trans (by linarith)
      k2_le := fun p _ => (b2 p).trans (by linarith)
      dp_le := fun p _ => (b3 p).trans (by linarith)
      dm_le := fun p _ => (b4 p).trans (by linarith)
      small := p1cc_exp_small hM0 hh
      big := hh }
  · have hpb := hrR (hdom p hp)
    have hU := N.isOpen.mem_nhds (hsub hpb)
    have hpm : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1pm q.1 q.2) (Qp p * Qm p, p.1) :=
      p1pm_contDiffOn.contDiffAt (p1pm_isOpen_dom.mem_nhds (hne p hpb).2.2.1)
    exact (hpm.comp p (((N.Qp_smooth.contDiffAt hU).mul (N.Qm_smooth.contDiffAt hU)).prodMk
      contDiffAt_fst)).contDiffWithinAt
  · by_cases ha : p.1 = 0
    · have : p = (0, p.2) := Prod.ext ha rfl
      rw [this, p1ccB_zero, norm_zero]; norm_num
    · exact (p1pm_spec (hne p (hrR (hdom p hp))).2.2.1 ha).2.1
  · have hpb := hdom p hp
    rw [p1ccB, p1pm_cZ (hne p (hrR hpb)).2.2.1, e3 p hpb, e4 p hpb,
      show 2 * (Real.pi : ℂ) * (dm p - dp p) = -2 * Real.pi * dp p + 2 * Real.pi * dm p by ring,
      Complex.exp_add, (hexp p (hrR hpb)).1, (hexp p (hrR hpb)).2]
  · rw [e1 _ (hz v hv)]; exact N.k1_zero v (hsub (hrR (hz v hv)))
  · rw [e4 _ (hz v hv)]; exact hdm0 v (hrR (hz v hv))

end Hyp

/-! ## 3. Theorem 2.57 with its equations -/

section Thm

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **Theorem 2.57 for smooth coefficients, with the equations**: if `p1ncLfHyp` holds for all
heights `h ≥ 3M + 1`, with `ε ≤ r`, then for all large `h` the map `Φ` of the data is sc-smooth
on `O ⊕ E`, `O ⊇ {0} × V` open, and solves its equations there. -/
theorem p1cc_theorem_2_57_sol (hδ : 0 < δ 0) {b k1 k2 dp dm : ℂ × W → ℂ} {M r : ℝ}
    {V Kv : Set W} (hKv : IsCompact Kv) (hVK : V ⊆ Kv) (hM : 0 ≤ M)
    (hk1 : ContDiff ℝ ∞ k1) (hk2 : ContDiff ℝ ∞ k2)
    (hall : ∀ h, 3 * M + 1 ≤ h → ∃ ε > 0, ε ≤ r ∧ p1ncLfHyp ε V h b k1 k2 dp dm M) :
    ∃ h₀, 1 ≤ h₀ ∧ ∀ h, h₀ ≤ h → ∃ ε > 0, ε ≤ r ∧ ∃ H : p1ncLfHyp ε V h b k1 k2 dp dm M,
      ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ (p1ncLfData H).dom ∧
        (∀ v ∈ V, ((0 : ℂ), v) ∈ O) ∧
        IsScSmooth (famDom (scPair δ h0 hmono) O)
          (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H)) ∧
        ∀ q ∈ famDom (scPair δ h0 hmono) O,
          tr257_Solves δ h0 hmono hβ hβ' (h257_α h q.1.1) ((p1ncLfData H).b q.1)
            (tr257_cylMap fun z => (p1ncLfData H).Fp q.1 (z + h))
            (tr257_cylMap fun z => (p1ncLfData H).Fm q.1 (z - h)) q.2
            (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H) q) := by
  obtain ⟨Cζ, hCζ0, hCζ⟩ := p1nc_lf_RP_bound ((isCompact_closedBall (0 : ℂ) 1).prod hKv) hk1 hk2
  have hη := wide257_η_pos
  set h₀ := max (3 * M + 1) (1 + (Cζ + 1) / lift257_η) with hh₀
  have hh₀1 : 1 ≤ h₀ := le_max_of_le_left (by linarith)
  refine ⟨h₀, hh₀1, fun h hh => ?_⟩
  have hb : 3 * M + 1 ≤ h := (le_max_left _ _).trans hh
  have hc : 1 + (Cζ + 1) / lift257_η ≤ h := (le_max_right _ _).trans hh
  obtain ⟨ε, hε, hεr, H⟩ := hall h hb
  have hG : germ257_NFGermDecay (p1ncLfData H) := by
    refine p1nc_lf_nfGermDecay H hKv hVK hCζ0 hCζ (by linarith) ?_
    have : (Cζ + 1) / lift257_η ≤ h - 1 := by linarith
    rw [div_le_iff₀ hη] at this
    linarith
  exact ⟨ε, hε, hεr, H, p1nex_h_germ_decay_solves δ h0 hmono hβ hβ' hδ (hh₀1.trans hh) hG⟩

end Thm

/-- **The hypotheses are satisfiable**: `κ₁ = c(a)`, `κ₂ = 1`, `Q₊ = 2`, `Q₋ = 1 + c(a)` on
`W = ℂ`; none of the coefficients is trivial. -/
theorem p1cc_hyp_witness : p1ccNk (univ : Set (ℂ × ℂ)) (0 : ℂ) (fun p => sdnl_cZ p.1)
    (fun _ => 1) (fun _ => 2) (fun p => 1 + sdnl_cZ p.1) where
  isOpen := isOpen_univ
  mem := mem_univ _
  k1_smooth := (sdnl_contDiff_cZ.comp contDiff_fst).contDiffOn
  k2_smooth := contDiffOn_const
  Qp_smooth := contDiffOn_const
  Qm_smooth := (contDiff_const.add (sdnl_contDiff_cZ.comp contDiff_fst)).contDiffOn
  Qp_ne := two_ne_zero
  k1_zero v _ := sdnl_cZ_zero
  Qm_zero v _ := by simp [sdnl_cZ_zero]

end GWMemoir

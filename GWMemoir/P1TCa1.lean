import GWMemoir.P1TTa11

/-!
# Neck data with a general Möbius map of the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(data (1)–(3)), for the transitions of `Z̄_{0,3}(ℙ¹, [ℙ¹])` between a chart at `D₁₂₃` and a corner
chart (Lemmas 3.14–3.17).

The two ghosts of a corner map, glued at their common node with a parameter `a₂ ≠ 0`, form one
ghost sphere with three marked points.  A chart at `D₁₂₃` puts one of the marked points at `−e₂`,
the corner chart does not.  So over `a₁ = 0` the change of the ghost sphere is a Möbius map that
keeps the node and moves `−e₂`; in the coordinate `χ` it is `z ↦ Q z/(1 + κ₁ z)` with `κ₁ ≠ 0`.
`p1tc1Hyp` is `p1ttHyp` (`GWMemoir.P1TTa1`) without the condition `κ₁ = 0` over `a = 0`.

## Main results

* `p1tc1Hyp`, `p1tc1Hyp.of_tt`; **`p1tc1Hyp.symm`**: the hypotheses are symmetric under the
  exchange of the two sides of the neck, `(κ₁, κ₂, d₊, d₋) ↦ (κ₂, κ₁, −d₋, −d₊)`;
* `p1tc1Hyp.conv`: at each `p` there are data `p1ncLfHyp` with the same main-side neck map, and for
  `a ≠ 0` with the same values at `p`;
* **`p1tc1Data`**: the data `h257_Data W h` with `Fp = N₊`, `Fm = N₋`;
* `p1tc1_nfGermDecay`: the normal form with germ decay;
* **`p1tc1_theorem_2_57_sol`**: Theorem 2.57 with its equations.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist IsCutoff famDom scPair)
open Neck.Trans257

/-! ## 1. The hypotheses -/

section Hyp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **What the neck maps need to be data of Theorem 2.57**, with any Möbius map that keeps the node
on the ghost side over `a = 0`. -/
structure p1tc1Hyp (ε : ℝ) (V : Set W) (h : ℝ) (b k1 k2 dp dm : ℂ × W → ℂ) (M : ℝ) : Prop where
  h_pos : 0 < h
  ε_pos : 0 < ε
  ε_le : ε ≤ h257_ρ h
  isOpen_V : IsOpen V
  b_smooth : ContDiffOn ℝ ∞ b (tr257_dom ε V)
  b_zero : ∀ v ∈ V, b (0, v) = 0
  b_lt : ∀ p ∈ tr257_dom ε V, ‖b p‖ < 1 / 2
  b_ne : ∀ p ∈ tr257_dom ε V, p.1 ≠ 0 → b p ≠ 0
  k1_smooth : ContDiff ℝ ∞ k1
  k2_smooth : ContDiff ℝ ∞ k2
  dp_smooth : ContDiff ℝ ∞ dp
  dm_smooth : ContDiff ℝ ∞ dm
  cb : ∀ p ∈ tr257_dom ε V,
    sdnl_cZ (b p) = Complex.exp (2 * Real.pi * (dm p - dp p)) * sdnl_cZ p.1
  M_nonneg : 0 ≤ M
  k1_le : ∀ p ∈ tr257_dom ε V, ‖k1 p‖ ≤ M
  k2_le : ∀ p ∈ tr257_dom ε V, ‖k2 p‖ ≤ M
  dp_le : ∀ p ∈ tr257_dom ε V, ‖dp p‖ ≤ M
  dm_le : ∀ p ∈ tr257_dom ε V, ‖dm p‖ ≤ M
  small : M * Real.exp (-2 * Real.pi * (1 + h)) ≤ 1 / 8
  big : 3 * M + 1 ≤ h

variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

/-- The data with `κ₁ = 0` over `a = 0` are a special case. -/
theorem p1tc1Hyp.of_tt (H : p1ttHyp ε V h b k1 k2 dp dm M) : p1tc1Hyp ε V h b k1 k2 dp dm M :=
  ⟨H.h_pos, H.ε_pos, H.ε_le, H.isOpen_V, H.b_smooth, H.b_zero, H.b_lt, H.b_ne, H.k1_smooth,
    H.k2_smooth, H.dp_smooth, H.dm_smooth, H.cb, H.M_nonneg, H.k1_le, H.k2_le,
    H.dp_le, H.dm_le, H.small, H.big⟩

/-- **The exchange of the two sides of the neck.** -/
theorem p1tc1Hyp.symm (H : p1tc1Hyp ε V h b k1 k2 dp dm M) :
    p1tc1Hyp ε V h b k2 k1 (fun q => -dm q) (fun q => -dp q) M :=
  ⟨H.h_pos, H.ε_pos, H.ε_le, H.isOpen_V, H.b_smooth, H.b_zero, H.b_lt, H.b_ne, H.k2_smooth,
    H.k1_smooth, H.dm_smooth.neg, H.dp_smooth.neg,
    fun p hp => (H.cb p hp).trans (by congr 3; ring), H.M_nonneg, H.k2_le, H.k1_le,
    fun p hp => (norm_neg _).trans_le (H.dm_le p hp),
    fun p hp => (norm_neg _).trans_le (H.dp_le p hp), H.small, H.big⟩

/-- **Data `p1ncLfHyp` with the same main-side neck map at a given point `p`**, and with the same
values at `p` if `a ≠ 0`. -/
theorem p1tc1Hyp.conv (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) :
    ∃ b' k1' k2' dp' dm' : ℂ × W → ℂ, p1ncLfHyp ε V h b' k1' k2' dp' dm' M ∧ b' p = b p ∧
      p1ncLfNp k1' k2' dp' p = p1ncLfNp k1 k2 dp p ∧ k2' p = k2 p ∧ dp' p = dp p ∧
      (p.1 ≠ 0 → k1' p = k1 p ∧ dm' p = dm p) := by
  have hpi := Real.pi_pos
  have hh := H.h_pos
  have hM := H.M_nonneg
  have hbig := H.big
  set k1' : ℂ × W → ℂ := fun q => (p1ttTh p.1 q.1 : ℂ) * k1 p with hk1'
  set dm' : ℂ × W → ℂ := fun q => (p1ttTh p.1 q.1 : ℂ) * dm p with hdm'
  set L : ℂ × W → ℂ := fun q => Complex.exp (2 * Real.pi * (dm' q - dp p)) with hL
  set b' : ℂ × W → ℂ := fun q => p1pm (L q) q.1 with hb'
  have hTs : ∀ x : ℂ, ContDiff ℝ ∞ fun q : ℂ × W => (p1ttTh p.1 q.1 : ℂ) * x := fun x =>
    (Complex.ofRealCLM.contDiff.comp ((p1ttTh_smooth p.1).comp contDiff_fst)).mul contDiff_const
  have hLs : ContDiff ℝ ∞ L :=
    ContDiff.cexp (contDiff_const.mul ((hTs (dm p)).sub contDiff_const))
  have hdom : ∀ q ∈ tr257_dom ε V, (L q, q.1) ∈ p1pmDom := by
    intro q hq
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    change ‖L q * sdnl_cZ q.1‖ < sdnl_η
    by_cases ha : q.1 = 0
    · rw [ha, sdnl_cZ_zero, mul_zero, norm_zero]; exact p1pm_η_pos
    have hlen := p1tt_len_gt hh.le ha (hq.1.le.trans H.ε_le)
    have h1 := (p1nc_lf_re_le ((p1ttTh_norm_le p.1 q.1 (dm p)).trans (H.dm_le p hp)))
    have h2 := p1nc_lf_re_le (H.dp_le p hp)
    rw [abs_le] at h1 h2
    rw [norm_mul, p1nc_lf_norm_cZ ha, hL, Complex.norm_exp, ← Real.exp_add, sdnl_η]
    refine Real.exp_lt_exp.2 ?_
    have hre : (2 * (Real.pi : ℂ) * (dm' q - dp p)).re =
        2 * Real.pi * ((dm' q).re - (dp p).re) := by
      simp [Complex.mul_re]
    rw [hre]
    have h3 : (dm' q).re ≤ M := h1.2
    nlinarith
  have hdmp : p.1 ≠ 0 → dm' p = dm p := fun h0 => by
    simp only [hdm', p1ttTh_self h0, Complex.ofReal_one, one_mul]
  have hk1p : p.1 ≠ 0 → k1' p = k1 p := fun h0 => by
    simp only [hk1', p1ttTh_self h0, Complex.ofReal_one, one_mul]
  refine ⟨b', k1', fun _ => k2 p, fun _ => dp p, dm', ?_, ?_, ?_, rfl, rfl,
    fun h0 => ⟨hk1p h0, hdmp h0⟩⟩
  · exact
      { h_pos := hh
        ε_pos := H.ε_pos
        ε_le := H.ε_le
        isOpen_V := H.isOpen_V
        b_smooth := p1pm_contDiffOn.comp (hLs.prodMk contDiff_fst).contDiffOn hdom
        b_zero := fun v _ => p1pm_zero _
        b_lt := fun q hq => by
          by_cases ha : q.1 = 0
          · change ‖p1pm (L q) q.1‖ < _
            rw [ha, p1pm_zero, norm_zero]; norm_num
          · exact (p1pm_spec (hdom q hq) ha).2.1
        b_ne := fun q hq ha => (p1pm_spec (hdom q hq) ha).1
        k1_smooth := hTs _
        k2_smooth := contDiff_const
        dp_smooth := contDiff_const
        dm_smooth := hTs _
        cb := fun q hq => p1pm_cZ (hdom q hq)
        k1_zero := fun v _ => by
          change (p1ttTh p.1 0 : ℂ) * _ = 0
          rw [p1ttTh_zero, Complex.ofReal_zero, zero_mul]
        dm_zero := fun v _ => by
          change (p1ttTh p.1 0 : ℂ) * _ = 0
          rw [p1ttTh_zero, Complex.ofReal_zero, zero_mul]
        M_nonneg := hM
        k1_le := fun q _ => (p1ttTh_norm_le _ _ _).trans (H.k1_le p hp)
        k2_le := fun q _ => H.k2_le p hp
        dp_le := fun q _ => H.dp_le p hp
        dm_le := fun q _ => (p1ttTh_norm_le _ _ _).trans (H.dm_le p hp)
        small := H.small
        big := hbig }
  · by_cases ha : p.1 = 0
    · have : p = (0, p.2) := Prod.ext ha rfl
      change p1pm (L p) p.1 = _
      rw [ha, p1pm_zero, this, H.b_zero _ hp.2]
    · refine (p1pm_eq_iff (hdom p hp)).2 ?_
      rw [H.cb p hp, hL]
      simp only [hdmp ha]
  · funext w
    by_cases ha : p.1 = 0
    · simp only [p1ncLfNp, ha, p1nc_lf_Xv_zero, mul_zero]
    · simp only [p1ncLfNp, hk1p ha]

lemma p1tc1_len_b (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) :
    glLength (b p) = glLength p.1 - (dm p - dp p).re :=
  p1nc_lf_len_rel ha (H.b_ne p hp ha) (H.cb p hp)

end Hyp

/-! ## 2. The main side -/

section Main

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

theorem p1tc1_Np_holo (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) :
    DifferentiableOn ℂ (p1ncLfNp k1 k2 dp p) (h257_stripP h p.1) := by
  obtain ⟨b', k1', k2', dp', dm', H', -, e, -⟩ := H.conv hp
  rw [← e]
  exact p1nc_lf_Np_holo H' hp

theorem p1tc1_Np_inj (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z w : ℂ} (hz : z ∈ h257_stripP h p.1) (hw : w ∈ h257_stripP h p.1)
    (hk : ∃ k : ℤ, p1ncLfNp k1 k2 dp p z = p1ncLfNp k1 k2 dp p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨b', k1', k2', dp', dm', H', -, e, -⟩ := H.conv hp
  rw [← e] at hk
  exact p1nc_lf_Np_inj' H' hp hz hw hk

theorem p1tc1_Np_maps (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z : ℂ} (hz : z ∈ h257_stripP h p.1) :
    p1ncLfNp k1 k2 dp p z ∈ tr257_stripP (b p) := by
  obtain ⟨b', k1', k2', dp', dm', H', e0, e, -⟩ := H.conv hp
  rw [← e, ← e0]
  exact p1nc_lf_Np_maps H' hp hz

theorem p1tc1_covP (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {w : ℂ} (hw : h + 3 * M + 2 ≤ w.re)
    (hor : p.1 = 0 ∨ w.re ≤ glLength (b p) - (h + 3 * M + 2)) :
    ∃ z ∈ h257_stripP h p.1, ∃ k : ℤ, p1ncLfNp k1 k2 dp p z = w + k * Complex.I := by
  obtain ⟨b', k1', k2', dp', dm', H', e0, e, -⟩ := H.conv hp
  rw [← e0] at hor
  rw [← e]
  exact p1nc_lf_covP H' hp hw hor

lemma p1tc1_neg_mem_stripM {a z : ℂ} (hz : z ∈ h257_stripP h a) : -z ∈ h257_stripM h a := by
  refine ⟨by simp only [Complex.neg_re]; linarith [hz.1], ?_⟩
  rcases hz.2 with h0 | h0
  · exact Or.inl h0
  · right; simp only [Complex.neg_re]; linarith

lemma p1tc1_neg_mem_tr {a z : ℂ} (hz : z ∈ tr257_stripP a) : -z ∈ tr257_stripM a := by
  refine ⟨by simp only [Complex.neg_re]; linarith [hz.1], ?_⟩
  rcases hz.2 with h0 | h0
  · exact Or.inl h0
  · right; simp only [Complex.neg_re]; linarith

/-! ## 3. The ghost side and the data -/

theorem p1tc1_Nm_holo (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) :
    DifferentiableOn ℂ (p1ncLfNm k1 k2 dm p) (h257_stripM h p.1) := by
  have h1 := p1tc1_Np_holo H.symm hp
  exact (h1.comp differentiableOn_id.neg fun z hz => p1nc_lf_neg_mem_stripP hz).neg

theorem p1tc1_Nm_inj (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z w : ℂ} (hz : z ∈ h257_stripM h p.1) (hw : w ∈ h257_stripM h p.1)
    (hk : ∃ k : ℤ, p1ncLfNm k1 k2 dm p z = p1ncLfNm k1 k2 dm p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨k, hk⟩ := hk
  obtain ⟨k', hk'⟩ := p1tc1_Np_inj H.symm hp (p1nc_lf_neg_mem_stripP hz)
    (p1nc_lf_neg_mem_stripP hw) ⟨-k, by
      simp only [p1ncLfNm] at hk; push_cast; linear_combination -hk⟩
  exact ⟨-k', by push_cast; linear_combination -hk'⟩

theorem p1tc1_Nm_maps (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z : ℂ} (hz : z ∈ h257_stripM h p.1) :
    p1ncLfNm k1 k2 dm p z ∈ tr257_stripM (b p) :=
  p1tc1_neg_mem_tr (p1tc1_Np_maps H.symm hp (p1nc_lf_neg_mem_stripP hz))

/-- **The neck maps as data of Theorem 2.57**, with `H = h + 3M + 2`. -/
def p1tc1Data [FiniteDimensional ℝ W] (H : p1tc1Hyp ε V h b k1 k2 dp dm M) : h257_Data W h where
  h_pos := H.h_pos
  ε := ε
  ε_pos := H.ε_pos
  ε_le := H.ε_le
  V := V
  isOpen_V := H.isOpen_V
  b := b
  b_smooth := H.b_smooth
  b_zero := H.b_zero
  b_lt := H.b_lt
  b_ne := H.b_ne
  Fp := p1ncLfNp k1 k2 dp
  Fm := p1ncLfNm k1 k2 dm
  Fp_smooth := (p1nc_lf_contDiff_Np H.k1_smooth H.k2_smooth H.dp_smooth).contDiffOn
  Fm_smooth := (p1nc_lf_contDiff_Nm H.k1_smooth H.k2_smooth H.dm_smooth).contDiffOn
  Fp_holo _ hp := p1tc1_Np_holo H hp
  Fm_holo _ hp := p1tc1_Nm_holo H hp
  Fp_per := p1nc_lf_Np_per k1 k2 dp
  Fm_per := p1nc_lf_Nm_per k1 k2 dm
  Fp_inj _ hp _ hz _ hw hk := p1tc1_Np_inj H hp hz hw hk
  Fm_inj _ hp _ hz _ hw hk := p1tc1_Nm_inj H hp hz hw hk
  Fp_maps _ hp _ hz := p1tc1_Np_maps H hp hz
  Fm_maps _ hp _ hz := p1tc1_Nm_maps H hp hz
  compat p hp ha z hz := by
    obtain ⟨b', k1', k2', dp', dm', H', e0, e, e2, -, e4⟩ := H.conv hp
    rw [← e, ← p1tt_Nm_congr (e4 ha).1 e2 (e4 ha).2, ← e0]
    exact p1nc_lf_compat H' hp ha hz
  H := h + 3 * M + 2
  H_pos := by have := H.h_pos; have := H.M_nonneg; linarith
  covP _ hp _ hw hor := p1tc1_covP H hp hw hor
  covM p hp ha w hw := by
    obtain ⟨z, hz, k, hk⟩ := p1tc1_covP H.symm hp (w := -w)
      (by simp only [Complex.neg_re]; linarith) (Or.inl ha)
    refine ⟨-z, p1tc1_neg_mem_stripM hz, -k, ?_⟩
    simp only [p1ncLfNm, neg_neg, hk]
    push_cast; ring

@[simp] lemma p1tc1Data_Fp [FiniteDimensional ℝ W] (H : p1tc1Hyp ε V h b k1 k2 dp dm M) :
    (p1tc1Data H).Fp = p1ncLfNp k1 k2 dp := rfl

@[simp] lemma p1tc1Data_Fm [FiniteDimensional ℝ W] (H : p1tc1Hyp ε V h b k1 k2 dp dm M) :
    (p1tc1Data H).Fm = p1ncLfNm k1 k2 dm := rfl

@[simp] lemma p1tc1Data_b [FiniteDimensional ℝ W] (H : p1tc1Hyp ε V h b k1 k2 dp dm M) :
    (p1tc1Data H).b = b := rfl

end Main

/-! ## 4. The normal form -/

section NF

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The normal form of the shifted neck data, with decay constant `C_ζ + 1`.** -/
theorem p1tc1_nfGermDecay {ε h M : ℝ} {V Kv : Set W} {b k1 k2 dp dm : ℂ × W → ℂ}
    (H : p1tc1Hyp ε V h b k1 k2 dp dm M) (hKv : IsCompact Kv) (hVK : V ⊆ Kv) {Cζ : ℝ}
    (hCζ0 : 0 ≤ Cζ)
    (hCζ : ∀ m : ℝ, 1 ≤ m → ∃ Cξ, 0 ≤ Cξ ∧ ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ Kv, ∀ s : ℂ,
      0 ≤ s.re → ∀ i ≤ 1,
      ‖iteratedFDeriv ℝ i (p1ncLfRP m k1 k2 id) (q, s)‖ ≤
          (Cζ + Cξ * expNegInvGlue (em257_E q.1)) * Real.exp (-s.re) ∧
      ‖iteratedFDeriv ℝ i (p1ncLfRM m k1 k2 id) (q, s)‖ ≤
          (Cζ + Cξ * expNegInvGlue (em257_E q.1)) * Real.exp (-s.re))
    (h1 : 1 ≤ h) (hh : Cζ + 1 ≤ lift257_η * (h - 1)) :
    germ257_NFGermDecay (p1tc1Data H) := by
  intro v₀ hv₀ Δ hΔ
  have hh0 : 0 < h := H.h_pos
  have hpi := Real.pi_pos
  set m := Real.exp (2 * Real.pi * Δ) with hmdef
  have hm : 1 ≤ m := Real.one_le_exp (by nlinarith)
  obtain ⟨Cξ, hCξ0, hCξ⟩ := hCζ m hm
  -- the radius for the `ξ̃`-part
  have hfc : Continuous fun c : ℂ => Cξ * expNegInvGlue (em257_E c) :=
    continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp
      em257_contDiff_E.continuous)
  have hf0 : (fun c : ℂ => Cξ * expNegInvGlue (em257_E c)) 0 < 1 := by
    simp [glw257_E_zero, expNegInvGlue.zero]
  obtain ⟨ε₁, hε₁, hf⟩ := Metric.eventually_nhds_iff.1
    (hfc.continuousAt.eventually (gt_mem_nhds hf0))
  set ε' := min ε (min ε₁ 1) with hε'def
  have hε' : 0 < ε' := lt_min H.ε_pos (lt_min hε₁ one_pos)
  let w : germ257_Win (p1tc1Data H).ε (p1tc1Data H).V :=
    ⟨ε', V, hε', min_le_left _ _, H.isOpen_V, subset_rfl⟩
  set D' := germ257_restrictH (p1tc1Data H) w with hD'
  set S := h257_shift D' with hS
  set g := p1ncLfGA (W := W) h with hg
  have hgs : ContDiff ℝ ∞ g := p1nc_lf_contDiff_GA hh0.le
  -- facts on the shifted domain
  have hD'dom : ∀ p ∈ S.dom, g p ∈ tr257_dom ε' V := fun p hp => h257_mem_dom_A D' hp
  have hHdom : ∀ p ∈ S.dom, g p ∈ tr257_dom ε V := fun p hp =>
    ⟨lt_of_lt_of_le (hD'dom p hp).1 (min_le_left _ _), (hD'dom p hp).2⟩
  set K := closedBall (0 : ℂ) 1 ×ˢ Kv with hKdef
  have hK : IsCompact K := (isCompact_closedBall 0 1).prod hKv
  set T := {q : ℂ × W | q ∈ K ∧ Cξ * expNegInvGlue (em257_E q.1) ≤ 1} with hTdef
  have hgT : ∀ p ∈ S.dom, g p ∈ T := by
    intro p hp
    have h1' := (hD'dom p hp).1
    refine ⟨⟨?_, hVK (hD'dom p hp).2⟩, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact (h1'.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    · have := hf (show dist (g p).1 0 < ε₁ by
        rw [dist_zero_right]
        exact h1'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      exact this.le
  have hSK : S.dom ⊆ closedBall (0 : ℂ) 1 ×ˢ Kv := by
    intro p hp
    refine ⟨?_, hVK hp.2⟩
    rw [mem_closedBall, dist_zero_right]
    have := hp.1
    have hεs : h257_εs h ε' ≤ 1 / 3 := h257_εs_le hh0.le hε' ((min_le_left _ _).trans H.ε_le)
    change ‖p.1‖ < h257_εs h ε' at this
    linarith
  -- bounds on `T`
  set C := Cζ + 1 with hCdef
  have hTb : ∀ q ∈ T, ∀ s : ℂ, 0 ≤ s.re → ∀ i ≤ 1,
      ‖iteratedFDeriv ℝ i (p1ncLfRP m k1 k2 id) (q, s)‖ ≤ C * Real.exp (-s.re) ∧
      ‖iteratedFDeriv ℝ i (p1ncLfRM m k1 k2 id) (q, s)‖ ≤ C * Real.exp (-s.re) := by
    intro q hq s hs i hi
    obtain ⟨b1, b2⟩ := hCξ q hq.1 s hs i hi
    have hle : (Cζ + Cξ * expNegInvGlue (em257_E q.1)) * Real.exp (-s.re) ≤
        C * Real.exp (-s.re) :=
      mul_le_mul_of_nonneg_right (by linarith [hq.2]) (Real.exp_pos _).le
    exact ⟨b1.trans hle, b2.trans hle⟩
  have hRPs : ContDiff ℝ ∞ (p1ncLfRP m k1 k2 (id : ℂ × W → ℂ × W)) :=
    (p1nc_lf_dec_RP hK subset_rfl hm H.k1_smooth H.k2_smooth contDiff_id le_rfl
      (by positivity)).1
  have hRMs : ContDiff ℝ ∞ (p1ncLfRM m k1 k2 (id : ℂ × W → ℂ × W)) :=
    (p1nc_lf_dec_RM hK subset_rfl hm H.k1_smooth H.k2_smooth contDiff_id le_rfl
      (by positivity)).1
  -- the remainders
  obtain ⟨rp, hrp⟩ : ∃ rp : ℂ × W → ℂ → ℂ, rp = fun p s => p1ncLfRP m k1 k2 id (g p, s) :=
    ⟨_, rfl⟩
  obtain ⟨rm, hrm⟩ : ∃ rm : ℂ × W → ℂ → ℂ, rm = fun p t => p1ncLfRM m k1 k2 id (g p, -t) :=
    ⟨_, rfl⟩
  have hUP : wide257_UnifDecay S.dom 1 rp C := by
    rw [hrp]
    exact p1nc_lf_unif_P (F := p1ncLfRP m k1 k2 id) hgT hRPs fun q hq s hs i hi =>
      (hTb q hq s hs i hi).1
  have hUM : wide257_UnifDecay S.dom (-1) rm C := by
    rw [hrm]
    exact p1nc_lf_unif_M (F := p1ncLfRM m k1 k2 id) hgT hRMs fun q hq s hs i hi =>
      (hTb q hq s hs i hi).2
  have hCe : ∀ x, h ≤ x → C * Real.exp (-x) ≤ 1 / 8 := fun x hx => p1nc_lf_Cexp h1 hh hx
  have hrpG : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => rp q.1 q.2 := by
    rw [hrp]
    exact hRPs.comp ((hgs.comp contDiff_fst).prodMk contDiff_snd)
  have hrmG : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => rm q.1 q.2 := by
    rw [hrm]
    exact hRMs.comp ((hgs.comp contDiff_fst).prodMk contDiff_snd.neg)
  -- Lipschitz bounds
  have hlipP : ∀ p ∈ S.dom, ∀ s ∈ {s : ℂ | h ≤ s.re}, ∀ t ∈ {s : ℂ | h ≤ s.re},
      ‖rp p s - rp p t‖ ≤ 1 / 2 * ‖s - t‖ := by
    intro p hp s hs t ht
    have hd : Differentiable ℝ (rp p) :=
      (hrpG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := rp p) (C := 1 / 2)
      (fun x _ => hd x) (fun x hx => ?_) (convex_halfSpace_re_ge h) ht hs
    · exact this
    · have hx' : h ≤ x.re := hx
      refine (hUP.der p hp x (by simp; linarith)).trans ?_
      have := hCe x.re hx'
      simp only [one_mul]; linarith
  have hlipM : ∀ p ∈ S.dom, ∀ s ∈ {s : ℂ | s.re ≤ -h}, ∀ t ∈ {s : ℂ | s.re ≤ -h},
      ‖rm p s - rm p t‖ ≤ 1 / 2 * ‖s - t‖ := by
    intro p hp s hs t ht
    have hd : Differentiable ℝ (rm p) :=
      (hrmG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := rm p) (C := 1 / 2)
      (fun x _ => hd x) (fun x hx => ?_) (convex_halfSpace_re_le (-h)) ht hs
    · exact this
    · have hx' : x.re ≤ -h := hx
      refine (hUM.der p hp x (by simp; linarith)).trans ?_
      have := hCe (-x.re) (by linarith)
      simp only [neg_one_mul, neg_neg] at this ⊢; linarith
  have hperP : ∀ p s (k : ℤ), rp p (s + k * Complex.I) = rp p s := fun p s k => by
    rw [hrp]; exact p1nc_lf_RP_per m k1 k2 id (g p) s k
  have hperM : ∀ p t (k : ℤ), rm p (t + k * Complex.I) = rm p t := by
    intro p t k
    rw [hrm]
    simp only
    rw [show -(t + k * Complex.I) = -t + ((-k : ℤ) : ℂ) * Complex.I by push_cast; ring,
      p1nc_lf_RM_per]
  -- the normal form
  refine ⟨w, hv₀, fun p => (h : ℂ) + dp (g p), fun p => -(h : ℂ) + dm (g p),
    contDiff_const.add (H.dp_smooth.comp hgs), contDiff_const.add (H.dm_smooth.comp hgs),
    rp, rm, C, ?_, hUP, hUM, hh⟩
  have hmax : ∀ p ∈ S.dom, ‖dp (g p)‖ ≤ M ∧ ‖dm (g p)‖ ≤ M := fun p hp =>
    ⟨H.dp_le _ (hHdom p hp), H.dm_le _ (hHdom p hp)⟩
  have hbig := H.big
  have hM0 := H.M_nonneg
  refine
    { one_lt_Δ := hΔ
      dp_smooth := (contDiff_const.add (H.dp_smooth.comp hgs)).contDiffOn
      dm_smooth := (contDiff_const.add (H.dm_smooth.comp hgs)).contDiffOn
      rp_smooth := ?_
      rm_smooth := ?_
      rp_per := fun p z => by
        rw [show z + Complex.I + h = (z + h) + ((1 : ℤ) : ℂ) * Complex.I by push_cast; ring]
        exact hperP p (z + h) 1
      rm_per := fun p z => by
        rw [show z + Complex.I - h = (z - h) + ((1 : ℤ) : ℂ) * Complex.I by push_cast; ring]
        exact hperM p (z - h) 1
      rp_decay := ?_
      rm_decay := ?_
      extP_maps := fun p hp z hz => ?_
      extM_maps := fun p hp z hz => ?_
      extP_inj := fun p hp z hz w' hw hk => ?_
      extM_inj := fun p hp z hz w' hw hk => ?_
      Fp_eq := fun p hp z hz => ?_
      Fm_eq := fun p hp z hz => ?_ }
  · exact hrpG.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  · exact hrmG.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  · have e : p1ncLfRP m k1 k2 g = fun q => p1ncLfRP m k1 k2 id (g q.1, q.2) :=
      funext fun q => p1nc_lf_RP_GA m k1 k2 g q.1 q.2
    have hdec : ∀ ε, 0 ≤ ε → ε < 2 * Real.pi →
        p1ncLfDec S.dom ε (fun q => p1ncLfRP m k1 k2 id (g q.1, q.2)) :=
      fun ε h0 h2 => e ▸ p1nc_lf_dec_RP hK hSK hm H.k1_smooth H.k2_smooth hgs h0 h2
    rw [hrp]
    exact p1nc_lf_em257_decayP hdec hh0.le
  · have e : p1ncLfRM m k1 k2 g = fun q => p1ncLfRM m k1 k2 id (g q.1, q.2) :=
      funext fun q => p1nc_lf_RM_GA m k1 k2 g q.1 q.2
    have hdec : ∀ ε, 0 ≤ ε → ε < 2 * Real.pi →
        p1ncLfDec S.dom ε (fun q => p1ncLfRM m k1 k2 id (g q.1, q.2)) :=
      fun ε h0 h2 => e ▸ p1nc_lf_dec_RM hK hSK hm H.k1_smooth H.k2_smooth hgs h0 h2
    have e2 : (fun p z => rm p (z - h)) =
        fun p w => (fun q : (ℂ × W) × ℂ => p1ncLfRM m k1 k2 id (g q.1, q.2)) (p, -w + h) := by
      funext p z
      rw [hrm]
      simp only
      rw [show -(z - (h : ℂ)) = -z + h by ring]
    rw [e2]
    exact p1nc_lf_em257_decayM hdec hh0.le
  · -- `extP_maps`
    have hz' : 0 ≤ z.re := hz
    have hr := hUP.val p hp (z + h) (by simp; linarith)
    have hr' := hCe (z + h : ℂ).re (by simp; linarith)
    have a1 := (abs_le.1 (Complex.abs_re_le_norm (dp (g p)))).1
    have a2 := (abs_le.1 (Complex.abs_re_le_norm (rp p (z + h)))).1
    have := (hmax p hp).1
    show 0 ≤ (z + ((h : ℂ) + dp (g p)) + rp p (z + h)).re
    simp only [Complex.add_re, Complex.ofReal_re, one_mul] at hr hr' ⊢
    nlinarith
  · -- `extM_maps`
    have hz' : z.re ≤ 0 := hz
    have hr := hUM.val p hp (z - h) (by simp; linarith)
    have hr' := hCe (-(z - h : ℂ).re) (by simp; linarith)
    have a1 := (abs_le.1 (Complex.abs_re_le_norm (dm (g p)))).2
    have a2 := (abs_le.1 (Complex.abs_re_le_norm (rm p (z - h)))).2
    have := (hmax p hp).2
    show (z + (-(h : ℂ) + dm (g p)) + rm p (z - h)).re ≤ 0
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, neg_one_mul,
      neg_neg] at hr hr' ⊢
    nlinarith
  · -- `extP_inj`
    have hU : ∀ s ∈ em257_halfP, ∀ k : ℤ, s + k * Complex.I ∈ em257_halfP := by
      intro s hs k
      show 0 ≤ (s + k * Complex.I).re
      simpa using (show (0 : ℝ) ≤ s.re from hs)
    refine p1nc_lf_inj_of_lip (r := fun s => rp p (s + h)) (U := em257_halfP) (fun s k => ?_) hU
      (fun s hs t ht => ?_) _ hz hw hk
    · rw [show s + k * Complex.I + h = (s + h) + k * Complex.I by ring]
      exact hperP p _ k
    · have := hlipP p hp (s + h) (by show h ≤ (s + h).re; simp; linarith [show 0 ≤ s.re from hs])
        (t + h) (by show h ≤ (t + h).re; simp; linarith [show 0 ≤ t.re from ht])
      simpa using this
  · -- `extM_inj`
    have hU : ∀ s ∈ em257_halfM, ∀ k : ℤ, s + k * Complex.I ∈ em257_halfM := by
      intro s hs k
      show (s + k * Complex.I).re ≤ 0
      simpa using (show s.re ≤ 0 from hs)
    refine p1nc_lf_inj_of_lip (r := fun s => rm p (s - h)) (U := em257_halfM) (fun s k => ?_) hU
      (fun s hs t ht => ?_) _ hz hw hk
    · rw [show s + k * Complex.I - h = (s - h) + k * Complex.I by ring]
      exact hperM p _ k
    · have := hlipM p hp (s - h) (by show (s - h).re ≤ -h; simp; linarith [show s.re ≤ 0 from hs])
        (t - h) (by show (t - h).re ≤ -h; simp; linarith [show t.re ≤ 0 from ht])
      simpa using this
  · -- `Fp_eq`
    have hz1 : 0 < z.re := hz.1.1
    have hw := p1nc_lf_win_shift (Δ := Δ) hh0.le (x := z.re) hz.2
    have hw' : (g p).1 = 0 ∨ (z + h).re ≤ glLength (g p).1 / 2 + Δ := by
      simpa [hg, p1ncLfGA] using hw
    have hX := p1nc_lf_Xg_val (Δ := Δ) (id : ℂ × W → ℂ × W) (p := g p) (w := z + h) hw'
    have hZt : p1ncLfZt 0 (z + h) = p1ncLfEp (z + h) :=
      p1nc_lf_Zt_eq (by simp; linarith)
    show p1ncLfNp k1 k2 dp (g p) (z + h) = z + ((h : ℂ) + dp (g p)) + rp p (z + h)
    rw [hrp]
    simp only [p1ncLfRP, p1ncLfNp, hZt, id]
    rw [← hmdef] at hX
    rw [hX]
    simp only [id_eq]
    ring
  · -- `Fm_eq`
    have hz1 : z.re < 0 := hz.1.1
    have hw := p1nc_lf_win_shift (Δ := Δ) hh0.le (x := -z.re) (a := p.1)
      (hz.2.imp id fun h2 => by linarith)
    have hw' : (g p).1 = 0 ∨ (-(z - h)).re ≤ glLength (g p).1 / 2 + Δ := by
      have e : (-(z - (h : ℂ))).re = -z.re + h := by simp; ring
      rw [e]; simpa [hg, p1ncLfGA] using hw
    have hX := p1nc_lf_Xg_val (Δ := Δ) (id : ℂ × W → ℂ × W) (p := g p) (w := -(z - h)) hw'
    have hZt : p1ncLfZt 0 (-(z - h)) = p1ncLfEp (-(z - h)) :=
      p1nc_lf_Zt_eq (by simp; linarith)
    show p1ncLfNm k1 k2 dm (g p) (z - h) = z + (-(h : ℂ) + dm (g p)) + rm p (z - h)
    rw [p1nc_lf_Nm_eq, hrm]
    simp only [p1ncLfRM, hZt, id]
    rw [← hmdef] at hX
    rw [hX]
    simp only [hg, p1ncLfGA, id_eq]
    ring


end NF

/-! ## 5. Theorem 2.57 with its equations -/

section Thm

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **Theorem 2.57 for smooth coefficients, with the equations.**  If `p1tc1Hyp` holds for all
heights `h₁ ≥ 3M + 1` (with `ε` depending on `h₁`), then for all large `h₁` the map `Φ` of the data
is sc-smooth on `O ⊕ E`, `O ⊇ {0} × V` open, and solves its equations there. -/
theorem p1tc1_theorem_2_57_sol (hδ : 0 < δ 0) {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {V Kv : Set W}
    (hKv : IsCompact Kv) (hVK : V ⊆ Kv) (hM : 0 ≤ M)
    (hk1 : ContDiff ℝ ∞ k1) (hk2 : ContDiff ℝ ∞ k2)
    (hall : ∀ h₁, 3 * M + 1 ≤ h₁ → ∃ ε > 0, p1tc1Hyp ε V h₁ b k1 k2 dp dm M) :
    ∃ h₀, 1 ≤ h₀ ∧ ∀ h₁, h₀ ≤ h₁ → ∃ ε > 0, ∃ H : p1tc1Hyp ε V h₁ b k1 k2 dp dm M,
      ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ (p1tc1Data H).dom ∧
        (∀ v ∈ V, ((0 : ℂ), v) ∈ O) ∧
        IsScSmooth (famDom (scPair δ h0 hmono) O)
          (h257_Φ δ h0 hmono hβ hβ' (p1tc1Data H)) ∧
        ∀ q ∈ famDom (scPair δ h0 hmono) O,
          tr257_Solves δ h0 hmono hβ hβ' (h257_α h₁ q.1.1) (b q.1)
            (tr257_cylMap fun z => p1ncLfNp k1 k2 dp q.1 (z + h₁))
            (tr257_cylMap fun z => p1ncLfNm k1 k2 dm q.1 (z - h₁)) q.2
            (h257_Φ δ h0 hmono hβ hβ' (p1tc1Data H) q) := by
  obtain ⟨Cζ, hCζ0, hCζ⟩ := p1nc_lf_RP_bound ((isCompact_closedBall (0 : ℂ) 1).prod hKv) hk1 hk2
  have hη := wide257_η_pos
  set h₀ := max (3 * M + 1) (1 + (Cζ + 1) / lift257_η) with hh₀
  have hh₀1 : 1 ≤ h₀ := le_max_of_le_left (by linarith)
  refine ⟨h₀, hh₀1, fun h₁ hh => ?_⟩
  have hb : 3 * M + 1 ≤ h₁ := (le_max_left _ _).trans hh
  have hc : 1 + (Cζ + 1) / lift257_η ≤ h₁ := (le_max_right _ _).trans hh
  obtain ⟨ε, hε, H⟩ := hall h₁ hb
  have hG : germ257_NFGermDecay (p1tc1Data H) := by
    refine p1tc1_nfGermDecay H hKv hVK hCζ0 hCζ (by linarith) ?_
    have : (Cζ + 1) / lift257_η ≤ h₁ - 1 := by linarith
    rw [div_le_iff₀ hη] at this
    linarith
  exact ⟨ε, hε, H, p1nex_h_germ_decay_solves δ h0 hmono hβ hβ' hδ (hh₀1.trans hh) hG⟩

end Thm

end GWMemoir

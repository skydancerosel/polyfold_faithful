import GWMemoir.P1NN59
import GWMemoir.Germ257Decay

/-!
# Two ghost-bubble charts of one stratum: the normal form of the neck maps, and Theorem 2.57

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, (5.4)–(5.5),
and §2.6, Theorem 2.57, for the neck data `p1ncLfData` of the transition between the ghost-bubble
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (`GWMemoir.P1NN57`, `GWMemoir.P1NN58`).

For the shifted data (`h257_shift`) the neck maps are in the normal form (5.4) with

  `d₊ = h + d₊(A_h a, v)`, `r₊(p, s) = Lg(κ₂ ζ̃(s)) − Lg(κ₁ ξ̃(s))` at `(A_h a, v)`,
  `d₋ = −h + d₋(A_h a, v)`, `r₋(p, t) = Lg(κ₂ ξ̃(−t)) − Lg(κ₁ ζ̃(−t))` at `(A_h a, v)`

(`GWMemoir.P1NN59`).  The decay constant is `C_ζ + 1`, where `C_ζ` (the `ζ̃`-part) does not depend
on `h` or `Δ`; the `ξ̃`-part is made `≤ 1` by shrinking `|a|`.  So for `V` inside a compact set
and `h` large, `germ257_NFGermDecay` holds (`p1nc_lf_nfGermDecay`) and
`memoir_theorem_2_57_h_germ_decay` applies (`p1nc_lf_theorem_2_57`).

## Main results

* **`p1nc_lf_nfGermDecay`**: `germ257_NFGermDecay (p1ncLfData H)` for `V ⊆ K` compact and
  `C_ζ + 1 ≤ η (h − 1)`.
* **`p1nc_lf_data_nf`**: for given `z₀`, `Z` and compact `K` there are `r, M, δ, h₀` such that
  for every open `V ⊆ K` with `|Z − z₀| < δ` on `V` and every `h ≥ h₀` there is data
  `p1ncLfData H` with `b = a′(a, Z(v))`, `F^± = N^±` and `germ257_NFGermDecay`.
* **`p1nc_lf_theorem_2_57`**: Theorem 2.57 for these data; `p1nc_lf_theorem_2_57_witness`
  (`z₀ = i`, `V` the unit disc).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist IsCutoff famDom scPair)
open Neck.Trans257

/-! ## 1. Elementary bounds -/

lemma p1nc_lf_Cexp {h C x : ℝ} (h1 : 1 ≤ h) (hC : C ≤ lift257_η * (h - 1)) (hx : h ≤ x) :
    C * Real.exp (-x) ≤ 1 / 8 := by
  have hη := p1nn_eta_le
  have hη0 := wide257_η_pos
  have hC' : C ≤ (h - 1) / 8 := hC.trans (by nlinarith)
  have e1 := Real.add_one_le_exp h
  have e2 : Real.exp (-h) * Real.exp h = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp (-x) ≤ Real.exp (-h) := Real.exp_le_exp.2 (by linarith)
  have e4 := Real.exp_pos (-x)
  have e5 := Real.exp_pos (-h)
  have key : (h - 1) * Real.exp (-h) ≤ 1 := by nlinarith
  by_cases hC0 : C ≤ 0
  · nlinarith
  push_neg at hC0
  calc C * Real.exp (-x) ≤ (h - 1) / 8 * Real.exp (-h) :=
        mul_le_mul hC' e3 e4.le (by linarith)
    _ ≤ 1 / 8 := by nlinarith

/-- A map `z ↦ z + r(z)` with `r` `1/2`-Lipschitz and `1`-periodic is injective modulo `iℤ` on
a set that is invariant under `iℤ`. -/
lemma p1nc_lf_inj_of_lip {r : ℂ → ℂ} {U : Set ℂ} (hper : ∀ s (k : ℤ), r (s + k * Complex.I) = r s)
    (hU : ∀ s ∈ U, ∀ k : ℤ, s + k * Complex.I ∈ U)
    (hlip : ∀ s ∈ U, ∀ t ∈ U, ‖r s - r t‖ ≤ 1 / 2 * ‖s - t‖) (d : ℂ) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) (hk : ∃ k : ℤ, z + d + r z = w + d + r w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, ?_⟩
  set w' := w + k * Complex.I
  have hrw : r w' = r w := hper w k
  have e : z - w' = r w' - r z := by rw [hrw]; linear_combination hk
  have hl := hlip w' (hU w hw k) z hz
  rw [← e, norm_sub_rev w' z] at hl
  have : ‖z - w'‖ = 0 := by linarith [norm_nonneg (z - w')]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-! ## 2. The normal form -/

section NF

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- `(a, v) ↦ (A_h(a), v)`. -/
def p1ncLfGA (h : ℝ) (p : ℂ × W) : ℂ × W := (h257_A h p.1, p.2)

lemma p1nc_lf_contDiff_GA {h : ℝ} (hh : 0 ≤ h) : ContDiff ℝ ∞ (p1ncLfGA (W := W) h) :=
  ((h257_contDiff_A hh).comp contDiff_fst).prodMk contDiff_snd

lemma p1nc_lf_RP_GA (m : ℝ) (k1 k2 : ℂ × W → ℂ) (g : ℂ × W → ℂ × W) (p : ℂ × W) (s : ℂ) :
    p1ncLfRP m k1 k2 g (p, s) = p1ncLfRP m k1 k2 id (g p, s) := rfl

lemma p1nc_lf_RM_GA (m : ℝ) (k1 k2 : ℂ × W → ℂ) (g : ℂ × W → ℂ × W) (p : ℂ × W) (s : ℂ) :
    p1ncLfRM m k1 k2 g (p, s) = p1ncLfRM m k1 k2 id (g p, s) := rfl

lemma p1nc_lf_win_shift {h Δ : ℝ} (hh : 0 ≤ h) {a : ℂ} {x : ℝ}
    (hx : a = 0 ∨ x ≤ glLength a / 2 + Δ) :
    h257_A h a = 0 ∨ x + h ≤ glLength (h257_A h a) / 2 + Δ := by
  rcases hx with ha | hx
  · left; simp [ha]
  · by_cases ha : a = 0
    · left; simp [ha]
    · right; rw [h257_len_A hh ha]; linarith

/-- **The normal form of the shifted neck data, with decay constant `C_ζ + 1`.** -/
theorem p1nc_lf_nfGermDecay {ε h M : ℝ} {V Kv : Set W} {b k1 k2 dp dm : ℂ × W → ℂ}
    (H : p1ncLfHyp ε V h b k1 k2 dp dm M) (hKv : IsCompact Kv) (hVK : V ⊆ Kv) {Cζ : ℝ}
    (hCζ0 : 0 ≤ Cζ)
    (hCζ : ∀ m : ℝ, 1 ≤ m → ∃ Cξ, 0 ≤ Cξ ∧ ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ Kv, ∀ s : ℂ,
      0 ≤ s.re → ∀ i ≤ 1,
      ‖iteratedFDeriv ℝ i (p1ncLfRP m k1 k2 id) (q, s)‖ ≤
          (Cζ + Cξ * expNegInvGlue (em257_E q.1)) * Real.exp (-s.re) ∧
      ‖iteratedFDeriv ℝ i (p1ncLfRM m k1 k2 id) (q, s)‖ ≤
          (Cζ + Cξ * expNegInvGlue (em257_E q.1)) * Real.exp (-s.re))
    (h1 : 1 ≤ h) (hh : Cζ + 1 ≤ lift257_η * (h - 1)) :
    germ257_NFGermDecay (p1ncLfData H) := by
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
  let w : germ257_Win (p1ncLfData H).ε (p1ncLfData H).V :=
    ⟨ε', V, hε', min_le_left _ _, H.isOpen_V, subset_rfl⟩
  set D' := germ257_restrictH (p1ncLfData H) w with hD'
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

/-! ## 3. The data of the transition, and Theorem 2.57 -/

section Thm

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable {z₀ : ℂ}

/-- **The neck data of the transition in normal form**: for `z₀`, smooth `Z` and compact `K`
there are `r, M, δ, h₀` such that for every open `V ⊆ K` with `|Z − z₀| < δ` on `V` and every
`h ≥ h₀` there are hypotheses `H` with `germ257_NFGermDecay (p1ncLfData H)`. -/
theorem p1nc_lf_data_nf (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z)
    {Kv : Set W} (hKv : IsCompact Kv) :
    ∃ r > 0, ∃ M, 0 ≤ M ∧ ∃ δ > 0, ∃ h₀, 1 ≤ h₀ ∧ ∀ V : Set W, IsOpen V → V ⊆ Kv →
      (∀ v ∈ V, ‖Z v - z₀‖ < δ) → ∀ h, h₀ ≤ h → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε V h (p1ncLfB Z) (p1ncLfKc z₀ r p1ncLfK1 Z) (p1ncLfKc z₀ r p1ncLfK2 Z)
          (p1ncLfKc z₀ r p1ncLfSp Z) (p1ncLfKc z₀ r p1ncLfSm Z) M,
        germ257_NFGermDecay (p1ncLfData H) := by
  obtain ⟨r, hr, hball, M, hM, δ, hδ, -, hall⟩ := p1nc_lf_hyp hz0 hD hl hslit hZ
  have hsm : ∀ f : ℂ × ℂ → ℂ, (∀ x : ℂ × ℂ, dist x (0, z₀) < r → AnalyticAt ℂ f x) →
      ∀ x, dist x (0, z₀) < r → ContDiffAt ℝ ∞ f x :=
    fun f hf x hx => (hf x hx).contDiffAt.restrict_scalars ℝ
  have hk1 := p1nc_lf_contDiff_Kc hr (hsm _ fun x hx => (hball x hx).1) hZ
  have hk2 := p1nc_lf_contDiff_Kc hr (hsm _ fun x hx => (hball x hx).2.1) hZ
  obtain ⟨Cζ, hCζ0, hCζ⟩ := p1nc_lf_RP_bound ((isCompact_closedBall (0 : ℂ) 1).prod hKv) hk1 hk2
  have hη := wide257_η_pos
  set h₀ := max (3 * M + 1) (1 + (Cζ + 1) / lift257_η) with hh₀
  refine ⟨r, hr, M, hM, δ, hδ, h₀, le_max_of_le_left (by linarith), fun V hV hVK hZV h hh => ?_⟩
  have hb : 3 * M + 1 ≤ h := (le_max_left _ _).trans hh
  have hc : 1 + (Cζ + 1) / lift257_η ≤ h := (le_max_right _ _).trans hh
  obtain ⟨ε, hε, H⟩ := hall V hV hZV h hb
  refine ⟨ε, hε, H, p1nc_lf_nfGermDecay H hKv hVK hCζ0 hCζ (by linarith) ?_⟩
  have : (Cζ + 1) / lift257_η ≤ h - 1 := by linarith
  rw [div_le_iff₀ hη] at this
  linarith

/-- **Theorem 2.57 for the neck data of the transition** (`h ≥ h₀`): on an open neighbourhood
of `{0} × V` the transition map `Φ` of the data is sc-smooth. -/
theorem p1nc_lf_theorem_2_57 (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') (hδ : 0 < δ 0)
    (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z)
    {Kv : Set W} (hKv : IsCompact Kv) :
    ∃ r > 0, ∃ M, 0 ≤ M ∧ ∃ δ' > 0, ∃ h₀, 1 ≤ h₀ ∧ ∀ V : Set W, IsOpen V → V ⊆ Kv →
      (∀ v ∈ V, ‖Z v - z₀‖ < δ') → ∀ h, h₀ ≤ h → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε V h (p1ncLfB Z) (p1ncLfKc z₀ r p1ncLfK1 Z) (p1ncLfKc z₀ r p1ncLfK2 Z)
          (p1ncLfKc z₀ r p1ncLfSp Z) (p1ncLfKc z₀ r p1ncLfSm Z) M,
        ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ (p1ncLfData H).dom ∧
          (∀ v ∈ V, ((0 : ℂ), v) ∈ O) ∧
          IsScSmooth (famDom (scPair δ h0 hmono) O) (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H)) := by
  obtain ⟨r, hr, M, hM, δ', hδ', h₀, hh₀, hall⟩ := p1nc_lf_data_nf hz0 hD hl hslit hZ hKv
  refine ⟨r, hr, M, hM, δ', hδ', h₀, hh₀, fun V hV hVK hZV h hh => ?_⟩
  obtain ⟨ε, hε, H, hG⟩ := hall V hV hVK hZV h hh
  exact ⟨ε, hε, H, memoir_theorem_2_57_h_germ_decay δ h0 hmono hβ hβ' hδ (hh₀.trans hh) hG⟩

/-- **The hypotheses are satisfiable**: at `z₀ = i`, `Z = i` constant, `K = V` the closed and
open unit discs of `ℂ`. -/
theorem p1nc_lf_data_nf_witness :
    ∃ r > 0, ∃ M, 0 ≤ M ∧ ∃ h₀, 1 ≤ h₀ ∧ ∀ h, h₀ ≤ h → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε (ball (0 : ℂ) 1) h (p1ncLfB (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I r p1ncLfK1 (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I r p1ncLfK2 (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I r p1ncLfSp (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I r p1ncLfSm (fun _ : ℂ => Complex.I)) M,
        germ257_NFGermDecay (p1ncLfData H) := by
  obtain ⟨h0, hD, hl, hs⟩ := p1nc_lf_G_witness
  obtain ⟨r, hr, M, hM, δ, hδ, h₀, hh₀, hall⟩ :=
    p1nc_lf_data_nf (W := ℂ) h0 hD hl hs (Z := fun _ => Complex.I) contDiff_const
      (isCompact_closedBall (0 : ℂ) 1)
  exact ⟨r, hr, M, hM, h₀, hh₀, fun h hh => hall _ isOpen_ball ball_subset_closedBall
    (fun v _ => by simpa using hδ) h hh⟩

end Thm

end GWMemoir

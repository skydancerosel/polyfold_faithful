import GWMemoir.Germ257Mid

/-!
# Theorem 2.57 near `a = 0`, for normal-form families with any translation lengths

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58)
("for `ε` sufficiently small"), and Appendix 5.1: "we study sc-smoothness of these maps in a
neighborhood of the point `(0, v₀)`"; "given `Δ > 1`, there exists a map `φ̃` … defined in a
neighborhood of `(0, v₀)`" with (5.4)–(5.5).

**The hypothesis** (`germ257_NFGerm`).  For every `v₀ ∈ V` and every `Δ > 1` there is a window
`{|a| < ε'} × V'` around `(0, v₀)` on which the embeddings have the normal form (5.4)–(5.5) with
window `Δ`, smooth `d^±`, and remainders with the hypotheses `lift257_Ext` of Theorem 5.1.  This is
the memoir's normal form near `(0, v₀)`.  No condition on the translation lengths `d^±` and no
bound on the size of `r^±` is assumed.

**The argument.**  At `a = 0`, `φ⁺_{(0,v)} = id + d⁺(0, v) + r⁺(0, v)` on all of `ℝ⁺ × S¹`, and
`r⁺` decays, so `d^±(0, v₀)` do not depend on `Δ` (`germ257_d_unique`).  With
`c = Re d⁺(0, v₀) + Re d⁻(0, v₀)` take `τ = -c/2` and `Δ = |c|/2 + 2`.  On a smaller window:
* `|Re d⁺ + Re d⁻ - c| < 1/2` by continuity;
* the decay of `r^±` holds with one constant `C`, so `|Re r^±| ≤ max C 0` and `|Re r^±| ≤ 1/8`
  for `±Re z ≥ 8 max C 0`;
* the necks are long, `R(a) ≥ 2(K + M + |τ| + 1)`, for `|a|` small.

These are the hypotheses `germ257_MidHyp` of `memoir_theorem_2_57_germMid_lipNormalForm`.  `Φ` is
the same for the restricted data (`germ257_Φ_eq`), so it is sc-smooth on `(D_{ε'} × V') ⊕ E` near
each `(0, v₀)`, and on an open neighbourhood of `{0} × V` (`memoir_theorem_2_57_germ`).

## Main results

* `germ257_NFGerm`: the hypothesis, a named proposition about the data.
* `germ257_d_unique`: the constants `d^±(0, v)` of two normal forms agree.
* **`memoir_theorem_2_57_germ_local`**, **`memoir_theorem_2_57_germ`** (`h = 0`): `Φ` is sc-smooth
  on `(D_{ε'} × V') ⊕ E` for a window around each `(0, v₀)`, and on `O ⊕ E` for an open
  `O ⊇ {0} × V`.
* **`memoir_theorem_2_57_h_germ_local`**, **`memoir_theorem_2_57_h_germ`** (`h > 0`): the same,
  with the hypothesis for the shifted data `h257_shift D`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. Elementary bounds -/

section Bounds

lemma germ257_eq_of_decay {c : ℂ} {C : ℝ} (h : ∀ x : ℝ, 0 < x → ‖c‖ ≤ C * Real.exp (-x)) :
    c = 0 := by
  by_contra hc
  have hpos := norm_pos_iff.2 hc
  have hx : 0 < 2 * |C| / ‖c‖ + 1 := by positivity
  have h1 := h _ hx
  have h2 : C * Real.exp (-(2 * |C| / ‖c‖ + 1)) ≤ ‖c‖ / 2 := by
    refine wide257_exp_bound (by positivity) ?_
    have e : ‖c‖ / 2 * (2 * |C| / ‖c‖ + 1) = |C| + ‖c‖ / 2 := by
      field_simp
    rw [e]
    linarith [le_abs_self C, abs_nonneg C]
  linarith

lemma germ257_mul_exp_le (C : ℝ) {x : ℝ} (hx : 0 ≤ x) : C * Real.exp (-x) ≤ max C 0 := by
  have h1 := Real.exp_pos (-x)
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [le_max_left C 0, le_max_right C 0]

/-- **Long necks for small `a`.** -/
lemma germ257_len_ge (L : ℝ) : ∃ ε > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < ε → L ≤ glLength a := by
  refine ⟨(|L| + 3)⁻¹, by positivity, fun a ha h => ?_⟩
  have hn := norm_pos_iff.2 ha
  have h1 : |L| + 3 < ‖a‖⁻¹ := (lt_inv_comm₀ hn (by positivity)).1 h
  have h2 := Real.add_one_le_exp ‖a‖⁻¹
  have h3 := Real.exp_one_lt_d9
  have h4 := le_abs_self L
  rw [glLength, expProfile]
  linarith

end Bounds

/-! ## 2. Uniqueness of the constants at `a = 0` -/

section Unique

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The constants `d^±(0, v₀)` of two normal forms agree**: at `a = 0` the normal form holds on
all of `ℝ^± × S¹` and the remainders decay. -/
theorem germ257_d_unique {D₁ D₂ : tr257_Data W} {Δ₁ Δ₂ : ℝ} {dp₁ dm₁ dp₂ dm₂ : ℂ × W → ℂ}
    {rp₁ rm₁ rp₂ rm₂ : ℂ × W → ℂ → ℂ} (hN₁ : em257_NormalForm D₁ Δ₁ dp₁ dm₁ rp₁ rm₁)
    (hN₂ : em257_NormalForm D₂ Δ₂ dp₂ dm₂ rp₂ rm₂) (hFp : D₂.Fp = D₁.Fp) (hFm : D₂.Fm = D₁.Fm)
    {v₀ : W} (h₁ : ((0 : ℂ), v₀) ∈ D₁.dom) (h₂ : ((0 : ℂ), v₀) ∈ D₂.dom) :
    dp₁ (0, v₀) = dp₂ (0, v₀) ∧ dm₁ (0, v₀) = dm₂ (0, v₀) := by
  have hSP : ∀ z : ℂ, 0 ≤ 1 * z.re → z ∈ em257_halfP := fun z hz => show 0 ≤ z.re by linarith
  have hSM : ∀ z : ℂ, 0 ≤ -1 * z.re → z ∈ em257_halfM := fun z hz => show z.re ≤ 0 by linarith
  obtain ⟨U₁, hU₁, C₁, hC₁⟩ := wide257_unifDecay_local hN₁.rp_smooth hN₁.rp_decay hSP h₁
  obtain ⟨U₂, hU₂, C₂, hC₂⟩ := wide257_unifDecay_local hN₂.rp_smooth hN₂.rp_decay hSP h₂
  obtain ⟨U₃, hU₃, C₃, hC₃⟩ := wide257_unifDecay_local hN₁.rm_smooth hN₁.rm_decay hSM h₁
  obtain ⟨U₄, hU₄, C₄, hC₄⟩ := wide257_unifDecay_local hN₂.rm_smooth hN₂.rm_decay hSM h₂
  have m₁ : ((0 : ℂ), v₀) ∈ U₁ ∩ D₁.dom := ⟨mem_of_mem_nhds hU₁, h₁⟩
  have m₂ : ((0 : ℂ), v₀) ∈ U₂ ∩ D₂.dom := ⟨mem_of_mem_nhds hU₂, h₂⟩
  have m₃ : ((0 : ℂ), v₀) ∈ U₃ ∩ D₁.dom := ⟨mem_of_mem_nhds hU₃, h₁⟩
  have m₄ : ((0 : ℂ), v₀) ∈ U₄ ∩ D₂.dom := ⟨mem_of_mem_nhds hU₄, h₂⟩
  constructor
  · rw [← sub_eq_zero]
    refine germ257_eq_of_decay (C := C₁ + C₂) fun x hx => ?_
    have hz : (x : ℂ) ∈ em257_winP 0 Δ₁ := ⟨⟨by simpa using hx, Or.inl rfl⟩, Or.inl rfl⟩
    have hz' : (x : ℂ) ∈ em257_winP 0 Δ₂ := ⟨⟨by simpa using hx, Or.inl rfl⟩, Or.inl rfl⟩
    have e₁ := hN₁.Fp_eq _ h₁ _ hz
    have e₂ := hN₂.Fp_eq _ h₂ _ hz'
    rw [hFp, e₁] at e₂
    have e : dp₁ (0, v₀) - dp₂ (0, v₀) = rp₂ (0, v₀) x - rp₁ (0, v₀) x := by
      linear_combination e₂
    have hre : 0 ≤ 1 * (x : ℂ).re := by simp; linarith
    have b₁ := hC₁.val _ m₁ _ hre
    have b₂ := hC₂.val _ m₂ _ hre
    simp only [Complex.ofReal_re, one_mul] at b₁ b₂
    rw [e]
    calc _ ≤ ‖rp₂ (0, v₀) x‖ + ‖rp₁ (0, v₀) x‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  · rw [← sub_eq_zero]
    refine germ257_eq_of_decay (C := C₃ + C₄) fun x hx => ?_
    have hz : ((-x : ℝ) : ℂ) ∈ em257_winM 0 Δ₁ :=
      ⟨⟨by simp; linarith, Or.inl rfl⟩, Or.inl rfl⟩
    have hz' : ((-x : ℝ) : ℂ) ∈ em257_winM 0 Δ₂ :=
      ⟨⟨by simp; linarith, Or.inl rfl⟩, Or.inl rfl⟩
    have e₁ := hN₁.Fm_eq _ h₁ _ hz
    have e₂ := hN₂.Fm_eq _ h₂ _ hz'
    rw [hFm, e₁] at e₂
    have e : dm₁ (0, v₀) - dm₂ (0, v₀) =
        rm₂ (0, v₀) ((-x : ℝ) : ℂ) - rm₁ (0, v₀) ((-x : ℝ) : ℂ) := by
      linear_combination e₂
    have hre : 0 ≤ -1 * ((-x : ℝ) : ℂ).re := by simp; linarith
    have b₃ := hC₃.val _ m₃ _ hre
    have b₄ := hC₄.val _ m₄ _ hre
    simp only [Complex.ofReal_re, neg_mul, one_mul, neg_neg] at b₃ b₄
    rw [e]
    calc _ ≤ ‖rm₂ (0, v₀) ((-x : ℝ) : ℂ)‖ + ‖rm₁ (0, v₀) ((-x : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith

end Unique

/-! ## 3. The hypothesis and the theorem for `h = 0` -/

section Germ

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The normal form near each `(0, v₀)`, for every window size**: for `v₀ ∈ V` and `Δ > 1`
there are a window around `(0, v₀)` and a normal form (5.4)–(5.5) on it with window `Δ` and the
hypotheses `lift257_Ext`. -/
def germ257_NFGerm (D : tr257_Data W) : Prop :=
  ∀ v₀ ∈ D.V, ∀ Δ : ℝ, 1 < Δ → ∃ w : germ257_Win D.ε D.V, v₀ ∈ w.V' ∧
    ∃ dp dm : ℂ × W → ℂ, ∃ rp rm : ℂ × W → ℂ → ℂ,
      lift257_Ext (germ257_restrict D w) Δ dp dm rp rm

/-- A normal form with `lift257_Ext` on the whole domain for every `Δ > 1` gives the hypothesis. -/
lemma germ257_nfGerm_of_global (D : tr257_Data W)
    (h : ∀ Δ : ℝ, 1 < Δ → ∃ dp dm : ℂ × W → ℂ, ∃ rp rm : ℂ × W → ℂ → ℂ,
      lift257_Ext D Δ dp dm rp rm) : germ257_NFGerm D := by
  intro v₀ hv₀ Δ hΔ
  obtain ⟨dp, dm, rp, rm, hE⟩ := h Δ hΔ
  refine ⟨⟨D.ε, D.V, D.ε_pos, le_rfl, D.isOpen_V, subset_rfl⟩, hv₀, dp, dm, rp, rm,
    germ257_ext_mono (germ257_sub_restrict D _) hE⟩

/-- Two windows give a smaller one. -/
def germ257_Win.cut {ε : ℝ} {V : Set W} (w : germ257_Win ε V) (ε₂ : ℝ) (hε₂ : 0 < ε₂)
    (V₂ : Set W) (hV₂ : IsOpen V₂) : germ257_Win ε V where
  ε' := min w.ε' ε₂
  V' := w.V' ∩ V₂
  pos := lt_min w.pos hε₂
  le := (min_le_left _ _).trans w.le
  isOpen := w.isOpen.inter hV₂
  sub := inter_subset_left.trans w.sub

lemma germ257_Win.cut_dom {ε : ℝ} {V : Set W} (w : germ257_Win ε V) (ε₂ : ℝ) (hε₂ : 0 < ε₂)
    (V₂ : Set W) (hV₂ : IsOpen V₂) :
    (w.cut ε₂ hε₂ V₂ hV₂).dom ⊆ w.dom ∩ tr257_dom ε₂ V₂ := fun _ hp =>
  ⟨⟨hp.1.trans_le (min_le_left _ _), hp.2.1⟩, ⟨hp.1.trans_le (min_le_right _ _), hp.2.2⟩⟩

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **Theorem 2.57 near `(0, v₀)`** (HWZ, *Applications of Polyfold Theory I*, Theorem 2.57,
`h = 0`, "for `ε` sufficiently small"): under `germ257_NFGerm`, for every `v₀ ∈ V` there is a
window `{|a| < ε'} × V'` around `(0, v₀)` such that Theorem 2.57 holds for the restricted data. -/
theorem memoir_theorem_2_57_germ_local (hδ : 0 < δ 0) {D : tr257_Data W}
    (hG : germ257_NFGerm D) {v₀ : W} (hv₀ : v₀ ∈ D.V) :
    ∃ w : germ257_Win D.ε D.V, v₀ ∈ w.V' ∧
      MemoirTheorem257 δ h0 hmono hβ hβ' (germ257_restrict D w) := by
  obtain ⟨w₀, hv₀w₀, dp₀, dm₀, rp₀, rm₀, E₀⟩ := hG v₀ hv₀ 2 (by norm_num)
  set c := (dp₀ (0, v₀)).re + (dm₀ (0, v₀)).re with hc_def
  have hc0 := abs_nonneg c
  obtain ⟨w₁, hv₁, dp, dm, rp, rm, E₁⟩ := hG v₀ hv₀ (|c| / 2 + 2) (by linarith)
  have hp₀ : ((0 : ℂ), v₀) ∈ (germ257_restrict D w₀).dom :=
    ⟨by rw [norm_zero]; exact w₀.pos, hv₀w₀⟩
  have hp₁ : ((0 : ℂ), v₀) ∈ (germ257_restrict D w₁).dom :=
    ⟨by rw [norm_zero]; exact w₁.pos, hv₁⟩
  obtain ⟨hdp, hdm⟩ := germ257_d_unique E₀.nf E₁.nf rfl rfl hp₀ hp₁
  have hc : (dp (0, v₀)).re + (dm (0, v₀)).re = c := by rw [← hdp, ← hdm]
  set τ := -c / 2 with hτ_def
  have hτ : |τ| + 1 ≤ |c| / 2 + 2 := by
    rw [hτ_def, abs_div, abs_neg, abs_two]; linarith
  -- continuity of the translation lengths
  set g : ℂ × W → ℝ := fun p => (dp p).re + (dm p).re with hg_def
  have hg : Continuous g :=
    (Complex.continuous_re.comp E₁.dp_smooth.continuous).add
      (Complex.continuous_re.comp E₁.dm_smooth.continuous)
  have hN₁ : {p : ℂ × W | |g p - c| < 1 / 2} ∈ 𝓝 ((0 : ℂ), v₀) :=
    (isOpen_lt (continuous_abs.comp (hg.sub continuous_const)) continuous_const).mem_nhds
      (show |g ((0 : ℂ), v₀) - c| < 1 / 2 by
        rw [show g ((0 : ℂ), v₀) = c from hc, sub_self, abs_zero]; norm_num)
  -- one decay constant
  have hSP : ∀ z : ℂ, 0 ≤ 1 * z.re → z ∈ em257_halfP := fun z hz => show 0 ≤ z.re by linarith
  have hSM : ∀ z : ℂ, 0 ≤ -1 * z.re → z ∈ em257_halfM := fun z hz => show z.re ≤ 0 by linarith
  obtain ⟨Up, hUp, Cp, hCp⟩ := wide257_unifDecay_local E₁.nf.rp_smooth E₁.nf.rp_decay hSP hp₁
  obtain ⟨Um, hUm, Cm, hCm⟩ := wide257_unifDecay_local E₁.nf.rm_smooth E₁.nf.rm_decay hSM hp₁
  set M := max (max Cp Cm) 0 with hM_def
  have hM0 : 0 ≤ M := le_max_right _ _
  have hCpM : max Cp 0 ≤ M := max_le_max (le_max_left _ _) le_rfl
  have hCmM : max Cm 0 ≤ M := max_le_max (le_max_right _ _) le_rfl
  have hCp' : Cp ≤ M := (le_max_left _ _).trans hCpM
  have hCm' : Cm ≤ M := (le_max_left _ _).trans hCmM
  set K := 8 * M with hK_def
  -- long necks
  obtain ⟨ε₃, hε₃, hlen⟩ := germ257_len_ge (2 * (K + M + |τ| + 1))
  -- the window
  obtain ⟨ε₂, hε₂, V₂, hV₂, hv₂, hsub⟩ :=
    germ257_win_of_nhds (inter_mem (inter_mem hN₁ hUp) hUm)
  set w := (w₁.cut ε₂ hε₂ V₂ hV₂).cut ε₃ hε₃ univ isOpen_univ with hw_def
  have hwdom : w.dom ⊆ w₁.dom ∩ tr257_dom ε₂ V₂ ∩ tr257_dom ε₃ univ := fun p hp => by
    have h1 := (w₁.cut ε₂ hε₂ V₂ hV₂).cut_dom ε₃ hε₃ univ isOpen_univ hp
    have h2 := w₁.cut_dom ε₂ hε₂ V₂ hV₂ h1.1
    exact ⟨⟨h2.1, h2.2⟩, h1.2⟩
  have hS : germ257_Sub (germ257_restrict D w₁) (germ257_restrict D w) :=
    ⟨rfl, rfl, rfl, fun p hp => (hwdom hp).1.1⟩
  have E := germ257_ext_mono hS E₁
  have hmem : ∀ p ∈ (germ257_restrict D w).dom,
      (p ∈ Up ∩ (germ257_restrict D w₁).dom ∧ p ∈ Um ∩ (germ257_restrict D w₁).dom) ∧
        |g p - c| < 1 / 2 ∧ ‖p.1‖ < ε₃ := fun p hp => by
    have h := hwdom hp
    have hN := hsub h.1.2
    exact ⟨⟨⟨hN.1.2, h.1.1⟩, ⟨hN.2, h.1.1⟩⟩, hN.1.1, h.2.1⟩
  have hMid : germ257_MidHyp (germ257_restrict D w) τ dp dm rp rm M K := {
    M_nonneg := hM0,
    rp_bd := fun p hp z hz => by
      have hz' : 0 ≤ 1 * z.re := by have : 0 ≤ z.re := hz; linarith
      exact ((Complex.abs_re_le_norm _).trans ((hCp.val p (hmem p hp).1.1 z hz').trans
        (germ257_mul_exp_le Cp hz'))).trans hCpM,
    rm_bd := fun p hp z hz => by
      have hz' : 0 ≤ -1 * z.re := by have : z.re ≤ 0 := hz; linarith
      exact ((Complex.abs_re_le_norm _).trans ((hCm.val p (hmem p hp).1.2 z hz').trans
        (germ257_mul_exp_le Cm hz'))).trans hCmM,
    rp_far := fun p hp z hz => by
      have hz' : 0 ≤ 1 * z.re := by linarith
      exact (Complex.abs_re_le_norm _).trans ((hCp.val p (hmem p hp).1.1 z hz').trans
        (wide257_exp_bound (by norm_num) (by linarith))),
    rm_far := fun p hp z hz => by
      have hz' : 0 ≤ -1 * z.re := by linarith
      exact (Complex.abs_re_le_norm _).trans ((hCm.val p (hmem p hp).1.2 z hz').trans
        (wide257_exp_bound (by norm_num) (by linarith))),
    d_re := fun p hp => by
      have h := (hmem p hp).2.1
      have e : (dp p).re + (dm p).re + 2 * τ = g p - c := by rw [hτ_def, hg_def]; ring
      rw [e]; exact h.le,
    len := fun p hp ha => hlen p.1 ha (hmem p hp).2.2 }
  exact ⟨w, ⟨⟨hv₁, hv₂⟩, mem_univ _⟩,
    memoir_theorem_2_57_germMid_lipNormalForm δ h0 hmono hβ hβ' hδ E hτ hMid⟩

/-- **Gluing windows**: if a map is sc-smooth on `(window) ⊕ E` for windows around every
`(0, v₀)`, it is sc-smooth on `O ⊕ E` for an open `O ⊇ {0} × V` inside `{|a| < ε} × V`. -/
theorem germ257_union {X Y : ScBanach} {ε : ℝ} {V : Set W}
    {f : ((ScBanach.const (ℂ × W)).prod X) 0 → Y 0} (P : germ257_Win ε V → Prop)
    (hP : ∀ w, P w → IsScSmooth (famDom X w.dom) f) (hcov : ∀ v ∈ V, ∃ w, v ∈ w.V' ∧ P w) :
    ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ tr257_dom ε V ∧ (∀ v ∈ V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom X O) f := by
  have hwo : ∀ w : germ257_Win ε V, IsOpen w.dom := fun w =>
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (w.isOpen.preimage continuous_snd)
  refine ⟨⋃ (w : germ257_Win ε V) (_ : P w), w.dom,
    isOpen_iUnion fun w => isOpen_iUnion fun _ => hwo w,
    iUnion_subset fun w => iUnion_subset fun _ => w.dom_sub, fun v hv => ?_, ?_⟩
  · obtain ⟨w, hvw, hw⟩ := hcov v hv
    exact mem_iUnion.2 ⟨w, mem_iUnion.2 ⟨hw, ⟨by rw [norm_zero]; exact w.pos, hvw⟩⟩⟩
  · have hO : IsOpen (⋃ (w : germ257_Win ε V) (_ : P w), w.dom) :=
      isOpen_iUnion fun w => isOpen_iUnion fun _ => hwo w
    refine IsScSmooth.of_locally (isScDomain_famDom hO) fun q hq => ?_
    obtain ⟨w, hw⟩ := mem_iUnion.1 hq
    obtain ⟨hPw, hqw⟩ := mem_iUnion.1 hw
    refine ⟨famDom X w.dom, (hwo w).preimage continuous_fst, hqw, ?_⟩
    have e : famDom X (⋃ (w : germ257_Win ε V) (_ : P w), w.dom) ∩ famDom X w.dom =
        famDom X w.dom :=
      inter_eq_right.2 fun q hq => mem_iUnion.2 ⟨w, mem_iUnion.2 ⟨hPw, hq⟩⟩
    rw [e]
    exact hP w hPw

/-- **Theorem 2.57 on a neighbourhood of `{0} × V`** (`h = 0`): under `germ257_NFGerm`, the map
`Φ` is sc-smooth on `O ⊕ E` for an open set `O` with `{0} × V ⊆ O ⊆ D_ε × V`. -/
theorem memoir_theorem_2_57_germ (hδ : 0 < δ 0) {D : tr257_Data W} (hG : germ257_NFGerm D) :
    ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ D.dom ∧ (∀ v ∈ D.V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' D) :=
  germ257_union (fun w => MemoirTheorem257 δ h0 hmono hβ hβ' (germ257_restrict D w))
    (fun w hw => by
      have := hw
      unfold MemoirTheorem257 at this
      rwa [germ257_Φ_eq δ h0 hmono hβ hβ' (germ257_sub_restrict D w)] at this)
    fun v hv => memoir_theorem_2_57_germ_local δ h0 hmono hβ hβ' hδ hG hv

end Germ

/-! ## 4. The case `h > 0` -/

section H

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {h : ℝ}

/-- Small discs for `a` give small discs for `a' = α_h(a)`. -/
lemma germ257_εs_small (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) (hερ : ε ≤ h257_ρ h) {η : ℝ}
    (hη : 0 < η) : ∃ ε' > 0, ε' ≤ ε ∧ h257_εs h ε' ≤ η := by
  set X := Real.log (Real.exp η⁻¹ + 2 * h) with hX_def
  have h1 : 1 < Real.exp η⁻¹ := Real.one_lt_exp_iff.2 (inv_pos.2 hη)
  have hX : 0 < X := Real.log_pos (by linarith)
  have hXe : Real.exp X = Real.exp η⁻¹ + 2 * h := Real.exp_log (by linarith)
  set ε' := min ε X⁻¹ with hε'_def
  have hε' : 0 < ε' := lt_min hε (inv_pos.2 hX)
  have hε'ρ : ε' ≤ h257_ρ h := (min_le_left _ _).trans hερ
  refine ⟨ε', hε', min_le_left _ _, ?_⟩
  have e := h257_exp_εs hh.le hε' hε'ρ
  have hs := h257_εs_pos hh.le hε' hε'ρ
  have h2 : X ≤ ε'⁻¹ := (le_inv_comm₀ hε' hX).1 (min_le_right _ _)
  have h3 : Real.exp X ≤ Real.exp ε'⁻¹ := Real.exp_le_exp.2 h2
  have h4 : Real.exp η⁻¹ ≤ Real.exp (h257_εs h ε')⁻¹ := by linarith
  exact (inv_le_inv₀ hη hs).1 (Real.exp_le_exp.1 h4)

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

lemma germ257_hΦ_eq (D : h257_Data W h) (w : germ257_Win D.ε D.V) :
    h257_Φ δ h0 hmono hβ hβ' (germ257_restrictH D w) = h257_Φ δ h0 hmono hβ hβ' D := rfl

/-- **Theorem 2.57 for `h > 0` near `(0, v₀)`**: under `germ257_NFGerm` for the shifted data
`h257_shift D`, for every `v₀ ∈ V` there is a window around `(0, v₀)` such that Theorem 2.57
(`h > 0`) holds for the restricted data. -/
theorem memoir_theorem_2_57_h_germ_local (hδ : 0 < δ 0) {D : h257_Data W h}
    (hG : germ257_NFGerm (h257_shift D)) {v₀ : W} (hv₀ : v₀ ∈ D.V) :
    ∃ w : germ257_Win D.ε D.V, v₀ ∈ w.V' ∧
      MemoirTheorem257H δ h0 hmono hβ hβ' (germ257_restrictH D w) := by
  obtain ⟨w'', hv'', hT⟩ := memoir_theorem_2_57_germ_local δ h0 hmono hβ hβ' hδ hG hv₀
  obtain ⟨ε', hε', hle, hεs⟩ := germ257_εs_small D.h_pos D.ε_pos D.ε_le w''.pos
  let w : germ257_Win D.ε D.V := ⟨ε', w''.V', hε', hle, w''.isOpen, w''.sub⟩
  have hS : germ257_Sub (germ257_restrict (h257_shift D) w'')
      (h257_shift (germ257_restrictH D w)) :=
    ⟨rfl, rfl, rfl, fun p hp => ⟨lt_of_lt_of_le hp.1 hεs, hp.2⟩⟩
  exact ⟨w, hv'', memoir_theorem_2_57_h_of_shift δ h0 hmono hβ hβ' _
    (germ257_theorem_mono δ h0 hmono hβ hβ' hS hT)⟩

/-- **Theorem 2.57 for `h > 0` on a neighbourhood of `{0} × V`**. -/
theorem memoir_theorem_2_57_h_germ (hδ : 0 < δ 0) {D : h257_Data W h}
    (hG : germ257_NFGerm (h257_shift D)) :
    ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ D.dom ∧ (∀ v ∈ D.V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (h257_Φ δ h0 hmono hβ hβ' D) :=
  germ257_union (fun w => MemoirTheorem257H δ h0 hmono hβ hβ' (germ257_restrictH D w))
    (fun _ hw => hw)
    fun _ hv => memoir_theorem_2_57_h_germ_local δ h0 hmono hβ hβ' hδ hG hv

end H

end GWMemoir.Neck.Trans257

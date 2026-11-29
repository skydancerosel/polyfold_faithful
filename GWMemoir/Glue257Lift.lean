import GWMemoir.Germ257Wit

/-!
# Theorem 2.57 near `a = 0` from extensions of the embeddings to the whole cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
`h = 0`, and Appendix 5.1, the normal form (5.4)–(5.5) and Theorem 5.1.

Theorem 5.1 is a statement about maps `u ↦ u ∘ φ̃` for diffeomorphisms `φ̃` of the whole cylinder
`ℝ × S¹`.  The embeddings `φ^±_{(a,v)}` of Theorem 2.57 are defined on the half-cylinders (for
`a = 0`) or on strips (for `a ≠ 0`).  `GWMemoir.Neck.Trans257.germ257_NFGerm` produces the needed
maps of the whole cylinder from the normal form, under the bound `lift257_Ext` on the
remainders in all of `ℝ × S¹`.

Here the bound is replaced by what Theorem 5.1 uses of it: maps `Ψ^±` of the whole cylinder
with the hypotheses of Theorem 5.1 (`c51_PosHyp`, `pull257_NegHyp`: smooth in all variables,
periodic, injective, derivatives bounded, Jacobian bounded away from `0`, bounded displacement,
`{±s > 0}` preserved) which agree with `φ^±` on the windows `em257_winP a Δ`, `em257_winM a Δ`
of the normal form (`glue257_Ext`).  No bound on the size of the remainders is assumed.

## Main results

* `glue257_Ext`: whole-cylinder maps agreeing with `φ^±` on the windows, with the hypotheses of
  Theorem 5.1; `glue257_ExtGerm`: such maps and a normal form near each `(0, v₀)`, for every
  window size `Δ > 1`.
* `glue257_ext_of_lift`, `glue257_extGerm_of_nfGerm`: the normal form with `lift257_Ext` gives
  the hypothesis, so `germ257_NFGerm D → glue257_ExtGerm D`.
* **`memoir_theorem_2_57_germ_local_ext`**, **`memoir_theorem_2_57_germ_ext`** (`h = 0`): under
  `glue257_ExtGerm`, `Φ` is sc-smooth on `(D_{ε'} × V') ⊕ E` for a window around each
  `(0, v₀)`, and on `O ⊕ E` for an open `O` with `{0} × V ⊆ O ⊆ D_ε × V`.
* `glue257_sinData_extGerm`, `glue257_sinData_theorem`: the hypothesis holds for the family
  `germ257_sinData`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Comp51

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma glue257_bdd_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B B' : Set P}
    (hB : B' ⊆ B) {G : P × (ℝ × ℝ) → E} (h : c51_Bdd B G) : c51_Bdd B' G :=
  fun n p₀ hp₀ => h n p₀ (hB hp₀)

/-- The hypotheses of Theorem 5.1 pass to open subsets of the parameter set. -/
lemma glue257_mapHyp_mono {B B' : Set P} (hB : B' ⊆ B) (hB' : IsOpen B')
    {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (h : c51_MapHyp B Ψ) : c51_MapHyp B' Ψ where
  isOpen := hB'
  smooth := h.smooth
  per := h.per
  inj p hp := h.inj p (hB hp)
  bdd := glue257_bdd_mono hB h.bdd
  det p₀ hp₀ := h.det p₀ (hB hp₀)
  disp p₀ hp₀ := h.disp p₀ (hB hp₀)

lemma glue257_posHyp_mono {B B' : Set P} (hB : B' ⊆ B) (hB' : IsOpen B')
    {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (h : c51_PosHyp B Ψ) : c51_PosHyp B' Ψ :=
  ⟨glue257_mapHyp_mono hB hB' h.toc51_MapHyp, fun p hp => h.pos p (hB hp)⟩

lemma glue257_negHyp_mono {B B' : Set P} (hB : B' ⊆ B) (hB' : IsOpen B')
    {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (h : pull257_NegHyp B Ψ) : pull257_NegHyp B' Ψ :=
  ⟨glue257_mapHyp_mono hB hB' h.toc51_MapHyp, fun p hp => h.neg p (hB hp)⟩

end GWMemoir.Comp51

namespace GWMemoir.Neck.Trans257

open GWMemoir.Comp51

/-! ## 1. The hypothesis -/

section Ext

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Maps of the whole cylinder extending `φ^±` on the windows of size `Δ`**, with the
hypotheses of Theorem 5.1: `Ψ⁺(p, ·)` agrees with `φ⁺_p` on `em257_winP a Δ` and `Ψ⁻(p, ·)` with
`φ⁻_p` on `em257_winM a Δ`, in real coordinates. -/
structure glue257_Ext (D : tr257_Data W) (Δ : ℝ) (Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ) :
    Prop where
  pos : c51_PosHyp D.dom Ψp
  neg : pull257_NegHyp D.dom Ψm
  eqP : ∀ p ∈ D.dom, ∀ x : ℝ × ℝ, lift257_toC x ∈ em257_winP p.1 Δ →
    Ψp (p, x) = ((D.Fp p (lift257_toC x)).re, (D.Fp p (lift257_toC x)).im)
  eqM : ∀ p ∈ D.dom, ∀ x : ℝ × ℝ, lift257_toC x ∈ em257_winM p.1 Δ →
    Ψm (p, x) = ((D.Fm p (lift257_toC x)).re, (D.Fm p (lift257_toC x)).im)

variable {D : tr257_Data W} {Δ τ : ℝ} {Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ}

/-- The hypothesis passes to restrictions. -/
theorem glue257_Ext.mono {D₁ D₂ : tr257_Data W} (hS : germ257_Sub D₁ D₂)
    (hE : glue257_Ext D₁ Δ Ψp Ψm) : glue257_Ext D₂ Δ Ψp Ψm where
  pos := glue257_posHyp_mono hS.dom D₂.isOpen_dom hE.pos
  neg := glue257_negHyp_mono hS.dom D₂.isOpen_dom hE.neg
  eqP p hp x hx := by rw [hS.Fp]; exact hE.eqP p (hS.dom hp) x hx
  eqM p hp x hx := by rw [hS.Fm]; exact hE.eqM p (hS.dom hp) x hx

/-- **Extensions on windows of size `Δ ≥ |τ| + 1` are wide lifts.** -/
theorem glue257_Ext.wide (hE : glue257_Ext D Δ Ψp Ψm) (hΔ : |τ| + 1 ≤ Δ) :
    wide257_Lifts D τ Ψp Ψm where
  pos := hE.pos
  neg := hE.neg
  eqP p hp x hx h := by
    have hz : lift257_toC x ∈ em257_winP p.1 Δ := by
      refine ⟨⟨by simpa using hx, ?_⟩, ?_⟩
      · rcases h with h | h
        · exact Or.inl h
        · right; simp only [lift257_toC_re]; exact h.1
      · rcases h with h | h
        · exact Or.inl h
        · right; simp only [lift257_toC_re]; linarith [h.2]
    rw [hE.eqP p hp x hz, lift257_toC_apply]
  eqM p hp x hx h := by
    have hz : lift257_toC x ∈ em257_winM p.1 Δ := by
      refine ⟨⟨by simpa using hx, ?_⟩, ?_⟩
      · rcases h with h | h
        · exact Or.inl h
        · right; simp only [lift257_toC_re]; exact h.1
      · rcases h with h | h
        · exact Or.inl h
        · right; simp only [lift257_toC_re]; linarith [h.2]
    rw [hE.eqM p hp x hz, lift257_toC_apply]

variable {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **The lifts of a normal form with `lift257_Ext` are extensions.** -/
theorem glue257_ext_of_lift (hE : lift257_Ext D Δ dp dm rp rm) :
    glue257_Ext D Δ (lift257_Ψ dp rp) (lift257_Ψ dm rm) where
  pos := (lift257_lifts hE).pos
  neg := (lift257_lifts hE).neg
  eqP p hp x hz := by
    have e := hE.nf.Fp_eq p hp _ hz
    rw [lift257_Ψ_eq, ← e]
    rfl
  eqM p hp x hz := by
    have e := hE.nf.Fm_eq p hp _ hz
    rw [lift257_Ψ_eq, ← e]
    rfl

/-- **The hypothesis near each `(0, v₀)`, for every window size**: for `v₀ ∈ V` and `Δ > 1` there
are a window around `(0, v₀)`, a normal form (5.4)–(5.5) on it with window `Δ`, and maps of the
whole cylinder with the hypotheses of Theorem 5.1 extending `φ^±` on the windows of size `Δ`. -/
def glue257_ExtGerm (D : tr257_Data W) : Prop :=
  ∀ v₀ ∈ D.V, ∀ Δ : ℝ, 1 < Δ → ∃ w : germ257_Win D.ε D.V, v₀ ∈ w.V' ∧
    ∃ dp dm : ℂ × W → ℂ, ∃ rp rm : ℂ × W → ℂ → ℂ, ∃ Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ,
      em257_NormalForm (germ257_restrict D w) Δ dp dm rp rm ∧
        glue257_Ext (germ257_restrict D w) Δ Ψp Ψm

/-- `germ257_NFGerm` gives the hypothesis. -/
theorem glue257_extGerm_of_nfGerm (hG : germ257_NFGerm D) : glue257_ExtGerm D := by
  intro v₀ hv₀ Δ hΔ
  obtain ⟨w, hw, dp, dm, rp, rm, hE⟩ := hG v₀ hv₀ Δ hΔ
  exact ⟨w, hw, dp, dm, rp, rm, _, _, hE.nf, glue257_ext_of_lift hE⟩

end Ext

/-! ## 2. The theorem for `h = 0` -/

section Germ

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **Theorem 2.57 near `(0, v₀)`** (HWZ, *Applications of Polyfold Theory I*, Theorem 2.57,
`h = 0`, "for `ε` sufficiently small"): under `glue257_ExtGerm`, for every `v₀ ∈ V` there is a
window `{|a| < ε'} × V'` around `(0, v₀)` such that Theorem 2.57 holds for the restricted data. -/
theorem memoir_theorem_2_57_germ_local_ext (hδ : 0 < δ 0) {D : tr257_Data W}
    (hG : glue257_ExtGerm D) {v₀ : W} (hv₀ : v₀ ∈ D.V) :
    ∃ w : germ257_Win D.ε D.V, v₀ ∈ w.V' ∧
      MemoirTheorem257 δ h0 hmono hβ hβ' (germ257_restrict D w) := by
  obtain ⟨w₀, hv₀w₀, dp₀, dm₀, rp₀, rm₀, -, -, N₀, -⟩ := hG v₀ hv₀ 2 (by norm_num)
  set c := (dp₀ (0, v₀)).re + (dm₀ (0, v₀)).re with hc_def
  have hc0 := abs_nonneg c
  obtain ⟨w₁, hv₁, dp, dm, rp, rm, Ψp, Ψm, N₁, X₁⟩ := hG v₀ hv₀ (|c| / 2 + 2) (by linarith)
  have hp₀ : ((0 : ℂ), v₀) ∈ (germ257_restrict D w₀).dom :=
    ⟨by rw [norm_zero]; exact w₀.pos, hv₀w₀⟩
  have hp₁ : ((0 : ℂ), v₀) ∈ (germ257_restrict D w₁).dom :=
    ⟨by rw [norm_zero]; exact w₁.pos, hv₁⟩
  obtain ⟨hdp, hdm⟩ := germ257_d_unique N₀ N₁ rfl rfl hp₀ hp₁
  have hc : (dp (0, v₀)).re + (dm (0, v₀)).re = c := by rw [← hdp, ← hdm]
  set τ := -c / 2 with hτ_def
  have hτ : |τ| + 1 ≤ |c| / 2 + 2 := by
    rw [hτ_def, abs_div, abs_neg, abs_two]; linarith
  -- continuity of the translation lengths at `(0, v₀)`
  set g : ℂ × W → ℝ := fun p => (dp p).re + (dm p).re with hg_def
  have hnhds := (germ257_restrict D w₁).isOpen_dom.mem_nhds hp₁
  have hg : ContinuousAt g ((0 : ℂ), v₀) :=
    (Complex.continuous_re.continuousAt.comp (N₁.dp_smooth.continuousOn.continuousAt hnhds)).add
      (Complex.continuous_re.continuousAt.comp (N₁.dm_smooth.continuousOn.continuousAt hnhds))
  have hN₁ : {p : ℂ × W | |g p - c| < 1 / 2} ∈ 𝓝 ((0 : ℂ), v₀) :=
    (continuous_abs.continuousAt.comp (hg.sub continuousAt_const)).eventually_lt
      continuousAt_const (show |g ((0 : ℂ), v₀) - c| < 1 / 2 by
        rw [show g ((0 : ℂ), v₀) = c from hc, sub_self, abs_zero]; norm_num)
  -- one decay constant
  have hSP : ∀ z : ℂ, 0 ≤ 1 * z.re → z ∈ em257_halfP := fun z hz => show 0 ≤ z.re by linarith
  have hSM : ∀ z : ℂ, 0 ≤ -1 * z.re → z ∈ em257_halfM := fun z hz => show z.re ≤ 0 by linarith
  obtain ⟨Up, hUp, Cp, hCp⟩ := wide257_unifDecay_local N₁.rp_smooth N₁.rp_decay hSP hp₁
  obtain ⟨Um, hUm, Cm, hCm⟩ := wide257_unifDecay_local N₁.rm_smooth N₁.rm_decay hSM hp₁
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
  have N := germ257_nf_mono hS N₁
  have X := X₁.mono hS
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
    memoir_theorem_2_57_of_wideLifts δ h0 hmono hβ' hβ hδ (X.wide hτ) (germ257_middle N hMid)⟩

/-- **Theorem 2.57 on a neighbourhood of `{0} × V`** (HWZ, *Applications of Polyfold Theory I*,
Theorem 2.57, `h = 0`): under `glue257_ExtGerm`, the map `Φ` is sc-smooth on `O ⊕ E` for an open
set `O` with `{0} × V ⊆ O ⊆ D_ε × V`. -/
theorem memoir_theorem_2_57_germ_ext (hδ : 0 < δ 0) {D : tr257_Data W} (hG : glue257_ExtGerm D) :
    ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ D.dom ∧ (∀ v ∈ D.V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' D) :=
  germ257_union (fun w => MemoirTheorem257 δ h0 hmono hβ hβ' (germ257_restrict D w))
    (fun w hw => by
      have := hw
      unfold MemoirTheorem257 at this
      rwa [germ257_Φ_eq δ h0 hmono hβ hβ' (germ257_sub_restrict D w)] at this)
    fun v hv => memoir_theorem_2_57_germ_local_ext δ h0 hmono hβ hβ' hδ hG hv

/-! ## 3. A family with the hypothesis -/

/-- **The hypothesis `glue257_ExtGerm`** for the family `germ257_sinData`. -/
theorem glue257_sinData_extGerm : glue257_ExtGerm germ257_sinData :=
  glue257_extGerm_of_nfGerm germ257_sinData_nfGerm

/-- Theorem 2.57 (`h = 0`) for `germ257_sinData` from `memoir_theorem_2_57_germ_ext`. -/
theorem glue257_sinData_theorem (hδ : 0 < δ 0) :
    ∃ O : Set (ℂ × ℝ), IsOpen O ∧ O ⊆ germ257_sinData.dom ∧
      (∀ v ∈ germ257_sinData.V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' germ257_sinData) :=
  memoir_theorem_2_57_germ_ext δ h0 hmono hβ hβ' hδ glue257_sinData_extGerm

end Germ

end GWMemoir.Neck.Trans257

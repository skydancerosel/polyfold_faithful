import GWMemoir.P1NN72

/-!
# The map `Φ` of Theorem 2.57 solves its equations near `{0} × V`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(p. 58: `Φ(a, v, ξ) = η` is defined by `⊕_a(η) = ⊕'_{b(a,v)}(ξ) ∘ φ_(a,v)`, `⊖_a(η) = 0` for
`a ≠ 0`, and `η^± = ξ^± ∘ φ^±` for `a = 0`), used for the transitions between the ghost-bubble
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (Lemmas 3.14–3.17).

`tr257_Φ` and `h257_Φ` are defined as the solution of the equations when there is one
(`tr257_sol`).  For the identities of the transition the equations themselves are needed.  For
normal-form families they hold on the windows of the proof of Theorem 2.57: there the one-sided
pull-backs exist (`wide257_pullP`, `wide257_pullM`), and `π_a(c, ζ⁺, ζ⁻)` solves the equations
(`em257_solves_pi`).

## Main results

* **`p1nex_solves_of_pull`**: with the one-sided pull-backs, `tr257_Φ D q` solves the equations
  at every `q` of `D_ε × V ⊕ E`.
* **`p1nex_germ_local_pull`**: under `germ257_NFGerm D`, every `v₀ ∈ V` has a window around
  `(0, v₀)` on which the restricted data have the one-sided pull-backs (the proof of
  `memoir_theorem_2_57_germ_local`).
* **`p1nex_germ_solves`** (`h = 0`) and **`p1nex_h_germ_solves`** (`h > 0`): there is an open
  `O ⊇ {0} × V` such that `Φ(q)` solves the equations for every `q ∈ O ⊕ E`; for `h > 0` the
  equations are those of the parameter `α_h(a)` and the maps `σ ↦ φ⁺(σ + h)`, `σ' ↦ φ⁻(σ' − h)`.
* **`p1nex_h_germ_decay_solves`**: the same under `germ257_NFGermDecay` (the hypothesis of
  `memoir_theorem_2_57_h_germ_decay`), together with the sc-smoothness on `O ⊕ E`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

section Sol

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-! ## 1. From the one-sided pull-backs -/

/-- **`Φ` solves the equations** when the one-sided pull-backs exist. -/
theorem p1nex_solves_of_pull {D : tr257_Data W} (hP : em257_PullP δ h0 hmono hβ' D)
    (hM : em257_PullM δ h0 hmono hβ' D) {q : ((ScBanach.const (ℂ × W)).prod Ep) 0}
    (hq : q ∈ famDom Ep D.dom) :
    tr257_Solves δ h0 hmono hβ hβ' q.1.1 (D.b q.1) (tr257_cylMap (D.Fp q.1))
      (tr257_cylMap (D.Fm q.1)) q.2 (tr257_Φ δ h0 hmono hβ hβ' D q) := by
  obtain ⟨Zp, -, hcP⟩ := hP
  obtain ⟨Zm, -, hcM⟩ := hM
  have hp : q.1 ∈ D.dom := hq
  exact tr257_sol_spec ⟨_, em257_solves_pi hβ hβ' (tr257_lt_half hp)
    (fun ha => ⟨D.b_ne q.1 hp ha, D.b_lt q.1 hp⟩) (hcP q hq) (hcM q hq)⟩

/-! ## 2. On the windows of the proof -/

/-- **The one-sided pull-backs on a window around `(0, v₀)`** (the argument of
`memoir_theorem_2_57_germ_local`). -/
theorem p1nex_germ_local_pull {D : tr257_Data W} (hG : germ257_NFGerm D) {v₀ : W}
    (hv₀ : v₀ ∈ D.V) :
    ∃ w : germ257_Win D.ε D.V, v₀ ∈ w.V' ∧
      em257_PullP δ h0 hmono hβ' (germ257_restrict D w) ∧
      em257_PullM δ h0 hmono hβ' (germ257_restrict D w) := by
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
  set g : ℂ × W → ℝ := fun p => (dp p).re + (dm p).re with hg_def
  have hg : Continuous g :=
    (Complex.continuous_re.comp E₁.dp_smooth.continuous).add
      (Complex.continuous_re.comp E₁.dm_smooth.continuous)
  have hN₁ : {p : ℂ × W | |g p - c| < 1 / 2} ∈ 𝓝 ((0 : ℂ), v₀) :=
    (isOpen_lt (continuous_abs.comp (hg.sub continuous_const)) continuous_const).mem_nhds
      (show |g ((0 : ℂ), v₀) - c| < 1 / 2 by
        rw [show g ((0 : ℂ), v₀) = c from hc, sub_self, abs_zero]; norm_num)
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
  obtain ⟨ε₃, hε₃, hlen⟩ := germ257_len_ge (2 * (K + M + |τ| + 1))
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
  have hL := wide257_lifts E hτ
  have hMd := germ257_middle E.nf hMid
  exact ⟨w, ⟨⟨hv₁, hv₂⟩, mem_univ _⟩, wide257_pullP δ h0 hmono hβ' hL hMd,
    wide257_pullM δ h0 hmono hβ' hL hMd⟩

/-! ## 3. On a neighbourhood of `{0} × V` -/

/-- **`Φ` solves the equations near `{0} × V`** (`h = 0`, `germ257_NFGerm`). -/
theorem p1nex_germ_solves {D : tr257_Data W} (hG : germ257_NFGerm D) :
    ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ D.dom ∧ (∀ v ∈ D.V, ((0 : ℂ), v) ∈ O) ∧
      ∀ q ∈ famDom Ep O,
        tr257_Solves δ h0 hmono hβ hβ' q.1.1 (D.b q.1) (tr257_cylMap (D.Fp q.1))
          (tr257_cylMap (D.Fm q.1)) q.2 (tr257_Φ δ h0 hmono hβ hβ' D q) := by
  have hwo : ∀ w : germ257_Win D.ε D.V, IsOpen w.dom := fun w =>
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (w.isOpen.preimage continuous_snd)
  set P : germ257_Win D.ε D.V → Prop := fun w =>
    em257_PullP δ h0 hmono hβ' (germ257_restrict D w) ∧
      em257_PullM δ h0 hmono hβ' (germ257_restrict D w) with hPdef
  refine ⟨⋃ (w : germ257_Win D.ε D.V) (_ : P w), w.dom,
    isOpen_iUnion fun w => isOpen_iUnion fun _ => hwo w,
    iUnion_subset fun w => iUnion_subset fun _ => w.dom_sub, fun v hv => ?_, fun q hq => ?_⟩
  · obtain ⟨w, hvw, hP, hM⟩ := p1nex_germ_local_pull δ h0 hmono hβ' hG hv
    exact mem_iUnion.2 ⟨w, mem_iUnion.2 ⟨⟨hP, hM⟩, ⟨by rw [norm_zero]; exact w.pos, hvw⟩⟩⟩
  · have hq' : q.1 ∈ ⋃ (w : germ257_Win D.ε D.V) (_ : P w), w.dom := hq
    obtain ⟨w, hw⟩ := mem_iUnion.1 hq'
    obtain ⟨⟨hP, hM⟩, hqw⟩ := mem_iUnion.1 hw
    have h := p1nex_solves_of_pull δ h0 hmono hβ hβ' hP hM (q := q) hqw
    rw [germ257_Φ_eq δ h0 hmono hβ hβ' (germ257_sub_restrict D w)] at h
    exact h

variable {h : ℝ}

/-- **`Φ` solves the equations near `{0} × V`** (`h > 0`, `germ257_NFGerm` for the shifted
data): the equations of the parameter `α_h(a)` and the maps `σ ↦ φ⁺(σ + h)`,
`σ' ↦ φ⁻(σ' − h)`. -/
theorem p1nex_h_germ_solves {D : h257_Data W h} (hG : germ257_NFGerm (h257_shift D)) :
    ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ D.dom ∧ (∀ v ∈ D.V, ((0 : ℂ), v) ∈ O) ∧
      ∀ q ∈ famDom Ep O,
        tr257_Solves δ h0 hmono hβ hβ' (h257_α h q.1.1) (D.b q.1)
          (tr257_cylMap fun z => D.Fp q.1 (z + h)) (tr257_cylMap fun z => D.Fm q.1 (z - h)) q.2
          (h257_Φ δ h0 hmono hβ hβ' D q) := by
  have hh := D.h_pos.le
  obtain ⟨O', hO'o, hO'd, hO'0, hsol⟩ := p1nex_germ_solves δ h0 hmono hβ hβ' hG
  set g : ℂ × W → ℂ × W := fun p => (h257_α h p.1, p.2) with hgdef
  have hgc : ContinuousOn g D.dom :=
    ((h257_contDiffOn_α hh).continuousOn.comp continuousOn_fst fun p hp =>
      (show ‖p.1‖ < h257_ρ h from lt_of_lt_of_le hp.1 D.ε_le)).prodMk continuousOn_snd
  refine ⟨D.dom ∩ g ⁻¹' O', hgc.isOpen_inter_preimage D.isOpen_dom hO'o, inter_subset_left,
    fun v hv => ?_, fun q hq => ?_⟩
  · refine ⟨⟨by rw [norm_zero]; exact D.ε_pos, hv⟩, ?_⟩
    show (h257_α h 0, v) ∈ O'
    rw [h257_α_zero]
    exact hO'0 v hv
  · have hq1 : q.1 ∈ D.dom := hq.1
    have hqO : (h257_α h q.1.1, q.1.2) ∈ O' := hq.2
    have hok : h257_Ok h q.1.1 := h257_ok_of_le hh (hq1.1.le.trans D.ε_le)
    have e : ((h257_A h (h257_α h q.1.1), q.1.2) : ℂ × W) = q.1 := by rw [h257_A_α hh hok]
    have h1 := hsol (h257_Γ δ h0 hmono h q) hqO
    simp only [h257_Γ, tr257_Φ, h257_shift, e] at h1
    simp only [h257_Φ]
    exact h1

/-- **Theorem 2.57 with the equations, under `germ257_NFGermDecay`** (`h ≥ 1`): on an open
`O ⊇ {0} × V` the map `Φ` is sc-smooth on `O ⊕ E` and `Φ(q)` solves the equations for every
`q ∈ O ⊕ E`. -/
theorem p1nex_h_germ_decay_solves (hδ : 0 < δ 0) {D : h257_Data W h} (h1 : 1 ≤ h)
    (hG : germ257_NFGermDecay D) :
    ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ D.dom ∧ (∀ v ∈ D.V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (h257_Φ δ h0 hmono hβ hβ' D) ∧
      ∀ q ∈ famDom Ep O,
        tr257_Solves δ h0 hmono hβ hβ' (h257_α h q.1.1) (D.b q.1)
          (tr257_cylMap fun z => D.Fp q.1 (z + h)) (tr257_cylMap fun z => D.Fm q.1 (z - h)) q.2
          (h257_Φ δ h0 hmono hβ hβ' D q) := by
  obtain ⟨O₁, hO₁, hO₁d, hO₁0, hsm⟩ := memoir_theorem_2_57_h_germ_decay δ h0 hmono hβ hβ' hδ h1 hG
  obtain ⟨O₂, hO₂, -, hO₂0, hsol⟩ :=
    p1nex_h_germ_solves δ h0 hmono hβ hβ' (germ257_nfGerm_of_decay h1 hG)
  refine ⟨O₁ ∩ O₂, hO₁.inter hO₂, inter_subset_left.trans hO₁d,
    fun v hv => ⟨hO₁0 v hv, hO₂0 v hv⟩, ?_, fun q hq => hsol q hq.2⟩
  exact hsm.of_subset (isScDomain_famDom (X := Ep) (hO₁.inter hO₂)) fun q hq => hq.1

end Sol

/-! ## 4. The inverse neck data -/

section Inv

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {z₀ : ℂ}

/-- **Theorem 2.57 for the inverse neck data, with the equations**: as
`GWMemoir.p1nex_theorem_2_57`, and `Φ(q)` solves the equations of the parameter `α_{h₁}(a)`
for every `q ∈ O ⊕ E`. -/
theorem p1nex_theorem_2_57_sol (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') (hδ : 0 < δ 0)
    {h : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    {Z : W → ℂ} (hZ : ContDiff ℝ ∞ Z) {Kv : Set W} (hKv : IsCompact Kv) :
    ∃ M, 0 ≤ M ∧ ∃ δ' > 0, ∃ h₀, 1 ≤ h₀ ∧ ∀ V : Set W, IsOpen V → V ⊆ Kv →
      (∀ v ∈ V, ‖Z v - z₀‖ < δ') → ∀ h₁, h₀ ≤ h₁ → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
          (p1ncLfKc z₀ ρ (p1nexSm h) Z) M,
        ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ (p1ncLfData H).dom ∧
          (∀ v ∈ V, ((0 : ℂ), v) ∈ O) ∧
          IsScSmooth (famDom (scPair δ h0 hmono) O)
            (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H)) ∧
          ∀ q ∈ famDom (scPair δ h0 hmono) O,
            tr257_Solves δ h0 hmono hβ hβ' (h257_α h₁ q.1.1) ((p1ncLfData H).b q.1)
              (tr257_cylMap fun z => (p1ncLfData H).Fp q.1 (z + h₁))
              (tr257_cylMap fun z => (p1ncLfData H).Fm q.1 (z - h₁)) q.2
              (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H) q) := by
  obtain ⟨M, hM, δ', hδ', h₀, hh₀, hall⟩ := p1nex_data_nf hρ hIB hZ hKv
  refine ⟨M, hM, δ', hδ', h₀, hh₀, fun V hV hVK hZV h₁ hh => ?_⟩
  obtain ⟨ε, hε, H, hG⟩ := hall V hV hVK hZV h₁ hh
  exact ⟨ε, hε, H, p1nex_h_germ_decay_solves δ h0 hmono hβ hβ' hδ (hh₀.trans hh) hG⟩

/-- **The hypotheses are satisfiable**: at `z₀ = i` (`p1nc_lf_G_witness`), `Z = i` constant on
`W = ℂ`, `K = V` the closed and open unit discs, the nodal weights and standard cut-offs. -/
theorem p1nex_theorem_2_57_sol_witness :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧ ∃ M, 0 ≤ M ∧ ∃ h₀, 1 ≤ h₀ ∧
      ∀ h₁, h₀ ≤ h₁ → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε (Metric.ball (0 : ℂ) 1) h₁ (p1nexB h (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSm h) (fun _ : ℂ => Complex.I)) M,
        ∃ O : Set (ℂ × ℂ), IsOpen O ∧ ((0 : ℂ), (0 : ℂ)) ∈ O ∧
          ∀ q ∈ famDom (scPair nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) O,
            tr257_Solves nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              isCutoff_stdCutoff isCutoff_stdCutoff (h257_α h₁ q.1.1) ((p1ncLfData H).b q.1)
              (tr257_cylMap fun z => (p1ncLfData H).Fp q.1 (z + h₁))
              (tr257_cylMap fun z => (p1ncLfData H).Fm q.1 (z - h₁)) q.2
              (h257_Φ nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 isCutoff_stdCutoff
                isCutoff_stdCutoff (p1ncLfData H) q) := by
  obtain ⟨h0', hD, hl, hs⟩ := p1nc_lf_G_witness
  obtain ⟨h, ρ, hρ, hIB⟩ := p1nex_inv_ball h0' hD hl hs
  obtain ⟨M, hM, δ', hδ', h₀, hh₀, hall⟩ :=
    p1nex_theorem_2_57_sol nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      isCutoff_stdCutoff isCutoff_stdCutoff nodeWeights_spec.1 hρ hIB
      (Z := fun _ : ℂ => Complex.I) contDiff_const (isCompact_closedBall (0 : ℂ) 1)
  refine ⟨h, ρ, hρ, hIB, M, hM, h₀, hh₀, fun h₁ hh => ?_⟩
  obtain ⟨ε, hε, H, O, hO, -, hV0, -, hsol⟩ := hall _ Metric.isOpen_ball
    Metric.ball_subset_closedBall (fun v _ => by simpa using hδ') h₁ hh
  exact ⟨ε, hε, H, O, hO, hV0 0 (by simp), hsol⟩

end Inv

end GWMemoir

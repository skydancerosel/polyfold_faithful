import GWMemoir.Glue257Half
import GWMemoir.Glue257Pipe
import GWMemoir.Germ257Wit

/-!
# Theorem 2.57 near `a = 0` from the normal form and an invertible derivative

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
`h = 0`, and Appendix 5.1 (p. 135): the normal form (5.4)–(5.5), Theorem 2.55 and Theorem 5.1.

At a = 0 the maps `φ̃^± = id + d^± + r^±` of the normal form are maps of the closed half-planes
`s ≥ 0` and `s' ≤ 0` into themselves.  Here the hypothesis is the normal form near each
`(0, v₀)` together with an invertible derivative of `φ̃^±_{(0, v₀)}` on the closed half-planes
(`glue257_DetGerm`).  No extension of `φ̃^±` to the whole cylinder and no bound on the size of
the remainders is assumed.

The maps `u ↦ u ∘ φ̃^±` on the half-cylinders are built in `GWMemoir.Glue257Half`
(`glue257_half`: Theorem 2.55 on a collar of the boundary circle, Theorem 5.1 far out), and are
fed into the gluing argument of `GWMemoir.Glue257Pipe` (`memoir_theorem_2_57_of_halfMaps`).
The functions `d^±` of the normal form are smooth near `(0, v₀)` only; they are replaced by
smooth functions on all of `ℂ × W` which agree with them near `(0, v₀)` (`glue257_extend`).

## Main results

* `glue257_DetGerm`: the normal form near each `(0, v₀)`, for every window size `Δ > 1`, with
  `det Dφ̃^±_{(0, v₀)} ≠ 0` on the closed half-planes.
* `glue257_halfMaps_of`: maps as produced by `glue257_half` give `glue257_HalfMaps`.
* **`memoir_theorem_2_57_germ_local_det`**, **`memoir_theorem_2_57_germ_det`** (`h = 0`): under
  `glue257_DetGerm`, `Φ` is sc-smooth on `(D_{ε'} × V') ⊕ E` for a window around each
  `(0, v₀)`, and on `O ⊕ E` for an open `O` with `{0} × V ⊆ O ⊆ D_ε × V`.
* `glue257_detGerm_of_nfGerm`: `germ257_NFGerm D → glue257_DetGerm D`;
  `glue257_sinData_detGerm`, `glue257_sinData_theorem_det`: the hypothesis holds for the family
  `germ257_sinData`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

open Glue249 GWMemoir.Comp51

/-! ## 1. Smooth extensions -/

/-- **A smooth extension near a point**: a function smooth on an open set agrees near each of its
points with a smooth function on the whole space. -/
lemma glue257_extend {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set E} (hO : IsOpen O)
    {x₀ : E} (hx₀ : x₀ ∈ O) {d : E → F} (hd : ContDiffOn ℝ ∞ d O) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧ ∃ d' : E → F, ContDiff ℝ ∞ d' ∧ EqOn d' d U := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO x₀ hx₀
  let f : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨Metric.ball x₀ (R / 4), Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    (Metric.ball_subset_ball (by linarith)).trans hball, fun x => f x • d x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · exact f.contDiff.contDiffAt.smul (hd.contDiffAt (hO.mem_nhds hx))
    · have hxs : x ∉ tsupport f := by
        rw [f.tsupport_eq]
        intro h
        exact hx (hball (Metric.closedBall_subset_ball (show R / 2 < R by linarith) h))
      have h0 := notMem_tsupport_iff_eventuallyEq.1 hxs
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      simp [hy]
  · intro y hy
    have : f y = 1 := f.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [this]

/-! ## 2. The windows -/

section Win

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma glue257_winP_of {a : ℂ} {Δ τ : ℝ} (hΔ : |τ| + 1 ≤ Δ) {x : ℝ × ℝ} (hx : 0 < x.1)
    (h : a = 0 ∨ (x.1 < glLength a ∧ x.1 < glLength a / 2 + |τ| + 1)) :
    lift257_toC x ∈ em257_winP a Δ := by
  refine ⟨⟨by simpa using hx, ?_⟩, ?_⟩
  · rcases h with h | h
    · exact Or.inl h
    · right; simp only [lift257_toC_re]; exact h.1
  · rcases h with h | h
    · exact Or.inl h
    · right; simp only [lift257_toC_re]; linarith [h.2]

lemma glue257_winM_of {a : ℂ} {Δ τ : ℝ} (hΔ : |τ| + 1 ≤ Δ) {x : ℝ × ℝ} (hx : x.1 < 0)
    (h : a = 0 ∨ (-glLength a < x.1 ∧ -(glLength a / 2 + |τ| + 1) < x.1)) :
    lift257_toC x ∈ em257_winM a Δ := by
  refine ⟨⟨by simpa using hx, ?_⟩, ?_⟩
  · rcases h with h | h
    · exact Or.inl h
    · right; simp only [lift257_toC_re]; exact h.1
  · rcases h with h | h
    · exact Or.inl h
    · right; simp only [lift257_toC_re]; linarith [h.2]

variable {D : tr257_Data W} {Δ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- On the `+` window, `u ∘ φ̃⁺` is `u ∘ φ⁺` in the coordinates of the cylinder. -/
lemma glue257_bar_P (N : em257_NormalForm D Δ dp dm rp rm) {d : ℂ × W → ℂ} {p : ℂ × W}
    (hp : p ∈ D.dom) (hd : d p = dp p) {x : ℝ × ℝ} (hz : lift257_toC x ∈ em257_winP p.1 Δ) :
    c51_bar (fun y => lift257_Ψ d rp (p, y)) x = tr257_cylMap (D.Fp p) x := by
  have e := N.Fp_eq p hp _ hz
  rw [lift257_toC_apply] at e
  simp only [c51_bar, c51_w, tr257_cylMap]
  rw [lift257_Ψ_eq, hd, lift257_toC_apply, ← e]
  rfl

/-- On the `-` window, `u ∘ φ̃⁻` is `u ∘ φ⁻` in the coordinates of the cylinder. -/
lemma glue257_bar_M (N : em257_NormalForm D Δ dp dm rp rm) {d : ℂ × W → ℂ} {p : ℂ × W}
    (hp : p ∈ D.dom) (hd : d p = dm p) {x : ℝ × ℝ} (hz : lift257_toC x ∈ em257_winM p.1 Δ) :
    c51_bar (fun y => lift257_Ψ d rm (p, y)) x = tr257_cylMap (D.Fm p) x := by
  have e := N.Fm_eq p hp _ hz
  rw [lift257_toC_apply] at e
  simp only [c51_bar, c51_w, tr257_cylMap]
  rw [lift257_Ψ_eq, hd, lift257_toC_apply, ← e]
  rfl

end Win

/-! ## 3. The half-plane maps -/

section Half

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **Maps as produced by `glue257_half` are half-plane maps** for a normal form on windows of
size `Δ ≥ |τ| + 1`, once the domain of the data lies in their domains and `d^±` agree there with
the functions used to build them. -/
theorem glue257_halfMaps_of {D : tr257_Data W} {Δ τ : ℝ} (hΔ : |τ| + 1 ≤ Δ)
    {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ} (N : em257_NormalForm D Δ dp dm rp rm)
    {dp' dm' : ℂ × W → ℂ} (edp : ∀ p ∈ D.dom, dp' p = dp p) (edm : ∀ p ∈ D.dom, dm' p = dm p)
    {UP UM : Set (ℂ × W)} (hUP : D.dom ⊆ UP) (hUM : D.dom ⊆ UM)
    {ΦP : ((ScBanach.const (ℂ × W)).prod (scHalfPos δ h0 hmono)) 0 → (scHalfPos δ h0 hmono) 0}
    {ΦM : ((ScBanach.const (ℂ × W)).prod (scHalfNeg δ h0 hmono)) 0 → (scHalfNeg δ h0 hmono) 0}
    (hΦP : IsScSmooth (famDom (scHalfPos δ h0 hmono) UP) ΦP)
    (hΦM : IsScSmooth (famDom (scHalfNeg δ h0 hmono) UM) ΦM)
    (hrepP : ∀ p ∈ UP, ∀ u : H (3 + 0) (δ_nonneg δ h0 hmono 0),
      ∃ w : H (3 + 0) (δ_nonneg δ h0 hmono 0),
        ΦP (p, qP δ h0 hmono 0 u) = qP δ h0 hmono 0 w ∧
        ∀ᵐ x ∂cyl, 0 < 1 * x.1 →
          (vl w) x = (vl u) (c51_bar (fun y => lift257_Ψ dp' rp (p, y)) x))
    (hrepM : ∀ p ∈ UM, ∀ u : H (3 + 0) (δ_nonneg δ h0 hmono 0),
      ∃ w : H (3 + 0) (δ_nonneg δ h0 hmono 0),
        ΦM (p, qN δ h0 hmono 0 u) = qN δ h0 hmono 0 w ∧
        ∀ᵐ x ∂cyl, 0 < -1 * x.1 →
          (vl w) x = (vl u) (c51_bar (fun y => lift257_Ψ dm' rm (p, y)) x))
    (htrP : ∀ p ∈ UP, ∀ f f' : ℝ × ℝ → ℝ, f =ᵐ[cyl] f' → ∀ᵐ x ∂cyl, 0 < 1 * x.1 →
      f (c51_bar (fun y => lift257_Ψ dp' rp (p, y)) x) =
        f' (c51_bar (fun y => lift257_Ψ dp' rp (p, y)) x))
    (htrM : ∀ p ∈ UM, ∀ f f' : ℝ × ℝ → ℝ, f =ᵐ[cyl] f' → ∀ᵐ x ∂cyl, 0 < -1 * x.1 →
      f (c51_bar (fun y => lift257_Ψ dm' rm (p, y)) x) =
        f' (c51_bar (fun y => lift257_Ψ dm' rm (p, y)) x)) :
    glue257_HalfMaps δ h0 hmono D τ ΦP ΦM where
  smoothP := hΦP.of_subset (isScDomain_famDom (X := scHalfPos δ h0 hmono) D.isOpen_dom)
    fun q hq => hUP hq
  smoothM := hΦM.of_subset (isScDomain_famDom (X := scHalfNeg δ h0 hmono) D.isOpen_dom)
    fun q hq => hUM hq
  repP p hp u := by
    obtain ⟨w, hw1, hw2⟩ := hrepP p (hUP hp) u
    refine ⟨w, hw1, ?_⟩
    filter_upwards [hw2] with x hx h1 h2
    rw [hx (by linarith), glue257_bar_P N hp (edp p hp) (glue257_winP_of hΔ h1 h2)]
  repM p hp u := by
    obtain ⟨w, hw1, hw2⟩ := hrepM p (hUM hp) u
    refine ⟨w, hw1, ?_⟩
    filter_upwards [hw2] with x hx h1 h2
    rw [hx (by linarith), glue257_bar_M N hp (edm p hp) (glue257_winM_of hΔ h1 h2)]
  trP p hp f f' hff := by
    filter_upwards [htrP p (hUP hp) f f' hff] with x hx h1 h2
    rw [← glue257_bar_P N hp (edp p hp) (glue257_winP_of hΔ h1 h2)]
    exact hx (by linarith)
  trM p hp f f' hff := by
    filter_upwards [htrM p (hUM hp) f f' hff] with x hx h1 h2
    rw [← glue257_bar_M N hp (edm p hp) (glue257_winM_of hΔ h1 h2)]
    exact hx (by linarith)

end Half

/-! ## 4. The hypothesis -/

section Hyp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The normal form near each `(0, v₀)` with an invertible derivative on the closed
half-planes**: for `v₀ ∈ V` and `Δ > 1` there are a window around `(0, v₀)` and a normal form
(5.4)–(5.5) on it with window `Δ` such that `φ̃⁺_{(0, v₀)} = id + d⁺ + r⁺` has invertible
derivative on `s ≥ 0` and `φ̃⁻_{(0, v₀)} = id + d⁻ + r⁻` on `s' ≤ 0` (in real coordinates,
`lift257_Ψ d r ((0, v₀), ·)`). -/
def glue257_DetGerm (D : tr257_Data W) : Prop :=
  ∀ v₀ ∈ D.V, ∀ Δ : ℝ, 1 < Δ → ∃ w : germ257_Win D.ε D.V, v₀ ∈ w.V' ∧
    ∃ dp dm : ℂ × W → ℂ, ∃ rp rm : ℂ × W → ℂ → ℂ,
      em257_NormalForm (germ257_restrict D w) Δ dp dm rp rm ∧
      (∀ x : ℝ × ℝ, 0 ≤ x.1 →
        (fderiv ℝ (fun y => lift257_Ψ dp rp (((0 : ℂ), v₀), y)) x).det ≠ 0) ∧
      (∀ x : ℝ × ℝ, x.1 ≤ 0 →
        (fderiv ℝ (fun y => lift257_Ψ dm rm (((0 : ℂ), v₀), y)) x).det ≠ 0)

/-- **`germ257_NFGerm` gives the hypothesis**: under the bound `lift257_Ext` the derivative of
`φ̃^±` is invertible everywhere (the Jacobian bound of Theorem 5.1). -/
theorem glue257_detGerm_of_nfGerm {D : tr257_Data W} (hG : germ257_NFGerm D) :
    glue257_DetGerm D := by
  intro v₀ hv₀ Δ hΔ
  obtain ⟨w, hw, dp, dm, rp, rm, hE⟩ := hG v₀ hv₀ Δ hΔ
  have hp₀ : ((0 : ℂ), v₀) ∈ (germ257_restrict D w).dom :=
    ⟨by rw [norm_zero]; exact w.pos, hw⟩
  refine ⟨w, hw, dp, dm, rp, rm, hE.nf, fun x _ => ?_, fun x _ => ?_⟩
  · obtain ⟨c, hc, hev⟩ := (lift257_lifts hE).pos.det _ hp₀
    have := hev.self_of_nhds x
    intro h
    rw [h, abs_zero] at this
    linarith
  · obtain ⟨c, hc, hev⟩ := (lift257_lifts hE).neg.det _ hp₀
    have := hev.self_of_nhds x
    intro h
    rw [h, abs_zero] at this
    linarith

end Hyp

/-! ## 5. The theorem for `h = 0` -/

section Germ

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **Theorem 2.57 near `(0, v₀)`** (HWZ, *Applications of Polyfold Theory I*, Theorem 2.57,
`h = 0`, "for `ε` sufficiently small"): under `glue257_DetGerm`, for every `v₀ ∈ V` there is a
window `{|a| < ε'} × V'` around `(0, v₀)` such that Theorem 2.57 holds for the restricted data. -/
theorem memoir_theorem_2_57_germ_local_det (hδ : 0 < δ 0) {D : tr257_Data W}
    (hG : glue257_DetGerm D) {v₀ : W} (hv₀ : v₀ ∈ D.V) :
    ∃ w : germ257_Win D.ε D.V, v₀ ∈ w.V' ∧
      MemoirTheorem257 δ h0 hmono hβ hβ' (germ257_restrict D w) := by
  obtain ⟨w₀, hv₀w₀, dp₀, dm₀, rp₀, rm₀, N₀, -, -⟩ := hG v₀ hv₀ 2 (by norm_num)
  set c := (dp₀ (0, v₀)).re + (dm₀ (0, v₀)).re with hc_def
  have hc0 := abs_nonneg c
  obtain ⟨w₁, hv₁, dp, dm, rp, rm, N₁, hdetP, hdetM⟩ := hG v₀ hv₀ (|c| / 2 + 2) (by linarith)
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
  -- smooth extensions of `d^±` near `(0, v₀)`
  obtain ⟨Bp, hBpo, hpBp, hBpsub, dp', hdp', eqp⟩ :=
    glue257_extend (germ257_restrict D w₁).isOpen_dom hp₁ N₁.dp_smooth
  obtain ⟨Bm, hBmo, hpBm, hBmsub, dm', hdm', eqm⟩ :=
    glue257_extend (germ257_restrict D w₁).isOpen_dom hp₁ N₁.dm_smooth
  have hΨp : (fun y => lift257_Ψ dp' rp (((0 : ℂ), v₀), y)) =
      fun y => lift257_Ψ dp rp (((0 : ℂ), v₀), y) := by
    funext y; rw [lift257_Ψ_eq, lift257_Ψ_eq, eqp hpBp]
  have hΨm : (fun y => lift257_Ψ dm' rm (((0 : ℂ), v₀), y)) =
      fun y => lift257_Ψ dm rm (((0 : ℂ), v₀), y) := by
    funext y; rw [lift257_Ψ_eq, lift257_Ψ_eq, eqm hpBm]
  have hsetP : {z : ℂ | 0 ≤ 1 * z.re} = em257_halfP := by
    ext z; change 0 ≤ 1 * z.re ↔ 0 ≤ z.re; constructor <;> intro h <;> linarith
  have hsetM : {z : ℂ | 0 ≤ -1 * z.re} = em257_halfM := by
    ext z; change 0 ≤ -1 * z.re ↔ z.re ≤ 0; constructor <;> intro h <;> linarith
  -- the maps `u ↦ u ∘ φ̃^±` on the half-cylinders
  obtain ⟨UP, hUPo, hpUP, hUPB, ΦP, hΦP, hrepP, htrP⟩ :=
    glue257_half δ h0 hmono (σ := 1) (I := Ioi 0) (Or.inl rfl) measurableSet_Ioi
      (fun s => by rw [mem_Ioi, one_mul]) hBpo hpBp hdp' N₁.rp_smooth N₁.rp_per
      (by rw [hsetP]; exact germ257_decay_mono hBpsub N₁.rp_decay)
      (fun p hp x hx => by
        have h : lift257_toC x + dp p + rp p (lift257_toC x) ∈ em257_halfP :=
          N₁.extP_maps p (hBpsub hp) (lift257_toC x)
            (show 0 ≤ (lift257_toC x).re by rw [lift257_toC_re]; linarith)
        have h' : 0 ≤ (lift257_toC x + dp p + rp p (lift257_toC x)).re := h
        rw [lift257_Ψ_eq, eqp hp]
        change 0 ≤ 1 * (lift257_toC x + dp p + rp p (lift257_toC x)).re
        linarith)
      (fun x hx => by rw [hΨp]; exact hdetP x (by linarith))
  obtain ⟨UM, hUMo, hpUM, hUMB, ΦM, hΦM, hrepM, htrM⟩ :=
    glue257_half δ h0 hmono (σ := -1) (I := Iio 0) (Or.inr rfl) measurableSet_Iio
      (fun s => by rw [mem_Iio]; constructor <;> intro h <;> linarith) hBmo hpBm hdm'
      N₁.rm_smooth N₁.rm_per
      (by rw [hsetM]; exact germ257_decay_mono hBmsub N₁.rm_decay)
      (fun p hp x hx => by
        have h : lift257_toC x + dm p + rm p (lift257_toC x) ∈ em257_halfM :=
          N₁.extM_maps p (hBmsub hp) (lift257_toC x)
            (show (lift257_toC x).re ≤ 0 by rw [lift257_toC_re]; linarith)
        have h' : (lift257_toC x + dm p + rm p (lift257_toC x)).re ≤ 0 := h
        rw [lift257_Ψ_eq, eqm hp]
        change 0 ≤ -1 * (lift257_toC x + dm p + rm p (lift257_toC x)).re
        linarith)
      (fun x hx => by rw [hΨm]; exact hdetM x (by linarith))
  -- the window
  obtain ⟨ε₂, hε₂, V₂, hV₂, hv₂, hsub⟩ :=
    germ257_win_of_nhds (inter_mem (inter_mem (inter_mem hN₁ hUp) hUm)
      (inter_mem (hUPo.mem_nhds hpUP) (hUMo.mem_nhds hpUM)))
  set w := (w₁.cut ε₂ hε₂ V₂ hV₂).cut ε₃ hε₃ univ isOpen_univ with hw_def
  have hwdom : w.dom ⊆ w₁.dom ∩ tr257_dom ε₂ V₂ ∩ tr257_dom ε₃ univ := fun p hp => by
    have h1 := (w₁.cut ε₂ hε₂ V₂ hV₂).cut_dom ε₃ hε₃ univ isOpen_univ hp
    have h2 := w₁.cut_dom ε₂ hε₂ V₂ hV₂ h1.1
    exact ⟨⟨h2.1, h2.2⟩, h1.2⟩
  have hS : germ257_Sub (germ257_restrict D w₁) (germ257_restrict D w) :=
    ⟨rfl, rfl, rfl, fun p hp => (hwdom hp).1.1⟩
  have N := germ257_nf_mono hS N₁
  have hmem : ∀ p ∈ (germ257_restrict D w).dom,
      (p ∈ Up ∩ (germ257_restrict D w₁).dom ∧ p ∈ Um ∩ (germ257_restrict D w₁).dom) ∧
        |g p - c| < 1 / 2 ∧ ‖p.1‖ < ε₃ := fun p hp => by
    have h := hwdom hp
    have hN := hsub h.1.2
    exact ⟨⟨⟨hN.1.1.2, h.1.1⟩, ⟨hN.1.2, h.1.1⟩⟩, hN.1.1.1, h.2.1⟩
  have hmemU : ∀ p ∈ (germ257_restrict D w).dom, p ∈ UP ∧ p ∈ UM := fun p hp =>
    (hsub (hwdom hp).1.2).2
  have hW := glue257_halfMaps_of δ h0 hmono (τ := τ) hτ N
    (fun p hp => eqp (hUPB (hmemU p hp).1)) (fun p hp => eqm (hUMB (hmemU p hp).2))
    (fun p hp => (hmemU p hp).1) (fun p hp => (hmemU p hp).2) hΦP hΦM hrepP hrepM htrP htrM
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
    memoir_theorem_2_57_of_halfMaps δ h0 hmono hβ' hβ hδ hW (germ257_middle N hMid)⟩

/-- **Theorem 2.57 on a neighbourhood of `{0} × V`** (HWZ, *Applications of Polyfold Theory I*,
Theorem 2.57, `h = 0`): under `glue257_DetGerm`, the map `Φ` is sc-smooth on `O ⊕ E` for an open
set `O` with `{0} × V ⊆ O ⊆ D_ε × V`. -/
theorem memoir_theorem_2_57_germ_det (hδ : 0 < δ 0) {D : tr257_Data W} (hG : glue257_DetGerm D) :
    ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ D.dom ∧ (∀ v ∈ D.V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' D) :=
  germ257_union (fun w => MemoirTheorem257 δ h0 hmono hβ hβ' (germ257_restrict D w))
    (fun w hw => by
      have := hw
      unfold MemoirTheorem257 at this
      rwa [germ257_Φ_eq δ h0 hmono hβ hβ' (germ257_sub_restrict D w)] at this)
    fun v hv => memoir_theorem_2_57_germ_local_det δ h0 hmono hβ hβ' hδ hG hv

/-! ## 6. A family with the hypothesis -/

/-- **The hypothesis `glue257_DetGerm`** for the family `germ257_sinData`. -/
theorem glue257_sinData_detGerm : glue257_DetGerm germ257_sinData :=
  glue257_detGerm_of_nfGerm germ257_sinData_nfGerm

/-- Theorem 2.57 (`h = 0`) for `germ257_sinData` from `memoir_theorem_2_57_germ_det`. -/
theorem glue257_sinData_theorem_det (hδ : 0 < δ 0) :
    ∃ O : Set (ℂ × ℝ), IsOpen O ∧ O ⊆ germ257_sinData.dom ∧
      (∀ v ∈ germ257_sinData.V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' germ257_sinData) :=
  memoir_theorem_2_57_germ_det δ h0 hmono hβ hβ' hδ glue257_sinData_detGerm

end Germ

end GWMemoir.Neck.Trans257

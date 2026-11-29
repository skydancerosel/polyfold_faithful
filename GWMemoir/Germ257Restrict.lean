import GWMemoir.Wide257Small

/-!
# Restricting the data of Theorem 2.57 to smaller parameter domains

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58)
("for `ε` sufficiently small"), and Appendix 5.1 ("we study sc-smoothness of these maps in a
neighborhood of the point `(0, v₀)`").

The map `Φ` of Theorem 2.57 is built from `b`, `φ⁺` and `φ⁻` only, so it does not change when the
parameter domain `{|a| < ε} × V` is replaced by a smaller one `{|a| < ε'} × V'`
(`germ257_restrict`, `germ257_Φ_eq`).  The normal form, the hypotheses of the lifts and the decay
pass to the smaller domain (`germ257_nf_mono`, `germ257_ext_mono`).  The same holds for the data
of the case `h > 0` (`germ257_restrictH`).

## Main results

* `germ257_Win`: a smaller window `{|a| < ε'} × V'`; `germ257_restrict`, `germ257_restrictH`.
* `germ257_Sub`: the relation "same maps, smaller domain"; `germ257_Φ_eq`,
  `germ257_theorem_mono`: Theorem 2.57 passes to restrictions.
* `germ257_nf_mono`, `germ257_ext_mono`: the normal form and `lift257_Ext` pass to restrictions.
* `germ257_unifDecay_win`: the decay of `em257_Decay` holds with one constant on a window around
  any `(0, v₀)`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. Windows and restrictions -/

section Win

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **A smaller window** `{|a| < ε'} × V'` inside `{|a| < ε} × V`. -/
structure germ257_Win (ε : ℝ) (V : Set W) where
  ε' : ℝ
  V' : Set W
  pos : 0 < ε'
  le : ε' ≤ ε
  isOpen : IsOpen V'
  sub : V' ⊆ V

namespace germ257_Win

variable {ε : ℝ} {V : Set W}

/-- The domain of the window. -/
abbrev dom (w : germ257_Win ε V) : Set (ℂ × W) := tr257_dom w.ε' w.V'

lemma dom_sub (w : germ257_Win ε V) : w.dom ⊆ tr257_dom ε V :=
  fun _ hp => ⟨hp.1.trans_le w.le, w.sub hp.2⟩

end germ257_Win

/-- **The data restricted to a window**: the same `b`, `φ^±` and `H`. -/
def germ257_restrict (D : tr257_Data W) (w : germ257_Win D.ε D.V) : tr257_Data W where
  ε := w.ε'
  ε_pos := w.pos
  ε_le := w.le.trans D.ε_le
  V := w.V'
  isOpen_V := w.isOpen
  b := D.b
  b_smooth := D.b_smooth.mono w.dom_sub
  b_zero v hv := D.b_zero v (w.sub hv)
  b_lt p hp := D.b_lt p (w.dom_sub hp)
  b_ne p hp := D.b_ne p (w.dom_sub hp)
  Fp := D.Fp
  Fm := D.Fm
  Fp_smooth := D.Fp_smooth.mono fun _ hq => ⟨w.dom_sub hq.1, hq.2⟩
  Fm_smooth := D.Fm_smooth.mono fun _ hq => ⟨w.dom_sub hq.1, hq.2⟩
  Fp_holo p hp := D.Fp_holo p (w.dom_sub hp)
  Fm_holo p hp := D.Fm_holo p (w.dom_sub hp)
  Fp_per := D.Fp_per
  Fm_per := D.Fm_per
  Fp_inj p hp := D.Fp_inj p (w.dom_sub hp)
  Fm_inj p hp := D.Fm_inj p (w.dom_sub hp)
  Fp_maps p hp := D.Fp_maps p (w.dom_sub hp)
  Fm_maps p hp := D.Fm_maps p (w.dom_sub hp)
  compat p hp := D.compat p (w.dom_sub hp)
  H := D.H
  H_pos := D.H_pos
  covP p hp := D.covP p (w.dom_sub hp)
  covM p hp := D.covM p (w.dom_sub hp)

/-- **The data of the case `h > 0` restricted to a window.** -/
def germ257_restrictH {h : ℝ} (D : h257_Data W h) (w : germ257_Win D.ε D.V) : h257_Data W h where
  h_pos := D.h_pos
  ε := w.ε'
  ε_pos := w.pos
  ε_le := w.le.trans D.ε_le
  V := w.V'
  isOpen_V := w.isOpen
  b := D.b
  b_smooth := D.b_smooth.mono w.dom_sub
  b_zero v hv := D.b_zero v (w.sub hv)
  b_lt p hp := D.b_lt p (w.dom_sub hp)
  b_ne p hp := D.b_ne p (w.dom_sub hp)
  Fp := D.Fp
  Fm := D.Fm
  Fp_smooth := D.Fp_smooth.mono fun _ hq => ⟨w.dom_sub hq.1, hq.2⟩
  Fm_smooth := D.Fm_smooth.mono fun _ hq => ⟨w.dom_sub hq.1, hq.2⟩
  Fp_holo p hp := D.Fp_holo p (w.dom_sub hp)
  Fm_holo p hp := D.Fm_holo p (w.dom_sub hp)
  Fp_per := D.Fp_per
  Fm_per := D.Fm_per
  Fp_inj p hp := D.Fp_inj p (w.dom_sub hp)
  Fm_inj p hp := D.Fm_inj p (w.dom_sub hp)
  Fp_maps p hp := D.Fp_maps p (w.dom_sub hp)
  Fm_maps p hp := D.Fm_maps p (w.dom_sub hp)
  compat p hp := D.compat p (w.dom_sub hp)
  H := D.H
  H_pos := D.H_pos
  covP p hp := D.covP p (w.dom_sub hp)
  covM p hp := D.covM p (w.dom_sub hp)

end Win

/-! ## 2. Restrictions keep `Φ` and the hypotheses -/

section Sub

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **`D₂` is a restriction of `D₁`**: the same maps `b`, `φ^±` on a smaller domain. -/
structure germ257_Sub (D₁ D₂ : tr257_Data W) : Prop where
  b : D₂.b = D₁.b
  Fp : D₂.Fp = D₁.Fp
  Fm : D₂.Fm = D₁.Fm
  dom : D₂.dom ⊆ D₁.dom

lemma germ257_sub_restrict (D : tr257_Data W) (w : germ257_Win D.ε D.V) :
    germ257_Sub D (germ257_restrict D w) := ⟨rfl, rfl, rfl, w.dom_sub⟩

lemma germ257_Sub.trans {D₁ D₂ D₃ : tr257_Data W} (h₁ : germ257_Sub D₁ D₂)
    (h₂ : germ257_Sub D₂ D₃) : germ257_Sub D₁ D₃ :=
  ⟨h₂.b.trans h₁.b, h₂.Fp.trans h₁.Fp, h₂.Fm.trans h₁.Fm, h₂.dom.trans h₁.dom⟩

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **`Φ` does not change under restriction.** -/
lemma germ257_Φ_eq {D₁ D₂ : tr257_Data W} (hS : germ257_Sub D₁ D₂) :
    tr257_Φ δ h0 hmono hβ hβ' D₂ = tr257_Φ δ h0 hmono hβ hβ' D₁ := by
  funext q
  simp only [tr257_Φ, hS.b, hS.Fp, hS.Fm]

/-- **Theorem 2.57 passes to restrictions.** -/
theorem germ257_theorem_mono {D₁ D₂ : tr257_Data W} (hS : germ257_Sub D₁ D₂)
    (hT : MemoirTheorem257 δ h0 hmono hβ hβ' D₁) : MemoirTheorem257 δ h0 hmono hβ hβ' D₂ := by
  unfold MemoirTheorem257 at hT ⊢
  rw [germ257_Φ_eq δ h0 hmono hβ hβ' hS]
  exact IsScSmooth.of_subset (isScDomain_famDom D₂.isOpen_dom) (fun q hq => hS.dom hq) hT

lemma germ257_decay_mono {B B' : Set (ℂ × W)} (hB : B' ⊆ B) {S : Set ℂ} {σ : ℝ}
    {r : ℂ × W → ℂ → ℂ} (h : em257_Decay B S σ r) : em257_Decay B' S σ r := by
  intro ε hε k p₀ hp₀
  obtain ⟨U, hU, C, hC⟩ := h ε hε k p₀ (hB hp₀)
  exact ⟨U, hU, C, fun p hp z hz => hC p ⟨hp.1, hB hp.2⟩ z hz⟩

variable {Δ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **The normal form passes to restrictions.** -/
theorem germ257_nf_mono {D₁ D₂ : tr257_Data W} (hS : germ257_Sub D₁ D₂)
    (hN : em257_NormalForm D₁ Δ dp dm rp rm) : em257_NormalForm D₂ Δ dp dm rp rm where
  one_lt_Δ := hN.one_lt_Δ
  dp_smooth := hN.dp_smooth.mono hS.dom
  dm_smooth := hN.dm_smooth.mono hS.dom
  rp_smooth := hN.rp_smooth
  rm_smooth := hN.rm_smooth
  rp_per := hN.rp_per
  rm_per := hN.rm_per
  rp_decay := germ257_decay_mono hS.dom hN.rp_decay
  rm_decay := germ257_decay_mono hS.dom hN.rm_decay
  extP_maps p hp := hN.extP_maps p (hS.dom hp)
  extM_maps p hp := hN.extM_maps p (hS.dom hp)
  extP_inj p hp := hN.extP_inj p (hS.dom hp)
  extM_inj p hp := hN.extM_inj p (hS.dom hp)
  Fp_eq p hp z hz := by rw [hS.Fp]; exact hN.Fp_eq p (hS.dom hp) z hz
  Fm_eq p hp z hz := by rw [hS.Fm]; exact hN.Fm_eq p (hS.dom hp) z hz

/-- **`lift257_Ext` passes to restrictions.** -/
theorem germ257_ext_mono {D₁ D₂ : tr257_Data W} (hS : germ257_Sub D₁ D₂)
    (hE : lift257_Ext D₁ Δ dp dm rp rm) : lift257_Ext D₂ Δ dp dm rp rm where
  nf := germ257_nf_mono hS hE.nf
  dp_smooth := hE.dp_smooth
  dm_smooth := hE.dm_smooth
  rp_van := hE.rp_van
  rm_van := hE.rm_van
  rp_lip p hp := hE.rp_lip p (hS.dom hp)
  rm_lip p hp := hE.rm_lip p (hS.dom hp)

end Sub

/-! ## 3. Product neighbourhoods and uniform decay -/

section Nhds

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Every neighbourhood of `(0, v₀)` contains a window `{|a| < ε} × V` around it. -/
lemma germ257_win_of_nhds {N : Set (ℂ × W)} {v₀ : W} (hN : N ∈ 𝓝 ((0 : ℂ), v₀)) :
    ∃ ε > 0, ∃ V : Set W, IsOpen V ∧ v₀ ∈ V ∧ tr257_dom ε V ⊆ N := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨V, hVv, hVo, hv₀⟩ := mem_nhds_iff.1 hv
  refine ⟨ε, hε, V, hVo, hv₀, fun p hp => huv ⟨hεu ?_, hVv hp.2⟩⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact hp.1

/-- **The decay holds with one constant on a window around `(0, v₀)`.** -/
theorem germ257_unifDecay_win {B : Set (ℂ × W)} {S : Set ℂ} {σ : ℝ} {r : ℂ × W → ℂ → ℂ}
    (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2) (hD : em257_Decay B S σ r)
    (hS : ∀ z : ℂ, 0 ≤ σ * z.re → z ∈ S) {v₀ : W} (hp₀ : ((0 : ℂ), v₀) ∈ B) :
    ∃ ε > 0, ∃ V : Set W, IsOpen V ∧ v₀ ∈ V ∧ ∃ C : ℝ,
      wide257_UnifDecay (tr257_dom ε V ∩ B) σ r C := by
  obtain ⟨U, hU, C, hC⟩ := wide257_unifDecay_local hr hD hS hp₀
  obtain ⟨ε, hε, V, hVo, hv₀, hsub⟩ := germ257_win_of_nhds hU
  exact ⟨ε, hε, V, hVo, hv₀, C, fun p hp z hz => hC.val p ⟨hsub hp.1, hp.2⟩ z hz,
    fun p hp z hz => hC.der p ⟨hsub hp.1, hp.2⟩ z hz⟩

end Nhds

end GWMemoir.Neck.Trans257

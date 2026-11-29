import GWMemoir.Germ257Thm

/-!
# The decay constant near each parameter, and Theorem 2.57 (2) for large `h`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (2)
("for sufficiently large `h`"), and the decay of the remainders in (5.5).

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_h_wide_decay` takes one decay constant `C` on the
whole parameter domain.  The decay `em257_Decay` gives one only near each parameter.  Here the
constant is taken on a window around each `(0, v₀)` (`germ257_c1Small_germ`): there the shifted
remainders `r⁺(z + h)`, `r⁻(z - h)` are `C¹`-small on `±Re z ≥ -1` for every `h ≥ h₀(v₀)`.  With
the restriction of the data to windows (`GWMemoir.Germ257Thm`) this gives Theorem 2.57 for `h > 0`
near `{0} × V`, when on a window around each `(0, v₀)` the shifted data are in the normal form
with shifted remainders whose decay constant `C` satisfies `C ≤ η (h - 1)`
(`memoir_theorem_2_57_h_germ_decay`).

## Main results

* `wide257_UnifDecay.mono`, `wide257_UnifDecay.le`: smaller domains, larger constants.
* **`germ257_c1Small_germ`**: from `em257_Decay` near `(0, v₀)`, a window and `h₀` such that the
  shifted remainders are `C¹`-small on it for all `h ≥ h₀`.
* `germ257_NFGermDecay`: the hypothesis for `h > 0`, a named proposition about the data.
* **`memoir_theorem_2_57_h_germ_decay`**: Theorem 2.57 for `h ≥ 1` on an open neighbourhood of
  `{0} × V`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

section Decay

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma wide257_UnifDecay.mono {B B' : Set (ℂ × W)} {σ : ℝ} {r : ℂ × W → ℂ → ℂ} {C : ℝ}
    (h : wide257_UnifDecay B σ r C) (hB : B' ⊆ B) : wide257_UnifDecay B' σ r C :=
  ⟨fun p hp => h.val p (hB hp), fun p hp => h.der p (hB hp)⟩

lemma wide257_UnifDecay.le {B : Set (ℂ × W)} {σ : ℝ} {r : ℂ × W → ℂ → ℂ} {C C' : ℝ}
    (h : wide257_UnifDecay B σ r C) (hC : C ≤ C') : wide257_UnifDecay B σ r C' where
  val p hp z hz := (h.val p hp z hz).trans
    (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  der p hp z hz := (h.der p hp z hz).trans
    (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)

/-- **`C¹`-smallness of the shifted remainders near `(0, v₀)`, for large `h`**: if `r^±` decay
in the sense of `em257_Decay` on `B ∋ (0, v₀)`, there are a window `{|a| < ε} × V` around
`(0, v₀)` and `h₀` such that `lift257_C1Small` holds for `r⁺(z + h)`, `r⁻(z - h)` for all
`h ≥ h₀` and all data whose domain lies in the window and in `B`. -/
theorem germ257_c1Small_germ {B : Set (ℂ × W)} {rp rm : ℂ × W → ℂ → ℂ}
    (hrp : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => rp q.1 q.2)
    (hrm : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => rm q.1 q.2)
    (hDp : em257_Decay B em257_halfP 1 rp) (hDm : em257_Decay B em257_halfM (-1) rm)
    {v₀ : W} (hv₀ : ((0 : ℂ), v₀) ∈ B) :
    ∃ ε > 0, ∃ V : Set W, IsOpen V ∧ v₀ ∈ V ∧ ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
      ∀ D : tr257_Data W, D.dom ⊆ tr257_dom ε V ∩ B →
        lift257_C1Small D (fun p z => rp p (z + h)) (fun p z => rm p (z - h)) := by
  have hSP : ∀ z : ℂ, 0 ≤ 1 * z.re → z ∈ em257_halfP := fun z hz => show 0 ≤ z.re by linarith
  have hSM : ∀ z : ℂ, 0 ≤ -1 * z.re → z ∈ em257_halfM := fun z hz => show z.re ≤ 0 by linarith
  obtain ⟨ε₁, hε₁, V₁, hV₁, hv₁, C₁, h₁⟩ := germ257_unifDecay_win hrp hDp hSP hv₀
  obtain ⟨ε₂, hε₂, V₂, hV₂, hv₂, C₂, h₂⟩ := germ257_unifDecay_win hrm hDm hSM hv₀
  set C := max C₁ C₂
  have hη := wide257_η_pos
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, V₁ ∩ V₂, hV₁.inter hV₂, ⟨hv₁, hv₂⟩, 1 + |C| / lift257_η,
    fun h hh D hD => ?_⟩
  have hsub₁ : D.dom ⊆ tr257_dom ε₁ V₁ ∩ B := fun p hp =>
    ⟨⟨(hD hp).1.1.trans_le (min_le_left _ _), (hD hp).1.2.1⟩, (hD hp).2⟩
  have hsub₂ : D.dom ⊆ tr257_dom ε₂ V₂ ∩ B := fun p hp =>
    ⟨⟨(hD hp).1.1.trans_le (min_le_right _ _), (hD hp).1.2.2⟩, (hD hp).2⟩
  have h1 : 1 ≤ h := by
    have : 0 ≤ |C| / lift257_η := by positivity
    linarith
  have hC : C ≤ lift257_η * (h - 1) := by
    have e : lift257_η * (|C| / lift257_η) = |C| := by field_simp
    have : lift257_η * (|C| / lift257_η) ≤ lift257_η * (h - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    linarith [le_abs_self C]
  exact wide257_c1Small_shift ((h₁.mono hsub₁).le (le_max_left _ _))
    ((h₂.mono hsub₂).le (le_max_right _ _)) h1 hC

end Decay

/-! ## Theorem 2.57 (2) near `{0} × V` -/

section H

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {h : ℝ}

lemma germ257_εs_mono (hh : 0 ≤ h) {ε₁ ε₂ : ℝ} (h₁ : 0 < ε₁) (h₁₂ : ε₁ ≤ ε₂)
    (h₂ : ε₂ ≤ h257_ρ h) : h257_εs h ε₁ ≤ h257_εs h ε₂ := by
  have e₁ := h257_exp_εs hh h₁ (h₁₂.trans h₂)
  have e₂ := h257_exp_εs hh (h₁.trans_le h₁₂) h₂
  have p₁ := h257_εs_pos hh h₁ (h₁₂.trans h₂)
  have p₂ := h257_εs_pos hh (h₁.trans_le h₁₂) h₂
  have i : ε₂⁻¹ ≤ ε₁⁻¹ := inv_anti₀ h₁ h₁₂
  have : Real.exp (h257_εs h ε₂)⁻¹ ≤ Real.exp (h257_εs h ε₁)⁻¹ := by
    rw [e₁, e₂]; linarith [Real.exp_le_exp.2 i]
  exact (inv_le_inv₀ p₂ p₁).1 (Real.exp_le_exp.1 this)

/-- **The normal form of the shifted data near each `(0, v₀)`, with decaying remainders and the
decay constant at most `η (h - 1)`**: for `v₀ ∈ V` and `Δ > 1` there are a window `w` around
`(0, v₀)`, smooth `d^±`, and `r^±` with the normal form (5.4)–(5.5) of `h257_shift` of the
restricted data with remainders `r⁺(z + h)`, `r⁻(z - h)`, where `r^±` decay with one constant
`C ≤ η (h - 1)` on the shifted window. -/
def germ257_NFGermDecay (D : h257_Data W h) : Prop :=
  ∀ v₀ ∈ D.V, ∀ Δ : ℝ, 1 < Δ → ∃ w : germ257_Win D.ε D.V, v₀ ∈ w.V' ∧
    ∃ dp dm : ℂ × W → ℂ, ContDiff ℝ ∞ dp ∧ ContDiff ℝ ∞ dm ∧
    ∃ rp rm : ℂ × W → ℂ → ℂ, ∃ C : ℝ,
      em257_NormalForm (h257_shift (germ257_restrictH D w)) Δ dp dm
        (fun p z => rp p (z + h)) (fun p z => rm p (z - h)) ∧
      wide257_UnifDecay (h257_shift (germ257_restrictH D w)).dom 1 rp C ∧
      wide257_UnifDecay (h257_shift (germ257_restrictH D w)).dom (-1) rm C ∧
      C ≤ lift257_η * (h - 1)

/-- The hypothesis gives `germ257_NFGerm` for the shifted data, once `1 ≤ h`. -/
theorem germ257_nfGerm_of_decay {D : h257_Data W h} (h1 : 1 ≤ h)
    (hG : germ257_NFGermDecay D) : germ257_NFGerm (h257_shift D) := by
  intro v₀ hv₀ Δ hΔ
  obtain ⟨w, hv, dp, dm, hdp, hdm, rp, rm, C, hN, hP, hM, hC⟩ := hG v₀ hv₀ Δ hΔ
  have hh := D.h_pos.le
  let w' : germ257_Win (h257_shift D).ε (h257_shift D).V :=
    ⟨h257_εs h w.ε', w.V', h257_εs_pos hh w.pos (w.le.trans D.ε_le),
      germ257_εs_mono hh w.pos w.le D.ε_le, w.isOpen, w.sub⟩
  have hS : germ257_Sub (h257_shift (germ257_restrictH D w)) (germ257_restrict (h257_shift D) w') :=
    ⟨rfl, rfl, rfl, fun _ hp => hp⟩
  have hN' := germ257_nf_mono hS hN
  refine ⟨w', hv, dp, dm, _, _, lift257_ext_of_small hN' hdp hdm ?_⟩
  exact wide257_c1Small_shift (hP.mono hS.dom) (hM.mono hS.dom) h1 hC

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **Theorem 2.57 for `h ≥ 1` near `{0} × V`, with decaying remainders**
(HWZ, *Applications of Polyfold Theory I*, Theorem 2.57 (2)): under `germ257_NFGermDecay`, the
map `Φ` is sc-smooth on `O ⊕ E` for an open set `O` with `{0} × V ⊆ O ⊆ D_ε × V`. -/
theorem memoir_theorem_2_57_h_germ_decay (hδ : 0 < δ 0) {D : h257_Data W h} (h1 : 1 ≤ h)
    (hG : germ257_NFGermDecay D) :
    ∃ O : Set (ℂ × W), IsOpen O ∧ O ⊆ D.dom ∧ (∀ v ∈ D.V, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (h257_Φ δ h0 hmono hβ hβ' D) :=
  memoir_theorem_2_57_h_germ δ h0 hmono hβ hβ' hδ (germ257_nfGerm_of_decay h1 hG)

end H

end GWMemoir.Neck.Trans257

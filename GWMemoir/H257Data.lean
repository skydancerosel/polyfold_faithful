import GWMemoir.H257Param
import GWMemoir.Lift257Shift

/-!
# Theorem 2.57 for embeddings defined on `Z_a(-h)`, `h > 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(pp. 57–58), data (2): a core-smooth family of holomorphic embeddings `φ_(a,v) : Z_a(-h) → Z'_b`.

`GWMemoir.Neck.Trans257.tr257_Data` treats `h = 0`.  Here `h > 0`.

**How we read the case `h > 0`.**
* `Z_a(-h) = [h, R(a) - h] × S¹` for `a ≠ 0`, and `D_x(-h) ∪ D_y(-h)` (`s ≥ h`, `s' ≤ -h`) for
  `a = 0`; in the `+` coordinates the strip `h < s < R(a) - h` (`h257_stripP`), in the `-`
  coordinates `-(R(a) - h) < s' < -h` (`h257_stripM`).
* `E` consists of the maps on `D_x(-h) ∪ D_y(-h)`, written in the coordinates `σ = s - h`,
  `σ' = s' + h`, so that `E` is again the space `scPair` on `D_x ∪ D_y`.  In these coordinates
  `Z_a(-h)` is the glued cylinder `Z_{a'}` with `a' = α_h(a)` (`R(a') = R(a) - 2h`, same twist,
  `GWMemoir.H257Param`), and the gluing `⊕_a`, `⊖_a` on `E` is the gluing with parameter `a'`
  (the cut-off `β(s - R(a)/2) = β(σ - R(a')/2)` and `σ' = σ - R(a')`).
* The equations of `Φ` (Memoir p. 58) are then those of `tr257_Solves` for the parameter `a'` and
  the maps `σ ↦ φ⁺(σ + h)`, `σ' ↦ φ⁻(σ' - h)` (`h257_Φ`).  The target `Z'_b` and `E'` are the
  ones of `h = 0`.
* The parameter domain is `{|a| < ε} × V` with `ε ≤ ρ_h` (`GWMemoir.H257Param`), so that
  `a ↦ a'` is smooth with smooth inverse there.

## Main results

* `h257_Data`: the data of Theorem 2.57 with embeddings of `Z_a(-h)`.
* `h257_shift`: the data `(a', v) ↦ φ_(A_h(a'), v)(· ± h)` of the case `h = 0`, on `|a'| < ε'`
  (`ε' = |α_h(ε)|`).

The map `Φ` and Theorem 2.57 for `h > 0` are in `GWMemoir.H257Thm`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. The strips of `Z_a(-h)` and the data -/

/-- `h < s < R(a) - h` (`R(0) = ∞`): `Z_a(-h)`, respectively `D_x(-h)`, in the `+` coordinates. -/
def h257_stripP (h : ℝ) (a : ℂ) : Set ℂ := {z | h < z.re ∧ (a = 0 ∨ z.re < glLength a - h)}

/-- `-(R(a) - h) < s' < -h`: `Z_a(-h)`, respectively `D_y(-h)`, in the `-` coordinates. -/
def h257_stripM (h : ℝ) (a : ℂ) : Set ℂ :=
  {z | z.re < -h ∧ (a = 0 ∨ -(glLength a - h) < z.re)}

lemma h257_isOpen_dom {W : Type} [TopologicalSpace W] {ε : ℝ} {V : Set W} (hV : IsOpen V) :
    IsOpen (tr257_dom ε V) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (hV.preimage continuous_snd)

/-- **The data of Theorem 2.57 for `h > 0`** (Memoir p. 57): as `tr257_Data`, with the
embeddings defined on `Z_a(-h)`. -/
structure h257_Data (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (h : ℝ) where
  h_pos : 0 < h
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ h257_ρ h
  V : Set W
  isOpen_V : IsOpen V
  /-- (1) the smooth map `b` with `b(0, v) = 0`. -/
  b : ℂ × W → ℂ
  b_smooth : ContDiffOn ℝ ∞ b (tr257_dom ε V)
  b_zero : ∀ v ∈ V, b (0, v) = 0
  b_lt : ∀ p ∈ tr257_dom ε V, ‖b p‖ < 1 / 2
  b_ne : ∀ p ∈ tr257_dom ε V, p.1 ≠ 0 → b p ≠ 0
  /-- (2) the embeddings of `Z_a(-h)`, in the `+` and `-` coordinates. -/
  Fp : ℂ × W → ℂ → ℂ
  Fm : ℂ × W → ℂ → ℂ
  Fp_smooth : ContDiffOn ℝ ∞ (fun q : (ℂ × W) × ℂ => Fp q.1 q.2)
    {q | q.1 ∈ tr257_dom ε V ∧ q.2 ∈ h257_stripP h q.1.1}
  Fm_smooth : ContDiffOn ℝ ∞ (fun q : (ℂ × W) × ℂ => Fm q.1 q.2)
    {q | q.1 ∈ tr257_dom ε V ∧ q.2 ∈ h257_stripM h q.1.1}
  Fp_holo : ∀ p ∈ tr257_dom ε V, DifferentiableOn ℂ (Fp p) (h257_stripP h p.1)
  Fm_holo : ∀ p ∈ tr257_dom ε V, DifferentiableOn ℂ (Fm p) (h257_stripM h p.1)
  Fp_per : ∀ p z, Fp p (z + Complex.I) = Fp p z + Complex.I
  Fm_per : ∀ p z, Fm p (z + Complex.I) = Fm p z + Complex.I
  Fp_inj : ∀ p ∈ tr257_dom ε V, ∀ z ∈ h257_stripP h p.1, ∀ w ∈ h257_stripP h p.1,
    (∃ k : ℤ, Fp p z = Fp p w + k * Complex.I) → ∃ k : ℤ, z = w + k * Complex.I
  Fm_inj : ∀ p ∈ tr257_dom ε V, ∀ z ∈ h257_stripM h p.1, ∀ w ∈ h257_stripM h p.1,
    (∃ k : ℤ, Fm p z = Fm p w + k * Complex.I) → ∃ k : ℤ, z = w + k * Complex.I
  Fp_maps : ∀ p ∈ tr257_dom ε V, ∀ z ∈ h257_stripP h p.1, Fp p z ∈ tr257_stripP (b p)
  Fm_maps : ∀ p ∈ tr257_dom ε V, ∀ z ∈ h257_stripM h p.1, Fm p z ∈ tr257_stripM (b p)
  /-- for `a ≠ 0`, `Fp` and `Fm` are the same map, through `[s', t'] = [s - R, t - ϑ]`. -/
  compat : ∀ p ∈ tr257_dom ε V, p.1 ≠ 0 → ∀ z ∈ h257_stripP h p.1, ∃ k : ℤ,
    Fm p (z - (glLength p.1 + glTwist p.1 * Complex.I)) =
      Fp p z - (glLength (b p) + glTwist (b p) * Complex.I) + k * Complex.I
  /-- (3) `Z'_{b}(-H) ⊂ φ(Z_a(-h))`. -/
  H : ℝ
  H_pos : 0 < H
  covP : ∀ p ∈ tr257_dom ε V, ∀ w : ℂ, H ≤ w.re → (p.1 = 0 ∨ w.re ≤ glLength (b p) - H) →
    ∃ z ∈ h257_stripP h p.1, ∃ k : ℤ, Fp p z = w + k * Complex.I
  covM : ∀ p ∈ tr257_dom ε V, p.1 = 0 → ∀ w : ℂ, w.re ≤ -H →
    ∃ z ∈ h257_stripM h p.1, ∃ k : ℤ, Fm p z = w + k * Complex.I

namespace h257_Data

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {h : ℝ}

/-- The parameter domain. -/
abbrev dom (D : h257_Data W h) : Set (ℂ × W) := tr257_dom D.ε D.V

lemma isOpen_dom (D : h257_Data W h) : IsOpen D.dom := h257_isOpen_dom D.isOpen_V

end h257_Data

/-! ## 2. Strips under the change of parameter -/

section Strips

variable {h : ℝ} (hh : 0 ≤ h)
include hh

lemma h257_mem_stripP_A {a z : ℂ} (hz : z ∈ tr257_stripP a) :
    z + h ∈ h257_stripP h (h257_A h a) := by
  refine ⟨by simp only [Complex.add_re, Complex.ofReal_re]; linarith [hz.1], ?_⟩
  by_cases ha : a = 0
  · left; simp [ha]
  right
  have := hz.2.resolve_left ha
  rw [h257_len_A hh ha]
  simp only [Complex.add_re, Complex.ofReal_re]
  linarith

lemma h257_mem_stripM_A {a z : ℂ} (hz : z ∈ tr257_stripM a) :
    z - h ∈ h257_stripM h (h257_A h a) := by
  refine ⟨by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hz.1], ?_⟩
  by_cases ha : a = 0
  · left; simp [ha]
  right
  have := hz.2.resolve_left ha
  rw [h257_len_A hh ha]
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith

lemma h257_mem_stripP_α {a z : ℂ} (hok : h257_Ok h a) (hz : z ∈ h257_stripP h a) :
    z - h ∈ tr257_stripP (h257_α h a) := by
  refine ⟨by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hz.1], ?_⟩
  by_cases ha : a = 0
  · left; simp [ha]
  right
  have := hz.2.resolve_left ha
  rw [h257_len_α hok ha]
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith

lemma h257_mem_stripM_α {a z : ℂ} (hok : h257_Ok h a) (hz : z ∈ h257_stripM h a) :
    z + h ∈ tr257_stripM (h257_α h a) := by
  refine ⟨by simp only [Complex.add_re, Complex.ofReal_re]; linarith [hz.1], ?_⟩
  by_cases ha : a = 0
  · left; simp [ha]
  right
  have := hz.2.resolve_left ha
  rw [h257_len_α hok ha]
  simp only [Complex.add_re, Complex.ofReal_re]
  linarith

lemma h257_α_eq_zero {a : ℂ} (hok : h257_Ok h a) : h257_α h a = 0 ↔ a = 0 :=
  ⟨fun h0 => by_contra fun ha => h257_α_ne hok ha h0, fun h0 => by simp [h0]⟩

lemma h257_A_eq_zero {a : ℂ} : h257_A h a = 0 ↔ a = 0 :=
  ⟨fun h0 => by_contra fun ha => h257_A_ne hh ha h0, fun h0 => by simp [h0]⟩

end Strips

/-! ## 3. The shifted data -/

section Shift

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {h : ℝ}

lemma h257_mem_dom_A (D : h257_Data W h) {p : ℂ × W}
    (hp : p ∈ tr257_dom (h257_εs h D.ε) D.V) : (h257_A h p.1, p.2) ∈ D.dom :=
  ⟨h257_norm_A_lt D.h_pos.le D.ε_pos D.ε_le hp.1, hp.2⟩

/-- **The shifted data** of the case `h = 0`: `b'(a', v) = b(A_h(a'), v)`,
`F'^±_(a',v)(z) = F^±_(A_h(a'), v)(z ± h)`, on `|a'| < ε'`. -/
def h257_shift (D : h257_Data W h) : tr257_Data W where
  ε := h257_εs h D.ε
  ε_pos := h257_εs_pos D.h_pos.le D.ε_pos D.ε_le
  ε_le := (h257_εs_le D.h_pos.le D.ε_pos D.ε_le).trans (by norm_num)
  V := D.V
  isOpen_V := D.isOpen_V
  b p := D.b (h257_A h p.1, p.2)
  b_smooth := D.b_smooth.comp
    (((h257_contDiff_A D.h_pos.le).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hp => h257_mem_dom_A D hp
  b_zero v hv := by simpa using D.b_zero v hv
  b_lt p hp := D.b_lt _ (h257_mem_dom_A D hp)
  b_ne p hp ha := D.b_ne _ (h257_mem_dom_A D hp) (h257_A_ne D.h_pos.le ha)
  Fp p z := D.Fp (h257_A h p.1, p.2) (z + h)
  Fm p z := D.Fm (h257_A h p.1, p.2) (z - h)
  Fp_smooth := by
    have hg : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => ((h257_A h q.1.1, q.1.2), q.2 + (h : ℂ)) :=
      ((((h257_contDiff_A D.h_pos.le).comp (contDiff_fst.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_fst)).prodMk (contDiff_snd.add contDiff_const))
    exact D.Fp_smooth.comp hg.contDiffOn fun q hq =>
      ⟨h257_mem_dom_A D hq.1, h257_mem_stripP_A D.h_pos.le hq.2⟩
  Fm_smooth := by
    have hg : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => ((h257_A h q.1.1, q.1.2), q.2 - (h : ℂ)) :=
      ((((h257_contDiff_A D.h_pos.le).comp (contDiff_fst.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_fst)).prodMk (contDiff_snd.sub contDiff_const))
    exact D.Fm_smooth.comp hg.contDiffOn fun q hq =>
      ⟨h257_mem_dom_A D hq.1, h257_mem_stripM_A D.h_pos.le hq.2⟩
  Fp_holo p hp := (D.Fp_holo _ (h257_mem_dom_A D hp)).comp
    (differentiable_id.add_const _).differentiableOn fun _ hz =>
      h257_mem_stripP_A D.h_pos.le hz
  Fm_holo p hp := (D.Fm_holo _ (h257_mem_dom_A D hp)).comp
    (differentiable_id.sub_const _).differentiableOn fun _ hz =>
      h257_mem_stripM_A D.h_pos.le hz
  Fp_per p z := by
    rw [show z + Complex.I + h = (z + h) + Complex.I by ring, D.Fp_per]
  Fm_per p z := by
    rw [show z + Complex.I - h = (z - h) + Complex.I by ring, D.Fm_per]
  Fp_inj p hp z hz w hw hk := by
    obtain ⟨k, hk⟩ := D.Fp_inj _ (h257_mem_dom_A D hp) _ (h257_mem_stripP_A D.h_pos.le hz) _
      (h257_mem_stripP_A D.h_pos.le hw) hk
    exact ⟨k, by linear_combination hk⟩
  Fm_inj p hp z hz w hw hk := by
    obtain ⟨k, hk⟩ := D.Fm_inj _ (h257_mem_dom_A D hp) _ (h257_mem_stripM_A D.h_pos.le hz) _
      (h257_mem_stripM_A D.h_pos.le hw) hk
    exact ⟨k, by linear_combination hk⟩
  Fp_maps p hp z hz := D.Fp_maps _ (h257_mem_dom_A D hp) _ (h257_mem_stripP_A D.h_pos.le hz)
  Fm_maps p hp z hz := D.Fm_maps _ (h257_mem_dom_A D hp) _ (h257_mem_stripM_A D.h_pos.le hz)
  compat p hp ha z hz := by
    obtain ⟨k, hk⟩ := D.compat _ (h257_mem_dom_A D hp) (h257_A_ne D.h_pos.le ha) _
      (h257_mem_stripP_A D.h_pos.le hz)
    refine ⟨k, ?_⟩
    have e : z - (glLength p.1 + glTwist p.1 * Complex.I) - h =
        z + h - (glLength (h257_A h p.1) + glTwist (h257_A h p.1) * Complex.I) := by
      rw [h257_len_A D.h_pos.le ha, h257_twist_A D.h_pos.le]; push_cast; ring
    change D.Fm _ (z - (glLength p.1 + glTwist p.1 * Complex.I) - h) = _
    rw [e]; exact hk
  H := D.H
  H_pos := D.H_pos
  covP p hp w hw hor := by
    have hor' : (h257_A h p.1, p.2).1 = 0 ∨
        w.re ≤ glLength (D.b (h257_A h p.1, p.2)) - D.H := by
      rcases hor with h0 | h0
      · left; simp [h0]
      · right; exact h0
    obtain ⟨z, hz, k, hk⟩ := D.covP _ (h257_mem_dom_A D hp) w hw hor'
    refine ⟨z - h, ⟨?_, ?_⟩, k, ?_⟩
    · simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hz.1]
    · by_cases ha : p.1 = 0
      · exact Or.inl ha
      right
      have := hz.2.resolve_left (h257_A_ne D.h_pos.le ha)
      rw [h257_len_A D.h_pos.le ha] at this
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
    · rw [sub_add_cancel]; exact hk
  covM p hp h0 w hw := by
    obtain ⟨z, hz, k, hk⟩ := D.covM _ (h257_mem_dom_A D hp) (by simp [h0]) w hw
    refine ⟨z + h, ⟨?_, Or.inl h0⟩, k, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re]; linarith [hz.1]
    · rw [add_sub_cancel_right]; exact hk

end Shift

end GWMemoir.Neck.Trans257

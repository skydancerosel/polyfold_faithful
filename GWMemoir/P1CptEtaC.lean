import GWMemoir.P1CptEtaObj
import GWMemoir.NTObjCoreReg

/-!
# The two-neck ghost reading on the chain of three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the cut-off `β_a`
of (2.2)) and §3.1 (pp. 66–68: the section spaces `H^{3,δ₀}_c(c*TS²)` and `E_c` of a chart), for
Theorem 1.12, toward Gromov compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])` (step 12.2 of the plan, on the
corner charts).

The chain `chain3` has the main sphere `A` (component `0`) and the ghosts `B`, `C` (components
`1`, `2`), with the nodes `e₂ ∈ A ∼ e₂ ∈ B` and `-e₂ ∈ B ∼ e₂ ∈ C`.  With the gluing constants
`c₁, c₂`, a point `y ∈ B` sits at the main coordinate `z = c₁ σ(y)` and a point `y ∈ C` at
`z = c₁ c₂ σ(y)` (`σ = 1/χ`, `σ(e₀) = 1`, `σ(e₁) = -i`).  For a map `F` of the main coordinate
(`F(0) = 0` in the application), the **two-neck ghost reading** is the section along the centre
`ntCentre3`

* `0` on `A`;
* `κ(σ(y)) β(log|σ(y)|/2π - m(c₁)) (F(c₁ σ(y)) - F(0))` on `B`, `0` at `e₂`;
* `β(log|σ(y)|/2π - m(c₂)) (F(c₁ c₂ σ(y)) - F(0))` on `C`, `0` at `e₂`,

with `m(c) = -log|c|/4π + m₁` (`ntM`).  On `B` the reading is cut off deep in the first neck
(as in `GWMemoir.P1CptEta`), and also near the node `B ∼ C` by an inner cut-off not depending
on `c₁, c₂`, `κ(w) = β(-log|w|/π - 1)` (`1` for `|w| ≥ 1`, `0` for `|w| ≤ e^{-2π}`,
`p1cecIn`), so that it vanishes on the `B`-side of the second neck.  On `C` it is cut off deep
in the second neck.  The value at every nodal point is `0`.

## Main results

* `p1cecIn`, `contDiff_p1cecIn`: the inner cut-off;
* `p1cecG v y` (the point of `y` on the component `v`, `-e₂` elsewhere), `contMDiff_p1cecG`;
* **`p1cecSec`**: the section; `isContSection_p1cecSec`, `isMatchingSection_p1cecSec`,
  `p1cecSec_sigma` (it vanishes at the stabilization points of a chart);
* `P1cecRad`, **`exists_p1cecRad`**: the depth `m₁` of the cut-offs for the discs of an atlas;
* `p1cecDF`, `contDiff_p1cecDF_joint`, `discRep_p1cecSec`: the disc blocks, jointly smooth in
  `(c₁, c₂, p)`; `neckRep_p1cecSec_B`, `neckRep_p1cecSec_C`, `neckRep_p1cecSec_zero`: the neck
  blocks are the neck tails `ntTail` of `F` (first neck, `B`-side) and of `w ↦ F(c₁ w)` (second
  neck, `C`-side), and `0` at the other two nodal points;
* **`p1cecBlk`**, **`isRep_p1cecBlk`**, **`p1cecBlk_mem`**: the tuple of blocks represents the
  section and lies in `E_c` for `|c₁|, |c₂| ≤ 1`;
* **`continuous_p1cecBlk`**: `(c₁, c₂) ↦ p1cecBlk c₁ c₂` is continuous into the block space
  `H^{3,δ₀}`, `c₁ = 0` and `c₂ = 0` included; `p1cecBlk_zero`: its value at `(0, 0)` is `0`.

The section is not the reading of the glued map of the given map on the second neck: there the
uncut reading `F(c₁ σ) - F(0)` on `B` decays like `|c₁| e^{-2πs}` without compact support in the
neck, and its block is not a neck tail `ntTail`.  For the marked values (`GWMemoir.P1CptEtaCObj`)
only the values on the discs matter.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open SobAlg Neck

/-! ## 1. The inner cut-off -/

section Inner

variable {β : ℝ → ℝ}

/-- **The inner cut-off** `w ↦ β(-log|w|/π - 1)`, `0` at `w = 0`: `1` for `|w| ≥ 1`, `0` for
`|w| ≤ e^{-2π}`. -/
def p1cecIn (β : ℝ → ℝ) (w : ℂ) : ℝ :=
  if w = 0 then 0 else β (-Real.log ‖w‖ / Real.pi - 1)

lemma p1cecIn_of_ne {w : ℂ} (hw : w ≠ 0) : p1cecIn β w = β (-Real.log ‖w‖ / Real.pi - 1) :=
  if_neg hw

lemma p1cecIn_zero : p1cecIn β 0 = 0 := if_pos rfl

lemma p1cecIn_eq_one (hβ : IsCutoff β) {w : ℂ} (hw : 1 ≤ ‖w‖) : p1cecIn β w = 1 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    linarith
  rw [p1cecIn_of_ne hw0]
  apply hβ.one_of_le
  have h1 := Real.log_nonneg hw
  have hπ := Real.pi_pos
  have h2 : 0 ≤ Real.log ‖w‖ / Real.pi := div_nonneg h1 hπ.le
  rw [neg_div]
  linarith

lemma p1cecIn_eq_zero (hβ : IsCutoff β) {w : ℂ} (hw : ‖w‖ ≤ Real.exp (-(2 * Real.pi))) :
    p1cecIn β w = 0 := by
  unfold p1cecIn
  split_ifs with h0
  · rfl
  · apply hβ.zero_of_ge
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 h0
    have hl : Real.log ‖w‖ ≤ -(2 * Real.pi) := by
      rw [← Real.log_exp (-(2 * Real.pi))]
      exact Real.log_le_log hpos hw
    have hπ := Real.pi_pos
    have h2 : 2 ≤ -Real.log ‖w‖ / Real.pi := by
      rw [le_div_iff₀ hπ]
      linarith
    linarith

/-- **The inner cut-off is smooth** on `ℂ`. -/
lemma contDiff_p1cecIn (hβ : IsCutoff β) : ContDiff ℝ ∞ (p1cecIn β) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 (0 : ℂ)] p1cecIn β := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-(2 * Real.pi)))] with w hw
      rw [mem_ball_zero_iff] at hw
      exact (p1cecIn_eq_zero hβ hw.le).symm
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm
  · have hev : (fun w => β (-Real.log ‖w‖ / Real.pi - 1)) =ᶠ[𝓝 w] p1cecIn β := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw] with w' hw'
      exact (p1cecIn_of_ne hw').symm
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
    have hl : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) w :=
      (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hw)).comp w (contDiffAt_norm ℝ hw)
    exact hβ.smooth.contDiffAt.comp w ((hl.neg.div_const _).sub contDiffAt_const)

lemma continuous_p1cecIn (hβ : IsCutoff β) : Continuous (p1cecIn β) :=
  (contDiff_p1cecIn hβ).continuous

end Inner

/-! ## 2. The components of the chain -/

section Comp

/-- The inverse of the extended chart at a point of a component is read on that component. -/
theorem p1cec_extChartAt_symm_comp : ∀ (k : ℕ) (v : Fin (k + 1)) (z : S2),
    ⇑(extChartAt 𝓘(ℝ, E2) (NTSph.comp k v z)).symm =
      NTSph.comp k v ∘ (extChartAt 𝓘(ℝ, E2) z).symm
  | 0, _, _ => rfl
  | k + 1, v, z => by
    induction v using Fin.cases with
    | zero => exact extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := NTSph k) z
    | succ v =>
      have e := extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := NTSph k)
        (NTSph.comp k v z)
      change ⇑(extChartAt 𝓘(ℝ, E2) (Sum.inr (NTSph.comp k v z) : S2 ⊕ NTSph k)).symm = _
      rw [e, p1cec_extChartAt_symm_comp k v z]
      rfl

/-- **The disc points stay on the component of the centre.** -/
lemma p1cec_discPt_comp (v : Fin (chain3.k + 1)) (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    chain3.X.discPt (NTSph.comp chain3.k v z) ε p =
      NTSph.comp chain3.k v ((extChartAt 𝓘(ℝ, E2) z).symm
        (chain3.X.place (NTSph.comp chain3.k v z) ε p)) :=
  congrFun (p1cec_extChartAt_symm_comp chain3.k v z) _

lemma p1cec_fin3 (v : Fin (chain3.k + 1)) : v = 0 ∨ v = 1 ∨ v = 2 := by
  revert v; decide

lemma p1cec_ghost_not_main {v : Fin (chain3.k + 1)} (hv : v ≠ 0) : v ∉ ntCentre3.main := by
  rw [ntCentre3_main, Finset.mem_singleton]; exact hv

lemma p1cec_fold_ghost {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    ntCentre3.fold (NTSph.comp chain3.k v z) = pt 2 :=
  ntCentre3.fold_ghost (p1cec_ghost_not_main hv) z

/-- **The point of `y` on the component `v`**, `-e₂` if `y` is on another component. -/
def p1cecG (v : Fin (chain3.k + 1)) (y : chain3.X.S) : S2 :=
  if (NTSph.proj chain3.k y).1 = v then (NTSph.proj chain3.k y).2 else -pt 2

lemma p1cecG_comp (v v' : Fin (chain3.k + 1)) (z : S2) :
    p1cecG v (NTSph.comp chain3.k v' z) = if v' = v then z else -pt 2 := by
  simp only [p1cecG, NTSph.proj_comp]

lemma p1cecG_self (v : Fin (chain3.k + 1)) (z : S2) :
    p1cecG v (NTSph.comp chain3.k v z) = z := by
  rw [p1cecG_comp, if_pos rfl]

lemma p1cecG_ne {v v' : Fin (chain3.k + 1)} (h : v' ≠ v) (z : S2) :
    p1cecG v (NTSph.comp chain3.k v' z) = -pt 2 := by
  rw [p1cecG_comp, if_neg h]

/-- **`p1cecG v` is smooth.** -/
theorem contMDiff_p1cecG (v : Fin (chain3.k + 1)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1cecG v) := by
  intro y
  obtain ⟨v', z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
  rw [NTSph.contMDiffAt_comp_iff]
  by_cases h : v' = v
  · subst h
    have e : p1cecG v' ∘ NTSph.comp chain3.k v' = id := funext fun z => p1cecG_self v' z
    rw [e]; exact contMDiffAt_id
  · have e : p1cecG v ∘ NTSph.comp chain3.k v' = fun _ => -pt 2 :=
      funext fun z => p1cecG_ne h z
    rw [e]; exact contMDiffAt_const

/-- The point `e₂` of the ghost `v ≠ 0` is a nodal point, the end of a neck. -/
lemma p1cec_exists_node_pt2 {A : SectionAtlas (E := E2) chain3.X (fun _ => (pt 2 : S2))}
    {v : Fin (chain3.k + 1)} (hv : v ≠ 0) :
    ∃ j, A.node j = NTSph.comp chain3.k v (pt 2) := by
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · exact absurd rfl hv
  · have h : s(NTSph.comp chain3.k 0 (pt 2), NTSph.comp chain3.k 1 (pt 2)) ∈ chain3.X.nodes :=
      ⟨(⟨0, by decide⟩ : Fin chain3.k), rfl⟩
    exact A.nodal_node _ h _ (Sym2.mem_mk_right _ _)
  · have h : s(NTSph.comp chain3.k 1 (-pt 2), NTSph.comp chain3.k 2 (pt 2)) ∈ chain3.X.nodes :=
      ⟨(⟨1, by decide⟩ : Fin chain3.k), rfl⟩
    exact A.nodal_node _ h _ (Sym2.mem_mk_right _ _)

end Comp

/-! ## 3. The section -/

section Sec

variable {β : ℝ → ℝ} {F : ℂ → E2} {m₁ : ℝ}

/-- The family `Φ_B(q, w) = F(w)` of the ghost `B`. -/
def p1cecPB (F : ℂ → E2) (z : ℂ × ℂ) : E2 := F z.2

/-- The family `Φ_C(q, w) = F(q w)` of the ghost `C`. -/
def p1cecPC (F : ℂ → E2) (z : ℂ × ℂ) : E2 := F (z.1 * z.2)

lemma contDiff_p1cecPB (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (p1cecPB F) :=
  hF.comp contDiff_snd

lemma contDiff_p1cecPC (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (p1cecPC F) :=
  hF.comp (contDiff_fst.mul contDiff_snd)

/-- **The reading on `B`**: `κ(σ(y)) β(log|σ(y)|/2π - m(c₁)) (F(c₁ σ(y)) - F(0))`, `0` at
`e₂`. -/
def p1cecB (β : ℝ → ℝ) (F : ℂ → E2) (m₁ : ℝ) (c₁ c₂ : ℂ) (z : S2) : E2 :=
  p1cecIn β (sig z) • etaGv β (p1cecPB F) m₁ c₁ c₂ z

/-- **The reading on `C`**: `β(log|σ(y)|/2π - m(c₂)) (F(c₁ c₂ σ(y)) - F(0))`, `0` at `e₂`. -/
def p1cecC (β : ℝ → ℝ) (F : ℂ → E2) (m₁ : ℝ) (c₁ c₂ : ℂ) (z : S2) : E2 :=
  etaGv β (p1cecPC F) m₁ c₂ c₁ z

/-- **The two-neck ghost reading** on `chain3`: `0` on `A`, `p1cecB` on `B`, `p1cecC` on
`C`. -/
def p1cecSec (β : ℝ → ℝ) (F : ℂ → E2) (m₁ : ℝ) (c₁ c₂ : ℂ) : Section E2 chain3.X :=
  fun y => p1cecB β F m₁ c₁ c₂ (p1cecG 1 y) + p1cecC β F m₁ c₁ c₂ (p1cecG 2 y)

variable {c₁ c₂ : ℂ}

lemma etaGv_neg_pt2' {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Φ : P × ℂ → E2}
    {c : ℂ} {q : P} :
    etaGv β Φ m₁ c q (-pt 2) = 0 := by
  rw [etaGv_of_ne p1ce_pt2_ne.symm, nodeSa_sig_neg_pt2, mul_zero, sub_self, smul_zero]

lemma p1cecB_neg_pt2 : p1cecB β F m₁ c₁ c₂ (-pt 2) = 0 := by
  rw [p1cecB, etaGv_neg_pt2', smul_zero]

lemma p1cecC_neg_pt2 : p1cecC β F m₁ c₁ c₂ (-pt 2) = 0 := etaGv_neg_pt2'

lemma p1cecB_pt2 : p1cecB β F m₁ c₁ c₂ (pt 2) = 0 := by
  rw [p1cecB, etaGv_pt2, smul_zero]

lemma p1cecC_pt2 : p1cecC β F m₁ c₁ c₂ (pt 2) = 0 := etaGv_pt2

lemma p1cecSec_comp0 (z : S2) : p1cecSec β F m₁ c₁ c₂ (NTSph.comp chain3.k 0 z) = 0 := by
  rw [p1cecSec, p1cecG_ne (by decide), p1cecG_ne (by decide), p1cecB_neg_pt2, p1cecC_neg_pt2,
    add_zero]

lemma p1cecSec_comp1 (z : S2) :
    p1cecSec β F m₁ c₁ c₂ (NTSph.comp chain3.k 1 z) = p1cecB β F m₁ c₁ c₂ z := by
  rw [p1cecSec, p1cecG_self, p1cecG_ne (by decide), p1cecC_neg_pt2, add_zero]

lemma p1cecSec_comp2 (z : S2) :
    p1cecSec β F m₁ c₁ c₂ (NTSph.comp chain3.k 2 z) = p1cecC β F m₁ c₁ c₂ z := by
  rw [p1cecSec, p1cecG_self, p1cecG_ne (by decide), p1cecB_neg_pt2, zero_add]

/-- **The section vanishes at `±e₂` of every component**, in particular at the nodal points. -/
lemma p1cecSec_signPt (v : Fin (chain3.k + 1)) (b : Bool) :
    p1cecSec β F m₁ c₁ c₂ (NTSph.comp chain3.k v (ntSignPt b)) = 0 := by
  have hb : ntSignPt b = pt 2 ∨ ntSignPt b = -pt 2 := by cases b <;> simp [ntSignPt]
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · exact p1cecSec_comp0 _
  · rw [p1cecSec_comp1]
    rcases hb with h | h <;> rw [h]
    exacts [p1cecB_pt2, p1cecB_neg_pt2]
  · rw [p1cecSec_comp2]
    rcases hb with h | h <;> rw [h]
    exacts [p1cecC_pt2, p1cecC_neg_pt2]

lemma p1cecSec_nodal {x : chain3.X.S} (hx : x ∈ chain3.X.nodalPts) :
    p1cecSec β F m₁ c₁ c₂ x = 0 := by
  obtain ⟨vb, rfl⟩ := chain3.exists_endPt_of_nodal hx
  exact p1cecSec_signPt vb.1 vb.2

/-- **Matching values at the nodes** (all `0`). -/
theorem isMatchingSection_p1cecSec : IsMatchingSection chain3.X (p1cecSec β F m₁ c₁ c₂) := by
  intro x y hxy
  rw [p1cecSec_nodal ⟨_, hxy, Sym2.mem_mk_left x y⟩, p1cecSec_nodal ⟨_, hxy, Sym2.mem_mk_right x y⟩]

lemma continuous_p1cecB (hβ : IsCutoff β) (hF : Continuous F) :
    Continuous (p1cecB β F m₁ c₁ c₂) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have hΦ : Continuous (p1cecPB F) := hF.comp continuous_snd
  by_cases hz₀ : z₀ = pt 2
  · subst hz₀
    refine (continuousAt_const (y := (0 : E2))).congr ?_
    filter_upwards [etaGv_zero_near (Φ := p1cecPB F) (m₁ := m₁) (c := c₁) (q := c₂) hβ] with z hz
    rw [p1cecB, hz, smul_zero]
  · have hs : z₀ ∈ sig.source := (mem_sig_source_iff _).2 hz₀
    exact (((continuous_p1cecIn hβ).continuousAt.comp (sig.continuousAt hs)).smul
      (continuous_etaGv hβ hΦ).continuousAt)

lemma continuous_p1cecC (hβ : IsCutoff β) (hF : Continuous F) :
    Continuous (p1cecC β F m₁ c₁ c₂) :=
  continuous_etaGv hβ (hF.comp (continuous_fst.mul continuous_snd))

/-- **The two-neck ghost reading is a continuous section along `ntCentre3`.** -/
theorem isContSection_p1cecSec (hβ : IsCutoff β) (hF : Continuous F) :
    IsContSection ntCentre3.fold (p1cecSec β F m₁ c₁ c₂) := by
  intro x
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
  have hemb := NTSph.isOpenEmbedding_comp chain3.k v
  rw [← hemb.isInducing.continuousAt_iff' (hemb.isOpen_range.mem_nhds (mem_range_self z))]
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · refine (continuousAt_const (y := (0 : E2))).congr (Eventually.of_forall fun z' => ?_)
    change (0 : E2) = tangentCoordChange 𝓘(ℝ, E2) _ _ _
      (p1cecSec β F m₁ c₁ c₂ (NTSph.comp chain3.k 0 z'))
    rw [p1cecSec_comp0, map_zero]
  · refine (continuous_p1cecB (m₁ := m₁) (c₁ := c₁) (c₂ := c₂) hβ hF).continuousAt.congr
      (Eventually.of_forall fun z' => ?_)
    change _ = tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold (NTSph.comp chain3.k 1 z'))
      (ntCentre3.fold (NTSph.comp chain3.k 1 z)) (ntCentre3.fold (NTSph.comp chain3.k 1 z'))
      (p1cecSec β F m₁ c₁ c₂ (NTSph.comp chain3.k 1 z'))
    rw [p1cec_fold_ghost (by decide), p1cec_fold_ghost (by decide), p1cecSec_comp1,
      tangentCoordChange_self (mem_extChartAt_source _)]
  · refine (continuous_p1cecC (m₁ := m₁) (c₁ := c₁) (c₂ := c₂) hβ hF).continuousAt.congr
      (Eventually.of_forall fun z' => ?_)
    change _ = tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold (NTSph.comp chain3.k 2 z'))
      (ntCentre3.fold (NTSph.comp chain3.k 2 z)) (ntCentre3.fold (NTSph.comp chain3.k 2 z'))
      (p1cecSec β F m₁ c₁ c₂ (NTSph.comp chain3.k 2 z'))
    rw [p1cec_fold_ghost (by decide), p1cec_fold_ghost (by decide), p1cecSec_comp2,
      tangentCoordChange_self (mem_extChartAt_source _)]

/-- **The section vanishes on the main sphere**, in particular at the stabilization points of
a chart. -/
theorem p1cecSec_sigma (C : NTChart chain3 ntCentre3) (l : Fin C.s) :
    p1cecSec β F m₁ c₁ c₂ (C.σ l) = 0 := by
  have h := C.hσmain l
  rw [ntCentre3_main, Finset.mem_singleton] at h
  rw [← NTSph.comp_proj chain3.k (C.σ l), h]
  exact p1cecSec_comp0 _

end Sec

/-! ## 4. The depth of the cut-offs -/

section Rad

/-- **The depth `m₁` of the cut-offs**: `m₁ ≥ 2`, and the closed discs of the ghosts of `A` lie
in `|σ| ≤ e^{2π(m₁ - 1)}`. -/
structure P1cecRad (A : SectionAtlas (E := E2) chain3.X (fun _ => (pt 2 : S2))) (m₁ : ℝ) :
    Prop where
  two_le : 2 ≤ m₁
  disc : ∀ i, ∀ p ∈ closedDisc, ∀ (v : Fin (chain3.k + 1)) (y : S2), v ≠ 0 →
    chain3.X.discPt (A.center i) (A.ε i) p = NTSph.comp chain3.k v y →
      ‖sig y‖ ≤ Real.exp (2 * Real.pi * (m₁ - 1))

variable {A : SectionAtlas (E := E2) chain3.X (fun _ => (pt 2 : S2))}

/-- On the closed discs of an atlas with gluing charts the disc points of a ghost avoid its
point `e₂`. -/
lemma p1cec_discPt_ne (hG : NTGlueCharts A) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    {v : Fin (chain3.k + 1)} (hv : v ≠ 0) {y : S2}
    (hy : chain3.X.discPt (A.center i) (A.ε i) p = NTSph.comp chain3.k v y) : y ≠ pt 2 := by
  rintro rfl
  obtain ⟨j, hj⟩ := p1cec_exists_node_pt2 (A := A) hv
  exact hG.avoid i p hp j (hy.trans hj.symm)

lemma p1cec_exists_discPt (i : Fin A.nd) :
    ∃ v₀ z₀, ∀ p, chain3.X.discPt (A.center i) (A.ε i) p = NTSph.comp chain3.k v₀
      ((extChartAt 𝓘(ℝ, E2) z₀).symm (chain3.X.place (A.center i) (A.ε i) p)) := by
  obtain ⟨v₀, z₀, hc⟩ := NTSph.exists_comp (k := chain3.k) (A.center i)
  refine ⟨v₀, z₀, fun p => ?_⟩
  rw [← hc]
  exact p1cec_discPt_comp v₀ z₀ _ p

/-- **Witness**: an atlas with gluing charts has a depth `m₁` of the cut-offs. -/
theorem exists_p1cecRad (hG : NTGlueCharts A) : ∃ m₁, P1cecRad A m₁ := by
  have hb : ∀ i, ∃ C : ℝ, ∀ p ∈ closedDisc, ∀ (v : Fin (chain3.k + 1)) (y : S2), v ≠ 0 →
      chain3.X.discPt (A.center i) (A.ε i) p = NTSph.comp chain3.k v y → ‖sig y‖ ≤ C := by
    intro i
    obtain ⟨v₀, z₀, hd⟩ := p1cec_exists_discPt (A := A) i
    set g : ℝ × ℝ → S2 := fun p => (extChartAt 𝓘(ℝ, E2) z₀).symm
      (chain3.X.place (A.center i) (A.ε i) p) with hgdef
    by_cases hv₀ : v₀ = 0
    · refine ⟨0, fun p _ v y hv hy => ?_⟩
      rw [hd, hv₀] at hy
      exact absurd (NTSph.comp_inj.1 hy).1.symm hv
    have hgc : Continuous g :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) z₀).comp_continuous
        (contDiff_place (X := chain3.X) _ _).continuous fun p => by
          rw [S2_target]; exact mem_univ _
    have hne : ∀ p ∈ closedDisc, g p ≠ pt 2 := fun p hp => p1cec_discPt_ne hG i hp hv₀ (hd p)
    have hcont : ContinuousOn (fun p => sig (g p)) closedDisc :=
      sig.continuousOn.comp hgc.continuousOn fun p hp => (mem_sig_source_iff _).2 (hne p hp)
    obtain ⟨C, hC⟩ := isCompact_closedDisc.exists_bound_of_continuousOn hcont
    refine ⟨C, fun p hp v y _ hy => ?_⟩
    rw [hd] at hy
    rw [← (NTSph.comp_inj.1 hy).2]
    exact hC p hp
  choose C hC using hb
  set S : ℝ := ∑ i, |C i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨max 2 (1 + Real.log (S + 1) / (2 * Real.pi)), le_max_left _ _,
    fun i p hp v y hv hy => ?_⟩
  have hπ := Real.pi_pos
  have h1 : C i ≤ S + 1 := by
    have : |C i| ≤ S := Finset.single_le_sum (f := fun i => |C i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (C i)]
  have h2 : S + 1 ≤
      Real.exp (2 * Real.pi * (max 2 (1 + Real.log (S + 1) / (2 * Real.pi)) - 1)) := by
    calc S + 1 = Real.exp (Real.log (S + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h3 : 1 + Real.log (S + 1) / (2 * Real.pi) ≤
            max 2 (1 + Real.log (S + 1) / (2 * Real.pi)) := le_max_right _ _
        have h4 : Real.log (S + 1) = 2 * Real.pi * (Real.log (S + 1) / (2 * Real.pi)) := by
          field_simp
        nlinarith
  exact (hC i p hp v y hv hy).trans (h1.trans h2)

/-- **On the closed discs of the ghosts the depth cut-off is `1`**, for `|c| ≤ 1`. -/
lemma p1cec_cw_disc {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ} (hR : P1cecRad A m₁) {c : ℂ}
    (hc : ‖c‖ ≤ 1) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    {v : Fin (chain3.k + 1)} (hv : v ≠ 0) {y : S2}
    (hy : chain3.X.discPt (A.center i) (A.ε i) p = NTSph.comp chain3.k v y) :
    etaCw β (ntM m₁ c) (sig y) = 1 := by
  have hm := ntM_ge (m₁ := m₁) hc
  have h2 := hR.two_le
  by_cases h0 : sig y = 0
  · rw [etaCw, if_pos h0]
  apply etaCw_eq_one hβ
  have hπ := Real.pi_pos
  have hl : Real.log ‖sig y‖ ≤ 2 * Real.pi * (m₁ - 1) := by
    rw [← Real.log_exp (2 * Real.pi * (m₁ - 1))]
    exact Real.log_le_log (norm_pos_iff.2 h0) (hR.disc i p hp v y hv hy)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Rad

/-! ## 5. The disc blocks -/

section Disc

variable {A : SectionAtlas (E := E2) chain3.X (fun _ => (pt 2 : S2))}
  {β : ℝ → ℝ} {F : ℂ → E2} {m₁ : ℝ}

variable (A) in
/-- The point of the ghost `v` read by the disc `i`: the disc point on `v`, `-e₂` otherwise. -/
def p1cecH (v : Fin (chain3.k + 1)) (i : Fin A.nd) (p : ℝ × ℝ) : S2 :=
  p1cecG v (chain3.X.discPt (A.center i) (A.ε i) p)

lemma contMDiff_p1cecH (v : Fin (chain3.k + 1)) (i : Fin A.nd) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (p1cecH A v i) :=
  (contMDiff_p1cecG v).comp (contMDiff_discPt chain3.chartsOnto _ _)

lemma p1cecH_ne (hG : NTGlueCharts A) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (i : Fin A.nd)
    {p : ℝ × ℝ} (hp : p ∈ closedDisc) : p1cecH A v i p ≠ pt 2 := by
  obtain ⟨v', z, hz⟩ := NTSph.exists_comp (k := chain3.k)
    (chain3.X.discPt (A.center i) (A.ε i) p)
  unfold p1cecH
  rw [← hz, p1cecG_comp]
  split_ifs with h
  · subst h
    exact p1cec_discPt_ne hG i hp hv hz.symm
  · exact p1ce_pt2_ne.symm

variable (A) in
/-- **The disc block function** of the two-neck reading on the disc `i`, `z = (c₁, c₂)`:
`p ↦ β(p) e_k*(κ(σ(ŷ_B)) (F(c₁ σ(ŷ_B)) - F(0)) + (F(c₁ c₂ σ(ŷ_C)) - F(0)))`. -/
def p1cecDF (β : ℝ → ℝ) (F : ℂ → E2) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (z : ℂ × ℂ) (p : ℝ × ℝ) : ℝ :=
  discCut p * crd (E := E2) k
    (p1cecIn β (sig (p1cecH A 1 i p)) • (F (z.1 * sig (p1cecH A 1 i p)) - F 0) +
      (F (z.1 * (z.2 * sig (p1cecH A 2 i p))) - F 0))

/-- **The disc block function is jointly smooth** in `(c₁, c₂, p)`. -/
theorem contDiff_p1cecDF_joint (hG : NTGlueCharts A) (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F)
    (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ fun w : (ℂ × ℂ) × (ℝ × ℝ) => p1cecDF A β F i k w.1 w.2 := by
  set U : Set (ℝ × ℝ) := {p | p1cecH A 1 i p ≠ pt 2 ∧ p1cecH A 2 i p ≠ pt 2} with hU
  have hUo : IsOpen U :=
    (isOpen_ne_fun (contMDiff_p1cecH 1 i).continuous continuous_const).inter
      (isOpen_ne_fun (contMDiff_p1cecH 2 i).continuous continuous_const)
  have hKU : closedDisc ⊆ U := fun p hp =>
    ⟨p1cecH_ne hG (by decide) i hp, p1cecH_ne hG (by decide) i hp⟩
  have hsig : ∀ v : Fin (chain3.k + 1), ∀ p, p1cecH A v i p ≠ pt 2 →
      ContDiffAt ℝ ∞ (fun p => sig (p1cecH A v i p)) p := fun v p hp =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_holChart 1 (by norm_num)
      ((mem_sig_source_iff _).2 hp)).comp p (contMDiff_p1cecH v i).contMDiffAt)
  have hcrd : ContDiff ℝ ∞ fun v : E2 => crd (E := E2) k v :=
    (LinearMap.toContinuousLinearMap (crd (E := E2) k)).contDiff
  have hf : ContDiffOn ℝ ∞ (fun w : (ℂ × ℂ) × (ℝ × ℝ) => crd (E := E2) k
      (p1cecIn β (sig (p1cecH A 1 i w.2)) • (F (w.1.1 * sig (p1cecH A 1 i w.2)) - F 0) +
        (F (w.1.1 * (w.1.2 * sig (p1cecH A 2 i w.2))) - F 0))) (univ ×ˢ U) := by
    intro w hw
    refine ContDiffAt.contDiffWithinAt ?_
    have s1 : ContDiffAt ℝ ∞ (fun w : (ℂ × ℂ) × (ℝ × ℝ) => sig (p1cecH A 1 i w.2)) w :=
      (hsig 1 w.2 hw.2.1).comp w contDiffAt_snd
    have s2 : ContDiffAt ℝ ∞ (fun w : (ℂ × ℂ) × (ℝ × ℝ) => sig (p1cecH A 2 i w.2)) w :=
      (hsig 2 w.2 hw.2.2).comp w contDiffAt_snd
    have c1 : ContDiffAt ℝ ∞ (fun w : (ℂ × ℂ) × (ℝ × ℝ) => w.1.1) w :=
      (contDiff_fst.comp contDiff_fst).contDiffAt
    have c2 : ContDiffAt ℝ ∞ (fun w : (ℂ × ℂ) × (ℝ × ℝ) => w.1.2) w :=
      (contDiff_snd.comp contDiff_fst).contDiffAt
    have hB : ContDiffAt ℝ ∞ (fun w : (ℂ × ℂ) × (ℝ × ℝ) => p1cecIn β (sig (p1cecH A 1 i w.2)) •
        (F (w.1.1 * sig (p1cecH A 1 i w.2)) - F 0)) w :=
      ((contDiff_p1cecIn hβ).contDiffAt.comp w s1).smul
        ((hF.contDiffAt.comp w (c1.mul s1)).sub contDiffAt_const)
    have hC : ContDiffAt ℝ ∞ (fun w : (ℂ × ℂ) × (ℝ × ℝ) =>
        F (w.1.1 * (w.1.2 * sig (p1cecH A 2 i w.2))) - F 0) w :=
      (hF.contDiffAt.comp w (c1.mul (c2.mul s2))).sub contDiffAt_const
    exact hcrd.contDiffAt.comp w (hB.add hC)
  exact p1ce_contDiff_mul_of_closed (c := fun w : (ℂ × ℂ) × (ℝ × ℝ) => discCut w.2)
    (K := univ ×ˢ closedDisc) (U := univ ×ˢ U) (contDiff_discCut.comp contDiff_snd)
    (fun w hw => discCut_eq_zero fun h => hw ⟨mem_univ _, h⟩)
    (isClosed_univ.prod isCompact_closedDisc.isClosed) (isOpen_univ.prod hUo)
    (prod_mono subset_rfl hKU) hf

theorem contDiff_p1cecDF (hG : NTGlueCharts A) (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F)
    (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (z : ℂ × ℂ) :
    ContDiff ℝ ∞ (p1cecDF A β F i k z) := by
  have h : ContDiff ℝ ∞ ((fun w : (ℂ × ℂ) × (ℝ × ℝ) => p1cecDF A β F i k w.1 w.2) ∘
      fun p : ℝ × ℝ => (z, p)) :=
    (contDiff_p1cecDF_joint hG hβ hF i k).comp ((contDiff_const (c := z)).prodMk contDiff_id)
  exact h

lemma tsupport_p1cecDF (β : ℝ → ℝ) (F : ℂ → E2) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (z : ℂ × ℂ) : tsupport (p1cecDF A β F i k z) ⊆ closedDisc :=
  (tsupport_mul_subset_left (f := discCut)).trans tsupport_discCut

lemma p1cecDF_c_zero (β : ℝ → ℝ) (F : ℂ → E2) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (c₂ : ℂ) : p1cecDF A β F i k (0, c₂) = 0 := by
  funext p; simp [p1cecDF]

/-- **The disc representatives of the two-neck reading** in the atlas at the centre are the disc
block functions, for `|c₁|, |c₂| ≤ 1`. -/
theorem discRep_p1cecSec (C : NTChart chain3 ntCentre3) (hβ : IsCutoff β)
    (hR : P1cecRad C.A m₁) {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) (i : Fin C.A.nd)
    (k : Fin (Module.finrank ℝ E2)) :
    discRep C.ntAtlas i k (p1cecSec β F m₁ c₁ c₂) = p1cecDF C.A β F i k (c₁, c₂) := by
  funext p
  change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
      (ntCentre3.fold (chain3.X.discPt (C.A.center i) (C.A.ε i) p)) (ntCentre3.fold (C.A.center i))
      (ntCentre3.fold (chain3.X.discPt (C.A.center i) (C.A.ε i) p))
      (p1cecSec β F m₁ c₁ c₂ (chain3.X.discPt (C.A.center i) (C.A.ε i) p))) = _
  by_cases hp0 : discCut p = 0
  · rw [p1cecDF, hp0, zero_mul, zero_mul]
  have hp : p ∈ closedDisc := tsupport_discCut (subset_tsupport _ hp0)
  obtain ⟨v₀, z₀, hc⟩ := NTSph.exists_comp (k := chain3.k) (C.A.center i)
  have hd : chain3.X.discPt (C.A.center i) (C.A.ε i) p = NTSph.comp chain3.k v₀
      ((extChartAt 𝓘(ℝ, E2) z₀).symm (chain3.X.place (C.A.center i) (C.A.ε i) p)) := by
    rw [← hc]; exact p1cec_discPt_comp v₀ z₀ _ p
  set w := (extChartAt 𝓘(ℝ, E2) z₀).symm (chain3.X.place (C.A.center i) (C.A.ε i) p)
  have hH : ∀ v, p1cecH C.A v i p = if v₀ = v then w else -pt 2 := fun v => by
    rw [p1cecH, hd, p1cecG_comp]
  rw [p1cecDF, hH 1, hH 2]
  rcases p1cec_fin3 v₀ with rfl | rfl | rfl
  · rw [if_neg (by decide), if_neg (by decide), hd, p1cecSec_comp0, map_zero, nodeSa_sig_neg_pt2]
    simp
  · have hw : w ≠ pt 2 := p1cec_discPt_ne C.hG i hp (by decide) hd
    rw [if_pos rfl, if_neg (by decide), hd, ← hc, p1cec_fold_ghost (by decide),
      p1cec_fold_ghost (by decide), tangentCoordChange_self (mem_extChartAt_source _),
      p1cecSec_comp1, p1cecB, etaGv_of_ne hw, p1cec_cw_disc hβ hR hc₁ i hp (by decide) hd,
      one_smul, nodeSa_sig_neg_pt2, mul_zero, mul_zero, sub_self, add_zero]
    rfl
  · have hw : w ≠ pt 2 := p1cec_discPt_ne C.hG i hp (by decide) hd
    rw [if_neg (by decide), if_pos rfl, hd, ← hc, p1cec_fold_ghost (by decide),
      p1cec_fold_ghost (by decide), tangentCoordChange_self (mem_extChartAt_source _),
      p1cecSec_comp2, p1cecC, etaGv_of_ne hw, p1cec_cw_disc hβ hR hc₂ i hp (by decide) hd,
      one_smul, nodeSa_sig_neg_pt2, mul_zero, sub_self, smul_zero, zero_add]
    simp only [p1cecPC, mul_zero]

end Disc

/-! ## 6. The neck blocks -/

section Neck

/-- **The nodal points of `chain3`**: `e₂ ∈ A`, `e₂ ∈ B`, `-e₂ ∈ B`, `e₂ ∈ C`. -/
lemma p1cec_node_cases {u : chain3.X.S → S2} (A : SectionAtlas (E := E2) chain3.X u)
    (j : Fin A.nn) :
    A.node j = NTSph.comp chain3.k 0 (pt 2) ∨ A.node j = NTSph.comp chain3.k 1 (pt 2) ∨
      A.node j = NTSph.comp chain3.k 1 (-pt 2) ∨ A.node j = NTSph.comp chain3.k 2 (pt 2) := by
  obtain ⟨q, hq, hj⟩ := A.node_nodal j
  rw [chain3_nodes] at hq
  rcases hq with rfl | hq
  · rcases Sym2.mem_iff.1 hj with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain rfl : q = _ := hq
    rcases Sym2.mem_iff.1 hj with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

variable {β : ℝ → ℝ} {F : ℂ → E2} {m₁ : ℝ} (C : NTChart chain3 ntCentre3)

lemma p1cec_neckRep_eq (η : Section E2 chain3.X) (j : Fin C.A.nn)
    (k : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    neckRep C.ntAtlas j k η x = Real.smoothTransition x.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (ntCentre3.fold (chain3.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2)))
      (ntCentre3.fold (C.A.node j))
      (ntCentre3.fold (chain3.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2)))
      (η (chain3.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2)))) - crd k (η (C.A.node j))) := rfl

/-- **At the nodal point of `A` the neck block is `0`.** -/
theorem neckRep_p1cecSec_zero {c₁ c₂ : ℂ} {j : Fin C.A.nn}
    (hj : C.A.node j = NTSph.comp chain3.k 0 (pt 2)) (k : Fin (Module.finrank ℝ E2)) :
    neckRep C.ntAtlas j k (p1cecSec β F m₁ c₁ c₂) = 0 := by
  funext x
  have hy : chain3.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2) =
      NTSph.comp chain3.k 0 (nodeU_chart.symm (expPolar (x.1 + C.A.s0 j, x.2))) :=
    ntoc_polar_eq C.hA j (vb := (0, true)) hj _
  rw [p1cec_neckRep_eq, hy, hj, p1cecSec_comp0, p1cecSec_comp0, map_zero, map_zero, sub_zero,
    mul_zero]
  rfl

/-- **At the nodal point `-e₂` of `B` the neck block is `0`**: the inner cut-off vanishes on the
whole neck. -/
theorem neckRep_p1cecSec_zero' (hβ : IsCutoff β) {c₁ c₂ : ℂ} {j : Fin C.A.nn}
    (hj : C.A.node j = NTSph.comp chain3.k 1 (-pt 2)) (k : Fin (Module.finrank ℝ E2)) :
    neckRep C.ntAtlas j k (p1cecSec β F m₁ c₁ c₂) = 0 := by
  funext x
  set w := expPolar (x.1 + C.A.s0 j, x.2) with hwdef
  have hy : chain3.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2) =
      NTSph.comp chain3.k 1 (sig.symm w) :=
    ntoc_polar_eq C.hA j (vb := (1, false)) hj _
  rw [p1cec_neckRep_eq, hy, hj, p1cecSec_comp1, p1cecSec_comp1, p1cecB_neg_pt2, map_zero,
    sub_zero]
  by_cases hx : x.1 < 0
  · rw [Real.smoothTransition.zero_of_nonpos hx.le, zero_mul]; rfl
  rw [not_lt] at hx
  have hs := C.hs0 j
  have hn : ‖sig (sig.symm w)‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [sig_sig_symm, hwdef, norm_expPolar]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  rw [p1cecB, p1cecIn_eq_zero hβ hn, zero_smul, map_zero, map_zero, mul_zero]
  rfl

/-- **The neck block at the nodal point `e₂` of `B`** is the neck tail
`ntTail β (m(c₁) - s₀) (c₁ e^{2πs₀}) (e_k* ∘ F)`. -/
theorem neckRep_p1cecSec_B (hβ : IsCutoff β) (c₁ c₂ : ℂ) {j : Fin C.A.nn}
    (hj : C.A.node j = NTSph.comp chain3.k 1 (pt 2)) (k : Fin (Module.finrank ℝ E2)) :
    neckRep C.ntAtlas j k (p1cecSec β F m₁ c₁ c₂) =
      ntTail β (ntM m₁ c₁ - C.A.s0 j) (c₁ * (Real.exp (2 * Real.pi * C.A.s0 j) : ℂ))
        (fun w => crd (E := E2) k (p1cecPB F (c₂, w))) := by
  funext x
  set w := expPolar (x.1 + C.A.s0 j, x.2) with hwdef
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hy : chain3.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2) =
      NTSph.comp chain3.k 1 (nodeU_chart.symm w) :=
    ntoc_polar_eq C.hA j (vb := (1, true)) hj _
  rw [p1cec_neckRep_eq, hy, hj, p1cecSec_comp1, p1cecSec_comp1, p1cecB_pt2, map_zero, sub_zero,
    p1cec_fold_ghost (by decide), p1cec_fold_ghost (by decide),
    tangentCoordChange_self (mem_extChartAt_source _)]
  by_cases hx : x.1 < 0
  · rw [Real.smoothTransition.zero_of_nonpos hx.le, zero_mul, ntTail, ntTailCut_of_neg _ hx,
      mul_zero]
  rw [not_lt] at hx
  have hs := C.hs0 j
  have hn : 1 ≤ ‖sig (nodeU_chart.symm w)‖ := by
    rw [p1ce_sig_chi_symm hw, norm_inv, hwdef, norm_expPolar]
    exact one_le_inv₀ (Real.exp_pos _) |>.2 (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))
  rw [p1cecB, p1cecIn_eq_one hβ hn, one_smul, etaGv_of_ne (p1ce_chi_symm_ne hw),
    p1ce_sig_chi_symm hw, etaCw_of_ne (inv_ne_zero hw), norm_inv, Real.log_inv, hwdef,
    norm_expPolar, Real.log_exp, p1ce_expPolar_inv]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hb : -(-2 * Real.pi * (x.1 + C.A.s0 j)) / (2 * Real.pi) - ntM m₁ c₁ =
      x.1 - (ntM m₁ c₁ - C.A.s0 j) := by
    field_simp; ring
  rw [hb, ntTail, ntTailCut, ntE, map_smul, map_sub, smul_eq_mul, ← mul_assoc]
  simp only [mul_assoc]
  ring

/-- **The neck block at the nodal point `e₂` of `C`** is the neck tail
`ntTail β (m(c₂) - s₀) (c₂ e^{2πs₀}) (e_k* ∘ F(c₁ ·))`. -/
theorem neckRep_p1cecSec_C (c₁ c₂ : ℂ) {j : Fin C.A.nn}
    (hj : C.A.node j = NTSph.comp chain3.k 2 (pt 2)) (k : Fin (Module.finrank ℝ E2)) :
    neckRep C.ntAtlas j k (p1cecSec β F m₁ c₁ c₂) =
      ntTail β (ntM m₁ c₂ - C.A.s0 j) (c₂ * (Real.exp (2 * Real.pi * C.A.s0 j) : ℂ))
        (fun w => crd (E := E2) k (p1cecPC F (c₁, w))) := by
  funext x
  set w := expPolar (x.1 + C.A.s0 j, x.2) with hwdef
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hy : chain3.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2) =
      NTSph.comp chain3.k 2 (nodeU_chart.symm w) :=
    ntoc_polar_eq C.hA j (vb := (2, true)) hj _
  rw [p1cec_neckRep_eq, hy, hj, p1cecSec_comp2, p1cecSec_comp2, p1cecC_pt2, map_zero, sub_zero,
    p1cec_fold_ghost (by decide), p1cec_fold_ghost (by decide),
    tangentCoordChange_self (mem_extChartAt_source _)]
  rw [p1cecC, etaGv_of_ne (p1ce_chi_symm_ne hw),
    p1ce_sig_chi_symm hw, etaCw_of_ne (inv_ne_zero hw), norm_inv, Real.log_inv, hwdef,
    norm_expPolar, Real.log_exp, p1ce_expPolar_inv]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hb : -(-2 * Real.pi * (x.1 + C.A.s0 j)) / (2 * Real.pi) - ntM m₁ c₂ =
      x.1 - (ntM m₁ c₂ - C.A.s0 j) := by
    field_simp; ring
  rw [hb, ntTail, ntTailCut, ntE, map_smul, map_sub, smul_eq_mul, ← mul_assoc]
  simp only [mul_assoc]
  ring

end Neck

/-! ## 7. The tuple of blocks -/

section Tuple

variable {β : ℝ → ℝ} {F : ℂ → E2} (C : NTChart chain3 ntCentre3)

lemma p1cec_comp_ne {v v' : Fin (chain3.k + 1)} (h : v ≠ v') (z z' : S2) :
    NTSph.comp chain3.k v z ≠ NTSph.comp chain3.k v' z' := fun e => h (NTSph.comp_inj.1 e).1

lemma p1cec_comp_ne' (v : Fin (chain3.k + 1)) : NTSph.comp chain3.k v (-pt 2) ≠
    NTSph.comp chain3.k v (pt 2) := fun e => p1ce_pt2_ne (NTSph.comp_inj.1 e).2.symm

open Classical in
/-- **The tuple of blocks of the two-neck reading**: the disc blocks `p1cecDF`; at the nodal
point `e₂` of `B` the constant `0` with the neck tail of `F`, at the nodal point `e₂` of `C` the
constant `0` with the neck tail of `F(c₁ ·)`, and `0` at the other two nodal points. -/
def p1cecBlk (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F) (m₁ : ℝ) (c₁ c₂ : ℂ) :
    (blocks C.A C.δ C.h0 C.hmono) 0 :=
  (fun ik => toHdisc (contDiff_p1cecDF C.hG hβ hF ik.1 ik.2 (c₁, c₂))
      (tsupport_p1cecDF β F ik.1 ik.2 (c₁, c₂)) (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0),
    fun jk => (0, if C.A.node jk.1 = NTSph.comp chain3.k 1 (pt 2) then
      ntTailH (Neck.δ_nonneg C.δ C.h0 C.hmono 0) hβ
        (contDiff_slice (contDiff_crdΦ (contDiff_p1cecPB hF) jk.2) c₂)
        (ntM m₁ c₁ - C.A.s0 jk.1) (c₁ * (Real.exp (2 * Real.pi * C.A.s0 jk.1) : ℂ))
      else if C.A.node jk.1 = NTSph.comp chain3.k 2 (pt 2) then
      ntTailH (Neck.δ_nonneg C.δ C.h0 C.hmono 0) hβ
        (contDiff_slice (contDiff_crdΦ (contDiff_p1cecPC hF) jk.2) c₁)
        (ntM m₁ c₂ - C.A.s0 jk.1) (c₂ * (Real.exp (2 * Real.pi * C.A.s0 jk.1) : ℂ))
      else 0))

variable {C}

lemma p1cecBlk_neck_B (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F) (m₁ : ℝ) (c₁ c₂ : ℂ)
    {j : Fin C.A.nn} (hj : C.A.node j = NTSph.comp chain3.k 1 (pt 2))
    (k : Fin (Module.finrank ℝ E2)) :
    ((p1cecBlk C hβ hF m₁ c₁ c₂).2 (j, k)).2 =
      ntTailH (Neck.δ_nonneg C.δ C.h0 C.hmono 0) hβ
        (contDiff_slice (contDiff_crdΦ (contDiff_p1cecPB hF) k) c₂)
        (ntM m₁ c₁ - C.A.s0 j) (c₁ * (Real.exp (2 * Real.pi * C.A.s0 j) : ℂ)) :=
  if_pos hj

lemma p1cecBlk_neck_C (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F) (m₁ : ℝ) (c₁ c₂ : ℂ)
    {j : Fin C.A.nn} (hj : C.A.node j = NTSph.comp chain3.k 2 (pt 2))
    (k : Fin (Module.finrank ℝ E2)) :
    ((p1cecBlk C hβ hF m₁ c₁ c₂).2 (j, k)).2 =
      ntTailH (Neck.δ_nonneg C.δ C.h0 C.hmono 0) hβ
        (contDiff_slice (contDiff_crdΦ (contDiff_p1cecPC hF) k) c₁)
        (ntM m₁ c₂ - C.A.s0 j) (c₂ * (Real.exp (2 * Real.pi * C.A.s0 j) : ℂ)) := by
  refine (if_neg ?_).trans (if_pos hj)
  rw [hj]; exact p1cec_comp_ne (by decide) _ _

lemma p1cecBlk_neck_zero (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F) (m₁ : ℝ) (c₁ c₂ : ℂ)
    {j : Fin C.A.nn} (h1 : C.A.node j ≠ NTSph.comp chain3.k 1 (pt 2))
    (h2 : C.A.node j ≠ NTSph.comp chain3.k 2 (pt 2)) (k : Fin (Module.finrank ℝ E2)) :
    ((p1cecBlk C hβ hF m₁ c₁ c₂).2 (j, k)).2 = 0 :=
  (if_neg h1).trans (if_neg h2)

/-- **`p1cecBlk c₁ c₂` represents the two-neck reading** in the atlas of the chart, for
`|c₁|, |c₂| ≤ 1`. -/
theorem isRep_p1cecBlk (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F) {m₁ : ℝ} (hR : P1cecRad C.A m₁)
    {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) :
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1cecSec β F m₁ c₁ c₂) (p1cecBlk C hβ hF m₁ c₁ c₂) := by
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · rw [discRep_p1cecSec C hβ hR hc₁ hc₂ i k]
    exact val_toHdisc (contDiff_p1cecDF C.hG hβ hF i k (c₁, c₂))
      (tsupport_p1cecDF β F i k (c₁, c₂)) (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
  · change (0 : ℝ) = crd k (p1cecSec β F m₁ c₁ c₂ (C.A.node j))
    rw [p1cecSec_nodal (C.node_nodal j), map_zero]
  · rcases p1cec_node_cases C.A j with hj | hj | hj | hj
    · rw [neckRep_p1cecSec_zero C hj k]
      have e : (neckBlock (A := C.ntAtlas) (p1cecBlk C hβ hF m₁ c₁ c₂) j k).2 = 0 :=
        p1cecBlk_neck_zero hβ hF m₁ c₁ c₂ (by rw [hj]; exact p1cec_comp_ne (by decide) _ _)
          (by rw [hj]; exact p1cec_comp_ne (by decide) _ _) k
      rw [e]
      exact val_zero_ae
    · rw [neckRep_p1cecSec_B C hβ c₁ c₂ hj k]
      have e := p1cecBlk_neck_B hβ hF m₁ c₁ c₂ hj k
      change (neckBlock (A := C.ntAtlas) (p1cecBlk C hβ hF m₁ c₁ c₂) j k).2 = _ at e
      rw [e]
      exact val_toH_ae _ _
    · rw [neckRep_p1cecSec_zero' C hβ hj k]
      have e : (neckBlock (A := C.ntAtlas) (p1cecBlk C hβ hF m₁ c₁ c₂) j k).2 = 0 :=
        p1cecBlk_neck_zero hβ hF m₁ c₁ c₂ (by rw [hj]; exact p1cec_comp_ne' 1)
          (by rw [hj]; exact p1cec_comp_ne (by decide) _ _) k
      rw [e]
      exact val_zero_ae
    · rw [neckRep_p1cecSec_C C c₁ c₂ hj k]
      have e := p1cecBlk_neck_C hβ hF m₁ c₁ c₂ hj k
      change (neckBlock (A := C.ntAtlas) (p1cecBlk C hβ hF m₁ c₁ c₂) j k).2 = _ at e
      rw [e]
      exact val_toH_ae _ _

/-- **`p1cecBlk c₁ c₂` lies in `E_c`**, for `|c₁|, |c₂| ≤ 1`. -/
theorem p1cecBlk_mem (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F) {m₁ : ℝ} (hR : P1cecRad C.A m₁)
    {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) :
    p1cecBlk C hβ hF m₁ c₁ c₂ ∈ ntEu C :=
  (mem_ntEu_iff C).2 ⟨p1cecSec β F m₁ c₁ c₂, isContSection_p1cecSec hβ hF.continuous,
    isMatchingSection_p1cecSec, isRep_p1cecBlk hβ hF hR hc₁ hc₂, p1cecSec_sigma C⟩

/-- **At `(c₁, c₂) = (0, 0)` the tuple is `0`.** -/
theorem p1cecBlk_zero (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F) (m₁ : ℝ) :
    p1cecBlk C hβ hF m₁ 0 0 = 0 := by
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)
  · exact toHdisc_eq_zero (contDiff_p1cecDF C.hG hβ hF ik.1 ik.2 (0, 0))
      (tsupport_p1cecDF β F ik.1 ik.2 (0, 0)) _ _ (p1cecDF_c_zero β F ik.1 ik.2 0)
  · refine Prod.ext rfl ?_
    change ((p1cecBlk C hβ hF m₁ 0 0).2 (jk.1, jk.2)).2 = 0
    by_cases h1 : C.A.node jk.1 = NTSph.comp chain3.k 1 (pt 2)
    · rw [p1cecBlk_neck_B hβ hF m₁ 0 0 h1, zero_mul]
      exact ntTailH_zero _ hβ _ _
    by_cases h2 : C.A.node jk.1 = NTSph.comp chain3.k 2 (pt 2)
    · rw [p1cecBlk_neck_C hβ hF m₁ 0 0 h2, zero_mul]
      exact ntTailH_zero _ hβ _ _
    exact p1cecBlk_neck_zero hβ hF m₁ 0 0 h1 h2 _

/-- **The tuple of blocks is continuous** in `(c₁, c₂)` into the block space `H^{3,δ₀}`,
`c₁ = 0` and `c₂ = 0` included. -/
theorem continuous_p1cecBlk (hβ : IsCutoff β) (hF : ContDiff ℝ ∞ F) (m₁ : ℝ) :
    Continuous fun z : ℂ × ℂ => p1cecBlk C hβ hF m₁ z.1 z.2 := by
  refine continuous_blocks_iff.2 ⟨fun i k => ?_, fun j k => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z₀ => ?_
    exact continuousAt_toHdisc_param (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (F := fun z => p1cecDF C.A β F i k z) (fun z => contDiff_p1cecDF C.hG hβ hF i k z)
      (fun z => tsupport_p1cecDF β F i k z) (U := univ) univ_mem
      fun a b _ => (continuous_pD_slice (contDiff_p1cecDF_joint C.hG hβ hF i k) a b).continuousOn
  · have e0 : (fun z : ℂ × ℂ => neckBlock (p1cecBlk C hβ hF m₁ z.1 z.2) j k) =
        fun z => ((0 : ℝ), ((p1cecBlk C hβ hF m₁ z.1 z.2).2 (j, k)).2) := rfl
    rw [e0]
    refine continuous_const.prodMk ?_
    set e : ℂ := (Real.exp (2 * Real.pi * C.A.s0 j) : ℂ)
    by_cases h1 : C.A.node j = NTSph.comp chain3.k 1 (pt 2)
    · have hN := nt_cutoff_reading_continuous hβ (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (C.hδ 0)
        (contDiff_crdΦ (contDiff_p1cecPB hF) k) (m₁ - C.A.s0 j / 2)
      have hc : Continuous fun z : ℂ × ℂ => (z.1 * e, z.2) :=
        (continuous_fst.mul continuous_const).prodMk continuous_snd
      refine (hN.comp hc).congr fun z => ?_
      rw [p1cecBlk_neck_B hβ hF m₁ z.1 z.2 h1 k]
      change ntTailH _ hβ (contDiff_slice (contDiff_crdΦ (contDiff_p1cecPB hF) k) z.2)
          (ntM (m₁ - C.A.s0 j / 2) (z.1 * e)) (z.1 * e) =
        ntTailH _ hβ (contDiff_slice (contDiff_crdΦ (contDiff_p1cecPB hF) k) z.2)
          (ntM m₁ z.1 - C.A.s0 j) (z.1 * e)
      by_cases hz : z.1 = 0
      · rw [hz, zero_mul, ntTailH_zero, ntTailH_zero]
      · rw [ntM_shift hz]
    by_cases h2 : C.A.node j = NTSph.comp chain3.k 2 (pt 2)
    · have hN := nt_cutoff_reading_continuous hβ (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (C.hδ 0)
        (contDiff_crdΦ (contDiff_p1cecPC hF) k) (m₁ - C.A.s0 j / 2)
      have hc : Continuous fun z : ℂ × ℂ => (z.2 * e, z.1) :=
        (continuous_snd.mul continuous_const).prodMk continuous_fst
      refine (hN.comp hc).congr fun z => ?_
      rw [p1cecBlk_neck_C hβ hF m₁ z.1 z.2 h2 k]
      change ntTailH _ hβ (contDiff_slice (contDiff_crdΦ (contDiff_p1cecPC hF) k) z.1)
          (ntM (m₁ - C.A.s0 j / 2) (z.2 * e)) (z.2 * e) =
        ntTailH _ hβ (contDiff_slice (contDiff_crdΦ (contDiff_p1cecPC hF) k) z.1)
          (ntM m₁ z.2 - C.A.s0 j) (z.2 * e)
      by_cases hz : z.2 = 0
      · rw [hz, zero_mul, ntTailH_zero, ntTailH_zero]
      · rw [ntM_shift hz]
    have e1 : (fun z : ℂ × ℂ => ((p1cecBlk C hβ hF m₁ z.1 z.2).2 (j, k)).2) = fun _ => 0 :=
      funext fun z => p1cecBlk_neck_zero hβ hF m₁ z.1 z.2 h1 h2 k
    rw [e1]
    exact continuous_const

end Tuple

end GWMemoir

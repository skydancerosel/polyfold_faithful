import GWMemoir.NTPtdG2
import GWMemoir.NTFin
import GWMemoir.NTGlueSmEq
import GWMemoir.NTNodeTree
import GWMemoir.NTChartEx

/-!
# The filled section of a tree chart over `a ≠ 0`: the node part and the filler

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6), (4.18)
(pp. 103–116) and Propositions 4.23, 4.25 (pp. 118–121), for genus `0`, `Q = ℙ¹ = S²`,
`J = jStd`, on a chart `C : NTChart T c` on a tree of round spheres, for the filled section

  `f̃(a, x) = ntN x + Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)`   (`GWMemoir.ntFill`)

with smooth points `eⱼ` of the sections along the constant map `e₂`.

## What the filled section is over `a ≠ 0`

For `0 < |aⱼ| < r⁽ʲ⁾` the operator `T⁽ʲ⁾_{aⱼ}` is the filled operator of the node `j`
(`ntGlJ_of_ne`), and the memoir's equations (4.18) hold for it on the middle `(1, R - 1) × S¹`
of the glued neck (`ntSmMemoir_equation_4_18_glue`, `…_antiGlue`): its hat gluing is
`½ ∂̄₀ ⊕_a h` and its hat anti-gluing is `∂̄₀ ⊖_a h` (`nt_node_hat`, `nt_node_anti`).  Applied
at the node `j` to `h = eⱼ + R₂ⱼ x` (`ntPtd_G2`, `ntPtd_I2`), this gives, at every zero of
`f̃` with `aⱼ ≠ 0` (`nt_fill_zero_anti`):

  `∂̄₀ ⊖_{aⱼ}(eⱼ) + ∂̄₀ ⊖_{aⱼ}(R₂ⱼ x) = ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ)`  on `(1, R - 1) × S¹`.

The filler of `f̃` acts on the anti-glued part of `eⱼ + R₂ⱼ x`, not on that of `R₂ⱼ x` alone.

* With `e = 0` (the choice of the witnesses `ntFill_witness_sphTree2`, `nt_main_sphTree2`,
  `nt_main_chain3`) every point `(a, 0)` is a zero of `f̃` (**`ntFill_axis`**), for every tree
  and every centre.  On the chart at a ghost bubble the map of the chart over `(a, 0)` is not
  holomorphic for `a ≠ 0` (`GWMemoir.p1NMapSa_zero_dbar_ne`), so the statement
  "`f̃(a, x) = 0 ↔ ∂̄_{jStd}` of the glued map of `(a, x)` vanishes on `S_a`" does not hold for
  `e = 0` (`GWMemoir.nt_fill_glued_sphTree2`).
* With `eⱼ` the reading `χ φ ∘ c` of the centre near the node `j`, the glued part of `f̃` is
  `∂̄` of the glued map, but the filler applies `∂̄₀` to `⊖_{aⱼ}(eⱼ + R₂ⱼ x)`; at a point of the
  retract (`⊖_{aⱼ}(R₂ⱼ x) = 0`) it is `∂̄₀ ⊖_{aⱼ}(eⱼ) = -∂̄₀((1 - β_a) eⱼ⁺)`, which does not vanish
  where `β_a' ≠ 0` and `eⱼ⁺ ≠ 0`.

## Main results

* **`ntFill_axis`**: `f̃_{e = 0}(a, 0) = 0` for every `a`; `ntN_zero`: `ntN 0 = 0`;
* `ntBNode C j`: the data at the node `j` of the node model of the chart; `ntB_T_eq`:
  `T⁽ʲ⁾_a` is its filled operator for `0 < |a| < r⁽ʲ⁾`;
* **`nt_node_hat`**, **`nt_node_anti`**: (4.18) for `T⁽ʲ⁾_a` on `(1, R - 1) × S¹`;
* `nt_fill_node`: `Q₂ⱼ (f̃(a, x) − f̃(0, x)) = (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + R₂ⱼ x)` for
  `‖a‖ < ntA0 C`;
* `nt_fill_zero_node`: at a zero of `f̃` on the domain of the patching,
  `T⁽ʲ⁾_{aⱼ}(eⱼ + R₂ⱼ x) = K₂ⱼ x + T⁽ʲ⁾_0 eⱼ` (under `NTCapBall`);
* **`nt_fill_zero_anti`**: the filler equation above at a zero of `f̃`;
* `ntFill_axis_sphTree2`, `ntFill_axis_chain3`: on the charts of `nt_exists_chart_sphTree2` and
  `nt_exists_chart_chain3`, `(a, 0)` lies in `ntDom` for `‖a‖ < ntA0 C` and is a zero of the
  filled section with `e = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist isCutoff_stdCutoff Van)

section Gen

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T

/-! ## 1. The filled section on the axis `x = 0` -/

/-- **`ntN 0 = 0`**: the centre is holomorphic on every component. -/
theorem ntN_zero : ntN C hcap 0 = 0 := by
  have h := ntFin_fill_centre C hcap (fun _ => 0)
  rwa [show (0 : (parDom VV (ntEuSc C)) 0) = ((0 : VV), (0 : (ntEuSc C) 0)) from rfl,
    ntFill_zero] at h

/-- **With `e = 0` every point `(a, 0)` is a zero of the filled section.** -/
theorem ntFill_axis (a : VV) : ntFill C hcap (fun _ => 0) (a, 0) = 0 := by
  change ntN C hcap 0 + ntGl C (fun _ => 0) (a, 0) = 0
  rw [ntN_zero, ntGl_zero_right, add_zero]

/-! ## 2. The equations (4.18) at the node `j` -/

/-- **The data at the node `j` of the node model of the chart** (`T.ntSmNodeAt`). -/
abbrev ntBNode (j : Fin T.k) : NTSmNode jStd C.A C.δ C.h0 C.hmono :=
  T.ntSmNodeAt jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ j

/-- For `0 < |a| < r⁽ʲ⁾`, `T⁽ʲ⁾_a` is the filled operator of the data at the node `j`. -/
lemma ntB_T_eq (j : Fin T.k) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < (ntFiMod C j).r) :
    (TT j) a = ntSmFilledOp jStd C.δ C.h0 C.hmono (ntBNode C j) ha ha0 := by
  change ntSmGlueFam jStd C.δ C.h0 C.hmono (ntBNode C j) a = _
  exact ntSmGlueFam_of jStd C.δ C.h0 C.hmono (ntBNode C j) ⟨ha, ha0⟩

/-- **(4.18), glued part, at the node `j`**: for `0 < |a| < r⁽ʲ⁾`,
`⊕̂_a(T⁽ʲ⁾_a h) = ½ ∂̄₀ ⊕_a h` almost everywhere on `(1, R - 1) × S¹`. -/
theorem nt_node_hat (j : Fin T.k) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < (ntFiMod C j).r)
    (h : SC 0) (k : Fin (Module.finrank ℝ E2)) :
    Van (Ioo 1 (glLength a - 1)) (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a) (ntNodeX C.A j)
          (ntNodeY C.A j) 0 k ((TT j) a 0 h).1 -
        (1 / 2 : ℝ) • ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
          (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
            (ntNodeX C.A j) (ntNodeY C.A j) 0) k h.1)) := by
  rw [ntB_T_eq C j ha ha0]
  exact ntSmMemoir_equation_4_18_glue jStd C.δ C.h0 C.hmono (ntBNode C j) ha ha0 h k

/-- **(4.18), anti-glued part, at the node `j`**: for `0 < |a| < r⁽ʲ⁾`,
`⊖̂_a(T⁽ʲ⁾_a h) = ∂̄₀ ⊖_a h` almost everywhere on `(1, R - 1) × S¹`. -/
theorem nt_node_anti (j : Fin T.k) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < (ntFiMod C j).r)
    (h : SC 0) (k : Fin (Module.finrank ℝ E2)) :
    Van (Ioo 1 (glLength a - 1)) (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a) (ntNodeX C.A j)
          (ntNodeY C.A j) 0 k ((TT j) a 0 h).1 -
        ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
          (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k h.1)) := by
  rw [ntB_T_eq C j ha ha0]
  exact ntSmMemoir_equation_4_18_antiGlue jStd C.δ C.h0 C.hmono (ntBNode C j) ha ha0 h k

/-! ## 3. The node part of the filled section and its zeros -/

/-- **`Q₂ⱼ` reads the part of the gluing parameter at the node `j`**: for `‖a‖ < ntA0 C`,
`Q₂ⱼ (f̃(a, x) − f̃(0, x)) = (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + R₂ⱼ x)`. -/
theorem nt_fill_node (e : Fin T.k → SC 0) (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0}
    (hp : ‖p.1‖ < ntA0 C) :
    ntRegQ₂ C j 0 (ntFill C hcap e p - ntFill C hcap e ((0 : VV), p.2)) =
      (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) - (TT j) 0 0 (e j + ntFiDn C j 0 p.2) := by
  have e1 : ntFill C hcap e p - ntFill C hcap e ((0 : VV), p.2) = ntGl C e p := by
    rw [ntFill_zero]; change ntN C hcap p.2 + ntGl C e p - ntN C hcap p.2 = _; abel
  rw [e1]
  unfold ntGl
  rw [map_sum, Finset.sum_eq_single j (fun i _ hij => ntPtd_Q₂_glJ_of_ne C e hij hp)
    (fun h => absurd (Finset.mem_univ j) h)]
  exact ntPtd_Q₂_glJ_self C e j hp

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- **At a zero of the filled section the node operator is read off**: on the domain of the
patching and under `NTCapBall`, `f̃(a, x) = 0` gives
`T⁽ʲ⁾_{aⱼ}(eⱼ + R₂ⱼ x) = K₂ⱼ x + T⁽ʲ⁾_0 eⱼ`. -/
theorem nt_fill_zero_node (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (h0 : ntFill C hcap e p = 0) :
    (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) =
      (ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j) := by
  rw [ntPtd_I2 C hcap hb e j p hp, h0, map_zero, zero_add]

/-- **The filler at a zero of the filled section**: on the domain of the patching, under
`NTCapBall`, if `f̃(a, x) = 0` and `aⱼ ≠ 0`, then almost everywhere on `(1, R - 1) × S¹`
(`R` the gluing length of `aⱼ`)

  `∂̄₀ ⊖_{aⱼ}(eⱼ) + ∂̄₀ ⊖_{aⱼ}(R₂ⱼ x) = ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ)`.

The anti-glued part of the smooth point `eⱼ` enters on the same footing as that of `R₂ⱼ x`. -/
theorem nt_fill_zero_anti (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (h0 : ntFill C hcap e p = 0) (ha : p.1 j ≠ 0) (k : Fin (Module.finrank ℝ E2)) :
    Van (Ioo 1 (glLength (p.1 j) - 1)) (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k
          ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1 -
        (ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
            (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k (e j).1 +
          ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
            (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
            (ntFiDn C j 0 p.2).1))) := by
  have ha0 : ‖p.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm p.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have h := nt_node_anti C j ha ha0 (e j + ntFiDn C j 0 p.2) k
  have h2 := congrArg Subtype.val (nt_fill_zero_node C hcap hb e j hp h0)
  have h3 : (e j + ntFiDn C j 0 p.2).1 = (e j).1 + (ntFiDn C j 0 p.2).1 := rfl
  rw [h2, h3, map_add] at h
  exact h

end Gen

/-! ## 4. The charts at a ghost bubble and on `chain3` -/

/-- **On a chart at a ghost bubble every `(a, 0)` with `‖a‖ < ntA0 C` is a point of the domain
of the filled section and a zero of it for `e = 0`.** -/
theorem ntFill_axis_sphTree2 :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      0 < ntA0 C ∧ ∀ a : Fin sphTree2.k → ℂ, ‖a‖ < ntA0 C →
        (a, (0 : (ntEuSc C) 0)) ∈ ntDom C hcap ∧
          ntFill C hcap (fun _ => 0) (a, 0) = 0 := by
  obtain ⟨C, -, hL, -, -, -⟩ := nt_exists_chart_sphTree2
  have hcap : NTNodeDiscs ntCentre2 := ntNodeDiscs_std (T := sphTree2) {0} _
  refine ⟨C, hcap, hL, ntA0_pos C, fun a ha => ⟨⟨ha, ?_⟩, ntFill_axis C hcap a⟩⟩
  change ‖(0 : (ntEuSc C) 0)‖ < ntRad C hcap
  rw [norm_zero]; exact ntRad_pos C hcap

/-- **On a chart on `chain3` every `(a, 0)` with `‖a‖ < ntA0 C` is a point of the domain of
the filled section and a zero of it for `e = 0`.** -/
theorem ntFill_axis_chain3 :
    ∃ (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3), C.L = p1NLoc ∧
      0 < ntA0 C ∧ ∀ a : Fin chain3.k → ℂ, ‖a‖ < ntA0 C →
        (a, (0 : (ntEuSc C) 0)) ∈ ntDom C hcap ∧
          ntFill C hcap (fun _ => 0) (a, 0) = 0 := by
  obtain ⟨C, -, hL, -, -, -⟩ := nt_exists_chart_chain3
  have hcap : NTNodeDiscs ntCentre3 := ntNodeDiscs_std (T := chain3) {0} _
  refine ⟨C, hcap, hL, ntA0_pos C, fun a ha => ⟨⟨ha, ?_⟩, ntFill_axis C hcap a⟩⟩
  change ‖(0 : (ntEuSc C) 0)‖ < ntRad C hcap
  rw [norm_zero]; exact ntRad_pos C hcap

end GWMemoir

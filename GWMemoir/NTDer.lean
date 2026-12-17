import GWMemoir.NTDerDisc
import GWMemoir.NTFillFlat

/-!
# The linearization of the filled section of a tree chart at the centre is `D′`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), (4.2) (p. 102) and (4.18) (p. 116), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at a
normalized centre `c : NTCentre T` on a tree of round spheres with the data `C : NTChart T c`;
the generalization of `GWMemoir.P1NCDFill` §§1, 3 and `GWMemoir.P1NCF2` §5 from `twoSpheres` to
trees.

The section over `a = 0` is `ntN x = ntNodeLin x + ntDiscN x` (`GWMemoir.ntN`).  Its node part is
the linear operator `ntNodeLin = (Σⱼ U⁴ⱼ Q₂ⱼ) ∘ ntD`, and the derivative of the part on the
components at `0` is the component part `ntD − ntNodeLin` (`GWMemoir.ntDer_disc`); so
`D ntN(0) = ntD`.  The part of the gluing parameters is flat at `a = 0`
(`GWMemoir.ntFill_scDeriv`), so the linearization of the filled section at `(0, 0)` is
`(a, v) ↦ ntD v`.

All derivatives are on level `0`: `fderiv` of the level-`0` map, `scDeriv` on the domain
(Fréchet derivative within the domain at a point of level `1`), and `derivOpAt … 0`, its
level-`0` operator.

## Main results

* **`ntDer_fderiv_N`**, **`ntDer_scDeriv_N`**: `D ntN(0) = ntD` on level `0`;
* `ntS_zero`: `S_0 = ntNodeLin`;
* **`nt_P00`**: `P_0(0) = S_0 + D ntDiscN(0) = ntD` (`ppOp`, the form in which the index step
  uses it);
* **`ntDer_scDeriv_fill`**, **`nt_derivOpAt`**: for smooth points `eⱼ`,
  `D f̃(0, 0)(a, v) = ntD v`; `nt_derivOpAt_zero` for `e = 0`; `nt_derivOpAt_eq_zero_iff`:
  the kernel of `D f̃(0, 0)` is `ℂ^{T.k} × ker ntD`;
* `ntDer_witness_sphTree2`, `ntDer_witness_chain3`: the statements at the chart data of
  `nt_exists_chart_sphTree2` and `nt_exists_chart_chain3`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

/-! ## 1. The section over `a = 0` -/

/-- **`ntN` has the derivative `ntD` at `0`** on level `0`. -/
theorem ntDer_hasFDerivAt_N : HasFDerivAt (ntN C hcap) (ntD C 0) 0 := by
  have h := (ntNodeLin C 0).hasFDerivAt.add (ntd_differentiableAt_disc C hcap).hasFDerivAt
  rw [ntDer_fderiv_disc, add_sub_cancel] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)

/-- **`D ntN(0) = ntD`** on level `0`. -/
theorem ntDer_fderiv_N : fderiv ℝ (ntN C hcap) 0 = ntD C 0 :=
  (ntDer_hasFDerivAt_N C hcap).fderiv

/-- **The sc-derivative of `ntN` at `0`** on the ball `‖x‖ < ntRad` is `ntD`. -/
theorem ntDer_scDeriv_N :
    scDeriv {x : (ntEuSc C) 0 | ‖x‖ < ntRad C hcap} (ntN C hcap) (0 : (ntEuSc C) 1) =
      ntD C 0 := by
  have hU : IsOpen {x : (ntEuSc C) 0 | ‖x‖ < ntRad C hcap} :=
    isOpen_lt continuous_norm continuous_const
  have h0 : (0 : (ntEuSc C) 0) ∈ {x : (ntEuSc C) 0 | ‖x‖ < ntRad C hcap} := by
    change ‖(0 : (ntEuSc C) 0)‖ < ntRad C hcap
    rw [norm_zero]; exact ntRad_pos C hcap
  exact scDeriv_zero_eq_of_hasFDerivAt (relOpen_of_isOpen hU)
    (isScSmooth_ntN_ball C hcap _).isSc1 h0 (ntDer_hasFDerivAt_N C hcap)

/-! ## 2. The level operators at `(0, 0)` -/

/-- **`S_0 = ntNodeLin`**: at `a = 0` the linear family is the node part of `ntD`. -/
theorem ntS_zero (n : ℕ) : ntS C 0 n = ntNodeLin C n := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ntS_apply]
  simp only [Pi.zero_apply, sub_self, map_zero, Finset.sum_const_zero, add_zero]

/-- **`P_0(0) = ntD`**: the level-`0` operator `S_0 + D ntDiscN(0)` of the filled section at
`(0, 0)` is the linearized operator `ntD`. -/
theorem nt_P00 : ppOp (ntS C) (ntDiscN C hcap) 0 (0 : VV) 0 = ntD C 0 := by
  have hl : levelMap (ntDiscN C hcap) 0 = ntDiscN C hcap := funext (levelMap_zero _)
  unfold ppOp
  rw [hl, ntS_zero, ntDer_fderiv_disc, add_sub_cancel]

/-! ## 3. The filled section at `(0, 0)` -/

/-- **The sc-derivative of the filled section at `(0, 0)`**: `D f̃(0, 0)(a, v) = ntD v`, for
smooth points `eⱼ`. -/
theorem ntDer_scDeriv_fill {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth)
    (p : (parDom VV (ntEuSc C)) 0) :
    scDeriv (ntDom C hcap) (ntFill C hcap e) (0 : (parDom VV (ntEuSc C)) 1) p = ntD C 0 p.2 := by
  rw [ntFill_scDeriv C hcap he p, ntDer_scDeriv_N]

/-- **The linearization of the filled section at the centre `(0, 0)`** (generalizing
`p1ncd_derivOpAt` and `p1ncf2_derivOpAt`): for smooth points `eⱼ`,
`D f̃(0, 0)(a, v) = ntD v`. -/
theorem nt_derivOpAt {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth)
    (hx0 : (0 : (parDom VV (ntEuSc C)) 1) ∈ (parDom VV (ntEuSc C)).lvlSet (ntDom C hcap) 1)
    (p : (parDom VV (ntEuSc C)) 0) :
    derivOpAt (isScSmooth_ntFill_dom C hcap he) hx0
        (parDom VV (ntEuSc C)).zero_mem_smoothLvl_one 0 p = ntD C 0 p.2 := by
  rw [derivOpAt_zero]
  exact ntDer_scDeriv_fill C hcap he p

/-- The statement for `e = 0`. -/
theorem nt_derivOpAt_zero (p : (parDom VV (ntEuSc C)) 0) :
    derivOpAt (isScSmooth_ntFill_dom C hcap (e := fun _ => 0) fun _ => Submodule.zero_mem _)
        (ntDom_zero_mem C hcap 1) (parDom VV (ntEuSc C)).zero_mem_smoothLvl_one 0 p =
      ntD C 0 p.2 :=
  nt_derivOpAt C hcap (fun _ => Submodule.zero_mem _) _ p

/-- **The kernel of the linearization at `(0, 0)`**: `D f̃(0, 0)(a, v) = 0` exactly when
`ntD v = 0`; the gluing parameters `a` are free. -/
theorem nt_derivOpAt_eq_zero_iff {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth)
    (hx0 : (0 : (parDom VV (ntEuSc C)) 1) ∈ (parDom VV (ntEuSc C)).lvlSet (ntDom C hcap) 1)
    (p : (parDom VV (ntEuSc C)) 0) :
    derivOpAt (isScSmooth_ntFill_dom C hcap he) hx0
        (parDom VV (ntEuSc C)).zero_mem_smoothLvl_one 0 p = 0 ↔ ntD C 0 p.2 = 0 := by
  rw [nt_derivOpAt C hcap he hx0 p]

/-! ## 4. Witnesses -/

/-- **Witness on `sphTree2`** at the centre `ntCentre2` with the local addition `p1NLoc`: the
linearization of the filled section (with `e = 0`) at `(0, 0)` is `(a, v) ↦ ntD v`, and
`P_0(0) = ntD`. -/
theorem ntDer_witness_sphTree2 :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      (∀ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
        derivOpAt (isScSmooth_ntFill_dom C hcap (e := fun _ => 0) fun _ => Submodule.zero_mem _)
          (ntDom_zero_mem C hcap 1)
          (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 p = ntD C 0 p.2) ∧
      ppOp (ntS C) (ntDiscN C hcap) 0 (0 : Fin sphTree2.k → ℂ) 0 = ntD C 0 := by
  obtain ⟨C, -, hL, -, -, -⟩ := nt_exists_chart_sphTree2
  have hcap : NTNodeDiscs ntCentre2 := ntNodeDiscs_std (T := sphTree2) {0} _
  exact ⟨C, hcap, hL, nt_derivOpAt_zero C hcap, nt_P00 C hcap⟩

/-- **Witness on `chain3`** at the centre `ntCentre3` with the local addition `p1NLoc`. -/
theorem ntDer_witness_chain3 :
    ∃ (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3), C.L = p1NLoc ∧
      (∀ p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0,
        derivOpAt (isScSmooth_ntFill_dom C hcap (e := fun _ => 0) fun _ => Submodule.zero_mem _)
          (ntDom_zero_mem C hcap 1)
          (parDom (Fin chain3.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 p = ntD C 0 p.2) ∧
      ppOp (ntS C) (ntDiscN C hcap) 0 (0 : Fin chain3.k → ℂ) 0 = ntD C 0 := by
  obtain ⟨C, -, hL, -, -, -⟩ := nt_exists_chart_chain3
  have hcap : NTNodeDiscs ntCentre3 := ntNodeDiscs_std (T := chain3) {0} _
  exact ⟨C, hcap, hL, nt_derivOpAt_zero C hcap, nt_P00 C hcap⟩

end GWMemoir

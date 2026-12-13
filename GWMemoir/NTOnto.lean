import GWMemoir.NTKerDim
import GWMemoir.NTRegNode

/-!
# The operator along the centre of a tree chart is onto: the stabilization points and the levels

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, for the operator
`D' = ntD C : E_c → F_c` along the centre `c = NTCentre.std T {v₀} hmn` of a tree chart with one
main component `v₀` (the identity on `v₀`, the constant `e₂` on the other components); the
generalization of `GWMemoir.P1NCVSig` from `twoSpheres` to trees.

The space `E_c` is the subspace `η(σ) = 0` of `H^{3,δ₀}_c(c*TS²) = ntFu C`, and `D'` is the
restriction of `ntOp`.  For a holomorphic field `ξ` of `S²` the section `ntKExt {v₀} ξ` (`ξ` on
`v₀`, the constant `ξ(e₂)` elsewhere) has the form `0`, and with `s ≤ 3` stabilization points on
`v₀` the quadratic fields take every value at the points of `σ` (`nt_sl2_onto`).  Hence ontoness
of `D'` on level `0` is ontoness of `ntOp` on `H^{3,δ₀}_c(c*TS²)` without the condition at `σ`.
Since `D'` is regularizing (`nt_isRegularizing_of_main`), ontoness on level `0` gives ontoness on
every level.

## Main results

* `ntForm_ext_hol`: `ntForm c (ntKExt main ξ) = 0` for a field `ξ` complex differentiable in the
  two holomorphic charts;
* `nt_exists_field`: for every quadratic field `P` the blocks of `ntKExt {v₀} P` lie in
  `ntFu C` and are mapped to `0` by `ntOp`;
* `NTOntoFree C`: every element of `F_c` on level `0` is `ntOp v` for some `v ∈ ntFu C`;
* **`nt_onto_iff_free`**: `Surjective (D' 0) ↔ NTOntoFree C` for `s ≤ 3`;
* **`nt_onto_iff_lvl0`**: `D'` is onto on every level if and only if it is onto on level `0`;
* **`nt_onto_of_free`**: `NTOntoFree C` gives ontoness of `D'` on every level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Holomorphic fields -/

section Hol

variable {m : ℕ} {T : SphTree m} {mn : Finset (Fin (T.k + 1))}
  {hmn : ∀ v ∈ mn, T.endPt (v, false) ∉ T.X.nodalPts}

/-- **The form of the section of a holomorphic field vanishes.** -/
theorem ntForm_ext_hol {ξ : S2 → E2} (h1 : Differentiable ℂ (p1kF 1 (by norm_num) ξ))
    (h2 : Differentiable ℂ (p1kF (-1) (by norm_num) ξ)) :
    ntForm (NTCentre.std T mn hmn) (ntKExt mn ξ) = 0 := funext fun y => by
  change (1 / 2 : ℝ) • ntTwAt (NTCentre.std T mn hmn).fold
    ((NTCentre.std T mn hmn).fold y) y (ntKExt mn ξ) y = 0
  rw [(nt_holAt_of_holStd (hm := hmn) (nt_holStd_ext h1 h2) y).2, smul_zero]

/-- **A quadratic field gives a point of `H^{3,δ₀}_c(c*TS²)` in the kernel of `ntOp`**, whose
section is `ntKExt main P`. -/
theorem nt_exists_field (C : NTChart T (NTCentre.std T mn hmn)) (N : NTLData C) (a b c' : ℂ) :
    ∃ k ∈ ntFu C, IsContSection (NTCentre.std T mn hmn).fold (ntKExt mn (p1ncPoly a b c')) ∧
      IsMatchingSection T.X (ntKExt mn (p1ncPoly a b c')) ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (ntKExt mn (p1ncPoly a b c')) k ∧ ntOp C N 0 k = 0 := by
  have hsm := p1ncPoly_sm a b c'
  have hP := p1ncPoly_hol a b c'
  have hc := ntKExt_cont (hmn := hmn) hsm
  have hm := ntKExt_matching hmn (p1ncPoly a b c')
  have hr := ntKExtBlk_isRep C hsm
  refine ⟨_, (mem_ntFu_iff C).2 ⟨_, hc, hm, hr⟩, hc, hm, hr, ?_⟩
  have h := ntForm_isFormRep C N hc hr
  rw [ntForm_ext_hol (ξ := p1ncPoly a b c') hP.1 hP.2.1] at h
  exact h.unique (isFormRep_zero (A := C.ntAtlas))

end Hol

/-! ## 2. The condition at `σ` and the levels -/

section One

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}
  (C : NTChart T (NTCentre.std T {v₀} hmn))

/-- **Ontoness without the condition at `σ`**: every element `y` of level `0` of the fibre
`F_c` is `ntOp v` for the blocks `v` of a continuous section of class `(3, δ₀)` along the centre
with matching values at the nodes. -/
def NTOntoFree : Prop :=
  ∀ y : (ntFib C) 0, ∃ v ∈ ntFu C, ntOp C (ntLD C) 0 v = y.1

/-- **The condition at `σ` is absorbed by the holomorphic fields**: for `s ≤ 3` stabilization
points on `v₀`, `D'` is onto on level `0` if and only if `ntOp` reaches every element of `F_c`
from `H^{3,δ₀}_c(c*TS²)`. -/
theorem nt_onto_iff_free (hs : C.s ≤ 3) : Surjective (ntD C 0) ↔ NTOntoFree C := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h y
    exact ⟨x.1, ntEu_le C x.2, (ntDN_coe C (ntLD C) 0 x).symm.trans (congrArg Subtype.val hx)⟩
  · intro hF y
    obtain ⟨v, hv, hvy⟩ := hF y
    obtain ⟨η, hc, hm, hr⟩ := (mem_ntFu_iff C).1 hv
    obtain ⟨a, b, c', hp⟩ := nt_sl2_onto hs (ntSigPt_injective C) fun l => η (C.σ l)
    obtain ⟨k, -, hc', hm', hr', hk⟩ := nt_exists_field C (ntLD C) a b c'
    have hmem : v + (-1 : ℝ) • k ∈ ntEu C := by
      refine (mem_ntEu_iff C).2 ⟨η + (-1 : ℝ) • ntKExt {v₀} (p1ncPoly a b c'),
        hc.add (hc'.smul _), fun x x' hxx => ?_, hr.add (hr'.smul (-1)), fun l => ?_⟩
      · change η x + (-1 : ℝ) • ntKExt {v₀} (p1ncPoly a b c') x =
          η x' + (-1 : ℝ) • ntKExt {v₀} (p1ncPoly a b c') x'
        rw [hm x x' hxx, hm' x x' hxx]
      · change η (C.σ l) + (-1 : ℝ) • ntKExt {v₀} (p1ncPoly a b c') (C.σ l) = 0
        rw [nt_sig_eq C l, ntKExt_main _ (Finset.mem_singleton_self v₀), hp l, ← nt_sig_eq C l]
        simp
    refine ⟨⟨v + (-1 : ℝ) • k, hmem⟩, Subtype.ext ?_⟩
    change ntOp C (ntLD C) 0 (v + (-1 : ℝ) • k) = y.1
    rw [map_add, map_smul, hvy, hk, smul_zero]
    exact add_zero _

/-- **Ontoness on every level is ontoness on level `0`**: `D'` is regularizing
(`nt_isRegularizing_of_main`). -/
theorem nt_onto_iff_lvl0 : (∀ n, Surjective (ntD C n)) ↔ Surjective (ntD C 0) :=
  ⟨fun h => h 0, fun h =>
    (nt_isRegularizing_of_main C (ntNodeDiscs_std _ hmn) C.L nt_std_main_id).surjective h⟩

/-- **Ontoness on every level from `NTOntoFree`** (`s ≤ 3`). -/
theorem nt_onto_of_free (hs : C.s ≤ 3) (hF : NTOntoFree C) : ∀ n, Surjective (ntD C n) :=
  (nt_onto_iff_lvl0 C).2 ((nt_onto_iff_free C hs).2 hF)

end One

end GWMemoir

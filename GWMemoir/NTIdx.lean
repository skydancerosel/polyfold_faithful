import GWMemoir.NTIdxGlue

/-!
# Props 4.7, 4.23, 4.25 and the index for the filled section of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, for the filled
section `f̃ = ntFill C hcap e` of a tree chart `C : NTChart T c` with gluing parameters
`a ∈ ℂ^{T.k}`; the generalization of `GWMemoir.p1ncu_core`, `GWMemoir.p1ncuz_core` from one node
to the nodes of a tree.

The hypothesis `HF` of `GWMemoir.ntPtd_core` (the operators `P_a(x) = S_a + D N(x)` on level `0`
are Fredholm of index `d` at the smooth points of the domain) holds with `d = ind D'` on the
smaller ball `‖x‖ < ntIdxRad C hcap`, for every `a` (`GWMemoir.ntIdx_HF`).  `PFCore` is local, so
the patching data restricted to that ball (`GWMemoir.PPatchData.core_restrict`) give `PFCore`
with the index `ind D' + 2 T.k`.

## Main results

* **`ntIdx_core_of`**: for inputs `I` on the components with `NTPtdZ1` at every component,
  `NTCapBall C (ntPtdRad C hcap)` and `D'` Fredholm, `PFCore` on
  `{‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}` with the index `ind D' + 2 T.k`;
* **`nt_core`**: at the centre `NTCentre.std T {v₀} hmn` with `C.L = p1NLoc`, `s ≤ 3`
  stabilization points and the point `e₂` of `v₀` nodal, the index is `(6 − 2s) + 2 T.k`;
  the only hypotheses beyond these are the inputs `I` and `NTPtdZ1 I v` at every component;
* **`nt_core_sphTree2`** (index `(6 − 2) + 2 = 6`), **`nt_core_chain3`** (index
  `(6 − 4) + 4 = 6`): the charts of `GWMemoir.nt_exists_chart_sphTree2`,
  `GWMemoir.nt_exists_chart_chain3` carry inputs, and for all inputs with `NTPtdZ1` the filled
  section satisfies `PFCore` with index `6`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

section Core

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "WI" => {x : (ntEuSc C) 0 | ‖x‖ < ntIdxRad C hcap}

/-- **The hypothesis `HF` of `GWMemoir.ntPtd_core` on the ball `‖x‖ < ntIdxRad C hcap`**, with
`d = ind D'`, when `D'` is Fredholm, under `NTCapBall`. -/
theorem ntIdx_HF_ball (hb : NTCapBall C (ntPtdRad C hcap)) (hF : (ntD C 0).IsFredholm) :
    ∀ a : VV, ‖a‖ < ntA0 C → ∀ x ∈ WI, x ∈ (ntEuSc C).smooth →
      (ppOp (ntS C) (ntDiscN C hcap) 0 a x).IsFredholm ∧
        fredholmIndex (ppOp (ntS C) (ntDiscN C hcap) 0 a x) = fredholmIndex (ntD C 0) :=
  fun a _ _ hx _ => ntIdx_HF C hcap hb hF a hx

variable {C hcap} in
/-- **Propositions 4.7, 4.23 and 4.25 for the filled section of a tree chart**, with the index
`ind D' + 2 T.k`: for inputs on the components with `NTPtdZ1` at every component, smooth points
`eⱼ`, `NTCapBall` and `D'` Fredholm, `PFCore` holds on
`{‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}`. -/
theorem ntIdx_core_of {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (hz : ∀ v, NTPtdZ1 I v) (hb : NTCapBall C (ntPtdRad C hcap))
    (hF : (ntD C 0).IsFredholm) :
    PFCore VV (ppDom VV (ntEuSc C) (ntA0 C) WI) (ntFill C hcap e)
      (fredholmIndex (ntD C 0) + 2 * T.k) := by
  set D := ntPtdDataZ I he hz hb
  have h := D.core_restrict (W' := WI) (isOpen_lt continuous_norm continuous_const)
    (by
      change ‖(0 : (ntEuSc C) 0)‖ < _
      rw [norm_zero]; exact ntIdxRad_pos C hcap)
    (fun x (hx : ‖x‖ < _) => (show ‖x‖ < ntPtdRad C hcap from
      hx.trans_le (ntIdxRad_le C hcap)))
    (d := fredholmIndex (ntD C 0)) (ntIdx_HF_ball C hcap hb hF)
  have hf : D.f = ntFill C hcap e := (nt_fill_eq C hcap e).symm
  rw [hf, ntPtd_finrank] at h
  exact_mod_cast h

end Core

section Std

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}
  (C : NTChart T (NTCentre.std T {v₀} hmn)) (hcap : NTNodeDiscs (NTCentre.std T {v₀} hmn))

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "WI" => {x : (ntEuSc C) 0 | ‖x‖ < ntIdxRad C hcap}

variable {C hcap} in
/-- **Propositions 4.7, 4.23 and 4.25 with the index `(6 − 2s) + 2 T.k`** for the filled
section of a tree chart at the centre `NTCentre.std T {v₀} hmn` with the local addition `p1NLoc`,
`s ≤ 3` stabilization points and the point `e₂` of `v₀` nodal: for inputs `I` on the components
with `NTPtdZ1 I v` at every component and smooth points `eⱼ`, `PFCore` holds on
`{‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}`. -/
theorem nt_core (hL : C.L = p1NLoc) (hs : C.s ≤ 3) (hend : T.endPt (v₀, true) ∈ T.X.nodalPts)
    {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (hz : ∀ v, NTPtdZ1 I v) :
    PFCore VV (ppDom VV (ntEuSc C) (ntA0 C) WI) (ntFill C hcap e)
      (6 - 2 * (C.s : ℤ) + 2 * T.k) := by
  obtain ⟨hF, hi⟩ := ntIdx_D_fredholm C hs hend
  have h := ntIdx_core_of I he hz (ntCapBall_p1NLoc C hL _) hF
  have e6 : ((6 - 2 * C.s : ℕ) : ℤ) = 6 - 2 * (C.s : ℤ) := by omega
  rwa [hi, e6] at h

end Std

/-! ## Witnesses -/

section Witness

/-- **Witness on `sphTree2`**: on the chart at `ntCentre2` with `p1NLoc` and one stabilization
point there are inputs on the components, and for all inputs with `NTPtdZ1` at every component
the filled section satisfies `PFCore` with the index `(6 − 2) + 2 = 6`. -/
theorem nt_core_sphTree2 :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      C.s = 1 ∧ (∃ ι : Fin (sphTree2.k + 1) → ℕ, Nonempty (NTPtdInputs C hcap ι)) ∧
      ∀ {ι : Fin (sphTree2.k + 1) → ℕ} (I : NTPtdInputs C hcap ι)
        {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        (∀ v, NTPtdZ1 I v) →
        PFCore (Fin sphTree2.k → ℂ)
          (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
            {x : (ntEuSc C) 0 | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2})
          (ntFill C ntNodeDiscs_centre2 e) 6 := by
  obtain ⟨C, -, hL, -, -, hs, -⟩ := nt_exists_chart_sphTree2
  have hend : sphTree2.endPt (0, true) ∈ sphTree2.X.nodalPts :=
    (nt_endPt_nodal_iff sphTree2 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  refine ⟨C, ntNodeDiscs_centre2, hL, hs, ntPtd_inputs C ntNodeDiscs_centre2 nt_std_main_id,
    fun I e he hz => ?_⟩
  have h := nt_core (C := C) hL (by rw [hs]; norm_num) hend I he hz
  have e6 : 6 - 2 * (C.s : ℤ) + 2 * sphTree2.k = 6 := by
    rw [hs]
    rfl
  rwa [e6] at h

/-- **Witness on `chain3`**: on the chart at `ntCentre3` with `p1NLoc` and the two
stabilization points `e₀, e₁` of the first sphere there are inputs on the components, and for
all inputs with `NTPtdZ1` at every component the filled section satisfies `PFCore` with the
index `(6 − 4) + 4 = 6`. -/
theorem nt_core_chain3 :
    ∃ (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3), C.L = p1NLoc ∧
      C.s = 2 ∧ (∃ ι : Fin (chain3.k + 1) → ℕ, Nonempty (NTPtdInputs C hcap ι)) ∧
      ∀ {ι : Fin (chain3.k + 1) → ℕ} (I : NTPtdInputs C hcap ι)
        {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        (∀ v, NTPtdZ1 I v) →
        PFCore (Fin chain3.k → ℂ)
          (ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C)
            {x : (ntEuSc C) 0 | ‖x‖ < ntIdxRad C ntNodeDiscs_centre3})
          (ntFill C ntNodeDiscs_centre3 e) 6 := by
  obtain ⟨C, -, hL, -, -, hs, -⟩ := nt_exists_chart_chain3
  have hend : chain3.endPt (0, true) ∈ chain3.X.nodalPts :=
    (nt_endPt_nodal_iff chain3 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  refine ⟨C, ntNodeDiscs_centre3, hL, hs, ntPtd_inputs C ntNodeDiscs_centre3 nt_std_main_id,
    fun I e he hz => ?_⟩
  have h := nt_core (C := C) hL (by rw [hs]; norm_num) hend I he hz
  have e6 : 6 - 2 * (C.s : ℤ) + 2 * chain3.k = 6 := by
    rw [hs]
    rfl
  rwa [e6] at h

end Witness

end GWMemoir

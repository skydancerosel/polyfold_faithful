import GWMemoir.NTFillG
import GWMemoir.NTFinEx

/-!
# The conclusions of step 7 for the filled section with the filler on `x` only

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23, 4.25 (pp. 102–121) and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, on
a chart `C : NTChart T c` on a tree of round spheres at the centre `NTCentre.std T {v₀} hmn`
with the local addition `p1NLoc`, for the section

  `f′(a, x) = f̃(a, x) − Σⱼ Θ⁺ⱼ (1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ`   (`GWMemoir.ntFillG`).

`f′ = ppMap S N (c − g)` with the linear family `S`, the nonlinear part `N` and the term `c` of
`f̃` (`GWMemoir.ntFillG_eq`), and `g` depends on `a` only and has smooth values.  The patching
data of `f̃` (`GWMemoir.ntPtdDataZ`) therefore give patching data for `f′` with the constants
`c₁ + Q₁ g(a)`, `c₂ + Q₂ g(a)` (`GWMemoir.PPatchData.core_sub`), and the operators
`S_a + D N(x)` are unchanged, so `PFCore` holds with the same index.  The linearization at the
centre is again `(a, v) ↦ D' v` since `g` is flat at `a = 0` (`GWMemoir.nt_derivOpAtG`).

## Main results

* `NTFinMainOf C hcap f n dk dK`: the conclusions of `GWMemoir.NTFinMain` for a section `f`;
  `ntFinMain_iff`: `NTFinMain C hcap e = NTFinMainOf C hcap (ntFill C hcap e)`;
* **`ntIdx_coreG_of`**, **`nt_coreG`**: `PFCore` for `f′` with the index `ind D' + 2 T.k`,
  `(6 − 2s) + 2 T.k` at the standard centres;
* **`nt_mainG`**: the conclusions of `GWMemoir.nt_main` for `f′`: `f′(0, 0) = 0`,
  Propositions 4.7, 4.8, 4.23, 4.25 with the index `(6 − 2s) + 2 T.k`, at the centre the
  linearization is sc-Fredholm of that index, onto, with kernel `ℂ^{T.k} ⊕ ker D'`; near the
  centre every zero of `f′` on `a = 0` is transversal;
* **`nt_mainG_sphTree2`** (index `6`, one node), **`nt_mainG_chain3`** (index `6`, two nodes):
  for every smooth point `e`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

section Def

variable {m : ℕ} {T : SphTree m} {c : NTCentre T}

/-- **The conclusions of step 7 for a section `f` of a tree chart**, with the index `n`, the
dimension `dk` of the kernel of the linearization at the centre and the dimension `dK` of
`ker D'` (the statement `GWMemoir.NTFinMain` with `ntFill C hcap e` replaced by `f`). -/
def NTFinMainOf (C : NTChart T c) (hcap : NTNodeDiscs c)
    (f : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0 → (ntFib C) 0) (n : ℤ) (dk dK : ℕ) : Prop :=
  f 0 = 0 ∧
  P1NCProps (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap})
    f (parA (Fin T.k → ℂ) (ntEuSc C)) (parH (Fin T.k → ℂ) (ntEuSc C)) n ∧
  ∃ hgs : IsScSmooth (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap}) f,
    IsScFredholm (derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
      (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one) ∧
    scIndex (derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
      (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one) = n ∧
    (Surjective (derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
        (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0) ∧
      LinearMap.ker (derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
          (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 :
          (parDom (Fin T.k → ℂ) (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0) =
        (⊤ : Submodule ℝ (Fin T.k → ℂ)).prod
          (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) ∧
      finrank ℝ (LinearMap.ker (derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
          (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 :
          (parDom (Fin T.k → ℂ) (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0)) = dk ∧
      finrank ℝ (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) = dK ∧
      (∀ v ∈ LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0),
        derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
        (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 ((0 : Fin T.k → ℂ), v) = 0) ∧
      ∀ a : Fin T.k → ℂ, derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
        (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 (a, 0) = 0) ∧
    ∃ ρ > 0, ∀ z : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0,
      z ∈ ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap} →
      z ∈ parH (Fin T.k → ℂ) (ntEuSc C) → ‖z‖ < ρ → f z = 0 →
      ∃ (x : (parDom (Fin T.k → ℂ) (ntEuSc C)) 1)
        (hx : x ∈ (parDom (Fin T.k → ℂ) (ntEuSc C)).lvlSet
          (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap}) 1)
        (hs : x ∈ (parDom (Fin T.k → ℂ) (ntEuSc C)).smoothLvl 1),
        (parDom (Fin T.k → ℂ) (ntEuSc C)).toBase 1 x = z ∧
        Surjective (derivOpAt hgs hx hs 0) ∧
        finrank ℝ (LinearMap.ker (derivOpAt hgs hx hs 0 :
          (parDom (Fin T.k → ℂ) (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0)) = dk

/-- `NTFinMain` is `NTFinMainOf` for the filled section `ntFill C hcap e`. -/
theorem ntFinMain_iff (C : NTChart T c) (hcap : NTNodeDiscs c)
    (e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0) (n : ℤ)
    (dk dK : ℕ) : NTFinMain C hcap e n dk dK ↔ NTFinMainOf C hcap (ntFill C hcap e) n dk dK :=
  Iff.rfl

lemma NTFinMainOf.congr {C : NTChart T c} {hcap : NTNodeDiscs c}
    {f : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0 → (ntFib C) 0} {n n' : ℤ}
    {dk dk' dK dK' : ℕ} (h : NTFinMainOf C hcap f n dk dK) (hn : n = n') (hk : dk = dk')
    (hK : dK = dK') : NTFinMainOf C hcap f n' dk' dK' := by
  subst hn hk hK; exact h

end Def

/-! ## 1. Propositions 4.7, 4.23, 4.25 and the index -/

section Core

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "WI" => {x : (ntEuSc C) 0 | ‖x‖ < ntIdxRad C hcap}

variable {C hcap} in
/-- **Propositions 4.7, 4.23 and 4.25 for `f′`**, with the index `ind D' + 2 T.k`: for inputs
on the components with `NTPtdZ1` at every component, smooth points `eⱼ`, `NTCapBall` and `D'`
Fredholm, `PFCore` holds on `{‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}`. -/
theorem ntIdx_coreG_of {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι)
    {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) (hz : ∀ v, NTPtdZ1 I v)
    (hb : NTCapBall C (ntPtdRad C hcap)) (hF : (ntD C 0).IsFredholm) :
    PFCore VV (ppDom VV (ntEuSc C) (ntA0 C) WI) (ntFillG C hcap e)
      (fredholmIndex (ntD C 0) + 2 * T.k) := by
  set D := (ntPtdDataZ I he hz hb).restrict (W' := WI)
    (isOpen_lt continuous_norm continuous_const)
    (by
      change ‖(0 : (ntEuSc C) 0)‖ < _
      rw [norm_zero]; exact ntIdxRad_pos C hcap)
    (fun x (hx : ‖x‖ < _) => (show ‖x‖ < ntPtdRad C hcap from
      hx.trans_le (ntIdxRad_le C hcap)))
  have hf : IsScSmooth D.U (ppMap D.S D.N fun q => D.c q - ntEAnti C e q) := by
    change IsScSmooth (ppDom VV (ntEuSc C) (ntA0 C) WI)
      (ppMap (ntS C) (ntDiscN C hcap) fun q => ntc C e q - ntEAnti C e q)
    rw [← ntFillG_eq]
    exact (isScSmooth_ntFillG C hcap he).of_subset (ntFin_isScDomain C hcap) inter_subset_left
  have h := D.core_sub (ntEAnti C e) (ntEAnti_smooth C he) hf
    (d := fredholmIndex (ntD C 0)) (ntIdx_HF_ball C hcap hb hF)
  have e1 : (ppMap D.S D.N fun q => D.c q - ntEAnti C e q) = ntFillG C hcap e :=
    (ntFillG_eq C hcap e).symm
  rw [e1, ntPtd_finrank] at h
  exact_mod_cast h

end Core

section Std

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}
  (C : NTChart T (NTCentre.std T {v₀} hmn)) (hcap : NTNodeDiscs (NTCentre.std T {v₀} hmn))

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ
local notation "PD" => parDom VV (ntEuSc C)

set_option quotPrecheck false in
local notation "UI" => ppDom VV (ntEuSc C) (ntA0 C) {x : (ntEuSc C) 0 | ‖x‖ < ntIdxRad C hcap}

set_option quotPrecheck false in
local notation "D0" hgs => derivOpAt hgs (ntFin_zero_mem_lvl C hcap) (PD).zero_mem_smoothLvl_one

variable {C hcap} in
/-- **Propositions 4.7, 4.23 and 4.25 for `f′` with the index `(6 − 2s) + 2 T.k`** at the
centre `NTCentre.std T {v₀} hmn` with `p1NLoc`, `s ≤ 3` and the point `e₂` of `v₀` nodal. -/
theorem nt_coreG (hL : C.L = p1NLoc) (hs : C.s ≤ 3) (hend : T.endPt (v₀, true) ∈ T.X.nodalPts)
    {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) (hz : ∀ v, NTPtdZ1 I v) :
    PFCore VV UI (ntFillG C hcap e) (6 - 2 * (C.s : ℤ) + 2 * T.k) := by
  obtain ⟨hF, hi⟩ := ntIdx_D_fredholm C hs hend
  have h := ntIdx_coreG_of I he hz (ntCapBall_p1NLoc C hL _) hF
  have e6 : ((6 - 2 * C.s : ℕ) : ℤ) = 6 - 2 * (C.s : ℤ) := by omega
  rwa [hi, e6] at h

/-- **The linearization of `f′` at the centre on `UI`**: `D f′(0, 0)(a, v) = D' v`. -/
theorem ntFin_derivOpAtG {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth)
    (hgs : IsScSmooth UI (ntFillG C hcap e)) (p : (PD) 0) :
    (D0 hgs) 0 p = ntD C 0 p.2 := by
  have hB := isScSmooth_ntFillG_dom C hcap he
  have e1 : hgs = hB.of_subset (ntFin_isScDomain C hcap) (ntFin_sub C hcap) := rfl
  subst e1
  rw [derivOpAt_eq_of_subset (ntFin_isScDomain C hcap) (ntFin_sub C hcap) hB]
  exact nt_derivOpAtG C hcap he _ p

variable {C hcap} in
/-- **The conclusions of step 7 for `f′`, for inputs with the first identity of the
patching.** -/
theorem nt_mainG_of (hL : C.L = p1NLoc) (hs : C.s ≤ 3)
    (hend : T.endPt (v₀, true) ∈ T.X.nodalPts) {ι : Fin (T.k + 1) → ℕ}
    (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth)
    (hz : ∀ v, NTPtdZ1 I v) :
    NTFinMainOf C hcap (ntFillG C hcap e) (6 - 2 * (C.s : ℤ) + 2 * T.k)
      (2 * T.k + (6 - 2 * C.s)) (6 - 2 * C.s) := by
  have := ntFin_finiteDimensional C
  have hc := nt_coreG hL hs hend I he hz
  have hP := hc.props (ntFin_isOpen C hcap) (ntFin_zero_mem C hcap)
  have hK : finrank ℝ (ntKerSp C) = 6 - 2 * C.s := nt_finrank_ker C hs
  have hV : finrank ℝ VV = 2 * T.k := ntFin_finrank T.k
  have hP' : P1NCProps UI (ntFillG C hcap e) (parA VV (ntEuSc C)) (parH VV (ntEuSc C))
      (((finrank ℝ VV + finrank ℝ (ntKerSp C) : ℕ)) : ℤ) := by
    rw [ntFin_index C hs]; exact hP
  obtain ⟨hgs, ⟨hker, hsurj, hfr⟩, ρ, hρ, H⟩ := nt_transversal (K := ntKerSp C) hP'
    (ntFin_zero_mem_lvl C hcap)
    (fun hgs p => by rw [ntFin_derivOpAtG C hcap he hgs]; exact map_zero _)
    (fun hgs v => by rw [ntFin_derivOpAtG C hcap he hgs]; exact LinearMap.mem_ker.symm)
  obtain ⟨hgs', -, -, -, -, hidx⟩ := id hP
  have hF := hidx 0 (ntFin_zero_mem_lvl C hcap) (PD).zero_mem_smoothLvl_one
  rw [hV, hK] at hfr
  refine ⟨ntFillG_centre C hcap e, hP, hgs, hF.1, hF.2,
    ⟨hsurj, hker, hfr, hK, fun v hv => ?_, fun a => ?_⟩, ρ, hρ, fun z hzU hzH hzρ hfz => ?_⟩
  · rw [ntFin_derivOpAtG C hcap he hgs]; exact hv
  · rw [ntFin_derivOpAtG C hcap he hgs]; exact map_zero _
  · obtain ⟨x, hx, hsx, hxz, h1, h2⟩ := H z hzU hzH hzρ hfz
    exact ⟨x, hx, hsx, hxz, h1, by rw [h2, hV, hK]⟩

variable {C hcap} in
/-- **The conclusions of step 7 for `f′`** (`GWMemoir.nt_main` for `ntFillG`): at the centre
`NTCentre.std T {v₀} hmn` with `p1NLoc`, `s ≤ 3` and the point `e₂` of `v₀` nodal, for smooth
points `eⱼ`, `f′(0, 0) = 0`, Propositions 4.7, 4.8, 4.23, 4.25 hold with the index
`(6 − 2s) + 2 T.k`, at the centre the linearization is sc-Fredholm of that index, onto, with
kernel `ℂ^{T.k} ⊕ ker D'` of dimension `2 T.k + (6 − 2s)`; near the centre every zero of `f′`
on `a = 0` is a smooth point at which the linearization is onto with kernel of the same
dimension. -/
theorem nt_mainG (hL : C.L = p1NLoc) (hs : C.s ≤ 3) (hend : T.endPt (v₀, true) ∈ T.X.nodalPts)
    {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) :
    NTFinMainOf C hcap (ntFillG C hcap e) (6 - 2 * (C.s : ℤ) + 2 * T.k)
      (2 * T.k + (6 - 2 * C.s)) (6 - 2 * C.s) := by
  obtain ⟨ι, ⟨I⟩⟩ := ntPtd_inputs C hcap nt_std_main_id
  exact nt_mainG_of hL hs hend I he fun v => ntPtz_Z1_std hL I v

end Std

/-! ## 2. Witnesses -/

/-- **Step 7 for `f′` on `sphTree2`** (the ghost-bubble chart, one node): on the chart of
`GWMemoir.nt_main_sphTree2`, for every smooth point `e`, `f′` satisfies the conclusions of step 7
with the index `6`, the kernel at the centre of dimension `6` and `dim ker D' = 4`. -/
theorem nt_mainG_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMainOf C ntNodeDiscs_centre2 (ntFillG C ntNodeDiscs_centre2 e) 6 6 4 := by
  obtain ⟨C, hN, hL, hρ, hδ, hs, hσ⟩ := nt_exists_chart_sphTree2
  have hend : sphTree2.endPt (0, true) ∈ sphTree2.X.nodalPts :=
    (nt_endPt_nodal_iff sphTree2 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  refine ⟨C, hN, hL, hρ, hδ, ⟨hs, hσ⟩, fun he => ?_⟩
  have h := nt_mainG (C := C) (hcap := ntNodeDiscs_centre2) hL (by rw [hs]; norm_num) hend he
  refine h.congr ?_ ?_ ?_ <;> rw [hs] <;> rfl

/-- **Step 7 for `f′` on the chain of three spheres** (two nodes): on the chart of
`GWMemoir.nt_main_chain3`, for every smooth point `e`, `f′` satisfies the conclusions of step 7
with the index `6`, the kernel at the centre of dimension `6` and `dim ker D' = 2`. -/
theorem nt_mainG_chain3 :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧
      ∀ {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMainOf C ntNodeDiscs_centre3 (ntFillG C ntNodeDiscs_centre3 e) 6 6 2 := by
  obtain ⟨C, hN, hL, hρ, hδ, hs, hσ⟩ := nt_exists_chart_chain3
  have hend : chain3.endPt (0, true) ∈ chain3.X.nodalPts :=
    (nt_endPt_nodal_iff chain3 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  refine ⟨C, hN, hL, hρ, hδ, ⟨hs, hσ⟩, fun he => ?_⟩
  have h := nt_mainG (C := C) (hcap := ntNodeDiscs_centre3) hL (by rw [hs]; norm_num) hend he
  refine h.congr ?_ ?_ ?_ <;> rw [hs] <;> rfl

end GWMemoir

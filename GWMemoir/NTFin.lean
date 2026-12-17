import GWMemoir.NTIdx
import GWMemoir.NTPtz
import GWMemoir.SaFibSection
import GWMemoir.NTTransAbs

/-!
# The filled section of a tree chart: Fredholm, and transversal at the centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23, 4.25 (pp. 102–121) and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, for
a chart `C : NTChart T c` on a tree of round spheres at the centre `c = NTCentre.std T {v₀} hmn`
(the identity on `v₀`, the constant `e₂` on the other components) with the local addition
`p1NLoc`, `s ≤ 3` stabilization points on `v₀` and the point `e₂` of `v₀` nodal; the
generalization of `GWMemoir.p1nca_main` and `GWMemoir.p1nca_step7` from `twoSpheres` to trees.

The gluing parameters are `a ∈ ℂ^{T.k}`, one for each node.  The filled section
`f̃ = ntFill C hcap e` on `U = {‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}` satisfies `PFCore` with
the index `(6 − 2s) + 2 T.k` (`GWMemoir.nt_core`, with the first identity of the patching from
`GWMemoir.ntPtz_Z1_std` and inputs on the components from `GWMemoir.ntPtd_inputs`).  The
linearization at the centre on `U` is the one on the larger domain `ntDom C hcap`
(`GWMemoir.derivOpAt_eq_of_subset`), so `D f̃(0, 0)(a, v) = D' v` (`GWMemoir.nt_derivOpAt`), and
`GWMemoir.nt_transversal` applies with `K = ker D'`, of dimension `6 − 2s`
(`GWMemoir.nt_finrank_ker`).

## Main results

* `ntFin_fill_centre`: `f̃(0, 0) = 0`;
* `ntFin_derivOpAt`: on `U`, `D f̃(0, 0)(a, v) = D' v`;
* `nt_main_of`: the conclusions below for inputs `I` with `NTPtdZ1 I v` at every component;
* **`nt_main`**: `f̃(0, 0) = 0`, `P1NCProps U f̃ (ℂ^{T.k} ⊕ 0) (0 ⊕ E_c) ((6 − 2s) + 2 T.k)`, and
  at the centre the linearization is sc-Fredholm of that index, onto, with kernel
  `ℂ^{T.k} ⊕ ker D'` of dimension `2 T.k + (6 − 2s)`; the zeros of `f̃` on `a = 0` near the
  centre are transversal;
* **`nt_exists_chart_main`**: for stabilization points on `v₀` away from the caps there is a
  chart with `p1NLoc` and the weights `nodeWeights` for which these conclusions hold at every
  smooth point `e`;
* **`nt_main_sphTree2`** (index `(6 − 2) + 2 = 6`, `dim ker D' = 4`; the numbers of
  `GWMemoir.p1nca_step7`), **`nt_main_chain3`** (index `(6 − 4) + 4 = 6`, `dim ker D' = 2`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

/-- `dim_ℝ ℂ^k = 2 k`. -/
lemma ntFin_finrank (k : ℕ) : finrank ℝ (Fin k → ℂ) = 2 * k := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Complex.finrank_real_complex, smul_eq_mul, mul_comm]

/-- **The map on a component of the centre is holomorphic**: `∂̄ (c.u v) = 0`. -/
theorem ntFin_dbar_u {m : ℕ} {T : SphTree m} (c : NTCentre T) (v : Fin (T.k + 1)) :
    sphere3.dbar jStd (c.u v) = 0 := by
  funext y
  ext1 w
  have h1 := c.u_holo v y w
  have hsq := congrArg (fun L => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (c.u v) y w))
    (jStdMap_sq (c.u v y))
  simp only at hsq
  simp only [NodalSurface.dbar, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    Pi.zero_apply, zero_apply]
  have h1' : (sphere3.Tu (c.u v) y) ((sphere3.j.J y) w) =
      jStd.J (c.u v y) ((sphere3.Tu (c.u v) y) w) := h1
  have hsq' : jStd.J (c.u v y) (jStd.J (c.u v y) ((sphere3.Tu (c.u v) y) w)) =
      -(sphere3.Tu (c.u v) y) w := hsq
  rw [h1', hsq', add_neg_cancel, smul_zero]

/-! ## 1. The domain and the centre -/

section Dom

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
/-- The domain `{‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}`. -/
local notation "UI" => ppDom VV (ntEuSc C) (ntA0 C) {x : (ntEuSc C) 0 | ‖x‖ < ntIdxRad C hcap}

lemma ntFin_isOpen : IsOpen UI := isOpen_ppDom (isOpen_lt continuous_norm continuous_const)

lemma ntFin_isScDomain : IsScDomain (parDom VV (ntEuSc C)) UI :=
  isScDomain_parU.inter_isOpen
    ((isOpen_lt continuous_norm continuous_const).preimage continuous_snd)

lemma ntFin_zero_mem : (0 : (parDom VV (ntEuSc C)) 0) ∈ UI := by
  refine ⟨?_, ?_⟩
  · change ‖(0 : VV)‖ < ntA0 C
    rw [norm_zero]; exact ntA0_pos C
  · change ‖(0 : (ntEuSc C) 0)‖ < ntIdxRad C hcap
    rw [norm_zero]; exact ntIdxRad_pos C hcap

lemma ntFin_zero_mem_lvl :
    (0 : (parDom VV (ntEuSc C)) 1) ∈ (parDom VV (ntEuSc C)).lvlSet UI 1 := by
  rw [ScBanach.mem_lvlSet, map_zero]
  exact ntFin_zero_mem C hcap

/-- The domain lies in the domain `ntDom C hcap` of `GWMemoir.isScSmooth_ntFill_dom`. -/
lemma ntFin_sub : UI ⊆ ntDom C hcap := fun p hp =>
  ⟨hp.1, (show ‖p.2‖ < ntRad C hcap from
    (hp.2 : ‖p.2‖ < _).trans_le ((ntIdxRad_le C hcap).trans (ntPtdRad_le C hcap)))⟩

/-- **The filled section vanishes at the centre**, for every `e`. -/
theorem ntFin_fill_centre (e : Fin T.k → SC 0) : ntFill C hcap e 0 = 0 := by
  have h0 : (0 : (parDom VV (ntEuSc C)) 0) = ((0 : VV), (0 : (ntEuSc C) 0)) := rfl
  rw [h0, ntFill_zero, ntN, map_zero, zero_add, ntDiscN]
  refine Finset.sum_eq_zero fun v _ => ?_
  have hq : ntFiQ C hcap v 0 = 0 := S2Q.qF_zero _ _ _ _ _ _ _ _ (ntFin_dbar_u c v)
  unfold ntFiPart
  rw [map_zero, hq, map_zero]

/-- **The linearization of the filled section at the centre on the domain `UI`**:
`D f̃(0, 0)(a, v) = D' v`, for smooth points `eⱼ`. -/
theorem ntFin_derivOpAt {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth)
    (hgs : IsScSmooth UI (ntFill C hcap e)) (p : (parDom VV (ntEuSc C)) 0) :
    derivOpAt hgs (ntFin_zero_mem_lvl C hcap) (parDom VV (ntEuSc C)).zero_mem_smoothLvl_one 0 p =
      ntD C 0 p.2 := by
  have hB := isScSmooth_ntFill_dom C hcap he
  have e1 : hgs = hB.of_subset (ntFin_isScDomain C hcap) (ntFin_sub C hcap) := rfl
  subst e1
  rw [derivOpAt_eq_of_subset (ntFin_isScDomain C hcap) (ntFin_sub C hcap) hB]
  exact nt_derivOpAt C hcap he _ p

end Dom

/-! ## 2. The chart-level statement -/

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

lemma ntFin_finiteDimensional : FiniteDimensional ℝ (ntKerSp C) :=
  Module.Finite.of_injective (ntKerEv3 C) (ntKerEv3_injective C)

lemma ntFin_index (hs : C.s ≤ 3) :
    (((finrank ℝ VV + finrank ℝ (ntKerSp C) : ℕ)) : ℤ) = 6 - 2 * (C.s : ℤ) + 2 * T.k := by
  rw [ntFin_finrank, nt_finrank_ker C hs]
  push_cast
  omega

variable {C hcap} in
/-- **The chart-level statement, for inputs with the first identity of the patching**: at the
centre `NTCentre.std T {v₀} hmn` with `p1NLoc`, `s ≤ 3` and the point `e₂` of `v₀` nodal, for
inputs `I` with `NTPtdZ1 I v` at every component and smooth points `eⱼ`, the filled section
`f̃ = ntFill C hcap e` on `U = {‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}` vanishes at the centre,
satisfies Propositions 4.7, 4.8, 4.23, 4.25 with the index `(6 − 2s) + 2 T.k`, and at the centre
its linearization is sc-Fredholm of that index, onto, with kernel `ℂ^{T.k} ⊕ ker D'` of
dimension `2 T.k + (6 − 2s)`; near the centre, every zero of `f̃` on `a = 0` is a smooth point at
which the linearization is onto with kernel of the same dimension. -/
theorem nt_main_of (hL : C.L = p1NLoc) (hs : C.s ≤ 3)
    (hend : T.endPt (v₀, true) ∈ T.X.nodalPts) {ι : Fin (T.k + 1) → ℕ}
    (I : NTPtdInputs C hcap ι) {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth)
    (hz : ∀ v, NTPtdZ1 I v) :
    ntFill C hcap e 0 = 0 ∧
    P1NCProps UI (ntFill C hcap e) (parA VV (ntEuSc C)) (parH VV (ntEuSc C))
      (6 - 2 * (C.s : ℤ) + 2 * T.k) ∧
    ∃ hgs : IsScSmooth UI (ntFill C hcap e),
      IsScFredholm (D0 hgs) ∧ scIndex (D0 hgs) = 6 - 2 * (C.s : ℤ) + 2 * T.k ∧
      (Surjective ((D0 hgs) 0) ∧
        LinearMap.ker ((D0 hgs) 0 : (PD) 0 →ₗ[ℝ] (ntFib C) 0) =
          (⊤ : Submodule ℝ VV).prod (ntKerSp C) ∧
        finrank ℝ (LinearMap.ker ((D0 hgs) 0 : (PD) 0 →ₗ[ℝ] (ntFib C) 0)) =
          2 * T.k + (6 - 2 * C.s) ∧
        finrank ℝ (ntKerSp C) = 6 - 2 * C.s ∧
        (∀ v ∈ ntKerSp C, (D0 hgs) 0 ((0 : VV), v) = 0) ∧
        ∀ a : VV, (D0 hgs) 0 (a, 0) = 0) ∧
      ∃ ρ > 0, ∀ z : (PD) 0, z ∈ UI → z ∈ parH VV (ntEuSc C) → ‖z‖ < ρ →
        ntFill C hcap e z = 0 →
        ∃ (x : (PD) 1) (hx : x ∈ (PD).lvlSet UI 1) (hs : x ∈ (PD).smoothLvl 1),
          (PD).toBase 1 x = z ∧ Surjective (derivOpAt hgs hx hs 0) ∧
          finrank ℝ (LinearMap.ker (derivOpAt hgs hx hs 0 : (PD) 0 →ₗ[ℝ] (ntFib C) 0)) =
            2 * T.k + (6 - 2 * C.s) := by
  have := ntFin_finiteDimensional C
  have hc := nt_core hL hs hend I he hz
  have hP := hc.props (ntFin_isOpen C hcap) (ntFin_zero_mem C hcap)
  have hK : finrank ℝ (ntKerSp C) = 6 - 2 * C.s := nt_finrank_ker C hs
  have hV : finrank ℝ VV = 2 * T.k := ntFin_finrank T.k
  have hP' : P1NCProps UI (ntFill C hcap e) (parA VV (ntEuSc C)) (parH VV (ntEuSc C))
      (((finrank ℝ VV + finrank ℝ (ntKerSp C) : ℕ)) : ℤ) := by
    rw [ntFin_index C hs]; exact hP
  obtain ⟨hgs, ⟨hker, hsurj, hfr⟩, ρ, hρ, H⟩ := nt_transversal (K := ntKerSp C) hP'
    (ntFin_zero_mem_lvl C hcap)
    (fun hgs p => by rw [ntFin_derivOpAt C hcap he hgs]; exact map_zero _)
    (fun hgs v => by rw [ntFin_derivOpAt C hcap he hgs]; exact LinearMap.mem_ker.symm)
  obtain ⟨hgs', -, -, -, -, hidx⟩ := id hP
  have hF := hidx 0 (ntFin_zero_mem_lvl C hcap) (PD).zero_mem_smoothLvl_one
  rw [hV, hK] at hfr
  refine ⟨ntFin_fill_centre C hcap e, hP, hgs, hF.1, hF.2,
    ⟨hsurj, hker, hfr, hK, fun v hv => ?_, fun a => ?_⟩, ρ, hρ, fun z hzU hzH hzρ hfz => ?_⟩
  · rw [ntFin_derivOpAt C hcap he hgs]; exact hv
  · rw [ntFin_derivOpAt C hcap he hgs]; exact map_zero _
  · obtain ⟨x, hx, hsx, hxz, h1, h2⟩ := H z hzU hzH hzρ hfz
    exact ⟨x, hx, hsx, hxz, h1, by rw [h2, hV, hK]⟩

variable {C hcap} in
/-- **The chart-level statement** (generalizing `GWMemoir.p1nca_main`): at the centre
`NTCentre.std T {v₀} hmn` with `p1NLoc`, `s ≤ 3` stabilization points and the point `e₂` of
`v₀` nodal, for smooth points `eⱼ`, the filled section `f̃ = ntFill C hcap e` on
`U = {‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}` vanishes at the centre, satisfies Propositions
4.7, 4.8, 4.23, 4.25 with the index `(6 − 2s) + 2 T.k`, and at the centre its linearization is
sc-Fredholm of that index, onto, with kernel `ℂ^{T.k} ⊕ ker D'` of dimension
`2 T.k + (6 − 2s)`, `dim ker D' = 6 − 2s`; near the centre, every zero of `f̃` on `a = 0` is a
smooth point at which the linearization is onto with kernel of the same dimension. -/
theorem nt_main (hL : C.L = p1NLoc) (hs : C.s ≤ 3) (hend : T.endPt (v₀, true) ∈ T.X.nodalPts)
    {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) :
    ntFill C hcap e 0 = 0 ∧
    P1NCProps UI (ntFill C hcap e) (parA VV (ntEuSc C)) (parH VV (ntEuSc C))
      (6 - 2 * (C.s : ℤ) + 2 * T.k) ∧
    ∃ hgs : IsScSmooth UI (ntFill C hcap e),
      IsScFredholm (D0 hgs) ∧ scIndex (D0 hgs) = 6 - 2 * (C.s : ℤ) + 2 * T.k ∧
      (Surjective ((D0 hgs) 0) ∧
        LinearMap.ker ((D0 hgs) 0 : (PD) 0 →ₗ[ℝ] (ntFib C) 0) =
          (⊤ : Submodule ℝ VV).prod (ntKerSp C) ∧
        finrank ℝ (LinearMap.ker ((D0 hgs) 0 : (PD) 0 →ₗ[ℝ] (ntFib C) 0)) =
          2 * T.k + (6 - 2 * C.s) ∧
        finrank ℝ (ntKerSp C) = 6 - 2 * C.s ∧
        (∀ v ∈ ntKerSp C, (D0 hgs) 0 ((0 : VV), v) = 0) ∧
        ∀ a : VV, (D0 hgs) 0 (a, 0) = 0) ∧
      ∃ ρ > 0, ∀ z : (PD) 0, z ∈ UI → z ∈ parH VV (ntEuSc C) → ‖z‖ < ρ →
        ntFill C hcap e z = 0 →
        ∃ (x : (PD) 1) (hx : x ∈ (PD).lvlSet UI 1) (hs : x ∈ (PD).smoothLvl 1),
          (PD).toBase 1 x = z ∧ Surjective (derivOpAt hgs hx hs 0) ∧
          finrank ℝ (LinearMap.ker (derivOpAt hgs hx hs 0 : (PD) 0 →ₗ[ℝ] (ntFib C) 0)) =
            2 * T.k + (6 - 2 * C.s) := by
  obtain ⟨ι, ⟨I⟩⟩ := ntPtd_inputs C hcap nt_std_main_id
  exact nt_main_of hL hs hend I he fun v => ntPtz_Z1_std hL I v

end Std

end GWMemoir

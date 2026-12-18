import GWMemoir.P1TSmTo3
import GWMemoir.P1NSmTo7
import GWMemoir.P1CptEtaTObj

/-!
# The charts at `D₁₂₃` and the smooth chart: the Möbius map `Θ_T` as a two-parameter family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

The Möbius map `Θ_T = M_{c(a)}⁻¹ ∘ M_{W_T(a, κ)}` of `GWMemoir.P1TSmTo3` sends `eᵢ` to
`χ⁻¹(c gᵢ⁰)`, `g⁰ = (1/λ, 0, 1/(λκ))`, `c = c(a)`.  It depends on two complex parameters; it
factors as
  `Θ_T(a, κ) = S_{c(a)} ∘ M_{V(κ)}`,
with `S_c(χ⁻¹ z) = χ⁻¹(c z)` the scaling (a Möbius map in `a` alone, `S_c = I_a ∘ J`, `J : z ↦ 1/z`,
`I_a : z ↦ c(a)/z`) and `V(κ) = (χ⁻¹(1/λ), χ⁻¹(0), χ⁻¹(1/(λκ)))` (a triple in `κ` alone).  So the
families of Theorem 2.55, which have one complex parameter, apply to each factor.

* `p1tsMobAut`: a Möbius map `z ↦ (pz + q)/(rz + t)` as a holomorphic automorphism;
* `p1tsS a = I_a ∘ J`: the scaling; **`p1tsS_chi`**: `S(χ⁻¹ z) = χ⁻¹(c(a) z)`; `p1tsSAut`;
  `p1tsSf`, **`contMDiffAt_p1tsSf`**: jointly `C^∞` on `0 < |a| < 1/2`;
* `p1tsV1 l κ`: the triple `V(κ)`; **`contMDiffAt_p1tsV1`**: `C^∞` in `κ` on `P1TripLam l`;
* `p1tsTh l a κ = S_a ∘ M_{V(κ)}`; **`p1tst_theta_eq`**: `M_{p1tstV} = p1tsTh` (so
  `Θ_T = p1tsTh` by `p1tst_theta`); **`p1tst_W_eq`**: `M_{W_T} = M_{c(a)} ∘ p1tsTh`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Möbius maps as holomorphic automorphisms -/

section Aut

variable {p q r t : ℂ}

/-- **The Möbius map `z ↦ (pz + q)/(rz + t)` as a holomorphic automorphism of `S²`**, `r ≠ 0`,
`pt - qr ≠ 0`. -/
def p1tsMobAut (hr : r ≠ 0) (hd : p * t - q * r ≠ 0) : HolAutS2 where
  φ := nodeSaMfd_mob p q r t
  ψ := (nodeSaMfd_mobD hr hd).symm
  smooth_φ := (nodeSaMfd_mobD hr hd).contMDiff
  smooth_ψ := (nodeSaMfd_mobD hr hd).symm.contMDiff
  left y := (nodeSaMfd_mobD hr hd).symm_apply_apply y
  right y := (nodeSaMfd_mobD hr hd).apply_symm_apply y
  holo y v := (congrArg (fun L => L v) (nodeSaMfd_mob_smooth hr hd y).2).symm

end Aut

/-! ## 2. The scaling `S_c(χ⁻¹ z) = χ⁻¹(c z)` -/

section Scale

/-- **The scaling `S_a = I_a ∘ J`**, `J : z ↦ 1/z`, `I_a : z ↦ c(a)/z`. -/
def p1tsS (a : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := (t4kJ a).trans (t4kI a)

lemma p1tsS_apply (a : ℂ) (y : S2) : p1tsS a y = t4kI a (t4kJ a y) := rfl

lemma p1ts_J_chi {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    t4kJ a (nodeU_chart.symm z) = nodeU_chart.symm (1 / z) := by
  rw [t4kJ_apply, nodeSaMfd_mob_of (nodeSa_chi_symm_ne z)
    (by rw [nodeSa_chi_chi_symm]; simpa using hz), nodeSa_chi_chi_symm]
  congr 1
  simp [nodeSaMfd_F]

lemma p1ts_J_zero (a : ℂ) : t4kJ a (nodeU_chart.symm 0) = -pt 2 := by
  rw [t4kJ_apply, nodeSaMfd_mob_pole (nodeSa_chi_symm_ne 0) (by rw [nodeSa_chi_chi_symm]; simp)]

/-- **`S_a(χ⁻¹ z) = χ⁻¹(c(a) z)`** for `0 < |a| < 1/2`. -/
theorem p1tsS_chi {a : ℂ} (ha : a ∈ t4kΛ) (z : ℂ) :
    p1tsS a (nodeU_chart.symm z) = nodeU_chart.symm (nodeSa_c a * z) := by
  rw [p1tsS_apply]
  by_cases hz : z = 0
  · subst hz
    rw [p1ts_J_zero, t4kI_neg ha, mul_zero, nodeSa_chi_symm_zero]
  · rw [p1ts_J_chi hz, t4kI_of ha (nodeSa_chi_symm_ne _)
      (by rw [nodeSa_chi_chi_symm]; exact one_div_ne_zero hz), nodeSa_chi_chi_symm]
    congr 1
    field_simp

lemma p1ts_J_ok : T4kOk 0 1 1 0 := t4kJ_ok

/-- **The scaling as a holomorphic automorphism**, for `0 < |a| < 1/2`. -/
def p1tsSAut {a : ℂ} (ha : a ∈ t4kΛ) : HolAutS2 :=
  p1MAutComp (p1tsMobAut p1ts_J_ok.1 p1ts_J_ok.2) (p1tsMobAut (t4kI_ok ha).1 (t4kI_ok ha).2)

lemma p1tsSAut_φ {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) : (p1tsSAut ha).φ y = p1tsS a y := by
  change nodeSaMfd_mob _ _ _ _ (nodeSaMfd_mob 0 1 1 0 y) = _
  rw [p1tsS_apply, t4kJ_apply, t4kN_apply (t4kI_ok ha)]

/-- The joint map of `S_a`. -/
def p1tsSf (q : ℂ × S2) : S2 := t4kIf (q.1, t4kJf q)

lemma p1tsS_eq_f {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) : p1tsS a y = p1tsSf (a, y) := by
  rw [p1tsS_apply, t4kJ_apply, t4kN_apply (t4kI_ok ha)]
  rfl

/-- **`(a, y) ↦ S_a(y)` is jointly `C^∞`** on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1tsSf {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ p1tsSf (a, y) :=
  t4k_comp_contMDiffAt (g := t4kJf) (f := t4kIf) (t4kJf_contMDiffAt a y) (t4kIf_contMDiffAt ha _)

/-- The joint map of `M_{c(a)} ∘ S_a`. -/
def p1tsMSf (q : ℂ × S2) : S2 := t4kMf (q.1, p1tsSf q)

lemma p1tsMS_eq_f {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    t4kM a (p1tsS a y) = p1tsMSf (a, y) := by
  rw [t4kM_apply_f ha, p1tsS_eq_f ha]
  rfl

/-- **`(a, y) ↦ M_{c(a)}(S_a(y))` is jointly `C^∞`** on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1tsMSf {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ p1tsMSf (a, y) :=
  t4k_comp_contMDiffAt (g := p1tsSf) (f := t4kMf) (contMDiffAt_p1tsSf ha y)
    (t4kMf_contMDiffAt ha _)

end Scale

/-! ## 3. The triple `V(κ)` -/

section V

variable {l κ : ℂ}

lemma p1ts_chi_symm_injective : Injective nodeU_chart.symm := fun x y e => by
  rw [← nodeSa_chi_chi_symm x, ← nodeSa_chi_chi_symm y, e]

lemma p1ts_inv_l_ne (h : P1TripLam l κ) : 1 / l ≠ 0 := one_div_ne_zero (p1tco_lam_ne_zero h)

lemma p1ts_inv_lk_ne (h : P1TripLam l κ) : 1 / (l * κ) ≠ 0 := one_div_ne_zero (p1em2_lk_ne h)

lemma p1ts_inv_l_ne_lk (h : P1TripLam l κ) : 1 / l ≠ 1 / (l * κ) := fun e => by
  have hl := p1tco_lam_ne_zero h
  have hk : κ ≠ 0 := fun h0 => p1em2_lk_ne h (by rw [h0, mul_zero])
  rw [div_eq_div_iff hl (mul_ne_zero hl hk), one_mul, one_mul] at e
  exact h.2.1 (mul_left_cancel₀ hl (e.trans (mul_one l).symm))

open Classical in
/-- **The triple `V(κ) = (χ⁻¹(1/λ), χ⁻¹(0), χ⁻¹(1/(λκ)))`**, a point of `Conf₃` for
`P1TripLam l κ`, extended by the standard triple. -/
def p1tsV1 (l κ : ℂ) : p1Conf3 :=
  if h : P1TripLam l κ then
    ⟨(nodeU_chart.symm (1 / l), nodeU_chart.symm 0, nodeU_chart.symm (1 / (l * κ))),
      fun e => p1ts_inv_l_ne h (p1ts_chi_symm_injective e),
      fun e => p1ts_inv_l_ne_lk h (p1ts_chi_symm_injective e),
      fun e => p1ts_inv_lk_ne h (p1ts_chi_symm_injective e).symm⟩
  else p1Std

lemma p1tsV1_val (h : P1TripLam l κ) :
    ((p1tsV1 l κ : p1Conf3) : S2 × S2 × S2) =
      (nodeU_chart.symm (1 / l), nodeU_chart.symm 0, nodeU_chart.symm (1 / (l * κ))) := by
  rw [p1tsV1, dif_pos h]

lemma p1Pt_p1tsV1 (h : P1TripLam l κ) (i : Fin 3) :
    p1Pt (p1tsV1 l κ) i = nodeU_chart.symm (p1crsGPos 1 l κ i) := by
  have e := p1tsV1_val h
  fin_cases i
  · exact congrArg Prod.fst e
  · exact congrArg (fun x : S2 × S2 × S2 => x.2.1) e
  · exact congrArg (fun x : S2 × S2 × S2 => x.2.2) e

lemma p1ts_contMDiffAt_chi_inv_lk (h : P1TripLam l κ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun κ : ℂ => nodeU_chart.symm (1 / (l * κ))) κ := by
  have h1 : ContDiffAt ℝ ∞ (fun κ : ℂ => l * κ) κ := contDiffAt_const.mul contDiffAt_id
  have h2 : ContDiffAt ℝ ∞ (fun κ : ℂ => 1 / (l * κ)) κ := by
    simp only [one_div]
    exact h1.inv (p1em2_lk_ne h)
  exact (contMDiff_holChart_symm (-1) (by norm_num)).contMDiffAt.comp κ h2.contMDiffAt

/-- **`κ ↦ V(κ)` is `C^∞`** into `Conf₃` on `P1TripLam l`. -/
theorem contMDiffAt_p1tsV1 (h : P1TripLam l κ) :
    ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞ (p1tsV1 l) κ := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞ (fun κ : ℂ =>
      (nodeU_chart.symm (1 / l), nodeU_chart.symm 0, nodeU_chart.symm (1 / (l * κ)))) κ :=
    contMDiffAt_const.prodMk (contMDiffAt_const.prodMk (p1ts_contMDiffAt_chi_inv_lk h))
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [(p1cet_isOpen_lam l).mem_nhds h] with κ' hκ'
  exact p1tsV1_val hκ'

/-- **`(κ, y) ↦ M_{V(κ)}(y)` is jointly `C^∞`** on `P1TripLam l`. -/
theorem contMDiffAt_p1tsMobV1 (h : P1TripLam l κ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => p1Mob (p1tsV1 l q.1) q.2) (κ, y) := by
  have hp : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × S2 => ((p1tsV1 l q.1, q.2) : p1Conf3 × S2)) (κ, y) :=
    ((contMDiffAt_p1tsV1 h).comp (κ, y) contMDiffAt_fst).prodMk contMDiffAt_snd
  have hc : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        (fun q : ℂ × S2 => ((p1tsV1 l q.1, q.2) : p1Conf3 × S2))) (κ, y) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (κ, y) (contMDiff_p1Mob _) hp
  exact hc

end V

/-! ## 4. `Θ_T = S_a ∘ M_{V(κ)}` -/

section Th

variable {a l κ : ℂ}

/-- **`Θ_T(a, κ) = S_a ∘ M_{V(κ)}`.** -/
def p1tsTh (l a κ : ℂ) (y : S2) : S2 := p1tsS a (p1Mob (p1tsV1 l κ) y)

lemma p1crsGPos_one (c l κ : ℂ) (i : Fin 3) :
    c * p1crsGPos 1 l κ i = p1crsGPos c l κ i := by
  fin_cases i <;> simp [p1crsGPos, div_eq_mul_inv]

/-- **The Möbius map `M_{p1tstV}` is `S_a ∘ M_{V(κ)}`.** -/
theorem p1tst_theta_eq (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) (y : S2) :
    p1Mob (p1tstV a l κ ha0 ha h) y = p1tsTh l a κ y := by
  have hΛ : a ∈ t4kΛ := ⟨ha0, ha⟩
  have hu := p1Mob_unique (p1tstV a l κ ha0 ha h)
    (p1MAutComp (p1MobAut (p1tsV1 l κ)) (p1tsSAut hΛ)) fun i => by
      change (p1tsSAut hΛ).φ (p1Mob (p1tsV1 l κ) (pt i)) = _
      rw [p1tsSAut_φ, p1Mob_eval, p1Pt_p1tsV1 h, p1tsS_chi hΛ, p1crsGPos_one, p1tstV_eq]
  have e := congrFun hu y
  change (p1tsSAut hΛ).φ (p1Mob (p1tsV1 l κ) y) = _ at e
  rw [p1tsSAut_φ] at e
  exact e.symm

/-- **`Θ_T = M_{c(a)}⁻¹ ∘ M_{W_T} = S_a ∘ M_{V(κ)}`.** -/
theorem p1tst_theta_th (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) (y : S2) :
    nodeSa_mobInv (nodeSa_c a) (p1Mob (p1tstW a l κ ha0 ha h) y) = p1tsTh l a κ y := by
  rw [p1tst_theta, p1tst_theta_eq]

/-- **`M_{W_T(a, κ)} = M_{c(a)} ∘ S_a ∘ M_{V(κ)}`.** -/
theorem p1tst_W_eq (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) (y : S2) :
    p1Mob (p1tstW a l κ ha0 ha h) y = t4kM a (p1tsTh l a κ y) := by
  rw [t4kM_eq ⟨ha0, ha⟩, ← p1tst_theta_th ha0 ha h,
    nodeSa_mob_mobInv (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)]

end Th

end GWMemoir

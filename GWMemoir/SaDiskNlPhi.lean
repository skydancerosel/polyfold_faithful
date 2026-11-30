import GWMemoir.SaDiskNlPhiPar

/-!
# Lemma 3.14 for the Möbius coordinates at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemma 3.14
(pp. 70–71), for the standard small disk structure `D` and the structure `D'` of
`GWMemoir.SaDiskNlDisks`, with the coordinates `h_{β_x} ∘ χ`, `h_{β_y} ∘ χ` at the nodal points,
`h_β(z) = z / (1 + β z)`, `0 < |β| ≤ 1`.

* `sdnl_ND w`: the Möbius map `N_w(z) = (1 - i)(z - w)/((1 - w)(z - i))` of `S²`, with
  `1, i, w ↦ 1, ∞, 0`, as a holomorphic diffeomorphism.
* **`sdnl_μ`**: `μ = h_x ∘ N_P⁻¹ ∘ N_c`, a holomorphic diffeomorphism of `S²` with
  `μ(1, i, c, -ic) = (h_x(1), h_x(i), uA, uB)` (`sdnl_μ_pt0`, `sdnl_μ_pt1`, `sdnl_μ_c`,
  `sdnl_μ_c'`), where `u = c(a')`; the last one is the cross-ratio condition `N_P(Q) = κ(c)` of
  `GWMemoir.SaDiskNlPhiPar`.
* **`sdnl_φ`**: `φ_a = Φ'_{a'}⁻¹ ∘ μ ∘ Φ_a : S_a → S'_{a'}`, bijective, smooth and holomorphic
  for `j(a)` and `j'(a')` (`sdnl_φ_holo`), and it maps the marked points of `S_a` to those of
  `S'_{a'}` (`sdnl_φ_marked`).
* **`memoir_lemma_3_14_node_mob_phi_partial`**: Lemma 3.14 between `D` and `D'` on a punctured
  disc `0 < |a| < ε`: `a ↦ a'(a)` is smooth there with `0 < |a'| < 1/2`, and `φ_a` is a
  bijection, smooth, holomorphic and keeps the marked points.  The value `a'(0) = 0` and the
  smoothness of `a ↦ a'` at `a = 0` through the gluing profile are not part of the statement.
* **`memoir_lemma_3_14_node_mob_phi_witness_partial`**: at `β_x = β_y = -1`,
  `h(z) = z / (1 - z) = z + z² + …`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Holomorphic diffeomorphisms of `S²` -/

/-- A diffeomorphism of `S²` is holomorphic: `Tf ∘ j = j ∘ Tf`. -/
def sdnl_IsHolo (f : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) : Prop :=
  ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f : S2 → S2) y).comp (jStdMap y) =
    (jStdMap (f y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f : S2 → S2) y)

lemma sdnl_IsHolo_trans {f g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} (hf : sdnl_IsHolo f)
    (hg : sdnl_IsHolo g) : sdnl_IsHolo (f.trans g) := fun y => by
  have df : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f : S2 → S2) y :=
    f.contMDiff.mdifferentiableAt (by simp)
  have dg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g : S2 → S2) (f y) :=
    g.contMDiff.mdifferentiableAt (by simp)
  rw [Diffeomorph.coe_trans, mfderiv_comp y dg df]
  ext v
  have hf' : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f : S2 → S2) y (jStdMap y v) =
      jStdMap (f y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f : S2 → S2) y v) :=
    congrArg (fun L => L v) (hf y)
  have hg' : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g : S2 → S2) (f y)
      (jStdMap (f y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f : S2 → S2) y v)) =
      jStdMap (g (f y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g : S2 → S2) (f y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f : S2 → S2) y v)) :=
    congrArg (fun L => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f : S2 → S2) y v)) (hg (f y))
  show mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g : S2 → S2) (f y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f : S2 → S2) y (jStdMap y v)) =
    jStdMap (g (f y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g : S2 → S2) (f y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f : S2 → S2) y v))
  rw [hf', hg']

lemma sdnl_symm_eq (f : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) {x y : S2} (h : f y = x) :
    f.symm x = y := by rw [← h, Diffeomorph.symm_apply_apply]

lemma sdnl_IsHolo_MDsymm {β : ℂ} (hβ0 : β ≠ 0) : sdnl_IsHolo (sdnl_MD hβ0).symm :=
  sdnl_Minv_holo hβ0

lemma sdnl_pt0_eq : nodeU_chart.symm 1 = pt 0 := by
  rw [← nodeU_chart_pt0]; exact nodeU_chart.left_inv (nodeU_pt_mem_source 0 (by decide))

lemma sdnl_pt1_eq : nodeU_chart.symm I = pt 1 := by
  rw [← nodeU_chart_pt1]; exact nodeU_chart.left_inv (nodeU_pt_mem_source 1 (by decide))

lemma sdnl_one_sub_I : (1 : ℂ) - I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this

/-! ## 2. The Möbius map `N_w` with `1, i, w ↦ 1, ∞, 0` -/

section N

variable {w : ℂ} (hw1 : w ≠ 1) (hwi : w ≠ I)

include hw1 in
lemma sdnl_N_r : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw1)

include hw1 hwi in
lemma sdnl_N_d : (1 - I) * (-I * (1 - w)) - -((1 - I) * w) * (1 - w) ≠ 0 := by
  rw [show (1 - I) * (-I * (1 - w)) - -((1 - I) * w) * (1 - w) = (1 - I) * (1 - w) * (w - I) by
    ring]
  exact mul_ne_zero (mul_ne_zero sdnl_one_sub_I (sdnl_N_r hw1)) (sub_ne_zero.2 hwi)

/-- **`N_w(z) = (1 - i)(z - w)/((1 - w)(z - i))`** as a diffeomorphism of `S²`. -/
def sdnl_ND : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (sdnl_N_r hw1) (sdnl_N_d hw1 hwi)

lemma sdnl_ND_apply (y : S2) :
    sdnl_ND hw1 hwi y = nodeSaMfd_mob (1 - I) (-((1 - I) * w)) (1 - w) (-I * (1 - w)) y := rfl

lemma sdnl_IsHolo_ND : sdnl_IsHolo (sdnl_ND hw1 hwi) := fun y =>
  (nodeSaMfd_mob_smooth (sdnl_N_r hw1) (sdnl_N_d hw1 hwi) y).2

lemma sdnl_IsHolo_ND_symm : sdnl_IsHolo (sdnl_ND hw1 hwi).symm := fun y =>
  (nodeSaMfd_mob_smooth (p := -I * (1 - w)) (q := -(-((1 - I) * w))) (r := -(1 - w))
    (t := 1 - I) (neg_ne_zero.2 (sdnl_N_r hw1))
    (by rw [nodeSaMfd_hd']; exact sdnl_N_d hw1 hwi) y).2

include hw1 in
lemma sdnl_N_pole : -(-I * (1 - w)) / (1 - w) = I := by
  rw [neg_mul, neg_neg, mul_div_assoc, div_self (sdnl_N_r hw1), mul_one]

lemma sdnl_ND_chi {z : ℂ} (hz : z ≠ I) :
    sdnl_ND hw1 hwi (nodeU_chart.symm z) = nodeU_chart.symm
      (nodeSaMfd_F (1 - I) (-((1 - I) * w)) (1 - w) (-I * (1 - w)) z) := by
  rw [sdnl_ND_apply, nodeSaMfd_mob_of (nodeSa_chi_symm_ne z), nodeSa_chi_chi_symm]
  rw [nodeSa_chi_chi_symm, sdnl_N_pole hw1]; exact hz

lemma sdnl_ND_pt0 : sdnl_ND hw1 hwi (pt 0) = pt 0 := by
  have h1 : (1 : ℂ) ≠ I := fun h => by have := congrArg Complex.im h; simp at this
  rw [← sdnl_pt0_eq, sdnl_ND_chi hw1 hwi h1, nodeSaMfd_F]
  congr 1
  rw [div_eq_one_iff_eq]
  · ring
  · rw [show (1 - w) * 1 + -I * (1 - w) = (1 - I) * (1 - w) by ring]
    exact mul_ne_zero sdnl_one_sub_I (sdnl_N_r hw1)

lemma sdnl_ND_pt1 : sdnl_ND hw1 hwi (pt 1) = -pt 2 := by
  rw [← sdnl_pt1_eq, sdnl_ND_apply, nodeSaMfd_mob_pole (nodeSa_chi_symm_ne I)]
  rw [nodeSa_chi_chi_symm, sdnl_N_pole hw1]

lemma sdnl_ND_w : sdnl_ND hw1 hwi (nodeU_chart.symm w) = pt 2 := by
  rw [sdnl_ND_chi hw1 hwi hwi, nodeSaMfd_F, ← nodeSa_chi_symm_zero]
  congr 1
  rw [div_eq_zero_iff]; left; ring

end N

/-! ## 3. The map `μ` -/

section Mu

variable {βx βy : ℂ} (hβx0 : βx ≠ 0) (hβy0 : βy ≠ 0) (hβx : ‖βx‖ ≤ 1) (hβy : ‖βy‖ ≤ 1)
  {a : ℂ} (hg : sdnl_Good βx βy a)

/-- `u = U(κ(c(a))) = c(a')`. -/
abbrev sdnl_u (βx βy a : ℂ) : ℂ := sdnl_U βx βy (nodeSa_kappa (nodeSa_c a))

include hg in
lemma sdnl_Good_ne : a ≠ 0 := hg.1

include hg in
lemma sdnl_Good_lt : ‖a‖ < 1 / 2 := hg.2.1

include hg in
lemma sdnl_Good_ne' : sdnl_a' βx βy a ≠ 0 := (sdnl_Good_spec hg).2.2.1

include hg in
lemma sdnl_Good_lt' : ‖sdnl_a' βx βy a‖ < 1 / 2 := (sdnl_Good_spec hg).2.2.2.1

include hg in
lemma sdnl_norm_c4 : ‖nodeSa_c a‖ < 1 / 4 := nodeSa_norm_c_lt hg.1 hg.2.1

include hg in
lemma sdnl_norm_u8 : ‖sdnl_u βx βy a‖ < 1 / 8 := hg.2.2.2.2.trans sdnl_η_lt

lemma sdnl_ne_of_small {z : ℂ} (hz : ‖z‖ < 1 / 2) : z ≠ 1 ∧ z ≠ I :=
  ⟨sdnl_ne_of_norm hz (norm_one), sdnl_ne_of_norm hz norm_I⟩

include hg in
lemma sdnl_c_ne : nodeSa_c a ≠ 1 ∧ nodeSa_c a ≠ I :=
  sdnl_ne_of_small (by linarith [sdnl_norm_c4 hg])

include hg hβx hβy in
lemma sdnl_d1 : 1 - βx * (sdnl_u βx βy a * sdnl_A βy) ≠ 0 ∧
    ‖sdnl_P βx βy (sdnl_u βx βy a)‖ < 1 / 2 :=
  sdnl_small hβx (sdnl_norm_A βy hβy) (sdnl_norm_u8 hg)

include hg hβx hβy in
lemma sdnl_d2 : 1 - βx * (sdnl_u βx βy a * sdnl_B βy) ≠ 0 ∧
    ‖sdnl_Q βx βy (sdnl_u βx βy a)‖ < 1 / 2 :=
  sdnl_small hβx (sdnl_norm_B βy hβy) (sdnl_norm_u8 hg)

/-- **`μ = h_x ∘ N_P⁻¹ ∘ N_c`**, `c = c(a)`, `P = P(u)`. -/
def sdnl_μ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  (sdnl_ND (sdnl_c_ne hg).1 (sdnl_c_ne hg).2).trans
    ((sdnl_ND (sdnl_ne_of_small (sdnl_d1 hβx hβy hg).2).1
      (sdnl_ne_of_small (sdnl_d1 hβx hβy hg).2).2).symm.trans (sdnl_MD hβx0).symm)

lemma sdnl_μ_apply (y : S2) : sdnl_μ hβx0 hβx hβy hg y = (sdnl_MD hβx0).symm
    ((sdnl_ND (sdnl_ne_of_small (sdnl_d1 hβx hβy hg).2).1
      (sdnl_ne_of_small (sdnl_d1 hβx hβy hg).2).2).symm
      (sdnl_ND (sdnl_c_ne hg).1 (sdnl_c_ne hg).2 y)) := rfl

lemma sdnl_IsHolo_μ : sdnl_IsHolo (sdnl_μ hβx0 hβx hβy hg) :=
  sdnl_IsHolo_trans (sdnl_IsHolo_ND _ _)
    (sdnl_IsHolo_trans (sdnl_IsHolo_ND_symm _ _) (sdnl_IsHolo_MDsymm hβx0))

lemma sdnl_μ_pt0 : sdnl_μ hβx0 hβx hβy hg (pt 0) = (sdnl_MD hβx0).symm (pt 0) := by
  rw [sdnl_μ_apply, sdnl_ND_pt0, sdnl_symm_eq _ (sdnl_ND_pt0 _ _)]

lemma sdnl_μ_pt1 : sdnl_μ hβx0 hβx hβy hg (pt 1) = (sdnl_MD hβx0).symm (pt 1) := by
  rw [sdnl_μ_apply, sdnl_ND_pt1, sdnl_symm_eq _ (sdnl_ND_pt1 _ _)]

lemma sdnl_Minv_P {C : ℂ} (hd : 1 - βx * (sdnl_u βx βy a * C) ≠ 0) :
    (sdnl_MD hβx0).symm (nodeU_chart.symm (sdnl_u βx βy a * C /
      (1 - βx * (sdnl_u βx βy a * C)))) = nodeU_chart.symm (sdnl_u βx βy a * C) := by
  rw [← sdnl_M_chi hβx0 hd, ← sdnl_MD_apply hβx0, Diffeomorph.symm_apply_apply]

lemma sdnl_μ_c : sdnl_μ hβx0 hβx hβy hg (nodeU_chart.symm (nodeSa_c a)) =
    nodeU_chart.symm (sdnl_u βx βy a * sdnl_A βy) := by
  rw [sdnl_μ_apply, sdnl_ND_w, ← sdnl_Minv_P hβx0 (sdnl_d1 hβx hβy hg).1]
  congr 1
  exact sdnl_symm_eq _ (sdnl_ND_w _ _)

lemma sdnl_F_kappa {c : ℂ} (hc : ‖c‖ < 1 / 4) :
    nodeSaMfd_F (1 - I) (-((1 - I) * c)) (1 - c) (-I * (1 - c)) (-I * c) = nodeSa_kappa c := by
  have hc1 : ‖c‖ < 1 := by linarith
  have h1 : 1 + c ≠ 0 := fun h => by
    have : c = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hc; linarith
  have h2 : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm (sdnl_ne_of_norm (by linarith) norm_one))
  have hden : (1 - c) * (-I * c) + -I * (1 - c) = -I * ((1 - c) * (1 + c)) := by ring
  rw [nodeSaMfd_F, nodeSa_kappa, hden, div_eq_div_iff (mul_ne_zero (neg_ne_zero.2 I_ne_zero)
    (mul_ne_zero h2 h1)) (nodeSa_one_sub_sq_ne hc1)]
  ring_nf
  try simp only [I_sq]
  try ring_nf

lemma sdnl_μ_c' : sdnl_μ hβx0 hβx hβy hg (nodeU_chart.symm (-I * nodeSa_c a)) =
    nodeU_chart.symm (sdnl_u βx βy a * sdnl_B βy) := by
  have hc := sdnl_norm_c4 hg
  have hI : -I * nodeSa_c a ≠ I := fun h => by
    have : ‖-I * nodeSa_c a‖ = 1 := by rw [h, norm_I]
    rw [norm_mul, norm_neg, norm_I, one_mul] at this; linarith
  rw [sdnl_μ_apply, sdnl_ND_chi _ _ hI, sdnl_F_kappa hc,
    ← sdnl_Minv_P hβx0 (sdnl_d2 hβx hβy hg).1]
  congr 1
  apply sdnl_symm_eq
  obtain ⟨-, hq, -⟩ := sdnl_Good_spec hg
  have hQI : sdnl_Q βx βy (sdnl_u βx βy a) ≠ I :=
    (sdnl_ne_of_small (sdnl_d2 hβx hβy hg).2).2
  have hP1 := (sdnl_ne_of_small (sdnl_d1 hβx hβy hg).2).1
  have h3 : (1 - sdnl_P βx βy (sdnl_u βx βy a)) * sdnl_Q βx βy (sdnl_u βx βy a) +
      -I * (1 - sdnl_P βx βy (sdnl_u βx βy a)) ≠ 0 := by
    rw [show (1 - sdnl_P βx βy (sdnl_u βx βy a)) * sdnl_Q βx βy (sdnl_u βx βy a) +
      -I * (1 - sdnl_P βx βy (sdnl_u βx βy a)) = (1 - sdnl_P βx βy (sdnl_u βx βy a)) *
        (sdnl_Q βx βy (sdnl_u βx βy a) - I) by ring]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hP1)) (sub_ne_zero.2 hQI)
  change sdnl_ND _ _ (nodeU_chart.symm (sdnl_Q βx βy (sdnl_u βx βy a))) = _
  rw [sdnl_ND_chi _ _ hQI, sdnl_F_PQ βx βy hq (sdnl_d1 hβx hβy hg).1 (sdnl_d2 hβx hβy hg).1 h3]

end Mu

/-! ## 4. The marked points under `Φ_a` and `Φ'_{a'}` -/

section Marked

lemma sdnl_sig_Minv {β : ℂ} (hβ0 : β ≠ 0) {w : ℂ} (hw0 : w ≠ 0) :
    sig ((sdnl_MD hβ0).symm (nodeU_chart.symm w)) = (1 + β * w) / w := by
  by_cases h : 1 + β * w = 0
  · have e : sdnl_MD hβ0 (-pt 2) = nodeU_chart.symm w := by
      rw [sdnl_MD_apply, sdnl_M, nodeSaMfd_mob_neg]
      congr 1
      rw [div_eq_iff (neg_ne_zero.2 hβ0)]
      linear_combination h
    rw [← e, Diffeomorph.symm_apply_apply, nodeSa_sig_neg_pt2, h, zero_div]
  · rw [sdnl_M_symm_chi hβ0 h, sdnl_h, sdlJ_sig_chi_symm (div_ne_zero hw0 h), inv_div]

lemma sdnl_sig_A {β : ℂ} (hβ0 : β ≠ 0) : sig ((sdnl_MD hβ0).symm (pt 0)) = sdnl_A β := by
  rw [← sdnl_pt0_eq, sdnl_sig_Minv hβ0 one_ne_zero, sdnl_A]; ring

lemma sdnl_sig_B {β : ℂ} (hβ0 : β ≠ 0) : sig ((sdnl_MD hβ0).symm (pt 1)) = sdnl_B β := by
  rw [← sdnl_pt1_eq, sdnl_sig_Minv hβ0 I_ne_zero, sdnl_B, div_eq_iff I_ne_zero]
  ring_nf
  try simp only [I_sq]
  try ring_nf

end Marked

/-! ## 5. The map `φ_a` -/

section Phi

variable {βx βy : ℂ} (hβx0 : βx ≠ 0) (hβy0 : βy ≠ 0) (hβx : ‖βx‖ ≤ 1) (hβy : ‖βy‖ ≤ 1)
  {a : ℂ} (hg : sdnl_Good βx βy a)

/-- The target Riemann surface `S'_{a'}`, `a' = a'(a)`. -/
abbrev sdnl_S' : Type :=
  SdnlM hβx0 hβy0 hβx hβy (sdnl_Good_ne' hg) (sdnl_Good_lt' hg)

/-- The source Riemann surface `S_a`. -/
abbrev sdnl_S (hg : sdnl_Good βx βy a) : Type := NodeSaM a (sdnl_Good_ne hg) (sdnl_Good_lt hg)

local notation "ΦS" => (nodeSaMfd_Phi (ha0 := sdnl_Good_ne hg) (ha := sdnl_Good_lt hg))
local notation "Φ'" => sdnl_Phi'_diffeo hβx0 hβy0 hβx hβy (sdnl_Good_ne' hg)
  (sdnl_Good_lt' hg)
local notation "μ" => sdnl_μ hβx0 hβx hβy hg

/-- **`φ_a = Φ'_{a'}⁻¹ ∘ μ ∘ Φ_a : S_a → S'_{a'}`.** -/
def sdnl_φ (x : sdnl_S hg) : sdnl_S' hβx0 hβy0 hβx hβy hg := (Φ').symm (μ (ΦS x))

lemma sdnl_φ_eq (x : sdnl_S hg) : Φ' (sdnl_φ hβx0 hβy0 hβx hβy hg x) = μ (ΦS x) :=
  (Φ').apply_symm_apply _

theorem sdnl_φ_bijective : Bijective (sdnl_φ hβx0 hβy0 hβx hβy hg) :=
  (Φ').symm.bijective.comp ((μ).bijective.comp (ΦS).bijective)

/-- **`φ_a` is smooth.** -/
theorem sdnl_φ_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (sdnl_φ hβx0 hβy0 hβx hβy hg) :=
  (Φ').symm.contMDiff.comp ((μ).contMDiff.comp (ΦS).contMDiff)

/-- **`φ_a : (S_a, j(a)) → (S'_{a'}, j'(a'))` is holomorphic.** -/
theorem sdnl_φ_holo (x : sdnl_S hg) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ hβx0 hβy0 hβx hβy hg) x).comp
        ((nodeSaMfd_j : AlmostComplexStructure E2 (sdnl_S hg)).J x) =
      ((sdnl_j hβx0 hβy0 hβx hβy (sdnl_Good_ne' hg) (sdnl_Good_lt' hg)).J
          (sdnl_φ hβx0 hβy0 hβx hβy hg x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ hβx0 hβy0 hβx hβy hg) x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ hβx0 hβy0 hβx hβy hg) x :=
    (sdnl_φ_smooth hβx0 hβy0 hβx hβy hg x).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Φ' : sdnl_S' hβx0 hβy0 hβx hβy hg → S2)
      (sdnl_φ hβx0 hβy0 hβx hβy hg x) := (Φ').contMDiff.mdifferentiableAt (by simp)
  have hd3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (μ : S2 → S2) (ΦS x) :=
    (μ).contMDiff.mdifferentiableAt (by simp)
  have hd4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ΦS : sdnl_S hg → S2) x :=
    (ΦS).contMDiff.mdifferentiableAt (by simp)
  have hc : (Φ' : sdnl_S' hβx0 hβy0 hβx hβy hg → S2) ∘ sdnl_φ hβx0 hβy0 hβx hβy hg =
      μ ∘ ΦS := funext fun y => sdnl_φ_eq hβx0 hβy0 hβx hβy hg y
  have e1 := mfderiv_comp x hd2 hd1
  rw [hc, mfderiv_comp x hd3 hd4, sdlJ_mfderiv, nodeSaMfd_mfderiv_Phi] at e1
  have e2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ hβx0 hβy0 hβx hβy hg) x =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (μ : S2 → S2) (ΦS x) :=
    ContinuousLinearMap.ext fun v => (congrArg (fun f => f v) e1).symm
  have h' : sdnl_e hβx0 hβy0 hβx hβy (sdnl_Good_ne' hg) (sdnl_Good_lt' hg)
      (sdnl_φ hβx0 hβy0 hβx hβy hg x) = μ (ΦS x) := sdnl_φ_eq hβx0 hβy0 hβx hβy hg x
  rw [e2, nodeSaMfd_j_apply, sdlJ_j_apply, h']
  exact sdnl_IsHolo_μ hβx0 hβx hβy hg (ΦS x)

/-- `μ ∘ Φ_a` and `Φ'_{a'}` agree on the marked points. -/
lemma sdnl_μ_marked (i : Fin 4) :
    μ (ΦS (nodeU_markedSa nodeU_stdDisks (glLength a) i)) =
      Φ' (nodeU_markedSa (sdnl_Disks hβx0 hβy0 hβx hβy) (glLength (sdnl_a' βx βy a)) i) := by
  obtain ⟨-, -, -, -, hc'⟩ := sdnl_Good_spec hg
  show μ (nodeSa_Phi a (nodeU_markedSa nodeU_stdDisks (glLength a) i)) =
    sdnl_Phi' hβx0 hβy0 hβx hβy (sdnl_a' βx βy a)
      (nodeU_markedSa (sdnl_Disks hβx0 hβy0 hβx hβy) (glLength (sdnl_a' βx βy a)) i)
  fin_cases i
  · exact sdnl_μ_pt0 hβx0 hβx hβy hg
  · exact sdnl_μ_pt1 hβx0 hβx hβy hg
  · change μ (nodeU_chart.symm (nodeSa_c a * sig (pt 0))) =
      nodeU_chart.symm (nodeSa_c (sdnl_a' βx βy a) * sig ((sdnl_MD hβy0).symm (pt 0)))
    rw [nodeSa_sig_pt0, mul_one, sdnl_μ_c, hc', sdnl_sig_A]
  · change μ (nodeU_chart.symm (nodeSa_c a * sig (pt 1))) =
      nodeU_chart.symm (nodeSa_c (sdnl_a' βx βy a) * sig ((sdnl_MD hβy0).symm (pt 1)))
    rw [nodeSa_sig_pt1, mul_comm, sdnl_μ_c', hc', sdnl_sig_B]

/-- **`φ_a` keeps the marked points**: `φ_a(M_a) = M'_{a'}`, point by point. -/
theorem sdnl_φ_marked (i : Fin 4) :
    sdnl_φ hβx0 hβy0 hβx hβy hg (nodeU_markedSa nodeU_stdDisks (glLength a) i) =
      nodeU_markedSa (sdnl_Disks hβx0 hβy0 hβx hβy) (glLength (sdnl_a' βx βy a)) i := by
  have h := sdnl_μ_marked hβx0 hβy0 hβx hβy hg i
  unfold sdnl_φ
  rw [h]
  exact (Φ').symm_apply_apply _

end Phi

/-! ## 6. Lemma 3.14 between `D` and `D'`, and the witness -/

/-- **Lemma 3.14 between the standard structure `D` and the structure `D'` with the Möbius
coordinates `h_{β_x}`, `h_{β_y}` at the nodal points, on a punctured disc.**  There is
`ε ∈ (0, 1/2]` such that `a ↦ a'(a) = c⁻¹(U(κ(c(a))))` is smooth on `0 < |a| < ε`, and for every
such `a`: `0 < |a'| < 1/2`, and `φ_a : (S_a, j(a)) → (S'_{a'}, j'(a'))` is a bijection, smooth,
holomorphic, and maps each marked point of `S_a` to the corresponding marked point of `S'_{a'}`.
The value `a'(0) = 0` and the smoothness of `a ↦ a'` at `0` through the gluing profile are not
part of this statement. -/
theorem memoir_lemma_3_14_node_mob_phi_partial {βx βy : ℂ} (hβx0 : βx ≠ 0) (hβy0 : βy ≠ 0)
    (hβx : ‖βx‖ ≤ 1) (hβy : ‖βy‖ ≤ 1) :
    ∃ ε > 0, ε ≤ 1 / 2 ∧ ContDiffOn ℝ ∞ (sdnl_a' βx βy) {a : ℂ | a ≠ 0 ∧ ‖a‖ < ε} ∧
      ∀ a : ℂ, a ≠ 0 → ‖a‖ < ε → ∃ hg : sdnl_Good βx βy a,
        sdnl_a' βx βy a ≠ 0 ∧ ‖sdnl_a' βx βy a‖ < 1 / 2 ∧
        Bijective (sdnl_φ hβx0 hβy0 hβx hβy hg) ∧
        ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (sdnl_φ hβx0 hβy0 hβx hβy hg) ∧
        (∀ x : sdnl_S hg,
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ hβx0 hβy0 hβx hβy hg) x).comp
              ((nodeSaMfd_j : AlmostComplexStructure E2 (sdnl_S hg)).J x) =
            ((sdnl_j hβx0 hβy0 hβx hβy (sdnl_Good_ne' hg)
                (sdnl_Good_lt' hg)).J (sdnl_φ hβx0 hβy0 hβx hβy hg x)).comp
              (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ hβx0 hβy0 hβx hβy hg) x)) ∧
        ∀ i : Fin 4, sdnl_φ hβx0 hβy0 hβx hβy hg
            (nodeU_markedSa nodeU_stdDisks (glLength a) i) =
          nodeU_markedSa (sdnl_Disks hβx0 hβy0 hβx hβy) (glLength (sdnl_a' βx βy a)) i := by
  obtain ⟨ε, hε, hε2, hgood, hsm⟩ := sdnl_exists_eps (βx := βx) (βy := βy)
  refine ⟨ε, hε, hε2, hsm, fun a ha0 ha => ?_⟩
  have hg := hgood a ha0 ha
  obtain ⟨-, -, h1, h2, -⟩ := sdnl_Good_spec hg
  exact ⟨hg, h1, h2, sdnl_φ_bijective hβx0 hβy0 hβx hβy hg,
    sdnl_φ_smooth hβx0 hβy0 hβx hβy hg, sdnl_φ_holo hβx0 hβy0 hβx hβy hg,
    sdnl_φ_marked hβx0 hβy0 hβx hβy hg⟩

/-- **The witness, partial**: at `β_x = β_y = -1`, the coordinate change at both nodal points is
`h(z) = z / (1 - z) = z + z² + …`, not a scaling near `0`, and there is a nonzero parameter `a`
for which `φ_a : S_a → S'_{a'}` is a holomorphic bijection keeping the marked points. -/
theorem memoir_lemma_3_14_node_mob_phi_witness_partial :
    (∀ z : ℂ, sdnl_h (-1) z = z / (1 - z)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ l : ℂ, ¬ ∀ z : ℂ, ‖z‖ < ε → sdnl_h (-1) z = l * z) ∧
    ∃ a : ℂ, a ≠ 0 ∧ ∃ hg : sdnl_Good (-1) (-1) a,
      sdnl_a' (-1) (-1) a ≠ 0 ∧
      Bijective (sdnl_φ sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one hg) ∧
      (∀ x : sdnl_S hg,
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one
            sdnl_norm_neg_one hg) x).comp
            ((nodeSaMfd_j : AlmostComplexStructure E2 (sdnl_S hg)).J x) =
          ((sdnl_j sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one
              (sdnl_Good_ne' hg) (sdnl_Good_lt' hg)).J
              (sdnl_φ sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one hg
                x)).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ sdnl_neg_one_ne sdnl_neg_one_ne
              sdnl_norm_neg_one sdnl_norm_neg_one hg) x)) ∧
      ∀ i : Fin 4, sdnl_φ sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one hg
          (nodeU_markedSa nodeU_stdDisks (glLength a) i) =
        nodeU_markedSa (sdnl_Disks sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one
          sdnl_norm_neg_one) (glLength (sdnl_a' (-1) (-1) a)) i := by
  obtain ⟨h1, -, -, h4, -⟩ := memoir_lemma_3_14_node_mob_witness_partial
  obtain ⟨ε, hε, -, -, hall⟩ := memoir_lemma_3_14_node_mob_phi_partial sdnl_neg_one_ne
    sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one
  have ha0 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have ha : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  obtain ⟨hg, k1, -, k3, -, k5, k6⟩ := hall _ ha0 ha
  exact ⟨h1, h4, _, ha0, hg, k1, k3, k5, k6⟩

end GWMemoir

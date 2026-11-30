import GWMemoir.NodeDef212Coord
import GWMemoir.NodeSaMfdMob

/-!
# The fourth condition of Definition 2.12 at the nodal family, in the cross-ratio coordinate

The fourth condition of Definition 2.12 asks that the partial Kodaira differentials
`PDj(a, v) : N(a) × E → H¹(α_{(a,v)})` be linear isomorphisms (real linear for the exponential
gluing profile).  For the family `a ↦ α_a` at the node of `twoSpheres`:

* `E = 0`, since `H¹(twoSpheres)` has dimension `3g + #M - #D - 3 = 0 + 4 - 1 - 3 = 0`
  (Proposition 2.5);
* at `a = 0`, `N(0) = 0` and `H¹(α_0) = 0`, so the condition holds trivially;
* at `a ≠ 0`, `N(a) = ℂ` and `H¹(α_a)` has complex dimension `0 + 4 - 0 - 3 = 1`.

By `nodeDef212_family_eq`, `α_a` is the normal form `S(q(a))`, `q(a) = κ(c(a))`.  The partial
Kodaira differential at `a ≠ 0` is the composite of two maps:

* the derivative `Dq(a) : ℂ → ℂ`;
* the Kodaira–Spencer map `T_κ ℂ → H¹(S(κ))` of the normal-form family `κ ↦ S(κ)`.  This family
  moves the fourth marked point, so the map is the classical isomorphism.

Here the coordinate part is proved: **`Dq(a)` is a real-linear isomorphism for every
`0 < |a| < 1/2`** (`nodeProp24_q_fderiv_bijective`).  The space `H¹(α)`, the Kodaira–Spencer map of
`κ ↦ S(κ)` and its naturality under isomorphisms are not in the library.

`Dq(a)` is not complex linear: `c(a) = e^{-2π(e^{1/|a|} - e + 2)} a/|a|` is not holomorphic in `a`.
This agrees with the Memoir, which asks for complex linearity only for the logarithmic profile.
-/

open scoped Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-- `b ↦ ρ(|b|) b/|b|`, equal to `c` away from `0`. -/
def nodeProp24_ccF (b : ℂ) : ℂ := (nodeDef212_rho ‖b‖ : ℂ) * (b / (‖b‖ : ℂ))

/-- `w ↦ τ(|w|) w/|w|`, equal to the inverse away from `0`. -/
def nodeProp24_invF (w : ℂ) : ℂ := (nodeDef212_tau ‖w‖ : ℂ) * (w / (‖w‖ : ℂ))

lemma nodeProp24_differentiableAt_radial {φ : ℝ → ℝ} {b : ℂ} (hb : b ≠ 0)
    (hφ : DifferentiableAt ℝ φ ‖b‖) :
    DifferentiableAt ℝ (fun b : ℂ => (φ ‖b‖ : ℂ) * (b / (‖b‖ : ℂ))) b := by
  have hn : DifferentiableAt ℝ (fun b : ℂ => ‖b‖) b := differentiableAt_id.norm ℝ hb
  have hn' : DifferentiableAt ℝ (fun b : ℂ => (‖b‖ : ℂ)) b :=
    Complex.ofRealCLM.differentiableAt.comp b hn
  have hφ' : DifferentiableAt ℝ (fun b : ℂ => (φ ‖b‖ : ℂ)) b :=
    Complex.ofRealCLM.differentiableAt.comp b (hφ.comp b hn)
  have h0 : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  have hi : DifferentiableAt ℝ (fun b : ℂ => (‖b‖ : ℂ)⁻¹) b := hn'.inv h0
  have hq : DifferentiableAt ℝ (fun b : ℂ => b * (‖b‖ : ℂ)⁻¹) b := differentiableAt_id.mul hi
  refine (hφ'.mul hq).congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
  simp only [div_eq_mul_inv, Pi.mul_apply]

lemma nodeProp24_differentiableAt_rho {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ nodeDef212_rho r := by
  unfold nodeDef212_rho
  have h : DifferentiableAt ℝ (fun r : ℝ => r⁻¹) r := differentiableAt_inv hr
  fun_prop

lemma nodeProp24_differentiableAt_tau {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < nodeDef212_r0) :
    DifferentiableAt ℝ nodeDef212_tau ρ := by
  have hA := lt_trans (Real.exp_pos 2) (nodeDef212_arg_gt hρ h)
  have hl : Real.log (Real.exp 1 - 2 - Real.log ρ / (2 * Real.pi)) ≠ 0 := by
    linarith [nodeDef212_log_arg_gt hρ h]
  have h1 : DifferentiableAt ℝ (fun x => Real.exp 1 - 2 - Real.log x / (2 * Real.pi)) ρ :=
    (differentiableAt_const _).sub ((Real.differentiableAt_log hρ.ne').div_const _)
  have h2 : DifferentiableAt ℝ
      (fun x => Real.log (Real.exp 1 - 2 - Real.log x / (2 * Real.pi))) ρ :=
    h1.log hA.ne'
  exact h2.inv hl

/-- `κ` has nonzero complex derivative on the unit disc: `κ'(c) = -2i(1 + c²)/(1 - c²)²`. -/
theorem nodeProp24_deriv_kappa {c : ℂ} (hc : ‖c‖ < 1) :
    DifferentiableAt ℂ nodeSa_kappa c ∧ deriv nodeSa_kappa c ≠ 0 := by
  have hne := nodeSa_one_sub_sq_ne hc
  have h1 : HasDerivAt (fun c : ℂ => -2 * Complex.I * c) (-2 * Complex.I) c := by
    simpa using (hasDerivAt_id c).const_mul (-2 * Complex.I)
  have h2 := (hasDerivAt_const c (1 : ℂ)).sub (hasDerivAt_pow 2 c)
  have h3 : HasDerivAt nodeSa_kappa (-2 * Complex.I * (1 + c * c) / (1 - c ^ 2) ^ 2) c :=
    (h1.div h2 hne).congr_deriv (by norm_num; ring)
  refine ⟨h3.differentiableAt, ?_⟩
  rw [h3.deriv]
  refine div_ne_zero ?_ (pow_ne_zero _ hne)
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (nodeSa_one_add_mul_ne hc hc)

/-- **The coordinate form of Definition 2.12, fourth condition**: for `0 < |a| < 1/2` the
coordinate `q = κ ∘ c` is real differentiable at `a` and its derivative is a real-linear
isomorphism. -/
theorem nodeProp24_q_fderiv_bijective {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    DifferentiableAt ℝ (fun b => nodeSa_kappa (nodeDef212_cc b)) a ∧
      Bijective (fderiv ℝ (fun b => nodeSa_kappa (nodeDef212_cc b)) a) := by
  set w := nodeDef212_cc a with hw
  have hw0 : w ≠ 0 := nodeDef212_cc_ne_zero ha0
  have hwr : ‖w‖ < nodeDef212_r0 := nodeDef212_norm_cc_lt ha
  have hρ := norm_pos_iff.2 hw0
  -- `c` and its inverse near `a` and `w`
  have ef : nodeDef212_cc =ᶠ[𝓝 a] nodeProp24_ccF := by
    filter_upwards [(isOpen_ne : IsOpen {b : ℂ | b ≠ 0}).mem_nhds ha0] with b hb
    exact nodeDef212_cc_eq hb
  have eg : nodeDef212_ccInv =ᶠ[𝓝 w] nodeProp24_invF := by
    filter_upwards [(isOpen_ne : IsOpen {b : ℂ | b ≠ 0}).mem_nhds hw0] with b hb
    rw [nodeDef212_ccInv, if_neg hb]; rfl
  have hf : DifferentiableAt ℝ nodeDef212_cc a :=
    (nodeProp24_differentiableAt_radial ha0
      (nodeProp24_differentiableAt_rho (norm_ne_zero_iff.2 ha0))).congr_of_eventuallyEq ef
  have hg : DifferentiableAt ℝ nodeDef212_ccInv w :=
    (nodeProp24_differentiableAt_radial hw0
      (nodeProp24_differentiableAt_tau hρ hwr)).congr_of_eventuallyEq eg
  have hgw : nodeDef212_ccInv w = a := nodeDef212_ccInv_cc
  -- left inverse: `c⁻¹ ∘ c = id`
  have hL : (fderiv ℝ nodeDef212_ccInv w).comp (fderiv ℝ nodeDef212_cc a) =
      ContinuousLinearMap.id ℝ ℂ := by
    have h1 : HasFDerivAt (nodeDef212_ccInv ∘ nodeDef212_cc)
        ((fderiv ℝ nodeDef212_ccInv w).comp (fderiv ℝ nodeDef212_cc a)) a :=
      hg.hasFDerivAt.comp a hf.hasFDerivAt
    have e : nodeDef212_ccInv ∘ nodeDef212_cc = id := funext fun _ => nodeDef212_ccInv_cc
    rw [e] at h1
    exact h1.unique (hasFDerivAt_id (𝕜 := ℝ) a)
  -- right inverse: `c ∘ c⁻¹ = id` near `w`
  have hR : (fderiv ℝ nodeDef212_cc a).comp (fderiv ℝ nodeDef212_ccInv w) =
      ContinuousLinearMap.id ℝ ℂ := by
    have hf' : DifferentiableAt ℝ nodeDef212_cc (nodeDef212_ccInv w) := by rw [hgw]; exact hf
    have h1 : HasFDerivAt (nodeDef212_cc ∘ nodeDef212_ccInv)
        ((fderiv ℝ nodeDef212_cc (nodeDef212_ccInv w)).comp (fderiv ℝ nodeDef212_ccInv w)) w :=
      hf'.hasFDerivAt.comp w hg.hasFDerivAt
    have e : nodeDef212_cc ∘ nodeDef212_ccInv =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hwr)] with b hb
      exact nodeDef212_cc_ccInv (mem_ball_zero_iff.1 hb)
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) w).congr_of_eventuallyEq e
    rw [hgw] at h1
    exact h1.unique h2
  have hbij : Bijective (fderiv ℝ nodeDef212_cc a) := by
    refine ⟨fun u v h => ?_, fun v => ⟨fderiv ℝ nodeDef212_ccInv w v, ?_⟩⟩
    · have := congrArg (fderiv ℝ nodeDef212_ccInv w) h
      have hu := congrArg (fun L => L u) hL
      have hv := congrArg (fun L => L v) hL
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      rw [← hu, ← hv, this]
    · have := congrArg (fun L => L v) hR
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
  -- the cross-ratio
  have hc1 : ‖w‖ < 1 := by linarith [nodeDef212_r0_lt]
  obtain ⟨hk, hk0⟩ := nodeProp24_deriv_kappa hc1
  have hkR : DifferentiableAt ℝ nodeSa_kappa w := hk.restrictScalars ℝ
  have hcomp : (fun b => nodeSa_kappa (nodeDef212_cc b)) = nodeSa_kappa ∘ nodeDef212_cc := rfl
  refine ⟨hcomp ▸ hkR.comp a hf, ?_⟩
  rw [hcomp, fderiv_comp a hkR hf, ContinuousLinearMap.coe_comp]
  refine (Bijective.comp ?_ hbij)
  refine ⟨fun u v h => ?_, fun v => ⟨(deriv nodeSa_kappa w)⁻¹ * v, ?_⟩⟩
  · rw [nodeSaMfd_fderiv_apply hk, nodeSaMfd_fderiv_apply hk] at h
    exact mul_left_cancel₀ hk0 h
  · rw [nodeSaMfd_fderiv_apply hk, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]

end GWMemoir

import GWMemoir.P1NCGFill

/-!
# The section of a ghost-bubble chart near the node: cut-offs and the pointwise form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Definition 3.6 (3) (p. 65), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, at
the centre `u₀ = p1NFold` of the chart of a stratum `D_{ij}`, with the local addition `p1NLoc`.

## The cut-offs

For an atlas `A` of the constant map `e₂` with the standard neck charts and `s₀ ≥ 1` on the
necks, the necks lie above the height `9/10` (`p1ncs_neck_ht`).  For `-1 < a < b < 9/10` the
function `p1ncsCut a b`, a smooth transition in the height from `0` below `a` to `1` above `b`
(and `1` on the ghost sphere), is a cut-off at the node in the sense of `IsP1NDCut`
(`p1ncs_isCut`).  Above the height `3/4` the main sphere lies in the disc `‖φ‖ < 1` of the chart
`φ` of `S²` at `e₂` (`p1ncs_phi_lt`).

## The transport and the form in the chart at `e₂`

Where `p1NLoc` is the addition of the chart `φ` (`p1lCen x = e₂`), its transport is the change
of the charts of `S²`, `Γ(ex(x, v), x) = Γ_{e₂ → ex(x,v)} ∘ Γ_{x → e₂}` (**`p1ncs_transport`**).
With `GWMemoir.p1nc_dbar_main` and `GWMemoir.p1nc_dbar_ghost` this gives the section itself, at
every point (differentiability of `η` is not needed: both sides vanish where it does not hold):

* **`p1ncs_fu_main`**: on the disc `‖φ‖ < 1` of the main sphere,
  `f_{u₀}(η) = Γ_{e₂ → x} ∘ ½ (dζ + J₀ dζ j)`, `ζ = Γ_{x → e₂} η`;
* **`p1ncs_fu_ghost`**: on the ghost sphere `f_{u₀}(η) = ½ (dη + J₀ dη j)`.

`p1ncsLinForm χ η = χ Γ · ½ (d + J₀ d j)(χ Γ⁻¹ η)` is the form of the linear operator of the
constant map `e₂` applied to `Θ⁻ η`, moved back by `Θ⁺`;

* **`p1ncsLinForm_eq`**: it is `f_{u₀}(η)` at the points near which `χ = 1` and which lie in the
  disc `‖φ‖ < 1` or on the ghost sphere;
* **`p1ncs_lin_form`**: for cut-offs `χ₂`, `χ₃` with `χ₃ = 1` near the support of `χ₂`,
  `χ₂ Γ (χ₂ Γ⁻¹ (p1ncsLinForm χ₃ η)) = χ₂² f_{u₀}(η)` on all of `twoSpheres`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The cut-offs -/

section Cut

/-- The transition in the height: `0` below `a`, `1` above `b`, `1` on the ghost sphere. -/
def p1ncsCut (a b : ℝ) (x : S22) : ℝ := Real.smoothTransition ((p1ndHt x - a) / (b - a))

lemma contMDiff_p1ncsCut (a b : ℝ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1ncsCut a b) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - a) / (b - a)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact h.contMDiff.comp contMDiff_p1ndHt

lemma p1ncsCut_one {a b : ℝ} (hab : a < b) {x : S22} (hx : b ≤ p1ndHt x) : p1ncsCut a b x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

lemma p1ncsCut_pos {a b : ℝ} (hab : a < b) {x : S22} (hx : p1ncsCut a b x ≠ 0) :
    a < p1ndHt x := by
  by_contra h
  exact hx (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

lemma p1ncsCut_inr {a b : ℝ} (hab : a < b) (hb : b ≤ 1) (z : S2) :
    p1ncsCut a b (Sum.inr z) = 1 :=
  p1ncsCut_one hab hb

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- **The necks lie above the height `9/10`**, when `s₀ ≥ 1`. -/
lemma p1ncs_neck_ht (hA : IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j) (j : Fin A.nn) (p : ℝ × ℝ)
    (hp : A.s0 j ≤ p.1) : 9 / 10 ≤ p1ndHt (twoSpheres.polar (A.hol j) p) := by
  rw [NodalSurface.polar_eq, hA j]
  rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
  · rw [h]
    change _ ≤ p1ndHt (holChartInl.symm _)
    rw [nodeSec_holChartInl_symm]
    change _ ≤ stereoCInv (-1) (expPolar p) 2
    rw [(stereoCInv_apply (-1) (expPolar p)).2.2]
    have hn : Complex.normSq (expPolar p) = Real.exp (-4 * Real.pi * p.1) := by
      rw [Complex.normSq_eq_norm_sq, norm_expPolar_sq]
    rw [hn]
    set t := Real.exp (-4 * Real.pi * p.1) with ht
    have ht0 : 0 < t := Real.exp_pos _
    have h3 : (4 : ℝ) ≤ Real.exp 3 := by
      have := Real.add_one_le_exp (3 : ℝ)
      linarith
    have h3' : Real.exp (-3) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h3
    have htR : t ≤ 1 / 4 := by
      refine le_trans (Real.exp_le_exp.2 ?_) h3'
      have h1 := hs0 j
      nlinarith [Real.pi_gt_three]
    have htR' : t ≤ 1 / 19 := by
      have e : t = Real.exp (-2 * Real.pi * p.1) * Real.exp (-2 * Real.pi * p.1) := by
        rw [ht, ← Real.exp_add]; congr 1; ring
      have hh : Real.exp (-2 * Real.pi * p.1) ≤ 1 / 16 := by
        have h6 : Real.exp (-2 * Real.pi * p.1) ≤ Real.exp (-3 + -3) := by
          refine Real.exp_le_exp.2 ?_
          have h1 := hs0 j
          nlinarith [Real.pi_gt_three]
        rw [Real.exp_add] at h6
        have hp3 := Real.exp_pos (-3)
        nlinarith
      have hpos := Real.exp_pos (-2 * Real.pi * p.1)
      rw [e]
      nlinarith
    rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [h]
    change _ ≤ p1ndHt (holChartInr.symm _)
    rw [nodeSec_holChartInr_symm]
    change (9 / 10 : ℝ) ≤ 1
    norm_num

/-- **`p1ncsCut a b` is a cut-off at the node** for `-1 < a < b < 9/10`, when `s₀ ≥ 1`. -/
theorem p1ncs_isCut (hA : IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j) {a b : ℝ} (ha : -1 < a)
    (hab : a < b) (hb : b < 9 / 10) : IsP1NDCut A (p1ncsCut a b) := by
  have hnode : ∀ j, p1ndHt (A.node j) = 1 := fun j => by
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · rw [h]; exact p1ndHt_node
    · rw [h]; rfl
  refine ⟨fun j => p1ncsCut_one hab (by rw [hnode j]; linarith),
    fun j p hp => p1ncsCut_one hab (hb.le.trans (p1ncs_neck_ht hA hs0 j p hp)),
    fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : a ≤ p1ndHt x :=
      closure_minimal (s := Function.support (p1ncsCut a b)) (t := {x | a ≤ p1ndHt x})
        (fun x hx => (p1ncsCut_pos hab hx).le)
        (isClosed_le continuous_const contMDiff_p1ndHt.continuous) hx
    exact p1ndHt_source (lt_of_lt_of_le ha hx')
  · have hx' : p1ndHt x ≤ b :=
      closure_minimal (s := Function.support fun x => 1 - p1ncsCut a b x ^ 2)
        (t := {x | p1ndHt x ≤ b})
        (fun x hx => by
          by_contra h
          have h' : b ≤ p1ndHt x := by
            have : ¬ p1ndHt x ≤ b := h
            linarith
          exact hx (by simp [p1ncsCut_one hab h']))
        (isClosed_le contMDiff_p1ndHt.continuous continuous_const) hx
    rcases A.cover x with ⟨i, p, hp, hxp⟩ | ⟨j, hj | ⟨p, hp, hxp⟩⟩
    · refine ⟨i, ?_⟩
      rw [hxp]
      refine ⟨discPt_mem_source twoSpheres_target _ _ p, ?_⟩
      change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (twoSpheres.discPt _ _ p)) ∈ discD
      rw [extChartAt_discPt twoSpheres_target, placeInv_place _ (A.ε_pos i).ne']
      exact mem_discD_of_core hp
    · exfalso
      rw [hj, hnode j] at hx'
      linarith
    · exfalso
      have := p1ncs_neck_ht hA hs0 j p (by linarith)
      rw [← hxp] at this
      linarith

/-- **Above the height `3/4` the main sphere lies in the disc `‖φ‖ < 1`** of the chart at
`e₂`. -/
theorem p1ncs_phi_lt {x : S2} (h : 3 / 4 < p1ndHt (Sum.inl x)) :
    x ∈ (φp).source ∧ ‖φp x‖ < 1 := by
  have hx : x ∈ (φp).source := p1ndHt_source (x := Sum.inl x) (by linarith)
  refine ⟨hx, ?_⟩
  have h1 := p1lSinv_chartV (pt 2 : S2) (φp x)
  rw [(φp).left_inv hx] at h1
  set w := chartV (pt 2 : S2) (φp x) with hw
  have hn : ‖w‖ ^ 2 = ‖φp x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hw, inner_chartV]
  have h2 : inner ℝ (x : E3) ((pt 2 : S2) : E3) = (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4) := by
    rw [real_inner_comm, h1]
    exact inner_p1lSinv (norm_eq_of_mem_sphere _) (inner_chartV_centre _ _)
  have h3 : inner ℝ (x : E3) ((pt 2 : S2) : E3) = (x : E3) 2 := by
    simp [pt, EuclideanSpace.inner_single_right]
  have h4 : (3 / 4 : ℝ) < (4 - ‖φp x‖ ^ 2) / (‖φp x‖ ^ 2 + 4) := by
    rw [← hn, ← h2, h3]; exact h
  rw [lt_div_iff₀ (by positivity)] at h4
  have h5 : ‖φp x‖ ^ 2 < 1 := by nlinarith
  nlinarith [norm_nonneg (φp x)]

end Cut

/-! ## 2. The transport where `p1NLoc` is the addition of the chart at `e₂` -/

section Transport

/-- **The transport of `p1NLoc` in the chart at `e₂`**: where `p1NLoc` is the addition of the
chart, `Γ(ex(x, v), x) = Γ_{e₂ → ex(x, v)} ∘ Γ_{x → e₂}`. -/
theorem p1ncs_transport {x : S2} (hx : x ∈ (φp).source)
    (hc : p1lCen x = ((pt 2 : S2) : E3)) (v : E2) :
    p1NLoc.transport jStd x v =
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NLoc.ex ⟨x, v⟩) (p1NLoc.ex ⟨x, v⟩)).comp
        (tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x) := by
  have hw : p1NLoc.ex ⟨x, v⟩ =
      (φp).symm (φp x + tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v) := p1NLoc_chart hx hc v
  have hws : p1NLoc.ex ⟨x, v⟩ ∈ (φp).source := by
    rw [hw]; exact s2_symm_mem_source _ _
  set w := p1NLoc.ex ⟨x, v⟩ with hwdef
  set Cx : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x with hCx
  have hdex : p1NLoc.dex x v = (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w).comp Cx := by
    have e : (fun v' : E2 => p1NLoc.ex ⟨x, v'⟩) =
        (φp).symm ∘ fun v' : E2 => φp x + Cx v' := funext fun v' => p1NLoc_chart hx hc v'
    have h1 : HasFDerivAt (fun v' : E2 => φp x + Cx v') Cx v := Cx.hasFDerivAt.const_add _
    have h2 := mfderiv_comp (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) v
      (s2_mdifferentiableAt_symm (pt 2 : S2) (φp x + Cx v))
      h1.differentiableAt.mdifferentiableAt
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v' : E2 => p1NLoc.ex ⟨x, v'⟩) v = _
    rw [e, h2, s2_mfderiv_symm, mfderiv_eq_fderiv, h1.fderiv, ← hw]
    rfl
  have hJx : ∀ u : E2, Cx (jStd.J x u) = p1ncJ0 (Cx u) := fun u => p1nc_tcc_j hx u
  have hJw : ∀ a : E2, jStd.J w (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w a) =
      tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w (p1ncJ0 a) := fun a => by
    have h := p1nc_tcc_j hws (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w a)
    rw [s2_tcc_inv' (pt 2 : S2) w hws] at h
    have h' := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w) h
    rw [s2_tcc_inv (pt 2 : S2) w hws] at h'
    exact h'
  change complexPart (jStd.J x) (jStd.J w) (p1NLoc.dex x v) = _
  rw [hdex]
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [complexPart, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.sub_apply]
  rw [hJx, hJw, p1ncJ0_sq, map_neg, sub_neg_eq_add]
  module

end Transport

/-! ## 3. The section in the chart at `e₂` -/

section Form

/-- `∂̄` vanishes at a point where the map is not differentiable. -/
lemma p1ncs_dbar_zero {u : S2 → S2} {x : S2}
    (h : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u x) : sphere3.dbar jStd u x = 0 := by
  have hTu : sphere3.Tu u x = 0 := mfderiv_zero_of_not_mdifferentiableAt h
  unfold NodalSurface.dbar
  rw [hTu]
  simp

/-- `J₀` is `jStd` at `e₂`. -/
theorem p1ncs_J0 : p1ncJ0 = jStd.J (pt 2 : S2) := by
  have e : (φp).symm (0 : E2) = pt 2 := by
    rw [← p1ng_phi_pt2]; exact (φp).left_inv (mem_extChartAt_source _)
  have key : ∀ q : S2, q = pt 2 → qJMat jStd (pt 2 : S2) q = jStd.J (pt 2 : S2) := by
    rintro q rfl
    refine ContinuousLinearMap.ext fun v => ?_
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2)
      (jStd.J (pt 2 : S2) (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) v)) = _
    rw [tangentCoordChange_self (mem_extChartAt_source _),
      tangentCoordChange_self (mem_extChartAt_source _)]
  exact key _ e

/-- **The section on the disc `‖φ‖ < 1` of the main sphere**:
`f_{u₀}(η) = Γ_{e₂ → x} ∘ ½ (dζ + J₀ dζ j)`, `ζ = Γ_{x → e₂} η`, at every point. -/
theorem p1ncs_fu_main (η : Section E2 twoSpheres) {x : S2} (hx : x ∈ (φp).source)
    (h1 : ‖φp x‖ < 1) :
    p1ncFu p1NLoc η (Sum.inl x) = (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) x x).comp
      ((1 / 2 : ℝ) • (p1ncD (p1ncZeta η) x +
        p1ncJ0.comp ((p1ncD (p1ncZeta η) x).comp (jStdMap x)))) := by
  have hc := p1lCen_of_chart_lt hx h1
  have hws : p1NPre p1NLoc η (Sum.inl x) ∈ (φp).source := by
    rw [p1nc_main_chart η hx h1]; exact s2_symm_mem_source _ _
  set w : S2 := p1NPre p1NLoc η (Sum.inl x) with hwdef
  have hT : p1NLoc.transport jStd x (η (Sum.inl x)) =
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w).comp
        (tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x) := p1ncs_transport hx hc _
  have hinv : Ring.inverse (p1NLoc.transport jStd x (η (Sum.inl x))) =
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) x x).comp
        (tangentCoordChange 𝓘(ℝ, E2) w (pt 2 : S2) w) := by
    have e : p1NLoc.transport jStd x (η (Sum.inl x)) =
        (((s2TccUnit (pt 2) w hws)⁻¹ * s2TccUnit (pt 2) x hx : (E2 →L[ℝ] E2)ˣ) :
          E2 →L[ℝ] E2) := by
      rw [hT]; rfl
    rw [e, Ring.inverse_unit, mul_inv_rev, inv_inv]
    rfl
  change Ring.inverse (p1NLoc.transport jStd x (η (Sum.inl x))) ∘L
    twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl x : S22) = _
  rw [hinv]
  by_cases hζ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ncZeta η) x
  · refine ContinuousLinearMap.ext fun v => ?_
    have key := p1nc_dbar_main η hx h1 hζ v
    simp only [ContinuousLinearMap.comp_apply]
    rw [key]
    rfl
  · have hD : p1ncD (p1ncZeta η) x = 0 := mfderiv_zero_of_not_mdifferentiableAt hζ
    have hdb : twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl x : S22) = 0 := by
      refine (p1nc_dbar_inl (p1NPre p1NLoc η) x).trans ?_
      have hnd : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc η ∘ Sum.inl) x := by
        intro hd
        apply hζ
        have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp)
            ((p1NPre p1NLoc η ∘ Sum.inl) x) := s2_mdifferentiableAt_chart (pt 2) _ hws
        have hφx : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp) x :=
          s2_mdifferentiableAt_chart (pt 2) x hx
        have hsub := (hφd.comp x hd).sub hφx
        refine hsub.congr_of_eventuallyEq ?_
        filter_upwards [p1nc_isOpen_disc.mem_nhds
          (show x ∈ {x : S2 | x ∈ (φp).source ∧ ‖φp x‖ < 1} from ⟨hx, h1⟩)] with y hy
        change p1ncZeta η y = φp (p1NPre p1NLoc η (Sum.inl y)) - φp y
        rw [p1nc_main_chart η hy.1 hy.2, (φp).right_inv (s2_mem_target _ _)]
        exact (add_sub_cancel_left _ _).symm
      exact p1ncs_dbar_zero hnd
    rw [hdb, hD]
    simp

/-- **The section on the ghost sphere**: `f_{u₀}(η) = ½ (dη + J₀ dη j)`, at every point. -/
theorem p1ncs_fu_ghost (η : Section E2 twoSpheres) (z : S2) :
    p1ncFu p1NLoc η (Sum.inr z) =
      (1 / 2 : ℝ) • (p1ncD (fun y : S2 => η (Sum.inr y)) z +
        p1ncJ0.comp ((p1ncD (fun y : S2 => η (Sum.inr y)) z).comp (jStdMap z))) := by
  have hx : (pt 2 : S2) ∈ (φp).source := mem_extChartAt_source _
  have hc := p1lCen_of_chart_lt hx (by rw [gwIso_extChartAt_self, norm_zero]; exact one_pos)
  have hws : p1NPre p1NLoc η (Sum.inr z) ∈ (φp).source := by
    rw [p1nc_pre_inr]; exact s2_symm_mem_source _ _
  set w : S2 := p1NPre p1NLoc η (Sum.inr z) with hwdef
  have hT : p1NLoc.transport jStd (pt 2 : S2) (η (Sum.inr z)) =
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w).comp
        (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2)) := p1ncs_transport hx hc _
  have hinv : Ring.inverse (p1NLoc.transport jStd (pt 2 : S2) (η (Sum.inr z))) =
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2)).comp
        (tangentCoordChange 𝓘(ℝ, E2) w (pt 2 : S2) w) := by
    have e : p1NLoc.transport jStd (pt 2 : S2) (η (Sum.inr z)) =
        (((s2TccUnit (pt 2) w hws)⁻¹ * s2TccUnit (pt 2) (pt 2) hx : (E2 →L[ℝ] E2)ˣ) :
          E2 →L[ℝ] E2) := by
      rw [hT]; rfl
    rw [e, Ring.inverse_unit, mul_inv_rev, inv_inv]
    rfl
  change Ring.inverse (p1NLoc.transport jStd (pt 2 : S2) (η (Sum.inr z))) ∘L
    twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr z : S22) = _
  rw [hinv]
  by_cases hζ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => η (Sum.inr y)) z
  · refine ContinuousLinearMap.ext fun v => ?_
    have key := p1nc_dbar_ghost η hζ v
    simp only [ContinuousLinearMap.comp_apply]
    rw [key]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  · have hD : p1ncD (fun y : S2 => η (Sum.inr y)) z = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt hζ
    have hdb : twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr z : S22) = 0 := by
      refine (p1nc_dbar_inr (p1NPre p1NLoc η) z).trans ?_
      have hnd : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc η ∘ Sum.inr) z := by
        intro hd
        apply hζ
        have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp)
            ((p1NPre p1NLoc η ∘ Sum.inr) z) := s2_mdifferentiableAt_chart (pt 2) _ hws
        refine (hφd.comp z hd).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        change η (Sum.inr y) = φp (p1NPre p1NLoc η (Sum.inr y))
        rw [p1nc_pre_inr, (φp).right_inv (s2_mem_target _ _)]
      exact p1ncs_dbar_zero hnd
    rw [hdb, hD]
    simp

/-- **The form of the linear operator of the constant map `e₂`** applied to `χ Γ⁻¹ η` and
moved back by `χ Γ`: `χ Γ · ½ (d + J₀ d j)(χ Γ⁻¹ η)`. -/
def p1ncsLinForm (χ : twoSpheres.S → ℝ) (η : Section E2 twoSpheres) : Form E2 twoSpheres :=
  p1ncgUp χ (projF (jStd.J (pt 2 : S2)) (dForm (p1ndDown χ η)))

/-- On the disc `‖φ‖ < 1` of the main sphere, near a point where `χ = 1`, the form is
`f_{u₀}(η)`. -/
theorem p1ncsLinForm_inl (χ : twoSpheres.S → ℝ) (η : Section E2 twoSpheres) {x : S2}
    (hx : x ∈ (φp).source) (h1 : ‖φp x‖ < 1)
    (hχ : ∀ᶠ y in 𝓝 (Sum.inl x : S22), χ y = 1) :
    p1ncsLinForm χ η (Sum.inl x) = p1ncFu p1NLoc η (Sum.inl x) := by
  rw [p1ncs_fu_main η hx h1]
  have hχx : χ (Sum.inl x) = 1 := hχ.self_of_nhds
  have hD : dForm (p1ndDown χ η) (Sum.inl x : S22) = p1ncD (p1ncZeta η) x := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ndDown χ η) (Sum.inl x : S22) = _
    refine (mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2) (M' := S2)
      (p1ndDown χ η) x).trans ?_
    refine Filter.EventuallyEq.mfderiv_eq ?_
    have hc : ContinuousAt (Sum.inl : S2 → S22) x := continuous_inl.continuousAt
    filter_upwards [hc.eventually hχ] with y hy
    change χ (Sum.inl y) • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)) = _
    rw [hy, one_smul]
    rfl
  change χ (Sum.inl x) • (p1NGam (Sum.inl x)).comp
    (projF (jStd.J (pt 2 : S2)) (dForm (p1ndDown χ η)) (Sum.inl x : S22)) = _
  rw [hχx, one_smul]
  have hP : projF (jStd.J (pt 2 : S2)) (dForm (p1ndDown χ η)) (Sum.inl x : S22) =
      (1 / 2 : ℝ) • (p1ncD (p1ncZeta η) x +
        p1ncJ0.comp ((p1ncD (p1ncZeta η) x).comp (jStdMap x))) := by
    rw [p1ncs_J0, ← hD]; rfl
  rw [hP]
  rfl

/-- On the ghost sphere, near a point where `χ = 1`, the form is `f_{u₀}(η)`. -/
theorem p1ncsLinForm_inr (χ : twoSpheres.S → ℝ) (η : Section E2 twoSpheres) (z : S2)
    (hχ : ∀ᶠ y in 𝓝 (Sum.inr z : S22), χ y = 1) :
    p1ncsLinForm χ η (Sum.inr z) = p1ncFu p1NLoc η (Sum.inr z) := by
  rw [p1ncs_fu_ghost η z]
  have hχx : χ (Sum.inr z) = 1 := hχ.self_of_nhds
  have hD : dForm (p1ndDown χ η) (Sum.inr z : S22) =
      p1ncD (fun y : S2 => η (Sum.inr y)) z := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ndDown χ η) (Sum.inr z : S22) = _
    refine (mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2) (M' := S2)
      (p1ndDown χ η) z).trans ?_
    refine Filter.EventuallyEq.mfderiv_eq ?_
    have hc : ContinuousAt (Sum.inr : S2 → S22) z := continuous_inr.continuousAt
    filter_upwards [hc.eventually hχ] with y hy
    change χ (Sum.inr y) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2)
      (η (Sum.inr y)) = _
    rw [hy, one_smul]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  change χ (Sum.inr z) • (p1NGam (Sum.inr z)).comp
    (projF (jStd.J (pt 2 : S2)) (dForm (p1ndDown χ η)) (Sum.inr z : S22)) = _
  rw [hχx, one_smul]
  have hP : projF (jStd.J (pt 2 : S2)) (dForm (p1ndDown χ η)) (Sum.inr z : S22) =
      (1 / 2 : ℝ) • (p1ncD (fun y : S2 => η (Sum.inr y)) z +
        p1ncJ0.comp ((p1ncD (fun y : S2 => η (Sum.inr y)) z).comp (jStdMap z))) := by
    rw [p1ncs_J0, ← hD]; rfl
  rw [hP]
  refine ContinuousLinearMap.ext fun v => ?_
  exact p1NGam_of_eq (y := Sum.inr z) rfl _

/-- **The linear part of the section**: for cut-offs `χ₂`, `χ₃` with `χ₃ = 1` near the points
where `χ₂ ≠ 0`, these points lying in the disc `‖φ‖ < 1` of the main sphere or on the ghost
sphere, `χ₂ Γ (χ₂ Γ⁻¹ (p1ncsLinForm χ₃ η)) = χ₂² f_{u₀}(η)` on `twoSpheres`. -/
theorem p1ncs_lin_form {χ₂ χ₃ : twoSpheres.S → ℝ} (η : Section E2 twoSpheres)
    (h23 : ∀ y, χ₂ y ≠ 0 → ∀ᶠ y' in 𝓝 y, χ₃ y' = 1)
    (hdisc : ∀ x : S2, χ₂ (Sum.inl x) ≠ 0 → x ∈ (φp).source ∧ ‖φp x‖ < 1) :
    p1ncgUp χ₂ (p1ncgDown χ₂ (p1ncsLinForm χ₃ η)) =
      fun y => χ₂ y ^ 2 • p1ncFu p1NLoc η y := by
  funext y
  change χ₂ y • (p1NGam y).comp (χ₂ y • (tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2)
    (p1NFold y)).comp (p1ncsLinForm χ₃ η y)) = _
  by_cases h0 : χ₂ y = 0
  · rw [h0]; simp
  · have hL : p1ncsLinForm χ₃ η y = p1ncFu p1NLoc η y := by
      rcases y with x | z
      · obtain ⟨hx, h1⟩ := hdisc x h0
        exact p1ncsLinForm_inl χ₃ η hx h1 (h23 _ h0)
      · exact p1ncsLinForm_inr χ₃ η z (h23 _ h0)
    have hs : p1NFold y ∈ (φp).source := by
      rcases y with x | z
      · exact (hdisc x h0).1
      · exact mem_extChartAt_source _
    rw [hL]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul, p1NGam]
    rw [s2_tcc_inv (pt 2 : S2) (p1NFold y) hs, smul_smul, sq]

end Form

end GWMemoir

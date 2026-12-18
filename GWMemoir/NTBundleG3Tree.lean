import GWMemoir.NTBundleG3
import GWMemoir.P1NBridgeOne
import GWMemoir.NodeWeightBound

/-!
# The zeros of the filled section of a chart on `sphTree2` are the holomorphic glued maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23 (pp. 102–118), on a chart `C : NTChart sphTree2 ntCentre2` of the tree of
two spheres, local addition `p1NLoc`, necks of length `s₀ = 1`, with `eⱼ = ntcE C`.

Over `a ≠ 0` (`‖a‖ < 1/2`, `R = R(a)` large), with `η = η_x` the section of `x` and
`W = exp_c(η) = p1NPre p1NLoc η`:

* `g3t_zeta_neck`: on the necks (`s ≥ 1`) the section `ζ = ntcZeta C j x` read by the glued
  neck is `φ ∘ W`; `g3t_zeta_node`: its values at the two nodal points agree;
* `g3t_glRd_eq`: on `[1, R - 1] × ℝ` its glued reading `ntcGlRd` is `e_l*(F) - e_l*(ζ(x_j))`,
  `F = g3F β a η` the reading of `H = nodeSec_G β a (φ ∘ W)` in the neck;
* **`g3t_glHolMid_iff`**: `NTGlHolMid` (with `s₁ = 1`) is `∂_s F + J₀ ∂_t F = 0` on
  `(1, R - 1) × (0, 1)`;
* `g3t_disc_bound`: the disc points stay at distance `≥ δ > 0` from the nodal points;
* **`nt_fillG_zero_iff_glued_sphTree2`**: there is `R₀` such that for `(a, x)` in `O` with
  `a ≠ 0`, `‖a‖ < 1/2`, `R(a) > R₀`, `NTZeroHyp` and `P1NGlReg η_x`, `f′(a, x) = 0` iff
  `∂̄_{jStd}(p1NMapSa p1NLoc c β a η_x) = 0` on `S_a`;
* `nt_fillG_zero_iff_glued_sphTree2_sat`: the hypotheses hold together on a chart of
  `p1nb_exists_chart`, at a point `(a, 0)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. Coordinates -/

/-- `∑_l (J₀)_{kl} e_l*(v) = e_k*(J₀ v)`. -/
lemma g3t_sum_Jm (J₀ : E2 →L[ℝ] E2) (k : NN) (v : E2) :
    ∑ l, Jm J₀ k l * crd l v = crd k (J₀ v) := by
  conv_rhs => rw [← crd_basis_sum v]
  simp only [map_sum, map_smul, smul_eq_mul, Jm]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- A vector of `E2` vanishes iff its coordinates do. -/
lemma g3t_eq_zero_iff_crd (v : E2) : v = 0 ↔ ∀ k : NN, crd k v = 0 := by
  constructor
  · rintro rfl k; exact map_zero _
  · intro h
    rw [← crd_basis_sum v]
    simp only [h, zero_smul, Finset.sum_const_zero]

/-- **The coordinate Cauchy–Riemann equation**: if `F_l = e_l*(G) - c_l` near `x`, with `G`
differentiable at `x`, then `∂_s F_k + ∑_l (J₀)_{kl} ∂_t F_l = e_k*(∂_s G + J₀ ∂_t G)` at `x`. -/
lemma g3t_cr_crd (J₀ : E2 →L[ℝ] E2) {F : NN → ℝ × ℝ → ℝ} {G : ℝ × ℝ → E2} {cst : NN → ℝ}
    {x : ℝ × ℝ} (hG : DifferentiableAt ℝ G x)
    (hF : ∀ l, F l =ᶠ[𝓝 x] fun y => crd l (G y) - cst l) (k : NN) :
    Ds (F k) x + ∑ l, Jm J₀ k l * Dt (F l) x =
      crd k (fderiv ℝ G x (1, 0) + J₀ (fderiv ℝ G x (0, 1))) := by
  have hd : ∀ l, fderiv ℝ (F l) x = (crdL l).comp (fderiv ℝ G x) := by
    intro l
    rw [(hF l).fderiv_eq]
    have h := ((crdL l).hasFDerivAt.comp x hG.hasFDerivAt).sub_const (cst l)
    exact h.fderiv
  simp only [Ds, Dt, hd, ContinuousLinearMap.comp_apply, crdL_apply]
  rw [g3t_sum_Jm, map_add]

/-! ## 2. The necks and the nodes of a chart on `sphTree2` -/

variable (C : NTChart sphTree2 ntCentre2)

lemma g3t_node_nodal (o : Fin C.A.nn) : C.A.node o ∈ twoSpheres.nodalPts :=
  p1nb_nodalPts ▸ C.node_nodal o

/-- The neck at `inl e₂` is the neck of the main sphere. -/
lemma g3t_polar_inl {o : Fin C.A.nn} (ho : C.A.node o = Sum.inl (pt 2)) (q : ℝ × ℝ) :
    sphTree2.X.polar (C.A.hol o) q = Sum.inl (nodeU_chart.symm (expPolar q)) := by
  rw [C.hA o, sphTree2_nodeChart _ (g3t_node_nodal C o), ho]
  exact polar_nodeChart_inl q

/-- The neck at `inr e₂` is the neck of the ghost sphere. -/
lemma g3t_polar_inr {o : Fin C.A.nn} (ho : C.A.node o = Sum.inr (pt 2)) (q : ℝ × ℝ) :
    sphTree2.X.polar (C.A.hol o) q = Sum.inr (nodeU_chart.symm (expPolar q)) := by
  rw [C.hA o, sphTree2_nodeChart _ (g3t_node_nodal C o), ho]
  exact polar_nodeChart_inr q

lemma g3t_nodeX : C.A.node (ntNodeX C.A p1nbJ) = Sum.inl (pt 2) := by
  rw [ntNodeX_spec]; rfl

lemma g3t_nodeY : C.A.node (ntNodeY C.A p1nbJ) = Sum.inr (pt 2) := by
  rw [ntNodeY_spec]; rfl

/-- **`χ₄ = 1` on the necks** (`s ≥ s₀`). -/
lemma g3t_chi4_neck (j : Fin sphTree2.k) (o : Fin C.A.nn) (q : ℝ × ℝ) (hq : C.A.s0 o ≤ q.1) :
    ntNChi4 sphTree2 j (sphTree2.X.polar (C.A.hol o) q) = 1 := by
  obtain ⟨j', ho⟩ := ntg1_neck_node C o
  have hj : j' = j := by rw [p1nb_fin_eq j', p1nb_fin_eq j]
  rcases ho with rfl | rfl
  · obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 _ (ntNodeX_spec C.A j') q hq
    rw [ntNChi4, ntNodeCut_of_cap (by norm_num) (by norm_num) (by norm_num) j ⟨z, hh, hz.symm⟩]
    exact if_pos ((ntIsEnd_ends_iff j j' false).2 hj)
  · obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 _ (ntNodeY_spec C.A j') q hq
    rw [ntNChi4, ntNodeCut_of_cap (by norm_num) (by norm_num) (by norm_num) j ⟨z, hh, hz.symm⟩]
    exact if_pos ((ntIsEnd_ends_iff j j' true).2 hj)

/-- **`χ₄ = 1` at the nodal points.** -/
lemma g3t_chi4_node (j : Fin sphTree2.k) (b : Bool) :
    ntNChi4 sphTree2 j (sphTree2.endPt (bif b then (sphTree2.ends j).2 else (sphTree2.ends j).1))
      = 1 := by
  rw [ntNChi4, ntNodeCut_endPt (by norm_num) (by norm_num) (by norm_num) j,
    if_pos ((ntIsEnd_ends_iff j j b).2 rfl)]

/-! ## 3. The section read by the glued neck -/

variable (x : (ntEuSc C) 0)

/-- Where the centre is `e₂` and `χ₄ = 1`: `ζ = η`. -/
lemma g3t_zeta_pt2 (j : Fin sphTree2.k) {y : sphTree2.X.S} (hf : ntCentre2.fold y = pt 2)
    (hχ : ntNChi4 sphTree2 j y = 1) : ntcZeta C j x y = ntKEta C x y := by
  simp only [ntcZeta, Pi.add_apply, ntcSec, ntDown, hf, hχ, one_smul, ntcF, p1ng_phi_pt2,
    smul_zero, zero_add]
  exact tangentCoordChange_self (mem_extChartAt_source _)

/-- On the ghost sphere where `χ₄ = 1`: `ζ = η = φ ∘ W`. -/
lemma g3t_zeta_inr (j : Fin sphTree2.k) {z : S2} (hχ : ntNChi4 sphTree2 j (Sum.inr z) = 1) :
    ntcZeta C j x (Sum.inr z) = φp (p1NPre p1NLoc (ntKEta C x) (Sum.inr z)) := by
  have hf : ntCentre2.fold (Sum.inr z) = pt 2 := by rw [ntCentre2_fold]; rfl
  exact (g3t_zeta_pt2 C x j hf hχ).trans (g3_phi_pre_inr (ntKEta C x) z).symm

/-- On the main sphere where `χ₄ = 1`, `z₂ ≥ 0` and `‖φ(z)‖ < 1`: `ζ = φ ∘ W`. -/
lemma g3t_zeta_inl (j : Fin sphTree2.k) {z : S2}
    (hχ : ntNChi4 sphTree2 j (Sum.inl z) = 1) (hz : z ≠ -pt 2) (h1 : ‖φp z‖ < 1)
    (h2 : 0 ≤ (z : E3) 2) :
    ntcZeta C j x (Sum.inl z) = φp (p1NPre p1NLoc (ntKEta C x) (Sum.inl z)) := by
  refine Eq.trans ?_ (g3_phi_pre_inl (η := ntKEta C x) hz h1).symm
  have hf : ntCentre2.fold (Sum.inl z) = z := by rw [ntCentre2_fold]; rfl
  change ntcF (ntCentre2.fold (Sum.inl z)) + ntNChi4 sphTree2 j (Sum.inl z) •
    tangentCoordChange 𝓘(ℝ, E2) (ntCentre2.fold (Sum.inl z)) (pt 2 : S2)
      (ntCentre2.fold (Sum.inl z)) (ntKEta C x (Sum.inl z)) = _
  rw [hχ, one_smul, hf, ntcF, ntcCut_one h2, one_smul]
  rfl

lemma g3t_coord2 {z : S2} (hz : z ≠ -pt 2) (h : ‖φp z‖ < 1) : 0 ≤ (z : E3) 2 := by
  have h1 := nb_norm_sub_le_phi hz
  have h2 : |(z : E3) 2 - 1| ≤ ‖(z : E3) - ((pt 2 : S2) : E3)‖ := by
    have := PiLp.norm_apply_le ((z : E3) - ((pt 2 : S2) : E3)) 2
    have e : ((pt 2 : S2) : E3) 2 = 1 := by simp [pt]
    simp only [PiLp.sub_apply, e, Real.norm_eq_abs] at this
    exact this
  have := (abs_le.1 (h2.trans (h1.trans h.le))).1
  linarith

/-- **On the necks `ζ = φ ∘ W`.** -/
lemma g3t_zeta_neck (hs0 : ∀ o, C.A.s0 o = 1) (j : Fin sphTree2.k) (o : Fin C.A.nn)
    (q : ℝ × ℝ) (hq : 1 ≤ q.1) :
    ntcZeta C j x (sphTree2.X.polar (C.A.hol o) q) =
      φp (p1NPre p1NLoc (ntKEta C x) (sphTree2.X.polar (C.A.hol o) q)) := by
  have hχ := g3t_chi4_neck C j o q (by rw [hs0]; exact hq)
  rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
  · rw [g3t_polar_inl C ho] at hχ ⊢
    have hz := nodeSa_chi_symm_ne (expPolar q)
    have h1 : ‖φp (nodeU_chart.symm (expPolar q))‖ < 1 := by
      rw [g3_norm_phi_symm, norm_expPolar]
      have : Real.exp (-2 * Real.pi * q.1) < 1 / 2 := by
        have h2 : Real.exp (-2 * Real.pi * q.1) < Real.exp (-1) :=
          Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
        linarith [Real.exp_neg_one_lt_half]
      linarith
    exact g3t_zeta_inl C x j hχ hz h1 (g3t_coord2 hz h1)
  · rw [g3t_polar_inr C ho] at hχ ⊢
    exact g3t_zeta_inr C x j hχ

/-- **The values of `ζ` at the two nodal points agree.** -/
lemma g3t_zeta_node (j : Fin sphTree2.k) :
    ntcZeta C j x (Sum.inl (pt 2)) = ntcZeta C j x (Sum.inr (pt 2)) := by
  have h1 := g3t_chi4_node j false
  have h2 := g3t_chi4_node j true
  rw [p1nb_fin_eq j] at h1 h2 ⊢
  have hf1 : ntCentre2.fold (Sum.inl (pt 2)) = pt 2 := by rw [ntCentre2_fold]; rfl
  have hf2 : ntCentre2.fold (Sum.inr (pt 2)) = pt 2 := by rw [ntCentre2_fold]; rfl
  rw [g3t_zeta_pt2 C x p1nbJ hf1 h1, g3t_zeta_pt2 C x p1nbJ hf2 h2]
  exact (ntKEta_spec C x).2.1 (Sum.inl (pt 2)) (Sum.inr (pt 2)) ⟨p1nbJ, rfl⟩

/-! ## 4. The glued reading of `ζ` is the reading of `H` -/

variable {C x}

/-- **On `[1, R - 1] × ℝ` the glued reading of `ζ` is `e_l*(F) - e_l*(ζ(x_j))`**, with
`F = g3F β a η` the reading of `H = nodeSec_G β a (φ ∘ W)` in the neck. -/
lemma g3t_glRd_eq (hs0 : ∀ o, C.A.s0 o = 1) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (l : NN)
    {y : ℝ × ℝ} (h1 : 1 ≤ y.1) (h2 : y.1 ≤ glLength a - 1) :
    ntcGlRd C (glLength a) (glTwist a) (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ)
        (ntcZeta C p1nbJ x) l y =
      crd l (g3F Neck.stdCutoff a (ntKEta C x) y) - crd l (ntcZeta C p1nbJ x (Sum.inl (pt 2))) := by
  set R := glLength a
  set ϑ := glTwist a
  have hX := g3t_nodeX C
  have hY := g3t_nodeY C
  simp only [ntcGlRd]
  rw [ntc_neckRep_rfT, neckRep_const, neckRep_const]
  simp only [vPolar, hs0]
  have e1 : Real.smoothTransition y.1 = 1 := Real.smoothTransition.one_of_one_le h1
  have e2 : Real.smoothTransition (R - y.1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hzX := g3t_zeta_neck C x hs0 p1nbJ (ntNodeX C.A p1nbJ) (y.1 + 1, y.2) (by simp; linarith)
  have hzY := g3t_zeta_neck C x hs0 p1nbJ (ntNodeY C.A p1nbJ) (R - y.1 + 1, ϑ - y.2)
    (by simp; linarith)
  rw [g3t_polar_inl C hX] at hzX
  rw [g3t_polar_inr C hY] at hzY
  rw [e1, e2, one_mul, one_mul, g3t_polar_inl C hX, g3t_polar_inr C hY, hX, hY, hzX, hzY]
  have hn := congrArg (crd l) (g3t_zeta_node C x p1nbJ)
  have hG := t4fz_G_ep isCutoff_stdCutoff ha0 ha (fun z => φp (p1NPre p1NLoc (ntKEta C x) z))
    (s := y.1) ⟨by linarith, by linarith⟩ y.2
  have eF : g3F Neck.stdCutoff a (ntKEta C x) y =
      nodeSec_G Neck.stdCutoff a (fun z => φp (p1NPre p1NLoc (ntKEta C x) z))
        (nodeU_chart.symm (expPolar (y.1 + 1, y.2))) := rfl
  rw [eF, hG, saQW_gv]
  have eY : ((-(y.1 - R) + 1, -(y.2 - ϑ)) : ℝ × ℝ) = (R - y.1 + 1, ϑ - y.2) :=
    Prod.ext (by ring) (by ring)
  have pX : ∀ q, twoSpheres.polar (nodeChart (Sum.inl (pt 2))) q =
      Sum.inl (nodeU_chart.symm (expPolar q)) := fun _ => rfl
  have pY : ∀ q, twoSpheres.polar (nodeChart (Sum.inr (pt 2))) q =
      Sum.inr (nodeU_chart.symm (expPolar q)) := fun _ => rfl
  rw [eY, pX, pY]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have key : ∀ A u v c c' : ℝ, c = c' →
      A * (u - c) + (1 - A) * (v - c') = A * u + (1 - A) * v - c := by
    intro A u v c c' h; subst h; ring
  exact key _ _ _ _ _ hn

/-- The reading `F` of `H` in the neck is smooth on `s > 1`. -/
lemma g3t_contDiffAt_F {η : Section E2 twoSpheres} (hη : P1NGlReg η) (a : ℂ) {y : ℝ × ℝ}
    (hy : 1 < y.1) : ContDiffAt ℝ ∞ (g3F Neck.stdCutoff a η) y := by
  have hg := g3_contDiffAt_g isCutoff_stdCutoff hη a (expPolar_ne_zero (y.1 + 1, y.2))
    (by rw [norm_expPolar]; exact g3_exp_lt y.1 hy)
  have hT : ContDiff ℝ ∞ (fun y : ℝ × ℝ => expPolar (y.1 + 1, y.2)) :=
    contDiff_expPolar.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  exact hg.comp y hT.contDiffAt

/-- The strip `1 < s < R - 1`. -/
lemma g3t_isOpen_strip (R : ℝ) : IsOpen {y : ℝ × ℝ | y.1 ∈ Ioo 1 (R - 1)} :=
  isOpen_Ioo.preimage continuous_fst

lemma g3t_glRd_ev (hs0 : ∀ o, C.A.s0 o = 1) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (l : NN)
    {y : ℝ × ℝ} (hy : y.1 ∈ Ioo 1 (glLength a - 1)) :
    ntcGlRd C (glLength a) (glTwist a) (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ)
        (ntcZeta C p1nbJ x) l =ᶠ[𝓝 y]
      fun y => crd l (g3F Neck.stdCutoff a (ntKEta C x) y) -
        crd l (ntcZeta C p1nbJ x (Sum.inl (pt 2))) := by
  filter_upwards [(g3t_isOpen_strip (glLength a)).mem_nhds hy] with z hz
  exact g3t_glRd_eq hs0 ha0 ha l hz.1.le hz.2.le

/-- **`NTGlHolMid` is the Cauchy–Riemann equation of the reading of `H`**: with `s₁ = 1`,
`NTGlHolMid` holds iff `∂_s F + J₀ ∂_t F = 0` on `(1, R - 1) × (0, 1)`, `F = g3F β a η_x`. -/
theorem g3t_glHolMid_iff (hs0 : ∀ o, C.A.s0 o = 1) {p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0}
    (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2) (hR : 2 < glLength (p.1 p1nbJ))
    (hη : P1NGlReg (ntKEta C p.2)) :
    NTGlHolMid C (fun _ => ntcE C) p 1 ↔ ∀ y : ℝ × ℝ, y.1 ∈ Ioo 1 (glLength (p.1 p1nbJ) - 1) →
      y.2 ∈ Ioo (0 : ℝ) 1 →
        fderiv ℝ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y (1, 0) +
          p1ncJ0 (fderiv ℝ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y (0, 1)) = 0 := by
  have hs : ∀ j, (1 : ℝ) < glLength (p.1 j) - 1 := fun j => by rw [p1nb_fin_eq j]; linarith
  have hF : ∀ j l, ContDiffOn ℝ ∞ (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j))
      (ntNodeX C.A j) (ntNodeY C.A j) (ntcZeta C j p.2) l)
        {x | x.1 ∈ Ioo 1 (glLength (p.1 j) - 1)} := by
    intro j l
    rw [p1nb_fin_eq j]
    intro y hy
    have h := ((contDiff_const (c := crd l (ntcZeta C p1nbJ p.2 (Sum.inl (pt 2))))).contDiffAt
      |> ((crdL l).contDiff.contDiffAt.comp y (g3t_contDiffAt_F hη (p.1 p1nbJ) hy.1)).sub)
    exact (h.congr_of_eventuallyEq (g3t_glRd_ev hs0 ha0 ha l hy)).contDiffWithinAt
  rw [ntc_glHolMid_iff_cr C hs hF, ← p1ncs_J0]
  have hcr : ∀ y : ℝ × ℝ, y.1 ∈ Ioo 1 (glLength (p.1 p1nbJ) - 1) → ∀ k,
      Ds (ntcGlRd C (glLength (p.1 p1nbJ)) (glTwist (p.1 p1nbJ)) (ntNodeX C.A p1nbJ)
          (ntNodeY C.A p1nbJ) (ntcZeta C p1nbJ p.2) k) y +
        ∑ l, Jm p1ncJ0 k l * Dt (ntcGlRd C (glLength (p.1 p1nbJ)) (glTwist (p.1 p1nbJ))
          (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) (ntcZeta C p1nbJ p.2) l) y =
      crd k (fderiv ℝ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y (1, 0) +
          p1ncJ0 (fderiv ℝ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y (0, 1))) :=
    fun y hy k => g3t_cr_crd p1ncJ0
      ((g3t_contDiffAt_F hη (p.1 p1nbJ) hy.1).differentiableAt (by simp))
      (fun l => g3t_glRd_ev hs0 ha0 ha l hy) k
  constructor
  · intro h y h1 h2
    refine (g3t_eq_zero_iff_crd _).2 fun k => ?_
    rw [← hcr y h1 k]
    exact h p1nbJ k y h1 h2
  · intro h j k y h1 h2
    rw [p1nb_fin_eq j] at h1 ⊢
    rw [hcr y h1 k]
    exact (g3t_eq_zero_iff_crd _).1 (h y h1 h2) k

/-! ## 5. The disc points stay away from the nodal points -/

/-- The distance to `e₂` on both spheres of `sphTree2`. -/
def g3tDist : sphTree2.X.S → ℝ :=
  Sum.elim (fun z : S2 => ‖(z : E3) - ((pt 2 : S2) : E3)‖)
    (fun z : S2 => ‖(z : E3) - ((pt 2 : S2) : E3)‖)

lemma continuous_g3tDist : Continuous g3tDist :=
  Continuous.sumElim (by fun_prop) (by fun_prop)

variable (C) in
lemma g3tDist_pos {y : sphTree2.X.S} (hy : ∀ o, y ≠ C.A.node o) : 0 < g3tDist y := by
  have hmem : s(Sum.inl (pt 2), Sum.inr (pt 2)) ∈ sphTree2.X.nodes := ⟨p1nbJ, rfl⟩
  rcases y with z | z
  · refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    obtain ⟨o, ho⟩ := C.A.nodal_node _ hmem (Sum.inl (pt 2)) (Sym2.mem_mk_left _ _)
    exact hy o (by rw [ho, Subtype.ext h])
  · refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    obtain ⟨o, ho⟩ := C.A.nodal_node _ hmem (Sum.inr (pt 2)) (Sym2.mem_mk_right _ _)
    exact hy o (by rw [ho, Subtype.ext h])

variable (C) in
/-- **The disc points stay at a distance `δ > 0` from the nodal points.** -/
theorem g3t_disc_bound : ∃ δ > 0, ∀ i, ∀ q ∈ closedDisc,
    δ ≤ g3tDist (sphTree2.X.discPt (C.A.center i) (C.A.ε i) q) := by
  set K := ⋃ i, sphTree2.X.discPt (C.A.center i) (C.A.ε i) '' closedDisc
  have hK : IsCompact K := isCompact_iUnion fun i =>
    isCompact_closedDisc.image (continuous_discPt sphTree2.chartsOnto _ _)
  by_cases hne : K.Nonempty
  · obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn hne continuous_g3tDist.continuousOn
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hy0
    exact ⟨_, g3tDist_pos C fun o => C.hG.avoid i q hq o,
      fun i' q' hq' => hmin (mem_iUnion.2 ⟨i', q', hq', rfl⟩)⟩
  · exact ⟨1, one_pos, fun i q hq => absurd ⟨_, mem_iUnion.2 ⟨i, q, hq, rfl⟩⟩ hne⟩

lemma g3t_far_of_dist {δ r : ℝ} {z : S2} (hd : δ ≤ ‖(z : E3) - ((pt 2 : S2) : E3)‖)
    (hr : r < δ) : z = -pt 2 ∨ r < ‖φp z‖ := by
  by_cases h : z = -pt 2
  · exact Or.inl h
  · exact Or.inr (hr.trans_le (hd.trans (nb_norm_sub_le_phi h)))

lemma g3t_norm_phi_polar (q : ℝ × ℝ) :
    ‖φp (nodeU_chart.symm (expPolar q))‖ = 2 * Real.exp (-2 * Real.pi * q.1) := by
  rw [g3_norm_phi_symm, norm_expPolar]

/-! ## 6. The zeros of the filled section -/

variable (C) (hcap : NTNodeDiscs ntCentre2)

/-- **The zeros of the filled section of a chart on `sphTree2` over `a ≠ 0` are the holomorphic
glued maps**: on a chart with local addition `p1NLoc` and necks `s₀ = 1`, under `NTCapBall`,
there is `R₀` such that for `(a, x)` in `O` with `a ≠ 0`, `‖a‖ < 1/2`, `R(a) > R₀`,
`NTZeroHyp` and `P1NGlReg η_x`: `f′(a, x) = 0` (with `eⱼ = ntcE C`) iff
`∂̄_{jStd}(p1NMapSa p1NLoc c β a η_x) = 0` on `S_a`. -/
theorem nt_fillG_zero_iff_glued_sphTree2 (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) :
    ∃ R₀ : ℝ, ∀ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
      p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} →
      ‖p.1‖ < ntSpA1 C → ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 →
      ∀ (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2), R₀ < glLength (p.1 p1nbJ) →
      NTZeroHyp C hcap p.2 → P1NGlReg (ntKEta C p.2) → ∀ (s : Fin 3) (c : p1Conf3),
      ((p1NDomSa s (p.1 p1nbJ) ha0 ha).dbar jStd
          (p1NMapSa p1NLoc c Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) = 0 ↔
        ntFillG C hcap (fun _ => ntcE C) p = 0) := by
  obtain ⟨δ, hδ, hdisc⟩ := g3t_disc_bound C
  refine ⟨max 8 (-Real.log (δ / 2) / Real.pi), ?_⟩
  intro p hp hpa hO ha0 ha hR H hη s c
  set a := p.1 p1nbJ with hadef
  set R := glLength a with hRdef
  set η := ntKEta C p.2
  have hpi := Real.pi_pos
  have hR8 : 8 < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hRδ : 2 * Real.exp (-Real.pi * R) < δ := by
    have h1 : -Real.log (δ / 2) / Real.pi < R := lt_of_le_of_lt (le_max_right _ _) hR
    have h2 : -Real.pi * R < Real.log (δ / 2) := by
      rw [div_lt_iff₀ hpi] at h1; linarith
    have h3 := Real.exp_lt_exp.2 h2
    rw [Real.exp_log (by positivity)] at h3
    linarith
  have haj : ∀ j, p.1 j ≠ 0 := fun j => by rw [p1nb_fin_eq j]; exact ha0
  have hRj : ∀ j, (1 : ℝ) + 1 < glLength (p.1 j) / 2 := fun j => by
    rw [p1nb_fin_eq j]; linarith
  have hσ1 : ∀ o, C.A.s0 o + 1 ≤ 3 := fun o => by rw [hs0]; norm_num
  have hσ2 : ∀ j j', (3 : ℝ) + 2 < glLength (p.1 j) / 2 + C.A.s0 j' := fun j j' => by
    rw [p1nb_fin_eq j, hs0]; linarith
  have hDe := ntDeNear_ntcE C (ntCentreUp_two C) 1
  have hexp : ntExp ntCentre2 C.L η = p1NPre p1NLoc η :=
    (ntbg_exp_two C η).trans (by rw [hL])
  have hMid := g3t_glHolMid_iff hs0 ha0 ha (by linarith) hη
  have h6 : Real.exp (-Real.pi * R) < Real.exp (-2 * Real.pi * 3) :=
    Real.exp_lt_exp.2 (by nlinarith)
  rw [p1NMapSa_dbar_zero_iff_gl ha0 ha p1NLoc s c _ η
    (g3_gl_mdifferentiableAt isCutoff_stdCutoff hη ha0 ha)]
  constructor
  · intro h0
    obtain ⟨hi, hii, hiii⟩ := g3_pieces_of_dbar_gl isCutoff_stdCutoff hη h0
    refine nt_fillG_eq_zero_of_dbar hb _ hp hpa hO haj H le_rfl hRj hσ1 hσ2 hDe ?_ ?_
      (hMid.2 fun y h1 _ => hiii y h1)
    · intro i q hq
      rw [hexp]
      have hd := hdisc i q (show q ∈ closedDisc from hq.le)
      generalize sphTree2.X.discPt (C.A.center i) (C.A.ε i) q = y at hd ⊢
      rcases y with z | z
      · exact hi z (g3t_far_of_dist hd hRδ)
      · exact hii z (g3t_far_of_dist hd hRδ)
    · intro o q hq1 hq3
      rw [hexp]
      rw [hs0] at hq1
      have hb' : 2 * Real.exp (-Real.pi * R) < ‖φp (nodeU_chart.symm (expPolar q))‖ := by
        rw [g3t_norm_phi_polar]
        have : Real.exp (-2 * Real.pi * 3) ≤ Real.exp (-2 * Real.pi * q.1) :=
          Real.exp_le_exp.2 (by nlinarith)
        linarith
      rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
      · rw [g3t_polar_inl C ho]; exact hi _ (Or.inr hb')
      · rw [g3t_polar_inr C ho]; exact hii _ (Or.inr hb')
  · intro h0
    obtain ⟨hd, hn, hM⟩ := nt_fillG_zero_dbar hb _ hp hpa hO haj H le_rfl hRj hσ1 hσ2 hDe h0
    rw [hexp] at hd hn
    -- a point of a sphere with `‖φ‖ > 2 e^{-6π}` (or `-e₂`) is a disc core point or a neck point
    -- with `2 ≤ s < 3`
    have key : ∀ y : sphTree2.X.S, ∀ z : S2, (y = Sum.inl z ∨ y = Sum.inr z) →
        (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
        sphTree2.X.dbar jStd (p1NPre p1NLoc η) y = 0 := by
      intro y z hyz hz
      rcases C.A.cover y with ⟨i, q, hq, hy⟩ | ⟨o, hy | ⟨q, hq, hy⟩⟩
      · rw [hy]; exact hd i q hq
      · exfalso
        have hz' : z = pt 2 := by
          rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho <;>
            rw [ho] at hy <;> rcases hyz with rfl | rfl <;> first
              | exact Sum.inl.inj hy | exact Sum.inr.inj hy | exact absurd hy Sum.inl_ne_inr
              | exact absurd hy Sum.inr_ne_inl
        rw [hz', p1ng_phi_pt2, norm_zero] at hz
        rcases hz with h | h
        · exact pt_ne_neg 2 h
        · have := Real.exp_pos (-6 * Real.pi); linarith
      · rw [hs0] at hq
        have hzq : z = nodeU_chart.symm (expPolar q) := by
          rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
          · rw [g3t_polar_inl C ho] at hy
            rcases hyz with rfl | rfl
            · exact Sum.inl.inj hy
            · exact absurd hy Sum.inr_ne_inl
          · rw [g3t_polar_inr C ho] at hy
            rcases hyz with rfl | rfl
            · exact absurd hy Sum.inl_ne_inr
            · exact Sum.inr.inj hy
        have hq3 : q.1 < 3 := by
          rcases hz with h | h
          · exact absurd (hzq ▸ h) (nodeSa_chi_symm_ne _)
          · rw [hzq, g3t_norm_phi_polar] at h
            by_contra hc
            have : Real.exp (-2 * Real.pi * q.1) ≤ Real.exp (-6 * Real.pi) :=
              Real.exp_le_exp.2 (by nlinarith)
            linarith
        rw [hy]
        exact hn o q (by rw [hs0]; linarith) hq3
    refine g3_dbar_gl_of_pieces isCutoff_stdCutoff hη (by linarith) (fun z hz => ?_)
      (fun z hz => ?_) (hMid.1 hM)
    · exact key (Sum.inl z) z (Or.inl rfl) hz
    · exact key (Sum.inr z) z (Or.inr rfl) hz

/-! ## 7. The hypotheses are satisfiable -/

lemma g3t_norm_lt_half {a : ℂ} (ha0 : a ≠ 0) (h : 10 < glLength a) : ‖a‖ < 1 / 2 := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha0
  change 10 < Real.exp ‖a‖⁻¹ - Real.exp 1 at h
  by_contra hc
  have h2 : ‖a‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hn (by norm_num)]; linarith [not_lt.1 hc]
  have h3 : Real.exp ‖a‖⁻¹ ≤ Real.exp 2 := Real.exp_le_exp.2 h2
  have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h5 := Real.exp_one_lt_d9
  have h6 := Real.exp_pos 1
  nlinarith

omit hcap in
/-- **The hypotheses of `nt_fillG_zero_iff_glued_sphTree2` hold together**: on a chart of
`p1nb_exists_chart` (local addition `p1NLoc`, necks `s₀ = 1`), `NTCapBall` holds, and for every
`R₀` there is a point `(a, 0)` of `O` with `a ≠ 0`, `‖a‖ < 1/2`, `R(a) > R₀`, `NTZeroHyp` and
`P1NGlReg η_0`. -/
theorem nt_fillG_zero_iff_glued_sphTree2_sat :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      (∀ o, C.A.s0 o = 1) ∧ NTCapBall C (ntPtdRad C hcap) ∧ ∀ R₀ : ℝ,
        ∃ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
          p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} ∧
          ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧ p.1 p1nbJ ≠ 0 ∧
          ‖p.1 p1nbJ‖ < 1 / 2 ∧ R₀ < glLength (p.1 p1nbJ) ∧ NTZeroHyp C hcap p.2 ∧
          P1NGlReg (ntKEta C p.2) := by
  obtain ⟨C, hs0, -, hL, -⟩ := p1nb_exists_chart sphTree2 {0} _ ntSig2
    (fun l l' _ => Subsingleton.elim l l') (fun l => by simp [ntSig2, NTSph.proj_comp])
    (fun l vb => nt_comp_not_mem_ntCap (by rw [nt_pt_coe2 (by decide), abs_zero]; norm_num) vb)
  have hcap : NTNodeDiscs ntCentre2 := ntNodeDiscs_std (T := sphTree2) {0} _
  refine ⟨C, hcap, hL, hs0, ntCapBall_p1NLoc C hL _, fun R₀ => ?_⟩
  obtain ⟨p, hp, hpa, hO, ha, hR, hx⟩ := ntg1_core_point C hcap (max R₀ 10)
  have hR' := hR p1nbJ
  refine ⟨p, hp, hpa, hO, ha p1nbJ, g3t_norm_lt_half (ha p1nbJ)
    (lt_of_le_of_lt (le_max_right _ _) hR'), lt_of_le_of_lt (le_max_left _ _) hR', ?_, ?_⟩
  · rw [hx]; exact ntZeroHyp_zero C hcap (ntCapBall_p1NLoc C hL _)
  · rw [hx]
    have h0 : ntKEta C 0 = 0 := ntbg_kEta_zero C
    exact (congrArg P1NGlReg h0).mpr p1NGlReg_zero

end GWMemoir

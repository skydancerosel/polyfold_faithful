import GWMemoir.NcNodeFilled
import GWMemoir.NcAnyWitness

/-!
# Witnesses for the filled section near a nonconstant nodal map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 (2)
(p. 118) and 4.25 (p. 121), for the filled section of `GWMemoir.NcNodeFilled`.

## The data

For every atlas of the constant map `0` with the standard neck charts (`IsStdNeck`), every
`J` with `Γ` invertible and every `e ≠ 0` (`exists_ncNodeData`): take the point
`y₀ = −e₂` of the first sphere, which no neck chart contains.  The polar regions of the necks lie
in the compact sets `σ⁻¹(|w| ≤ e^{−2π s₀})` of the neck charts, which avoid `y₀`, and `y₀` lies
in the disc of some disc chart `i₀` (the `cover` property of the atlas).  A smooth bump function
`χ` at `y₀` supported in that disc and off these compact sets is the cut-off, and a second bump
`b` at `y₀` supported in `{χ = 1}` gives the map `u = b e`, with `u(y₀) = e` and `u = 0` at the
nodal points.

## The witness

**`ncNode_witness`**: on `E = ℝ²`, for the almost complex structure `J` of `ncNodeJ`
(`J(w) = Φ(ρ(w)) J₀ Φ(ρ(w))⁻¹`, `ρ(w) = β(‖w‖² − 1)` with `β` the smooth transition, so `J = J₀`
on the unit ball and `J(2e₀) ≠ J₀`) and the weights `nodeWeights`, there
are an atlas with the standard neck charts, gluing data and data `N` with `u` nonconstant and `J`
not constant along `u`, for which the filled section `f̃(a, η) = T_a η + Ñ(η)` is sc-smooth on
`{|a| < a₀}`, at `a = 0` represents the section `G` of `GWMemoir.NcNodeBase`, for `0 < |a| < a₀`
has the shape `Θ̂_a (D η + K_a η + Ñ(η))`, and satisfies Proposition 4.25 and bullet (2) of
Proposition 4.23 in memoir form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNodeData

/-- The antipode `−e₂` of the nodal point on the first sphere. -/
def y0 : twoSpheres.S := Sum.inl (-pt 2)

lemma y0_not_mem_nodeChart (x : S22) : y0 ∉ (nodeChart x).source := by
  rcases x with x | x
  · change Sum.inl (-pt 2) ∉ holChartInl.source
    rw [holChartInl, OpenPartialHomeomorph.lift_openEmbedding_source]
    rintro ⟨a, ha, h⟩
    obtain rfl := Sum.inl_injective h
    apply ha
    change (-1) * ((-pt 2 : S2) : E3) 2 = 1
    simp [pt]
  · change Sum.inl (-pt 2) ∉ holChartInr.source
    rw [holChartInr, OpenPartialHomeomorph.lift_openEmbedding_source]
    rintro ⟨a, -, h⟩
    exact Sum.inr_ne_inl h

lemma nodeChart_target (x : S22) : (nodeChart x).target = univ := by
  rcases x with x | x <;> rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (hA : IsStdNeck A)

/-- The compact set `σ⁻¹(|w| ≤ e^{−2π s₀})` of the neck chart `j`, containing its polar
region. -/
def polK (j : Fin A.nn) : Set twoSpheres.S :=
  (A.hol j).symm '' Metric.closedBall 0 (Real.exp (-2 * Real.pi * A.s0 j))

include hA in
lemma hol_target (j : Fin A.nn) : (A.hol j).target = univ := by
  rw [hA j]; exact nodeChart_target _

include hA in
lemma isCompact_polK (j : Fin A.nn) : IsCompact (polK j) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((A.hol j).continuousOn_symm.mono (by rw [hol_target hA j]; exact subset_univ _))

include hA in
lemma polK_sub (j : Fin A.nn) : polK j ⊆ (A.hol j).source := by
  rintro _ ⟨w, -, rfl⟩
  exact (A.hol j).map_target (by rw [hol_target hA j]; trivial)

include hA in
lemma y0_not_mem_hol (j : Fin A.nn) : y0 ∉ (A.hol j).source := by
  rw [hA j]; exact y0_not_mem_nodeChart _

lemma polar_mem_polK (j : Fin A.nn) {p : ℝ × ℝ} (hp : A.s0 j ≤ p.1) :
    twoSpheres.polar (A.hol j) p ∈ polK j := by
  refine ⟨expPolar p, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, expPolar, Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.ofReal_re,
    Complex.neg_im, Complex.im_ofNat, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.pi_pos]

include hA in
lemma node_mem_polK (j : Fin A.nn) : A.node j ∈ polK j := by
  refine ⟨0, Metric.mem_closedBall_self (Real.exp_pos _).le, ?_⟩
  have h := A.isHol j
  rw [← h.2.1]
  exact (A.hol j).left_inv h.1

lemma discPt_mem_discSet (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    twoSpheres.discPt (A.center i) (A.ε i) p ∈ discSet (A.center i) (A.ε i) := by
  refine ⟨discPt_mem_source twoSpheres_chartsOnto _ _ p, ?_⟩
  change placeInv (A.center i) (A.ε i) (extChartAt 𝓘(ℝ, E2) (A.center i)
    (twoSpheres.discPt (A.center i) (A.ε i) p)) ∈ discD
  rw [NodalSurface.discPt, (extChartAt 𝓘(ℝ, E2) (A.center i)).right_inv
    (by rw [twoSpheres_target]; trivial), placeInv_place _ (A.ε_pos i).ne']
  exact hp

include hA in
/-- **`y₀` lies in the disc of some disc chart.** -/
lemma exists_disc_y0 : ∃ i, y0 ∈ discSet (A.center i) (A.ε i) := by
  rcases A.cover y0 with ⟨i, p, hp, hy⟩ | ⟨j, hj | ⟨p, hp, hy⟩⟩
  · refine ⟨i, hy ▸ discPt_mem_discSet i ?_⟩
    change p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8
    linarith
  · exact absurd (hj ▸ (A.isHol j).1) (y0_not_mem_hol hA j)
  · exact absurd (hy ▸ A.polar_mem_source j (by linarith)) (y0_not_mem_hol hA j)

include hA in
/-- **Data with a nonconstant map exist**: for every `J` with `Γ` invertible and `e ≠ 0` there are
`N : NcNodeData E A` with this `J`, `u(y₀) = e` and `u = 0` at the nodal points. -/
theorem exists_ncNodeData (D : NcAnyData E) (e : E) :
    ∃ N : NcNodeData E A, N.D = D ∧ N.u y0 = e ∧ ∀ j, N.u (A.node j) = 0 := by
  obtain ⟨i0, hi0⟩ := exists_disc_y0 hA
  set W : Set twoSpheres.S :=
    discSet (A.center i0) (A.ε i0) ∩ ⋂ j : Fin A.nn, (polK (A := A) j)ᶜ with hWdef
  have hW : IsOpen W := (isOpen_discSet _ _).inter
    (isOpen_iInter_of_finite fun j => (isCompact_polK hA j).isClosed.isOpen_compl)
  have hy0 : y0 ∈ W := ⟨hi0, mem_iInter.2 fun j h => y0_not_mem_hol hA j (polK_sub hA j h)⟩
  obtain ⟨f, -, hf⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y0).mem_iff.1 (hW.mem_nhds hy0)
  have h1 : {y | f y = 1} ∈ 𝓝 y0 := f.eventuallyEq_one
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y0).mem_iff.1 h1
  have hoff : ∀ y, y ∉ W → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hf h)
  refine ⟨⟨D, fun y => b y • e, b.contMDiff.smul contMDiff_const, ⟨f, f.contMDiff⟩,
    fun y => f.nonneg, fun y => f.le_one, fun y hy => ?_, i0, hf.trans inter_subset_left,
    fun j p hp => hoff _ fun h => (mem_iInter.1 h.2 j) (polar_mem_polK j hp)⟩, rfl, ?_,
    fun j => ?_⟩
  · have : b y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hb h)
    change b y • e = 0
    rw [this, zero_smul]
  · change b y0 • e = e
    rw [b.eq_one, one_smul]
  · have hn : f (A.node j) = 0 := hoff _ fun h => (mem_iInter.1 h.2 j) (node_mem_polK hA j)
    have : b (A.node j) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have h' : f (A.node j) = 1 := hb h
      rw [hn] at h'
      exact zero_ne_one h'
    change b (A.node j) • e = 0
    rw [this, zero_smul]

end NcNodeData

/-! ## The witness on `ℝ²` -/

/-- `ρ(w) = β(‖w‖² − 1)`: `0` on the unit ball, `1` for `‖w‖² ≥ 2`. -/
def ncNodeRho (w : NcJR2) : ℝ := Real.smoothTransition (‖w‖ ^ 2 - 1)

lemma contDiff_ncNodeRho : ContDiff ℝ ∞ ncNodeRho :=
  Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)

/-- **The almost complex structure of the witness**: `J(w) = Φ(ρ w) J₀ Φ(ρ w)⁻¹`, with `Γ`
invertible. -/
def ncNodeJ : NcAnyData NcJR2 := ncJ_hyp.ncAnyOf contDiff_ncNodeRho

lemma ncNodeJ_J (w : NcJR2) : ncNodeJ.acs.J w = ncJ_hyp.Jt (ncNodeRho w) := rfl

/-- **`J = J₀` on the unit ball.** -/
theorem ncNodeJ_constNear : IsConstNear ncNodeJ.acs 1 := fun w hw => by
  rw [ncNodeJ_J, ncNodeJ_J, ncNodeRho, ncNodeRho,
    Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w]),
    Real.smoothTransition.zero_of_nonpos (by simp)]

/-- The vector `2 e₀`. -/
def ncNodeE : NcJR2 := (2 : ℝ) • EuclideanSpace.single 0 1

lemma ncNodeE_ne : ncNodeE ≠ 0 := by simp [ncNodeE]

/-- **`J(2 e₀) ≠ J(0)`.** -/
theorem ncNodeJ_ne : ncNodeJ.acs.J ncNodeE ≠ ncNodeJ.acs.J 0 := by
  have h1 : ncNodeRho ncNodeE = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have : ‖ncNodeE‖ = 2 := by
      rw [ncNodeE, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_two]
    rw [this]; norm_num
  have h0 : ncNodeRho 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
  rw [ncNodeJ_J, ncNodeJ_J, h1, h0]
  exact ncJ_hyp_Jt_ne one_ne_zero

open NcNodeData in
/-- **Witness**: on `E = ℝ²`, for the almost complex structure `J` of `ncNodeJ` and the weights
`nodeWeights`, there are an atlas with the standard neck charts, gluing data and data `N` with
`u` nonconstant and `J` not constant along `u` (and `J = J₀` on the unit ball), such that `G` is
the memoir's section `Ψ⁻¹ Γ(w, u)⁻¹ ∂̄_J(w)` at every point of the core and at every point where
`|η| < 1`, and the filled section `f̃(a, η) = T_a η + Ñ(η)` is sc-smooth on `{|a| < a₀}`, at
`a = 0` represents `G` (on every continuous section with a representative), for
`0 < |a| < a₀` equals `Θ̂_a (D η + K_a η + Ñ(η))`, and satisfies Proposition 4.25 and bullet (2) of Proposition 4.23. -/
theorem ncNode_witness :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData NcJR2 A),
      N.D = ncNodeJ ∧
      (∃ y y', N.u y ≠ N.u y') ∧
      (∃ y y', N.D.acs.J (N.u y) ≠ N.D.acs.J (N.u y')) ∧
      IsConstNear N.D.acs 1 ∧
      (∀ (η : Section NcJR2 twoSpheres) y, N.chi y = 1 ∨ ‖η y‖ < 1 →
        N.G η y = N.psiInv y ∘L N.secU η y) ∧
      IsScSmooth (glueU N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      (∀ {η : Section NcJR2 twoSpheres}
        (_ : IsContSection (fun _ : twoSpheres.S => (0 : NcJR2)) η)
        (x : (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 0), IsRep η x.1 →
        IsFormRep (N.G η) (N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG ((0 : ℂ), x)).1) ∧
      (∀ {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG)
        (x : (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 0),
        N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG (a, x) =
          (hatScale N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG ha ha0).toScOperator 0
            ((crScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
                nodeWeights_spec.2.2 nodeWeights_spec.1 hG +
              (glueK N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
                nodeWeights_spec.2.2 nodeWeights_spec.1 hG ha ha0).toScOperator) 0 x +
              N.nS hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
                nodeWeights_spec.2.2 nodeWeights_spec.1 hG x)) ∧
      Prop_4_25 (glueU N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (linFamA (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG))
        (linFamH (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) ∧
      (∀ m : ℕ, ∃ r > 0, ∀ a : (linFamDom (secScN N.D.acs hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG)) m,
        (linFamDom _).toBase m a ∈ linFamA (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) →
        ‖(linFamDom _).toBase m a‖ < r →
        ContDiffOn ℝ 1 (fun η : (linFamDom _).levelSub (linFamH (secScN N.D.acs hsm G nodeWeights
            nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
            hG)) m =>
          levelMap (N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG) m (a + η))
          {η | a + (η : (linFamDom _) m) ∈ (linFamDom _).lvlSet (glueU N.D.acs hsm G nodeWeights
            nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
            hG) m}) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := NcJR2) (0 : NcJR2)
  obtain ⟨N, hND, hu0, hun⟩ := exists_ncNodeData hA ncNodeJ ncNodeE
  obtain ⟨j, -⟩ := A.nodal_node s(Sum.inl (pt 2), Sum.inr (pt 2)) rfl (Sum.inl (pt 2))
    (Sym2.mem_mk_left _ _)
  have hJ : IsConstNear N.D.acs 1 := hND ▸ ncNodeJ_constNear
  refine ⟨A, hsm, G, hA, hG, N, hND, ⟨y0, A.node j, by rw [hu0, hun j]; exact ncNodeE_ne⟩,
    ⟨y0, A.node j, ?_⟩, hJ, fun η y hy => N.G_eq_secU hJ η y hy, N.isScSmooth_fN _ _ _ _ _ _ _ _ _,
    fun hc x hr => N.fN_zero_rep _ _ _ _ _ _ _ _ _ hc x hr,
    fun ha ha0 x => N.fN_of_ne _ _ _ _ _ _ _ _ _ ha ha0 x,
    N.memoir_proposition_4_25_ncNode _ _ _ _ _ _ _ _ _,
    N.memoir_proposition_4_23_2_ncNode _ _ _ _ _ _ _ _ _⟩
  rw [hu0, hun j, hND]
  exact ncNodeJ_ne

end GWMemoir

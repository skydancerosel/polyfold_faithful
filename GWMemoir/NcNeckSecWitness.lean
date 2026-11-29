import GWMemoir.NcNeckSecReg

/-!
# A witness for the filled section nonconstant near the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118), 4.25 (p. 121) and 4.8 (p. 104), for the filled section of
`GWMemoir.NcNeckSecFilled`.

## The data

For an atlas of the constant map `0` with the standard neck charts, the compact sets
`polK₁ j = σ_j⁻¹(|w| ≤ e^{−2π(s₀ − 1)})` contain the polar regions `s ≥ s₀ − 1` and the nodal
points, and avoid the point `y₀ = −e₂` of the first sphere.  As in `GWMemoir.NcNodeDerWitness`, a
bump function `χ` at `y₀`, supported in a disc and off these sets, is the cut-off of the core and
a second bump `b` the map `u_c = b e` (`ncNeckSec_exists_ncNodeData`).  A smooth function `ρ`,
`0` near the support of `χ` and `1` near the sets `polK j` of the polar regions `s ≥ s₀` (smooth
Urysohn lemma), gives the map near the node `u_n = ρ u` with `u(y) = y₀ e₀` the map of
`GWMemoir.NcNeckWitness`: `u_n = u` on every neck for `s ≥ s₀`, so `u_n` and the frame coefficient
`c = Γ(u_n, 0)⁻¹ − 1` are nonzero at points of every neck arbitrarily close to the node, for
`J = ncNeckJ` (`J(w) ≠ J(0)` for `w ≠ 0`).

## The witness

**`ncNeckSec_witness`**: on `E = ℝ²` there are an atlas with the standard neck charts, gluing
data and data `S : NcNeckSecData` with `J = ncNeckJ`, `u_c` nonconstant on the core, `u_n` and
`c` nonzero on every neck arbitrarily close to the node, the cut-off `χ` vanishing near the
closure of the polar regions and the nodal points and on the polar regions `s ≥ s₀ − 1`, and
`u_n = 0` near the support of `χ`; for these the filled section `f̃` at `a = 0` represents the
section `G`, and satisfies Propositions 4.7, 4.23, 4.25 and 4.8 in memoir form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (hA : IsStdNeck A)

/-- The compact set `σ⁻¹(|w| ≤ e^{−2π(s₀ − 1)})` of the neck chart `j`, containing its polar
region `s ≥ s₀ − 1`. -/
def polK1 (j : Fin A.nn) : Set twoSpheres.S :=
  (A.hol j).symm '' Metric.closedBall 0 (Real.exp (-2 * Real.pi * (A.s0 j - 1)))

include hA in
lemma isCompact_polK1 (j : Fin A.nn) : IsCompact (polK1 j) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((A.hol j).continuousOn_symm.mono (by rw [hol_target hA j]; exact subset_univ _))

include hA in
lemma polK1_sub (j : Fin A.nn) : polK1 j ⊆ (A.hol j).source := by
  rintro _ ⟨w, -, rfl⟩
  exact (A.hol j).map_target (by rw [hol_target hA j]; trivial)

lemma polK_sub_polK1 (j : Fin A.nn) : polK j ⊆ polK1 (A := A) j := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w, Metric.closedBall_subset_closedBall ?_ hw, rfl⟩
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

lemma polar_mem_polK1 (j : Fin A.nn) {p : ℝ × ℝ} (hp : A.s0 j - 1 ≤ p.1) :
    twoSpheres.polar (A.hol j) p ∈ polK1 j := by
  refine ⟨expPolar p, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, expPolar, Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.ofReal_re,
    Complex.neg_im, Complex.im_ofNat, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.pi_pos]

include hA in
/-- **Data with a nonconstant map and a cut-off off the sets `polK₁ j`**: for every `J` with `Γ`
invertible and `e ∈ E` there are `N : NcNodeData E A` with this `J`, `u(y₀) = e`, `u = 0` at the
nodal points, and the support of `χ` off every `polK₁ j`. -/
theorem ncNeckSec_exists_ncNodeData (D : NcAnyData E) (e : E) :
    ∃ N : NcNodeData E A, N.D = D ∧ N.u y0 = e ∧ (∀ j, N.u (A.node j) = 0) ∧
      ∀ y ∈ tsupport N.chi, ∀ j, y ∉ polK1 (A := A) j := by
  obtain ⟨i0, hi0⟩ := exists_disc_y0 hA
  set W : Set twoSpheres.S :=
    discSet (A.center i0) (A.ε i0) ∩ ⋂ j : Fin A.nn, (polK1 (A := A) j)ᶜ with hWdef
  have hW : IsOpen W := (isOpen_discSet _ _).inter
    (isOpen_iInter_of_finite fun j => (isCompact_polK1 hA j).isClosed.isOpen_compl)
  have hy0 : y0 ∈ W := ⟨hi0, mem_iInter.2 fun j h => y0_not_mem_hol hA j (polK1_sub hA j h)⟩
  obtain ⟨f, -, hf⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y0).mem_iff.1 (hW.mem_nhds hy0)
  have h1 : {y | f y = 1} ∈ 𝓝 y0 := f.eventuallyEq_one
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y0).mem_iff.1 h1
  have hoff : ∀ y, y ∉ W → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hf h)
  refine ⟨⟨D, fun y => b y • e, b.contMDiff.smul contMDiff_const, ⟨f, f.contMDiff⟩,
    fun y => f.nonneg, fun y => f.le_one, fun y hy => ?_, i0, hf.trans inter_subset_left,
    fun j p hp => hoff _ fun h => (mem_iInter.1 h.2 j)
      (polK_sub_polK1 j (polar_mem_polK j hp))⟩, rfl, ?_, fun j => ?_,
    fun y hy j => (mem_iInter.1 (hf hy).2 j)⟩
  · have : b y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hb h)
    change b y • e = 0
    rw [this, zero_smul]
  · change b y0 • e = e
    rw [b.eq_one, one_smul]
  · have hn : f (A.node j) = 0 :=
      hoff _ fun h => (mem_iInter.1 h.2 j) (polK_sub_polK1 j (node_mem_polK hA j))
    have : b (A.node j) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have h' : f (A.node j) = 1 := hb h
      rw [hn] at h'
      exact zero_ne_one h'
    change b (A.node j) • e = 0
    rw [this, zero_smul]

end NcNodeData

namespace NcNeckSecData

open NcNodeData

variable {A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))} (hA : IsStdNeck A)

include hA in
/-- **Data nonconstant near the node**: with `J = ncNeckJ`, `u_c(y₀) = e₀`, `χ` vanishing near
the closure of the polar regions and the nodal points and on the polar regions `s ≥ s₀ − 1`,
`u_n = 0` near the support of `χ`, and `u_n = u` on every neck for `s ≥ s₀`. -/
theorem exists_ncNeckSecData :
    ∃ S : NcNeckSecData NcJR2 A, S.N.D = ncNeckJ ∧ S.N.u y0 ≠ 0 ∧
      (∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, S.N.chi y' = 0) ∧ S.PolarChi ∧
      S.UnNearCore ∧
      ∀ (j : Fin A.nn) (p : ℝ × ℝ), A.s0 j ≤ p.1 →
        S.un (twoSpheres.polar (A.hol j) p) = ncNeckU (twoSpheres.polar (A.hol j) p) := by
  obtain ⟨N, hND, hu0, -, hχ⟩ := ncNeckSec_exists_ncNodeData hA ncNeckJ ncNodeE
  set K : Set twoSpheres.S := ⋃ j : Fin A.nn, polK (A := A) j
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j => (isCompact_polK hA j).isClosed
  have hd : Disjoint (tsupport N.chi) K := by
    rw [Set.disjoint_iff]
    rintro y ⟨hy, hyK⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyK
    exact hχ y hy j (polK_sub_polK1 j hj)
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E2) (n := ⊤)
    (isClosed_tsupport _) hK hd
  have hρ0' : ∀ y ∈ tsupport N.chi, ∀ᶠ y' in 𝓝 y, ρ y' = 0 := fun y hy =>
    hρ0.filter_mono (nhds_le_nhdsSet hy)
  have hun : ∀ y, N.chi y ≠ 0 → ρ y • ncNeckU y = 0 := fun y hy => by
    rw [(hρ0' y (subset_tsupport _ hy)).self_of_nhds, zero_smul]
  refine ⟨⟨N, fun y => ρ y • ncNeckU y, ρ.contMDiff.smul contMDiff_ncNeckU,
    fun x hx => by simp [ncNeckU_nodal x hx], hun⟩, hND, by rw [hu0]; exact ncNodeE_ne,
    fun y hy => ?_, fun j p hp => ?_, fun y hy => ?_, fun j p hp => ?_⟩
  · have hyK : y ∈ K :=
      closure_minimal (fun y' hy' => mem_iUnion.2 (ncFrPol_sub_polK hA hy')) hK hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyK
    have hnot : y ∉ tsupport N.chi := fun h => hχ y h j (polK_sub_polK1 j hj)
    exact (notMem_tsupport_iff_eventuallyEq.1 hnot).mono fun _ h => h
  · exact image_eq_zero_of_notMem_tsupport fun h => hχ _ h j (polar_mem_polK1 j hp)
  · exact (hρ0' y hy).mono fun y' h => by
      change ρ y' • ncNeckU y' = 0
      rw [h, zero_smul]
  · change ρ _ • ncNeckU _ = _
    rw [(hρ1.filter_mono (nhds_le_nhdsSet (mem_iUnion.2 ⟨j, polar_mem_polK j hp⟩))).self_of_nhds,
      one_smul]

end NcNeckSecData

open NcNodeData NcNeckSecData in
/-- **Witness**: on `E = ℝ²`, for the almost complex structure `ncNeckJ` and the weights
`nodeWeights`, there are an atlas with the standard neck charts, gluing data and data `S` with
`u_c` nonconstant on the core, `u_n` and the frame coefficient `c` nonzero at points of every neck
arbitrarily close to the node, the cut-off vanishing near the closure of the polar regions and
the nodal points and on the polar regions `s ≥ s₀ − 1`, and `u_n = 0` near the support of the
cut-off, for which the filled section `f̃` at `a = 0` represents the section `G` (at every
continuous `η` with a representative, differentiable at every point), and satisfies
Propositions 4.23 (with `A = ℂ × 0`, `H = 0 × H^{3,δ₀}_c`), 4.25, 4.8 and 4.7 in memoir form. -/
theorem ncNeckSec_witness :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (S : NcNeckSecData NcJR2 A),
      S.N.D = ncNeckJ ∧
      (∃ y y', S.N.u y ≠ S.N.u y') ∧
      (∀ (j : Fin A.nn) (R : ℝ), ∃ p : ℝ × ℝ, R ≤ p.1 ∧
        S.un (twoSpheres.polar (A.hol j) p) ≠ 0 ∧ S.c (twoSpheres.polar (A.hol j) p) ≠ 0) ∧
      (∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, S.N.chi y' = 0) ∧ S.PolarChi ∧
      S.UnNearCore ∧
      (∀ {η : Section NcJR2 twoSpheres}
        (_ : IsContSection (fun _ : twoSpheres.S => (0 : NcJR2)) η)
        (_ : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) η y)
        (x : (secScN S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 0), IsRep η x.1 →
        IsFormRep (S.Gs η) (S.fS hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG ((0 : ℂ), x)).1) ∧
      Prop_4_23 (glueU S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (S.fS hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (linFamA (secScN S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG))
        (linFamH (secScN S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG))
        (S.isScSmooth_fS hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      Prop_4_25 (glueU S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (S.fS hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (linFamA (secScN S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG))
        (linFamH (secScN S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) ∧
      Prop_4_8 (glueU S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (S.fS hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      Prop_4_7 (glueU S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (S.fS hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := NcJR2) (0 : NcJR2)
  obtain ⟨S, hND, hu0, hχc, hχ1, hnc, hun⟩ := exists_ncNeckSecData hA
  have hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, S.N.chi y' = 0 := fun y hy =>
    hχc y (subset_closure hy)
  obtain ⟨j0, -⟩ := A.nodal_node s(Sum.inl (pt 2), Sum.inr (pt 2)) rfl (Sum.inl (pt 2))
    (Sym2.mem_mk_left _ _)
  have hnode : S.N.u (A.node j0) = 0 :=
    S.N.u_zero _ fun h => by
      have := hχ _ (node_mem_ncFrPol A j0)
      rw [this.self_of_nhds] at h
      exact zero_ne_one h
  refine ⟨A, hsm, G, hA, hG, S, hND, ⟨y0, A.node j0, by rw [hnode]; exact hu0⟩,
    fun j R => ?_, hχc, hχ1, hnc,
    fun hc hd x hr => S.fS_zero_rep hsm G _ _ _ hA _ _ hG hc hd x hr,
    S.memoir_proposition_4_23_ncNeckSec hsm G _ _ _ hA _ _ hG hχ hχ1,
    S.memoir_proposition_4_25_ncNeckSec hsm G _ _ _ hA _ _ hG,
    S.memoir_proposition_4_8_ncNeckSec hsm G _ _ _ hA _ _ hG hχ hχ1,
    S.memoir_proposition_4_7_ncNeckSec hsm G _ _ _ hA _ _ hG hχc hnc⟩
  obtain ⟨p, hp, hu, hc⟩ := ncNeckFrame_neck_ne hA j (max R (A.s0 j))
  have he := hun j p ((le_max_right _ _).trans hp)
  refine ⟨p, (le_max_left _ _).trans hp, by rw [he]; exact hu, ?_⟩
  change S.N.D.C (S.un _) 0 - ContinuousLinearMap.id ℝ NcJR2 ≠ 0
  rw [he, hND]
  exact hc

end GWMemoir

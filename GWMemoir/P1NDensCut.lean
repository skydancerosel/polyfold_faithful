import GWMemoir.P1NodeSplice
import GWMemoir.P1NDensOp

/-!
# The cut-off at the node and the change of frame, at the centre of a ghost-bubble chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the space
`H^{3,δ₀}_c(u*TQ)`), for Theorem 1.12 with genus `0`, three marked points and `Q = ℙ¹ = S²`, at
the map `u₀ = (id, e₂)` of `twoSpheres` (`p1NFold`).  Let `A` be an atlas of the constant map
`e₂` with the standard neck charts, and `p1NAtlas A hA` the same discs and necks read at `u₀`.

* `p1ndHt`: the height, the third coordinate on the main sphere and `1` on the ghost;
  `p1nd_neck_ht`: the necks of `A` lie above a height `c > -1`.
* `IsP1NDCut A χ`, **`p1nd_exists_cut`**: a smooth cut-off `χ` on `twoSpheres`, equal to `1` at
  the nodal points and on the necks, supported where `u₀` lies in the chart of `S²` at `e₂`, and
  with `1 - χ²` supported in the discs of `A`.
* `p1ndUp χ ζ = χ Γ ζ`, `p1ndDown χ η = χ Γ⁻¹ η`: the changes of frame between the sections
  along the constant map `e₂` and the sections along `u₀`, `Γ(y) : T_{e₂}S² → T_{u₀(y)}S²`
  (`p1NGam`).  They preserve continuity and the matching condition (`p1ndUp_cont`,
  `p1ndDown_cont`, `p1ndUp_nodal`, `p1ndDown_nodal`), and
  `χ Γ (χ Γ⁻¹ η) + (1 - χ²) η = η` (`p1nd_recompose`).
* `p1ndCoefUp`, `p1ndCoefDown`: the matrices of `χ Γ` and `χ Γ⁻¹` along the discs, smooth with
  support in `KP`; **`p1ndUp_isRep`**, **`p1ndDown_isRep`**: the multipliers `mOp` of these
  matrices map the representatives of `ζ` in `A` to those of `χ Γ ζ` in `p1NAtlas A hA`, and the
  representatives of `η` in `p1NAtlas A hA` to those of `χ Γ⁻¹ η` in `A`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The height and the cut-off -/

/-- The height on `twoSpheres`: the third coordinate on the main sphere, `1` on the ghost. -/
def p1ndHt : S22 → ℝ := Sum.elim (fun y : S2 => (y : E3) 2) fun _ => 1

lemma contMDiff_p1ndHt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1ndHt :=
  ContMDiff.sumElim (((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contMDiff).comp
    (contMDiff_coe_sphere (n := 2))) contMDiff_const

lemma p1ndHt_node : p1ndHt (Sum.inl (pt 2)) = 1 := by simp [p1ndHt, pt]

/-- Above the height `-1`, `u₀` lies in the chart of `S²` at `e₂`. -/
lemma p1ndHt_source {x : S22} (h : -1 < p1ndHt x) :
    p1NFold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  rcases x with y | y
  · change y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source
    rw [extChartAt_source]
    change y ∈ (stereographic' 2 (-(pt 2 : S2))).source
    rw [stereographic'_source]
    intro h'
    have h'' : y = -(pt 2 : S2) := h'
    rw [h''] at h
    change (-1 : ℝ) < ((-(pt 2 : S2) : S2) : E3) 2 at h
    simp [pt] at h
  · exact mem_extChartAt_source _

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- **The necks lie above a height `c > -1`.** -/
lemma p1nd_neck_ht (hA : IsStdNeck A) : ∃ c : ℝ, -1 < c ∧ c ≤ 1 ∧
    ∀ j (p : ℝ × ℝ), A.s0 j ≤ p.1 → c ≤ p1ndHt (twoSpheres.polar (A.hol j) p) := by
  obtain ⟨s, hs⟩ := Finite.bddBelow_range A.s0
  set R := Real.exp (-4 * Real.pi * s) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hc1 : (1 - R) / (1 + R) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  refine ⟨(1 - R) / (1 + R), ?_, hc1, fun j p hp => ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [NodalSurface.polar_eq, hA j]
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
      have htR : t ≤ R := Real.exp_le_exp.2 (by
        have := hs ⟨j, rfl⟩
        nlinarith [Real.pi_pos])
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [h]
      change _ ≤ p1ndHt (holChartInr.symm _)
      rw [nodeSec_holChartInr_symm]
      exact hc1

/-- **A cut-off at the node for the atlas `A`**: `χ = 1` at the nodal points and on the necks,
`χ` is supported where `u₀` lies in the chart of `S²` at `e₂`, and `1 - χ²` is supported in the
discs of `A`. -/
structure IsP1NDCut (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)))
    (χ : twoSpheres.S → ℝ) : Prop where
  node : ∀ j, χ (A.node j) = 1
  neck : ∀ j (p : ℝ × ℝ), A.s0 j ≤ p.1 → χ (twoSpheres.polar (A.hol j) p) = 1
  supp : ∀ x ∈ tsupport χ, p1NFold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source
  disc : ∀ x ∈ tsupport (fun x => 1 - χ x ^ 2), ∃ i, x ∈ discSet (A.center i) (A.ε i)

lemma IsP1NDCut.nodal {χ : twoSpheres.S → ℝ} (hχ : IsP1NDCut A χ) {x : twoSpheres.S}
    (hx : x ∈ twoSpheres.nodalPts) : χ x = 1 := by
  obtain ⟨q, hq, hxq⟩ := hx
  obtain ⟨j, rfl⟩ := A.nodal_node q hq x hxq
  exact hχ.node j

/-- **Witness**: every atlas with the standard neck charts has a smooth cut-off at the node. -/
theorem p1nd_exists_cut (hA : IsStdNeck A) :
    ∃ χ : twoSpheres.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ ∧ IsP1NDCut A χ := by
  obtain ⟨c, hc, hc1, hneck⟩ := p1nd_neck_ht hA
  set c1 : ℝ := (c - 1) / 2 with hc1def
  set c0 : ℝ := (c1 - 1) / 2 with hc0def
  have h01 : c0 < c1 := by rw [hc0def, hc1def]; linarith
  have h0 : -1 < c0 := by rw [hc0def, hc1def]; linarith
  have h1c : c1 < c := by rw [hc1def]; linarith
  have h11 : c1 < 1 := by rw [hc1def]; linarith
  set χ : twoSpheres.S → ℝ := fun x => Real.smoothTransition ((p1ndHt x - c0) / (c1 - c0))
    with hχdef
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ := by
    have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - c0) / (c1 - c0)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact h.contMDiff.comp contMDiff_p1ndHt
  have hone : ∀ x, c1 ≤ p1ndHt x → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hzero : ∀ x, χ x ≠ 0 → c0 < p1ndHt x := fun x hx => by
    by_contra h
    exact hx (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hnode : ∀ j, p1ndHt (A.node j) = 1 := fun j => by
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · rw [h]; exact p1ndHt_node
    · rw [h]; rfl
  refine ⟨χ, hsm, ⟨fun j => hone _ (by rw [hnode j]; exact h11.le),
    fun j p hp => hone _ (h1c.le.trans (hneck j p hp)), fun x hx => ?_, fun x hx => ?_⟩⟩
  · have hx' : c0 ≤ p1ndHt x :=
      closure_minimal (s := Function.support χ) (t := {x | c0 ≤ p1ndHt x})
        (fun x hx => (hzero x hx).le)
        (isClosed_le continuous_const contMDiff_p1ndHt.continuous) hx
    exact p1ndHt_source (lt_of_lt_of_le h0 hx')
  · have hx' : p1ndHt x ≤ c1 :=
      closure_minimal (s := Function.support fun x => 1 - χ x ^ 2) (t := {x | p1ndHt x ≤ c1})
        (fun x hx => by
          by_contra h
          have h' : c1 ≤ p1ndHt x := by
            have : ¬ p1ndHt x ≤ c1 := h
            linarith
          exact hx (by simp [hone x h']))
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
      have := hneck j p (by linarith)
      rw [← hxp] at this
      linarith

/-! ## 2. The changes of frame on sections -/

/-- `χ Γ ζ`, a section along `u₀`, for a section `ζ` along the constant map `e₂`. -/
def p1ndUp (χ : twoSpheres.S → ℝ) (ζ : Section E2 twoSpheres) : Section E2 twoSpheres :=
  fun y => χ y • p1NGam y (ζ y)

/-- `χ Γ⁻¹ η`, a section along the constant map `e₂`, for a section `η` along `u₀`. -/
def p1ndDown (χ : twoSpheres.S → ℝ) (η : Section E2 twoSpheres) : Section E2 twoSpheres :=
  fun y => χ y • tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2) (p1NFold y) (η y)

variable {χ : twoSpheres.S → ℝ} (hχc : Continuous χ) (hχ : IsP1NDCut A χ)

include hχ in
lemma p1ndUp_nodal (ζ : Section E2 twoSpheres) {x : twoSpheres.S}
    (hx : x ∈ twoSpheres.nodalPts) : p1ndUp χ ζ x = ζ x := by
  rw [p1ndUp, hχ.nodal hx, one_smul, p1NGam_of_eq (p1NFold_nodal hx)]

include hχ in
lemma p1ndDown_nodal (η : Section E2 twoSpheres) {x : twoSpheres.S}
    (hx : x ∈ twoSpheres.nodalPts) : p1ndDown χ η x = η x := by
  rw [p1ndDown, hχ.nodal hx, one_smul, p1NFold_nodal hx]
  exact tangentCoordChange_self (mem_extChartAt_source _)

include hχc hχ in
/-- `χ Γ ζ` is a continuous section along `u₀`. -/
lemma p1ndUp_cont {ζ : Section E2 twoSpheres}
    (hc : IsContSection (fun _ : twoSpheres.S => (pt 2 : S2)) ζ) :
    IsContSection p1NFold (p1ndUp χ ζ) := by
  have hζ := p1n_cont_of_const hc
  intro x
  by_cases hx : x ∈ tsupport χ
  · have hx2 := hχ.supp x hx
    have hopen : (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∩
        (extChartAt 𝓘(ℝ, E2) (p1NFold x)).source ∈ 𝓝 (p1NFold x) :=
      ((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
        ⟨hx2, mem_extChartAt_source _⟩
    have hev : ∀ᶠ y in 𝓝 x, p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∩
        (extChartAt 𝓘(ℝ, E2) (p1NFold x)).source :=
      contMDiff_p1NFold.continuous.continuousAt.preimage_mem_nhds hopen
    have hM : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold x)
        (p1NFold y)) x :=
      ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (pt 2 : S2) (p1NFold x)).continuousAt
        hopen).comp contMDiff_p1NFold.continuous.continuousAt
    refine (hχc.continuousAt.smul (hM.clm_apply hζ.continuousAt)).congr ?_
    filter_upwards [hev] with y hy
    change _ = tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (p1NFold x) (p1NFold y)
      (χ y • p1NGam y (ζ y))
    rw [map_smul, p1n_tcc_gam hy.1 hy.2]
    rfl
  · have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    refine (continuousAt_const (y := (0 : E2))).congr ?_
    filter_upwards [h0] with y hy
    simp [p1ndUp, hy]

include hχc hχ in
/-- `χ Γ⁻¹ η` is continuous. -/
lemma p1ndDown_cont {η : Section E2 twoSpheres} (hc : IsContSection p1NFold η) :
    Continuous (p1ndDown χ η) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport χ
  · have hx2 := hχ.supp x hx
    have hopen : (extChartAt 𝓘(ℝ, E2) (p1NFold x)).source ∩
        (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∈ 𝓝 (p1NFold x) :=
      ((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
        ⟨mem_extChartAt_source _, hx2⟩
    have hev : ∀ᶠ y in 𝓝 x, p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold x)).source ∩
        (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      contMDiff_p1NFold.continuous.continuousAt.preimage_mem_nhds hopen
    have hM : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) (p1NFold x) (pt 2 : S2)
        (p1NFold y)) x :=
      ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (p1NFold x) (pt 2 : S2)).continuousAt
        hopen).comp contMDiff_p1NFold.continuous.continuousAt
    refine (hχc.continuousAt.smul (hM.clm_apply (hc x))).congr ?_
    filter_upwards [hev] with y hy
    change _ = χ y • tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2) (p1NFold y) (η y)
    rw [← tangentCoordChange_comp ⟨⟨mem_extChartAt_source (p1NFold y), hy.1⟩, hy.2⟩]
    rfl
  · have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    refine (continuousAt_const (y := (0 : E2))).congr ?_
    filter_upwards [h0] with y hy
    simp [p1ndDown, hy]

include hχ in
/-- **`χ Γ (χ Γ⁻¹ η) + (1 - χ²) η = η`.** -/
lemma p1nd_recompose (η : Section E2 twoSpheres) :
    (p1ndUp χ (p1ndDown χ η) + fun y => (1 - χ y ^ 2) • η y) = η := by
  funext y
  change χ y • p1NGam y (χ y • tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2)
    (p1NFold y) (η y)) + (1 - χ y ^ 2) • η y = η y
  by_cases h : χ y = 0
  · simp [h]
  have h2 : p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    hχ.supp y (subset_tsupport _ h)
  rw [map_smul, p1NGam,
    tangentCoordChange_comp ⟨⟨mem_extChartAt_source (p1NFold y), h2⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _)]
  module

/-! ## 3. The matrices of the changes of frame along the discs -/

/-- The entry `(k, l)` of the change of charts of `S²` from `x` to `x'` at `u₀` of the disc point
of `(z, ε)`. -/
def p1ndEntry (x x' : S2) (z : twoSpheres.S) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) : ℝ :=
  crd k (tangentCoordChange 𝓘(ℝ, E2) x x' (p1NFold (twoSpheres.discPt z ε p))
    (Module.finBasis ℝ E2 l))

/-- The entries are smooth where `u₀` of the disc point lies in both charts. -/
lemma contDiffOn_p1ndEntry (x x' : S2) (z : twoSpheres.S) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (p1ndEntry x x' z ε k l)
      {p | p1NFold (twoSpheres.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) x).source ∩
        (extChartAt 𝓘(ℝ, E2) x').source} := by
  set U : Set (ℝ × ℝ) := {p | p1NFold (twoSpheres.discPt z ε p) ∈
    (extChartAt 𝓘(ℝ, E2) x).source ∩ (extChartAt 𝓘(ℝ, E2) x').source} with hU
  set g : ℝ × ℝ → E2 := fun p => extChartAt 𝓘(ℝ, E2) x (p1NFold (twoSpheres.discPt z ε p))
  have hg : ContDiffOn ℝ ∞ g U := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (fun p => p1NFold (twoSpheres.discPt z ε p)) :=
      contMDiff_p1NFold.comp (contMDiff_discPt twoSpheres_target z ε)
    have h2 := contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞) (x := x)
    refine contMDiffOn_iff_contDiffOn.1 (h2.comp h1.contMDiffOn fun p hp => ?_)
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hp.1
  have hinst : IsManifold 𝓘(ℝ, E2) (∞ + 1) S2 := by
    have e : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    rw [e]; infer_instance
  have hF := contDiffOn_fderiv_coord_change (I := 𝓘(ℝ, E2)) (n := ∞)
    ⟨chartAt E2 x, chart_mem_atlas E2 x⟩ ⟨chartAt E2 x', chart_mem_atlas E2 x'⟩
  have hmaps : MapsTo g U
      (((chartAt E2 x).extend 𝓘(ℝ, E2)).symm ≫ (chartAt E2 x').extend 𝓘(ℝ, E2)).source := by
    intro p hp
    refine ⟨(extChartAt 𝓘(ℝ, E2) x).map_source hp.1, ?_⟩
    change (extChartAt 𝓘(ℝ, E2) x).symm (g p) ∈ (extChartAt 𝓘(ℝ, E2) x').source
    rw [(extChartAt 𝓘(ℝ, E2) x).left_inv hp.1]; exact hp.2
  have hc := (hF.comp hg hmaps).clm_apply (contDiffOn_const (c := Module.finBasis ℝ E2 l))
  refine ((contDiff_crd k).comp_contDiffOn hc).congr fun p _ => ?_
  simp only [p1ndEntry, tangentCoordChange_def]
  rfl

/-- The cut-off times the entries is smooth, when the support of the cut-off along the disc lies
in both charts. -/
lemma contDiff_p1ndCoef (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ) {x x' : S2} {z : twoSpheres.S}
    {ε : ℝ} (hdom : ∀ p, twoSpheres.discPt z ε p ∈ tsupport χ →
      p1NFold (twoSpheres.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) x).source ∩
        (extChartAt 𝓘(ℝ, E2) x').source) (k l : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ fun p => chiP p * χ (twoSpheres.discPt z ε p) * p1ndEntry x x' z ε k l p :=
  contDiff_mul_of_compact (c := fun p => chiP p * χ (twoSpheres.discPt z ε p))
    (K := twoSpheres.discPt z ε ⁻¹' tsupport χ)
    (contDiff_chiP.mul (contDiff_comp_discPt twoSpheres_target ⟨χ, hχs⟩ z ε))
    (fun p hp => by
      have : χ (twoSpheres.discPt z ε p) = 0 := image_eq_zero_of_notMem_tsupport hp
      simp [this])
    ((isClosed_tsupport χ).preimage (continuous_discPt twoSpheres_target z ε))
    (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).preimage
      (contMDiff_p1NFold.continuous.comp (continuous_discPt twoSpheres_target z ε)))
    (fun p hp => hdom p hp) (contDiffOn_p1ndEntry x x' z ε k l)

lemma tsupport_p1ndCoef (x x' : S2) (z : twoSpheres.S) (ε : ℝ)
    (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (fun p => chiP p * χ (twoSpheres.discPt z ε p) * p1ndEntry x x' z ε k l p) ⊆ KP :=
  tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans tsupport_chiP)

variable (A χ) in
/-- The matrix of `χ Γ` along the disc `i`. -/
def p1ndCoefUp (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  chiP p * χ (twoSpheres.discPt (A.center i) (A.ε i) p) *
    p1ndEntry (pt 2) (p1NFold (A.center i)) (A.center i) (A.ε i) k l p

variable (A χ) in
/-- The matrix of `χ Γ⁻¹` along the disc `i`. -/
def p1ndCoefDown (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  chiP p * χ (twoSpheres.discPt (A.center i) (A.ε i) p) *
    p1ndEntry (p1NFold (A.center i)) (pt 2) (A.center i) (A.ε i) k l p

include hχ in
lemma contDiff_p1ndCoefUp (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ) (i : Fin A.nd)
    (k l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1ndCoefUp A χ i k l) :=
  contDiff_p1ndCoef hχs (fun p hp => ⟨hχ.supp _ hp,
    p1NFold_mem_source (discPt_mem_source twoSpheres_target _ _ p)⟩) k l

include hχ in
lemma contDiff_p1ndCoefDown (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ) (i : Fin A.nd)
    (k l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1ndCoefDown A χ i k l) :=
  contDiff_p1ndCoef hχs (fun p hp => ⟨p1NFold_mem_source
    (discPt_mem_source twoSpheres_target _ _ p), hχ.supp _ hp⟩) k l

lemma tsupport_p1ndCoefUp (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (p1ndCoefUp A χ i k l) ⊆ KP := tsupport_p1ndCoef _ _ _ _ k l

lemma tsupport_p1ndCoefDown (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (p1ndCoefDown A χ i k l) ⊆ KP := tsupport_p1ndCoef _ _ _ _ k l

/-! ## 4. The changes of frame on representatives -/

variable (hA : IsStdNeck A)

lemma p1nd_discRep_const (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2))
    (ζ : Section E2 twoSpheres) (p : ℝ × ℝ) :
    discRep A i l ζ p = discCut p * crd l (ζ (twoSpheres.discPt (A.center i) (A.ε i) p)) := by
  change discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
    (ζ (twoSpheres.discPt (A.center i) (A.ε i) p))) = _
  rw [tangentCoordChange_self (mem_extChartAt_source _)]

include hχ in
/-- The disc representatives of `χ Γ ζ` at `u₀`. -/
lemma p1ndUp_discRep (ζ : Section E2 twoSpheres) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    discRep (p1NAtlas A hA) i k (p1ndUp χ ζ) p =
      ∑ l, p1ndCoefUp A χ i k l p * discRep A i l ζ p := by
  have hB : discRep (p1NAtlas A hA) i k (p1ndUp χ ζ) p = discCut p *
      crd k (tangentCoordChange 𝓘(ℝ, E2) (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
        (p1NFold (A.center i)) (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
        (χ (twoSpheres.discPt (A.center i) (A.ε i) p) •
          p1NGam (twoSpheres.discPt (A.center i) (A.ε i) p)
            (ζ (twoSpheres.discPt (A.center i) (A.ε i) p)))) := rfl
  rw [hB]
  simp only [p1nd_discRep_const, p1ndCoefUp, p1ndEntry]
  set z := twoSpheres.discPt (A.center i) (A.ε i) p with hz
  by_cases hχz : χ z = 0
  · simp [hχz]
  have h2 : p1NFold z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    hχ.supp z (subset_tsupport _ hχz)
  have hx : p1NFold z ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold (A.center i))).source :=
    p1NFold_mem_source (discPt_mem_source twoSpheres_target _ _ p)
  rw [map_smul, p1n_tcc_gam h2 hx, map_smul, smul_eq_mul,
    ← sum_crd_basis (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold (A.center i))
      (p1NFold z)) k (ζ z), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => rw [← discCut_mul_chiP p]
  ring

include hχ in
/-- The disc representatives of `χ Γ⁻¹ η` at the constant map. -/
lemma p1ndDown_discRep (η : Section E2 twoSpheres) (i : Fin A.nd)
    (l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    discRep A i l (p1ndDown χ η) p =
      ∑ k, p1ndCoefDown A χ i l k p * discRep (p1NAtlas A hA) i k η p := by
  have hB : ∀ k, discRep (p1NAtlas A hA) i k η p = discCut p *
      crd k (tangentCoordChange 𝓘(ℝ, E2) (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
        (p1NFold (A.center i)) (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
        (η (twoSpheres.discPt (A.center i) (A.ε i) p))) := fun _ => rfl
  simp only [hB, p1nd_discRep_const, p1ndCoefDown, p1ndEntry, p1ndDown]
  set z := twoSpheres.discPt (A.center i) (A.ε i) p with hz
  by_cases hχz : χ z = 0
  · simp [hχz]
  have h2 : p1NFold z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    hχ.supp z (subset_tsupport _ hχz)
  have hx : p1NFold z ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold (A.center i))).source :=
    p1NFold_mem_source (discPt_mem_source twoSpheres_target _ _ p)
  rw [map_smul, smul_eq_mul,
    ← tangentCoordChange_comp ⟨⟨mem_extChartAt_source (p1NFold z), hx⟩, h2⟩,
    ← sum_crd_basis (tangentCoordChange 𝓘(ℝ, E2) (p1NFold (A.center i)) (pt 2 : S2)
      (p1NFold z)) l, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [← discCut_mul_chiP p]
  ring

include hχ in
/-- The neck representatives of `χ Γ ζ` at `u₀` are those of `ζ`. -/
lemma p1ndUp_neckRep (ζ : Section E2 twoSpheres) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E2)) :
    neckRep (p1NAtlas A hA) j k (p1ndUp χ ζ) = neckRep A j k ζ := by
  funext p
  by_cases hp : 0 ≤ p.1
  · set y := twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2) with hy
    have hχy : χ y = 1 := hχ.neck j _ (by change A.s0 j ≤ p.1 + A.s0 j; linarith)
    have hy2 : p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := p1NFold_polar hA j _
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (p1NFold y)
        (p1NFold (A.node j)) (p1NFold y) (χ y • p1NGam y (ζ y))) -
        crd k (χ (A.node j) • p1NGam (A.node j) (ζ (A.node j)))) =
      Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
        (pt 2 : S2) (ζ y)) - crd k (ζ (A.node j)))
    rw [hχy, hχ.node j, one_smul, one_smul, p1NGam_of_eq (p1NFold_node j), p1NFold_node j,
      p1n_tcc_gam hy2 hy2, tangentCoordChange_self (mem_extChartAt_source _),
      tangentCoordChange_self hy2]
  · have h0 : Real.smoothTransition p.1 = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [neckRep, h0]

include hχ in
/-- The neck representatives of `χ Γ⁻¹ η` at the constant map are those of `η` at `u₀`. -/
lemma p1ndDown_neckRep (η : Section E2 twoSpheres) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E2)) :
    neckRep A j k (p1ndDown χ η) = neckRep (p1NAtlas A hA) j k η := by
  funext p
  by_cases hp : 0 ≤ p.1
  · set y := twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2) with hy
    have hχy : χ y = 1 := hχ.neck j _ (by change A.s0 j ≤ p.1 + A.s0 j; linarith)
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
        (pt 2 : S2) (pt 2 : S2) (χ y • tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2)
          (p1NFold y) (η y))) -
        crd k (χ (A.node j) • tangentCoordChange 𝓘(ℝ, E2) (p1NFold (A.node j)) (pt 2 : S2)
          (p1NFold (A.node j)) (η (A.node j)))) =
      Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (p1NFold y)
        (p1NFold (A.node j)) (p1NFold y) (η y)) - crd k (η (A.node j)))
    rw [hχy, hχ.node j, one_smul, one_smul, p1NFold_node j,
      tangentCoordChange_self (mem_extChartAt_source _),
      tangentCoordChange_self (mem_extChartAt_source _)]
  · have h0 : Real.smoothTransition p.1 = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [neckRep, h0]

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ)

/-- **`Θ⁺`**: the multiplier of `χ Γ` on the blocks, at every level. -/
def p1ndThUp (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  mOp δ h0 hmono (contDiff_p1ndCoefUp hχ hχs) (tsupport_p1ndCoefUp (A := A) (χ := χ)) n

/-- **`Θ⁻`**: the multiplier of `χ Γ⁻¹` on the blocks, at every level. -/
def p1ndThDown (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  mOp δ h0 hmono (contDiff_p1ndCoefDown hχ hχs) (tsupport_p1ndCoefDown (A := A) (χ := χ)) n

lemma toBase_p1ndThUp (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (p1ndThUp hχ δ h0 hmono hχs n v) =
      p1ndThUp hχ δ h0 hmono hχs 0 ((blocks A δ h0 hmono).toBase n v) :=
  toBase_mOp _ _ n v

lemma toBase_p1ndThDown (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (p1ndThDown hχ δ h0 hmono hχs n v) =
      p1ndThDown hχ δ h0 hmono hχs 0 ((blocks A δ h0 hmono).toBase n v) :=
  toBase_mOp _ _ n v

/-- **`Θ⁺` maps the representatives of `ζ` in `A` to the representatives of `χ Γ ζ` in the atlas
at `u₀`.** -/
theorem p1ndUp_isRep {ζ : Section E2 twoSpheres} {w : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := A) ζ w) :
    IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) (p1ndUp χ ζ)
      (p1ndThUp hχ δ h0 hmono hχs 0 w) := by
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · have h1 := coeFn_mOp (δ := δ) (h0 := h0) (hmono := hmono) (contDiff_p1ndCoefUp hχ hχs)
      (tsupport_p1ndCoefUp (A := A) (χ := χ)) w i k
    have h2 : ∀ᵐ x ∂cyl, ∀ l, H.val (w.1 (i, l)) x = discRep A i l ζ x :=
      ae_all_iff.2 fun l => hr.1 i l
    filter_upwards [h1, h2] with x hx1 hx2
    refine hx1.trans ?_
    refine Eq.trans ?_ (p1ndUp_discRep hχ hA ζ i k x).symm
    exact Finset.sum_congr rfl fun l _ => by rw [hx2 l]
  · refine ((hr.2 j k).1).trans ?_
    change crd k (ζ (A.node j)) = crd k (p1ndUp χ ζ (A.node j))
    rw [p1ndUp_nodal hχ ζ (p1n_node_nodal j)]
  · exact ((hr.2 j k).2).trans (EventuallyEq.of_eq (p1ndUp_neckRep hχ hA ζ j k).symm)

/-- **`Θ⁻` maps the representatives of `η` in the atlas at `u₀` to the representatives of
`χ Γ⁻¹ η` in `A`.** -/
theorem p1ndDown_isRep {η : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v) :
    IsRep (A := A) (p1ndDown χ η) (p1ndThDown hχ δ h0 hmono hχs 0 v) := by
  refine ⟨fun i l => ?_, fun j k => ⟨?_, ?_⟩⟩
  · have h1 := coeFn_mOp (δ := δ) (h0 := h0) (hmono := hmono) (contDiff_p1ndCoefDown hχ hχs)
      (tsupport_p1ndCoefDown (A := A) (χ := χ)) v i l
    have h2 : ∀ᵐ x ∂cyl, ∀ k, H.val (v.1 (i, k)) x = discRep (p1NAtlas A hA) i k η x :=
      ae_all_iff.2 fun k => hr.1 i k
    filter_upwards [h1, h2] with x hx1 hx2
    refine hx1.trans ?_
    refine Eq.trans ?_ (p1ndDown_discRep hχ hA η i l x).symm
    exact Finset.sum_congr rfl fun k _ => by rw [hx2 k]
  · refine ((hr.2 j k).1).trans ?_
    change crd k (η (A.node j)) = crd k (p1ndDown χ η (A.node j))
    rw [p1ndDown_nodal hχ η (p1n_node_nodal j)]
  · exact ((hr.2 j k).2).trans (EventuallyEq.of_eq (p1ndDown_neckRep hχ hA η j k).symm)

end GWMemoir

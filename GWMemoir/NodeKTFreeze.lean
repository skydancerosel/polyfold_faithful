import GWMemoir.NodeKTFrozen

/-!
# The freezing of condition 4 of Definition 2.12 as an isomorphism of noded surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (p. 21).
The frozen family `j*(b)` is a family of complex structures on one surface with
`(S, j*(b), M, D) ≅ α_b`.  For the normal forms `S(κ)` the freezing map `ψ_κ` of
`GWMemoir.NodeKS` extends to a diffeomorphism `Ψ_κ` of `S²` (the identity near `∞`), and
`j*(κ) = Ψ_κ^* j` is an almost complex structure on `S²` with
`(S², j*(κ), e₀, -e₂, e₂, χ⁻¹(κ₀)) ≅ S(κ)` along `Ψ_κ`.

## What is formalized (namespace `GWMemoir`)

* `nodeKT_pullJ Ψ J`: the pull-back `y ↦ (dΨ_y)⁻¹ J(Ψ y) dΨ_y` of an almost complex structure
  along a diffeomorphism of `S²`, smooth in tangent coordinates (`nodeKT_pull_smooth`);
* `nodeKT_sphereJ J P`: the sphere with the structure `J` and marked points `P`, and
  **`nodeKT_pullIso`**: `Ψ : (S², Ψ^* J, P) ≅ (S², J, Ψ ∘ P)`;
* `nodeKT_ChartDiffeo ψ φ`, `nodeKT_liftD`: mutually inverse smooth maps of `ℂ`, the identity
  outside a ball, read through `χ` are a diffeomorphism of `S²` keeping `∞` in place;
  `nodeKT_contDiff_inv`: a smooth bijection of `ℂ` with invertible derivative has a smooth
  inverse;
* `nodeKT_psiKS_chartDiffeo`: the freezing maps `ψ_κ = id + (κ - κ₀) β` of `GWMemoir.NodeKS`
  are such chart data for `κ` near `κ₀`; `nodeKT_PsiD`: the freezing diffeomorphism `Ψ_κ` of
  `S²`, with `Ψ_κ(S(κ₀)) = S(κ)` on marked points (`nodeKT_PsiD_pts`);
* **`nodeKT_freezeIso`**: `Ψ_κ : (S², j*(κ), M(κ₀)) ≅ S(κ)` for `j*(κ) = Ψ_κ^* j`
  (`nodeKT_jFrozen`), for `‖κ - κ₀‖ < nodeKT_eps`;
* **`nodeKT_KS_bump_indep`**: for every bump `β` at the fourth point (`nodeKT_BumpAt`), the class
  of the Kodaira differential of `id + (κ - κ₀) β` is `nodeKS_KS`; `nodeKT_psi_nodeKS` identifies
  the family of `GWMemoir.NodeKS` with the one-point case of `GWMemoir.NodeKTFrozen`;
* **`nodeKT_linear_unif`**: the linearized uniformization with parameters at `S(κ₀)`: every
  `η ∈ Ω^{0,1}` is `∂̄ξ + Dj(δ)` with `ξ ∈ Γ₀` and `δ` unique.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Pull-back of an almost complex structure along a diffeomorphism of `S²` -/

section pull

variable (Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)

/-- `dΨ_y`. -/
def nodeKT_d (y : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Ψ y

/-- `(dΨ_y)⁻¹ = d(Ψ⁻¹)_{Ψ y}`. -/
def nodeKT_dinv (y : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Ψ.symm (Ψ y)

lemma nodeKT_mdiff (y : S2) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Ψ y :=
  (Ψ.contMDiff y).mdifferentiableAt (by simp)

lemma nodeKT_mdiff_symm (y : S2) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Ψ.symm y :=
  (Ψ.symm.contMDiff y).mdifferentiableAt (by simp)

lemma nodeKT_dinv_d (y : S2) (v : E2) : nodeKT_dinv Ψ y (nodeKT_d Ψ y v) = v := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, E2)) y (nodeKT_mdiff_symm Ψ (Ψ y)) (nodeKT_mdiff Ψ y)
  have e : (Ψ.symm ∘ Ψ : S2 → S2) = id := funext fun x => Ψ.symm_apply_apply x
  rw [e, mfderiv_id] at h
  exact (congrArg (fun L => L v) h).symm

lemma nodeKT_d_dinv (y : S2) (v : E2) : nodeKT_d Ψ y (nodeKT_dinv Ψ y v) = v := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, E2)) (Ψ y) (nodeKT_mdiff Ψ (Ψ.symm (Ψ y)))
    (nodeKT_mdiff_symm Ψ (Ψ y))
  have e : (Ψ ∘ Ψ.symm : S2 → S2) = id := funext fun x => Ψ.apply_symm_apply x
  rw [e, mfderiv_id, Ψ.symm_apply_apply] at h
  exact (congrArg (fun L => L v) h).symm

variable (J : AlmostComplexStructure E2 S2)

/-- The field `y ↦ (dΨ_y)⁻¹ J(Ψ y) dΨ_y`. -/
def nodeKT_pullMap (y : S2) : E2 →L[ℝ] E2 :=
  (nodeKT_dinv Ψ y).comp ((J.J (Ψ y)).comp (nodeKT_d Ψ y))

/-- `y ↦ (dΨ_y)⁻¹ J(Ψ y) dΨ_y` is smooth in tangent coordinates. -/
lemma nodeKT_pull_smooth (x₀ : S2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (fun y =>
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ.symm : S2 → S2) (Ψ y)).comp ((J.J (Ψ y)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ : S2 → S2) y))) x₀) x₀ := by
  have hA : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ : S2 → S2) (fun x => Ψ.symm (Ψ x))
        (fun x => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ.symm : S2 → S2) (Ψ x)) x₀) x₀ := by
    have hf : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (Function.uncurry fun _ : S2 => (Ψ.symm : S2 → S2)) (x₀, Ψ x₀) :=
      (Ψ.symm.contMDiff (Ψ x₀)).comp (x₀, Ψ x₀) contMDiffAt_snd
    exact ContMDiffAt.mfderiv (fun _ : S2 => (Ψ.symm : S2 → S2)) (Ψ : S2 → S2) hf
      (Ψ.contMDiff x₀) top_add_one_le
  have hC : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id (fun x => Ψ x)
        (fun x => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ : S2 → S2) x) x₀) x₀ := by
    have hf : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (Function.uncurry fun _ : S2 => (Ψ : S2 → S2)) (x₀, x₀) :=
      (Ψ.contMDiff x₀).comp (x₀, x₀) contMDiffAt_snd
    exact ContMDiffAt.mfderiv (fun _ : S2 => (Ψ : S2 → S2)) id hf contMDiffAt_id top_add_one_le
  have hB : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun x => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id J.J (Ψ x₀) (Ψ x)) x₀ :=
    (J.smooth (Ψ x₀)).comp x₀ (Ψ.contMDiff x₀)
  have hABC := hA.clm_comp (hB.clm_comp hC)
  refine hABC.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt E2 x₀).source :=
    (chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)
  have h2 : ∀ᶠ x in 𝓝 x₀, Ψ x ∈ (chartAt E2 (Ψ x₀)).source :=
    (Ψ.continuous.continuousAt).preimage_mem_nhds
      ((chartAt E2 (Ψ x₀)).open_source.mem_nhds (mem_chart_source E2 (Ψ x₀)))
  filter_upwards [h1, h2] with x hx hPx
  have hx' : Ψ.symm (Ψ x) ∈ (chartAt E2 (Ψ.symm (Ψ x₀))).source := by
    rw [Ψ.symm_apply_apply, Ψ.symm_apply_apply]; exact hx
  have e1 := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (x₀ := x₀) (x := x) id id
    (fun y => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ.symm : S2 → S2) (Ψ y)).comp ((J.J (Ψ y)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ : S2 → S2) y))) hx hx
  have e2 := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (x₀ := Ψ x₀) (x := Ψ x)
    id id J.J hPx hPx
  have e3 := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (x₀ := x₀) (x := x)
    (Ψ : S2 → S2) (fun x => Ψ.symm (Ψ x))
    (fun x => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ.symm : S2 → S2) (Ψ x)) hPx hx'
  have e4 := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (x₀ := x₀) (x := x)
    id (fun x => Ψ x) (fun x => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ : S2 → S2) x) hx hPx
  rw [e1, e2, e3, e4]
  have hs : ∀ y, Ψ.symm (Ψ y) = y := Ψ.symm_apply_apply
  simp only [id_eq]
  rw [hs x, hs x₀]
  have hcc : ∀ w : E2, (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 (Ψ x₀))
      (achart E2 (Ψ x)) (Ψ x) ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 (Ψ x))
        (achart E2 (Ψ x₀)) (Ψ x) w) = w := fun w => by
    rw [(tangentBundleCore 𝓘(ℝ, E2) S2).coordChange_comp (achart E2 (Ψ x)) (achart E2 (Ψ x₀))
      (achart E2 (Ψ x)) (Ψ x) ⟨⟨mem_chart_source E2 (Ψ x), hPx⟩, mem_chart_source E2 (Ψ x)⟩,
      (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange_self (achart E2 (Ψ x)) (Ψ x)
        (mem_chart_source E2 (Ψ x))]
  refine ContinuousLinearMap.ext fun v => ?_
  change (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 x) (achart E2 x₀) x
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ.symm : S2 → S2) (Ψ x) (J.J (Ψ x)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ : S2 → S2) x
          ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 x₀) (achart E2 x) x v)))) =
    (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 x) (achart E2 x₀) x
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ.symm : S2 → S2) (Ψ x)
        ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 (Ψ x₀)) (achart E2 (Ψ x)) (Ψ x)
        ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 (Ψ x)) (achart E2 (Ψ x₀)) (Ψ x)
          (J.J (Ψ x)
        ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 (Ψ x₀)) (achart E2 (Ψ x)) (Ψ x)
        ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 (Ψ x)) (achart E2 (Ψ x₀)) (Ψ x)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Ψ : S2 → S2) x
          ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 x₀) (achart E2 x) x v))))))))
  rw [hcc]
  exact congrArg _ (congrArg _ (congrArg _ (hcc _).symm))

/-- **The pull-back `Ψ^* J`** of an almost complex structure along a diffeomorphism. -/
def nodeKT_pullJ : AlmostComplexStructure E2 S2 where
  J := nodeKT_pullMap Ψ J
  sq y := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hsq := congrArg (fun L => L (nodeKT_d Ψ y v)) (J.sq (Ψ y))
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply] at hsq
    simp only [nodeKT_pullMap, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, nodeKT_d_dinv, hsq, map_neg, nodeKT_dinv_d]
  smooth x₀ := nodeKT_pull_smooth Ψ J x₀

lemma nodeKT_pullJ_apply (y : S2) :
    (nodeKT_pullJ Ψ J).J y = (nodeKT_dinv Ψ y).comp ((J.J (Ψ y)).comp (nodeKT_d Ψ y)) := rfl

/-- `dΨ ∘ Ψ^* J = J ∘ dΨ`. -/
lemma nodeKT_pullJ_holo (y : S2) :
    (nodeKT_d Ψ y).comp ((nodeKT_pullJ Ψ J).J y) = (J.J (Ψ y)).comp (nodeKT_d Ψ y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [nodeKT_pullJ_apply, ContinuousLinearMap.comp_apply, nodeKT_d_dinv]

end pull

/-! ## 2. The sphere with a given almost complex structure -/

/-- **The sphere `(S², J, P, ∅)`** with an almost complex structure `J` and four distinct marked
points `P`. -/
def nodeKT_sphereJ (J : AlmostComplexStructure E2 S2) (P : Fin 4 → S2) (hP : Injective P) :
    NodalSurface 4 where
  S := S2
  j := J
  marked := ⟨P, hP⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

lemma nodeKT_sphereJ_std (P : Fin 4 → S2) (hP : Injective P) :
    nodeKT_sphereJ jStd P hP = nodeProp24_sphere P hP := rfl

/-- **`Ψ : (S², Ψ^* J, P) ≅ (S², J, P')`** for `Ψ ∘ P = P'`. -/
def nodeKT_pullIso (Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (J : AlmostComplexStructure E2 S2) {P P' : Fin 4 → S2} (hP : Injective P)
    (hP' : Injective P') (h : ∀ i, Ψ (P i) = P' i) :
    (nodeKT_sphereJ (nodeKT_pullJ Ψ J) P hP).Iso (nodeKT_sphereJ J P' hP') where
  φ := Ψ
  holo x := nodeKT_pullJ_holo Ψ J x
  marked := h
  nodes := by simp [nodeKT_sphereJ]

/-! ## 3. Diffeomorphisms of `S²` given in the chart `χ` -/

/-- **Chart data of a diffeomorphism of `S²`, the identity near `∞`**: mutually inverse
smooth maps `ψ, φ` of `ℂ`, both the identity outside a ball. -/
def nodeKT_ChartDiffeo (ψ φ : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ φ ∧ (∀ z, φ (ψ z) = z) ∧ (∀ z, ψ (φ z) = z) ∧
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ψ z = z ∧ φ z = z

lemma nodeKT_chartDiffeo_id : nodeKT_ChartDiffeo id id :=
  ⟨contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, 1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩

lemma nodeKT_chartDiffeo_symm {ψ φ : ℂ → ℂ} (h : nodeKT_ChartDiffeo ψ φ) :
    nodeKT_ChartDiffeo φ ψ := by
  obtain ⟨h1, h2, h3, h4, R, hR, h5⟩ := h
  exact ⟨h2, h1, h4, h3, R, hR, fun z hz => ⟨(h5 z hz).2, (h5 z hz).1⟩⟩

/-- `ψ` read on `S²` through `χ`, with `∞ ↦ ∞`. -/
def nodeKT_lift (ψ : ℂ → ℂ) (y : S2) : S2 :=
  if y = -pt 2 then y else nodeU_chart.symm (ψ (nodeU_chart y))

lemma nodeKT_lift_neg (ψ : ℂ → ℂ) : nodeKT_lift ψ (-pt 2) = -pt 2 := if_pos rfl

lemma nodeKT_lift_chi_symm (ψ : ℂ → ℂ) (z : ℂ) :
    nodeKT_lift ψ (nodeU_chart.symm z) = nodeU_chart.symm (ψ z) := by
  rw [nodeKT_lift, if_neg (nodeSa_chi_symm_ne z), nodeSa_chi_chi_symm]

lemma nodeKT_lift_lift {ψ φ : ℂ → ℂ} (h : ∀ z, φ (ψ z) = z) (y : S2) :
    nodeKT_lift φ (nodeKT_lift ψ y) = y := by
  by_cases hy : y = -pt 2
  · rw [hy, nodeKT_lift_neg, nodeKT_lift_neg]
  · have e : nodeKT_lift ψ y = nodeU_chart.symm (ψ (nodeU_chart y)) := if_neg hy
    rw [e, nodeKT_lift_chi_symm, h, nodeSa_chi_symm_chi hy]

/-- **`ψ` read through `χ` is smooth on `S²`** when it is smooth and the identity near `∞`. -/
theorem nodeKT_lift_smooth {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {R : ℝ} (hR : 0 < R)
    (hfar : ∀ z : ℂ, R ≤ ‖z‖ → ψ z = z) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (nodeKT_lift ψ) := by
  intro y
  by_cases hy : y = -pt 2
  · subst hy
    have hV : IsOpen (ball (0 : ℂ) R⁻¹) := isOpen_ball
    have h0 : sig (-pt 2) ∈ ball (0 : ℂ) R⁻¹ := by
      rw [nodeSa_sig_neg_pt2]; exact mem_ball_self (inv_pos.2 hR)
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [nodeSaMfd_sig_ev nodeSa_pt2_ne_neg.symm hV h0] with y' ⟨h2, hb⟩
    by_cases hy' : y' = -pt 2
    · rw [hy', nodeKT_lift_neg]; rfl
    · have hz0 : nodeU_chart y' ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hy').1 h)
      have hsg := nodeSa_sig_eq_inv hy' h2
      rw [mem_ball_zero_iff, hsg, norm_inv] at hb
      have hn : R ≤ ‖nodeU_chart y'‖ :=
        ((inv_lt_inv₀ (norm_pos_iff.2 hz0) hR).1 hb).le
      rw [nodeKT_lift, if_neg hy', hfar _ hn, nodeSa_chi_symm_chi hy']
      rfl
  · have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have hF : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
        (fun y' => nodeU_chart.symm (ψ (nodeU_chart y'))) y :=
      (contMDiff_holChart_symm (-1) (by norm_num)).contMDiffAt.comp y
        (hψ.contDiffAt.contMDiffAt.comp y (contMDiffAt_holChart (-1) (by norm_num) hys))
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [nodeSaMfd_chi_ev hy isOpen_univ (mem_univ _)] with y' ⟨hy', _⟩
    exact if_neg hy'

/-- **The diffeomorphism of `S²` with chart data `(ψ, φ)`.** -/
def nodeKT_liftD {ψ φ : ℂ → ℂ} (h : nodeKT_ChartDiffeo ψ φ) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun := nodeKT_lift ψ
  invFun := nodeKT_lift φ
  left_inv := nodeKT_lift_lift h.2.2.1
  right_inv := nodeKT_lift_lift h.2.2.2.1
  contMDiff_toFun := by
    obtain ⟨R, hR, hf⟩ := h.2.2.2.2
    exact nodeKT_lift_smooth h.1 hR fun z hz => (hf z hz).1
  contMDiff_invFun := by
    obtain ⟨R, hR, hf⟩ := h.2.2.2.2
    exact nodeKT_lift_smooth h.2.1 hR fun z hz => (hf z hz).2

lemma nodeKT_liftD_apply {ψ φ : ℂ → ℂ} (h : nodeKT_ChartDiffeo ψ φ) (y : S2) :
    nodeKT_liftD h y = nodeKT_lift ψ y := rfl

/-! ## 4. Smooth inverses -/

/-- **A smooth bijection of `ℂ` with invertible derivative has a smooth inverse** (the global
inverse agrees with the local inverses of the inverse function theorem). -/
theorem nodeKT_contDiff_inv {ψ φ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hl : ∀ z, φ (ψ z) = z)
    (hr : ∀ w, ψ (φ w) = w)
    (hd : ∀ z, ∃ f' : ℂ ≃L[ℝ] ℂ, HasFDerivAt ψ (f' : ℂ →L[ℝ] ℂ) z) :
    ContDiff ℝ ∞ φ := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  obtain ⟨f', hf'⟩ := hd (φ w)
  have hc : ContDiffAt ℝ ∞ ψ (φ w) := hψ.contDiffAt
  have hs := hc.hasStrictFDerivAt' hf' (by simp)
  have hloc := hc.to_localInverse hf' (by simp)
  rw [hr] at hloc
  refine hloc.congr_of_eventuallyEq ?_
  have hev := hs.eventually_right_inverse
  rw [hr] at hev
  filter_upwards [hev] with y hy
  calc φ y = φ (ψ (hs.localInverse ψ f' (φ w) y)) := by rw [hy]
    _ = _ := hl _

/-! ## 5. The freezing maps of the normal forms as diffeomorphisms of `S²` -/

section freeze

variable {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : κ₀ ≠ 1)

/-- The derivative of `ψ_κ`: `Dψ_κ(z) = id + (κ - κ₀) Dβ(z)`. -/
lemma nodeKT_psiKS_hasFDerivAt (κ z : ℂ) :
    HasFDerivAt (nodeKS_psi h0 h1 κ) (ContinuousLinearMap.id ℝ ℂ +
      (κ - κ₀) • (Complex.ofRealCLM.comp (fderiv ℝ (nodeKS_beta h0 h1) z))) z :=
  (hasFDerivAt_id (𝕜 := ℝ) z).add (((Complex.ofRealCLM.hasFDerivAt
    (x := nodeKS_beta h0 h1 z)).comp z (nodeKS_beta_diff h0 h1 z).hasFDerivAt).const_mul (κ - κ₀))

lemma nodeKT_psiKS_contDiff (κ : ℂ) : ContDiff ℝ ∞ (nodeKS_psi h0 h1 κ) :=
  contDiff_id.add (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (nodeKS_beta_contDiff h0 h1)))

include h0 h1 in
lemma nodeKT_R_pos : 0 < ‖κ₀‖ + nodeKS_r κ₀ := by
  have := nodeKS_r_pos h0 h1; positivity

/-- **The freezing maps `ψ_κ` are diffeomorphisms of `ℂ` for `κ` near `κ₀`**, the identity
outside a ball, with chart data of a diffeomorphism of `S²`. -/
theorem nodeKT_psiKS_chartDiffeo : ∃ ε > 0, ∀ κ : ℂ, ‖κ - κ₀‖ < ε →
    ∃ φ : ℂ → ℂ, nodeKT_ChartDiffeo (nodeKS_psi h0 h1 κ) φ := by
  obtain ⟨ε₁, hε₁, hb⟩ := nodeKS_psi_bijective h0 h1
  obtain ⟨C, hC⟩ := (nodeKS_beta_contDiff h0 h1).lipschitzWith_of_hasCompactSupport
    (nodeKS_bump h0 h1).hasCompactSupport (by simp)
  refine ⟨min ε₁ (1 / ((C : ℝ) + 1)), lt_min hε₁ (by positivity), fun κ hκ => ?_⟩
  have hκ1 : ‖κ - κ₀‖ < ε₁ := lt_of_lt_of_le hκ (min_le_left _ _)
  have hκC : ‖κ - κ₀‖ * (C : ℝ) < 1 := by
    have h2 : ‖κ - κ₀‖ < 1 / ((C : ℝ) + 1) := lt_of_lt_of_le hκ (min_le_right _ _)
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (C : ℝ) + 1)).1 h2
    have hC0 : (0 : ℝ) ≤ C := C.2
    nlinarith [norm_nonneg (κ - κ₀)]
  set e := Equiv.ofBijective _ (hb κ hκ1)
  have hl : ∀ z, e.symm (nodeKS_psi h0 h1 κ z) = z := e.symm_apply_apply
  have hr : ∀ w, nodeKS_psi h0 h1 κ (e.symm w) = w := e.apply_symm_apply
  refine ⟨e.symm, nodeKT_psiKS_contDiff h0 h1 κ, ?_, hl, hr, ‖κ₀‖ + nodeKS_r κ₀,
    nodeKT_R_pos h0 h1, fun z hz => ?_⟩
  · refine nodeKT_contDiff_inv (nodeKT_psiKS_contDiff h0 h1 κ) hl hr fun z => ?_
    set L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ +
      (κ - κ₀) • (Complex.ofRealCLM.comp (fderiv ℝ (nodeKS_beta h0 h1) z))
    have hinj : Injective (L : ℂ →ₗ[ℝ] ℂ) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      change v + (κ - κ₀) * ((fderiv ℝ (nodeKS_beta h0 h1) z v : ℝ) : ℂ) = 0 at hv
      have hnv : ‖v‖ ≤ ‖κ - κ₀‖ * (C : ℝ) * ‖v‖ := by
        have e1 : v = -((κ - κ₀) * ((fderiv ℝ (nodeKS_beta h0 h1) z v : ℝ) : ℂ)) := by
          linear_combination hv
        have hD : |fderiv ℝ (nodeKS_beta h0 h1) z v| ≤ (C : ℝ) * ‖v‖ :=
          ((fderiv ℝ (nodeKS_beta h0 h1) z).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg v))
        calc ‖v‖ = ‖κ - κ₀‖ * |fderiv ℝ (nodeKS_beta h0 h1) z v| := by
              conv_lhs => rw [e1]
              rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖κ - κ₀‖ * ((C : ℝ) * ‖v‖) := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
          _ = _ := by ring
      by_contra hv0
      have hp : 0 < ‖v‖ := norm_pos_iff.2 hv0
      nlinarith
    refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
    convert nodeKT_psiKS_hasFDerivAt h0 h1 κ z using 1
    exact ContinuousLinearMap.ext fun v => rfl
  · have hψ : nodeKS_psi h0 h1 κ z = z := nodeKS_psi_far h0 h1 κ hz
    refine ⟨hψ, ?_⟩
    conv_lhs => rw [← hψ]
    exact hl z

/-- The radius of the neighbourhood of `κ₀` on which the freezing maps are diffeomorphisms
and `κ ∉ {0, 1}`. -/
def nodeKT_eps : ℝ :=
  min (Classical.choose (nodeKT_psiKS_chartDiffeo h0 h1)) (nodeKS_r κ₀)

lemma nodeKT_eps_pos : 0 < nodeKT_eps h0 h1 :=
  lt_min (Classical.choose_spec (nodeKT_psiKS_chartDiffeo h0 h1)).1 (nodeKS_r_pos h0 h1)

variable {h0 h1} {κ : ℂ} (hκ : ‖κ - κ₀‖ < nodeKT_eps h0 h1)

include hκ in
lemma nodeKT_chart_of_eps : ∃ φ : ℂ → ℂ, nodeKT_ChartDiffeo (nodeKS_psi h0 h1 κ) φ :=
  (Classical.choose_spec (nodeKT_psiKS_chartDiffeo h0 h1)).2 κ
    (lt_of_lt_of_le hκ (min_le_left _ _))

include hκ in
lemma nodeKT_ne0_of_eps : κ ≠ 0 := by
  rintro rfl
  have h := lt_of_lt_of_le hκ (min_le_right _ _)
  rw [zero_sub, norm_neg] at h
  have : nodeKS_r κ₀ ≤ ‖κ₀‖ / 2 := by
    unfold nodeKS_r; have := min_le_left ‖κ₀‖ ‖κ₀ - 1‖; linarith
  have := norm_pos_iff.2 h0
  linarith

include hκ in
lemma nodeKT_ne1_of_eps : κ ≠ 1 := by
  rintro rfl
  have h := lt_of_lt_of_le hκ (min_le_right _ _)
  rw [← norm_neg, neg_sub] at h
  have : nodeKS_r κ₀ ≤ ‖κ₀ - 1‖ / 2 := by
    unfold nodeKS_r; have := min_le_right ‖κ₀‖ ‖κ₀ - 1‖; linarith
  have := norm_pos_iff.2 (sub_ne_zero.2 h1)
  linarith

/-- **The freezing diffeomorphism `Ψ_κ` of `S²`**: `ψ_κ` in the chart `χ`, the identity near
`∞`. -/
def nodeKT_PsiD : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeKT_liftD (Classical.choose_spec (nodeKT_chart_of_eps hκ))

lemma nodeKT_PsiD_chi_symm (z : ℂ) :
    nodeKT_PsiD hκ (nodeU_chart.symm z) = nodeU_chart.symm (nodeKS_psi h0 h1 κ z) :=
  nodeKT_lift_chi_symm _ z

lemma nodeKT_PsiD_neg : nodeKT_PsiD hκ (-pt 2) = -pt 2 := nodeKT_lift_neg _

/-- `Ψ_κ` maps the marked points of `S(κ₀)` to those of `S(κ)`. -/
theorem nodeKT_PsiD_pts (i : Fin 4) :
    nodeKT_PsiD hκ (nodeDef212_pts κ₀ i) = nodeDef212_pts κ i := by
  obtain ⟨m1, m0, mk⟩ := nodeKS_psi_marked h0 h1 κ
  fin_cases i
  · change nodeKT_PsiD hκ (pt 0) = pt 0
    rw [← nodeSa_chi_symm_one, nodeKT_PsiD_chi_symm, m1]
  · exact nodeKT_PsiD_neg hκ
  · change nodeKT_PsiD hκ (pt 2) = pt 2
    rw [← nodeSa_chi_symm_zero, nodeKT_PsiD_chi_symm, m0]
  · change nodeKT_PsiD hκ (nodeU_chart.symm κ₀) = nodeU_chart.symm κ
    rw [nodeKT_PsiD_chi_symm, mk]

/-- **The frozen structure `j*(κ) = Ψ_κ^* j`** on `S²`. -/
def nodeKT_jFrozen : AlmostComplexStructure E2 S2 := nodeKT_pullJ (nodeKT_PsiD hκ) jStd

/-- **The freezing as an isomorphism of noded Riemann surfaces**:
`Ψ_κ : (S², j*(κ), e₀, -e₂, e₂, χ⁻¹(κ₀)) ≅ S(κ)` for `κ` near `κ₀`. -/
def nodeKT_freezeIso :
    (nodeKT_sphereJ (nodeKT_jFrozen hκ) (nodeDef212_pts κ₀)
      (nodeDef212_pts_injective h0 h1)).Iso
      (nodeDef212_sph κ (nodeKT_ne0_of_eps hκ) (nodeKT_ne1_of_eps hκ)) :=
  nodeKT_pullIso (nodeKT_PsiD hκ) jStd (nodeDef212_pts_injective h0 h1)
    (nodeDef212_pts_injective (nodeKT_ne0_of_eps hκ) (nodeKT_ne1_of_eps hκ))
    (nodeKT_PsiD_pts hκ)

end freeze

/-! ## 6. Independence of the choice of the bump -/

/-- **The class of the Kodaira differential of a frozen family** is `KS_P (2i ξ(P))`, `ξ` the
vector field `G_δ ∂_z` of the family, for any marked points `P`. -/
theorem nodeKT_KS_frozen_gen {m : ℕ} {γ : Fin m → ℂ → ℂ} (hγ : ∀ k, ContDiff ℝ ∞ (γ k))
    (hF : nodeKT_FarAll γ) {n : ℕ} {P : Fin n → S2} (hP : Injective P) (δ : Fin m → ℂ) :
    (Submodule.Quotient.mk (nodeKT_DjForm hγ hF δ) : nodeKS_H1 P) =
      nodeKT_KS P hP ((2 * Complex.I) • nodeKT_ev P (nodeKT_Xi hγ hF δ)) := by
  rw [map_smul, nodeKT_KS_ev, nodeKT_DjForm_eq]
  rfl

/-- **A bump for the fourth point of `S(κ₀)`**: smooth, vanishing near `∞` and at `1`, `0`,
equal to `1` at `κ₀`. -/
def nodeKT_BumpAt (κ₀ : ℂ) (β : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ β ∧ nodeKT_Far β ∧ β 1 = 0 ∧ β 0 = 0 ∧ β κ₀ = 1

/-- The bump of `GWMemoir.NodeKS` is one. -/
lemma nodeKT_bumpAt_nodeKS {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : κ₀ ≠ 1) :
    nodeKT_BumpAt κ₀ fun z => (nodeKS_bump h0 h1 z : ℂ) := by
  refine ⟨nodeKS_contDiff_bump h0 h1, ⟨‖κ₀‖ + nodeKS_r κ₀, nodeKT_R_pos h0 h1, fun z hz => ?_⟩,
    by simp [nodeKS_bump_one], by simp [nodeKS_bump_zero], by simp [nodeKS_bump_self]⟩
  change (nodeKS_bump h0 h1 z : ℂ) = 0
  rw [nodeKS_bump_far h0 h1 hz, Complex.ofReal_zero]

lemma nodeKT_farAll_one {β : ℂ → ℂ} (hβ : nodeKT_Far β) : nodeKT_FarAll fun _ : Fin 1 => β := by
  obtain ⟨R, hR, h⟩ := hβ
  exact ⟨R, hR, fun _ z hz => h z hz⟩

/-- The frozen family of `GWMemoir.NodeKS` is the frozen family of `GWMemoir.NodeKTFrozen`
for the single function `β`: `ψ_κ = ψ_{κ - κ₀}`. -/
lemma nodeKT_psi_nodeKS {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : κ₀ ≠ 1) (κ : ℂ) :
    nodeKT_psi (fun _ : Fin 1 => fun z => (nodeKS_bump h0 h1 z : ℂ)) (fun _ => κ - κ₀) =
      nodeKS_psi h0 h1 κ := by
  funext z
  simp [nodeKT_psi, nodeKT_G, nodeKS_psi, nodeKS_beta]

/-- **Independence of the bump**: for every bump `β` at the fourth point of `S(κ₀)`, the frozen
family `ψ_κ = id + (κ - κ₀) β` has Kodaira–Spencer class `[Dj(δ)] = KS_κ₀(δ)`
(`nodeKS_KS`, computed there for one particular bump). -/
theorem nodeKT_KS_bump_indep {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : κ₀ ≠ 1) {β : ℂ → ℂ}
    (hβ : nodeKT_BumpAt κ₀ β) (δ : Fin 1 → ℂ) :
    (Submodule.Quotient.mk (nodeKT_DjForm (fun _ => hβ.1) (nodeKT_farAll_one hβ.2.1) δ) :
      nodeKS_H1 (nodeDef212_pts κ₀)) = nodeKS_KS h0 h1 (δ 0) := by
  obtain ⟨_, _, hb1, hb0, hbk⟩ := hβ
  rw [nodeKT_KS_frozen_gen _ _ (nodeDef212_pts_injective h0 h1), nodeKT_KS_nodeKS h0 h1]
  congr 1
  funext i
  rw [Pi.smul_apply, nodeKT_ev_apply, nodeKT_co_pts, smul_eq_mul]
  fin_cases i <;>
    simp [nodeKT_Xi, nodeKT_valO, nodeKT_vfOf, nodeKT_G, hb1, hb0, hbk]

/-! ## 7. The linearized uniformization with parameters -/

/-- **Linearized uniformization with parameters at `S(κ₀)`**: every infinitesimal deformation
`η ∈ Ω^{0,1}` of the complex structure is, uniquely in `δ`, the sum of `∂̄ξ` for a vector field
`ξ` vanishing at the marked points (an infinitesimal `ψ^* j`, `ψ` near the identity keeping the
points in place) and the Kodaira differential `Dj(δ)` of the family of normal forms. -/
theorem nodeKT_linear_unif {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : κ₀ ≠ 1) (η : nodeKS_Om) :
    ∃! δ : ℂ, ∃ ξ : nodeKS_Gam0 (nodeDef212_pts κ₀),
      η = nodeKS_dbar0 (nodeDef212_pts κ₀) ξ + nodeKS_DjForm h0 h1 δ := by
  have hmk : ∀ δ : ℂ, (∃ ξ : nodeKS_Gam0 (nodeDef212_pts κ₀),
      η = nodeKS_dbar0 (nodeDef212_pts κ₀) ξ + nodeKS_DjForm h0 h1 δ) ↔
        nodeKS_KS h0 h1 δ = Submodule.Quotient.mk η := by
    intro δ
    change _ ↔ Submodule.Quotient.mk (nodeKS_DjForm h0 h1 δ) = Submodule.Quotient.mk η
    rw [Submodule.Quotient.eq]
    constructor
    · rintro ⟨ξ, rfl⟩
      exact ⟨-ξ, by rw [map_neg]; abel⟩
    · rintro ⟨ξ, hξ⟩
      exact ⟨-ξ, by rw [map_neg, hξ]; abel⟩
  obtain ⟨δ, hδ⟩ := (nodeKS_KS_bijective h0 h1).2 (Submodule.Quotient.mk η)
  refine ⟨δ, (hmk δ).2 hδ, fun δ' h' => (nodeKS_KS_bijective h0 h1).1 ?_⟩
  rw [(hmk δ').1 h', hδ]

end GWMemoir

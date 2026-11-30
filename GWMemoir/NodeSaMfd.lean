import GWMemoir.NodeSaMfdMob

/-!
# The glued surface `S_a` as a smooth surface in its own right

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–20, Figures 2.1, 2.4) and p. 63, at the nodal pair of `twoSpheres`, with the
exponential gluing profile and the small disk structure `nodeU_stdDisks`, for `0 < |a| < 1/2`.

`GWMemoir.NodeUnif` builds `S_a = (S \ (D_x ∪ D_y)) ∪ Z_a` as a set (`nodeU_Sa`), and
`GWMemoir.NodeSaSphere` identifies it with the Riemann sphere by the bijection `Φ_a`, whose
expressions in the coordinates of the three pieces are holomorphic (`nodeSa_Phi_charts`).  Here
the set `S_a` (the type `NodeSaM a`, a copy of `nodeU_Sa` without the topology of a disjoint
union) is given the structure of a smooth surface, of a Riemann surface with four marked points,
and of a noded Riemann surface of the library (`NodalSurface`).

## The smooth structure

The topology and the smooth atlas of `S_a` are those for which `Φ_a` is a diffeomorphism onto
`S²` (`nodeSaMfd_Phi`).  This is the structure of the gluing: its holomorphic charts are the
**glued disc charts** of p. 13,

* `z = nodeSaMfd_zChart`: on the core of the first sphere `z = χ(p)`, the coordinate of the disc
  `D_x`; on `Z_a`, `z = e^{-2π(s + 1 + it)}` (the positive polar coordinate `[s, t]`); on the core
  of the second sphere `z = c(a) σ₁(p)` (`nodeSaMfd_zChart_core1`, `_cyl`, `_core2`);
* `w = nodeSaMfd_wChart`: on the core of the second sphere `w = χ(p)`, the coordinate of `D_y`;
  on `Z_a`, `w = e^{-2π(R - s + 1 - i(t - ϑ))}` (the negative polar coordinate, Figure 2.4)
  (`nodeSaMfd_wChart_core2`, `_cyl`);
* **`nodeSaMfd_gluing`**: `z w = c(a)` where both are defined, `c(a) = e^{-2π(R + 2)} a/|a|`
  (the gluing `s' = s - R`, `t' = t - ϑ`).

Both charts are holomorphic for the complex structure `j(a)` (`nodeSaMfd_zChart_holo`,
`nodeSaMfd_wChart_holo`), and they cover `S_a`.

## Main results

* `NodeSaM a`: a compact Hausdorff smooth surface (`ChartedSpace E2`, `IsManifold 𝓘(ℝ, E2) ∞`).
* **`nodeSaMfd_Phi`**: `Φ_a : S_a → S²` is a diffeomorphism, with derivative the identity in the
  charts (`nodeSaMfd_mfderiv_Phi`); **`nodeSaMfd_Psi`**: so is `Ψ_a = M_{c(a)} ∘ Φ_a`.
* `nodeSaMfd_j`: the complex structure `j(a)` of the pieces, and **`nodeSaMfd_surf a`**:
  `(S_a, j(a), M_a, ∅)` as a noded Riemann surface on the set `S_a` itself.
* **`nodeSaMfd_iso`**: `Ψ_a` is an isomorphism of noded Riemann surfaces from
  `nodeSaMfd_surf a` to the four-pointed Riemann sphere `nodeSa_surf a` of
  `GWMemoir.NodeSaSphere`; so the two descriptions of `S_a` agree, and every result proved for
  `nodeSa_surf a` holds for `nodeSaMfd_surf a` (`nodeSaMfd_iso_eq`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The type `S_a` and its topology -/

/-- **The glued surface `S_a`** as a type of its own, `0 < |a| < 1/2`. -/
def NodeSaM (a : ℂ) (_ha0 : a ≠ 0) (_ha : ‖a‖ < 1 / 2) : Type :=
  nodeU_Sa nodeU_stdDisks (glLength a)

variable {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}

/-- `Φ_a` as an equivalence `S_a ≃ S²`. -/
def nodeSaMfd_equiv : NodeSaM a ha0 ha ≃ S2 :=
  Equiv.ofBijective (nodeSa_Phi a) (nodeSa_Phi_bijective ha0 ha)

lemma nodeSaMfd_equiv_apply (x : NodeSaM a ha0 ha) : nodeSaMfd_equiv x = nodeSa_Phi a x := rfl

instance : TopologicalSpace (NodeSaM a ha0 ha) :=
  TopologicalSpace.induced (nodeSaMfd_equiv (ha0 := ha0) (ha := ha)) inferInstance

/-- `Φ_a` as a homeomorphism. -/
def nodeSaMfd_homeo : NodeSaM a ha0 ha ≃ₜ S2 where
  toEquiv := nodeSaMfd_equiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    change Continuous (nodeSaMfd_equiv (ha0 := ha0) (ha := ha)).symm
    refine continuous_induced_rng.2 ?_
    rw [Equiv.self_comp_symm]
    exact continuous_id

lemma nodeSaMfd_homeo_apply (x : NodeSaM a ha0 ha) : nodeSaMfd_homeo x = nodeSa_Phi a x := rfl

instance : T2Space (NodeSaM a ha0 ha) :=
  (nodeSaMfd_homeo (ha0 := ha0) (ha := ha)).isEmbedding.t2Space

instance : CompactSpace (NodeSaM a ha0 ha) :=
  (nodeSaMfd_homeo (ha0 := ha0) (ha := ha)).symm.compactSpace

instance : ConnectedSpace (NodeSaM a ha0 ha) :=
  (nodeSaMfd_homeo (ha0 := ha0) (ha := ha)).symm.surjective.connectedSpace
    (nodeSaMfd_homeo (ha0 := ha0) (ha := ha)).symm.continuous

/-! ## 2. The smooth structure -/

local notation "hΦ" => (nodeSaMfd_homeo (ha0 := ha0) (ha := ha))

instance : ChartedSpace E2 (NodeSaM a ha0 ha) where
  atlas := {f | ∃ c ∈ atlas E2 S2, f = (hΦ).toOpenPartialHomeomorph ≫ₕ c}
  chartAt x := (hΦ).toOpenPartialHomeomorph ≫ₕ chartAt E2 (hΦ x)
  mem_chart_source x := by simp [mem_chart_source]
  chart_mem_atlas x := ⟨_, chart_mem_atlas E2 _, rfl⟩

lemma nodeSaMfd_chartAt (x : NodeSaM a ha0 ha) :
    chartAt E2 x = (hΦ).toOpenPartialHomeomorph ≫ₕ chartAt E2 (hΦ x) := rfl

lemma nodeSaMfd_trans_symm_trans (c c' : OpenPartialHomeomorph S2 E2) :
    ((hΦ).toOpenPartialHomeomorph ≫ₕ c).symm ≫ₕ ((hΦ).toOpenPartialHomeomorph ≫ₕ c') =
      c.symm ≫ₕ c' := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc (hΦ).toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl_trans]

/-- **`S_a` is a smooth surface.** -/
instance : IsManifold 𝓘(ℝ, E2) ∞ (NodeSaM a ha0 ha) where
  compatible := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    rw [nodeSaMfd_trans_symm_trans]
    exact HasGroupoid.compatible hc hc'

theorem nodeSaMfd_contMDiff_Phi :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (hΦ : NodeSaM a ha0 ha → S2) := by
  intro x
  set c := chartAt E2 (hΦ x)
  have hx : x ∈ (chartAt E2 x).source := mem_chart_source E2 x
  have hcx : (chartAt E2 x) x ∈ c.target := c.map_source (mem_chart_source E2 (hΦ x))
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 x) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E2 x).open_source.mem_nhds hx)
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c.symm ((chartAt E2 x) x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hcx)
  refine (h2.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E2 x).open_source.mem_nhds hx] with y hy
  have hy' : hΦ y ∈ c.source := by simpa [nodeSaMfd_chartAt] using hy
  exact (c.left_inv hy').symm

theorem nodeSaMfd_contMDiff_Phi_symm :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ((hΦ).symm : S2 → NodeSaM a ha0 ha) := by
  intro y
  set x := (hΦ).symm y
  have hxy : hΦ x = y := (hΦ).apply_symm_apply y
  set c := chartAt E2 (hΦ x) with hc
  have hy : y ∈ c.source := by
    have := mem_chart_source E2 (hΦ x)
    rw [← hc] at this
    rwa [hxy] at this
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have hcy : c y ∈ (chartAt E2 x).target := by
    rw [nodeSaMfd_chartAt, ← hc, OpenPartialHomeomorph.trans_target]
    exact ⟨c.map_source hy, trivial⟩
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 x).symm (c y) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E2 x).open_target.mem_nhds hcy)
  refine (h2.comp y h1).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hy] with y' hy'
  change (hΦ).symm y' = (hΦ).symm (c.symm (c y'))
  rw [c.left_inv hy']

/-- **`Φ_a : S_a → S²` is a diffeomorphism.** -/
def nodeSaMfd_Phi : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NodeSaM a ha0 ha) S2 ∞ where
  toEquiv := nodeSaMfd_equiv
  contMDiff_toFun := nodeSaMfd_contMDiff_Phi
  contMDiff_invFun := nodeSaMfd_contMDiff_Phi_symm

lemma nodeSaMfd_Phi_apply (x : NodeSaM a ha0 ha) : nodeSaMfd_Phi x = nodeSa_Phi a x := rfl

lemma nodeSaMfd_Phi_eq_homeo (x : NodeSaM a ha0 ha) : nodeSaMfd_Phi x = hΦ x := rfl

/-- **In the charts of `S_a` and `S²`, `Φ_a` has derivative the identity.** -/
theorem nodeSaMfd_mfderiv_Phi (x : NodeSaM a ha0 ha) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_Phi : NodeSaM a ha0 ha → S2) x =
      ContinuousLinearMap.id ℝ E2 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_Phi : NodeSaM a ha0 ha → S2) x :=
    (nodeSaMfd_contMDiff_Phi x).mdifferentiableAt (by simp)
  have e : writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) x (nodeSaMfd_Phi : NodeSaM a ha0 ha → S2)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) x x)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) (hΦ x)] with z hz
    change extChartAt 𝓘(ℝ, E2) (hΦ x) (hΦ ((hΦ).symm ((extChartAt 𝓘(ℝ, E2) (hΦ x)).symm z)))
      = z
    rw [(hΦ).apply_symm_apply]
    exact (extChartAt 𝓘(ℝ, E2) (hΦ x)).right_inv hz
  rw [hmd.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [e.fderiv_eq, fderiv_id]

/-- The tangent coordinate changes of `S_a` are those of `S²`. -/
lemma nodeSaMfd_tcc (x y z : NodeSaM a ha0 ha) :
    (tangentBundleCore 𝓘(ℝ, E2) (NodeSaM a ha0 ha)).coordChange (achart E2 x) (achart E2 y) z =
      (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 (hΦ x)) (achart E2 (hΦ y))
        (hΦ z) := by
  change tangentCoordChange 𝓘(ℝ, E2) x y z = tangentCoordChange 𝓘(ℝ, E2) (hΦ x) (hΦ y) (hΦ z)
  rw [tangentCoordChange_def, tangentCoordChange_def]
  congr 1
  funext w
  change extChartAt 𝓘(ℝ, E2) (hΦ y) (hΦ ((hΦ).symm ((extChartAt 𝓘(ℝ, E2) (hΦ x)).symm w))) =
    extChartAt 𝓘(ℝ, E2) (hΦ y) ((extChartAt 𝓘(ℝ, E2) (hΦ x)).symm w)
  rw [(hΦ).apply_symm_apply]

/-! ## 3. The complex structure and the noded Riemann surface -/

/-- **The complex structure `j(a)` of `S_a`**, that of the pieces read through `Φ_a`. -/
def nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha) where
  J x := jStdMap (hΦ x)
  sq x := jStdMap_sq _
  smooth x₀ := by
    have hS := (jStdMap_smooth (hΦ x₀)).comp x₀ (nodeSaMfd_contMDiff_Phi x₀)
    refine hS.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
    have hx' : hΦ x ∈ (chartAt E2 (hΦ x₀)).source := by simpa [nodeSaMfd_chartAt] using hx
    change inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (fun x => jStdMap (hΦ x)) x₀ x =
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id jStdMap (hΦ x₀) (hΦ x)
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx hx,
      inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id jStdMap hx' hx']
    simp only [id_eq]
    rw [nodeSaMfd_tcc, nodeSaMfd_tcc]

lemma nodeSaMfd_j_apply (x : NodeSaM a ha0 ha) :
    (nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha)).J x =
      jStdMap (nodeSaMfd_Phi (ha0 := ha0) (ha := ha) x) :=
  rfl

variable (a ha0 ha) in
/-- **`(S_a, j(a), M_a, ∅)` as a noded Riemann surface**, on the set `S_a` itself: the marked
points `M_a` of the core (`nodeU_markedSa`), no nodal pairs. -/
def nodeSaMfd_surf : NodalSurface 4 where
  S := NodeSaM a ha0 ha
  j := nodeSaMfd_j
  marked := ⟨nodeU_markedSa nodeU_stdDisks (glLength a), nodeU_markedSa_injective _ _⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

/-- `Ψ_a = M_{c(a)} ∘ Φ_a` as a diffeomorphism `S_a → S²`. -/
def nodeSaMfd_Psi : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NodeSaM a ha0 ha) S2 ∞ :=
  nodeSaMfd_Phi.trans (nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha))

lemma nodeSaMfd_Psi_apply (x : NodeSaM a ha0 ha) :
    nodeSaMfd_Psi (ha0 := ha0) (ha := ha) x = nodeSa_Psi a x := by
  change nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) (nodeSa_Phi a x) =
    nodeSa_mob (nodeSa_c a) (nodeSa_Phi a x)
  rw [nodeSaMfd_mobC_apply]

local notation "ΦD" => (nodeSaMfd_Phi (ha0 := ha0) (ha := ha))
local notation "ΨD" => (nodeSaMfd_Psi (ha0 := ha0) (ha := ha))

/-- `Ψ_a` is holomorphic: `TΨ_a ∘ j(a) = j ∘ TΨ_a`. -/
theorem nodeSaMfd_Psi_holo (x : NodeSaM a ha0 ha) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ΨD : NodeSaM a ha0 ha → S2) x).comp
        ((nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha)).J x) =
      (jStdMap (ΨD x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ΨD : NodeSaM a ha0 ha → S2) x) := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mobC hc1 hcI) (ΦD x) :=
    (nodeSaMfd_mobC hc1 hcI).contMDiff.mdifferentiable (by simp) _
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ΦD : NodeSaM a ha0 ha → S2) x :=
    (nodeSaMfd_contMDiff_Phi x).mdifferentiableAt (by simp)
  have e : (ΨD : NodeSaM a ha0 ha → S2) =
      (nodeSaMfd_mobC hc1 hcI) ∘ (ΦD : NodeSaM a ha0 ha → S2) := rfl
  have hm : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ΨD : NodeSaM a ha0 ha → S2) x =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mobC hc1 hcI) (ΦD x) := by
    rw [e, mfderiv_comp x hd1 hd2, nodeSaMfd_mfderiv_Phi]
    rfl
  rw [hm]
  exact nodeSaMfd_mobC_holo hc1 hcI (ΦD x)

variable (a ha0 ha) in
/-- **The two descriptions of `S_a` agree**: `Ψ_a` is an isomorphism of noded Riemann surfaces
from `(S_a, j(a), M_a, ∅)` to the four-pointed Riemann sphere `nodeSa_surf a`. -/
def nodeSaMfd_iso : (nodeSaMfd_surf a ha0 ha).Iso (nodeSa_surf a ha0 ha) where
  φ := ΨD
  holo x := nodeSaMfd_Psi_holo x
  marked i := (nodeSaMfd_Psi_apply (ha0 := ha0) (ha := ha)
    (nodeU_markedSa nodeU_stdDisks (glLength a) i)).trans (nodeSa_Psi_marked ha0 ha i)
  nodes := by simp [nodeSaMfd_surf, nodeSa_surf]

lemma nodeSaMfd_iso_apply (x : NodeSaM a ha0 ha) :
    (nodeSaMfd_iso a ha0 ha).φ x = nodeSa_Psi a x := nodeSaMfd_Psi_apply x

/-- A point of the set `nodeU_Sa` as a point of `S_a`. -/
def nodeSaMfd_mk (x : nodeU_Sa nodeU_stdDisks (glLength a)) : NodeSaM a ha0 ha := x

lemma nodeSaMfd_Phi_mk (x : nodeU_Sa nodeU_stdDisks (glLength a)) :
    ΦD (nodeSaMfd_mk x) = nodeSa_Phi a x := rfl

lemma nodeSaMfd_Psi_mk (x : nodeU_Sa nodeU_stdDisks (glLength a)) :
    ΨD (nodeSaMfd_mk x) = nodeSa_Psi a x := nodeSaMfd_Psi_apply _

/-- **Definition 2.12, third condition, on the surface `S_a` itself**: an isomorphism
`(S_a, j(a), M_a) → (S_{a'}, j(a'), M_{a'})` forces `a' = a`, and it is the identity, read
through `Ψ_a` and `Ψ_{a'}`. -/
theorem nodeSaMfd_iso_eq {a' : ℂ} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}
    (f : (nodeSaMfd_surf a ha0 ha).Iso (nodeSaMfd_surf a' ha0' ha')) :
    a = a' ∧ ∀ x : NodeSaM a ha0 ha,
      nodeSaMfd_Psi (ha0 := ha0') (ha := ha') (f.φ x) = ΨD x := by
  have h := nodeSa_iso_eq (((nodeSaMfd_iso a ha0 ha).symm.trans f).trans
    (nodeSaMfd_iso a' ha0' ha'))
  refine ⟨h.1, fun x => ?_⟩
  have h2 := h.2 ((nodeSaMfd_iso a ha0 ha).φ x)
  have h3 := congrArg (fun y => (nodeSaMfd_iso a' ha0' ha').φ (f.φ y))
    (NodalSurface.Iso.symm_apply_apply (nodeSaMfd_iso a ha0 ha) x).symm
  exact h3.trans h2

/-! ## 4. The glued disc charts -/

/-- **The glued chart `z`**: `χ ∘ Φ_a`, the coordinate of the disc `D_x` extended over `Z_a` and the
second core. -/
def nodeSaMfd_zChart : OpenPartialHomeomorph (NodeSaM a ha0 ha) ℂ :=
  (hΦ).toOpenPartialHomeomorph ≫ₕ nodeU_chart

/-- `κ_c : z ↦ c/z` as a diffeomorphism of `S²` (`c ≠ 0`). -/
def nodeSaMfd_kap (c : ℂ) (hc : c ≠ 0) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD one_ne_zero (nodeSaMfd_det_inv hc)

lemma nodeSaMfd_kap_apply (c : ℂ) (hc : c ≠ 0) (y : S2) :
    nodeSaMfd_kap c hc y = nodeSaMfd_mob 0 c 1 0 y := rfl

/-- **The glued chart `w`**: `χ ∘ κ_{c(a)} ∘ Φ_a`, the coordinate of the disc `D_y` extended over
`Z_a` and the first core. -/
def nodeSaMfd_wChart : OpenPartialHomeomorph (NodeSaM a ha0 ha) ℂ :=
  (hΦ).toOpenPartialHomeomorph ≫ₕ
    (nodeSaMfd_kap (nodeSa_c a) (nodeSa_c_ne_zero a)).toHomeomorph.toOpenPartialHomeomorph ≫ₕ
      nodeU_chart

lemma nodeSaMfd_zChart_apply (x : NodeSaM a ha0 ha) :
    nodeSaMfd_zChart x = nodeU_chart (ΦD x) := rfl

lemma nodeSaMfd_wChart_apply (x : NodeSaM a ha0 ha) :
    nodeSaMfd_wChart x = nodeU_chart (nodeSaMfd_mob 0 (nodeSa_c a) 1 0 (ΦD x)) := rfl

lemma nodeSaMfd_mem_zChart (x : NodeSaM a ha0 ha) :
    x ∈ nodeSaMfd_zChart.source ↔ ΦD x ≠ -pt 2 := by
  rw [← nodeSa_mem_chi_source_iff]
  simp only [nodeSaMfd_zChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage]
  rfl

lemma nodeSaMfd_mem_wChart (x : NodeSaM a ha0 ha) :
    x ∈ nodeSaMfd_wChart.source ↔ nodeSaMfd_mob 0 (nodeSa_c a) 1 0 (ΦD x) ≠ -pt 2 := by
  rw [← nodeSa_mem_chi_source_iff]
  simp only [nodeSaMfd_wChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage]
  rfl

theorem nodeSaMfd_zChart_core1 (p : S2) (hp : ¬ nodeSa_disc p) :
    nodeSaMfd_zChart (nodeSaMfd_mk (ha0 := ha0) (ha := ha) (Sum.inl (nodeSa_core1 p hp))) =
      nodeU_chart p :=
  rfl

theorem nodeSaMfd_zChart_cyl (s t : ℝ) (hs : s ∈ Icc 0 (glLength a)) :
    nodeSaMfd_zChart (nodeSaMfd_mk (ha0 := ha0) (ha := ha) (Sum.inr (⟨s, hs⟩, (t : S1)))) =
      Complex.exp (-2 * Real.pi * ((s + t * Complex.I : ℂ) + 1)) :=
  (nodeSa_Phi_charts (a := a)).2.2.1 s t hs

theorem nodeSaMfd_zChart_core2 (p : S2) (hp : ¬ nodeSa_disc p) :
    nodeSaMfd_zChart (nodeSaMfd_mk (ha0 := ha0) (ha := ha) (Sum.inl (nodeSa_core2 p hp))) =
      nodeSa_c a * sig p :=
  (nodeSa_Phi_charts (a := a)).2.1 p hp

lemma nodeSaMfd_ne_pt2_of_core (p : S2) (hp : ¬ nodeSa_disc p) : p ≠ pt 2 := by
  rintro rfl; exact hp nodeSa_disc_pt2

/-- **The gluing relation `z w = c(a)`** at every point where both glued charts are defined. -/
theorem nodeSaMfd_gluing {x : NodeSaM a ha0 ha} (hz : x ∈ nodeSaMfd_zChart.source)
    (hw : x ∈ nodeSaMfd_wChart.source) :
    nodeSaMfd_zChart x * nodeSaMfd_wChart x = nodeSa_c a := by
  set y := ΦD x with hy
  have hy1 : y ≠ -pt 2 := (nodeSaMfd_mem_zChart x).1 hz
  have hy2 : y ≠ pt 2 := by
    intro h
    have hw' := (nodeSaMfd_mem_wChart x).1 hw
    rw [← hy, h, nodeSaMfd_mob_pole nodeSa_pt2_ne_neg (by rw [holChart_neg_pt2]; simp)] at hw'
    exact hw' rfl
  rw [nodeSaMfd_zChart_apply, nodeSaMfd_wChart_apply, ← hy, nodeSaMfd_inv_eq hy2,
    nodeSa_chi_chi_symm, nodeSa_sig_eq_inv hy1 hy2]
  have hz0 : nodeU_chart y ≠ 0 := fun h => hy2 ((nodeSa_chi_eq_zero_iff hy1).1 h)
  field_simp

/-- **On the second core, `w` is the coordinate `χ` of the second sphere.** -/
theorem nodeSaMfd_wChart_core2 (p : S2) (hp : ¬ nodeSa_disc p) (hp' : p ≠ -pt 2) :
    nodeSaMfd_wChart (nodeSaMfd_mk (ha0 := ha0) (ha := ha) (Sum.inl (nodeSa_core2 p hp))) =
      nodeU_chart p := by
  have hp2 := nodeSaMfd_ne_pt2_of_core p hp
  have hc := nodeSa_c_ne_zero a
  have hs0 : sig p ≠ 0 := by
    rw [nodeSa_sig_eq_inv hp' hp2]
    exact inv_ne_zero fun h => hp2 ((nodeSa_chi_eq_zero_iff hp').1 h)
  set y := nodeU_chart.symm (nodeSa_c a * sig p) with hy
  have hy2 : y ≠ pt 2 := by
    intro h
    have := congrArg nodeU_chart h
    rw [hy, nodeSa_chi_chi_symm, holChart_neg_pt2] at this
    exact mul_ne_zero hc hs0 this
  rw [nodeSaMfd_wChart_apply, nodeSaMfd_Phi_mk, nodeSa_Phi_core2, ← hy, nodeSaMfd_inv_eq hy2,
    nodeSa_chi_chi_symm, nodeSa_sig_eq_inv (nodeSa_chi_symm_ne _) hy2, nodeSa_chi_chi_symm,
    nodeSa_sig_eq_inv hp' hp2]
  have hz0 : nodeU_chart p ≠ 0 := fun h => hp2 ((nodeSa_chi_eq_zero_iff hp').1 h)
  field_simp

/-- **On `Z_a`, `w` is the coordinate of the lift `σ_y(s - R, t - ϑ)` to the second sphere**,
`w = e^{-2π(R - s + 1 - i(t - ϑ))}` (Figure 2.4). -/
theorem nodeSaMfd_wChart_cyl (z : Zcyl (glLength a)) :
    nodeSaMfd_wChart (nodeSaMfd_mk (ha0 := ha0) (ha := ha) (Sum.inr z)) =
      nodeU_ep (-(sh (glLength a) (glTwist a) (z.1.1, z.2)).1,
        -(sh (glLength a) (glTwist a) (z.1.1, z.2)).2) := by
  have hrel := nodeSa_gluing_relation a z
  have h0 : nodeU_ep (z.1.1, z.2) ≠ 0 := nodeU_ep_ne_zero _
  have hy1 : ΦD (nodeSaMfd_mk (Sum.inr z)) ≠ -pt 2 := by
    rw [nodeSaMfd_Phi_mk, nodeSa_Phi_cyl]; exact nodeSa_chi_symm_ne _
  have hy2 : ΦD (nodeSaMfd_mk (Sum.inr z)) ≠ pt 2 := by
    rw [nodeSaMfd_Phi_mk, nodeSa_Phi_cyl]; exact nodeU_symm_ep_ne_pt2 _
  have hz := (nodeSaMfd_mem_zChart _).2 hy1
  have hw : nodeSaMfd_mk (ha0 := ha0) (ha := ha) (Sum.inr z) ∈ nodeSaMfd_wChart.source := by
    rw [nodeSaMfd_mem_wChart, nodeSaMfd_inv_eq hy2]
    exact nodeSa_chi_symm_ne _
  have hg := nodeSaMfd_gluing hz hw
  rw [nodeSaMfd_zChart_apply, nodeSaMfd_Phi_mk, nodeSa_Phi_cyl, nodeSa_chi_chi_symm,
    ← hrel] at hg
  exact mul_left_cancel₀ h0 hg

/-- **The glued chart `z` is holomorphic for `j(a)`.** -/
theorem nodeSaMfd_zChart_holo {x : NodeSaM a ha0 ha} (hx : x ∈ nodeSaMfd_zChart.source) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeSaMfd_zChart x ∧ ∀ v : E2,
      (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeSaMfd_zChart x
        ((nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha)).J x v)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeSaMfd_zChart x v) := by
  have hy : ΦD x ∈ nodeU_chart.source :=
    (nodeSa_mem_chi_source_iff _).2 ((nodeSaMfd_mem_zChart x).1 hx)
  obtain ⟨hd, hj⟩ := holChart_holo (-1) (by norm_num) _ hy
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ΦD : NodeSaM a ha0 ha → S2) x :=
    (nodeSaMfd_contMDiff_Phi x).mdifferentiableAt (by simp)
  have e : (nodeSaMfd_zChart : NodeSaM a ha0 ha → ℂ) =
      nodeU_chart ∘ (ΦD : NodeSaM a ha0 ha → S2) := rfl
  have hm : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (nodeSaMfd_zChart : NodeSaM a ha0 ha → ℂ) x =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (ΦD x) := by
    rw [e, mfderiv_comp x hd hd2, nodeSaMfd_mfderiv_Phi]
    rfl
  refine ⟨e ▸ hd.comp x hd2, fun v => ?_⟩
  rw [hm, nodeSaMfd_j_apply]
  exact hj v

/-- **The glued chart `w` is holomorphic for `j(a)`.** -/
theorem nodeSaMfd_wChart_holo {x : NodeSaM a ha0 ha} (hx : x ∈ nodeSaMfd_wChart.source) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeSaMfd_wChart x ∧ ∀ v : E2,
      (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeSaMfd_wChart x
        ((nodeSaMfd_j : AlmostComplexStructure E2 (NodeSaM a ha0 ha)).J x v)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeSaMfd_wChart x v) := by
  set K := nodeSaMfd_kap (nodeSa_c a) (nodeSa_c_ne_zero a)
  have hy : K (ΦD x) ∈ nodeU_chart.source :=
    (nodeSa_mem_chi_source_iff _).2 ((nodeSaMfd_mem_wChart x).1 hx)
  obtain ⟨hd, hj⟩ := holChart_holo (-1) (by norm_num) _ hy
  have hK : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) K (ΦD x) :=
    K.contMDiff.mdifferentiable (by simp) _
  have hKj := (nodeSaMfd_mob_smooth one_ne_zero (nodeSaMfd_det_inv (nodeSa_c_ne_zero a))
    (ΦD x)).2
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ΦD : NodeSaM a ha0 ha → S2) x :=
    (nodeSaMfd_contMDiff_Phi x).mdifferentiableAt (by simp)
  have e : (nodeSaMfd_wChart : NodeSaM a ha0 ha → ℂ) =
      nodeU_chart ∘ K ∘ (ΦD : NodeSaM a ha0 ha → S2) := rfl
  have hm : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (nodeSaMfd_wChart : NodeSaM a ha0 ha → ℂ) x =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (K (ΦD x))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) K (ΦD x)) := by
    rw [e, mfderiv_comp x hd (hK.comp x hd2), mfderiv_comp x hK hd2, nodeSaMfd_mfderiv_Phi]
    rfl
  refine ⟨e ▸ hd.comp x (hK.comp x hd2), fun v => ?_⟩
  rw [hm, nodeSaMfd_j_apply]
  have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mob 0 (nodeSa_c a) 1 0) (ΦD x)
      (jStdMap (ΦD x) v) = jStdMap (nodeSaMfd_mob 0 (nodeSa_c a) 1 0 (ΦD x))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mob 0 (nodeSa_c a) 1 0) (ΦD x) v) :=
    congrArg (fun L => L v) hKj
  change (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (K (ΦD x))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) K (ΦD x) (jStdMap (ΦD x) v))) = _
  rw [show (K : S2 → S2) = nodeSaMfd_mob 0 (nodeSa_c a) 1 0 from rfl, h1]
  exact hj _

/-- **The two glued charts cover `S_a`.** -/
theorem nodeSaMfd_charts_cover (x : NodeSaM a ha0 ha) :
    x ∈ nodeSaMfd_zChart.source ∨ x ∈ nodeSaMfd_wChart.source := by
  by_cases h : ΦD x = -pt 2
  · right
    rw [nodeSaMfd_mem_wChart, h, nodeSaMfd_mob_neg]
    exact nodeSa_chi_symm_ne _
  · exact Or.inl ((nodeSaMfd_mem_zChart x).2 h)

end GWMemoir

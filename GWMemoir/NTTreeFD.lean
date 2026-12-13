import GWMemoir.NTTreeLevels
import GWMemoir.GwIsoFormDense
import GWMemoir.NTNodeMod

/-!
# The smooth forms are dense on every level of the fibre, on every tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7, the fibre of
`(0,1)`-forms of class `(2+m, δ_m)`), §2.4 (p. 51), Proposition 4.23 (p. 118), at the constant
map `u ≡ q` from a tree of spheres `T.X` (`GWMemoir.NTDom`): the input `NTFormsDenseLv` of
`SphTree.ntOntoHyp` (`GWMemoir.NTTreeOnto`) for the class `NTTreeSmoothForm`.

## How the `twoSpheres` argument carries over

On `twoSpheres` (`ntFormsDenseLv_twoSpheres`) a point `y` of the fibre on level `M` is `Φ_M y`
(`phiN_eq_self_fibre`), a limit of `Φ_M` of tuples of test functions; these are representatives of
forms anti-linear and smooth on both spheres (`phiN_testTuple_rep`).  The operator `Φ` is built
there under `GlueCharts`, and `GlueCharts.disjoint` enters only through `χ_{j'} = 0` on the part
`s ≥ s₀` of every other neck `j` and at its nodal point.  This is the separation recorded by
`gwIsoKD_Charts` (`GWMemoir.GwIsoKDenseGlue`), under which `Φ`, its identity on the fibre and its
values on tuples of test functions are proved for any nodal surface
(`GWMemoir.GwIsoFormDenseCoef`, `GWMemoir.GwIsoFormDenseRep`, `GWMemoir.GwIsoFormDense`).  The
separation follows from the disjointness of the caps (`NTGlueCharts.capDisjoint`), as in
`GWMemoir.NTGlueData`.  The smoothness of the glued forms read along smooth maps
`τ : ℂ → S` (`contDiff_testTermX`, `contDiff_neckTerm`) holds on any nodal surface; on a tree it
gives smooth coefficients in both holomorphic charts of every component.

## Contents

* `ntGwIsoCharts_of_ntGlue`: `NTGlueCharts A` gives `gwIsoKD_Charts A`.
* `NTAlongSmooth`, `ntAlongSmooth_glueForm`, `ntAlongSmooth_gwIsoFD`: forms smooth along smooth
  maps from `ℂ`; the glued forms of tuples of test functions are such forms.
* **`ntFormsDenseLv_of_charts`**, **`ntFormsDenseLv_of_ntGlue`**: on any nodal surface with charts
  onto `ℝ²`, an atlas with `gwIsoKD_Charts` (or `NTGlueCharts`) whose polar coordinates avoid the
  nodal points, and a class `S` containing `projF J(q) G` for every `G` smooth along smooth maps,
  `NTFormsDenseLv A δ h0 hmono J S`.
* `SphTree.ntNode_not_mem_source`, `SphTree.ntPolar_offNode`: on a tree with the standard neck
  charts and injective node map, the neck chart `j` misses the other nodal points, and the polar
  coordinates avoid the nodal points.
* `SphTree.ntTreeSmoothForm_of_along`: `projF J(q) G` is in `NTTreeSmoothForm` for `G` smooth
  along smooth maps.
* **`SphTree.ntFormsDenseLv`**: `NTFormsDenseLv A δ h0 hmono J (NTTreeSmoothForm (J.J q) T)` for
  every tree, every atlas with `T.IsStdNeck A` and `NTGlueCharts A`, and all weights.
* **`SphTree.ntOntoHypFD`**: with it, `NTOntoHyp` on a tree from `NTSmoothBlocksLv` alone.
* Witnesses: `ntFormsDenseLv_sphTree2`, `ntFormsDenseLv_chain3`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Separated neck charts from disjoint caps -/

section Charts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

/-- **Disjoint caps give the separation of the neck functions**: the support `zSet` of `χ_{j'}`
lies in the cap of `j'`, while the part `s ≥ s₀` of the neck `j` and its nodal point lie in the
cap of `j`. -/
theorem ntGwIsoCharts_of_ntGlue (H : NTGlueCharts A) : gwIsoKD_Charts A where
  target := H.target
  smooth := H.smooth
  smooth_symm := H.smooth_symm
  avoid := H.avoid
  sep j j' h _ hp hz := Set.disjoint_left.1 (H.capDisjoint j' j h)
    (NTGlue.zSet_sub_ntCap H j' hz) (NTGlue.polar_mem_ntCap H j hp)
  sepN j j' h hz := Set.disjoint_left.1 (H.capDisjoint j' j h)
    (NTGlue.zSet_sub_ntCap H j' hz) (NTGlue.node_mem_ntCap (A := A) j)

end Charts

/-! ## 2. Forms smooth along smooth maps from `ℂ` -/

section Along

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

variable (X) in
/-- A form **smooth along smooth maps from `ℂ`**: read along every smooth `τ : ℂ → S`, in every
direction, it is smooth. -/
def NTAlongSmooth (G : Form E X) : Prop :=
  ∀ τ : ℂ → X.S, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ τ → ∀ w : ℂ,
    ContDiff ℝ ∞ fun z => G (τ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z w)

/-- The glued form `∑ ρ_i · testForm φ i + ∑ χ_j · neckFormN` is smooth along smooth maps (the
proof of `contDiff_glueForm_along`, on any nodal surface). -/
theorem ntAlongSmooth_glueForm (hC : gwIsoKD_Charts A) (F : FormGlueN A) (J₀ : E →L[ℝ] E)
    (φ : Ix A → ℝ × ℝ → ℝ) (hφ : ∀ o, ContDiff ℝ ∞ (φ o)) (c : Fin A.nn → ℂ → E)
    (hc : ∀ j, ContDiff ℝ ∞ (c j)) :
    NTAlongSmooth X (glueForm F (testForm A φ) (fun j => neckFormN J₀ (A.hol j) (c j))) := by
  intro τ hτ w
  have e : (fun z => glueForm F (testForm A φ) (fun j => neckFormN J₀ (A.hol j) (c j))
      (τ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z w)) = fun z =>
        (∑ i, F.ρ i (τ z) • testForm A φ i (τ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z w)) +
        ∑ j, chiSN (A.hol j) (A.s0 j) (τ z) •
          neckFormN J₀ (A.hol j) (c j) (τ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z w) := by
    have key : ∀ (y : X.S) (v : E2), glueForm F (testForm A φ)
        (fun j => neckFormN J₀ (A.hol j) (c j)) y v =
          (∑ i, F.ρ i y • testForm A φ i y v) +
            ∑ j, chiSN (A.hol j) (A.s0 j) y • neckFormN J₀ (A.hol j) (c j) y v := by
      intro y v
      simp only [glueForm, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply]
    funext z
    exact key _ _
  rw [e]
  refine (ContDiff.sum fun i _ => ?_).add (ContDiff.sum fun j _ => ?_)
  · exact contDiff_testTermX A hτ φ hφ i (F.ρ i).contMDiff (F.hρ i) w
  · exact contDiff_neckTerm (hC.target j) (hC.smooth j) (hC.smooth_symm j).continuous
      (A.s0 j) J₀ (hc j) hτ w

/-- **The glued forms read by tuples of test functions are smooth along smooth maps**: the neck
forms `gwIsoFD_neckForm` have smooth coefficients `neckCoef` (`contDiff_neckCoef`). -/
theorem ntAlongSmooth_gwIsoFD (hC : gwIsoKD_Charts A) (F : FormGlueN A) (J₀ : E →L[ℝ] E)
    (φ : Ix A → ℝ × ℝ → ℝ) (hφ : ∀ o, IsTest (φ o))
    (γ : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (hγ : ∀ jk, IsTest (γ jk)) :
    NTAlongSmooth X (glueForm F (testForm A φ) (gwIsoFD_neckForm A J₀ γ)) :=
  ntAlongSmooth_glueForm hC F J₀ φ (fun o => (hφ o).smooth) _ fun j =>
    contDiff_neckCoef J₀ (contDiff_neckVal _ fun k => (hγ (j, k)).smooth)
      (neckVal_periodic _ fun k => (hγ (j, k)).periodic)
      (neckVal_eventually_zero _ fun k => hγ (j, k))

end Along

/-! ## 3. Density on every level, on any nodal surface -/

section Dense

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q : Q}
  {A : SectionAtlas (E := E) X (fun _ => q)} (J : AlmostComplexStructure E Q)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hT in
/-- **The forms of a class `S` are dense on every level of the fibre**, on any nodal surface with
charts onto `ℝ²`, for an atlas with `gwIsoKD_Charts` whose polar coordinates avoid the nodal
points, when `S` contains `projF J(q) G` for every form `G` smooth along smooth maps.  On level
`M`, `y = Φ_M y` (`gwIsoFD_phi_eq_self_fibre`) is a limit of `Φ_M` of tuples of test functions,
which represent `projF J(q)` of glued forms (`gwIsoFD_isFormRep_phi`, `ntAlongSmooth_gwIsoFD`). -/
theorem ntFormsDenseLv_of_charts (hC : gwIsoKD_Charts A)
    (hpn : ∀ j (x : ℝ × ℝ), ∀ p ∈ X.nodes, X.polar (A.hol j) x ∉ p)
    {S : Form E X → Prop} (hS : ∀ G, NTAlongSmooth X G → S (projF (J.J q) G)) :
    NTFormsDenseLv A δ h0 hmono J S := by
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue hC hT
  intro M y hy
  set ΦM := gwIsoFD_phiL hT hC F (J.J q) δ h0 hmono M
  have hyfix : ΦM y = y := (fibreBlocks A δ h0 hmono).toBase_injective M (by
    rw [gwIsoFD_toBase_phiL]
    exact gwIsoFD_phi_eq_self_fibre hT hC F J hpn hy)
  have hsub : ΦM '' gwIsoFD_tests A δ h0 hmono M ⊆ {z | ∃ η, S η ∧
      IsFormRep η ((fibreBlocks A δ h0 hmono).toBase M z)} := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨φ, hφ, γ, hγ, rfl⟩ := gwIsoFD_eq_tuple δ h0 hmono hw
    refine ⟨_, hS _ (ntAlongSmooth_gwIsoFD hC F (J.J q) φ hφ γ hγ), ?_⟩
    rw [gwIsoFD_toBase_phiL, gwIsoFD_toBase_tuple]
    exact gwIsoFD_isFormRep_phi hT hC F J (gwIsoFD_isGlueRep δ h0 hmono hT hC J φ hφ γ hγ)
  rw [← hyfix]
  exact closure_mono hsub (image_closure_subset_closure_image ΦM.continuous
    ⟨y, gwIsoFD_dense_tests δ h0 hmono M y, rfl⟩)

include hT in
/-- **`ntFormsDenseLv_of_charts` under `NTGlueCharts`** (`ntGwIsoCharts_of_ntGlue`). -/
theorem ntFormsDenseLv_of_ntGlue (H : NTGlueCharts A)
    (hpn : ∀ j (x : ℝ × ℝ), ∀ p ∈ X.nodes, X.polar (A.hol j) x ∉ p)
    {S : Form E X → Prop} (hS : ∀ G, NTAlongSmooth X G → S (projF (J.J q) G)) :
    NTFormsDenseLv A δ h0 hmono J S :=
  ntFormsDenseLv_of_charts hT J δ h0 hmono (ntGwIsoCharts_of_ntGlue H) hpn hS

end Dense

/-! ## 4. Trees of spheres -/

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} (T : SphTree m) {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

omit [FiniteDimensional ℝ E] in
/-- **The neck chart `j` of a tree misses the other nodal points**, for the standard neck charts
and an injective node map: the chart at `±e₂` of a component is defined off `∓e₂` and off the
other components. -/
theorem SphTree.ntNode_not_mem_source (hA : T.IsStdNeck A) (hinj : Injective A.node)
    {j j' : Fin A.nn} (h : j' ≠ j) : A.node j' ∉ (A.hol j).source := by
  have hnod : ∀ i, A.node i ∈ T.X.nodalPts := fun i => by
    obtain ⟨p, hp, hx⟩ := A.node_nodal i
    exact ⟨p, hp, hx⟩
  obtain ⟨⟨v, b⟩, hv⟩ := T.exists_endPt_of_nodal (hnod j)
  obtain ⟨⟨v', b'⟩, hv'⟩ := T.exists_endPt_of_nodal (hnod j')
  intro hs
  rw [hA j, hv, SphTree.nodeChart_endPt, NTSph.liftChart_source, hv'] at hs
  obtain ⟨z, hz, hz'⟩ := hs
  obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 hz'
  have hb : b' ≠ b := by
    rintro rfl
    exact h (hinj (hv'.trans hv.symm))
  cases b <;> cases b'
  · exact hb rfl
  · change (1 : ℝ) * ((ntSignPt true : S2) : E3) 2 ≠ 1 at hz
    rw [ntSignPt_coe2] at hz
    norm_num at hz
  · change (-1 : ℝ) * ((ntSignPt false : S2) : E3) 2 ≠ 1 at hz
    rw [ntSignPt_coe2] at hz
    norm_num at hz
  · exact hb rfl

/-- **On a tree the polar coordinates of the necks avoid the nodal points**, for the standard
neck charts and `NTGlueCharts`: `σ_j(s, t)` is sent to `e^{-2π(s+it)} ≠ 0` by the chart `j`, and
the other nodal points lie off its source. -/
theorem SphTree.ntPolar_offNode (hA : T.IsStdNeck A) (hGc : NTGlueCharts A) (j : Fin A.nn)
    (x : ℝ × ℝ) : ∀ p ∈ T.X.nodes, T.X.polar (A.hol j) x ∉ p := by
  intro p hp hx
  obtain ⟨j', hj'⟩ := A.nodal_node p hp _ hx
  have ht : expPolar x ∈ (A.hol j).target := by rw [hGc.target j]; trivial
  have hs : T.X.polar (A.hol j) x ∈ (A.hol j).source := T.X.polar_mem_source ht
  by_cases h : j' = j
  · subst h
    obtain ⟨-, hn0, -⟩ := A.isHol j'
    have hv : A.hol j' (T.X.polar (A.hol j') x) = expPolar x := by
      rw [NodalSurface.polar_eq, (A.hol j').right_inv ht]
    rw [← hj', hn0] at hv
    exact expPolar_ne_zero x hv.symm
  · exact T.ntNode_not_mem_source hA (ntNode_injective A hGc) h (hj' ▸ hs)

omit [FiniteDimensional ℝ E] in
/-- The derivative of `comp v ∘ σ_s⁻¹` is that of `σ_s⁻¹`. -/
theorem SphTree.ntMfderiv_comp_holChart (v : Fin (T.k + 1)) (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => NTSph.comp T.k v ((holChart s hs).symm z)) z =
      DtauS s hs z := by
  have hid : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NTSph.comp T.k v) ((holChart s hs).symm z) =
      ContinuousLinearMap.id ℝ E2 := by
    have e := NTSph.mfderiv_comp_eq (I' := 𝓘(ℝ, E2)) T.k v (id : NTSph T.k → NTSph T.k)
      ((holChart s hs).symm z)
    rw [mfderiv_id] at e
    exact e.symm
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NTSph.comp T.k v) ((holChart s hs).symm z) :=
    ((NTSph.contMDiff_comp T.k v).mdifferentiable (by simp)) _
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (NTSph.comp T.k v ∘ (holChart s hs).symm) z = _
  rw [mfderiv_comp z hc (mdifferentiable_holChart_symm s hs z), hid]
  rfl

/-- **Forms smooth along smooth maps project into `NTTreeSmoothForm`**: `projF J(q) G` is
anti-linear (`projF_mem`), and its coefficients in the holomorphic charts `σ_{±1}` of every
component are those of `G` read along `comp v ∘ σ_{±1}⁻¹` (`contDiff_projF_along`). -/
theorem SphTree.ntTreeSmoothForm_of_along {G : Form E T.X} (hG : NTAlongSmooth T.X G) :
    NTTreeSmoothForm (J.J q) T (projF (J.J q) G) := by
  intro v
  refine ⟨fun y w => ?_, ?_⟩
  · have h := (NodalSurface.mem_antiLinearForms J T.X).1
      (projF_mem J q G (NTSph.comp T.k v y)) w
    have hj : T.X.j.J (NTSph.comp T.k v y) = jStdMap y := NTSph.ntJ_comp T.k v y
    rw [hj] at h
    exact h
  · have hl : ∀ (s : ℝ) (hs : s ^ 2 = 1),
        ContDiff ℝ ∞ (chartCoef s hs fun y => projF (J.J q) G (NTSph.comp T.k v y)) := by
      intro s hs
      let τ : ℂ → T.X.S := fun z => NTSph.comp T.k v ((holChart s hs).symm z)
      have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ τ :=
        (NTSph.contMDiff_comp T.k v).comp (contMDiff_holChart_symm s hs)
      have hd : ∀ z, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z = DtauS s hs z :=
        T.ntMfderiv_comp_holChart v s hs
      have hhol : ∀ z, T.X.j.J (τ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z (1 : ℂ)) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z Complex.I := fun z => by
        have hj : T.X.j.J (τ z) = jStdMap ((holChart s hs).symm z) :=
          NTSph.ntJ_comp T.k v _
        rw [hd, hj]
        have h := (DtauS_I s hs z 1).symm
        rw [mul_one] at h
        exact h
      have e : chartCoef s hs (fun y => projF (J.J q) G (NTSph.comp T.k v y)) =
          fun z => projF (J.J q) G (τ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z (1 : ℂ)) := by
        funext z
        rw [hd]
        rfl
      rw [e]
      exact contDiff_projF_along (J.J q) hhol (hG τ hτ)
    exact ⟨hl 1 _, hl (-1) _⟩

/-- **The smooth forms are dense on every level of the fibre on a tree of spheres**: for every
tree `T`, every atlas of the constant map with the standard neck charts and `NTGlueCharts`, and
all weights, the forms anti-linear with smooth coefficients on every component are dense in the
fibre on every level. -/
theorem SphTree.ntFormsDenseLv (hA : T.IsStdNeck A) (hGc : NTGlueCharts A) :
    NTFormsDenseLv A δ h0 hmono J (NTTreeSmoothForm (J.J q) T) :=
  ntFormsDenseLv_of_ntGlue T.chartsOnto J δ h0 hmono hGc (T.ntPolar_offNode hA hGc)
    fun _ hG => T.ntTreeSmoothForm_of_along J hG

/-- **The hypotheses of the level analysis on a tree from the smooth sections in the blocks**:
`SphTree.ntOntoHyp'` with the density of the smooth forms supplied by `SphTree.ntFormsDenseLv`. -/
theorem SphTree.ntOntoHypFD (hA : T.IsStdNeck A) (hGc : NTGlueCharts A) (G : GlueDataN A)
    (hb : NTSmoothBlocksLv A δ h0 hmono) (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) :
    NTOntoHyp J T.chartsOnto G δ h0 hmono :=
  T.ntOntoHyp' J G δ h0 hmono hA hb (T.ntFormsDenseLv J δ h0 hmono hA hGc) hδ0 hδ

end Tree

/-! ## 5. Witnesses -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}

/-- **On `sphTree2`**: the smooth forms are dense on every level of the fibre, for every atlas
with the standard neck charts and `NTGlueCharts`. -/
theorem ntFormsDenseLv_sphTree2 (A : SectionAtlas (E := E) sphTree2.X (fun _ => q))
    (hA : sphTree2.IsStdNeck A) (hGc : NTGlueCharts A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    NTFormsDenseLv A δ h0 hmono J (NTTreeSmoothForm (J.J q) sphTree2) :=
  sphTree2.ntFormsDenseLv J δ h0 hmono hA hGc

/-- **On the chain of three spheres** (on which `GlueCharts` holds for no atlas with the standard
neck charts, `ntGlue_chain3_not_glueCharts`): there is an atlas with the standard neck charts and
`NTGlueCharts` on which, for all weights, the smooth forms are dense on every level of the
fibre. -/
theorem ntFormsDenseLv_chain3 :
    ∃ A : SectionAtlas (E := E) chain3.X (fun _ => q), chain3.IsStdNeck A ∧ NTGlueCharts A ∧
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        NTFormsDenseLv A δ h0 hmono J (NTTreeSmoothForm (J.J q) chain3) := by
  obtain ⟨A, hA, -, hGc, -⟩ := ntGlue_chain3 (E := E) q
  exact ⟨A, hA, hGc, fun δ h0 hmono => chain3.ntFormsDenseLv J δ h0 hmono hA hGc⟩

end Witness

end GWMemoir

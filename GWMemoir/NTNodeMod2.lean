import GWMemoir.NTNodeMod

/-!
# The node model on a tree of spheres: the open statement and its witness on `twoSpheres`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.11, 4.23
(bullets (1)–(3), with (3) at `a₀ = 0` from Proposition 5.5) and the filled section (4.4)–(4.6),
(4.18), at the constant map, genus `0`.  The dependency analysis is in `GWMemoir.NTNodeMod`.

* **`NTNodeModel J hX hsm G δ h0 hmono jx jy`**: the node model at the node pair `(jx, jy)` on
  the sections of a nodal surface `X` itself (atlas `A` of the constant map `q`, gluing data
  `G`): density of the smooth sections and forms, a radius `r > 0` and a family
  `M : PFam ℂ (sectionSc A …) (fibreSc J A …) r` (`GWMemoir.NTPatchAbs`: each `T_a` sc-Fredholm,
  `(a, η) ↦ T_a η` sc-smooth on `{|a| < r}`, `ParFamCompact`) with `T_0 = D` on all blocks
  (`ntCrLv`), `T_a = hatScale a ∘ (D + K_a)` at the necks `jx`, `jy` for `0 < |a| < r`
  (`ntFilled`), every `T_a` of index `dim E`, and the kernel of `T_0` the constants.
* **`ntNodeModelTwo`**: the structure on `twoSpheres` at `(glNodeX A, glNodeY A)`, from
  `glueFam` (`glueFam_isScFredholm`, `isScSmooth_fGlue_std`, `glueCompact_of_kEstimate`,
  `filledOp_val`, `crLvN_ker`, `crLvN_cstLvN`); `ntNodeModel_exists_twoSpheres`: atlas and
  gluing data carrying it exist, for `nodeWeights`.
* **`NTNodeModelTrees`** (a `Prop`, open): for every tree `T`, every atlas `A` of `u ≡ e₂` with
  `T.IsStdNeck A`, `NTGlueCharts A`, `s₀ ≥ 1`, gluing data `G` with `P1NCZDdNear G`, weights
  `0 < δ₀ < δ₁ < ⋯ < 2π` and every node `j`, `NTNodeModel` holds at
  `(ntNodeX A j, ntNodeY A j)`, with index `2` (`NTNodeModel.index_two`).
  `NTNodeModelTrees.chart`: it gives the node model of every `C : NTChart T c`, on the blocks of
  `C.A`, where `ntR₂B C j` and `ntS₂B C j` (`GWMemoir.NTNodeTr`) act.
* **`ntNodeModelTrees_sphTree2`**: the conclusion of `NTNodeModelTrees` for `T = sphTree2`
  (under fewer hypotheses: neither `s₀ ≥ 1` nor `P1NCZDdNear` is used), through
  `ntNodeModel_of_eq_twoSpheres` (`sphTree2_X`, `sphTree2_nodeChart`).

**What `NTNodeModelTrees` contains beyond `twoSpheres`.**  The local operators at the node are
those of `GWMemoir.NTNodeMod` §3 for any `X`.  Open on a tree are the global facts on `D` of
`T.X` (kernel the constants, ontoness on every level, the estimate, density), and the
statements on the family that are typed on the sc-structures they define: the sc-smoothness of
`K_a` and `1 - π̂_a` in `(a, η)`, the far support of `K_a`, `1 - π̂_a` from a `FarBound` under
`NTGlueCharts` (the closed discs avoid the nodal points), the index of `T_a`, and the
compactness at `a = 0` from `glueD_estimate` and `GlueKEstimate`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The node model at a node pair -/

section Model

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} {X : NodalSurface m} (hX : ChartsOnto X)
  {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The node model at the node pair `(jx, jy)` of `X`**, on the sections of `X` itself along
the constant map `q`: the smooth points are dense (so the sections and the fibre are sc-Banach
spaces), and a family `a ↦ T_a`, `|a| < r`, with the `PFam` data (sc-Fredholm, sc-smooth in
`(a, η)`, `ParFamCompact`) such that
* `T_0` is `D` on all blocks of `A` (`ntCrLv`),
* for `0 < |a| < r`, `T_a` is the filled operator `hatScale a ∘ (D + K_a)` with the gluing at the
  two necks `jx`, `jy` only (`ntFilled`),
* every `T_a` has index `dim E`, and the kernel of `T_0` on level `0` is the constants. -/
structure NTNodeModel (jx jy : Fin A.nn) where
  /-- density of the smooth sections -/
  hdS : SectionsDense A δ h0 hmono
  /-- density of the smooth forms -/
  hdF : FormsDense J A δ h0 hmono
  /-- the radius in `a` -/
  r : ℝ
  hr : 0 < r
  /-- the family with its `PFam` data -/
  M : PFam ℂ (sectionSc A δ h0 hmono hdS) (fibreSc J A δ h0 hmono hdF) r
  zero : ∀ n x, M.T 0 n x = ntCrLv J hX hsm G δ h0 hmono n x
  glue : ∀ a : ℂ, a ≠ 0 → ‖a‖ < r → ∀ x, (M.T a 0 x).1 = ntFilled J hX G δ h0 hmono jx jy a x.1
  index : ∀ a : ℂ, ‖a‖ < r → scIndex (M.T a) = Module.finrank ℝ E
  ker : ∀ x, M.T 0 0 x = 0 ↔ ∃ e : E, x.1 = constBlocks A δ h0 hmono e

end Model

/-! ## 2. The node model on `twoSpheres` -/

section Two

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

/-- **The node model on `twoSpheres`** at its node (`glNodeX`, `glNodeY`): the family
`glueFam` with `p1ncp_model_family`-type data. -/
def ntNodeModelTwo :
    NTNodeModel J twoSpheres_chartsOnto hsm G δ h0 hmono (glNodeX A) (glNodeY A) where
  hdS := sectionsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG
  hdF := formsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG
  r := glA0 hG
  hr := glA0_pos hG
  M :=
    { T := glueFam J hsm G δ h0 hmono hA hδ hδ0 hG
      hT := fun a _ => (glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG a).1
      hTs := isScSmooth_fGlue_std J hsm G δ h0 hmono hA hδ hδ0 hG
      hTc := glueCompact_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG
        (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
        (glueThetaScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
        (glueKEstimate_uncond J hsm G δ h0 hmono hA hδ hδ0 hG) }
  zero n x := by
    change glueFam J hsm G δ h0 hmono hA hδ hδ0 hG 0 n x = _
    rw [glueFam_of_not J hsm G δ h0 hmono hA hδ hδ0 hG fun h => h.1 rfl]
    rfl
  glue a ha ha0 x := by
    change (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x).1 = _
    rw [glueFam_of J hsm G δ h0 hmono hA hδ hδ0 hG ⟨ha, ha0⟩, filledOp_val, one_smul]
    rfl
  index a _ := (glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG a).2
  ker x := by
    change glueFam J hsm G δ h0 hmono hA hδ hδ0 hG 0 0 x = 0 ↔ _
    rw [glueFam_of_not J hsm G δ h0 hmono hA hδ hδ0 hG fun h => h.1 rfl]
    constructor
    · intro hx
      obtain ⟨e, he⟩ := crLvN_ker J hsm G δ h0 hmono hA hδ 0 x hx
      exact ⟨e, by rw [he]; exact toBase_cstLvN δ h0 hmono hA hδ 0 e⟩
    · rintro ⟨e, he⟩
      have hx : x = cstLvN δ h0 hmono hA hδ 0 e :=
        Subtype.ext (he.trans (toBase_cstLvN δ h0 hmono hA hδ 0 e).symm)
      rw [hx]
      exact crLvN_cstLvN J hsm G δ h0 hmono hA hδ 0 e

end Two

/-- **Witness**: for the constant map `e₂` on `twoSpheres` there are an atlas and gluing data
carrying the node model at its node, for the weights `nodeWeights`. -/
theorem ntNodeModel_exists_twoSpheres :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hsm : NeckSmooth A)
      (G : GlueDataN A),
      Nonempty (NTNodeModel jStd twoSpheres_chartsOnto hsm G nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 (glNodeX A) (glNodeY A)) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E2) (pt 2 : S2)
  exact ⟨A, hsm, G, ⟨ntNodeModelTwo jStd hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG⟩⟩

/-! ## 3. Trees of spheres -/

/-- `dim_ℝ E₂ = 2`. -/
theorem ntFinrank_E2 : Module.finrank ℝ E2 = 2 := by simp

/-- **The node model at every node of every tree of spheres** (open): for every tree `T`, every
atlas `A` of the constant map `e₂` with the standard neck charts and `NTGlueCharts`, `s₀ ≥ 1`,
gluing data `G` with `P1NCZDdNear G`, weights `0 < δ₀ < δ₁ < ⋯ < 2π`, and every node `j`, the
node model `NTNodeModel` exists at the necks `ntNodeX A j`, `ntNodeY A j`: a family of index
`2` on the sections of `T.X`, `D` at `a = 0` with kernel the constants, the gluing at the node
`j` for `a ≠ 0`, sc-smooth in `(a, η)`, with `ParFamCompact`.  On `twoSpheres` this is
`ntNodeModelTwo`. -/
def NTNodeModelTrees : Prop :=
  ∀ {m : ℕ} (T : SphTree m) (A : SectionAtlas (E := E2) T.X (fun _ => (pt 2 : S2)))
    (hA : T.IsStdNeck A), NTGlueCharts A → (∀ j, 1 ≤ A.s0 j) →
    ∀ G : GlueDataN A, P1NCZDdNear G →
    ∀ (δ : ℕ → ℝ) (hδ0 : 0 < δ 0) (hmono : StrictMono δ), (∀ n, δ n < 2 * Real.pi) →
    ∀ j : Fin T.k, Nonempty (NTNodeModel jStd T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ
      hδ0.le hmono (ntNodeX A j) (ntNodeY A j))

/-- **`NTNodeModelTrees` gives the node models of every chart datum** `C : NTChart T c`, on the
blocks of `C.A` where the frame multipliers `ntR₂B C j`, `ntS₂B C j` act. -/
theorem NTNodeModelTrees.chart (h : NTNodeModelTrees) {m : ℕ} {T : SphTree m} {c : NTCentre T}
    (C : NTChart T c) (j : Fin T.k) :
    Nonempty (NTNodeModel jStd T.chartsOnto (T.neckSmooth_of_isStdNeck C.hA) C.G C.δ C.h0
      C.hmono (ntNodeX C.A j) (ntNodeY C.A j)) :=
  h T C.A C.hA C.hG C.hs0 C.G C.hK C.δ C.hδ0 C.hmono C.hδ j

/-- The index of every member of a node model on a tree is `2`. -/
theorem NTNodeModel.index_two {m : ℕ} {X : NodalSurface m} {hX : ChartsOnto X}
    {A : SectionAtlas (E := E2) X (fun _ => (pt 2 : S2))} {hsm : NeckSmooth A} {G : GlueDataN A}
    {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {jx jy : Fin A.nn}
    (N : NTNodeModel jStd hX hsm G δ h0 hmono jx jy) {a : ℂ} (ha : ‖a‖ < N.r) :
    scIndex (N.M.T a) = 2 := by
  rw [N.index a ha, ntFinrank_E2]; rfl

/-! ## 4. The tree `sphTree2` -/

/-- **The node model on a surface equal to `twoSpheres`**, at the necks of `inl e₂`, `inr e₂`,
for an atlas whose neck charts are `nodeChart`, with injective node map and closed discs off
the nodal points. -/
theorem ntNodeModel_of_eq_twoSpheres {X : NodalSurface 4} (h : X = twoSpheres) (hX : ChartsOnto X)
    (A : SectionAtlas (E := E2) X (fun _ => (pt 2 : S2))) (hsm : NeckSmooth A) (G : GlueDataN A)
    (hstd : ∀ j, HEq (A.hol j) (nodeChart (cast (congrArg NodalSurface.S h) (A.node j))))
    (hinj : Injective A.node)
    (hav : ∀ i, ∀ p ∈ closedDisc, ∀ j, X.discPt (A.center i) (A.ε i) p ≠ A.node j)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : ∀ n, δ n < 2 * Real.pi)
    (hδ0 : 0 < δ 0) {jx jy : Fin A.nn}
    (hjx : cast (congrArg NodalSurface.S h) (A.node jx) = Sum.inl (pt 2))
    (hjy : cast (congrArg NodalSurface.S h) (A.node jy) = Sum.inr (pt 2)) :
    Nonempty (NTNodeModel jStd hX hsm G δ h0 hmono jx jy) := by
  subst h
  have hA : IsStdNeck A := fun j => eq_of_heq (hstd j)
  have hG := glueCharts_of_isStdNeck hA hinj hav
  have hx : jx = glNodeX A := hinj (hjx.trans A.exists_node_inl.choose_spec.symm)
  have hy : jy = glNodeY A := hinj (hjy.trans (SectionAtlas.exists_node_inr A).choose_spec.symm)
  subst hx hy
  exact ⟨ntNodeModelTwo jStd hsm G δ h0 hmono hA hδ hδ0 hG⟩

/-- **`NTNodeModelTrees` holds for the tree `sphTree2` (`twoSpheres`)**: every node of every
atlas with the standard necks, `NTGlueCharts`, `s₀ ≥ 1` and gluing data carries the node
model. -/
theorem ntNodeModelTrees_sphTree2 (A : SectionAtlas (E := E2) sphTree2.X (fun _ => (pt 2 : S2)))
    (hA : sphTree2.IsStdNeck A) (hGc : NTGlueCharts A) (G : GlueDataN A)
    (δ : ℕ → ℝ) (hδ0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ n, δ n < 2 * Real.pi)
    (j : Fin sphTree2.k) :
    Nonempty (NTNodeModel jStd sphTree2.chartsOnto (sphTree2.neckSmooth_of_isStdNeck hA) G δ
      hδ0.le hmono (ntNodeX A j) (ntNodeY A j)) := by
  have hj : j = (0 : Fin 1) :=
    Fin.ext (by have := j.2; change j.1 < 1 at this; change j.1 = 0; omega)
  subst hj
  refine ntNodeModel_of_eq_twoSpheres sphTree2_X sphTree2.chartsOnto A _ G (fun i => ?_)
    (ntNode_injective A hGc) hGc.avoid δ hδ0.le hmono hδ hδ0 (ntNodeX_spec A _) (ntNodeY_spec A _)
  have hx : A.node i ∈ twoSpheres.nodalPts := by
    obtain ⟨p, hp, hxp⟩ := A.node_nodal i
    refine ⟨p, ?_, hxp⟩
    change p ∈ sphTree2.nodeSet at hp
    rw [sphTree2_nodeSet] at hp
    exact hp
  exact heq_of_eq ((hA i).trans (sphTree2_nodeChart _ hx))

end GWMemoir

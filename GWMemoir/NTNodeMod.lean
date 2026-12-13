import GWMemoir.P1NCPFill
import GWMemoir.NTPatchAbs
import GWMemoir.NTSec

/-!
# The node model on a tree of spheres: dependencies, node indexing, operators at a node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6) (pp. 103–104),
(4.18) (p. 116), Propositions 4.11, 4.23 and 5.5, at the constant map, genus `0`.  This file
prepares the node model of a node `j` of a tree of spheres `T : SphTree m` on spaces of sections
of `T.X` itself.

## Which parts of the constant-nodal family use the whole surface

The node family of step 7 is `glueFam a` (`GWMemoir.GlueProp423`) on `secScN`, `fibScN` of
`twoSpheres`; its `PFam` data are `p1ncp_model_family` (`GWMemoir.P1NCPFill`): sc-Fredholm
(`glueFam_isScFredholm`), sc-smooth (`isScSmooth_fGlue_std`), `LinFamCompact`
(`glueCompact_of_kEstimate`).  Its ingredients split as follows.

**Local: the two necks of the node.**  For `0 < |a| < a₀`,
`glueFam a = hatScale a ∘ (D + K_a)` (`filledOp_val`), and `glueFam a - D` lives on the two neck
blocks `glNodeX`, `glNodeY`.
* `glKL` (`K_a`), `glTheta` (`1 - π̂_a`), `glHat`, `glAnti`, `glComP`, `glComM`, `nodePairE`,
  `nodePairF`, `saIns` are built from the neck blocks `jx`, `jy`, the cut-off `β`, the gluing
  length and the twist; they are `0` on every disc block and every other neck block (`glKL_fst`,
  `glKL_other`, `glTheta_fst`, `glTheta_other`).  `twoSpheres` enters their statements only
  through the type of the blocks.
* The discs enter only through `FarBound` and `glA0` (`GWMemoir.GlueFilledFibre`,
  `GWMemoir.GlueFilled`): for `|a| < a₀` the support `|s - R/2| ≤ 2` of `K_a` and `1 - π̂_a` lies
  beyond every closed disc of the atlas (`glA0_spec`, `isFar_glKL`, `isFar_glTheta`).  No disc
  block, no chart change `D`, `Dn`, `Dd` of the gluing data and no partition `ρ` enters `K_a`
  or `π̂_a`.
* The sc-smoothness in `(a, η)` (`GlueKScSmooth*`, `GlueThetaSmooth`, `GlueThetaReduction`,
  Theorem 2.50(2)) is proved on the node pair; `secScN`, `fibScN` enter as the sc-structures in
  which it is stated.
* The estimate at the centre of the neck (`GlueKGlued*`, `GlueKEstimateAntiW`,
  `GlueKEstimateCut`, `glueKEstimate_uncond`) is on the node pair; `GlueKEstimateAnti` uses
  `crScN_far` (`D = ½(∂_s + J₀∂_t)` on the far part of the necks), again local.

**Global: the operator `D` of the constant map on the whole closed surface.**  `crLvN` is
`linOpNL` on all blocks: disc rows through the partition `ρ` and the chart changes `D i j`,
neck rows through `Dd`, `cD` near `s₀` (in `s ≤ s₀ + 1` under `P1NCZDdNear`).  The following
use all of `twoSpheres`:
* the kernel is the constants: `eq_const_of_holo_twoSpheres` (`LinearCRNodesKernel`), whence
  `crLvN_ker`;
* ontoness: `exists_twoSpheres_smooth_solution`, `levelRegularity_twoSpheres`
  (`LinearCRNodesDense`, `LevelsNodesDense`, `LevelsNodesOnto`), whence `crLvN_zero_surjective`,
  `crLvN_surjective`;
* the estimate: `linCRN_estimate_twoSpheres` (`LinearCRNodesEstimate`, `LevelsNodesEstimate`;
  finitely many discs and necks cover the compact surface);
* density of the smooth points, `sectionsDense_twoSpheres`, `formsDense_twoSpheres` (from
  ontoness and the kernel): these define `secScN`, `fibScN`, on which every operator of the
  family is typed;
* the index `dim E` (`scIndex_crScN`), hence that of `filledOp a` (`isScFredholm_filled_of`:
  sc⁺-perturbation, then an sc-isomorphism);
* compactness at `a₀ = 0` (`GlueCompactZero`, `GlueCompactZeroConv`, `GlueKEstimateAbs`):
  `glueD_estimate`, `‖h‖ ≤ C(‖D h‖ + |c(h)|)` from ontoness and the kernel, combined with the
  local `GlueKEstimate`.

**Specific to `twoSpheres` otherwise:** the choice of the two necks (`glNodeX`, `glNodeY` by
`exists_node_inl`, `exists_node_inr`), and `GlueCharts` (disjoint neck sources), from which
`exists_farBound` gives `FarBound`; on a tree with two nodal points on one component
`GlueCharts` does not hold (`ntGlue_chain3_not_glueCharts`), `NTGlueCharts` does.

**Consequence.**  On a tree `T.X` with an atlas `A` of the constant map `e₂` and gluing data
`G : GlueDataN A` (`SphTree.exists_glueDataN`), the node model of the node `j` can be taken on
the sections of `T.X` itself: `D` on all blocks of `A`, plus the gluing at the two necks of `j`
only.  It then acts on the blocks on which the frame multipliers `ntR₂B C j = Θ⁻ⱼ`,
`ntS₂B C j = Θ⁺ⱼ` act (`GWMemoir.NTNodeTr`), and no change of atlas between `T.X` and
`twoSpheres` and no restriction of `GlueDataN` is needed.  The local operators carry over
verbatim with the necks of `j` (§3 below).  The global analysis of `D` on `T.X` (kernel,
ontoness, estimate, density, and through them the sc-structures, the index and the compactness
at `a = 0`) does not; `GWMemoir.NTNodeMod2` states what is needed as one structure
(`NTNodeModel`) and one open statement (`NTNodeModelTrees`), and builds the structure on
`twoSpheres`.

## Contents

* `ntNeckAt A x h`: the neck of `A` at a point `x` carrying one; `ntNeck_exists` (every nodal
  point carries one); `ntNode_injective`: under `NTGlueCharts` the node map is injective.
  `glNodeX_eq_ntNeckAt`, `glNodeY_eq_ntNeckAt`: on `twoSpheres` these are `glNodeX`, `glNodeY`.
* On a tree: `ntNodeX A j`, `ntNodeY A j`, the necks at the ends `(par j, sgn j)` and
  `(j + 1, e₂)` of the node `j` (`ntNodeX_spec`, `ntNodeY_spec`); they are distinct
  (`ntNodeX_ne_ntNodeY`, `ntNodeX_ne_ntNodeY'`) and determine `j` (`ntNodeX_inj`,
  `ntNodeY_inj`).
* The operators at a node pair `(jx, jy)` on the blocks of any nodal surface: `ntWP`, `ntWN`,
  `ntWC` (`r⁺`, `τr⁻`, `c'`), `ntKP`, `ntKN`, `ntKBlk`, `ntKL` (`K_a`), `ntComP`, `ntComM`,
  `ntFibNeck`, `ntGP`, `ntGN` (`ξ⁺`, `τξ⁻`), `ntTP`, `ntTN`, `ntThBlk`, `ntThL` (`1 - π̂_a`),
  `ntHat`, `ntAnti` (`⊕̂_a`, `⊖̂_a`); `ntKL_other`, `ntThL_other`: `0` off the two necks.  On
  `twoSpheres` they are `glKL`, `glTheta`, `glHat`, `glAnti`, `glComP`, `glComM`
  (`ntKL_eq_glKL`, …, by `rfl`).
* `ntCrLv`: `D` on level `n` of the sections of any nodal surface with `ChartsOnto`, with
  `ntCrLv_incl`; `ntCrLv_eq_crLvN` on `twoSpheres`.  `ntFilled jx jy a`: the formula of
  `filledOp a` on level-`0` blocks, `w + (1 - π̂_a) w` with `w = D v + K_a v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 multβ IsCutoff shH reflH mulHL trH kq glLength glTwist stdCutoff
  isCutoff_stdCutoff)

/-! ## 1. The neck at a nodal point -/

section Index

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} (A : SectionAtlas (E := E) X (fun _ => q))

/-- **The neck of `A` at the point `x`**, given that there is one. -/
def ntNeckAt (x : X.S) (h : ∃ j, A.node j = x) : Fin A.nn := h.choose

theorem ntNeckAt_spec (x : X.S) (h : ∃ j, A.node j = x) : A.node (ntNeckAt A x h) = x :=
  h.choose_spec

/-- Every nodal point carries a neck. -/
theorem ntNeck_exists {x : X.S} (hx : x ∈ X.nodalPts) : ∃ j, A.node j = x := by
  obtain ⟨p, hp, hxp⟩ := hx
  exact A.nodal_node p hp x hxp

/-- The necks at distinct points are distinct. -/
theorem ntNeckAt_injective_of {x y : X.S} (h : ∃ j, A.node j = x) (h' : ∃ j, A.node j = y)
    (hxy : ntNeckAt A x h = ntNeckAt A y h') : x = y := by
  rw [← ntNeckAt_spec A x h, ← ntNeckAt_spec A y h', hxy]

/-- **Under `NTGlueCharts` the node map is injective**: the node lies in the cap of its neck,
and the caps of distinct necks are disjoint. -/
theorem ntNode_injective (H : NTGlueCharts A) : Injective A.node := fun j j' h => by
  by_contra hne
  have h1 := NTGlue.node_mem_ntCap (A := A) j
  have h2 := NTGlue.node_mem_ntCap (A := A) j'
  rw [← h] at h2
  exact Set.disjoint_left.1 (H.capDisjoint j j' hne) h1 h2

end Index

section Two

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))

/-- `glNodeX` is the neck at `inl e₂`. -/
theorem glNodeX_eq_ntNeckAt : glNodeX A = ntNeckAt A (Sum.inl (pt 2)) A.exists_node_inl := rfl

/-- `glNodeY` is the neck at `inr e₂`. -/
theorem glNodeY_eq_ntNeckAt :
    glNodeY A = ntNeckAt A (Sum.inr (pt 2)) (SectionAtlas.exists_node_inr A) := rfl

end Two

/-! ## 2. The necks at a node of a tree -/

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {T : SphTree m} {q : Q} (A : SectionAtlas (E := E) T.X (fun _ => q))

/-- The ends of a node are nodal points. -/
theorem ntEnd_mem_nodalPts (j : Fin T.k) (a : Bool) :
    T.endPt (bif a then (T.ends j).2 else (T.ends j).1) ∈ T.X.nodalPts :=
  T.mem_nodalPts_iff.2 ⟨j, a, rfl⟩

/-- **The neck at the first end `(par j, sgn j)` of the node `j`.** -/
def ntNodeX (j : Fin T.k) : Fin A.nn :=
  ntNeckAt A (T.endPt (T.ends j).1) (ntNeck_exists A (ntEnd_mem_nodalPts j false))

/-- **The neck at the second end `(j + 1, e₂)` of the node `j`.** -/
def ntNodeY (j : Fin T.k) : Fin A.nn :=
  ntNeckAt A (T.endPt (T.ends j).2) (ntNeck_exists A (ntEnd_mem_nodalPts j true))

theorem ntNodeX_spec (j : Fin T.k) : A.node (ntNodeX A j) = T.endPt (T.ends j).1 :=
  ntNeckAt_spec A _ _

theorem ntNodeY_spec (j : Fin T.k) : A.node (ntNodeY A j) = T.endPt (T.ends j).2 :=
  ntNeckAt_spec A _ _

/-- The two necks of a node are distinct. -/
theorem ntNodeX_ne_ntNodeY (j : Fin T.k) : ntNodeX A j ≠ ntNodeY A j := fun h => by
  have h1 := ntNodeX_spec A j
  rw [h, ntNodeY_spec] at h1
  exact absurd (T.ends_inj (a := true) (a' := false) h1).2 (by decide)

/-- Distinct nodes have distinct first necks. -/
theorem ntNodeX_inj {j j' : Fin T.k} (h : ntNodeX A j = ntNodeX A j') : j = j' := by
  have h1 := ntNodeX_spec A j
  rw [h, ntNodeX_spec] at h1
  exact (T.ends_inj (a := false) (a' := false) h1).1.symm

/-- Distinct nodes have distinct second necks. -/
theorem ntNodeY_inj {j j' : Fin T.k} (h : ntNodeY A j = ntNodeY A j') : j = j' := by
  have h1 := ntNodeY_spec A j
  rw [h, ntNodeY_spec] at h1
  exact (T.ends_inj (a := true) (a' := true) h1).1.symm

/-- The first neck of a node is not the second neck of any node. -/
theorem ntNodeX_ne_ntNodeY' (j j' : Fin T.k) : ntNodeX A j ≠ ntNodeY A j' := fun h => by
  have h1 := ntNodeX_spec A j
  rw [h, ntNodeY_spec] at h1
  exact absurd (T.ends_inj (a := true) (a' := false) h1).2 (by decide)

end Tree

/-! ## 3. The operators at a node pair, on any nodal surface -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)

/-- `r⁺ = w_{jx,k}`. -/
def ntWP (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  neckWL δ h0 hmono n (jx, k)

/-- `τr⁻ = w_{jy,k}(R - s, ϑ - t)`. -/
def ntWN (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (reflH R ϑ).comp (neckWL δ h0 hmono n (jy, k))

/-- `c' = ½([r⁺]_{R/2} + [τr⁻]_{R/2})`. -/
def ntWC (k : Fin (Module.finrank ℝ E)) : (blocks A δ h0 hmono) n →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((trH (Neck.hm3 n) (R / 2)).comp (ntWP δ h0 hmono jx n k) +
    (trH (Neck.hm3 n) (R / 2)).comp (ntWN δ h0 hmono R ϑ jy n k))

/-- Multiplication by `F(β_a) β_a'`, `H^{3+n,δ_n} → H^{3+n,δ_{n+1}}`. -/
abbrev ntMulW (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  mulHW (kq β R F) (Neck.mult_kq hβ hF (3 + n)) (Neck.hasCompactSupport_kq hβ)

/-- `F(β_a) β_a'` as an element of `H^{3+n,δ_{n+1}}`. -/
abbrev ntTestW (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) : H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  toH (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) (Neck.isTest_kq (R := R) hβ hF)

/-- The `+` component `½ ξ⁺` of `K_a h`. -/
def ntKP (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  (ntMulW δ h0 hmono hβ R n Neck.kG1 Neck.contDiff_kG1).comp (ntWP δ h0 hmono jx n k) +
    (ntMulW δ h0 hmono hβ R n Neck.kG2 Neck.contDiff_kG2).comp (ntWN δ h0 hmono R ϑ jy n k) +
    (ntWC δ h0 hmono R ϑ jx jy n k).smulRight (ntTestW δ h0 hmono hβ R n F4 Neck.contDiff_F4)

/-- The `τ(·)⁻` component `½ τξ⁻` of `K_a h`. -/
def ntKN (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  (ntMulW δ h0 hmono hβ R n Neck.kG4 Neck.contDiff_kG4).comp (ntWP δ h0 hmono jx n k) +
    (ntMulW δ h0 hmono hβ R n Neck.kG1 Neck.contDiff_kG1).comp (ntWN δ h0 hmono R ϑ jy n k) +
    (ntWC δ h0 hmono R ϑ jx jy n k).smulRight (ntTestW δ h0 hmono hβ R n Neck.kG6 Neck.contDiff_kG6)

/-- `H^{3+n,δ_{n+1}} = H^{2+(n+1),δ_{n+1}}`. -/
abbrev ntCast :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) →L[ℝ]
      H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  inclH _ _ (by omega) le_rfl

/-- The neck block `(j, k)` of `K_a`. -/
def ntKBlk (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  if jk.1 = jx then
    (shH (A.s0 jx) 0).comp ((ntCast δ h0 hmono n).comp (ntKP δ h0 hmono hβ R ϑ jx jy n jk.2))
  else if jk.1 = jy then
    -((reflH (R + A.s0 jy) ϑ).comp
      ((ntCast δ h0 hmono n).comp (ntKN δ h0 hmono hβ R ϑ jx jy n jk.2)))
  else 0

/-- **The commutator term `K_a` at the node pair `(jx, jy)`**, from the level-`n` section blocks
to the level-`(n+1)` fibre blocks: `0` on the disc blocks and on the other necks. -/
def ntKL : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1) :=
  (0 : (blocks A δ h0 hmono) n →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun jk => ntKBlk δ h0 hmono hβ R ϑ jx jy n jk)

/-- `β_a'(r⁺ - τr⁻)` on level `n`. -/
def ntComP (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL (kq β R fun _ => 1) (Neck.mult_kq (F := fun _ => (1 : ℝ)) hβ contDiff_const (2 + n))).comp
    ((incl32L δ h0 hmono n).comp (ntWP δ h0 hmono jx n k - ntWN δ h0 hmono R ϑ jy n k))

/-- `β_a'(r⁺ + τr⁻ - 2c')` on level `n`. -/
def ntComM (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL (kq β R fun _ => 1) (Neck.mult_kq (F := fun _ => (1 : ℝ)) hβ contDiff_const (2 + n))).comp
    ((incl32L δ h0 hmono n).comp (ntWP δ h0 hmono jx n k + ntWN δ h0 hmono R ϑ jy n k)) -
  (2 : ℝ) • (ntWC δ h0 hmono R ϑ jx jy n k).smulRight
    (toH (2 + n) (Neck.δ_nonneg δ h0 hmono n)
      (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const))

/-- The neck block `(j, k)` of the level-`n` fibre blocks. -/
def ntFibNeck (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _)

/-- `ξ⁺ = G_{jx,k}(s + s₀, t)`. -/
def ntGP (k : Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (shH (-A.s0 jx) 0).comp (ntFibNeck δ h0 hmono n (jx, k))

/-- `τξ⁻ = -G_{jy,k}(R + s₀ - s, ϑ - t)`. -/
def ntGN (k : Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  -((reflH (R + A.s0 jy) ϑ).comp (ntFibNeck δ h0 hmono n (jy, k)))

/-- The `+` component of `(1 - π̂_a)(ξ⁺, ξ⁻)`. -/
def ntTP (k : Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL _ (multβ hβ R Neck.contDiff_hatG1 (2 + n))).comp (ntGP δ h0 hmono jx n k) +
    (mulHL _ (multβ hβ R Neck.contDiff_hatG2 (2 + n))).comp (ntGN δ h0 hmono R ϑ jy n k)

/-- The `τ(·)⁻` component of `(1 - π̂_a)(ξ⁺, ξ⁻)`. -/
def ntTN (k : Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL _ (multβ hβ R Neck.contDiff_hatG3 (2 + n))).comp (ntGP δ h0 hmono jx n k) +
    (mulHL _ (multβ hβ R Neck.contDiff_hatG4 (2 + n))).comp (ntGN δ h0 hmono R ϑ jy n k)

/-- The neck block `(j, k)` of `1 - π̂_a`. -/
def ntThBlk (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  if jk.1 = jx then (shH (A.s0 jx) 0).comp (ntTP δ h0 hmono hβ R ϑ jx jy n jk.2)
  else if jk.1 = jy then -((reflH (R + A.s0 jy) ϑ).comp (ntTN δ h0 hmono hβ R ϑ jx jy n jk.2))
  else 0

/-- **`1 - π̂_a` at the node pair `(jx, jy)`** on the level-`n` fibre blocks: `0` on the disc
blocks and on the other necks. -/
def ntThL : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (0 : (fibreBlocks A δ h0 hmono) n →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun jk => ntThBlk δ h0 hmono hβ R ϑ jx jy n jk)

/-- `⊕̂_a(ξ⁺, ξ⁻) = β_a ξ⁺ + (1 - β_a) τξ⁻`. -/
def ntHat (k : Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL _ (Neck.m1 hβ R (2 + n))).comp (ntGP δ h0 hmono jx n k) +
    (mulHL _ (Neck.m2 hβ R (2 + n))).comp (ntGN δ h0 hmono R ϑ jy n k)

/-- `⊖̂_a(ξ⁺, ξ⁻) = -(1 - β_a) ξ⁺ + β_a τξ⁻`. -/
def ntAnti (k : Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL _ (Neck.m5 hβ R (2 + n))).comp (ntGP δ h0 hmono jx n k) +
    (mulHL _ (Neck.m1 hβ R (2 + n))).comp (ntGN δ h0 hmono R ϑ jy n k)

variable {δ h0 hmono hβ R ϑ jx jy n}

lemma ntKL_fst (v : (blocks A δ h0 hmono) n) : (ntKL δ h0 hmono hβ R ϑ jx jy n v).1 = 0 := rfl

/-- `K_a` vanishes on the necks other than `jx`, `jy`. -/
lemma ntKL_other {j : Fin A.nn} (hx : j ≠ jx) (hy : j ≠ jy) (v : (blocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) : (ntKL δ h0 hmono hβ R ϑ jx jy n v).2 (j, k) = 0 := by
  change ntKBlk δ h0 hmono hβ R ϑ jx jy n (j, k) v = 0
  rw [ntKBlk, if_neg hx, if_neg hy]
  rfl

lemma ntThL_fst (y : (fibreBlocks A δ h0 hmono) n) : (ntThL δ h0 hmono hβ R ϑ jx jy n y).1 = 0 :=
  rfl

/-- `1 - π̂_a` vanishes on the necks other than `jx`, `jy`. -/
lemma ntThL_other {j : Fin A.nn} (hx : j ≠ jx) (hy : j ≠ jy) (y : (fibreBlocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) : (ntThL δ h0 hmono hβ R ϑ jx jy n y).2 (j, k) = 0 := by
  change ntThBlk δ h0 hmono hβ R ϑ jx jy n (j, k) y = 0
  rw [ntThBlk, if_neg hx, if_neg hy]
  rfl

end Pair

/-! ### On `twoSpheres` these are the operators of `GWMemoir.GlueFilled` -/

section PairTwo

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)

theorem ntKL_eq_glKL : ntKL δ h0 hmono hβ R ϑ jx jy n = glKL δ h0 hmono hβ R ϑ jx jy n := rfl

theorem ntThL_eq_glTheta : ntThL δ h0 hmono hβ R ϑ jx jy n = glTheta δ h0 hmono hβ R ϑ jx jy n :=
  rfl

theorem ntHat_eq_glHat (k : Fin (Module.finrank ℝ E)) :
    ntHat δ h0 hmono hβ R ϑ jx jy n k = glHat δ h0 hmono hβ R ϑ jx jy n k := rfl

theorem ntAnti_eq_glAnti (k : Fin (Module.finrank ℝ E)) :
    ntAnti δ h0 hmono hβ R ϑ jx jy n k = glAnti δ h0 hmono hβ R ϑ jx jy n k := rfl

theorem ntComP_eq_glComP (k : Fin (Module.finrank ℝ E)) :
    ntComP δ h0 hmono hβ R ϑ jx jy n k = glComP δ h0 hmono hβ R ϑ jx jy n k := rfl

theorem ntComM_eq_glComM (k : Fin (Module.finrank ℝ E)) :
    ntComM δ h0 hmono hβ R ϑ jx jy n k = glComM δ h0 hmono hβ R ϑ jx jy n k := rfl

end PairTwo

/-! ## 4. `D` on any nodal surface, and the filled operator at a node pair -/

section D

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} {X : NodalSurface m} (hX : ChartsOnto X)
  {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hsm in
lemma ntLinOpNL_mem (n : ℕ) {w : (blocks A δ h0 hmono) n}
    (hw : w ∈ (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n) :
    linOpNL hX G δ h0 hmono n (J.J q) w ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_linOpNL]
  exact linOpN_mem hX hsm G J hw

/-- **`D` on level `n`** of the sections of `X` along the constant map `q`: sections of class
`(3+n, δ_n)` to forms of class `(2+n, δ_n)`, on all blocks of `A`. -/
def ntCrLv (n : ℕ) : (sectionScale A δ h0 hmono) n →L[ℝ] (fibreScale J A δ h0 hmono) n :=
  ((linOpNL hX G δ h0 hmono n (J.J q)).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL).codRestrict _
    fun w => ntLinOpNL_mem J hX hsm G δ h0 hmono n w.2

lemma ntCrLv_val (n : ℕ) (x : (sectionScale A δ h0 hmono) n) :
    (ntCrLv J hX hsm G δ h0 hmono n x).1 = linOpNL hX G δ h0 hmono n (J.J q) x.1 := rfl

/-- The level maps of `D` commute with the inclusions. -/
lemma ntCrLv_incl (n : ℕ) (x : (sectionScale A δ h0 hmono) (n + 1)) :
    (fibreScale J A δ h0 hmono).incl n (ntCrLv J hX hsm G δ h0 hmono (n + 1) x) =
      ntCrLv J hX hsm G δ h0 hmono n ((sectionScale A δ h0 hmono).incl n x) := by
  apply Subtype.ext
  apply (fibreBlocks A δ h0 hmono).toBase_injective n
  change (fibreBlocks A δ h0 hmono).toBase (n + 1)
      (linOpNL hX G δ h0 hmono (n + 1) (J.J q) x.1) =
    (fibreBlocks A δ h0 hmono).toBase n
      (linOpNL hX G δ h0 hmono n (J.J q) ((blocks A δ h0 hmono).incl n x.1))
  rw [toBase_linOpNL, toBase_linOpNL]
  rfl

/-- **The filled operator at the node pair `(jx, jy)`** on level-`0` blocks, at the gluing
parameter `a`: `w = D v + K_a v`, then `w + (1 - π̂_a) w` (the formula of `filledOp a`,
`filledOp_val`). -/
def ntFilled (jx jy : Fin A.nn) (a : ℂ) (v : (blocks A δ h0 hmono) 0) :
    (fibreBlocks A δ h0 hmono) 0 :=
  (linOpNL hX G δ h0 hmono 0 (J.J q) v +
      (fibreBlocks A δ h0 hmono).incl 0
        (ntKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) jx jy 0 v)) +
    ntThL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) jx jy 0
      (linOpNL hX G δ h0 hmono 0 (J.J q) v +
        (fibreBlocks A δ h0 hmono).incl 0
          (ntKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) jx jy 0 v))

end D

section DTwo

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- On `twoSpheres`, `ntCrLv` is `crLvN`. -/
theorem ntCrLv_eq_crLvN (n : ℕ) :
    ntCrLv J twoSpheres_chartsOnto hsm G δ h0 hmono n = crLvN J hsm G δ h0 hmono n := rfl

end DTwo

end GWMemoir

import GWMemoir.NTTreeOnto3
import GWMemoir.NTCompTr
import GWMemoir.NTGlueTree
import GWMemoir.NTNodeMod2

/-!
# `D` along a constant map from a tree of spheres: solutions, ontoness, the index

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23, 4.25 (pp. 102–121), at the constant map `u ≡ q` from a tree of spheres `T.X`
(`GWMemoir.NTDom`).  On `twoSpheres` the statements are those of `GWMemoir.CokernelNodes`
(`exists_twoSpheres_smooth_solution`), `GWMemoir.LevelsNodesOnto`, `GWMemoir.LevelsNodesFredholm`
and `GWMemoir.GlueFilledFibre`.

## How the `twoSpheres` proof is organised, and what carries over

On `twoSpheres`, `D` is onto on level `0` because its range is closed (the estimate with a
compact lower-order term, Peetre) and dense; the dense range comes from three facts:
1. *solvability*: a smooth anti-linear form `η` is `∂̄ξ` of a smooth section with matching values
   at the node (solve on each sphere, add a constant to the second solution);
2. *smooth sections lie in the blocks* on every level (`smoothBlocks2L`; the representatives
   decay like `e^{-2πs}` in the neck charts, and `δ_m < 2π`);
3. *the smooth anti-linear forms are dense* in every level of the fibre (the operator `Φ` and
   the neck test forms, `phiN_testTuple_rep`).
Ontoness on the higher levels, regularity, and the sc-Fredholm property follow abstractly from
ontoness on level `0`, the dense range, the estimate on every level and the kernel
(`GWMemoir.NTTreeOnto3`, for any nodal surface).

On a tree:
* (1) holds for every tree (`ntTree_smooth_solution`): solve on each sphere, and correct by
  constants along the tree, the root `0` first, the component `j + 1` after its parent `par j`
  (`ntTreeShift`);
* the estimate holds for every tree (`SphTree.ntJDiscConst`, `ntEllipticEstimateNL`);
* (2) and (3) are the inputs `NTSmoothBlocksLv`, `NTFormsDenseLv` (stated for any nodal surface
  and a class of forms `S`); with (1) they give the dense range (`ntDenseLv_of`);
* the kernel on level `0` is the input `NTKerConst`.

## Contents

* `ntTreeShift`, `ntTreeShift_zero`, `ntTreeShift_succ`; `NTTreeSmoothForm`;
  **`ntTree_smooth_solution`**.
* **`SphTree.ntJDiscConst`**: `j ∂_s = ±∂_t` in every disc chart of a tree.
* `NTSolvable`, `NTSmoothBlocksLv`, `NTFormsDenseLv`, **`ntDenseLv_of`**.
* **`SphTree.ntOntoHyp`**, **`SphTree.ntLevels`**: on a tree, from `NTKerConst`,
  `NTSmoothBlocksLv`, `NTFormsDenseLv`, `D` is onto on every level and regular; with the
  densities of the smooth points, sc-Fredholm of index `dim E`.
* Witnesses: `ntOntoHyp_twoSpheres`, `ntOntoHyp_sphTree2` (every atlas of `sphTree2` with the
  standard neck charts and `NTGlueCharts`); `ntSolvable_twoSpheres`,
  `ntSmoothBlocksLv_twoSpheres`, `ntFormsDenseLv_twoSpheres` (the three inputs of `ntDenseLv_of`
  on `twoSpheres`); `ntChain3_smooth_solution`, `ntChain3_estimate` (solvability and the
  estimate on the chain of three spheres).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Constants along a tree -/

section Shift

variable {E : Type*} [AddCommGroup E] {m : ℕ} (T : SphTree m)

/-- **The constants along the tree** with increments `d`: `0` at the root, and
`c (j + 1) = c (par j) + d j`. -/
def ntTreeShift (d : Fin T.k → E) (v : Fin (T.k + 1)) : E :=
  if h : (v : ℕ) = 0 then 0 else
    have hj : (v : ℕ) - 1 < T.k := by have := v.2; omega
    have : (T.par ⟨v - 1, hj⟩ : ℕ) < v := by
      have h1 := T.par_lt ⟨v - 1, hj⟩
      rw [Fin.lt_def, Fin.val_succ] at h1
      change (T.par ⟨v - 1, hj⟩ : ℕ) < (v : ℕ) - 1 + 1 at h1
      omega
    ntTreeShift d (T.par ⟨v - 1, hj⟩) + d ⟨v - 1, hj⟩
termination_by (v : ℕ)

theorem ntTreeShift_zero (d : Fin T.k → E) : ntTreeShift T d 0 = 0 := by
  rw [ntTreeShift]
  simp

theorem ntTreeShift_succ (d : Fin T.k → E) (j : Fin T.k) :
    ntTreeShift T d j.succ = ntTreeShift T d (T.par j) + d j := by
  rw [ntTreeShift, dif_neg (by simp)]
  have e : (⟨(j.succ : ℕ) - 1, by have := j.2; simp⟩ : Fin T.k) = j := Fin.ext (by simp)
  simp only [e]

end Shift

/-! ## 2. `∂̄ξ = η` on a tree -/

section Solution

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J₀ : E →L[ℝ] E} {m : ℕ} (T : SphTree m)

variable (J₀) in
/-- A form on `T.X` **anti-linear for `(j, J₀)` with smooth coefficients on every component**
(in both holomorphic charts of each sphere). -/
def NTTreeSmoothForm (η : Form E T.X) : Prop :=
  ∀ v, IsAntiJ J₀ (fun y => η (NTSph.comp T.k v y)) ∧
    IsSphereSmooth (fun y => η (NTSph.comp T.k v y))

/-- **`∂̄ξ = η` on a tree of spheres**: for a form `η` anti-linear with smooth coefficients on
every component there is a smooth section `ξ` with matching values at all nodal pairs and
`½ (dξ + J₀ dξ j) = η`.  Solve on each sphere (`exists_sphere_solution`), and add to the
solution on the component `v` the constant `ntTreeShift d v`, where `d j` is the difference of
the two solutions at the ends of the node `j`. -/
theorem ntTree_smooth_solution (hJ : ∀ v, J₀ (J₀ v) = -v) {η : Form E T.X}
    (hη : NTTreeSmoothForm J₀ T η) :
    ∃ ξ : Section E T.X, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ ∧ IsMatchingSection T.X ξ ∧
      ∀ x, projF (X := T.X) J₀ (dForm (X := T.X) ξ) x = η x := by
  choose ξ hξ h using fun v => exists_sphere_solution hJ (hη v).1 (hη v).2
  set d : Fin T.k → E := fun j => ξ (T.par j) (ntSignPt (T.sgn j)) - ξ j.succ (pt 2) with hd
  set c := ntTreeShift T d with hc
  let Ξ : Section E T.X := fun y =>
    ξ (NTSph.proj T.k y).1 (NTSph.proj T.k y).2 + c (NTSph.proj T.k y).1
  have hΞ : ∀ v z, Ξ (NTSph.comp T.k v z) = ξ v z + c v := fun v z => by
    simp only [Ξ, NTSph.proj_comp]
  have hΞc : ∀ v, Ξ ∘ NTSph.comp T.k v = fun z => ξ v z + c v := fun v => funext (hΞ v)
  refine ⟨Ξ, fun y => ?_, ?_, fun x => ?_⟩
  · obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
    rw [NTSph.contMDiffAt_comp_iff, hΞc]
    exact ((hξ v).add contMDiff_const) z
  · intro x y hxy
    obtain ⟨j, hj⟩ := hxy
    have key : Ξ (T.endPt (T.ends j).1) = Ξ (T.endPt (T.ends j).2) := by
      simp only [SphTree.endPt, SphTree.ends, hΞ, hc, ntTreeShift_succ, hd]
      change _ = ξ j.succ (pt 2) + _
      abel
    rcases Sym2.eq_iff.1 hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact key
    · rw [← h1, ← h2]; exact key.symm
  · obtain ⟨v, z, rfl⟩ := NTSph.exists_comp x
    have hdF : dForm (X := T.X) Ξ (NTSph.comp T.k v z) = dForm (X := sphere3) (ξ v) z := by
      change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) Ξ (NTSph.comp T.k v z) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (ξ v) z
      rw [NTSph.mfderiv_comp_eq, hΞc]
      exact mfderiv_add_const' ((hξ v).mdifferentiable (by simp)) (c v) z
    have hjJ : T.X.j.J (NTSph.comp T.k v z) = jStdMap z := NTSph.ntJ_comp T.k v z
    rw [projF_apply, hdF, hjJ]
    exact h v z

end Solution

/-! ## 3. `j` in the disc charts of a tree -/

/-- **In each disc chart of a tree of spheres, `j ∂_s = b ∂_t`, `b = ±1` constant**: the disc
lies on one component (`ntDiscPt_comp`), where `j` and the tangent coordinate changes are those
of `S²` (`NTSph.ntJ_comp`, `ntTcc_comp`). -/
theorem SphTree.ntJDiscConst {m : ℕ} (T : SphTree m) : NTJDiscConst T.X := by
  intro y ε
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  obtain ⟨b, hb, h⟩ := jMat_disc_const z ε
  refine ⟨b, hb, fun p => ?_⟩
  rw [ntDiscPt_comp]
  have e : jMat (X := T.X) (NTSph.comp T.k v z) (NTSph.comp T.k v (sphere3.discPt z ε p)) =
      jMat (X := sphere3) z (sphere3.discPt z ε p) := by
    simp only [jMat]
    erw [ntTcc_comp, ntTcc_comp, NTSph.ntJ_comp]
    rfl
  rw [e]
  exact h p

/-! ## 4. The dense range from solvability, smooth sections and smooth forms -/

section Reduction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m₀ : ℕ} {X : NodalSurface m₀}

variable (X) in
/-- **Solvability of `∂̄ξ = η` for the forms of a class `S`**: a smooth section with matching
values at the nodal pairs and `½ (dξ + J₀ dξ j) = η`. -/
def NTSolvable (J₀ : E →L[ℝ] E) (S : Form E X → Prop) : Prop :=
  ∀ η, S η → ∃ ξ : Section E X, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ ∧ IsMatchingSection X ξ ∧
    ∀ x, projF (X := X) J₀ (dForm (X := X) ξ) x = η x

variable {q : Q} (A : SectionAtlas (E := E) X (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Smooth sections lie in the blocks on every level**: a smooth section with matching values
at the nodal pairs has, on every level `M`, a representative which is a smooth point of the
blocks and lies in the section space. -/
def NTSmoothBlocksLv : Prop :=
  ∀ ξ : Section E X, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ → IsMatchingSection X ξ → ∀ M : ℕ,
    ∃ w : (blocks A δ h0 hmono) M, w ∈ (blocks A δ h0 hmono).smoothLvl M ∧
      (blocks A δ h0 hmono).toBase M w ∈ sectionSpace A δ h0 hmono ∧
      IsRep ξ ((blocks A δ h0 hmono).toBase M w)

/-- **The forms of the class `S` are dense on every level** of the fibre. -/
def NTFormsDenseLv (J : AlmostComplexStructure E Q) (S : Form E X → Prop) : Prop :=
  ∀ (M : ℕ) (y : (fibreBlocks A δ h0 hmono) M),
    (fibreBlocks A δ h0 hmono).toBase M y ∈ fibreSpace J A δ h0 hmono →
    y ∈ closure {z | ∃ η, S η ∧ IsFormRep η ((fibreBlocks A δ h0 hmono).toBase M z)}

variable (J : AlmostComplexStructure E Q) (hX : ChartsOnto X) {A} (hsm : NeckSmooth A)
  (G : GlueDataN A) {δ h0 hmono}

include hsm in
/-- **The dense range of `D` on the smooth points, on every level** (`NTDenseLv`), from the
solvability of `∂̄ξ = η` for a class `S` of forms, the smooth sections in the blocks, and the
density of the forms of `S`: `D w` is the representative of `η` for the representative `w` of
the solution (`isFormRep_linOpN`). -/
theorem ntDenseLv_of {S : Form E X → Prop} (hS : NTSolvable X (J.J q) S)
    (hb : NTSmoothBlocksLv A δ h0 hmono) (hf : NTFormsDenseLv A δ h0 hmono J S) :
    NTDenseLv J hX G δ h0 hmono := by
  intro M y hy
  refine closure_mono ?_ (hf M y hy)
  rintro z ⟨η, hη, hz⟩
  obtain ⟨ξ, hξ, hm, hsol⟩ := hS η hη
  obtain ⟨w, hws, hwS, hr⟩ := hb ξ hξ hm M
  have hc : IsContSection (fun _ => q) ξ := isContSection_of_const (fun _ => rfl) hξ.continuous
  have hD := isFormRep_linOpN hX hsm G hc hr (J.J q)
  rw [show projF (J.J q) (dForm ξ) = η from funext hsol] at hD
  refine ⟨w, hws, hwS, (fibreBlocks A δ h0 hmono).toBase_injective M ?_⟩
  rw [toBase_linOpNL]
  exact hD.unique hz

end Reduction

/-! ## 5. Trees of spheres -/

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} (T : SphTree m) {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `∂̄ξ = η` is solvable on a tree for the forms anti-linear with smooth coefficients on every
component. -/
theorem SphTree.ntSolvable : NTSolvable T.X (J.J q) (NTTreeSmoothForm (J.J q) T) :=
  fun _ hη => ntTree_smooth_solution T (acs_sq J q) hη

include hsm in
/-- **The hypotheses of the level analysis on a tree** (`NTOntoHyp`): `NTJDiscConst` and the
solvability hold on every tree; the kernel on level `0`, the smooth sections in the blocks and
the density of the smooth forms are the inputs. -/
theorem SphTree.ntOntoHyp (hk : NTKerConst J T.chartsOnto G δ h0 hmono)
    (hb : NTSmoothBlocksLv A δ h0 hmono)
    (hf : NTFormsDenseLv A δ h0 hmono J (NTTreeSmoothForm (J.J q) T))
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) :
    NTOntoHyp J T.chartsOnto G δ h0 hmono :=
  ⟨T.ntJDiscConst, hk, ntDenseLv_of J T.chartsOnto hsm G (T.ntSolvable J) hb hf, hδ0, hδ⟩

/-- `T.X` has a nodal pair if `T` has a node. -/
theorem SphTree.ntNodes_nonempty (hk : 0 < T.k) : T.X.nodes.Nonempty :=
  ⟨_, ⟨⟨0, hk⟩, rfl⟩⟩

/-- **`D` along a constant map from a tree of spheres**: under `NTOntoHyp` (e.g. from
`SphTree.ntOntoHyp`), `D` is onto on every level and regular from level `n` to level `n + 1`;
for a tree with a node and dense smooth points, `D` is sc-Fredholm of index `dim E`. -/
theorem SphTree.ntLevels (H : NTOntoHyp J T.chartsOnto G δ h0 hmono) :
    (∀ n, Surjective (ntCrLv J T.chartsOnto hsm G δ h0 hmono n)) ∧
    (∀ n (v : (blocks A δ h0 hmono) n),
      (blocks A δ h0 hmono).toBase n v ∈ sectionSpace A δ h0 hmono →
      linOpN T.chartsOnto G δ h0 hmono (J.J q) ((blocks A δ h0 hmono).toBase n v) ∈
        range ((fibreBlocks A δ h0 hmono).toBase (n + 1)) →
      (blocks A δ h0 hmono).toBase n v ∈ range ((blocks A δ h0 hmono).toBase (n + 1))) ∧
    ∀ (hdS : SectionsDense A δ h0 hmono) (hdF : FormsDense J A δ h0 hmono), 0 < T.k →
      IsScFredholm (ntCrSc J T.chartsOnto hsm G δ h0 hmono hdS hdF) ∧
        scIndex (ntCrSc J T.chartsOnto hsm G δ h0 hmono hdS hdF) = Module.finrank ℝ E :=
  ⟨ntCrLv_surjective hsm H, fun n v hv hD => ntLevelRegularity hsm H n v hv hD,
    fun hdS hdF hk => ⟨ntCrSc_isScFredholm hsm hdS hdF H,
      ntScIndex_crSc hsm hdS hdF H (T.ntNodes_nonempty hk)⟩⟩

end Tree

/-! ## 6. Witnesses -/

section TwoSpheres

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hsm in
/-- **On `twoSpheres` the hypotheses `NTOntoHyp` hold** (`jMat_disc_const_two`,
`linOpN_eq_zero_iff`, `denseNL`), for the standard neck charts and `GlueCharts`; through it the
statements of `GWMemoir.NTTreeOnto3` give back `crLvN_surjective`, `levelRegularity_twoSpheres`,
`crScN_isScFredholm`, `scIndex_crScN`. -/
theorem ntOntoHyp_twoSpheres (hA : IsStdNeck A) (hG : GlueCharts A) (hδ0 : 0 < δ 0)
    (hδ : ∀ n, δ n < 2 * Real.pi) : NTOntoHyp J twoSpheres_chartsOnto G δ h0 hmono :=
  ⟨ntJDiscConst_twoSpheres, fun v hv h => by
    obtain ⟨e, he⟩ := (linOpN_eq_zero_iff J hsm G δ h0 hmono hv).1 h
    exact ⟨e, he.symm⟩, fun M y hy => denseNL J δ h0 hmono hsm G hA hG hδ M y hy, hδ0, hδ⟩

variable (J₀ : E →L[ℝ] E) in
/-- The forms on `twoSpheres` anti-linear with smooth coefficients on both spheres. -/
def NTTwoSmoothForm (η : Form E twoSpheres) : Prop :=
  IsAntiJ J₀ (fun z => η (Sum.inl z)) ∧ IsAntiJ J₀ (fun z => η (Sum.inr z)) ∧
    IsSphereSmooth (fun z => η (Sum.inl z)) ∧ IsSphereSmooth (fun z => η (Sum.inr z))

/-- On `twoSpheres` the forms of `NTTwoSmoothForm` are solvable
(`exists_twoSpheres_smooth_solution`). -/
theorem ntSolvable_twoSpheres {J₀ : E →L[ℝ] E} (hJ : ∀ v, J₀ (J₀ v) = -v) :
    NTSolvable twoSpheres J₀ (NTTwoSmoothForm J₀) := by
  rintro η ⟨h1, h2, h3, h4⟩
  obtain ⟨ξ, hξ, hm, h⟩ := exists_twoSpheres_smooth_solution hJ h1 h2 h3 h4
  exact ⟨ξ, hξ, isMatchingSection_twoSpheres hm, h⟩

/-- On `twoSpheres` the smooth sections lie in the blocks on every level, for the standard neck
charts and `δ_m < 2π` (`smoothBlocks2L`). -/
theorem ntSmoothBlocksLv_twoSpheres (hA : IsStdNeck A) (hδ : ∀ n, δ n < 2 * Real.pi) :
    NTSmoothBlocksLv A δ h0 hmono := by
  intro ξ hξ hm M
  have hnode : ξ (Sum.inl (pt 2)) = ξ (Sum.inr (pt 2)) := hm _ _ rfl
  refine ⟨smoothBlocks2L δ h0 hmono hξ hA M (hδ M),
    smoothBlocks2L_mem_smoothLvl δ h0 hmono hξ hA hδ M, ?_, ?_⟩
  · rw [toBase_smoothBlocks2L δ h0 hmono hξ hA M (hδ M) (hδ 0)]
    exact smoothNeckRep_mem δ h0 hmono hξ hA (hδ 0) hnode
  · rw [toBase_smoothBlocks2L δ h0 hmono hξ hA M (hδ M) (hδ 0)]
    exact isRep_smoothBlocks2 δ h0 hmono hξ hA (hδ 0)

/-- On `twoSpheres` the forms of `NTTwoSmoothForm` are dense on every level of the fibre, for the
standard neck charts and `GlueCharts` (the operator `Φ` on level `M` and `phiN_testTuple_rep`). -/
theorem ntFormsDenseLv_twoSpheres (hA : IsStdNeck A) (hG : GlueCharts A) :
    NTFormsDenseLv A δ h0 hmono J (NTTwoSmoothForm (J.J q)) := by
  intro M y hy
  obtain ⟨F⟩ := nonempty_formGlueN hG twoSpheres_chartsOnto
  set ΦM := phiNL twoSpheres_chartsOnto hG F (J.J q) δ h0 hmono M
  have hyfix : ΦM y = y := (fibreBlocks A δ h0 hmono).toBase_injective M (by
    rw [toBase_phiNL]
    exact phiN_eq_self_fibre twoSpheres_chartsOnto hG F J (twoSpheres_polar_offNode hA hG) hy)
  let T : Set ((fibreBlocks A δ h0 hmono) M) :=
    (univ.pi fun _ => {g : (Neck.scCylOff 2 δ h0 hmono) M |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (2 + M) (Neck.δ_nonneg δ h0 hmono M) hφ}) ×ˢ
    (univ.pi fun _ => {g : (Neck.scCylOff 2 δ h0 hmono) M |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (2 + M) (Neck.δ_nonneg δ h0 hmono M) hφ})
  have hd : Dense T :=
    (dense_pi univ fun _ _ => dense_test (2 + M) (Neck.δ_nonneg δ h0 hmono M)).prod
      (dense_pi univ fun _ _ => dense_test (2 + M) (Neck.δ_nonneg δ h0 hmono M))
  have hsub : ΦM '' T ⊆ {z | ∃ η, NTTwoSmoothForm (J.J q) η ∧
      IsFormRep η ((fibreBlocks A δ h0 hmono).toBase M z)} := by
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hw0 : (fibreBlocks A δ h0 hmono).toBase M w ∈ testTuplesN δ h0 hmono (A := A) := by
      refine ⟨fun o _ => ?_, fun jk _ => ?_⟩
      · obtain ⟨φ, hφ, e⟩ := hw1 o (mem_univ _)
        refine ⟨φ, hφ, valCLM_injective ?_⟩
        refine (val_fibre_toBase M w o).trans ?_
        rw [e]
        exact val_toH_eq (k := 2 + M) (hd := Neck.δ_nonneg δ h0 hmono M) hφ
      · obtain ⟨φ, hφ, e⟩ := hw2 jk (mem_univ _)
        refine ⟨φ, hφ, valCLM_injective ?_⟩
        refine (val_fibreNeck_toBase δ h0 hmono M w jk).trans ?_
        rw [e]
        exact val_toH_eq (k := 2 + M) (hd := Neck.δ_nonneg δ h0 hmono M) hφ
    obtain ⟨η, hη₁, hη₂, hs₁, hs₂, hrep⟩ := phiN_testTuple_rep J δ h0 hmono hG F hw0
    refine ⟨η, ⟨hη₁, hη₂, hs₁, hs₂⟩, ?_⟩
    rw [toBase_phiNL]
    exact hrep
  rw [← hyfix]
  exact closure_mono hsub (image_closure_subset_closure_image ΦM.continuous ⟨y, hd y, rfl⟩)

include hsm in
/-- **The reduction on `twoSpheres`**: `ntDenseLv_of` with the three inputs of this section
gives `NTDenseLv` (the statement of `denseNL`). -/
theorem ntDenseLv_twoSpheres (hA : IsStdNeck A) (hG : GlueCharts A)
    (hδ : ∀ n, δ n < 2 * Real.pi) : NTDenseLv J twoSpheres_chartsOnto G δ h0 hmono :=
  ntDenseLv_of J twoSpheres_chartsOnto hsm G (ntSolvable_twoSpheres (acs_sq J q))
    (ntSmoothBlocksLv_twoSpheres δ h0 hmono hA hδ) (ntFormsDenseLv_twoSpheres J δ h0 hmono hA hG)

end TwoSpheres

section SphTree2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}

/-- **`NTOntoHyp` on a surface equal to `twoSpheres`**, for an atlas whose neck charts are
`nodeChart`, with injective node map and closed discs off the nodal points. -/
theorem ntOntoHyp_of_eq_twoSpheres {X : NodalSurface 4} (h : X = twoSpheres)
    (hX : ChartsOnto X) (A : SectionAtlas (E := E) X (fun _ => q)) (hsm : NeckSmooth A)
    (G : GlueDataN A)
    (hstd : ∀ j, HEq (A.hol j) (nodeChart (cast (congrArg NodalSurface.S h) (A.node j))))
    (hinj : Injective A.node)
    (hav : ∀ i, ∀ p ∈ closedDisc, ∀ j, X.discPt (A.center i) (A.ε i) p ≠ A.node j)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ0 : 0 < δ 0)
    (hδ : ∀ n, δ n < 2 * Real.pi) : NTOntoHyp J hX G δ h0 hmono := by
  subst h
  have hA : IsStdNeck A := fun j => eq_of_heq (hstd j)
  exact ntOntoHyp_twoSpheres J hsm G δ h0 hmono hA (glueCharts_of_isStdNeck hA hinj hav) hδ0 hδ

/-- **`NTOntoHyp` holds on the tree `sphTree2`** for every atlas with the standard neck charts
and `NTGlueCharts`, all gluing data and all weights `0 < δ₀ < δ₁ < ⋯ < 2π`; so on `sphTree2`
the conclusions of `SphTree.ntLevels` hold. -/
theorem ntOntoHyp_sphTree2 (A : SectionAtlas (E := E) sphTree2.X (fun _ => q))
    (hA : sphTree2.IsStdNeck A) (hGc : NTGlueCharts A) (G : GlueDataN A)
    (δ : ℕ → ℝ) (hδ0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ n, δ n < 2 * Real.pi) :
    NTOntoHyp J sphTree2.chartsOnto G δ hδ0.le hmono := by
  refine ntOntoHyp_of_eq_twoSpheres J sphTree2_X sphTree2.chartsOnto A
    (sphTree2.neckSmooth_of_isStdNeck hA) G (fun i => ?_) (ntNode_injective A hGc) hGc.avoid
    δ hδ0.le hmono hδ0 hδ
  have hx : A.node i ∈ twoSpheres.nodalPts := by
    obtain ⟨p, hp, hxp⟩ := A.node_nodal i
    refine ⟨p, ?_, hxp⟩
    change p ∈ sphTree2.nodeSet at hp
    rw [sphTree2_nodeSet] at hp
    exact hp
  exact heq_of_eq ((hA i).trans (sphTree2_nodeChart _ hx))

/-- **On `sphTree2`**: `D` is onto on every level, regular, and sc-Fredholm of index `dim E`. -/
theorem ntLevels_sphTree2 (A : SectionAtlas (E := E) sphTree2.X (fun _ => q))
    (hA : sphTree2.IsStdNeck A) (hGc : NTGlueCharts A) (G : GlueDataN A)
    (δ : ℕ → ℝ) (hδ0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ n, δ n < 2 * Real.pi)
    (hdS : SectionsDense A δ hδ0.le hmono) (hdF : FormsDense J A δ hδ0.le hmono) :
    (∀ n, Surjective (ntCrLv J sphTree2.chartsOnto (sphTree2.neckSmooth_of_isStdNeck hA) G δ
      hδ0.le hmono n)) ∧
    IsScFredholm (ntCrSc J sphTree2.chartsOnto (sphTree2.neckSmooth_of_isStdNeck hA) G δ hδ0.le
      hmono hdS hdF) ∧
    scIndex (ntCrSc J sphTree2.chartsOnto (sphTree2.neckSmooth_of_isStdNeck hA) G δ hδ0.le
      hmono hdS hdF) = Module.finrank ℝ E := by
  obtain ⟨h1, -, h3⟩ := sphTree2.ntLevels J (sphTree2.neckSmooth_of_isStdNeck hA) G δ hδ0.le
    hmono (ntOntoHyp_sphTree2 J A hA hGc G δ hδ0 hmono hδ)
  exact ⟨h1, h3 hdS hdF (by decide)⟩

end SphTree2

section Chain3

/-- **Solvability on the chain of three spheres**: `ntTree_smooth_solution` for `chain3`, whose
middle sphere carries both nodal points `±e₂`. -/
theorem ntChain3_smooth_solution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J₀ : E →L[ℝ] E} (hJ : ∀ v, J₀ (J₀ v) = -v) {η : Form E chain3.X}
    (hη : NTTreeSmoothForm J₀ chain3 η) :
    ∃ ξ : Section E chain3.X, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ ∧ IsMatchingSection chain3.X ξ ∧
      ∀ x, projF (X := chain3.X) J₀ (dForm (X := chain3.X) ξ) x = η x :=
  ntTree_smooth_solution chain3 hJ hη

/-- **The estimate on every level on the chain of three spheres**: for the constant map `e₂`
into `S²` there are an atlas with the standard neck charts and gluing data on which, for the
weights `nodeWeights`, `‖ξ‖_{H^{3+M,δ_M}} ≤ C (‖Dξ‖ + ‖Kξ‖)` on every level, `K` compact. -/
theorem ntChain3_estimate :
    ∃ (A : SectionAtlas (E := E2) chain3.X (fun _ => (pt 2 : S2))) (G : GlueDataN A),
      chain3.IsStdNeck A ∧ ∀ M : ℕ,
        IsCompactOperator (ntKOpNL (A := A) nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 M) ∧
        ∃ C : ℝ, ∀ v : (blocks A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) M,
          (blocks A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1).toBase M v ∈
            sectionSpace A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 →
          ‖v‖ ≤ C * (‖linOpNL chain3.chartsOnto G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 M ((jStd : AlmostComplexStructure E2 S2).J (pt 2)) v‖ +
            ‖ntKOpNL nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 M v‖) := by
  obtain ⟨A, hA, -, -, G, -⟩ := ntGlue_chain3 (E := E2) (pt 2 : S2)
  have hpos : ∀ M, 0 < nodeWeights M := fun M =>
    nodeWeights_spec.1.trans_le (nodeWeights_spec.2.1.monotone (Nat.zero_le M))
  exact ⟨A, G, hA, fun M => ⟨ntIsCompactOperator_kOpNL _ _ _ M (hpos M),
    ntEllipticEstimateNL jStd chain3.chartsOnto G _ _ _ M chain3.ntJDiscConst (hpos M)
      (nodeWeights_spec.2.2 M)⟩⟩

end Chain3

end GWMemoir

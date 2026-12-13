import GWMemoir.NTRegAbs
import GWMemoir.NTLinPart
import GWMemoir.NTSplice

/-!
# The operator along the centre of a nodal chart on a tree is regularizing: the reduction

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at a normalized centre `c : NTCentre T` on
a tree of round spheres with the data `C : NTChart T c`, for the operator
`D' = ntD C : E_c → F_c` (`GWMemoir.NTForm`); the generalization of `GWMemoir.P1NCRgOp` from
`twoSpheres` to trees.

## The models

* **Components.**  For each component `v` an sc-operator
  `D₁ᵥ : H^{3,δ₀}_c(S², (c.u v)*TS²) → H^{2,δ₀}(S², (c.u v)*TS²)` for the atlas `ntCompAtlas` of
  the component (in practice `(I v).D` for an `NTMainInput I v`), `R₁ᵥ = ntR₁` (multiplication by
  `1 − Σ χ₄` and transfer), `S₁ᵥ = ntS₁` (transfer back), `Q₁ᵥ = ntQ₁` (multiplication by
  `1 − Σ χ₄` on the forms).
* **Nodes.**  For each node `j` the Cauchy–Riemann operator `ntCrSc` along the constant map `e₂`
  from the tree (`ntRegNode`, regularizing by `GWMemoir.ntCrSc_isRegularizing`),
  `R₂ⱼ = ntR₂Sc = χ₄ⱼ Γ⁻¹`, `S₂ⱼ = ntS₂Sc = χ₃ⱼ Γ`, `Q₂ⱼ = ntRegQ₂ = χ₄ⱼ Γ⁻¹` on the forms.

The partition `Σᵥ S₁ᵥ R₁ᵥ + Σⱼ S₂ⱼ R₂ⱼ = ι` is `GWMemoir.nt_partition_sc`, and `ι = ntIota C`
reflects the levels (`GWMemoir.ntIota_reflect`).

## Main results

* `ntRegFD`: the smooth forms along the constant map are dense; `ntRegNode`,
  **`ntRegNode_isRegularizing`**; `ntRegQ₂`, `ntRegQ₂_coe`;
* `nt_reg_partition`: the partition of the identity in the form of
  `GWMemoir.nt_regularizing_fin_loc`;
* `NTRegLoc₁`, `NTRegLoc₂`: the local statements for the models (`GWMemoir.P1NCRLoc`);
  **`nt_isRegularizing_iff_loc`**: if the component operators are regularizing, `D'` is
  regularizing if and only if the local statements hold for all components and all nodes;
* `NTRegRaise₁`, `NTRegRaise₂`: the remainders `D₁ᵥ R₁ᵥ − Q₁ᵥ D'` and `T₂ R₂ⱼ − Q₂ⱼ D'` raise
  the level; **`nt_isRegularizing_of_raise`**: then `D'` is regularizing;
* **`nt_isRegularizing_of_inputs`**: the same with `D₁ᵥ = (I v).D` for inputs `NTMainInput`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Models

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-! ## 1. The model at the nodes -/

/-- The smooth forms along the constant map are dense in every level of the fibre. -/
theorem ntRegFD : FormsDense jStd C.A C.δ C.h0 C.hmono := by
  obtain ⟨-, -, h, -⟩ := T.ntLevelsStd jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ
  exact h

/-- **The model at a node**: the Cauchy–Riemann operator along the constant map `e₂` from the
tree, on the sections of the atlas `C.A`. -/
abbrev ntRegNode : ScOperator (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C))
    (fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)) :=
  ntCrSc jStd T.chartsOnto (T.neckSmooth_of_isStdNeck C.hA) C.G C.δ C.h0 C.hmono
    (ntPart_secDense C) (ntRegFD C)

/-- **The model at a node is regularizing.** -/
theorem ntRegNode_isRegularizing : (ntRegNode C).IsRegularizing :=
  ntCrSc_isRegularizing _ _ _ (T.ntOntoHypStd jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ)

/-- `Q₂ⱼ = χ₄ⱼ Γ⁻¹` maps the fibre at `c.fold` into the fibre at the constant map. -/
theorem ntRegQ₂_mem (j : Fin T.k) (w : (fibreBlocks C.A C.δ C.h0 C.hmono) 0)
    (hw : w ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) :
    ntQ₂B C j 0 w ∈ fibreSpace jStd C.A C.δ C.h0 C.hmono := by
  rw [fibreSpace_eq_formsSub] at hw ⊢
  obtain ⟨ξ, ha, hr⟩ := hw
  rw [ntQ₂B, ntDnFB_zero]
  exact ⟨ntDownF c _ ξ, ntDownF_anti (ntNChi4_for C j).supp ha,
    ntDownF_isFormRep C (ntNChi4_for C j) hr⟩

/-- **`Q₂ⱼ = χ₄ⱼ Γ⁻¹`** from the fibre at `c.fold` to the fibre at the constant map. -/
def ntRegQ₂ (j : Fin T.k) : ScOperator (ntFib C) (fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)) :=
  (ntQ₂B C j).restrict (nt_formsDense C) (ntRegFD C) (ntRegQ₂_mem C j)

lemma ntRegQ₂_coe (j : Fin T.k) (n : ℕ) (w : (ntFib C) n) :
    (ntRegQ₂ C j n w).1 = ntQ₂B C j n w.1 := rfl

/-! ## 2. The partition and the reduction -/

variable (hcap : NTNodeDiscs c)

local notation "CA" v => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) hcap v
local notation "HD" v => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) hcap v
  (ntPart_discsInCharts C)
local notation "SB" v => S2Q.qSecSc (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "FS" v => S2Q.qFibSc jStd (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "R1" v => ntR₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C) (nt_isScSubspace_Eu C) (ntEu_le C)
local notation "S1" v => ntS₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C)
local notation "Q1" v => ntQ₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C) (nt_formsDense C)
local notation "R2" j => ntR₂Sc C j (nt_isScSubspace_Eu C) (ntEu_le C)

/-- **The partition of the identity on `E_c`**: `Σᵥ S₁ᵥ R₁ᵥ + Σⱼ S₂ⱼ R₂ⱼ = ι`. -/
theorem nt_reg_partition (x : (ntEuSc C) 0) :
    ((∑ v, (S1 v) 0 ((R1 v) 0 x) : (blocks C.A C.δ C.h0 C.hmono) 0)) +
      ∑ j, ntS₂Sc C j 0 ((R2 j) 0 x) = ntIota C 0 x :=
  nt_partition_sc C hcap (nt_isScSubspace_Eu C) (ntEu_le C) 0 x

/-- **The local statement for the model on the component `v`**: for `e ∈ E_m` with
`D' e ∈ F_{m+1}`, `D₁ᵥ R₁ᵥ e` is on level `m + 1`. -/
def NTRegLoc₁ (D₁ : ∀ v, ScOperator (SB v) (FS v)) (v : Fin (T.k + 1)) : Prop :=
  P1NCRLoc (ntD C) ((D₁ v).comp (R1 v))

/-- **The local statement for the model at the node `j`**: for `e ∈ E_m` with
`D' e ∈ F_{m+1}`, `D (χ₄ⱼ Γ⁻¹ e)` is on level `m + 1`. -/
def NTRegLoc₂ (j : Fin T.k) : Prop :=
  P1NCRLoc (ntD C) ((ntRegNode C).comp (R2 j))

/-- **`D'` is regularizing if and only if the local statements hold** for all components and
all nodes, when the operators on the components are regularizing. -/
theorem nt_isRegularizing_iff_loc (D₁ : ∀ v, ScOperator (SB v) (FS v))
    (hD₁ : ∀ v, (D₁ v).IsRegularizing) :
    ((∀ v, NTRegLoc₁ C hcap D₁ v) ∧ ∀ j, NTRegLoc₂ C j) ↔ (ntD C).IsRegularizing :=
  nt_regularizing_fin_loc_iff (E₂ := fun _ : Fin T.k => _) (F₂ := fun _ : Fin T.k => _)
    (T₂ := fun _ => ntRegNode C) hD₁ (fun _ => ntRegNode_isRegularizing C) (ntIota C)
    (ntIota_reflect C) (fun v => R1 v) (fun v => S1 v) (fun j => R2 j) (fun j => ntS₂Sc C j)
    (nt_reg_partition C hcap)

/-- **The remainder of the model on the component `v`**, `D₁ᵥ R₁ᵥ − Q₁ᵥ D'`, raises the
level. -/
def NTRegRaise₁ (D₁ : ∀ v, ScOperator (SB v) (FS v)) (v : Fin (T.k + 1)) : Prop :=
  P1NCRRaise (p1ncrSub ((D₁ v).comp (R1 v)) ((Q1 v).comp (ntD C)))

/-- **The remainder of the model at the node `j`**, `D R₂ⱼ − Q₂ⱼ D'`, raises the level. -/
def NTRegRaise₂ (j : Fin T.k) : Prop :=
  P1NCRRaise (p1ncrSub ((ntRegNode C).comp (R2 j)) ((ntRegQ₂ C j).comp (ntD C)))

lemma nt_regLoc₁_of_raise {D₁ : ∀ v, ScOperator (SB v) (FS v)} {v : Fin (T.k + 1)}
    (h : NTRegRaise₁ C hcap D₁ v) : NTRegLoc₁ C hcap D₁ v :=
  p1ncr_loc_of_raise h

lemma nt_regLoc₂_of_raise {j : Fin T.k} (h : NTRegRaise₂ C j) : NTRegLoc₂ C j :=
  p1ncr_loc_of_raise h

/-- **`D'` is regularizing when the remainders raise the level** (Memoir Prop 4.23 (1), p. 118):
the operators on the components regularizing, `D₁ᵥ R₁ᵥ − Q₁ᵥ D'` and `D R₂ⱼ − Q₂ⱼ D'` raising
the level. -/
theorem nt_isRegularizing_of_raise (D₁ : ∀ v, ScOperator (SB v) (FS v))
    (hD₁ : ∀ v, (D₁ v).IsRegularizing) (h₁ : ∀ v, NTRegRaise₁ C hcap D₁ v)
    (h₂ : ∀ j, NTRegRaise₂ C j) : (ntD C).IsRegularizing :=
  (nt_isRegularizing_iff_loc C hcap D₁ hD₁).1
    ⟨fun v => nt_regLoc₁_of_raise C hcap (h₁ v), fun j => nt_regLoc₂_of_raise C (h₂ j)⟩

/-- **`D'` is regularizing from inputs on the components**: an `NTMainInput` on every component
whose operator `D` is regularizing, and level-raising remainders. -/
theorem nt_isRegularizing_of_inputs (L : LocalAddition E2 S2) (ι : Fin (T.k + 1) → ℕ)
    (G₁ : ∀ v, GlueData (CA v))
    (I : ∀ v, NTMainInput L (c.contMDiff_u v) (HD v) (G₁ v) C.δ C.h0 C.hmono (ι v))
    (hI : ∀ v, (I v).D.IsRegularizing) (h₁ : ∀ v, NTRegRaise₁ C hcap (fun v => (I v).D) v)
    (h₂ : ∀ j, NTRegRaise₂ C j) : (ntD C).IsRegularizing :=
  nt_isRegularizing_of_raise C hcap _ hI h₁ h₂

end Models

end GWMemoir

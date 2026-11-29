import GWMemoir.NcNodeRec
import GWMemoir.LevelsNodesFredholm

/-!
# The nonlinear part of the section near the nodal map, on the blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and (4.28)
(p. 124), for the data of `GWMemoir.NcNodeBase` on two spheres joined at a node, `Q = E`, with the
centre `u` vanishing near the node.

By `NcNodeData.G_decomp`, with `w = η + u`,

  `G(η) = ½ (dη + J₀ dη j) + Ñ(η)`,
  `Ñ(η) = ½ (du + J₀ du j) + ½ (M₁(u, χη) dw + M₂(u, χη) dw j)`.

The first term is the linearized operator `D` at the nodal constant map `0`
(`GWMemoir.LevelsNodesFredholm`); `Ñ` is the part coming from `u` and from `J ≠ J₀`.  On the
blocks of level `n`, with `p_u` the blocks of `u`,

  `ÑL n v = D p_u + ½ (M₁(p_u, v) R(v + p_u) + M₂(p_u, v) P R(v + p_u))`

(`R = rOpNL`, `P` the twist `ξ ↦ ξ ∘ j` on the disc blocks, `M(p_u, v)` the multiplication of
`GWMemoir.NcNodeRec`).

## Main results

* **`isFormRep_NL`**: on the representative `v` of a continuous section `η`, `ÑL 0 v`
  represents `Ñ(η) = G(η) − ½ (dη + J₀ dη j)`; both are anti-linear for `J₀ = J(0)`;
* **`NL_mem`**: `Ñ` maps `H^{3,δ₀}_c` into the fibre `F` at the nodal constant map;
* **`nS`**: `Ñ` as a map `secScN → fibScN`, **`isScSmooth_nS`**: it is sc-smooth, with level
  derivatives the derivatives of its level maps (`levelDeriv_eq_nS`).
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
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)

/-! ## 1. The nonlinear part as a form -/

/-- **The nonlinear part of the section**: `Ñ(η) = G(η) − ½ (dη + J₀ dη j)`. -/
def Nform (η : Section E twoSpheres) : Form E twoSpheres := N.G η - projF N.J0 (dForm η)

lemma Nform_mem (η : Section E twoSpheres) (y : twoSpheres.S) :
    N.Nform η y ∈ twoSpheres.antiLinearForms N.D.acs 0 y :=
  Submodule.sub_mem _ (N.G_mem η y) (projF_mem N.D.acs 0 (dForm η) y)

lemma chiEta_u : N.chiEta N.u = N.u := funext N.chi_smul_u

/-! ## 2. The blocks -/

section Blocks

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi)

/-- The blocks `p_u` of the centre, on level `n`. -/
abbrev Pu (n : ℕ) : (blocks A δ h0 hmono) n :=
  smoothBlocks2L δ h0 hmono N.u_smooth hA n (hδ n)

lemma toBase_Pu (n : ℕ) :
    (blocks A δ h0 hmono).toBase n (N.Pu δ h0 hmono hA hδ n) = N.Pu δ h0 hmono hA hδ 0 :=
  (toBase_smoothBlocks2L δ h0 hmono N.u_smooth hA n (hδ n) (hδ 0)).trans
    (toBase_smoothBlocks2L δ h0 hmono N.u_smooth hA 0 (hδ 0) (hδ 0)).symm

lemma isRep_Pu : IsRep N.u (N.Pu δ h0 hmono hA hδ 0) := by
  have h := isRep_smoothBlocks2 δ h0 hmono N.u_smooth hA (hδ 0)
  rwa [← toBase_smoothBlocks2L δ h0 hmono N.u_smooth hA 0 (hδ 0) (hδ 0)] at h

/-- The twist `ξ ↦ ξ ∘ j` on the disc blocks of level `n` (`0` on the neck blocks). -/
def twN (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  fOp δ h0 hmono (fun _ _ => idCC) (aPI A (ContinuousLinearMap.id ℝ E))
    (fun _ _ => contDiff_aP twoSpheres_chartsOnto _ _ _ _ _ _ _)
    (fun _ _ => tsupport_aP _ _ _ _ _ _ _) (srcP A) n

lemma toBase_twN (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (twN δ h0 hmono n w) =
      twN δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n w) :=
  toBase_fOpN δ h0 hmono n _ _ _ w

lemma twN_discRep {ξ : Form E twoSpheres} {w : (fibreBlocks A δ h0 hmono) 0}
    (hw : IsDiscRep δ h0 hmono ξ w) :
    IsDiscRep δ h0 hmono (twist (ContinuousLinearMap.id ℝ E) ξ) (twN δ h0 hmono 0 w) := by
  intro i d k
  filter_upwards [coeFn_fOp (fun _ _ => idCC) (aPI A (ContinuousLinearMap.id ℝ E))
      (fun _ _ => contDiff_aP twoSpheres_chartsOnto _ _ _ _ _ _ _)
      (fun _ _ => tsupport_aP _ _ _ _ _ _ _) (srcP A) w (i, d, k),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E) => hw i t.1 t.2] with x h1 h2
  refine h1.trans ?_
  rw [formDiscRep_twist twoSpheres_chartsOnto (fun _ => rfl) A]
  exact Finset.sum_congr rfl fun t _ =>
    congrArg (aPI A (ContinuousLinearMap.id ℝ E) (i, d, k) t x * ·) (h2 t)

lemma rOpNL_zero (v : (blocks A δ h0 hmono) 0) :
    rOpNL twoSpheres_chartsOnto G δ h0 hmono 0 v = rOpN twoSpheres_chartsOnto G δ h0 hmono v :=
  toBase_rOpNL twoSpheres_chartsOnto G δ h0 hmono 0 v

lemma linOpNL_zero (J₀ : E →L[ℝ] E) (v : (blocks A δ h0 hmono) 0) :
    linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 J₀ v =
      linOpN twoSpheres_chartsOnto G δ h0 hmono J₀ v :=
  toBase_linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 J₀ v

/-- **The nonlinear part `Ñ` on the blocks of level `n`**:
`D p_u + ½ (M₁(p_u, v) R(v + p_u) + M₂(p_u, v) P R(v + p_u))`. -/
def NL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  linOpNL twoSpheres_chartsOnto G δ h0 hmono n N.J0 (N.Pu δ h0 hmono hA hδ n) + (1 / 2 : ℝ) •
    (N.mulFormL δ h0 hmono (contDiff_M1 N.D) (M1_zero N.D) n (N.Pu δ h0 hmono hA hδ n) v
        (rOpNL twoSpheres_chartsOnto G δ h0 hmono n (v + N.Pu δ h0 hmono hA hδ n)) +
      N.mulFormL δ h0 hmono (contDiff_M2 N.D) (M2_zero N.D) n (N.Pu δ h0 hmono hA hδ n) v
        (twN δ h0 hmono n
          (rOpNL twoSpheres_chartsOnto G δ h0 hmono n (v + N.Pu δ h0 hmono hA hδ n))))

include hsm in
/-- **`ÑL 0 v` represents `Ñ(η) = G(η) − ½ (dη + J₀ dη j)`** on the representative `v` of a
continuous section `η`. -/
theorem isFormRep_NL {η : Section E twoSpheres}
    (hc : IsContSection (fun _ : twoSpheres.S => (0 : E)) η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) : IsFormRep (N.Nform η) (N.NL G δ h0 hmono hA hδ 0 v) := by
  have hcu : IsContSection (fun _ : twoSpheres.S => (0 : E)) N.u :=
    isContSection_of_const (fun _ => rfl) N.u_smooth.continuous
  have hru := N.isRep_Pu δ h0 hmono hA hδ
  have hc' := hc.add hcu
  have hr' := hr.add hru
  have h1 := isFormRep_linOpN twoSpheres_chartsOnto hsm G hc' hr' N.J0
  have h1' := isFormRep_linOpN twoSpheres_chartsOnto hsm G hc hr N.J0
  have hR : IsDiscRep δ h0 hmono (dForm (η + N.u))
      (rOpN twoSpheres_chartsOnto G δ h0 hmono (v + N.Pu δ h0 hmono hA hδ 0)) :=
    fun i d k => rBlockN_rep twoSpheres_chartsOnto G hc' hr' i d k
  have hW := twN_discRep δ h0 hmono hR
  have hN1 := N.isFormRep_mulForm δ h0 hmono (contDiff_M1 N.D) (M1_zero N.D) hru hr hR
  have hN2 := N.isFormRep_mulForm δ h0 hmono (contDiff_M2 N.D) (M2_zero N.D) hru hr hW
  have h := (h1.sub h1').add ((hN1.add hN2).smul (1 / 2 : ℝ))
  have ev : linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0 (v + N.Pu δ h0 hmono hA hδ 0) -
      linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0 v =
      linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0 (N.Pu δ h0 hmono hA hδ 0) := by
    rw [map_add, add_sub_cancel_left]
  rw [ev] at h
  have ef : projF N.J0 (dForm (η + N.u)) - projF N.J0 (dForm η) + (1 / 2 : ℝ) •
      ((fun y => (M1 N.D (N.chiEta N.u y) (N.chiEta η y)).comp (dForm (η + N.u) y)) +
        fun y => (M2 N.D (N.chiEta N.u y) (N.chiEta η y)).comp
          (twist (ContinuousLinearMap.id ℝ E) (dForm (η + N.u)) y)) = N.Nform η := by
    rw [Nform, N.G_decomp η, N.chiEta_u]
    abel
  rw [ef] at h
  unfold NL
  rw [linOpNL_zero, rOpNL_zero]
  exact h

include hsm in
/-- **`Ñ` maps `H^{3,δ₀}_c` into the fibre `F`** of the forms anti-linear for `J₀ = J(0)`. -/
theorem NL_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    N.NL G δ h0 hmono hA hδ 0 v ∈ fibreSpace N.D.acs A δ h0 hmono := by
  have hS : MapsTo (N.NL G δ h0 hmono hA hδ 0) (sectionsSub A δ h0 hmono : Set _)
      (fibreSpace N.D.acs A δ h0 hmono : Set _) := by
    rintro w ⟨η, hc, -, hr⟩
    exact formsSub_le N.D.acs A δ h0 hmono
      ⟨N.Nform η, fun x _ => N.Nform_mem η x, N.isFormRep_NL hsm G δ h0 hmono hA hδ hc hr⟩
  have hcont : Continuous (N.NL G δ h0 hmono hA hδ 0) := by
    have hp : ContDiff ℝ ∞ fun w : (blocks A δ h0 hmono) 0 => w + N.Pu δ h0 hmono hA hδ 0 :=
      contDiff_id.add contDiff_const
    have hR := (rOpNL twoSpheres_chartsOnto G δ h0 hmono 0).contDiff.comp hp
    have h1 := N.contDiff_mulForm δ h0 hmono (contDiff_M1 N.D) (M1_zero N.D) 0
      (contDiff_const (c := N.Pu δ h0 hmono hA hδ 0)) contDiff_id hR
    have h2 := N.contDiff_mulForm δ h0 hmono (contDiff_M2 N.D) (M2_zero N.D) 0
      (contDiff_const (c := N.Pu δ h0 hmono hA hδ 0)) contDiff_id
      ((twN δ h0 hmono 0).contDiff.comp hR)
    exact (contDiff_const.add ((h1.add h2).const_smul (1 / 2 : ℝ))).continuous
  have hv' : v ∈ closure (sectionsSub A δ h0 hmono : Set _) := by
    rwa [← Submodule.topologicalClosure_coe]
  have := map_mem_closure hcont hv' hS
  rwa [(isClosed_fibreSpace N.D.acs A δ h0 hmono).closure_eq] at this

/-- **Level `n` of `Ñ` agrees with level `0` along the inclusions.** -/
theorem toBase_NL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (N.NL G δ h0 hmono hA hδ n v) =
      N.NL G δ h0 hmono hA hδ 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hp : (blocks A δ h0 hmono).toBase n (v + N.Pu δ h0 hmono hA hδ n) =
      (blocks A δ h0 hmono).toBase n v + N.Pu δ h0 hmono hA hδ 0 := by
    rw [map_add, N.toBase_Pu]
  unfold NL
  rw [map_add ((fibreBlocks A δ h0 hmono).toBase n),
    map_smul ((fibreBlocks A δ h0 hmono).toBase n), map_add ((fibreBlocks A δ h0 hmono).toBase n),
    toBase_linOpNL, ← linOpNL_zero, N.toBase_mulFormL, N.toBase_mulFormL,
    toBase_rOpNL, ← rOpNL_zero, toBase_twN, toBase_rOpNL, ← rOpNL_zero, hp, N.toBase_Pu]

/-- **Every level map of `Ñ` is `C^∞`.** -/
theorem contDiff_NL (n : ℕ) : ContDiff ℝ ∞ (N.NL G δ h0 hmono hA hδ n) := by
  have hp : ContDiff ℝ ∞ fun w : (blocks A δ h0 hmono) n => w + N.Pu δ h0 hmono hA hδ n :=
    contDiff_id.add contDiff_const
  have hR := (rOpNL twoSpheres_chartsOnto G δ h0 hmono n).contDiff.comp hp
  have h1 := N.contDiff_mulForm δ h0 hmono (contDiff_M1 N.D) (M1_zero N.D) n
    (contDiff_const (c := N.Pu δ h0 hmono hA hδ n)) contDiff_id hR
  have h2 := N.contDiff_mulForm δ h0 hmono (contDiff_M2 N.D) (M2_zero N.D) n
    (contDiff_const (c := N.Pu δ h0 hmono hA hδ n)) contDiff_id
    ((twN δ h0 hmono n).contDiff.comp hR)
  exact contDiff_const.add ((h1.add h2).const_smul (1 / 2 : ℝ))

end Blocks

/-! ## 3. The map on the sc-spaces -/

section Sc

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG

lemma secScN_coe_toBase (m : ℕ) (x : SE m) :
    ((SE).toBase m x).1 = (blocks A δ h0 hmono).toBase m x.1 :=
  (blocks A δ h0 hmono).ofSubspaceScale_coe_toBase (isClosed_sectionSpace A δ h0 hmono) m x

lemma fibScN_coe_toBase (m : ℕ) (x : SF m) :
    ((SF).toBase m x).1 = (fibreBlocks A δ h0 hmono).toBase m x.1 :=
  (fibreBlocks A δ h0 hmono).ofSubspaceScale_coe_toBase
    (isClosed_fibreSpace N.D.acs A δ h0 hmono) m x

/-- **`Ñ` from `H^{3,δ₀}_c(S, u*TQ)` to the fibre at the nodal constant map.** -/
def nS (x : SE 0) : SF 0 :=
  ⟨N.NL G δ h0 hmono hA hδ 0 x.1, N.NL_mem hsm G δ h0 hmono hA hδ x.2⟩

/-- **`nS` represents `Ñ`**: `IsFormRep (Ñ(η)) (nS x)` whenever `x` represents a continuous
section `η`. -/
theorem nS_rep {η : Section E twoSpheres}
    (hc : IsContSection (fun _ : twoSpheres.S => (0 : E)) η) (x : SE 0) (hr : IsRep η x.1) :
    IsFormRep (N.Nform η) (N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1 :=
  N.isFormRep_NL hsm G δ h0 hmono hA hδ hc hr

lemma NL_mem_level (n : ℕ) (x : SE n) :
    N.NL G δ h0 hmono hA hδ n x.1 ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace N.D.acs A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, N.toBase_NL]
  exact N.NL_mem hsm G δ h0 hmono hA hδ x.2

/-- `Ñ` on level `n`. -/
def nSn (n : ℕ) (x : SE n) : SF n :=
  ⟨N.NL G δ h0 hmono hA hδ n x.1, N.NL_mem_level hsm G δ h0 hmono hA hδ hδ0 hG n x⟩

lemma toBase_nSn (n : ℕ) (x : SE n) :
    (SF).toBase n (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG n x) =
      N.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase n x) := by
  apply Subtype.ext
  rw [N.fibScN_coe_toBase hsm G δ h0 hmono hA hδ hδ0 hG]
  change (fibreBlocks A δ h0 hmono).toBase n (N.NL G δ h0 hmono hA hδ n x.1) =
    N.NL G δ h0 hmono hA hδ 0 ((SE).toBase n x).1
  rw [N.toBase_NL, N.secScN_coe_toBase hsm G δ h0 hmono hA hδ hδ0 hG]

lemma levelMap_eq_nS (n : ℕ) (x : SE n) :
    levelMap (N.nS hsm G δ h0 hmono hA hδ hδ0 hG) n x = N.nSn hsm G δ h0 hmono hA hδ hδ0 hG n x :=
  levelMap_eq_of_toBase_eq (N.toBase_nSn hsm G δ h0 hmono hA hδ hδ0 hG n x)

/-- **`Ñ` maps level `m` to level `m`.** -/
theorem mapsTo_level_nS (m : ℕ) (x : SE m) :
    N.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase m x) ∈ range ((SF).toBase m) :=
  ⟨N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m x, N.toBase_nSn hsm G δ h0 hmono hA hδ hδ0 hG m x⟩

theorem contDiff_nSn (n : ℕ) : ContDiff ℝ ∞ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG n) := by
  have : CompleteSpace ((fibreBlocks A δ h0 hmono).levelSub
      (fibreSpace N.D.acs A δ h0 hmono) n) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (isClosed_fibreSpace N.D.acs A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace N.D.acs A δ h0 hmono) n).subtypeₗᵢ ?_
  exact (N.contDiff_NL G δ h0 hmono hA hδ n).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **Every level map of `Ñ` is `C^∞`.** -/
theorem contDiff_levelMap_nS (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (N.nS hsm G δ h0 hmono hA hδ hδ0 hG) m) := by
  rw [funext (N.levelMap_eq_nS hsm G δ h0 hmono hA hδ hδ0 hG m)]
  exact N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m

/-- **`Ñ` is sc-smooth.** -/
theorem isScSmooth_nS : IsScSmooth univ (N.nS hsm G δ h0 hmono hA hδ hδ0 hG) :=
  ncMap_isScSmooth_of (N.mapsTo_level_nS hsm G δ h0 hmono hA hδ hδ0 hG)
    (N.contDiff_levelMap_nS hsm G δ h0 hmono hA hδ hδ0 hG)

/-- The level derivatives of `Ñ` are the derivatives of its level maps. -/
theorem levelDeriv_eq_nS (m : ℕ) (x : SE (m + 1)) :
    levelDeriv (scDeriv univ (N.nS hsm G δ h0 hmono hA hδ hδ0 hG)) m x =
      fderiv ℝ (levelMap (N.nS hsm G δ h0 hmono hA hδ hδ0 hG) m) ((SE).incl m x) :=
  ncMap_levelDeriv_of (N.mapsTo_level_nS hsm G δ h0 hmono hA hδ hδ0 hG)
    (N.contDiff_levelMap_nS hsm G δ h0 hmono hA hδ hδ0 hG) m x

end Sc

end NcNodeData

end GWMemoir

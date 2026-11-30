import GWMemoir.GwIsoKDenseGlue
import GWMemoir.LevelsNodesOp
import GWMemoir.ChartChangeDensity

/-!
# The gluing operator on the section blocks, at every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66, the space
`H^{3,δ₀}_c(S, u*TQ)` of sections, an sc-subspace of the block space), for a surface whose necks
satisfy `gwIsoKD_Charts`, as at the self-node `sphereNode`.

For gluing data `F : FormGlueN A` (the partition `∑ ρ_i + ∑ χ_j = 1` and the changes of charts
between discs and necks) the operator `Φ` reads a block tuple as the section
`∑_i ρ_i · (disc data) + ∑_j χ_j · (c̄ + neck data)`, `c̄` the mean of the neck constants, and
returns its tuple of representatives.

* `gwIsoKD_nonempty_glue`: gluing data exist under `gwIsoKD_Charts`.
* `gwIsoKD_cstS`: the coefficient `β(s) (1 - χ(s + s₀))` of the constant in the neck rows.
* `gwIsoKD_cbar`, `gwIsoKD_discRow`, `gwIsoKD_neckRow`, **`gwIsoKD_phi`**: the operator on level
  `n`, built from `ChartChange.op`, the shifts `Neck.shH`, the multiplier `χ` and the inclusion
  of test functions.
* **`gwIsoKD_toBase_phi`**: `Φ` commutes with the inclusions of the levels.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Gluing data -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

/-- **Gluing data exist** on an atlas whose neck charts satisfy `gwIsoKD_Charts`. -/
theorem gwIsoKD_nonempty_glue (H : gwIsoKD_Charts A) (hT : ChartsOnto X) :
    Nonempty (FormGlueN A) := by
  obtain ⟨ρ, hρ, hsum, hρn⟩ := gwIsoKD_exists_rho H hT
  choose D hDK hDψ using fun i j : Fin A.nd =>
    exists_chartChange hT (ρ := ρ j) (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ j)
  choose Dn hDnK hDnψ using fun i j a => gwIsoKD_exists_Dn H hT i j a
  choose Dd hDdK hDdψ using fun j i a => gwIsoKD_exists_Dd H hT j i a (hρ i)
  exact ⟨⟨ρ, hρ, hsum, hρn, D, hDK, hDψ, Dn, hDnK, hDnψ, Dd, hDdK, hDdψ⟩⟩

end Glue

/-! ## 2. The coefficients -/

section Coef

/-- The coefficient `β(s) (1 - χ(s + s₀))` of the constant in the neck rows. -/
def gwIsoKD_cstS (s₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition p.1 * (1 - chiN s₀ (p.1 + s₀))

lemma gwIsoKD_isTest_cstS (s₀ : ℝ) : IsTest (gwIsoKD_cstS s₀) where
  smooth := (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_const.sub ((contDiff_chiN s₀).comp (contDiff_fst.add contDiff_const)))
  periodic _ _ := rfl
  bddSupp := ⟨1, fun s t hs => by
    simp only [gwIsoKD_cstS]
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h] at hs
      rw [chiN_one (by linarith), sub_self, mul_zero]
    · rw [Real.smoothTransition.zero_of_nonpos h.le, zero_mul]⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

variable (A) in
/-- The coefficient `β · (χ_j ∘ discPt_i)` of the constant in the disc rows. -/
def gwIsoKD_cstD (i : Fin A.nd) (j : Fin A.nn) (p : ℝ × ℝ) : ℝ :=
  discCut p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p)

lemma gwIsoKD_contDiff_cstD (hC : gwIsoKD_Charts A) (hT : ChartsOnto X) (i : Fin A.nd)
    (j : Fin A.nn) : ContDiff ℝ ∞ (gwIsoKD_cstD A i j) :=
  contDiff_discCut.mul (contDiff_comp_discPt hT (gwIsoKD_chiSb hC j) _ _)

lemma gwIsoKD_tsupport_cstD (i : Fin A.nd) (j : Fin A.nn) :
    tsupport (gwIsoKD_cstD A i j) ⊆ closedDisc :=
  (tsupport_mul_subset_left (f := discCut)).trans tsupport_discCut

variable (hC : gwIsoKD_Charts A) (hT : ChartsOnto X) (F : FormGlueN A)
include hT

lemma gwIsoKD_cS (i i' : Fin A.nd) :
    ContDiff ℝ ∞ (coefS (F.ρ i') (A.center i) (A.ε i) (A.center i') (A.ε i')) :=
  contDiff_coefS hT (F.ρ i') _ _ _ _ (F.hρ i')

lemma gwIsoKD_sS (i i' : Fin A.nd) :
    tsupport (coefS (F.ρ i') (A.center i) (A.ε i) (A.center i') (A.ε i')) ⊆ (F.D i i').K :=
  (F.hDK i i').symm ▸ tsupport_coefS_sub hT _ _ _ _ _

include hC in
lemma gwIsoKD_cN (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) : ContDiff ℝ ∞ (bNf A i j a) :=
  gwIsoKD_contDiff_bNf hC hT i j a

include hC in
lemma gwIsoKD_sN (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    tsupport (bNf A i j a) ⊆ (F.Dn i j a).K :=
  (F.hDnK i j a).symm ▸ gwIsoKD_tsupport_bNf_sub hC hT i j a

include hC in
lemma gwIsoKD_cD (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2) :
    ContDiff ℝ ∞ (bDf A j i a (F.ρ i)) :=
  gwIsoKD_contDiff_bDf hC hT j i a (F.ρ i) (F.hρ i)

include hC in
lemma gwIsoKD_sD (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2) :
    tsupport (bDf A j i a (F.ρ i)) ⊆ (F.Dd j i a).K :=
  (F.hDdK j i a).symm ▸ gwIsoKD_tsupport_bDf_sub hC hT j i a (F.hρn i j)

end Coef

/-! ## 3. The operator on level `n` -/

section Operator

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (hC : gwIsoKD_Charts A) (hT : ChartsOnto X) (F : FormGlueN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (n : ℕ)

/-- The mean `c̄_k = (1/N) ∑_j c_{j,k}` of the neck constants. -/
def gwIsoKD_cbar (k : Fin (Module.finrank ℝ E)) : (blocks A δ h0 hmono) n →L[ℝ] ℝ :=
  (A.nn : ℝ)⁻¹ • ∑ j, neckCL δ h0 hmono n (j, k)

/-- The disc row `(i, k)` on level `n`: the disc blocks through `ρ_{i'}`, the neck blocks
through `χ_j` and the mean constant. -/
def gwIsoKD_discRow (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ i', ((F.D ik.1 i').op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (gwIsoKD_cS hT F ik.1 i')
      (gwIsoKD_sS hT F ik.1 i') (Neck.δ_nonneg δ h0 hmono n)).comp
        (secProjL δ h0 hmono n (i', ik.2)) +
  ∑ j, ∑ a, ((F.Dn ik.1 j a).op (3 + n) (Neck.δ_nonneg δ h0 hmono n)
      (gwIsoKD_cN hC hT ik.1 j a) (gwIsoKD_sN hC hT F ik.1 j a) (Neck.δ_nonneg δ h0 hmono n)).comp
        ((Neck.shH 0 (thetaN a)).comp (neckWL δ h0 hmono n (j, ik.2))) +
  ∑ j, (gwIsoKD_cbar δ h0 hmono n ik.2).smulRight
    (toHdisc (gwIsoKD_contDiff_cstD hC hT ik.1 j) (gwIsoKD_tsupport_cstD ik.1 j) (3 + n)
      (Neck.δ_nonneg δ h0 hmono n))

/-- The remainder of the neck row `(j, k)` on level `n`: the disc blocks through `ρ_i`, the
neck block through `χ_j`, and the mean constant. -/
def gwIsoKD_neckRow (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (Neck.shH (-A.s0 jk.1) 0).comp
    (∑ i, ∑ a, (Neck.shH 0 (thetaN a)).comp
      (((F.Dd jk.1 i a).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (gwIsoKD_cD hC hT F jk.1 i a)
        (gwIsoKD_sD hC hT F jk.1 i a) (Neck.δ_nonneg δ h0 hmono n)).comp
          (secProjL δ h0 hmono n (i, jk.2))) +
    (Neck.mulHL (chiN (A.s0 jk.1)) (mult_chiN (A.s0 jk.1) (3 + n))).comp
      ((Neck.shH (A.s0 jk.1) 0).comp (neckWL δ h0 hmono n jk))) -
  (gwIsoKD_cbar δ h0 hmono n jk.2).smulRight
    (toH (3 + n) (Neck.δ_nonneg δ h0 hmono n) (gwIsoKD_isTest_cstS (A.s0 jk.1)))

/-- **The gluing operator `Φ` on level `n`.** -/
def gwIsoKD_phi : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun ik => gwIsoKD_discRow hC hT F δ h0 hmono n ik).prod
    (ContinuousLinearMap.pi fun jk =>
      (gwIsoKD_cbar δ h0 hmono n jk.2).prod (gwIsoKD_neckRow hC hT F δ h0 hmono n jk))

lemma gwIsoKD_phi_disc (v : (blocks A δ h0 hmono) n) (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    (gwIsoKD_phi hC hT F δ h0 hmono n v).1 ik = gwIsoKD_discRow hC hT F δ h0 hmono n ik v := rfl

lemma gwIsoKD_phi_neck (v : (blocks A δ h0 hmono) n) (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (gwIsoKD_phi hC hT F δ h0 hmono n v).2 jk =
      (gwIsoKD_cbar δ h0 hmono n jk.2 v, gwIsoKD_neckRow hC hT F δ h0 hmono n jk v) := rfl

/-! ### Agreement with level `0` -/

variable {n}

lemma gwIsoKD_vsec (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    ValEqB n (secProjL δ h0 hmono n ik) (secProjL δ h0 hmono 0 ik) :=
  fun v => (val_blocks_toBase n v ik).symm

lemma gwIsoKD_vneck (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ValEqB n (neckWL δ h0 hmono n jk) (neckWL δ h0 hmono 0 jk) :=
  fun v => (val_neck_toBase δ h0 hmono n v jk).symm

lemma gwIsoKD_cbar_toBase (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    gwIsoKD_cbar δ h0 hmono n k v =
      gwIsoKD_cbar δ h0 hmono 0 k ((blocks A δ h0 hmono).toBase n v) := by
  simp only [gwIsoKD_cbar, smul_apply, _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (const_neck_toBase δ h0 hmono n v (j, k)).symm

lemma gwIsoKD_valEqB_disc (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    ValEqB n (gwIsoKD_discRow hC hT F δ h0 hmono n ik)
      (gwIsoKD_discRow hC hT F δ h0 hmono 0 ik) := by
  refine ((ValEqB.sum _ fun i' => ?_).add (ValEqB.sum _ fun j => ValEqB.sum _ fun a => ?_)).add
    (ValEqB.sum _ fun j => ?_)
  · exact (valEq_op _ _ _).compB (gwIsoKD_vsec δ h0 hmono _)
  · exact (valEq_op _ _ _).compB ((valEq_shH _ _).compB (gwIsoKD_vneck δ h0 hmono _))
  · exact valEqB_smulRight (gwIsoKD_cbar_toBase δ h0 hmono ik.2) (val_toHdisc_eq _ _)

lemma gwIsoKD_valEqB_neck (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ValEqB n (gwIsoKD_neckRow hC hT F δ h0 hmono n jk)
      (gwIsoKD_neckRow hC hT F δ h0 hmono 0 jk) :=
  ((valEq_shH _ _).compB ((ValEqB.sum _ fun _ => ValEqB.sum _ fun _ => (valEq_shH _ _).compB
    ((valEq_op _ _ _).compB (gwIsoKD_vsec δ h0 hmono _))).add ((valEq_mulHL _ _).compB
      ((valEq_shH _ _).compB (gwIsoKD_vneck δ h0 hmono jk))))).sub
    (valEqB_smulRight (gwIsoKD_cbar_toBase δ h0 hmono jk.2) (val_toH_eq _))

/-- **`Φ` commutes with the inclusions of the levels.** -/
theorem gwIsoKD_toBase_phi (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (gwIsoKD_phi hC hT F δ h0 hmono n v) =
      gwIsoKD_phi hC hT F δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  refine Prod.ext (funext fun ik => valCLM_injective ?_)
    (funext fun jk => Prod.ext ?_ (valCLM_injective ?_))
  · exact (val_blocks_toBase n _ ik).trans (gwIsoKD_valEqB_disc hC hT F δ h0 hmono ik v)
  · rw [const_neck_toBase]
    exact gwIsoKD_cbar_toBase δ h0 hmono jk.2 v
  · exact (val_neck_toBase δ h0 hmono n _ jk).trans (gwIsoKD_valEqB_neck hC hT F δ h0 hmono jk v)

end Operator

end GWMemoir

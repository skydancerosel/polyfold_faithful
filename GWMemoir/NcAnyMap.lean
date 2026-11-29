import GWMemoir.NcAnyBase
import GWMemoir.NcJGenMap

/-!
# The section at an arbitrary smooth almost complex structure: block map and sc-smoothness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), (4.28)
(p. 124), Propositions 4.7 (p. 102), 4.23 (2) (p. 118) and 4.25 (p. 121), on `sphere3`, `Q = E`,
`ex = +`, for an arbitrary smooth almost complex structure `J` on `E` with `Γ(w, u)` invertible
for all `w, u` (`GWMemoir.NcAnyData`), at a smooth centre `u : S² → E`.

## The block map

By `NcAnyData.Fu_decomp`, with `w = η + u`,
`f_u(η) = ½ (dw + J₀ dw j) + ½ (M₁(w, u) dw + M₂(w, u) dw j)`.  On the blocks of level `n`, with
`p_u` the blocks of `u`,

  `uFL n v = D₀(v + p_u) + ½ (M₁(v + p_u, p_u) R(v + p_u) + M₂(v + p_u, p_u) P R(v + p_u))`,

with `D₀ = linOpL J₀` (`½ (R + P_{J₀} R)`), `R = rOpL`, `P = twL`, and the multiplication
`ncAny_mulFormL` of `GWMemoir.NcAnyBlock`, whose coefficients are the compositions of several
variables of `GWMemoir.NcAnyCompC1` (the coefficients depend on all coordinates of `w(y)` and of
`u(y)`).

## Main results

* **`uF`**: the block representative of `f_u`, from `H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`
  (`fibScU`), and **`uF_rep`**: `IsFormRep (f_u(η)) (uF v)`;
* **`isScSmooth_uF`**: `f_u` is sc-smooth;
* **`prop_4_25_uF`**: Proposition 4.25 in memoir form (`A = 0`, `H` the section space);
* `prop_4_23_2_uF`: bullet (2) of Proposition 4.23.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcAnyData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcAnyData E)

/-! ## 1. The block map -/

section Blocks

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **The section at `u` on the blocks of level `n`**:
`D₀(v + p_u) + ½ (M₁(v + p_u, p_u) R(v + p_u) + M₂(v + p_u, p_u) P R(v + p_u))`. -/
def uFL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  linOpL sphere3_chartsOnto G δ h0 hmono n D.J0 (v + NcJData.Pu δ h0 hmono hus n) + (1 / 2 : ℝ) •
    (ncAny_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M1 D.M1_zero n
        (v + NcJData.Pu δ h0 hmono hus n) (NcJData.Pu δ h0 hmono hus n)
        (rOpL sphere3_chartsOnto G δ h0 hmono n (v + NcJData.Pu δ h0 hmono hus n)) +
      ncAny_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M2 D.M2_zero n
        (v + NcJData.Pu δ h0 hmono hus n) (NcJData.Pu δ h0 hmono hus n)
        (NcJData.twL δ h0 hmono n
          (rOpL sphere3_chartsOnto G δ h0 hmono n (v + NcJData.Pu δ h0 hmono hus n))))

lemma ncAny_linOpL_zero (J : E →L[ℝ] E) (v : (blocks A δ h0 hmono) 0) :
    linOpL sphere3_chartsOnto G δ h0 hmono 0 J v =
      linOp sphere3_chartsOnto G δ h0 hmono J v :=
  toBase_linOpL sphere3_chartsOnto G δ h0 hmono (isEmpty_neck_of_nodes_empty rfl A) 0 _ v

variable {η : Section E sphere3} (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η)
  {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)

include hc hr in
/-- **`uFL 0 v` represents `f_u(η)`.** -/
theorem isFormRep_uFL : IsFormRep (D.Fu u η) (D.uFL G δ h0 hmono hus 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have hc' := NcJData.ncJ_isContSection_add hus hc
  have hru : IsRep u (NcJData.Pu (A := A) δ h0 hmono hus 0) := by
    rw [NcJData.Pu_zero]; exact isRep_smoothBlocks A δ h0 hmono hus
  have hr' : IsRep (η + u) (v + NcJData.Pu δ h0 hmono hus 0) := hr.add hru
  have h1 := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc' hr' D.J0
  have hR := isFormRep_rOp rfl sphere3_chartsOnto (fun _ => rfl) G hc' hr'
  have hW := P_rep sphere3_chartsOnto (fun _ => rfl) hnn (ContinuousLinearMap.id ℝ E)
    (fun _ _ => contDiff_aP sphere3_chartsOnto _ _ _ _ _ _ _)
    (fun _ _ => tsupport_aP _ _ _ _ _ _ _) hR
  have hN1 := ncAny_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M1
    D.M1_zero hnn (fun _ => rfl) hr' hru hR
  have hN2 := ncAny_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M2
    D.M2_zero hnn (fun _ => rfl) hr' hru hW
  have h := NcJData.ncJ_rep_congr (h1.add ((hN1.add hN2).smul (1 / 2 : ℝ)))
    (D.Fu_decomp u η).symm
  unfold uFL
  rw [ncAny_linOpL_zero, NcJData.rOpL_zero]
  exact h

omit hc hr

/-- **`f_u` maps `H^{3,δ₀}_c(S², u*TQ)` into the fibre at `u`.** -/
theorem uFL_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    D.uFL G δ h0 hmono hus 0 v ∈ D.fibreSpaceU u A δ h0 hmono := by
  obtain ⟨η, hc, hr⟩ := NcJData.ncJ_rep_of_mem δ h0 hmono hv
  exact (D.formsSubU u A δ h0 hmono).le_topologicalClosure
    ((D.formsSubU_iff A δ h0 hmono _).2
      ⟨D.Fu u η, fun y => D.Fu_mem u η y, D.isFormRep_uFL G δ h0 hmono hus hc hr⟩)

/-- **Level `n` of `f_u` agrees with level `0` along the inclusions.** -/
theorem toBase_uFL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (D.uFL G δ h0 hmono hus n v) =
      D.uFL G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have hp : (blocks A δ h0 hmono).toBase n (v + NcJData.Pu δ h0 hmono hus n) =
      (blocks A δ h0 hmono).toBase n v + NcJData.Pu δ h0 hmono hus 0 := by
    rw [map_add, NcJData.toBase_Pu, NcJData.Pu_zero]
  unfold uFL
  rw [map_add ((fibreBlocks A δ h0 hmono).toBase n),
    map_smul ((fibreBlocks A δ h0 hmono).toBase n), map_add ((fibreBlocks A δ h0 hmono).toBase n),
    toBase_linOpL sphere3_chartsOnto G δ h0 hmono hnn, ← ncAny_linOpL_zero,
    ncAny_toBase_mulFormL _ _ _ _ _ _ _ hnn,
    ncAny_toBase_mulFormL _ _ _ _ _ _ _ hnn, toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn,
    ← NcJData.rOpL_zero, NcJData.toBase_twL, toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn,
    ← NcJData.rOpL_zero, hp, NcJData.toBase_Pu, ← NcJData.Pu_zero]

/-- **Every level map of `f_u` is `C^∞`.** -/
theorem contDiff_uFL (n : ℕ) : ContDiff ℝ ∞ (D.uFL G δ h0 hmono hus n) := by
  have hp : ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => v + NcJData.Pu δ h0 hmono hus n :=
    contDiff_id.add contDiff_const
  have hR := (rOpL sphere3_chartsOnto G δ h0 hmono n).contDiff.comp hp
  have h1 := ncAny_contDiff_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M1 D.M1_zero n
    hp (contDiff_const (c := NcJData.Pu δ h0 hmono hus n)) hR
  have h2 := ncAny_contDiff_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M2 D.M2_zero n
    hp (contDiff_const (c := NcJData.Pu δ h0 hmono hus n))
    ((NcJData.twL δ h0 hmono n).contDiff.comp hR)
  exact ((linOpL sphere3_chartsOnto G δ h0 hmono n D.J0).contDiff.comp hp).add
    ((h1.add h2).const_smul (1 / 2 : ℝ))

end Blocks

/-! ## 2. The map on the sc-spaces -/

section Sc

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **The block representative of `f_u`**, from `H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`. -/
def uF (x : (secSc A δ h0 hmono) 0) : (D.fibScU hus A δ h0 hmono) 0 :=
  ⟨D.uFL G δ h0 hmono hus 0 x.1, D.uFL_mem G δ h0 hmono hus x.2⟩

/-- **`uF` represents `f_u`**: `IsFormRep (f_u(η)) (D.uF v)` whenever `v` represents a
continuous section `η`. -/
theorem uF_rep {η : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η) (x : (secSc A δ h0 hmono) 0)
    (hr : IsRep η x.1) : IsFormRep (D.Fu u η) (D.uF G δ h0 hmono hus x).1 :=
  D.isFormRep_uFL G δ h0 hmono hus hc hr

/-- **`uF 0` represents `∂̄_J u`.** -/
theorem uF_zero_rep :
    IsFormRep (sphere3.dbar D.acs u) (D.uF G δ h0 hmono hus 0).1 := by
  have h := D.uF_rep G δ h0 hmono hus (η := 0) isContSection_zero 0 isRep_zero
  rwa [D.Fu_zero] at h

lemma uFL_mem_level (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    D.uFL G δ h0 hmono hus n x.1 ∈
      (fibreBlocks A δ h0 hmono).levelSub (D.fibreSpaceU u A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, D.toBase_uFL]
  exact D.uFL_mem G δ h0 hmono hus x.2

/-- `f_u` on level `n`. -/
def uFn (n : ℕ) (x : (secSc A δ h0 hmono) n) : (D.fibScU hus A δ h0 hmono) n :=
  ⟨D.uFL G δ h0 hmono hus n x.1, D.uFL_mem_level G δ h0 hmono hus n x⟩

lemma toBase_uFn (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    (D.fibScU hus A δ h0 hmono).toBase n (D.uFn G δ h0 hmono hus n x) =
      D.uF G δ h0 hmono hus ((secSc A δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  rw [D.fibScU_coe_toBase]
  change (fibreBlocks A δ h0 hmono).toBase n (D.uFL G δ h0 hmono hus n x.1) =
    D.uFL G δ h0 hmono hus 0 ((secSc A δ h0 hmono).toBase n x).1
  rw [D.toBase_uFL, secSc_coe_toBase]

lemma levelMap_eq_uF (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    levelMap (D.uF G δ h0 hmono hus) n x = D.uFn G δ h0 hmono hus n x :=
  levelMap_eq_of_toBase_eq (D.toBase_uFn G δ h0 hmono hus n x)

/-- **`f_u` maps level `m` to level `m`**: sections of class `(3+m, δ_m)` to forms of class
`(2+m, δ_m)`. -/
theorem mapsTo_level_uF (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    D.uF G δ h0 hmono hus ((secSc A δ h0 hmono).toBase m x) ∈
      range ((D.fibScU hus A δ h0 hmono).toBase m) :=
  ⟨D.uFn G δ h0 hmono hus m x, D.toBase_uFn G δ h0 hmono hus m x⟩

theorem contDiff_uFn (n : ℕ) : ContDiff ℝ ∞ (D.uFn G δ h0 hmono hus n) := by
  have : CompleteSpace ((fibreBlocks A δ h0 hmono).levelSub
      (D.fibreSpaceU u A δ h0 hmono) n) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (D.isClosed_fibreSpaceU A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((fibreBlocks A δ h0 hmono).levelSub (D.fibreSpaceU u A δ h0 hmono) n).subtypeₗᵢ ?_
  exact (D.contDiff_uFL G δ h0 hmono hus n).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **Every level map of `f_u` is `C^∞`.** -/
theorem contDiff_levelMap_uF (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (D.uF G δ h0 hmono hus) m) := by
  rw [funext (D.levelMap_eq_uF G δ h0 hmono hus m)]
  exact D.contDiff_uFn G δ h0 hmono hus m

/-- **`f_u` is sc-smooth** at every smooth centre `u`, for every smooth `J` with `Γ` invertible
(Proposition 1.2.4 of the book). -/
theorem isScSmooth_uF : IsScSmooth univ (D.uF G δ h0 hmono hus) :=
  ncMap_isScSmooth_of (D.mapsTo_level_uF G δ h0 hmono hus)
    (D.contDiff_levelMap_uF G δ h0 hmono hus)

/-- The level derivatives of `f_u` are the derivatives of its level maps. -/
theorem levelDeriv_eq_uF (m : ℕ) (x : (secSc A δ h0 hmono) (m + 1)) :
    levelDeriv (scDeriv univ (D.uF G δ h0 hmono hus)) m x =
      fderiv ℝ (levelMap (D.uF G δ h0 hmono hus) m) ((secSc A δ h0 hmono).incl m x) :=
  ncMap_levelDeriv_of (D.mapsTo_level_uF G δ h0 hmono hus)
    (D.contDiff_levelMap_uF G δ h0 hmono hus) m x

/-- **Memoir Proposition 4.25, p. 121, at an arbitrary smooth centre `u`, for an arbitrary smooth
`J` with `Γ` invertible** (`A = 0`, `H` the section space). -/
theorem prop_4_25_uF : Prop_4_25 univ (D.uF G δ h0 hmono hus) ⊥ ⊤ := by
  have h := ncMap_prop_4_25_shift (secSc A δ h0 hmono).smooth.zero_mem
    (D.mapsTo_level_uF G δ h0 hmono hus) (D.contDiff_levelMap_uF G δ h0 hmono hus)
  have e : ncMap_shift (D.uF G δ h0 hmono hus) 0 = D.uF G δ h0 hmono hus :=
    funext fun x => by simp only [ncMap_shift, add_zero]
  rwa [e] at h

/-- Bullet (2) of Proposition 4.23 at the centre `u`: `η ↦ f_u(η)` is `C¹` on every level (indeed
`C^∞`). -/
theorem prop_4_23_2_uF : ∀ m : ℕ, ∃ r > 0, ∀ a : (secSc A δ h0 hmono) m,
    (secSc A δ h0 hmono).toBase m a ∈ (⊥ : Submodule ℝ ((secSc A δ h0 hmono) 0)) →
    ‖(secSc A δ h0 hmono).toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : (secSc A δ h0 hmono).levelSub ⊤ m =>
      levelMap (D.uF G δ h0 hmono hus) m (a + η))
      {η | a + (η : (secSc A δ h0 hmono) m) ∈ (secSc A δ h0 hmono).lvlSet univ m} := by
  intro m
  refine ⟨1, one_pos, fun a _ _ => ?_⟩
  exact (((D.contDiff_levelMap_uF G δ h0 hmono hus m).comp (contDiff_const.add
    ((secSc A δ h0 hmono).levelSub ⊤ m).subtypeL.contDiff)).of_le (by simp)).contDiffOn

end Sc

end NcAnyData

end GWMemoir

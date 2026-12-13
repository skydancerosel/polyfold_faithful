import GWMemoir.NTTreeFD
import GWMemoir.GlueFilled

/-!
# The gluing at a node pair on any nodal surface: the part local to the two necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6) (pp. 103–104),
(4.18) (p. 116), at the constant map.  The lemmas of the twoSpheres gluing family
(`GWMemoir.GlueFilledFibre`, `GWMemoir.GlueFilledOps`, `GWMemoir.GlueFilledK`) that only use the
two necks `jx ≠ jy` of a node, restated for the operators `ntKL` (`K_a`) and `ntThL` (`1 - π̂_a`)
of `GWMemoir.NTNodeMod` on the blocks of any nodal surface `X`.

The twoSpheres proofs are typed on `SectionAtlas twoSpheres`; their arguments use only the neck
blocks `jx`, `jy`, so they are repeated here with `X` in place of `twoSpheres`.  The only input
from the discs, the far support lemma (`mem_fibreSpace_of_isFar`), is proved on `X` from
`NTGlueCharts` and `ChartsOnto X` through the operator `Φ` of `GWMemoir.GwIsoFormDenseCoef`
(built under `gwIsoKD_Charts`, which follows from `NTGlueCharts`, `ntGwIsoCharts_of_ntGlue`).

## Contents

* `ntFarBound A σ`, `ntExists_farBound`: a far bound exists under `NTGlueCharts` and
  `ChartsOnto X` (twoSpheres: `FarBound`, `exists_farBound` under `GlueCharts`).
* `ntIsFar σ y`: tuples carried by `s > σ` in the polar coordinates of the necks.
* `ntPhi_of_isFar`, **`ntMem_fibreSpace_of_isFar`**: such a tuple lies in the fibre.
* `ntToBase_ntKL`, **`ntIsFar_ntKL`**: `K_a` agrees with level `0` along the inclusions and is
  carried by `|s - R/2| ≤ 2`, hence by `s > σ` once `σ + 2 < R/2 + s₀`.
* **`ntThL_idem`**, `ntToBase_ntThL`, **`ntIsFar_ntThL`**: the same for `1 - π̂_a`, an idempotent.
* On `twoSpheres`: `ntFarBound_eq_farBound`, `ntIsFar_eq_isFar` (by `rfl`), and
  `ntExists_farBound_twoSpheres`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 multβ IsCutoff shH reflH mulHL trH Van van_shH van_reflH kq)

/-! ## 1. The far bound and the far support lemma on any nodal surface -/

section Far

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

variable (A) in
/-- **The far part of the necks**: `σ` lies beyond `s₀ + 1` in every neck and beyond the polar
coordinate `-log|w|/2π` of every point of the compact pieces `KDn` of the closed discs read in
the necks. -/
def ntFarBound (σ : ℝ) : Prop :=
  (∀ j, A.s0 j + 1 ≤ σ) ∧
    ∀ i j a, ∀ p ∈ KDn A i j a, -Real.log ‖wN A i j p‖ / (2 * Real.pi) ≤ σ

lemma ntFarBound.mono {σ σ' : ℝ} (h : ntFarBound A σ) (hσ : σ ≤ σ') : ntFarBound A σ' :=
  ⟨fun j => (h.1 j).trans hσ, fun i j a p hp => (h.2 i j a p hp).trans hσ⟩

/-- **A far bound exists** on an atlas with `NTGlueCharts` of a nodal surface with charts onto
`ℝ²`: the closed discs avoid the nodal points and `KDn` is compact. -/
theorem ntExists_farBound (hX : ChartsOnto X) (H : NTGlueCharts A) : ∃ σ, ntFarBound A σ := by
  have hb : ∀ i j a, BddAbove ((fun p => -Real.log ‖wN A i j p‖ / (2 * Real.pi)) ''
      KDn A i j a) := by
    intro i j a
    refine (NTGlue.isCompact_KDn H hX i j a).bddAbove_image ?_
    have hsub : KDn A i j a ⊆ X.discPt (A.center i) (A.ε i) ⁻¹' (A.hol j).source := fun p hp =>
      zSet_sub (H.target j) (tsupport_chiSN_sub (H.smooth_symm j).continuous hp.2.1)
    have hw := (continuousOn_wN hX i j).mono hsub
    exact ((hw.norm.log fun p hp =>
      norm_ne_zero_iff.2 (NTGlue.wN_ne_zero H hX hp.1 (hsub hp))).neg.div_const _)
  choose B hB using hb
  refine ⟨(∑ i, ∑ j, ∑ a, |B i j a|) + ∑ j, |A.s0 j| + 1, fun j => ?_, fun i j a p hp => ?_⟩
  · have h1 : A.s0 j ≤ ∑ j, |A.s0 j| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    have h2 : 0 ≤ ∑ i, ∑ j, ∑ a, |B i j a| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        abs_nonneg _
    linarith
  · have h1 : -Real.log ‖wN A i j p‖ / (2 * Real.pi) ≤ B i j a := hB i j a ⟨p, hp, rfl⟩
    have h2 : B i j a ≤ ∑ i, ∑ j, ∑ a, |B i j a| := by
      refine (le_abs_self _).trans ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ∑ a, |B i j a|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ a, |B i j a|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun a => |B i j a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    have h3 : 0 ≤ ∑ j, |A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A tuple of blocks **carried by the far part of the necks**: no disc blocks, and neck blocks
vanishing on `s ≤ σ`. -/
def ntIsFar (σ : ℝ) (y : (fibreBlocks A δ h0 hmono) 0) : Prop :=
  y.1 = 0 ∧ ∀ jk, Neck.Van (Iic σ) (H.val (y.2 jk))

lemma ntFBlock_of_fst_zero {T : Type} [Fintype T] (D : Ix A → T → ChartChange)
    (a : Ix A → T → ℝ × ℝ → ℝ) (hc : ∀ o t, ContDiff ℝ ∞ (a o t))
    (hs : ∀ o t, tsupport (a o t) ⊆ (D o t).K) (src : Ix A → T → Ix A) (n : ℕ) (o : Ix A)
    {y : (fibreBlocks A δ h0 hmono) n} (hy : y.1 = 0) :
    fBlock δ h0 hmono D a hc hs src n o y = 0 := by
  rw [fBlock, sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  exact comp_proj_fst_of_fst_zero hy _ _

/-- **`Φ` is the identity on the tuples carried by the far part of the necks.** -/
theorem ntPhi_of_isFar (hX : ChartsOnto X) (hC : gwIsoKD_Charts A) (F : FormGlueN A)
    (J₀ : E →L[ℝ] E) {σ : ℝ} (hσ : ntFarBound A σ) {y : (fibreBlocks A δ h0 hmono) 0}
    (hy : ntIsFar σ y) : gwIsoFD_phi hX hC F J₀ δ h0 hmono y = y := by
  have hglue : gwIsoFD_glue hX hC F J₀ δ h0 hmono y = y := by
    refine Prod.ext (funext fun o => ?_) (funext fun jk => ?_)
    · change gwIsoFD_discOut hX hC F J₀ δ h0 hmono o y = y.1 o
      rw [hy.1]
      simp only [gwIsoFD_discOut, add_apply, sum_apply,
        ContinuousLinearMap.comp_apply]
      rw [ntFBlock_of_fst_zero _ _ _ _ _ _ _ hy.1, zero_add]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun l _ => ?_
      refine op_shH_eq_zero _ _ _ _ (fun p hp => ?_) (hy.2 (j, l))
      rw [F.hDnK] at hp
      rw [F.hDnψ _ _ _ p (by rw [F.hDnK]; exact hp), gwIsoKD_fDn_fst hC, lamN]
      have := hσ.2 o.1 j a p hp
      linarith
    · change gwIsoFD_neckOut hX hC F J₀ δ h0 hmono jk y = y.2 jk
      simp only [gwIsoFD_neckOut, add_apply, sum_apply]
      rw [Finset.sum_eq_zero, add_zero]
      · exact mulHL_chiN_eq (hσ.1 jk.1) (hy.2 jk)
      refine fun i _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ =>
        Finset.sum_eq_zero fun l _ => ?_
      rw [ContinuousLinearMap.comp_apply]
      exact (congrArg (Neck.shH 0 (thetaN a)) (comp_proj_fst_of_fst_zero hy.1 _ _)).trans
        (map_zero _)
  have hP : (projPN hX J₀ δ h0 hmono y).1 = 0 := by
    funext o
    exact ntFBlock_of_fst_zero _ _ _ _ _ _ _ hy.1
  refine Prod.ext ?_ ?_
  · change ((1 / 2 : ℝ) • (gwIsoFD_glue hX hC F J₀ δ h0 hmono y +
      projPN hX J₀ δ h0 hmono (gwIsoFD_glue hX hC F J₀ δ h0 hmono y))).1 = y.1
    rw [hglue]
    change (1 / 2 : ℝ) • (y.1 + (projPN hX J₀ δ h0 hmono y).1) = y.1
    rw [hP, hy.1, add_zero, smul_zero]
  · change (gwIsoFD_glue hX hC F J₀ δ h0 hmono y).2 = y.2
    rw [hglue]

/-- **The far support lemma on any nodal surface**: on an atlas with `NTGlueCharts` of a nodal
surface with charts onto `ℝ²`, a tuple carried by the far part of the necks lies in the fibre. -/
theorem ntMem_fibreSpace_of_isFar (J : AlmostComplexStructure E Q) (hX : ChartsOnto X)
    (H : NTGlueCharts A) {σ : ℝ} (hσ : ntFarBound A σ) {y : (fibreBlocks A δ h0 hmono) 0}
    (hy : ntIsFar σ y) : y ∈ fibreSpace J A δ h0 hmono := by
  have hC := ntGwIsoCharts_of_ntGlue H
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue hC hX
  rw [← ntPhi_of_isFar hX hC F (J.J q) hσ hy]
  exact gwIsoFD_phi_mem δ h0 hmono hX hC J F y

end Far

/-! ## 2. `K_a` at a node pair: level compatibility and far support -/

section Kernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {R ϑ : ℝ} {jx jy : Fin A.nn} {n : ℕ}

lemma ntKL_x (v : (blocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    (ntKL δ h0 hmono hβ R ϑ jx jy n v).2 (jx, k) =
      shH (A.s0 jx) 0 (ntCast δ h0 hmono n (ntKP δ h0 hmono hβ R ϑ jx jy n k v)) := by
  change ntKBlk δ h0 hmono hβ R ϑ jx jy n (jx, k) v = _
  rw [ntKBlk, if_pos rfl]; rfl

lemma ntKL_y (hxy : jx ≠ jy) (v : (blocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    (ntKL δ h0 hmono hβ R ϑ jx jy n v).2 (jy, k) =
      -reflH (R + A.s0 jy) ϑ (ntCast δ h0 hmono n (ntKN δ h0 hmono hβ R ϑ jx jy n k v)) := by
  change ntKBlk δ h0 hmono hβ R ϑ jx jy n (jy, k) v = _
  rw [ntKBlk, if_neg (Ne.symm hxy), if_pos rfl]; rfl

lemma ntValEqB_ntWP (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntWP δ h0 hmono jx n k) (ntWP δ h0 hmono jx 0 k) :=
  fun v => (val_neck_toBase δ h0 hmono n v (jx, k)).symm

lemma ntValEqB_ntWN (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntWN δ h0 hmono R ϑ jy n k) (ntWN δ h0 hmono R ϑ jy 0 k) :=
  (valEq_reflH _ _).compB fun v => (val_neck_toBase δ h0 hmono n v (jy, k)).symm

lemma ntWC_toBase (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntWC δ h0 hmono R ϑ jx jy n k v =
      ntWC δ h0 hmono R ϑ jx jy 0 k ((blocks A δ h0 hmono).toBase n v) := by
  change (1 / 2 : ℝ) • (trH (Neck.hm3 n) (R / 2) (ntWP δ h0 hmono jx n k v) +
      trH (Neck.hm3 n) (R / 2) (ntWN δ h0 hmono R ϑ jy n k v)) =
    (1 / 2 : ℝ) • (trH (Neck.hm3 0) (R / 2) (ntWP δ h0 hmono jx 0 k _) +
      trH (Neck.hm3 0) (R / 2) (ntWN δ h0 hmono R ϑ jy 0 k _))
  rw [Neck.trH_eq_of_val (Neck.hm3 n) (Neck.hm3 0) (R / 2) (ntValEqB_ntWP k v),
    Neck.trH_eq_of_val (Neck.hm3 n) (Neck.hm3 0) (R / 2) (ntValEqB_ntWN k v)]

lemma ntValEqB_ntKP (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntKP δ h0 hmono hβ R ϑ jx jy n k) (ntKP δ h0 hmono hβ R ϑ jx jy 0 k) :=
  (((valEq_mulHW _ _ _).compB (ntValEqB_ntWP k)).add
    ((valEq_mulHW _ _ _).compB (ntValEqB_ntWN k))).add
    (valEqB_smulRight (ntWC_toBase k) (val_toH_eq _))

lemma ntValEqB_ntKN (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntKN δ h0 hmono hβ R ϑ jx jy n k) (ntKN δ h0 hmono hβ R ϑ jx jy 0 k) :=
  (((valEq_mulHW _ _ _).compB (ntValEqB_ntWP k)).add
    ((valEq_mulHW _ _ _).compB (ntValEqB_ntWN k))).add
    (valEqB_smulRight (ntWC_toBase k) (val_toH_eq _))

/-- `K_a` on level `n` agrees with `K_a` on level `0` along the inclusions. -/
theorem ntToBase_ntKL (hxy : jx ≠ jy) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (ntKL δ h0 hmono hβ R ϑ jx jy n v) =
      (fibreBlocks A δ h0 hmono).toBase 1
        (ntKL δ h0 hmono hβ R ϑ jx jy 0 ((blocks A δ h0 hmono).toBase n v)) := by
  refine fibre_ext_val δ h0 hmono (fun o => ?_) (fun ⟨j, k⟩ => ?_)
  · rw [fibre_toBase_fst, fibre_toBase_fst]
    exact (map_zero (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)))).trans
      (map_zero (valCLM (2 + 1) (Neck.δ_nonneg δ h0 hmono 1))).symm
  rw [val_fibreNeck_toBase, val_fibreNeck_toBase]
  by_cases hx : j = jx
  · subst hx
    rw [ntKL_x, ntKL_x]
    exact valEq_shH _ _ _ _ (ntValEqB_ntKP k v)
  by_cases hy : j = jy
  · subst hy
    rw [ntKL_y hxy, ntKL_y hxy]
    change valCLM _ _ (-_) = valCLM _ _ (-_)
    rw [map_neg, map_neg]
    exact congrArg Neg.neg (valEq_reflH (R + A.s0 j) ϑ
      (ntCast δ h0 hmono n (ntKN δ h0 hmono hβ R ϑ jx j n k v))
      (ntCast δ h0 hmono 0 (ntKN δ h0 hmono hβ R ϑ jx j 0 k ((blocks A δ h0 hmono).toBase n v)))
      (ntValEqB_ntKN k v))
  · rw [ntKL_other hx hy, ntKL_other hx hy]
    exact (map_zero (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)))).trans
      (map_zero (valCLM (2 + 1) (Neck.δ_nonneg δ h0 hmono 1))).symm

lemma ntKP_apply (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntKP δ h0 hmono hβ R ϑ jx jy n k v =
      ntMulW δ h0 hmono hβ R n Neck.kG1 Neck.contDiff_kG1 (ntWP δ h0 hmono jx n k v) +
        ntMulW δ h0 hmono hβ R n Neck.kG2 Neck.contDiff_kG2 (ntWN δ h0 hmono R ϑ jy n k v) +
        ntWC δ h0 hmono R ϑ jx jy n k v • ntTestW δ h0 hmono hβ R n F4 Neck.contDiff_F4 := rfl

lemma ntKN_apply (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntKN δ h0 hmono hβ R ϑ jx jy n k v =
      ntMulW δ h0 hmono hβ R n Neck.kG4 Neck.contDiff_kG4 (ntWP δ h0 hmono jx n k v) +
        ntMulW δ h0 hmono hβ R n Neck.kG1 Neck.contDiff_kG1 (ntWN δ h0 hmono R ϑ jy n k v) +
        ntWC δ h0 hmono R ϑ jx jy n k v • ntTestW δ h0 hmono hβ R n Neck.kG6 Neck.contDiff_kG6 :=
  rfl

lemma ntVan_ntKP (v : (blocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    Van (Iio (R / 2 - 2)) (valCLM _ _ (ntKP δ h0 hmono hβ R ϑ jx jy n k v)) := by
  have hz : ∀ F : ℝ → ℝ, ∀ s ∈ Iio (R / 2 - 2), kq β R F s = 0 := fun F s hs =>
    Neck.kq_eq_zero hβ fun h => by simp only [mem_Iio] at hs; linarith [h.1]
  rw [ntKP_apply, map_add, map_add, map_smul]
  exact Neck.van_add (Neck.van_add (van_mulHW _ _ (hz _) _) (van_mulHW _ _ (hz _) _))
    (Neck.van_smul _ (van_toH_s _ (hz _)))

lemma ntVan_ntKN (v : (blocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    Van (Ioi (R / 2 + 2)) (valCLM _ _ (ntKN δ h0 hmono hβ R ϑ jx jy n k v)) := by
  have hz : ∀ F : ℝ → ℝ, ∀ s ∈ Ioi (R / 2 + 2), kq β R F s = 0 := fun F s hs =>
    Neck.kq_eq_zero hβ fun h => by simp only [mem_Ioi] at hs; linarith [h.2]
  rw [ntKN_apply, map_add, map_add, map_smul]
  exact Neck.van_add (Neck.van_add (van_mulHW _ _ (hz _) _) (van_mulHW _ _ (hz _) _))
    (Neck.van_smul _ (van_toH_s _ (hz _)))

/-- **`K_a` is carried by the far part of the necks** once `σ + 2 < R/2 + s₀` in every neck. -/
theorem ntIsFar_ntKL (hxy : jx ≠ jy) {σ : ℝ} (hσ : ∀ j, σ + 2 < R / 2 + A.s0 j)
    (v : (blocks A δ h0 hmono) 0) :
    ntIsFar σ ((fibreBlocks A δ h0 hmono).toBase 1 (ntKL δ h0 hmono hβ R ϑ jx jy 0 v)) := by
  refine ⟨funext fun o => valCLM_injective ?_, fun ⟨j, k⟩ => ?_⟩
  · exact (fibre_toBase_fst (δ := δ) (h0 := h0) (hmono := hmono) (n := 1) _ o).trans
      ((map_zero (valCLM (2 + 1) (Neck.δ_nonneg δ h0 hmono 1))).trans
        (map_zero (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0))).symm)
  change Van _ (H.val (((fibreBlocks A δ h0 hmono).toBase 1 _).2 (j, k)))
  rw [val_fibreNeck_toBase]
  by_cases hx : j = jx
  · subst hx
    rw [ntKL_x]
    have h1 : Van (Iio (R / 2 - 2)) (valCLM _ _ (ntCast δ h0 hmono 0
        (ntKP δ h0 hmono hβ R ϑ j jy 0 k v))) := ntVan_ntKP v k
    exact van_shH h1 _ 0 fun s hs => by
      simp only [mem_Iic] at hs; simp only [mem_Iio]; linarith [hσ j]
  by_cases hy : j = jy
  · subst hy
    rw [ntKL_y hxy]
    have h1 : Van (Ioi (R / 2 + 2)) (valCLM _ _ (ntCast δ h0 hmono 0
        (ntKN δ h0 hmono hβ R ϑ jx j 0 k v))) := ntVan_ntKN v k
    change Van _ (valCLM _ _ (-_))
    rw [map_neg]
    exact Neck.van_neg (van_reflH h1 _ _ fun s hs => by
      simp only [mem_Iic] at hs; simp only [mem_Ioi]; linarith [hσ j])
  · rw [ntKL_other hx hy]
    change Van _ (valCLM (2 + (0 + 1)) (Neck.δ_nonneg δ h0 hmono (0 + 1)) 0)
    rw [map_zero]
    exact Neck.van_zero _

end Kernel

/-! ## 3. `1 - π̂_a` at a node pair: idempotent, level compatibility, far support -/

section Theta

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {R ϑ : ℝ} {jx jy : Fin A.nn} {n : ℕ}

lemma ntValEqF_neg {k l : ℕ} {d e : ℝ} {hd : 0 ≤ d} {he : 0 ≤ e}
    {T : (fibreBlocks A δ h0 hmono) n →L[ℝ] H k hd}
    {T0 : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] H l he} (h : ValEqF n T T0) :
    ValEqF n (-T) (-T0) := fun v => by
  rw [neg_apply, neg_apply, map_neg, map_neg, h v]

lemma ntThL_x (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    (ntThL δ h0 hmono hβ R ϑ jx jy n y).2 (jx, k) =
      shH (A.s0 jx) 0 (ntTP δ h0 hmono hβ R ϑ jx jy n k y) := by
  change ntThBlk δ h0 hmono hβ R ϑ jx jy n (jx, k) y = _
  rw [ntThBlk, if_pos rfl]; rfl

lemma ntThL_y (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    (ntThL δ h0 hmono hβ R ϑ jx jy n y).2 (jy, k) =
      -reflH (R + A.s0 jy) ϑ (ntTN δ h0 hmono hβ R ϑ jx jy n k y) := by
  change ntThBlk δ h0 hmono hβ R ϑ jx jy n (jy, k) y = _
  rw [ntThBlk, if_neg (Ne.symm hxy), if_pos rfl]; rfl

lemma ntGP_ntThL (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    ntGP δ h0 hmono jx n k (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntTP δ h0 hmono hβ R ϑ jx jy n k y := by
  change shH (-A.s0 jx) 0 ((ntThL δ h0 hmono hβ R ϑ jx jy n y).2 (jx, k)) = _
  rw [ntThL_x]
  have := Neck.shH_shH (m := 2 + n) (hδ := Neck.δ_nonneg δ h0 hmono n) (A.s0 jx) 0
    (ntTP δ h0 hmono hβ R ϑ jx jy n k y)
  rwa [neg_zero] at this

lemma ntGN_ntThL (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) :
    ntGN δ h0 hmono R ϑ jy n k (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntTN δ h0 hmono hβ R ϑ jx jy n k y := by
  change -reflH (R + A.s0 jy) ϑ ((ntThL δ h0 hmono hβ R ϑ jx jy n y).2 (jy, k)) = _
  rw [ntThL_y hxy, map_neg, neg_neg, Neck.reflH_reflH]

/-- **`1 - π̂_a` is idempotent** at every node pair of every nodal surface. -/
theorem ntThL_idem (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n) :
    ntThL δ h0 hmono hβ R ϑ jx jy n (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntThL δ h0 hmono hβ R ϑ jx jy n y := by
  have hP : ∀ k, ntTP δ h0 hmono hβ R ϑ jx jy n k (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntTP δ h0 hmono hβ R ϑ jx jy n k y := fun k => by
    change mulHL _ _ (ntGP δ h0 hmono jx n k _) + mulHL _ _ (ntGN δ h0 hmono R ϑ jy n k _) = _
    rw [ntGP_ntThL, ntGN_ntThL hxy]
    exact Neck.comb22 _ _ _ _ _ _ _ _ (fun s => (Neck.hatG_idem _).1.1)
      (fun s => (Neck.hatG_idem _).1.2) _ _
  have hN : ∀ k, ntTN δ h0 hmono hβ R ϑ jx jy n k (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntTN δ h0 hmono hβ R ϑ jx jy n k y := fun k => by
    change mulHL _ _ (ntGP δ h0 hmono jx n k _) + mulHL _ _ (ntGN δ h0 hmono R ϑ jy n k _) = _
    rw [ntGP_ntThL, ntGN_ntThL hxy]
    exact Neck.comb22 _ _ _ _ _ _ _ _ (fun s => (Neck.hatG_idem _).2.1)
      (fun s => (Neck.hatG_idem _).2.2) _ _
  refine Prod.ext rfl (funext fun ⟨j, k⟩ => ?_)
  by_cases hx : j = jx
  · subst hx
    rw [ntThL_x, ntThL_x, hP]
  by_cases hy : j = jy
  · subst hy
    rw [ntThL_y hxy, ntThL_y hxy, hN]
  · rw [ntThL_other hx hy, ntThL_other hx hy]

lemma ntValEqF_ntFibNeck (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ValEqF n (ntFibNeck δ h0 hmono n jk) (ntFibNeck δ h0 hmono 0 jk) :=
  fun v => (val_fibreNeck_toBase δ h0 hmono n v jk).symm

lemma ntValEqF_ntTP (k : Fin (Module.finrank ℝ E)) :
    ValEqF n (ntTP δ h0 hmono hβ R ϑ jx jy n k) (ntTP δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compF ((valEq_shH _ _).compF (ntValEqF_ntFibNeck _))).add
    ((valEq_mulHL _ _).compF (ntValEqF_neg ((valEq_reflH _ _).compF (ntValEqF_ntFibNeck _))))

lemma ntValEqF_ntTN (k : Fin (Module.finrank ℝ E)) :
    ValEqF n (ntTN δ h0 hmono hβ R ϑ jx jy n k) (ntTN δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compF ((valEq_shH _ _).compF (ntValEqF_ntFibNeck _))).add
    ((valEq_mulHL _ _).compF (ntValEqF_neg ((valEq_reflH _ _).compF (ntValEqF_ntFibNeck _))))

/-- `1 - π̂_a` on level `n` agrees with level `0` along the inclusions. -/
theorem ntToBase_ntThL (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntThL δ h0 hmono hβ R ϑ jx jy 0 ((fibreBlocks A δ h0 hmono).toBase n y) := by
  refine fibre_ext_val δ h0 hmono (fun o => ?_) (fun ⟨j, k⟩ => ?_)
  · rw [fibre_toBase_fst]
    exact (map_zero (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n))).trans
      (map_zero (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0))).symm
  rw [val_fibreNeck_toBase]
  by_cases hx : j = jx
  · subst hx
    rw [ntThL_x, ntThL_x]
    exact valEq_shH _ _ _ _ (ntValEqF_ntTP k y)
  by_cases hy : j = jy
  · subst hy
    rw [ntThL_y hxy, ntThL_y hxy]
    exact (ntValEqF_neg ((valEq_reflH _ _).compF (ntValEqF_ntTN k))) y
  · rw [ntThL_other hx hy, ntThL_other hx hy]
    exact (map_zero (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n))).trans
      (map_zero (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0))).symm

lemma ntVan_ntTP (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    Van (Iic (R / 2 - 1)) (valCLM _ _ (ntTP δ h0 hmono hβ R ϑ jx jy n k y)) :=
  Neck.van_of_ae (Neck.val_mulHL_add _ _ (ntGP δ h0 hmono jx n k y)
    (ntGN δ h0 hmono R ϑ jy n k y))
    fun x hx => by
      simp only [Neck.hatG1, Neck.hatG2, Neck.βa_one hβ (show x.1 ≤ R / 2 - 1 from hx),
        Neck.F4_one]
      ring

lemma ntVan_ntTN (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    Van (Ici (R / 2 + 1)) (valCLM _ _ (ntTN δ h0 hmono hβ R ϑ jx jy n k y)) :=
  Neck.van_of_ae (Neck.val_mulHL_add _ _ (ntGP δ h0 hmono jx n k y)
    (ntGN δ h0 hmono R ϑ jy n k y))
    fun x hx => by
      simp only [Neck.hatG3, Neck.hatG4, Neck.βa_zero hβ (show R / 2 + 1 ≤ x.1 from hx),
        Neck.F3_zero]
      ring

/-- **`1 - π̂_a` is carried by the far part of the necks** once `σ + 2 < R/2 + s₀`. -/
theorem ntIsFar_ntThL (hxy : jx ≠ jy) {σ : ℝ} (hσ : ∀ j, σ + 2 < R / 2 + A.s0 j)
    (y : (fibreBlocks A δ h0 hmono) 0) : ntIsFar σ (ntThL δ h0 hmono hβ R ϑ jx jy 0 y) := by
  refine ⟨rfl, fun ⟨j, k⟩ => ?_⟩
  by_cases hx : j = jx
  · subst hx
    rw [ntThL_x]
    exact van_shH (ntVan_ntTP y k) _ 0 fun s hs => by
      simp only [mem_Iic] at hs ⊢; linarith [hσ j]
  by_cases hy : j = jy
  · subst hy
    rw [ntThL_y hxy]
    change Van _ (valCLM _ _ (-_))
    rw [map_neg]
    exact Neck.van_neg (van_reflH (ntVan_ntTN y k) _ _ fun s hs => by
      simp only [mem_Iic] at hs; simp only [mem_Ici]; linarith [hσ j])
  · rw [ntThL_other hx hy]
    change Van _ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) 0)
    rw [map_zero]
    exact Neck.van_zero _

end Theta

/-! ## 4. On `twoSpheres` -/

section Two

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))

theorem ntFarBound_eq_farBound : ntFarBound A = FarBound A := rfl

theorem ntIsFar_eq_isFar (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ntIsFar (A := A) (δ := δ) (h0 := h0) (hmono := hmono) = IsFar := rfl

/-- On `twoSpheres`, `GlueCharts` gives a far bound through `NTGlueCharts`. -/
theorem ntExists_farBound_twoSpheres (hG : GlueCharts A) : ∃ σ, FarBound A σ :=
  ntExists_farBound twoSpheres_chartsOnto hG.ntGlue

end Two

end GWMemoir

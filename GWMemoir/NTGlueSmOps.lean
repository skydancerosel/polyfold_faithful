import GWMemoir.GlueKScSmoothMain
import GWMemoir.NTTreeCR

/-!
# The gluing at a node pair on any nodal surface: far support, the node pair, the reinsertion

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6) (pp. 103–104),
(4.18) (p. 116), Theorem 2.50 (p. 52), at a constant map `u ≡ q` from a nodal surface `Xs`.

The operators `K_a = ntKL` and `1 - π̂_a = ntThL` at a node pair of necks `(jx, jy)` are those of
`GWMemoir.NTNodeMod` §3.  This file carries over to any `Xs` the statements of
`GWMemoir.GlueFilledK`, `GWMemoir.GlueFilledOps`, `GWMemoir.GlueEquations` §3 and
`GWMemoir.GlueThetaReduction` §2–3 on them; the proofs are those of `twoSpheres`, whose surface
enters only through the type of the blocks.

* `ntSmIsFar σ y`: the tuple `y` has no disc blocks and neck blocks vanishing on `s ≤ σ`.
* **`NTSmNode J A δ h0 hmono`**: the data at the node pair that `GlueCharts` provides on
  `twoSpheres`: density of the smooth sections and forms, and a far bound `σ ≥ s₀ + 1` such that
  every tuple carried by `s ≥ σ` lies in the fibre (`mem_fibreSpace_of_isFar` on `twoSpheres`).
* `ntSmA0 P = glSmall (2 (σ + ∑|s₀| + 3))`, `ntSmSmall P a` (`0 < |a| < a₀`) and
  `ntSmA0_spec`: for `0 < |a| < a₀` the gluing happens beyond `σ`.
* `ntSmNodePairE`, `ntSmNodePairF`: the node pair of a section and of a form at `(jx, jy)`.
* The lemmas on `ntKL` (`ntSmToBase_glKL`, `ntSmIsFar_glKL`, `ntSmGlHat_K`, …), on `ntThL`
  (`ntSmGlTheta_idem`, `ntSmToBase_glTheta`, `ntSmIsFar_glTheta`, …), `ntSmPhiHat_nodePairF`, the
  reinsertion `ntSmGlReins` and `ntSmSum_glReins_nodePairF`, `ntSmNodePairF_glTheta`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 multβ IsCutoff shH reflH mulHL trH Van van_shH van_reflH van_mulHL kq dβa
  glLength glTwist stdCutoff isCutoff_stdCutoff)

/-! ## 1. The far part of the necks and the data at a node pair -/

section Data

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX} {q : Q}
  (A : SectionAtlas (E := E) Xs (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable {A δ h0 hmono} in
/-- A tuple of blocks **carried by the far part of the necks**: no disc blocks, and neck blocks
vanishing on `s ≤ σ`. -/
def ntSmIsFar (σ : ℝ) (y : (fibreBlocks A δ h0 hmono) 0) : Prop :=
  y.1 = 0 ∧ ∀ jk, Neck.Van (Iic σ) (H.val (y.2 jk))

variable {J} in
/-- **A node pair**: two distinct necks of the atlas. -/
structure NTSmPair where
  /-- the neck of the first end -/
  jx : Fin A.nn
  /-- the neck of the second end -/
  jy : Fin A.nn
  hxy : jx ≠ jy

/-- **The data of the gluing at a node pair** `(jx, jy)` on the sections of `Xs` along the
constant map `q`: `ChartsOnto Xs`, the neck charts smooth, gluing data, the smooth sections and
forms dense, a far bound `σ ≥ s₀ + 1` beyond which every tuple of neck blocks is a form of
the fibre, and weights `0 < δ₀`, `δ_m < 2π`. -/
structure NTSmNode extends NTSmPair A where
  hX : ChartsOnto Xs
  hsm : NeckSmooth A
  /-- the gluing data of the atlas -/
  G : GlueDataN A
  /-- density of the smooth sections -/
  hdS : SectionsDense A δ h0 hmono
  /-- density of the smooth forms -/
  hdF : FormsDense J A δ h0 hmono
  /-- the far bound -/
  σ : ℝ
  hσ : ∀ j, A.s0 j + 1 ≤ σ
  far : ∀ y : (fibreBlocks A δ h0 hmono) 0, ntSmIsFar σ y → y ∈ fibreSpace J A δ h0 hmono
  /-- the weights are positive -/
  hδ0 : 0 < δ 0
  /-- the weights are below `2π` -/
  hδ : ∀ m, δ m < 2 * Real.pi

variable {J A δ h0 hmono} (P : NTSmNode J A δ h0 hmono)

/-- **The smallness `a₀`** of the gluing parameter. -/
def ntSmA0 : ℝ := glSmall (2 * (P.σ + ∑ j, |A.s0 j| + 3))

theorem ntSmA0_pos : 0 < ntSmA0 P := glSmall_pos _

theorem ntSmA0_le_half : ntSmA0 P ≤ 1 / 2 := min_le_left _ _

/-- `0 < |a| < a₀`. -/
def ntSmSmall (a : ℂ) : Prop := a ≠ 0 ∧ ‖a‖ < ntSmA0 P

/-- For `0 < |a| < a₀`: `σ + 3 < R/2 + s₀` in every neck. -/
theorem ntSmA0_spec_three {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P) (j : Fin A.nn) :
    P.σ + 3 < glLength a / 2 + A.s0 j := by
  have h := lt_glLength ha ha0
  have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
    Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [neg_abs_le (A.s0 j)]

/-- **For `0 < |a| < a₀` the gluing happens beyond the far bound**: `σ + 2 < R/2 + s₀` in every
neck. -/
theorem ntSmA0_spec {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P) (j : Fin A.nn) :
    P.σ + 2 < glLength a / 2 + A.s0 j := by
  linarith [ntSmA0_spec_three P ha ha0 j]

end Data

/-! ## 2. The node pair of a section and of a form -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (N : NTSmPair A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (n : ℕ)
  (k : Fin (Module.finrank ℝ E))

/-- **The node pair of a section** at `N = (jx, jy)`, level `n`, coordinate `k`: the constant `c`
and the remainders `r⁺ = w_{jx,k}`, `r⁻(s', t') = w_{jy,k}(-s', -t')`. -/
def ntSmNodePairE : (blocks A δ h0 hmono) n →L[ℝ]
    ℝ × (Neck.scHalfPosOff 3 δ h0 hmono) n × (Neck.scHalfNegOff 3 δ h0 hmono) n :=
  (neckCL δ h0 hmono n (N.jx, k)).prod
    (((Neck.qPo 3 δ h0 hmono n).comp (neckWL δ h0 hmono n (N.jx, k))).prod
      ((Neck.qNo 3 δ h0 hmono n).comp ((reflH 0 0).comp (neckWL δ h0 hmono n (N.jy, k)))))

/-- **The node pair of a form** at `N = (jx, jy)`, level `n`, coordinate `k`:
`ξ⁺(s, t) = G_{jx,k}(s + s₀, t)`, `ξ⁻(s', t') = -G_{jy,k}(s₀ - s', -t')`, an element of `F`. -/
def ntSmNodePairF : (fibreBlocks A δ h0 hmono) n →L[ℝ] (Neck.scFHat 2 δ h0 hmono) n :=
  ((Neck.qPo 2 δ h0 hmono n).comp (ntGP δ h0 hmono N.jx n k)).prod
    ((Neck.qNo 2 δ h0 hmono n).comp (-((reflH (A.s0 N.jy) 0).comp
      (ntFibNeck δ h0 hmono n (N.jy, k)))))

end Pair

/-! ## 3. The lemmas on `K_a`, `1 - π̂_a` and the node pair, on any nodal surface -/
section ValEqMore

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {k l : ℕ} {d e : ℝ} {hd : 0 ≤ d} {he : 0 ≤ e} {n : ℕ}

lemma ntSmValEqF_neg {T : (fibreBlocks A δ h0 hmono) n →L[ℝ] H k hd}
    {T0 : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] H l he} (h : ValEqF n T T0) :
    ValEqF n (-T) (-T0) := fun v => by
  rw [neg_apply, neg_apply, map_neg, map_neg, h v]

lemma ntSmValEqB_neg {T : (blocks A δ h0 hmono) n →L[ℝ] H k hd}
    {T0 : (blocks A δ h0 hmono) 0 →L[ℝ] H l he} (h : ValEqB n T T0) :
    ValEqB n (-T) (-T0) := fun v => by
  rw [neg_apply, neg_apply, map_neg, map_neg, h v]

lemma ntSmValEq_mulHW {χ : ℝ → ℝ} {d' e' : ℝ} {hd' : 0 ≤ d'} {he' : 0 ≤ e'}
    (h1 : Mult k χ) (h2 : Mult l χ) (hc : HasCompactSupport χ) :
    ValEq (mulHW (hδ := hd) (hδ' := hd') χ h1 hc) (mulHW (hδ := he) (hδ' := he') χ h2 hc) :=
  fun u u0 h => by
    rw [val_mulHW, val_mulHW, h]
    exact Lp.ext ((coeFn_mulχ χ h1 _).trans (coeFn_mulχ χ h2 _).symm)

end ValEqMore

section Kernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)

variable {δ h0 hmono hβ R ϑ jx jy n}

lemma ntSmGlKL_fst (v : (blocks A δ h0 hmono) n) : (ntKL δ h0 hmono hβ R ϑ jx jy n v).1 = 0 := rfl

lemma ntSmGlKL_x (v : (blocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    (ntKL δ h0 hmono hβ R ϑ jx jy n v).2 (jx, k) =
      shH (A.s0 jx) 0 (ntCast δ h0 hmono n (ntKP δ h0 hmono hβ R ϑ jx jy n k v)) := by
  change ntKBlk δ h0 hmono hβ R ϑ jx jy n (jx, k) v = _
  rw [ntKBlk, if_pos rfl]; rfl

lemma ntSmGlKL_y (hxy : jx ≠ jy) (v : (blocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    (ntKL δ h0 hmono hβ R ϑ jx jy n v).2 (jy, k) =
      -reflH (R + A.s0 jy) ϑ (ntCast δ h0 hmono n (ntKN δ h0 hmono hβ R ϑ jx jy n k v)) := by
  change ntKBlk δ h0 hmono hβ R ϑ jx jy n (jy, k) v = _
  rw [ntKBlk, if_neg (Ne.symm hxy), if_pos rfl]; rfl

lemma ntSmGlKL_other {j : Fin A.nn} (hx : j ≠ jx) (hy : j ≠ jy) (v : (blocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) : (ntKL δ h0 hmono hβ R ϑ jx jy n v).2 (j, k) = 0 := by
  change ntKBlk δ h0 hmono hβ R ϑ jx jy n (j, k) v = _
  rw [ntKBlk, if_neg hx, if_neg hy]; rfl

/-! ### Along the inclusions -/

lemma ntSmValEqB_glWP (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntWP δ h0 hmono jx n k) (ntWP δ h0 hmono jx 0 k) :=
  fun v => (val_neck_toBase δ h0 hmono n v (jx, k)).symm

lemma ntSmValEqB_glWN (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntWN δ h0 hmono R ϑ jy n k) (ntWN δ h0 hmono R ϑ jy 0 k) :=
  (valEq_reflH _ _).compB fun v => (val_neck_toBase δ h0 hmono n v (jy, k)).symm

lemma ntSmGlC_toBase (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntWC δ h0 hmono R ϑ jx jy n k v =
      ntWC δ h0 hmono R ϑ jx jy 0 k ((blocks A δ h0 hmono).toBase n v) := by
  change (1 / 2 : ℝ) • (trH (Neck.hm3 n) (R / 2) (ntWP δ h0 hmono jx n k v) +
      trH (Neck.hm3 n) (R / 2) (ntWN δ h0 hmono R ϑ jy n k v)) =
    (1 / 2 : ℝ) • (trH (Neck.hm3 0) (R / 2) (ntWP δ h0 hmono jx 0 k _) +
      trH (Neck.hm3 0) (R / 2) (ntWN δ h0 hmono R ϑ jy 0 k _))
  rw [Neck.trH_eq_of_val (Neck.hm3 n) (Neck.hm3 0) (R / 2) (ntSmValEqB_glWP k v),
    Neck.trH_eq_of_val (Neck.hm3 n) (Neck.hm3 0) (R / 2) (ntSmValEqB_glWN k v)]

lemma ntSmValEqB_glKP (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntKP δ h0 hmono hβ R ϑ jx jy n k) (ntKP δ h0 hmono hβ R ϑ jx jy 0 k) :=
  (((ntSmValEq_mulHW _ _ _).compB (ntSmValEqB_glWP k)).add ((ntSmValEq_mulHW _ _ _).compB (ntSmValEqB_glWN k))).add
    (valEqB_smulRight (ntSmGlC_toBase k) (val_toH_eq _))

lemma ntSmValEqB_glKN (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntKN δ h0 hmono hβ R ϑ jx jy n k) (ntKN δ h0 hmono hβ R ϑ jx jy 0 k) :=
  (((ntSmValEq_mulHW _ _ _).compB (ntSmValEqB_glWP k)).add ((ntSmValEq_mulHW _ _ _).compB (ntSmValEqB_glWN k))).add
    (valEqB_smulRight (ntSmGlC_toBase k) (val_toH_eq _))

/-- `K_a` on level `n` agrees with `K_a` on level `0` along the inclusions. -/
theorem ntSmToBase_glKL (hxy : jx ≠ jy) (v : (blocks A δ h0 hmono) n) :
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
    rw [ntSmGlKL_x, ntSmGlKL_x]
    exact valEq_shH _ _ _ _ (ntSmValEqB_glKP k v)
  by_cases hy : j = jy
  · subst hy
    rw [ntSmGlKL_y hxy, ntSmGlKL_y hxy]
    change valCLM _ _ (-_) = valCLM _ _ (-_)
    rw [map_neg, map_neg]
    exact congrArg Neg.neg (valEq_reflH (R + A.s0 j) ϑ
      (ntCast δ h0 hmono n (ntKN δ h0 hmono hβ R ϑ jx j n k v))
      (ntCast δ h0 hmono 0 (ntKN δ h0 hmono hβ R ϑ jx j 0 k ((blocks A δ h0 hmono).toBase n v)))
      (ntSmValEqB_glKN k v))
  · rw [ntSmGlKL_other hx hy, ntSmGlKL_other hx hy]
    exact (map_zero (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)))).trans
      (map_zero (valCLM (2 + 1) (Neck.δ_nonneg δ h0 hmono 1))).symm

/-! ### Pointwise formulas -/

lemma ntSmGlKP_apply (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntKP δ h0 hmono hβ R ϑ jx jy n k v =
      ntMulW δ h0 hmono hβ R n Neck.kG1 Neck.contDiff_kG1 (ntWP δ h0 hmono jx n k v) +
        ntMulW δ h0 hmono hβ R n Neck.kG2 Neck.contDiff_kG2 (ntWN δ h0 hmono R ϑ jy n k v) +
        ntWC δ h0 hmono R ϑ jx jy n k v • ntTestW δ h0 hmono hβ R n F4 Neck.contDiff_F4 := rfl

lemma ntSmGlKN_apply (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntKN δ h0 hmono hβ R ϑ jx jy n k v =
      ntMulW δ h0 hmono hβ R n Neck.kG4 Neck.contDiff_kG4 (ntWP δ h0 hmono jx n k v) +
        ntMulW δ h0 hmono hβ R n Neck.kG1 Neck.contDiff_kG1 (ntWN δ h0 hmono R ϑ jy n k v) +
        ntWC δ h0 hmono R ϑ jx jy n k v • ntTestW δ h0 hmono hβ R n Neck.kG6 Neck.contDiff_kG6 := rfl

lemma ntSmVal_glMulW_add (F F' G' : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F')
    (hG' : ContDiff ℝ ∞ G') (u u' : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) (c : ℝ) :
    (valCLM _ _ (ntMulW δ h0 hmono hβ R n F hF u + ntMulW δ h0 hmono hβ R n F' hF' u' +
        c • ntTestW δ h0 hmono hβ R n G' hG') : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => kq β R F x.1 * valCLM _ _ u x + kq β R F' x.1 * valCLM _ _ u' x +
        c * kq β R G' x.1 := by
  rw [map_add, map_add, map_smul, val_mulHW, val_mulHW]
  filter_upwards [Lp.coeFn_add (mulχ (kq β R F) (Neck.mult_kq hβ hF (3 + n)) (valCLM _ _ u) +
      mulχ (kq β R F') (Neck.mult_kq hβ hF' (3 + n)) (valCLM _ _ u'))
      (c • valCLM _ _ (ntTestW δ h0 hmono hβ R n G' hG')),
    Lp.coeFn_add (mulχ (kq β R F) (Neck.mult_kq hβ hF (3 + n)) (valCLM _ _ u))
      (mulχ (kq β R F') (Neck.mult_kq hβ hF' (3 + n)) (valCLM _ _ u')),
    Lp.coeFn_smul c (valCLM _ _ (ntTestW δ h0 hmono hβ R n G' hG')),
    coeFn_mulχ (kq β R F) (Neck.mult_kq hβ hF (3 + n)) (valCLM _ _ u),
    coeFn_mulχ (kq β R F') (Neck.mult_kq hβ hF' (3 + n)) (valCLM _ _ u'),
    val_toH (m := 3 + n) (hδ := Neck.δ_nonneg δ h0 hmono (n + 1))
      (Neck.isTest_kq (R := R) hβ hG')] with x h1 h2 h3 h4 h5 h6
  have h6' : (valCLM _ _ (ntTestW δ h0 hmono hβ R n G' hG') : ℝ × ℝ → ℝ) x = kq β R G' x.1 := h6
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6', smul_eq_mul]

lemma ntSmVal_glComP (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    (valCLM _ _ (ntComP δ h0 hmono hβ R ϑ jx jy n k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => kq β R (fun _ => 1) x.1 * (valCLM _ _ (ntWP δ h0 hmono jx n k v) x -
        valCLM _ _ (ntWN δ h0 hmono R ϑ jy n k v) x) := by
  filter_upwards [Neck.val_mulHL (kq β R fun _ => 1)
      (Neck.mult_kq (F := fun _ => (1 : ℝ)) hβ contDiff_const (2 + n))
      (incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v - ntWN δ h0 hmono R ϑ jy n k v)),
    Lp.coeFn_sub (valCLM _ _ (ntWP δ h0 hmono jx n k v))
      (valCLM _ _ (ntWN δ h0 hmono R ϑ jy n k v))] with x h1 h2
  rw [show ntComP δ h0 hmono hβ R ϑ jx jy n k v = mulHL _
      (Neck.mult_kq (F := fun _ => (1 : ℝ)) hβ contDiff_const (2 + n))
      (incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v - ntWN δ h0 hmono R ϑ jy n k v)) from rfl,
    h1]
  change _ * (valCLM (3 + n) _ (ntWP δ h0 hmono jx n k v - ntWN δ h0 hmono R ϑ jy n k v) :
    ℝ × ℝ → ℝ) x = _
  rw [map_sub, h2]; rfl

lemma ntSmVal_glComM (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    (valCLM _ _ (ntComM δ h0 hmono hβ R ϑ jx jy n k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => kq β R (fun _ => 1) x.1 * (valCLM _ _ (ntWP δ h0 hmono jx n k v) x +
        valCLM _ _ (ntWN δ h0 hmono R ϑ jy n k v) x) -
        2 * (ntWC δ h0 hmono R ϑ jx jy n k v * kq β R (fun _ => 1) x.1) := by
  set T := toH (2 + n) (Neck.δ_nonneg δ h0 hmono n)
    (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const)
  set W := mulHL (kq β R fun _ => 1)
      (Neck.mult_kq (F := fun _ => (1 : ℝ)) hβ contDiff_const (2 + n)) (hδ := Neck.δ_nonneg δ h0 hmono n)
      (incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v + ntWN δ h0 hmono R ϑ jy n k v))
  have e : ntComM δ h0 hmono hβ R ϑ jx jy n k v =
      W - (2 : ℝ) • (ntWC δ h0 hmono R ϑ jx jy n k v • T) := rfl
  rw [e, map_sub, map_smul, map_smul]
  filter_upwards [Lp.coeFn_sub (valCLM _ _ W) ((2 : ℝ) • ntWC δ h0 hmono R ϑ jx jy n k v • valCLM _ _ T),
    Lp.coeFn_smul (2 : ℝ) (ntWC δ h0 hmono R ϑ jx jy n k v • valCLM _ _ T),
    Lp.coeFn_smul (ntWC δ h0 hmono R ϑ jx jy n k v) (valCLM _ _ T),
    Neck.val_mulHL (kq β R fun _ => 1)
      (Neck.mult_kq (F := fun _ => (1 : ℝ)) hβ contDiff_const (2 + n))
      (incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v + ntWN δ h0 hmono R ϑ jy n k v)),
    Lp.coeFn_add (valCLM _ _ (ntWP δ h0 hmono jx n k v))
      (valCLM _ _ (ntWN δ h0 hmono R ϑ jy n k v)),
    val_toH (m := 2 + n) (hδ := Neck.δ_nonneg δ h0 hmono n)
      (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const)] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul]
  change _ * (valCLM (3 + n) _ (ntWP δ h0 hmono jx n k v + ntWN δ h0 hmono R ϑ jy n k v) :
    ℝ × ℝ → ℝ) x - _ = _
  have h6' : (valCLM _ _ T : ℝ × ℝ → ℝ) x = kq β R (fun _ => 1) x.1 := h6
  rw [map_add, h5, h6']; rfl

/-! ### Far, constants -/

lemma ntSmVan_glKP (v : (blocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    Van (Iio (R / 2 - 2)) (valCLM _ _ (ntKP δ h0 hmono hβ R ϑ jx jy n k v)) := by
  have hz : ∀ F : ℝ → ℝ, ∀ s ∈ Iio (R / 2 - 2), kq β R F s = 0 := fun F s hs =>
    Neck.kq_eq_zero hβ fun h => by simp only [mem_Iio] at hs; linarith [h.1]
  rw [ntSmGlKP_apply, map_add, map_add, map_smul]
  exact Neck.van_add (Neck.van_add (van_mulHW _ _ (hz _) _) (van_mulHW _ _ (hz _) _))
    (Neck.van_smul _ (van_toH_s _ (hz _)))

lemma ntSmVan_glKN (v : (blocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    Van (Ioi (R / 2 + 2)) (valCLM _ _ (ntKN δ h0 hmono hβ R ϑ jx jy n k v)) := by
  have hz : ∀ F : ℝ → ℝ, ∀ s ∈ Ioi (R / 2 + 2), kq β R F s = 0 := fun F s hs =>
    Neck.kq_eq_zero hβ fun h => by simp only [mem_Ioi] at hs; linarith [h.2]
  rw [ntSmGlKN_apply, map_add, map_add, map_smul]
  exact Neck.van_add (Neck.van_add (van_mulHW _ _ (hz _) _) (van_mulHW _ _ (hz _) _))
    (Neck.van_smul _ (van_toH_s _ (hz _)))

/-- **`K_a` is carried by the far part of the necks** (`|s - R/2| ≤ 2` in the memoir's
coordinate). -/
theorem ntSmIsFar_glKL (hxy : jx ≠ jy) {σ : ℝ} (hσ : ∀ j, σ + 2 < R / 2 + A.s0 j)
    (v : (blocks A δ h0 hmono) 0) :
    ntSmIsFar σ ((fibreBlocks A δ h0 hmono).toBase 1 (ntKL δ h0 hmono hβ R ϑ jx jy 0 v)) := by
  refine ⟨funext fun o => valCLM_injective ?_, fun ⟨j, k⟩ => ?_⟩
  · exact (fibre_toBase_fst (δ := δ) (h0 := h0) (hmono := hmono) (n := 1) _ o).trans
      ((map_zero (valCLM (2 + 1) (Neck.δ_nonneg δ h0 hmono 1))).trans
        (map_zero (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0))).symm)
  change Van _ (H.val (((fibreBlocks A δ h0 hmono).toBase 1 _).2 (j, k)))
  rw [val_fibreNeck_toBase]
  by_cases hx : j = jx
  · subst hx
    rw [ntSmGlKL_x]
    have h1 : Van (Iio (R / 2 - 2)) (valCLM _ _ (ntCast δ h0 hmono 0
        (ntKP δ h0 hmono hβ R ϑ j jy 0 k v))) := ntSmVan_glKP v k
    exact van_shH h1 _ 0 fun s hs => by
      simp only [mem_Iic] at hs; simp only [mem_Iio]; linarith [hσ j]
  by_cases hy : j = jy
  · subst hy
    rw [ntSmGlKL_y hxy]
    have h1 : Van (Ioi (R / 2 + 2)) (valCLM _ _ (ntCast δ h0 hmono 0
        (ntKN δ h0 hmono hβ R ϑ jx j 0 k v))) := ntSmVan_glKN v k
    change Van _ (valCLM _ _ (-_))
    rw [map_neg]
    exact Neck.van_neg (van_reflH h1 _ _ fun s hs => by
      simp only [mem_Iic] at hs; simp only [mem_Ioi]; linarith [hσ j])
  · rw [ntSmGlKL_other hx hy]
    change Van _ (valCLM (2 + (0 + 1)) (Neck.δ_nonneg δ h0 hmono (0 + 1)) 0)
    rw [map_zero]
    exact Neck.van_zero _

/-- **`K_a` vanishes on the constants**: their neck remainders are `0`. -/
theorem ntSmGlKL_const (e : E) :
    ntKL δ h0 hmono hβ R ϑ jx jy 0 (constBlocks A δ h0 hmono e) = 0 := by
  have hP : ∀ k, ntWP δ h0 hmono jx 0 k (constBlocks A δ h0 hmono e) = 0 := fun k => rfl
  have hN : ∀ k, ntWN δ h0 hmono R ϑ jy 0 k (constBlocks A δ h0 hmono e) = 0 := fun k =>
    map_zero (reflH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) R ϑ)
  have hC : ∀ k, ntWC δ h0 hmono R ϑ jx jy 0 k (constBlocks A δ h0 hmono e) = 0 := fun k => by
    change (1 / 2 : ℝ) • (trH (Neck.hm3 0) (R / 2) (ntWP δ h0 hmono jx 0 k _) +
      trH (Neck.hm3 0) (R / 2) (ntWN δ h0 hmono R ϑ jy 0 k _)) = 0
    rw [hP, hN, map_zero, add_zero, smul_zero]
  have hKP : ∀ k, ntKP δ h0 hmono hβ R ϑ jx jy 0 k (constBlocks A δ h0 hmono e) = 0 := fun k => by
    rw [ntSmGlKP_apply, hP, hN, hC, map_zero, map_zero, zero_smul]; simp only [add_zero]
  have hKN : ∀ k, ntKN δ h0 hmono hβ R ϑ jx jy 0 k (constBlocks A δ h0 hmono e) = 0 := fun k => by
    rw [ntSmGlKN_apply, hP, hN, hC, map_zero, map_zero, zero_smul]; simp only [add_zero]
  refine Prod.ext rfl (funext fun ⟨j, k⟩ => ?_)
  by_cases hx : j = jx
  · subst hx
    rw [ntSmGlKL_x, hKP, map_zero, map_zero]; rfl
  by_cases hy : j = jy
  · subst hy
    by_cases hxy : jx = j
    · subst hxy
      rw [ntSmGlKL_x, hKP, map_zero, map_zero]; rfl
    rw [ntSmGlKL_y hxy, hKN, map_zero, map_zero, neg_zero]; rfl
  · rw [ntSmGlKL_other hx hy]; rfl

/-! ### The hat gluing and anti-gluing parts of `K_a` -/

lemma ntSmVal_glP_K (v : (blocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    valCLM _ _ (ntGP δ h0 hmono jx 0 k
        ((fibreBlocks A δ h0 hmono).incl 0 (ntKL δ h0 hmono hβ R ϑ jx jy 0 v))) =
      valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 1) (ntKP δ h0 hmono hβ R ϑ jx jy 0 k v) := by
  set X := ntKL δ h0 hmono hβ R ϑ jx jy 0 v
  have e1 : valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (((fibreBlocks A δ h0 hmono).incl 0 X).2 (jx, k)) =
        valCLM (2 + 1) (Neck.δ_nonneg δ h0 hmono 1) (X.2 (jx, k)) :=
    val_fibreNeck_toBase δ h0 hmono 1 X (jx, k)
  change Neck.shLp (-A.s0 jx) 0 (valCLM _ _ (((fibreBlocks A δ h0 hmono).incl 0 X).2 (jx, k))) = _
  rw [e1, ntSmGlKL_x]
  have := Neck.shLp_shLp (A.s0 jx) 0 (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 1)
    (ntKP δ h0 hmono hβ R ϑ jx jy 0 k v))
  rw [neg_zero] at this
  exact this

lemma ntSmVal_glN_apply (Y : (fibreBlocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    valCLM _ _ (ntGN δ h0 hmono R ϑ jy 0 k Y) =
      -(Neck.rfLp (R + A.s0 jy) ϑ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (Y.2 (jy, k)))) := by
  change valCLM _ _ (-(reflH (R + A.s0 jy) ϑ (ntFibNeck δ h0 hmono 0 (jy, k) Y))) = _
  rw [map_neg]; rfl

lemma ntSmVal_glN_K (hxy : jx ≠ jy) (v : (blocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    valCLM _ _ (ntGN δ h0 hmono R ϑ jy 0 k
        ((fibreBlocks A δ h0 hmono).incl 0 (ntKL δ h0 hmono hβ R ϑ jx jy 0 v))) =
      valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 1) (ntKN δ h0 hmono hβ R ϑ jx jy 0 k v) := by
  set X := ntKL δ h0 hmono hβ R ϑ jx jy 0 v
  have e1 : valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (((fibreBlocks A δ h0 hmono).incl 0 X).2 (jy, k)) =
        valCLM (2 + 1) (Neck.δ_nonneg δ h0 hmono 1) (X.2 (jy, k)) :=
    val_fibreNeck_toBase δ h0 hmono 1 X (jy, k)
  rw [ntSmVal_glN_apply, e1, ntSmGlKL_y hxy, map_neg, Neck.valCLM_reflH, map_neg, Neck.rfLp_rfLp, neg_neg]
  rfl

/-- **`⊕̂_a(K_a h) = ½ β_a'(r⁺ - τr⁻)`.** -/
theorem ntSmGlHat_K (hxy : jx ≠ jy) (v : (blocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    ntHat δ h0 hmono hβ R ϑ jx jy 0 k
        ((fibreBlocks A δ h0 hmono).incl 0 (ntKL δ h0 hmono hβ R ϑ jx jy 0 v)) =
      (1 / 2 : ℝ) • ntComP δ h0 hmono hβ R ϑ jx jy 0 k v := by
  set Y := (fibreBlocks A δ h0 hmono).incl 0 (ntKL δ h0 hmono hβ R ϑ jx jy 0 v)
  apply valCLM_injective
  apply Lp.ext
  rw [map_smul]
  filter_upwards [Neck.val_mulHL_add (Neck.m1 hβ R (2 + 0)) (Neck.m2 hβ R (2 + 0))
      (ntGP δ h0 hmono jx 0 k Y) (ntGN δ h0 hmono R ϑ jy 0 k Y),
    ntSmVal_glMulW_add (hβ := hβ) (R := R) _ _ _ Neck.contDiff_kG1 Neck.contDiff_kG2 Neck.contDiff_F4
      (ntWP δ h0 hmono jx 0 k v) (ntWN δ h0 hmono R ϑ jy 0 k v) (ntWC δ h0 hmono R ϑ jx jy 0 k v),
    ntSmVal_glMulW_add (hβ := hβ) (R := R) _ _ _ Neck.contDiff_kG4 Neck.contDiff_kG1 Neck.contDiff_kG6
      (ntWP δ h0 hmono jx 0 k v) (ntWN δ h0 hmono R ϑ jy 0 k v) (ntWC δ h0 hmono R ϑ jx jy 0 k v),
    Lp.coeFn_smul (1 / 2 : ℝ) (valCLM _ _ (ntComP δ h0 hmono hβ R ϑ jx jy 0 k v)),
    ntSmVal_glComP (hβ := hβ) (ϑ := ϑ) (jy := jy) k v] with x h1 h2 h3 h4 h5
  change (valCLM _ _ (mulHL _ (Neck.m1 hβ R (2 + 0)) (ntGP δ h0 hmono jx 0 k Y) +
    mulHL _ (Neck.m2 hβ R (2 + 0)) (ntGN δ h0 hmono R ϑ jy 0 k Y)) : ℝ × ℝ → ℝ) x = _
  rw [h1, ntSmVal_glP_K, ntSmVal_glN_K hxy, ntSmGlKP_apply, ntSmGlKN_apply, h2, h3, h4, Pi.smul_apply, h5,
    smul_eq_mul]
  have e := (Neck.kG_glue (βa β R x.1)).1
  simp only [kq]
  linear_combination
    (Neck.dβa β R x.1 * valCLM _ _ (ntWP δ h0 hmono jx 0 k v) x) * e.1 +
    (Neck.dβa β R x.1 * valCLM _ _ (ntWN δ h0 hmono R ϑ jy 0 k v) x) * e.2.1 +
    (ntWC δ h0 hmono R ϑ jx jy 0 k v * Neck.dβa β R x.1) * e.2.2

/-- **`⊖̂_a(K_a h) = ½ β_a'(r⁺ + τr⁻ - 2c')`.** -/
theorem ntSmGlAnti_K (hxy : jx ≠ jy) (v : (blocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    ntAnti δ h0 hmono hβ R ϑ jx jy 0 k
        ((fibreBlocks A δ h0 hmono).incl 0 (ntKL δ h0 hmono hβ R ϑ jx jy 0 v)) =
      (1 / 2 : ℝ) • ntComM δ h0 hmono hβ R ϑ jx jy 0 k v := by
  set Y := (fibreBlocks A δ h0 hmono).incl 0 (ntKL δ h0 hmono hβ R ϑ jx jy 0 v)
  apply valCLM_injective
  apply Lp.ext
  rw [map_smul]
  filter_upwards [Neck.val_mulHL_add (Neck.m5 hβ R (2 + 0)) (Neck.m1 hβ R (2 + 0))
      (ntGP δ h0 hmono jx 0 k Y) (ntGN δ h0 hmono R ϑ jy 0 k Y),
    ntSmVal_glMulW_add (hβ := hβ) (R := R) _ _ _ Neck.contDiff_kG1 Neck.contDiff_kG2 Neck.contDiff_F4
      (ntWP δ h0 hmono jx 0 k v) (ntWN δ h0 hmono R ϑ jy 0 k v) (ntWC δ h0 hmono R ϑ jx jy 0 k v),
    ntSmVal_glMulW_add (hβ := hβ) (R := R) _ _ _ Neck.contDiff_kG4 Neck.contDiff_kG1 Neck.contDiff_kG6
      (ntWP δ h0 hmono jx 0 k v) (ntWN δ h0 hmono R ϑ jy 0 k v) (ntWC δ h0 hmono R ϑ jx jy 0 k v),
    Lp.coeFn_smul (1 / 2 : ℝ) (valCLM _ _ (ntComM δ h0 hmono hβ R ϑ jx jy 0 k v)),
    ntSmVal_glComM (hβ := hβ) (ϑ := ϑ) (jy := jy) k v] with x h1 h2 h3 h4 h5
  change (valCLM _ _ (mulHL _ (Neck.m5 hβ R (2 + 0)) (ntGP δ h0 hmono jx 0 k Y) +
    mulHL _ (Neck.m1 hβ R (2 + 0)) (ntGN δ h0 hmono R ϑ jy 0 k Y)) : ℝ × ℝ → ℝ) x = _
  rw [h1, ntSmVal_glP_K, ntSmVal_glN_K hxy, ntSmGlKP_apply, ntSmGlKN_apply, h2, h3, h4, Pi.smul_apply, h5,
    smul_eq_mul]
  have e := (Neck.kG_glue (βa β R x.1)).2
  simp only [kq]
  linear_combination
    (Neck.dβa β R x.1 * valCLM _ _ (ntWP δ h0 hmono jx 0 k v) x) * e.1 +
    (Neck.dβa β R x.1 * valCLM _ _ (ntWN δ h0 hmono R ϑ jy 0 k v) x) * e.2.1 +
    (ntWC δ h0 hmono R ϑ jx jy 0 k v * Neck.dβa β R x.1) * e.2.2

end Kernel

section Fibre

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)

variable {δ h0 hmono hβ R ϑ jx jy n}

lemma ntSmGlTheta_fst (y : (fibreBlocks A δ h0 hmono) n) :
    (ntThL δ h0 hmono hβ R ϑ jx jy n y).1 = 0 := rfl

lemma ntSmGlTheta_x (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    (ntThL δ h0 hmono hβ R ϑ jx jy n y).2 (jx, k) =
      shH (A.s0 jx) 0 (ntTP δ h0 hmono hβ R ϑ jx jy n k y) := by
  change ntThBlk δ h0 hmono hβ R ϑ jx jy n (jx, k) y = _
  rw [ntThBlk, if_pos rfl]; rfl

lemma ntSmGlTheta_y (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    (ntThL δ h0 hmono hβ R ϑ jx jy n y).2 (jy, k) =
      -reflH (R + A.s0 jy) ϑ (ntTN δ h0 hmono hβ R ϑ jx jy n k y) := by
  change ntThBlk δ h0 hmono hβ R ϑ jx jy n (jy, k) y = _
  rw [ntThBlk, if_neg (Ne.symm hxy), if_pos rfl]; rfl

lemma ntSmGlTheta_other {j : Fin A.nn} (hx : j ≠ jx) (hy : j ≠ jy) (y : (fibreBlocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) : (ntThL δ h0 hmono hβ R ϑ jx jy n y).2 (j, k) = 0 := by
  change ntThBlk δ h0 hmono hβ R ϑ jx jy n (j, k) y = _
  rw [ntThBlk, if_neg hx, if_neg hy]; rfl

lemma ntSmGlP_theta (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    ntGP δ h0 hmono jx n k (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntTP δ h0 hmono hβ R ϑ jx jy n k y := by
  change shH (-A.s0 jx) 0 ((ntThL δ h0 hmono hβ R ϑ jx jy n y).2 (jx, k)) = _
  rw [ntSmGlTheta_x]
  have := Neck.shH_shH (m := 2 + n) (hδ := Neck.δ_nonneg δ h0 hmono n) (A.s0 jx) 0
    (ntTP δ h0 hmono hβ R ϑ jx jy n k y)
  rwa [neg_zero] at this

lemma ntSmGlN_theta (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    ntGN δ h0 hmono R ϑ jy n k (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntTN δ h0 hmono hβ R ϑ jx jy n k y := by
  change -reflH (R + A.s0 jy) ϑ ((ntThL δ h0 hmono hβ R ϑ jx jy n y).2 (jy, k)) = _
  rw [ntSmGlTheta_y hxy, map_neg, neg_neg, Neck.reflH_reflH]

/-- **`1 - π̂_a` is idempotent.** -/
theorem ntSmGlTheta_idem (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n) :
    ntThL δ h0 hmono hβ R ϑ jx jy n (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntThL δ h0 hmono hβ R ϑ jx jy n y := by
  have hP : ∀ k, ntTP δ h0 hmono hβ R ϑ jx jy n k (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntTP δ h0 hmono hβ R ϑ jx jy n k y := fun k => by
    change mulHL _ _ (ntGP δ h0 hmono jx n k _) + mulHL _ _ (ntGN δ h0 hmono R ϑ jy n k _) = _
    rw [ntSmGlP_theta, ntSmGlN_theta hxy]
    exact Neck.comb22 _ _ _ _ _ _ _ _ (fun s => (Neck.hatG_idem _).1.1)
      (fun s => (Neck.hatG_idem _).1.2) _ _
  have hN : ∀ k, ntTN δ h0 hmono hβ R ϑ jx jy n k (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntTN δ h0 hmono hβ R ϑ jx jy n k y := fun k => by
    change mulHL _ _ (ntGP δ h0 hmono jx n k _) + mulHL _ _ (ntGN δ h0 hmono R ϑ jy n k _) = _
    rw [ntSmGlP_theta, ntSmGlN_theta hxy]
    exact Neck.comb22 _ _ _ _ _ _ _ _ (fun s => (Neck.hatG_idem _).2.1)
      (fun s => (Neck.hatG_idem _).2.2) _ _
  refine Prod.ext rfl (funext fun ⟨j, k⟩ => ?_)
  by_cases hx : j = jx
  · subst hx
    rw [ntSmGlTheta_x, ntSmGlTheta_x, hP]
  by_cases hy : j = jy
  · subst hy
    rw [ntSmGlTheta_y hxy, ntSmGlTheta_y hxy, hN]
  · rw [ntSmGlTheta_other hx hy, ntSmGlTheta_other hx hy]

/-! ### Along the inclusions, and the far part -/

lemma ntSmValEqF_glFibNeck (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ValEqF n (ntFibNeck δ h0 hmono n jk) (ntFibNeck δ h0 hmono 0 jk) :=
  fun v => (val_fibreNeck_toBase δ h0 hmono n v jk).symm

lemma ntSmValEqF_glTP (k : Fin (Module.finrank ℝ E)) :
    ValEqF n (ntTP δ h0 hmono hβ R ϑ jx jy n k) (ntTP δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compF ((valEq_shH _ _).compF (ntSmValEqF_glFibNeck _))).add
    ((valEq_mulHL _ _).compF (ntSmValEqF_neg ((valEq_reflH _ _).compF (ntSmValEqF_glFibNeck _))))

lemma ntSmValEqF_glTN (k : Fin (Module.finrank ℝ E)) :
    ValEqF n (ntTN δ h0 hmono hβ R ϑ jx jy n k) (ntTN δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compF ((valEq_shH _ _).compF (ntSmValEqF_glFibNeck _))).add
    ((valEq_mulHL _ _).compF (ntSmValEqF_neg ((valEq_reflH _ _).compF (ntSmValEqF_glFibNeck _))))

/-- `1 - π̂_a` on level `n` agrees with level `0` along the inclusions. -/
theorem ntSmToBase_glTheta (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntThL δ h0 hmono hβ R ϑ jx jy 0 ((fibreBlocks A δ h0 hmono).toBase n y) := by
  refine fibre_ext_val δ h0 hmono (fun o => ?_) (fun ⟨j, k⟩ => ?_)
  · rw [fibre_toBase_fst]
    exact (map_zero (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n))).trans
      (map_zero (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0))).symm
  rw [val_fibreNeck_toBase]
  by_cases hx : j = jx
  · subst hx
    rw [ntSmGlTheta_x, ntSmGlTheta_x]
    exact valEq_shH _ _ _ _ (ntSmValEqF_glTP k y)
  by_cases hy : j = jy
  · subst hy
    rw [ntSmGlTheta_y hxy, ntSmGlTheta_y hxy]
    exact (ntSmValEqF_neg ((valEq_reflH _ _).compF (ntSmValEqF_glTN k))) y
  · rw [ntSmGlTheta_other hx hy, ntSmGlTheta_other hx hy]
    exact (map_zero (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n))).trans
      (map_zero (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0))).symm

lemma ntSmVan_glTP (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    Van (Iic (R / 2 - 1)) (valCLM _ _ (ntTP δ h0 hmono hβ R ϑ jx jy n k y)) :=
  Neck.van_of_ae (Neck.val_mulHL_add _ _ (ntGP δ h0 hmono jx n k y) (ntGN δ h0 hmono R ϑ jy n k y))
    fun x hx => by
      simp only [Neck.hatG1, Neck.hatG2, Neck.βa_one hβ (show x.1 ≤ R / 2 - 1 from hx),
        Neck.F4_one]
      ring

lemma ntSmVan_glTN (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    Van (Ici (R / 2 + 1)) (valCLM _ _ (ntTN δ h0 hmono hβ R ϑ jx jy n k y)) :=
  Neck.van_of_ae (Neck.val_mulHL_add _ _ (ntGP δ h0 hmono jx n k y) (ntGN δ h0 hmono R ϑ jy n k y))
    fun x hx => by
      simp only [Neck.hatG3, Neck.hatG4, Neck.βa_zero hβ (show R / 2 + 1 ≤ x.1 from hx),
        Neck.F3_zero]
      ring

/-- **`1 - π̂_a` is carried by the far part of the necks**: `(ξ⁺)` vanishes on `s ≤ R/2 - 1` and
`(τξ⁻)` on `s ≥ R/2 + 1`. -/
theorem ntSmIsFar_glTheta (hxy : jx ≠ jy) {σ : ℝ} (hσ : ∀ j, σ + 2 < R / 2 + A.s0 j)
    (y : (fibreBlocks A δ h0 hmono) 0) : ntSmIsFar σ (ntThL δ h0 hmono hβ R ϑ jx jy 0 y) := by
  refine ⟨rfl, fun ⟨j, k⟩ => ?_⟩
  by_cases hx : j = jx
  · subst hx
    rw [ntSmGlTheta_x]
    exact van_shH (ntSmVan_glTP y k) _ 0 fun s hs => by
      simp only [mem_Iic] at hs ⊢; linarith [hσ j]
  by_cases hy : j = jy
  · subst hy
    rw [ntSmGlTheta_y hxy]
    change Van _ (valCLM _ _ (-_))
    rw [map_neg]
    exact Neck.van_neg (van_reflH (ntSmVan_glTN y k) _ _ fun s hs => by
      simp only [mem_Iic] at hs; simp only [mem_Ici]; linarith [hσ j])
  · rw [ntSmGlTheta_other hx hy]
    change Van _ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) 0)
    rw [map_zero]
    exact Neck.van_zero _

/-! ### `⊕̂_a` and `⊖̂_a` after `1 + (1 - π̂_a)` -/

/-- `⊕̂_a ∘ (1 - π̂_a) = 0`. -/
theorem ntSmGlHat_theta (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) :
    ntHat δ h0 hmono hβ R ϑ jx jy n k (ntThL δ h0 hmono hβ R ϑ jx jy n y) = 0 := by
  change mulHL _ _ (ntGP δ h0 hmono jx n k _) + mulHL _ _ (ntGN δ h0 hmono R ϑ jy n k _) = _
  rw [ntSmGlP_theta, ntSmGlN_theta hxy]
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [Neck.val_mulHL_add (Neck.m1 hβ R (2 + n)) (Neck.m2 hβ R (2 + n))
      (ntTP δ h0 hmono hβ R ϑ jx jy n k y) (ntTN δ h0 hmono hβ R ϑ jx jy n k y),
    Neck.val_mulHL_add _ _ (ntGP δ h0 hmono jx n k y) (ntGN δ h0 hmono R ϑ jy n k y),
    Neck.val_mulHL_add (multβ hβ R Neck.contDiff_hatG3 (2 + n))
      (multβ hβ R Neck.contDiff_hatG4 (2 + n)) (ntGP δ h0 hmono jx n k y)
      (ntGN δ h0 hmono R ϑ jy n k y),
    Lp.coeFn_zero ℝ 2 cyl] with x h1 h2 h3 h4
  rw [map_zero, h4, h1]
  change _ = (0 : ℝ)
  have e := (Neck.hatG_glue (βa β R x.1)).1
  rw [show (valCLM _ _ (ntTP δ h0 hmono hβ R ϑ jx jy n k y) : ℝ × ℝ → ℝ) x = _ from h2,
    show (valCLM _ _ (ntTN δ h0 hmono hβ R ϑ jx jy n k y) : ℝ × ℝ → ℝ) x = _ from h3]
  linear_combination (valCLM _ _ (ntGP δ h0 hmono jx n k y) x) * e.1 +
    (valCLM _ _ (ntGN δ h0 hmono R ϑ jy n k y) x) * e.2

/-- `⊖̂_a ∘ (1 - π̂_a) = ⊖̂_a`. -/
theorem ntSmGlAnti_theta (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) :
    ntAnti δ h0 hmono hβ R ϑ jx jy n k (ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntAnti δ h0 hmono hβ R ϑ jx jy n k y := by
  change mulHL _ _ (ntGP δ h0 hmono jx n k _) + mulHL _ _ (ntGN δ h0 hmono R ϑ jy n k _) = _
  rw [ntSmGlP_theta, ntSmGlN_theta hxy]
  exact Neck.comb22 _ _ _ _ _ _ _ _ (fun s => (Neck.hatG_glue _).2.1)
    (fun s => (Neck.hatG_glue _).2.2) _ _

/-- With `S = 1 + (1 - π̂_a)`: `⊕̂_a S = ⊕̂_a`. -/
theorem ntSmGlHat_add_theta (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) :
    ntHat δ h0 hmono hβ R ϑ jx jy n k (y + ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      ntHat δ h0 hmono hβ R ϑ jx jy n k y := by
  rw [map_add, ntSmGlHat_theta hxy, add_zero]

/-- With `S = 1 + (1 - π̂_a)`: `⊖̂_a S = 2 ⊖̂_a`. -/
theorem ntSmGlAnti_add_theta (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) :
    ntAnti δ h0 hmono hβ R ϑ jx jy n k (y + ntThL δ h0 hmono hβ R ϑ jx jy n y) =
      (2 : ℝ) • ntAnti δ h0 hmono hβ R ϑ jx jy n k y := by
  rw [map_add, ntSmGlAnti_theta hxy, two_smul]

end Fibre

section NodeHat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (N : NTSmPair A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ}
  (hR2 : 2 ≤ R) (ϑ : ℝ) (n : ℕ)

include N

/-- **The node pair of a form and `Φ̂_a`**: for the pair `(ξ⁺, ξ⁻) = ntSmNodePairF N y ∈ F` (Memoir
p. 51), `Φ̂_a(ξ⁺, ξ⁻) = ([⊕̂_a]_{Z_a}, ⊖̂_a)` with `⊕̂_a = ntHat`, `⊖̂_a = ntAnti` read on the fibre
blocks.  The point is `τ ξ⁻ = ξ⁻(s - R, t - ϑ) = -G_y(R + s₀ - s, ϑ - t)`, i.e.
`shH R ϑ ∘ reflH s₀ 0 = reflH (R + s₀) ϑ` (`Neck.shH_comp_reflH`). -/
theorem ntSmPhiHat_nodePairF (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ n (ntSmNodePairF N δ h0 hmono n k y) =
      (Neck.qZo 2 δ h0 hmono (R := R) n
          (ntHat δ h0 hmono hβ R ϑ (N.jx) (N.jy) n k y),
        ntAnti δ h0 hmono hβ R ϑ (N.jx) (N.jy) n k y) := by
  have e : shH R ϑ (-reflH (A.s0 (N.jy)) 0 (ntFibNeck δ h0 hmono n (N.jy, k) y)) =
      ntGN δ h0 hmono R ϑ (N.jy) n k y := by
    rw [map_neg, Neck.shH_comp_reflH, zero_add, add_comm (A.s0 _) R]; rfl
  refine Prod.ext ?_ ?_
  · change Neck.qZo 2 δ h0 hmono (R := R) n (mulHL _ (Neck.m1 hβ R (2 + n))
        (ntGP δ h0 hmono (N.jx) n k y)) + Neck.qZo 2 δ h0 hmono (R := R) n
        (mulHL _ (Neck.m2 hβ R (2 + n)) (shH R ϑ (-reflH (A.s0 (N.jy)) 0
          (ntFibNeck δ h0 hmono n (N.jy, k) y)))) = _
    rw [e, ← map_add]; rfl
  · change mulHL _ (Neck.m5 hβ R (2 + n)) (ntGP δ h0 hmono (N.jx) n k y) +
        mulHL _ (Neck.m1 hβ R (2 + n)) (shH R ϑ (-reflH (A.s0 (N.jy)) 0
          (ntFibNeck δ h0 hmono n (N.jy, k) y))) = _
    rw [e]; rfl

/-- `π̂_a` on the node pair of a form, read through `Φ̂_a`: the hat gluing part is kept and the
hat anti-gluing part is removed. -/
theorem ntSmPhiHat_piHatLvl_nodePairF (y : (fibreBlocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) :
    Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ n
        (Neck.piHatLvl 2 δ h0 hmono hβ hR2 ϑ n (ntSmNodePairF N δ h0 hmono n k y)) =
      (Neck.qZo 2 δ h0 hmono (R := R) n
          (ntHat δ h0 hmono hβ R ϑ (N.jx) (N.jy) n k y), 0) := by
  rw [Neck.phiHat_piHatLvl, ntSmPhiHat_nodePairF N]

end NodeHat

section Reins

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (N : NTSmPair A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {σ : ℝ} (hσ : ∀ j, A.s0 j + 1 ≤ σ)
  (n : ℕ) (k : Fin (Module.finrank ℝ E))

include N

include hσ in
/-- `ξ⁺ ↦ χ · ξ⁺(s - s₀, t)` from `H^{2+n,δ_n}(ℝ⁺ × S¹)` to the neck at `inl e₂` (polar
coordinates); well defined since `χ = 0` on `s ≤ σ` and `s₀ < σ`. -/
def ntSmGlReinsX : (Neck.scHalfPosOff 2 δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (Neck.LPo 2 δ h0 hmono n).liftQL
    ((mulHL _ (mult_reinsCut σ (2 + n))).comp (shH (A.s0 (N.jx)) 0)) fun u hu =>
    Neck.eq_zero_of_van_univ (van_mulHL (I := Ioi (A.s0 (N.jx)))
      (van_shH (Neck.memLo.1 hu) _ 0 fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith) _
      fun s _ hs => reinsCut_zero (by
        simp only [mem_Ioi, not_lt] at hs; linarith [hσ (N.jx)]))

include hσ in
/-- `ξ⁻ ↦ -χ · ξ⁻(s₀ - s, -t)` from `H^{2+n,δ_n}(ℝ⁻ × S¹)` to the neck at `inr e₂`. -/
def ntSmGlReinsY : (Neck.scHalfNegOff 2 δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (Neck.LNo 2 δ h0 hmono n).liftQL
    (-((mulHL _ (mult_reinsCut σ (2 + n))).comp (reflH (A.s0 (N.jy)) 0))) fun u hu =>
    neg_eq_zero.2 (Neck.eq_zero_of_van_univ (van_mulHL (I := Ioi (A.s0 (N.jy)))
      (van_reflH (Neck.memLo.1 hu) _ 0 fun s hs => by
        simp only [mem_Ioi] at hs; simp only [mem_Iio]; linarith) _
      fun s _ hs => reinsCut_zero (by
        simp only [mem_Ioi, not_lt] at hs; linarith [hσ (N.jy)])))

/-- The neck block `(j, k')` of the reinsertion of coordinate `k`. -/
def ntSmGlReinsBlk (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  if jk.2 = k then
    (if jk.1 = N.jx then (ntSmGlReinsX N δ h0 hmono hσ n).comp (ContinuousLinearMap.fst ℝ _ _)
    else if jk.1 = N.jy then (ntSmGlReinsY N δ h0 hmono hσ n).comp (ContinuousLinearMap.snd ℝ _ _)
    else 0)
  else 0

/-- **The reinsertion `L_k`** on level `n`: `F_n → ` fibre blocks, `0` on the disc blocks. -/
def ntSmGlReins : (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (0 : (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun jk => ntSmGlReinsBlk N δ h0 hmono hσ n k jk)

lemma ntSmGlReins_x (v : (Neck.scFHat 2 δ h0 hmono) n) :
    (ntSmGlReins N δ h0 hmono hσ n k v).2 (N.jx, k) = ntSmGlReinsX N δ h0 hmono hσ n v.1 := by
  change ntSmGlReinsBlk N δ h0 hmono hσ n k (N.jx, k) v = _
  rw [ntSmGlReinsBlk, if_pos rfl, if_pos rfl]; rfl

lemma ntSmGlReins_y (v : (Neck.scFHat 2 δ h0 hmono) n) :
    (ntSmGlReins N δ h0 hmono hσ n k v).2 (N.jy, k) = ntSmGlReinsY N δ h0 hmono hσ n v.2 := by
  change ntSmGlReinsBlk N δ h0 hmono hσ n k (N.jy, k) v = _
  rw [ntSmGlReinsBlk, if_pos rfl, if_neg (N.hxy).symm, if_pos rfl]; rfl

lemma ntSmGlReins_other {j : Fin A.nn} {k' : Fin (Module.finrank ℝ E)}
    (h : ¬ (k' = k ∧ (j = N.jx ∨ j = N.jy))) (v : (Neck.scFHat 2 δ h0 hmono) n) :
    (ntSmGlReins N δ h0 hmono hσ n k v).2 (j, k') = 0 := by
  change ntSmGlReinsBlk N δ h0 hmono hσ n k (j, k') v = _
  rw [ntSmGlReinsBlk]
  by_cases hk : k' = k
  · rw [if_pos hk]
    have hx : j ≠ N.jx := fun hx => h ⟨hk, Or.inl hx⟩
    have hy : j ≠ N.jy := fun hy => h ⟨hk, Or.inr hy⟩
    rw [if_neg hx, if_neg hy]; rfl
  · rw [if_neg hk]; rfl

lemma ntSmGlReinsX_mk (u : H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    ntSmGlReinsX N δ h0 hmono hσ n (Neck.qPo 2 δ h0 hmono n u) =
      mulHL _ (mult_reinsCut σ (2 + n)) (shH (A.s0 (N.jx)) 0 u) := rfl

lemma ntSmGlReinsY_mk (u : H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    ntSmGlReinsY N δ h0 hmono hσ n (Neck.qNo 2 δ h0 hmono n u) =
      -mulHL _ (mult_reinsCut σ (2 + n)) (reflH (A.s0 (N.jy)) 0 u) := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma ntSmFibreBlocks_incl_snd (m : ℕ) (x : (fibreBlocks A δ h0 hmono) (m + 1))
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ((fibreBlocks A δ h0 hmono).incl m x).2 jk = (Neck.scCylOff 2 δ h0 hmono).incl m (x.2 jk) :=
  rfl

lemma ntSmGlReinsX_incl (m : ℕ) (p : (Neck.scHalfPosOff 2 δ h0 hmono) (m + 1)) :
    (Neck.scCylOff 2 δ h0 hmono).incl m (ntSmGlReinsX N δ h0 hmono hσ (m + 1) p) =
      ntSmGlReinsX N δ h0 hmono hσ m ((Neck.scHalfPosOff 2 δ h0 hmono).incl m p) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qPo 2 δ h0 hmono (m + 1) a = p := Submodule.mkQ_surjective _ p
  exact valCLM_injective rfl

lemma ntSmGlReinsY_incl (m : ℕ) (p : (Neck.scHalfNegOff 2 δ h0 hmono) (m + 1)) :
    (Neck.scCylOff 2 δ h0 hmono).incl m (ntSmGlReinsY N δ h0 hmono hσ (m + 1) p) =
      ntSmGlReinsY N δ h0 hmono hσ m ((Neck.scHalfNegOff 2 δ h0 hmono).incl m p) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qNo 2 δ h0 hmono (m + 1) a = p := Submodule.mkQ_surjective _ p
  exact valCLM_injective rfl

/-- The reinsertion commutes with the inclusions. -/
theorem ntSmGlReins_incl (m : ℕ) (v : (Neck.scFHat 2 δ h0 hmono) (m + 1)) :
    (fibreBlocks A δ h0 hmono).incl m (ntSmGlReins N δ h0 hmono hσ (m + 1) k v) =
      ntSmGlReins N δ h0 hmono hσ m k ((Neck.scFHat 2 δ h0 hmono).incl m v) := by
  refine Prod.ext ?_ (funext fun ⟨j, k'⟩ => ?_)
  · change ((finPiSc fun _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E) =>
      Neck.scCylOff 2 δ h0 hmono).incl m) 0 = 0
    exact map_zero _
  rw [ntSmFibreBlocks_incl_snd N]
  by_cases hk : k' = k
  · subst hk
    by_cases hx : j = N.jx
    · subst hx
      rw [ntSmGlReins_x N, ntSmGlReins_x N, ntSmGlReinsX_incl N]; rfl
    by_cases hy : j = N.jy
    · subst hy
      rw [ntSmGlReins_y N, ntSmGlReins_y N, ntSmGlReinsY_incl N]; rfl
    · have h : ¬ (k' = k' ∧ (j = N.jx ∨ j = N.jy)) := by tauto
      rw [ntSmGlReins_other N δ h0 hmono hσ _ _ h, ntSmGlReins_other N δ h0 hmono hσ _ _ h, map_zero]
  · have h : ¬ (k' = k ∧ (j = N.jx ∨ j = N.jy)) := fun h' => hk h'.1
    rw [ntSmGlReins_other N δ h0 hmono hσ _ _ h, ntSmGlReins_other N δ h0 hmono hσ _ _ h, map_zero]

include hσ in
/-- The reinsertion on level `n` agrees with level `0` along the inclusions. -/
theorem ntSmToBase_glReins (v : (Neck.scFHat 2 δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ntSmGlReins N δ h0 hmono hσ n k v) =
      ntSmGlReins N δ h0 hmono hσ 0 k ((Neck.scFHat 2 δ h0 hmono).toBase n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fibreBlocks A δ h0 hmono).toBase n
        ((fibreBlocks A δ h0 hmono).incl n (ntSmGlReins N δ h0 hmono hσ (n + 1) k v)) = _
    rw [ntSmGlReins_incl N, ih]
    rfl

lemma ntSmVan_glReinsX (p : (Neck.scHalfPosOff 2 δ h0 hmono) n) :
    Van (Iic σ) (valCLM _ _ (ntSmGlReinsX N δ h0 hmono hσ n p)) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qPo 2 δ h0 hmono n a = p := Submodule.mkQ_surjective _ p
  rw [ntSmGlReinsX_mk N]
  exact van_mulHL_of_zero _ (fun s hs => reinsCut_zero hs) _

lemma ntSmVan_glReinsY (p : (Neck.scHalfNegOff 2 δ h0 hmono) n) :
    Van (Iic σ) (valCLM _ _ (ntSmGlReinsY N δ h0 hmono hσ n p)) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qNo 2 δ h0 hmono n a = p := Submodule.mkQ_surjective _ p
  rw [ntSmGlReinsY_mk N, map_neg]
  exact Neck.van_neg (van_mulHL_of_zero _ (fun s hs => reinsCut_zero hs) _)

/-- **The reinsertion is carried by `s ≥ σ`** in the polar coordinates of the necks. -/
theorem ntSmIsFar_glReins (v : (Neck.scFHat 2 δ h0 hmono) 0) :
    ntSmIsFar σ (ntSmGlReins N δ h0 hmono hσ 0 k v) := by
  refine ⟨rfl, fun ⟨j, k'⟩ => ?_⟩
  by_cases h : k' = k ∧ (j = N.jx ∨ j = N.jy)
  · obtain ⟨rfl, hj | hj⟩ := h
    · subst hj; rw [ntSmGlReins_x N]; exact ntSmVan_glReinsX N δ h0 hmono hσ 0 _
    · subst hj; rw [ntSmGlReins_y N]; exact ntSmVan_glReinsY N δ h0 hmono hσ 0 _
  · rw [ntSmGlReins_other N δ h0 hmono hσ _ _ h]
    change Van _ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) 0)
    rw [map_zero]
    exact Neck.van_zero _

/-! ### The node pair -/

lemma ntSmNodePairF_fst (y : (fibreBlocks A δ h0 hmono) n) :
    (ntSmNodePairF N δ h0 hmono n k y).1 =
      Neck.qPo 2 δ h0 hmono n (shH (-A.s0 (N.jx)) 0 (y.2 (N.jx, k))) := rfl

lemma ntSmNodePairF_snd (y : (fibreBlocks A δ h0 hmono) n) :
    (ntSmNodePairF N δ h0 hmono n k y).2 =
      Neck.qNo 2 δ h0 hmono n (-reflH (A.s0 (N.jy)) 0 (y.2 (N.jy, k))) := rfl

/-- The node pair commutes with the inclusions. -/
theorem ntSmNodePairF_incl (m : ℕ) (y : (fibreBlocks A δ h0 hmono) (m + 1)) :
    (Neck.scFHat 2 δ h0 hmono).incl m (ntSmNodePairF N δ h0 hmono (m + 1) k y) =
      ntSmNodePairF N δ h0 hmono m k ((fibreBlocks A δ h0 hmono).incl m y) := by
  refine Prod.ext ?_ ?_
  · change Neck.qPo 2 δ h0 hmono m ((Neck.scCylOff 2 δ h0 hmono).incl m
        (shH (-A.s0 (N.jx)) 0 (y.2 (N.jx, k)))) =
      Neck.qPo 2 δ h0 hmono m (shH (-A.s0 (N.jx)) 0
        ((Neck.scCylOff 2 δ h0 hmono).incl m (y.2 (N.jx, k))))
    exact congrArg _ (valCLM_injective rfl)
  · change Neck.qNo 2 δ h0 hmono m ((Neck.scCylOff 2 δ h0 hmono).incl m
        (-reflH (A.s0 (N.jy)) 0 (y.2 (N.jy, k)))) =
      Neck.qNo 2 δ h0 hmono m (-reflH (A.s0 (N.jy)) 0
        ((Neck.scCylOff 2 δ h0 hmono).incl m (y.2 (N.jy, k))))
    exact congrArg _ (valCLM_injective rfl)

lemma ntSmFibreBlocks_sum_fst {ι : Type} (s : Finset ι) (f : ι → (fibreBlocks A δ h0 hmono) n) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum ((ContinuousLinearMap.fst ℝ _ _ : (fibreBlocks A δ h0 hmono) n →L[ℝ] _)) f s

lemma ntSmFibreBlocks_sum_snd {ι : Type} (s : Finset ι) (f : ι → (fibreBlocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (∑ i ∈ s, f i).2 jk = ∑ i ∈ s, (f i).2 jk :=
  map_sum (ntFibNeck δ h0 hmono n jk) f s

/-- **`∑_k L_k ∘ P_k = id`** on the tuples carried by `s ≥ σ + 1` in the necks at the node pair
(and `0` elsewhere). -/
theorem ntSmSum_glReins_nodePairF (z : (fibreBlocks A δ h0 hmono) 0) (hz : ntSmIsFar (σ + 1) z)
    (hzo : ∀ j k, j ≠ N.jx → j ≠ N.jy → z.2 (j, k) = 0) :
    ∑ k, ntSmGlReins N δ h0 hmono hσ 0 k (ntSmNodePairF N δ h0 hmono 0 k z) = z := by
  refine Prod.ext ?_ (funext fun ⟨j, k'⟩ => ?_)
  · rw [ntSmFibreBlocks_sum_fst N, hz.1]
    exact Finset.sum_eq_zero fun _ _ => rfl
  rw [ntSmFibreBlocks_sum_snd N, Finset.sum_eq_single k']
  · by_cases hx : j = N.jx
    · subst hx
      rw [ntSmGlReins_x N, ntSmNodePairF_fst N, ntSmGlReinsX_mk N]
      have e := Neck.shH_shH' (m := 2 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (A.s0 (N.jx)) 0
        (z.2 (N.jx, k'))
      rw [neg_zero] at e
      rw [e]
      exact mulHL_eq_self_of_van _ (fun s hs => reinsCut_one hs.le) (hz.2 _)
    by_cases hy : j = N.jy
    · subst hy
      rw [ntSmGlReins_y N, ntSmNodePairF_snd N, ntSmGlReinsY_mk N]
      have e : ∀ u : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0),
          -mulHL _ (mult_reinsCut σ (2 + 0)) (reflH (A.s0 (N.jy)) 0
            (-reflH (A.s0 (N.jy)) 0 u)) = mulHL _ (mult_reinsCut σ (2 + 0)) u := fun u => by
        rw [map_neg, Neck.reflH_reflH, map_neg, neg_neg]
      exact (e _).trans (mulHL_eq_self_of_van _ (fun s hs => reinsCut_one hs.le) (hz.2 _))
    · rw [ntSmGlReins_other N δ h0 hmono hσ _ _ (by tauto), hzo j k' hx hy]
  · intro k _ hk
    exact ntSmGlReins_other N δ h0 hmono hσ _ _ (fun h => hk h.1.symm) _
  · intro h; exact absurd (Finset.mem_univ _) h

end Reins

section Theta

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (N : NTSmPair A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ}
  (hR2 : 2 ≤ R) (ϑ : ℝ) (n : ℕ) (k : Fin (Module.finrank ℝ E))

include N

/-- **`P_k ∘ (1 - π̂_a) = (1 - π̂_a) ∘ P_k`**: the node pair of `ntThL y` is
`(1 - π̂_a)` of the node pair of `y` (both have hat gluing part `0` and hat anti-gluing part
`⊖̂_a y`; `Φ̂_a` is injective). -/
theorem ntSmNodePairF_glTheta (y : (fibreBlocks A δ h0 hmono) n) :
    ntSmNodePairF N δ h0 hmono n k (ntThL δ h0 hmono hβ R ϑ (N.jx) (N.jy) n y) =
      ntSmNodePairF N δ h0 hmono n k y -
        Neck.piHatLvl 2 δ h0 hmono hβ hR2 ϑ n (ntSmNodePairF N δ h0 hmono n k y) := by
  apply (Neck.hatGluingScIso 2 δ h0 hmono hβ hR2 ϑ n).injective
  change Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ n _ = Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ n _
  rw [map_sub, ntSmPhiHat_piHatLvl_nodePairF N, ntSmPhiHat_nodePairF N, ntSmPhiHat_nodePairF N,
    ntSmGlHat_theta (N.hxy), ntSmGlAnti_theta (N.hxy)]
  refine Prod.ext ?_ ?_
  · change Neck.qZo 2 δ h0 hmono (R := R) n 0 = _ - _
    rw [map_zero, sub_self]
  · exact (sub_zero _).symm

end Theta

end GWMemoir

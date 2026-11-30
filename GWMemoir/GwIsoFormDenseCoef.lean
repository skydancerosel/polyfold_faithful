import GWMemoir.GwIsoKDenseOp
import GWMemoir.LevelsNodesDense

/-!
# The forms gluing operator on one sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7, the fibre of
`(0,1)`-forms of class `(2+m, δ_m)`), §2.4 (p. 51), at a constant map, for a surface whose necks
satisfy `gwIsoKD_Charts`, as at the self-node `sphereNode`.

The operator `Φ` of `GWMemoir.LinearCRNodesDenseOp` is built there under `GlueCharts`, whose neck
charts have pairwise disjoint sources; on one sphere we use `gwIsoKD_Charts` instead, with the
gluing data `FormGlueN A` of `gwIsoKD_nonempty_glue`.  The proofs are those of
`GWMemoir.LinearCRNodesDenseGeo`, `GWMemoir.LinearCRNodesDenseCoef`,
`GWMemoir.LinearCRNodesDenseOp` and `GWMemoir.LevelsNodesDense`.

* `gwIsoFD_antiJ_dt`, `gwIsoFD_formAt_eq_polar`, `gwIsoFD_polar_eq_formAt`: forms read in disc
  charts and in the polar coordinates of the necks.
* `gwIsoFD_contDiff_cFN`, `gwIsoFD_contDiff_cDN`: the coefficients carrying the neck blocks into
  the disc blocks and back are smooth, supported in the domains of the changes of charts.
* `gwIsoFD_discOut`, `gwIsoFD_neckOut`, `gwIsoFD_glue`, **`gwIsoFD_phi`**: the operator `Φ`, on
  the disc blocks `½ (G + P G)`, on the neck blocks `G`, `G` the glued form read in the blocks.
* `gwIsoFD_phiL`, **`gwIsoFD_toBase_phiL`**: `Φ` on level `M`, commuting with the inclusions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Forms in polar coordinates -/

section Polar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m}

variable {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (hC : gwIsoKD_Charts A)
include hC

lemma gwIsoFD_mdifferentiableAt_polar (j : Fin A.nn) (x : ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x := by
  have h := (gwIsoKD_contMDiff_polarSh hC j 0 0 x).mdifferentiableAt (by simp)
  have e : polarSh A j 0 0 = X.polar (A.hol j) := by funext y; simp [polarSh]
  rwa [e] at h

lemma gwIsoFD_mfderiv_polarSh (j : Fin A.nn) (α β : ℝ) (y : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (polarSh A j α β) y =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) (y.1 + α, y.2 + β) := by
  have e : polarSh A j α β = fun y => X.polar (A.hol j) (y + (α, β)) := rfl
  rw [e, mfderiv_comp_add (gwIsoFD_mdifferentiableAt_polar hC j _)]
  rfl

lemma gwIsoFD_mfderiv_polar_add_int (j : Fin A.nn) (s t : ℝ) (n : ℤ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) (s, t + n) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) (s, t) := by
  have e : (fun y => X.polar (A.hol j) (y + (0, (n : ℝ)))) = X.polar (A.hol j) := by
    funext y
    rw [show y + (0, (n : ℝ)) = (y.1, y.2 + n) by ext <;> simp, polar_add_int]
  have h := mfderiv_comp_add (f := X.polar (A.hol j)) (y := (s, t)) (c := (0, (n : ℝ)))
    (gwIsoFD_mdifferentiableAt_polar hC j _)
  rw [e] at h
  rw [h]
  congr 1
  ext <;> simp

/-- For a form anti-linear at `σ(x)`, `ξ(∂_t σ) = -J ξ(∂_s σ)`. -/
lemma gwIsoFD_antiJ_dt (J : AlmostComplexStructure E Q) (j : Fin A.nn) (x : ℝ × ℝ) {ξ : Form E X}
    (hξ : ξ (X.polar (A.hol j) x) ∈ X.antiLinearForms J q (X.polar (A.hol j) x)) :
    ξ (X.polar (A.hol j) x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (0, 1)) =
      -J.J q (ξ (X.polar (A.hol j) x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (1, 0))) := by
  have hp : expPolar x ∈ (A.hol j).target := by rw [hC.target j]; trivial
  rw [(polar_deriv (A.isHol j) hp ((hC.smooth_symm j _).mdifferentiableAt (by simp))).2]
  have h1 := (NodalSurface.mem_antiLinearForms J X).1 hξ
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (1, 0))
  rw [h1, neg_neg]

variable (hT : ChartsOnto X)
include hT

/-- **`ξ(∂_d)` in the disc `i` at a point of the neck `j`**: `ε_i⁻¹ ξ(σ_*(Dψ e_d))`, with `ψ`
the change of charts `fDn` from the disc to the neck (rotated by `θ a`). -/
theorem gwIsoFD_formAt_eq_polar {i : Fin A.nd} {j : Fin A.nn} (a : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ UDn A i j a) (ξ : Form E X) (d : Fin 2) :
    formAt (fun _ : X.S => q) (A.center i) ξ (X.discPt (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1) =
      (A.ε i)⁻¹ • ξ (X.discPt (A.center i) (A.ε i) p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j))
          ((fDn A i j a p).1 + A.s0 j, (fDn A i j a p).2 + -thetaN a)
          (fderiv ℝ (fDn A i j a) p (dir2 d))) := by
  rw [formAt_single_eq hT _ (A.ε_pos i).ne']
  congr 2
  have hev : polarSh A j (A.s0 j) (-thetaN a) ∘ fDn A i j a =ᶠ[𝓝 p]
      X.discPt (A.center i) (A.ε i) := by
    filter_upwards [(gwIsoKD_isOpen_UDn hC hT i j a).mem_nhds hp] with p' hp'
    have h2 : cSgn a * wN A i j p' ∈ Complex.slitPlane := hp'.2
    exact gwIsoKD_polarSh_fDn hC a hp'.1 (right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2))
  rw [← hev.mfderiv_eq]
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fDn A i j a) p :=
    ((gwIsoKD_contDiffAt_fDn hC hT a hp).differentiableAt (by simp)).mdifferentiableAt
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (polarSh A j (A.s0 j) (-thetaN a))
      (fDn A i j a p) := (gwIsoKD_contMDiff_polarSh hC j _ _ _).mdifferentiableAt (by simp)
  rw [mfderiv_comp p hg hf, mfderiv_eq_fderiv, gwIsoFD_mfderiv_polarSh hC]
  rfl

/-- **`ξ(σ_* w)` at a point of the disc `i`**: `∑_d (D(chart_i ∘ σ) w)_d ξ(∂_d)`. -/
theorem gwIsoFD_polar_eq_formAt (i : Fin A.nd) (j : Fin A.nn) (α β : ℝ) {z : ℝ × ℝ}
    (hz : polarSh A j α β z ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source) (ξ : Form E X)
    (w : ℝ × ℝ) :
    ξ (polarSh A j α β z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (polarSh A j α β) z w) =
      ∑ d : Fin 2, (fderiv ℝ (fun z => extChartAt 𝓘(ℝ, E2) (A.center i) (polarSh A j α β z))
        z w) d • formAt (fun _ : X.S => q) (A.center i) ξ (polarSh A j α β z)
          (EuclideanSpace.single d 1) := by
  rw [form_mfderiv (q := q) ξ
    ((gwIsoKD_contMDiff_polarSh hC j α β z).mdifferentiableAt (by simp)) _ hz w,
    formAt_expand]

end Polar

/-! ## 2. The coefficients -/

section Coef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (hC : gwIsoKD_Charts A) (hT : ChartsOnto X)
include hC hT

lemma gwIsoFD_contDiffOn_mNf (J₀ : E →L[ℝ] E) (i : Fin A.nd) (j : Fin A.nn) (a d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (mNf A J₀ i j a d k l) (UDn A i j a) := by
  intro p hp
  have hF : ContDiffAt ℝ ∞ (fun p => fderiv ℝ (fDn A i j a) p (dir2 d)) p :=
    ((gwIsoKD_contDiffAt_fDn hC hT a hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h1 : ContDiffAt ℝ ∞ (fun p => (fderiv ℝ (fDn A i j a) p (dir2 d)).1) p :=
    contDiff_fst.contDiffAt.comp p hF
  have h2 : ContDiffAt ℝ ∞ (fun p => (fderiv ℝ (fDn A i j a) p (dir2 d)).2) p :=
    contDiff_snd.contDiffAt.comp p hF
  refine ContDiffAt.contDiffWithinAt ?_
  unfold mNf
  split_ifs
  · exact contDiffAt_const.mul (h1.sub (contDiffAt_const.mul h2))
  · exact contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul h2))

lemma gwIsoFD_contDiff_cFN (J₀ : E →L[ℝ] E) (i : Fin A.nd) (j : Fin A.nn) (a d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (cFN A J₀ i j a d k l) :=
  contDiff_mul_of_tsupport (gwIsoKD_contDiff_bNf hC hT i j a) (gwIsoKD_isOpen_UDn hC hT i j a)
    ((gwIsoKD_tsupport_bNf_sub hC hT i j a).trans (gwIsoKD_KDn_sub_UDn hC hT i j a))
    (gwIsoFD_contDiffOn_mNf hC hT J₀ i j a d k l)

lemma gwIsoFD_tsupport_cFN_sub (J₀ : E →L[ℝ] E) (i : Fin A.nd) (j : Fin A.nn) (a d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) : tsupport (cFN A J₀ i j a d k l) ⊆ KDn A i j a :=
  tsupport_mul_sub.trans (gwIsoKD_tsupport_bNf_sub hC hT i j a)

lemma gwIsoFD_contDiffOn_mDf (J₀ : E →L[ℝ] E) (j : Fin A.nn) (i : Fin A.nd) (a d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (mDf A J₀ j i a d k l) (UDd A j i a) := by
  intro y hy
  have hc : ContDiffAt ℝ ∞
      (fun y => extChartAt 𝓘(ℝ, E2) (A.center i) (polarSh A j 0 (thetaN a) y)) y := by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (A.center i))
        (polarSh A j 0 (thetaN a) y) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hy.2)
    exact contMDiffAt_iff_contDiffAt.1 (h1.comp y (gwIsoKD_contMDiff_polarSh hC j 0 _ y))
  have hF : ∀ w : ℝ × ℝ, ContDiffAt ℝ ∞ (fun y => jDf A i j a w y d) y := fun w =>
    (EuclideanSpace.proj d : E2 →L[ℝ] ℝ).contDiff.contDiffAt.comp y
      ((hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  refine ContDiffAt.contDiffWithinAt ?_
  unfold mDf
  split_ifs
  · exact contDiffAt_const.mul ((hF _).add (contDiffAt_const.mul (hF _)))
  · exact contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul (hF _)))

lemma gwIsoFD_contDiff_cDN (J₀ : E →L[ℝ] E) (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2)
    (ρ : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯) (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i))
    (hρn : ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 → ρ (X.polar (A.hol j) p) = 0) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (cDN A J₀ j i a ρ d k l) :=
  contDiff_mul_of_tsupport (gwIsoKD_contDiff_bDf hC hT j i a ρ hρ) (gwIsoKD_isOpen_UDd hC hT j i a)
    ((gwIsoKD_tsupport_bDf_sub hC hT j i a hρn).trans (gwIsoKD_KDd_sub_UDd hC hT a hρ))
    (gwIsoFD_contDiffOn_mDf hC hT J₀ j i a d k l)

lemma gwIsoFD_tsupport_cDN_sub (J₀ : E →L[ℝ] E) (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2)
    {ρ : X.S → ℝ} (hρn : ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 → ρ (X.polar (A.hol j) p) = 0)
    (d : Fin 2) (k l : Fin (Module.finrank ℝ E)) :
    tsupport (cDN A J₀ j i a ρ d k l) ⊆ KDd A j a ρ :=
  tsupport_mul_sub.trans (gwIsoKD_tsupport_bDf_sub hC hT j i a hρn)

end Coef

/-! ## 3. The operator on level `0` -/

section Operator

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q : Q}
  {A : SectionAtlas (E := E) X (fun _ => q)} (hC : gwIsoKD_Charts A) (F : FormGlueN A)
  (J₀ : E →L[ℝ] E) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hC hT in
lemma gwIsoFD_hsN (i : Fin A.nd) (j : Fin A.nn) (a d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) : tsupport (cFN A J₀ i j a d k l) ⊆ (F.Dn i j a).K := by
  rw [F.hDnK]; exact gwIsoFD_tsupport_cFN_sub hC hT J₀ i j a d k l

include hC hT in
lemma gwIsoFD_hsD (j : Fin A.nn) (i : Fin A.nd) (a d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) :
    tsupport (cDN A J₀ j i a (F.ρ i) d k l) ⊆ (F.Dd j i a).K := by
  rw [F.hDdK]; exact gwIsoFD_tsupport_cDN_sub hC hT J₀ j i a (F.hρn i j) d k l

/-- The disc block `o` of the glued form: the changes of disc charts (`fBlock`) and the neck
blocks carried into the disc. -/
def gwIsoFD_discOut (o : Ix A) :
    (fibreBlocks A δ h0 hmono) 0 →L[ℝ] H 2 (Neck.δ_nonneg δ h0 hmono 0) :=
  fBlock δ h0 hmono (fun o t => F.D o.1 t.1) (aG A (fun j => F.ρ j)) (F.hcG hT) (F.hsG hT)
      (srcG A) 0 o +
    ∑ j, ∑ a, ∑ l, ((F.Dn o.1 j a).op 2 (Neck.δ_nonneg δ h0 hmono 0)
      (gwIsoFD_contDiff_cFN hC hT J₀ o.1 j a o.2.1 o.2.2 l)
      (gwIsoFD_hsN hT hC F J₀ o.1 j a o.2.1 o.2.2 l)
      (Neck.δ_nonneg δ h0 hmono 0)).comp
        ((Neck.shH (-A.s0 j) (thetaN a)).comp
          ((ContinuousLinearMap.proj (j, l)).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The neck block `(j, k)` of the projected glued form: `χ_j` times the neck block, and the
disc blocks carried into the neck. -/
def gwIsoFD_neckOut (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) 0 →L[ℝ] H 2 (Neck.δ_nonneg δ h0 hmono 0) :=
  (Neck.mulHL (chiN (A.s0 jk.1)) (mult_chiN _ 2)).comp
      ((ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _)) +
    ∑ i, ∑ a, ∑ d, ∑ l, (Neck.shH 0 (thetaN a)).comp
      (((F.Dd jk.1 i a).op 2 (Neck.δ_nonneg δ h0 hmono 0)
        (gwIsoFD_contDiff_cDN hC hT J₀ jk.1 i a (F.ρ i) (F.hρ i) (F.hρn i jk.1) d jk.2 l)
        (gwIsoFD_hsD hT hC F J₀ jk.1 i a d jk.2 l) (Neck.δ_nonneg δ h0 hmono 0)).comp
          ((ContinuousLinearMap.proj (i, d, l)).comp (ContinuousLinearMap.fst ℝ _ _)))

/-- The glued form, read in the blocks. -/
def gwIsoFD_glue : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  (ContinuousLinearMap.pi fun o => gwIsoFD_discOut hT hC F J₀ δ h0 hmono o).prod
    (ContinuousLinearMap.pi fun jk => gwIsoFD_neckOut hT hC F J₀ δ h0 hmono jk)

/-- **The operator `Φ`**: on the disc blocks `½ (G + P G)`, on the neck blocks `G`. -/
def gwIsoFD_phi : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  ((ContinuousLinearMap.fst ℝ _ _).comp ((1 / 2 : ℝ) • (gwIsoFD_glue hT hC F J₀ δ h0 hmono +
      (projPN hT J₀ δ h0 hmono).comp (gwIsoFD_glue hT hC F J₀ δ h0 hmono)))).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (gwIsoFD_glue hT hC F J₀ δ h0 hmono))

end Operator

/-! ## 4. The operator on level `M` -/

section OperatorL

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q : Q}
  {A : SectionAtlas (E := E) X (fun _ => q)} (hC : gwIsoKD_Charts A) (F : FormGlueN A)
  (J₀ : E →L[ℝ] E) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (M : ℕ)

/-- The disc block `o` of the glued form on level `M`. -/
def gwIsoFD_discOutL (o : Ix A) :
    (fibreBlocks A δ h0 hmono) M →L[ℝ] H (2 + M) (Neck.δ_nonneg δ h0 hmono M) :=
  fBlock δ h0 hmono (fun o t => F.D o.1 t.1) (aG A (fun j => F.ρ j)) (F.hcG hT) (F.hsG hT)
      (srcG A) M o +
    ∑ j, ∑ a, ∑ l, ((F.Dn o.1 j a).op (2 + M) (Neck.δ_nonneg δ h0 hmono M)
      (gwIsoFD_contDiff_cFN hC hT J₀ o.1 j a o.2.1 o.2.2 l)
      (gwIsoFD_hsN hT hC F J₀ o.1 j a o.2.1 o.2.2 l)
      (Neck.δ_nonneg δ h0 hmono M)).comp
        ((Neck.shH (-A.s0 j) (thetaN a)).comp
          ((ContinuousLinearMap.proj (j, l)).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The neck block `(j, k)` of the glued form on level `M`. -/
def gwIsoFD_neckOutL (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) M →L[ℝ] H (2 + M) (Neck.δ_nonneg δ h0 hmono M) :=
  (Neck.mulHL (chiN (A.s0 jk.1)) (mult_chiN _ (2 + M))).comp
      ((ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _)) +
    ∑ i, ∑ a, ∑ d, ∑ l, (Neck.shH 0 (thetaN a)).comp
      (((F.Dd jk.1 i a).op (2 + M) (Neck.δ_nonneg δ h0 hmono M)
        (gwIsoFD_contDiff_cDN hC hT J₀ jk.1 i a (F.ρ i) (F.hρ i) (F.hρn i jk.1) d jk.2 l)
        (gwIsoFD_hsD hT hC F J₀ jk.1 i a d jk.2 l) (Neck.δ_nonneg δ h0 hmono M)).comp
          ((ContinuousLinearMap.proj (i, d, l)).comp (ContinuousLinearMap.fst ℝ _ _)))

/-- The glued form on level `M`. -/
def gwIsoFD_glueL : (fibreBlocks A δ h0 hmono) M →L[ℝ] (fibreBlocks A δ h0 hmono) M :=
  (ContinuousLinearMap.pi fun o => gwIsoFD_discOutL hT hC F J₀ δ h0 hmono M o).prod
    (ContinuousLinearMap.pi fun jk => gwIsoFD_neckOutL hT hC F J₀ δ h0 hmono M jk)

/-- **The operator `Φ` on level `M`**. -/
def gwIsoFD_phiL : (fibreBlocks A δ h0 hmono) M →L[ℝ] (fibreBlocks A δ h0 hmono) M :=
  ((ContinuousLinearMap.fst ℝ _ _).comp ((1 / 2 : ℝ) • (gwIsoFD_glueL hT hC F J₀ δ h0 hmono M +
      (fOp δ h0 hmono (fun _ _ => idCC) (aPI A J₀) (fun _ _ => contDiff_aP hT J₀ _ _ _ _ _ _)
        (fun _ _ => tsupport_aP J₀ _ _ _ _ _ _) (srcP A) M).comp
          (gwIsoFD_glueL hT hC F J₀ δ h0 hmono M)))).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (gwIsoFD_glueL hT hC F J₀ δ h0 hmono M))

lemma gwIsoFD_valEqF_discOutL (o : Ix A) :
    ValEqF M (gwIsoFD_discOutL hT hC F J₀ δ h0 hmono M o)
      (gwIsoFD_discOut hT hC F J₀ δ h0 hmono o) :=
  (ValEqF.sum _ fun _ => (valEq_op _ _ _).compF (valEqF_projFst δ h0 hmono M _)).add
    (ValEqF.sum _ fun _ => ValEqF.sum _ fun _ => ValEqF.sum _ fun _ =>
      (valEq_op _ _ _).compF ((valEq_shH _ _).compF (valEqF_projSnd δ h0 hmono M _)))

lemma gwIsoFD_valEqF_neckOutL (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ValEqF M (gwIsoFD_neckOutL hT hC F J₀ δ h0 hmono M jk)
      (gwIsoFD_neckOut hT hC F J₀ δ h0 hmono jk) :=
  ((valEq_mulHL _ _).compF (valEqF_projSnd δ h0 hmono M jk)).add
    (ValEqF.sum _ fun _ => ValEqF.sum _ fun _ => ValEqF.sum _ fun _ => ValEqF.sum _ fun _ =>
      (valEq_shH _ _).compF ((valEq_op _ _ _).compF (valEqF_projFst δ h0 hmono M _)))

lemma gwIsoFD_toBase_glueL (y : (fibreBlocks A δ h0 hmono) M) :
    (fibreBlocks A δ h0 hmono).toBase M (gwIsoFD_glueL hT hC F J₀ δ h0 hmono M y) =
      gwIsoFD_glue hT hC F J₀ δ h0 hmono ((fibreBlocks A δ h0 hmono).toBase M y) :=
  fibre_ext_val δ h0 hmono (fun o => by
      rw [val_fibre_toBase]; exact gwIsoFD_valEqF_discOutL hT hC F J₀ δ h0 hmono M o y)
    (fun jk => by
      rw [val_fibreNeck_toBase]; exact gwIsoFD_valEqF_neckOutL hT hC F J₀ δ h0 hmono M jk y)

/-- **`Φ` on level `M` agrees with `Φ` on level `0` along the inclusions.** -/
theorem gwIsoFD_toBase_phiL (y : (fibreBlocks A δ h0 hmono) M) :
    (fibreBlocks A δ h0 hmono).toBase M (gwIsoFD_phiL hT hC F J₀ δ h0 hmono M y) =
      gwIsoFD_phi hT hC F J₀ δ h0 hmono ((fibreBlocks A δ h0 hmono).toBase M y) := by
  set g := gwIsoFD_glueL hT hC F J₀ δ h0 hmono M y
  set Z : (fibreBlocks A δ h0 hmono) M := (1 / 2 : ℝ) • (g + fOp δ h0 hmono (fun _ _ => idCC)
    (aPI A J₀) (fun _ _ => contDiff_aP hT J₀ _ _ _ _ _ _) (fun _ _ => tsupport_aP J₀ _ _ _ _ _ _)
    (srcP A) M g)
  have hZ : (fibreBlocks A δ h0 hmono).toBase M Z = (1 / 2 : ℝ) •
      (gwIsoFD_glue hT hC F J₀ δ h0 hmono ((fibreBlocks A δ h0 hmono).toBase M y) +
        projPN hT J₀ δ h0 hmono (gwIsoFD_glue hT hC F J₀ δ h0 hmono
          ((fibreBlocks A δ h0 hmono).toBase M y))) := by
    have h1 := toBase_fOpN δ h0 hmono M (D := fun _ _ => idCC) (a := aPI A J₀)
      (fun _ _ => contDiff_aP hT J₀ _ _ _ _ _ _) (fun _ _ => tsupport_aP J₀ _ _ _ _ _ _) (srcP A) g
    rw [map_smul, map_add, h1, gwIsoFD_toBase_glueL]
    rfl
  refine fibre_ext_val δ h0 hmono (fun o => ?_) (fun jk => ?_)
  · rw [val_fibre_toBase]
    have h := congrArg (fun w : (fibreBlocks A δ h0 hmono) 0 => H.val (w.1 o)) hZ
    rw [val_fibre_toBase] at h
    exact h
  · rw [val_fibreNeck_toBase]
    have h := congrArg (fun w : (fibreBlocks A δ h0 hmono) 0 => H.val (w.2 jk))
      (gwIsoFD_toBase_glueL hT hC F J₀ δ h0 hmono M y)
    rw [val_fibreNeck_toBase] at h
    exact h

end OperatorL

end GWMemoir

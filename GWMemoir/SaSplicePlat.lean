import GWMemoir.SaSecFar
import GWMemoir.GlueThetaReduction

/-!
# The plateau section near the node lies in `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the space
`H^{3,δ₀}_c(S, u*TQ)`, p. 66) and §2.4 (the splicing, pp. 49–50), at the constant map `u ≡ q`
from two spheres joined at a node (`twoSpheres`).

The splicing `π_a` changes the asymptotic constant of a section: `(1 - π_a)` has constant part
`-c'` with `c' = ½([r⁺]_{R/2} + [r⁻]_{-R/2})`.  On the section itself the change is carried by the
far part of the necks, and near the node it is the constant `c'`.  The tuples of such sections
are the far tuples (`GWMemoir.SaSecFar`) plus multiples of one plateau tuple per coordinate.

* `SaPlFn σ S e F`: `F` smooth, `1`-periodic, `0` for `s ≤ σ` and `e` for `s ≥ S`.
* `saPlSec j F e`: the section `y ↦ F(log(φ_j y) - s₀)` on the source of the neck chart `φ_j` off
  the nodal point, `e` at the nodal point, `0` off the source.  It is continuous
  (`continuous_saPlSec`).
* `saPlat F e = ∑_j saPlSec j F e`: continuous, with the value `e` at every nodal point, so its
  values match at the nodal pair (`isMatchingSection_saPlat`).
* `saEPsi σ (s) = β(s) - β(s - σ)` (`β` the smooth transition): the test function by which the
  representatives of the plateau `β(s - σ) e` differ from the constant `e` on the neck.
* **`saPlTup_mem_sectionsSub`**: for `σ` beyond the closed discs, the tuple with no disc blocks,
  constants `e_k*(e)` and remainders `-e_k*(e) · saEPsi σ` at every neck represents the
  continuous section `saPlat (β(· - σ) e) e`, so it lies in `H^{3,δ₀}_c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section SaPlat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}

/-! ## 1. The plateau functions and their sections -/

/-- **The plateau functions**: smooth, `1`-periodic in `t`, `0` for `s ≤ σ`, `e` for `s ≥ S`. -/
structure SaPlFn (σ S : ℝ) (e : E) (F : ℝ × ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ F
  periodic : ∀ s t, F (s, t + 1) = F (s, t)
  near : ∀ s t, s ≤ σ → F (s, t) = 0
  far : ∀ s t, S ≤ s → F (s, t) = e

variable (A) in
open Classical in
/-- **The plateau section of `F` on the neck `j`**: `F(log(φ_j y) - s₀)` on the source of the neck
chart off the nodal point, `e` at the nodal point, `0` off the source. -/
def saPlSec (j : Fin A.nn) (F : ℝ × ℝ → E) (e : E) : Section E twoSpheres := fun y =>
  if y ∈ (A.hol j).source ∧ A.hol j y ≠ 0 then F (logE (A.hol j y) + (-A.s0 j, 0))
  else if y ∈ (A.hol j).source then e else 0

variable (hG : GlueCharts A)

lemma saPlSec_of_mem {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} {y : twoSpheres.S}
    (hy : y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) :
    saPlSec A j F e y = F (logE (A.hol j y) + (-A.s0 j, 0)) := by
  simp only [saPlSec, if_pos hy]

lemma saPlSec_of_zero {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} {y : twoSpheres.S}
    (hs : y ∈ (A.hol j).source) (h0 : A.hol j y = 0) : saPlSec A j F e y = e := by
  have : ¬ (y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) := fun h => h.2 h0
  simp only [saPlSec, if_neg this, if_pos hs]

lemma saPlSec_of_not_mem {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} {y : twoSpheres.S}
    (hs : y ∉ (A.hol j).source) : saPlSec A j F e y = 0 := by
  have : ¬ (y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) := fun h => hs h.1
  simp only [saPlSec, if_neg this, if_neg hs]

/-- At the nodal point of its neck the plateau section is `e`. -/
lemma saPlSec_node (j : Fin A.nn) (F : ℝ × ℝ → E) (e : E) : saPlSec A j F e (A.node j) = e :=
  saPlSec_of_zero (A.isHol j).1 (A.isHol j).2.1

/-- Where the plateau section is not `0`, the point lies in the source and either it is the
nodal point or it lies on the far part `s > σ`. -/
lemma saPlSec_ne_zero {σ S : ℝ} {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F)
    {y : twoSpheres.S} (hy : saPlSec A j F e y ≠ 0) :
    y ∈ (A.hol j).source ∧ (A.hol j y = 0 ∨
      (A.hol j y ≠ 0 ∧ σ < -Real.log ‖A.hol j y‖ / (2 * Real.pi) - A.s0 j)) := by
  by_cases hs : y ∈ (A.hol j).source
  · refine ⟨hs, ?_⟩
    by_cases h0 : A.hol j y = 0
    · exact Or.inl h0
    · refine Or.inr ⟨h0, ?_⟩
      rw [saPlSec_of_mem ⟨hs, h0⟩] at hy
      by_contra hle
      refine hy (hF.near _ _ ?_)
      simp only [logE_fst]
      linarith [not_lt.1 hle]
  · exact absurd (saPlSec_of_not_mem hs) hy

include hG in
/-- **In the polar coordinates of its neck the plateau section reads `F`.** -/
lemma saPlSec_polar {σ S : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F)
    (p : ℝ × ℝ) : saPlSec A j F e (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)) = F p := by
  have ht : expPolar (p.1 + A.s0 j, p.2) ∈ (A.hol j).target := by rw [hG.target j]; trivial
  have hw : A.hol j (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)) =
      expPolar (p.1 + A.s0 j, p.2) := (A.hol j).right_inv ht
  rw [saPlSec_of_mem ⟨twoSpheres.polar_mem_source ht, by rw [hw]; exact expPolar_ne_zero _⟩, hw]
  have hper : ∀ s t, (fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) (s, t + 1) =
      (fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) (s, t) := fun s t => by
    simp only [Prod.mk_add_mk, add_zero]
    exact hF.periodic _ _
  have := comp_logE_expPolar (F := fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) hper
    (p.1 + A.s0 j, p.2)
  rw [this]
  congr 1
  ext <;> simp

include hG in
/-- Off the source of its neck chart the plateau section vanishes; the necks are disjoint. -/
lemma saPlSec_of_other {j j' : Fin A.nn} (h : j' ≠ j) (F : ℝ × ℝ → E) (e : E)
    {y : twoSpheres.S} (hy : y ∈ (A.hol j').source) : saPlSec A j F e y = 0 :=
  saPlSec_of_not_mem fun h' => Set.disjoint_left.1 (hG.disjoint j j' (Ne.symm h)) h' hy

include hG in
/-- **The plateau section is continuous**: on the source of the neck chart it is
`F ∘ log ∘ φ_j` off the nodal point and `e` near it, and it vanishes off a compact disc of the
source. -/
theorem continuous_saPlSec {σ S : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} {e : E}
    (hF : SaPlFn σ S e F) : Continuous (saPlSec A j F e) := by
  set U : Set twoSpheres.S := (A.hol j).source with hU
  have hUo : IsOpen U := (A.hol j).open_source
  set G : ℝ × ℝ → E := fun x => F (x + (-A.s0 j, 0)) with hGdef
  have hGs : ContDiff ℝ ∞ G := hF.smooth.comp (contDiff_id.add contDiff_const)
  have hGp : ∀ s t, G (s, t + 1) = G (s, t) := fun s t => by
    simp only [hGdef, Prod.mk_add_mk, add_zero]; exact hF.periodic _ _
  have hπ : 0 < 2 * Real.pi := by positivity
  have hcont : ContinuousOn (saPlSec A j F e) U := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hw : A.hol j y = 0
    · -- near the nodal point the section is `e`
      set r₀ := Real.exp (-2 * Real.pi * (S + A.s0 j)) with hr₀
      have hr₀p : 0 < r₀ := Real.exp_pos _
      have hN : (A.hol j).source ∩ A.hol j ⁻¹' Metric.ball 0 r₀ ∈ 𝓝 y :=
        ((A.hol j).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
          ⟨hy, by simp [hw, hr₀p]⟩
      refine (continuousAt_const (y := e)).congr ?_
      filter_upwards [hN] with z hz
      by_cases hz0 : A.hol j z = 0
      · exact (saPlSec_of_zero hz.1 hz0).symm
      · rw [saPlSec_of_mem ⟨hz.1, hz0⟩]
        symm
        refine hF.far _ _ ?_
        have hpos : 0 < ‖A.hol j z‖ := norm_pos_iff.2 hz0
        have hlt : ‖A.hol j z‖ < r₀ := by simpa using hz.2
        have h2 : Real.log ‖A.hol j z‖ < -2 * Real.pi * (S + A.s0 j) :=
          (Real.log_lt_iff_lt_exp hpos).2 hlt
        have h3 : S + A.s0 j < -Real.log ‖A.hol j z‖ / (2 * Real.pi) := by
          rw [lt_div_iff₀ hπ]; linarith
        simp only [logE_fst]
        linarith
    · have h1 : ContinuousAt (fun y => G (logE (A.hol j y))) y :=
        (contDiffAt_comp_logE hGs hGp hw).continuousAt.comp ((A.hol j).continuousAt hy)
      have hUo' : IsOpen ((A.hol j).source ∩ A.hol j ⁻¹' {0}ᶜ) :=
        (A.hol j).isOpen_inter_preimage isOpen_compl_singleton
      refine h1.congr ?_
      filter_upwards [hUo'.mem_nhds ⟨hy, hw⟩] with z hz
      rw [saPlSec_of_mem ⟨hz.1, hz.2⟩]
  set r₂ := Real.exp (-2 * Real.pi * (σ + A.s0 j))
  set K : Set twoSpheres.S := (A.hol j).symm '' Metric.closedBall 0 r₂
  have hK : IsCompact K := (isCompact_closedBall 0 r₂).image (hG.smooth_symm j).continuous
  have hsupp : support (saPlSec A j F e) ⊆ K := by
    intro y hy
    obtain ⟨hs, hw⟩ := saPlSec_ne_zero hF hy
    refine ⟨A.hol j y, ?_, (A.hol j).left_inv hs⟩
    rcases hw with hw | ⟨hw, hσ⟩
    · simp only [hw, Metric.mem_closedBall, dist_self]; exact (Real.exp_pos _).le
    · have hpos : 0 < ‖A.hol j y‖ := norm_pos_iff.2 hw
      have h2 : Real.log ‖A.hol j y‖ < -2 * Real.pi * (σ + A.s0 j) := by
        have := (lt_div_iff₀ hπ).1 (show σ + A.s0 j < -Real.log ‖A.hol j y‖ / (2 * Real.pi) by
          linarith)
        linarith
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact ((Real.log_lt_iff_lt_exp hpos).1 h2).le
  have hKU : K ⊆ U := by
    rintro _ ⟨w, -, rfl⟩
    have ht : w ∈ (A.hol j).target := by rw [hG.target j]; trivial
    exact (A.hol j).map_target ht
  exact hcont.continuous_of_tsupport_subset hUo
    ((closure_minimal hsupp hK.isClosed).trans hKU)

variable (A) in
/-- **The plateau section** `∑_j saPlSec j F e`. -/
def saPlat (F : ℝ × ℝ → E) (e : E) : Section E twoSpheres := fun y => ∑ j, saPlSec A j F e y

include hG in
/-- At every nodal point the plateau section is `e`. -/
lemma saPlat_node (F : ℝ × ℝ → E) (e : E) (j : Fin A.nn) : saPlat A F e (A.node j) = e := by
  simp only [saPlat]
  rw [Finset.sum_eq_single j (fun j' _ h => saPlSec_of_other hG (Ne.symm h) F e (A.isHol j).1)
    (fun h => absurd (Finset.mem_univ j) h), saPlSec_node]

include hG in
/-- In the polar coordinates of the neck `j` the plateau section reads `F`. -/
lemma saPlat_polar {σ S : ℝ} {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F) (j : Fin A.nn)
    (p : ℝ × ℝ) : saPlat A F e (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)) = F p := by
  have ht : expPolar (p.1 + A.s0 j, p.2) ∈ (A.hol j).target := by rw [hG.target j]; trivial
  simp only [saPlat]
  rw [Finset.sum_eq_single j (fun j' _ h => saPlSec_of_other hG (Ne.symm h) F e
    (twoSpheres.polar_mem_source ht)) (fun h => absurd (Finset.mem_univ j) h),
    saPlSec_polar hG j hF p]

include hG in
lemma isContSection_saPlat {σ S : ℝ} {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F) :
    IsContSection (fun _ => q) (saPlat A F e) := fun x => by
  simp only [tcc_const (q := q)]
  exact (continuous_finsetSum _ fun j _ => continuous_saPlSec hG j hF).continuousAt

include hG in
lemma isMatchingSection_saPlat (F : ℝ × ℝ → E) (e : E) :
    IsMatchingSection twoSpheres (saPlat A F e) := by
  intro x y hxy
  obtain ⟨jx, hjx⟩ := A.nodal_node _ hxy x (Sym2.mem_mk_left x y)
  obtain ⟨jy, hjy⟩ := A.nodal_node _ hxy y (Sym2.mem_mk_right x y)
  rw [← hjx, ← hjy, saPlat_node hG, saPlat_node hG]

/-! ## 2. The plateau `β(s - σ) e` and its representatives -/

/-- `β(s) - β(s - σ)`: the difference of the cut-off of the neck representatives and the
plateau. -/
def saEPsi (σ : ℝ) (s : ℝ) : ℝ := Real.smoothTransition s - reinsCut σ s

lemma contDiff_saEPsi (σ : ℝ) : ContDiff ℝ ∞ (saEPsi σ) :=
  (Real.smoothTransition.contDiff (n := ⊤)).sub
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const))

lemma saEPsi_zero {σ : ℝ} (hσ : 0 ≤ σ) {s : ℝ} (hs : s ∉ Ioo 0 (σ + 1)) : saEPsi σ s = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hs
  rcases hs with hs | hs
  · simp only [saEPsi, Real.smoothTransition.zero_of_nonpos hs,
      reinsCut_zero (show s ≤ σ by linarith), sub_zero]
  · simp only [saEPsi, Real.smoothTransition.one_of_one_le (show 1 ≤ s by linarith),
      reinsCut_one hs, sub_self]

lemma isTest_saEPsi {σ : ℝ} (hσ : 0 ≤ σ) : IsTest fun x : ℝ × ℝ => saEPsi σ x.1 :=
  isTest_of_s (contDiff_saEPsi σ) (R := σ + 1) fun s hs =>
    saEPsi_zero hσ fun h => by
      have := abs_lt.2 ⟨by linarith [h.1], h.2⟩
      linarith

/-- The plateau `β(s - σ) e`. -/
def saPlF (σ : ℝ) (e : E) : ℝ × ℝ → E := fun x => reinsCut σ x.1 • e

lemma saPlFn_saPlF (σ : ℝ) (e : E) : SaPlFn σ (σ + 1) e (saPlF σ e) where
  smooth := (((Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_id.sub contDiff_const)).comp contDiff_fst).smul contDiff_const
  periodic _ _ := rfl
  near s t hs := by simp only [saPlF, reinsCut_zero hs, zero_smul]
  far s t hs := by simp only [saPlF, reinsCut_one hs, one_smul]

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (A δ h0 hmono) in
/-- **The plateau tuple of `e`**: no disc blocks; at every neck the constants `e_k*(e)` and the
remainders `-e_k*(e) · saEPsi σ`. -/
def saPlTup {σ : ℝ} (hσ : 0 ≤ σ) (e : E) : (blocks A δ h0 hmono) 0 :=
  (0, fun jk => (crd jk.2 e,
    -(crd jk.2 e) • toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ)))

include hG in
/-- **The plateau section vanishes on the closed discs** when `σ + s₀` lies beyond them. -/
lemma saPlat_disc {σ σ₁ S : ℝ} (hσ₁ : FarBound A σ₁) (hj : ∀ j, σ₁ ≤ σ + A.s0 j)
    (h1 : 1 ≤ σ) {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F) (i : Fin A.nd) {p : ℝ × ℝ}
    (hp : p ∈ closedDisc) : saPlat A F e (twoSpheres.discPt (A.center i) (A.ε i) p) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_contra hne
  obtain ⟨hs, hw⟩ := saPlSec_ne_zero hF hne
  rcases hw with hw | ⟨hw, hσ⟩
  · exact wN_ne_zero hG twoSpheres_chartsOnto hp hs hw
  obtain ⟨a, ha⟩ := mem_secT_some (A.hol j (twoSpheres.discPt (A.center i) (A.ε i) p))
  have hK : p ∈ KDn A i j a := by
    refine ⟨hp, subset_tsupport _ (mem_support.2 ?_), ha⟩
    rw [chiSN_eq_one_of hs hw (by linarith [hj j])]
    exact one_ne_zero
  have := hσ₁.2 i j a p hK
  simp only [wN] at this
  linarith [hj j]

include hG in
/-- **The representatives of the plateau section**: the plateau tuple. -/
theorem isRep_saPlat {σ σ₁ : ℝ} (hσ₁ : FarBound A σ₁) (hj : ∀ j, σ₁ ≤ σ + A.s0 j)
    (h1 : 1 ≤ σ) (e : E) :
    IsRep (saPlat A (saPlF σ e) e)
      (saPlTup A δ h0 hmono (show (0 : ℝ) ≤ σ by linarith) e) := by
  have hF := saPlFn_saPlF σ e
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · have e0 : discBlock (saPlTup A δ h0 hmono (show (0 : ℝ) ≤ σ by linarith) e) i k = 0 := rfl
    rw [e0]
    filter_upwards [val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
    rw [hp]
    simp only [discRep, tcc_const (q := q), Pi.zero_apply]
    by_cases hc : discCut p = 0
    · rw [hc, zero_mul]
    · rw [saPlat_disc hG hσ₁ hj h1 hF i (tsupport_discCut (subset_tsupport _ hc)), map_zero,
        mul_zero]
  · change crd k e = crd k (saPlat A (saPlF σ e) e (A.node j))
    rw [saPlat_node hG]
  · change (H.val (-(crd k e) • toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (isTest_saEPsi (show (0 : ℝ) ≤ σ by linarith))) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    filter_upwards [val_smul_ae (-(crd k e)) (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (isTest_saEPsi (show (0 : ℝ) ≤ σ by linarith))),
      val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0)
        (isTest_saEPsi (show (0 : ℝ) ≤ σ by linarith))] with p hp1 hp2
    rw [hp1]
    simp only [neckRep, neckConst, tcc_const (q := q), saPlat_node hG, saPlat_polar hG hF j p,
      saPlF, map_smul, smul_eq_mul]
    have hp2' : (H.val (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (isTest_saEPsi (show (0 : ℝ) ≤ σ by linarith))) : ℝ × ℝ → ℝ) p = saEPsi σ p.1 := hp2
    rw [hp2', saEPsi]
    have hst : Real.smoothTransition p.1 * reinsCut σ p.1 = reinsCut σ p.1 := by
      by_cases hs : 1 ≤ p.1
      · rw [Real.smoothTransition.one_of_one_le hs, one_mul]
      · rw [reinsCut_zero (by linarith [not_le.1 hs]), mul_zero]
    linear_combination (-(crd k e)) * hst

include hG in
/-- **The plateau tuple lies in the representatives of the continuous sections.** -/
theorem saPlTup_mem_sectionsSub {σ σ₁ : ℝ} (hσ₁ : FarBound A σ₁) (hj : ∀ j, σ₁ ≤ σ + A.s0 j)
    (h1 : 1 ≤ σ) (e : E) :
    saPlTup A δ h0 hmono (show (0 : ℝ) ≤ σ by linarith) e ∈ sectionsSub A δ h0 hmono :=
  ⟨saPlat A (saPlF σ e) e, isContSection_saPlat hG (saPlFn_saPlF σ e),
    isMatchingSection_saPlat hG _ e, isRep_saPlat hG hσ₁ hj h1 e⟩

end SaPlat

end GWMemoir

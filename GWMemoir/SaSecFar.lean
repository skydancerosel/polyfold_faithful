import GWMemoir.GlueFilled
import GWMemoir.NeckTestForms

/-!
# Tuples carried by the far part of the necks lie in `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the space
`H^{3,δ₀}_c(S, u*TQ)`, p. 66), at the constant map `u ≡ q` from two spheres joined at a node
(`twoSpheres`).

The section space `sectionSpace` is the closure of the tuples of local representatives of the
continuous sections with matching nodal values.  A tuple with no disc blocks, no asymptotic
constants and neck blocks vanishing on `s ≤ σ` changes a section only deep inside the necks.  Such
tuples are the ones the gluing and the change of disk structures add to a section (the
anti-glued part `⊖_a` lives where `β_a ≠ 1`, far out in the neck for small `a`).

* `saFarSec j F`: the section `y ↦ F(log(φ_j y) - s₀)` on the source of the neck chart `φ_j`,
  `0` off it and at the nodal point.  For `F` smooth, `1`-periodic in `t`, vanishing for `s ≤ σ`
  and for large `s` (`SaFarFn`), it is continuous (`continuous_saFarSec`), it vanishes at the
  nodal points (`saFarSec_node`), and in the polar coordinates of the neck `j` it reads `F`
  (`saFarSec_polar`).
* `isRep_saFarSec`: for `σ` beyond the closed discs (`FarBound`), its representatives are the
  tuple with no disc blocks, no constants, neck blocks `e_k*(F)` at `j` and `0` at the other
  necks.
* `SaFar σ v`: no disc blocks, no constants, neck blocks vanishing on `s ≤ σ`.
* **`mem_sectionSpace_of_saFar`**: for `σ₁` with `FarBound A σ₁` and `σ₁ + 1 ≤ σ + s₀(j)` for all
  necks, every tuple `SaFar σ v` lies in `sectionSpace` (the cut-off `χ(s)` of the necks times
  the tuples of test functions, which are dense, and which are representatives of sections
  `∑_j saFarSec j F_j`).
* `exists_saFar_bound`: such a `σ` exists on every atlas with `GlueCharts`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section SaFar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}

/-! ## 1. The section of a function on the far part of a neck -/

/-- **The functions carried by the far part of a neck**: smooth, `1`-periodic in `t`, vanishing for
`s ≤ σ` and for large `s`. -/
structure SaFarFn (σ : ℝ) (F : ℝ × ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ F
  periodic : ∀ s t, F (s, t + 1) = F (s, t)
  bdd : ∃ R, ∀ s t, R < s → F (s, t) = 0
  near : ∀ s t, s ≤ σ → F (s, t) = 0

variable (A) in
open Classical in
/-- **The section of `F` on the neck `j`**: `F(log(φ_j y) - s₀)` (`log` read as `logE`) on the
source of the neck chart off the nodal point, `0` elsewhere. -/
def saFarSec (j : Fin A.nn) (F : ℝ × ℝ → E) : Section E twoSpheres := fun y =>
  if y ∈ (A.hol j).source ∧ A.hol j y ≠ 0 then F (logE (A.hol j y) + (-A.s0 j, 0)) else 0

variable (hG : GlueCharts A)

lemma saFarSec_of_not {j : Fin A.nn} {F : ℝ × ℝ → E} {y : twoSpheres.S}
    (hy : ¬ (y ∈ (A.hol j).source ∧ A.hol j y ≠ 0)) : saFarSec A j F y = 0 := by
  simp only [saFarSec, if_neg hy]

lemma saFarSec_of_mem {j : Fin A.nn} {F : ℝ × ℝ → E} {y : twoSpheres.S}
    (hy : y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) :
    saFarSec A j F y = F (logE (A.hol j y) + (-A.s0 j, 0)) := by
  simp only [saFarSec, if_pos hy]

lemma logE_fst (w : ℂ) : (logE w).1 = -Real.log ‖w‖ / (2 * Real.pi) := by
  simp only [logE, Complex.log_re]

/-- Where the section of `F` is not `0`, the point lies on the far part of the neck. -/
lemma saFarSec_ne_zero {σ : ℝ} {j : Fin A.nn} {F : ℝ × ℝ → E} (hF : SaFarFn σ F)
    {y : twoSpheres.S} (hy : saFarSec A j F y ≠ 0) :
    y ∈ (A.hol j).source ∧ A.hol j y ≠ 0 ∧
      σ < -Real.log ‖A.hol j y‖ / (2 * Real.pi) - A.s0 j := by
  by_cases h : y ∈ (A.hol j).source ∧ A.hol j y ≠ 0
  · refine ⟨h.1, h.2, ?_⟩
    rw [saFarSec_of_mem h] at hy
    by_contra hle
    refine hy (hF.near _ _ ?_)
    simp only [logE_fst]
    linarith [not_lt.1 hle]
  · exact absurd (saFarSec_of_not h) hy

/-- Where the section of `F` is not `0`, `-log|φ_j y|/2π - s₀ ≤ R`. -/
lemma saFarSec_ne_zero_le {R : ℝ} {j : Fin A.nn} {F : ℝ × ℝ → E}
    (hR : ∀ s t, R < s → F (s, t) = 0) {y : twoSpheres.S} (hy : saFarSec A j F y ≠ 0) :
    -Real.log ‖A.hol j y‖ / (2 * Real.pi) - A.s0 j ≤ R := by
  by_cases h : y ∈ (A.hol j).source ∧ A.hol j y ≠ 0
  · rw [saFarSec_of_mem h] at hy
    by_contra hle
    refine hy (hR _ _ ?_)
    simp only [logE_fst]
    linarith [not_le.1 hle]
  · exact absurd (saFarSec_of_not h) hy

include hG in
/-- **In the polar coordinates of its neck the section reads `F`.** -/
lemma saFarSec_polar {σ : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} (hF : SaFarFn σ F) (p : ℝ × ℝ) :
    saFarSec A j F (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)) = F p := by
  have ht : expPolar (p.1 + A.s0 j, p.2) ∈ (A.hol j).target := by rw [hG.target j]; trivial
  have hw : A.hol j (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)) =
      expPolar (p.1 + A.s0 j, p.2) := (A.hol j).right_inv ht
  rw [saFarSec_of_mem ⟨twoSpheres.polar_mem_source ht, by rw [hw]; exact expPolar_ne_zero _⟩, hw]
  have hper : ∀ s t, (fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) (s, t + 1) =
      (fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) (s, t) := fun s t => by
    simp only [Prod.mk_add_mk, add_zero]
    rw [show t + 1 = t + 1 from rfl, hF.periodic]
  have := comp_logE_expPolar (F := fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) hper
    (p.1 + A.s0 j, p.2)
  rw [this]
  congr 1
  ext <;> simp

include hG in
/-- Off the source of its neck chart the section vanishes; the other necks are disjoint. -/
lemma saFarSec_of_other {j j' : Fin A.nn} (h : j' ≠ j) (F : ℝ × ℝ → E) {y : twoSpheres.S}
    (hy : y ∈ (A.hol j').source) : saFarSec A j F y = 0 :=
  saFarSec_of_not fun h' => Set.disjoint_left.1 (hG.disjoint j j' (Ne.symm h)) h'.1 hy

include hG in
/-- **The section vanishes at every nodal point of the atlas.** -/
lemma saFarSec_node (j j' : Fin A.nn) (F : ℝ × ℝ → E) : saFarSec A j F (A.node j') = 0 := by
  by_cases h : j' = j
  · subst h
    exact saFarSec_of_not fun h' => h'.2 (A.isHol j').2.1
  · exact saFarSec_of_other hG h F (A.isHol j').1

lemma isClosed_annulus (r₁ r₂ : ℝ) : IsCompact {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} := by
  have : {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} = Metric.closedBall 0 r₂ ∩ {w | r₁ ≤ ‖w‖} := by
    ext w; simp [and_comm]
  rw [this]
  exact (isCompact_closedBall 0 r₂).inter_right (isClosed_le continuous_const continuous_norm)

include hG in
/-- **The section of `F` is continuous**: it is `F ∘ log ∘ φ_j` (periodic `F`, smooth off `0`)
on the open set `φ_j ≠ 0`, and it vanishes off a compact annulus of that set. -/
theorem continuous_saFarSec {σ : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} (hF : SaFarFn σ F) :
    Continuous (saFarSec A j F) := by
  obtain ⟨R, hR⟩ := hF.bdd
  set U : Set twoSpheres.S := (A.hol j).source ∩ A.hol j ⁻¹' {0}ᶜ with hU
  have hUo : IsOpen U := (A.hol j).isOpen_inter_preimage isOpen_compl_singleton
  set G : ℝ × ℝ → E := fun x => F (x + (-A.s0 j, 0)) with hGdef
  have hGs : ContDiff ℝ ∞ G := hF.smooth.comp (contDiff_id.add contDiff_const)
  have hGp : ∀ s t, G (s, t + 1) = G (s, t) := fun s t => by
    simp only [hGdef, Prod.mk_add_mk, add_zero]; exact hF.periodic _ _
  have hcont : ContinuousOn (saFarSec A j F) U := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    have hw : A.hol j y ≠ 0 := hy.2
    have h1 : ContinuousAt (fun y => G (logE (A.hol j y))) y :=
      (contDiffAt_comp_logE hGs hGp hw).continuousAt.comp ((A.hol j).continuousAt hy.1)
    refine h1.congr ?_
    filter_upwards [hUo.mem_nhds hy] with z hz
    rw [saFarSec_of_mem ⟨hz.1, hz.2⟩]
  set r₁ := Real.exp (-2 * Real.pi * (R + A.s0 j))
  set r₂ := Real.exp (-2 * Real.pi * (σ + A.s0 j))
  set K : Set twoSpheres.S := (A.hol j).symm '' {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂}
  have hK : IsCompact K :=
    (isClosed_annulus r₁ r₂).image (hG.smooth_symm j).continuous
  have hsupp : support (saFarSec A j F) ⊆ K := by
    intro y hy
    obtain ⟨hs, hw, hσ⟩ := saFarSec_ne_zero hF hy
    have hle := saFarSec_ne_zero_le hR hy
    have hπ : 0 < 2 * Real.pi := by positivity
    have hpos : 0 < ‖A.hol j y‖ := norm_pos_iff.2 hw
    refine ⟨A.hol j y, ⟨?_, ?_⟩, (A.hol j).left_inv hs⟩
    · have h2 : -2 * Real.pi * (R + A.s0 j) ≤ Real.log ‖A.hol j y‖ := by
        have := (div_le_iff₀ hπ).1 (show -Real.log ‖A.hol j y‖ / (2 * Real.pi) ≤ R + A.s0 j by
          linarith)
        linarith
      exact (Real.le_log_iff_exp_le hpos).1 h2
    · have h2 : Real.log ‖A.hol j y‖ < -2 * Real.pi * (σ + A.s0 j) := by
        have := (lt_div_iff₀ hπ).1 (show σ + A.s0 j < -Real.log ‖A.hol j y‖ / (2 * Real.pi) by
          linarith)
        linarith
      exact ((Real.log_lt_iff_lt_exp hpos).1 h2).le
  have hKU : K ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    have ht : w ∈ (A.hol j).target := by rw [hG.target j]; trivial
    refine ⟨(A.hol j).map_target ht, ?_⟩
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    rw [(A.hol j).right_inv ht]
    intro h0
    have : r₁ ≤ 0 := by simpa [h0] using hw.1
    exact absurd this (not_le.2 (Real.exp_pos _))
  exact hcont.continuous_of_tsupport_subset hUo
    ((closure_minimal hsupp hK.isClosed).trans hKU)

include hG in
lemma isContSection_saFarSec {σ : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} (hF : SaFarFn σ F) :
    IsContSection (fun _ => q) (saFarSec A j F) := fun x => by
  simp only [tcc_const (q := q)]
  exact (continuous_saFarSec hG j hF).continuousAt

include hG in
lemma isMatchingSection_saFarSec (j : Fin A.nn) (F : ℝ × ℝ → E) :
    IsMatchingSection twoSpheres (saFarSec A j F) := by
  intro x y hxy
  obtain ⟨jx, hjx⟩ := A.nodal_node _ hxy x (Sym2.mem_mk_left x y)
  obtain ⟨jy, hjy⟩ := A.nodal_node _ hxy y (Sym2.mem_mk_right x y)
  rw [← hjx, ← hjy, saFarSec_node hG, saFarSec_node hG]

/-! ## 2. Its representatives -/

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma chiSN_eq_one_of {j : Fin A.nn} {y : twoSpheres.S} (hs : y ∈ (A.hol j).source)
    (hw : A.hol j y ≠ 0) (h : A.s0 j + 1 < -Real.log ‖A.hol j y‖ / (2 * Real.pi)) :
    chiSN (A.hol j) (A.s0 j) y = 1 := by
  rw [chiSN_of_mem hs]
  refine gN_eq_one ?_
  have hπ : 0 < 2 * Real.pi := by positivity
  have hpos : 0 < ‖A.hol j y‖ := norm_pos_iff.2 hw
  have h2 : Real.log ‖A.hol j y‖ < -2 * Real.pi * (A.s0 j + 1) := by
    have := (lt_div_iff₀ hπ).1 h
    linarith
  calc ‖A.hol j y‖ ^ 2 = Real.exp (Real.log ‖A.hol j y‖) ^ 2 := by rw [Real.exp_log hpos]
    _ = Real.exp (2 * Real.log ‖A.hol j y‖) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (-4 * Real.pi * (A.s0 j + 1)) := Real.exp_le_exp.2 (by nlinarith)

lemma mem_secT_some (w : ℂ) : ∃ a : Fin 2, w ∈ secT a := by
  by_cases h : -(‖w‖ / 2) ≤ w.re
  · exact ⟨1, by simp [secT, h]⟩
  · refine ⟨0, ?_⟩
    simp only [secT, show (0 : Fin 2) ≠ 1 by decide, if_false]
    change w.re ≤ 0
    have : 0 ≤ ‖w‖ := norm_nonneg w
    linarith [not_le.1 h]

include hG in
/-- **The section of `F` vanishes on the closed discs** when `σ + s₀` lies beyond them. -/
lemma saFarSec_disc {σ σ₁ : ℝ} (hσ₁ : FarBound A σ₁) {j : Fin A.nn} (hj : σ₁ ≤ σ + A.s0 j)
    (h1 : 1 ≤ σ) {F : ℝ × ℝ → E} (hF : SaFarFn σ F) (i : Fin A.nd) {p : ℝ × ℝ}
    (hp : p ∈ closedDisc) : saFarSec A j F (twoSpheres.discPt (A.center i) (A.ε i) p) = 0 := by
  by_contra hne
  obtain ⟨hs, hw, hσ⟩ := saFarSec_ne_zero hF hne
  obtain ⟨a, ha⟩ := mem_secT_some (A.hol j (twoSpheres.discPt (A.center i) (A.ε i) p))
  have hK : p ∈ KDn A i j a := by
    refine ⟨hp, subset_tsupport _ (mem_support.2 ?_), ha⟩
    rw [chiSN_eq_one_of hs hw (by linarith)]
    exact one_ne_zero
  have := hσ₁.2 i j a p hK
  simp only [wN] at this
  linarith

include hG in
/-- **The representatives of the section of `F` on the neck `j`**: no disc blocks, no constants,
`e_k*(F)` at the neck `j`, `0` at the other necks. -/
theorem isRep_saFarSec {σ σ₁ : ℝ} (hσ₁ : FarBound A σ₁) {j : Fin A.nn} (hj : σ₁ ≤ σ + A.s0 j)
    (h1 : 1 ≤ σ) {F : ℝ × ℝ → E} (hF : SaFarFn σ F) {v : (blocks A δ h0 hmono) 0}
    (hv1 : v.1 = 0) (hvc : ∀ jk, (v.2 jk).1 = 0) (hvo : ∀ j' k, j' ≠ j → (v.2 (j', k)).2 = 0)
    (hvF : ∀ k, (H.val (v.2 (j, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => crd k (F p)) :
    IsRep (saFarSec A j F) v := by
  refine ⟨fun i k => ?_, fun j' k => ⟨?_, ?_⟩⟩
  · have e : discBlock v i k = 0 := by
      change v.1 (i, k) = 0
      rw [hv1]; rfl
    rw [e]
    filter_upwards [val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
    rw [hp]
    simp only [discRep, tcc_const (q := q), Pi.zero_apply]
    by_cases hc : discCut p = 0
    · rw [hc, zero_mul]
    · rw [saFarSec_disc hG hσ₁ hj h1 hF i (tsupport_discCut (subset_tsupport _ hc)), map_zero,
        mul_zero]
  · change (v.2 (j', k)).1 = crd k (saFarSec A j F (A.node j'))
    rw [hvc, saFarSec_node hG, map_zero]
  · by_cases h : j' = j
    · subst h
      filter_upwards [hvF k] with p hp
      change (H.val (v.2 (j', k)).2 : ℝ × ℝ → ℝ) p = _
      rw [hp]
      simp only [neckRep, neckConst, tcc_const (q := q), saFarSec_node hG, map_zero, sub_zero]
      rw [saFarSec_polar hG j' hF p]
      by_cases hs : 1 ≤ p.1
      · rw [Real.smoothTransition.one_of_one_le hs, one_mul]
      · rw [show F p = F (p.1, p.2) from rfl, hF.near _ _ (by linarith [not_le.1 hs]),
          map_zero, mul_zero]
    · have e : (neckBlock v j' k).2 = 0 := hvo j' k h
      rw [e]
      filter_upwards [val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
      rw [hp]
      simp only [neckRep, neckConst, tcc_const (q := q), saFarSec_node hG, map_zero, sub_zero,
        Pi.zero_apply]
      have ht : expPolar (p.1 + A.s0 j', p.2) ∈ (A.hol j').target := by
        rw [hG.target j']; trivial
      rw [saFarSec_of_other hG h F (twoSpheres.polar_mem_source ht), map_zero, mul_zero]

include hG in
theorem saFarSec_mem_sectionsSub {σ σ₁ : ℝ} (hσ₁ : FarBound A σ₁) {j : Fin A.nn}
    (hj : σ₁ ≤ σ + A.s0 j) (h1 : 1 ≤ σ) {F : ℝ × ℝ → E} (hF : SaFarFn σ F)
    {v : (blocks A δ h0 hmono) 0}
    (hv1 : v.1 = 0) (hvc : ∀ jk, (v.2 jk).1 = 0) (hvo : ∀ j' k, j' ≠ j → (v.2 (j', k)).2 = 0)
    (hvF : ∀ k, (H.val (v.2 (j, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => crd k (F p)) :
    v ∈ sectionsSub A δ h0 hmono :=
  ⟨saFarSec A j F, isContSection_saFarSec hG j hF, isMatchingSection_saFarSec hG j F,
    isRep_saFarSec hG hσ₁ hj h1 hF hv1 hvc hvo hvF⟩

/-! ## 3. All far tuples -/

variable (A δ h0 hmono) in
/-- **The tuples carried by the far part of the necks**: no disc blocks, no asymptotic
constants, neck blocks vanishing on `s ≤ σ`. -/
def SaFar (σ : ℝ) (v : (blocks A δ h0 hmono) 0) : Prop :=
  v.1 = 0 ∧ ∀ jk, (v.2 jk).1 = 0 ∧ Neck.Van (Iic σ) (H.val (v.2 jk).2)

/-- The neck block `jk` of a level-`0` tuple, its `H` part. -/
def saNeckH (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) 0 →L[ℝ] H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) :=
  (ContinuousLinearMap.snd ℝ ℝ (H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))).comp
    ((ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _))

variable (A δ h0 hmono) in
/-- **The far cut-off**: no disc blocks, no constants, the neck blocks multiplied by
`χ(s) = chiN (σ - 1) s` (`0` for `s ≤ σ - ½`, `1` for `s ≥ σ`). -/
def saFarCut (σ : ℝ) : (blocks A δ h0 hmono) 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
  (0 : (blocks A δ h0 hmono) 0 →L[ℝ] _).prod (ContinuousLinearMap.pi fun jk =>
    (ContinuousLinearMap.inr ℝ ℝ (H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))).comp
      ((Neck.mulHL (chiN (σ - 1)) (mult_chiN (σ - 1) (3 + 0))).comp (saNeckH jk)))

lemma saFarCut_fst (σ : ℝ) (v : (blocks A δ h0 hmono) 0) : (saFarCut A δ h0 hmono σ v).1 = 0 :=
  rfl

lemma saFarCut_snd (σ : ℝ) (v : (blocks A δ h0 hmono) 0) (jk) :
    (saFarCut A δ h0 hmono σ v).2 jk =
      (0, Neck.mulHL (chiN (σ - 1)) (mult_chiN (σ - 1) (3 + 0)) (v.2 jk).2) := rfl

/-- **The far cut-off is the identity on the far tuples.** -/
lemma saFarCut_of_saFar {σ : ℝ} {v : (blocks A δ h0 hmono) 0} (hv : SaFar A δ h0 hmono σ v) :
    saFarCut A δ h0 hmono σ v = v := by
  refine Prod.ext (hv.1.symm ▸ rfl) (funext fun jk => ?_)
  rw [saFarCut_snd]
  refine Prod.ext (hv.2 jk).1.symm ?_
  exact mulHL_chiN_eq (by linarith) (hv.2 jk).2

variable (A δ h0 hmono) in
/-- The tuples whose neck blocks are test functions. -/
def saTestNeck : Set ((blocks A δ h0 hmono) 0) :=
  {v | ∀ jk, ∃ φ, ∃ hφ : IsTest φ, (v.2 jk).2 = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}

lemma dense_saTestNeck : Dense (saTestNeck A δ h0 hmono) := by
  have hd : Dense ((univ : Set ((finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) =>
      Neck.scCyl δ h0 hmono) 0)) ×ˢ (univ.pi fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
        (univ : Set ℝ) ×ˢ {g : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) |
          ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ})) :=
    dense_univ.prod (dense_pi univ fun _ _ =>
      dense_univ.prod (dense_test (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)))
  refine hd.mono ?_
  rintro v ⟨-, hv⟩ jk
  exact (hv jk (mem_univ _)).2

lemma crd_sum_smul (c : Fin (Module.finrank ℝ E) → ℝ) (k : Fin (Module.finrank ℝ E)) :
    crd k (∑ k', c k' • Module.finBasis ℝ E k') = c k := by
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

include hG in
/-- **The far cut-off maps the tuples of test functions into the section space** (in fact onto
representatives of continuous sections `∑_j saFarSec j F_j`). -/
theorem saFarCut_mem_of_test {σ σ₁ : ℝ} (hσ₁ : FarBound A σ₁) (hσ : ∀ j, σ₁ + 1 ≤ σ + A.s0 j)
    {v : (blocks A δ h0 hmono) 0} (hv : v ∈ saTestNeck A δ h0 hmono) :
    saFarCut A δ h0 hmono σ v ∈ sectionsSub A δ h0 hmono := by
  choose φ hφ hvφ using hv
  set χ := chiN (σ - 1) with hχ
  set w : Fin A.nn → (blocks A δ h0 hmono) 0 := fun j =>
    (0, fun jk => if jk.1 = j then (saFarCut A δ h0 hmono σ v).2 jk else 0) with hw
  have hsum : saFarCut A δ h0 hmono σ v = ∑ j, w j := by
    refine Prod.ext ?_ (funext fun jk => ?_)
    · erw [Prod.fst_sum]; simp [hw, saFarCut_fst]
    · erw [Prod.snd_sum, Finset.sum_apply]
      simp only [hw]
      rw [Finset.sum_ite_eq]; simp
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨σ0, hσ0⟩ : ∃ σ0, FarBound A σ0 := ⟨σ₁, hσ₁⟩
  have hs1 : A.s0 j + 1 ≤ σ₁ := hσ₁.1 j
  set F : ℝ × ℝ → E := fun p => ∑ k, (χ p.1 * φ (j, k) p) • Module.finBasis ℝ E k with hFdef
  have hF : SaFarFn (σ - 1 / 2) F := by
    refine ⟨?_, fun s t => ?_, ?_, fun s t hs => ?_⟩
    · refine ContDiff.sum fun k _ => ?_
      exact (((contDiff_chiN (σ - 1)).comp contDiff_fst).mul (hφ (j, k)).smooth).smul
        contDiff_const
    · simp only [hFdef, (hφ (j, _)).periodic]
    · choose R hR using fun k => (hφ (j, k)).bddSupp
      refine ⟨∑ k, |R k|, fun s t hs => ?_⟩
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : R k ≤ ∑ k, |R k| := (le_abs_self _).trans (Finset.single_le_sum
        (f := fun k => |R k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
      rw [hR k s t (by rw [lt_abs]; left; linarith), mul_zero, zero_smul]
    · refine Finset.sum_eq_zero fun k _ => ?_
      simp only [hχ]
      rw [chiN_zero (by linarith), zero_mul, zero_smul]
  refine saFarSec_mem_sectionsSub hG hσ₁ (j := j) (by linarith [hσ j]) (by linarith [hσ j])
    hF rfl (fun jk => ?_) (fun j' k h => ?_) (fun k => ?_)
  · change (if jk.1 = j then (saFarCut A δ h0 hmono σ v).2 jk else 0).1 = 0
    split_ifs <;> rfl
  · change (if (j', k).1 = j then (saFarCut A δ h0 hmono σ v).2 (j', k) else 0).2 = 0
    rw [if_neg h]; rfl
  · change (H.val (if (j, k).1 = j then (saFarCut A δ h0 hmono σ v).2 (j, k) else 0).2 :
      ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [if_pos rfl, saFarCut_snd, hvφ (j, k)]
    filter_upwards [Neck.val_mulHL χ (mult_chiN (σ - 1) (3 + 0))
        (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ (j, k))),
      val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (hφ (j, k))] with p h1 h2
    calc _ = χ p.1 * (H.val (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ (j, k))) :
          ℝ × ℝ → ℝ) p := h1
      _ = χ p.1 * φ (j, k) p := congrArg (χ p.1 * ·) h2
      _ = crd k (F p) := (crd_sum_smul (fun k' => χ p.1 * φ (j, k') p) k).symm

include hG in
/-- **Every tuple carried by the far part of the necks lies in `H^{3,δ₀}_c`**: it is its own far
cut-off, the far cut-off is continuous, the tuples of test functions are dense, and the far
cut-off maps them to representatives of continuous sections. -/
theorem mem_sectionSpace_of_saFar {σ σ₁ : ℝ} (hσ₁ : FarBound A σ₁)
    (hσ : ∀ j, σ₁ + 1 ≤ σ + A.s0 j) {v : (blocks A δ h0 hmono) 0}
    (hv : SaFar A δ h0 hmono σ v) : v ∈ sectionSpace A δ h0 hmono := by
  have hsub : saFarCut A δ h0 hmono σ '' saTestNeck A δ h0 hmono ⊆
      (sectionSpace A δ h0 hmono : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.le_topologicalClosure _ (saFarCut_mem_of_test hG hσ₁ hσ hw)
  rw [← saFarCut_of_saFar hv]
  exact closure_minimal hsub (isClosed_sectionSpace A δ h0 hmono)
    (image_closure_subset_closure_image (saFarCut A δ h0 hmono σ).continuous
      ⟨v, dense_saTestNeck v, rfl⟩)

/-- **The far bound exists** on every atlas with `GlueCharts`. -/
theorem exists_saFar_bound (hG : GlueCharts A) :
    ∃ σ₁ σ, FarBound A σ₁ ∧ ∀ j, σ₁ + 1 ≤ σ + A.s0 j := by
  obtain ⟨σ₁, h⟩ := exists_farBound hG
  refine ⟨σ₁, σ₁ + 1 + ∑ j, |A.s0 j|, h, fun j => ?_⟩
  have : -A.s0 j ≤ ∑ j, |A.s0 j| := (neg_le_abs _).trans
    (Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  linarith

/-- **The far tuples form a subspace**, and it is monotone in `σ`. -/
lemma SaFar.add {σ : ℝ} {v w : (blocks A δ h0 hmono) 0} (hv : SaFar A δ h0 hmono σ v)
    (hw : SaFar A δ h0 hmono σ w) : SaFar A δ h0 hmono σ (v + w) := by
  refine ⟨by change v.1 + w.1 = 0; rw [hv.1, hw.1, add_zero], fun jk => ⟨?_, ?_⟩⟩
  · change (v.2 jk).1 + (w.2 jk).1 = 0
    rw [(hv.2 jk).1, (hw.2 jk).1, add_zero]
  · change Neck.Van (Iic σ) (H.val ((v.2 jk).2 + (w.2 jk).2))
    filter_upwards [(hv.2 jk).2, (hw.2 jk).2, val_add_ae (v.2 jk).2 (w.2 jk).2] with x h1 h2 h3 hx
    calc _ = _ := h3
      _ = 0 + 0 := congrArg₂ (· + ·) (h1 hx) (h2 hx)
      _ = 0 := add_zero 0

lemma SaFar.mono {σ σ' : ℝ} (h : σ' ≤ σ) {v : (blocks A δ h0 hmono) 0}
    (hv : SaFar A δ h0 hmono σ v) : SaFar A δ h0 hmono σ' v :=
  ⟨hv.1, fun jk => ⟨(hv.2 jk).1, by
    filter_upwards [(hv.2 jk).2] with x hx hx' using hx (mem_Iic.2 ((mem_Iic.1 hx').trans h))⟩⟩

end SaFar

end GWMemoir

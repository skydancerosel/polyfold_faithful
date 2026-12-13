import GWMemoir.NTGlueFar
import GWMemoir.SaSplicePlat
import GWMemoir.NTNodeMod

/-!
# Far tuples and plateau tuples at a node pair lie in `H^{3,δ₀}_c` on any nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the space
`H^{3,δ₀}_c(S, u*TQ)`, p. 66), at a constant map `u ≡ q` of a nodal surface `X` with an atlas
satisfying `NTGlueCharts` (pairwise disjoint closed caps at the nodal points); the
generalization of `GWMemoir.SaSecFar` and `GWMemoir.SaSplicePlat` from `twoSpheres`
(disjoint neck sources) to `X`.

The sections built here are carried by the caps `s ≥ s₀` of the necks, so the disjointness of
the caps replaces that of the neck sources.

* `ntFarSec j F`: the section `y ↦ F(log(φ_j y) - s₀)` of a function `F` carried by `s > σ ≥ 0`
  (`SaFarFn`); continuous, `0` at every nodal point and on every other cap.
* **`nt_mem_sectionSpace_of_far`**: for `σ` beyond the closed discs (`ntFarBound`), every tuple
  `NTFarTup σ v` (no disc blocks, no constants, neck blocks `0` on `s ≤ σ`) lies in
  `sectionSpace`.
* `ntPlat jx jy F e`: the plateau sections of `F` (`SaPlFn`, `F = e` far out) at the two necks
  `jx`, `jy` of one node; with the value `e` at the nodal points of `jx`, `jy` and `0` at the
  others, it matches at the nodal pairs when `{node jx, node jy}` is a union of nodal pairs
  (`NTPairClosed`).
* **`nt_plTup_mem_sectionsSub`**: the tuple with no disc blocks, constants `e_k*(e)` and
  remainders `-e_k*(e) · saEPsi σ` at `jx`, `jy`, and `0` at the other necks, represents a
  continuous matching section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section NTFar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

/-! ## 1. The caps -/

/-- A point of the source of `φ_j` off the nodal point, with polar coordinate `≥ s₀`, lies in the
cap of `j`. -/
lemma nt_mem_cap_of {j : Fin A.nn} {y : X.S} (hs : y ∈ (A.hol j).source) (hw : A.hol j y ≠ 0)
    (h : A.s0 j ≤ -Real.log ‖A.hol j y‖ / (2 * Real.pi)) : y ∈ ntGlueCap A j := by
  refine ⟨hs, ?_⟩
  have hπ : 0 < 2 * Real.pi := by positivity
  have hpos : 0 < ‖A.hol j y‖ := norm_pos_iff.2 hw
  have h2 : Real.log ‖A.hol j y‖ ≤ -2 * Real.pi * A.s0 j := by
    have := (le_div_iff₀ hπ).1 h
    linarith
  exact (Real.log_le_iff_le_exp hpos).1 h2

lemma nt_chiSN_eq_one_of {j : Fin A.nn} {y : X.S} (hs : y ∈ (A.hol j).source)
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

/-! ## 2. The section of a function on the far part of a neck -/

variable (A) in
open Classical in
/-- **The section of `F` on the neck `j`**: `F(log(φ_j y) - s₀)` on the source of the neck chart
off the nodal point, `0` elsewhere. -/
def ntFarSec (j : Fin A.nn) (F : ℝ × ℝ → E) : Section E X := fun y =>
  if y ∈ (A.hol j).source ∧ A.hol j y ≠ 0 then F (logE (A.hol j y) + (-A.s0 j, 0)) else 0

variable (hN : NTGlueCharts A) (hX : ChartsOnto X)

lemma ntFarSec_of_not {j : Fin A.nn} {F : ℝ × ℝ → E} {y : X.S}
    (hy : ¬ (y ∈ (A.hol j).source ∧ A.hol j y ≠ 0)) : ntFarSec A j F y = 0 := by
  simp only [ntFarSec, if_neg hy]

lemma ntFarSec_of_mem {j : Fin A.nn} {F : ℝ × ℝ → E} {y : X.S}
    (hy : y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) :
    ntFarSec A j F y = F (logE (A.hol j y) + (-A.s0 j, 0)) := by
  simp only [ntFarSec, if_pos hy]

lemma ntFarSec_ne_zero {σ : ℝ} {j : Fin A.nn} {F : ℝ × ℝ → E} (hF : SaFarFn σ F)
    {y : X.S} (hy : ntFarSec A j F y ≠ 0) :
    y ∈ (A.hol j).source ∧ A.hol j y ≠ 0 ∧
      σ < -Real.log ‖A.hol j y‖ / (2 * Real.pi) - A.s0 j := by
  by_cases h : y ∈ (A.hol j).source ∧ A.hol j y ≠ 0
  · refine ⟨h.1, h.2, ?_⟩
    rw [ntFarSec_of_mem h] at hy
    by_contra hle
    refine hy (hF.near _ _ ?_)
    simp only [logE_fst]
    linarith [not_lt.1 hle]
  · exact absurd (ntFarSec_of_not h) hy

lemma ntFarSec_ne_zero_le {R : ℝ} {j : Fin A.nn} {F : ℝ × ℝ → E}
    (hR : ∀ s t, R < s → F (s, t) = 0) {y : X.S} (hy : ntFarSec A j F y ≠ 0) :
    -Real.log ‖A.hol j y‖ / (2 * Real.pi) - A.s0 j ≤ R := by
  by_cases h : y ∈ (A.hol j).source ∧ A.hol j y ≠ 0
  · rw [ntFarSec_of_mem h] at hy
    by_contra hle
    refine hy (hR _ _ ?_)
    simp only [logE_fst]
    linarith [not_le.1 hle]
  · exact absurd (ntFarSec_of_not h) hy

/-- Where the section of `F` is not `0`, the point lies in the cap of `j`. -/
lemma ntFarSec_mem_cap {σ : ℝ} (hσ : 0 ≤ σ) {j : Fin A.nn} {F : ℝ × ℝ → E} (hF : SaFarFn σ F)
    {y : X.S} (hy : ntFarSec A j F y ≠ 0) : y ∈ ntGlueCap A j := by
  obtain ⟨hs, hw, h⟩ := ntFarSec_ne_zero hF hy
  exact nt_mem_cap_of hs hw (by linarith)

include hN in
/-- **The section of `F` vanishes on the caps of the other necks.** -/
lemma ntFarSec_of_cap {σ : ℝ} (hσ : 0 ≤ σ) {j j' : Fin A.nn} (h : j' ≠ j) {F : ℝ × ℝ → E}
    (hF : SaFarFn σ F) {y : X.S} (hy : y ∈ ntGlueCap A j') : ntFarSec A j F y = 0 := by
  by_contra hne
  exact Set.disjoint_left.1 (hN.capDisjoint j j' (Ne.symm h)) (ntFarSec_mem_cap hσ hF hne) hy

include hN in
/-- **The section of `F` vanishes at every nodal point of the atlas.** -/
lemma ntFarSec_node {σ : ℝ} (hσ : 0 ≤ σ) (j j' : Fin A.nn) {F : ℝ × ℝ → E} (hF : SaFarFn σ F) :
    ntFarSec A j F (A.node j') = 0 := by
  by_cases h : j' = j
  · subst h
    exact ntFarSec_of_not fun h' => h'.2 (A.isHol j').2.1
  · exact ntFarSec_of_cap hN hσ h hF (NTGlue.node_mem_ntCap j')

include hN in
/-- **In the polar coordinates of its neck the section reads `F`.** -/
lemma ntFarSec_polar {σ : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} (hF : SaFarFn σ F) (p : ℝ × ℝ) :
    ntFarSec A j F (X.polar (A.hol j) (p.1 + A.s0 j, p.2)) = F p := by
  have ht : expPolar (p.1 + A.s0 j, p.2) ∈ (A.hol j).target := by rw [hN.target j]; trivial
  have hw : A.hol j (X.polar (A.hol j) (p.1 + A.s0 j, p.2)) =
      expPolar (p.1 + A.s0 j, p.2) := (A.hol j).right_inv ht
  rw [ntFarSec_of_mem ⟨X.polar_mem_source ht, by rw [hw]; exact expPolar_ne_zero _⟩, hw]
  have hper : ∀ s t, (fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) (s, t + 1) =
      (fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) (s, t) := fun s t => by
    simp only [Prod.mk_add_mk, add_zero]
    exact hF.periodic _ _
  have := comp_logE_expPolar (F := fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) hper
    (p.1 + A.s0 j, p.2)
  rw [this]
  congr 1
  ext <;> simp

include hN in
/-- **The section of `F` is continuous.** -/
theorem ntFarSec_continuous {σ : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} (hF : SaFarFn σ F) :
    Continuous (ntFarSec A j F) := by
  obtain ⟨R, hR⟩ := hF.bdd
  set U : Set X.S := (A.hol j).source ∩ A.hol j ⁻¹' {0}ᶜ with hU
  have hUo : IsOpen U := (A.hol j).isOpen_inter_preimage isOpen_compl_singleton
  set G : ℝ × ℝ → E := fun x => F (x + (-A.s0 j, 0)) with hGdef
  have hGs : ContDiff ℝ ∞ G := hF.smooth.comp (contDiff_id.add contDiff_const)
  have hGp : ∀ s t, G (s, t + 1) = G (s, t) := fun s t => by
    simp only [hGdef, Prod.mk_add_mk, add_zero]; exact hF.periodic _ _
  have hcont : ContinuousOn (ntFarSec A j F) U := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    have hw : A.hol j y ≠ 0 := hy.2
    have h1 : ContinuousAt (fun y => G (logE (A.hol j y))) y :=
      (contDiffAt_comp_logE hGs hGp hw).continuousAt.comp ((A.hol j).continuousAt hy.1)
    refine h1.congr ?_
    filter_upwards [hUo.mem_nhds hy] with z hz
    rw [ntFarSec_of_mem ⟨hz.1, hz.2⟩]
  set r₁ := Real.exp (-2 * Real.pi * (R + A.s0 j))
  set r₂ := Real.exp (-2 * Real.pi * (σ + A.s0 j))
  set K : Set X.S := (A.hol j).symm '' {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂}
  have hK : IsCompact K :=
    (isClosed_annulus r₁ r₂).image (hN.smooth_symm j).continuous
  have hsupp : support (ntFarSec A j F) ⊆ K := by
    intro y hy
    obtain ⟨hs, hw, hσ⟩ := ntFarSec_ne_zero hF hy
    have hle := ntFarSec_ne_zero_le hR hy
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
    have ht : w ∈ (A.hol j).target := by rw [hN.target j]; trivial
    refine ⟨(A.hol j).map_target ht, ?_⟩
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    rw [(A.hol j).right_inv ht]
    intro h0
    have : r₁ ≤ 0 := by simpa [h0] using hw.1
    exact absurd this (not_le.2 (Real.exp_pos _))
  exact hcont.continuous_of_tsupport_subset hUo
    ((closure_minimal hsupp hK.isClosed).trans hKU)

include hN in
lemma ntFarSec_isContSection {σ : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} (hF : SaFarFn σ F) :
    IsContSection (fun _ => q) (ntFarSec A j F) := fun x => by
  simp only [tcc_const (q := q)]
  exact (ntFarSec_continuous hN j hF).continuousAt

include hN in
lemma ntFarSec_isMatching {σ : ℝ} (hσ : 0 ≤ σ) (j : Fin A.nn) {F : ℝ × ℝ → E}
    (hF : SaFarFn σ F) : IsMatchingSection X (ntFarSec A j F) := by
  intro x y hxy
  obtain ⟨jx, hjx⟩ := A.nodal_node _ hxy x (Sym2.mem_mk_left x y)
  obtain ⟨jy, hjy⟩ := A.nodal_node _ hxy y (Sym2.mem_mk_right x y)
  rw [← hjx, ← hjy, ntFarSec_node hN hσ _ _ hF, ntFarSec_node hN hσ _ _ hF]

/-! ## 3. Its representatives -/

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

include hN hX in
/-- **The section of `F` vanishes on the closed discs** when `σ + s₀` lies beyond them. -/
lemma ntFarSec_disc {σ σ₁ : ℝ} (hσ₁ : ntFarBound A σ₁) {j : Fin A.nn} (hj : σ₁ ≤ σ + A.s0 j)
    (h1 : 1 ≤ σ) {F : ℝ × ℝ → E} (hF : SaFarFn σ F) (i : Fin A.nd) {p : ℝ × ℝ}
    (hp : p ∈ closedDisc) : ntFarSec A j F (X.discPt (A.center i) (A.ε i) p) = 0 := by
  by_contra hne
  obtain ⟨hs, hw, hσ⟩ := ntFarSec_ne_zero hF hne
  obtain ⟨a, ha⟩ := mem_secT_some (A.hol j (X.discPt (A.center i) (A.ε i) p))
  have hK : p ∈ KDn A i j a := by
    refine ⟨hp, subset_tsupport _ (mem_support.2 ?_), ha⟩
    rw [nt_chiSN_eq_one_of hs hw (by linarith)]
    exact one_ne_zero
  have := hσ₁.2 i j a p hK
  simp only [wN] at this
  linarith

include hN hX in
/-- **The representatives of the section of `F` on the neck `j`**: no disc blocks, no constants,
`e_k*(F)` at the neck `j`, `0` at the other necks. -/
theorem ntFarSec_isRep {σ σ₁ : ℝ} (hσ₁ : ntFarBound A σ₁) {j : Fin A.nn}
    (hj : σ₁ ≤ σ + A.s0 j) (h1 : 1 ≤ σ) {F : ℝ × ℝ → E} (hF : SaFarFn σ F)
    {v : (blocks A δ h0 hmono) 0}
    (hv1 : v.1 = 0) (hvc : ∀ jk, (v.2 jk).1 = 0) (hvo : ∀ j' k, j' ≠ j → (v.2 (j', k)).2 = 0)
    (hvF : ∀ k, (H.val (v.2 (j, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => crd k (F p)) :
    IsRep (ntFarSec A j F) v := by
  have hσ : (0 : ℝ) ≤ σ := by linarith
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
    · rw [ntFarSec_disc hN hX hσ₁ hj h1 hF i (tsupport_discCut (subset_tsupport _ hc)), map_zero,
        mul_zero]
  · change (v.2 (j', k)).1 = crd k (ntFarSec A j F (A.node j'))
    rw [hvc, ntFarSec_node hN hσ _ _ hF, map_zero]
  · by_cases h : j' = j
    · subst h
      filter_upwards [hvF k] with p hp
      change (H.val (v.2 (j', k)).2 : ℝ × ℝ → ℝ) p = _
      rw [hp]
      simp only [neckRep, neckConst, tcc_const (q := q), ntFarSec_node hN hσ _ _ hF, map_zero,
        sub_zero]
      rw [ntFarSec_polar hN j' hF p]
      by_cases hs : 1 ≤ p.1
      · rw [Real.smoothTransition.one_of_one_le hs, one_mul]
      · rw [show F p = F (p.1, p.2) from rfl, hF.near _ _ (by linarith [not_le.1 hs]),
          map_zero, mul_zero]
    · have e : (neckBlock v j' k).2 = 0 := hvo j' k h
      rw [e]
      filter_upwards [val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
      rw [hp]
      simp only [neckRep, neckConst, tcc_const (q := q), ntFarSec_node hN hσ _ _ hF, map_zero,
        sub_zero, Pi.zero_apply]
      by_cases hp1 : p.1 ≤ 0
      · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul]
      · rw [ntFarSec_of_cap hN hσ h hF (NTGlue.polar_mem_ntCap hN j' (by linarith [not_le.1 hp1])),
          map_zero, mul_zero]

include hN hX in
theorem ntFarSec_mem_sectionsSub {σ σ₁ : ℝ} (hσ₁ : ntFarBound A σ₁) {j : Fin A.nn}
    (hj : σ₁ ≤ σ + A.s0 j) (h1 : 1 ≤ σ) {F : ℝ × ℝ → E} (hF : SaFarFn σ F)
    {v : (blocks A δ h0 hmono) 0}
    (hv1 : v.1 = 0) (hvc : ∀ jk, (v.2 jk).1 = 0) (hvo : ∀ j' k, j' ≠ j → (v.2 (j', k)).2 = 0)
    (hvF : ∀ k, (H.val (v.2 (j, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => crd k (F p)) :
    v ∈ sectionsSub A δ h0 hmono :=
  ⟨ntFarSec A j F, ntFarSec_isContSection hN j hF,
    ntFarSec_isMatching hN (by linarith) j hF,
    ntFarSec_isRep hN hX hσ₁ hj h1 hF hv1 hvc hvo hvF⟩

/-! ## 4. All far tuples -/

variable (A δ h0 hmono) in
/-- **The tuples carried by the far part of the necks**: no disc blocks, no asymptotic
constants, neck blocks vanishing on `s ≤ σ`. -/
def NTFarTup (σ : ℝ) (v : (blocks A δ h0 hmono) 0) : Prop :=
  v.1 = 0 ∧ ∀ jk, (v.2 jk).1 = 0 ∧ Neck.Van (Iic σ) (H.val (v.2 jk).2)

/-- The neck block `jk` of a level-`0` tuple, its `H` part. -/
def ntNeckH (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) 0 →L[ℝ] H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) :=
  (ContinuousLinearMap.snd ℝ ℝ (H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))).comp
    ((ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _))

variable (A δ h0 hmono) in
/-- **The far cut-off**: no disc blocks, no constants, the neck blocks multiplied by
`χ(s) = chiN (σ - 1) s`. -/
def ntFarCut (σ : ℝ) : (blocks A δ h0 hmono) 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
  (0 : (blocks A δ h0 hmono) 0 →L[ℝ] _).prod (ContinuousLinearMap.pi fun jk =>
    (ContinuousLinearMap.inr ℝ ℝ (H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))).comp
      ((Neck.mulHL (chiN (σ - 1)) (mult_chiN (σ - 1) (3 + 0))).comp (ntNeckH jk)))

lemma ntFarCut_snd (σ : ℝ) (v : (blocks A δ h0 hmono) 0) (jk) :
    (ntFarCut A δ h0 hmono σ v).2 jk =
      (0, Neck.mulHL (chiN (σ - 1)) (mult_chiN (σ - 1) (3 + 0)) (v.2 jk).2) := rfl

/-- **The far cut-off is the identity on the far tuples.** -/
lemma ntFarCut_of_far {σ : ℝ} {v : (blocks A δ h0 hmono) 0} (hv : NTFarTup A δ h0 hmono σ v) :
    ntFarCut A δ h0 hmono σ v = v := by
  refine Prod.ext (hv.1.symm ▸ rfl) (funext fun jk => ?_)
  rw [ntFarCut_snd]
  refine Prod.ext (hv.2 jk).1.symm ?_
  exact mulHL_chiN_eq (by linarith) (hv.2 jk).2

variable (A δ h0 hmono) in
/-- The tuples whose neck blocks are test functions. -/
def ntTestNeck : Set ((blocks A δ h0 hmono) 0) :=
  {v | ∀ jk, ∃ φ, ∃ hφ : IsTest φ, (v.2 jk).2 = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}

lemma ntTestNeck_dense : Dense (ntTestNeck A δ h0 hmono) := by
  have hd : Dense ((univ : Set ((finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) =>
      Neck.scCyl δ h0 hmono) 0)) ×ˢ (univ.pi fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
        (univ : Set ℝ) ×ˢ {g : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) |
          ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ})) :=
    dense_univ.prod (dense_pi univ fun _ _ =>
      dense_univ.prod (dense_test (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)))
  refine hd.mono ?_
  rintro v ⟨-, hv⟩ jk
  exact (hv jk (mem_univ _)).2

include hN hX in
/-- **The far cut-off maps the tuples of test functions into the representatives of the
continuous sections** `∑_j ntFarSec j F_j`. -/
theorem ntFarCut_mem_of_test {σ σ₁ : ℝ} (hσ₁ : ntFarBound A σ₁)
    (hσ : ∀ j, σ₁ + 1 ≤ σ + A.s0 j) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ ntTestNeck A δ h0 hmono) :
    ntFarCut A δ h0 hmono σ v ∈ sectionsSub A δ h0 hmono := by
  choose φ hφ hvφ using hv
  set χ := chiN (σ - 1) with hχ
  set w : Fin A.nn → (blocks A δ h0 hmono) 0 := fun j =>
    (0, fun jk => if jk.1 = j then (ntFarCut A δ h0 hmono σ v).2 jk else 0) with hw
  have hsum : ntFarCut A δ h0 hmono σ v = ∑ j, w j := by
    refine Prod.ext ?_ (funext fun jk => ?_)
    · erw [Prod.fst_sum]; simp [hw]; rfl
    · erw [Prod.snd_sum, Finset.sum_apply]
      simp only [hw]
      rw [Finset.sum_ite_eq]; simp
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ => ?_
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
  refine ntFarSec_mem_sectionsSub hN hX hσ₁ (j := j) (by linarith [hσ j]) (by linarith [hσ j])
    hF rfl (fun jk => ?_) (fun j' k h => ?_) (fun k => ?_)
  · change (if jk.1 = j then (ntFarCut A δ h0 hmono σ v).2 jk else 0).1 = 0
    split_ifs <;> rfl
  · change (if (j', k).1 = j then (ntFarCut A δ h0 hmono σ v).2 (j', k) else 0).2 = 0
    rw [if_neg h]; rfl
  · change (H.val (if (j, k).1 = j then (ntFarCut A δ h0 hmono σ v).2 (j, k) else 0).2 :
      ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [if_pos rfl, ntFarCut_snd, hvφ (j, k)]
    filter_upwards [Neck.val_mulHL χ (mult_chiN (σ - 1) (3 + 0))
        (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ (j, k))),
      val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (hφ (j, k))] with p h1 h2
    calc _ = χ p.1 * (H.val (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ (j, k))) :
          ℝ × ℝ → ℝ) p := h1
      _ = χ p.1 * φ (j, k) p := congrArg (χ p.1 * ·) h2
      _ = crd k (F p) := (crd_sum_smul (fun k' => χ p.1 * φ (j, k') p) k).symm

include hN hX in
/-- **Every tuple carried by the far part of the necks lies in `H^{3,δ₀}_c`.** -/
theorem nt_mem_sectionSpace_of_far {σ σ₁ : ℝ} (hσ₁ : ntFarBound A σ₁)
    (hσ : ∀ j, σ₁ + 1 ≤ σ + A.s0 j) {v : (blocks A δ h0 hmono) 0}
    (hv : NTFarTup A δ h0 hmono σ v) : v ∈ sectionSpace A δ h0 hmono := by
  have hsub : ntFarCut A δ h0 hmono σ '' ntTestNeck A δ h0 hmono ⊆
      (sectionSpace A δ h0 hmono : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.le_topologicalClosure _ (ntFarCut_mem_of_test hN hX hσ₁ hσ hw)
  rw [← ntFarCut_of_far hv]
  exact closure_minimal hsub (isClosed_sectionSpace A δ h0 hmono)
    (image_closure_subset_closure_image (ntFarCut A δ h0 hmono σ).continuous
      ⟨v, ntTestNeck_dense v, rfl⟩)

/-! ## 5. The plateau sections at a node pair -/

variable (A) in
open Classical in
/-- **The plateau section of `F` on the neck `j`**: `F(log(φ_j y) - s₀)` on the source of the
neck chart off the nodal point, `e` at the nodal point, `0` off the source. -/
def ntPlSec (j : Fin A.nn) (F : ℝ × ℝ → E) (e : E) : Section E X := fun y =>
  if y ∈ (A.hol j).source ∧ A.hol j y ≠ 0 then F (logE (A.hol j y) + (-A.s0 j, 0))
  else if y ∈ (A.hol j).source then e else 0

lemma ntPlSec_of_mem {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} {y : X.S}
    (hy : y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) :
    ntPlSec A j F e y = F (logE (A.hol j y) + (-A.s0 j, 0)) := by
  simp only [ntPlSec, if_pos hy]

lemma ntPlSec_of_zero {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} {y : X.S}
    (hs : y ∈ (A.hol j).source) (h0 : A.hol j y = 0) : ntPlSec A j F e y = e := by
  have : ¬ (y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) := fun h => h.2 h0
  simp only [ntPlSec, if_neg this, if_pos hs]

lemma ntPlSec_of_not_mem {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} {y : X.S}
    (hs : y ∉ (A.hol j).source) : ntPlSec A j F e y = 0 := by
  have : ¬ (y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) := fun h => hs h.1
  simp only [ntPlSec, if_neg this, if_neg hs]

lemma ntPlSec_node (j : Fin A.nn) (F : ℝ × ℝ → E) (e : E) : ntPlSec A j F e (A.node j) = e :=
  ntPlSec_of_zero (A.isHol j).1 (A.isHol j).2.1

lemma ntPlSec_ne_zero {σ S : ℝ} {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F)
    {y : X.S} (hy : ntPlSec A j F e y ≠ 0) :
    y ∈ (A.hol j).source ∧ (A.hol j y = 0 ∨
      (A.hol j y ≠ 0 ∧ σ < -Real.log ‖A.hol j y‖ / (2 * Real.pi) - A.s0 j)) := by
  by_cases hs : y ∈ (A.hol j).source
  · refine ⟨hs, ?_⟩
    by_cases h0 : A.hol j y = 0
    · exact Or.inl h0
    · refine Or.inr ⟨h0, ?_⟩
      rw [ntPlSec_of_mem ⟨hs, h0⟩] at hy
      by_contra hle
      refine hy (hF.near _ _ ?_)
      simp only [logE_fst]
      linarith [not_lt.1 hle]
  · exact absurd (ntPlSec_of_not_mem hs) hy

/-- Where the plateau section is not `0`, the point lies in the cap of `j`. -/
lemma ntPlSec_mem_cap {σ S : ℝ} (hσ : 0 ≤ σ) {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E}
    (hF : SaPlFn σ S e F) {y : X.S} (hy : ntPlSec A j F e y ≠ 0) : y ∈ ntGlueCap A j := by
  obtain ⟨hs, hw | ⟨hw, h⟩⟩ := ntPlSec_ne_zero hF hy
  · exact ⟨hs, by rw [hw, norm_zero]; exact (Real.exp_pos _).le⟩
  · exact nt_mem_cap_of hs hw (by linarith)

include hN in
lemma ntPlSec_of_cap {σ S : ℝ} (hσ : 0 ≤ σ) {j j' : Fin A.nn} (h : j' ≠ j) {F : ℝ × ℝ → E}
    {e : E} (hF : SaPlFn σ S e F) {y : X.S} (hy : y ∈ ntGlueCap A j') : ntPlSec A j F e y = 0 := by
  by_contra hne
  exact Set.disjoint_left.1 (hN.capDisjoint j j' (Ne.symm h)) (ntPlSec_mem_cap hσ hF hne) hy

include hN in
lemma ntPlSec_polar {σ S : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F)
    (p : ℝ × ℝ) : ntPlSec A j F e (X.polar (A.hol j) (p.1 + A.s0 j, p.2)) = F p := by
  have ht : expPolar (p.1 + A.s0 j, p.2) ∈ (A.hol j).target := by rw [hN.target j]; trivial
  have hw : A.hol j (X.polar (A.hol j) (p.1 + A.s0 j, p.2)) =
      expPolar (p.1 + A.s0 j, p.2) := (A.hol j).right_inv ht
  rw [ntPlSec_of_mem ⟨X.polar_mem_source ht, by rw [hw]; exact expPolar_ne_zero _⟩, hw]
  have hper : ∀ s t, (fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) (s, t + 1) =
      (fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) (s, t) := fun s t => by
    simp only [Prod.mk_add_mk, add_zero]
    exact hF.periodic _ _
  have := comp_logE_expPolar (F := fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) hper
    (p.1 + A.s0 j, p.2)
  rw [this]
  congr 1
  ext <;> simp

include hN in
/-- **The plateau section is continuous.** -/
theorem ntPlSec_continuous {σ S : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} {e : E}
    (hF : SaPlFn σ S e F) : Continuous (ntPlSec A j F e) := by
  set U : Set X.S := (A.hol j).source with hU
  have hUo : IsOpen U := (A.hol j).open_source
  set G : ℝ × ℝ → E := fun x => F (x + (-A.s0 j, 0)) with hGdef
  have hGs : ContDiff ℝ ∞ G := hF.smooth.comp (contDiff_id.add contDiff_const)
  have hGp : ∀ s t, G (s, t + 1) = G (s, t) := fun s t => by
    simp only [hGdef, Prod.mk_add_mk, add_zero]; exact hF.periodic _ _
  have hπ : 0 < 2 * Real.pi := by positivity
  have hcont : ContinuousOn (ntPlSec A j F e) U := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hw : A.hol j y = 0
    · set r₀ := Real.exp (-2 * Real.pi * (S + A.s0 j)) with hr₀
      have hr₀p : 0 < r₀ := Real.exp_pos _
      have hN' : (A.hol j).source ∩ A.hol j ⁻¹' Metric.ball 0 r₀ ∈ 𝓝 y :=
        ((A.hol j).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
          ⟨hy, by simp [hw, hr₀p]⟩
      refine (continuousAt_const (y := e)).congr ?_
      filter_upwards [hN'] with z hz
      by_cases hz0 : A.hol j z = 0
      · exact (ntPlSec_of_zero hz.1 hz0).symm
      · rw [ntPlSec_of_mem ⟨hz.1, hz0⟩]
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
      rw [ntPlSec_of_mem ⟨hz.1, hz.2⟩]
  set r₂ := Real.exp (-2 * Real.pi * (σ + A.s0 j))
  set K : Set X.S := (A.hol j).symm '' Metric.closedBall 0 r₂
  have hK : IsCompact K := (isCompact_closedBall 0 r₂).image (hN.smooth_symm j).continuous
  have hsupp : support (ntPlSec A j F e) ⊆ K := by
    intro y hy
    obtain ⟨hs, hw⟩ := ntPlSec_ne_zero hF hy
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
    have ht : w ∈ (A.hol j).target := by rw [hN.target j]; trivial
    exact (A.hol j).map_target ht
  exact hcont.continuous_of_tsupport_subset hUo
    ((closure_minimal hsupp hK.isClosed).trans hKU)

variable (A) in
/-- **The plateau section at the node pair `(jx, jy)`**: the plateau sections of `F` at the two
necks. -/
def ntPlat (jx jy : Fin A.nn) (F : ℝ × ℝ → E) (e : E) : Section E X := fun y =>
  ntPlSec A jx F e y + ntPlSec A jy F e y

variable (A) in
/-- **The nodal points of `jx`, `jy` form a union of nodal pairs.** -/
def NTPairClosed (jx jy : Fin A.nn) : Prop :=
  ∀ x y, s(x, y) ∈ X.nodes → (x = A.node jx ∨ x = A.node jy → y = A.node jx ∨ y = A.node jy)

include hN in
/-- At a nodal point of the atlas the plateau section is `e` at `jx`, `jy` and `0` elsewhere. -/
lemma ntPlat_node {σ S : ℝ} (hσ : 0 ≤ σ) {jx jy : Fin A.nn} (hxy : jx ≠ jy) {F : ℝ × ℝ → E}
    {e : E} (hF : SaPlFn σ S e F) (j : Fin A.nn) :
    ntPlat A jx jy F e (A.node j) = if j = jx ∨ j = jy then e else 0 := by
  have hc := NTGlue.node_mem_ntCap (A := A) j
  simp only [ntPlat]
  by_cases hx : j = jx
  · subst hx
    rw [if_pos (Or.inl rfl), ntPlSec_node, ntPlSec_of_cap hN hσ hxy hF hc, add_zero]
  by_cases hy : j = jy
  · subst hy
    rw [if_pos (Or.inr rfl), ntPlSec_node, ntPlSec_of_cap hN hσ (Ne.symm hxy) hF hc, zero_add]
  rw [if_neg (by tauto), ntPlSec_of_cap hN hσ hx hF hc, ntPlSec_of_cap hN hσ hy hF hc, add_zero]

include hN in
lemma ntPlat_isContSection {σ S : ℝ} (jx jy : Fin A.nn) {F : ℝ × ℝ → E} {e : E}
    (hF : SaPlFn σ S e F) : IsContSection (fun _ => q) (ntPlat A jx jy F e) := fun x => by
  simp only [tcc_const (q := q)]
  exact ((ntPlSec_continuous hN jx hF).add (ntPlSec_continuous hN jy hF)).continuousAt

include hN in
lemma ntPlat_isMatching {σ S : ℝ} (hσ : 0 ≤ σ) {jx jy : Fin A.nn} (hxy : jx ≠ jy)
    (hP : NTPairClosed A jx jy) {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F) :
    IsMatchingSection X (ntPlat A jx jy F e) := by
  have hinj := ntNode_injective A hN
  have key : ∀ x y, s(x, y) ∈ X.nodes → ∀ j1 j2, A.node j1 = x → A.node j2 = y →
      (j1 = jx ∨ j1 = jy) → (j2 = jx ∨ j2 = jy) := by
    intro x y hn j1 j2 h1 h2 hj
    have := hP x y hn (by rcases hj with rfl | rfl <;> [exact Or.inl h1.symm; exact Or.inr h1.symm])
    rcases this with h | h
    · exact Or.inl (hinj (h2.trans h))
    · exact Or.inr (hinj (h2.trans h))
  intro x y hn
  obtain ⟨j1, h1⟩ := A.nodal_node _ hn x (Sym2.mem_mk_left x y)
  obtain ⟨j2, h2⟩ := A.nodal_node _ hn y (Sym2.mem_mk_right x y)
  have hn' : s(y, x) ∈ X.nodes := by rw [Sym2.eq_swap]; exact hn
  rw [← h1, ← h2, ntPlat_node hN hσ hxy hF, ntPlat_node hN hσ hxy hF]
  by_cases hj : j1 = jx ∨ j1 = jy
  · rw [if_pos hj, if_pos (key x y hn j1 j2 h1 h2 hj)]
  · rw [if_neg hj, if_neg fun h => hj (key y x hn' j2 j1 h2 h1 h)]

variable (A δ h0 hmono) in
open Classical in
/-- **The plateau tuple of `e` at `(jx, jy)`**: no disc blocks; at the necks `jx`, `jy` the
constants `e_k*(e)` and the remainders `-e_k*(e) · saEPsi σ`; `0` at the other necks. -/
def ntPlTup (jx jy : Fin A.nn) {σ : ℝ} (hσ : 0 ≤ σ) (e : E) : (blocks A δ h0 hmono) 0 :=
  (0, fun jk => if jk.1 = jx ∨ jk.1 = jy then (crd jk.2 e,
    -(crd jk.2 e) • toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ)) else 0)

open Classical in
lemma ntPlTup_snd (jx jy : Fin A.nn) {σ : ℝ} (hσ : 0 ≤ σ) (e : E)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (ntPlTup A δ h0 hmono jx jy hσ e).2 jk = if jk.1 = jx ∨ jk.1 = jy then (crd jk.2 e,
      -(crd jk.2 e) • toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ)) else 0 := rfl

include hN hX in
lemma ntPlat_disc {σ σ₁ S : ℝ} (hσ₁ : ntFarBound A σ₁) (hj : ∀ j, σ₁ ≤ σ + A.s0 j)
    (h1 : 1 ≤ σ) {jx jy : Fin A.nn} {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F) (i : Fin A.nd)
    {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    ntPlat A jx jy F e (X.discPt (A.center i) (A.ε i) p) = 0 := by
  have hz : ∀ j, ntPlSec A j F e (X.discPt (A.center i) (A.ε i) p) = 0 := fun j => by
    by_contra hne
    obtain ⟨hs, hw⟩ := ntPlSec_ne_zero hF hne
    rcases hw with hw | ⟨hw, hσ⟩
    · exact NTGlue.wN_ne_zero hN hX hp hs hw
    obtain ⟨a, ha⟩ := mem_secT_some (A.hol j (X.discPt (A.center i) (A.ε i) p))
    have hK : p ∈ KDn A i j a := by
      refine ⟨hp, subset_tsupport _ (mem_support.2 ?_), ha⟩
      rw [nt_chiSN_eq_one_of hs hw (by linarith [hj j])]
      exact one_ne_zero
    have := hσ₁.2 i j a p hK
    simp only [wN] at this
    linarith [hj j]
  simp only [ntPlat, hz, add_zero]

include hN hX in
/-- **The representatives of the plateau section at `(jx, jy)`**: the plateau tuple. -/
theorem ntPlat_isRep {σ σ₁ : ℝ} (hσ₁ : ntFarBound A σ₁) (hj : ∀ j, σ₁ ≤ σ + A.s0 j)
    (h1 : 1 ≤ σ) {jx jy : Fin A.nn} (hxy : jx ≠ jy) (e : E) :
    IsRep (ntPlat A jx jy (saPlF σ e) e)
      (ntPlTup A δ h0 hmono jx jy (show (0 : ℝ) ≤ σ by linarith) e) := by
  have hF := saPlFn_saPlF σ e
  have hσ : (0 : ℝ) ≤ σ := by linarith
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · have e0 : discBlock (ntPlTup A δ h0 hmono jx jy hσ e) i k = 0 := rfl
    rw [e0]
    filter_upwards [val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
    rw [hp]
    simp only [discRep, tcc_const (q := q), Pi.zero_apply]
    by_cases hc : discCut p = 0
    · rw [hc, zero_mul]
    · rw [ntPlat_disc hN hX hσ₁ hj h1 hF i (tsupport_discCut (subset_tsupport _ hc)), map_zero,
        mul_zero]
  · change ((ntPlTup A δ h0 hmono jx jy hσ e).2 (j, k)).1 = crd k (ntPlat A jx jy _ e (A.node j))
    rw [ntPlat_node hN hσ hxy hF]
    by_cases hj' : j = jx ∨ j = jy
    · rw [ntPlTup_snd, if_pos hj', if_pos hj']
    · rw [ntPlTup_snd, if_neg hj', if_neg hj', map_zero]; rfl
  · have hpol : ∀ p : ℝ × ℝ, 0 < p.1 → ntPlat A jx jy (saPlF σ e) e
        (X.polar (A.hol j) (p.1 + A.s0 j, p.2)) =
          if j = jx ∨ j = jy then saPlF σ e p else 0 := fun p hp => by
      have hc := NTGlue.polar_mem_ntCap hN j (show A.s0 j ≤ (p.1 + A.s0 j, p.2).1 by
        change A.s0 j ≤ p.1 + A.s0 j; linarith)
      simp only [ntPlat]
      by_cases hx : j = jx
      · subst hx
        rw [if_pos (Or.inl rfl), ntPlSec_polar hN j hF, ntPlSec_of_cap hN hσ hxy hF hc, add_zero]
      by_cases hy : j = jy
      · subst hy
        rw [if_pos (Or.inr rfl), ntPlSec_polar hN j hF, ntPlSec_of_cap hN hσ (Ne.symm hxy) hF hc,
          zero_add]
      rw [if_neg (by tauto), ntPlSec_of_cap hN hσ hx hF hc, ntPlSec_of_cap hN hσ hy hF hc,
        add_zero]
    by_cases hj' : j = jx ∨ j = jy
    · change (H.val ((ntPlTup A δ h0 hmono jx jy hσ e).2 (j, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      have eb : ((ntPlTup A δ h0 hmono jx jy hσ e).2 (j, k)).2 =
          -(crd k e) • toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ) := by
        rw [ntPlTup_snd, if_pos hj']
      rw [eb]
      filter_upwards [val_smul_ae (-(crd k e)) (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
          (isTest_saEPsi hσ)),
        val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ)] with p hp1 hp2
      rw [hp1]
      have hp2' : (H.val (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
          (isTest_saEPsi hσ)) : ℝ × ℝ → ℝ) p = saEPsi σ p.1 := hp2
      simp only [neckRep, neckConst, tcc_const (q := q), ntPlat_node hN hσ hxy hF, if_pos hj',
        smul_eq_mul]
      rw [hp2', saEPsi]
      by_cases hp : 0 < p.1
      · rw [hpol p hp, if_pos hj', saPlF, map_smul, smul_eq_mul]
        have hst : Real.smoothTransition p.1 * reinsCut σ p.1 = reinsCut σ p.1 := by
          by_cases hs : 1 ≤ p.1
          · rw [Real.smoothTransition.one_of_one_le hs, one_mul]
          · rw [reinsCut_zero (by linarith [not_le.1 hs]), mul_zero]
        linear_combination (-(crd k e)) * hst
      · have hp0 : p.1 ≤ 0 := not_lt.1 hp
        rw [Real.smoothTransition.zero_of_nonpos hp0, reinsCut_zero (by linarith), zero_mul]
        ring
    · change (H.val ((ntPlTup A δ h0 hmono jx jy hσ e).2 (j, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      have eb : ((ntPlTup A δ h0 hmono jx jy hσ e).2 (j, k)).2 =
          (0 : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) := by
        rw [ntPlTup_snd, if_neg hj']; rfl
      rw [eb]
      filter_upwards [val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
      rw [hp]
      simp only [neckRep, neckConst, tcc_const (q := q), ntPlat_node hN hσ hxy hF, if_neg hj',
        map_zero, sub_zero, Pi.zero_apply]
      by_cases hp1 : 0 < p.1
      · rw [hpol p hp1, if_neg hj', map_zero, mul_zero]
      · rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hp1), zero_mul]

include hN hX in
/-- **The plateau tuple at `(jx, jy)` lies in the representatives of the continuous matching
sections.** -/
theorem nt_plTup_mem_sectionsSub {σ σ₁ : ℝ} (hσ₁ : ntFarBound A σ₁) (hj : ∀ j, σ₁ ≤ σ + A.s0 j)
    (h1 : 1 ≤ σ) {jx jy : Fin A.nn} (hxy : jx ≠ jy) (hP : NTPairClosed A jx jy) (e : E) :
    ntPlTup A δ h0 hmono jx jy (show (0 : ℝ) ≤ σ by linarith) e ∈ sectionsSub A δ h0 hmono :=
  ⟨ntPlat A jx jy (saPlF σ e) e, ntPlat_isContSection hN jx jy (saPlFn_saPlF σ e),
    ntPlat_isMatching hN (by linarith) hxy hP (saPlFn_saPlF σ e),
    ntPlat_isRep hN hX hσ₁ hj h1 hxy e⟩

end NTFar

end GWMemoir

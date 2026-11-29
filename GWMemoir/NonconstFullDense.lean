import GWMemoir.NonconstFullRep

/-!
# The blocks of the smooth sections are dense in `H^{3,δ₀}_c(S², u*TQ)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (p. 66), for the
constant maps from `sphere3`.  `GWMemoir.ChartChangeDensity` builds, from a smooth partition of
unity `ρ_j` subordinate to the discs, the operator `Φ` that is the identity on the section space
and sends a tuple of test functions `φ` to the representatives of the continuous section
`secOf ρ φ = ∑_j ρ_j / discCut(p_j) · φ_j(p_j)`.

* `ncFull_contMDiff_secTerm`, `ncFull_contMDiff_secOf`: that section is smooth.
* `ncFull_isRep_secOp`: `Φ φ` is the tuple of representatives of `secOf ρ φ`.
* `ncFull_isRep_unique`: representatives are unique.
* **`ncFull_sectionSpace_sub_closure`**: every element of the section space is a limit of the
  blocks `smoothBlocks ξ` of smooth sections `ξ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The section built from test functions is smooth -/

section SmoothSec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m}

/-- **One term of `secOf` is smooth.** -/
lemma ncFull_contMDiff_secTerm {ρ : X.S → ℝ} (hρs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ) {z : X.S}
    {ε : ℝ} (hρ : tsupport ρ ⊆ discSet z ε) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (secTerm ρ z ε φ) := by
  intro y
  by_cases hy : y ∈ discSet z ε
  · have hst : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ (stripPt z ε) y := by
      have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z) y :=
        contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hy.1)
      exact (contDiff_placeInv z ε).contMDiff.contMDiffAt.comp y h1
    have hne : discCut (stripPt z ε y) ≠ 0 := (discCut_pos hy.2).ne'
    have hh : ContDiffAt ℝ ∞ (fun p => (discCut p)⁻¹ * φ p) (stripPt z ε y) :=
      (contDiff_discCut.contDiffAt.inv hne).mul hφ.contDiffAt
    have e : secTerm ρ z ε φ = fun y' => ρ y' * ((discCut (stripPt z ε y'))⁻¹ *
        φ (stripPt z ε y')) := by
      funext y'
      simp only [secTerm, div_eq_mul_inv, mul_assoc]
    rw [e]
    exact (hρs y).mul (hh.comp_contMDiffAt hst)
  · have h0 : ρ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hρ h)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y' hy'
    simp [secTerm, hy']

variable {u : X.S → Q} (A : SectionAtlas (E := E) X u)

/-- **The section `secOf ρ φ` built from smooth functions is smooth.** -/
lemma ncFull_contMDiff_secOf {ρ : Fin A.nd → X.S → ℝ}
    (hρs : ∀ j, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ρ j))
    (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))
    {φ : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ} (hφ : ∀ jk, ContDiff ℝ ∞ (φ jk)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (secOf A ρ φ) := by
  set L : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (Module.finBasis ℝ E).equivFun.symm.toLinearMap
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ fun y kk =>
      ∑ j, secTerm (ρ j) (A.center j) (A.ε j) (φ (j, kk)) y :=
    contMDiff_pi_space.2 fun kk => contMDiff_finsetSum fun j _ =>
      ncFull_contMDiff_secTerm (hρs j) (hρ j) (hφ (j, kk))
  exact L.contDiff.comp_contMDiff hs

end SmoothSec

/-! ## 2. `Φ` of a tuple of test functions represents `secOf ρ φ` -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
  {q : Q} {u : X.S → Q} (hu : ∀ x, u x = q) {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  {D : Fin A.nd → Fin A.nd → ChartChange}
  (hDK : ∀ i j, (D i j).K = pieceK (ρ j) (A.center i) (A.ε i))
  (hDψ : ∀ i j, ∀ p ∈ (D i j).K,
    (D i j).ψ p = dtrans (A.center i) (A.ε i) (A.center j) (A.ε j) p)
  (hc : ∀ i j, ContDiff ℝ ∞ (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)))
  (hs : ∀ i j, tsupport (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) ⊆ (D i j).K)

include hT hu hDK hDψ in
/-- **`Φ φ` is the tuple of representatives of `secOf ρ φ`** for a tuple `φ` of test
functions. -/
lemma ncFull_isRep_secOp (hnn : IsEmpty (Fin A.nn))
    (φ : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (hφ : ∀ ik, IsTest (φ ik)) :
    IsRep (secOf A (fun j => ρ j) φ)
      (secOp δ h0 hmono D (fun i j => coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j))
        hc hs 0 ((fun ik => toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ ik)),
          fun jk => isEmptyElim jk.1)) := by
  refine ⟨fun i kk => ?_, fun j => isEmptyElim j⟩
  set w : (blocks A δ h0 hmono) 0 :=
    ((fun ik => toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ ik)), fun jk => isEmptyElim jk.1)
  have h1 : ∀ᵐ x ∂cyl, ∀ j, coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) x *
      H.val (w.1 (j, kk)) ((D i j).ψ x) =
        coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) x * φ (j, kk) ((D i j).ψ x) :=
    ae_all_iff.2 fun j => ChartChange.comp_congr (hs i j)
      (MemLp.coeFn_toLp ((hφ (j, kk)).memLp 2))
  filter_upwards [coeFn_secOp D _ hc hs w (i, kk), h1] with x hx1 hx2
  refine hx1.trans ?_
  simp only [hx2]
  rw [Finset.sum_congr rfl fun j _ => term_eq hT (hDK i j) (hDψ i j) (φ (j, kk)) x,
    ← Finset.mul_sum, discRep_const hu, crd_secOf]

/-- **The representatives of a section are unique** (no nodes). -/
lemma ncFull_isRep_unique (hnn : IsEmpty (Fin A.nn)) {η : Section E X}
    {v w : (blocks A δ h0 hmono) 0} (hv : IsRep η v) (hw : IsRep η w) : v = w :=
  Prod.ext (funext fun ik => H_ext_ae ((hv.1 ik.1 ik.2).trans (hw.1 ik.1 ik.2).symm))
    (funext fun jk => isEmptyElim jk.1)

end Rep

/-! ## 3. Density -/

section Dense

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The blocks of the smooth sections. -/
def ncFull_smoothSet : Set ((blocks A δ h0 hmono) 0) :=
  {v | ∃ (ξ : S2 → E) (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ), v = smoothBlocks A δ h0 hmono hξ}

/-- **The blocks of the smooth sections are dense in `H^{3,δ₀}_c(S², u*TQ)`.** -/
theorem ncFull_sectionSpace_sub_closure :
    (sectionSpace A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) ⊆
      closure (ncFull_smoothSet A δ h0 hmono) := by
  have hT := sphere3_chartsOnto
  have hu : ∀ x : sphere3.S, (fun _ : sphere3.S => q) x = q := fun _ => rfl
  obtain ⟨ρ, hρ⟩ := exists_partition (rfl : sphere3.nodes = ∅) hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  choose D hDK hDψ using fun i j : Fin A.nd =>
    exists_chartChange hT (ρ := ρ j) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ' j)
  have hc : ∀ i j, ContDiff ℝ ∞ (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) :=
    fun i j => contDiff_coefS hT (ρ j) _ _ _ _ (hρ' j)
  have hs : ∀ i j, tsupport (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) ⊆
      (D i j).K := fun i j => (hDK i j).symm ▸ tsupport_coefS_sub hT _ _ _ _ _
  have hnn := isEmpty_neck_of_nodes_empty (rfl : sphere3.nodes = ∅) A
  have hS := sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono
  set Φ := secOp δ h0 hmono D (fun i j => coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j))
    hc hs with hΦ
  let T : Set ((blocks A δ h0 hmono) 0) :=
    (univ.pi fun _ => {g : (Neck.scCyl δ h0 hmono) 0 |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ univ
  have hd : Dense T :=
    (dense_pi univ fun _ _ => dense_test (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod dense_univ
  have himg : Φ 0 '' T ⊆ ncFull_smoothSet A δ h0 hmono := by
    rintro _ ⟨w, hw, rfl⟩
    choose φ hφ hwφ using fun ik => hw.1 ik (mem_univ _)
    have hw' : w = ((fun ik => toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ ik)),
        fun jk => isEmptyElim jk.1) :=
      Prod.ext (funext hwφ) (funext fun jk => isEmptyElim jk.1)
    have hsm := ncFull_contMDiff_secOf A (fun j => (ρ j).contMDiff) hρ' fun jk => (hφ jk).smooth
    refine ⟨secOf A (fun j => ρ j) φ, hsm, ?_⟩
    rw [hw']
    exact ncFull_isRep_unique hnn (ncFull_isRep_secOp hT hu hDK hDψ hc hs hnn φ hφ)
      (isRep_smoothBlocks A δ h0 hmono hsm)
  intro x hx
  have hx' : x ∈ sectionsSub A δ h0 hmono := by rw [← hS]; exact hx
  have hfix : Φ 0 x = x := secOp_fix hT hu hρ' hDK hDψ hc hs hnn hx'
  rw [← hfix]
  exact closure_mono himg (image_closure_subset_closure_image (Φ 0).continuous
    ⟨x, hd x, rfl⟩)

end Dense

end GWMemoir

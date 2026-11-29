import GWMemoir.NcNodeFrFred
import GWMemoir.NcSmoothPts

/-!
# The sections of `H^{3,δ₀}_c` near a nonconstant nodal map: differentiability in the discs and
smoothness of the smooth points on the core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), on two spheres joined at a node, for the data `NcNodeData` (a map `u` constant near
the node, with a cut-off `χ` of the core supported in the disc `i₀`).

* `ncDer_mdiff_disc`: a continuous section with block representatives is differentiable at
  every point of every disc of the atlas.  Every point of `H^{3,δ₀}_c` is such a section
  (`sectionSpace_eq_sectionsSub`), so this is what density of smooth sections is used for.
* `ncDer_exists_bump`: a smooth `ρ`, equal to `1` near the support of `χ`, with support in the
  disc `i₀`.
* **`ncDer_smooth_on_core`**: a smooth point `x` of `H^{3,δ₀}_c` is the tuple of blocks of a
  continuous section `ζ` which agrees, near every point of the support of `χ`, with a smooth
  section `ζ̃` (`ζ̃ = ρ ζ`).  No regularity at the nodal points is needed for this: the
  linearization at `x` only sees `ζ` on the core.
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
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-! ## 1. Differentiability in the discs -/

section Disc

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **A continuous section with block representatives is differentiable in every disc.** -/
theorem ncDer_mdiff_disc {η : Section E twoSpheres} (hc : Continuous η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (i : Fin A.nd) {y : twoSpheres.S}
    (hy : y ∈ discSet (A.center i) (A.ε i)) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y := by
  have hu : ∀ x : twoSpheres.S, (fun _ : twoSpheres.S => (0 : E)) x = 0 := fun _ => rfl
  have D : ∀ k, DiscC1 A δ h0 hmono v η i k := fun k =>
    (exists_discC1 twoSpheres_chartsOnto hu hc hr i k).some
  have h := (formDiscRep_dForm twoSpheres_chartsOnto hu D hy.2).1
  have e : twoSpheres.discPt (A.center i) (A.ε i) (stripPt (A.center i) (A.ε i) y) = y := by
    rw [NodalSurface.discPt, stripPt, place_placeInv _ (A.ε_pos i).ne']
    exact (extChartAt 𝓘(ℝ, E2) (A.center i)).left_inv hy.1
  rw [← e]
  exact h

/-- Every point of `H^{3,δ₀}_c` is the tuple of blocks of a continuous section. -/
theorem ncDer_exists_section {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    ∃ η : Section E twoSpheres, Continuous η ∧ IsRep η v := by
  rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨η, continuous_of_isContSection (X := twoSpheres) (fun _ => rfl) hc, hr⟩

end Disc

/-! ## 2. A bump equal to `1` near the core -/

section Bump

variable (N : NcNodeData E A)

lemma isCompact_tsupport_chi : IsCompact (tsupport N.chi) :=
  (isClosed_tsupport _).isCompact

/-- **A smooth `ρ`, `= 1` near the support of `χ`, supported in the disc `i₀`.** -/
theorem ncDer_exists_bump : ∃ ρ : twoSpheres.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ ∧
    tsupport ρ ⊆ discSet (A.center N.i0) (A.ε N.i0) ∧
    ∀ y ∈ tsupport N.chi, ∀ᶠ y' in 𝓝 y, ρ y' = 1 := by
  obtain ⟨U, hU, hKU, hUc⟩ := normal_exists_closure_subset (isClosed_tsupport N.chi)
    (isOpen_discSet (A.center N.i0) (A.ε N.i0)) N.chi_disc
  obtain ⟨V, hV, hUV, hVc⟩ := normal_exists_closure_subset isClosed_closure
    (isOpen_discSet (A.center N.i0) (A.ε N.i0)) hUc
  obtain ⟨ρ, hρ, -, hsupp, h1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E2) (n := (⊤ : ℕ∞)) hV
    isClosed_closure hUV
  refine ⟨ρ, hρ, ?_, fun y hy => ?_⟩
  · rw [tsupport, hsupp]; exact hVc
  · filter_upwards [hU.mem_nhds (hKU hy)] with y' hy'
    exact (h1 y').1 (subset_closure hy')

end Bump

/-! ## 3. Smooth points are smooth on the core -/

section Core

variable (N : NcNodeData E A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The section `∑_l ρ / β(p) · φ_l(p) e_l`, `p` the strip coordinate of the disc `i₀`. -/
def ncDerSec (ρ : twoSpheres.S → ℝ) (φ : Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) :
    Section E twoSpheres := fun y =>
  (Module.finBasis ℝ E).equivFun.symm fun l => secTerm ρ (A.center N.i0) (A.ε N.i0) (φ l) y

lemma contMDiff_ncDerSec {ρ : twoSpheres.S → ℝ} (hρs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ)
    (hρ : tsupport ρ ⊆ discSet (A.center N.i0) (A.ε N.i0))
    {φ : Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ} (hφ : ∀ l, ContDiffOn ℝ ∞ (φ l) openStrip) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (N.ncDerSec ρ φ) := by
  set L : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (Module.finBasis ℝ E).equivFun.symm.toLinearMap
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ fun y l =>
      secTerm ρ (A.center N.i0) (A.ε N.i0) (φ l) y :=
    contMDiff_pi_space.2 fun l => ncSP_contMDiff_secTerm hρs hρ (hφ l)
  exact L.contDiff.comp_contMDiff hs

lemma crd_ncDerSec (ρ : twoSpheres.S → ℝ) (φ : Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (l : Fin (Module.finrank ℝ E)) (y : twoSpheres.S) :
    crd l (N.ncDerSec ρ φ y) = secTerm ρ (A.center N.i0) (A.ε N.i0) (φ l) y := by
  rw [ncDerSec, crd, Module.Basis.coord_apply, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- **A smooth point of `H^{3,δ₀}_c` is smooth on the core**: if every block `(i₀, l)` of `v`
lies in `⋂_m H^{3+m,δ_m}`, then `v` is the tuple of blocks of a continuous section `ζ` which
agrees near every point of the support of `χ` with a smooth section `ζ̃`. -/
theorem ncDer_smooth_on_core {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (hsm : ∀ l m, ∃ w : H (3 + m) (Neck.δ_nonneg δ h0 hmono m),
      H.val w = H.val (v.1 (N.i0, l))) :
    ∃ ζ ζt : Section E twoSpheres, Continuous ζ ∧ IsRep ζ v ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ζt ∧ ∀ y ∈ tsupport N.chi, ζ =ᶠ[𝓝 y] ζt := by
  obtain ⟨ζ, hc, hr⟩ := ncDer_exists_section hv
  obtain ⟨ρ, hρs, hρ, hρ1⟩ := N.ncDer_exists_bump
  have hφ := fun l => ncSP_exists_smooth_rep (Neck.δ_nonneg δ h0 hmono) (v.1 (N.i0, l)) (hsm l)
  choose φ hφc hφs hφae using hφ
  have hu : ∀ x : twoSpheres.S, (fun _ : twoSpheres.S => (0 : E)) x = 0 := fun _ => rfl
  have heq : ∀ l, EqOn (φ l) (fun p => discCut p * ek A N.i0 l ζ p) openStrip := fun l =>
    eqOn_strip_of_ae (hφc l) (continuous_discCut.mul (continuous_ek twoSpheres_chartsOnto hc _ l))
      ((hφae l).symm.trans ((hr.1 N.i0 l).trans (Eventually.of_forall fun p => by
        rw [discRep_const hu]; rfl)))
  have hval : ∀ y, N.ncDerSec ρ φ y = ρ y • ζ y := by
    intro y
    refine (Module.finBasis ℝ E).ext_elem fun l => ?_
    change crd l (N.ncDerSec ρ φ y) = crd l (ρ y • ζ y)
    rw [N.crd_ncDerSec, map_smul, smul_eq_mul, secTerm]
    by_cases h : ρ y = 0
    · rw [h, zero_div, zero_mul, zero_mul]
    · have hy : y ∈ discSet (A.center N.i0) (A.ε N.i0) := hρ (subset_tsupport _ h)
      have hp : stripPt (A.center N.i0) (A.ε N.i0) y ∈ discD := hy.2
      have hne : discCut (stripPt (A.center N.i0) (A.ε N.i0) y) ≠ 0 := (discCut_pos hp).ne'
      have e : twoSpheres.discPt (A.center N.i0) (A.ε N.i0)
          (stripPt (A.center N.i0) (A.ε N.i0) y) = y := by
        rw [NodalSurface.discPt, stripPt, place_placeInv _ (A.ε_pos N.i0).ne']
        exact (extChartAt 𝓘(ℝ, E2) (A.center N.i0)).left_inv hy.1
      rw [heq l (discD_sub hp)]
      simp only [ek]
      rw [e]
      field_simp
  refine ⟨ζ, N.ncDerSec ρ φ, hc, hr, N.contMDiff_ncDerSec hρs hρ hφs, fun y hy => ?_⟩
  filter_upwards [hρ1 y hy] with y' hy'
  rw [hval, hy', one_smul]

end Core

end NcNodeData

end GWMemoir

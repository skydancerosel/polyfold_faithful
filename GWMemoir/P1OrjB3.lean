import GWMemoir.P1OrjB2

/-!
# The linearization at a smooth centre and the linearization at the identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), Propositions
4.23 (1) and 4.25 (pp. 118–121), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Let `g : TS² ≅ u*TS²` be a smooth complex isomorphism (`P1olbFr`).  It gives sc-isomorphisms
between the section spaces at `u` and at the identity, and between the fibres.  Since `g` is
complex linear, it intertwines the two Cauchy–Riemann operators up to a term of order zero.

* `p1olb_disc_left`, `p1olb_disc_right`: composites of a smooth coefficient `Z` of order zero with
  smooth matrix functions;
* `p1olbZ g`, `p1olbZ_smooth`: the coefficient of order zero at `u`; **`p1olb_CR`**:
  `g ∘ Ψ⁻¹ (½ (dξ' + i dξ' j) + Z₁ ξ') = Ψ_u⁻¹ (½ (dξ + i dξ j) + Z ξ)`, `ξ = Ψ_u θ`,
  `ξ' = Ψ g⁻¹ θ`;
* `p1olbA0 C`: the atlas of `C` as an atlas of the identity;
* `P1olbGg C`: `g` together with the sc-isomorphisms `I : H(u*TS²) ≅ H(TS²)`, `η ↦ g⁻¹ η`, and
  `K : F_id ≅ F_u`, `ζ ↦ g ∘ ζ`; **`p1olb_exists_gg`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Coefficients of order zero -/

section Zer

variable {Z : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} {M : sphere3.S → C2 →L[ℝ] C2}

theorem p1olb_disc_left (hZ : IsDiscSmooth Z) (hM : IsSmoothMat M) :
    IsDiscSmooth fun y => (ContinuousLinearMap.compL ℝ E2 C2 C2 (M y)).comp (Z y) :=
  fun c ε hε e w => (contDiff_comp_discPt' hM c ε).clm_apply (hZ c ε hε e w)

theorem p1olb_disc_right (hZ : IsDiscSmooth Z) (hM : IsSmoothMat M) :
    IsDiscSmooth fun y => (Z y).comp (M y) := by
  intro c ε hε e w
  have h1 : ContDiff ℝ ∞ fun p => ∑ l, crdL l (M (sphere3.discPt c ε p) e) •
      Z (sphere3.discPt c ε p) (finBasis ℝ C2 l) (tangentCoordChange 𝓘(ℝ, E2) c
        (sphere3.discPt c ε p) (sphere3.discPt c ε p) w) :=
    ContDiff.sum fun l _ => ((crdL l).contDiff.comp ((contDiff_comp_discPt' hM c ε).clm_apply
      contDiff_const)).smul (hZ c ε hε _ w)
  refine (congrArg (ContDiff ℝ ∞) (funext fun p => ?_)).mpr h1
  set x := M (sphere3.discPt c ε p) e with hx
  have h2 : x = ∑ l, crdL l x • finBasis ℝ C2 l := ((finBasis ℝ C2).sum_repr x).symm
  change Z (sphere3.discPt c ε p) x _ = _
  conv_lhs => rw [h2]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]

end Zer

section CRid

variable {u : sphere3.S → S2} {g : sphere3.S → E2 →L[ℝ] E2} (hg : P1olbFr ncMU u g)
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (Z₁ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2)

/-- `Ψ g⁻¹ Ψ_u⁻¹`. -/
def p1olbM (u : sphere3.S → S2) (g : sphere3.S → E2 →L[ℝ] E2) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  (s2Psi (ncMU y)).comp ((Ring.inverse (g y)).comp (s2PsiInv (u y)))

/-- `Ψ_u g Ψ⁻¹`. -/
def p1olbN (u : sphere3.S → S2) (g : sphere3.S → E2 →L[ℝ] E2) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  (s2Psi (u y)).comp ((g y).comp (s2PsiInv (ncMU y)))

/-- **The coefficient of order zero at `u`.** -/
def p1olbZ (u : sphere3.S → S2) (g : sphere3.S → E2 →L[ℝ] E2) (y : sphere3.S) :
    C2 →L[ℝ] E2 →L[ℝ] C2 :=
  (ContinuousLinearMap.compL ℝ E2 C2 C2 (p1olbN u g y)).comp
    ((zConj J0C (p1olbM u g) + fun y => (Z₁ y).comp (p1olbM u g y)) y)

include hg hu

theorem p1olbM_smooth : IsSmoothMat (p1olbM u g) :=
  (hg.symm contMDiff_ncMU hu).mat hu contMDiff_ncMU

theorem p1olbN_smooth : IsSmoothMat (p1olbN u g) := hg.mat contMDiff_ncMU hu

theorem p1olbZ_smooth (h₁ : IsDiscSmooth Z₁) : IsDiscSmooth (p1olbZ Z₁ u g) :=
  p1olb_disc_left (isDiscSmooth_add (isDiscSmooth_zConj J0C (p1olbM_smooth hg hu))
    (p1olb_disc_right h₁ (p1olbM_smooth hg hu))) (p1olbN_smooth hg hu)

omit hu in
theorem p1olb_gi (y : sphere3.S) (x : E2) : Ring.inverse (g y) (g y x) = x :=
  congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.inverse_mul_cancel _ (hg.unit y))

omit hu in
theorem p1olb_ig (y : sphere3.S) (x : E2) : g y (Ring.inverse (g y) x) = x :=
  congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.mul_inverse_cancel _ (hg.unit y))

theorem p1olbM_J (y : sphere3.S) : J0C.comp (p1olbM u g y) = (p1olbM u g y).comp J0C := by
  ext1 x
  have h1 : s2PsiInv (u y) (J0C x) = jStdMap (u y) (s2PsiInv (u y) x) := s2PsiInv_I (u y) x
  have h2 := (hg.symm contMDiff_ncMU hu).cx y (s2PsiInv (u y) x)
  simp only [p1olbM, ContinuousLinearMap.comp_apply]
  rw [h1, h2]
  exact (s2Psi_j (ncMU y) _).symm

/-- **The isomorphism `g` and the Cauchy–Riemann operators.** -/
theorem p1olb_CR {θ : Section E2 sphere3}
    (hθ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ fun y : sphere3.S => s2Psi (u y) (θ y)) (y : sphere3.S) :
    (g y).comp ((s2PsiInv (ncMU y)).comp
      (s2CRForm Z₁ (fun y => s2Psi (ncMU y) (Ring.inverse (g y) (θ y))) y)) =
    (s2PsiInv (u y)).comp (s2CRForm (p1olbZ Z₁ u g) (fun y => s2Psi (u y) (θ y)) y) := by
  set X : Section C2 sphere3 := fun y => s2Psi (u y) (θ y) with hX
  have e1 : (fun y : sphere3.S => s2Psi (ncMU y) (Ring.inverse (g y) (θ y))) =
      fun y => p1olbM u g y (X y) := funext fun y => by
    simp only [p1olbM, hX, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi]
  have h1 := projF_dForm_mul (J₀ := J0C) (p1olbM_smooth hg hu) hθ (Jv := fun _ => J0C)
    (p1olbM_J hg hu) y
  have h2 : dbarVar (fun _ : sphere3.S => J0C) X y = projF J0C (dForm X) y := rfl
  have k1 : ∀ a, g y (s2PsiInv (ncMU y) (p1olbM u g y a)) = s2PsiInv (u y) a := fun a => by
    simp only [p1olbM, ContinuousLinearMap.comp_apply]
    rw [s2PsiInv_s2Psi, p1olb_ig hg]
  have k2 : ∀ a, g y (s2PsiInv (ncMU y) a) = s2PsiInv (u y) (p1olbN u g y a) := fun a => by
    simp only [p1olbN, ContinuousLinearMap.comp_apply]
    rw [s2PsiInv_s2Psi]
  rw [e1]
  ext1 v
  have e2 : s2CRForm Z₁ (fun y => p1olbM u g y (X y)) y v =
      p1olbM u g y (projF J0C (dForm X) y v) + (zConj J0C (p1olbM u g) y (X y) v +
        Z₁ y (p1olbM u g y (X y)) v) := by
    have h3 := congrArg (fun T : E2 →L[ℝ] C2 => T v) h1
    rw [h2] at h3
    change projF J0C (dForm fun y => p1olbM u g y (X y)) y v + Z₁ y (p1olbM u g y (X y)) v = _
    rw [← add_assoc]
    exact congrArg (· + _) h3
  change g y (s2PsiInv (ncMU y) (s2CRForm Z₁ (fun y => p1olbM u g y (X y)) y v)) =
    s2PsiInv (u y) (projF J0C (dForm X) y v + p1olbN u g y (zConj J0C (p1olbM u g) y (X y) v +
        Z₁ y (p1olbM u g y (X y)) v))
  rw [e2, map_add, map_add, k1, k2, map_add (s2PsiInv (u y))]

end CRid

/-! ## 2. The sc-isomorphisms -/

section Gg

variable (C : P1ggCentre)

theorem p1olb_hD0 : DiscsInChartsAt ncMU C.A := fun _ _ _ =>
  discPt_mem_source sphere3_chartsOnto _ _ _

/-- The atlas of the centre as an atlas of the identity. -/
abbrev p1olbA0 : SectionAtlas (E := E2) sphere3 ncMU := reAtlasD ncMU C.A (p1olb_hD0 C)

theorem p1olb_hA0 : DiscsInCharts (p1olbA0 C) := discsInCharts_reAtlasD

/-- The section space at the identity. -/
abbrev p1olbW0 : ScBanach := s2SecSc (p1olb_hA0 C) C.δ C.h0 C.hmono

/-- The fibre at the identity. -/
abbrev p1olbF0 : ScBanach := s2FibSc jStd (p1olb_hA0 C) C.δ C.h0 C.hmono

/-- **A smooth complex isomorphism `TS² ≅ u*TS²` with its sc-isomorphisms.** -/
structure P1olbGg where
  g : sphere3.S → E2 →L[ℝ] E2
  fr : P1olbFr ncMU C.u g
  I : ScIso C.W (p1olbW0 C)
  hI : ∀ (η : Section E2 sphere3) (v : C.W 0), IsRep η v.1 →
    IsRep (A := p1olbA0 C) (fun y => Ring.inverse (g y) (η y)) (I 0 v).1
  K : ScIso (p1olbF0 C) (p1olbFb C)
  hK : ∀ (ξ : Form E2 sphere3) (v : (p1olbF0 C) 0), IsFormRep (A := p1olbA0 C) ξ v.1 →
    IsFormRep (fun y => (g y).comp (ξ y)) (K 0 v).1

theorem p1olb_exists_gg (h : P1olbHemi C) : Nonempty (P1olbGg C) := by
  obtain ⟨g, hg⟩ := p1olb_exists_fr h
  have hs := hg.symm contMDiff_ncMU C.hu
  obtain ⟨I, hI⟩ := exists_bunSecIsoD C.hu contMDiff_ncMU (hs.bunSmoothD C.hu contMDiff_ncMU)
    (hg.bunSmoothD contMDiff_ncMU C.hu) (fun y v => p1olb_ig hg y v) (fun y v => p1olb_gi hg y v)
    C.hA (hD := p1olb_hD0 C) C.δ C.h0 C.hmono
    (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto C.hu C.A C.hA C.δ C.h0 C.hmono)
    (ncM_sectionsDense C.δ C.h0 C.hmono (p1olbA0 C) (p1olb_hA0 C))
  obtain ⟨K, hK⟩ := exists_bunFibIsoD contMDiff_ncMU C.hu (hg.bunSmoothD contMDiff_ncMU C.hu)
    (hs.bunSmoothD C.hu contMDiff_ncMU) (fun y v => p1olb_gi hg y v) (fun y v => p1olb_ig hg y v)
    (p1olb_hA0 C) (hD := (C.hA : DiscsInChartsAt C.u (p1olbA0 C))) C.δ C.h0 C.hmono
    (fun y v => (hg.cx y v).symm) (fun y v => (hs.cx y v).symm)
    (ncM_formsDense C.δ C.h0 C.hmono jStd (p1olbA0 C) (p1olb_hA0 C))
    (formsDense_of_discsInCharts rfl sphere3_chartsOnto C.hu jStd C.A C.hA C.δ C.h0 C.hmono)
  exact ⟨⟨g, hg, I, hI, K, hK⟩⟩

end Gg

end GWMemoir

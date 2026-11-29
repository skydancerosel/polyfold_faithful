import GWMemoir.NcNodeDerSlope
import GWMemoir.NcNodeFrWitness

/-!
# Proposition 4.23 (1) for the filled section near a nonconstant nodal map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), on two spheres joined at a node, for the filled section
`f̃(a, η) = T_a η + Ñ(η)` of `GWMemoir.NcNodeFilled` (`NcNodeData.fN`), when the cut-off `χ` of the
core vanishes near the polar regions of the necks and near the nodal points.

## The linearization at a smooth point

At a smooth point `(a, ζ)` of `U = {|a| < a₀} ⊂ ℂ ⊕ H^{3,δ₀}_c`, `ζ` is smooth on the core
(`ncDer_smooth_on_core`) and the derivative of `Ñ` is `D(M_c ·) + K_Z` (`ncDer_fderiv_NL`), so

  `Df̃(a, ζ)(0, h) = T_a h + D(M_c h) + K_Z h`

is the operator `ncFrFam a` of `GWMemoir.NcNodeFrFred` built from the coefficients of `ζ`
(`ncDer_derivOpAt_snd`), sc-Fredholm of index `dim E` for every `a`.  The `a`-column has finite
rank and smooth values.

## Main results

* `ncDer_isScFredholm_of_snd`: a linearization on `ℂ ⊕ E` whose `E`-column is an sc-Fredholm
  `T` is sc-Fredholm of index `ind T + 2`.
* **`memoir_proposition_4_23_1_ncNode`**: bullet (1) of Proposition 4.23 for `f̃`: at every smooth
  point of `U` the linearization is sc-Fredholm, of index `dim E + 2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Linearizations with an sc-Fredholm column -/

section Gen

variable {X Y : ScBanach}

/-- **A linearization on `ℂ ⊕ E` whose `E`-column is sc-Fredholm is sc-Fredholm**, of index
`ind T + 2`: the `ℂ`-column has finite rank and smooth values. -/
theorem ncDer_isScFredholm_of_snd (L : ScOperator (linFamDom X) Y) (T : ScOperator X Y)
    (hT : IsScFredholm T) (hLT : ∀ h : X 0, L 0 ((0 : ℂ), h) = T 0 h) :
    IsScFredholm L ∧ scIndex L = scIndex T + 2 := by
  set c : ℂ →L[ℝ] Y 0 := (L 0).comp (ContinuousLinearMap.inl ℝ ℂ (X 0)) with hc
  have hL0 : L 0 = (T 0).comp (ContinuousLinearMap.snd ℝ ℂ (X 0)) +
      c.comp (ContinuousLinearMap.fst ℝ ℂ (X 0)) := by
    refine ContinuousLinearMap.ext fun p => ?_
    have e : p = ((0 : ℂ), p.2) + (p.1, 0) := by ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, hLT]
    simp [hc]
  have hcomp : IsCompactOperator (c.comp (ContinuousLinearMap.fst ℝ ℂ (X 0))) :=
    (isCompactOperator_of_finiteDimensional_range c).comp_clm _
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  have hF0 : (L 0).IsFredholm := by
    rw [hL0]; exact isFredholm_add_isCompactOperator (isFredholm_comp_snd _ hF) hcomp
  have hsm : ∀ b, c b ∈ Y.smooth := fun b => L.map_smooth (mem_smooth_fst b)
  refine ⟨isScFredholm_of_isRegularizing hF0 fun m e he => ?_, ?_⟩
  · have hc' : c e.1 ∈ range (Y.toBase m) := (ScScale.mem_smooth_iff _).1 (hsm e.1) m
    have hT' : T 0 e.2 ∈ range (Y.toBase m) := by
      obtain ⟨y₁, hy₁⟩ := he
      obtain ⟨y₂, hy₂⟩ := hc'
      refine ⟨y₁ - y₂, ?_⟩
      rw [map_sub, hy₁, hy₂, hL0]
      simp
    obtain ⟨y, hy⟩ := hreg m e.2 hT'
    exact ⟨((e.1, y) : (linFamDom X) m), by rw [linFamDom_toBase, hy]⟩
  · rw [scIndex_eq_fredholmIndex, scIndex_eq_fredholmIndex, hL0,
      fredholmIndex_add_isCompactOperator (isFredholm_comp_snd _ hF) hcomp,
      fredholmIndex_comp_snd _ hF]
    ring

end Gen

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => glueU N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 2. The derivative of `Ñ` at a smooth point -/

section Smooth

/-- The derivative of `Ñ` on the section space is the derivative of `Ñ` on the blocks. -/
lemma ncDer_fderiv_nSn_val (z h : SE 0) :
    (fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG 0) z h).1 =
      fderiv ℝ (N.NL G δ h0 hmono hA hδ 0) z.1 h.1 := by
  have hd := (((N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG 0).differentiable (by simp))
    z).hasFDerivAt
  have hN := (((N.contDiff_NL G δ h0 hmono hA hδ 0).differentiable (by simp)) z.1).hasFDerivAt
  set S := ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace N.D.acs A δ h0 hmono) 0).subtypeL
  set S' := ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL
  have h1 := S.hasFDerivAt.comp z hd
  have h2 := hN.comp z S'.hasFDerivAt
  have e : (S ∘ N.nSn hsm G δ h0 hmono hA hδ hδ0 hG 0) = N.NL G δ h0 hmono hA hδ 0 ∘ S' := rfl
  rw [e] at h1
  exact congrArg (fun L => L h) (h1.unique h2)

lemma ncDer_smooth_blocks {z : SE 0} (hz : z ∈ (SE).smooth) (l : Fin (Module.finrank ℝ E))
    (m : ℕ) : ∃ w : H (3 + m) (Neck.δ_nonneg δ h0 hmono m), H.val w = H.val (z.1.1 (N.i0, l)) := by
  obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hz m
  refine ⟨y.1.1 (N.i0, l), ?_⟩
  have e : z.1 = (blocks A δ h0 hmono).toBase m y.1 := by
    rw [← hy]
    exact N.secScN_coe_toBase hsm G δ h0 hmono hA hδ hδ0 hG m y
  rw [e, val_blocks_toBase]

variable (hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0)

include hχ in
/-- **At a smooth point `ζ` of `H^{3,δ₀}_c`, `DÑ(ζ) = D(M_c ·) + K_Z`**, with the coefficients of a
smooth section `ζ̃` equal to `ζ` near the support of `χ`. -/
theorem ncDer_exists_coef {z : SE 0} (hz : z ∈ (SE).smooth) :
    ∃ (Zt : Section E twoSpheres) (hZt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ Zt), ∀ h : SE 0,
      (fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG 0) z h).1 =
        linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0
            (ncFrMulL A δ h0 hmono (N.ncDerC_core hZt hχ).1 0 h.1) +
          ncFrZerB A δ h0 hmono (N.ncDerZ_core hZt hχ).1 h.1 := by
  obtain ⟨ζ, Zt, hζc, hζr, hZt, hloc⟩ := N.ncDer_smooth_on_core z.2
    (fun l m => N.ncDer_smooth_blocks hsm G δ h0 hmono hA hδ hδ0 hG hz l m)
  refine ⟨Zt, hZt, fun h => ?_⟩
  rw [N.ncDer_fderiv_nSn_val hsm G δ h0 hmono hA hδ hδ0 hG]
  exact ncDer_fderiv_NL hsm G δ h0 hmono hA hδ hZt hχ
    (isContSection_of_const (fun _ => rfl) hζc) hζr hloc h.2

end Smooth

/-! ## 3. Proposition 4.23 (1) -/

section Prop423

variable (hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0)

/-- The operator family of `GWMemoir.NcNodeFrFred` built from a smooth section `ζ̃`. -/
abbrev ncDerFam {Zt : Section E twoSpheres} (hZt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ Zt) (a : ℂ) :
    ScOperator SE SF :=
  ncFrFam N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG (N.ncDerC_core hZt hχ) (N.ncDerC'_core hZt hχ)
    (N.ncDerC_inv Zt) (N.ncDerC_inv' Zt) (N.ncDerZ_core hZt hχ) (N.ncDerZ_anti hZt) a

lemma ncDer_incl_snd (x : (linFamDom SE) 1) : ((linFamDom SE).incl 0 x).2 = (SE).incl 0 x.2 :=
  rfl

lemma ncDer_smooth_snd {x : (linFamDom SE) 1} (hs : x ∈ (linFamDom SE).smoothLvl 1) :
    (SE).incl 0 x.2 ∈ (SE).smooth := by
  rw [ScBanach.prod_smoothLvl] at hs
  exact hs.2

include hχ in
/-- **The linearization at a smooth point, on the section directions**: `Df̃(a, ζ)(0, h)` is
`ncFrFam a h` for the coefficients of `ζ`. -/
theorem ncDer_derivOpAt_snd {x : (linFamDom SE) 1} (hx : x ∈ (linFamDom SE).lvlSet UU 1)
    (hs : x ∈ (linFamDom SE).smoothLvl 1) :
    ∃ (Zt : Section E twoSpheres) (hZt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ Zt), ∀ h : SE 0,
      derivOpAt (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG) hx hs 0 ((0 : ℂ), h) =
        N.ncDerFam hsm G δ h0 hmono hA hδ hδ0 hG hχ hZt x.1 0 h := by
  obtain ⟨Zt, hZt, hD⟩ := N.ncDer_exists_coef hsm G δ h0 hmono hA hδ hδ0 hG hχ
    (N.ncDer_smooth_snd hsm G δ h0 hmono hA hδ hδ0 hG hs)
  refine ⟨Zt, hZt, fun h => ?_⟩
  have hg : levelDeriv (scDeriv UU (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG)) 0 x
      ((0 : ℂ), h) = glueFam N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1 0 h :=
    levelDeriv_linFam_snd (isScSmooth_fGlue_std N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG) hx h
  rw [derivOpAt_zero, ← levelDeriv_zero (scDeriv UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG)) x,
    N.levelDeriv_fN hsm G δ h0 hmono hA hδ hδ0 hG hx, hg]
  apply Subtype.ext
  rw [ncFrFam_zero_val]
  change (glueFam N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1 0 h).1 +
    (fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG 0) ((linFamDom SE).incl 0 x).2 h).1 = _
  rw [ncDer_incl_snd, hD]
  rfl

include hχ in
/-- **Bullet (1) of Proposition 4.23 for `f̃`**: at every smooth point of `U` the linearization
is sc-Fredholm, of index `dim E + 2`. -/
theorem memoir_proposition_4_23_1_ncNode {x : (linFamDom SE) 1}
    (hx : x ∈ (linFamDom SE).lvlSet UU 1) (hs : x ∈ (linFamDom SE).smoothLvl 1) :
    IsScFredholm (derivOpAt (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG) hx hs) ∧
      scIndex (derivOpAt (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG) hx hs) =
        Module.finrank ℝ E + 2 := by
  obtain ⟨Zt, hZt, hD⟩ := N.ncDer_derivOpAt_snd hsm G δ h0 hmono hA hδ hδ0 hG hχ hx hs
  obtain ⟨hF, hI⟩ := ncFrFam_isScFredholm N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
    (N.ncDerC_core hZt hχ) (N.ncDerC'_core hZt hχ) (N.ncDerC_inv Zt) (N.ncDerC_inv' Zt)
    (N.ncDerZ_core hZt hχ) (N.ncDerZ_anti hZt) x.1
  obtain ⟨h1, h2⟩ := ncDer_isScFredholm_of_snd _ _ hF hD
  exact ⟨h1, by rw [h2, hI]⟩

end Prop423

end NcNodeData

end GWMemoir

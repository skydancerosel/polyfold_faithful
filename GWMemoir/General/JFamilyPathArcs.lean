import GWMemoir.General.JFamilyArcs
import GWMemoir.General.JFamilyEvaluation
import GWMemoir.General.JFamilyGluingType
import GWMemoir.General.JFamilyOrientationMorphisms
import Polyfold.Chapter15.CubeSectionsThrough

/-!
# The arc of Cauchy–Riemann sections of a path of almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorem 1.12 and the paragraph after Remark 1.13.

Let `J_t`, `t ∈ [0, 1]`, be a path of almost complex structures compatible with `ω`, constant near its ends, and let `(B_i)` be a
covering by good uniformizing families for the path.  The Cauchy–Riemann sections for the `J_t`, read in the bundle for `J₀`,
form an arc of sc-Fredholm sections with compact solution set.  With an orientation of this arc which agrees near the ends with the
complex orientations, it is an arc of Cauchy–Riemann sections from `J₀` to `J₁`.

## Main definitions and results

* `ModelChange`: a strong bundle equivalence from the model for `J₀` to the model for `J₁` over the identity of the families, which
  carries `s(1, ·)` to the Cauchy–Riemann section for `J₁`;
* `startOrientation`, `endOrientation`: the complex orientations of `s(0, ·)` and `s(1, ·)`; `crHomotopy`: the arc `s(t, ·)`;
* **`crSectionArc`**: the arc of Cauchy–Riemann sections from `J₀` to `J₁`, for an oriented arc between these two orientations;
* `ModelOrientation.exists_arc_of_lines`, **`exists_crSectionArc_of_lines`**: the orientation from complex structures along the lines
  `t ↦ (t, x)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

universe u

/-! ## 1. The orientation along lines -/

section Lines

open Polyfold.UnitCube Polyfold.SEP Polyfold.MPolyfold

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {cc : StrongPolyfoldBundle p}
  {S : StrongPolyfoldBundleStructure p} {hS : ⟦S⟧ = cc} {s₀ s₁ : FredholmSection cc}

set_option maxHeartbeats 1600000 in -- the bundle over the cylinder is unfolded
/-- **An arc of sections is oriented if the given orientations of its ends are complex along lines** (Definition 12.5.4). -/
theorem ModelOrientation.exists_arc_of_lines {O₀ : ModelOrientation S hS s₀} {O₁ : ModelOrientation S hS s₁}
    (hbump : cc.polyfold.AdmitsBumpFunctions) (hbd : cc.polyfold.boundary = ∅) (t₀ : S.A.B.IsScFredholmSectionTame O₀.F)
    (t₁ : S.A.B.IsScFredholmSectionTame O₁.F) (H : SectionHomotopy O₀.hF.1.1.1 O₁.hF.1.1.1) {R : Set S.A.Obj} (hR : IsOpen R)
    (hRd : Dense R) (hline : ∀ x ∈ R, x ∈ S.A.X.PObj.smoothSet →
      ∃ φ : S.A.Mor, S.A.X.tgt φ = x ∧ HasComplexLine S.A.B H.F O₀.hF.2 O₁.hF.2 O₀.o O₁.o (S.A.X.src φ)) :
    Nonempty (ModelOrientation.Arc O₀ O₁) := by
  obtain ⟨hX, hb, -⟩ := O₀.toRep.tame_bump_of_boundary_eq_empty_all hbump hbd
  have hsec' := hasScPlusSectionsThrough_cubeSEP O₀.hsec
  obtain ⟨o, h1, h2, h3, h4⟩ := exists_orientation_of_lines_mor (degIndex_eq_zero_of_boundary_eq_empty hbd hS) hb O₀.hsec hsec'
    O₀.hF t₀ O₁.hF t₁ H.isFredholm H.isTame (fun z hz => (H.eq_zero z hz).symm)
    (fun z hz => (H.eq_one z hz).symm) (O₀.toRep.isSectionOrientation hX hb t₀)
    (O₁.toRep.isSectionOrientation hX hb t₁) O₀.isOrientation.2 O₁.isOrientation.2 hR hRd hline
  exact ⟨⟨t₀, t₁, H, hsec', o, h2, h1, h3, h4⟩⟩

end Lines

/-! ## 2. The arc for a path -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {P : CayleyPath om}
  (hJ₀ : IsCompatible om (P.J 0)) (hJ₁ : IsCompatible om (P.J 1))
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))
  {κ : Type} (B : κ → PathChart m δ P)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))
  (hest₀ : ∀ i, ((B i).at 0).V.CRSectionEstimates ((B i).at 0).short)
  (hest₁ : ∀ i, ((B i).at 1).V.CRSectionEstimates ((B i).at 1).short)
  (hB₀ : CoversSmoothPart hJ₀.isTame (pathCharts B 0)) (hB₁ : CoversSmoothPart hJ₁.isTame (pathCharts B 1))

/-- The transitions between the lifted families for `J_t` are sc-smooth. -/
abbrev pathSmooth (t : ℝ) : LiftedTransitionsSmooth D.T (pathCharts B t) := D.liftedTransitionsSmooth (pathCharts B t)

set_option maxHeartbeats 3200000 in -- the models are unfolded
/-- **The change from the bundle for `J₀` to the bundle for `J₁`**: a strong bundle equivalence of the models over the identity of the
families, which carries `s(1, ·)` to the Cauchy–Riemann section for `J₁`. -/
structure ModelChange where
  Ψ : pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0 ⟶ pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 1
  isEquivalence : SEP.equivalences Ψ
  base : ∀ x, (SEP.Hom.ϕ Ψ).obj x = x
  comm : ∀ x, (SEP.Hom.Φ Ψ).obj (pathSection h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 1 x) =
    typeDbar h0 h1 g c D.metrizable_natTop (pathCharts B 1) hcov (pathSmooth D B 1) ((SEP.Hom.ϕ Ψ).obj x)

/-- The complex orientation of the Cauchy–Riemann section for `J₀`. -/
abbrev startOrientation := ModelOrientation.ofRep (gwOrientation hJ₀ h0 h1 g c D (pathCharts B 0) hcov hest₀ hB₀)

variable {h0 h1 g c D B hcov} in
set_option maxHeartbeats 3200000 in -- the models are unfolded
/-- The orientation of `s(1, ·)` which corresponds to the complex orientation of the Cauchy–Riemann section for `J₁`. -/
abbrev endOrientation (Θ : ModelChange h0 h1 g c D B hcov) :=
  pullbackOrientation _ (gwOrientation hJ₀ h0 h1 g c D (pathCharts B 0) hcov hest₀ hB₀).a.hS
    (gwOrientation hJ₁ h0 h1 g c D (pathCharts B 1) hcov hest₁ hB₁) Θ.Ψ Θ.isEquivalence
    (pathSection h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 1)
    (isScFredholmSectionFunctor_pathSection_one h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) hest₁) Θ.comm
    (tame_pathSection_one h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) hest₁)
    (isTame_gwOrientation h0 h1 g c D hJ₁ (pathCharts B 1) hcov hest₁ hB₁) (gw_bump h0 h1 g c D (pathCharts B 0) hcov)
    (gw_boundary h0 h1 g c D (pathCharts B 0) hcov) (gw_bump h0 h1 g c D (pathCharts B 1) hcov)
    (gw_boundary h0 h1 g c D (pathCharts B 1) hcov)

variable (hloc : PathSectionsFredholm B)

/-- The arc `s(t, ·)`, `t ∈ [0, 1]`, with its compact solution set. -/
abbrev crHomotopy := pathHomotopy h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) hest₀ hest₁ hloc
  (compact_pathArc (theorem_2_13 (L := Unit)) h0 h1 hmono hlt g c D B hcov)

variable {h0 h1 g c D B hcov hest₀ hest₁ hJ₀ hJ₁ hB₀ hB₁}

set_option maxHeartbeats 3200000 in -- the models are unfolded
/-- The objects of the models belong to the same stable maps, hence the evaluation maps correspond. -/
theorem ModelChange.isMapOver (Θ : ModelChange h0 h1 g c D B hcov) :
    BundleHomeo.IsMapOver (bundleMap_equivalenceHomeo _ _ Θ.Ψ Θ.isEquivalence
      (gwOrientation hJ₀ h0 h1 g c D (pathCharts B 0) hcov hest₀ hB₀).a.hS
      (gwOrientation hJ₁ h0 h1 g c D (pathCharts B 1) hcov hest₁ hB₁).a.hS)
      (typeEv h0 h1 g c D.metrizable_natTop (pathCharts B 0) hcov (pathSmooth D B 0))
      (typeEv h0 h1 g c D.metrizable_natTop (pathCharts B 1) hcov (pathSmooth D B 1)) :=
  isMapOver_typeEv_of_evObj h0 h1 g c D.metrizable_natTop (pathCharts B 0) (pathCharts B 1) hcov hcov (pathSmooth D B 0)
    (pathSmooth D B 1) Θ.Ψ Θ.isEquivalence fun x =>
      congrArg (typeModelEv h0 h1 g c D.metrizable_natTop (pathCharts B 1) hcov (pathSmooth D B 1)) (Θ.base x)

set_option maxHeartbeats 3200000 in -- the models are unfolded
/-- The change of the bundle lies over the identity of `Z_{g,m,A}`. -/
theorem ModelChange.base_eq (Θ : ModelChange h0 h1 g c D B hcov) (z) :
    (equivalenceHomeo (gwOrientation hJ₀ h0 h1 g c D (pathCharts B 0) hcov hest₀ hB₀).a.S
      (gwOrientation hJ₁ h0 h1 g c D (pathCharts B 1) hcov hest₁ hB₁).a.S Θ.Ψ Θ.isEquivalence).base z = z := by
  obtain ⟨q, rfl⟩ := (gwOrientation hJ₀ h0 h1 g c D (pathCharts B 0) hcov hest₀ hB₀).a.S.γ.surjective z
  obtain ⟨x, rfl⟩ := (pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0).X.surjective_π q
  refine (equivalenceHomeo_base (gwOrientation hJ₀ h0 h1 g c D (pathCharts B 0) hcov hest₀ hB₀).a.S
    (gwOrientation hJ₁ h0 h1 g c D (pathCharts B 1) hcov hest₁ hB₁).a.S Θ.Ψ Θ.isEquivalence _).trans ?_
  exact congrArg (fun y => (gwOrientation hJ₁ h0 h1 g c D (pathCharts B 1) hcov hest₁ hB₁).a.S.γ
    ((pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 1).X.π y)) (Θ.base x)

set_option maxHeartbeats 3200000 in -- the models are unfolded
/-- **The arc of Cauchy–Riemann sections from `J₀` to `J₁`** (Theorem 1.12, the paragraph after Remark 1.13). -/
def crSectionArc (Θ : ModelChange h0 h1 g c D B hcov)
    (𝒜 : ModelOrientation.Arc (startOrientation hJ₀ h0 h1 g c D B hcov hest₀ hB₀)
      (endOrientation hJ₀ hJ₁ hest₀ hest₁ hB₀ hB₁ Θ)) :
    CRSectionArc hJ₀ hJ₁ h0 h1 g c D (pathCharts B 0) (pathCharts B 1) hcov hcov hest₀ hest₁ hB₀ hB₁ where
  Ψ := Θ.Ψ
  isEquivalence := Θ.isEquivalence
  F := pathSection h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 1
  isFredholm := isScFredholmSectionFunctor_pathSection_one h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) hest₁
  isTame := tame_pathSection_one h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) hest₁
  comm := Θ.comm
  isMapOver := Θ.isMapOver
  base_eq := Θ.base_eq
  arc := 𝒜

variable (h0 h1 g c D B hcov hest₀ hest₁ hJ₀ hJ₁ hB₀ hB₁)

set_option maxHeartbeats 3200000 in -- the models are unfolded
include hmono hlt in
/-- **The arc of Cauchy–Riemann sections from `J₀` to `J₁`, oriented along lines**: every smooth point of a dense open set
is isomorphic to a point `x` at which the complex orientations for `J₀` and for `J₁` are the ends of a continuous family of complex structures along `t ↦ (t, x)`. -/
theorem exists_crSectionArc_of_lines (hloc : PathSectionsFredholm B) (Θ : ModelChange h0 h1 g c D B hcov)
    {R : Set (pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0).Obj} (hR : IsOpen R) (hRd : Dense R)
    (hline : ∀ x ∈ R, x ∈ (pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0).X.PObj.smoothSet →
      ∃ φ : (pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0).Mor,
        (pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0).X.tgt φ = x ∧
        HasComplexLine (pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0).B
          (pathArc h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B))
          (startOrientation hJ₀ h0 h1 g c D B hcov hest₀ hB₀).hF.2 (endOrientation hJ₀ hJ₁ hest₀ hest₁ hB₀ hB₁ Θ).hF.2
          (startOrientation hJ₀ h0 h1 g c D B hcov hest₀ hB₀).o (endOrientation hJ₀ hJ₁ hest₀ hest₁ hB₀ hB₁ Θ).o
          ((pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0).X.src φ)) :
    Nonempty (CRSectionArc hJ₀ hJ₁ h0 h1 g c D (pathCharts B 0) (pathCharts B 1) hcov hcov hest₀ hest₁ hB₀ hB₁) := by
  obtain ⟨𝒜⟩ := ModelOrientation.exists_arc_of_lines (O₀ := startOrientation hJ₀ h0 h1 g c D B hcov hest₀ hB₀)
    (O₁ := endOrientation hJ₀ hJ₁ hest₀ hest₁ hB₀ hB₁ Θ) (gw_bump h0 h1 g c D (pathCharts B 0) hcov)
    (gw_boundary h0 h1 g c D (pathCharts B 0) hcov)
    (tame_typeDbar h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) hest₀)
    (tame_pathSection_one h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) hest₁)
    (crHomotopy h0 h1 hmono hlt g c D B hcov hest₀ hest₁ hloc) hR hRd hline
  exact ⟨crSectionArc Θ 𝒜⟩

end GWMemoir.General

import GWMemoir.General.JFamilyComplexEnds
import GWMemoir.General.JFamilyInvariants
import GWMemoir.General.JFamilyPathArcs
import GWMemoir.General.JFamilyPathCovers
import GWMemoir.General.JFamilyProductFredholm
import GWMemoir.General.Theorem112AllPerturbations

/-!
# Theorem 1.12: the invariant does not depend on the almost complex structure

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12 and the paragraph after Remark 1.13: a deformation of `J` gives an arc of Cauchy–Riemann sections, which are
component-proper since the almost complex structures are tamed.

Let `J₀`, `J₁` be compatible with `ω`, joined by a path `J_t` of compatible structures which is constant near its ends.  There are
countable coverings of the space of stable maps by good uniformizing families for the whole path.  The Cauchy–Riemann sections for the
`J_t` form an arc of sc-Fredholm sections with compact solution set, and the complex orientations for `J₀` and `J₁` extend to an
orientation of the arc.  Hence one multilinear form on `H^*(Q; ℝ)` serves all compatible `J` and all choices.

## Main results

* `pathModelChange`: the change of the bundle for `J₀` to the bundle for `J₁`;
* `exists_crSectionArc_of_path`: the arc of Cauchy–Riemann sections for a path `J_t`;
* **`joinedByArcs`**: any two compatible almost complex structures are joined by an arc of Cauchy–Riemann sections;
* **`theorem_1_12_unique`**, **`theorem_1_12_unique_zero`**: Theorem 1.12 for the indices `k + 1` and `0`: there is exactly one
  multilinear form for all compatible `J`, all coverings, all pairs controlling compactness and all perturbations in general position.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

/-! ## 1. The arc for a path -/

section Path

variable {P : CayleyPath om} (hJ₀ : IsCompatible om (P.J 0)) (hJ₁ : IsCompatible om (P.J 1))
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))
  {κ : Type} (B : κ → PathChart m δ P)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))

/-- **The change of the bundle for `J₀` to the bundle for `J₁`.** -/
def pathModelChange : ModelChange h0 h1 g c D B hcov where
  Ψ := pathEquivalenceInv h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B)
  isEquivalence := equivalences_pathEquivalenceInv h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B)
  base _ := rfl
  comm := pathEquivalenceInv_pathSection h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B)

set_option maxHeartbeats 3200000 in -- the models are unfolded
include hmono hlt in
/-- **The arc of Cauchy–Riemann sections for a path `J_t`** and a covering by families for the path. -/
theorem exists_crSectionArc_of_path (hest : ∀ i, (B i).HasPathEstimates) (hB : CoversOrientedPart hJ₀.isTame hJ₁.isTame B) :
    Nonempty (CRSectionArc hJ₀ hJ₁ h0 h1 g c D (pathCharts B 0) (pathCharts B 1) hcov hcov (fun i => (hest i).estimates 0)
      (fun i => (hest i).estimates 1) hB.zero hB.one) := by
  refine exists_crSectionArc_of_lines hJ₀ hJ₁ h0 h1 hmono hlt g c D B hcov (fun i => (hest i).estimates 0)
    (fun i => (hest i).estimates 1) hB.zero hB.one
    (pathSectionsFredholm_of_familyEstimates B fun i => (hest i).family) (pathModelChange h0 h1 g c D B hcov)
    (R := typeSmoothPart h0 h1 g c D.metrizable_natTop (pathCharts B 0) hcov (pathSmooth D B 0))
    (isThin_typeSmoothPart h0 h1 g c D.metrizable_natTop (pathCharts B 0) hcov (pathSmooth D B 0)).isOpen
    (isThin_typeSmoothPart h0 h1 g c D.metrizable_natTop (pathCharts B 0) hcov (pathSmooth D B 0)).dense fun x hx hxs => ?_
  obtain ⟨i, hi, hi', z, σ, rfl, h3, h4, h5, h6⟩ :=
    exists_mor_of_coversOrientedPart h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) hB hx hxs
  refine ⟨σ, h3, ?_⟩
  have hzs : (pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0).X.src σ ∈
      (pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0).X.PObj.smoothSet :=
    ((pathModel h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) 0).X.src_mem_smoothSet_iff σ).2 (h3 ▸ hxs)
  exact hasComplexLine_pathArc h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) hJ₀.isTame hJ₁.isTame
    (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hB.zero hB.one (fun i => (hest i).estimates 0)
    (fun i => (hest i).estimates 1)
    (isScFredholmSectionFunctor_pathSection_one h0 h1 g c D.metrizable_natTop B hcov (pathSmooth D B) fun i => (hest i).estimates 1)
    ⟨⟨i, hi, hi'⟩, h4, h5, h6⟩ hzs

end Path

/-! ## 2. Any two compatible structures -/

/-- **Any two compatible almost complex structures are joined by an arc of Cauchy–Riemann sections.** -/
theorem joinedByArcs (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) : JoinedByArcs om m δ := by
  intro J₀ J₁ hJ₀ hJ₁ h0 h1 g c D
  obtain ⟨P, rfl, rfl⟩ := exists_cayleyPath hJ₀ hJ₁
  obtain ⟨κ, -, B, hest, hcov, hB⟩ :=
    exists_countable_pathCharts_coversOrientedPart D (theorem_2_13 (L := Unit)) h0 hmono hlt P hJ₀.isTame hJ₁.isTame
  exact ⟨κ, κ, pathCharts B 0, pathCharts B 1, hcov, hcov, _, _, _, _,
    exists_crSectionArc_of_path hJ₀ hJ₁ h0 h1 hmono hlt g c D B hcov hest hB⟩

/-! ## 3. Theorem 1.12 -/

variable {J₀ : AlmostComplexStructure E Q} (hJ₀ : IsCompatible om J₀)
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))

set_option maxHeartbeats 1600000 in -- the orientations are unfolded
include hmono hlt hJ₀ in
/-- **Memoir Theorem 1.12, positive index: one form for all choices.**  Let `k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` for one, hence
for every, compatible `J`.  There is exactly one multilinear form `Φ` on `H^*(Q; ℝ)` such that for every compatible `J`, every covering by
lifted families adapted to the maps on surfaces without nodes, every pair `(n, U)` which controls compactness and every perturbation `λ`
in general position controlled by it, `Φ([α₁], …, [α_m]) = ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem theorem_1_12_unique {k : ℕ} (hd : IsExpectedIndex m J₀ g c (k + 1 : ℕ)) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
      ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
        (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
        IsTypeInvariantAll (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  obtain ⟨Φ, h, hu⟩ := existsUnique_invariant_of_arcs hJ₀ h0 h1 hmono hlt g c D (joinedByArcs hmono hlt) hd
  refine ⟨Φ, fun J hJ κ A hcov hest hA => ?_, fun Φ' h' => hu Φ' fun J hJ κ A hcov hest hA => (h' J hJ κ A hcov hest hA).1⟩
  exact (h J hJ κ A hcov hest hA).all rfl
    (gwSection_isIndexAt h0 h1 hmono hlt g c D A hcov hest ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).2 hd) rfl)
    (gwSection_hasCompactSolutionSet hJ h0 h1 hmono hlt g c D A hcov hest)

set_option maxHeartbeats 1600000 in -- the orientations are unfolded
include hmono hlt hJ₀ in
/-- **Memoir Theorem 1.12, index `0`: one form for all choices**, with the weighted signed counts of `ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem theorem_1_12_unique_zero (hd : IsExpectedIndex m J₀ g c (0 : ℕ)) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
      ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
        (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
        IsTypeInvariantZeroAll (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  obtain ⟨Φ, h, hu⟩ := existsUnique_invariant_zero_of_arcs hJ₀ h0 h1 hmono hlt g c D (joinedByArcs hmono hlt) hd
  refine ⟨Φ, fun J hJ κ A hcov hest hA => ?_, fun Φ' h' => hu Φ' fun J hJ κ A hcov hest hA => (h' J hJ κ A hcov hest hA).1⟩
  exact (h J hJ κ A hcov hest hA).all rfl
    (gwSection_isIndexAt h0 h1 hmono hlt g c D A hcov hest ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).2 hd) rfl)
    (gwSection_hasCompactSolutionSet hJ h0 h1 hmono hlt g c D A hcov hest)

end GWMemoir.General

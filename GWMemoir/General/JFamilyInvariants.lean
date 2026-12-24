import GWMemoir.General.JFamilyArcs
import GWMemoir.General.IndependenceInvariants

/-!
# One invariant for all compatible almost complex structures

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12 and the paragraph after Remark 1.13.

A deformation of `J` gives an arc of Cauchy–Riemann sections.  Let `J₀` and `J₁` be compatible with `ω`.  An arc of oriented
sc-Fredholm sections with compact solution set from `∂̄_{J₀}` to the section of `W_{J₀}` which corresponds to `∂̄_{J₁}` gives the
equality of the integrals over the solution sets of the admissible perturbations.  Together with the independence of the covering
family, of the control pairs and of the perturbations there is then one multilinear form for all choices.

## Main definitions and results

* `JoinedByArcs om m δ`: any two compatible `J₀`, `J₁` have coverings which are joined by an arc;
* **`existsUnique_invariant_of_arcs`**, **`existsUnique_invariant_zero_of_arcs`**: Theorem 1.12 with one multilinear form for all
  compatible `J`, all coverings, all control pairs and all admissible perturbations, if `JoinedByArcs` holds.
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

variable {J₀ : AlmostComplexStructure E Q} (hJ₀ : IsCompatible om J₀)
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))

variable (om m δ) in
/-- **Any two compatible almost complex structures are joined by an arc of Cauchy–Riemann sections**, for suitable coverings. -/
def JoinedByArcs : Prop :=
  ∀ (J₀ J₁ : AlmostComplexStructure E Q) (hJ₀ : IsCompatible om J₀) (hJ₁ : IsCompatible om J₁) (h0 : 0 < δ 0)
    (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
    (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)),
    ∃ (κ₀ κ₁ : Type) (A₀ : κ₀ → LiftedChart om m δ J₀) (A₁ : κ₁ → LiftedChart om m δ J₁) (hcov₀ : CoversStableMaps A₀)
      (hcov₁ : CoversStableMaps A₁) (hest₀ : ∀ i, (A₀ i).V.CRSectionEstimates (A₀ i).short)
      (hest₁ : ∀ i, (A₁ i).V.CRSectionEstimates (A₁ i).short) (hA₀ : CoversSmoothPart hJ₀.isTame A₀)
      (hA₁ : CoversSmoothPart hJ₁.isTame A₁),
      Nonempty (CRSectionArc hJ₀ hJ₁ h0 h1 g c D A₀ A₁ hcov₀ hcov₁ hest₀ hest₁ hA₀ hA₁)

include hmono hlt hJ₀ in
set_option maxHeartbeats 1600000 in
/-- **Memoir Theorem 1.12, positive index, one form for all choices.**  Let `k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` for one, hence
for every, compatible `J`.  If the Cauchy–Riemann sections are joined by arcs, there is exactly one multilinear form `Φ` on
`H^*(Q; ℝ)` such that for every compatible `J`, every covering by lifted families adapted to the maps on surfaces without nodes, and
every admissible perturbation, for any control pair, `Φ([α₁], …, [α_m]) = ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem existsUnique_invariant_of_arcs (harc : JoinedByArcs om m δ) {k : ℕ} (hd : IsExpectedIndex m J₀ g c (k + 1 : ℕ)) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
      ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
        (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
        IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  obtain ⟨κ₀, -, A₀, hest₀, hcov₀, hA₀⟩ := exists_gwCovering hJ₀ h0 hmono hlt
  obtain ⟨Φ, hΦ⟩ := theorem_1_12_multilinear hJ₀ h0 h1 hmono hlt g c D A₀ hcov₀ hest₀ hA₀ hd
  have key : ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
      (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
    intro J hJ κ A hcov hest hA
    have hd' := (isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).2 hd
    obtain ⟨Φ', hΦ'⟩ := theorem_1_12_multilinear hJ h0 h1 hmono hlt g c D A hcov hest hA hd'
    obtain ⟨_, _, B₀, B₁, k₀, k₁, e₀, e₁, b₀, b₁, ⟨𝒜⟩⟩ := harc J₀ J hJ₀ hJ h0 h1 g c D
    obtain ⟨Φ₀, hΦ₀⟩ := theorem_1_12_multilinear hJ₀ h0 h1 hmono hlt g c D B₀ k₀ e₀ b₀ hd
    obtain ⟨Φ₁, hΦ₁⟩ := theorem_1_12_multilinear hJ h0 h1 hmono hlt g c D B₁ k₁ e₁ b₁ hd'
    have a1 := isTypeInvariant_unique_of_covers (theorem_2_13 (L := Unit)) hJ₀ h0 h1 hmono hlt g c D A₀ B₀ hcov₀ k₀ hest₀ e₀
      hA₀ b₀ hd hΦ hΦ₀
    have a2 := 𝒜.isTypeInvariant_unique hmono hlt hd hΦ₀ hΦ₁
    have a3 := isTypeInvariant_unique_of_covers (theorem_2_13 (L := Unit)) hJ h0 h1 hmono hlt g c D B₁ A k₁ hcov e₁ hest
      b₁ hA hd' hΦ₁ hΦ'
    rw [a1.trans (a2.trans a3)]
    exact hΦ'
  exact ⟨Φ, key, fun Φ' h => isTypeInvariant_unique_of_covers (theorem_2_13 (L := Unit)) hJ₀ h0 h1 hmono hlt g c D A₀ A₀
    hcov₀ hcov₀ hest₀ hest₀ hA₀ hA₀ hd (h J₀ hJ₀ κ₀ A₀ hcov₀ hest₀ hA₀) hΦ⟩

include hmono hlt hJ₀ in
set_option maxHeartbeats 1600000 in
/-- **Memoir Theorem 1.12, index `0`, one form for all choices**, with the weighted signed counts of `ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem existsUnique_invariant_zero_of_arcs (harc : JoinedByArcs om m δ) (hd : IsExpectedIndex m J₀ g c (0 : ℕ)) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
      ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
        (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
        IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  obtain ⟨κ₀, -, A₀, hest₀, hcov₀, hA₀⟩ := exists_gwCovering hJ₀ h0 hmono hlt
  obtain ⟨Φ, hΦ⟩ := theorem_1_12_multilinear_index_zero hJ₀ h0 h1 hmono hlt g c D A₀ hcov₀ hest₀ hA₀ hd
  have key : ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
      (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
    intro J hJ κ A hcov hest hA
    have hd' := (isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).2 hd
    obtain ⟨Φ', hΦ'⟩ := theorem_1_12_multilinear_index_zero hJ h0 h1 hmono hlt g c D A hcov hest hA hd'
    obtain ⟨_, _, B₀, B₁, k₀, k₁, e₀, e₁, b₀, b₁, ⟨𝒜⟩⟩ := harc J₀ J hJ₀ hJ h0 h1 g c D
    obtain ⟨Φ₀, hΦ₀⟩ := theorem_1_12_multilinear_index_zero hJ₀ h0 h1 hmono hlt g c D B₀ k₀ e₀ b₀ hd
    obtain ⟨Φ₁, hΦ₁⟩ := theorem_1_12_multilinear_index_zero hJ h0 h1 hmono hlt g c D B₁ k₁ e₁ b₁ hd'
    have a1 := isTypeInvariantZero_unique_of_covers (theorem_2_13 (L := Unit)) hJ₀ h0 h1 hmono hlt g c D A₀ B₀ hcov₀ k₀ hest₀
      e₀ hA₀ b₀ hd hΦ hΦ₀
    have a2 := 𝒜.isTypeInvariantZero_unique hmono hlt hd hΦ₀ hΦ₁
    have a3 := isTypeInvariantZero_unique_of_covers (theorem_2_13 (L := Unit)) hJ h0 h1 hmono hlt g c D B₁ A k₁ hcov e₁ hest
      b₁ hA hd' hΦ₁ hΦ'
    rw [a1.trans (a2.trans a3)]
    exact hΦ'
  exact ⟨Φ, key, fun Φ' h => isTypeInvariantZero_unique_of_covers (theorem_2_13 (L := Unit)) hJ₀ h0 h1 hmono hlt g c D A₀ A₀
    hcov₀ hcov₀ hest₀ hest₀ hA₀ hA₀ hd (h J₀ hJ₀ κ₀ A₀ hcov₀ hest₀ hA₀) hΦ⟩

end GWMemoir.General

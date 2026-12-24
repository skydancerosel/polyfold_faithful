import GWMemoir.General.RenumberingEvaluation
import GWMemoir.General.ModuliRenumbering
import GWMemoir.General.JFamilyArcs

/-!
# Super-symmetry of the Gromov–Witten invariants

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12.

Let `σ` be the exchange of `i` and `i + 1`, and `Φ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` the multilinear map of Theorem 1.12 for a covering `A`.
The covering `A^σ`, in which the marked points `z_i`, `z_{i+1}` are exchanged, has the same map `Φ`, because `Φ` does not depend on the
covering.  An equivalence between the models for `A` and `A^σ` carries the orientations into each other, the evaluation maps `ev_{σ(j)}` to
`ev_j`, and `R_σ ∘ γ` to `γ`.  Comparing the integrals gives

`Φ([α₁], …, [α_m])([β]) = (-1)^{deg α_i deg α_{i+1}} Φ([α_{σ(1)}], …, [α_{σ(m)}])(σ^*[β])`.

## Main definitions and results

* `RenumberingFunctor.GammaCorresponds`: the maps `γ` for `A` and `A^σ` correspond up to the renumbering `R_σ` of `M̄_{g,m}`;
* `isFormMap_gwGammaProduct_swap`: the forms `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for `A` and `A^σ`;
* **`isGWPairing_swap_of_renumbering`**, **`isGWPairingZero_swap_of_renumbering`**: the formula above, for an equivalence of the models.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (hJ : IsCompatible om J) {h0 : 0 < δ 0}
  {h1 : δ 0 < 2 * Real.pi} (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) {g : ℤ} (h3 : 3 ≤ 2 * g + m)
  {c : Module.Dual ℝ (DeRhamH2 E Q)} {D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)}
  {κ : Type} {A : κ → LiftedChart om m δ J}
  {hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))}
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
  (hA : CoversSmoothPart hJ.isTame A) {σ : Equiv.Perm (Fin m)}
  (R : RenumberingFunctor σ h0 h1 g c D.metrizable_natTop A hcov (covers_permutedChart σ hcov) (D.liftedTransitionsSmooth A)
    (D.liftedTransitionsSmooth fun j => permutedChart σ (A j)))

/-- **The maps `γ` for `A` and `A^σ` correspond up to the renumbering `R_σ` of `M̄_{g,m}`**: the closed forms `γ_A^*(R_σ^*β)` and
`γ_{A^σ}^*β` correspond. -/
def RenumberingFunctor.GammaCorresponds : Prop :=
  ∀ (l : ℕ) (β : closedScForms (moduliBarClass .logarithmic g m) l), BundleHomeo.IsFormMap
    (renumberingEquivalence R hJ.isTame (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hA (coversSmoothPart_permutedChart σ hA) hest
      fun i => estimates_permutedChart σ (hest i)).bundleMap _ (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.hS
    ((gwGamma h0 h1 hmono hlt g h3 c D A hcov).pullback l ((moduliRenumbering g σ).pullback l β.1))
    ((gwGamma h0 h1 hmono hlt g h3 c D (fun j => permutedChart σ (A j)) (covers_permutedChart σ hcov)).pullback l β.1)

set_option maxHeartbeats 1600000 in -- the two models are unfolded
/-- **The forms `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for `A^σ` correspond to those for `A`** with `α_i`, `α_{i+1}` exchanged, `R_σ^*β` in place
of `β`, and the sign. -/
theorem isFormMap_gwGammaProduct_swap (hγ : R.GammaCorresponds hJ hmono hlt h3 hest hA) (i : ℕ) (hi : i + 1 < m)
    (hσ : σ = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) (n : ℕ) {d : Fin m → ℕ}
    (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) {l : ℕ} (β : closedScForms (moduliBarClass .logarithmic g m) l) :
    BundleHomeo.IsFormMap
      (renumberingEquivalence R hJ.isTame (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hA (coversSmoothPart_permutedChart σ hA) hest
        fun i => estimates_permutedChart σ (hest i)).bundleMap _ (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.hS
      (((-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩)) • gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov n
        (pullbackClosed (moduliRenumbering g σ) l β) fun j => α (σ j))
      (gwGammaProduct h0 h1 hmono hlt g h3 c D (fun j => permutedChart σ (A j)) (covers_permutedChart σ hcov) n β α) :=
  isFormMap_evGammaProduct_swap _ (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.hS i hi hσ (R.isMapOver_ev hJ hest hA) (hγ l β) n α

set_option maxHeartbeats 3200000 in -- the two models are unfolded
/-- **The exchange of `α_i` and `α_{i+1}` and of the marked points `z_i`, `z_{i+1}` on `M̄_{g,m}`**, positive index, under a renumbering of the
models. -/
theorem isGWPairing_swap_of_renumbering (hγ : R.GammaCorresponds hJ hmono hlt h3 hest hA) {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ))
    {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}
    (hΦ : IsGWPairing hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ) (i : ℕ) (hi : i + 1 < m)
    (hσ : σ = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i))
    (x : TotalScCohomology (moduliBarClass .logarithmic g m)) :
    Φ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d j) (α j)) x = (-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) *
      Φ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (σ j)) (α (σ j))) (renumberClass g σ x) := by
  refine LinearMap.congr_fun (linearMap_ext_scClass (f' := ((-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩)) •
    (Φ fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (σ j)) (α (σ j))).comp (renumberClass g σ)) fun l β => ?_) x
  rw [LinearMap.smul_apply, LinearMap.comp_apply, renumberClass_totalScClass, smul_eq_mul]
  obtain ⟨Φ', hΦ'⟩ := theorem_1_12_pairing hJ h0 h1 hmono hlt g h3 c D _ (covers_permutedChart σ hcov) (fun j => estimates_permutedChart σ (hest j))
    (coversSmoothPart_permutedChart σ hA) hd
  obtain rfl := isGWPairing_unique_of_covers hJ h0 h1 hmono hlt g h3 c D A _ hcov _ hest _ hA _ hd hΦ hΦ'
  obtain ⟨P, hP⟩ := hΦ.nonempty
  obtain ⟨P', hP'⟩ := hΦ'.nonempty
  have e1 := hΦ'.integral_eq P' hP' d α l β
  have e2 := hΦ.integral_eq P hP _ (fun j => α (σ j)) l (pullbackClosed (moduliRenumbering g σ) l β)
  have e3 := (renumberingEquivalence R hJ.isTame (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hA (coversSmoothPart_permutedChart σ hA) hest
        fun i => estimates_permutedChart σ (hest i)).integral_eq
    (type_bump h0 h1 g c D.metrizable_natTop _ (covers_permutedChart σ hcov) (D.liftedTransitionsSmooth _))
    (type_boundary h0 h1 g c D.metrizable_natTop _ (covers_permutedChart σ hcov) (D.liftedTransitionsSmooth _))
    (compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D _ (covers_permutedChart σ hcov) _)
    (canonicalInput_gwOrientation h0 h1 g c D hJ _ (covers_permutedChart σ hcov) _ _ hmono hlt hd) hP hP'
    (isFormMap_gwGammaProduct_swap hJ hmono hlt h3 hest hA R hγ i hi hσ (k + 1) α β)
    (d_gwGammaProduct h0 h1 hmono hlt g h3 c D _ (covers_permutedChart σ hcov) (k + 1) β α)
  exact e1.symm.trans (e3.symm.trans ((integral_smul_form _ _ _).trans (congrArg _ e2)))

set_option maxHeartbeats 3200000 in -- the two models are unfolded
/-- **The exchange of `α_i` and `α_{i+1}` and of the marked points `z_i`, `z_{i+1}` on `M̄_{g,m}`**, index `0`, under a renumbering of the
models. -/
theorem isGWPairingZero_swap_of_renumbering (hγ : R.GammaCorresponds hJ hmono hlt h3 hest hA) (hd : IsExpectedIndex m J g c (0 : ℕ))
    {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}
    (hΦ : IsGWPairingZero hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ) (i : ℕ) (hi : i + 1 < m)
    (hσ : σ = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i))
    (x : TotalScCohomology (moduliBarClass .logarithmic g m)) :
    Φ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d j) (α j)) x = (-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) *
      Φ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (σ j)) (α (σ j))) (renumberClass g σ x) := by
  refine LinearMap.congr_fun (linearMap_ext_scClass (f' := ((-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩)) •
    (Φ fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (σ j)) (α (σ j))).comp (renumberClass g σ)) fun l β => ?_) x
  rw [LinearMap.smul_apply, LinearMap.comp_apply, renumberClass_totalScClass, smul_eq_mul]
  obtain ⟨Φ', hΦ'⟩ := theorem_1_12_pairing_zero hJ h0 h1 hmono hlt g h3 c D _ (covers_permutedChart σ hcov) (fun j => estimates_permutedChart σ (hest j))
    (coversSmoothPart_permutedChart σ hA) hd
  obtain rfl := isGWPairingZero_unique_of_covers hJ h0 h1 hmono hlt g h3 c D A _ hcov _ hest _ hA _ hd hΦ hΦ'
  obtain ⟨P, hP⟩ := hΦ.nonempty
  obtain ⟨P', hP'⟩ := hΦ'.nonempty
  have e1 := hΦ'.count_eq P' hP' d α l β
  have e2 := hΦ.count_eq P hP _ (fun j => α (σ j)) l (pullbackClosed (moduliRenumbering g σ) l β)
  have e3 := (renumberingEquivalence R hJ.isTame (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hA (coversSmoothPart_permutedChart σ hA) hest
        fun i => estimates_permutedChart σ (hest i)).count_eq
    (type_bump h0 h1 g c D.metrizable_natTop _ (covers_permutedChart σ hcov) (D.liftedTransitionsSmooth _))
    (type_boundary h0 h1 g c D.metrizable_natTop _ (covers_permutedChart σ hcov) (D.liftedTransitionsSmooth _))
    (compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D _ (covers_permutedChart σ hcov) _)
    (canonicalInput_gwOrientation h0 h1 g c D hJ _ (covers_permutedChart σ hcov) _ _ hmono hlt hd) hP hP'
    (isFormMap_gwGammaProduct_swap hJ hmono hlt h3 hest hA R hγ i hi hσ 0 α β)
    (d_gwGammaProduct h0 h1 hmono hlt g h3 c D _ (covers_permutedChart σ hcov) 0 β α)
  exact e1.symm.trans (e3.symm.trans ((count_smul_form _ _ _).trans (congrArg _ e2)))

end GWMemoir.General

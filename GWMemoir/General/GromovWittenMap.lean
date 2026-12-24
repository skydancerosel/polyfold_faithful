import GWMemoir.General.Theorem112NegativeIndex
import GWMemoir.General.Theorem112StabilizationUnique

/-!
# The Gromov–Witten map

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12, pp. 9–10.

Let `(Q, ω)` be a closed symplectic manifold, `A` a class of degree two, `g`, `m ≥ 0` with `2g + m ≥ 3`.  For a compatible almost
complex structure `J` and a small sc⁺-multisection `λ` in general position the memoir considers the integral of
`γ^*PD(τ) ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` over the solution set `S(∂̄_J, λ)`.  There is one multilinear map with these values, for all
`J` and all `λ`; it is `0` if the degree of the form is not the Fredholm index `d = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`.

## Main definitions and results

* **`IsGromovWittenMap`**: the multilinear map `Ψ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` has the values
  `Ψ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for all choices;
* **`existsUnique_isGromovWittenMap`**: there is exactly one such map, for every index `d ∈ ℤ`;
* `IsGromovWittenMap.eq_zero`: `Ψ([α₁], …, [α_m])([β]) = 0` if `deg β + ∑ deg α_i ≠ d`;
* `exists_gwChoices`: coverings as in the definition exist for every compatible `J`.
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

/-- **The Gromov–Witten map** `Ψ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` of the class `c`, for the weights `δ`.  A choice consists of an almost
complex structure `J` compatible with `ω` and of a covering `A` of the space of stable maps by lifted good uniformizing families, in which
the estimates of Chapter 4 hold and which is adapted to the maps on surfaces without nodes.  It gives the section
`gwSection = ∂̄_J` of the strong polyfold bundle `W → Z_{g,m,A}` and the orientation `gwOrientation` by complex structures.  For all choices
the integrals, for all perturbations in general position controlled by a pair `(n, U)` which controls compactness, are the values of `Ψ`. -/
structure IsGromovWittenMap (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q))
    (Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)) :
    Prop where
  /-- Index `k + 1`: the values of `Ψ` are the integrals over the oriented solution sets `S(∂̄_J, λ)`. -/
  integral : ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
    (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A) (k : ℕ),
    IsExpectedIndex m J g c (k + 1 : ℕ) →
      IsGWPairingAll hmono hlt h3 (gwOrientation hJ h0 h1 g c (gwPolyfoldData h0 hmono hlt) A hcov hest hA) k Ψ
  /-- Index `0`: the values of `Ψ` are the weighted signed counts over the finite sets `S(∂̄_J, λ)`. -/
  count : ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
    (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
    IsExpectedIndex m J g c (0 : ℕ) →
      IsGWPairingZeroAll hmono hlt h3 (gwOrientation hJ h0 h1 g c (gwPolyfoldData h0 hmono hlt) A hcov hest hA) Ψ
  /-- Negative index: the solution sets `S(∂̄_J, λ)` are empty, and `Ψ = 0`. -/
  negative : ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
    (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (_ : CoversSmoothPart hJ.isTame A) (d : ℤ),
    IsExpectedIndex m J g c d → d < 0 → HasEmptyPerturbations (gwSection h0 h1 g c (gwPolyfoldData h0 hmono hlt) A hcov hest) ∧ Ψ = 0

variable {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {hmono : StrictMono δ} {hlt : ∀ n, δ n < 2 * Real.pi}
  {g : ℤ} {h3 : 3 ≤ 2 * g + m} {c : Module.Dual ℝ (DeRhamH2 E Q)}

include h0 hmono hlt in
/-- **The choices exist** for every compatible `J`, with a countable covering. -/
theorem exists_gwChoices {J : AlmostComplexStructure E Q} (hJ : IsCompatible om J) :
    ∃ (κ : Type) (_ : Countable κ) (A : κ → LiftedChart om m δ J), CoversStableMaps A ∧
      (∀ i, (A i).V.CRSectionEstimates (A i).short) ∧ CoversSmoothPart hJ.isTame A := by
  obtain ⟨κ, hκ, A, hest, hcov, hA⟩ := exists_gwCovering hJ h0 hmono hlt
  exact ⟨κ, hκ, A, hcov, hest, hA⟩

/-- The expected index is determined by the class, the genus, the number of marked points and `J`. -/
theorem IsExpectedIndex.unique {J : AlmostComplexStructure E Q} {d d' : ℤ} (h : IsExpectedIndex m J g c d)
    (h' : IsExpectedIndex m J g c d') : d = d' :=
  Int.cast_injective (α := ℝ) (Eq.trans h (Eq.symm h'))

/-- **`Ψ([α₁], …, [α_m])([β]) = 0` if `deg β + ∑ deg α_i` is not the index `d`.** -/
theorem IsGromovWittenMap.eq_zero {Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}
    (h : IsGromovWittenMap (om := om) h0 h1 hmono hlt g h3 c Ψ) {J : AlmostComplexStructure E Q} (hJ : IsCompatible om J) {d : ℤ}
    (hd : IsExpectedIndex m J g c d) {a : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i)) {l : ℕ}
    (β : closedScForms (moduliBarClass .logarithmic g m) l) (hne : ((l + ∑ i, a i : ℕ) : ℤ) ≠ d) :
    Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (a i) (α i)) (totalScClass _ l β) = 0 := by
  obtain ⟨κ, -, A, hcov, hest, hA⟩ := exists_gwChoices (m := m) (h0 := h0) (hmono := hmono) (hlt := hlt) hJ
  rcases lt_or_ge d 0 with hd0 | hd0
  · rw [(h.negative J hJ κ A hcov hest hA d hd hd0).2]; rfl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
    rcases n with _ | k
    · exact (h.count J hJ κ A hcov hest hA hd).eq_zero a α l β fun e => hne (by exact_mod_cast e)
    · exact (h.integral J hJ κ A hcov hest hA k hd).eq_zero a α l β fun e => hne (by exact_mod_cast e)

variable (h0 h1 hmono hlt g h3 c)

set_option maxHeartbeats 1600000 in -- the orientations are unfolded
/-- **Memoir Theorem 1.12: there is exactly one Gromov–Witten map**, if the index `d = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` is an integer
for one, hence for every, compatible `J`. -/
theorem existsUnique_isGromovWittenMap {J₀ : AlmostComplexStructure E Q} (hJ₀ : IsCompatible om J₀) {d : ℤ}
    (hd : IsExpectedIndex m J₀ g c d) :
    ∃! Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ),
      IsGromovWittenMap (om := om) h0 h1 hmono hlt g h3 c Ψ := by
  have hall : ∀ {J : AlmostComplexStructure E Q} {d' : ℤ}, IsCompatible om J → IsExpectedIndex m J g c d' → d' = d :=
    fun hJ h => ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).1 h).unique hd
  obtain ⟨κ₀, -, A₀, hcov₀, hest₀, hA₀⟩ := exists_gwChoices (m := m) (h0 := h0) (hmono := hmono) (hlt := hlt) hJ₀
  rcases lt_or_ge d 0 with hd0 | hd0
  · refine ⟨0, ⟨fun J hJ κ A hcov hest hA k h => ?_, fun J hJ κ A hcov hest hA h => ?_,
      fun J hJ κ A hcov hest hA d' h hneg => ⟨?_, rfl⟩⟩, fun Ψ h => (h.negative J₀ hJ₀ κ₀ A₀ hcov₀ hest₀ hA₀ d hd hd0).2⟩
    · have := hall hJ h; omega
    · have := hall hJ h; omega
    · exact theorem_1_12_negative_index (theorem_2_13 (L := Unit)) hJ h0 h1 hmono hlt g c (gwPolyfoldData h0 hmono hlt) A hcov hest hA h hneg
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
    rcases n with _ | k
    · obtain ⟨Ψ, h, hu⟩ := theorem_1_12_pairing_unique_zero hJ₀ h0 h1 hmono hlt g h3 c (gwPolyfoldData h0 hmono hlt) hd
      refine ⟨Ψ, ⟨fun J hJ κ A hcov hest hA k h' => ?_, fun J hJ κ A hcov hest hA _ => h J hJ κ A hcov hest hA,
        fun J hJ κ A hcov hest hA d' h' hneg => ?_⟩, fun Ψ' h' => hu Ψ' fun J hJ κ A hcov hest hA =>
          h'.count J hJ κ A hcov hest hA ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).2 hd)⟩
      · have := hall hJ h'; omega
      · have := hall hJ h'; omega
    · obtain ⟨Ψ, h, hu⟩ := theorem_1_12_pairing_unique hJ₀ h0 h1 hmono hlt g h3 c (gwPolyfoldData h0 hmono hlt) hd
      refine ⟨Ψ, ⟨fun J hJ κ A hcov hest hA k' h' => ?_, fun J hJ κ A hcov hest hA h' => ?_,
        fun J hJ κ A hcov hest hA d' h' hneg => ?_⟩, fun Ψ' h' => hu Ψ' fun J hJ κ A hcov hest hA =>
          h'.integral J hJ κ A hcov hest hA k ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).2 hd)⟩
      · obtain rfl : k' = k := by have := hall hJ h'; omega
        exact h J hJ κ A hcov hest hA
      · have := hall hJ h'; omega
      · have := hall hJ h'; omega

end GWMemoir.General

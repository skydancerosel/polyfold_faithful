import GWMemoir.General.GromovWittenMap
import GWMemoir.General.SymplecticCompatible
import GWMemoir.General.RenumberingPairing
import GWMemoir.General.RenumberingGammaCorresponds
import GWMemoir.General.RenumberingSection

/-!
# Theorem 1.12

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12, pp. 9–10.

**What the memoir says.**  Let `(Q, ω)` be a closed symplectic manifold, `A ∈ H₂(Q)`, `g, m ≥ 0` with `2g + m ≥ 3`.  There is a multilinear map
`Ψ : H^*(Q; ℝ)^{⊗m} → H^*(M̄_{g,m}; ℝ)`, super-symmetric for the grading by even and odd forms.  It is uniquely characterized by the formula

`⟨Ψ([α₁] ⊗ … ⊗ [α_m]), [τ]⟩ = ∫_{(S(∂̄_J, λ), ϑ)} γ^*(PD(τ)) ∧ ev₁^*(α₁) ∧ … ∧ ev_m^*(α_m)`

for a compatible almost complex structure `J` and a small generic perturbation `λ`.  The number is `0` if the Fredholm index is not the degree
of the form, and the integral over the empty set is `0`.

**What is proved.**  `gromovWitten_theorem_1_12`: compatible `J` and coverings as needed for the constructions exist, and there is exactly one
multilinear map `Ψ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` with

`Ψ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`

for *all* compatible `J`, all coverings, all pairs `(n, U)` controlling compactness and all `λ` in general position controlled by them; for index
`0` the integral is the weighted signed count, and for negative index the solution sets are empty and `Ψ = 0`.  `Ψ` is `0` if the degrees do not
add up to the index, and it is super-symmetric.

**Conventions.**

* *Super-symmetry.*  Exchanging `α_i` and `α_{i+1}` together with the marked points `z_i`, `z_{i+1}` on `M̄_{g,m}` multiplies `Ψ` by
  `(-1)^{deg α_i deg α_{i+1}}`.  For `β = 1` the action on `M̄_{g,m}` does not enter, and `Ψ(·)([1])` is super-symmetric without it.  This is
  how we read the statement of the memoir for general `β`.
* *Poincaré duality.*  The class `[β] ∈ H^*(M̄_{g,m}; ℝ)` takes the place of `PD(τ)`, and `Ψ` has values in the dual space of
  `H^*(M̄_{g,m}; ℝ)`.  Poincaré duality on `M̄_{g,m}` is not proved here.  For a linear map `PD` from a space of homology classes to
  `H^*(M̄_{g,m}; ℝ)` the statement with homology classes is `gromovWitten_theorem_1_12_homology` (`GromovWittenHomology`).
* *The class.*  `A` is a linear form `c` on `H²(Q; ℝ)`, a real class.  The index `2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` is then a real number, and
  the hypothesis `IsGromovWittenIndex` says that it is the integer `d`.
* *Negative index.*  `Ψ = 0` is then part of the definition `IsGromovWittenMap`, as in the memoir.  What is proved is that perturbations in
  general position exist and that all their solution sets are empty.
* *Good data.*  In Definition 3.6 (3) of the memoir the maps near `u` are written with the exponential map of a metric.  Here any local
  addition is allowed which is flat near the values used, and the forms are carried along by the complex linear part of its derivative
  in place of a parallel transport.  The comparison is in `MemoirCharts` (the families of the memoir at maps of class `C^∞`, after
  they are made smaller, are among the charts used here) and in `MemoirTransportIso` (the bundles for two transports are isomorphic).
* `dim Q > 0`.  The weights `0 < δ₀ < δ₁ < … < 2π` of the function spaces are fixed, as in the memoir; the maps `Ψ` for different sequences
  of weights are not compared here.

## Main definitions and results

* `IsGromovWittenIndex`: the index of the Cauchy–Riemann sections;
* `gwRenumbering`: the renumbering of the marked points on `Z_{g,m,A}`;
* `IsGromovWittenMap.swap`: **super-symmetry**;
* **`gromovWitten_theorem_1_12`**: Theorem 1.12.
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
  {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {hmono : StrictMono δ} {hlt : ∀ n, δ n < 2 * Real.pi}
  {g : ℤ} {h3 : 3 ≤ 2 * g + m} {c : Module.Dual ℝ (DeRhamH2 E Q)}

/-- **`d` is the Fredholm index `2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`** of the sections `∂̄_J` for the compatible `J`.  The number `c₁(A)`
does not depend on `J`. -/
def IsGromovWittenIndex (om : SymplecticForm E Q) (m : ℕ) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) (d : ℤ) : Prop :=
  ∀ J : AlmostComplexStructure E Q, IsCompatible om J → IsExpectedIndex m J g c d

/-- It is enough to know the index for one compatible `J`. -/
theorem isGromovWittenIndex_iff {J : AlmostComplexStructure E Q} (hJ : IsCompatible om J) (d : ℤ) :
    IsGromovWittenIndex om m g c d ↔ IsExpectedIndex m J g c d :=
  ⟨fun h => h J hJ, fun h _ hJ' => (isExpectedIndex_iff_of_isCompatible hJ hJ' m g c _).2 h⟩

/-- **The renumbering `[α] ↦ [α^σ]` of the marked points on `Z_{g,m,A}`**, in the models for a covering `A` and for `A^σ`. -/
def gwRenumbering (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {J : AlmostComplexStructure E Q} {κ : Type}
    (A : κ → LiftedChart om m δ J) (hcov : CoversStableMaps A) (σ : Equiv.Perm (Fin m)) :
    RenumberingFunctor σ h0 h1 g c D.metrizable_natTop A hcov (covers_permutedChart _ hcov) (D.liftedTransitionsSmooth A)
          (D.liftedTransitionsSmooth fun j => permutedChart σ (A j)) :=
  renumberingFunctor σ h0 h1 g c D.metrizable_natTop A hcov (covers_permutedChart _ hcov) _ _ fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩

set_option maxHeartbeats 1600000 in -- the orientations are unfolded
/-- **Super-symmetry.**  Let `σ` be the exchange of `i` and `i + 1`.  Then
`Ψ([α₁], …, [α_m])(x) = (-1)^{deg α_i deg α_{i+1}} Ψ([α_{σ(1)}], …, [α_{σ(m)}])(σ^*x)` for `x ∈ H^*(M̄_{g,m}; ℝ)`, where `σ^*` is given by the exchange
of the marked points `z_i` and `z_{i+1}`. -/
theorem IsGromovWittenMap.swap {Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}
    (h : IsGromovWittenMap (om := om) h0 h1 hmono hlt g h3 c Ψ) {J : AlmostComplexStructure E Q} (hJ : IsCompatible om J) {k : ℤ}
    (hd : IsExpectedIndex m J g c k) (i : ℕ) (hi : i + 1 < m)
    {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (x : TotalScCohomology (moduliBarClass .logarithmic g m)) :
    Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d j) (α j)) x = (-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) *
      Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) (α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)))
        (renumberClass g (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) x) := by
  obtain ⟨κ, -, A, hcov, hest, hA⟩ := exists_gwChoices (m := m) (h0 := h0) (hmono := hmono) (hlt := hlt) hJ
  rcases lt_or_ge k 0 with hk | hk
  · rw [(h.negative J hJ κ A hcov hest hA k hd hk).2]; simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases n with _ | n
    · exact isGWPairingZero_swap_of_renumbering hJ hmono hlt h3 hest hA (gwRenumbering _ A hcov _)
        (RenumberingFunctor.gammaCorresponds hJ hmono hlt h3 hest hA _) hd
        (h.count J hJ κ A hcov hest hA hd).toIsGWPairingZero i hi rfl α x
    · exact isGWPairing_swap_of_renumbering hJ hmono hlt h3 hest hA (gwRenumbering _ A hcov _)
        (RenumberingFunctor.gammaCorresponds hJ hmono hlt h3 hest hA _) hd
        (h.integral J hJ κ A hcov hest hA n hd).toIsGWPairing i hi rfl α x

variable (h0 h1 hmono hlt g h3 c) in
/-- **Memoir Theorem 1.12.**  Let `(Q, ω)` be a closed symplectic manifold of positive dimension, `2g + m ≥ 3`, and let the class `c` have the
index `d = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`.

There are compatible almost complex structures, and for each of them coverings of the space of stable maps by lifted good uniformizing
families with the properties used in the construction.  There is exactly one multilinear map `Ψ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` with
`Ψ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for all these choices and all small perturbations `λ` in general
position (`IsGromovWittenMap`).  It vanishes if `deg β + ∑ deg α_i ≠ d`, and it is super-symmetric. -/
theorem gromovWitten_theorem_1_12 {d : ℤ} (hd : IsGromovWittenIndex om m g c d) :
    -- the choices exist
    ((∃ J : AlmostComplexStructure E Q, IsCompatible om J) ∧
      ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J), ∃ (κ : Type) (_ : Countable κ) (A : κ → LiftedChart om m δ J),
        CoversStableMaps A ∧ (∀ i, (A i).V.CRSectionEstimates (A i).short) ∧ CoversSmoothPart hJ.isTame A) ∧
    ∃ Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ),
      -- the integral formula determines `Ψ`
      IsGromovWittenMap (om := om) h0 h1 hmono hlt g h3 c Ψ ∧
      (∀ Ψ', IsGromovWittenMap (om := om) h0 h1 hmono hlt g h3 c Ψ' → Ψ' = Ψ) ∧
      -- the degrees
      (∀ (a : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i)) (l : ℕ) (β : closedScForms (moduliBarClass .logarithmic g m) l),
        ((l + ∑ i, a i : ℕ) : ℤ) ≠ d → Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (a i) (α i)) (totalScClass _ l β) = 0) ∧
      -- super-symmetry
      ∀ (i : ℕ) (hi : i + 1 < m) (a : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i)),
        let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
        (∀ x, Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (a j) (α j)) x = (-1 : ℝ) ^ (a ⟨i, by omega⟩ * a ⟨i + 1, hi⟩) *
          Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (a (σ j)) (α (σ j))) (renumberClass g σ x)) ∧
        Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (a j) (α j)) (oneClass _) = (-1 : ℝ) ^ (a ⟨i, by omega⟩ * a ⟨i + 1, hi⟩) *
          Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (a (σ j)) (α (σ j))) (oneClass _) := by
  obtain ⟨J, hJ⟩ := exists_isCompatible om
  obtain ⟨Ψ, h, hu⟩ := existsUnique_isGromovWittenMap h0 h1 hmono hlt g h3 c hJ (hd J hJ)
  refine ⟨⟨⟨J, hJ⟩, fun J hJ => exists_gwChoices (h0 := h0) (hmono := hmono) (hlt := hlt) hJ⟩, Ψ, h, hu,
    fun a α l β hne => h.eq_zero hJ (hd J hJ) α β hne, fun i hi a α => ⟨h.swap hJ (hd J hJ) i hi α, ?_⟩⟩
  refine (h.swap hJ (hd J hJ) i hi α (oneClass _)).trans ?_
  rw [renumberClass_oneClass]

end GWMemoir.General

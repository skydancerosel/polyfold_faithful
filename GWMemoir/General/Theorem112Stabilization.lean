import GWMemoir.General.StabilizationPolyfoldMap
import GWMemoir.General.StabilizationMapTheorem
import GWMemoir.General.WedgeProductPairing
import GWMemoir.General.Theorem112Integral

/-!
# Theorem 1.12 with the factor from the space of stable curves

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorems 1.8 and 1.12.

For `2g + m ≥ 3` the invariants contain the factor `γ^*β`, where `γ : Z_{g,m,A} → M̄_{g,m}` maps the class of a stable map to the class of
the stabilization of its domain.  There are no hypotheses besides those of `Theorem112Integral` and `2g + m ≥ 3`.

* `hasStabilizationFamilies`: every stable map lies in a good uniformizing family with a chart for the stabilization of the domains.
* **`gwGamma`**, `gwEvGamma`: the sc-smooth maps `γ` and `(ev, γ) : Z_{g,m,A} → Q^m × M̄_{g,m}`; `toFun_gwGamma`: the values of `γ`.
* `gwGammaProduct`: the form `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`; `ofForm_gwGammaProduct`.
* `IsGWPairing`, `IsGWPairingZero`: the integral formula, uniqueness, and vanishing in the other degrees.
* **`theorem_1_12_pairing`**, **`theorem_1_12_pairing_zero`**: Theorem 1.12 for every covering of the space of stable maps;
  **`theorem_1_12_integral_pairing`**, **`theorem_1_12_integral_pairing_zero`**: with all choices made.

## Comparison with the statement of the memoir

* *The form `β`.*  The memoir's formula for `⟨Ψ([α₁] ⊗ … ⊗ [α_m]), [τ]⟩` contains `γ^*(PD τ)` for a homology class `τ` of `M̄_{g,m}`.  The
  statement here is the one for a closed form `β` in the place of `PD τ`: `Φ` is multilinear in the classes `[α_i] ∈ H^*(Q; ℝ)` and linear
  in `[β] ∈ H^*(M̄_{g,m}; ℝ)`, the de Rham cohomology of the forms on the polyfold `M̄_{g,m}`, whose models have finite dimension.  The
  passage from `τ` to `β`, Poincaré duality on `M̄_{g,m}`, is not contained here.
* *The type `(g, m)`.*  A noded surface `(S, j, M, D)` is connected in the sense that the space `S/D`, in which the points of each nodal
  pair are identified, is connected (`NodalSurface.connected`); `S` itself need not be connected.  The number `g` is the arithmetic genus
  `1 + #D + ∑_C (g(C) - 1)`, and `M̄_{g,m}` is the space of all isomorphism classes of stable surfaces with arithmetic genus `g` and `m`
  ordered marked points (`ModuliBar`).  The connectedness of the space `M̄_{g,m}` is not used
  and not claimed.
* *The gluing profile* of `M̄_{g,m}` is the logarithmic one, as in Theorem 1.8.
* *Super-symmetry.*  A permutation of the marked points acts on `M̄_{g,m}` as well as on `Q^m`; the exchange of `α_i` and `α_{i+1}` therefore
  changes `β` too.  It is not stated here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart NodalSurface MarkedSurface

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-! ## 1. The map `γ` -/

/-- **Every stable map with `2g + m ≥ 3` lies in a good uniformizing family with a chart for the stabilization of the domains.** -/
theorem hasStabilizationFamilies (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) :
    HasStabilizationFamilies om m δ := fun γ h3 =>
  exists_stabilizationFamily (theorem_2_13 Unit) h0 hmono hlt (fun L => hasUniversalFamilies L .logarithmic)
    (fun L => stabilizationInFamilies (hasUniversalFamilies L .logarithmic)) γ h3

section Map

variable [Nontrivial E] (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q))
  (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))

/-- The base polyfold `Z_{g,m,A}` of the bundle given by the covering `A`. -/
abbrev gwBase : PolyfoldClass (typeGCT D.metrizable_natTop h0 h1 g c).toGroupoidStr.OrbitSpace :=
  (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).polyfold

/-- **The sc-smooth map `γ : Z_{g,m,A} → M̄_{g,m}`** (Theorem 1.8), for `2g + m ≥ 3` and the logarithmic gluing profile on
`M̄_{g,m}`. -/
def gwGamma : ScMap (gwBase h0 h1 g c D A hcov) (moduliBarClass .logarithmic g m) :=
  typeGamma h0 h1 g c D.metrizable_natTop h3 A hcov (D.liftedTransitionsSmooth A)
    (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩)
    (exists_stabilizationCover h0 h1 g c h3 (hasStabilizationFamilies h0 hmono hlt)).some

/-- **The sc-smooth map `(ev₁, …, ev_m, γ) : Z_{g,m,A} → Q^m × M̄_{g,m}`.** -/
def gwEvGamma : ScMap (gwBase h0 h1 g c D A hcov) (prodClass (powMPolyfold E Q m) (moduliBarClass .logarithmic g m)) :=
  typeEvGamma h0 h1 g c D.metrizable_natTop h3 A hcov (D.liftedTransitionsSmooth A)
    (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩)
    (exists_stabilizationCover h0 h1 g c h3 (hasStabilizationFamilies h0 hmono hlt)).some

/-- **The value of `γ`** at the class of `(S, j, M, D, u)` is the class of the stabilization of `(S, j, M, D)`. -/
theorem toFun_gwGamma (a : (typeGCT D.metrizable_natTop h0 h1 g c).Obj) {β : MarkedSurface (Fin m)}
    {I : β.X.S → (show typeObj om m h0 h1 g c from a).1.1.dom.S}
    (h : StabilizesTo (ofOrdered (show typeObj om m h0 h1 g c from a).1.1.dom) β I) (hβ : β.Admissible) (hβ' : β.IsStable) :
    ((gwGamma h0 h1 hmono hlt g h3 c D A hcov).toFun ((typeGCT D.metrizable_natTop h0 h1 g c).toGroupoidStr.π a)).1 =
      Moduli.mk β hβ hβ' :=
  toFun_typeGamma_eq h0 h1 g c D.metrizable_natTop h3 A hcov _ _ _ a h hβ hβ'

/-- The map `(ev, γ)` has the components `ev` and `γ`. -/
theorem toFun_gwEvGamma : (gwEvGamma h0 h1 hmono hlt g h3 c D A hcov).toFun = fun z =>
    ((typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun z,
      (gwGamma h0 h1 hmono hlt g h3 c D A hcov).toFun z) := rfl

/-- **The form `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` on `Z_{g,m,A}`** for a closed form `β` on `M̄_{g,m}` and closed forms `α_i` on `Q`: its
component of degree `n`. -/
def gwGammaProduct (n : ℕ) {l : ℕ} (β : closedScForms (moduliBarClass .logarithmic g m) l) {d : Fin m → ℕ}
    (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) : ScForm (gwBase h0 h1 g c D A hcov) n :=
  evGammaProduct Homeomorph.ulift Homeomorph.ulift (gwGamma h0 h1 hmono hlt g h3 c D A hcov)
    (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) n β α

/-- If `deg β + ∑ deg α_i = n`, then `gwGammaProduct` is the product of the forms `γ^*β` and `ev_i^*α_i`. -/
theorem ofForm_gwGammaProduct {n l : ℕ} {d : Fin m → ℕ} (hn : l + ∑ i, d i = n)
    (β : closedScForms (moduliBarClass .logarithmic g m) l) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    (ofForm (gwBase h0 h1 g c D A hcov) n (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov n β α) : ScForms (gwBase h0 h1 g c D A hcov)) =
      (ofForm (gwBase h0 h1 g c D A hcov) l (ScMap.pullback (gwGamma h0 h1 hmono hlt g h3 c D A hcov) l β.1) :
        ScForms (gwBase h0 h1 g c D A hcov)) * ((List.ofFn fun i => (ofForm (gwBase h0 h1 g c D A hcov) (d i)
          (ScMap.pullback (typeEvComponent h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) i) (d i)
            (toScFormₗ Homeomorph.ulift (d i) (α i).1)) : ScForms (gwBase h0 h1 g c D A hcov))).prod :
              ScForms (gwBase h0 h1 g c D A hcov)) :=
  ofForm_evGammaProduct _ _ _ _ hn β α

/-! ## 2. The invariants -/

variable {h0 h1 g c D A hcov} {hest : ∀ i, (A i).V.CRSectionEstimates (A i).short}

/-- **The invariant of positive index** `k + 1`: for the orientation `O` of the section `∂̄_J` of `W → Z_{g,m,A}` the multilinear map
`Φ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` is
`Φ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for the admissible perturbations. -/
structure IsGWPairing (O : OrientationRep (gwSection h0 h1 g c D A hcov hest)) (k : ℕ)
    (Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)) : Prop where
  /-- Admissible perturbations exist. -/
  nonempty : (admissiblePerturbations O k).Nonempty
  /-- The integrals over their solution sets are the values of `Φ`. -/
  integral_eq : ∀ P ∈ admissiblePerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
    (β : closedScForms (moduliBarClass .logarithmic g m) l),
    P.integral (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov (k + 1) β α) =
      Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β)
  /-- `Φ` is the only multilinear map with this property, already for one admissible perturbation. -/
  unique : ∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ),
    (∃ P ∈ admissiblePerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
      (β : closedScForms (moduliBarClass .logarithmic g m) l),
      P.integral (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov (k + 1) β α) =
        Φ' (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β)) → Φ' = Φ
  /-- `Φ` vanishes if the index is not the degree of the form. -/
  eq_zero : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
    (β : closedScForms (moduliBarClass .logarithmic g m) l), l + ∑ i, d i ≠ k + 1 →
    Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β) = 0

/-- **The invariant of index `0`**: `Φ([α₁], …, [α_m])([β])` is the weighted signed count of `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` over the
solution sets of the admissible perturbations. -/
structure IsGWPairingZero (O : OrientationRep (gwSection h0 h1 g c D A hcov hest))
    (Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)) : Prop where
  /-- Admissible perturbations exist. -/
  nonempty : (admissiblePointPerturbations O).Nonempty
  /-- The counts over their solution sets are the values of `Φ`. -/
  count_eq : ∀ P ∈ admissiblePointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
    (β : closedScForms (moduliBarClass .logarithmic g m) l),
    P.count (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov 0 β α) =
      Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β)
  /-- `Φ` is the only multilinear map with this property, already for one admissible perturbation. -/
  unique : ∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ),
    (∃ P ∈ admissiblePointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
      (β : closedScForms (moduliBarClass .logarithmic g m) l),
      P.count (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov 0 β α) =
        Φ' (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β)) → Φ' = Φ
  /-- `Φ` vanishes if the degree of the form is not `0`. -/
  eq_zero : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
    (β : closedScForms (moduliBarClass .logarithmic g m) l), l + ∑ i, d i ≠ 0 →
    Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β) = 0

private theorem canonicalInput_gw {O : OrientationRep (gwSection h0 h1 g c D A hcov hest)}
    (hO : O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest) {n : ℕ}
    (hidx : ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x n) : CanonicalInput_all O n := by
  refine ⟨?_, hidx⟩
  rw [hO]
  exact (g2cCR_theorem_1_11 (isZhou_type D.metrizable_natTop) (isEffective_type D.metrizable_natTop) _ _ _ _ _
    (type_crProps h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest)).1

end Map

/-! ## 3. Theorem 1.12 -/

section Main

variable [Nontrivial E] (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ)
  (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q))
  (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

/-- **Memoir Theorem 1.12, positive index**, for every covering `A` of the space of stable maps by lifted families: admissible
perturbations of `∂̄_J` with the complex orientation exist, and there is exactly one multilinear map
`Φ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` with

`Φ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`

for all closed forms `α_i` on `Q`, `β` on `M̄_{g,m}` and all admissible perturbations. -/
theorem theorem_1_12_pairing {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ Φ, IsGWPairing hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  have Ho : CanonicalInput_all (gwOrientation hJ h0 h1 g c D A hcov hest hA) (k + 1) :=
    canonicalInput_gw rfl (isIndexAt_gwSection (theorem_2_13 Unit) h0 h1 hmono hlt g c D A hcov hest hd rfl)
  have hcs := compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest
  have b1 := type_bump h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
  have b2 := type_boundary h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
  have hne := admissiblePerturbations_nonempty b1 b2 hcs Ho
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_pairing_invariant (I := 𝓘(ℝ, E)) (M := Q) Homeomorph.ulift Homeomorph.ulift
    (gwGamma h0 h1 hmono hlt g h3 c D A hcov) b1 b2 hcs Ho
    (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))
  refine ⟨Φ, hne, hΦ, fun Φ' ⟨P, hP, h'⟩ => pairing_ext fun d α l β => (h' d α l β).symm.trans (hΦ P hP d α l β),
    fun d α l β hn => ?_⟩
  obtain ⟨P, hP⟩ := hne
  rw [← hΦ P hP, evGammaProduct_eq_zero _ _ _ _ hn]
  simpa only [zero_smul, zero_mul] using integral_smul_form P.toCompactOrientedSuborbifold 0 0

/-- **Memoir Theorem 1.12, index `0`**, with the weighted signed counts of `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem theorem_1_12_pairing_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ Φ, IsGWPairingZero hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  have Ho : CanonicalInput_all (gwOrientation hJ h0 h1 g c D A hcov hest hA) 0 :=
    canonicalInput_gw rfl (isIndexAt_gwSection (theorem_2_13 Unit) h0 h1 hmono hlt g c D A hcov hest hd rfl)
  have hcs := compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest
  have b1 := type_bump h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
  have b2 := type_boundary h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
  have hne := admissiblePointPerturbations_nonempty b1 b2 hcs Ho
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_pairing_invariant_zero (I := 𝓘(ℝ, E)) (M := Q) Homeomorph.ulift Homeomorph.ulift
    (gwGamma h0 h1 hmono hlt g h3 c D A hcov) b1 b2 hcs Ho
    (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))
  refine ⟨Φ, hne, hΦ, fun Φ' ⟨P, hP, h'⟩ => pairing_ext fun d α l β => (h' d α l β).symm.trans (hΦ P hP d α l β),
    fun d α l β hn => ?_⟩
  obtain ⟨P, hP⟩ := hne
  rw [← hΦ P hP, evGammaProduct_eq_zero _ _ _ _ hn]
  simpa only [zero_smul, zero_mul] using count_smul_form P.toPointSuborbifold 0 0

include hmono hlt h3 in
/-- **Memoir Theorem 1.12, the integral formula with the factor `γ^*β`, positive index** `k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`,
all choices made. -/
theorem theorem_1_12_integral_pairing {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsGWPairing hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  have D := polyfoldData_of_theorem_2_13 (om := om) (m := m) (theorem_2_13 Unit) h0 hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 (theorem_2_13 Unit) hJ h0 hmono hlt
  exact ⟨D, κ, hκ, A, hcov, hest, hA, theorem_1_12_pairing hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd⟩

include hmono hlt h3 in
/-- **Memoir Theorem 1.12, the formula with the factor `γ^*β`, index `0`**, all choices made. -/
theorem theorem_1_12_integral_pairing_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsGWPairingZero hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  have D := polyfoldData_of_theorem_2_13 (om := om) (m := m) (theorem_2_13 Unit) h0 hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 (theorem_2_13 Unit) hJ h0 hmono hlt
  exact ⟨D, κ, hκ, A, hcov, hest, hA, theorem_1_12_pairing_zero hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd⟩

end Main

end GWMemoir.General

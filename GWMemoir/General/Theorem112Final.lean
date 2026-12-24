import GWMemoir.General.Theorem112Classes
import GWMemoir.General.Theorem112Reduced
import GWMemoir.General.OrientationTypeAtlas
import GWMemoir.General.DomainCompactnessTheorem
import GWMemoir.General.DomainFamilyPksUnique
import GWMemoir.General.CompactnessContraction

/-!
# Theorem 1.12 from Theorem 2.13

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorem 1.12, Appendix 5.11.

The strong polyfold bundle `W → Z_{g,m,A}` and its section `∂̄_J` are defined by a covering `(A_i)` of the space of stable maps by
lifted families.  The complex structures of Appendix 5.11 are given in the families which are centred at maps on surfaces without
nodes and have complex deformations; the orientation is therefore considered for the coverings in which these families meet all
smooth maps on surfaces without nodes (`CoversSmoothPart`).  Countable coverings of this kind exist.

## The hypotheses

`(Q, ω)` is a closed symplectic manifold of positive dimension, `J` a compatible almost complex structure, and `0 < δ₀ < δ₁ < … < 2π`.
The only other statement which is assumed is Theorem 2.13 for the exponential gluing profile: stable noded surfaces have uniformizing
families.

## Main results

For one covering:

* `typeEvComponent`, `typeProduct`: the evaluation maps `ev_i : Z_{g,m,A} → Q` and the form `ev₁^*α₁ ∧ … ∧ ev_m^*α_m`;
* `IsTypeInvariant O k Φ`, `IsTypeInvariantZero O Φ`: `Φ` is the multilinear form on `H^*(Q; ℝ)` given by the integrals (for index `0` the
  counts) over the perturbed solution sets, with its uniqueness, vanishing and super-symmetry;
* `exists_isTypeInvariant`, `exists_isTypeInvariantZero`: it exists for every orientation of the section, if the solution set is compact and
  the index is `k + 1`, respectively `0`.

From Theorem 2.13:

* `polyfoldData_of_theorem_2_13`, `exists_covering_of_theorem_2_13`: the polyfold `Z`, and countable coverings with `CoversSmoothPart`;
* `gwSection`, `gwOrientation`: the section `∂̄_J` and its complex orientation; `compact_solutionSet_gwSection`, `isIndexAt_gwSection`;
* **`theorem_1_12_classes`**, **`theorem_1_12_classes_index_zero`**: Theorem 1.12 in the multilinear form, for every covering with
  `CoversSmoothPart`;
* **`exists_theorem_1_12_classes`**, **`exists_theorem_1_12_classes_index_zero`**: with all choices made.

As in `Theorem112Classes`, the super-symmetry is stated under the invariance of the integrals under the exchange of two factors of
`Q^m`, and the factor `γ^*(PD τ)` of the memoir is not included.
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

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-! ## 1. One covering -/

section Covering

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) [Nontrivial E]

/-- **The evaluation map `ev_i : Z_{g,m,A} → Q`** at the `i`-th marked point, as an sc-smooth map of polyfolds. -/
def typeEvComponent (i : Fin m) : ScMap (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold
    (manifoldClass 𝓘(ℝ, E) Q (Homeomorph.ulift.{1})) :=
  componentMap Homeomorph.ulift Homeomorph.ulift (typeEv h0 h1 g c hm A hcov hs) i

/-- `ev_i` maps the class of `(S, j, M, D, u)` to `u(z_i)`. -/
theorem toFun_typeEvComponent (a : (typeGCT hm h0 h1 g c).Obj) (i : Fin m) :
    ((typeEvComponent h0 h1 g c hm A hcov hs i).toFun ((typeGCT hm h0 h1 g c).toGroupoidStr.π a)).down =
      ((typeLabel om m δ hm).obj a).u (((typeLabel om m δ hm).obj a).dom.marked i) := by
  unfold typeEvComponent
  rw [componentMap_toFun]
  exact toFun_typeEv h0 h1 g c hm A hcov hs a i

/-- The form `ev₁^*α₁ ∧ … ∧ ev_m^*α_m` on `Z_{g,m,A}` for closed forms `α_i` on `Q`: its component of degree `n`. -/
def typeProduct (n : ℕ) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    ScForm (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold n :=
  evProduct Homeomorph.ulift Homeomorph.ulift (typeEv h0 h1 g c hm A hcov hs) n α

/-- If `∑ deg α_i = n`, then `typeProduct` is the product of the forms `ev_i^*α_i`. -/
theorem ofForm_typeProduct {n : ℕ} {d : Fin m → ℕ} (hn : ∑ i, d i = n) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    ofForm _ n (typeProduct h0 h1 g c hm A hcov hs n α) = (List.ofFn fun i => ofForm _ (d i)
      (ScMap.pullback (typeEvComponent h0 h1 g c hm A hcov hs i) (d i) (toScFormₗ Homeomorph.ulift (d i) (α i).1))).prod :=
  ofForm_evProduct _ _ _ hn α

variable {h0 h1 g c hm A hcov hs} {hest : ∀ i, (A i).V.CRSectionEstimates (A i).short}

/-- **The invariant of positive index**: for the orientation `O` of the section `∂̄_J` of `W → Z_{g,m,A}` the multilinear form
`Φ` on `H^*(Q; ℝ)` is `Φ([α₁], …, [α_m]) = ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for the admissible perturbations. -/
structure IsTypeInvariant (O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest)) (k : ℕ)
    (Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ) : Prop where
  /-- Admissible perturbations exist. -/
  nonempty : (admissiblePerturbations O k).Nonempty
  /-- The integrals over their solution sets are the values of `Φ`. -/
  integral_eq : ∀ P ∈ admissiblePerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
    P.integral (typeProduct h0 h1 g c hm A hcov hs (k + 1) α) = Φ fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)
  /-- `Φ` is the only multilinear form with this property, already for one admissible perturbation. -/
  unique : ∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
    (∃ P ∈ admissiblePerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
      P.integral (typeProduct h0 h1 g c hm A hcov hs (k + 1) α) =
        Φ' fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) → Φ' = Φ
  /-- `Φ` vanishes if the index is not the degree of the form. -/
  eq_zero : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)), ∑ i, d i ≠ k + 1 →
    Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) = 0
  /-- `Φ` is super-symmetric in the arguments `i`, `i + 1` if the integrals are invariant under the exchange of these factors of `Q^m`. -/
  swap : ∀ (i : ℕ) (hi : i + 1 < m),
    IsFactorInvariant Homeomorph.ulift O k (typeEv h0 h1 g c hm A hcov hs) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) →
    ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
      Φ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d j) (α j)) = (-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) *
        Φ fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j))
          (α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j))

/-- **The invariant of index `0`**: `Φ([α₁], …, [α_m])` is the weighted signed count of `ev₁^*α₁ ∧ … ∧ ev_m^*α_m` over the solution sets
of the admissible perturbations. -/
structure IsTypeInvariantZero (O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest))
    (Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ) : Prop where
  /-- Admissible perturbations exist. -/
  nonempty : (admissiblePointPerturbations O).Nonempty
  /-- The counts over their solution sets are the values of `Φ`. -/
  count_eq : ∀ P ∈ admissiblePointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
    P.count (typeProduct h0 h1 g c hm A hcov hs 0 α) = Φ fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)
  /-- `Φ` is the only multilinear form with this property, already for one admissible perturbation. -/
  unique : ∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
    (∃ P ∈ admissiblePointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
      P.count (typeProduct h0 h1 g c hm A hcov hs 0 α) = Φ' fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) → Φ' = Φ
  /-- `Φ` vanishes if the degree of the form is not `0`. -/
  eq_zero : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)), ∑ i, d i ≠ 0 →
    Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) = 0
  /-- `Φ` is super-symmetric in the arguments `i`, `i + 1` if the counts are invariant under the exchange of these factors of `Q^m`. -/
  swap : ∀ (i : ℕ) (hi : i + 1 < m),
    IsFactorInvariantZero Homeomorph.ulift O (typeEv h0 h1 g c hm A hcov hs) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) →
    ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
      Φ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d j) (α j)) = (-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) *
        Φ fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j))
          (α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j))

private theorem canonicalInput_type {O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest)}
    (hO : O.a = typeCRRep h0 h1 g c hm A hcov hs hest) {n : ℕ}
    (hidx : ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x n) : CanonicalInput_all O n := by
  refine ⟨?_, hidx⟩
  rw [hO]
  exact (g2cCR_theorem_1_11 (isZhou_type hm) (isEffective_type hm) _ _ _ _ _ (type_crProps h0 h1 g c hm A hcov hs hest)).1

/-- **Theorem 1.12 for one covering, positive index**: every orientation `O` of `∂̄_J` on its representative over the covering
defines exactly one invariant, if the solution set is compact and the index is `k + 1`. -/
theorem exists_isTypeInvariant {O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest)}
    (hO : O.a = typeCRRep h0 h1 g c hm A hcov hs hest) {k : ℕ}
    (hidx : ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x (k + 1 : ℕ))
    (hcs : (typeCRSection h0 h1 g c hm A hcov hs hest).1.HasCompactSolutionSet) : ∃ Φ, IsTypeInvariant O k Φ := by
  have Ho := canonicalInput_type hO hidx
  have b1 := type_bump h0 h1 g c hm A hcov hs
  have b2 := type_boundary h0 h1 g c hm A hcov hs
  have hne := admissiblePerturbations_nonempty b1 b2 hcs Ho
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_class_invariant (I := 𝓘(ℝ, E)) (M := Q) Homeomorph.ulift Homeomorph.ulift b1 b2 hcs Ho
    (typeEv h0 h1 g c hm A hcov hs)
  exact ⟨Φ, hne, hΦ, fun Φ' ⟨P, hP, h'⟩ => multilinear_ext_deRham fun d α => (h' d α).symm.trans (hΦ P hP d α),
    fun d α hn => class_invariant_eq_zero _ _ hne hΦ hn α,
    fun i hi hinv d α => class_invariant_swap _ _ b1 b2 hcs Ho hΦ i hi hinv α⟩

/-- **Theorem 1.12 for one covering, index `0`.** -/
theorem exists_isTypeInvariantZero {O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest)}
    (hO : O.a = typeCRRep h0 h1 g c hm A hcov hs hest)
    (hidx : ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x (0 : ℕ))
    (hcs : (typeCRSection h0 h1 g c hm A hcov hs hest).1.HasCompactSolutionSet) : ∃ Φ, IsTypeInvariantZero O Φ := by
  have Ho := canonicalInput_type hO hidx
  have b1 := type_bump h0 h1 g c hm A hcov hs
  have b2 := type_boundary h0 h1 g c hm A hcov hs
  have hne := admissiblePointPerturbations_nonempty b1 b2 hcs Ho
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_class_invariant_zero (I := 𝓘(ℝ, E)) (M := Q) Homeomorph.ulift Homeomorph.ulift b1 b2 hcs Ho
    (typeEv h0 h1 g c hm A hcov hs)
  exact ⟨Φ, hne, hΦ, fun Φ' ⟨P, hP, h'⟩ => multilinear_ext_deRham fun d α => (h' d α).symm.trans (hΦ P hP d α),
    fun d α hn => class_invariant_zero_eq_zero _ _ hne hΦ hn α,
    fun i hi hinv d α => class_invariant_zero_swap _ _ b1 b2 hcs Ho hΦ i hi hinv α⟩

end Covering

/-! ## 2. The section, its index and its orientation, from Theorem 2.13 -/

section Final

variable [Nontrivial E] (h213 : Theorem_2_13 Unit .exponential) (hJ : IsCompatible om J) (h0 : 0 < δ 0)
  (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ)
  (c : Module.Dual ℝ (DeRhamH2 E Q))

include h213 h0 hmono hlt in
/-- **The polyfold `Z` of all stable maps** (Theorem 1.6). -/
theorem polyfoldData_of_theorem_2_13 : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ) :=
  polyfoldData_of_families h213 h0 hmono hlt (thm313_good (theorem_2_19 Unit)) csClosed_good

include h213 h0 hmono hlt in
/-- **Countable coverings by lifted families** with the estimates of Chapter 4, which are adapted to the maps on surfaces without
nodes. -/
theorem exists_covering_of_theorem_2_13 :
    ∃ (κ : Type) (_ : Countable κ) (A : κ → LiftedChart om m δ J),
      (∀ i, (A i).V.CRSectionEstimates (A i).short) ∧
      (∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))) ∧ CoversSmoothPart hJ.isTame A :=
  exists_countable_coversSmoothPart hJ.isTame (polyfoldData_of_theorem_2_13 h213 h0 hmono hlt) h213 h0 hmono hlt

variable (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

/-- **The section `∂̄_J` of the strong polyfold bundle `W → Z_{g,m,A}`** given by the covering `A`. -/
abbrev gwSection : FredholmSection (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) :=
  typeCRSection h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest

include h213 hJ hmono hlt in
/-- **The solution set of `∂̄_J` in `Z_{g,m,A}` is compact**, for every covering. -/
theorem compact_solutionSet_gwSection : (gwSection h0 h1 g c D A hcov hest).1.HasCompactSolutionSet := by
  refine type_compact_of_isCompact h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest ?_
  have h2 : {a : (stableMaps om m δ).Obj | HasInvariants h0 h1 g c a.1 ∧ stableCR J a.1 = 0} =
      {a | HasInvariants h0 h1 g c a.1 ∧ IsJHolMap J a.1.dom a.1.u} :=
    Set.ext fun a => and_congr_right fun _ => stableCR_eq_zero_iff_isJHolMap hJ le_rfl h0 h1
  exact (congrArg (fun s => IsCompact (X := (liftedGCT D.metrizable_natTop).toGroupoidStr.OrbitSpace)
    ((liftedGCT D.metrizable_natTop).toGroupoidStr.π '' s)) h2).mpr
      (isCompact_holomorphicClasses_of_contraction hJ (domainCompactness m) (contractsConstantComponents hJ) h213 hmono hlt D g c)

include h213 hmono hlt in
/-- **Theorem 4.6, the index**: it is `d = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`, for every covering and every orientation. -/
theorem isIndexAt_gwSection {d : ℤ} (hd : IsExpectedIndex m J g c d) {O : OrientationRep (gwSection h0 h1 g c D A hcov hest)}
    (hO : O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest) :
    ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x d :=
  type_index h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest
    (fun i hi _ hx => fillerIndex_of_hasInvariants h213 hmono hlt D.metrizable_natTop
      (fun A => D.liftedTransitionsSmooth A) hd (A i) hi (hest i) hx) O hO

variable (hA : CoversSmoothPart hJ.isTame A)

/-- **The complex orientation of `∂̄_J`** (Appendix 5.11): the orientation which at the smooth maps on surfaces without nodes is given by
the complex structures of the tangent spaces and of the fibres (`typeOrientation_isComplexAt`, `eq_typeOrientation`). -/
def gwOrientation : OrientationRep (gwSection h0 h1 g c D A hcov hest) :=
  typeOrientation h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ.isTame
    (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hA hest

lemma gwOrientation_a : (gwOrientation hJ h0 h1 g c D A hcov hest hA).a =
    typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest := rfl

/-! ## 3. Theorem 1.12 -/

include h213 hmono hlt in
/-- **Memoir Theorem 1.12 in the multilinear form, positive index.**  Let `k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`.  For every covering
`A` of the space of stable maps by lifted families which is adapted to the maps on surfaces without nodes, let `O` be the complex
orientation of the section `∂̄_J` of `W → Z_{g,m,A}`.  Admissible perturbations exist, and there is exactly one multilinear form `Φ` on
`H^*(Q; ℝ)` with

`Φ([α₁], …, [α_m]) = ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m`

for all closed forms `α_i` on `Q` and all admissible perturbations. -/
theorem theorem_1_12_classes {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ Φ, IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ :=
  exists_isTypeInvariant rfl (isIndexAt_gwSection h213 h0 h1 hmono hlt g c D A hcov hest hd rfl)
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D A hcov hest)

include h213 hmono hlt in
/-- **Memoir Theorem 1.12 in the multilinear form, index `0`**, with the weighted signed counts of `ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem theorem_1_12_classes_index_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ Φ, IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ :=
  exists_isTypeInvariantZero rfl (isIndexAt_gwSection h213 h0 h1 hmono hlt g c D A hcov hest hd rfl)
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D A hcov hest)

include h213 hmono hlt in
/-- **Memoir Theorem 1.12, positive index, all choices made**: the only hypothesis on the Deligne–Mumford theory is Theorem 2.13. -/
theorem exists_theorem_1_12_classes {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  have D := polyfoldData_of_theorem_2_13 (om := om) (m := m) h213 h0 hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 h213 hJ h0 hmono hlt
  exact ⟨D, κ, hκ, A, hcov, hest, hA, theorem_1_12_classes h213 hJ h0 h1 hmono hlt g c D A hcov hest hA hd⟩

include h213 hmono hlt in
/-- **Memoir Theorem 1.12, index `0`, all choices made.** -/
theorem exists_theorem_1_12_classes_index_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  have D := polyfoldData_of_theorem_2_13 (om := om) (m := m) h213 h0 hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 h213 hJ h0 hmono hlt
  exact ⟨D, κ, hκ, A, hcov, hest, hA, theorem_1_12_classes_index_zero h213 hJ h0 h1 hmono hlt g c D A hcov hest hA hd⟩

end Final

end GWMemoir.General

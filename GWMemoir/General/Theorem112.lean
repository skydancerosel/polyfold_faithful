import GWMemoir.General.Theorem112Orientation
import GWMemoir.General.TopologyLiftedCharts
import GWMemoir.General.TopologyCountable
import GWMemoir.General.SolutionSetHolomorphic
import GWMemoir.General.FilledIndexCentre
import GWMemoir.General.RegularityFilled
import GWMemoir.InterfaceIndexZero

/-!
# Theorem 1.12: the Gromov–Witten invariants

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorems 1.11 and 1.12.

Let `(Q, ω)` be a closed symplectic manifold of positive dimension, `J` a compatible almost complex structure, `g`, `m`
integers and `c ∈ H₂(Q; ℝ)`.  For the sc-Fredholm section `∂̄_J` of the strong polyfold bundle `W → Z_{g,m,A}` of stable maps
of arithmetic genus `g` and class `c` there are, for an orientation given by the complex structures, admissible
sc⁺-multisections, and the integral of `ev^*τ` over the oriented perturbed solution set, `ev = (ev₁, …, ev_m)`, does not
depend on the perturbation, and depends only on the class of the closed form `τ` on `Q^m`.

## The hypotheses

`Theorem112Inputs` is the list of the statements of the memoir, or cited in it, from which the theorem is derived here:
Theorem 2.13 and the countability of the strata of the Deligne–Mumford spaces; Theorem 3.13; the sc-smoothness of the
transitions in Proposition 3.39; Propositions 4.23 and 4.25; the index formula of Theorem 4.6; the complex structures of
Appendix 5.11; Gromov compactness.

## Main results

* `Theorem112Inputs`: the hypotheses; `Theorem112Inputs.polyfoldData`: the polyfold `Z`.
* `Theorem112Inputs.exists_family`: countably many lifted families with the estimates meet every class.
* `existsUnique_integral_functional`: the common value of the integrals as a linear functional on the closed forms.
* **`Theorem112Inputs.theorem_1_12`**: Theorem 1.12 for positive index.
* **`Theorem112Inputs.theorem_1_12_index_zero`**: Theorem 1.12 for index `0`, with the weighted signed count.
* **`Theorem112Inputs.exists_theorem_1_12`**: the theorem for positive index with all choices made from the hypotheses.

## Comparison with the statement of the memoir

The forms are the closed forms `τ` on `Q^m`, in particular `pr₁^*α₁ ∧ … ∧ pr_m^*α_m`, for which `ev^*τ` is
`ev₁^*α₁ ∧ … ∧ ev_m^*α_m`.  The factor `γ^*(PD τ)` of the map `γ` to the Deligne–Mumford space is not included, and the
condition `2g + m ≥ 3`, under which this space is defined, is not needed.  If the index is not the degree of the form, in
particular if it is negative, the invariant is `0` by definition (p. 10).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain

/-! ## 1. The integrals as a linear functional -/

section Functional

universe u

variable {Z : Type u} [TopologicalSpace Z] {c : PolyfoldClass Z}

/-- The integral over a compact oriented suborbifold is additive. -/
theorem integral_add_form {k : ℕ} (P : CompactOrientedSuborbifold c k) (τ σ : ScForm c (k + 1)) :
    P.integral (τ + σ) = P.integral τ + P.integral σ :=
  OrientedSuborbifold.integral_add _ _ _ _ τ σ

/-- The integral over a compact oriented suborbifold is homogeneous. -/
theorem integral_smul_form {k : ℕ} (P : CompactOrientedSuborbifold c k) (r : ℝ) (τ : ScForm c (k + 1)) :
    P.integral (r • τ) = r * P.integral τ := by
  unfold CompactOrientedSuborbifold.integral OrientedSuborbifold.integral OrientedRep.integral
  have h : ∀ (q : PolyfoldStructure Z) (hq : ⟦q⟧ = c),
      ScForm.toStructure q hq (r • τ) = r • ScForm.toStructure q hq τ := fun q hq =>
    (ScForm.toStructureₗ q hq).map_smul r τ
  rw [h]
  simp only [EpGroupoid.FormEval.tameBranchedIntegral, EpGroupoid.FormEval.concreteBranchedIntegral,
    EpGroupoid.branchedIntegral, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

variable {W : Type u} [TopologicalSpace W] {d : PolyfoldClass W}

/-- **The common value of the integrals.**  Suppose the integrals of `ev^*τ`, `τ` closed, agree for all perturbations in a
nonempty set, and do not change if an exact form is added to `τ`.  Then there is exactly one linear functional on the
closed forms whose values are these integrals, and it vanishes on the exact forms. -/
theorem existsUnique_integral_functional {k : ℕ} (ev : ScMap c d) (𝒜 : Set (CompactOrientedSuborbifold c k))
    (hne : 𝒜.Nonempty)
    (hind : ∀ P₀ ∈ 𝒜, ∀ P₁ ∈ 𝒜, ∀ τ : ScForm d (k + 1), ScForm.d τ = 0 → ∀ η : ScForm d k,
      P₀.integral (ScMap.pullback ev (k + 1) (τ + ScForm.d η)) = P₁.integral (ScMap.pullback ev (k + 1) τ)) :
    ∃! Ψ : LinearMap.ker (ScForm.d (c := d) (k := k + 1)) →ₗ[ℝ] ℝ,
      (∀ P ∈ 𝒜, ∀ τ, P.integral (ScMap.pullback ev (k + 1) τ.1) = Ψ τ) ∧
      ∀ τ, τ.1 ∈ LinearMap.range (ScForm.d (c := d) (k := k)) → Ψ τ = 0 := by
  obtain ⟨P, hP⟩ := hne
  have h1 : ∀ P' ∈ 𝒜, ∀ τ : ScForm d (k + 1), ScForm.d τ = 0 →
      P'.integral (ScMap.pullback ev (k + 1) τ) = P.integral (ScMap.pullback ev (k + 1) τ) :=
    fun P' hP' τ hτ => by simpa only [map_zero, add_zero] using hind P' hP' P hP τ hτ 0
  let Ψ : LinearMap.ker (ScForm.d (c := d) (k := k + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun τ => P.integral (ScMap.pullback ev (k + 1) τ.1)
      map_add' := fun τ σ => by
        rw [Submodule.coe_add, map_add, integral_add_form]
      map_smul' := fun r τ => by
        rw [Submodule.coe_smul, map_smul, integral_smul_form, RingHom.id_apply, smul_eq_mul] }
  refine ⟨Ψ, ⟨fun P' hP' τ => h1 P' hP' τ.1 τ.2, ?_⟩, fun Ψ' h => LinearMap.ext fun τ => (h.1 P hP τ).symm⟩
  rintro ⟨τ, hτ⟩ ⟨η, rfl⟩
  have h2 := hind P hP P hP 0 (map_zero _) η
  have h3 : P.integral (ScMap.pullback ev (k + 1) (0 : ScForm d (k + 1))) = 0 := by
    have := integral_smul_form P 0 (ScMap.pullback ev (k + 1) (0 : ScForm d (k + 1)))
    rwa [zero_mul, zero_smul, ← map_zero (ScMap.pullback ev (k + 1))] at this
  rw [zero_add, h3] at h2
  exact h2

end Functional

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-! ## 2. The hypotheses -/

/-- **Propositions 4.23 and 4.25 for a lifted family**: at every smooth point `e` of `O` the filled section has, near `e`,
the linearizations and the estimates of the two propositions, for the splitting `{(a, v, 0)} ⊕ {(0, 0, η)}`. -/
def LiftedChart.HasEstimates (B : LiftedChart om m δ J) : Prop :=
  ∀ (e : B.D.ParSp 0) (he : e ∈ B.D.ParSp.smooth), e ∈ B.V.dom →
    ∃ N : Set (B.D.ParSp 0), IsOpen N ∧ e ∈ N ∧ N ⊆ B.D.fillOpen J B.o B.hβ ∩ B.V.W ∧
      ∃ hf : IsScSmooth N (fill B.hβ B.short), FilledEstimates N (fill B.hβ B.short)
        (parFst (B.α.dom.nodes → ℂ) B.D.family.𝔡.E B.D.Eu) (parSnd (B.α.dom.nodes → ℂ) B.D.family.𝔡.E B.D.Eu) he hf

/-- With the regularity of Proposition 4.7 these are the estimates needed for the Fredholm property. -/
theorem LiftedChart.HasEstimates.crSectionEstimates {B : LiftedChart om m δ J} (h : B.HasEstimates) :
    B.V.CRSectionEstimates B.short :=
  ⟨prop_4_7_fill B.short B.hT B.within B.V.isOpen, h⟩

/-- **The statements from which Theorem 1.12 is derived**, for the stable maps with `m` marked points, arithmetic genus `g`
and class `c`.  `CS` is the property of the germs of isomorphisms in Theorem 3.13. -/
structure Theorem112Inputs (J : AlmostComplexStructure E Q) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ)
    (c : Module.Dual ℝ (DeRhamH2 E Q)) (CS : CSPred (goodUniformizers om m δ)) : Prop where
  /-- Theorem 2.13: stable noded surfaces have uniformizing families for the exponential gluing profile. -/
  theorem_2_13 : Theorem_2_13 Unit .exponential
  /-- §2.1: countably many deformations contain all stable noded surfaces. -/
  strata : CountableStrata Unit
  /-- Theorem 3.13: isomorphisms between members of good families extend to sc-smooth germs. -/
  theorem_3_13 : Thm313 (goodUniformizers om m δ) CS
  /-- §3.2: these germs may be composed and inverted. -/
  germs : CSClosed (goodUniformizers om m δ) CS
  /-- Proposition 3.39: the transitions act sc-smoothly on the fibres of the lifted families. -/
  transitions : ∀ (D : PolyfoldData (goodUniformizers om m δ) CS) {κ : Type} (A : κ → LiftedChart om m δ J),
    LiftedTransitionsSmooth D.T A
  /-- Propositions 4.23, 4.25: every stable map lies in a lifted family with the estimates. -/
  estimates : ∀ γ : StableMap om m 3 (δ 0), ∃ (B : LiftedChart om m δ J) (x : B.V.Space),
    B.HasEstimates ∧ Nonempty (StableMap.Iso γ (fam B.hT (par x)))
  /-- Theorem 4.6: the index of the linearizations of the filled section. -/
  index : ∀ d : ℤ, IsExpectedIndex m J g c d → ∀ B : LiftedChart om m δ J, HasInvariants h0 h1 g c B.α →
    B.V.CRSectionEstimates B.short → ∀ x ∈ B.unif.P.smoothSet,
      Index46FFillerIndex B.data.B (fun q => B.data.lift q (B.crVal q)) x d
  /-- Appendix 5.11: the complex structures at the maps on surfaces without nodes. -/
  orientation : ∀ (D : PolyfoldData (goodUniformizers om m δ) CS) {κ : Type} (A : κ → LiftedChart om m δ J)
    (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
      Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))) (hs : LiftedTransitionsSmooth D.T A),
    (∀ i, (A i).V.CRSectionEstimates (A i).short) →
    ∃ I : ComplexData (typeModel h0 h1 g c D.metrizable_natTop A hcov hs).E
        (typeDbar h0 h1 g c D.metrizable_natTop A hcov hs) (typeSmoothPart h0 h1 g c D.metrizable_natTop A hcov hs),
      ∀ x ∈ typeSmoothPart h0 h1 g c D.metrizable_natTop A hcov hs,
        x ∈ (typeModel h0 h1 g c D.metrizable_natTop A hcov hs).X.PObj.smoothSet → I.HasBallAt x
  /-- Gromov compactness (Remark 4.10): the classes of the `J`-holomorphic stable maps of genus `g` and class `c` form a
  compact set in the natural topology of `Z`. -/
  compactness : ∀ D : PolyfoldData (goodUniformizers om m δ) CS,
    @IsCompact _ (orbitTop D.compatible D.cover) ((stableMaps om m δ).π ''
      {a | HasInvariants h0 h1 g c a.1 ∧ IsJHolMap J a.1.dom a.1.u})

namespace Theorem112Inputs

variable {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)}
  {CS : CSPred (goodUniformizers om m δ)} (H : Theorem112Inputs J h0 h1 g c CS)

include H

/-- **The polyfold `Z` of all stable maps.** -/
theorem polyfoldData [Nontrivial E] (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) :
    PolyfoldData (goodUniformizers om m δ) CS :=
  polyfoldData_goodUniformizers (hasClassUniformizers_all H.theorem_2_13 h0 hmono hlt) H.theorem_3_13 H.germs
    (countableGoodCover_of_strata H.strata H.theorem_2_13 h0 hmono hlt fun γ =>
      SmallDiskStructure.torusConstituents γ.dom)

/-- **Countably many lifted families with the estimates of Chapter 4 meet every class.** -/
theorem exists_family (D : PolyfoldData (goodUniformizers om m δ) CS) :
    ∃ (κ : Type) (_ : Countable κ) (A : κ → LiftedChart om m δ J),
      (∀ i, (A i).V.CRSectionEstimates (A i).short) ∧
        ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
          Nonempty (StableMap.Iso γ (fam (A i).hT (par x))) := by
  choose B x hR hx using H.estimates
  have hm := D.metrizable_natTop
  have hsc' : SecondCountableTopology (liftedGCT hm).toGroupoidStr.OrbitSpace := D.theorem_1_6_sc
  let foot : StableMap om m 3 (δ 0) → Set (liftedGCT hm).toGroupoidStr.OrbitSpace := fun γ =>
    (liftedLU hm (fun _ : Unit => B γ) ()).footprint
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable foot fun γ =>
    (liftedLU hm (fun _ : Unit => B γ) ()).isOpen_footprint
  have : Countable T := hT
  obtain ⟨f, hf⟩ := exists_injective_nat T
  refine ⟨range f, inferInstance, fun n => B n.2.choose.1, fun n => (hR _).crSectionEstimates,
    fun γ => ?_⟩
  have h1 : (stableMaps om m δ).π (γ, none) ∈ ⋃ γ, foot γ := mem_iUnion.2 ⟨γ,
    (liftedLU hm (fun _ : Unit => B γ) ()).mem_footprint_iff.2
      ⟨x γ, ((namedCategory_π_eq_iff le_rfl _ _).2 (hx γ)).symm⟩⟩
  rw [← hTU] at h1
  obtain ⟨γ₀, h2⟩ := mem_iUnion.1 h1
  obtain ⟨hγ₀, h3⟩ := mem_iUnion.1 h2
  obtain ⟨y, hy⟩ := (liftedLU hm (fun _ : Unit => B γ₀) ()).mem_footprint_iff.1 h3
  obtain ⟨g⟩ := (namedCategory_π_eq_iff le_rfl _ _).1 hy
  have key : ∀ t : T, t = ⟨γ₀, hγ₀⟩ → ∃ y : (B t.1).V.Space,
      Nonempty (StableMap.Iso γ (fam (B t.1).hT (par y))) := by
    rintro _ rfl; exact ⟨y, ⟨g.symm⟩⟩
  exact ⟨⟨f ⟨γ₀, hγ₀⟩, _, rfl⟩, key _ (hf (Exists.choose_spec (⟨_, rfl⟩ : ∃ t, f t = f ⟨γ₀, hγ₀⟩)))⟩

/-! ## 3. Theorem 1.12 -/

variable [Nontrivial E] (hJ : IsCompatible om J)
  (D : PolyfoldData (goodUniformizers om m δ) CS) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

include hJ in
/-- **The solution set of `∂̄_J` in `Z_{g,m,A}` is compact.** -/
theorem compact_solutionSet : (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)
    hest).1.HasCompactSolutionSet := by
  refine type_compact_of_isCompact h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest ?_
  have h2 : {a : (stableMaps om m δ).Obj | HasInvariants h0 h1 g c a.1 ∧ stableCR J a.1 = 0} =
      {a | HasInvariants h0 h1 g c a.1 ∧ IsJHolMap J a.1.dom a.1.u} :=
    Set.ext fun a => and_congr_right fun _ => stableCR_eq_zero_iff_isJHolMap hJ le_rfl h0 h1
  exact (congrArg (fun s => IsCompact (X := (liftedGCT D.metrizable_natTop).toGroupoidStr.OrbitSpace)
    ((liftedGCT D.metrizable_natTop).toGroupoidStr.π '' s)) h2).mpr (H.compactness D)

/-- **The orientation of `∂̄_J`** and its index. -/
theorem exists_orientation {d : ℤ} (hd : IsExpectedIndex m J g c d) :
    ∃ O : OrientationRep (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest),
      O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest ∧
      ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x d := by
  obtain ⟨I, hI⟩ := H.orientation D A hcov (H.transitions D A) hest
  obtain ⟨O, hO⟩ := exists_orientationRep_typeCR h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest I hI
  exact ⟨O, hO, type_index h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest
    (fun i hi x hx => H.index d hd (A i) hi (hest i) x hx) O hO⟩

set_option maxHeartbeats 400000 in
include hJ in
/-- **Memoir Theorem 1.12 for positive index.**  For an orientation `O` of the section `∂̄_J` of `W → Z_{g,m,A}` of index
`d = k + 1 = 2 c₁(A) + (dim Q - 6)(1 - g) + 2m` there are an auxiliary norm `n` and a neighbourhood `U` of the solution set
which control compactness, such that

* there are admissible sc⁺-multisections with the inherited orientation of the solution set;
* there is exactly one linear functional `Ψ` on the closed `(k + 1)`-forms on `Q^m` with
  `Ψ(τ) = ∫_{(S(∂̄_J, λ), ϑ)} ev^*τ` for all of them, and `Ψ` vanishes on the exact forms. -/
theorem theorem_1_12 {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ O : OrientationRep (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest),
      O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest ∧
      ∃ n U, (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest).1.ControlsCompactness n U ∧
        ∃ 𝒜 : Set (OrientedPerturbation
            (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest).1 k),
          𝒜 = {P | P.IsAdmissible n U ∧
            IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) O P} ∧ 𝒜.Nonempty ∧
          ∃! Ψ : LinearMap.ker (ScForm.d (c := powClass E Q m) (k := k + 1)) →ₗ[ℝ] ℝ,
            (∀ P ∈ 𝒜, ∀ τ, P.integral (ScMap.pullback
              (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)) (k + 1) τ.1) = Ψ τ) ∧
            ∀ τ, τ.1 ∈ LinearMap.range (ScForm.d (c := powClass E Q m) (k := k)) → Ψ τ = 0 := by
  obtain ⟨O, hO, hidx⟩ := H.exists_orientation D A hcov hest hd
  refine ⟨O, hO, ?_⟩
  obtain ⟨n, U, hc, ⟨P, hP⟩, hind⟩ := g2cCR_theorem_1_12
    (type_crProps h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest)
    (type_bump h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A))
    (type_boundary h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A))
    (H.compact_solutionSet hJ D A hcov hest) O hO hidx
    (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A))
  refine ⟨n, U, hc, _, rfl, ⟨P, hP⟩, ?_⟩
  have key := existsUnique_integral_functional (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A))
    ((fun P => P.toCompactOrientedSuborbifold) '' {P : OrientedPerturbation
        (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest).1 k | P.IsAdmissible n U ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) O P}) ⟨_, P, hP, rfl⟩ (by
        rintro _ ⟨P₀, hP₀, rfl⟩ _ ⟨P₁, hP₁, rfl⟩ τ hτ η
        exact hind P₀ P₁ hP₀.1 hP₀.2 hP₁.1 hP₁.2 τ hτ η)
  simpa only [forall_mem_image] using key

include hJ in
/-- **Memoir Theorem 1.12 for index `0`.**  Admissible sc⁺-multisections with the inherited signs of the points of the
solution set exist, and the weighted signed count of `ev^*τ`, `τ` a closed `0`-form on `Q^m`, is the same for all of them. -/
theorem theorem_1_12_index_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ O : OrientationRep (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest),
      O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest ∧
      ∃ n U, (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest).1.ControlsCompactness n U ∧
        (∃ P : PointOrientedPerturbation
            (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest).1, P.IsAdmissible n U ∧
          IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) O P) ∧
        ∀ P₀ P₁ : PointOrientedPerturbation
            (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest).1,
          P₀.IsAdmissible n U → IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) O P₀ →
          P₁.IsAdmissible n U → IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) O P₁ →
          ∀ τ : ScForm (powClass E Q m) 0, ScForm.d τ = 0 →
            P₀.count (ScMap.pullback (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)) 0 τ) =
                P₁.count (ScMap.pullback (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)) 0 τ) ∧
              P₀.countEff (ScMap.pullback (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)) 0 τ) =
                P₁.countEff (ScMap.pullback (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)) 0 τ) := by
  obtain ⟨O, hO, hidx⟩ := H.exists_orientation D A hcov hest hd
  refine ⟨O, hO, ?_⟩
  have htame : O.a.S.A.B.IsScFredholmSectionTame O.a.F := by
    rw [hO]
    exact (g2cCR_theorem_1_11 (isZhou_type D.metrizable_natTop) (isEffective_type D.metrizable_natTop) _ _ _ _ _
      (type_crProps h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest)).1
  obtain ⟨n, U, hc, hP, hind⟩ := invariant_wellDefined_index_zero
    (type_bump h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A))
    (type_boundary h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A))
    (H.compact_solutionSet hJ D A hcov hest) ⟨htame, fun x hx => by exact_mod_cast hidx x hx⟩
    (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A))
  exact ⟨n, U, hc, hP, hind⟩

include hJ in
/-- **Memoir Theorem 1.12, from the hypotheses `H` alone**: there are countably many lifted families defining the strong
polyfold bundle `W → Z_{g,m,A}` and its sc-Fredholm section `∂̄_J`, an orientation `O` of `∂̄_J`, and `(n, U)` controlling
compactness, such that admissible oriented perturbations exist and the integrals of `ev^*τ` over the perturbed solution sets
define one linear functional of the class of `τ`. -/
theorem exists_theorem_1_12 (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) {k : ℕ}
    (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) CS) (κ : Type) (_ : Countable κ) (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
      (O : OrientationRep (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest)) (n : _) (U : _),
      (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest).1.ControlsCompactness n U ∧
        ∃ 𝒜 : Set (OrientedPerturbation
            (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest).1 k),
          𝒜 = {P | P.IsAdmissible n U ∧
            IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) O P} ∧ 𝒜.Nonempty ∧
          ∃! Ψ : LinearMap.ker (ScForm.d (c := powClass E Q m) (k := k + 1)) →ₗ[ℝ] ℝ,
            (∀ P ∈ 𝒜, ∀ τ, P.integral (ScMap.pullback
              (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)) (k + 1) τ.1) = Ψ τ) ∧
            ∀ τ, τ.1 ∈ LinearMap.range (ScForm.d (c := powClass E Q m) (k := k)) → Ψ τ = 0 := by
  have D := H.polyfoldData hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov⟩ := H.exists_family D
  obtain ⟨O, -, n, U, h⟩ := H.theorem_1_12 hJ D A hcov hest hd
  exact ⟨D, κ, hκ, A, hcov, hest, O, n, U, h⟩

end Theorem112Inputs

end GWMemoir.General

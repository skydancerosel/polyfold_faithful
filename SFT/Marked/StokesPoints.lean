import SFT.Lift.SignedBoundary
import SFT.Lift.PerturbationOriented
import SFT.Marked.PartValue

/-!
# The boundary sum for closed forms of degree zero

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (arXiv 1707.08941), Theorem 9.5.17 in dimension one; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

* **`EP.boundaryBranchedMeasureDim1_eq_sum`**: the boundary integral of a form `ω` of degree `0` is the sum over the boundary points `|x|` of `♯G_x⁻¹` times the number of oriented boundary points at `x` times `ω(x)`;
* **`ConsistentPerturbation.sum_outSign_form_eq_zero`**: for a closed form `ω` of degree `0` the boundary points of the solutions of index one in a class, counted with signs and with the values of `ω`, have the sum zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory

noncomputable section

universe u v

namespace Polyfold

open MPolyfold

namespace EP

open EpGroupoid

variable (A : EP.{u}) {Θ : A.Obj → ℚ} {T : A.Obj → A.X.PObj.OrTangent →₀ ℚ}

/-- **The boundary measure of a form `ω` of degree `0` at one boundary point** `|x|`: it is `♯G_x⁻¹` times the number `boundaryCount T x` times the value `ω(x)`. -/
theorem boundaryBranchedMeasureDim1_singleton (hΘ : A.X.IsBranchedEpSubgroupoid Θ) (hcpt : A.X.IsCompactBranched Θ) (hT : A.X.IsOrientation Θ T)
    (hloc : ∀ x ∈ supp Θ, ∃ C : A.X.OrientedTameStructure (0 + 1) Θ x, C.Represents T) (ω : A.epFormsInfty 0) {x : A.Obj} (hx : x ∈ supp (A.X.boundaryTheta Θ)) :
    A.boundaryBranchedMeasureDim1 hΘ hcpt hT hloc ω {⟨A.X.π x, x, hx, rfl⟩} = (Nat.card (A.X.Isotropy x) : ℝ)⁻¹ * (A.X.boundaryCount T x * A.zeroFormEval ω x) := by
  classical
  obtain ⟨C₀, hC₀⟩ := hloc x (supp_boundaryTheta_subset Θ hx).2
  obtain ⟨C, hCT, hC⟩ := C₀.exists_boundarySheet_subset_singleton hC₀
  have hxs : x ∈ A.X.PObj.smoothSet := hΘ.support_subset (supp_boundaryTheta_subset Θ hx).2
  have hm : MeasurableSet[borel (A.X.orbitSupp (A.X.boundaryTheta Θ))] {(⟨A.X.π x, x, hx, rfl⟩ : A.X.orbitSupp (A.X.boundaryTheta Θ))} :=
    MeasurableSpace.measurableSet_generateFrom isClosed_singleton.isOpen_compl |>.of_compl
  rw [A.boundaryBranchedMeasureDim1_apply_all hΘ hcpt hT hloc _ x C hCT hx _ (borel_le_lebesgueSigmaBoundaryH _ _ _ hm) (by rintro _ ⟨_, rfl, rfl⟩; exact ⟨x, C.mem_U, rfl⟩)]
  congr 1
  have hsub : ∀ i, (C.boundarySheet i).Subsingleton := fun i => subsingleton_singleton.anti (hC i)
  rw [A.sheetSum_finZeroFormIntegration_eq (C.boundaryFamily hΘ hCT).nonemptyPart fun i => hsub i.1, boundaryCount, C.boundaryOrientation_eq_sum hCT C.mem_U hxs,
    ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring), OrientedSheetFamily.sheetSum]
  have key : ∀ i : {i : C.ι // (C.boundarySheet i).Nonempty}, x ∈ C.boundarySheet i.1 := fun i => by
    obtain ⟨y, hy⟩ := i.2
    exact (hC _ hy : y = x) ▸ hy
  have hx1 : x ∈ A.X.π ⁻¹' (Subtype.val '' {(⟨A.X.π x, x, hx, rfl⟩ : A.X.orbitSupp (A.X.boundaryTheta Θ))}) := ⟨_, rfl, rfl⟩
  refine (Finset.sum_congr rfl fun i _ => ?_ : _ = ∑ i : {i : C.ι // (C.boundarySheet i).Nonempty}, (C.σ i.1 : ℝ) * EpGroupoid.frameSign ((C.boundaryOrient i.1).tangent x) * A.zeroFormEval ω x).trans ?_
  · change (C.σ i.1 : ℝ) * A.zeroFormIntegration.integ _ (C.boundarySheet i.1) (C.boundaryOrient i.1).tangent _ = _
    rw [mul_assoc]
    congr 1
    refine (pointInteg_of_mem (f := A.zeroFormEval ω) (hsub i.1) (p := x) (by exact ⟨⟨hx1, key i⟩, key i⟩)).trans ?_
    rfl
  · rw [← Finset.sum_mul]
    congr 1
    refine (Finset.sum_subtype _ (fun i => ?_) fun i => (C.σ i : ℝ) * EpGroupoid.frameSign ((C.boundaryOrient i).tangent x)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    · rw [Finset.mem_filter]
      exact ⟨fun h => ⟨x, h.2⟩, fun h => ⟨Finset.mem_univ _, key ⟨i, h⟩⟩⟩
    · rw [Finsupp.sum_single_index (by simp)]

/-- **The boundary measure of a form of degree `0` is a finite sum with signs**: the sum over the boundary points `z = |x_z|` of `♯G_{x_z}⁻¹ · boundaryCount T x_z · ω(x_z)`, for every choice of the representatives `x_z`. -/
theorem boundaryBranchedMeasureDim1_eq_sum (hΘ : A.X.IsBranchedEpSubgroupoid Θ) (hcpt : A.X.IsCompactBranched Θ) (hT : A.X.IsOrientation Θ T)
    (hloc : ∀ x ∈ supp Θ, ∃ C : A.X.OrientedTameStructure (0 + 1) Θ x, C.Represents T) (ω : A.epFormsInfty 0) (x : A.X.orbitSupp (A.X.boundaryTheta Θ) → A.Obj) (hx : ∀ z, A.X.π (x z) = z.1) :
    A.boundaryBranchedMeasureDim1 hΘ hcpt hT hloc ω univ = ∑ᶠ z, (Nat.card (A.X.Isotropy (x z)) : ℝ)⁻¹ * (A.X.boundaryCount T (x z) * A.zeroFormEval ω (x z)) := by
  classical
  have hfin := finite_orbitSupp_boundaryTheta hΘ hcpt hloc
  have : Finite (A.X.orbitSupp (A.X.boundaryTheta Θ)) := hfin
  have := Fintype.ofFinite (A.X.orbitSupp (A.X.boundaryTheta Θ))
  let := A.X.lebesgueSigmaBoundaryH (0 + 1) Θ
  have hm : ∀ z : A.X.orbitSupp (A.X.boundaryTheta Θ), MeasurableSet {z} := fun z =>
    borel_le_lebesgueSigmaBoundaryH _ _ _ (MeasurableSpace.measurableSet_generateFrom isClosed_singleton.isOpen_compl |>.of_compl)
  rw [finsum_eq_sum_of_fintype, ← biUnion_of_singleton (univ : Set (A.X.orbitSupp (A.X.boundaryTheta Θ))), biUnion_univ,
    VectorMeasure.of_disjoint_iUnion hm (fun _ _ h => by simpa [Function.onFun] using h), tsum_fintype]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : x z ∈ supp (A.X.boundaryTheta Θ) := by
    obtain ⟨y, hy, hyz⟩ := z.2
    exact mem_supp_boundaryTheta_of_π_eq hΘ (hyz.trans (hx z).symm) hy
  rw [← A.boundaryBranchedMeasureDim1_singleton hΘ hcpt hT hloc ω hz]
  congr 2
  exact Subtype.ext (hx z).symm

/-- The value at a point of level `1`. -/
theorem zeroFormEval_levelVal (η : ↥(A.X.epForms 0)) {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) :
    A.zeroFormEval (A.epFormsInftyOf 0 0 η) (A.X.PObj.levelVal 1 x) = η.1 x fun _ => 0 := by
  refine (congrFun (A.zeroFormEval_of 0 η) _).trans ((A.zeroLevelEval_eq 0 η hx fun _ => 0).trans ?_)
  have key : ∀ y : A.X.PObj.Level 1, y = x → (η.1 y fun _ => 0) = η.1 x fun _ => 0 := by rintro _ rfl; rfl
  exact key _ (A.X.PObj.levelVal_injective 1 (A.X.PObj.levelVal_levelMk 1 _ _))

/-- **The boundary integral of a closed form of degree `0`** over the open part `V` is zero. -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.boundary_closed {V : Set A.Obj} (h : A.X.TameOrientedOver (0 + 1) V Θ T) (hc : IsCompact (A.X.π '' (V ∩ supp Θ))) (ω : A.epFormsInfty 0) (hω : A.epFormsInftyD 0 ω = 0) :
    A.boundaryBranchedMeasureDim1 (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents ω univ = 0 := by
  rw [← h.stokes_dim1 A hc, hω]
  simp [FormEval.tameBranchedIntegral, FormEval.concreteBranchedIntegral, branchedIntegral]

end EP

end Polyfold

namespace SFT

open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle Building SFT.Perturbation Linearization15

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {a : BClass H}

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy}
include h


include hR in
/-- **Stokes' theorem for a closed form of degree `0`** on the solutions of index one in a class. -/
theorem boundary_closed_of_orientation (ho : IsOrientationOver (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a 1) o) (η : R.S.A.baseEP.epFormsInfty 0) (hη : R.S.A.baseEP.epFormsInftyD 0 η = 0) :
    let V := indexClassPart R 𝒰 a 1
    let T := extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o)
    ∃ (h1 : R.S.A.X.IsBranchedEpSubgroupoid (V.indicator (modelTheta R Λ))) (h2 : R.S.A.X.IsCompactBranched (V.indicator (modelTheta R Λ))) (h3 : R.S.A.X.IsOrientation (V.indicator (modelTheta R Λ)) T)
      (h4 : ∀ x ∈ EpGroupoid.supp (V.indicator (modelTheta R Λ)), ∃ C : R.S.A.X.OrientedTameStructure (0 + 1) (V.indicator (modelTheta R Λ)) x, C.Represents T),
      ∀ x : R.S.A.X.orbitSupp (R.S.A.X.boundaryTheta (V.indicator (modelTheta R Λ))) → R.S.A.Obj, (∀ z, R.S.A.X.π (x z) = z.1) → ∑ᶠ z, (Nat.card (R.S.A.X.Isotropy (x z)) : ℝ)⁻¹ * (R.S.A.X.boundaryCount T (x z) * R.S.A.baseEP.zeroFormEval η (x z)) = 0 := by
  have h1 := h.tameOrientedOver_of_orientation (d := 0 + 1) (V := indexClassPart R 𝒰 a 1) subset_rfl ho
  have h2 := h.isCompact_support_index hR hF hft (a := a) 1
  exact ⟨h1.isBranched h2, h1.isCompactBranched h2, h1.isOrientation, h1.exists_represents, fun x hx => (R.S.A.baseEP.boundaryBranchedMeasureDim1_eq_sum _ _ _ _ η x hx).symm.trans (h1.boundary_closed R.S.A.baseEP h2 _ hη)⟩

set_option maxHeartbeats 1600000 in
include hR in
/-- **The boundary points of the solutions of index one in a class, counted with signs and with the values of a closed form `η` of degree `0`, have the sum zero.** -/
theorem sum_outSign_form_eq_zero (ho : IsOrientationOver (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a 1) o) (η : R.S.A.baseEP.epFormsInfty 0) (hη : R.S.A.baseEP.epFormsInftyD 0 η = 0) (X : boundaryClasses R 𝒰 Λ a → R.S.A.X.PObj.Level 1)
    (hX : ∀ z, R.g (R.S.A.X.PObj.levelVal 1 (X z)) = buildingClass δ z.1.out) (hys : ∀ z, R.S.A.X.PObj.levelVal 1 (X z) ∈ R.S.A.X.PObj.smoothSet) :
    ∑ᶠ z, (wt z.1.out : ℝ) * ((branchSum R Λ (outSign hF.2 (hys z) (o _ (hys z))) : ℝ) * R.S.A.baseEP.zeroFormEval η (R.S.A.X.PObj.levelVal 1 (X z))) = 0 := by
  classical
  obtain ⟨k1, k2, k3, k4, k5⟩ := h.boundary_closed_of_orientation hR ho η hη
  generalize R.S.A.baseEP.zeroFormEval η = W at k5 ⊢
  set V := indexClassPart R 𝒰 a 1 with hV
  have hmem : ∀ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x ∈ V → 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) → R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet →
      (R.S.A.X.PObj.levelVal 1 x ∈ EpGroupoid.supp (R.S.A.X.boundaryTheta (V.indicator (modelTheta R Λ))) ↔ R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1) := fun x h1 h2 h3 => by
    obtain ⟨C, hC⟩ := k4 _ (by rw [supp_indicator]; exact ⟨h1, by change (0 : ℚ) < modelTheta R Λ _; exact_mod_cast h2⟩)
    exact h.mem_boundary_iff_degIndex (hF := hF) h1 h2 h3 hft hC
  -- the map to the boundary orbits is a bijection
  have hbij : ∃ e : boundaryClasses R 𝒰 Λ a ≃ R.S.A.X.orbitSupp (R.S.A.X.boundaryTheta (V.indicator (modelTheta R Λ))), ∀ z, (e z).1 = R.S.A.X.π (R.S.A.X.PObj.levelVal 1 (X z)) := by
    have h1 : ∀ z, R.S.A.X.PObj.levelVal 1 (X z) ∈ EpGroupoid.supp (R.S.A.X.boundaryTheta (V.indicator (modelTheta R Λ))) := fun z => by
      obtain ⟨a1, a2, a3, a4⟩ := h.mem_of_boundaryClasses hR hF hft z.2 (hX z)
      exact (hmem _ a2 a3 a1).2 a4
    refine ⟨Equiv.ofBijective (fun z => ⟨R.S.A.X.π (R.S.A.X.PObj.levelVal 1 (X z)), _, h1 z, rfl⟩) ⟨fun z w hzw => Subtype.ext ?_, ?_⟩, fun z => rfl⟩
    · have h2 := (g_eq_iff R).2 (congrArg Subtype.val hzw)
      rw [hX, hX] at h2
      have h5 := toCl_eq_iff.2 (buildingClass_eq.1 h2)
      rwa [toCl_out, toCl_out] at h5
    · rintro ⟨_, x, hx, rfl⟩
      have h2 := (supp_boundaryTheta_subset _ hx).2
      rw [supp_indicator] at h2
      obtain ⟨⟨⟨h3, α, h4, h5⟩, h6⟩, h7⟩ := h2
      have h8 : 0 < pullΛ R Λ (R.F x) := by
        have : (0 : ℚ) < pullΛ R Λ (R.F x) := h7
        exact_mod_cast this
      have h9 : buildingClass δ α.1 = R.g x := ((buildingClass_eq_iff (α' := α.1) α.2).2 ⟨Building.Iso.refl _⟩).trans h4
      let z : Cl H 3 (δ.δ 0).δ := toCl α.1
      obtain ⟨f⟩ : Nonempty (Building.Iso α.1 z.out) := toCl_eq_iff.1 (toCl_out z).symm
      have h10 : R.g x = buildingClass δ z.out := h9.symm.trans (buildingClass_eq.2 ⟨f⟩)
      have h11 : IsSolutionFor 𝒰 Λ z.out := ⟨h10 ▸ h3, by rw [← pullΛ_section hR hF.1.1.1 Λ h10]; exact h8⟩
      obtain ⟨y, hy, h12, -⟩ := h.exists_level hR hF h11 h10
      have h13 := isIndexAt_of_mem_indexPart h6 h12
      have hz : z ∈ boundaryClasses R 𝒰 Λ a := by
        refine ⟨(cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans h5, h11, ⟨x, h10, by norm_num; exact h13⟩, ?_⟩
        rw [← degIndex_eq_top h10]
        subst hy
        exact (hmem y ⟨⟨h3, α, h4, h5⟩, h6⟩ h8 h12).1 hx
      exact ⟨⟨z, hz⟩, Subtype.ext ((g_eq_iff R).1 ((hX ⟨z, hz⟩).trans h10.symm))⟩
  obtain ⟨e, he⟩ := hbij
  have h1 := k5 (fun w => R.S.A.X.PObj.levelVal 1 (X (e.symm w))) fun w => by rw [← he, e.apply_symm_apply]
  have h2 : ∀ z, ((Nat.card (R.S.A.X.Isotropy (R.S.A.X.PObj.levelVal 1 (X (e.symm (e z))))) : ℝ)⁻¹ * (R.S.A.X.boundaryCount (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o)) (R.S.A.X.PObj.levelVal 1 (X (e.symm (e z)))) *
      W (R.S.A.X.PObj.levelVal 1 (X (e.symm (e z))))))
      = (wt z.1.out : ℝ) * ((branchSum R Λ (outSign hF.2 (hys z) (o _ (hys z))) : ℝ) * W (R.S.A.X.PObj.levelVal 1 (X z))) := fun z => by
    obtain ⟨a1, a2, a3, a4⟩ := h.mem_of_boundaryClasses hR hF hft z.2 (hX z)
    obtain ⟨C, hC⟩ := k4 _ (by rw [supp_indicator]; exact ⟨a2, by change (0 : ℚ) < modelTheta R Λ _; exact_mod_cast a3⟩)
    rw [e.symm_apply_apply, h.boundaryCount_eq_branchSum (hF := hF) a2 a3 (hys z) hft hC, card_isotropy (hX z), wt]
    push_cast
    rfl
  rw [← finsum_comp_equiv e, finsum_congr h2] at h1
  exact h1

end ConsistentPerturbation

end SFT

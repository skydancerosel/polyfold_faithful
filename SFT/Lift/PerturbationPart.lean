import SFT.Lift.AdmissiblePart
import SFT.Lift.OpenSupport
import SFT.Perturbation.InductionStepBasics
import SFT.Perturbation.InductionTheorem

/-!
# A consistent perturbation over the part of a class

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15, 16; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.1.2, 9.3.2 and 9.3.6.

Let `(F, W → X)` be a representative of `∂̄_J̃` over the space of buildings and `Λ` a consistent perturbation over `𝒰`. For a class `a` let `V = classPart R 𝒰 a` be the set of the objects of `X` over the points of `𝒰` with the class `a`. Put `Θ(x) = Λ(F(x))`.

* `isOpen_classPart`, `isSaturated_classPart`; `isOver_classPart`: `Λ` is an sc⁺-multisection over `V`.
* `modelTheta_nonneg`, **`modelTheta_mor`**: over `V`, `Θ` is a functor with values `≥ 0`. **`isCompact_support`**: the set `|V ∩ supp Θ|` is compact.
* **`isCompact_support_of_clopen`**: the same for a saturated part `V'` of `V` which is open and closed in `V`, for example for the points of index one in `X` (index two before the division by the translations).
* **`stokes_part`**: let `V' ⊆ V` be such a part, and let `T` be natural over `V' ∩ supp Θ` and described near each point of this set by oriented tame structures of dimension one. Then `1_{V'} Θ` is a compact oriented tame branched ep⁺-subgroupoid of `X`,
  and the sum over its boundary points is zero.

The existence of `T` is the subject of the orientation theory: for an admissible class the orientations of `∂̄` with values in the decorations do not depend on the decorations. It is a hypothesis here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open EpGroupoid StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (a : BClass H)

/-- The objects of the model over the points of `𝒰` with the class `a`. -/
def classPart : Set R.S.A.Obj := R.over (𝒰 ∩ classSet δ a)

/-- `Θ = Λ ∘ F` in the model. -/
def modelTheta (x : R.S.A.Obj) : ℚ := pullΛ R Λ (R.F x)

variable {R 𝒰 Λ a}

theorem modelTheta_nonneg (x : R.S.A.Obj) : 0 ≤ modelTheta R Λ x := (pullΛ R Λ (R.F x)).2

/-- **`Θ` is a functor**, `F` being a section functor. -/
theorem modelTheta_mor (φ : R.S.A.Mor) : modelTheta R Λ (R.S.A.X.src φ) = modelTheta R Λ (R.S.A.X.tgt φ) := by
  have h : R.F (R.S.A.X.tgt φ) = R.S.A.E.μ _ := R.hF.2 φ
  rw [modelTheta, modelTheta, h]
  rw [isWFunctorOn_pullΛ R Λ univ _ trivial trivial]
  rfl

theorem isSaturated_classPart : R.S.A.X.IsSaturated (classPart R 𝒰 a) := R.isSaturated_over _

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ)
include h

theorem isOpen_classPart : IsOpen (classPart R 𝒰 a) := R.isOpen_over (h.isOpen.inter (isClopen_classSet a).2)

/-- **`Λ` is an sc⁺-multisection over the part of the class.** -/
theorem isOver_classPart : (scPlusGermClass R.S.A).IsOver (classPart R 𝒰 a) (pullΛ R Λ) := h.multi.mono (preimage_mono inter_subset_left)

/-- **`|V ∩ supp Θ|` is compact.** -/
theorem isCompact_support (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : IsCompact (R.S.A.X.π '' (classPart R 𝒰 a ∩ EpGroupoid.supp (modelTheta R Λ))) := by
  rw [← R.S.γ.isCompact_image]
  convert h.compact a using 1
  have key : ∀ (x : R.S.A.Obj) (α : Building H 3 (δ.δ 0).δ), buildingClass δ α = R.g x → (0 < modelTheta R Λ x ↔ 0 < Λ (formClass α α.cr)) := fun x α hα => by
    have h1 := exists_form_iff hR Λ hα 1
    simp only [one_smul] at h1
    have h2 : R.S.A.P (R.F x) = x := R.hF.1.1 x
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · obtain ⟨e, h4, h5⟩ := h1.1 ⟨⟨R.F x, h2⟩, by exact_mod_cast h3, rfl⟩
      rw [h5]; exact h4
    · obtain ⟨e, h4, h5⟩ := h1.2 ⟨α.cr, h3, rfl⟩
      change (0 : ℚ) < pullΛ R Λ (R.F x)
      rw [h5]; exact_mod_cast h4
  ext z
  constructor
  · rintro ⟨_, ⟨x, ⟨⟨hx1, α, hα, hx2⟩, hx3⟩, rfl⟩, rfl⟩
    have h1 : buildingClass δ α.1 = R.g x := (buildingClass_eq_iff (α' := α.1) α.2).2 ⟨Building.Iso.refl _⟩ |>.trans hα
    exact ⟨α.1, h1, hx2, hx1, (key x α.1 h1).1 hx3⟩
  · rintro ⟨α, rfl, hα, h1, h2⟩
    obtain ⟨w, hw⟩ := R.S.γ.surjective (buildingClass δ α)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep w
    exact ⟨_, ⟨x, ⟨⟨by change R.g x ∈ 𝒰; rw [show R.g x = _ from hw]; exact h1, by rw [show R.g x = _ from hw]; exact ⟨(α, none), rfl, hα⟩⟩, (key x α hw.symm).2 h2⟩, rfl⟩, hw⟩

/-- A part of the support of the class which is open and closed in it has a compact orbit set too, for example the points where the index of `F` is a given number. -/
theorem isCompact_support_of_clopen (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {V : Set R.S.A.Obj} (hV : V ⊆ classPart R 𝒰 a) (hs : R.S.A.X.IsSaturated V)
    (hc : IsOpen (classPart R 𝒰 a \ V)) : IsCompact (R.S.A.X.π '' (V ∩ EpGroupoid.supp (modelTheta R Λ))) := by
  have h1 : R.S.A.X.π '' (V ∩ EpGroupoid.supp (modelTheta R Λ)) = R.S.A.X.π '' (classPart R 𝒰 a ∩ EpGroupoid.supp (modelTheta R Λ)) \ R.S.A.X.π '' (classPart R 𝒰 a \ V) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
      refine ⟨⟨x, ⟨hV hx, h2⟩, rfl⟩, ?_⟩
      rintro ⟨y, hy, h3⟩
      exact hy.2 (hs.subset ⟨x, hx, h3.symm⟩)
    · rintro ⟨⟨x, ⟨hx, h2⟩, rfl⟩, h3⟩
      exact ⟨x, ⟨by_contra fun h4 => h3 ⟨x, ⟨hx, h4⟩, rfl⟩, h2⟩, rfl⟩
  rw [h1]
  exact (h.isCompact_support hR).diff (R.S.A.X.proposition_7_1_8 _ hc)

/-- **Oriented tame structures give the conditions of `TameOrientedOver`.** `V` is an open saturated part of the preimage of `𝒰`, `T` is natural over `V ∩ supp Θ` and is described near each of these points by an oriented tame structure of dimension `d`. -/
theorem tameOrientedOver {d : ℕ} {V : Set R.S.A.Obj} (hV : IsOpen V) (hs : R.S.A.X.IsSaturated V) (T : R.S.A.Obj → R.S.A.X.PObj.OrTangent →₀ ℚ)
    (hnat : ∀ φ : R.S.A.Mor, R.S.A.X.src φ ∈ V → 0 < modelTheta R Λ (R.S.A.X.src φ) → R.S.A.X.grHatPush φ (T (R.S.A.X.src φ)) = T (R.S.A.X.tgt φ))
    (htame : ∀ x ∈ V, 0 < modelTheta R Λ x → ∃ C : R.S.A.X.OrientedTameStructure d (modelTheta R Λ) x, C.Represents T) : R.S.A.X.TameOrientedOver d V (modelTheta R Λ) T where
  isOpen := hV
  saturated := hs
  nonneg x _ := modelTheta_nonneg x
  functorial φ _ := modelTheta_mor φ
  natural := hnat
  tame := htame

/-- **Stokes' theorem for a part of a class, in dimension one**: the sum over the boundary points is zero. -/
theorem stokes_part (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {V : Set R.S.A.Obj} (hVo : IsOpen V) (hV : V ⊆ classPart R 𝒰 a) (hs : R.S.A.X.IsSaturated V) (hc : IsOpen (classPart R 𝒰 a \ V))
    (T : R.S.A.Obj → R.S.A.X.PObj.OrTangent →₀ ℚ)
    (hnat : ∀ φ : R.S.A.Mor, R.S.A.X.src φ ∈ V → 0 < modelTheta R Λ (R.S.A.X.src φ) → R.S.A.X.grHatPush φ (T (R.S.A.X.src φ)) = T (R.S.A.X.tgt φ))
    (htame : ∀ x ∈ V, 0 < modelTheta R Λ x → ∃ C : R.S.A.X.OrientedTameStructure (0 + 1) (modelTheta R Λ) x, C.Represents T) :
    ∃ (h1 : R.S.A.X.IsBranchedEpSubgroupoid (V.indicator (modelTheta R Λ))) (h2 : R.S.A.X.IsCompactBranched (V.indicator (modelTheta R Λ))) (h3 : R.S.A.X.IsOrientation (V.indicator (modelTheta R Λ)) (extT V (modelTheta R Λ) T))
      (h4 : ∀ x ∈ EpGroupoid.supp (V.indicator (modelTheta R Λ)), ∃ C : R.S.A.X.OrientedTameStructure (0 + 1) (V.indicator (modelTheta R Λ)) x, C.Represents (extT V (modelTheta R Λ) T)),
      R.S.A.baseEP.boundaryBranchedMeasureDim1 h1 h2 h3 h4 (R.S.A.baseEP.constFormInfty 1) univ = 0 := by
  have h1 := h.tameOrientedOver hVo hs T hnat htame
  have h2 := h.isCompact_support_of_clopen hR hV hs hc
  exact ⟨h1.isBranched h2, h1.isCompactBranched h2, h1.isOrientation, h1.exists_represents, h1.boundary_one R.S.A.baseEP h2⟩

end ConsistentPerturbation

end SFT

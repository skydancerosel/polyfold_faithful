import SFT.Lift.CanonicalPartExample
import SFT.Lift.PerturbationOriented

/-!
# Orientations with values in the decorations and the orientation over a part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 15.2–15.5; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 12.5.1, 12.5.4, Theorem 15.4.1.

In symplectic field theory an orientation of the linearized operator at a building `α` is defined after a decoration `d` of `α` is chosen. This file says what such a function `o(α, d)` has to satisfy in order to give the orientation of the solutions which Stokes' theorem needs.

`f` is an sc-Fredholm section functor over `X`, `V` an open saturated set of objects, and `D x` a set for each object `x`; in the application `V` lies over an admissible class and `D x` consists of the decorations of the building at `x` whose lists of punctures are in a fixed order of the orbits.

* **`IsDecoratedOrientation V D o`**: `o` assigns to a smooth `x` and `d ∈ D x` an orientation `o(x, d)` of `f` at `x`, such that over `V`
  (a) a morphism `φ : x → y` carries `o(x, d)` to `o(y, d')` for some `d' ∈ D y` (in the application `d' = φ_* d`);
  (b) near every point of `V` there is a choice `y ↦ d(y)` such that `y ↦ o(y, d(y))` is carried along by the transport along the sc-smooth paths (in the application `d(y) = T_y d`, in a chart);
  (c) `o(x, d)` does not depend on `d ∈ D x`. In the application this is what the rules for the exchange of punctures and for the rotation of the rays give for an admissible class.
* **`IsDecoratedOrientation.isOrientationOver`**: then `x ↦ o(x, d)`, for any choice of `d`, is an orientation of `f` over `V`.
* **`SFT.ConsistentPerturbation.stokes_of_decorated`**: so for a consistent perturbation of `∂̄_J̃` the sum over the boundary points of the solutions of index one in a class is zero, if there is such a function `o` over the part of index one.
* `exists_isDecoratedOrientation`: an example with sets `D x` of two elements.

The function `o` for the decorations of the buildings is not constructed here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

universe u v

namespace Polyfold.SBLocalization

open StrongBundle MPolyfold EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-- **An orientation of `f` over `V` with values in the sets `D x`**, which does not depend on the element of `D x`. -/
structure IsDecoratedOrientation (hX : A.X.PObj.IsTame) (hF : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f) (hsec : A.B.HasScPlusSectionsThrough)
    (V : Set A.Obj) (D : A.Obj → Type v) (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), D y → Orx f hF.2 y hy) : Prop where
  isOpen : IsOpen V
  saturated : A.X.IsSaturated V
  nonempty : ∀ x ∈ V, Nonempty (D x)
  /-- (a): `o` is carried by the morphisms. -/
  natural : ∀ φ : A.Mor, A.X.src φ ∈ V → ∀ (hs : A.X.src φ ∈ A.X.PObj.smoothSet) (hs' : A.X.tgt φ ∈ A.X.PObj.smoothSet) (d : D (A.X.src φ)), ∃ d' : D (A.X.tgt φ), A.E.orMor hF hsec φ rfl rfl hs hs' (o _ hs d) = o _ hs' d'
  /-- (b): `o` is continuous along local choices of elements of `D`. -/
  continuous : ∀ x ∈ V, ∃ N : Set A.Obj, x ∈ N ∧ N ⊆ V ∧ ∃ (d : ∀ y ∈ N, D y) (o' : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy),
    (∀ y (hyN : y ∈ N) hy, o' y hy = o y hy (d y hyN)) ∧ (orLocalTransportLoc hX hft).IsContOn N fun y hy => orxLocEquiv hft hsec y hy (o' y hy)
  /-- (c): `o(x, d)` does not depend on `d`. -/
  indep : ∀ x ∈ V, ∀ (hx : x ∈ A.X.PObj.smoothSet) (d d' : D x), o x hx d = o x hx d'

variable {hX : A.X.PObj.IsTame} {hF : A.E.IsScFredholmSectionFunctor f} {hft : A.B.IsScFredholmSectionTame f} {hsec : A.B.HasScPlusSectionsThrough}
  {V : Set A.Obj} {D : A.Obj → Type v} {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), D y → Orx f hF.2 y hy}

/-- **The orientation over `V` given by an orientation with values in `D`**: every family with the values `o(x, d)` at the points of `V` is one. -/
theorem IsDecoratedOrientation.isOrientationOver (h : IsDecoratedOrientation hX hF hft hsec V D o) {o₁ : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy}
    (h1 : ∀ x ∈ V, ∀ hx, ∃ d : D x, o₁ x hx = o x hx d) : IsOrientationOver hX hF hft hsec V o₁ := by
  have h2 : ∀ x ∈ V, ∀ hx, ∀ d : D x, o₁ x hx = o x hx d := fun x hxV hx d => by
    obtain ⟨d', h3⟩ := h1 x hxV hx
    rw [h3, h.indep x hxV hx d' d]
  refine ⟨h.saturated, LocalTransport.isContOn_of_local h.isOpen fun x hx _ => ?_, fun φ hφ hs hs' => ?_⟩
  · obtain ⟨N, hxN, hNV, d, o', h3, h4⟩ := h.continuous x hx
    exact ⟨N, hxN, h4.congr fun y hy hys => by rw [h3 y hy hys, h2 y (hNV hy) hys]⟩
  · obtain ⟨d⟩ := h.nonempty _ hφ
    obtain ⟨d', h3⟩ := h.natural φ hφ hs hs' d
    rw [h2 _ hφ hs d, h3, h2 _ (A.X.isSaturated_iff.1 h.saturated φ hφ) hs' d']

/-- There is such a family, and its values at the points of `V` are determined by `o`. -/
theorem IsDecoratedOrientation.exists_isOrientationOver (h : IsDecoratedOrientation hX hF hft hsec V D o) :
    ∃ o₁ : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy, IsOrientationOver hX hF hft hsec V o₁ ∧ ∀ x ∈ V, ∀ hx (d : D x), o₁ x hx = o x hx d := by
  obtain ⟨o₁, h1⟩ := exists_extension (hF := hF) (hft := hft) (hsec := hsec) (V := V) fun y hy hyV => o y hy (h.nonempty y hyV).some
  exact ⟨o₁, h.isOrientationOver fun x hx hxs => ⟨_, h1 x hx hxs⟩, fun x hx hxs d => by rw [h1 x hx hxs]; exact h.indep x hx hxs _ _⟩

end Polyfold.SBLocalization

/-! ## The solutions of index one -/

open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

namespace SFT

open EpGroupoid StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {a : BClass H}

set_option maxHeartbeats 1000000 in
/-- **Stokes' theorem from an orientation with values in the decorations.** Let `V` be the part of index one of the class `a` over `𝒰`, and `o(x, d)` an orientation of `∂̄_J̃` over `V` with values in sets `D x`. Then there is a family `T` of orientations of the solutions, the canonical orientation of Theorem 15.4.1
for the family `x ↦ o(x, d)`, with which `1_V Θ` is a compact oriented tame branched ep⁺-subgroupoid of dimension one, and the sum over its boundary points is zero. -/
theorem ConsistentPerturbation.stokes_of_decorated (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
    {D : R.S.A.Obj → Type v} {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), D y → Orx R.F hF.2 y hy} (ho : IsDecoratedOrientation (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a 1) D o) :
    let V := indexClassPart R 𝒰 a 1
    ∃ o₁ : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy, (∀ x ∈ V, ∀ hx (d : D x), o₁ x hx = o x hx d) ∧
      let T := extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o₁)
      ∃ (h1 : R.S.A.X.IsBranchedEpSubgroupoid (V.indicator (modelTheta R Λ))) (h2 : R.S.A.X.IsCompactBranched (V.indicator (modelTheta R Λ))) (h3 : R.S.A.X.IsOrientation (V.indicator (modelTheta R Λ)) T)
        (h4 : ∀ x ∈ EpGroupoid.supp (V.indicator (modelTheta R Λ)), ∃ C : R.S.A.X.OrientedTameStructure (0 + 1) (V.indicator (modelTheta R Λ)) x, C.Represents T),
        R.S.A.baseEP.boundaryBranchedMeasureDim1 h1 h2 h3 h4 (R.S.A.baseEP.constFormInfty 1) univ = 0 := by
  obtain ⟨o₁, h1, h2⟩ := ho.exists_isOrientationOver
  exact ⟨o₁, h2, h.stokes_of_orientation hR h1⟩

end SFT

/-! ## An example -/

namespace Polyfold

open EpGroupoid StrongBundleEquivalenceExamples HalfSpaceBundle

/-- **Example**: the half circle in the half plane, over the complement of the origin, with sets `D x` of two elements. At the origin the two values are different, so over all of the half plane the condition does not hold. -/
theorem exists_isDecoratedOrientation : ∃ (V : Set (halfSEP 1 1).Obj) (hX : (halfSEP 1 1).X.PObj.IsTame) (hF : (halfSEP 1 1).E.IsScFredholmSectionFunctor halfDiscSection)
    (hft : (halfSEP 1 1).B.IsScFredholmSectionTame halfDiscSection) (hsec : (halfSEP 1 1).B.HasScPlusSectionsThrough) (o : ∀ y (hy : y ∈ (halfSEP 1 1).X.PObj.smoothSet), Bool → Orx halfDiscSection hF.2 y hy),
    V.Nonempty ∧ IsDecoratedOrientation hX hF hft hsec V (fun _ => Bool) o ∧ ¬ IsDecoratedOrientation hX hF hft hsec univ (fun _ => Bool) o := by
  classical
  obtain ⟨V, hX, hF, hft, hsec, o, hV, ho, -, x, hx, -⟩ := exists_theorem_15_4_1_over
  obtain ⟨x₀, hx₀⟩ := (ne_univ_iff_exists_notMem V).1 hV
  have hs₀ : x₀ ∈ (halfSEP 1 1).X.PObj.smoothSet := (smoothSet_eq_univ (m := 1)).symm ▸ mem_univ x₀
  obtain ⟨o₁, o₂, hne, -⟩ := exists_two_orxLoc hft hs₀
  let c : Bool → ∀ y (hy : y ∈ (halfSEP 1 1).X.PObj.smoothSet), Orx halfDiscSection hF.2 y hy := fun b y hy => (orxLocEquiv hft hsec y hy).symm (if b then (exists_two_orxLoc hft hy).choose else (exists_two_orxLoc hft hy).choose_spec.choose)
  have hc : c true x₀ hs₀ ≠ c false x₀ hs₀ := fun h => (exists_two_orxLoc hft hs₀).choose_spec.choose_spec.1 ((orxLocEquiv hft hsec x₀ hs₀).symm.injective h)
  refine ⟨V, hX, hF, hft, hsec, fun y hy b => if y ∈ V then o y hy else c b y hy, ⟨x, hx⟩, ⟨ho.isOpen, ho.saturated, fun _ _ => ⟨true⟩, fun φ hφ hs hs' d => ⟨d, ?_⟩, fun y hy => ⟨V, hy, subset_rfl, fun _ _ => true, o, fun z hz hzs => (if_pos hz).symm, ho.isContOn⟩, fun y hy hys d d' => ?_⟩, fun h => ?_⟩
  · rw [if_pos hφ, if_pos ((halfSEP 1 1).X.isSaturated_iff.1 ho.saturated φ hφ)]
    exact ho.invariant φ hφ hs hs'
  · rw [if_pos hy, if_pos hy]
  · have h1 := h.indep x₀ (mem_univ _) hs₀ true false
    rw [if_neg hx₀, if_neg hx₀] at h1
    exact hc h1

end Polyfold

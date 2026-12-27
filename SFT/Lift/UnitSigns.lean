import SFT.Lift.SignedBoundary

/-!
# The signs of the operators at the solutions of index zero and one are `±1`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.8 and 6.2.1.

* `MPolyfold.isBoundaryAdmissible_of_degIndex`: at a point `y` with `d(y) = 1` a line of tangent vectors which is transversal to `T^R_y` contains an inward vector;
* `SBLocalization.linOr_dim`: the oriented kernel of an operator `L ∈ Lin(f, x)` which is onto has the dimension `ind(f, x)`;
* **`SBLocalization.isoSign_eq_one_or`**, **`SBLocalization.outSign_eq_one_or`**: the signs are `1` or `-1`;
* **`SFT.ConsistentPerturbation.isoSign_unit`**, **`SFT.ConsistentPerturbation.outSign_unit`**: this holds for the operators of the linearization at a solution without an interface with `ind D = 1`, and at a solution with one interface and `ind D = 2`.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

namespace MPolyfold

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

/-- **At a point with `d(y) = 1` an oriented tangent set of reduced codimension one contains an inward vector outside `T^R_y`.** -/
theorem isBoundaryAdmissible_of_degIndex {y : X} (hd : P.degIndex y = 1) {g : OrTangent P} (hO : P.IsOrientedAt y g) (hcod : P.HasReducedCodim y 1 g) : P.IsBoundaryAdmissible y g := by
  refine ⟨hcod, ?_⟩
  obtain ⟨φ, hφ, hy, hdφ⟩ := P.exists_isChart_degIndex_eq y
  obtain ⟨n, W, T, hT⟩ := φ.model.isPartialQuadrant
  let c : P.PresentedChart y := ⟨φ, hφ, hy, n, W, T, hT⟩
  have hnot : ¬ c.vec '' g.carrier ⊆ c.red := fun h => by
    have := hcod c
    rw [quotDim_eq_zero_of_le (Submodule.span_le.2 h)] at this
    exact zero_ne_one this
  obtain ⟨_, ⟨α, hα, rfl⟩, hαr⟩ := not_subset.1 hnot
  -- one coordinate of the quadrant vanishes at the point
  have h1 : degIndexWith T (φ y) = 1 := by
    rw [← degIndex_eq T hT (φ.model.O_subset_C (φ.mapsTo_model y hy)), ← hd, hdφ]
    rfl
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, (T 0 (φ y)).1 j = 0 ↔ j = i := by
    have h0 : (Finset.univ.filter fun i => (T 0 (φ y)).1 i = 0).card = 1 := h1
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h0
    exact ⟨i, fun j => by simpa using Finset.ext_iff.1 hi j⟩
  have h2 : ∀ v : φ.model.E 0, v ∈ c.cone ↔ 0 ≤ (T 0 v).1 i := fun v => ⟨fun h => h i ((hi i).2 rfl), fun h j hj => (hi j).1 hj ▸ h⟩
  by_cases h3 : 0 ≤ (T 0 (c.vec α)).1 i
  · exact ⟨α, hα, (isInwardVec_iff c (hO.1 α hα)).2 ((h2 _).2 h3), fun h => hαr ((isReducedVec_iff c (hO.1 α hα)).1 h)⟩
  · obtain ⟨d, L, O⟩ := g
    obtain ⟨N, hN, -⟩ := hO.chartData c
    have h4 : -c.vec α ∈ N := N.neg_mem (SetLike.mem_coe.1 (by rw [hN]; exact ⟨α, hα, rfl⟩))
    obtain ⟨β, hβ, h5⟩ : -c.vec α ∈ chartVec c.isChart '' L := by rw [← hN]; exact h4
    have h6 : c.vec β = -c.vec α := h5
    refine ⟨β, hβ, (isInwardVec_iff c (hO.1 β hβ)).2 ((h2 _).2 ?_), fun h => hαr ?_⟩
    · rw [h6, map_neg]
      exact neg_nonneg.2 (not_le.1 h3).le
    · have h7 := (isReducedVec_iff c (hO.1 β hβ)).1 h
      rw [h6] at h7
      exact neg_mem_iff.1 h7

end MPolyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}}

/-- **The oriented kernel of an operator which is onto has the dimension `ind(f, x)`.** -/
theorem linOr_dim (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys) {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)}
    {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (h : Reads p L S) (hL : Surjective L) {n : ℕ} (hn : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) n) : (linOr hf hys o L).dim = n := by
  have h1 := h.surjective hL
  obtain ⟨h2, h3⟩ := p.fredholmIndex_of_mem_linSet hf hn hS
  rw [linOr_eq hf hys o p hS h, linOrTangent, dif_pos h1]
  change finrank ℝ ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) = n
  have h4 : finrank ℝ ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) = finrank ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) :=
    (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm
  have h5 := finrank_ker_eq_fredholmIndex_of_surjective h2 h1
  rw [h4]
  exact_mod_cast h5.trans h3

/-- An operator which is onto on `T^R_xX` is onto. -/
theorem surjective_of_reduced (hred : ∀ (φ : MChart A.Obj) (hφ : A.X.PObj.IsChart φ) (hx : A.X.PObj.levelVal 1 x ∈ φ.source) (k : ℕ) (V : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin k → ℝ)).prod V)),
      φ.model.C = T 0 ⁻¹' quadrant k V 0 → Surjective (L.domRestrict (reducedTangentFiber hφ hx T))) : Surjective L := fun w => by
  obtain ⟨c⟩ := A.X.PObj.nonempty_presentedChart (A.X.PObj.levelVal 1 x)
  obtain ⟨b, hb⟩ := hred c.φ c.isChart c.mem_source c.n c.W c.T c.hT w
  exact ⟨b.1, hb⟩

/-- **The sign of an operator which is onto is `±1` for `ind(f, x) = 0`.** -/
theorem isoSign_eq_one_or (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys) {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)}
    {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (h : Reads p L S) (hL : Surjective L) (hn : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) 0) : isoSign hf hys o L = 1 ∨ isoSign hf hys o L = -1 := by
  classical
  unfold isoSign zeroSign
  rw [if_pos ⟨linOr_dim hf hys o hS h hL (n := 0) hn, by rw [linOr_carrier hf hys o hS h hL]; exact ⟨_, 0, Submodule.zero_mem _, rfl⟩⟩]
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

/-- **The boundary sign of an operator which is onto on `T^R_xX` is `±1` for `ind(f, x) = 1` and `d(x) = 1`.** -/
theorem outSign_eq_one_or (hf : A.B.IsScFredholmSection f) (hsec : A.B.HasScPlusSectionsThrough) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
    {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (h : Reads p L S) (hL : Surjective L)
    (hcod : A.X.PObj.HasReducedCodim (A.X.PObj.levelVal 1 x) 1 (linOr hf hys o L)) (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1) (hn : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) 1) :
    outSign hf hys o L = 1 ∨ outSign hf hys o L = -1 := by
  have h1 := linOr_dim hf hys o hS h hL (n := 1) hn
  refine bdSign_eq_one_or_neg_one h1 (isBoundaryAdmissible_of_degIndex hd ((isOrientedAt_linOr hf hys hsec o L).resolve_right fun e => ?_) hcod)
  rw [e] at h1
  exact zero_ne_one h1

/-- The operators of the linearization at a point in general position: they are read in a chart, are onto, and the reduced codimension of the kernel is the degeneracy index. -/
theorem exists_reads_of_reduced (hX : A.X.PObj.IsTame) {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x)))
    (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet)
    (hred : ∀ (φ : MChart A.Obj) (hφ : A.X.PObj.IsChart φ) (hx : A.X.PObj.levelVal 1 x ∈ φ.source) (k : ℕ) (V : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin k → ℝ)).prod V)),
      φ.model.C = T 0 ⁻¹' quadrant k V 0 → Surjective (L.domRestrict (reducedTangentFiber hφ hx T)))
    (hL : L ∈ (linearization f Λ x).support) (o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hys) :
    ∃ (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) (S : ↥p.T →L[ℝ] ↥p.K), S ∈ p.linSet f ∧ Reads p L S ∧ Surjective L ∧
      ∀ ℓ, A.X.PObj.HasReducedCodim (A.X.PObj.levelVal 1 x) ℓ (linOr hF.2 hys o L) ↔ A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = ℓ := by
  obtain ⟨K⟩ := hK
  obtain ⟨p, S, hS, hLS⟩ := exists_reads_of_mem_support hF hsec K K.mem_U hys hL
  exact ⟨p, S, hS, hLS, surjective_of_reduced hred, hasReducedCodim_linOr_iff hX hF.2 hys o hS hLS hred⟩

/-- **The signs of the operators at a point in general position**: `±1` for the index zero, and `±1` for the boundary sign for the index one and `d(x) = 1`. -/
theorem signs_of_isReducedOnto (hX : A.X.PObj.IsTame) {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x)))
    (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hgp : IsInGeneralPositionAt f Λ (A.X.PObj.levelVal 1 x)) (hL : L ∈ (linearization f Λ x).support) (o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hys) :
    (A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) 0 → isoSign hF.2 hys o L = 1 ∨ isoSign hF.2 hys o L = -1) ∧
      (A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) 1 → A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1 → outSign hF.2 hys o L = 1 ∨ outSign hF.2 hys o L = -1) := by
  obtain ⟨h2, h3⟩ := hgp
  rw [show A.X.PObj.levelMk 1 (A.X.PObj.levelVal 1 x) h2 = x from A.X.PObj.levelVal_injective 1 (A.X.PObj.levelVal_levelMk 1 _ h2)] at h3
  obtain ⟨p, S, hS, hLS, h4, h5⟩ := exists_reads_of_reduced hX hF hsec hK hys (h3 L hL) hL o
  exact ⟨fun hi => isoSign_eq_one_or hF.2 hys o hS hLS h4 hi, fun hi hd => outSign_eq_one_or hF.2 hsec hys o hS hLS h4 ((h5 1).2 hd) hd hi⟩

end SBLocalization

end Polyfold

namespace SFT

open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle Building SFT.Perturbation Linearization15

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F)
  (hsec : R.S.A.B.HasScPlusSectionsThrough) {x : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ}
include h hR hft hsec

omit h hR hft hsec in
/-- An object over a solution lies in the part of its class. -/
theorem mem_classPart_of_solution {y : R.S.A.Obj} (hα : IsSolutionFor 𝒰 Λ α) (hy : R.g y = buildingClass δ α) : y ∈ classPart R 𝒰 α.cls :=
  ⟨show R.g y ∈ 𝒰 from hy ▸ hα.1, (α, none), hy.symm, rfl⟩

omit h hft hsec in
include hF in
/-- The value of `Λ` at an object over a solution is positive. -/
theorem pos_of_solution {y : R.S.A.Obj} (hα : IsSolutionFor 𝒰 Λ α) (hy : R.g y = buildingClass δ α) : 0 < pullΛ R Λ (R.F y) := by
  rw [pullΛ_section hR hF.1.1.1 Λ hy]
  exact hα.2

/-- **The signs at the solutions with `ind D = 1` are `±1`.** -/
theorem isoSign_unit (hα : IsSolutionFor 𝒰 Λ α) (hi : HasInd R α 1) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (o : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys)
    {L : Op R x} (hL : L ∈ branchOps R Λ x) : isoSign hF.2 hys o L = 1 ∨ isoSign hF.2 hys o L = -1 := by
  have h2 := h.isIndexAt_of_hasInd hR hF hα hi hx
  norm_num at h2
  have h3 := mem_classPart_of_solution (R := R) hα hx
  have h4 := pos_of_solution hR hF hα hx
  exact (signs_of_isReducedOnto (isTame_rep R) hF hsec (h.nonempty_kernelBranching hF hft h3 h4) hys (h.generalPos_classPart h3 h4) hL o).1 h2

/-- **The boundary signs at the solutions with `ind D = 2` and one interface are `±1`.** -/
theorem outSign_unit (hα : IsSolutionFor 𝒰 Λ α) (hi : HasInd R α 2) (ht : α.data.top = 1) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
    (o : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys) {L : Op R x} (hL : L ∈ branchOps R Λ x) : outSign hF.2 hys o L = 1 ∨ outSign hF.2 hys o L = -1 := by
  have h2 := h.isIndexAt_of_hasInd hR hF hα hi hx
  norm_num at h2
  have h3 := mem_classPart_of_solution (R := R) hα hx
  have h4 := pos_of_solution hR hF hα hx
  exact (signs_of_isReducedOnto (isTame_rep R) hF hsec (h.nonempty_kernelBranching hF hft h3 h4) hys (h.generalPos_classPart h3 h4) hL o).2 h2 ((degIndex_eq_top hx).trans ht)

end ConsistentPerturbation

end SFT

import Polyfold.Chapter15.RestrictedClassCollar
import Polyfold.Chapter15.RestrictedClassWitness

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 15.3.9 (p. 694)
with Definition 12.4.3 (reflexive local compactness): the class of all sc⁺-multisections in
the extension theorem for a class.

# The class of all sc⁺-multisections

* `scPlusGermClass A`: `Λ` has a local section structure near `x` (Definition 13.2.1), the
  functions are the germs of sc-smooth functions;
* `hasCutoffs_scPlusGermClass`: cut-off functions exist (§12.3);
* `hasFamilies_scPlusGermClass`: the atomic families of the proof of Theorem 15.3.7 are families
  off any closed saturated set `Z`;
* **`exists_extension_generalPosition_scPlus`**: hence the extension theorem for sc⁺-multisections;
* **`exists_extension_hypotheses_halfSEP`**: on the half-disc example (`H × ℝ → H`,
  `f(a, y) = a² + y² − 1`, `Z = ∂H`) all hypotheses hold, `∂H ≠ ∅`, the fibres are non-zero and
  there are solutions in `∂H`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace Polyfold

universe u

namespace SBLocalization

open StrongBundle MPolyfold

/-- **The class of all sc⁺-multisections** (Definition 13.2.1), given by germs. -/
def scPlusGermClass (A : SEP.{u}) : MultisectionGermClass A where
  mem Λ x := HasRepNear Λ x
  fn β x := ∃ β' : A.Obj → ℝ, A.X.PObj.IsScSmoothMap realPolyfold β' ∧
    ∃ O : Set A.Obj, IsOpen O ∧ x ∈ O ∧ EqOn β β' O
  congr _ _ _ h he := h.congr he
  hasRepNear _ _ h := h
  zero x := (isScPlusMultisection_zeroMultisection A).hasRepNear x
  add := by
    rintro Λ Λ' x ⟨O, k, s, σ, hO, hx, h⟩ ⟨O', k', s', σ', hO', hx', h'⟩
    have hOO := hO.inter hO'
    exact ⟨O ∩ O', _, _, _, hOO, ⟨hx, hx'⟩, isLocalRepOn_multisectionAdd hOO
      (fun a => isSection_extendZero O (s a)) (fun i => isSection_extendZero O' (s' i))
      (h.extendZero.mono hOO inter_subset_left) (h'.extendZero.mono hOO inter_subset_right)⟩
  smul := by
    rintro β Λ x ⟨β', hβ', O', hO', hx', he⟩ ⟨O, k, s, σ, hO, hx, h⟩
    have h' := h.extendZero
    have hs : ∀ i, IsSection A.P (extendZero O (s i)) := fun i => isSection_extendZero _ _
    refine HasRepNear.congr (Λ := multisectionSmulFun β' Λ)
      ⟨O, k, fun i => Polyfold.sectionSmul A.P β' (extendZero O (s i)), σ, hO, hx, h.1,
        fun i => (h'.2.1 i).sectionSmul hO (hs i) hβ', h.2.2.1, fun w hw =>
          multisectionSmul_eq_sum_of_isLocalRepOn h' hs (β' (A.P w)) hw⟩
      ⟨O', hO', hx', fun w hw => multisectionSmulFun_congr (he hw) fun _ _ => rfl⟩

variable {A : SEP.{u}}

/-- An sc⁺-multisection is of this class over every set. -/
theorem IsScPlusMultisection.isOver {Λ : A.W → ℚ≥0} (h : IsScPlusMultisection A Λ)
    (V : Set A.Obj) : (scPlusGermClass A).IsOver V Λ :=
  ⟨h.1.isWFunctorOn V, fun x _ => h.hasRepNear x⟩

/-- **The class of all sc⁺-multisections has cut-off functions** (§12.3). -/
theorem hasCutoffs_scPlusGermClass (hbump : A.X.PObj.AdmitsBumpFunctions) :
    (scPlusGermClass A).HasCutoffs := by
  intro C D₀ D₁ hCs hC hD₀s hD₀ hD₁s hD₁ hD
  have hCcl := isClosed_of_isCompact_image_π hCs hC
  obtain ⟨ψ, hψ, hψφ, hψ01, hψV, Q, hQ, -, hCQ, -, hψ1⟩ :=
    exists_cutoff_functor hbump (V := D₀ᶜ) (C := C ∩ D₁) hD₀.isOpen_compl
      (EpGroupoid.isSaturated_compl _ hD₀s)
      (isCompact_image_π_of_subset hC (hCcl.inter hD₁) (EpGroupoid.isSaturated_inter hCs hD₁s)
        inter_subset_left) fun x hx h => disjoint_left.1 hD h hx.2
  exact ⟨univ, ψ, isOpen_univ, A.X.isSaturated_univ, subset_univ _, fun φ _ => hψφ φ,
    fun x _ => ⟨ψ, hψ, univ, isOpen_univ, mem_univ x, fun _ _ => rfl⟩, fun x _ => hψ01 x,
    ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl, fun x hx h => hψV h hx.2,
      fun x hx => image_eq_zero_of_notMem_tsupport hx.1⟩, Q, hQ, hCQ, fun x hx => hψ1 x hx.1⟩

/-- **The class of all sc⁺-multisections has parameter families off every closed saturated `Z`**:
the atomic families of the proof of Theorem 15.3.7, pp. 694–696. -/
theorem hasFamilies_scPlusGermClass (hX : A.X.IsTame) (hbump : A.X.PObj.AdmitsBumpFunctions)
    {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f)
    (hft : A.B.IsScFredholmSectionTame f) {N : A.B.One → ℝ} (hN : A.B.IsAuxNorm N)
    {Z : Set A.Obj} (hZ : IsClosed Z) (hZs : A.X.IsSaturated Z) :
    (scPlusGermClass A).HasFamilies f Z := by
  intro V Λ C hV hVs hΛ _ hC hCV x hxC hxZ hpos
  have hsec : IsSection A.P f := hft.isScSmooth.1
  obtain ⟨ψ, hψ, hψφ, -, hψV, Q, hQo, -, hCQ, -, hψ1⟩ :=
    exists_cutoff_functor hbump hV hVs hC hCV
  set Λ₀ := multisectionSmulFun ψ Λ with hΛ₀def
  have hΛ₀ : IsScPlusMultisection A Λ₀ :=
    isScPlusMultisection_cutoff hVs hΛ.1 hΛ.2 hψ hψφ hψV
  have hΛ₀Q : ∀ w, A.P w ∈ Q → Λ₀ w = Λ w := fun w hw => by
    rw [hΛ₀def]
    unfold multisectionSmulFun
    rw [hψ1 _ hw, multisectionSmul_one]
  set y₀ := A.X.PObj.levelVal 1 x with hy₀
  have hxQ : y₀ ∈ Q := hCQ hxC
  have hpos₀ : 0 < Λ₀ (f y₀) := by rw [hΛ₀Q _ (by rw [hsec]; exact hxQ)]; exact hpos
  have hW₁ : IsOpen (V ∩ Zᶜ) := hV.inter hZ.isOpen_compl
  obtain ⟨R, V', hprop, hRU, hVo, hxV, hVinv, hVcl⟩ := exists_atomicNbhd y₀ hW₁ ⟨hCV hxC, hxZ⟩
  obtain ⟨ℓ, s, hs, hsV, -, W, -, hxW, hW⟩ :=
    hasLocalParamSeedsRel hX hbump hf hft hΛ₀ hN y₀ hpos₀ V' hVo hxV 1 one_pos
  let S : SeedData A := ⟨y₀, R, hprop, V', hVo, hxV, hVinv, hVcl, ℓ, s, hs, hsV⟩
  have hUsat : A.X.saturation S.R.U ⊆ V ∩ Zᶜ :=
    EpGroupoid.saturation_subset_of_isSaturated (X := A.X)
      (EpGroupoid.isSaturated_inter hVs (EpGroupoid.isSaturated_compl _ hZs)) hRU
  have hxQ' : y₀ ∈ ⋂ k, S.R.U ∩ S.R.Φ k ⁻¹' W :=
    mem_iInter.2 fun k => ⟨S.R.mem_U, by rw [mem_preimage, S.R.Φ_self]; exact hxW⟩
  refine ⟨V, S.ℓ, S.Λ, hV, hVs, hCV, Subset.rfl,
    fun t => (S.isScPlusMultisection_Λ t).isOver V, fun y _ => S.isLinearFamily y, fun t => ?_,
    (S.isParamOntoAtRel hf hΛ₀ hW x hxQ' hpos₀).congr hf (hΛ₀.hasRepNear _)
      (EqNear.symm ⟨Q, hQo, hxQ, hΛ₀Q⟩) ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ => rfl⟩⟩
  exact disjoint_left.2 fun z hz hzZ => (hUsat (S.domSupp_Λ_subset t hz)).2 hzZ.2

/-- **The extension theorem for sc⁺-multisections** (Theorem 15.3.9 from a neighbourhood `V₀` of the
solutions in `∂X`, with Definition 12.4.3 in place of a pair `(N, U)` which controls compactness,
and without structurability): `exists_extension_generalPosition` for `scPlusGermClass A` and
`Z = ∂X`. -/
theorem exists_extension_generalPosition_scPlus (hX : A.X.IsTame)
    (hbump : A.X.PObj.AdmitsBumpFunctions) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    (hS : A.E.HasCompactSolutionSetEp f) (hlc : A.E.HasReflexiveLocalCompactnessEp f)
    {N : A.B.One → ℝ} (hN : A.E.IsReflexiveAuxNorm N) {V₀ : Set A.Obj} (hV₀ : IsOpen V₀)
    (hV₀s : A.X.IsSaturated V₀) {Λ : A.W → ℚ≥0} (hΛ : (scPlusGermClass A).IsOver V₀ Λ)
    (hSV : solutionSet A.P f ∩ A.X.PObj.boundary ⊆ V₀)
    (hB : IsCompact (A.X.π '' (scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ A.X.PObj.boundary)))
    (hgp : ∀ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x ∈ V₀ ∩ A.X.PObj.boundary →
      0 < Λ (f (A.X.PObj.levelVal 1 x)) → IsReducedOntoAtPt f Λ x) :
    ∃ (U W : Set A.Obj) (Λ' : A.W → ℚ≥0), IsOpen U ∧ A.X.IsSaturated U ∧
      solutionSet A.P f ⊆ U ∧ IsOpen W ∧ A.X.IsSaturated W ∧ W ⊆ V₀ ∧
      U ∩ A.X.PObj.boundary ⊆ W ∧ IsScPlusMultisection A Λ' ∧
      (∀ w, A.P w ∈ U ∩ W → Λ' w = Λ w) ∧
      IsCompact (A.X.π '' (scaledSol f (Icc 0 1) Λ' ∩ U)) ∧
      ∀ x ∈ U, 0 < Λ' (f x) → IsInGeneralPositionAt f Λ' x := by
  obtain ⟨U, W, Λ', h1, h2, -, h3, -, h4, h5, h6, h7, h8, -, h9, h10, -, h11⟩ :=
    exists_extension_generalPosition (scPlusGermClass A) hX hbump hf hft hS hlc hN
      A.X.PObj.isClosed_boundary isSaturated_boundary (hasCutoffs_scPlusGermClass hbump)
      (hasFamilies_scPlusGermClass hX hbump hf hft hN.toStrong.toIsAuxNorm
        A.X.PObj.isClosed_boundary isSaturated_boundary)
      hV₀ hV₀s hΛ hSV hB hgp isOpen_univ A.X.isSaturated_univ (subset_univ _) (subset_univ _)
  exact ⟨U, W, Λ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end SBLocalization

namespace HalfSpaceBundle

open SBLocalization StrongBundle MPolyfold

/-- Every section of `H × ℝ → H` has the reflexive local compactness property (Definition 12.4.3):
`H` is locally compact. -/
theorem hasReflexiveLocalCompactnessEp_halfSEP (f : (halfSEP 1 1).Obj → (halfSEP 1 1).W) :
    (halfSEP 1 1).E.HasReflexiveLocalCompactnessEp f := by
  intro N _ x
  have hemb : IsClosedEmbedding ((↑) : H 1 → (halfSpaceSc 1) 0) :=
    (quadrant_isClosed 1 (rnSc 1) 0).isClosedEmbedding_subtypeVal
  set K : Set (H 1) := ((↑) : H 1 → (halfSpaceSc 1) 0) ⁻¹' Metric.closedBall (x : H 1).1 1
  have hK : IsCompact K := hemb.isCompact_preimage
    (isCompact_closedBall (α := (Fin 1 → ℝ) × (Fin 1 → ℝ)) (x : H 1).1 1)
  refine ⟨((↑) : H 1 → (halfSpaceSc 1) 0) ⁻¹' Metric.ball (x : H 1).1 1,
    Metric.isOpen_ball.preimage hemb.continuous, Metric.mem_ball_self one_pos, ?_⟩
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy => Metric.ball_subset_closedBall hy.1) hK.isClosed)

theorem hasReflexiveFibers_halfSEP : (halfSEP 1 1).B.HasReflexiveFibers :=
  StrongBundle.hasReflexiveFibers_of_atlas fun c hc => by
    obtain ⟨a, rfl⟩ := hc
    exact isReflexive_of_finiteDimensional (F := Fin 1 → ℝ)

/-- **All hypotheses of `exists_extension_generalPosition` on the half-disc example**, for the
class of all sc⁺-multisections, `Z = ∂H`, `V₀ = H` and `Λ` the multisection of the zero section; `f`
has zeros in `∂H` and the fibres are non-zero. -/
theorem exists_extension_hypotheses_halfSEP :
    (∃ x ∈ (halfSEP 1 1).X.PObj.boundary, 0 < zeroMultisection (halfSEP 1 1) (halfDiscSection x)) ∧
    (∀ y : (halfSEP 1 1).Obj, Nontrivial ((halfSEP 1 1).P ⁻¹' {y})) ∧
    (halfSEP 1 1).X.IsTame ∧ (halfSEP 1 1).X.PObj.AdmitsBumpFunctions ∧
    (halfSEP 1 1).E.IsScFredholmSectionFunctor halfDiscSection ∧
    (halfSEP 1 1).B.IsScFredholmSectionTame halfDiscSection ∧
    (halfSEP 1 1).E.HasCompactSolutionSetEp halfDiscSection ∧
    (halfSEP 1 1).E.HasReflexiveLocalCompactnessEp halfDiscSection ∧
    (∃ N, (halfSEP 1 1).E.IsReflexiveAuxNorm N) ∧
    IsClosed (halfSEP 1 1).X.PObj.boundary ∧
    (halfSEP 1 1).X.IsSaturated (halfSEP 1 1).X.PObj.boundary ∧
    (scPlusGermClass (halfSEP 1 1)).HasCutoffs ∧
    (scPlusGermClass (halfSEP 1 1)).HasFamilies halfDiscSection (halfSEP 1 1).X.PObj.boundary ∧
    (scPlusGermClass (halfSEP 1 1)).IsOver univ (zeroMultisection (halfSEP 1 1)) ∧
    IsCompact ((halfSEP 1 1).X.π '' (scaledSol halfDiscSection (Icc 0 1)
      (zeroMultisection (halfSEP 1 1)) ∩ univ ∩ (halfSEP 1 1).X.PObj.boundary)) ∧
    ∀ x : (halfSEP 1 1).X.PObj.Level 1,
      (halfSEP 1 1).X.PObj.levelVal 1 x ∈ univ ∩ (halfSEP 1 1).X.PObj.boundary →
      0 < zeroMultisection (halfSEP 1 1) (halfDiscSection ((halfSEP 1 1).X.PObj.levelVal 1 x)) →
      IsReducedOntoAtPt halfDiscSection (zeroMultisection (halfSEP 1 1)) x := by
  obtain ⟨-, hfib, hsupp, hX, hpara, hPU, hf, hft, hS, -⟩ :=
    theorem_15_3_7_relative_hypotheses_halfSEP
  have hbump := hPU.admitsBumpFunctions
  have hΛ := isScPlusMultisection_zeroMultisection (halfSEP 1 1)
  obtain ⟨N, hN⟩ := (halfSEP 1 1).E.theorem_12_2_11_exists hpara hasReflexiveFibers_halfSEP
  have hZ := (halfSEP 1 1).X.PObj.isClosed_boundary
  have hZs : (halfSEP 1 1).X.IsSaturated (halfSEP 1 1).X.PObj.boundary := isSaturated_boundary
  refine ⟨hsupp, hfib, hX, hbump, hf, hft, hS, hasReflexiveLocalCompactnessEp_halfSEP _,
    ⟨N, hN⟩, hZ, hZs, hasCutoffs_scPlusGermClass hbump,
    hasFamilies_scPlusGermClass hX hbump hf hft hN.toStrong.toIsAuxNorm hZ hZs, hΛ.isOver _, ?_,
    fun x hx => isReducedOntoAtPt_halfDisc x hx.2⟩
  rw [inter_univ]
  exact isCompact_image_π_of_subset hS
    ((isClosed_scaledSol hft isCompact_Icc hΛ).inter hZ)
    (EpGroupoid.isSaturated_inter (isSaturated_scaledSol hf hΛ.1) hZs)
    fun x hx => isZeroAt_of_mem_scaledSol_zero hx.1

end HalfSpaceBundle

end Polyfold

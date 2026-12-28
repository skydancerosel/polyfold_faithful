import SFT.Marked.ValueTransport

/-!
# The integrals over the sheets at the two ends of a morphism

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Lemmas 9.5.7–9.5.11 and Theorem 12.5.3.

* `exists_image_hat_eq`: the supports of two local structures at the ends of a morphism `φ : x → x'` correspond under the local diffeomorphism `φ̂`.
* `exists_sheetSum_mor`: if the derivative of `φ̂` takes the weighted oriented tangent spaces at `x` to those at `x'`, the sums of the integrals over the oriented sheets agree for small saturated sets.
* `exists_nhds_orMor_eq`: orientations which are continuous near `x` and `x'` and correspond under `φ` do so under all morphisms near `φ`.
* **`exists_sheetValue_mor`**: if `φ_* o(x) = o'(x')`, then the integrals over the sheets at `x'` and at `x`, over small sets of solutions, are equal.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace Polyfold.EpGroupoid

section Sheets

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] (X : EpGroupoid Obj Mor)

/-- **The supports of two local structures at the ends of a morphism `φ : x → x'`** correspond under `φ̂`, over small saturated sets `B`, for a function `Θ` which is constant along the morphisms. -/
theorem exists_image_hat_eq {Θ : Obj → ℚ} (hΘ : ∀ ψ, Θ (X.src ψ) = Θ (X.tgt ψ)) {x x' : Obj}
    (C : X.LocalBranchingStructure Θ x) (C' : X.LocalBranchingStructure Θ x') (φ : Mor) (h1 : X.src φ = x) (h2 : X.tgt φ = x') {N : Set Obj} (hN : IsOpen N) (hxN : x' ∈ N) :
    ∃ D ∈ 𝓝 x, ∃ D' ∈ 𝓝 x', ∀ B : Set Obj, (∀ ψ, X.src ψ ∈ B ↔ X.tgt ψ ∈ B) → C.MU ∩ B ⊆ D → C'.MU ∩ B ⊆ D' →
      X.hat φ '' (C.MU ∩ B) = C'.MU ∩ B ∧ ∀ w ∈ C.MU ∩ B, w ∈ (X.sheetAt φ).srcSet ∧ X.hat φ w ∈ N := by
  set S := X.sheetAt φ with hSd
  have hd := X.isScDiffeoOn_hat φ
  have hfx : X.hat φ x = x' := by rw [← h1, X.hat_src, h2]
  have hxS : x ∈ S.srcSet := h1 ▸ X.src_mem_sheetAt φ
  have hxS' : x' ∈ S.tgtSet := h2 ▸ X.tgt_mem_sheetAt φ
  have hf'x : X.src (S.tgtInv x') = x := by
    have h3 := hd.left_inv x hxS
    rwa [hfx] at h3
  refine ⟨S.srcSet ∩ X.hat φ ⁻¹' (N ∩ C'.U), (hd.isScSmoothOn.continuousOn.isOpen_inter_preimage hd.isScSmoothOn.isOpen (hN.inter C'.isOpen_U)).mem_nhds ⟨hxS, by rw [mem_preimage, hfx]; exact ⟨hxN, C'.mem_U⟩⟩,
    S.tgtSet ∩ (fun z => X.src (S.tgtInv z)) ⁻¹' C.U, (hd.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage hd.isScSmoothOn_inv.isOpen C.isOpen_U).mem_nhds ⟨hxS', by rw [mem_preimage, hf'x]; exact C.mem_U⟩, fun B hB hD hD' => ?_⟩
  have hrel : ∀ w ∈ S.srcSet, Θ (X.hat φ w) = Θ w ∧ (X.hat φ w ∈ B ↔ w ∈ B) := fun w hw => by
    have h3 : X.src (S.srcInv w) = w := S.isScDiffeoOn_src.right_inv w hw
    have h5 := hΘ (S.srcInv w)
    have h6 := hB (S.srcInv w)
    rw [h3] at h5 h6
    exact ⟨h5.symm, h6.symm⟩
  refine ⟨?_, fun w hw => ⟨(hD hw).1, (hD hw).2.1⟩⟩
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h3, h4⟩ := hrel w (hD hw).1
    have h5 := hw.1
    rw [LocalBranchingStructure.MU_eq] at h5
    rw [LocalBranchingStructure.MU_eq]
    refine ⟨⟨?_, (hD hw).2.2⟩, h4.2 hw.2⟩
    change 0 < Θ (X.hat φ w)
    rw [h3]; exact h5.1
  · intro hz
    obtain ⟨h3, h4⟩ := hD' hz
    have h5 : X.hat φ (X.src (S.tgtInv z)) = z := hd.right_inv z h3
    have h6 : X.src (S.tgtInv z) ∈ S.srcSet := hd.symm.mapsTo h3
    obtain ⟨h7, h8⟩ := hrel _ h6
    rw [h5] at h7 h8
    have h9 := hz.1
    rw [LocalBranchingStructure.MU_eq] at h9
    refine ⟨_, ⟨?_, h8.1 hz.2⟩, h5⟩
    rw [LocalBranchingStructure.MU_eq]
    refine ⟨?_, h4⟩
    change 0 < Θ _
    rw [← h7]; exact h9.1

variable {X} {S : Set (Set Obj)} {G : SheetNullSets S} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (𝓘 : X.SheetIntegration G Ω) {n : ℕ} {Θ : Obj → ℚ} {x x' : Obj}

open Classical in
/-- **The sums of the integrals at the two ends of a morphism.** -/
theorem exists_sheetSum_mor (hΘ : ∀ ψ, Θ (X.src ψ) = Θ (X.tgt ψ)) (C : X.OrientedTameStructure n Θ x) (C' : X.OrientedTameStructure n Θ x') (hS : ∀ i, C.M i ∈ S) (hS' : ∀ i, C'.M i ∈ S) (φ : Mor) (h1 : X.src φ = x) (h2 : X.tgt φ = x') {N : Set Obj} (hN : IsOpen N) (hxN : x' ∈ N) (η : Ω)
    (hpt : ∀ w ∈ (X.sheetAt φ).srcSet, X.hat φ w ∈ N → (∃ i, w ∈ C.M i) → (∃ j, X.hat φ w ∈ C'.M j) → ∀ F : X.PObj.OrTangent → ℚ,
      (∑ j, if X.hat φ w ∈ C'.M j then C'.σ j * F ((C'.orient j).tangent (X.hat φ w)) else 0) = ∑ i, if w ∈ C.M i then C.σ i * F (((C.orient i).tangent w).map (MPolyfold.tangentMapOn (X.isScDiffeoOn_hat φ).isScSmoothOn)) else 0) :
    ∃ D ∈ 𝓝 x, ∃ D' ∈ 𝓝 x', ∀ B : Set Obj, (∀ ψ, X.src ψ ∈ B ↔ X.tgt ψ ∈ B) → C.IsMeas G B → C.U ∩ B ⊆ D → C'.U ∩ B ⊆ D' → C'.sheetSum 𝓘 η B = C.sheetSum 𝓘 η B := by
  obtain ⟨D, hD, D', hD', h⟩ := X.exists_image_hat_eq hΘ C.toLocalBranchingStructure C'.toLocalBranchingStructure φ h1 h2 hN hxN
  refine ⟨D, hD, D', hD', fun B hB hm hBD hBD' => ?_⟩
  obtain ⟨himg, hA⟩ := h B hB
    (fun w hw => hBD ⟨by have h3 := hw.1; rw [LocalBranchingStructure.MU_eq] at h3; exact h3.2, hw.2⟩)
    (fun w hw => hBD' ⟨by have h3 := hw.1; rw [LocalBranchingStructure.MU_eq] at h3; exact h3.2, hw.2⟩)
  rw [← OrientedTameStructure.sheetSum_MU_inter, ← OrientedTameStructure.sheetSum_MU_inter _ C, ← himg]
  refine OrientedTameStructure.sheetSum_image_of_sum_eq 𝓘 C C' hS hS' (X.isScDiffeoOn_hat φ) (X.isMorTangentOn_hat φ) η (fun w hw => ⟨hw.1, (hA w hw).1⟩) (fun i => (hm i).congr_inter (C.MU_inter_inter _ i).symm) fun w hw F => ?_
  exact hpt w (hA w hw).1 (hA w hw).2 (mem_iUnion.1 hw.1) (mem_iUnion.1 (himg.subset ⟨w, hw, rfl⟩).1) F

end Sheets

end Polyfold.EpGroupoid

namespace SFT

/-- **Orientations which are continuous near `x` and near `x'` and correspond under `φ : x → x'`** correspond under all morphisms near `φ`. -/
theorem exists_nhds_orMor_eq {A : SEP.{u}} {f : A.Obj → A.W} (hX : A.X.PObj.IsTame) (hF : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f) (hsec : A.B.HasScPlusSectionsThrough) {o o' : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy} {V V' : Set A.Obj}
    (ho : (orLocalTransportLoc hX hft).IsContOn V fun y hy => orxLocEquiv hft hsec y hy (o y hy)) (ho' : (orLocalTransportLoc hX hft).IsContOn V' fun y hy => orxLocEquiv hft hsec y hy (o' y hy)) {x x' : A.Obj} (hx : x ∈ V) (hx' : x' ∈ V')
    (φ : A.Mor) (h1 : A.X.src φ = x) (h2 : A.X.tgt φ = x') (hs : x ∈ A.X.PObj.smoothSet) (hs' : x' ∈ A.X.PObj.smoothSet) (he : A.E.orMor hF hsec φ h1 h2 hs hs' (o x hs) = o' x' hs') :
    ∃ N : Set A.Obj, IsOpen N ∧ x' ∈ N ∧ ∀ ψ ∈ (A.X.sheetAt φ).carrier, ∀ {y z : A.Obj} (h3 : A.X.src ψ = y) (h4 : A.X.tgt ψ = z) (hy : y ∈ A.X.PObj.smoothSet) (hz : z ∈ A.X.PObj.smoothSet), z ∈ N → A.E.orMor hF hsec ψ h3 h4 hy hz (o y hy) = o' z hz := by
  obtain ⟨V₁, o₁, hx₁, -, hc₁, hv₁, hτ⟩ := EpStrongBundle.theorem_12_5_3_push_loc A.E hX hF hft φ h1 h2 hs hs' ho hx
  obtain ⟨N, hNo, hxN, hNs, hj⟩ := A.X.PObj.exists_nhds_scJoinedIn (hc₁.1.inter ho'.1) ⟨hx₁, hx'⟩
  refine ⟨N, hNo, hxN, fun ψ hψ y z h3 h4 hy hz hzN => (orxLocEquiv hft hsec z hz).injective ?_⟩
  obtain ⟨γ, hγ, h₀, h₁, hγN⟩ := hj x' hxN z hzN hs' hz
  have e1 := hc₁.2 γ hγ (fun t _ => (hγN _).1) h₀ h₁ hs' hz
  have e2 := ho'.2 γ hγ (fun t _ => (hγN _).2) h₀ h₁ hs' hz
  have e3 : o₁ x' hs' = orxLocEquiv hft hsec x' hs' (o' x' hs') := by rw [hv₁, ← he, EpStrongBundle.orxLocEquiv_orMor_apply]
  have e4 := (hτ ψ hψ h3 h4 hy hz (hNs hzN).1).2
  have e5 := EpStrongBundle.orxLocEquiv_orMor_apply A.E hF hft hsec ψ h3 h4 hy hz (o y hy)
  exact (e5.trans e4.symm).trans (e1.symm.trans ((congrArg _ e3).trans e2))

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) {a : BClass H} {m : ℕ} {o o' : PtOrientation R hn hR} {V V' W : Set R.S.A.Obj}

theorem indicator_modelTheta_mor (hWs : R.S.A.X.IsSaturated W) (ψ : R.S.A.Mor) : W.indicator (modelTheta R Λ) (R.S.A.X.src ψ) = W.indicator (modelTheta R Λ) (R.S.A.X.tgt ψ) := by
  by_cases h3 : R.S.A.X.src ψ ∈ W
  · rw [indicator_of_mem h3, indicator_of_mem (R.S.A.X.isSaturated_iff.1 hWs ψ h3), modelTheta_mor]
  · have h4 : R.S.A.X.tgt ψ ∉ W := fun h5 => h3 (by
      have h6 := R.S.A.X.isSaturated_iff.1 hWs (R.S.A.X.inv ψ) (by rwa [R.S.A.X.src_inv])
      rwa [R.S.A.X.tgt_inv] at h6)
    rw [indicator_of_notMem h3, indicator_of_notMem h4]

set_option maxHeartbeats 1600000 in
include h in
/-- **The integrals over the sheets at the two ends of a morphism `φ : x → x'` are equal**, over small sets of solutions, for orientations with `φ_* o(x) = o'(x')`. -/
theorem exists_sheetValue_mor (hm : 0 < m) (hWa : W ⊆ classPart R 𝒰 a) (hWs : R.S.A.X.IsSaturated W) {x x' : R.S.A.Obj} {C : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x} {C' : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x'}
    (hC : IsLocalStructure Λ o V W C) (hC' : IsLocalStructure Λ o' V' W C') (ho : IsContOver V o) (ho' : IsContOver V' o') (hx : x ∈ V) (hx' : x' ∈ V') (φ : R.S.A.Mor) (h1 : R.S.A.X.src φ = x) (h2 : R.S.A.X.tgt φ = x') (hs : x ∈ R.S.A.X.PObj.smoothSet) (hs' : x' ∈ R.S.A.X.PObj.smoothSet)
    (he : R.S.A.E.orMor (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) φ h1 h2 hs hs' (o x hs) = o' x' hs') (η : EpForm R m) :
    ∃ E : Set (BldSpace δ), IsOpen E ∧ R.g x ∈ E ∧ ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → sheetValue C' η K = sheetValue C η K := by
  classical
  obtain ⟨N, hNo, hxN, hN⟩ := exists_nhds_orMor_eq (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) ho ho' hx hx' φ h1 h2 hs hs' he
  obtain ⟨D, hD, D', hD', hDD⟩ := exists_sheetSum_mor ((R.S.A.baseEP.epFormsInftyEval m).sheetIntegration hm) (indicator_modelTheta_mor hWs) C C' hC.sheets hC'.sheets φ h1 h2 hNo hxN (R.S.A.baseEP.epFormsInftyOf m 0 η) (by
    rintro w hw hwN ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ F
    have h3 : R.S.A.X.src ((R.S.A.X.sheetAt φ).srcInv w) = w := (R.S.A.X.sheetAt φ).isScDiffeoOn_src.right_inv w hw
    have hws : w ∈ R.S.A.X.PObj.smoothSet := (C.isSmoothSubmanifold i₀).subset_smoothSet hi₀
    have hws' : R.S.A.X.hat φ w ∈ R.S.A.X.PObj.smoothSet := (C'.isSmoothSubmanifold j₀).subset_smoothSet hj₀
    exact h.sum_sheets_hat hWa hC.represents hC'.represents φ hw h3 rfl hws hws' hi₀ hj₀ (hN _ ((R.S.A.X.sheetAt φ).isScDiffeoOn_src.symm.mapsTo hw) h3 rfl hws hws' hwN) F)
  obtain ⟨W₁, hW₁, hxW₁, hW₁'⟩ := exists_nhds_class C.rep hD
  obtain ⟨W₂, hW₂, hxW₂, hW₂'⟩ := exists_nhds_class C'.rep hD'
  have hg : ∀ ψ : R.S.A.Mor, R.g (R.S.A.X.src ψ) = R.g (R.S.A.X.tgt ψ) := fun ψ => (g_eq_iff R).2 ((GroupoidStr.π_eq_π_iff _).2 ⟨ψ, rfl, rfl⟩)
  have hgg : R.g x = R.g x' := by rw [← h1, ← h2]; exact hg φ
  refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hxW₁, hgg ▸ hxW₂⟩, fun K hK hKm => ?_⟩
  rw [sheetValue_eq_sheetSum hm hC'.sheets η hKm, sheetValue_eq_sheetSum hm hC.sheets η hKm]
  exact hDD (R.g ⁻¹' K) (fun ψ => by rw [mem_preimage, mem_preimage, hg ψ]) (isMeas_preimage_g C hKm) (fun w hw => hW₁' w (C.U_eq ▸ hw.1) (hK hw.2).1) (fun w hw => hW₂' w (C'.U_eq ▸ hw.1) (hK hw.2).2)

end ConsistentPerturbation

end SFT

import SFT.Marked.MorphismSheets

/-!
# The numbers at the floors: change of the object and of the orientation

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Lemmas 9.5.7–9.5.11 and Theorem 12.5.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2.

* **`exists_floorValue_mor`**: for a morphism `φ : x → x'` between objects over solutions, the integrals `floorValue` over the sheets at `x'` and at `x`, over small sets of solutions, are equal up to the sign which compares `φ_* o(x)` with `o'(x')`. The dimension may be `0`.
* `exists_floorValue_eq_zero`: if a morphism `x → x` reverses the orientation, then the integrals over small sets are `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation
open SFT.ConsistentPerturbation (branchSum)

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-- `φ_* o` for a morphism `φ : x → x'`. -/
def orAlong (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (φ : R.S.A.Mor) {x x' : R.S.A.Obj} (h1 : R.S.A.X.src φ = x) (h2 : R.S.A.X.tgt φ = x') (hs : x ∈ R.S.A.X.PObj.smoothSet) (hs' : x' ∈ R.S.A.X.PObj.smoothSet) :
    Orx R.F (isTameFredholm_rep hn hR).1.2 x hs ≃ Orx R.F (isTameFredholm_rep hn hR).1.2 x' hs' := R.S.A.E.orMor (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) φ h1 h2 hs hs'

theorem orComp_of_ne {O : Type*} {o o' : O} (h : o ≠ o') : orComp o o' = -1 := if_neg h

/-- Every continuous orientation has the opposite one. -/
theorem IsContOver.exists_opposite {V : Set R.S.A.Obj} {o : PtOrientation R hn hR} (ho : IsContOver V o) : ∃ o' : PtOrientation R hn hR, IsContOver V o' ∧ (∀ y hy, o' y hy ≠ o y hy) ∧ ∀ y hy c, c ≠ o y hy → c = o' y hy := by
  have hft := (isTameFredholm_rep hn hR).2
  let e := orxLocEquiv hft (hasScPlusSectionsThrough_rep R)
  obtain ⟨o', h1, h2⟩ := LocalTransport.exists_other (PX := R.S.A.X.PObj) (O := fun y hy => OrxLoc hft y hy) (fun y hy => exists_two_orxLoc hft hy) fun y hy => e y hy (o y hy)
  refine ⟨fun y hy => (e y hy).symm (o' y hy), ?_, fun y hy h3 => h1 y hy (by rw [← h3, Equiv.apply_symm_apply]), fun y hy c hc => ((e y hy).eq_symm_apply).2 (h2 y hy _ fun h3 => hc ((e y hy).injective h3))⟩
  have h3 := LocalTransport.IsContOn.of_other ho h1 h2
  unfold IsContOver
  simpa only [e, Equiv.apply_symm_apply] using h3

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) {a : BClass H} {m : ℕ} {o o' : PtOrientation R hn hR} {V V' : Set R.S.A.Obj}

set_option maxHeartbeats 6400000 in
include h in
/-- The change of the object for orientations which correspond or are opposite, in positive dimension. -/
theorem exists_sheetValue_orComp (hm : 0 < m) {x x' : R.S.A.Obj} {C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) x} {C' : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) x'}
    (hC : IsLocalStructure Λ o V (indexClassPart R 𝒰 a m) C) (hC' : IsLocalStructure Λ o' V' (indexClassPart R 𝒰 a m) C') (ho : IsContOver V o) (ho' : IsContOver V' o') (hx : x ∈ V) (hx' : x' ∈ V') (hxW : x ∈ indexClassPart R 𝒰 a m) (hpos : 0 < modelTheta R Λ x)
    (φ : R.S.A.Mor) (h1 : R.S.A.X.src φ = x) (h2 : R.S.A.X.tgt φ = x') (hs : x ∈ R.S.A.X.PObj.smoothSet) (hs' : x' ∈ R.S.A.X.PObj.smoothSet) (η : EpForm R m) :
    ∃ E : Set (BldSpace δ), IsOpen E ∧ R.g x ∈ E ∧ ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → sheetValue C' η K = (orComp (orAlong hn hR φ h1 h2 hs hs' (o x hs)) (o' x' hs') : ℝ) * sheetValue C η K := by
  have hWs := isSaturated_indexClassPart (𝒰 := 𝒰) (a := a) (isTameFredholm_rep hn hR).1 m
  have hWa : indexClassPart R 𝒰 a m ⊆ classPart R 𝒰 a := inter_subset_left
  by_cases he : orAlong hn hR φ h1 h2 hs hs' (o x hs) = o' x' hs'
  · obtain ⟨E, e1, e2, e3⟩ := h.exists_sheetValue_mor hm hWa hWs hC hC' ho ho' hx hx' φ h1 h2 hs hs' he η
    exact ⟨E, e1, e2, fun K hK hKm => by rw [e3 K hK hKm, he, orComp_self, Rat.cast_one, one_mul]⟩
  have hxW' : x' ∈ indexClassPart R 𝒰 a m := h2 ▸ R.S.A.X.isSaturated_iff.1 hWs φ (h1.symm ▸ hxW)
  have hpos' : 0 < modelTheta R Λ x' := by rw [← h2, ← modelTheta_mor, h1]; exact hpos
  obtain ⟨o₂, k1, k2, k3⟩ := ho'.exists_opposite
  have hO : IsOpen (V' ∩ indexClassPart R 𝒰 a m) := ho'.1.inter (h.isOpen_indexClassPart m)
  have hxO : x' ∈ V' ∩ indexClassPart R 𝒰 a m := ⟨hx', hxW'⟩
  have c1 : IsContOver (V' ∩ indexClassPart R 𝒰 a m) o' := ho'.mono hO inter_subset_left
  have c2 : IsContOver (V' ∩ indexClassPart R 𝒰 a m) o₂ := k1.mono hO inter_subset_left
  obtain ⟨C₁, C₂, hC₁, hC₂, h12⟩ := h.exists_localStructure_pair hm c1 c2 (fun y _ hy => k2 y hy) inter_subset_right subset_rfl hxO hpos'
  obtain ⟨E, e1, e2, e3⟩ := h.exists_sheetValue_mor hm hWa hWs hC hC₂ ho c2 hx hxO φ h1 h2 hs hs' (k3 x' hs' _ he) η
  obtain ⟨E', e1', e2', e3'⟩ := h.exists_sheetValue_mor hm hWa hWs hC₁ hC' c1 ho' hxO hx' (R.S.A.X.unit x') (R.S.A.X.src_unit x') (R.S.A.X.tgt_unit x') hs' hs' (DFunLike.congr_fun (R.S.A.E.orMor_unit _ _ rfl _ _ hs') _) η
  have hgg : R.g x = R.g x' := by rw [← h1, ← h2]; exact (g_eq_iff R).2 ((GroupoidStr.π_eq_π_iff _).2 ⟨φ, rfl, rfl⟩)
  refine ⟨E ∩ E', e1.inter e1', ⟨e2, hgg ▸ e2'⟩, fun K hK hKm => ?_⟩
  have h5 := h12 η K hKm
  rw [e3' K (hK.trans inter_subset_right) hKm, orComp_of_ne he, ← e3 K (hK.trans inter_subset_left) hKm, h5]
  push_cast; ring

set_option maxHeartbeats 6400000 in
include h in
/-- The value in dimension `0` under a morphism, for orientations which correspond or are opposite. -/
theorem ptValue_orComp {m : ℕ} (η : EpForm R m) (φ : R.S.A.Mor) {x x' : R.S.A.X.PObj.Level 1} (hU : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰) (h1 : R.S.A.X.src φ = R.S.A.X.PObj.levelVal 1 x) (h2 : R.S.A.X.tgt φ = R.S.A.X.PObj.levelVal 1 x')
    (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hs' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) :
    ptValue Λ o' η x' = (orComp (orAlong hn hR φ h1 h2 hs hs' (o _ hs)) (o' _ hs') : ℝ) * ptValue Λ o η x := by
  have hF := (isTameFredholm_rep hn hR).1
  have key : branchSum R Λ (ptSign o' x') = orComp (orAlong hn hR φ h1 h2 hs hs' (o _ hs)) (o' _ hs') * branchSum R Λ (ptSign o x) := by
    rw [← OrientationSigns.branchSum_smul (s := ptSign o x) (s' := fun L => orComp (orAlong hn hR φ h1 h2 hs hs' (o _ hs)) (o' _ hs') * ptSign o x L) fun _ _ => rfl]
    refine branchSum_mor_of hF φ (h.nonempty_localLinData hU) h1.symm h2.symm fun L _ => ?_
    unfold ptSign
    rw [dif_pos hs, dif_pos hs']
    have h3 := isoSign_conjOp hF (hasScPlusSectionsThrough_rep R) φ (mem_levelSet_one_of_src h1.symm) h1.symm h2.symm hs hs' (o _ hs) L
    by_cases he : orAlong hn hR φ h1 h2 hs hs' (o _ hs) = o' _ hs'
    · rw [he, orComp_self, one_mul, ← he]; exact h3
    · rw [orComp_of_ne he, neg_one_mul, isoSign_of_ne hF.2 hs' (Ne.symm he)]
      exact congrArg Neg.neg h3
  unfold ptValue
  rw [epForm_mor (A := R.S.A.baseEP) η φ h1.symm h2.symm, key, Rat.cast_mul, mul_assoc]

set_option maxHeartbeats 6400000 in
include h in
/-- **The integrals over the sheets under a morphism `φ : x → x'`**: over small sets of solutions the numbers at `x'` and `x` are equal, up to the sign which compares `φ_* o(x)` with `o'(x')`. -/
theorem exists_floorValue_mor {x x' : R.S.A.X.PObj.Level 1} {C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x)} {C' : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x')}
    (hC : IsLocalStructure Λ o V (indexClassPart R 𝒰 a m) C) (hC' : IsLocalStructure Λ o' V' (indexClassPart R 𝒰 a m) C') (ho : IsContOver V o) (ho' : IsContOver V' o') (hx : R.S.A.X.PObj.levelVal 1 x ∈ V) (hx' : R.S.A.X.PObj.levelVal 1 x' ∈ V')
    (hxW : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 a m) (hpos : 0 < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x)) (φ : R.S.A.Mor) (h1 : R.S.A.X.src φ = R.S.A.X.PObj.levelVal 1 x) (h2 : R.S.A.X.tgt φ = R.S.A.X.PObj.levelVal 1 x')
    (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hs' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) (η : EpForm R m) :
    ∃ E : Set (BldSpace δ), IsOpen E ∧ R.g (R.S.A.X.PObj.levelVal 1 x) ∈ E ∧ ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → floorValue Λ o' C' η K = (orComp (orAlong hn hR φ h1 h2 hs hs' (o _ hs)) (o' _ hs') : ℝ) * floorValue Λ o C η K := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨univ, isOpen_univ, mem_univ _, fun K _ _ => ?_⟩
    have hgg : R.g (R.S.A.X.PObj.levelVal 1 x) = R.g (R.S.A.X.PObj.levelVal 1 x') := by rw [← h1, ← h2]; exact (g_eq_iff R).2 ((GroupoidStr.π_eq_π_iff _).2 ⟨φ, rfl, rfl⟩)
    rw [floorValue_zero, floorValue_zero, hgg, h.ptValue_orComp (o := o) η φ hxW.1.1 h1 h2 hs hs', mul_ite, mul_zero]
  · obtain ⟨E, e1, e2, e3⟩ := h.exists_sheetValue_orComp hm hC hC' ho ho' hx hx' hxW hpos φ h1 h2 hs hs' η
    refine ⟨E, e1, e2, fun K hK hKm => ?_⟩
    rw [floorValue_of_pos hm, floorValue_of_pos hm]
    exact e3 K hK hKm

include h in
/-- **If a morphism `x → x` reverses the orientation, the integrals over small sets are `0`.** -/
theorem exists_floorValue_eq_zero {x : R.S.A.X.PObj.Level 1} {C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x)} (hC : IsLocalStructure Λ o V (indexClassPart R 𝒰 a m) C) (ho : IsContOver V o) (hx : R.S.A.X.PObj.levelVal 1 x ∈ V)
    (hxW : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 a m) (hpos : 0 < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x)) (φ : R.S.A.Mor) (h1 : R.S.A.X.src φ = R.S.A.X.PObj.levelVal 1 x) (h2 : R.S.A.X.tgt φ = R.S.A.X.PObj.levelVal 1 x) (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
    (hne : orAlong hn hR φ h1 h2 hs hs (o _ hs) ≠ o _ hs) (η : EpForm R m) :
    ∃ E : Set (BldSpace δ), IsOpen E ∧ R.g (R.S.A.X.PObj.levelVal 1 x) ∈ E ∧ ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → floorValue Λ o C η K = 0 := by
  obtain ⟨E, e1, e2, e3⟩ := h.exists_floorValue_mor hC hC ho ho hx hx hxW hpos φ h1 h2 hs hs η
  refine ⟨E, e1, e2, fun K hK hKm => ?_⟩
  have h3 := e3 K hK hKm
  rw [orComp_of_ne hne] at h3
  push_cast at h3
  linarith

end PerturbationOver

end SFT

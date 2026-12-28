import SFT.Marked.FaceGermJoin
import SFT.MarkedInvariance.BlockPairSet
import SFT.MarkedInvariance.BlockSplit
import SFT.MarkedInvariance.BoundaryGlue
import SFT.MarkedInvariance.BlockNearMeasure

/-!
# The boundary measure near the buildings joined from a curve and a block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Theorem 9.5.4.

`Λ` is a perturbation over buildings with a marked sphere and `Λ'` one over other buildings; `glueΛ` is both together. A form of degree `m` is given which splits on the faces at all `join v u M` into forms of the floors for words `w'`, in the degrees `D_v(w')`, `D_u(w')`.

* `classFormMeasure`: the boundary measure of a form on a class; `0` if the ends of the class are not good.
* **`blockGerm_of_splits`**: the formula near each `join v u M`, as a `BlockGerm`.
* **`PerturbationOver.exists_floorNumber_eq_near`**: the number at a floor for the perturbation `glueΛ` is the measure for the perturbation to which the floor belongs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building PerturbationOver

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 𝒰' : Set (BldSpace δ)} {Λ Λ' : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)}

/-! ## 1. The numbers at the floors -/

/-- **The number at a floor for `Λ'` is the measure for `Λ`**, if the two perturbations agree over an open set `Z` of buildings which contains the floor. -/
theorem PerturbationOver.exists_floorNumber_eq_near (h : PerturbationOver R 𝒰 Λ) (h' : PerturbationOver R 𝒰' Λ') (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
    {Z : Set (BldSpace δ)} (hZ : IsOpen Z) (e1 : ∀ z ∈ Z, z ∈ 𝒰' ↔ z ∈ 𝒰) (e2 : ∀ w, R.g (R.S.A.P w) ∈ Z → pullΛ R Λ' w = pullΛ R Λ w)
    {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hα' : IsSolutionFor 𝒰' Λ' α) (hαZ : buildingClass δ α ∈ Z) (gN : GoodEnds 𝔉.orbPar α.cls.1.2.2.1) (gP : GoodEnds 𝔉.orbPar α.cls.1.2.2.2)
    {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (d₀ : Deco 𝔉.basePoint α)
    (wN : goodWord α d₀.N = L α.cls.1.2.2.1) (wP : goodWord α d₀.P = L α.cls.1.2.2.2) {m : ℕ} (η : EpForm R m) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → (wt α : ℝ) * floorNumber hn hR 𝔉 𝒰' Λ' T f hs d₀ η d₀ K = h.partMeasure (𝒪.isOr α.cls m gN gP) η K := by
  have hg := (Building.endsGood_iff α).2 ⟨gN.1, gP.1⟩
  obtain ⟨o', ho', hl'⟩ := h'.exists_orientation_lists hn hR 𝔉 α.cls m gN gP ((L α.cls.1.2.2.1).map fun g => some g.1) ((L α.cls.1.2.2.2).map fun g => some g.1)
  have hll : α.cls.HasEndLists 𝔉.orbPar ((L α.cls.1.2.2.1).map fun g => some g.1) ((L α.cls.1.2.2.2).map fun g => some g.1) := ⟨gN, gP, (hL _ gN.1).symm, (hL _ gP.1).symm⟩
  have hoo : ∀ y ∈ indexClassPart R 𝒰 α.cls m, R.g y ∈ Z → ∀ hy, o' y hy = 𝒪.o α.cls m y hy := fun y hy hyZ hys => IsListOrientation.eq_of_mem hll (𝒪.lists α.cls m gN gP) @hl' hy ((mem_indexClassPart_congr e1 hyZ).2 hy) hys
  obtain ⟨E₁, a1, a2⟩ := h.exists_partMeasure_congr h' hZ e1 e2 hα hα' hαZ (𝒪.isOr α.cls m gN gP) ho' hoo η
  have k1 : (L α.cls.1.2.2.1).map (fun g => some g.1) = d₀.N.map α.data.orbit := by
    rw [map_orbit_goodWord fun z hz => hg z (Or.inr ((d₀.memN z).1 hz)), wN]
  have k2 : (L α.cls.1.2.2.2).map (fun g => some g.1) = d₀.P.map α.data.orbit := by
    rw [map_orbit_goodWord fun z hz => hg z (Or.inl ((d₀.memP z).1 hz)), wP]
  rw [k1, k2] at hl'
  obtain ⟨E₂, b1, b2⟩ := h'.exists_floorNumber_eq T f hs d₀ hα' hx ho' @hl' η
  exact ⟨E₁ ∩ E₂, Filter.inter_mem a1 b1, fun K hK mK => (b2 K (hK.trans inter_subset_right) mK).trans (a2 K (hK.trans inter_subset_left) mK)⟩

/-! ## 2. The formula near the joined buildings -/

open Classical in
/-- **The boundary measure of the form `θ` on the solutions of the class `b`** of index `m + 1`; `0` if the ends of `b` are not good. -/
def classFormMeasure (h : PerturbationOver R 𝒰 Λ) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) {m : ℕ} (hm : 0 < m) (θ : EpForm R m) (b : BClass H) : @SignedMeasure (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) (R.S.A.baseEP.bdSigma m (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) :=
  if hB : GoodEnds 𝔉.orbPar b.1.2.2.1 ∧ GoodEnds 𝔉.orbPar b.1.2.2.2 then h.boundaryMeasure hm subset_rfl (𝒪.isOr b _ hB.1 hB.2) (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) (R.S.A.baseEP.epFormsInftyOf m 0 θ) else 0

variable {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {τ : Type*} {w : List τ} {Dv Du : List τ → ℕ} {m : ℕ}

/-- The places with the degrees `p` on the upper and `q` on the lower floor. -/
abbrev DegPlaces (Dv Du : List τ → ℕ) (w : List τ) (p q : ℕ) : Type := {S : Finset (Fin w.length) // Du (Weyl.restrictWord w Sᶜ) = p ∧ Dv (Weyl.restrictWord w S) = q}

open Classical in
set_option maxHeartbeats 6400000 in
-- the statement has two perturbations, a form with its splitting and the objects over the two floors
/-- **The formula near each building joined from `v` and `u`.** All buildings `join v u M` are solutions for `Λ` with a marked sphere, and they split into their floors for the perturbation `glueΛ`. -/
theorem blockGerm_of_splits (hN : H.IsNondegenerate) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (h : PerturbationOver R 𝒰 Λ) (hg : PerturbationOver R ((markedSet δ).ite 𝒰 𝒰') (glueΛ (markedSet δ) Λ Λ')) (h𝒰 : 𝒰 ⊆ markedSet δ)
    (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) (𝒪' : ClassOrientations R ((markedSet δ).ite 𝒰 𝒰') hn hR 𝔉 L) (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (sv : IsSolutionFor ((markedSet δ).ite 𝒰 𝒰') (glueΛ (markedSet δ) Λ Λ') v) (su : IsSolutionFor ((markedSet δ).ite 𝒰 𝒰') (glueΛ (markedSet δ) Λ Λ') u)
    (hj : ∀ M : PMatching v u, IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧ SplitsAtFloors ((markedSet δ).ite 𝒰 𝒰') (glueΛ (markedSet δ) Λ Λ') (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    (dv : Deco 𝔉.basePoint v) (du : Deco 𝔉.basePoint u) {xv xu : R.S.A.X.PObj.Level 1} {Tv : ChartTriv R (R.S.A.X.PObj.levelVal 1 xv)} {Tu : ChartTriv R (R.S.A.X.PObj.levelVal 1 xu)} (fv : Building.Iso v (Tv.bld (R.S.A.X.PObj.levelVal 1 xv))) (fu : Building.Iso u (Tu.bld (R.S.A.X.PObj.levelVal 1 xu)))
    (hgv : R.g (R.S.A.X.PObj.levelVal 1 xv) = buildingClass δ v) (hgu : R.g (R.S.A.X.PObj.levelVal 1 xu) = buildingClass δ u) (hsv : R.S.A.X.PObj.levelVal 1 xv ∈ R.S.A.X.PObj.smoothSet) (hsu : R.S.A.X.PObj.levelVal 1 xu ∈ R.S.A.X.PObj.smoothSet)
    (hm : 0 < m) (θ : EpForm R m) (θv : ∀ w', EpForm R (Dv w')) (θu : ∀ w', EpForm R (Du w')) (cS : Finset (Fin w.length) → ℝ) (hD : ∀ S : Finset (Fin w.length), Dv (Weyl.restrictWord w S) + Du (Weyl.restrictWord w Sᶜ) = m)
    (hθ : ∀ (M : PMatching v u) (p q : ℕ) (hpq : p + q = m), SplitsOnFaces R (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) hpq θ (fun l : DegPlaces Dv Du w p q => cS l.1) (fun l => castForm l.2.1 (θu (Weyl.restrictWord w l.1ᶜ))) fun l => castForm l.2.2 (θv (Weyl.restrictWord w l.1)))
    {i : Invariants H} (g1 : GoodEnds 𝔉.orbPar i.2.1) (g2 : GoodEnds 𝔉.orbPar i.2.2) {B : Finset (BClass H)} (hB : ∀ b ∈ B, b.inv = i) :
    letI : ∀ b, MeasurableSpace (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) := fun b => R.S.A.baseEP.bdSigma m (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)
    BlockGerm (par := 𝔉.orbPar) hN (fun b => R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) (classFormMeasure h 𝒪 hm θ) (fun b q => R.S.γ q.1) B ((ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L i.2.1) (L i.2.2) : ℚ) : ℝ) hv hu dv du
      fun K d' K' => splitSum w (fun S => (-1 : ℝ) ^ (Du (Weyl.restrictWord w Sᶜ) + 1) * cS S) (fun w' => floorNumber hn hR 𝔉 ((markedSet δ).ite 𝒰 𝒰') (glueΛ (markedSet δ) Λ Λ') Tv fv hsv dv (θv w') dv K)
        fun w' => floorNumber hn hR 𝔉 ((markedSet δ).ite 𝒰 𝒰') (glueΛ (markedSet δ) Λ Λ') Tu fu hsu du (θu w') d' K' := by
  letI : ∀ b, MeasurableSpace (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) := fun b => R.S.A.baseEP.bdSigma m (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)
  have hM := isClopen_markedSet (δ := δ)
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  refine ⟨fun K K' => splitSum_rotated (fun w' K' => isRotated_floorNumber _ _) _ K', fun M hMB => ?_⟩
  obtain ⟨hα, hsp⟩ := hj M
  have hαM := h𝒰 hα.1
  have hαg : IsSolutionFor ((markedSet δ).ite 𝒰 𝒰') (glueΛ (markedSet δ) Λ Λ') (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := (isSolutionFor_glue_of_mem hαM).2 hα
  obtain ⟨p, hiu⟩ := hg.exists_dim hn hR su
  obtain ⟨q, hiv⟩ := hg.exists_dim hn hR sv
  have zv : ∀ (K) (w' : List τ), Dv w' ≠ q → floorNumber hn hR 𝔉 ((markedSet δ).ite 𝒰 𝒰') (glueΛ (markedSet δ) Λ Λ') Tv fv hsv dv (θv w') dv K = 0 := fun K w' hw => floorNumber_eq_zero_of_index (fun h1 => hw (hg.dim_eq_of_mem hn hR sv hiv hgv h1)) _ _
  have zu : ∀ (d' K') (w' : List τ), Du w' ≠ p → floorNumber hn hR 𝔉 ((markedSet δ).ite 𝒰 𝒰') (glueΛ (markedSet δ) Λ Λ') Tu fu hsu du (θu w') d' K' = 0 := fun d' K' w' hw => floorNumber_eq_zero_of_index (fun h1 => hw (hg.dim_eq_of_mem hn hR su hiu hgu h1)) _ _
  by_cases hpq : p + q = m
  swap
  · obtain ⟨W₁, o1, m1, hW⟩ := h.exists_bdPart_eq_empty hn hR hα (hg.hasInd_join hn hR hv hu nv nu M hαg hsp hiu hiv) (m := m) (by omega)
    refine ⟨W₁, o1, m1, fun W hW₁ _ _ => ⟨univ, univ_mem, univ, univ_mem, fun K _ K' _ _ _ => ?_⟩⟩
    have h1 : (fun q : R.S.A.baseEP.bdOver (indexClassPart R 𝒰 (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (m + 1 : ℕ)) (modelTheta R Λ) => R.S.γ q.1) ⁻¹' (W ∩ floorJoinSet v.cls u.cls K K') = ∅ := hW _ (inter_subset_left.trans hW₁)
    rw [h1, splitSum_eq_zero_of_degrees (zv K) (zu _ K') hD hpq, mul_zero, mul_zero]
    exact ⟨MeasurableSet.empty, VectorMeasure.empty _⟩
  have hbi := hB _ hMB
  have gg : GoodEnds 𝔉.orbPar (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.1.2.2.1 ∧ GoodEnds 𝔉.orbPar (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.1.2.2.2 := by
    rw [← hbi] at g1 g2; exact ⟨g1, g2⟩
  have hll : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.HasEndLists 𝔉.orbPar _ _ := ⟨gg.1, gg.2, (hL _ gg.1.1).symm, (hL _ gg.2.1).symm⟩
  obtain ⟨W₁, o1, m1, hW₁⟩ := hg.exists_formMeasure_floorNumber hN hL 𝒪' gg.1 gg.2 hv hu nv nu dv du fv fu hgv hgu hsv hsu M hαg hsp rfl hm hpq hiu hiv (hθ M p q hpq)
  obtain ⟨W₂, o2, m2, hW₂⟩ := hg.exists_borel_bdPart_floorPairSet hn hR hv hu M nv nu hαg hsp (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls m
  obtain ⟨W₃, o3, m3, hW₃⟩ := h.exists_boundaryMeasure_glue hg hM hm hα hαM rfl (𝒪.isOr _ (m + 1) gg.1 gg.2) (𝒪'.isOr _ (m + 1) gg.1 gg.2) (fun y hy hyM hys => IsListOrientation.eq_of_mem hll (𝒪.lists _ (m + 1) gg.1 gg.2) (𝒪'.lists _ (m + 1) gg.1 gg.2) hy ((mem_indexClassPart_glue hyM).2 hy) hys) (R.S.A.baseEP.epFormsInftyOf m 0 θ)
  refine ⟨W₁ ∩ (W₂ ∩ (W₃ ∩ markedSet δ)), o1.inter (o2.inter (o3.inter hM.isOpen)), ⟨m1, m2, m3, hαM⟩, fun W hW oW mW => ?_⟩
  obtain ⟨E, e1, F, f1, hEF⟩ := hW₁ W (hW.trans inter_subset_left) oW mW
  refine ⟨E ∩ classSet δ v.cls, Filter.inter_mem e1 ((isClopen_classSet _).2.mem_nhds (mem_classSet_iff.2 rfl)), F ∩ classSet δ u.cls, Filter.inter_mem f1 ((isClopen_classSet _).2.mem_nhds (mem_classSet_iff.2 rfl)), fun K hK K' hK' mK mK' => ?_⟩
  have hWs : W ⊆ hasSphereSet δ := fun z hz => markedSet_subset (hW hz).2.2.2
  rw [inter_floorJoinSet_eq hWs (hK.trans inter_subset_right) (hK'.trans inter_subset_right)]
  obtain ⟨-, c1⟩ := hEF K (hK.trans inter_subset_left) K' (hK'.trans inter_subset_left) mK mK'
  have c2 := hW₂ W (hW.trans (inter_subset_right.trans inter_subset_left)) oW K K' mK mK'
  obtain ⟨c3, c4⟩ := hW₃ (W ∩ floorPairSet K K') (inter_subset_left.trans (hW.trans (inter_subset_right.trans (inter_subset_right.trans inter_subset_left)))) c2
  refine ⟨borel_le_lebesgueSigmaBoundaryH _ _ _ c3, ?_⟩
  rw [classFormMeasure, dif_pos gg]
  refine c4.trans (Eq.trans c1 ?_)
  rw [splitSum_eq_sum_of_degrees (zv K) (zu _ K'), ← Finset.sum_filter, Finset.sum_subtype (p := fun S => Du (Weyl.restrictWord w Sᶜ) = p ∧ Dv (Weyl.restrictWord w S) = q) _ (by simp)]
  subst hbi
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have k1 : (-1 : ℝ) ^ (Du (Weyl.restrictWord w l.1ᶜ) + 1) = (-1) ^ (p + 1) := by rw [l.2.1]
  rw [floorNumber_castForm, floorNumber_castForm, k1]
  change _ * (_ * (((ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.inv.2.1) (L (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.inv.2.2) : ℚ) : ℝ) * _) * _) = _
  ring

end SFT

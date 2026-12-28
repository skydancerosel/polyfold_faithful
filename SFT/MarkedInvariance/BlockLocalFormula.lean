import SFT.Marked.FaceAssembly
import SFT.MarkedInvariance.BlockFaceSplit
import SFT.MarkedInvariance.BlockGermGlue
import SFT.MarkedInvariance.BlockJoinIndex
import SFT.MarkedInvariance.BlockFaceNull
import SFT.MarkedInvariance.BlockLocalProduct

/-!
# The product formula at the faces of the blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.4 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Theorems 9.5.1 and 9.5.4.

* `exists_floorNumber_eq_classMeasure_near`, `exists_floorNumber_eq_blockMeasure_near`: the numbers at the floors are the measures of the curves and of the blocks.
* **`SpherePerturbation.upperLocalProduct`**: the product formula with a connected curve for `Λ₀` below and a block above.
* **`SpherePerturbation.lowerLocalProduct`**: the product formula with a block below and a connected curve for `Λ₁` above, on which the forms are `Θ_i + dβ_i`.

The curve and the block may be joined along any set of ends, also along none, and the ends may be bad or repeated.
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
  {R : CRRep δ} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

/-! ## 1. The numbers at the floors and the measures -/

/-- Orientations for the lists `L` exist over all classes with good ends. -/
theorem PerturbationOver.nonempty_classOrientations {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : PerturbationOver R 𝒰 Λ) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (L : Multiset (OrbitsStar H) → List (Good H)) : Nonempty (ClassOrientations R 𝒰 hn hR 𝔉 L) := by
  classical
  have key : ∀ (a : BClass H) (m : ℕ), ∃ o : PtOrientation R hn hR, GoodEnds 𝔉.orbPar a.1.2.2.1 → GoodEnds 𝔉.orbPar a.1.2.2.2 → IsOrOver (indexClassPart R 𝒰 a m) o ∧
      IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a m) ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1) o := fun a m => by
    by_cases hg : GoodEnds 𝔉.orbPar a.1.2.2.1 ∧ GoodEnds 𝔉.orbPar a.1.2.2.2
    · obtain ⟨o, h1, h2⟩ := h.exists_orientation_lists hn hR 𝔉 a m hg.1 hg.2 ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1)
      exact ⟨o, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨fun y hy => (orxLocEquiv (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) y hy).symm (exists_two_orxLoc (isTameFredholm_rep hn hR).2 hy).choose, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  choose o ho using key
  exact ⟨⟨o, fun a m h1 h2 => (ho a m h1 h2).1, fun a m h1 h2 => (ho a m h1 h2).2⟩⟩

/-- For each building there is a decoration whose ends have the order of its class. -/
theorem ClassIntegrals.exists_deco_words {hN : H.IsNondegenerate} {τ : Type*} {odd : τ → Prop} (I : ClassIntegrals hN 𝔉.orbPar odd ℝ) (α : Building H 3 (δ.δ 0).δ) : ∃ d₀ : Deco 𝔉.basePoint α, EndsGood α → goodWord α d₀.N = I.LN α.cls ∧ goodWord α d₀.P = I.LP α.cls := by
  obtain ⟨d₁⟩ := Building.Deco.exists_deco le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔉.isBase_basePoint α
  by_cases hg : EndsGood α
  · have hg' := (Building.endsGood_iff α).1 hg
    obtain ⟨d₀, h1, h2⟩ := Building.exists_deco_words d₁ (I.coe_L _ hg'.1) (I.coe_L _ hg'.2)
    exact ⟨d₀, fun _ => ⟨h1, h2⟩⟩
  · exact ⟨d₁, fun h1 => absurd h1 hg⟩

section Numbers

variable {𝒰 𝒰' : Set (BldSpace δ)} {Λ Λ' : FormSpace δ → ℚ≥0} {hN : H.IsNondegenerate} {τ : Type*} {odd : τ → Prop} {I : ClassIntegrals hN 𝔉.orbPar odd ℝ} {d : τ → ℕ}
  {Z : Set (BldSpace δ)} (hZ : IsOpen Z) (e1 : ∀ z ∈ Z, z ∈ 𝒰' ↔ z ∈ 𝒰) (e2 : ∀ w, R.g (R.S.A.P w) ∈ Z → pullΛ R Λ' w = pullΛ R Λ w)
  {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hα' : IsSolutionFor 𝒰' Λ' α) (hαZ : buildingClass δ α ∈ Z)
  {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (d₀ : Deco 𝔉.basePoint α)
  (wd : EndsGood α → goodWord α d₀.N = I.LN α.cls ∧ goodWord α d₀.P = I.LP α.cls) (gg : GoodEnds 𝔉.orbPar α.cls.1.2.2.1 ∧ GoodEnds 𝔉.orbPar α.cls.1.2.2.2)
include hZ e1 e2 hα hα' hαZ hx wd gg

/-- **The number at a connected curve is the measure of its class.** -/
theorem exists_floorNumber_eq_classMeasure_near (h : ConsistentPerturbation R 𝒰 Λ) (h' : PerturbationOver R 𝒰' Λ') (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 I.L) (cα : α.cls.IsConn) (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (w' : List τ) :
    ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ F, MeasurableSet[borel (BldSpace δ)] K → (wt α : ℝ) * floorNumber hn hR 𝔉 𝒰' Λ' T f hs d₀ (wordEp Θ hΘ w') d₀ K = classMeasure h 𝒪 Θ hΘ α.cls w' K := by
  by_cases hw : α.cls.1.2.1 = w'.length
  · have hf : IsFloorClass 𝔉.orbPar α.cls w'.length := ⟨cα, hw, gg.1, gg.2⟩
    have hwd := wd ((Building.endsGood_iff α).2 ⟨gg.1.1, gg.2.1⟩)
    obtain ⟨F, k1, k2⟩ := h.over.exists_floorNumber_eq_near h' I.coe_L 𝒪 hZ e1 e2 hα hα' hαZ gg.1 gg.2 f hx hs d₀ hwd.1 hwd.2 (wordEp Θ hΘ w')
    exact ⟨F, k1, fun K hK hKm => by rw [k2 K hK hKm, classMeasure, dif_pos hf]⟩
  · refine ⟨univ, univ_mem, fun K _ _ => ?_⟩
    rw [classMeasure, dif_neg fun hf => hw hf.2.1, floorNumber_self, localValue_evalEp_eq_zero (hΘ := hΘ) _ _ w' hw, mul_zero]

/-- **The number at a block is the measure of its class.** -/
theorem exists_floorNumber_eq_blockMeasure_near (h : PerturbationOver R 𝒰 Λ) (h' : PerturbationOver R 𝒰' Λ') (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 I.L) {ρ : ℝ → ℝ} (hρ : IsRise ρ) (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
    (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (w' : List τ) :
    ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ F, MeasurableSet[borel (BldSpace δ)] K → (wt α : ℝ) * floorNumber hn hR 𝔉 𝒰' Λ' T f hs d₀ (blockEp hρ Θ β hΘ hβ η hη w') d₀ K = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w' K := by
  have hwd := wd ((Building.endsGood_iff α).2 ⟨gg.1.1, gg.2.1⟩)
  obtain ⟨F, k1, k2⟩ := h.exists_floorNumber_eq_near h' I.coe_L 𝒪 hZ e1 e2 hα hα' hαZ gg.1 gg.2 f hx hs d₀ hwd.1 hwd.2 (blockEp hρ Θ β hΘ hβ η hη w')
  exact ⟨F, k1, fun K hK hKm => by rw [k2 K hK hKm, blockMeasure, dif_pos (show α.cls.EndsOK 𝔉.orbPar from gg)]⟩

end Numbers

/-- The boundary measure of `τ ∧ Ω_w(b)` on a class is the boundary measure of this form. -/
theorem blockFaceMeasure_eq {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {L : Multiset (OrbitsStar H) → List (Good H)} (h : PerturbationOver R 𝒰 Λ) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) {τ : Type*} {d : τ → ℕ} {ρ : ℝ → ℝ} (hρ : IsRise ρ) (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
    (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (hk : 0 < k) (w : List τ) (B : BClass H) :
    blockFaceMeasure h 𝒪 hρ Θ β hΘ hβ η hη hk w B = classFormMeasure h 𝒪 (Nat.add_pos_left hk (wordDeg d w)) (blockEp hρ Θ β hΘ hβ η hη w) B := by
  classical
  delta blockFaceMeasure classFormMeasure sphereBlockClass BClass.EndsOK
  refine dite_congr rfl (fun hB => ?_) fun _ => ?_
  · refine congrArg _ ?_
    delta blockEp; rfl
  · rfl

/-! ## 2. The product formula -/

namespace SpherePerturbation

variable {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁)
  {hN : H.IsNondegenerate} {τ : Type*} {odd : τ → Prop} (I : ClassIntegrals hN 𝔉.orbPar odd ℝ)
  (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 I.L) (𝒪₀ : ClassOrientations R 𝒰₀ hn hR 𝔉 I.L) (𝒪₁ : ClassOrientations R 𝒰₁ hn hR 𝔉 I.L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (hΘ₁ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i + primD (β i)))
  {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (hk : 0 < k) {i : Invariants H} (w : List τ) (a a' : BClass H)

include h in
/-- The boundary points of a class are buildings of the class with a marked sphere. -/
theorem exists_building_of_bdOver {m : ℕ} (b : BClass H) (q : R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) : ∃ α : Building H 3 (δ.δ 0).δ, R.S.γ q.1 = buildingClass δ α ∧ α.cls = b ∧ α.HasSphere := by
  obtain ⟨y, hy, hq⟩ := q.2
  have h2 := (supp_boundaryTheta_subset _ hy).2
  rw [supp_indicator] at h2
  obtain ⟨T⟩ := ChartTriv.nonempty R y
  have h3 : R.g y = buildingClass δ (T.bld y) := (buildingClass_bld T T.mem).symm
  have h4 : R.g y ∈ 𝒰 ∩ classSet δ b := h2.1.1
  rw [h3] at h4
  exact ⟨_, (congrArg R.S.γ hq).symm.trans h3, mem_classSet_iff.1 h4.2, mem_hasSphereSet.1 (markedSet_subset (h.sub h4.1))⟩

/-- A building without a marked sphere. -/
theorem notMem_markedSet {v : Building H 3 (δ.δ 0).δ} (mv : v.data.sphereMark = ∅) : buildingClass δ v ∉ markedSet δ := fun h1 => by
  obtain ⟨x, hx, -⟩ := ((mem_markedSet.1 h1).hasSphere le_rfl (δ.δ 0).pos).exists_sphere le_rfl (δ.δ 0).pos
  rw [Building.sphereMark_eq_data le_rfl (δ.δ 0).pos, mv] at hx
  exact hx

include h₁ in
set_option maxHeartbeats 6400000 in
-- the statement has three perturbations, two measures and the data of the forms
/-- **The product formula with a connected curve for `Λ₀` below and a block above.** -/
theorem upperLocalProduct (g1 : GoodEnds 𝔉.orbPar i.2.1) (g2 : GoodEnds 𝔉.orbPar i.2.2) : UpperLocalProduct h h₀ I 𝒪 𝒪₀ hρ Θ β hΘ hβ η hη hk i w a a' := by
  classical
  rintro v u hv hu sv su rfl rfl cv iv
  letI : ∀ b, MeasurableSpace (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (k + wordDeg d w + 1 : ℕ)) (modelTheta R Λ)) := fun b => R.S.A.baseEP.bdSigma (k + wordDeg d w) (indexClassPart R 𝒰 b (k + wordDeg d w + 1 : ℕ)) (modelTheta R Λ)
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  have hM := isClopen_markedSet (δ := δ)
  have nv := not_isTrivialCyl_of_conn hv cv
  have nu := not_isTrivialCyl_of_top h su hu
  have mv := Building.sphereMark_eq_empty_of_isConn cv fun h1 => iv ((inv_cls v).trans h1)
  have hvM := notMem_markedSet mv
  have huM := h.sub su.1
  have hg := PerturbationOver.glue hF hM h.over h₀.over
  obtain ⟨𝒪'⟩ := hg.nonempty_classOrientations (hn := hn) (hR := hR) 𝔉 I.L
  have sv' := (isSolutionFor_glue_of_notMem (𝒰 := 𝒰) (Λ := Λ) hvM).2 sv
  have su' := (isSolutionFor_glue_of_mem (𝒰' := 𝒰₀) (Λ' := Λ₀) huM).2 su
  have hj := fun M : PMatching v u => (isSolutionFor_join_upp h hn hR hv hu sv cv mv su M).1
  obtain ⟨dv, wv⟩ := I.exists_deco_words v
  obtain ⟨du, wu⟩ := I.exists_deco_words u
  obtain ⟨xv, Tv, fv, hgv, hsv⟩ := hg.exists_floorData hn hR sv'
  obtain ⟨xu, Tu, fu, hgu, hsu⟩ := hg.exists_floorData hn hR su'
  have su₀ := (isMarked h su).hasSphere le_rfl (δ.δ 0).pos
  have G := blockGerm_of_splits (w := w) (Dv := fun w' => wordDeg d w') (Du := fun w' => k + wordDeg d w') hN I.coe_L h.over hg h.sub 𝒪 𝒪' hv hu nv nu sv' su' (fun M => ⟨(hj M).1, h.blockPerturbation.splitsAtFloors_top h₀ h₁ hR hF (hj M).1 (hj M).2⟩) dv du fv fu hgv hgu hsv hsu
    (Nat.add_pos_left hk (wordDeg d w)) (blockEp hρ Θ β hΘ hβ η hη w) (wordEp Θ hΘ) (blockEp hρ Θ β hΘ hβ η hη) (fun S => (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S))
    (fun S => by have := wordDeg_restrictWord_add d w S; omega)
    (fun M p q hpq => splitsOnFaces_upper hρ Θ β hΘ hβ η hη rfl ((isMarked h (hj M).1).hasSphere le_rfl (δ.δ 0).pos) ((hasSphere_iff_of_iso (floorBlock_join_upp hv hu M nu).some).2 su₀) w hpq) g1 g2
    (B := (h.finite_cls i).toFinset) fun b hb => by
      obtain ⟨α, -, h1, h2⟩ := (h.finite_cls i).mem_toFinset.1 hb
      rw [← h2, inv_cls, h1]
  have key := G.product_split (I := I) (fun b q => h.exists_building_of_bdOver b q) nv nu g1.1 g2.1 (fun b hb => by
      obtain ⟨α, -, h1, h2⟩ := (h.finite_cls i).mem_toFinset.1 hb
      rw [← h2, inv_cls, h1]) (fun M hMi => (h.finite_cls i).mem_toFinset.2 ⟨_, (hj M).1, hMi, rfl⟩) wv wu
    (av := classMeasure h₀ 𝒪₀ Θ hΘ v.cls) (au := blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη u.cls)
    (fun gg w' => exists_floorNumber_eq_classMeasure_near (Z := (markedSet δ)ᶜ) hM.compl.isOpen (fun z hz => mem_ite_of_notMem hz) (fun w hw => pullΛ_glue_of_notMem hw) sv sv' hvM fv hgv hsv dv wv gg h₀ hg 𝒪₀ cv Θ hΘ w')
    (fun gg w' => exists_floorNumber_eq_blockMeasure_near hM.isOpen (fun z hz => mem_ite_of_mem hz) (fun w hw => pullΛ_glue_of_mem hw) su su' huM fu hgu hsu du wu gg h.over hg 𝒪 hρ Θ β hΘ hβ η hη w')
    (fun gg w' K => dif_neg fun hf => gg hf.2.2) fun gg w' K' => blockMeasure_of_not h.over 𝒪 hρ Θ β hΘ hβ η hη gg w' K'
  obtain ⟨F₁, a1, F₂, a2, a3⟩ := key
  refine ⟨F₁, a1, F₂, a2, fun K hK K' hK' mK mK' => ?_⟩
  obtain ⟨b1, b2⟩ := a3 K hK K' hK' mK mK'
  refine ⟨b1, (Finset.sum_congr rfl fun B _ => by rw [blockFaceMeasure_eq]; rfl).trans (Eq.trans b2 ?_)⟩
  have e3 : (fun S : Finset (Fin w.length) => (-1 : ℝ) ^ (k + wordDeg d (Weyl.restrictWord w Sᶜ) + 1) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S)) = upperCoeff d k w := funext fun S => by rw [upperCoeff, add_comm 1]
  rw [e3]
  rfl

include h₀ in
set_option maxHeartbeats 6400000 in
-- the statement has three perturbations, two measures and the data of the forms
/-- **The product formula with a block below and a connected curve for `Λ₁` above.** The forms on the curve are `Θ_i + dβ_i`. -/
theorem lowerLocalProduct (g1 : GoodEnds 𝔉.orbPar i.2.1) (g2 : GoodEnds 𝔉.orbPar i.2.2) : LowerLocalProduct h h₁ I 𝒪 𝒪₁ hρ Θ β hΘ hβ hΘ₁ η hη hk i w a a' := by
  classical
  rintro v u hv hu sv su rfl rfl cu iu
  letI : ∀ b, MeasurableSpace (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (k + wordDeg d w + 1 : ℕ)) (modelTheta R Λ)) := fun b => R.S.A.baseEP.bdSigma (k + wordDeg d w) (indexClassPart R 𝒰 b (k + wordDeg d w + 1 : ℕ)) (modelTheta R Λ)
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  have hM := isClopen_markedSet (δ := δ)
  have nu := not_isTrivialCyl_of_conn hu cu
  have nv := not_isTrivialCyl_of_top h sv hv
  have mu := Building.sphereMark_eq_empty_of_isConn cu fun h1 => iu ((inv_cls u).trans h1)
  have huM := notMem_markedSet mu
  have hvM := h.sub sv.1
  have hg := PerturbationOver.glue hF hM h.over h₁.over
  obtain ⟨𝒪'⟩ := hg.nonempty_classOrientations (hn := hn) (hR := hR) 𝔉 I.L
  have su' := (isSolutionFor_glue_of_notMem (𝒰 := 𝒰) (Λ := Λ) huM).2 su
  have sv' := (isSolutionFor_glue_of_mem (𝒰' := 𝒰₁) (Λ' := Λ₁) hvM).2 sv
  have hj := fun M : PMatching v u => (isSolutionFor_join_low h hn hR hv hu su cu mu sv M).1
  obtain ⟨dv, wv⟩ := I.exists_deco_words v
  obtain ⟨du, wu⟩ := I.exists_deco_words u
  obtain ⟨xv, Tv, fv, hgv, hsv⟩ := hg.exists_floorData hn hR sv'
  obtain ⟨xu, Tu, fu, hgu, hsu⟩ := hg.exists_floorData hn hR su'
  have sv₀ := (isMarked h sv).hasSphere le_rfl (δ.δ 0).pos
  have G := blockGerm_of_splits (w := w) (Dv := fun w' => k + wordDeg d w') (Du := fun w' => wordDeg d w') hN I.coe_L h.over hg h.sub 𝒪 𝒪' hv hu nv nu sv' su' (fun M => ⟨(hj M).1, h.blockPerturbation.splitsAtFloors_bot h₀ h₁ hR hF (hj M).1 (hj M).2⟩) dv du fv fu hgv hgu hsv hsu
    (Nat.add_pos_left hk (wordDeg d w)) (blockEp hρ Θ β hΘ hβ η hη w) (blockEp hρ Θ β hΘ hβ η hη) (wordEp (fun i => Θ i + primD (β i)) hΘ₁) (fun S => (-1 : ℝ) ^ (k * wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S))
    (fun S => by have := wordDeg_restrictWord_add d w S; omega)
    (fun M p q hpq => splitsOnFaces_lower hρ Θ β hΘ hβ hΘ₁ η hη rfl ((isMarked h (hj M).1).hasSphere le_rfl (δ.δ 0).pos) ((hasSphere_iff_of_iso (floorBlock_join_low hv hu M nv).some).2 sv₀) w hpq) g1 g2
    (B := (h.finite_cls i).toFinset) fun b hb => by
      obtain ⟨α, -, h1, h2⟩ := (h.finite_cls i).mem_toFinset.1 hb
      rw [← h2, inv_cls, h1]
  have key := G.product_split (I := I) (fun b q => h.exists_building_of_bdOver b q) nv nu g1.1 g2.1 (fun b hb => by
      obtain ⟨α, -, h1, h2⟩ := (h.finite_cls i).mem_toFinset.1 hb
      rw [← h2, inv_cls, h1]) (fun M hMi => (h.finite_cls i).mem_toFinset.2 ⟨_, (hj M).1, hMi, rfl⟩) wv wu
    (av := blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη v.cls) (au := classMeasure h₁ 𝒪₁ (fun i => Θ i + primD (β i)) hΘ₁ u.cls)
    (fun gg w' => exists_floorNumber_eq_blockMeasure_near hM.isOpen (fun z hz => mem_ite_of_mem hz) (fun w hw => pullΛ_glue_of_mem hw) sv sv' hvM fv hgv hsv dv wv gg h.over hg 𝒪 hρ Θ β hΘ hβ η hη w')
    (fun gg w' => exists_floorNumber_eq_classMeasure_near (Z := (markedSet δ)ᶜ) hM.compl.isOpen (fun z hz => mem_ite_of_notMem hz) (fun w hw => pullΛ_glue_of_notMem hw) su su' huM fu hgu hsu du wu gg h₁ hg 𝒪₁ cu (fun i => Θ i + primD (β i)) hΘ₁ w')
    (fun gg w' K => blockMeasure_of_not h.over 𝒪 hρ Θ β hΘ hβ η hη gg w' K) fun gg w' K' => dif_neg fun hf => gg hf.2.2
  obtain ⟨F₁, a1, F₂, a2, a3⟩ := key
  refine ⟨F₁, a1, F₂, a2, fun K hK K' hK' mK mK' => ?_⟩
  obtain ⟨b1, b2⟩ := a3 K hK K' hK' mK mK'
  refine ⟨b1, (Finset.sum_congr rfl fun B _ => by rw [blockFaceMeasure_eq]; rfl).trans (Eq.trans b2 ?_)⟩
  have e3 : (fun S : Finset (Fin w.length) => (-1 : ℝ) ^ (wordDeg d (Weyl.restrictWord w Sᶜ) + 1) * ((-1 : ℝ) ^ (k * wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S))) = lowerCoeff d k w := funext fun S => by rw [lowerCoeff, add_comm 1]
  rw [e3]
  rfl

end SpherePerturbation

end SFT

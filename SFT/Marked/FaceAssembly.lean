import SFT.Marked.FaceGermJoin

/-!
# The product formula at the faces

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.4 and 18.4.

* `exists_floorNumber_eq_classMeasure`: near a solution the measure of `Ω_w` on its class is `1/#Aut` times the number at the floor.
* **`localProduct`**: the product formula `LocalProduct` at all faces of a connected class with good ends, for all words of positive degree; the sign `e` is the same for all faces of the class.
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

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {τ : Type*} {d : τ → ℕ} {Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)} {hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)}

namespace ConsistentPerturbation

open PerturbationOver (evalEp)

variable (h : ConsistentPerturbation R 𝒰 Λ)

variable {odd : τ → Prop} {hN : H.IsNondegenerate} {I : ClassIntegrals hN 𝔉.orbPar odd ℝ} {𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 I.L}

/-- **The measure of a class near a solution**, for a decoration whose ends have the order of the class. -/
theorem exists_floorNumber_eq_classMeasure {α : Building H 3 (δ.δ 0).δ} (cα : α.cls.IsConn) (hα : IsSolutionFor 𝒰 Λ α) (gN : GoodEnds 𝔉.orbPar α.cls.1.2.2.1) (gP : GoodEnds 𝔉.orbPar α.cls.1.2.2.2) {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x)))
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (d₀ : Deco 𝔉.basePoint α) (wN : goodWord α d₀.N = I.LN α.cls) (wP : goodWord α d₀.P = I.LP α.cls) (w' : List τ) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → (wt α : ℝ) * floorNumber hn hR 𝔉 𝒰 Λ T f hs d₀ (evalEp Θ hΘ w') d₀ K = classMeasure h 𝒪 Θ hΘ α.cls w' K := by
  by_cases hw : α.cls.1.2.1 = w'.length
  · have hg := (Building.endsGood_iff α).2 ⟨gN.1, gP.1⟩
    have hf : IsFloorClass 𝔉.orbPar α.cls w'.length := ⟨cα, hw, gN, gP⟩
    have hl : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 α.cls (wordDeg d w')) ((I.L α.cls.1.2.2.1).map fun g => some g.1) ((I.L α.cls.1.2.2.2).map fun g => some g.1) (𝒪.o α.cls (wordDeg d w')) := 𝒪.lists α.cls (wordDeg d w') gN gP
    have e1 : (I.L α.cls.1.2.2.1).map (fun g => some g.1) = d₀.N.map α.data.orbit := by
      rw [map_orbit_goodWord fun z hz => hg z (Or.inr ((d₀.memN z).1 hz)), wN]
    have e2 : (I.L α.cls.1.2.2.2).map (fun g => some g.1) = d₀.P.map α.data.orbit := by
      rw [map_orbit_goodWord fun z hz => hg z (Or.inl ((d₀.memP z).1 hz)), wP]
    rw [e1, e2] at hl
    obtain ⟨E, k1, k2⟩ := h.over.exists_floorNumber_eq T f hs d₀ hα hx (𝒪.isOr α.cls (wordDeg d w') gN gP) @hl (evalEp Θ hΘ w')
    exact ⟨E, k1, fun K hK hKm => by rw [k2 K hK hKm, classMeasure, dif_pos hf]⟩
  · refine ⟨univ, univ_mem, fun K _ _ => ?_⟩
    rw [classMeasure, dif_neg fun hf => hw hf.2.1, floorNumber_self, localValue_evalEp_eq_zero _ _ w' hw, mul_zero]

theorem _root_.SFT.splitValue_congr {w : List τ} {gv gv' gu gu' : List τ → ℝ} (h1 : ∀ S : Finset (Fin w.length), gv (Weyl.restrictWord w S) = gv' (Weyl.restrictWord w S)) (h2 : ∀ S : Finset (Fin w.length), gu (Weyl.restrictWord w S) = gu' (Weyl.restrictWord w S)) : splitValue d w gv gu = splitValue d w gv' gu' :=
  Finset.sum_congr rfl fun S _ => by rw [h1, h2]

/-- **The product formula at all faces of a connected class with good ends.** The number `e` is the sign of the order of the ends of `b`. -/
theorem localProduct (b : BClass H) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ) (hm : 0 < wordDeg d w) (a a' : BClass H) :
    LocalProduct h Θ hΘ I 𝒪 b eN eP w hm ((ClassIntegrals.endSign (vars hN 𝔉.orbPar) (I.L b.1.2.2.1) (I.L b.1.2.2.2) : ℚ) : ℝ) a a' := by
  classical
  rintro hb v u hv hu rfl rfl cv cu sv su
  have words : ∀ α : Building H 3 (δ.δ 0).δ, ∃ d₀ : Deco 𝔉.basePoint α, EndsGood α → goodWord α d₀.N = I.LN α.cls ∧ goodWord α d₀.P = I.LP α.cls := fun α => by
    obtain ⟨d₁⟩ := Building.Deco.exists_deco le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔉.isBase_basePoint α
    by_cases hg : EndsGood α
    · have hg' := (Building.endsGood_iff α).1 hg
      obtain ⟨d₀, h1, h2⟩ := exists_deco_words d₁ (I.coe_L _ hg'.1) (I.coe_L _ hg'.2)
      exact ⟨d₀, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨d₁, fun h1 => absurd h1 hg⟩
  obtain ⟨dv, wv⟩ := words v
  obtain ⟨du, wu⟩ := words u
  obtain ⟨xv, Tv, fv, hgv, hsv⟩ := h.over.exists_floorData hn hR sv
  obtain ⟨xu, Tu, fu, hgu, hsu⟩ := h.over.exists_floorData hn hR su
  refine (h.faceGerm hN I.coe_L 𝒪 hb eN eP w hm hv hu cv cu sv su dv du fv fu hgv hgu hsv hsu).localProduct hb cv cu wv wu fun a1 a2 a3 a4 => ?_
  have ev := (Building.endsGood_iff v).2 ⟨a1.1, a2.1⟩
  have eu := (Building.endsGood_iff u).2 ⟨a3.1, a4.1⟩
  have kv := fun S : Finset (Fin w.length) => h.exists_floorNumber_eq_classMeasure (Θ := Θ) (hΘ := hΘ) (𝒪 := 𝒪) cv sv a1 a2 fv hgv hsv dv (wv ev).1 (wv ev).2 (Weyl.restrictWord w S)
  have ku := fun S : Finset (Fin w.length) => h.exists_floorNumber_eq_classMeasure (Θ := Θ) (hΘ := hΘ) (𝒪 := 𝒪) cu su a3 a4 fu hgu hsu du (wu eu).1 (wu eu).2 (Weyl.restrictWord w S)
  choose Ev e1 e2 using kv
  choose Fu f1 f2 using ku
  refine ⟨⋂ S, Ev S, iInter_mem.2 e1, ⋂ S, Fu S, iInter_mem.2 f1, fun K hK K' hK' mK mK' => splitValue_congr (fun S => e2 S K (hK.trans (iInter_subset _ S)) mK) fun S => f2 S K' (hK'.trans (iInter_subset _ S)) mK'⟩

/-- The sign of the order of the ends is not `0`. -/
theorem endSign_cast_ne_zero (I : ClassIntegrals hN 𝔉.orbPar odd ℝ) {b : BClass H} (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) :
    ((ClassIntegrals.endSign (vars hN 𝔉.orbPar) (I.L b.1.2.2.1) (I.L b.1.2.2.2) : ℚ) : ℝ) ≠ 0 :=
  Rat.cast_ne_zero.2 (ClassIntegrals.endSign_ne_zero_of_oddOnce hN (by rw [I.coe_L _ eN.1]; exact eN.2) (by rw [I.coe_L _ eP.1]; exact eP.2))

end ConsistentPerturbation

end SFT

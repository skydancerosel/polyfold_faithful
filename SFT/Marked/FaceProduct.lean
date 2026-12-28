import SFT.Marked.InteriorMeasure
import SFT.Marked.RectangleSums

/-!
# The boundary measure of a face as a sum of products of integrals

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Theorem 1.8.1 and 2.2; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorems 9.5.1, 9.5.4 and 15.4.1.

Let `b` be a connected class and `w` a word of closed forms of degree `m > 0`. The solutions of index `m + 1` in the class `b` with two floors, with one piece of the class `a` on the lower and one of the class `a'` on the upper floor, are the face `({a}, {a'})`. Suppose that the product formula `LocalProduct` holds near each pair of interior solutions.

* `exists_isJoin_of_faceLabel`, `faceLabel_of_isJoin`: the points of the face `({a}, {a'})` are the buildings joined from interior solutions of the classes `a` and `a'`.
* **`faceMeasure_face`**: the boundary measure of the face is the sum over the distributions of the marked points and over the matchings of the products of the integrals over the classes `a` and `a'`. The space of pairs is covered by countably many disjoint rectangles, on each of which the formula holds.
* **`faceSum_eq_zero`**: for closed forms, the sum over all pairs of classes is zero, by Stokes' theorem.
* **`faceIdentity_of_localProduct`**: the condition `ClassIntegrals.FaceIdentity`.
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

/-! ## 1. Countably many rectangles -/

/-- A property of pairs of open sets which holds near each point of `P` holds for countably many rectangles which cover `P`. -/
theorem exists_seq_rectangles {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] {P : Set (X × Y)} {G : Set X → Set Y → Prop} (h0 : G ∅ ∅)
    (h : ∀ p ∈ P, ∃ (E : Set X) (F : Set Y), IsOpen E ∧ IsOpen F ∧ p.1 ∈ E ∧ p.2 ∈ F ∧ G E F) :
    ∃ (E : ℕ → Set X) (F : ℕ → Set Y), (∀ k, IsOpen (E k) ∧ IsOpen (F k) ∧ G (E k) (F k)) ∧ ∀ p ∈ P, ∃ k, p.1 ∈ E k ∧ p.2 ∈ F k := by
  classical
  choose! E F h1 h2 h3 h4 h5 using h
  obtain ⟨t, htP, htc, ht⟩ := countable_cover_nhdsWithin (s := P) (f := fun p => E p ×ˢ F p) fun p hp => mem_nhdsWithin_of_mem_nhds (((h1 p hp).prod (h2 p hp)).mem_nhds ⟨h3 p hp, h4 p hp⟩)
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, fun _ => ∅, fun _ => ⟨isOpen_empty, isOpen_empty, h0⟩, fun p hp => ?_⟩
    simpa using ht hp
  · obtain ⟨g, rfl⟩ := htc.exists_eq_range hne
    refine ⟨fun k => E (g k), fun k => F (g k), fun k => ⟨h1 _ (htP ⟨k, rfl⟩), h2 _ (htP ⟨k, rfl⟩), h5 _ (htP ⟨k, rfl⟩)⟩, fun p hp => ?_⟩
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.1 (ht hp)
    exact ⟨k, hk⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

theorem secondCountable_bldSpace : SecondCountableTopology (BldSpace δ) := (buildings_polyfold (buildingsData δ)).2.2.1

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-! ## 2. The points of a face -/

/-- The label of a joined building. -/
theorem faceLabel_of_isJoin {v u α : Building H 3 (δ.δ 0).δ} (hj : IsJoin le_rfl (δ.δ 0).pos v u α) : α.data.top = 1 ∧ α.faceLabel = ({v.cls}, {u.cls}) ∧ v.cls.IsConn ∧ u.cls.IsConn := by
  classical
  obtain ⟨ht, -, p, q, hp, hq, hall, ⟨f⟩, ⟨g⟩⟩ := hj
  refine ⟨ht, Prod.ext ?_ ?_, isConn_of_iso_piece f.symm, isConn_of_iso_piece g.symm⟩
  · have h1 : ((Finset.univ : Finset α.floorPieces).filter fun r => pieceFloor r = 0) = {p} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => (hall r).resolve_right fun e => ?_, fun h => h ▸ hp⟩
      rw [e, hq] at h; exact one_ne_zero h
    refine (floorClasses_eq (Equiv.refl _) (fl := pieceFloor) (c := fun p => (α.piece p).cls) (fun _ => rfl) (fun _ => rfl) 0).trans ?_
    rw [h1]
    exact congrArg (fun a : BClass H => ({a} : Multiset (BClass H))) (cls_eq_of_iso f).symm
  · have h1 : ((Finset.univ : Finset α.floorPieces).filter fun r => pieceFloor r = 1) = {q} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => (hall r).resolve_left fun e => ?_, fun h => h ▸ hq⟩
      rw [e, hp] at h; exact one_ne_zero h.symm
    refine (floorClasses_eq (Equiv.refl _) (fl := pieceFloor) (c := fun p => (α.piece p).cls) (fun _ => rfl) (fun _ => rfl) 1).trans ?_
    rw [h1]
    exact congrArg (fun a : BClass H => ({a} : Multiset (BClass H))) (cls_eq_of_iso g).symm

/-- **A solution with the label `({a}, {a'})` is joined from interior solutions of the classes `a` and `a'`.** -/
theorem ConsistentPerturbation.exists_isJoin_of_faceLabel (h : ConsistentPerturbation R 𝒰 Λ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 1) {a a' : BClass H} (hl : α.faceLabel = ({a}, {a'})) :
    ∃ v u : Building H 3 (δ.δ 0).δ, v.data.top = 0 ∧ u.data.top = 0 ∧ v.cls = a ∧ u.cls = a' ∧ IsSolutionFor 𝒰 Λ v ∧ IsSolutionFor 𝒰 Λ u ∧ IsJoin le_rfl (δ.δ 0).pos v u α := by
  classical
  have key : ∀ (i : ℕ) (a : BClass H), α.floorClasses i = {a} → ∃ p : α.floorPieces, (∀ r : α.floorPieces, pieceFloor r = i ↔ r = p) ∧ (α.piece p).cls = a := fun i a hi => by
    rw [floorClasses_eq (Equiv.refl _) (fl := pieceFloor) (c := fun p => (α.piece p).cls) (fun _ => rfl) (fun _ => rfl) i] at hi
    obtain ⟨p, hp, hpa⟩ := Multiset.map_eq_singleton.1 hi
    refine ⟨p, fun r => ?_, hpa⟩
    have h1 := Finset.val_eq_singleton_iff.1 hp
    refine Iff.trans ?_ ((Finset.ext_iff.1 h1 r).trans Finset.mem_singleton)
    simp
  obtain ⟨p, hp, hpa⟩ := key 0 a (congrArg Prod.fst hl)
  obtain ⟨q, hq, hqa⟩ := key 1 a' (congrArg Prod.snd hl)
  refine ⟨α.piece p, α.piece q, top_pieceBuilding _ _ p, top_pieceBuilding _ _ q, hpa, hqa, h.isSol_piece hα p, h.isSol_piece hα q, ht, stdCyl_iff.2 ((h.solution_iff α).1 hα).1, p, q, (hp p).2 rfl, (hq q).2 rfl, fun r => ?_, ⟨.refl _⟩, ⟨.refl _⟩⟩
  have h1 : pieceFloor r ≤ 1 := ht ▸ α.isBuilding.floor_le _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h2 | h2
  · exact Or.inl ((hp r).1 h2)
  · exact Or.inr ((hq r).1 h2)

/-- The building over a point of the boundary. -/
theorem exists_solution_of_bdOver (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {b : BClass H} {m : ℕ} (q : R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) :
    ∃ (y : R.S.A.Obj) (α : Building H 3 (δ.δ 0).δ), R.S.A.X.π y = q.1 ∧ R.g y = buildingClass δ α ∧ α.cls = b ∧ IsSolutionFor 𝒰 Λ α := by
  obtain ⟨y, hy, hyq⟩ := q.2
  have h1 : y ∈ EpGroupoid.supp ((indexClassPart R 𝒰 b (m + 1 : ℕ)).indicator (modelTheta R Λ)) := (supp_boundaryTheta_subset _ hy).2
  rw [supp_indicator] at h1
  obtain ⟨α, hα, hb, hs⟩ := exists_solution_of_mem hn hR (indexClassPart_subset _ h1.1) h1.2
  exact ⟨y, α, hyq, hα, hb, hs⟩

/-! ## 3. The measure of a face -/

section Face

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (h : ConsistentPerturbation R 𝒰 Λ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))
  {hN : H.IsNondegenerate} {odd : τ → Prop} (I : ClassIntegrals hN 𝔉.orbPar odd ℝ) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 I.L)
  {b : BClass H} {eN : GoodEnds 𝔉.orbPar b.1.2.2.1} {eP : GoodEnds 𝔉.orbPar b.1.2.2.2} {w : List τ} {hm : 0 < wordDeg d w} {e : ℝ}

/-- The points over joined buildings lie in the face. -/
theorem bdPart_joinSet_subset {m : ℕ} (a a' : BClass H) (K K' : Set (BldSpace δ)) :
    bdPart R 𝒰 Λ b m (joinSet a a' K K') ⊆ R.S.A.baseEP.face (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ) (objLabel R) ({a}, {a'}) := by
  rintro q ⟨v, u, α, hz, -, -, rfl, rfl, -, -, hj⟩
  obtain ⟨y, -, hyq⟩ := q.2
  have hy : R.g y = buildingClass δ α := by rw [← hz, ← hyq]
  obtain ⟨h1, h2, -⟩ := faceLabel_of_isJoin hj
  exact (ConsistentPerturbation.mem_face_iff hyq hy).2 ⟨h1, h2⟩

open Classical in
/-- **The boundary measure of the face `({a}, {a'})`** is the sum over the distributions of the marked points and over the matchings of the products of the integrals over the two classes. -/
theorem faceMeasure_face (hb : b.IsConn) {a a' : BClass H} (hloc : LocalProduct h Θ hΘ I 𝒪 b eN eP w hm e a a') :
    faceMeasure h 𝒪 Θ hΘ b eN eP w hm (R.S.A.baseEP.face (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ) (objLabel R) ({a}, {a'})) =
      e * ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch (I.LP a) (I.LN a') with M.dom.Nonempty ∧ I.joinCls a a' M = b,
        (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (I.faceWeight a a' M : ℝ) *
          (classMeasure h 𝒪 Θ hΘ a (Weyl.restrictWord w S) univ * classMeasure h 𝒪 Θ hΘ a' (Weyl.restrictWord w Sᶜ) univ) := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  have : BorelSpace (BldSpace δ) := ⟨rfl⟩
  have : SecondCountableTopology (BldSpace δ) := secondCountable_bldSpace
  let V := indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)
  let _ : MeasurableSpace (R.S.A.baseEP.bdOver V (modelTheta R Λ)) := R.S.A.baseEP.bdSigma (wordDeg d w) V (modelTheta R Λ)
  by_cases hconn : a.IsConn ∧ a'.IsConn
  swap
  · have h1 : R.S.A.baseEP.face V (modelTheta R Λ) (objLabel R) ({a}, {a'}) = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => hconn ?_
      obtain ⟨y, α, hyq, hα, -, hs⟩ := exists_solution_of_bdOver hn hR q
      obtain ⟨ht, hl⟩ := (ConsistentPerturbation.mem_face_iff hyq hα).1 hq
      obtain ⟨v, u, -, -, rfl, rfl, -, -, hj⟩ := h.exists_isJoin_of_faceLabel hs ht hl
      exact (faceLabel_of_isJoin hj).2.2
    rw [h1, VectorMeasure.empty, Finset.sum_eq_zero, mul_zero]
    refine fun S _ => Finset.sum_eq_zero fun M _ => mul_eq_zero_of_right _ ?_
    rcases not_and_or.1 hconn with h2 | h2
    · rw [classMeasure, dif_neg fun h3 => h2 h3.1, zero_mul]
    · exact mul_eq_zero_of_right _ (dif_neg fun h3 => h2 h3.1)
  choose f I₁ hI₁ hI₁s hf hfe using fun S : Finset (Fin w.length) => exists_classMeasure h 𝒪 Θ hΘ a (Weyl.restrictWord w S)
  choose g I₂ hI₂ hI₂s hg hge using fun S : Finset (Fin w.length) => exists_classMeasure h 𝒪 Θ hΘ a' (Weyl.restrictWord w Sᶜ)
  -- countably many rectangles
  let G : Set (BldSpace δ) → Set (BldSpace δ) → Prop := fun E F => ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet K → MeasurableSet K' →
      MeasurableSet (bdPart R 𝒰 Λ b (wordDeg d w) (joinSet a a' K K')) ∧
      faceMeasure h 𝒪 Θ hΘ b eN eP w hm (bdPart R 𝒰 Λ b (wordDeg d w) (joinSet a a' K K')) =
        e * ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch (I.LP a) (I.LN a') with M.dom.Nonempty ∧ I.joinCls a a' M = b,
          (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (I.faceWeight a a' M : ℝ) *
            (classMeasure h 𝒪 Θ hΘ a (Weyl.restrictWord w S) K * classMeasure h 𝒪 Θ hΘ a' (Weyl.restrictWord w Sᶜ) K')
  have hG0 : G ∅ ∅ := by
    intro K hK K' hK' hmK _
    obtain rfl := subset_empty_iff.1 hK
    have h1 : bdPart R 𝒰 Λ b (wordDeg d w) (joinSet a a' (∅ : Set (BldSpace δ)) K') = ∅ := eq_empty_of_forall_notMem fun q ⟨v, u, α, _, _, _, _, _, h2, _⟩ => h2
    rw [h1]
    refine ⟨MeasurableSet.empty, ?_⟩
    rw [VectorMeasure.empty, Finset.sum_eq_zero, mul_zero]
    refine fun S _ => Finset.sum_eq_zero fun M _ => mul_eq_zero_of_right _ ?_
    rw [← hfe S _ hmK, VectorMeasure.empty, zero_mul]
  obtain ⟨E, F, hEF, hcov⟩ := exists_seq_rectangles (P := interiorSet 𝒰 Λ a ×ˢ interiorSet 𝒰 Λ a') hG0 (by
    rintro ⟨_, _⟩ ⟨⟨v, rfl, hv, hva, hvs⟩, ⟨u, rfl, hu, hua, hus⟩⟩
    obtain ⟨E, hE, F, hF, hEF⟩ := hloc hb v u hv hu hva hua hconn.1 hconn.2 hvs hus
    exact ⟨interior E, interior F, isOpen_interior, isOpen_interior, mem_interior_iff_mem_nhds.2 hE, mem_interior_iff_mem_nhds.2 hF, fun K hK K' hK' => hEF K (hK.trans interior_subset) K' (hK'.trans interior_subset)⟩)
  obtain ⟨K, L, hK, hL, hsub, hdis, hKL⟩ := exists_disjoint_rectangles E F (fun k => (hEF k).1.measurableSet) fun k => (hEF k).2.1.measurableSet
  have hpart := fun i => (hEF i.1).2.2 (K i) (hsub i).1 (L i) (hsub i).2 (hK i) (hL i)
  -- the face is their disjoint union
  have hface : R.S.A.baseEP.face V (modelTheta R Λ) (objLabel R) ({a}, {a'}) = ⋃ i, bdPart R 𝒰 Λ b (wordDeg d w) (joinSet a a' (K i) (L i)) := by
    refine Subset.antisymm (fun q hq => ?_) (iUnion_subset fun i => bdPart_joinSet_subset _ _ _ _)
    obtain ⟨y, α, hyq, hα, -, hs⟩ := exists_solution_of_bdOver hn hR q
    obtain ⟨ht, hl⟩ := (ConsistentPerturbation.mem_face_iff hyq hα).1 hq
    obtain ⟨v, u, hv, hu, hva, hua, hvs, hus, hj⟩ := h.exists_isJoin_of_faceLabel hs ht hl
    obtain ⟨k, hk1, hk2⟩ := hcov (buildingClass δ v, buildingClass δ u) ⟨⟨v, rfl, hv, hva, hvs⟩, ⟨u, rfl, hu, hua, hus⟩⟩
    obtain ⟨i, hi1, hi2⟩ := hKL k _ _ hk1 hk2
    refine mem_iUnion.2 ⟨i, v, u, α, ?_, hv, hu, hva, hua, hi1, hi2, hj⟩
    rw [← hyq]; exact hα
  have hdisj : Pairwise (Disjoint on fun i => bdPart R 𝒰 Λ b (wordDeg d w) (joinSet a a' (K i) (L i))) := by
    refine fun i j hij => disjoint_left.2 ?_
    rintro q ⟨v, u, α, hz, -, -, -, -, h1, h2, hj⟩ ⟨v', u', α', hz', -, -, -, -, h1', h2', hj'⟩
    obtain ⟨φ⟩ := buildingClass_eq.1 (hz.symm.trans hz')
    obtain ⟨e1, e2⟩ := (hj.iso φ).nonempty_iso hj'
    rw [← buildingClass_eq.2 e1] at h1'
    rw [← buildingClass_eq.2 e2] at h2'
    exact hij (hdis i j _ _ h1 h2 h1' h2')
  rw [hface]
  refine (VectorMeasure.hasSum_of_disjoint_iUnion (v := faceMeasure h 𝒪 Θ hΘ b eN eP w hm) (fun i => (hpart i).1) hdisj).unique ?_
  refine HasSum.congr_fun ?_ fun i => (hpart i).2
  refine (hasSum_sum fun S _ => hasSum_sum fun M _ => HasSum.mul_left _ ?_).mul_left e
  have h1 := (f S).hasSum_mul_rectangles (g S) (hI₁ S) (hI₂ S) (hf S) (hg S) hK hL hdis fun x hx y hy => by
    obtain ⟨k, hk1, hk2⟩ := hcov (x, y) ⟨hI₁s S hx, hI₂s S hy⟩
    exact hKL k _ _ hk1 hk2
  rw [hfe S _ MeasurableSet.univ, hge S _ MeasurableSet.univ] at h1
  exact h1.congr_fun fun i => by rw [hfe S _ (hK i), hge S _ (hL i)]

/-! ## 4. The sum over the faces -/

open Classical in
/-- **The sum over the faces is zero** for closed forms: Stokes' theorem, and the product formula. -/
theorem faceSum_eq_zero (hc : ModuliCompact δ) (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hb : b.IsConn) (he : e ≠ 0) (hloc : ∀ a a', LocalProduct h Θ hΘ I 𝒪 b eN eP w hm e a a') :
    ∑ᶠ p : BClass H × BClass H, ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch (I.LP p.1) (I.LN p.2) with M.dom.Nonempty ∧ I.joinCls p.1 p.2 M = b,
      (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (I.faceWeight p.1 p.2 M : ℝ) *
        (classMeasure h 𝒪 Θ hΘ p.1 (Weyl.restrictWord w S) univ * classMeasure h 𝒪 Θ hΘ p.2 (Weyl.restrictWord w Sᶜ) univ) = 0 := by
  let μ := faceMeasure h 𝒪 Θ hΘ b eN eP w hm
  let F : Multiset (BClass H) × Multiset (BClass H) → ℝ := fun l => μ (R.S.A.baseEP.face (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ) (objLabel R) l)
  let ι : BClass H × BClass H → Multiset (BClass H) × Multiset (BClass H) := fun p => ({p.1}, {p.2})
  have hι : Injective ι := fun p q hpq => Prod.ext (Multiset.singleton_inj.1 (congrArg Prod.fst hpq)) (Multiset.singleton_inj.1 (congrArg Prod.snd hpq))
  have h1 : ∑ l ∈ h.faceLabels hc b, F l = 0 := h.sum_faces_eq_zero hm subset_rfl (𝒪.isOr b _ eN eP) (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) hR hc (evalClass R Θ hΘ w) (epFormsInftyD_evalClass_eq_zero R Θ hΘ hcl w)
  have h2 : ∀ l, l ∉ range ι → F l = 0 := fun l hl => h.boundaryMeasure_evalClass_face_eq_zero Θ hΘ w hm subset_rfl (𝒪.isOr b _ eN eP) _ hR fun ⟨a, a', hla⟩ => hl ⟨(a, a'), hla.symm⟩
  have h3 := fun p : BClass H × BClass H => faceMeasure_face h Θ hΘ I 𝒪 hb (hloc p.1 p.2)
  have h4 : ∀ p, ι p ∉ h.faceLabels hc b → F (ι p) = 0 := fun p hp => by
    have : R.S.A.baseEP.face (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ) (objLabel R) (ι p) = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => hp ?_
      obtain ⟨y, α, hyq, hα, hbα, hs⟩ := exists_solution_of_bdOver hn hR q
      exact (h.finite_faceLabels hc b).mem_toFinset.2 ⟨α, hbα, hs, ((ConsistentPerturbation.mem_face_iff hyq hα).1 hq).2⟩
    simp only [F]
    rw [this, VectorMeasure.empty]
  refine (mul_eq_zero.1 (Eq.trans ?_ h1)).resolve_left he
  rw [← Finset.sum_preimage ι _ hι.injOn F fun l _ hl => h2 l hl, finsum_eq_sum_of_support_subset (s := (h.faceLabels hc b).preimage ι hι.injOn), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun p _ => (h3 p).symm
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_preimage]
    by_contra h5
    exact hp ((mul_eq_zero.1 ((h3 p).symm.trans (h4 p h5))).resolve_left he)

open Classical in
/-- **The identity of the faces.** Let the integrals `c(a, w)` be those of the forms `Ω_w` over the solutions in the class `a`. If the product formula holds near the pairs of interior solutions, for all words of positive degree, and the identity holds for the words of degree `0`, then `FaceIdentity` holds. -/
theorem faceIdentity_of_localProduct (hc : ModuliCompact δ) (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hI : ∀ a w, I.c a w = classMeasure h 𝒪 Θ hΘ a w univ)
    (hloc : ∀ (b : BClass H), b.IsConn → ∀ (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ), b.1.2.1 = w.length → Weyl.MarkedPieces.IsFree odd w → ∀ hm : 0 < wordDeg d w,
      ∃ e : ℝ, e ≠ 0 ∧ ∀ a a', LocalProduct h Θ hΘ I 𝒪 b eN eP w hm e a a')
    (h0 : ∀ b : BClass H, b.IsConn → GoodEnds 𝔉.orbPar b.1.2.2.1 → GoodEnds 𝔉.orbPar b.1.2.2.2 → ∀ w : List τ, b.1.2.1 = w.length → Weyl.MarkedPieces.IsFree odd w → wordDeg d w = 0 →
      ∑ᶠ p : BClass H × BClass H, ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch (I.LP p.1) (I.LN p.2) with M.dom.Nonempty ∧ I.joinCls p.1 p.2 M = b,
        (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (I.faceWeight p.1 p.2 M : ℝ) *
          (I.c p.1 (Weyl.restrictWord w S) * I.c p.2 (Weyl.restrictWord w Sᶜ)) = 0) : I.FaceIdentity d := by
  intro b hb eN eP w hw hfree
  rcases Nat.eq_zero_or_pos (wordDeg d w) with hm | hm
  · exact h0 b hb eN eP w hw hfree hm
  · obtain ⟨e, he, hl⟩ := hloc b hb eN eP w hw hfree hm
    simp only [hI]
    exact faceSum_eq_zero h Θ hΘ I 𝒪 hc hcl hb he hl

end Face

end SFT

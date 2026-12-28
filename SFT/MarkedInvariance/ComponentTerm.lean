import SFT.MarkedInvariance.ComponentCount
import SFT.MarkedInvariance.GlobalProportional
import SFT.MarkedInvariance.UnionGermPoint
import SFT.MarkedInvariance.UnionGermIndex

/-!
# The local union formula for one component

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

Let `α = b ⊔ c` be a solution with one floor, `b_i` a component of `b`, and `a`, `b'` the classes of `b_i ⊔ c` and `(b ∖ b_i) ⊔ c`.

* `blockSplitSum`: the sum `± ∑_S ± μ_a^{w|S}(V', K) μ_{b'}^{w|Sᶜ}(V, K')` over the splittings of the word `w`.
* `eventually_term_eq_zero`: for small sets the terms vanish whose degrees are not the dimensions at the parts.
* **`eventually_component`**: `κ(V') · (1/#Aut (b_i ⊔ c)) (1/#Aut ((b ∖ b_i) ⊔ c)) · ∫ τ ∧ Ω_w = (1/#Aut c) · blockSplitSum`, for the integral over the objects near `x` with the value of the sphere in `V` and the two parts in `K`, `K'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-- The three Borel sets of a small quadruple. -/
def BorelSets (t : Set Q × Set Q × Set (BldSpace δ) × Set (BldSpace δ)) : Prop :=
  MeasurableSet[borel Q] t.1 ∧ MeasurableSet[borel Q] t.2.1 ∧ MeasurableSet[borel (BldSpace δ)] t.2.2.1 ∧ MeasurableSet[borel (BldSpace δ)] t.2.2.2

variable (h : PerturbationOver R 𝒰 Λ) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hP : UnionPerturbation 𝒰 Λ) (e : E ≃L[ℝ] Par k) (hk : 0 < k)
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hN : H.IsNondegenerate) {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

/-- The signed sum over the splittings of the word `w` of the products of the measures for the two parts. -/
def blockSplitSum (q₀ : Q) (a b' b : BClass H) (w : List τ) (t : Set Q × Set Q × Set (BldSpace δ) × Set (BldSpace δ)) : ℝ :=
  (unionListSign hN 𝔉.orbPar L a b' b : ℝ) * ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
    (blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a (Weyl.restrictWord w S) (fixSet δ t.2.1 ∩ normalSet q₀ t.2.2.1) * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη b' (Weyl.restrictWord w Sᶜ) (fixSet δ t.1 ∩ normalSet q₀ t.2.2.2))

variable {α : Building H 3 (δ.δ 0).δ} (hm : α.IsMarked) (ht : α.data.top = 0) (hα : IsSolutionFor 𝒰 Λ α) {q : Q} (hq : α.HasMarkValue q) (i : α.dom.PieceIdx) (hi : i ≠ sphereIdx hm)

include hs hz hP hα hq in
/-- **The terms whose degrees are not the dimensions at the parts** are `0` for small sets. -/
theorem eventually_term_eq_zero (q₀ : Q) {y₀ y₁ : R.S.A.Obj} (h₀ : R.g y₀ = buildingClass δ (comp hm ht i)) (h₁ : R.g y₁ = buildingClass δ (rest hm ht i hi)) (v v' : List τ)
    (hv : ¬ (y₀ ∈ indexClassPart R 𝒰 (comp hm ht i).cls (k + wordDeg d v : ℕ) ∧ y₁ ∈ indexClassPart R 𝒰 (rest hm ht i hi).cls (k + wordDeg d v' : ℕ))) :
    ∀ᶠ t in smallL q (setSphereClass (buildingClass δ (comp hm ht i)) q₀ : BldSpace δ) (setSphereClass (buildingClass δ (rest hm ht i hi)) q₀ : BldSpace δ),
      blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (comp hm ht i).cls v (fixSet δ t.2.1 ∩ normalSet q₀ t.2.2.1) * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (rest hm ht i hi).cls v' (fixSet δ t.1 ∩ normalSet q₀ t.2.2.2) = 0 := by
  obtain ⟨s0, s1, sv⟩ := parts_solution hs hz hP hm ht hα i hi
  rcases not_and_or.1 hv with h2 | h2
  · obtain ⟨A, hA, K₀, hK₀, h3⟩ := exists_normal_eq_zero h hs hz 𝒪 hρ Θ β hΘ hβ η hη q₀ v s0 (sv q hq).1 h₀ h2
    refine (eventually_smallL (Φ := fun V V' K K' => blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (comp hm ht i).cls v (fixSet δ V' ∩ normalSet q₀ K) * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (rest hm ht i hi).cls v' (fixSet δ V ∩ normalSet q₀ K') = 0)).2 ⟨A, hA, K₀, hK₀, univ, univ_mem, fun V _ V' hV' K hK K' _ => ?_⟩
    rw [h3 V' hV' K hK, zero_mul]
  · obtain ⟨A, hA, K₁, hK₁, h3⟩ := exists_normal_eq_zero h hs hz 𝒪 hρ Θ β hΘ hβ η hη q₀ v' s1 (sv q hq).2 h₁ h2
    refine (eventually_smallL (Φ := fun V V' K K' => blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (comp hm ht i).cls v (fixSet δ V' ∩ normalSet q₀ K) * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (rest hm ht i hi).cls v' (fixSet δ V ∩ normalSet q₀ K') = 0)).2 ⟨A, hA, univ, univ_mem, K₁, hK₁, fun V hV V' _ K _ K' hK' => ?_⟩
    rw [h3 V hV K' hK', mul_zero]

/-- The local integral depends only on the points of the sheets in the set. -/
theorem localInteg_congr_points {a : BClass H} {m : ℕ} {x₀ : R.S.A.X.PObj.Level 1} (C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀)) (α : R.S.A.baseEP.X.epForms m) (hm : 0 < m)
    {D D' : Set R.S.A.Obj} (h : ∀ i, ∀ y ∈ C.M i, y ∈ D ↔ y ∈ D') : localInteg C α D = localInteg C α D' :=
  (localInteg_eq C α hm D).trans ((structInteg_congr_sheets _ _ C h).trans (localInteg_eq C α hm D').symm)

/-- **Near an object over a building with one floor all buildings have one floor.** -/
theorem eventually_top {α : Building H 3 (δ.δ 0).δ} (ht : α.data.top = 0) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) : ∀ᶠ y in 𝓝 x, ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = 0 := by
  have h1 : R.S.A.X.PObj.degIndex x = 0 := (degIndex_eq_top hx).trans ht
  filter_upwards [Polyfold.lemma_2_4_3 R.S.A.X.PObj x] with y hy γ hγ
  have h2 : R.S.A.X.PObj.degIndex y = γ.data.top := degIndex_eq_top hγ
  omega

/-- The weights `1/#Aut` of the sphere of a splitting and of the sphere of the building agree. -/
theorem wt_common : wt (Building.part ((isSplit_comp hm ht i hi).isPart_inter ht)) = wt (Building.sph hm ht) := by
  have h1 : (buildingClass δ (Building.part ((isSplit_comp hm ht i hi).isPart_inter ht)) : BldSpace δ) = buildingClass δ (Building.sph hm ht) :=
    buildingClass_part_congr ((inter_comm _ _).trans (rest_union_comp hm i hi).2) _ _
  obtain ⟨f⟩ := buildingClass_eq.1 h1
  exact wt_congr f

include h hs hz hP e hk hN hα hq in
set_option maxHeartbeats 6400000 in
-- the types of the structures are large
/-- **The local union formula for one component.** -/
theorem eventually_component {q₀ : Q} (hG : UnionGermFormula (Λ := Λ) hN 𝒪 hρ Θ β hΘ hβ η hη q₀) (hC : CutsOnto R 𝒰 Λ 𝔉.orbPar) (hok : α.cls.EndsOK 𝔉.orbPar) {x : R.S.A.X.PObj.Level 1} (hxs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α)
    (f : UnionCuts R (isSplit_comp hm ht i hi) x) (w : List τ) {p p' : ℕ} (hpp : p' + p = wordDeg d w)
    (C : R.S.A.X.OrientedTameStructure (k + wordDeg d w) ((indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x))
    (hCr : C.Represents (extT (indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o α.cls (k + wordDeg d w)))))
    (hCm : ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + wordDeg d w)).msheets) (hCU : ∀ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∃ W ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ y ∈ C.U, R.g y ∈ W → y ∈ Y)
    (htop : ∀ y ∈ C.U, ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = 0)
    (hpair : ∀ y ∈ C.U, ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → ((R.g (f.cutAt 0 y) : BldSpace δ), (R.g (f.cutAt 1 y) : BldSpace δ)) ∈ γ.partPairs)
    (hx0 : R.S.A.X.PObj.levelVal 1 (f.xb 0) ∈ indexClassPart R 𝒰 (comp hm ht i).cls (k + p : ℕ)) (hx1 : R.S.A.X.PObj.levelVal 1 (f.xb 1) ∈ indexClassPart R 𝒰 (rest hm ht i hi).cls (k + p' : ℕ)) :
    ∀ᶠ t in smallL q (setSphereClass (buildingClass δ (comp hm ht i)) q₀ : BldSpace δ) (setSphereClass (buildingClass δ (rest hm ht i hi)) q₀ : BldSpace δ), BorelSets t →
      kappaSet h 𝒪 hρ Θ β hΘ hβ η hη t.2.1 * ((wt (comp hm ht i) : ℝ) * wt (rest hm ht i hi) * localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ (cutSet f q₀ t.1 t.2.2.1 t.2.2.2)) =
        (wt (Building.sph hm ht) : ℝ) * blockSplitSum h hN 𝒪 hρ Θ β hΘ hβ η hη q₀ (comp hm ht i).cls (rest hm ht i hi).cls α.cls w t := by
  have hW := isSplit_comp hm ht i hi
  obtain ⟨s0, s1, sv⟩ := parts_solution hs hz hP hm ht hα i hi
  obtain ⟨ok0, ok1⟩ := hW.endsOK ht hok
  have sc := hP.inter ht hW hα
  have ic := f.inv_common h hP hn hR
  have cc := cls_sphere ic (hz _ sc)
  -- the local structures at the parts and at the sphere
  obtain ⟨C₀, a1, a2, -, -, a3⟩ := exists_normal_struct h hs hz 𝒪 hρ Θ β hΘ hβ η hη q₀ p (by omega) s0 ok0 (sv q hq).1 f.g_xb_zero hx0 univ_mem
  obtain ⟨C₁, b1, b2, -, -, b3⟩ := exists_normal_struct h hs hz 𝒪 hρ Θ β hΘ hβ η hη q₀ p' (by omega) s1 ok1 (sv q hq).2 f.g_xb_one hx1 univ_mem
  obtain ⟨C₂, c1, c2, c3⟩ := exists_sphere_eq_localInteg h hs hz hP e hk 𝒪 hρ Θ β hΘ hβ η hη q₀ sc ic cc (hasMarkValue_part _ hq) (x := f.xc) f.common
  obtain ⟨Vx, hVx, Y₀, hY₀, Y₁, hY₁, Y₂, hY₂, A, hA, K₀, hK₀, K₁, hK₁, -, -, -, -, main⟩ := hG α hm _ _ hW ht hα hok q hq x hxs hx f w p p' hpp C hCr (fun _ => hCm) C₀ a1 (fun _ => a2) C₁ b1 (fun _ => b2) C₂ c1 (fun _ => c2) hx0 hx1
  rw [f.g_xb_zero] at hK₀
  rw [f.g_xb_one] at hK₁
  -- the formula of the sheets
  have e1 := (eventually_smallL (B := BldSpace δ)).2 ⟨A, hA, K₀, hK₀, K₁, hK₁, main⟩
  -- the objects of the sheets
  obtain ⟨W, hW', hWV⟩ := hCU Vx hVx
  obtain ⟨A', hA', K₀', hK₀', K₁', hK₁', hnear⟩ := exists_nhds_pairNum hn hR h hs hz hP hC hok q₀ hm ht hα hq i hi hW'
  have e2 : ∀ᶠ t in smallL q (setSphereClass (buildingClass δ (comp hm ht i)) q₀ : BldSpace δ) (setSphereClass (buildingClass δ (rest hm ht i hi)) q₀ : BldSpace δ),
      localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ (cutSet f q₀ t.1 t.2.2.1 t.2.2.2) = localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ {a ∈ Vx | R.g a ∈ valueSet δ t.1 ∧ R.g (f.cutAt 0 a) ∈ normalSet q₀ t.2.2.1 ∧ R.g (f.cutAt 1 a) ∈ normalSet q₀ t.2.2.2} := by
    refine (eventually_smallL (Φ := fun V V' K K' => localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ (cutSet f q₀ V K K') = localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ {a ∈ Vx | R.g a ∈ valueSet δ V ∧ R.g (f.cutAt 0 a) ∈ normalSet q₀ K ∧ R.g (f.cutAt 1 a) ∈ normalSet q₀ K'})).2
      ⟨A', hA', K₀', hK₀', K₁', hK₁', fun V hV V' _ K hK K' hK' => localInteg_congr_points C _ (by omega) fun j y hy => ?_⟩
    obtain ⟨γ, g1, g2, g3⟩ := exists_solution_of_sheet hn hR C hy
    have hyU := C.subset_U j hy
    have gt := htop y hyU γ g1
    have g4 : R.g y ∈ fixSet δ V ↔ R.g y ∈ valueSet δ V := by rw [g1]; exact mem_fixSet_iff_valueSet hs hz g3 V
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨hWV y hyU ?_, g4.1 h1, h2, h3⟩
      have hI : (R.g y : BldSpace δ) ∈ interiorSet 𝒰 Λ α.cls := ⟨γ, g1, gt, g2, g3⟩
      have h4 := (mem_fixSet_iff_markValue q₀ (interiorSet_subset_fixSet hs hz _ hI) V).1 h1
      rw [g1] at h4 ⊢
      refine hnear γ gt g3 (hV h4) (Nat.pos_iff_ne_zero.1 ?_)
      refine (@Multiset.countP_pos _ _ (fun _ => Classical.propDecidable _) _).2 ⟨_, (congrArg (_ ∈ ·) (classPairs_buildingClass γ)).mpr (hpair y hyU γ g1), hK h2, hK' h3⟩
    · exact fun h1 => ⟨g4.2 h1.2.1, h1.2.2⟩
  -- the measures at the sphere
  obtain ⟨A₂, hA₂, h2⟩ := c3 Y₂ hY₂
  have e3 := (eventually_smallL (B := BldSpace δ) (P₀ := setSphereClass (buildingClass δ (comp hm ht i)) q₀) (P₁ := setSphereClass (buildingClass δ (rest hm ht i hi)) q₀)).2 ⟨A₂, hA₂, univ, univ_mem, univ, univ_mem, fun V _ V' hV' K _ K' _ => h2 V' hV'⟩
  -- the terms of the sum
  have e4 : ∀ S : Finset (Fin w.length), ∀ᶠ t in smallL q (setSphereClass (buildingClass δ (comp hm ht i)) q₀ : BldSpace δ) (setSphereClass (buildingClass δ (rest hm ht i hi)) q₀ : BldSpace δ), BorelSets t →
      (wt (comp hm ht i) : ℝ) * wt (rest hm ht i hi) * (if hS : wordDeg d (Weyl.restrictWord w S) = p ∧ wordDeg d (Weyl.restrictWord w Sᶜ) = p' then (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
            (localInteg C₀ (castForm (congrArg (k + ·) hS.1) ⟨sphereBlockForm R hρ Θ β η (Weyl.restrictWord w S), sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη _⟩) {a ∈ Y₀ | R.g a ∈ valueSet δ t.2.1 ∧ R.g a ∈ normalSet q₀ t.2.2.1} *
              localInteg C₁ (castForm (congrArg (k + ·) hS.2) ⟨sphereBlockForm R hρ Θ β η (Weyl.restrictWord w Sᶜ), sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη _⟩) {a ∈ Y₁ | R.g a ∈ valueSet δ t.1 ∧ R.g a ∈ normalSet q₀ t.2.2.2}) else 0) =
        (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (comp hm ht i).cls (Weyl.restrictWord w S) (fixSet δ t.2.1 ∩ normalSet q₀ t.2.2.1) * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (rest hm ht i hi).cls (Weyl.restrictWord w Sᶜ) (fixSet δ t.1 ∩ normalSet q₀ t.2.2.2)) := fun S => by
    by_cases hS : wordDeg d (Weyl.restrictWord w S) = p ∧ wordDeg d (Weyl.restrictWord w Sᶜ) = p'
    · obtain ⟨B₀, hB₀, N₀, hN₀, m0⟩ := a3 _ hS.1 Y₀ hY₀
      obtain ⟨B₁, hB₁, N₁, hN₁, m1⟩ := b3 _ hS.2 Y₁ hY₁
      have z0 := (eventually_smallL (B := BldSpace δ) (Φ := fun V V' K K' => V ⊆ B₁ ∧ V' ⊆ B₀ ∧ K ⊆ N₀ ∧ K' ⊆ N₁)).2 ⟨B₀ ∩ B₁, inter_mem hB₀ hB₁, N₀, hN₀, N₁, hN₁, fun V hV V' hV' K hK K' hK' => ⟨hV.trans inter_subset_right, hV'.trans inter_subset_left, hK, hK'⟩⟩
      filter_upwards [z0] with t ⟨t1, t2, t3, t4⟩ ⟨u1, u2, u3, u4⟩
      rw [dif_pos hS, m0 _ t2 _ t3 u2 u3, m1 _ t1 _ t4 u1 u4]
      ring
    · have z1 := eventually_term_eq_zero h hs hz hP 𝒪 hρ Θ β hΘ hβ η hη hm ht hα hq i hi q₀ f.g_xb_zero f.g_xb_one (Weyl.restrictWord w S) (Weyl.restrictWord w Sᶜ) fun h1 => hS ?_
      · filter_upwards [z1] with t ht' _
        rw [dif_neg hS, ht', mul_zero, mul_zero]
      · obtain ⟨m, hm'⟩ := h.exists_dim hn hR s0
        obtain ⟨m', hm''⟩ := h.exists_dim hn hR s1
        have d1 := h.dim_eq_of_mem hn hR s0 hm' f.g_xb_zero h1.1
        have d2 := h.dim_eq_of_mem hn hR s0 hm' f.g_xb_zero hx0
        have d3 := h.dim_eq_of_mem hn hR s1 hm'' f.g_xb_one h1.2
        have d4 := h.dim_eq_of_mem hn hR s1 hm'' f.g_xb_one hx1
        constructor <;> omega
  filter_upwards [e1, e2, e3, eventually_all.2 e4] with t t1 t2 t3 t4 ⟨u1, u2, u3, u4⟩
  have t1' := t1 u1 u2 u3 u4
  rw [t2, t3 u2, wt_common hm ht i hi]
  unfold blockSplitSum
  rw [← Finset.sum_congr rfl fun S _ => t4 S ⟨u1, u2, u3, u4⟩, ← Finset.mul_sum]
  linear_combination (wt (Building.sph hm ht) : ℝ) * ((wt (comp hm ht i) : ℝ) * wt (rest hm ht i hi)) * t1'

end SFT

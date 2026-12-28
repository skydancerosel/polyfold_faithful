import SFT.MarkedInvariance.UnionCoords
import SFT.MarkedInvariance.ShiftSheets
import SFT.Marked.FloorNumbers

/-!
# The sheets do not depend on the value of the constant sphere

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.1 and 9.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18.

* `GraphChart.eventually_frameSgn`: the sign of an oriented sheet is constant near an interior point.
* `SphereCoords.contAlong`: the derivative of the coordinates is continuous along the sheets.
* **`PerturbationOver.hasShiftInvariance`**: in the coordinates (value of the sphere, rest) the sheets near an object over a solution with one floor are invariant under small changes of the value, with their orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

universe u

section Sign

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {m : ℕ} {N : Set X}

/-- **The sign of an oriented sheet is constant near each point.** -/
theorem eventually_frameSgn (c : P.GraphChart m N) (hN : P.IsSubmanifoldOfDim N m) (o : P.SubmanifoldOrientation N m) {y : X} (hy : y ∈ N) (hd : c.dom ∈ 𝓝 (c.coord y)) :
    ∀ᶠ u in 𝓝 (c.coord y), c.frameSgn o.tangent (c.q u) = c.frameSgn o.tangent (c.q (c.coord y)) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact .of_forall fun u => by rw [Subsingleton.elim u (c.coord y)]
  have hq : ∀ {A : Set X}, A ∈ 𝓝 y → ∀ᶠ u in 𝓝 (c.coord y), c.q u ∈ A := fun hA => by
    have h1 := (c.continuousOn_q _ (c.coord_mem_dom hy)).continuousAt hd
    rw [ContinuousAt, c.q_coord' hy] at h1
    exact h1 hA
  obtain ⟨V, d, hV, hyV, hdc, hsign⟩ := c.exists_local_sign hN.1 hm o hy
  have h1 : ∀ᶠ z in 𝓝[N ∩ V] y, (0 < d z ↔ 0 < d y) := by
    have h2 := hdc y ⟨hy, hyV⟩
    rcases lt_or_gt_of_ne (hsign y ⟨hy, hyV⟩).1 with h3 | h3
    · filter_upwards [h2.eventually (gt_mem_nhds h3)] with z hz using ⟨fun h4 => absurd h4 hz.not_gt, fun h4 => absurd h4 h3.not_gt⟩
    · filter_upwards [h2.eventually (lt_mem_nhds h3)] with z hz using ⟨fun _ => h3, fun _ => hz⟩
  obtain ⟨W, hW, h4⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  filter_upwards [hd, hq hW, hq (hV.mem_nhds hyV)] with u hu huW huV
  rw [c.q_coord' hy, c.frameSgn_tangent, c.frameSgn_tangent]
  exact if_congr (((hsign _ ⟨c.q_mem hu, huV⟩).2.trans (h4 ⟨huW, c.q_mem hu, huV⟩)).trans (hsign y ⟨hy, hyV⟩).2.symm) rfl rfl

end Sign

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

/-- The derivative of the coordinates is continuous along a submanifold. -/
theorem SphereCoords.contAlong {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀) {N : Set R.S.A.Obj} (hN : R.S.A.X.PObj.IsSmoothSubmanifold N) {y : R.S.A.Obj} (hy : y ∈ N) (hyV : y ∈ K.V) :
    ContAlong R.S.A.X.PObj N K.T y := fun φ hφ hyφ e' he hc => by
  have h1 := contAlong_chart hN hy K.isChart hyV.1 φ hφ hyφ e' he hc
  have h2 : ContinuousAt (fun a => fderiv ℝ K.h (K.ψ a)) y :=
    ContinuousAt.comp (g := fderiv ℝ K.h) ((K.contDiffOn.continuousOn_fderiv_of_isOpen K.isOpen_O le_rfl).continuousAt (K.isOpen_O.mem_nhds hyV.2)) (K.ψ.continuousOn_toFun.continuousAt (K.ψ.isOpen_source.mem_nhds hyV.1))
  refine (h2.continuousWithinAt.clm_apply h1).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [he] with a ha
    change fderiv ℝ K.h (K.ψ (R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj (e' a)))) _ = _
    rw [ha]
  · change fderiv ℝ K.h (K.ψ (R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj (e' y)))) _ = _
    rw [he.self_of_nhdsWithin hy]

open Classical in
/-- **The sheets near an object over a solution with one floor are invariant under small changes of the value of the sphere.** -/
theorem PerturbationOver.hasShiftInvariance (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (e : E ≃L[ℝ] Par k) : HasShiftInvariance R 𝒰 Λ e := by
  intro q₁ q₀ x₀ K a p hx₀ C V' hV' hxV' hVC c hc
  rcases isEmpty_or_nonempty C.ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨univ, univ_mem, univ, univ_mem, fun i => hι.elim i⟩
  let P := R.S.A.X.PObj
  let b := P.levelVal 1 x₀
  have hbC := (hVC hxV').1
  have hbI : b ∈ indexClassPart R 𝒰 a p := by
    have h1 : b ∈ EpGroupoid.supp ((indexClassPart R 𝒰 a p).indicator (modelTheta R Λ)) := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure hbC).2 ⟨i₀, C.mem_M i₀⟩
    by_contra h2
    exact lt_irrefl (0 : ℚ) (lt_of_lt_of_eq h1 (indicator_of_notMem h2 _))
  have hd0 : P.degIndex b = 0 := by
    obtain ⟨γ, h1, h2, -⟩ := hx₀
    exact (degIndex_eq_top h1).trans h2
  -- the objects near `b`
  have hnear : ∀ᶠ y in 𝓝 b, y ∈ V' ∧ y ∈ indexClassPart R 𝒰 a p ∧ P.degIndex y = 0 := by
    filter_upwards [hV'.mem_nhds hxV', (h.isOpen_indexClassPart p).mem_nhds hbI, lemma_2_4_3 P b] with y h1 h2 h3
    exact ⟨h1, h2, Nat.le_zero.1 (h3.trans_eq hd0)⟩
  have hsol : ∀ y, y ∈ V' → P.degIndex y = 0 → (∃ i, y ∈ C.M i) → IsOneSol R 𝒰 Λ y := fun y hyV hyd hi => by
    have h1 : 0 < (indexClassPart R 𝒰 a p).indicator (modelTheta R Λ) y := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (hVC hyV).1).2 hi
    have h2 : y ∈ indexClassPart R 𝒰 a p := by
      by_contra h2
      exact lt_irrefl (0 : ℚ) (lt_of_lt_of_eq h1 (indicator_of_notMem h2 _))
    rw [indicator_of_mem h2] at h1
    obtain ⟨T⟩ := ChartTriv.nonempty R y
    have h3 : R.g y = buildingClass δ (T.bld y) := (buildingClass_bld T T.mem).symm
    refine ⟨_, h3, (degIndex_eq_top h3).symm.trans hyd, h3 ▸ h2.1.1, ?_⟩
    rw [← pullΛ_section hR R.hF.1.1 Λ h3]
    exact_mod_cast h1
  have hsheet : ∀ y, y ∈ V' → y ∈ indexClassPart R 𝒰 a p → IsOneSol R 𝒰 Λ y → ∃ i, y ∈ C.M i := fun y hyV hyI hy => by
    obtain ⟨γ, h1, -, h3⟩ := hy
    refine (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (hVC hyV).1).1 ?_
    change 0 < (indexClassPart R 𝒰 a p).indicator (modelTheta R Λ) y
    rw [indicator_of_mem hyI]
    exact h.modelTheta_pos hn hR h3 h1
  let S := fun i => (hc i).imageSheet ((C.orient i).restrict hV').tangent
  have hbN : ∀ i, b ∈ C.M i ∩ V' := fun i => ⟨C.mem_M i, hxV'⟩
  have hred : ∀ i, ∀ y ∈ C.M i ∩ V', P.degIndex y = 0 → ∀ α ∈ P.submanifoldTangent (C.M i ∩ V') y, P.IsReducedVec y α := fun i y hy hyd α hα => by
    have hys : y ∈ P.smoothSet := (C.isSmoothSubmanifold i).subset_smoothSet hy.1
    have h2 : P.levelVal 1 (P.tangentProj α) = y := levelVal_tangentProj_of_mem hα
    have h3 := MPolyfold.isReducedVec_of_degIndex_eq_zero (isTame_rep R) (x := P.tangentProj α) (h2.symm ▸ hys) (h2.symm ▸ hyd) (α := α) rfl
    rwa [h2] at h3
  have hreg : ∀ i, ∀ y ∈ C.M i ∩ V', P.degIndex y = 0 → (c i).dom ∈ 𝓝 ((c i).coord y) ∧ ContinuousAt (S i).dφ ((c i).coord y) := fun i y hy hyd => by
    refine ⟨dom_mem_nhds (c i) (hc i).dim.1 hy (hred i y hy hyd), ?_⟩
    obtain ⟨u, hu, h1, -, h2⟩ := (hc i).regularAt_imageSheet ((C.orient i).restrict hV').tangent hy (hred i y hy hyd) (K.contAlong (hc i).dim.1 hy (hVC hy.2).2)
    have h3 : u = (c i).coord y := by
      rw [← (S i).inv_φ u hu, ← (S i).inv_φ _ ((c i).coord_mem_dom hy)]
      exact congrArg (S i).inv (h1.trans ((hc i).φ_imageSheet _ hy).symm)
    exact h3 ▸ h2
  have hq : ∀ i, Tendsto (c i).q (𝓝 ((c i).coord b)) (𝓝 b) := fun i => by
    have h1 := ((c i).continuousOn_q _ ((c i).coord_mem_dom (hbN i))).continuousAt (hreg i b (hbN i) hd0).1
    rwa [ContinuousAt, (c i).q_coord' (hbN i)] at h1
  have hS : ∀ i, ∃ u₀, (S i).φ u₀ = ((K.F b).1, (K.F b).2) ∧ (S i).dom ∈ 𝓝 u₀ ∧ (∀ᶠ u in 𝓝 u₀, ContinuousAt (S i).dφ u) ∧ ∀ᶠ u in 𝓝 u₀, (S i).sgn u = (S i).sgn u₀ := fun i => by
    refine ⟨(c i).coord b, (hc i).φ_imageSheet _ (hbN i), (hreg i b (hbN i) hd0).1, ?_, eventually_frameSgn (c i) (hc i).dim _ (hbN i) (hreg i b (hbN i) hd0).1⟩
    filter_upwards [(hreg i b (hbN i) hd0).1, (hq i).eventually hnear] with u hu h1
    have h2 := (hreg i _ ((c i).q_mem hu) h1.2.2).2
    rwa [(c i).coord_q hu] at h2
  -- the change of the value
  obtain ⟨W, hW, W₁, hW₁, hsh⟩ := K.shift _ hnear
  have hback : ∀ᶠ z in 𝓝 ((K.F b).1, (K.F b).2), ∀ i, z ∈ (S i).carrier → ∃ y ∈ C.M i ∩ V', y ∈ W ∧ P.degIndex y = 0 ∧ K.F y = z := by
    refine eventually_all.2 fun i => ?_
    have h1 : ∀ᶠ u in 𝓝 ((c i).coord b), (c i).q u ∈ W ∧ P.degIndex ((c i).q u) = 0 := (hq i).eventually (Filter.Eventually.and hW (hnear.mono fun y hy => hy.2.2))
    have h2 := (S i).tendsto_inv ((c i).coord_mem_dom (hbN i)) h1
    rw [show (S i).φ ((c i).coord b) = ((K.F b).1, (K.F b).2) from (hc i).φ_imageSheet _ (hbN i)] at h2
    filter_upwards [mem_nhdsWithin_iff_eventually.1 h2] with z hz hzS
    obtain ⟨u, hu, rfl⟩ := hzS
    have h3 := hz ⟨u, hu, rfl⟩
    rw [mem_preimage, (S i).inv_φ u hu] at h3
    exact ⟨(c i).q u, (c i).q_mem hu, h3.1, h3.2, rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hback
  let _ : MeasurableSpace (Par k × K.G) := borel _
  have : BorelSpace (Par k × K.G) := ⟨rfl⟩
  have : Finite C.ι := Finite.of_fintype _
  obtain ⟨A', hA', B', hB', h1⟩ := Sheet.exists_product_nhds (S := S) hS (inter_mem hA hW₁) hB fun t ht t' ht' g hg hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨y, hy, hyW, hyd, hyF⟩ := hAB ⟨ht.1, hg⟩ i hi
    obtain ⟨y', hy', -, -, hs', hyF'⟩ := hsh y hyW (hsol y hy.2 hyd ⟨i, hy.1⟩) t' ht'.2
    obtain ⟨j, hj⟩ := hsheet y' hy'.1 hy'.2.1 hs'
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [show (S j).carrier = K.F '' (C.M j ∩ V') from (hc j).carrier_imageSheet _]
    exact ⟨y', ⟨hj, hy'.1⟩, hyF'.trans (congrArg (Prod.mk t') (congrArg Prod.snd hyF))⟩
  exact ⟨A', hA', B', hB', fun i t ht t' ht' v hv => h1 i t ht t' ht' v hv⟩

end SFT

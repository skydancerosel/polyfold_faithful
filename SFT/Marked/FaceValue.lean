import SFT.Marked.FaceFormula
import SFT.Marked.LocalCount
import SFT.Marked.FaceForms

/-!
# The boundary measure near one solution with two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), §§9.3, 9.5 and 15.4.

* **`PerturbationOver.measurableSet_bdPart_floorPairSet`**: near a solution with two floors the set of the points of the boundary over the buildings joined from curves in Borel sets `K`, `K'` is a Borel set. For, the classes of the two floors depend continuously on the solution.
* `finrank_ker_of_represents`: at the solutions of index `p` the kernels of the branches have the dimension `p`.
* **`SplitsForm`**, `SplitsOnFaces`: a form `θ` of degree `p + q` is `∑ l, c l • cut_u^*θu l ∧ cut_v^*θv l` on the faces near `x`, for one cut and for all cuts; `splitsOnFaces_evalEp`: `Ω_w` has such a splitting.
* **`PerturbationOver.boundaryMeasure_form_eq`**: the boundary measure of such a form near one solution with two floors; `formMeasureOver`: the measure on a class.
* **`PerturbationOver.boundaryMeasure_bdPart_eq`**, `faceMeasure_bdPart_eq`: the boundary measure of `Ω_w` on this set is `1/#Aut` times `s ∑_I (-1)^{ε(I)} (∫_{K'} Ω_{w|Iᶜ})(∫_K Ω_{w|I})`, with the integrals `floorValue` over the sheets at the two floors; `I` runs over the sets of places with `deg(w|Iᶜ) = p` and
  `deg(w|I) = q`, the dimensions of the solutions at the floors, one of which may be `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {ι : Type} [Fintype ι] {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : 𝒥 → R.S.A.X.PObj.Level 1}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} {O : Set R.S.A.Obj} {bv bu : 𝒥}

namespace PerturbationOver

section Measurable

variable {α : Building H 3 (δ.δ 0).δ} {e : 𝒥 ≃ Fin (α.data.top + 1)}

include h hn hR in
/-- The classes of the floors depend only on the class of the solution. -/
theorem g_cut_eq (hO : CutsOn 𝔤 S α e O) (hfs : ∀ y ∈ O, FloorSplitAt R 𝒰 Λ y) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1) {a : BClass H} {y z : R.S.A.Obj} (hy : y ∈ O) (hz : z ∈ O)
    (hdy : R.S.A.X.PObj.degIndex y = 1) (hdz : R.S.A.X.PObj.degIndex z = 1) (ha : y ∈ classPart R 𝒰 a) (hpos : 0 < modelTheta R Λ y) (hpos' : 0 < modelTheta R Λ z) (hyz : R.g y = R.g z) :
    R.g (𝔤.cut S bu y) = R.g (𝔤.cut S bu z) ∧ R.g (𝔤.cut S bv y) = R.g (𝔤.cut S bv z) := by
  have ha' : z ∈ classPart R 𝒰 a := by have h1 : R.g y ∈ 𝒰 ∩ classSet δ a := ha; rw [hyz] at h1; exact h1
  obtain ⟨γ, h1, h2, h3, h0, h1', h4, h5, h6, -, -⟩ := h.exists_floors hn hR hO hfs hx ht hbv hbu hy hdy ha hpos
  obtain ⟨γ', k1, k2, k3, k0, k1', k4, k5, k6, -, -⟩ := h.exists_floors hn hR hO hfs hx ht hbv hbu hz hdz ha' hpos'
  obtain ⟨f⟩ := buildingClass_eq.1 (h1.symm.trans (hyz.trans k1))
  rw [h5, h6, k5, k6]
  exact ⟨buildingClass_eq.2 (nonempty_iso_floorBlock_of_iso f h1' k1'), buildingClass_eq.2 (nonempty_iso_floorBlock_of_iso f h0 k0)⟩

include h hn hR in
/-- **The buildings joined from `K` and `K'` near the class of `x` form a Borel set of the boundary.** -/
theorem measurableSet_borel_bdPart_floorPairSet (hS : 𝔤.IsCut S) (hO : CutsOn 𝔤 S α e O) (hfs : ∀ y ∈ O, FloorSplitAt R 𝒰 Λ y) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1) {b : BClass H} (m : ℕ) :
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ R.g (R.S.A.X.PObj.levelVal 1 x) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → ∀ K K' : Set (BldSpace δ), MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
      MeasurableSet[borel (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ))] (bdPart R 𝒰 Λ b m (W ∩ floorPairSet K K')) := by
  classical
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  refine ⟨R.g '' O, isOpenMap_g R _ hO.isOpen, ⟨_, hO.mem, rfl⟩, fun W hWW hW K K' mK mK' => ?_⟩
  let Bd := R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)
  let g : Bd → BldSpace δ := fun q => R.S.γ q.1
  have hg : Continuous g := R.S.γ.continuous.comp continuous_subtype_val
  -- the points of the boundary
  have hdeg : ∀ {y z : R.S.A.Obj}, R.g y = R.g z → R.S.A.X.PObj.degIndex y = R.S.A.X.PObj.degIndex z := fun h1 => EP.degIndex_eq_of_π (A := R.S.A.baseEP) ((g_eq_iff R).1 h1)
  have hbd : ∀ (q : Bd) (z : R.S.A.Obj), R.g z = g q → 1 ≤ R.S.A.X.PObj.degIndex z ∧ z ∈ classPart R 𝒰 b ∧ 0 < modelTheta R Λ z := fun q z hz => by
    obtain ⟨y, hy, hq⟩ := q.2
    have hyz : R.g y = R.g z := (congrArg R.S.γ hq).trans hz.symm
    have h1 := supp_boundaryTheta_subset _ hy
    have h2 := h1.2
    rw [supp_indicator] at h2
    obtain ⟨γ, h3, h4, h5⟩ := exists_solution_of_mem hn hR h2.1.1 h2.2
    refine ⟨hdeg hyz ▸ h1.1, ?_, ?_⟩
    · have h6 : R.g y ∈ 𝒰 ∩ classSet δ b := h2.1.1
      rw [hyz] at h6; exact h6
    · have h6 := (h.exists_level hR hF h5 (hyz.symm.trans h3)).choose_spec.2.2.1
      change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
      exact_mod_cast h6
  -- a representative near `x`
  let r : Bd → R.S.A.Obj := fun q => if h1 : g q ∈ R.g '' O then h1.choose else R.S.A.X.PObj.levelVal 1 x
  have hr : ∀ q, g q ∈ R.g '' O → r q ∈ O ∧ R.g (r q) = g q := fun q hq => by
    have h1 : r q = hq.choose := dif_pos hq
    rw [h1]; exact hq.choose_spec
  let Q₁ : Set Bd := {q | g q ∈ R.g '' O ∧ R.S.A.X.PObj.degIndex (r q) = 1}
  have hQ : IsOpen Q₁ := isOpen_iff_mem_nhds.2 fun q hq => by
    have h1 : IsOpen (R.g '' (O ∩ {y | R.S.A.X.PObj.degIndex y < 2})) := isOpenMap_g R _ (hO.isOpen.inter (R.S.A.X.PObj.isOpen_setOf_degIndex_lt 2))
    refine Filter.mem_of_superset ((h1.preimage hg).mem_nhds ⟨r q, ⟨(hr q hq.1).1, by change _ < 2; rw [hq.2]; norm_num⟩, (hr q hq.1).2⟩) ?_
    rintro p ⟨z, ⟨hz, hd⟩, hzp⟩
    have h2 : g p ∈ R.g '' O := ⟨z, hz, hzp⟩
    refine ⟨h2, ?_⟩
    rw [hdeg ((hr p h2).2.trans hzp.symm)]
    exact le_antisymm (Nat.lt_succ_iff.1 hd) (hbd p z hzp).1
  have hcut : ∀ q ∈ Q₁, ∀ z ∈ O, R.g z = g q → R.g (𝔤.cut S bu (r q)) = R.g (𝔤.cut S bu z) ∧ R.g (𝔤.cut S bv (r q)) = R.g (𝔤.cut S bv z) := fun q hq z hz hzq => by
    have h1 := hr q hq.1
    have h2 := hbd q _ h1.2
    exact h.g_cut_eq hn hR hO hfs hx ht hbv hbu h1.1 hz hq.2 (hdeg (hzq.trans h1.2.symm) ▸ hq.2) h2.2.1 h2.2.2 (hbd q z hzq).2.2 (h1.2.trans hzq.symm)
  have hcont : ∀ b' : 𝒥, (∀ q ∈ Q₁, ∀ z ∈ O, R.g z = g q → R.g (𝔤.cut S b' (r q)) = R.g (𝔤.cut S b' z)) → ContinuousOn (fun q => R.g (𝔤.cut S b' (r q))) Q₁ := fun b' hb' q hq => by
    refine tendsto_def.2 fun D hD => ?_
    have h1 := hr q hq.1
    have h2 : ContinuousAt (fun y => R.g (𝔤.cut S b' y)) (r q) := (continuous_g R).continuousAt.comp ((hS.isScSmoothOn_cut b').continuousOn.continuousAt ((𝔤.isOpen_cutDom S).mem_nhds (hO.subset h1.1)))
    obtain ⟨N, hN, hNo, hrN⟩ := _root_.mem_nhds_iff.1 (inter_mem (hO.isOpen.mem_nhds h1.1) (h2.preimage_mem_nhds hD))
    refine mem_nhdsWithin.2 ⟨g ⁻¹' (R.g '' N), (isOpenMap_g R _ hNo).preimage hg, ⟨r q, hrN, h1.2⟩, ?_⟩
    rintro p ⟨⟨z, hz, hzp⟩, hp⟩
    change R.g (𝔤.cut S b' (r p)) ∈ D
    rw [hb' p hp z (hN hz).1 hzp]
    exact (hN hz).2
  have mb : ∀ (f : Bd → BldSpace δ), ContinuousOn f Q₁ → ∀ {K : Set (BldSpace δ)}, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel Bd] (Q₁ ∩ f ⁻¹' K) := fun f hf K mK => by
    let _ : MeasurableSpace Bd := borel Bd
    have _ : BorelSpace Bd := ⟨rfl⟩
    let _ : MeasurableSpace (BldSpace δ) := borel _
    have _ : BorelSpace (BldSpace δ) := ⟨rfl⟩
    have h1 := (continuousOn_iff_continuous_restrict.1 hf).measurable mK
    have h2 := MeasurableSet.subtype_image hQ.measurableSet h1
    convert h2 using 1
    ext q
    exact ⟨fun hq => ⟨⟨q, hq.1⟩, hq.2, rfl⟩, fun ⟨z, hz, hzx⟩ => hzx ▸ ⟨z.2, hz⟩⟩
  have hset : bdPart R 𝒰 Λ b m (W ∩ floorPairSet K K') = (Q₁ ∩ g ⁻¹' W) ∩ ((Q₁ ∩ (fun q => R.g (𝔤.cut S bu (r q))) ⁻¹' K') ∩ (Q₁ ∩ (fun q => R.g (𝔤.cut S bv (r q))) ⁻¹' K)) := by
    have h1 : ∀ q ∈ Q₁, (g q ∈ floorPairSet K K' ↔ R.g (𝔤.cut S bu (r q)) ∈ K' ∧ R.g (𝔤.cut S bv (r q)) ∈ K) := fun q hq => by
      have h1 := hr q hq.1
      have h2 := hbd q _ h1.2
      rw [← h1.2]
      exact h.mem_floorPairSet_iff hn hR hO hfs hx ht hbv hbu h1.1 hq.2 h2.2.1 h2.2.2
    ext q
    constructor
    · rintro ⟨h2, h3⟩
      have h4 : q ∈ Q₁ := by
        have h5 := hr q (hWW h2)
        refine ⟨hWW h2, ?_⟩
        obtain ⟨γ, k1, -, k8, -⟩ := h3
        exact (degIndex_eq_top (h5.2.trans k1)).trans k8
      have h5 := (h1 q h4).1 h3
      exact ⟨⟨h4, h2⟩, ⟨h4, h5.1⟩, h4, h5.2⟩
    · rintro ⟨⟨h4, h2⟩, ⟨-, h5⟩, -, h6⟩
      exact ⟨h2, (h1 q h4).2 ⟨h5, h6⟩⟩
  rw [hset]
  refine @MeasurableSet.inter _ (borel Bd) _ _ (mb g hg.continuousOn (MeasurableSpace.measurableSet_generateFrom hW)) (@MeasurableSet.inter _ (borel Bd) _ _ (mb _ (hcont bu fun q hq z hz h1 => (hcut q hq z hz h1).1) mK') (mb _ (hcont bv fun q hq z hz h1 => (hcut q hq z hz h1).2) mK))

include h hn hR in
/-- **The buildings joined from `K` and `K'` near the class of `x` form a measurable set of the boundary**, for the σ-algebra of the boundary measure. -/
theorem measurableSet_bdPart_floorPairSet (hS : 𝔤.IsCut S) (hO : CutsOn 𝔤 S α e O) (hfs : ∀ y ∈ O, FloorSplitAt R 𝒰 Λ y) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1) {b : BClass H} (m : ℕ) :
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ R.g (R.S.A.X.PObj.levelVal 1 x) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → ∀ K K' : Set (BldSpace δ), MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
      MeasurableSet[R.S.A.baseEP.bdSigma m (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b m (W ∩ floorPairSet K K')) := by
  obtain ⟨W₁, h1, h2, h3⟩ := h.measurableSet_borel_bdPart_floorPairSet hn hR hS hO hfs hx ht hbv hbu (b := b) m
  exact ⟨W₁, h1, h2, fun W hW oW K K' mK mK' => borel_le_lebesgueSigmaBoundaryH (X := R.S.A.X) _ _ _ (h3 W hW oW K K' mK mK')⟩

end Measurable

/-! ## The kernels of the branches -/

section Kernel

open Polyfold.SBLocalization in
/-- The kernel of a branch is finite-dimensional. -/
theorem _root_.SFT.finite_ker_of_reads {A : SEP} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hf : A.B.IsScFredholmSection f) {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K}
    (hS : S ∈ p.linSet f) (hr : Polyfold.SBLocalization.Reads p L S) : FiniteDimensional ℝ (LinearMap.ker L) := by
  have h1 : FiniteDimensional ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) := (p.isFredholm_of_mem_linSet hf S hS).finite_ker
  let F : LinearMap.ker L →ₗ[ℝ] (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map p.T.subtype :=
    ((fiberCoord p.c.isChart p.mem_source).comp (LinearMap.ker L).subtype).codRestrict _ fun α => ⟨⟨chartVec p.c.isChart α.1.1, chartVec_mem_T p (congrArg _ α.1.2)⟩, (mem_ker_iff_reads hr _).1 α.2, rfl⟩
  refine FiniteDimensional.of_injective F fun α β hαβ => ?_
  have h2 : fiberCoord p.c.isChart p.mem_source α.1 = fiberCoord p.c.isChart p.mem_source β.1 := by
    have h3 := Subtype.ext_iff.1 hαβ
    exact h3
  exact Subtype.ext (MPolyfold.fiberCoord_injective p.c.isChart p.mem_source h2)

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (hft : R.S.A.B.IsScFredholmSectionTame R.F) {hsec : R.S.A.B.HasScPlusSectionsThrough} {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} {V : Set R.S.A.Obj} {a : BClass H} (hV : V ⊆ classPart R 𝒰 a)

include h hft in
open Classical in
set_option maxHeartbeats 1600000 in
-- the kernels of the branches are read in charts of the bundle
/-- **At the solutions which lie in the domain of a branching structure of dimension `p`, the kernels of the branches have the dimension `p`.** -/
theorem finrank_ker_of_represents {p : ℕ} {x₁ : R.S.A.Obj} {C : R.S.A.X.OrientedTameStructure p (V.indicator (modelTheta R Λ)) x₁} (hC : C.Represents (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o)))
    (hV : V ⊆ classPart R 𝒰 a) {y : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hyU : R.S.A.X.PObj.levelVal 1 y ∈ C.U) (hpos : 0 < V.indicator (modelTheta R Λ) (R.S.A.X.PObj.levelVal 1 y))
    {L : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 y}} (hL : L ∈ (linearization R.F (pullΛ R Λ) y).support) : FiniteDimensional ℝ (LinearMap.ker L) ∧ Module.finrank ℝ (LinearMap.ker L) = p := by
  obtain ⟨j, hj⟩ := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure hyU).1 hpos
  obtain ⟨k1, ⟨k⟩, k3⟩ := h.branch_data (hF := hF) hft hV hC hj
  have h1 := OrientedTameStructure.sum_sheets_eq hF hsec o k k.mem_U hys C k1 fun g => if g = linOr hF.2 hys (o _ hys) L then 1 else 0
  have h2 : 0 < (linearization R.F (pullΛ R Λ) y).sum fun L' q => (q : ℚ) * if linOr hF.2 hys (o _ hys) L' = linOr hF.2 hys (o _ hys) L then 1 else 0 :=
    Finset.sum_pos' (fun L' _ => mul_nonneg (NNRat.cast_nonneg _) (by split_ifs <;> norm_num)) ⟨L, hL, mul_pos (NNRat.cast_pos.2 (pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hL))) (by rw [if_pos rfl]; exact one_pos)⟩
  obtain ⟨i, hi⟩ : ∃ i, (C.orient i).tangent (R.S.A.X.PObj.levelVal 1 y) = linOr hF.2 hys (o _ hys) L := by
    by_contra hc
    push Not at hc
    refine h2.ne' (h1.symm.trans (Finset.sum_eq_zero fun i _ => ?_))
    rw [if_neg (hc i), mul_zero, ite_self]
  obtain ⟨P, S', hS', hr⟩ := exists_reads_of_mem_support hF hsec k k.mem_U hys hL
  obtain ⟨c⟩ := R.S.A.X.PObj.nonempty_presentedChart (R.S.A.X.PObj.levelVal 1 y)
  have hs : Surjective L := fun w => let ⟨b, hb⟩ := k3 L hL c.φ c.isChart c.mem_source c.n c.W c.T c.hT w; ⟨b.1, hb⟩
  exact ⟨finite_ker_of_reads hF.2 hS' hr, (linOr_dim_carrier hF.2 hys (o _ hys) hS' hr (Polyfold.SBLocalization.Reads.surjective hr hs)).1.symm.trans (congrArg (fun g => g.dim) hi).symm⟩

end Kernel

/-! ## The boundary measure -/

/-- A form with another name of its degree. -/
def _root_.SFT.castForm {m p : ℕ} (hmp : m = p) (η : EpForm R m) : EpForm R p := hmp ▸ η

theorem _root_.SFT.altWedge_castForm {f₀ f₁ : R.S.A.Obj → R.S.A.Obj} {O' : Set R.S.A.Obj} (hf₀ : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj f₀ O') (hf₁ : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj f₁ O') {p p' q q' m : ℕ} (hp : p' = p) (hq : q' = q) (e₁ : p' + q' = m) (e₂ : p + q = m) (α : EpForm R p') (β : EpForm R q')
    (y : R.S.A.X.PObj.Level 1) (hy : R.S.A.X.PObj.levelVal 1 y ∈ O') : (altWedge (pullOn hf₀ α.1 y hy) (pullOn hf₁ β.1 y hy)).domDomCongr (finCongr e₁) = (altWedge (pullOn hf₀ (castForm hp α).1 y hy) (pullOn hf₁ (castForm hq β).1 y hy)).domDomCongr (finCongr e₂) := by
  subst hp hq; rfl

theorem _root_.SFT.sum_dite_eq_subtype {κ : Type*} [Fintype κ] {P : κ → Prop} [DecidablePred P] (f : ∀ i, P i → ℝ) : (∑ i, if hi : P i then f i hi else 0) = ∑ l : {i // P i}, f l.1 l.2 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P, Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬ P i) fun i hi => dif_neg (Finset.mem_filter.1 hi).2, add_zero, Finset.sum_subtype (Finset.univ.filter P) (p := P) (by simp)]
  exact Finset.sum_congr rfl fun l _ => dif_pos l.2

variable {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)}
  {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

/-- **`Ω_w` as a form on the ep-groupoid of the buildings.** -/
abbrev evalEp (w : List τ) : EpForm R (wordDeg d w) := ⟨evalForm R Θ w, evalForm_mem_epForms R Θ hΘ w⟩

/-- **A splitting of a form on the faces near `x`**, for one cut: near `x`, on the tangent spaces of a submanifold `N` of points with two floors, `θ` is `∑ l, c l • cut_u^*θu l ∧ cut_v^*θv l`, on all vectors whose images under the two cuts lie in spaces of the dimensions `p` and `q`. -/
def _root_.SFT.SplitsForm (hS : 𝔤.IsCut S) (bu bv : 𝒥) {m p q : ℕ} (hpq : p + q = m) {κ : Type} [Fintype κ] (θ : EpForm R m) (cf : κ → ℝ) (θu : κ → EpForm R p) (θv : κ → EpForm R q) : Prop :=
  ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ (N : Set R.S.A.Obj) (k : ℕ), R.S.A.X.PObj.IsSubmanifoldOfDim N k → (∀ y ∈ N, R.S.A.X.PObj.degIndex y = 1) →
    ∀ (y : R.S.A.X.PObj.Level 1) (_ : R.S.A.X.PObj.levelVal 1 y = a) (hyS : R.S.A.X.PObj.levelVal 1 y ∈ 𝔤.cutDom S), R.S.A.X.PObj.levelVal 1 y ∈ N → (∀ β ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y), R.S.A.X.PObj.IsReducedVec (R.S.A.X.PObj.levelVal 1 y) β) →
    ∀ β : Fin m → R.S.A.X.PObj.tangentFiber y, (∀ i, (β i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y)) →
    ∀ (yu yv : R.S.A.X.PObj.Level 1) (hyu : 𝔤.cut S bu (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yu) (hyv : 𝔤.cut S bv (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yv)
      (Eu : Submodule ℝ (R.S.A.X.PObj.tangentFiber yu)) (Ev : Submodule ℝ (R.S.A.X.PObj.tangentFiber yv)) [FiniteDimensional ℝ Eu] [FiniteDimensional ℝ Ev], Module.finrank ℝ Eu = p → Module.finrank ℝ Ev = q →
      (∀ i, tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu (β i) ∈ Eu) → (∀ i, tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv (β i) ∈ Ev) →
      θ.1 y β = ∑ l, cf l * ((altWedge (pullOn (hS.isScSmoothOn_cut bu) (θu l).1 y hyS) (pullOn (hS.isScSmoothOn_cut bv) (θv l).1 y hyS)).domDomCongr (finCongr hpq)) β

/-- **A splitting of a form on the faces at the building `α` with two floors**, for all cuts at all objects over `α`; `θu l` belongs to the upper floor and `θv l` to the lower one. -/
def _root_.SFT.SplitsOnFaces (R : CRRep δ) (α : Building H 3 (δ.δ 0).δ) {m p q : ℕ} (hpq : p + q = m) {κ : Type} [Fintype κ] (θ : EpForm R m) (cf : κ → ℝ) (θu : κ → EpForm R p) (θv : κ → EpForm R q) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] ⦃x : R.S.A.X.PObj.Level 1⦄ ⦃𝒥 : Type⦄ [Fintype 𝒥] ⦃T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)⦄ ⦃xb : 𝒥 → R.S.A.X.PObj.Level 1⦄ ⦃𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι⦄ ⦃S : ScOperator 𝔤.c.φ.model.E 𝔤.V⦄ (hS : 𝔤.IsCut S)
    ⦃e : 𝒥 ≃ Fin (α.data.top + 1)⦄ ⦃O : Set R.S.A.Obj⦄ ⦃bv bu : 𝒥⦄, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α → CutsOn 𝔤 S α e O → (e bv).1 = 0 → (e bu).1 = 1 → SplitsForm hS bu bv hpq θ cf θu θv

/-- The places with the degrees `p` on the upper and `q` on the lower floor. -/
abbrev _root_.SFT.SplitPlaces (d : τ → ℕ) (w : List τ) (p q : ℕ) : Type := {I : Finset (Fin w.length) // wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q}

open Classical in
/-- **`Ω_w` splits on the faces**, over the sets of places with the right degrees. -/
theorem _root_.SFT.splitsOnFaces_evalEp {α : Building H 3 (δ.δ 0).δ} (ht : α.data.top = 1) (w : List τ) {p q : ℕ} (hpq : p + q = wordDeg d w) :
    SplitsOnFaces R α hpq (evalEp Θ hΘ w) (fun l : SplitPlaces d w p q => (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour l.1)) (fun l => castForm l.2.1 (evalEp Θ hΘ (Weyl.restrictWord w l.1ᶜ))) fun l => castForm l.2.2 (evalEp Θ hΘ (Weyl.restrictWord w l.1)) := by
  intro ι _ x 𝒥 _ T xb 𝔤 S hS e O bv bu hx hO hbv hbu
  filter_upwards [hO.isOpen.mem_nhds hO.mem] with a ha N k hN hd y hy hyS hyN hred β hβ yu yv hyu hyv Eu Ev _ _ hEu hEv hβu hβv
  subst hy
  have key := hO.evalForm_eq_degrees Θ hS hx ht hbv hbu hN (fun y hy _ => hd y hy) w y hyN ha hred β hβ hpq hyu hyv Eu Ev hEu hEv hβu hβv
  refine key.trans ((Finset.sum_subtype _ (by simp) _).trans (Finset.sum_congr rfl fun l _ => ?_))
  exact congrArg _ (congrArg (fun F : (R.S.A.X.PObj.tangentFiber y) [⋀^Fin (wordDeg d w)]→ₗ[ℝ] ℝ => F β) (altWedge_castForm (hS.isScSmoothOn_cut bu) (hS.isScSmoothOn_cut bv) l.2.1 l.2.2 (wordDeg_restrictWord_add d w l.1) hpq
    (evalEp Θ hΘ (Weyl.restrictWord w l.1ᶜ)) (evalEp Θ hΘ (Weyl.restrictWord w l.1)) y hyS))

open Classical in
set_option maxHeartbeats 12800000 in
-- the statement has the data of a germ at `x`, a form with its splitting and three families of sheets
include h in
/-- **The boundary measure of a form `θ` near one solution with two floors**, if `θ` is `∑ l, c l • cut_u^*θu l ∧ cut_v^*θv l` on the faces. Let `x` lie over the solution `join v u M` of the class `b`, and let the weighted oriented branches at the solutions of the face near `x` be the products of those at the two floors, with a sign `± s` which is `s` outside a set `Z₀`, null in each boundary sheet.
Then for all small open `W ∋ [x]` and all Borel sets `K`, `K'` of classes near `[v]`, `[u]` the part of the boundary over the buildings in `W` which are joined from `K` and `K'` is measurable, and the boundary measure of `θ` on it is the number `1/#Aut(join v u M)` times `s` times the sum of the products of the integrals over the sheets at the floors. -/
theorem boundaryMeasure_form_eq (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {b : BClass H}
    (hS : 𝔤.IsCut S) (hO : CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O) (hfs : ∀ y ∈ O, FloorSplitAt R 𝒰 Λ y) (hsep : SeparatesFloors T 𝔤) (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1)
    (hT : ∃ N, IsTangentProduct R.F (pullΛ R Λ) x (fun _ => pullΛ R Λ) xb N fun b => (tangentMapOnCLM (hS.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (VarGerm.cut_center b) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb b)))
    {o ou ov : PtOrientation R hn hR} {s : ℚ} (hs : s = 1 ∨ s = -1) {Z₀ : Set R.S.A.Obj}
    (hprod : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex a = 1 → 0 < pullΛ R Λ (R.F a) → ∀ (y yu yv : R.S.A.X.PObj.Level 1) (_ : R.S.A.X.PObj.levelVal 1 y = a) (hyS : R.S.A.X.PObj.levelVal 1 y ∈ 𝔤.cutDom S)
      (hyu : 𝔤.cut S bu (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yu) (hyv : 𝔤.cut S bv (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yv) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hsu : R.S.A.X.PObj.levelVal 1 yu ∈ R.S.A.X.PObj.smoothSet)
      (hsv : R.S.A.X.PObj.levelVal 1 yv ∈ R.S.A.X.PObj.smoothSet), ∃ s' : ℚ, (s' = s ∨ s' = -s) ∧ (a ∉ Z₀ → s' = s) ∧ IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu)
        (tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv) (o _ hs) (ou _ hsu) (ov _ hsv) s')
    {m p q : ℕ} (hpq : p + q = m) (hm : 0 < m) {κ : Type} [Fintype κ] {θ : EpForm R m} {cf : κ → ℝ} {θu : κ → EpForm R p} {θv : κ → EpForm R q} (hθ : SplitsForm hS bu bv hpq θ cf θu θv) (ho : IsOrOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) o)
    (hxb : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 b (m + 1 : ℕ)) (hxu : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ indexClassPart R 𝒰 u.cls p) (hxv : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ indexClassPart R 𝒰 v.cls q)
    (C : R.S.A.X.OrientedTameStructure (m + 1) ((indexClassPart R 𝒰 b (m + 1 : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x))
    (hZ₀ : ∃ D ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ i, ∀ V : Set R.S.A.Obj, IsOpen V → V ⊆ D → ∀ c : R.S.A.X.PObj.GraphChart (m) (C.boundarySheet i ∩ V), MeasureTheory.volume {t ∈ c.dom | c.q t ∈ Z₀} = 0)
    (hC : C.Represents (extT (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o)))
    (Cu : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 u.cls p).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 (xb bu))) (hCus : 0 < p → ∀ i, Cu.M i ∈ (R.S.A.baseEP.epFormsInftyEval p).msheets)
    (hCu : Cu.Represents (extT (indexClassPart R 𝒰 u.cls p) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) ou)))
    (Cv : R.S.A.X.OrientedTameStructure q ((indexClassPart R 𝒰 v.cls q).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 (xb bv))) (hCvs : 0 < q → ∀ i, Cv.M i ∈ (R.S.A.baseEP.epFormsInftyEval q).msheets)
    (hCv : Cv.Represents (extT (indexClassPart R 𝒰 v.cls q) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) ov))) :
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W →
      ∃ D ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ D' ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ D, ∀ K' ⊆ D', MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet[R.S.A.baseEP.bdSigma (m) (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (m) (W ∩ floorPairSet K K')) ∧
        h.boundaryMeasure hm subset_rfl ho (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) (R.S.A.baseEP.epFormsInftyOf m 0 θ) (bdPart R 𝒰 Λ b (m) (W ∩ floorPairSet K K')) =
          (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * ((s : ℝ) * ∑ l, cf l * (floorValue Λ ou Cu (θu l) K' * floorValue Λ ov Cv (θv l) K)) := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hsec := hasScPlusSectionsThrough_rep R
  have hdx : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := degIndex_eq_top hx
  have hposs : ∀ {y : R.S.A.Obj} {β : Building H 3 (δ.δ 0).δ}, IsSolutionFor 𝒰 Λ β → R.g y = buildingClass δ β → 0 < modelTheta R Λ y := fun h1 h2 => by
    have h3 := (h.exists_level hR hF h1 h2).choose_spec.2.2.1
    change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
    exact_mod_cast h3
  have hxs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet := (h.exists_level hR hF hα hx).choose_spec.2.1
  have hind : ∀ {W : Set R.S.A.Obj} {y : R.S.A.Obj}, y ∈ W → 0 < modelTheta R Λ y → 0 < W.indicator (modelTheta R Λ) y := fun h1 h2 => by rwa [indicator_of_mem h1]
  have sup : ∀ {W : Set R.S.A.Obj} {y : R.S.A.Obj}, 0 < W.indicator (modelTheta R Λ) y → y ∈ W ∧ 0 < modelTheta R Λ y := fun {W y} h1 => by
    have h2 : y ∈ W := by_contra fun h3 => by rw [indicator_of_notMem h3] at h1; exact lt_irrefl _ h1
    exact ⟨h2, by rwa [indicator_of_mem h2] at h1⟩
  have hbd : ∀ {i} {y : R.S.A.Obj}, y ∈ C.boundarySheet i → R.S.A.X.PObj.degIndex y = 1 ∧ y ∈ indexClassPart R 𝒰 b (m + 1 : ℕ) ∧ 0 < modelTheta R Λ y ∧ y ∈ C.M i := fun {i y} hy => by
    have h1 := C.boundarySheet_subset i hy
    have h2 := sup ((LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (C.subset_U i h1)).2 ⟨i, h1⟩)
    exact ⟨EP.IsTransversal.degIndex_eq_one R.S.A.baseEP (isTransversal h (hF := hF) (hft := hft) (hsec := hsec) (o := o) (indexClassPart_subset _)) hC hy, h2.1, h2.2, h1⟩
  obtain ⟨i₀, hi₀⟩ := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure C.mem_U).1 (hind hxb (hposs hα hx))
  have hxB : R.S.A.X.PObj.levelVal 1 x ∈ C.boundarySheet i₀ := by
    obtain ⟨h1, ⟨k⟩, h3⟩ := h.branch_data (hF := hF) hft (indexClassPart_subset _) hC hi₀
    exact (OrientedTameStructure.mem_boundarySheet_iff hF hsec o k k.mem_U hxs C h1 fun L hL => (linOr_carrier_of_isReducedOnto (hF := hF) hxs k k.mem_U h3 hsec _ hL).2.2 hdx).2 hi₀
  have hdom := (𝔤.isOpen_cutDom S).mem_nhds (𝔤.mem_cutDom S)
  have nh : ∀ (b' : 𝒥) {D : Set R.S.A.Obj}, D ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (xb b')) → ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), 𝔤.cut S b' a ∈ D := fun b' D hD =>
    ((hS.isScSmoothOn_cut b').continuousOn.continuousAt hdom).eventually_mem (by rw [VarGerm.cut_center]; exact hD)
  have hnear := (nh bu ((Cu.isOpen_U.inter (h.isOpen_indexClassPart _)).mem_nhds ⟨Cu.mem_U, hxu⟩)).and ((nh bv ((Cv.isOpen_U.inter (h.isOpen_indexClassPart _)).mem_nhds ⟨Cv.mem_U, hxv⟩)).and (hprod.and hθ))
  obtain ⟨O₄, hO₄, hO₄'⟩ := Filter.eventually_iff_exists_mem.1 hnear
  -- the form on the boundary sheets
  have hform : ∀ i, ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ C.boundarySheet i → ∀ hy : R.S.A.X.PObj.levelVal 1 y ∈ O, R.S.A.X.PObj.levelVal 1 y ∈ O₄ → ∀ z : Fin m → R.S.A.X.PObj.tangentFiber y, (∀ l, (z l).1 ∈ R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 y)) →
      θ.1 y z = ∑ l, cf l * ((altWedge (pullOn (hS.isScSmoothOn_cut bu) (θu l).1 y (hO.subset hy)) (pullOn (hS.isScSmoothOn_cut bv) (θv l).1 y (hO.subset hy))).domDomCongr (finCongr hpq)) z :=
    fun i y hy hyO hN z hz => by
      obtain ⟨hau, hav, hp, hsf⟩ := hO₄' _ hN
      obtain ⟨hd, haW, hap, -⟩ := hbd hy
      obtain ⟨γ, hγ, -, sγ, h0, h1, -, g0, g1, s0, s1⟩ := h.exists_floors hn hR hO hfs hx rfl hbv hbu hyO hd haW.1 hap
      obtain ⟨y', hy', hys, hyp, -⟩ := h.exists_level hR hF sγ hγ
      obtain ⟨yu, hyu, hyus, -⟩ := h.exists_level hR hF s1 g1
      obtain ⟨yv, hyv, hyvs, -⟩ := h.exists_level hR hF s0 g0
      rw [← hyu] at hau
      rw [← hyv] at hav
      obtain ⟨s', -, -, κ', hκ, -⟩ := hp hd hyp y yu yv rfl (hO.subset hyO) hyu.symm hyv.symm hys (hyu ▸ hyus) (hyv ▸ hyvs)
      obtain ⟨L, hL, -, -, h5⟩ := h.exists_branch_boundarySheet (hF := hF) hft (indexClassPart_subset _) hys C hC hy
      obtain ⟨⟨hL0, hL1⟩, hL2, -⟩ := hκ L hL
      obtain ⟨f0, r0⟩ := h.finrank_ker_of_represents (hF := hF) hft hCu (indexClassPart_subset _) (hyu ▸ hyus) hau.1 (hind hau.2 (hposs s1 (hyu ▸ g1))) hL0
      obtain ⟨f1, r1⟩ := h.finrank_ker_of_represents (hF := hF) hft hCv (indexClassPart_subset _) (hyv ▸ hyvs) hav.1 (hind hav.2 (hposs s0 (hyv ▸ g0))) hL1
      have hzL : ∀ l, z l ∈ LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber y := fun l => by
        obtain ⟨α', h6, h7⟩ := h5.subset (hz l)
        rwa [Subtype.ext h7] at h6
      exact hsf _ _ (C.isSubmanifoldOfDim_boundarySheet i) (fun y hy => (hbd hy).1) y rfl (hO.subset hyO) hy (fun α hα => by
          obtain ⟨α', h6, rfl⟩ := h5.subset hα
          exact mem_redFiber.1 h6.2) z hz yu yv hyu.symm hyv.symm (LinearMap.ker (κ' L).1) (LinearMap.ker (κ' L).2) r0 r1 (fun l => (hL2 _ (hzL l)).1) fun l => (hL2 _ (hzL l)).2
  obtain ⟨W₂, hW₂, hxW₂, hmeas⟩ := h.measurableSet_bdPart_floorPairSet hn hR hS hO hfs hx rfl hbv hbu (m)
  obtain ⟨W₃, hW₃, hxW₃, hval⟩ := h.exists_face_formula hn hR hα hsp hx hS hO hfs hsep hg hbv hbu hT hs hprod hpq hm ho hxb hxu hxv C hZ₀ hC Cu hCus hCu Cv hCvs hCv hO₄
  rw [hx] at hxW₂ hxW₃
  refine ⟨W₂ ∩ W₃ ∩ R.g '' C.U, (hW₂.inter hW₃).inter (isOpenMap_g R _ C.isOpen_U), ⟨⟨hxW₂, hxW₃⟩, _, C.mem_U, hx⟩, fun W hWW hW hxW => ?_⟩
  obtain ⟨D, hD, D', hD', hval⟩ := hval W (fun z hz => (hWW hz).1.2) hW (hx ▸ hxW)
  refine ⟨D, hD, D', hD', fun K hK K' hK' mK mK' => ?_⟩
  have hme := hmeas W (fun z hz => (hWW hz).1.1) hW K K' mK mK'
  refine ⟨hme, ?_⟩
  have h1 := (h.tameOrientedOver_of_orientation (hF := hF) (hft := hft) (hsec := hsec) subset_rfl ho).boundaryMeasure_eq_sum R.S.A.baseEP hm (h.isCompact_support_index hR hF hft _) (R.S.A.baseEP.epFormsInftyOf m 0 θ) (C.boundarySheet_subset_supp_boundaryTheta i₀ hxB) C hC hme (by
    rintro _ ⟨q', hq', rfl⟩
    obtain ⟨y, hy, hyq⟩ := (hWW hq'.1).2
    exact ⟨y, hy, R.S.γ.injective hyq⟩)
  refine h1.trans ?_
  have h2 : ∀ i, R.S.A.X.π ⁻¹' (Subtype.val '' bdPart R 𝒰 Λ b (m) (W ∩ floorPairSet K K')) ∩ C.boundarySheet i = {y ∈ C.boundarySheet i | R.g y ∈ W ∩ floorPairSet K K'} := fun i => by
    ext y
    constructor
    · rintro ⟨⟨q', hq', hyq⟩, hy⟩
      refine ⟨hy, ?_⟩
      have h3 : R.g y = R.S.γ q'.1 := congrArg R.S.γ hyq.symm
      rw [h3]; exact hq'
    · rintro ⟨hy, hyW⟩
      exact ⟨⟨⟨_, C.π_mem_orbitSupp_boundaryTheta hy⟩, hyW, rfl⟩, hy⟩
  have h3 := hval K hK K' hK' mK mK' κ cf θu θv θ hform
  refine Eq.trans ?_ (congrArg (fun t : ℝ => (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * t) h3)
  refine congrArg₂ (· * ·) ?_ (Finset.sum_congr rfl fun i _ => by rw [h2 i])
  rw [card_isotropy hx, Building.wt]
  push_cast
  rfl

open Classical in
set_option maxHeartbeats 12800000 in
-- the statement has the data of a germ at `x` and three families of sheets
include h in
/-- **The boundary measure of `Ω_w` near one solution with two floors.** Let `x` lie over the solution `join v u M` of the class `b`, and let the weighted oriented branches at the solutions of the face near `x` be the products of those at the two floors, with a sign `± s` which is `s` outside a set `Z₀`, null in each boundary sheet.
Then for all small open `W ∋ [x]` and all Borel sets `K`, `K'` of classes near `[v]`, `[u]` the part of the boundary over the buildings in `W` which are joined from `K` and `K'` is measurable, and the boundary measure of `Ω_w` on it is the number `1/#Aut(join v u M)` times `s` times the sum of the products of the integrals over the sheets at the floors. -/
theorem boundaryMeasure_bdPart_eq (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {b : BClass H}
    (hS : 𝔤.IsCut S) (hO : CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O) (hfs : ∀ y ∈ O, FloorSplitAt R 𝒰 Λ y) (hsep : SeparatesFloors T 𝔤) (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1)
    (hT : ∃ N, IsTangentProduct R.F (pullΛ R Λ) x (fun _ => pullΛ R Λ) xb N fun b => (tangentMapOnCLM (hS.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (VarGerm.cut_center b) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb b)))
    {o ou ov : PtOrientation R hn hR} {s : ℚ} (hs : s = 1 ∨ s = -1) {Z₀ : Set R.S.A.Obj}
    (hprod : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex a = 1 → 0 < pullΛ R Λ (R.F a) → ∀ (y yu yv : R.S.A.X.PObj.Level 1) (_ : R.S.A.X.PObj.levelVal 1 y = a) (hyS : R.S.A.X.PObj.levelVal 1 y ∈ 𝔤.cutDom S)
      (hyu : 𝔤.cut S bu (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yu) (hyv : 𝔤.cut S bv (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yv) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hsu : R.S.A.X.PObj.levelVal 1 yu ∈ R.S.A.X.PObj.smoothSet)
      (hsv : R.S.A.X.PObj.levelVal 1 yv ∈ R.S.A.X.PObj.smoothSet), ∃ s' : ℚ, (s' = s ∨ s' = -s) ∧ (a ∉ Z₀ → s' = s) ∧ IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu)
        (tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv) (o _ hs) (ou _ hsu) (ov _ hsv) s')
    (w : List τ) {p q : ℕ} (hpq : p + q = wordDeg d w) (hm : 0 < wordDeg d w) (ho : IsOrOver (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) o)
    (hxb : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (hxu : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ indexClassPart R 𝒰 u.cls p) (hxv : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ indexClassPart R 𝒰 v.cls q)
    (C : R.S.A.X.OrientedTameStructure (wordDeg d w + 1) ((indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x))
    (hZ₀ : ∃ D ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ i, ∀ V : Set R.S.A.Obj, IsOpen V → V ⊆ D → ∀ c : R.S.A.X.PObj.GraphChart (wordDeg d w) (C.boundarySheet i ∩ V), MeasureTheory.volume {t ∈ c.dom | c.q t ∈ Z₀} = 0)
    (hC : C.Represents (extT (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o)))
    (Cu : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 u.cls p).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 (xb bu))) (hCus : 0 < p → ∀ i, Cu.M i ∈ (R.S.A.baseEP.epFormsInftyEval p).msheets)
    (hCu : Cu.Represents (extT (indexClassPart R 𝒰 u.cls p) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) ou)))
    (Cv : R.S.A.X.OrientedTameStructure q ((indexClassPart R 𝒰 v.cls q).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 (xb bv))) (hCvs : 0 < q → ∀ i, Cv.M i ∈ (R.S.A.baseEP.epFormsInftyEval q).msheets)
    (hCv : Cv.Represents (extT (indexClassPart R 𝒰 v.cls q) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) ov))) :
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W →
      ∃ D ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ D' ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ D, ∀ K' ⊆ D', MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet[R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (wordDeg d w) (W ∩ floorPairSet K K')) ∧
        h.boundaryMeasure hm subset_rfl ho (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) (evalClass R Θ hΘ w) (bdPart R 𝒰 Λ b (wordDeg d w) (W ∩ floorPairSet K K')) =
          (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * ((s : ℝ) * ∑ I : Finset (Fin w.length), if hI : wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q then
            (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour I) * (floorValue Λ ou Cu (castForm hI.1 (evalEp Θ hΘ (Weyl.restrictWord w Iᶜ))) K' * floorValue Λ ov Cv (castForm hI.2 (evalEp Θ hΘ (Weyl.restrictWord w I))) K) else 0) := by
  obtain ⟨W₁, o1, m1, hW⟩ := h.boundaryMeasure_form_eq hn hR hα hsp hx hS hO hfs hsep hg hbv hbu hT hs hprod hpq hm (splitsOnFaces_evalEp Θ hΘ rfl w hpq hS hx hO hbv hbu) ho hxb hxu hxv C hZ₀ hC Cu hCus hCu Cv hCvs hCv
  refine ⟨W₁, o1, m1, fun W hW₁ oW mW => ?_⟩
  obtain ⟨D, hD, D', hD', hK⟩ := hW W hW₁ oW mW
  refine ⟨D, hD, D', hD', fun K k1 K' k2 k3 k4 => ⟨(hK K k1 K' k2 k3 k4).1, (hK K k1 K' k2 k3 k4).2.trans ?_⟩⟩
  exact (congrArg (fun t : ℝ => (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * ((s : ℝ) * t)) (sum_dite_eq_subtype (P := fun I : Finset (Fin w.length) => wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q) fun I hI =>
    (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour I) * (floorValue Λ ou Cu (castForm hI.1 (evalEp Θ hΘ (Weyl.restrictWord w Iᶜ))) K' * floorValue Λ ov Cv (castForm hI.2 (evalEp Θ hΘ (Weyl.restrictWord w I))) K))).symm

/-- The boundary measure of a form `θ` on the solutions of the class `b` of index `1 + m`. -/
def _root_.SFT.formMeasureOver (h : PerturbationOver R 𝒰 Λ) {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) (b : BClass H) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) {m : ℕ} (hm : 0 < m) (θ : EpForm R m) :
    @SignedMeasure (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) (R.S.A.baseEP.bdSigma m (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) :=
  h.boundaryMeasure hm subset_rfl (𝒪.isOr b _ eN eP) (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) (R.S.A.baseEP.epFormsInftyOf m 0 θ)

open Classical in
set_option maxHeartbeats 12800000 in
-- the statement has the data of a germ at `x` and families of sheets
include h in
/-- **The boundary measure of `Ω_w` near one solution with two floors**, for the chosen orientations of the classes, if the sign `s` is the same at all solutions of the face near `x`. -/
theorem faceMeasure_bdPart_eq {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {b : BClass H}
    (hS : 𝔤.IsCut S) (hO : CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O) (hfs : ∀ y ∈ O, FloorSplitAt R 𝒰 Λ y) (hsep : SeparatesFloors T 𝔤) (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1)
    (hT : ∃ N, IsTangentProduct R.F (pullΛ R Λ) x (fun _ => pullΛ R Λ) xb N fun b => (tangentMapOnCLM (hS.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (VarGerm.cut_center b) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb b)))
    {ou ov : PtOrientation R hn hR} {s : ℚ} (hs : s = 1 ∨ s = -1) (w : List τ)
    (hprod : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex a = 1 → 0 < pullΛ R Λ (R.F a) → ∀ (y yu yv : R.S.A.X.PObj.Level 1) (_ : R.S.A.X.PObj.levelVal 1 y = a) (hyS : R.S.A.X.PObj.levelVal 1 y ∈ 𝔤.cutDom S)
      (hyu : 𝔤.cut S bu (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yu) (hyv : 𝔤.cut S bv (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yv) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hsu : R.S.A.X.PObj.levelVal 1 yu ∈ R.S.A.X.PObj.smoothSet)
      (hsv : R.S.A.X.PObj.levelVal 1 yv ∈ R.S.A.X.PObj.smoothSet), IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu)
        (tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv) (𝒪.o b (wordDeg d w + 1) _ hs) (ou _ hsu) (ov _ hsv) s)
    {p q : ℕ} (hpq : p + q = wordDeg d w) (hm : 0 < wordDeg d w) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2)
    (hxb : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (hxu : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ indexClassPart R 𝒰 u.cls p) (hxv : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ indexClassPart R 𝒰 v.cls q)
    (Cu : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 u.cls p).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 (xb bu))) (hCus : 0 < p → ∀ i, Cu.M i ∈ (R.S.A.baseEP.epFormsInftyEval p).msheets)
    (hCu : Cu.Represents (extT (indexClassPart R 𝒰 u.cls p) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) ou)))
    (Cv : R.S.A.X.OrientedTameStructure q ((indexClassPart R 𝒰 v.cls q).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 (xb bv))) (hCvs : 0 < q → ∀ i, Cv.M i ∈ (R.S.A.baseEP.epFormsInftyEval q).msheets)
    (hCv : Cv.Represents (extT (indexClassPart R 𝒰 v.cls q) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) ov))) :
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W →
      ∃ D ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ D' ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ D, ∀ K' ⊆ D', MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet[R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (wordDeg d w) (W ∩ floorPairSet K K')) ∧
        faceMeasureOver 𝒪 Θ hΘ h b eN eP w hm (bdPart R 𝒰 Λ b (wordDeg d w) (W ∩ floorPairSet K K')) =
          (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * ((s : ℝ) * ∑ I : Finset (Fin w.length), if hI : wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q then
            (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour I) * (floorValue Λ ou Cu (castForm hI.1 (evalEp Θ hΘ (Weyl.restrictWord w Iᶜ))) K' * floorValue Λ ov Cv (castForm hI.2 (evalEp Θ hΘ (Weyl.restrictWord w I))) K) else 0) := by
  have ho := 𝒪.isOr b (wordDeg d w + 1) eN eP
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨C, hC⟩ := (h.tameOrientedOver_of_orientation (hF := hF) (hft := hft) (hsec := hasScPlusSectionsThrough_rep R) subset_rfl ho).exists_represents (R.S.A.X.PObj.levelVal 1 x) (by
    have h3 := (h.exists_level hR hF hα hx).choose_spec.2.2.1
    change (0 : ℚ) < (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)).indicator (modelTheta R Λ) _
    rw [indicator_of_mem hxb]
    change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
    exact_mod_cast h3)
  exact h.boundaryMeasure_bdPart_eq hn hR Θ hΘ hα hsp hx hS hO hfs hsep hg hbv hbu hT hs (Z₀ := ∅) (hprod.mono fun a h1 hd hp y yu yv hy hyS hyu hyv k1 k2 k3 => ⟨s, Or.inl rfl, fun _ => rfl, h1 hd hp y yu yv hy hyS hyu hyv k1 k2 k3⟩)
    w hpq hm ho hxb hxu hxv C ⟨univ, Filter.univ_mem, fun i V _ _ c => by simp⟩ hC Cu hCus hCu Cv hCvs hCv

end PerturbationOver

end SFT

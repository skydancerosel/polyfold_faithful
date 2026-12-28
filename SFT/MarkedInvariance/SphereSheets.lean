import SFT.MarkedInvariance.FormSplitUnion
import SFT.MarkedInvariance.SheetValueSwap
import SFT.Marked.SheetBranches

/-!
# The local integrals in the coordinates (value of the sphere, rest)

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.1, 9.4 and 9.5; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3.

* **`exists_germ_charts`**: finitely many submanifolds through `x₀` are near `x₀` sheets under a map `F` with injective tangent map, and the local integral of a form is the integral over the image sheets of a form which has it as its pull-back.
* **`PerturbationOver.exists_sphere_sheets`**: this for the sheets of the solution set and the coordinates near an object with a marked sphere. All points of the sheets near `x₀` are solutions with one floor, and the image sheets are regular there.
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

universe u

namespace SFT

open NodedSurface Building

section Germ

variable {A : EP.{u}} {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The submanifolds through `x₀` under a map `F`**, near `x₀`, and the local integrals over them. -/
theorem exists_germ_charts {ι : Type*} [Finite ι] {N : ι → Set A.Obj} (hN : ∀ i, A.X.PObj.IsSubmanifoldOfDim (N i) n) (hNm : ∀ i, N i ∈ (A.epFormsInftyEval n).msheets) (o : ∀ i, A.X.PObj.SubmanifoldOrientation (N i) n) (hn : 0 < n)
    {x₀ : A.Obj} (hx : ∀ i, x₀ ∈ N i) {U : Set A.Obj} (hU : IsOpen U) (hxU : x₀ ∈ U) {F : A.Obj → G} {T : A.X.PObj.TangentSpace → G} (hF : ∀ i, ∀ a ∈ N i ∩ U, StrictAlong A.X.PObj (N i) F T a) (hT : ∀ i, ContAlong A.X.PObj (N i) T x₀)
    (hinj : ∀ i, InjOn T (A.X.PObj.submanifoldTangent (N i) x₀)) :
    ∃ (V : Set A.Obj) (hV : IsOpen V) (c : ∀ i, A.X.PObj.GraphChart n (N i ∩ V)) (h : ∀ i, IsSheetMap (c i) F T), x₀ ∈ V ∧ V ⊆ U ∧ ∀ (α : A.X.epForms n) (η : G → G [⋀^Fin n]→ₗ[ℝ] ℝ),
      (∀ i, ∀ y : A.X.PObj.Level 1, A.X.PObj.levelVal 1 y ∈ N i ∩ V → ∀ v : Fin n → A.X.PObj.tangentFiber y, (∀ l, (v l).1 ∈ A.X.PObj.submanifoldTangent (N i) (A.X.PObj.levelVal 1 y)) → α.1 y v = η (F (A.X.PObj.levelVal 1 y)) fun l => T (v l).1) →
        (∀ i (B : Set G), IntegrableOn (((h i).imageSheet ((o i).restrict hV).tangent).dens η) (((h i).imageSheet ((o i).restrict hV).tangent).par B)) ∧
          ∀ i (D : Set A.Obj) (B : Set G), MeasurableSet[borel A.Obj] D → D ⊆ V → (∀ a ∈ N i ∩ V, a ∈ D ↔ F a ∈ B) → ∀ y₀, partInteg (N i) (o i) α y₀ D = ((h i).imageSheet ((o i).restrict hV).tangent).integ η B := by
  classical
  obtain ⟨V₀, hV₀, hxV₀, hVU, h0⟩ := exists_isSheetMap_family hN hU hxU (fun i _ => hF i) (fun i _ => hT i) fun i _ => hinj i
  choose c₀ h₀ using fun j => h0 j (hx j)
  choose W hW hxW hint using fun j => exists_restrict_integrable (A.epFormsInftyEval n) (h₀ j).dim (c₀ j) ⟨hx j, hxV₀⟩
  have hO : IsOpen (V₀ ∩ ⋂ j, W j) := hV₀.inter (isOpen_iInter_of_finite hW)
  have h1 : ∀ j, ∃ c : A.X.PObj.GraphChart n (N j ∩ (V₀ ∩ ⋂ j, W j)), IsSheetMap c F T ∧ ∀ w, IntegrableOn (fun u => (A.epFormsInftyEval n).ev w (c.tvec (c.q u))) c.dom volume := fun j => by
    have he : N j ∩ (V₀ ∩ ⋂ i, W i) = N j ∩ V₀ ∩ ⋂ i, W i := (inter_assoc _ _ _).symm
    rw [he]
    refine ⟨(c₀ j).restrict (isOpen_iInter_of_finite hW), (h₀ j).restrict _, fun w => (hint j w).mono_set ?_⟩
    exact image_mono (inter_subset_inter_right _ (iInter_subset _ j))
  choose c h hi using h1
  refine ⟨_, hO, c, h, ⟨hxV₀, mem_iInter.2 hxW⟩, inter_subset_left.trans hVU, fun α η hη => ?_⟩
  have key : ∀ j, ∀ a ∈ N j ∩ (V₀ ∩ ⋂ j, W j), (A.epFormsInftyEval n).ev (A.epFormsInftyOf n 0 α) ((c j).tvec a) = η (F a) fun i => T ((c j).tvec a i) := fun j a ha => by
    obtain ⟨y, w, rfl, hw⟩ := exists_level_frame (h j).dim.1 ha fun i => (c j).tvec_mem ha i
    have h2 : (c j).tvec (A.X.PObj.levelVal 1 y) = fun i => (w i).1 := funext fun i => (hw i).symm
    have h3 : ∀ i, (w i).1 ∈ A.X.PObj.submanifoldTangent (N j ∩ (V₀ ∩ ⋂ j, W j)) (A.X.PObj.levelVal 1 y) := fun i => by rw [hw i]; exact (c j).tvec_mem ha i
    rw [h2, ev_epFormsInftyOf hn α (h j).dim.1 y ha w h3]
    exact hη j y ha w fun l => by rw [← submanifoldTangent_inter_isOpen hO ha.2]; exact h3 l
  refine ⟨fun j B => integrableOn_dens_imageSheet (h j) _ hn (hi j) (key j) B, fun j K B mK hKV hK y₀ => ?_⟩
  rw [partInteg, if_neg hn.ne', msInteg_eq_integ_chart hn (hNm j) (o j) hO (h j) ⟨(h j).dim, c j, hi j⟩ (key j) (A := K ∩ N j) (fun z hz => ⟨hz.2, hKV hz.1⟩)
    (SheetNullSets.isMeasIn_inter_iff.2 (SheetNullSets.isMeasIn_of_borel mK))]
  refine Sheet.integ_congr_set _ _ fun z hz => ?_
  rw [(h j).carrier_imageSheet] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  constructor
  · rintro ⟨b, hb, hba⟩
    exact hba ▸ (hK b ⟨hb.2, hKV hb.1⟩).1 hb.1
  · exact fun h2 => ⟨a, ⟨(hK a ha).2 h2, ha.1⟩, rfl⟩

end Germ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

/-- The sheets near an object over a solution with one floor consist of solutions with one floor. -/
theorem PerturbationOver.eventually_isOneSol (h : PerturbationOver R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {a : BClass H} {p : ℕ} {x₀ : R.S.A.Obj} (hx₀ : IsOneSol R 𝒰 Λ x₀)
    (C : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 a p).indicator (modelTheta R Λ)) x₀) : ∀ᶠ y in 𝓝 x₀, (∃ i, y ∈ C.M i) → IsOneSol R 𝒰 Λ y := by
  let P := R.S.A.X.PObj
  have hd0 : P.degIndex x₀ = 0 := by
    obtain ⟨γ, h1, h2, -⟩ := hx₀
    exact (degIndex_eq_top h1).trans h2
  filter_upwards [lemma_2_4_3 P x₀] with y h3 hi
  have hyd : P.degIndex y = 0 := Nat.le_zero.1 (h3.trans_eq hd0)
  have h1 : 0 < (indexClassPart R 𝒰 a p).indicator (modelTheta R Λ) y := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (C.subset_U hi.choose hi.choose_spec)).2 hi
  have h2 : y ∈ indexClassPart R 𝒰 a p := by
    by_contra h2
    exact lt_irrefl (0 : ℚ) (lt_of_lt_of_eq h1 (indicator_of_notMem h2 _))
  rw [indicator_of_mem h2] at h1
  obtain ⟨T⟩ := ChartTriv.nonempty R y
  have h3 : R.g y = buildingClass δ (T.bld y) := (buildingClass_bld T T.mem).symm
  refine ⟨_, h3, (degIndex_eq_top h3).symm.trans hyd, h3 ▸ h2.1.1, ?_⟩
  rw [← pullΛ_section hR R.hF.1.1 Λ h3]
  exact_mod_cast h1

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- **The sheets of the solution set in the coordinates** near an object with a marked sphere. -/
theorem PerturbationOver.exists_sphere_sheets (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀)
    (hx₀ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₀)) {a : BClass H} {p : ℕ} (hp : 0 < p) (C : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 a p).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀))
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} (hC : C.Represents (extT (indexClassPart R 𝒰 a p) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o)))
    (hCm : ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval p).msheets) {U : Set R.S.A.Obj} (hU : U ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x₀)) :
    ∃ (V : Set R.S.A.Obj) (hV : IsOpen V) (c : ∀ i, R.S.A.X.PObj.GraphChart p (C.M i ∩ V)) (hc : ∀ i, IsSheetMap (c i) K.F K.T), R.S.A.X.PObj.levelVal 1 x₀ ∈ V ∧ V ⊆ U ∧ V ⊆ C.U ∩ K.V ∧ (∀ i, ∀ y ∈ C.M i ∩ V, IsOneSol R 𝒰 Λ y) ∧
      (∀ i, ∀ y ∈ C.M i ∩ V, ((hc i).imageSheet ((C.orient i).restrict hV).tangent).RegularAt (K.F y)) ∧ ∀ (α : R.S.A.baseEP.X.epForms p) (η : Par k × K.G → (Par k × K.G) [⋀^Fin p]→ₗ[ℝ] ℝ),
        (∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ V → IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y) → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ v : Fin p → R.S.A.X.PObj.tangentFiber y, (∀ l, L (v l) = 0) → α.1 y v = η (K.F (R.S.A.X.PObj.levelVal 1 y)) fun l => K.T (v l).1) →
          (∀ i (B : Set (Par k × K.G)), IntegrableOn (((hc i).imageSheet ((C.orient i).restrict hV).tangent).dens η) (((hc i).imageSheet ((C.orient i).restrict hV).tangent).par B)) ∧
            ∀ i (D : Set R.S.A.Obj) (B : Set (Par k × K.G)), MeasurableSet[borel R.S.A.Obj] D → D ⊆ V → (∀ b ∈ C.M i ∩ V, b ∈ D ↔ K.F b ∈ B) → ∀ y₀, partInteg (A := R.S.A.baseEP) (C.M i) (C.orient i) α y₀ D = ((hc i).imageSheet ((C.orient i).restrict hV).tangent).integ η B := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  let P := R.S.A.X.PObj
  -- the tangent spaces are kernels
  have hker : ∀ i, ∀ y : P.Level 1, P.levelVal 1 y ∈ C.M i → ∃ L ∈ (linearization R.F (pullΛ R Λ) y).support, P.submanifoldTangent (C.M i) (P.levelVal 1 y) = Subtype.val '' (LinearMap.ker L : Set (P.tangentFiber y)) := fun i y hy => by
    obtain ⟨L, h1, -, h2⟩ := h.exists_branch_sheet (hF := (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).2 (fun z hz => hz.1) ((C.isSmoothSubmanifold i).subset_smoothSet hy) C hC hy
    exact ⟨L, h1, h2⟩
  have hlev : ∀ i, ∀ y ∈ C.M i, ∃ y' : P.Level 1, P.levelVal 1 y' = y := fun i y hy => ⟨P.levelMk 1 y (P.smoothSet_subset_levelSet 1 ((C.isSmoothSubmanifold i).subset_smoothSet hy)), rfl⟩
  have hd0 : P.degIndex (P.levelVal 1 x₀) = 0 := by
    obtain ⟨γ, h1, h2, -⟩ := hx₀
    exact (degIndex_eq_top h1).trans h2
  have hnear : ∀ᶠ y in 𝓝 (P.levelVal 1 x₀), (y ∈ U ∧ y ∈ C.U ∧ y ∈ K.V) ∧ ((∃ i, y ∈ C.M i) → IsOneSol R 𝒰 Λ y) ∧ P.degIndex y = 0 := by
    filter_upwards [hU, C.isOpen_U.mem_nhds C.mem_U, K.isOpen_V.mem_nhds K.mem_V, h.eventually_isOneSol hR hx₀ C, lemma_2_4_3 P (P.levelVal 1 x₀)] with y h1 h2 h3 h4 h5
    exact ⟨⟨h1, h2, h3⟩, h4, Nat.le_zero.1 (h5.trans_eq hd0)⟩
  obtain ⟨U', hUs, hU', hxU'⟩ := _root_.mem_nhds_iff.1 hnear
  have hinj : ∀ i, InjOn K.T (P.submanifoldTangent (C.M i) (P.levelVal 1 x₀)) := fun i α hα β hβ hαβ => by
    obtain ⟨L, hL, h2⟩ := hker i x₀ (C.mem_M i)
    obtain ⟨v, hv, rfl⟩ := h2.subset hα
    obtain ⟨w, hw, rfl⟩ := h2.subset hβ
    have h3 : K.TL K.mem_V (v - w) = 0 := by rw [map_sub, K.TL_apply, K.TL_apply, hαβ, sub_self]
    rw [K.TL_apply, K.T_eq (congrArg (P.levelVal 1) (tangentProj_eq_of_mem_fiber (v - w).2))] at h3
    have h4 := K.ker x₀ K.mem_source K.mem_O hx₀ L hL (v - w) (by rw [map_sub, LinearMap.mem_ker.1 hv, LinearMap.mem_ker.1 hw, sub_self]) h3
    exact congrArg Subtype.val (sub_eq_zero.1 h4)
  have hstr : ∀ i, ∀ y ∈ C.M i ∩ U', StrictAlong P (C.M i) K.F K.T y := fun i y hy => by
    obtain ⟨y, rfl⟩ := hlev i y hy.1
    intro φ hφ hyφ
    obtain ⟨D, h1, h2⟩ := K.strictAlong (C.isSmoothSubmanifold i) hy.1 (hUs hy.2).1.2.2 φ hφ hyφ
    exact ⟨D, fun α hα => (K.T_eq hα).trans (h1 α hα), h2⟩
  obtain ⟨V, hV, c, hc, hxV, hVU, main⟩ := exists_germ_charts (A := R.S.A.baseEP) C.isSubmanifoldOfDim hCm C.orient hp C.mem_M hU' hxU' hstr (fun i => K.contAlong (C.isSmoothSubmanifold i) (C.mem_M i) K.mem_V) hinj
  have hVs : ∀ y ∈ V, (y ∈ U ∧ y ∈ C.U ∧ y ∈ K.V) ∧ ((∃ i, y ∈ C.M i) → IsOneSol R 𝒰 Λ y) ∧ P.degIndex y = 0 := fun y hy => hUs (hVU hy)
  refine ⟨V, hV, c, hc, hxV, fun y hy => (hVs y hy).1.1, fun y hy => (hVs y hy).1.2, fun i y hy => (hVs y hy.2).2.1 ⟨i, hy.1⟩, fun i y hy => ?_, fun α η hη => ?_⟩
  · refine (hc i).regularAt_imageSheet _ hy (fun α hα => ?_) (K.contAlong (hc i).dim.1 hy (hVs y hy.2).1.2.2)
    have h2 : P.levelVal 1 (P.tangentProj α) = y := levelVal_tangentProj_of_mem hα
    have h3 := MPolyfold.isReducedVec_of_degIndex_eq_zero (isTame_rep R) (x := P.tangentProj α) (h2.symm ▸ (C.isSmoothSubmanifold i).subset_smoothSet hy.1) (h2.symm ▸ (hVs y hy.2).2.2) (α := α) rfl
    rwa [h2] at h3
  · refine main α η fun i y hy v hv => ?_
    obtain ⟨L, hL, h2⟩ := hker i y hy.1
    refine hη y hy.2 ((hVs _ hy.2).2.1 ⟨i, hy.1⟩) L hL v fun l => ?_
    obtain ⟨w, hw, h3⟩ := h2.subset (hv l)
    rw [← Subtype.ext h3]
    exact hw

end SFT

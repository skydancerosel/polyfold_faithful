import SFT.Marked.SheetImage
import SFT.Marked.FloorTangent
import Polyfold.Chapter9.BoundarySheets
import SFT.Marked.FloorSplits

/-!
# The sheets of a branched ep-subgroupoid as sheets in a chart, and their images under cut maps

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.3.8 (the orientation of the boundary), §§9.4 and 9.5;
Fish–Hofer, arXiv 1808.07147, Lectures 14.1 and 15.1, for the buildings with two floors.

* **`chartInteg_eq_integ`**, **`exists_msInteg_eq_integ`**: the integral over a sheet, near a point, is the integral over its image under a map with
  injective tangent map, for a form whose pull-back is the given one. With a chart as the map this reads the integral over the sheet in one chart;
  with an sc-smooth map it is the change of variables `∫_N c^*η = ∫_{c(N)} η`. `exists_form`: there is always such a form on the image.
* `exists_isSheetMap_family`: one neighbourhood for finitely many submanifolds.
* **`tangentWeight_imageSheet`**, **`tangentWeight_eq_sum_tangent`**: the weighted oriented tangents of the image sheets are those of the submanifolds.
* **`exists_boundarySheets_chart`**: this for the boundary sheets `∂₁Mᵢ` of an oriented tame structure and a chart.
* `exists_isSheetMap_pair`: the image under a pair of sc-smooth maps, in the product of two charts.
* **`ConsistentPerturbation.exists_isSheetMap_cut`**: near a solution with two floors a submanifold of the face which is tangent to a branch is mapped
  by the two cut maps to an embedded sheet in the product of the charts of the two floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid
noncomputable section

universe u

namespace SFT

/-! ## 1. Integrals -/

section Integral

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {W : X.FormEval n Ω} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {N : Set Obj}
  {F : Obj → G} {T : X.PObj.TangentSpace → G} {c : X.PObj.GraphChart n N}

/-- **The change of variables**: the integral of `ω` in the graph chart `c` over `A ∩ N` is the integral of `η` over the image of `A ∩ N`, if on `N` the
form `ω` is the pull-back of `η`. The dimension `n = 0` is allowed. -/
theorem chartInteg_eq_integ (h : IsSheetMap c F T) (g : Obj → X.PObj.OrTangent) {ω : Ω} {η : G → G [⋀^Fin n]→ₗ[ℝ] ℝ}
    (hη : ∀ a ∈ N, W.ev ω (c.tvec a) = η (F a) fun i => T (c.tvec a i)) (A : Set Obj) : W.chartInteg c ω g A = (h.imageSheet g).integ η (F '' (A ∩ N)) := by
  rw [h.integ_imageSheet]
  refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (image_mono inter_subset_right : c.coord '' (A ∩ N) ⊆ c.dom) ?_)
  refine (ae_restrict_iff' c.measurableSet_dom).2 (.of_forall fun u hu => ?_)
  change c.frameSgn g (c.q u) * W.ev ω (c.tvec (c.q u)) = _
  rw [hη _ (c.q_mem hu)]

/-- There is a form on the image whose pull-back is the given one. -/
theorem exists_form (h : IsSheetMap c F T) (ω : Ω) : ∃ η : G → G [⋀^Fin n]→ₗ[ℝ] ℝ, ∀ a ∈ N, W.ev ω (c.tvec a) = η (F a) fun i => T (c.tvec a i) := by
  classical
  have h1 : ∀ a (ha : a ∈ N), ∃ θ : G [⋀^Fin n]→ₗ[ℝ] ℝ, W.ev ω (c.tvec a) = θ fun i => T (c.tvec a i) := fun a ha => by
    obtain ⟨p, hp⟩ := exists_clm_leftInverse _ (h.injective_deriv ha)
    refine ⟨W.ev ω (c.tvec a) • ((parBasis n).det.compLinearMap (p : G →ₗ[ℝ] Par n)), ?_⟩
    have h2 : (fun i => p (T (c.tvec a i))) = parBasis n := by
      funext i
      rw [← congrFun (h.frame_imageSheet (fun _ => ⟨n, ∅, ∅⟩) ha) i]
      unfold Sheet.frame
      rw [h.dφ_imageSheet _ ha]
      exact congrArg (fun L : Par n →L[ℝ] Par n => L (parBasis n i)) hp
    change _ = W.ev ω (c.tvec a) * (parBasis n).det fun i => p (T (c.tvec a i))
    rw [h2, Basis.det_self, mul_one]
  choose θ hθ using h1
  refine ⟨fun y => if hy : y ∈ F '' N then θ hy.choose hy.choose_spec.1 else 0, fun a ha => ?_⟩
  have h2 : F a ∈ F '' N := mem_image_of_mem F ha
  have h3 : h2.choose = a := h.injOn h2.choose_spec.1 ha h2.choose_spec.2
  rw [hθ a ha]
  simp only [dif_pos h2]
  have h4 : ∀ b (hb : b ∈ N), b = a → θ b hb = θ a ha := by rintro b hb rfl; rfl
  rw [h4 _ h2.choose_spec.1 h3]

/-- **The integral over a sheet, near a point, as the integral over its image** `F(N ∩ V)`: there is a neighbourhood `V` of `y` such that for all forms `ω` and all
measurable `A ⊆ N ∩ V` one has `∫_A ω|(N, o) = ∫_{F(A)} η`, if `ω` is the pull-back of `η` on `N ∩ V`. -/
theorem exists_msInteg_eq_integ (hn : 0 < n) (hN : N ∈ W.msheets) (o : X.PObj.SubmanifoldOrientation N n) {y : Obj} (hy : y ∈ N) {U : Set Obj} (hU : IsOpen U) (hyU : y ∈ U)
    (hF : ∀ a ∈ N ∩ U, StrictAlong X.PObj N F T a) (hT : ContAlong X.PObj N T y) (hinj : InjOn T (X.PObj.submanifoldTangent N y)) :
    ∃ (V : Set Obj) (hV : IsOpen V) (c : X.PObj.GraphChart n (N ∩ V)) (h : IsSheetMap c F T), y ∈ V ∧ V ⊆ U ∧ ∀ (ω : Ω) (η : G → G [⋀^Fin n]→ₗ[ℝ] ℝ),
      (∀ a ∈ N ∩ V, W.ev ω (c.tvec a) = η (F a) fun i => T (c.tvec a i)) → ∀ A ⊆ N ∩ V, W.sheetNull.IsMeasIn N A →
        W.msInteg ω N o.tangent A = (h.imageSheet (o.restrict hV).tangent).integ η (F '' A) := by
  obtain ⟨D, -⟩ := hN.2
  obtain ⟨k, hk⟩ := mem_iUnion.1 (D.cover hy)
  obtain ⟨V, hV, hyV, hVU, c, h⟩ := exists_isSheetMap hN.1 hy (hU.inter (D.isOpen k)) ⟨hyU, hk⟩ (fun a ha => hF a ⟨ha.1, ha.2.1⟩) hT hinj
  have hNV : N ∩ V ∈ W.sheets := by
    have h1 := FormEval.inter_mem_sheets (D.mem k) hV
    rwa [inter_assoc, inter_eq_right.2 fun z hz => (hVU hz).2] at h1
  refine ⟨V, hV, c, h, hyV, fun z hz => (hVU hz).1, fun ω η hη A hA hAm => ?_⟩
  have hAN : A ⊆ N ∩ (N ∩ V) := fun z hz => ⟨(hA hz).1, hA hz⟩
  have hAm' := FormEval.isMeasIn_transfer hN.1.1.measurableSet_borel hAN hAm
  have h1 := (W.msheetIntegration hn).integ_congr ω N hN (N ∩ V) (FormEval.sheets_subset_msheets hNV) o (o.restrict hV) A hAN hAm fun z hz =>
    (MPolyfold.SubmanifoldOrientation.restrict_tangent o hV (hA hz).2).symm
  have he : A ∩ (N ∩ V) = A := inter_eq_left.2 hA
  have h2 : NullMeasurableSet ((FormEval.chart hNV).coord '' A) volume := he ▸ FormEval.nullMeasurableSet_coord_image (FormEval.chart hNV) hAm'
  refine h1.trans ((FormEval.msInteg_eq_integ hn hNV _ ω hAm').trans ((FormEval.integ_eq hNV _ ω A).trans ?_))
  rw [W.chartInteg_congr hNV.1 hNV.1 (FormEval.chart hNV) c (o.restrict hV) (o.restrict hV) ω (fun z hz => ⟨hA hz, hA hz⟩) h2 fun _ _ => rfl,
    chartInteg_eq_integ h _ hη, he]

end Integral

/-! ## 2. Weighted oriented tangents of a family -/

section Family

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] {n : ℕ} {F : X → G} {T : P.TangentSpace → G} {ι : Type*}

/-- **One neighbourhood for finitely many submanifolds through `y`.** -/
theorem exists_isSheetMap_family [Finite ι] {N : ι → Set X} (hN : ∀ i, P.IsSubmanifoldOfDim (N i) n) {y : X} {U : Set X} (hU : IsOpen U) (hyU : y ∈ U)
    (hF : ∀ i, y ∈ N i → ∀ a ∈ N i ∩ U, StrictAlong P (N i) F T a) (hT : ∀ i, y ∈ N i → ContAlong P (N i) T y) (hinj : ∀ i, y ∈ N i → InjOn T (P.submanifoldTangent (N i) y)) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∀ i, y ∈ N i → ∃ c : P.GraphChart n (N i ∩ V), IsSheetMap c F T := by
  have h1 : ∀ i, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ (y ∈ N i → ∃ c : P.GraphChart n (N i ∩ V), IsSheetMap c F T) := fun i => by
    by_cases hy : y ∈ N i
    · obtain ⟨V, hV, hyV, hVU, h2⟩ := exists_isSheetMap (hN i) hy hU hyU (hF i hy) (hT i hy) (hinj i hy)
      exact ⟨V, hV, hyV, hVU, fun _ => h2⟩
    · exact ⟨U, hU, hyU, subset_rfl, fun h => absurd h hy⟩
  choose V hV hyV hVU h2 using h1
  have hO : IsOpen (U ∩ ⋂ i, V i) := hU.inter (isOpen_iInter_of_finite hV)
  refine ⟨U ∩ ⋂ i, V i, hO, ⟨hyU, mem_iInter.2 hyV⟩, inter_subset_left, fun i hy => ?_⟩
  obtain ⟨c, h⟩ := h2 i hy
  have he : N i ∩ (U ∩ ⋂ j, V j) = N i ∩ V i ∩ (U ∩ ⋂ j, V j) := by
    ext z; exact ⟨fun hz => ⟨⟨hz.1, mem_iInter.1 hz.2.2 i⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  rw [he]
  exact ⟨c.restrict hO, h.restrict hO⟩

variable [Fintype ι] {N : ι → Set X} {c : ∀ i, P.GraphChart n (N i)}

open Classical in
/-- **The weighted oriented tangents of the image sheets**, for a map which is injective on the union of the submanifolds. -/
theorem tangentWeight_imageSheet (h : ∀ i, IsSheetMap (c i) F T) (o : ∀ i, P.SubmanifoldOrientation (N i) n) (σ : ι → ℝ) (hF : InjOn F (⋃ i, N i)) {a : X} (ha : a ∈ ⋃ i, N i)
    (S : Set (Fin n → G)) : Sheet.tangentWeight (fun i => (h i).imageSheet (o i).tangent) σ (F a) S =
      ∑ i, if a ∈ N i ∧ (fun (v : Fin n → P.TangentSpace) j => T (v j)) '' (o i).frames a = S then σ i else 0 := by
  unfold Sheet.tangentWeight
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  have h1 : F a ∈ ((h i).imageSheet (o i).tangent).carrier ↔ a ∈ N i := by
    rw [(h i).carrier_imageSheet]
    refine ⟨?_, fun hi => mem_image_of_mem F hi⟩
    rintro ⟨b, hb, hba⟩
    exact hF (mem_iUnion.2 ⟨i, hb⟩) ha hba ▸ hb
  rw [h1]
  exact and_congr_right fun hi => by rw [(h i).posFrames_imageSheet (o i) hi]

/-- An oriented tangent space is determined by the set of its positive frames, also in dimension `0`. -/
theorem carrier_eq_of_frames_eq {a : X} {L L' : Set P.TangentSpace} {O : Set (Fin n → P.TangentSpace)} (h : P.IsOrientedAt a ⟨n, L, O⟩) (h' : P.IsOrientedAt a ⟨n, L', O⟩) :
    L = L' := by
  have key : ∀ {L L' : Set P.TangentSpace}, P.IsOrientedAt a ⟨n, L, O⟩ → P.IsOrientedAt a ⟨n, L', O⟩ → L ⊆ L' := by
    intro L L' h h' α hα
    obtain ⟨φ, hφ, haφ⟩ := P.exists_isChart_mem_source a
    obtain ⟨M, hM, hfin, hr, ω, hω⟩ := h.isChartOrientation hφ haφ
    obtain ⟨M', hM', hfin', hr', ω', hω'⟩ := h'.isChartOrientation hφ haφ
    have hle : M ≤ M' := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Submodule.finrank_eq_zero.1 hr]; exact bot_le
      · obtain ⟨v, hv⟩ := h.exists_mem_frames hn
        obtain ⟨-, b, hb, -⟩ := (show v ∈ chartFrames hφ L M ω from hω ▸ hv)
        obtain ⟨-, b', hb', -⟩ := (show v ∈ chartFrames hφ L' M' ω' from hω' ▸ hv)
        intro w hw
        have h1 := b.sum_repr ⟨w, hw⟩
        have h2 : w = ∑ i, b.repr ⟨w, hw⟩ i • (b' i : φ.model.E 0) := by
          conv_lhs => rw [show w = ((⟨w, hw⟩ : M) : φ.model.E 0) from rfl, ← h1]
          rw [Submodule.coe_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, hb i, hb' i]
        rw [h2]
        exact Submodule.sum_mem _ fun i _ => M'.smul_mem _ (b' i).2
    have h3 : chartVec hφ α ∈ (M' : Set (φ.model.E 0)) := hle (show chartVec hφ α ∈ (M : Set (φ.model.E 0)) from hM ▸ mem_image_of_mem _ hα)
    rw [hM'] at h3
    obtain ⟨β, hβ, hβα⟩ := h3
    exact chartVec_injOn hφ haφ (h'.1 β hβ) (h.1 α hα) hβα ▸ hβ
  exact Subset.antisymm (key h h') (key h' h)

open Classical in
/-- **The weighted oriented tangents of the image sheets are those of the submanifolds**: if `T` is injective on the tangent vectors over `a`, as for a chart, the
weight of the image of an oriented `n`-plane `g = (L, O)` over `a` is the sum of the weights of the submanifolds through `a` with `T_a(Nᵢ, oᵢ) = g`. -/
theorem tangentWeight_eq_sum_tangent (h : ∀ i, IsSheetMap (c i) F T) (o : ∀ i, P.SubmanifoldOrientation (N i) n) (σ : ι → ℝ) (hF : InjOn F (⋃ i, N i)) {a : X} (ha : a ∈ ⋃ i, N i)
    (hT : InjOn T {α | P.levelVal 1 (P.tangentProj α) = a}) {L : Set P.TangentSpace} {O : Set (Fin n → P.TangentSpace)} (hg : P.IsOrientedAt a ⟨n, L, O⟩) :
    Sheet.tangentWeight (fun i => (h i).imageSheet (o i).tangent) σ (F a) ((fun (v : Fin n → P.TangentSpace) j => T (v j)) '' O) =
      ∑ i, if a ∈ N i ∧ (o i).tangent a = ⟨n, L, O⟩ then σ i else 0 := by
  rw [tangentWeight_imageSheet h o σ hF ha]
  refine Finset.sum_congr rfl fun i _ => if_congr (and_congr_right fun hi => ?_) rfl rfl
  have hoi := (o i).isOrientedAt a hi
  have hsub : ∀ {O O' : Set (Fin n → P.TangentSpace)}, (∀ v ∈ O, ∀ j, P.levelVal 1 (P.tangentProj (v j)) = a) → (∀ v ∈ O', ∀ j, P.levelVal 1 (P.tangentProj (v j)) = a) →
      (fun (v : Fin n → P.TangentSpace) j => T (v j)) '' O = (fun v j => T (v j)) '' O' → O ⊆ O' := fun {O O'} h1 h2 h3 v hv => by
    obtain ⟨w, hw, hwv⟩ := h3.subset (mem_image_of_mem _ hv)
    have h4 : w = v := funext fun j => hT (h2 w hw j) (h1 v hv j) (congrFun hwv j)
    exact h4 ▸ hw
  have h1 : ∀ v ∈ (o i).frames a, ∀ j, P.levelVal 1 (P.tangentProj (v j)) = a := fun v hv j => hoi.1 _ (hoi.mem_carrier hv j)
  have h2 : ∀ v ∈ O, ∀ j, P.levelVal 1 (P.tangentProj (v j)) = a := fun v hv j => hg.1 _ (hg.mem_carrier hv j)
  constructor
  · intro h3
    obtain rfl : (o i).frames a = O := Subset.antisymm (hsub h1 h2 h3) (hsub h2 h1 h3.symm)
    obtain rfl := carrier_eq_of_frames_eq hoi hg
    rfl
  · intro h3
    have h4 : (o i).frames a = O := by
      have h5 := h3
      simp only [SubmanifoldOrientation.tangent, OrTangent.mk.injEq, heq_eq_eq, true_and] at h5
      exact h5.2
    rw [h4]

end Family

/-! ## 3. The boundary sheets in a chart -/

section Boundary

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {Θ : Obj → ℚ} {m : ℕ} {x : Obj}

/-- The submanifolds `N i` through `y`, near `y`, are sheets in any chart around `y`. -/
theorem exists_sheets_chart {n : ℕ} {ι : Type*} [Finite ι] {N : ι → Set Obj} (hN : ∀ i, X.PObj.IsSubmanifoldOfDim (N i) n) {y : Obj} {ψ : MChart Obj} (hψ : X.PObj.IsChart ψ)
    (hyψ : y ∈ ψ.source) : ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ ψ.source ∧ ∀ i, y ∈ N i → ∃ c : X.PObj.GraphChart n (N i ∩ V), IsSheetMap c ψ (chartVec hψ) :=
  exists_isSheetMap_family hN ψ.isOpen_source hyψ (fun i _ _ ha => strictAlong_chart (hN i).1 ha.1 hψ ha.2) (fun i hy => contAlong_chart (hN i).1 hy hψ hyψ)
    fun _ _ _ hα _ hβ h => chartVec_injOn hψ hyψ hα.1 hβ.1 h

/-- **The boundary sheets of an oriented tame structure as sheets in one chart**: near `y` the sheets `∂₁Mᵢ` through `y`, with the orientation of Definition 9.3.8, are sheets in
the chart `ψ`, and their weighted oriented tangents are the sums of the weights over the oriented tangent spaces `∂T_a(Mᵢ, oᵢ)`. -/
theorem exists_boundarySheets_chart (C : X.OrientedTameStructure (m + 1) Θ x) (σ : C.ι → ℝ) {y : Obj} {ψ : MChart Obj} (hψ : X.PObj.IsChart ψ) (hyψ : y ∈ ψ.source) :
    letI := Fintype.ofFinite {i // y ∈ C.boundarySheet i}
    ∃ (V : Set Obj) (hV : IsOpen V) (c : ∀ i : {i // y ∈ C.boundarySheet i}, X.PObj.GraphChart m (C.boundarySheet i ∩ V)) (h : ∀ i, IsSheetMap (c i) ψ (chartVec hψ)),
      y ∈ V ∧ V ⊆ ψ.source ∧ ∀ a ∈ ⋃ i : {i // y ∈ C.boundarySheet i}, C.boundarySheet i ∩ V, ∀ (L : Set X.PObj.TangentSpace) (O : Set (Fin m → X.PObj.TangentSpace)),
        X.PObj.IsOrientedAt a ⟨m, L, O⟩ → open Classical in
          Sheet.tangentWeight (fun i => (h i).imageSheet ((C.boundaryOrient i).restrict hV).tangent) (fun i => σ i) (ψ a) ((fun (v : Fin m → X.PObj.TangentSpace) j => chartVec hψ (v j)) '' O) =
            ∑ i : {i // y ∈ C.boundarySheet i}, if a ∈ C.boundarySheet i ∩ V ∧ X.PObj.boundaryOp ((C.orient i).tangent a) = ⟨m, L, O⟩ then σ i else 0 := by
  classical
  let := Fintype.ofFinite {i // y ∈ C.boundarySheet i}
  obtain ⟨V, hV, hyV, hVψ, h1⟩ := exists_sheets_chart (fun i : {i // y ∈ C.boundarySheet i} => C.isSubmanifoldOfDim_boundarySheet i) hψ hyψ
  choose c h using fun i : {i // y ∈ C.boundarySheet i} => h1 i i.2
  refine ⟨V, hV, c, h, hyV, hVψ, fun a ha _ _ hg => ?_⟩
  have haV : a ∈ V := by obtain ⟨i, hi⟩ := mem_iUnion.1 ha; exact hi.2
  have hinj : InjOn ψ (⋃ i : {i // y ∈ C.boundarySheet i}, C.boundarySheet i ∩ V) := fun p hp q hq hpq => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    rw [← ψ.symm_apply_apply (hVψ hi.2), hpq, ψ.symm_apply_apply (hVψ hj.2)]
  refine (tangentWeight_eq_sum_tangent h (fun i => (C.boundaryOrient i).restrict hV) (fun i => σ i) hinj ha (chartVec_injOn hψ (hVψ haV)) hg).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : a ∈ C.boundarySheet i ∩ V
  · have h2 : ((C.boundaryOrient i).restrict hV).tangent a = X.PObj.boundaryOp ((C.orient i).tangent a) := by
      rw [SubmanifoldOrientation.restrict_tangent _ hV haV, C.boundaryOrient_tangent i hi.1]
    simp only [hi, true_and, h2]
  · exact (if_neg fun h => hi h.1).trans (if_neg fun h => hi h.1).symm

end Boundary

/-! ## 4. Pairs of maps, and the cut maps -/

section Pair

variable {X Y Y' : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {Q' : MPolyfold Y'} {n : ℕ} {N : Set X}

/-- **The image of a submanifold under a pair of sc-smooth maps, in the product of two charts**: if the pair of the tangent maps is injective on `T_yN`, the image of `N`
near `y` is an embedded sheet. -/
theorem exists_isSheetMap_pair (hN : P.IsSubmanifoldOfDim N n) {y : X} (hy : y ∈ N) {U : Set X} {f : X → Y} {f' : X → Y'} (hf : P.IsScSmoothOn Q f U) (hf' : P.IsScSmoothOn Q' f' U)
    (hyU : y ∈ U) {ψ : MChart Y} (hψ : Q.IsChart ψ) (hfy : f y ∈ ψ.source) {ψ' : MChart Y'} (hψ' : Q'.IsChart ψ') (hfy' : f' y ∈ ψ'.source)
    (hinj : ∀ α ∈ P.submanifoldTangent N y, ∀ β ∈ P.submanifoldTangent N y, tangentMapOn hf α = tangentMapOn hf β → tangentMapOn hf' α = tangentMapOn hf' β → α = β) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∩ (f ⁻¹' ψ.source ∩ f' ⁻¹' ψ'.source) ∧
      ∃ c : P.GraphChart n (N ∩ V), IsSheetMap c (fun a => (ψ (f a), ψ' (f' a))) fun α => (chartVec hψ (tangentMapOn hf α), chartVec hψ' (tangentMapOn hf' α)) := by
  have hO : IsOpen (U ∩ f ⁻¹' ψ.source ∩ (U ∩ f' ⁻¹' ψ'.source)) :=
    (hf.continuousOn.isOpen_inter_preimage hf.isOpen ψ.isOpen_source).inter (hf'.continuousOn.isOpen_inter_preimage hf.isOpen ψ'.isOpen_source)
  obtain ⟨V, hV, hyV, hVU, c, h⟩ := exists_isSheetMap (F := fun a => (ψ (f a), ψ' (f' a))) (T := fun α => (chartVec hψ (tangentMapOn hf α), chartVec hψ' (tangentMapOn hf' α)))
    hN hy hO ⟨⟨hyU, hfy⟩, hyU, hfy'⟩
    (fun a ha => (strictAlong_of_isScSmoothOn hN.1 hf ha.1 ha.2.1.1 hψ ha.2.1.2).prodMk (strictAlong_of_isScSmoothOn hN.1 hf' ha.1 ha.2.1.1 hψ' ha.2.2.2))
    ((contAlong_of_isScSmoothOn hN.1 hf hy hyU hψ hfy).prodMk (contAlong_of_isScSmoothOn hN.1 hf' hy hyU hψ' hfy')) (fun α hα β hβ hab => by
      have hlv : ∀ α ∈ P.submanifoldTangent N y, α ∈ P.tangentPreimage U := fun α hα => by change _ ∈ U; rw [hα.1]; exact hyU
      have h1 : chartVec hψ (tangentMapOn hf α) = chartVec hψ (tangentMapOn hf β) := (Prod.mk.inj hab).1
      have h2 : chartVec hψ' (tangentMapOn hf' α) = chartVec hψ' (tangentMapOn hf' β) := (Prod.mk.inj hab).2
      refine hinj α hα β hβ ?_ ?_
      · exact chartVec_injOn hψ hfy ((levelVal_tangentProj_tangentMapOn hf (hlv α hα)).trans (congrArg f hα.1))
          ((levelVal_tangentProj_tangentMapOn hf (hlv β hβ)).trans (congrArg f hβ.1)) h1
      · exact chartVec_injOn hψ' hfy' ((levelVal_tangentProj_tangentMapOn hf' (hlv α hα)).trans (congrArg f' hα.1))
          ((levelVal_tangentProj_tangentMapOn hf' (hlv β hβ)).trans (congrArg f' hβ.1)) h2)
  exact ⟨V, hV, hyV, fun z hz => ⟨(hVU hz).1.1, (hVU hz).1.2, (hVU hz).2.2⟩, c, h⟩

end Pair

section Cut

open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15
open StrongPolyfoldBundle SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **The images of the sheets of a face under the cut maps are embedded sheets**: near a solution `x` with two floors there are sc-smooth cut maps to the two floors such that each
submanifold `N ∋ x` with `T_xN ⊆ ker L ∩ T^R_x` for a branch `L` is mapped, near `x`, to an embedded sheet in the product of any two charts around the images of `x`. -/
theorem ConsistentPerturbation.exists_isSheetMap_cut (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 1) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    ∃ (O : Set R.S.A.Obj) (cut : Fin 2 → R.S.A.Obj → R.S.A.Obj) (hc : ∀ i, R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj (cut i) O), R.S.A.X.PObj.levelVal 1 x ∈ O ∧
      (∀ y ∈ O, R.S.A.X.PObj.degIndex y = 1 → ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → ∀ i (hi : i.1 ≤ γ.data.top), R.g (cut i y) = buildingClass δ (γ.floorBlock hi)) ∧
        ∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ (k : ℕ) (N : Set R.S.A.Obj), R.S.A.X.PObj.IsSubmanifoldOfDim N k → R.S.A.X.PObj.levelVal 1 x ∈ N →
          R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 x) ⊆ Subtype.val '' (LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x : Set (R.S.A.X.PObj.tangentFiber x)) →
            ∀ (ψ : Fin 2 → MChart R.S.A.Obj) (hψ : ∀ i, R.S.A.X.PObj.IsChart (ψ i)), (∀ i, cut i (R.S.A.X.PObj.levelVal 1 x) ∈ (ψ i).source) →
              ∃ V, IsOpen V ∧ R.S.A.X.PObj.levelVal 1 x ∈ V ∧ V ⊆ O ∧ ∃ c : R.S.A.X.PObj.GraphChart k (N ∩ V),
                IsSheetMap c (fun a => (ψ 0 (cut 0 a), ψ 1 (cut 1 a))) fun v => (chartVec (hψ 0) (tangentMapOn (hc 0) v), chartVec (hψ 1) (tangentMapOn (hc 1) v)) := by
  obtain ⟨O, hxO, cut, xb, hc, hxb, h1, h2⟩ := h.over.exists_ker_equiv hn hR hα (h.splitsAtFloors hR (isTameFredholm_rep hn hR).1 hα) ht hx
  let e : Fin 2 → Fin (α.data.top + 1) := Fin.cast (by rw [ht])
  have he : ∀ i, ∃ j, e j = i := fun i => ⟨Fin.cast (by rw [ht]) i, rfl⟩
  refine ⟨O, fun i => cut (e i), fun i => hc (e i), hxO, fun y hy hd γ hγ i hi => h1 y hy (hd.trans ht.symm) γ hγ (e i) hi, fun L hL k N hN hxN hT ψ hψ hψx => ?_⟩
  obtain ⟨Lb, -, E', hE⟩ := h2 L hL
  obtain ⟨V, hV, hxV, hVO, c, hsm⟩ := exists_isSheetMap_pair hN hxN (hc (e 0)) (hc (e 1)) hxO (hψ 0) (hψx 0) (hψ 1) (hψx 1) fun v hv w hw h3 h4 => by
    obtain ⟨v', hv', rfl⟩ := hT hv
    obtain ⟨w', hw', rfl⟩ := hT hw
    have h5 : E' ⟨v', hv'⟩ = E' ⟨w', hw'⟩ := by
      funext i
      refine Subtype.ext ((hE ⟨v', hv'⟩ i).trans (Eq.trans ?_ (hE ⟨w', hw'⟩ i).symm))
      refine Subtype.ext ((tangentMapOnCLM_apply (hc i) hxO (hxb i) v').trans (Eq.trans ?_ (tangentMapOnCLM_apply (hc i) hxO (hxb i) w').symm))
      obtain ⟨j, rfl⟩ := he i
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact h3
      · exact h4
    exact congrArg (fun z => z.1.1) (E'.injective h5)
  exact ⟨V, hV, hxV, fun z hz => (hVO hz).1, c, hsm⟩

end Cut

end SFT

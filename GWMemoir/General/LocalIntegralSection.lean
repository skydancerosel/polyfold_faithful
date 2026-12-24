import GWMemoir.General.ConstantIntegralSection

/-!
# The integral over the solution set of a transversal section, for a form supported in an open set

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), and the integration theory of Theorem 16.6.6 and
Definition 9.5.6 of the book *Polyfold and Fredholm Theory*.

The statements of `GWMemoir.General.ConstantIntegralSuborbifold` and `GWMemoir.General.ConstantIntegralSection` with assumptions over an open subset
`V` of the closed oriented manifold `M` only.  Let `η` be a form of top degree on `M` which vanishes outside a closed set `K ⊆ V`, and let `ev` map the
solution set to `M`.  At the solutions over `V` the isotropy groups are trivial and `ev` is a bijection of the orbits onto `V` which preserves the
orientation, with `θ = ev^*η`; at the other solutions `θ` vanishes on the tangent spaces.  Then the integral of `θ` is `∫_M η`.  Nothing is assumed on
the isotropy, the fibres of `ev` or the orientation at the solutions outside `V`, for example at stable maps with nodes.

* `massOn_eq_zero`, `massOn_eq_orientedIntegral`: `∫_S η = 0` if `η` vanishes on `S`, and `∫_V η = ∫_M η` if `η` vanishes outside `V`;
* `chartInteg_eq_zero`: the integral over a sheet of a form which vanishes on its tangent spaces is `0`;
* **`tameBranchedIntegral_eq_orientedIntegral_of_isOpen`**: compact oriented branched suborbifolds with weights in `{0, 1}`;
* **`integral_eq_orientedIntegral_of_isOpen`**: the solution set of a transversal section with the multisection `λ = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid

noncomputable section

namespace GWMemoir.General

section Suborbifold

universe u v

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Z : Type v} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] (h : Z ≃ₜ M)
  {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ}

section Sheet

variable {N : Set Obj}

/-- The integral over a sheet of a form which vanishes on the tangent spaces of the sheet is `0`. -/
lemma chartInteg_eq_zero (𝓕 : X.FormEval n Ω) (c : X.PObj.GraphChart n N) (oN : X.PObj.SubmanifoldOrientation N n) (w : Ω)
    (h0 : ∀ y ∈ N, ∀ v : Fin n → X.PObj.TangentSpace, (∀ i, v i ∈ X.PObj.submanifoldTangent N y) → 𝓕.ev w v = 0) {A : Set Obj} :
    𝓕.chartInteg c w oN.tangent A = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [c.q_coord' hy.2]
  unfold FormEval.density
  rw [h0 y hy.2 _ (c.tvec_mem hy.2), mul_zero]

end Sheet

/-- The integral over a set on which the form vanishes is `0`. -/
lemma massOn_eq_zero [CompactSpace M] [T2Space M] (b : Basis (Fin n) ℝ F) {o : TangentOrientation I M n} {η : ManifoldForm I M n} {S : Set M}
    (h0 : ∀ x ∈ S, valueAt η x = 0) : massOn b o η S = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨K, hK, hPK, hKs⟩ := (chosenPieces H M).cpt j
  have h1 : S ∩ (chosenPieces H M).P j ⊆ (chartAt H ((chosenPieces H M).ctr j)).source := inter_subset_right.trans (hPK.trans hKs)
  rw [chartMass_def]
  refine setIntegral_eq_zero_of_forall_eq_zero ?_
  rintro _ ⟨x, hx, rfl⟩
  unfold chartDensity signedValue
  rw [coordPt_ptCoord b (h1 hx), h0 x hx.1]
  exact mul_zero _

/-- **`∫_V η = ∫_M η`** for a form which vanishes outside the open set `V`. -/
lemma massOn_eq_orientedIntegral [CompactSpace M] [T2Space M] (b : Basis (Fin n) ℝ F) {o : TangentOrientation I M n} {τ η : ManifoldForm I M n}
    (hτ : OrientedByForm o τ) (hn : 0 < n) (hη : ManifoldForm.ContMDiffForm I ∞ η) {V : Set M} (hV : IsOpen V) (h0 : ∀ x ∉ V, valueAt η x = 0) :
    massOn b o η V = orientedIntegral b o η := by
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [← massOn_univ, ← union_compl_self V, massOn_union b hτ hn hη hV.measurableSet hV.measurableSet.compl disjoint_compl_right,
    massOn_eq_zero (o := o) (S := Vᶜ) b h0, add_zero]

/-- The image of a Borel set of a compact space under a continuous map which is injective over an open set. -/
private lemma measurableSet_image_of_injOn {A B : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B] {g : A → B} {V : Set B} (hV : IsOpen V) (hg : Continuous g)
    (hi : InjOn g (g ⁻¹' V)) {K : Set A} (hK : MeasurableSet K) : MeasurableSet (g '' (K ∩ g ⁻¹' V)) := by
  have h1 : IsClosedMap (V.restrictPreimage g) := hg.isClosedMap.restrictPreimage V
  have h2 : Injective (V.restrictPreimage g) := fun x y hxy => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val hxy))
  have h3 : MeasurableEmbedding (V.restrictPreimage g) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (hg.restrictPreimage) h2 h1).measurableEmbedding
  have h4 := hV.measurableSet.subtype_image (h3.measurableSet_image.2 (measurable_subtype_coe hK))
  convert h4 using 1
  ext q; constructor
  · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩; exact ⟨⟨g x, hxV⟩, ⟨⟨x, hxV⟩, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨hx, x.2⟩, rfl⟩

variable [CompactSpace M] [T2Space M]

/-- **The integral over a compact oriented suborbifold, for a form supported in an open set `V`**: `η` vanishes outside a closed set `K₀ ⊆ V`, over
`V` the suborbifold has trivial isotropy and `f` maps its orbit space bijectively onto `V` with the orientation, and `ω` vanishes on the tangent spaces
at the points which `f` maps outside `V`. -/
theorem tameBranchedIntegral_eq_orientedIntegral_of_isOpen (𝓕 : X.FormEval n Ω) (hn : 0 < n) (hΘ : X.IsBranchedEpSubgroupoid Θ) (hcpt : X.IsCompactBranched Θ)
    (hT : X.IsOrientation Θ T) (hloc : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T) (w : Ω)
    {f : Obj → Z} (hf : X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) f) (hinv : ∀ φ : Mor, f (X.src φ) = f (X.tgt φ))
    {V₀ K₀ : Set M} (hV₀ : IsOpen V₀) (hK₀ : IsClosed K₀) (hKV : K₀ ⊆ V₀)
    (h01 : ∀ y ∈ supp Θ, Θ y = 1) (hiso : ∀ y ∈ supp Θ, h (f y) ∈ V₀ → Subsingleton (X.Isotropy y))
    (hinj : ∀ y ∈ supp Θ, ∀ y' ∈ supp Θ, h (f y) ∈ V₀ → f y = f y' → X.π y = X.π y') (hsurj : ∀ q, h q ∈ V₀ → ∃ y ∈ supp Θ, f y = q)
    (b : Basis (Fin n) ℝ F) {o : TangentOrientation I M n} {τ : ManifoldForm I M n} (hτ : OrientedByForm o τ)
    {η : ManifoldForm I M n} (hη : ManifoldForm.ContMDiffForm I ∞ η) (hη0 : ∀ x ∉ K₀, valueAt η x = 0)
    (hev : ∀ N : Set Obj, X.PObj.IsSmoothSubmanifold N → N ⊆ supp Θ → ∀ y ∈ N, h (f y) ∈ V₀ → ∀ v : Fin n → X.PObj.TangentSpace,
      (∀ i, v i ∈ X.PObj.submanifoldTangent N y) → 𝓕.ev w v = valueAt η (h (f y)) (fun i => imageVec h hf (v i)))
    (hev0 : ∀ N : Set Obj, X.PObj.IsSmoothSubmanifold N → N ⊆ supp Θ → ∀ y ∈ N, h (f y) ∉ V₀ → ∀ v : Fin n → X.PObj.TangentSpace,
      (∀ i, v i ∈ X.PObj.submanifoldTangent N y) → 𝓕.ev w v = 0)
    (hor : ∀ y ∈ supp Θ, h (f y) ∈ V₀ → ∀ g ∈ (T y).support, ∀ v : Fin n → X.PObj.TangentSpace, (∀ i, v i ∈ g.carrier) →
      (g.IsPos v ↔ IsPositiveBasis (tangentOrToModel (o (h (f y)))) (fun i => imageVec h hf (v i)))) :
    𝓕.tameBranchedIntegral hn hΘ hcpt hT hloc w = orientedIntegral b o η := by
  classical
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ := borel (X.orbitSupp Θ)
  have : BorelSpace (X.orbitSupp Θ) := ⟨rfl⟩
  have : CompactSpace (X.orbitSupp Θ) := isCompact_iff_compactSpace.1 hcpt
  have hfc : Continuous f := continuousOn_univ.1 (hf.continuousOn.mono (subset_univ _))
  have hind : Θ = (supp Θ).indicator 1 := by
    funext y
    by_cases hy : y ∈ supp Θ
    · rw [indicator_of_mem hy, h01 y hy]; rfl
    · rw [indicator_of_notMem hy]
      exact le_antisymm (not_lt.1 hy) (hΘ.nonneg y)
  have hresp : ∀ y y' : Obj, X.Isomorphic y y' → h (f y) = h (f y') := by
    rintro _ _ ⟨φ, rfl, rfl⟩; rw [hinv φ]
  let g : X.OrbitSpace → M := Quotient.lift (fun y => h (f y)) hresp
  have hgπ : ∀ y, g (X.π y) = h (f y) := fun _ => rfl
  have hgc : Continuous g := (h.continuous.comp hfc).quotient_lift hresp
  let ev : X.orbitSupp Θ → M := fun s => g s.1
  have hevc : Continuous ev := hgc.comp continuous_subtype_val
  let W : Set (X.orbitSupp Θ) := ev ⁻¹' V₀
  have hWo : IsOpen W := hV₀.preimage hevc
  have hevi : InjOn ev W := by
    rintro ⟨_, y, hy, rfl⟩ hyV ⟨_, y', hy', rfl⟩ - hyy
    exact Subtype.ext (hinj y hy y' hy' hyV (h.injective hyy))
  have hmeas : ∀ {K : Set (X.orbitSupp Θ)}, MeasurableSet K → MeasurableSet (ev '' (K ∩ W)) := fun {K} hK =>
    measurableSet_image_of_injOn hV₀ hevc hevi hK
  have huniv : ev '' (univ ∩ W) = V₀ := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨s, hs, rfl⟩; exact hs.2
    obtain ⟨y, hy, hyq⟩ := hsurj (h.symm q) (by rwa [h.apply_symm_apply])
    have e1 : h (f y) = q := by rw [hyq, h.apply_symm_apply]
    exact ⟨⟨X.π y, y, hy, rfl⟩, ⟨mem_univ _, by change h (f y) ∈ V₀; rwa [e1]⟩, e1⟩
  rw [← massOn_eq_orientedIntegral b hτ hn hη hV₀ fun x hx => hη0 x fun h' => hx (hKV h'), ← huniv]
  refine EpLocal.tameBranchedIntegral_eq_of_local 𝓕 hn hΘ hcpt hT hloc w (fun K => massOn b o η (ev '' (K ∩ W))) (by simp [massOn_empty])
    (fun K₁ K₂ h₁ h₂ hd => ?_) ?_
  · rw [union_inter_distrib_right, image_union]
    refine massOn_union b hτ hn hη (hmeas h₁) (hmeas h₂) (disjoint_left.2 ?_)
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', e⟩
    exact disjoint_left.1 hd hs.1 (hevi hs'.2 hs.2 e ▸ hs'.1)
  rintro ⟨_, x, hx, rfl⟩
  by_cases hxV₀ : h (f x) ∈ V₀
  swap
  · -- near `x` the form vanishes on the tangent spaces
    have hexo : IsOpen ((fun y => h (f y)) ⁻¹' K₀ᶜ) := hK₀.isOpen_compl.preimage (h.continuous.comp hfc)
    obtain ⟨C₀, hC₀⟩ := hloc x hx
    obtain ⟨C, hS, hCT, hCW, -⟩ := EpLocal.exists_restrict_mem_sheets_subset 𝓕 (FormEval.tameOpen _) C₀ hC₀ hexo fun h' => hxV₀ (hKV h')
    obtain ⟨hM, hσ⟩ := EpLocal.M_eq_of_indicator hind C.toLocalBranchingStructure hx
    refine ⟨Subtype.val ⁻¹' (X.π '' C.U), (proposition_7_1_8 X _ C.isOpen_U).preimage continuous_subtype_val, ⟨x, C.mem_U, rfl⟩, x, C, hS, hCT, ?_, ?_⟩
    · rintro _ ⟨s, ⟨y, hy, hys⟩, rfl⟩; exact ⟨y, hy, hys⟩
    intro K hK hKO
    have hmass : massOn b o η (ev '' (K ∩ W)) = 0 := by
      refine massOn_eq_zero b ?_
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨y, hy, hys⟩ := hKO hs.1
      change valueAt η (g s.1) = 0
      rw [← hys]; exact hη0 _ (hCW hy)
    have key : ∀ i, 𝓕.integ w (C.M i) (C.orient i).tangent (X.π ⁻¹' (Subtype.val '' K) ∩ C.M i) = 0 := by
      intro i
      have hMZ : C.M i ⊆ supp Θ := by rw [hM i]; exact inter_subset_left
      rw [FormEval.integ_eq (hS i) (C.orient i)]
      refine chartInteg_eq_zero 𝓕 _ (C.orient i) w fun y hy v hv => ?_
      by_cases hyV : h (f y) ∈ V₀
      · rw [hev (C.M i) (C.isSubmanifoldOfDim i).1 hMZ y hy hyV v hv, hη0 _ (hCW (C.subset_U i hy))]; rfl
      · exact hev0 (C.M i) (C.isSubmanifoldOfDim i).1 hMZ y hy hyV v hv
    unfold OrientedTameStructure.localMeasure OrientedTameStructure.sheetSum
    refine (congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans ((mul_zero _).trans hmass.symm)
    exact (congrArg _ (key i)).trans (mul_zero _)
  set e := chartAt H (h (f x))
  have hexo : IsOpen ((fun y => h (f y)) ⁻¹' (e.source ∩ V₀)) := (e.open_source.inter hV₀).preimage (h.continuous.comp hfc)
  obtain ⟨C₀, hC₀⟩ := hloc x hx
  obtain ⟨C, hS, hCT, hCW, -⟩ := EpLocal.exists_restrict_mem_sheets_subset 𝓕 (FormEval.tameOpen _) C₀ hC₀ hexo ⟨mem_chart_source H (h (f x)), hxV₀⟩
  obtain ⟨hM, hσ⟩ := EpLocal.M_eq_of_indicator hind C.toLocalBranchingStructure hx
  have hpara : ∀ i, ParacompactSpace (C.M i) := fun i => X.PObj.paracompactSpace_subtype (C.M i)
  have hcs : ∀ i, (subPolyfold (C.isSubmanifoldOfDim i).1.isSubMPolyfold).HasCornerStructureOfDim n := fun i =>
    (C.isSubmanifoldOfDim i).hasCornerStructureOfDim_of_hasTameInducedStructure (C.hasTameInducedStructure i)
  let κ := fun i => (hcs i).coords ⟨x, C.mem_M i⟩
  have hκ : ∀ i, ⟨x, C.mem_M i⟩ ∈ (κ i).s := fun i => (hcs i).mem_coords _
  choose V hVo hV using fun i => isOpen_induced_iff.1 (κ i).isOpen_s
  have hxV : ∀ i, x ∈ V i := fun i => by
    have := hκ i; rw [← hV i] at this; exact this
  let B : Set Obj := C.U ∩ ⋂ i, V i
  have hB : IsOpen B := C.isOpen_U.inter (isOpen_iInter_of_finite hVo)
  have hisox := hiso x hx hxV₀
  have hZπ : ∀ {y}, X.π y ∈ X.orbitSupp Θ → y ∈ supp Θ := fun {y} hy => by
    rw [← preimage_π_orbitSupp hΘ.isFunctorial]; exact hy
  refine ⟨Subtype.val ⁻¹' (X.π '' B), (proposition_7_1_8 X _ hB).preimage continuous_subtype_val, ⟨x, ⟨C.mem_U, mem_iInter.2 hxV⟩, rfl⟩, x, C, hS, hCT, ?_, ?_⟩
  · rintro _ ⟨s, ⟨y, hy, hys⟩, rfl⟩; exact ⟨y, hy.1, hys⟩
  intro K hK hKO
  have hKW : K ∩ W = K := inter_eq_left.2 fun s hs => by
    obtain ⟨y, hy, hys⟩ := hKO hs
    change g s.1 ∈ V₀
    rw [← hys]; exact (hCW hy.1).2
  have hKm : MeasurableSet (ev '' K) := hKW ▸ hmeas hK
  change _ = massOn b o η (ev '' (K ∩ W))
  rw [hKW]
  have hKe : ev '' K ⊆ e.source := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨y, hy, hys⟩ := hKO hs
    change g s.1 ∈ _
    rw [← hys]; exact (hCW hy.1).1
  have key : ∀ i, 𝓕.integ w (C.M i) (C.orient i).tangent (X.π ⁻¹' (Subtype.val '' K) ∩ C.M i) = massOn b o η (ev '' K) := by
    intro i
    have := hpara i
    set A : Set (C.M i) := {y | X.π y.1 ∈ Subtype.val '' K}
    have hA0 : X.π ⁻¹' (Subtype.val '' K) ∩ C.M i = Subtype.val '' A := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨y, h2⟩, h1, rfl⟩
      · rintro ⟨y', h1, rfl⟩; exact ⟨h1, y'.2⟩
    have hMZ : C.M i ⊆ supp Θ := by rw [hM i]; exact inter_subset_left
    have hπ : ∀ y : C.M i, X.π y.1 ∈ X.orbitSupp Θ := fun y => ⟨y.1, hMZ y.2, rfl⟩
    have hAκ : A ⊆ (κ i).s := by
      rintro y ⟨s, hs, hsy⟩
      obtain ⟨z, hz, hzs⟩ := hKO hs
      have h1 : z = y.1 := eq_of_π_eq C.toTameBranchingStructure hisox hz.1 (C.subset_U i y.2) (hzs.trans hsy)
      rw [← hV i]
      change y.1 ∈ V i
      rw [← h1]; exact mem_iInter.1 hz.2 i
    have hAm : MeasurableSet[borel (C.M i)] A := by
      let _ := borel (C.M i)
      have : BorelSpace (C.M i) := ⟨rfl⟩
      have h1 : Continuous fun y : C.M i => (⟨X.π y.1, hπ y⟩ : X.orbitSupp Θ) := (X.continuous_π.comp continuous_subtype_val).subtype_mk _
      have h2 := h1.measurable hK
      convert h2 using 1
      ext y
      constructor
      · rintro ⟨s, hs, hsy⟩
        have : s = ⟨X.π y.1, hπ y⟩ := Subtype.ext hsy
        rw [mem_preimage, ← this]; exact hs
      · intro hy; exact ⟨_, hy, rfl⟩
    have himg : (fun y => h (f y)) '' (Subtype.val '' A) = ev '' K := by
      ext q; constructor
      · rintro ⟨_, ⟨y, ⟨s, hs, hsy⟩, rfl⟩, rfl⟩
        refine ⟨s, hs, ?_⟩
        change g s.1 = _
        rw [hsy]; rfl
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨z, hz, hzs⟩ := hKO hs
        have hzM : z ∈ C.M i := by
          rw [hM i]; exact ⟨hZπ (by rw [hzs]; exact s.2), hz.1⟩
        refine ⟨z, ⟨⟨z, hzM⟩, ⟨s, hs, hzs.symm⟩, rfl⟩, ?_⟩
        change g (X.π z) = g s.1
        rw [hzs]
    rw [FormEval.integ_eq (hS i) (C.orient i), hA0,
      chartInteg_eq_chartMass h 𝓕 hf hn (C.isSubmanifoldOfDim i) (hcs i) (FormEval.chart (hS i)) (C.orient i) w b o η (κ i) hAκ hAm
        (IsManifold.chart_mem_maximalAtlas (h (f x))) (fun y _ => (hCW (C.subset_U i y.2)).1) ?_ ?_ ?_, himg,
      massOn_eq_chartMass b hτ hn hη b (IsManifold.chart_mem_maximalAtlas (h (f x))) hKm hKe]
    · intro y _ y' _ hyy
      exact Subtype.ext (eq_of_π_eq C.toTameBranchingStructure hisox (C.subset_U i y.2) (C.subset_U i y'.2) (hinj _ (hMZ y.2) _ (hMZ y'.2) (hCW (C.subset_U i y.2)).2 hyy))
    · intro y _ v hv
      exact hev (C.M i) (C.isSubmanifoldOfDim i).1 hMZ y.1 y.2 (hCW (C.subset_U i y.2)).2 v hv
    · intro y _ v hv
      rw [← hor y.1 (hMZ y.2) (hCW (C.subset_U i y.2)).2 _ (tangent_mem_support C hCT (hΘ.support_subset (hMZ y.2)) y.2) v hv]
      exact ((C.orient i).isPos_tangent y.1 v).symm
  have hcard : (Nat.card (X.Isotropy x) : ℝ) = 1 := by
    have : Nat.card (X.Isotropy x) = 1 := Nat.card_eq_one_iff_unique.2 ⟨hisox, ⟨1⟩⟩
    rw [this, Nat.cast_one]
  unfold OrientedTameStructure.localMeasure OrientedTameStructure.sheetSum
  rw [hcard, inv_one, one_mul]
  calc _ = ∑ i, (C.σ i : ℝ) * massOn b o η (ev '' K) := Finset.sum_congr rfl fun i _ => by rw [← key i]; rfl
    _ = _ := by
      rw [← Finset.sum_mul]
      have : (∑ i, (C.σ i : ℝ)) = 1 := by exact_mod_cast hσ
      rw [this, one_mul]

end Suborbifold

section Solutions

open Polyfold.SBLocalization Polyfold.PolyfoldClass Polyfold.StrongPolyfoldBundle

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p} {s : FredholmSection c}
  (o : OrientationRep s) {k : ℕ} (M : ModelSolutionSet o.a k) (hΛ : M.Λ = zeroMultisection o.a.S.A)


variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace N] [T2Space N]
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ N)

include hΛ in
/-- **`∫_{S(f)} θ = ∫_N η`, for a form `η` supported in an open set `V`**: `η` vanishes outside a closed set `K₀ ⊆ V`; at the solutions `y` with
`ev(y) ∈ V` the isotropy groups are trivial, `ev` is injective on their orbits, onto `V` and preserves the orientation, and `θ = ev^*η` on the tangent
spaces of `S(f)`; at the other solutions `θ` vanishes on the tangent spaces of `S(f)`. -/
theorem integral_eq_orientedIntegral_of_isOpen (ha : ⟦o.a⟧ = s.1) (hc : IsCanonicalFor M.Λ o.hF.2 o.hsec o.o (k + 1) M.T)
    {ev : o.a.S.A.Obj → X} (hev : o.a.S.A.X.PObj.IsScSmoothMap (manifoldMPolyfold I N h) ev)
    (hinv : ∀ φ : o.a.S.A.Mor, ev (o.a.S.A.X.src φ) = ev (o.a.S.A.X.tgt φ))
    {V₀ K₀ : Set N} (hV₀ : IsOpen V₀) (hK₀ : IsClosed K₀) (hKV : K₀ ⊆ V₀)
    (hiso : ∀ y, o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet → h (ev y) ∈ V₀ → Subsingleton (o.a.S.A.X.Isotropy y))
    (hinj : ∀ y y', o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet → o.a.S.γ (o.a.S.A.X.π y') ∈ s.1.solutionSet → h (ev y) ∈ V₀ → ev y = ev y' →
      o.a.S.γ (o.a.S.A.X.π y) = o.a.S.γ (o.a.S.A.X.π y'))
    (hsurj : ∀ q, h q ∈ V₀ → ∃ y, o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet ∧ ev y = q)
    (b : Basis (Fin (k + 1)) ℝ F) {ω₀ : TangentOrientation I N (k + 1)} {τ : ManifoldForm I N (k + 1)} (hτ : OrientedByForm ω₀ τ)
    {η : ManifoldForm I N (k + 1)} (hη : ManifoldForm.ContMDiffForm I ∞ η) (hη0 : ∀ x ∉ K₀, valueAt η x = 0) (θ : ScForm c.polyfold (k + 1))
    (hθ : ∀ S : Set o.a.S.A.Obj, o.a.S.A.X.PObj.IsSmoothSubmanifold S → (∀ y ∈ S, o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet) → ∀ y ∈ S,
      h (ev y) ∈ V₀ → ∀ v : Fin (k + 1) → o.a.S.A.X.PObj.TangentSpace, (∀ i, v i ∈ o.a.S.A.X.PObj.submanifoldTangent S y) →
        modelFormValue o.a.S.toPolyfoldStructure (toPolyfoldStructure_mem o.a.hS) θ v =
          valueAt η (h (ev y)) fun i => imageVec h hev (v i))
    (hθ0 : ∀ S : Set o.a.S.A.Obj, o.a.S.A.X.PObj.IsSmoothSubmanifold S → (∀ y ∈ S, o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet) → ∀ y ∈ S,
      h (ev y) ∉ V₀ → ∀ v : Fin (k + 1) → o.a.S.A.X.PObj.TangentSpace, (∀ i, v i ∈ o.a.S.A.X.PObj.submanifoldTangent S y) →
        modelFormValue o.a.S.toPolyfoldStructure (toPolyfoldStructure_mem o.a.hS) θ v = 0)
    (hor : ∀ (x : o.a.S.A.Obj) (K : KernelBranching o.a.S.A o.a.F (zeroMultisection o.a.S.A) x) (i : K.ι) (y : o.a.S.A.Obj), y ∈ K.M i →
      o.a.S.γ (o.a.S.A.X.π y) ∈ s.1.solutionSet → h (ev y) ∈ V₀ →
      ∀ v : Fin (k + 1) → o.a.S.A.X.PObj.TangentSpace, (∀ j, v j ∈ o.a.S.A.X.PObj.submanifoldTangent (K.M i) y) →
        ((K.orTangent o.hF.2 o.hsec o.o i y).IsPos v ↔ IsPositiveBasis (tangentOrToModel (ω₀ (h (ev y)))) fun j => imageVec h hev (v j))) :
    (M.toOrientedPerturbation ha).integral θ = orientedIntegral b ω₀ η := by
  classical
  have hsupp := fun {y} => γ_mem_solutionSet o M hΛ (y := y)
  rw [← ScForm.mk_toStructure o.a.S.toPolyfoldStructure (toPolyfoldStructure_mem o.a.hS) θ]
  refine (M.toCompact.integral_mk_rep M.orientedRep rfl _).trans ?_
  refine tameBranchedIntegral_eq_orientedIntegral_of_isOpen h (o.a.S.toPolyfoldStructure.X.epFormsInftyEval (k + 1)) (Nat.succ_pos k) _ _ _ _ _ hev hinv hV₀ hK₀ hKV ?_ ?_ ?_ ?_ b hτ hη
    hη0 ?_ ?_ ?_
  · intro y hy
    exact (weight_zeroMultisection o M hΛ y).trans (if_pos ((mem_supp_zeroMultisection o M hΛ).1 hy))
  · exact fun y hy hyV => hiso y (hsupp hy) hyV
  · exact fun y hy y' hy' hyV e => o.a.S.γ.injective (hinj y y' (hsupp hy) (hsupp hy') hyV e)
  · intro q hq
    obtain ⟨y, hy, e⟩ := hsurj q hq
    obtain ⟨y', hy', e'⟩ := exists_γ_eq o M hΛ hy
    have hπ : o.a.S.A.X.π y' = o.a.S.A.X.π y := o.a.S.γ.injective e'
    obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 hπ
    have h1 : ev y' = ev y := by rw [← hs, ← ht]; exact hinv φ
    exact ⟨y', hy', h1.trans e⟩
  · exact fun S hS hSs y hy hyV v hv => hθ S hS (fun z hz => hsupp (hSs hz)) y hy hyV v hv
  · exact fun S hS hSs y hy hyV v hv => hθ0 S hS (fun z hz => hsupp (hSs hz)) y hy hyV v hv
  · intro y hy hyV g hg v hv
    obtain ⟨K, i, hyi, rfl⟩ := exists_orTangent_of_mem_support o M hc hy hg
    have key : ∀ (Λ : o.a.S.A.W → ℚ≥0) (_ : Λ = zeroMultisection o.a.S.A) (K : KernelBranching o.a.S.A o.a.F Λ y) (i : K.ι), y ∈ K.M i →
        (∀ j, v j ∈ o.a.S.A.X.PObj.submanifoldTangent (K.M i) y) →
        ((K.orTangent o.hF.2 o.hsec o.o i y).IsPos v ↔ IsPositiveBasis (tangentOrToModel (ω₀ (h (ev y)))) fun j => imageVec h hev (v j)) := by
      rintro _ rfl K i hyi hv
      exact hor y K i y hyi (hsupp hy) hyV v hv
    exact key _ hΛ K i hyi hv

end Solutions

end GWMemoir.General

import GWMemoir.General.ConstantIntegralSheet
import GWMemoir.TorusIntegralGlue
import GWMemoir.TorusIntegralSheet
import GWMemoir.TorusIntegralSheets

/-!
# The integral over a compact oriented suborbifold which is mapped bijectively onto a closed manifold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the book *Polyfold and Fredholm Theory*, Theorem 9.5.4
and Definition 9.5.6 (the integral over a compact oriented branched suborbifold).

Let `Θ` be a compact oriented branched ep⁺-subgroupoid of dimension `n ≥ 1` with values in `{0, 1}`, with support `S`, and `f` an sc-smooth map,
invariant under the morphisms, into a closed oriented manifold `M` of dimension `n`.  Suppose that the points of `S` have trivial isotropy, that `f`
induces a bijection from the orbit space of `S` onto `M`, and that the tangent map takes exactly the positive frames of `S` to positive bases of `TM`.
If the values of `ω` on the frames of `S` are the values of `η` on their images under `Tf`, then `∫_S ω = ∫_M η`.

* **`tameBranchedIntegral_eq_orientedIntegral`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid

noncomputable section

namespace GWMemoir.General

universe u v

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Z : Type v} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] (h : Z ≃ₜ M)
  {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ}

/-- The oriented tangent space of a sheet of a structure which describes `T` is one of those which occur in `T y`. -/
lemma tangent_mem_support {x : Obj} (C : X.OrientedTameStructure n Θ x) (hC : C.Represents T) {y : Obj} (hy : y ∈ X.PObj.smoothSet) {i : C.ι}
    (hyi : y ∈ C.M i) : (C.orient i).tangent y ∈ (T y).support := by
  classical
  rw [hC y (C.subset_U i hyi) hy, C.orientedSum_eq_sum_ite, Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
  refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩).ne'
  · split_ifs
    · rw [Finsupp.single_apply]; split_ifs; exacts [(C.σ_pos j).le, le_rfl]
    · exact le_rfl
  · rw [if_pos hyi, Finsupp.single_eq_same]; exact C.σ_pos i

/-- For trivial isotropy at `x` equivalent points of `U(x)` are equal. -/
lemma eq_of_π_eq {x : Obj} (C : X.TameBranchingStructure Θ x) (hx : Subsingleton (X.Isotropy x)) {y y' : Obj} (hy : y ∈ C.U) (hy' : y' ∈ C.U)
    (hyy : X.π y = X.π y') : y = y' := by
  rw [C.U_eq] at hy hy'
  obtain ⟨φ, h1, h2⟩ := X.π_eq_π_iff.1 hyy
  obtain ⟨g, hg, -⟩ := C.rep.existsUnique_Γ φ (by rw [h1]; exact hy) (by rw [h2]; exact hy')
  have h3 : g = 1 := Subsingleton.elim _ _
  have h4 := C.rep.tgt_Γ g y hy
  rw [h1] at hg
  rw [hg, h2, h3, C.rep.Φ_one y hy] at h4
  exact h4.symm

variable [CompactSpace M] [T2Space M]

/-- **The integral over a compact oriented suborbifold with trivial isotropy which `f` maps bijectively onto a closed oriented manifold.** -/
theorem tameBranchedIntegral_eq_orientedIntegral (𝓕 : X.FormEval n Ω) (hn : 0 < n) (hΘ : X.IsBranchedEpSubgroupoid Θ) (hcpt : X.IsCompactBranched Θ)
    (hT : X.IsOrientation Θ T) (hloc : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T) (w : Ω)
    {f : Obj → Z} (hf : X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) f) (hinv : ∀ φ : Mor, f (X.src φ) = f (X.tgt φ))
    (h01 : ∀ y ∈ supp Θ, Θ y = 1) (hiso : ∀ y ∈ supp Θ, Subsingleton (X.Isotropy y))
    (hinj : ∀ y ∈ supp Θ, ∀ y' ∈ supp Θ, f y = f y' → X.π y = X.π y') (hsurj : ∀ q, ∃ y ∈ supp Θ, f y = q)
    (b : Basis (Fin n) ℝ F) {o : TangentOrientation I M n} {τ : ManifoldForm I M n} (hτ : OrientedByForm o τ)
    {η : ManifoldForm I M n} (hη : ManifoldForm.ContMDiffForm I ∞ η)
    (hev : ∀ N : Set Obj, X.PObj.IsSmoothSubmanifold N → N ⊆ supp Θ → ∀ y ∈ N, ∀ v : Fin n → X.PObj.TangentSpace,
      (∀ i, v i ∈ X.PObj.submanifoldTangent N y) → 𝓕.ev w v = valueAt η (h (f y)) (fun i => imageVec h hf (v i)))
    (hor : ∀ y ∈ supp Θ, ∀ g ∈ (T y).support, ∀ v : Fin n → X.PObj.TangentSpace, (∀ i, v i ∈ g.carrier) →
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
  have hevi : Injective ev := by
    rintro ⟨_, y, hy, rfl⟩ ⟨_, y', hy', rfl⟩ hyy
    exact Subtype.ext (hinj y hy y' hy' (h.injective hyy))
  have hme : MeasurableEmbedding ev := (hevc.isClosedEmbedding hevi).measurableEmbedding
  have huniv : ev '' univ = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨y, hy, hyq⟩ := hsurj (h.symm q)
    exact ⟨⟨X.π y, y, hy, rfl⟩, mem_univ _, by change h (f y) = q; rw [hyq, h.apply_symm_apply]⟩
  rw [← massOn_univ, ← huniv]
  refine EpLocal.tameBranchedIntegral_eq_of_local 𝓕 hn hΘ hcpt hT hloc w (fun K => massOn b o η (ev '' K)) (by simp [massOn_empty])
    (fun K₁ K₂ h₁ h₂ hd => ?_) ?_
  · rw [image_union]
    exact massOn_union b hτ hn hη (hme.measurableSet_image.2 h₁) (hme.measurableSet_image.2 h₂) ((disjoint_image_iff hevi).2 hd)
  rintro ⟨_, x, hx, rfl⟩
  set e := chartAt H (h (f x))
  have hexo : IsOpen ((fun y => h (f y)) ⁻¹' e.source) := e.open_source.preimage (h.continuous.comp hfc)
  obtain ⟨C₀, hC₀⟩ := hloc x hx
  obtain ⟨C, hS, hCT, hCW, -⟩ := EpLocal.exists_restrict_mem_sheets_subset 𝓕 (FormEval.tameOpen _) C₀ hC₀ hexo (mem_chart_source H (h (f x)))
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
  have hisox := hiso x hx
  have hZπ : ∀ {y}, X.π y ∈ X.orbitSupp Θ → y ∈ supp Θ := fun {y} hy => by
    rw [← preimage_π_orbitSupp hΘ.isFunctorial]; exact hy
  refine ⟨Subtype.val ⁻¹' (X.π '' B), (proposition_7_1_8 X _ hB).preimage continuous_subtype_val, ⟨x, ⟨C.mem_U, mem_iInter.2 hxV⟩, rfl⟩, x, C, hS, hCT, ?_, ?_⟩
  · rintro _ ⟨s, ⟨y, hy, hys⟩, rfl⟩; exact ⟨y, hy.1, hys⟩
  intro K hK hKO
  have hKe : ev '' K ⊆ e.source := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨y, hy, hys⟩ := hKO hs
    change g s.1 ∈ _
    rw [← hys]; exact hCW hy.1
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
        (IsManifold.chart_mem_maximalAtlas (h (f x))) (fun y _ => hCW (C.subset_U i y.2)) ?_ ?_ ?_, himg,
      massOn_eq_chartMass b hτ hn hη b (IsManifold.chart_mem_maximalAtlas (h (f x))) (hme.measurableSet_image.2 hK) hKe]
    · intro y _ y' _ hyy
      exact Subtype.ext (eq_of_π_eq C.toTameBranchingStructure hisox (C.subset_U i y.2) (C.subset_U i y'.2) (hinj _ (hMZ y.2) _ (hMZ y'.2) hyy))
    · intro y _ v hv
      exact hev (C.M i) (C.isSubmanifoldOfDim i).1 hMZ y.1 y.2 v hv
    · intro y _ v hv
      rw [← hor y.1 (hMZ y.2) _ (tangent_mem_support C hCT (hΘ.support_subset (hMZ y.2)) y.2) v hv]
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

end GWMemoir.General

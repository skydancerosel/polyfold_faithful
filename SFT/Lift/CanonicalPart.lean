import SFT.Lift.OpenSupport
import Polyfold.Chapter13.StructuredExtensionData
import Polyfold.Chapter15.CanonicalLiftContinuityLocal
import Polyfold.Chapter15.CanonicalLiftNaturality
import Polyfold.Chapter15.CanonicalOrientationStokes
import Polyfold.Chapter15.CylinderEndBranching
import Polyfold.Chapter15.GeneralPositionLocal
import Polyfold.Chapter15.RestrictedClassGerm

/-!
# The canonical orientation over an open saturated part

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.6.16, 9.3.2, 9.3.6, 12.5.4, 15.2.4, 15.3.5, Theorems 15.2.5, 15.4.1, Definition 15.4.2.

`f` is an sc-Fredholm section functor over `X`, `V` an open saturated set of objects and `Λ` a functor on `W` which has local sc⁺-section structures at the points of `V`. Put `Θ = Λ ∘ f`. The statements of Theorems 15.2.5 and 15.4.1 are local on the
objects, and here they are read over `V`, without conditions at the other points.

*Without orientations.*
* `isGoodPositionAt_of_hasRepNear`: general position at a point of the support gives good position there;
* **`exists_kernelBranching_over`**: at the points of `V ∩ supp Θ` in general position where `f` has the index `n`, there is a tame branching structure of `Θ` with domain in `V`, whose sheets `{f = sᵢ}` have the dimension `n`;
* **`isTameBranched_indicator`**: `1_V Θ` is a tame branched ep⁺-subgroupoid of `X` if `|V ∩ supp Θ|` is compact, and the sheets have the dimension `n`.

*With an orientation over `V`.*
* **`IsOrientationOver hX hF hft hsec V o`**: a family `o_y` of orientations of `f` which over `V` is carried along by the transport along the sc-smooth paths in `V` and by the morphisms between points of `V`. The values at the points outside `V` do not matter
  (`IsOrientationOver.congr`), and a family given on `V` only has an extension (`exists_extension`). For `V = X` this is an orientation in the sense of Definition 12.5.4 (`isOrientationOver_univ_iff`).
* `canonSum_mor_at`: the formula of Theorem 15.4.1 is carried by a morphism which carries `o`; `framesContinuous_of_isContOn`: it is continuous along the sheets in `V`.
* **`theorem_15_4_1_over`**: Theorem 15.4.1 over `V`: the canonical lift `T̂((f, o), Λ)` satisfies the conditions of `TameOrientedOver` over `V`. These are the conditions of Stokes' theorem over `V`.

The proofs of the naturality and of the continuity are those of Chapter 15, where the conditions on `o` are used at one morphism and in one domain only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Manifold

noncomputable section

namespace Polyfold

universe u

/-! ## 1. An orientation over an open set, read in a domain -/

section Dom

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- A family of orientations which is carried along by the paths in a domain `W` is, read in `W`, an orientation of `f|W` in the sense of Definition 6.6.16. -/
theorem StrongBundle.Dom.isSectionOrientation_pushGlobal_of_isContOn (D : B.Dom) (hX : PX.IsTame)
    (hf : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy)
    (hcont : (orLocalTransportLoc hX hf).IsContOn D.carrier fun y hy => orxLocEquiv hf hsec y hy (o y hy)) :
    IsSectionOrientation (D.sec f hf.isScSmooth.1) (D.isFredholm hf).toIsScFredholmSection
      (D.pushGlobal hf hsec o) := by
  rw [← D.pushLoc_orxLocEquiv hf hsec o]
  exact (isSectionOrientation_iff_of_chart (D.isTame hX) D.exists_chart_univ (D.isFredholm hf) D.hasSections _).2
    ((LocalTransport.isOrientation_iff_isContOn_univ (L := D.transport hX hf) _).2 ((D.isContOn_carrier_iff hX hf _).1 hcont))

end Dom

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-! ## 2. The formula at the two ends of a morphism -/

section Mor

variable {φ : A.Mor}

/-- `o_{t(φ)}` read in the carried chart point is the orientation carried from `o_{s(φ)}`, if `φ` carries `o`. -/
theorem orTransfer_carriedPt_at (hF : A.E.IsScFredholmSectionFunctor f)
    (hsec : A.B.HasScPlusSectionsThrough)
    {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy} (hinv : ∀ (hs : A.X.src φ ∈ A.X.PObj.smoothSet) (hs' : A.X.tgt φ ∈ A.X.PObj.smoothSet), A.E.orMor hF hsec φ rfl rfl hs hs' (o _ hs) = o _ hs')
    (a : ChartPoint A.B (A.X.src φ)) (ha : a.c.φ.source ⊆ (A.X.sheetAt φ).srcSet)
    (hys : A.X.src φ ∈ A.X.PObj.smoothSet) (hys' : A.X.tgt φ ∈ A.X.PObj.smoothSet)
    (hlin : (carriedPt a ha).linSet f = a.linSet f) :
    (orPt A.B (A.X.tgt φ) hys').orTransfer (carriedPt a ha) hF.2 hys' (o _ hys') =
      (A.E.morIso φ).orPull hF.2 a ha (EpStrongBundle.mem_tgtSet rfl) (A.E.morIso_ϕ_eq rfl rfl)
        hlin ((orPt A.B (A.X.src φ) hys).orTransfer a hF.2 hys (o _ hys)) := by
  rw [← hinv hys hys']
  have h2 : A.E.orMor hF hsec φ rfl rfl hys hys' =
      (A.E.morIso φ).orVia hF.2 (orPt A.B _ hys) (orPt A.B _ hys') a ha
        (EpStrongBundle.mem_tgtSet rfl) (A.E.morIso_ϕ_eq rfl rfl) hlin hys hys' :=
    (A.E.morIso φ).orVia_eq hF.2 _ _ _ ha _ _ _ hlin hys hys'
  rw [h2]
  exact DFunLike.congr_fun ((ChartPoint.orTransfer_trans (carriedPt a ha)
    (orPt A.B _ hys') (carriedPt a ha) hF.2 hys').trans
      (ChartPoint.orTransfer_self _ hF.2 hys')) _

open Classical in
/-- The formal sum of oriented kernels at `t(φ)` is the image under `Tφ` of the sum at `s(φ)`, if `φ` carries `o`. -/
theorem mapDomain_linW_of_eq_carriedPt_at (hF : A.E.IsScFredholmSectionFunctor f)
    (hsec : A.B.HasScPlusSectionsThrough)
    {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy} (hinv : ∀ (hs : A.X.src φ ∈ A.X.PObj.smoothSet) (hs' : A.X.tgt φ ∈ A.X.PObj.smoothSet), A.E.orMor hF hsec φ rfl rfl hs hs' (o _ hs) = o _ hs')
    {Λ : A.W → ℚ≥0} {O : Set A.Obj} (hO : IsOpen O) {k : ℕ} {sb : Fin k → A.Obj → A.W}
    {σ : Fin k → ℚ≥0} (hrep : IsLocalRepOn A Λ O sb σ)
    (hrep' : IsLocalRepOn A Λ (transSet φ O) (fun i => transSec φ (sb i)) σ)
    (a : ChartPoint A.B (A.X.src φ)) (ha : a.c.φ.source ⊆ (A.X.sheetAt φ).srcSet)
    (hsub : a.c.φ.source ⊆ O) (hys : A.X.src φ ∈ A.X.PObj.smoothSet)
    (hys' : A.X.tgt φ ∈ A.X.PObj.smoothSet) (q : ChartPoint A.B (A.X.tgt φ))
    (hq : q = carriedPt a ha) (hsubq : q.c.φ.source ⊆ transSet φ O) :
    (linW hF.2 (isOpen_transSet φ hO) hrep' q hsubq hys' hsec).mapDomain
        (linOrTangent hF.2 q ((orPt A.B _ hys').orTransfer q hF.2 hys' (o _ hys'))) =
      (linW hF.2 hO hrep a hsub hys hsec).mapDomain
        (fun L => (linOrTangent hF.2 a ((orPt A.B _ hys).orTransfer a hF.2 hys (o _ hys))
          L).push (A.X.tangentMor φ)) := by
  subst hq
  have hlin : (carriedPt a ha).linSet f = a.linSet f :=
    A.E.linSet_pullPt_mor hF hsec φ rfl rfl a ha hys hys'
  rw [orTransfer_carriedPt_at hF hsec hinv a ha hys hys' hlin]
  exact mapDomain_linW_carriedPt hF hsec hO hrep hrep' a ha hsub hsubq hys hys' hlin _

/-- **The formula of Theorem 15.4.1 is carried by a morphism `φ` which carries the orientation**: `Tφ` maps the sum at `s(φ)` to the sum at `t(φ)`. -/
theorem canonSum_mor_at (Λ : A.W → ℚ≥0) (hF : A.E.IsScFredholmSectionFunctor f)
    (hΛ : IsWFunctor A Λ) (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy)
    (hinv : ∀ (hs : A.X.src φ ∈ A.X.PObj.smoothSet) (hs' : A.X.tgt φ ∈ A.X.PObj.smoothSet), A.E.orMor hF hsec φ rfl rfl hs hs' (o _ hs) = o _ hs')
    (hys : A.X.src φ ∈ A.X.PObj.smoothSet) {x x' : A.Obj} (K : KernelBranching A f Λ x) (K' : KernelBranching A f Λ x')
    (hyU : A.X.src φ ∈ K.U) (hyU' : A.X.tgt φ ∈ K'.U) :
    A.X.grHatPush φ (K.canonSum hF.2 hsec o (A.X.src φ)) = K'.canonSum hF.2 hsec o (A.X.tgt φ) := by
  classical
  have hys' : A.X.tgt φ ∈ A.X.PObj.smoothSet :=
    (A.X.mem_smoothSet_tgt_iff φ).2 ((A.X.mem_smoothSet_src_iff φ).1 hys)
  set L := A.E.morIso φ with hLdef
  have hG : IsOpen ((A.X.sheetAt φ).srcSet ∩ L.g ⁻¹' K'.O) :=
    L.base.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage L.isOpen_U' K'.isOpen_O
  have hV : IsOpen (K.O ∩ ((A.X.sheetAt φ).srcSet ∩ L.g ⁻¹' K'.O)) := K.isOpen_O.inter hG
  have hgy : L.g (A.X.src φ) = A.X.tgt φ := by
    rw [← A.E.morIso_ϕ_tgt φ]; exact L.base.left_inv _ (A.X.tgt_mem_sheetAt φ)
  have hyV : A.X.src φ ∈ K.O ∩ ((A.X.sheetAt φ).srcSet ∩ L.g ⁻¹' K'.O) :=
    ⟨K.U_subset hyU, A.X.src_mem_sheetAt φ, by rw [mem_preimage, hgy]; exact K'.U_subset hyU'⟩
  set c := (orChart A.B (A.X.src φ)).restrictInter hV with hcdef
  have hc : A.B.IsChart c := StrongBundle.IsChart.restrictInter hV (isChart_orChart (B := A.B) _)
  have hyc : A.X.src φ ∈ c.φ.source :=
    StrongBundleChart.mem_restrictInter_source _ hV (mem_orChart _) hyV
  have hcV : c.φ.source ⊆ K.O ∩ ((A.X.sheetAt φ).srcSet ∩ L.g ⁻¹' K'.O) :=
    StrongBundleChart.restrictInter_source_subset (orChart A.B (A.X.src φ)) hV
  have hsubK : c.φ.source ⊆ K.O := fun z hz => (hcV hz).1
  have hsubS : c.φ.source ⊆ (A.X.sheetAt φ).srcSet := fun z hz => (hcV hz).2.1
  have hO₁ : IsOpen (K.O ∩ (A.X.sheetAt φ).srcSet) := K.isOpen_O.inter L.isOpen_U'
  have hrep₁ : IsLocalRepOn A Λ (K.O ∩ (A.X.sheetAt φ).srcSet) K.sAll K.σAll :=
    K.isLocalRep.mono hO₁ inter_subset_left
  have hrep' := isLocalRepOn_transSec hΛ hO₁ inter_subset_right hrep₁
  have hsub₁ : c.φ.source ⊆ K.O ∩ (A.X.sheetAt φ).srcSet := fun z hz => ⟨hsubK hz, hsubS hz⟩
  have hc' : A.B.IsChart (L.transportChart c hsubS) := L.isChart_transportChart c hsubS hc
  have hyc' : A.X.tgt φ ∈ (L.transportChart c hsubS).φ.source := by
    refine ⟨A.X.tgt_mem_sheetAt φ, ?_⟩
    change L.ϕ (A.X.tgt φ) ∈ c.φ.source
    rw [EpStrongBundle.morIso_ϕ_tgt]; exact hyc
  have hsub' : (L.transportChart c hsubS).φ.source ⊆
      transSet φ (K.O ∩ (A.X.sheetAt φ).srcSet) := fun z hz => ⟨hz.1, hsub₁ hz.2⟩
  have hsubK' : (L.transportChart c hsubS).φ.source ⊆ K'.O := fun z hz => by
    have h1 : L.g (L.ϕ z) ∈ K'.O := (hcV hz.2).2.2
    rwa [L.base.left_inv z hz.1] at h1
  have e1 : K.canonSum hF.2 hsec o (A.X.src φ) =
      Finsupp.mapRange ((↑) : ℚ≥0 → ℚ) NNRat.cast_zero
        ((linW hF.2 hO₁ hrep₁ (chartPtOf c hc hyc hys) hsub₁ hys hsec).mapDomain
          (linOrTangent hF.2 (chartPtOf c hc hyc hys)
            (toChartOr hF.2 hys c hc hyc (o _ hys)))) := Finsupp.ext fun g => by
    rw [Finsupp.mapRange_apply, K.canonSum_apply_eq hF.2 hsec o hyU hys hc hyc hsubK g,
      linW_chartPtOf_eq hF.2 K.isOpen_O hO₁ K.isLocalRep hrep₁ hys hsec hc hyc hsubK hsub₁]
  have e2 : K'.canonSum hF.2 hsec o (A.X.tgt φ) =
      Finsupp.mapRange ((↑) : ℚ≥0 → ℚ) NNRat.cast_zero
        ((linW hF.2 (isOpen_transSet φ hO₁) hrep'
            (chartPtOf (L.transportChart c hsubS) hc' hyc' hys') hsub' hys' hsec).mapDomain
          (linOrTangent hF.2 (chartPtOf (L.transportChart c hsubS) hc' hyc' hys')
            (toChartOr hF.2 hys' (L.transportChart c hsubS) hc' hyc' (o _ hys')))) :=
    Finsupp.ext fun g => by
      rw [Finsupp.mapRange_apply, K'.canonSum_apply_eq hF.2 hsec o hyU' hys' hc' hyc' hsubK' g,
        linW_chartPtOf_eq hF.2 K'.isOpen_O (isOpen_transSet φ hO₁) K'.isLocalRep hrep' hys' hsec
          hc' hyc' hsubK' hsub']
  rw [e1, e2, grHatPush, Finsupp.mapDomain_mapRange _ _ _ _ (fun x y => NNRat.cast_add x y),
    ← Finsupp.mapDomain_comp]
  congr 1
  exact (mapDomain_linW_of_eq_carriedPt_at hF hsec hinv hO₁ hrep₁ hrep' (chartPtOf c hc hyc hys)
    hsubS hsub₁ hys hys' _ (chartPtOf_transportChart_eq hc hsubS hyc hys hys' hc' hyc')
    hsub').symm

end Mor

/-! ## 3. The continuity along the sheets -/

section Cont

variable {Λ : A.W → ℚ≥0} {x : A.Obj}

/-- **The sign of a frame field in corner coordinates is locally constant along a sheet** near a point of the open set `G₀` over which `o` is an orientation. -/
theorem KernelBranching.eventually_incFrame_mem_frames_of_isContOn (hX : A.X.PObj.IsTame)
    (hft : A.B.IsScFredholmSectionTame f) (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hft.toIsScFredholmSection y hy) {G₀ : Set A.Obj}
    (hcont : (orLocalTransportLoc hX hft).IsContOn G₀ fun y hy => orxLocEquiv hft hsec y hy (o y hy))
    (K : KernelBranching A f Λ x) (i : K.ι) (hn : 0 < K.dim i) [ParacompactSpace (K.M i)]
    {hY : A.X.PObj.IsSubMPolyfold (K.M i)}
    {hcs : (subPolyfold hY).HasCornerStructureOfDim (K.dim i)}
    (κ : CornerCoords (subPolyfold hY) (K.dim i)) {x₀ : K.M i} (hx₀ : x₀ ∈ κ.s) (hx₀V : x₀.1 ∈ G₀)
    (b : Basis (Fin (K.dim i)) ℝ (EuclideanSpace ℝ (Fin (K.dim i))))
    (hb : (fun j => incFrame hcs κ hx₀ (b j)) ∈
      K.frames hft.toIsScFredholmSection hsec o i x₀.1) :
    ∀ᶠ y in 𝓝 x₀, ∃ hy : y ∈ κ.s,
      (fun j => incFrame hcs κ hy (b j)) ∈ K.frames hft.toIsScFredholmSection hsec o i y.1 := by
  have hf : A.B.IsScFredholmSection f := hft.toIsScFredholmSection
  have hfsec : IsSection A.P f := hft.isScSmooth.1
  have hs₀ := K.smooth i x₀.1 x₀.2
  have hNd := K.isSubmanifoldOfDim i
  -- a domain at `x₀` inside the domain of the local sections
  obtain ⟨D, hDO, hDV, hx₀D⟩ : ∃ D : A.B.Dom, D.carrier ⊆ K.O ∧ D.carrier ⊆ G₀ ∧ x₀.1 ∈ D.carrier :=
    ⟨(A.B.domAt x₀.1).restrict (K.isOpen_O.inter hcont.1) ⟨x₀.1, A.B.mem_domAt x₀.1, K.mem_O x₀.2, hx₀V⟩,
      fun _ hy => hy.2.1, fun _ hy => hy.2.2, A.B.mem_domAt x₀.1, K.mem_O x₀.2, hx₀V⟩
  have hfD := D.isFredholm hft
  have htD := K.isScPlusSection_negSecD i hDO
  have hgt := theorem_3_1_18_tame hfD htD
  have hg := theorem_3_1_18_preprint hfD.toIsScFredholmSection htD
  -- the orientation read in the domain
  have hoD := D.isSectionOrientation_pushGlobal_of_isContOn hX hft hsec o (hcont.mono D.isOpen hDV)
  have ho' := isSectionOrientation_sectionAdd hfD.toIsScFredholmSection htD hoD
  have hs₀D : (⟨x₀.1, hx₀D⟩ : D.carrier) ∈ (A.X.PObj.restrictOpen D.isOpen).smoothSet :=
    StrongBundle.Dom.mem_smoothSet hx₀D hs₀
  obtain ⟨c, hc, U, V, hN⟩ := exists_isOrientableNbhd_of_chart (D.isTame hX) D.exists_chart_univ
    hgt hs₀D
  have hVc : ∀ {w : D.carrier}, w ∈ V → w ∈ c.φ.source := fun hw =>
    hN.hasLocalPropagation.subset (hN.subset hw)
  have hx₀c : x₀.1 ∈ (D.chart c).φ.source := D.mem_chart_source hx₀D (hVc hN.mem)
  set d := hY.data x₀.2 with hd
  have hxσ₀ : x₀ ∈ (subChart d (D.chart c).isChart x₀).source :=
    d.mem_shrink (D.chart c).φ x₀.2 (hY.mem_data_V x₀.2) hx₀c
  have hW : IsOpen (Subtype.val '' V : Set A.Obj) :=
    D.isOpen.isOpenMap_subtype_val V hN.isOpen_V
  have hWD : ∀ {y : A.Obj}, y ∈ (Subtype.val '' V : Set A.Obj) →
      ∃ hy : y ∈ D.carrier, (⟨y, hy⟩ : D.carrier) ∈ V := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  have hG : IsOpen ((subChart d (D.chart c).isChart x₀).source ∩
      Subtype.val ⁻¹' (Subtype.val '' V : Set A.Obj)) :=
    (subChart _ (D.chart c).isChart x₀).isOpen_source.inter (hW.preimage continuous_subtype_val)
  -- the pointwise description of the frames
  have hpt := fun (w : K.M i) (hwD : w.1 ∈ D.carrier) (hwV : (⟨w.1, hwD⟩ : D.carrier) ∈ V) =>
    K.mem_frames_iff_tangentOr_dom D hft hsec o hDO w.2 hwD hc (hVc hwV)
  choose hZ hLs hnk hA hiff using hpt
  filter_upwards [eventually_exists_segPath κ hx₀ hG
    ⟨hxσ₀, ⟨x₀.1, hx₀D⟩, hN.mem, rfl⟩] with y hy
  obtain ⟨hyκ, γ, hγs, hγ0', hγ1', hγG, hγχ⟩ := hy
  refine ⟨hyκ, ?_⟩
  have hγsX : (rnPolyfold 1).IsScSmoothMap A.X.PObj (Subtype.val ∘ γ) :=
    (subPolyfold_inclusion_isScSmooth hY).comp hγs
  have hγD : ∀ q, (Subtype.val ∘ γ) q ∈ D.carrier := fun q => (hWD (hγG q).2.2).1
  have hγDs := D.isScSmoothMap_liftPath hγsX hγD
  have hγV : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, D.liftPath (Subtype.val ∘ γ) hγD q ∈ V := fun q _ =>
    (hWD (hγG q).2.2).2
  have hγZ : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1,
      IsZeroAt (pullbackProj A.P (Subtype.val : D.carrier → A.Obj)) (K.subD D i hfsec)
        (D.liftPath (Subtype.val ∘ γ) hγD q) := fun q hq => hZ (γ q) (hγD q) (hγV q hq)
  have hγL : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, D.bundle.IsLinSurjAt (K.subD D i hfsec)
      (D.liftPath (Subtype.val ∘ γ) hγD q) := fun q hq => hLs (γ q) (hγD q) (hγV q hq)
  -- the frame of the kernels along the path
  let m : K.M i → EuclideanSpace ℝ (Fin (K.dim i)) →L[ℝ] c.φ.model.E 0 := fun w =>
    ((D.model c).symm : (D.chart c).φ.model.E 0 →L[ℝ] c.φ.model.E 0).comp
      (modelDeriv κ (D.chart c).isChart d x₀ (levelLift κ.χ 1 w))
  have hcv : ∀ (w : K.M i) (hw : w ∈ κ.s), w ∈ (subChart d (D.chart c).isChart x₀).source →
      ∀ v, (D.model c).symm (chartVec (D.chart c).isChart (incFrame hcs κ hw v)) = m w v :=
    fun w hw hwσ v => congrArg (D.model c).symm
      (chartVec_incFrame κ hw v (D.chart c).isChart d x₀ hwσ)
  have hmem : ∀ (q : (Fin 1 → ℝ)) (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) v, m (γ q) v ∈ c.linKer
      (K.subD D i hfsec) (chartPtOf c hc (hVc (hγV q hq))
        (hg.mem_smoothSet_of_isZeroAt (hγZ q hq))).z := fun q hq v => by
    rw [← hcv (γ q) (hγG q).1 (hγG q).2.1 v]
    exact hA (γ q) (hγD q) (hγV q hq) _ (incFrame_mem hNd.1 κ (hγG q).1 v)
  have hli : ∀ q : (Fin 1 → ℝ), LinearIndependent ℝ fun j => m (γ q) (b j) := fun q =>
    (b.linearIndependent.map' (modelDeriv κ (D.chart c).isChart d x₀
      (levelLift κ.χ 1 (γ q))).toLinearMap (LinearMap.ker_eq_bot.2
      (modelDeriv_injective κ (D.chart c).isChart d x₀ (hγG q).1 (hγG q).2.1
        ((subPolyfold hY).toBase_levelLift κ.isChart (κ.s_subset (hγG q).1)
          (levelVal_mem (hcs.levelOne (γ q))))))).map'
      ((D.model c).symm : (D.chart c).φ.model.E 0 →L[ℝ] c.φ.model.E 0).toLinearMap
      (LinearMap.ker_eq_bot.2 (D.model c).symm.injective)
  have hγc : Continuous γ := continuousOn_univ.1 hγs.continuousOn
  have hcont : ∀ v, Continuous fun q : Icc (0 : Fin 1 → ℝ) 1 => m (γ q) v := fun v =>
    (D.model c).symm.continuous.comp
      ((continuousOn_modelDeriv_levelLift hcs κ (D.chart c).isChart d x₀ v).comp_continuous
        (hγc.comp continuous_subtype_val) fun q => ⟨(hγG q).1, (hγG q).2.1⟩)
  let Λ₁ : SubspaceFamily (Icc (0 : Fin 1 → ℝ) 1) (c.φ.model.E 0) :=
    { L := fun q => c.linKer (K.subD D i hfsec)
        (chartPtOf c hc (hVc (hγV q q.2)) (hg.mem_smoothSet_of_isZeroAt (hγZ q q.2))).z
      n := K.dim i
      finiteDimensional := fun q => Module.finite_of_finrank_pos
        (lt_of_lt_of_eq hn (hnk (γ q) (hγD q) (hγV q q.2)).symm)
      finrank_eq := fun q => hnk (γ q) (hγD q) (hγV q q.2)
      exists_frame := fun _ => ⟨univ, isOpen_univ, mem_univ _, fun j q => m (γ q) (b j),
        fun j => (hcont (b j)).continuousOn, fun q _ => ⟨fun j => hmem q q.2 (b j), hli q⟩⟩ }
  have hT := isLineOrientation_tangentOr_of_family_of_isSectionOrientation hg ho' hs₀D hN hγDs
    hγV hγZ hγL Λ₁ (fun q => rfl)
  let ε : (Λ₁.congrL _ (fun q => rfl)).Frame :=
    { U := univ
      isOpen := isOpen_univ
      e := fun j q => m (γ q) (b j)
      continuousOn := fun j => (hcont (b j)).continuousOn
      mem := fun q _ j => hmem q q.2 (b j)
      linearIndependent := fun q _ => hli q }
  have hL := ε.isLineOrientation rfl
  have : PreconnectedSpace (Icc (0 : Fin 1 → ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_Icc 0 1).isPreconnected
  have hiff01 := IsLineOrientation.eq_iff_eq hT hL ⟨1, right_mem_Icc.2 fun _ => zero_le_one⟩
    ⟨0, left_mem_Icc.2 fun _ => zero_le_one⟩
  -- the frames of `o_{i,γ(q)}` and the two orientations of the line bundle
  have hkey : ∀ q : Icc (0 : Fin 1 → ℝ) 1,
      (fun j => incFrame hcs κ (hγG q).1 (b j)) ∈ K.frames hf hsec o i (γ q).1 ↔
        tangentOrAt (K.subD D i hfsec) hg c hc
            (hN.hasLocalPropagation.subset (hN.subset (hγV q q.2)))
            (hg.mem_smoothSet_of_isZeroAt (hγZ q q.2)) (hγZ q q.2) (hγL q q.2)
            (restrictOr (fun y hy => (chartPtOf (orChart D.bundle y) (isChart_orChart y)
              (mem_orChart y) hy).orSectionAdd hfD.toIsScFredholmSection htD
                (D.pushGlobal hft hsec o y hy)) hN (D.liftPath (Subtype.val ∘ γ) hγD q)
              (hγV q q.2) (hg.mem_smoothSet_of_isZeroAt (hγZ q q.2))) =
          rayOfNeZero ℝ (ε.wedgeAt q) (ε.wedgeAt_ne_zero (mem_univ q)) := fun q => by
    have hw : (fun j => (D.model c).symm (chartVec (D.chart c).isChart
        (incFrame hcs κ (hγG q).1 (b j)))) = fun j => m (γ q) (b j) :=
      funext fun j => hcv (γ q) (hγG q).1 (hγG q).2.1 (b j)
    have hwe := ε.wedgeAt_of_mem (mem_univ q)
    have hstep := congrArg (tangentOrAt (K.subD D i hfsec) hg c hc
      (hN.hasLocalPropagation.subset (hN.subset (hγV q q.2)))
      (hg.mem_smoothSet_of_isZeroAt (hγZ q q.2)) (hγZ q q.2) (hγL q q.2))
      (toChartOr_orSectionAdd hfD.toIsScFredholmSection htD
        (hg.mem_smoothSet_of_isZeroAt (hγZ q q.2))
        (D.pushGlobal hft hsec o (D.liftPath (Subtype.val ∘ γ) hγD q)
          (hg.mem_smoothSet_of_isZeroAt (hγZ q q.2)))
        c hc (hN.hasLocalPropagation.subset (hN.subset (hγV q q.2))))
    refine (hiff (γ q) (hγD q) (hγV q q.2) _).trans ?_
    refine (and_iff_right fun j => incFrame_mem hNd.1 κ (hγG q).1 (b j)).trans ?_
    refine (exists_ray_wedge_congr _ hw _).trans ?_
    constructor
    · rintro ⟨_, hne, he⟩
      exact hstep.trans (he.trans (rayOfNeZero_congr hwe.symm _ _))
    · intro he
      exact ⟨fun j => hmem q q.2 (b j), hwe ▸ ε.wedgeAt_ne_zero (mem_univ q),
        hstep.symm.trans (he.trans (rayOfNeZero_congr hwe _ _))⟩
  have htr : ∀ (w w' : K.M i) (_ : w = w') (hw : w ∈ κ.s) (hw' : w' ∈ κ.s),
      ((fun j => incFrame hcs κ hw (b j)) ∈ K.frames hf hsec o i w.1 ↔
        (fun j => incFrame hcs κ hw' (b j)) ∈ K.frames hf hsec o i w'.1) := by
    intro w w' h hw hw'
    subst h
    rfl
  exact (htr _ _ hγ1' (hγG 1).1 hyκ).1 ((hkey ⟨1, right_mem_Icc.2 fun _ => zero_le_one⟩).2
    (hiff01.2 ((hkey ⟨0, left_mem_Icc.2 fun _ => zero_le_one⟩).1
      ((htr _ _ hγ0'.symm hx₀ (hγG 0).1).1 hb))))

/-- **The orientations of the sheets are continuous** for a structure with domain in the open set `V` over which `o` is an orientation. -/
theorem KernelBranching.framesContinuous_of_isContOn (hX : A.X.PObj.IsTame) (hft : A.B.IsScFredholmSectionTame f)
    (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hft.toIsScFredholmSection y hy) {V : Set A.Obj}
    (hcont : (orLocalTransportLoc hX hft).IsContOn V fun y hy => orxLocEquiv hft hsec y hy (o y hy))
    (K : KernelBranching A f Λ x) (hKV : K.U ⊆ V) : K.FramesContinuous hft.toIsScFredholmSection hsec o := by
  intro i hn y hy
  let _ := A.X.PObj.paracompactSpace_subtype (K.M i)
  have hNd := K.isSubmanifoldOfDim i
  have hcs := hNd.hasCornerStructureOfDim_of_hasTameInducedStructure (K.hasTameInducedStructure i)
  obtain ⟨κ, hκ⟩ := hcs.exists_cornerCoords ⟨y, hy⟩
  obtain ⟨b, hb⟩ := exists_basis_incFrame_mem_of_isOrientedAt (hcs := hcs) hn hNd (K.isOrientedAt hft.toIsScFredholmSection hsec o hy) κ hκ
  exact exists_continuousOn_frame_of_eventually (hcs := hcs) hNd (K.frames hft.toIsScFredholmSection hsec o i) κ hκ b
    (K.eventually_incFrame_mem_frames_of_isContOn hX hft hsec o hcont i hn κ hκ (hKV (K.subset_U i hy)) b hb)

end Cont

/-! ## 4. Tame branching structures without orientations -/

section Tame

variable {Λ : A.W → ℚ≥0} {x : A.Obj}

/-- **General position gives good position** at a point of the support near which `Λ` has a local sc⁺-section structure (Theorem 15.2.5, for general position). -/
theorem isGoodPositionAt_of_hasRepNear (hF : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    (hrep : HasRepNear Λ x) (hpos : 0 < Λ (f x)) (hgp : IsInGeneralPositionAt f Λ x) : IsGoodPositionAt f Λ x := by
  obtain ⟨hx1, hred⟩ := hgp
  refine ⟨hpos, ⟨hx1, fun L hL w => ?_⟩, ?_⟩
  · obtain ⟨φ, hφ, hxφ, k, V, T, hT⟩ := exists_chart_presentation (A := A) (A.X.PObj.levelMk 1 x hx1)
    obtain ⟨α, hα⟩ := hred L hL φ hφ hxφ k V T hT w
    exact ⟨α, hα⟩
  · obtain ⟨O, k, s, σ, hO, hxO, hrep⟩ := hrep
    refine ⟨O, hO, hxO, k, s, σ, hrep, fun i hi => ?_⟩
    have : Nonempty O := ⟨⟨x, hxO⟩⟩
    have := A.X.PObj.paracompactSpace_subtype O
    have := paracompactSpace_pullbackSpace (f := (Subtype.val : O → A.Obj)) (A.X.PObj.restrictOpen hO) A.B
    have hg := isGeneralPositionGerm_branch_at (x := A.X.PObj.levelMk 1 x hx1) hF hft hred hO hrep hxO hi
    have h0 : IsZeroAt (pullbackProj A.P (Subtype.val : O → A.Obj)) (subRestrict (O := O) f (s i) hft.isScSmooth.1) ⟨x, hxO⟩ := by
      unfold subRestrict
      rw [isZeroAt_restrictSection_iff]
      exact (isZeroAt_subSec_iff hft.isScSmooth.1 (hrep.2.1 i).1 hxO).2 hi.symm
    exact ⟨hft.isScSmooth.1, hg.isGoodPositionGermTame (isScFredholmSectionTame_subRestrict hO hft (hrep.2.1 i)) h0⟩

/-- **The tame branching structure of `Θ = Λ ∘ f` at a point of an open set `V`**, in general position: its domain lies in `V`, its sheets are the solution sets `{f = sᵢ}` with the tangent spaces `ker (f - sᵢ)'`, and their dimension is the index of `f` at the point. -/
theorem exists_kernelBranching_over (hF : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f) (hsec : A.B.HasScPlusSectionsThrough)
    {V : Set A.Obj} (hV : IsOpen V) (hx : x ∈ V) (hrep : HasRepNear Λ x) (hpos : 0 < Λ (f x)) (hgp : IsInGeneralPositionAt f Λ x) {n : ℕ} (hidx : A.B.IsIndexAt f x n) :
    ∃ K : KernelBranching A f Λ x, K.U ⊆ V ∧ ∀ i, K.dim i = n := by
  obtain ⟨K, hK⟩ := exists_kernelBranching_dim hF hft hsec (isGoodPositionAt_of_hasRepNear hF hft hrep hpos hgp) hidx
  obtain ⟨R, hR⟩ := A.X.theorem_7_1_13 x (K.isOpen_U.inter hV) ⟨K.mem_U, hx⟩
  exact ⟨K.restrictRep R fun y hy => (hR hy).1, fun y hy => (hR hy).2, hK⟩

end Tame

end SBLocalization

namespace EpGroupoid

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}

/-- A tame branching structure of `Θ` is one of `Θ'` if `Θ' = Θ` on its domain. -/
def TameBranchingStructure.congrTheta {Θ Θ' : Obj → ℚ} {x : Obj} (C : X.TameBranchingStructure Θ x) (h : ∀ y ∈ C.U, Θ' y = Θ y) : X.TameBranchingStructure Θ' x where
  U := C.U
  isOpen_U := C.isOpen_U
  mem_U := C.mem_U
  ι := C.ι
  M := C.M
  subset_U := C.subset_U
  isSmoothSubmanifold := C.isSmoothSubmanifold
  mem_M := C.mem_M
  isProperMap := C.isProperMap
  σ := C.σ
  σ_pos := C.σ_pos
  eq_sum y hy := (h y hy).trans (C.eq_sum y hy)
  rep := C.rep
  U_eq := C.U_eq
  hasPropernessProperty := C.hasPropernessProperty
  hasTameInducedStructure := C.hasTameInducedStructure

end EpGroupoid

namespace SBLocalization

open EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W} {Λ : A.W → ℚ≥0}

/-- **`1_V Θ` is a tame branched ep⁺-subgroupoid of dimension `n`** (Definitions 9.1.2, 9.3.6), `Θ = Λ ∘ f`: `V` is open and saturated, `Λ` has local sc⁺-section structures at the points of `V`, at the points of `V ∩ supp Θ` the pair `(f, Λ)` is in general position
and `f` has the index `n`, and `|V ∩ supp Θ|` is compact. No orientation is needed. -/
theorem isTameBranched_indicator (hF : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f) (hsec : A.B.HasScPlusSectionsThrough) (hΛ : IsWFunctor A Λ)
    {V : Set A.Obj} (hV : IsOpen V) (hs : A.X.IsSaturated V) (hrep : ∀ x ∈ V, HasRepNear Λ x) (hgp : ∀ x ∈ V, 0 < Λ (f x) → IsInGeneralPositionAt f Λ x)
    {n : ℕ} (hidx : ∀ x ∈ V, 0 < Λ (f x) → A.B.IsIndexAt f x n) (hc : IsCompact (A.X.π '' (V ∩ EpGroupoid.supp fun z => (Λ (f z) : ℚ)))) :
    A.X.IsBranchedEpSubgroupoid (V.indicator fun z => (Λ (f z) : ℚ)) ∧ A.X.IsTameBranched (V.indicator fun z => (Λ (f z) : ℚ)) ∧
      A.X.IsNDimensional (V.indicator fun z => (Λ (f z) : ℚ)) n ∧ A.X.IsCompactBranched (V.indicator fun z => (Λ (f z) : ℚ)) := by
  have hfun : ∀ φ : A.Mor, Λ (f (A.X.src φ)) = Λ (f (A.X.tgt φ)) := fun φ => by
    have h : f (A.X.tgt φ) = A.E.μ _ := hF.1.2 φ
    rw [h, hΛ]
    rfl
  have hloc : ∀ x ∈ EpGroupoid.supp (V.indicator fun z => (Λ (f z) : ℚ)), ∃ B : A.X.TameBranchingStructure (V.indicator fun z => (Λ (f z) : ℚ)) x, B.IsOfDim n ∧ x ∈ A.X.PObj.smoothSet := fun x hx => by
    rw [supp_indicator] at hx
    have hpos : 0 < Λ (f x) := by exact_mod_cast (show (0 : ℚ) < Λ (f x) from hx.2)
    obtain ⟨K, hKV, hK⟩ := exists_kernelBranching_over hF hft hsec hV hx.1 (hrep x hx.1) hpos (hgp x hx.1 hpos) (hidx x hx.1 hpos)
    obtain ⟨i, hi⟩ := (LocalBranchingStructure.mem_supp_iff K.toLocalBranchingStructure K.mem_U).1 hx.2
    exact ⟨K.toTameBranchingStructure.congrTheta fun y hy => indicator_of_mem (hKV hy) _, fun j => hK j ▸ K.isSubmanifoldOfDim j, K.smooth i x hi⟩
  have hcb : A.X.IsCompactBranched (V.indicator fun z => (Λ (f z) : ℚ)) := by
    rw [IsCompactBranched, orbitSupp, supp_indicator]
    exact hc
  have hsm := A.X.isSaturated_iff.1 hs
  refine ⟨⟨fun x => indicator_nonneg (fun _ _ => NNRat.coe_nonneg _) x, fun φ => ?_, fun x hx => (hloc x hx).choose_spec.2, ?_, fun x hx => ⟨(hloc x hx).choose.toLocalBranchingStructure⟩⟩,
    fun x hx => ⟨(hloc x hx).choose⟩, fun x hx => ⟨_, (hloc x hx).choose_spec.1⟩, hcb⟩
  · by_cases h1 : A.X.src φ ∈ V
    · rw [indicator_of_mem h1, indicator_of_mem (hsm φ h1), hfun φ]
    · have h2 : A.X.tgt φ ∉ V := fun h2 => h1 (by
        have h3 := hsm (A.X.inv φ)
        rw [A.X.src_inv, A.X.tgt_inv] at h3
        exact h3 h2)
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  · have : CompactSpace (A.X.orbitSupp (V.indicator fun z => (Λ (f z) : ℚ))) := isCompact_iff_compactSpace.1 hcb
    infer_instance

/-! ## 5. Theorem 15.4.1 over an open saturated part -/

section Oriented

variable (hX : A.X.PObj.IsTame) (hF : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f) (hsec : A.B.HasScPlusSectionsThrough)

/-- **An orientation of `f` over the open saturated set `V`**: a family `o_y ∈ Or_y^f` which is carried along by the transport of the orientations along the sc-smooth paths in `V`, and by the morphisms which start in `V`. It is a condition on the values at the points of `V` only. For `V = X`
it is an orientation in the sense of Definition 12.5.4. -/
structure IsOrientationOver (V : Set A.Obj) (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy) : Prop where
  saturated : A.X.IsSaturated V
  /-- Continuity: `o` is a continuous section over `V` of the orientation bundle. -/
  isContOn : (orLocalTransportLoc hX hft).IsContOn V fun y hy => orxLocEquiv hft hsec y hy (o y hy)
  /-- Invariance: `φ_* o_{s(φ)} = o_{t(φ)}` for the morphisms `φ` in `V`. -/
  invariant : ∀ φ : A.Mor, A.X.src φ ∈ V → ∀ (hs : A.X.src φ ∈ A.X.PObj.smoothSet) (hs' : A.X.tgt φ ∈ A.X.PObj.smoothSet), A.E.orMor hF hsec φ rfl rfl hs hs' (o _ hs) = o _ hs'

variable {hX hF hft hsec} {V : Set A.Obj} {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy}

theorem IsOrientationOver.isOpen (h : IsOrientationOver hX hF hft hsec V o) : IsOpen V := h.isContOn.1

/-- The orientation can be restricted to a smaller open saturated set. -/
theorem IsOrientationOver.mono (h : IsOrientationOver hX hF hft hsec V o) {V' : Set A.Obj} (hV' : IsOpen V') (hs : A.X.IsSaturated V') (hsub : V' ⊆ V) : IsOrientationOver hX hF hft hsec V' o :=
  ⟨hs, h.isContOn.mono hV' hsub, fun φ hφ => h.invariant φ (hsub hφ)⟩

/-- The condition depends only on the values at the points of `V`. -/
theorem IsOrientationOver.congr (h : IsOrientationOver hX hF hft hsec V o) {o' : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy} (he : ∀ y ∈ V, ∀ hy, o' y hy = o y hy) : IsOrientationOver hX hF hft hsec V o' :=
  ⟨h.saturated, h.isContOn.congr fun y hyV hy => by rw [he y hyV hy], fun φ hφ hs hs' => by
    rw [he _ hφ, he _ (A.X.isSaturated_iff.1 h.saturated φ hφ)]
    exact h.invariant φ hφ hs hs'⟩

include hft hsec in
/-- A family of orientations given at the smooth points of `V` is the restriction of a family at all smooth points. -/
theorem exists_extension (oV : ∀ y (hy : y ∈ A.X.PObj.smoothSet), y ∈ V → Orx f hF.2 y hy) : ∃ o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy, ∀ y (hyV : y ∈ V) hy, o y hy = oV y hy hyV := by
  classical
  have h0 : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Nonempty (Orx f hF.2 y hy) := fun y hy => ⟨(orxLocEquiv hft hsec y hy).symm (exists_two_orxLoc hft hy).choose⟩
  exact ⟨fun y hy => if hyV : y ∈ V then oV y hy hyV else (h0 y hy).some, fun y hyV hy => dif_pos hyV⟩

/-- **For `V = X` this is an orientation of `f`** in the sense of Definitions 6.6.16 and 12.5.4. -/
theorem isOrientationOver_univ_iff : IsOrientationOver hX hF hft hsec univ o ↔ IsSectionOrientationLoc hX hft (fun y hy => orxLocEquiv hft hsec y hy (o y hy)) ∧ A.E.IsOrInvariant hF hsec o := by
  rw [isSectionOrientationLoc_iff_isContOn_univ]
  refine ⟨fun h => ⟨h.isContOn, ?_⟩, fun h => ⟨A.X.isSaturated_iff.2 fun _ _ => mem_univ _, h.1, fun φ _ hs hs' => h.2 φ rfl rfl hs hs'⟩⟩
  rintro φ x x' rfl rfl hs hs'
  exact h.invariant φ (mem_univ _) hs hs'

/-- **Theorem 15.4.1 over `V`.** Let `o` be an orientation of `f` over the open saturated set `V`, let `Λ` have local sc⁺-section structures at the points of `V`, and let `(f, Λ)` be in general position and `f` have the index `n` at the points of `V ∩ supp Θ`, `Θ = Λ ∘ f`. Then over `V` the canonical lift
`T̂((f, o), Λ)` is natural, and near each point of `V ∩ supp Θ` it is described by the oriented tame structure whose sheets are the solution sets `{f = sᵢ}` with the orientations of `ker (f - sᵢ)'` given by `o`. -/
theorem theorem_15_4_1_over (ho : IsOrientationOver hX hF hft hsec V o) (hΛ : IsWFunctor A Λ) (hrep : ∀ x ∈ V, HasRepNear Λ x) (hgp : ∀ x ∈ V, 0 < Λ (f x) → IsInGeneralPositionAt f Λ x)
    {n : ℕ} (hidx : ∀ x ∈ V, 0 < Λ (f x) → A.B.IsIndexAt f x n) : A.X.TameOrientedOver n V (fun z => (Λ (f z) : ℚ)) (canonicalOrientation Λ hF.2 hsec o) := by
  have hfun : ∀ φ : A.Mor, Λ (f (A.X.src φ)) = Λ (f (A.X.tgt φ)) := fun φ => by
    have h : f (A.X.tgt φ) = A.E.μ _ := hF.1.2 φ
    rw [h, hΛ]
    rfl
  have hind := canonIndependent Λ hF.2 hsec o
  have hloc : ∀ x ∈ V, 0 < (Λ (f x) : ℚ) → ∃ K : KernelBranching A f Λ x, K.U ⊆ V ∧ ∀ i, K.dim i = n := fun x hx h0 => by
    have hpos : 0 < Λ (f x) := by exact_mod_cast h0
    exact exists_kernelBranching_over hF hft hsec ho.isOpen hx (hrep x hx) hpos (hgp x hx hpos) (hidx x hx hpos)
  have hsm : ∀ x ∈ V, 0 < (Λ (f x) : ℚ) → x ∈ A.X.PObj.smoothSet := fun x hx h0 => by
    obtain ⟨K, -, -⟩ := hloc x hx h0
    obtain ⟨i, hi⟩ := (LocalBranchingStructure.mem_supp_iff K.toLocalBranchingStructure K.mem_U).1 h0
    exact K.smooth i x hi
  refine ⟨ho.isOpen, ho.saturated, fun x _ => NNRat.coe_nonneg _, fun φ _ => by rw [hfun φ], fun φ hφ h0 => ?_, fun x hx h0 => ?_⟩
  · have hφ' := A.X.isSaturated_iff.1 ho.saturated φ hφ
    have h0' : 0 < (Λ (f (A.X.tgt φ)) : ℚ) := by rw [← hfun φ]; exact h0
    obtain ⟨K, -, -⟩ := hloc _ hφ h0
    obtain ⟨K', -, -⟩ := hloc _ hφ' h0'
    rw [canonicalOrientation_eq hind K K.mem_U (hsm _ hφ h0), canonicalOrientation_eq hind K' K'.mem_U (hsm _ hφ' h0')]
    exact canonSum_mor_at Λ hF hΛ hsec o (ho.invariant φ hφ) (hsm _ hφ h0) K K' K.mem_U K'.mem_U
  · obtain ⟨K, hKV, hK⟩ := hloc x hx h0
    exact ⟨K.toOrientedTame (K.framesContinuous_of_isContOn hX hft hsec o ho.isContOn hKV) hK, K.represents_toOrientedTame _ _ fun y hy hys => canonicalOrientation_eq hind K hy hys⟩

end Oriented

end SBLocalization

end Polyfold

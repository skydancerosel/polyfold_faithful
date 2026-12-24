import SFT.Orbit.Submersion

/-!
Fish–Hofer, *Polyfold and SFT Notes I* (arXiv 1806.07025), §3.1 and §3.3–§3.5: Definition 3.1, Theorem 3.2,
Remark 3.3, Proposition 3.4, Theorem 3.12, Corollary 3.13, Theorem 3.18, Exercise 14.

# The imprinting method

## The text, paraphrased

(Definition 3.1) `X` is an M-polyfold, `Y` a set, `⊕ : X → Y` surjective.  `⊕` is an *imprinting* if the
quotient topology on `Y` is metrizable and every `y` has an open neighbourhood `V` with a map `H : V → X` such
that `⊕ ∘ H = Id` and `H ∘ ⊕ : ⊕⁻¹(V) → X` is sc-smooth.  (Theorem 3.2) Then `Y` has a unique M-polyfold
structure for which `⊕` is sc-smooth and has local sc-smooth sections; a map `g : Y → Z` is sc-smooth iff
`g ∘ ⊕` is, and `f : Z → Y` is sc-smooth iff it is continuous and the `H ∘ f` are sc-smooth.
(Proposition 3.4) `h : Y → Y'` is sc-smooth if it lifts locally to sc-smooth maps into `X'`.  (Theorem 3.18)
If `f ∘ ⊕` is submersive, so is `f`.  (Corollary 3.13) If `⊕⁻¹(Y')` is a sub-M-polyfold of `X`, then `Y'` is a
sub-M-polyfold of `Y`, with the structure imprinted by the restriction of `⊕`.

## What is formalized

* `SFT.IsCoretraction P π V H`: a local section `H` of `π` on the open set `V`, with `H ∘ π` sc-smooth on
  `π⁻¹(V)`.  `SFT.IsImprinting P π`: **Definition 3.1**.
* `SFT.IsImprinting.toMPolyfold` (the structure), `SFT.IsImprintedStructure P π Q` (properties (1), (2) of the
  theorem), `SFT.IsImprinting.theorem_3_2` (**Theorem 3.2**, existence and uniqueness),
  `SFT.IsImprintedStructure.isScSmoothOn_iff` (**(b)**), `SFT.IsImprintedStructure.isScSmoothOn_into_iff`
  (**(a)**), `SFT.IsCoretraction.isScSmoothOn_section` (the given `H` are sc-smooth),
  `SFT.IsImprintedStructure.isImprinting` (the converse: such a structure comes from an imprinting).
* `SFT.IsImprintedStructure.isScSmoothOn_of_lift` (**Remark 3.3**) and
  `SFT.IsImprintedStructure.isScSmoothMap_of_lift` (**Proposition 3.4**).
* `SFT.IsImprintedStructure.isSubmersive_of_comp` (**Theorem 3.18**).
* `SFT.IsImprinting.restrictPreimage`, `SFT.IsImprintedStructure.isSubMPolyfold`,
  `SFT.IsImprinting.corollary_3_13` (**Theorem 3.12, Corollary 3.13**).
* `SFT.IsSubmersive.isImprinting`: a submersive map onto an M-polyfold all of whose points are smooth is an
  imprinting (**Exercise 14**; tameness is not needed).  `SFT.isImprinting_id`, `SFT.isImprinting_fst`:
  examples.

## Choices made

* `Y` carries a topology and `π : X → Y` is a quotient map (`Topology.IsQuotientMap`); this is the
  quotient topology.  For a set `Y` use the topology coinduced by `π`: `SFT.isImprinting_coinduced`.
* The section `H : Y → X` is a total function, and only its values on `V` matter; a section given on the
  subtype `V` is extended by `SFT.exists_isCoretraction_of_subtype`.
* The Hausdorff property and the paracompactness of `Y` are instance arguments, as in the book library; they
  follow from the metrizability: `SFT.IsImprinting.t2Space`, `SFT.IsImprinting.paracompactSpace`.
-/

set_option autoImplicit false

open Set Filter Topology Function
open Polyfold Polyfold.MPolyfold

noncomputable section

namespace SFT

/-! ### Two structures on one space -/

section Equiv

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]

/-- Two M-polyfold structures on `Y` are equal (their atlases are equivalent) if the identity is sc-smooth in
both directions. -/
theorem atlas_equiv_of_isScSmoothMap_id {Q Q' : MPolyfold Y} (h : Q.IsScSmoothMap Q' id)
    (h' : Q'.IsScSmoothMap Q id) : Q.atlas.Equiv Q'.atlas := by
  have key : ∀ {Q Q' : MPolyfold Y}, Q.IsScSmoothMap Q' id → ∀ φ ψ : MChart Y, Q.IsChart φ →
      Q'.IsChart ψ → IsScSmoothRetractMap φ.model.E φ.model.C (φ.overlap ψ) ψ.model.E ψ.model.C
        (ψ.overlap φ) (φ.transition ψ) := by
    intro Q Q' h φ ψ hφ hψ
    refine ((h.smooth φ ψ hφ hψ (φ.source ∩ ψ.source) (φ.isOpen_source.inter ψ.isOpen_source)
      (fun y hy => ⟨mem_univ _, hy.1⟩) fun y hy => hy.2).mono_target
        (φ.transition_mapsTo ψ)).congr fun _ _ => rfl
  rw [MAtlas.equiv_iff]
  exact fun φ hφ ψ hψ => ⟨key h φ ψ (Q.isChart_of_mem hφ) (Q'.isChart_of_mem hψ),
    key h' ψ φ (Q'.isChart_of_mem hψ) (Q.isChart_of_mem hφ)⟩

/-- If the atlases are equivalent, the identity is sc-smooth. -/
theorem isScSmoothMap_id_of_atlas_equiv {Q Q' : MPolyfold Y} (h : Q.atlas.Equiv Q'.atlas) :
    Q.IsScSmoothMap Q' id := by
  refine IsScSmoothOn.of_exists_charts isOpen_univ continuous_id.continuousOn fun y _ => ?_
  obtain ⟨φ, hφ, hy⟩ := Q.exists_isChart_mem_source y
  refine ⟨φ, φ, φ.source, hφ, (isChart_congr h φ).1 hφ, φ.isOpen_source, hy,
    fun z hz => ⟨mem_univ _, hz⟩, fun z hz => hz, ?_⟩
  rw [φ.image_source]
  refine (isScSmoothRetractMap_id _).congr fun z hz => (φ.apply_symm_apply hz).symm

end Equiv

/-! ### Definition 3.1 -/

section Def

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)
  {Y : Type*} [TopologicalSpace Y]

/-- A local section `H` of `π : X → Y` on the open set `V ⊆ Y` such that `H ∘ π : π⁻¹(V) → X` is sc-smooth
(**Definition 3.1 (2)**, *Notes I*).  Only the values of `H` on `V` matter. -/
structure IsCoretraction (π : X → Y) (V : Set Y) (H : Y → X) : Prop where
  isOpen : IsOpen V
  right_inv : ∀ y ∈ V, π (H y) = y
  isScSmoothOn : P.IsScSmoothOn P (H ∘ π) (π ⁻¹' V)

/-- **Definition 3.1** (*Notes I*): `π : X → Y` is an **imprinting** if it is a quotient map (surjective, and `Y` has the
quotient topology), the topology of `Y` is metrizable, and every point of `Y` has an open neighbourhood `V`
with a section `H : V → X` of `π` such that `H ∘ π` is sc-smooth. -/
structure IsImprinting (π : X → Y) : Prop where
  isQuotientMap : IsQuotientMap π
  metrizable : TopologicalSpace.MetrizableSpace Y
  exists_coretraction : ∀ y : Y, ∃ (V : Set Y) (H : Y → X), y ∈ V ∧ IsCoretraction P π V H

variable {P} {π : X → Y}

theorem IsImprinting.t2Space (h : IsImprinting P π) : T2Space Y :=
  have := h.metrizable; inferInstance

theorem IsImprinting.paracompactSpace (h : IsImprinting P π) : ParacompactSpace Y :=
  have := h.metrizable; paracompactSpace_of_metrizableSpace Y

theorem IsImprinting.continuous (h : IsImprinting P π) : Continuous π := h.isQuotientMap.continuous

/-- A coretraction restricts to smaller open sets. -/
theorem IsCoretraction.mono {V V' : Set Y} {H : Y → X} (h : IsCoretraction P π V H) (hπ : Continuous π)
    (hV' : IsOpen V') (hsub : V' ⊆ V) : IsCoretraction P π V' H :=
  ⟨hV', fun y hy => h.right_inv y (hsub hy),
    h.isScSmoothOn.mono (hV'.preimage hπ) (preimage_mono hsub)⟩

/-- A section given on the subtype `V` extends to a total function: `F` is the map `H ∘ π` on `π⁻¹(V)`. -/
theorem exists_isCoretraction_of_subtype [Nonempty X] {V : Set Y} (hV : IsOpen V) (H : V → X)
    (hr : ∀ y : V, π (H y) = y) {F : X → X} (hF : P.IsScSmoothOn P F (π ⁻¹' V))
    (hFH : ∀ (x : X) (hx : π x ∈ V), F x = H ⟨π x, hx⟩) :
    ∃ H' : Y → X, IsCoretraction P π V H' ∧ ∀ y : V, H' y = H y := by
  classical
  have hH' : ∀ y : V, (if hy : (y : Y) ∈ V then H ⟨y, hy⟩ else Classical.arbitrary X) = H y :=
    fun y => by rw [dif_pos y.2]
  refine ⟨fun y => if hy : y ∈ V then H ⟨y, hy⟩ else Classical.arbitrary X, ⟨hV, fun y hy => ?_,
    hF.congr fun x hx => ?_⟩, hH'⟩
  · rw [hH' ⟨y, hy⟩, hr]
  · rw [hFH x hx]; exact (hH' ⟨π x, hx⟩).symm

/-- **Definition 3.1 for a set `Y`**: `Y` gets the quotient topology of the surjective map `π`, which is assumed
to be metrizable; a set `V ⊆ Y` is open if `π⁻¹(V)` is. -/
theorem isImprinting_coinduced {Y : Type*} {π : X → Y} (hπ : Surjective π)
    (hm : @TopologicalSpace.MetrizableSpace Y (TopologicalSpace.coinduced π inferInstance))
    (hH : ∀ y : Y, ∃ (V : Set Y) (H : Y → X), y ∈ V ∧ IsOpen (π ⁻¹' V) ∧ (∀ y ∈ V, π (H y) = y) ∧
      P.IsScSmoothOn P (H ∘ π) (π ⁻¹' V)) :
    @IsImprinting X _ _ _ P Y (TopologicalSpace.coinduced π inferInstance) π := by
  let _ : TopologicalSpace Y := TopologicalSpace.coinduced π inferInstance
  refine ⟨⟨⟨rfl⟩, hπ⟩, hm, fun y => ?_⟩
  obtain ⟨V, H, hy, hV, hr, hs⟩ := hH y
  exact ⟨V, H, hy, isOpen_coinduced.2 hV, hr, hs⟩

/-- **Imprintings on an open subset `𝒱` of an M-polyfold `X`** (the situation of *Notes II*, where `𝒱` is open in
`[0, 1) × Z`): the sections take values in `𝒱`, and `H ∘ π` is sc-smooth on the open subset `𝒱 ∩ π⁻¹(V)` of
`X`. -/
theorem isImprinting_of_isOpen {𝒱 : Set X} (h𝒱 : IsOpen 𝒱) [ParacompactSpace 𝒱]
    (hq : IsQuotientMap fun x : 𝒱 => π x) (hm : TopologicalSpace.MetrizableSpace Y)
    (hH : ∀ y : Y, ∃ (V : Set Y) (H : Y → X), y ∈ V ∧ IsOpen V ∧ (∀ y ∈ V, H y ∈ 𝒱 ∧ π (H y) = y) ∧
      P.IsScSmoothOn P (H ∘ π) (𝒱 ∩ π ⁻¹' V)) :
    IsImprinting (subPolyfold (isSubMPolyfold_of_isOpen P h𝒱)) (fun x : 𝒱 => π x) := by
  classical
  refine ⟨hq, hm, fun y => ?_⟩
  obtain ⟨V, H, hy, hV, hr, hs⟩ := hH y
  have hval : ∀ y' ∈ V, ((if h : H y' ∈ 𝒱 then (⟨H y', h⟩ : 𝒱) else ⟨H y, (hr y hy).1⟩ : 𝒱) : X) = H y' :=
    fun y' hy' => by rw [dif_pos (hr y' hy').1]
  refine ⟨V, fun y' => if h : H y' ∈ 𝒱 then ⟨H y', h⟩ else ⟨H y, (hr y hy).1⟩, hy, hV, fun y' hy' => ?_, ?_⟩
  · rw [hval y' hy']; exact (hr y' hy').2
  · refine isScSmoothOn_subPolyfold_of_val _ ?_
    refine (IsScSmoothOn.comp hs ((subPolyfold_inclusion_isScSmooth (isSubMPolyfold_of_isOpen P h𝒱)).mono
      (hV.preimage hq.continuous) (subset_univ _)) fun x hx => ⟨x.2, hx⟩).congr fun x hx => ?_
    exact (hval (π x) hx).symm

end Def

/-! ### Theorem 3.2: the charts -/

section Charts

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] {π : X → Y} {V V' : Set Y} {H H' : Y → X}

/-- The section `H` is continuous on `V`: `H ∘ π` is, and `V` has the quotient topology. -/
theorem IsCoretraction.continuousOn (h : IsCoretraction P π V H) (hπ : IsQuotientMap π) :
    ContinuousOn H V :=
  (hπ.continuousOn_isOpen_iff h.isOpen).2 h.isScSmoothOn.continuousOn

/-- The retraction `τ = H ∘ π` of `U = π⁻¹(V)` onto `H(V)`. -/
def IsCoretraction.subData (h : IsCoretraction P π V H) (hπ : IsQuotientMap π) : P.SubData (H '' V) where
  V := π ⁻¹' V
  r := H ∘ π
  isOpen := h.isOpen.preimage hπ.continuous
  mapsTo x hx := by
    change π (H (π x)) ∈ V
    rw [h.right_inv _ hx]; exact hx
  isScSmoothOn := h.isScSmoothOn
  idem x hx := congrArg H (h.right_inv _ hx)
  image := by
    ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      exact ⟨⟨π x', hx', rfl⟩, by change π (H (π x')) ∈ V; rw [h.right_inv _ hx']; exact hx'⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨H y, hx, congrArg H (h.right_inv _ hy)⟩

theorem IsCoretraction.shrink_inter (h : IsCoretraction P π V H) (hπ : IsQuotientMap π) (φ : MChart X) :
    (h.subData hπ).shrink φ ∩ H '' V = H '' (V ∩ H ⁻¹' φ.source) := by
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    exact ⟨y, ⟨hy, hx.1.2⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hyφ⟩, rfl⟩
    exact ⟨(h.subData hπ).mem_shrink φ ⟨y, hy, rfl⟩ (by change π (H y) ∈ V; rw [h.right_inv _ hy]; exact hy)
      hyφ, y, hy, rfl⟩

/-- **The chart `φ ∘ H` of `Y`** on `{y ∈ V | H(y) ∈ dom φ}`, with the retract `φ(H(V) ∩ dom φ)` as its image
and the inverse `π ∘ φ⁻¹`. -/
def IsCoretraction.chart (h : IsCoretraction P π V H) (hπ : IsQuotientMap π) {φ : MChart X}
    (hφ : P.IsChart φ) : MChart Y where
  model := ⟨φ.model.E, φ.model.C, φ '' (H '' (V ∩ H ⁻¹' φ.source)), by
    rw [← h.shrink_inter hπ φ]; exact (h.subData hπ).isScRetract_image φ hφ⟩
  toPartialEquiv :=
    { toFun := φ ∘ H
      invFun := π ∘ φ.symm
      source := V ∩ H ⁻¹' φ.source
      target := φ '' (H '' (V ∩ H ⁻¹' φ.source))
      map_source' := fun y hy => ⟨H y, ⟨y, hy, rfl⟩, rfl⟩
      map_target' := by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simp only [Function.comp_apply, φ.symm_apply_apply hy.2, h.right_inv y hy.1]
        exact hy
      left_inv' := fun y hy => by
        simp only [Function.comp_apply, φ.symm_apply_apply hy.2, h.right_inv y hy.1]
      right_inv' := by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simp only [Function.comp_apply, φ.symm_apply_apply hy.2, h.right_inv y hy.1] }
  isOpen_source := (h.continuousOn hπ).isOpen_inter_preimage h.isOpen φ.isOpen_source
  target_eq := rfl
  continuousOn_toFun := φ.continuousOn_toFun.comp ((h.continuousOn hπ).mono inter_subset_left)
    fun _ hy => hy.2
  continuousOn_invFun := hπ.continuous.comp_continuousOn (φ.continuousOn_invFun.mono
    (φ.image_subset_model (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)))

theorem IsCoretraction.chart_source (h : IsCoretraction P π V H) (hπ : IsQuotientMap π) {φ : MChart X}
    (hφ : P.IsChart φ) : (h.chart hπ hφ).source = V ∩ H ⁻¹' φ.source := rfl

theorem IsCoretraction.chart_apply (h : IsCoretraction P π V H) (hπ : IsQuotientMap π) {φ : MChart X}
    (hφ : P.IsChart φ) (y : Y) : h.chart hπ hφ y = φ (H y) := rfl

theorem IsCoretraction.chart_symm_apply (h : IsCoretraction P π V H) (hπ : IsQuotientMap π)
    {φ : MChart X} (hφ : P.IsChart φ) (w : φ.model.E 0) : (h.chart hπ hφ).symm w = π (φ.symm w) := rfl

/-- The transition maps of the charts `φ ∘ H` and `φ' ∘ H'` are restrictions of `φ' ∘ (H' ∘ π) ∘ φ⁻¹`. -/
theorem IsCoretraction.chart_compatible (h : IsCoretraction P π V H) (h' : IsCoretraction P π V' H')
    (hπ : IsQuotientMap π) {φ φ' : MChart X} (hφ : P.IsChart φ) (hφ' : P.IsChart φ') :
    (h.chart hπ hφ).Compatible (h'.chart hπ hφ') := by
  have key : ∀ {V V' : Set Y} {H H' : Y → X} (h : IsCoretraction P π V H) (h' : IsCoretraction P π V' H')
      {φ φ' : MChart X} (hφ : P.IsChart φ) (hφ' : P.IsChart φ'),
      IsScSmoothRetractMap φ.model.E φ.model.C ((h.chart hπ hφ).overlap (h'.chart hπ hφ')) φ'.model.E
        φ'.model.C ((h'.chart hπ hφ').overlap (h.chart hπ hφ))
        ((h.chart hπ hφ).transition (h'.chart hπ hφ')) := by
    intro V V' H H' h h' φ φ' hφ hφ'
    have hNo : IsOpen ((π ⁻¹' V' ∩ φ.source) ∩ (H' ∘ π) ⁻¹' φ'.source) :=
      (h'.isScSmoothOn.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        ((h'.isOpen.preimage hπ.continuous).inter φ.isOpen_source) φ'.isOpen_source
    have h1 := h'.isScSmoothOn.smooth φ φ' hφ hφ' _ hNo (fun x hx => ⟨hx.1.1, hx.1.2⟩) fun x hx => hx.2
    have hsub : (h.chart hπ hφ).overlap (h'.chart hπ hφ') ⊆
        φ '' ((π ⁻¹' V' ∩ φ.source) ∩ (H' ∘ π) ⁻¹' φ'.source) := by
      rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      refine ⟨H y, ⟨⟨?_, hy.2⟩, ?_⟩, rfl⟩
      · change π (H y) ∈ V'; rw [h.right_inv y hy.1]; exact hy'.1
      · change H' (π (H y)) ∈ φ'.source; rw [h.right_inv y hy.1]; exact hy'.2
    refine ((h1.mono_source (φ.isScRetract_image (fun x hx => hx.1.2) hNo) hsub).mono_target ?_).congr
      fun _ _ => rfl
    exact (h.chart hπ hφ).transition_mapsTo (h'.chart hπ hφ')
  exact ⟨key h h' hφ hφ', key h' h hφ' hφ⟩

/-- The atlas of `Y`: all charts `φ ∘ H`, for `H` a local section with `H ∘ π` sc-smooth and `φ` a chart
of `X`. -/
def IsImprinting.atlas (h : IsImprinting P π) : MAtlas Y where
  charts := {χ | ∃ (V : Set Y) (H : Y → X) (hH : IsCoretraction P π V H) (φ : MChart X)
    (hφ : P.IsChart φ), χ = hH.chart h.isQuotientMap hφ}
  compatible := by
    rintro _ ⟨V, H, hH, φ, hφ, rfl⟩ _ ⟨V', H', hH', φ', hφ', rfl⟩
    exact hH.chart_compatible hH' h.isQuotientMap hφ hφ'
  cover y := by
    obtain ⟨V, H, hy, hH⟩ := h.exists_coretraction y
    obtain ⟨φ, hφ, hyφ⟩ := P.exists_isChart_mem_source (H y)
    exact ⟨_, ⟨V, H, hH, φ, hφ, rfl⟩, ⟨hy, hyφ⟩⟩

variable [T2Space Y] [ParacompactSpace Y]

/-- **The M-polyfold structure imprinted on `Y`** (**Theorem 3.2**, *Notes I*). -/
def IsImprinting.toMPolyfold (h : IsImprinting P π) : MPolyfold Y := ⟨h.atlas⟩

theorem IsImprinting.isChart_chart (h : IsImprinting P π) (hH : IsCoretraction P π V H) {φ : MChart X}
    (hφ : P.IsChart φ) : h.toMPolyfold.IsChart (hH.chart h.isQuotientMap hφ) :=
  h.toMPolyfold.isChart_of_mem ⟨V, H, hH, φ, hφ, rfl⟩

/-- **Theorem 3.2 (1)**: `π` is sc-smooth for the imprinted structure. -/
theorem IsImprinting.isScSmoothMap (h : IsImprinting P π) : P.IsScSmoothMap h.toMPolyfold π := by
  refine IsScSmoothOn.of_exists_charts isOpen_univ h.continuous.continuousOn fun x _ => ?_
  obtain ⟨V, H, hy, hH⟩ := h.exists_coretraction (π x)
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isChart_mem_source x
  obtain ⟨ψ, hψ, hxψ⟩ := P.exists_isChart_mem_source (H (π x))
  have hNo : IsOpen ((π ⁻¹' V ∩ φ.source) ∩ (H ∘ π) ⁻¹' ψ.source) :=
    (hH.isScSmoothOn.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      ((hH.isOpen.preimage h.continuous).inter φ.isOpen_source) ψ.isOpen_source
  refine ⟨φ, hH.chart h.isQuotientMap hψ, _, hφ, h.isChart_chart hH hψ, hNo, ⟨⟨hy, hxφ⟩, hxψ⟩,
    fun x hx => ⟨mem_univ _, hx.1.2⟩, fun x hx => ⟨hx.1.1, hx.2⟩, ?_⟩
  refine ((hH.isScSmoothOn.smooth φ ψ hφ hψ _ hNo (fun x hx => ⟨hx.1.1, hx.1.2⟩)
    fun x hx => hx.2).mono_target ?_).congr fun _ _ => rfl
  rintro _ ⟨x', hx', rfl⟩
  change ψ (H (π (φ.symm (φ x')))) ∈ ψ '' (H '' (V ∩ H ⁻¹' ψ.source))
  rw [φ.symm_apply_apply hx'.1.2]
  exact ⟨_, ⟨π x', ⟨hx'.1.1, hx'.2⟩, rfl⟩, rfl⟩

/-- **The given sections are sc-smooth** for the imprinted structure: in the charts `φ ∘ H` and `φ` they are
the identity. -/
theorem IsImprinting.isScSmoothOn_section (h : IsImprinting P π) (hH : IsCoretraction P π V H) :
    h.toMPolyfold.IsScSmoothOn P H V := by
  refine IsScSmoothOn.of_exists_charts hH.isOpen (hH.continuousOn h.isQuotientMap) fun y hy => ?_
  obtain ⟨φ, hφ, hyφ⟩ := P.exists_isChart_mem_source (H y)
  have hO := (hH.chart h.isQuotientMap hφ).isOpen_source
  refine ⟨hH.chart h.isQuotientMap hφ, φ, V ∩ H ⁻¹' φ.source, h.isChart_chart hH hφ, hφ, hO, ⟨hy, hyφ⟩,
    fun z hz => ⟨hz.1, hz⟩, fun z hz => hz.2, ?_⟩
  have himg := (hH.chart h.isQuotientMap hφ).image_source
  rw [hH.chart_source h.isQuotientMap hφ] at himg
  rw [himg]
  refine ((isScSmoothRetractMap_id _).mono_target
    (φ.image_subset_model (by rintro _ ⟨y, hy, rfl⟩; exact hy.2))).congr ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  change φ (H z) = φ (H (π (φ.symm (φ (H z)))))
  rw [φ.symm_apply_apply hz.2, hH.right_inv z hz.1]

end Charts

/-! ### Theorem 3.2: characterization and mapping properties -/

section Structure

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {S : MPolyfold Z}

/-- The two properties characterizing the M-polyfold structure `Q` on `Y` in **Theorem 3.2** (*Notes I*):
`π : X → Y` is sc-smooth, and every point of `Y` has an open neighbourhood with an sc-smooth section of `π`. -/
structure IsImprintedStructure (π : X → Y) (Q : MPolyfold Y) : Prop where
  isScSmoothMap : P.IsScSmoothMap Q π
  exists_section : ∀ y : Y, ∃ (V : Set Y) (H : Y → X), y ∈ V ∧ Q.IsScSmoothOn P H V ∧ ∀ y ∈ V, π (H y) = y

variable {P} {π : X → Y} {Q : MPolyfold Y}

theorem IsImprintedStructure.continuous (h : IsImprintedStructure P π Q) : Continuous π :=
  continuousOn_univ.1 h.isScSmoothMap.continuousOn

theorem IsImprintedStructure.surjective (h : IsImprintedStructure P π Q) : Surjective π := fun y => by
  obtain ⟨V, H, hy, -, hr⟩ := h.exists_section y
  exact ⟨H y, hr y hy⟩

/-- An sc-smooth section is a coretraction. -/
theorem IsImprintedStructure.isCoretraction (h : IsImprintedStructure P π Q) {V : Set Y} {H : Y → X}
    (hs : Q.IsScSmoothOn P H V) (hr : ∀ y ∈ V, π (H y) = y) : IsCoretraction P π V H :=
  ⟨hs.isOpen, hr, IsScSmoothOn.comp hs (h.isScSmoothMap.mono (hs.isOpen.preimage h.continuous)
    (subset_univ _)) fun _ hx => hx⟩

omit [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y] in
/-- A continuous map with local continuous sections is a quotient map. -/
theorem isQuotientMap_of_local_sections (hπ : Continuous π) (h : ∀ y : Y, ∃ (V : Set Y) (H : Y → X),
    IsOpen V ∧ y ∈ V ∧ ContinuousOn H V ∧ ∀ y ∈ V, π (H y) = y) : IsQuotientMap π := by
  have hop : ∀ s : Set Y, IsOpen (π ⁻¹' s) → IsOpen s := fun s hs => by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨V, H, hV, hyV, hH, hr⟩ := h y
    refine Filter.mem_of_superset ((hH.isOpen_inter_preimage hV hs).mem_nhds ⟨hyV, ?_⟩) fun z hz => ?_
    · change π (H y) ∈ s; rw [hr y hyV]; exact hy
    · have h1 : π (H z) ∈ s := hz.2
      rwa [hr z hz.1] at h1
  refine ⟨⟨?_⟩, fun y => ?_⟩
  · ext s
    exact ⟨fun hs => isOpen_coinduced.2 (hs.preimage hπ), fun hs => hop s (isOpen_coinduced.1 hs)⟩
  · obtain ⟨V, H, -, hy, -, hr⟩ := h y
    exact ⟨H y, hr y hy⟩

/-- The converse of Theorem 3.2: if `Y` is an M-polyfold and `π : X → Y` is sc-smooth with local sc-smooth
sections, then `π` is an imprinting. -/
theorem IsImprintedStructure.isImprinting (h : IsImprintedStructure P π Q) : IsImprinting P π where
  isQuotientMap := isQuotientMap_of_local_sections h.continuous fun y => by
    obtain ⟨V, H, hy, hs, hr⟩ := h.exists_section y
    exact ⟨V, H, hs.isOpen, hy, hs.continuousOn, hr⟩
  metrizable := Q.metrizableSpace
  exists_coretraction y := by
    obtain ⟨V, H, hy, hs, hr⟩ := h.exists_section y
    exact ⟨V, H, hy, h.isCoretraction hs hr⟩

/-- The imprinted structure has the two properties. -/
theorem IsImprinting.isImprintedStructure (h : IsImprinting P π) :
    IsImprintedStructure P π h.toMPolyfold where
  isScSmoothMap := h.isScSmoothMap
  exists_section y := by
    obtain ⟨V, H, hy, hH⟩ := h.exists_coretraction y
    exact ⟨V, H, hy, h.isScSmoothOn_section hH, hH.right_inv⟩

/-- **Theorem 3.2 (b)** on open sets: `g : Y → Z` is sc-smooth on the open set `W` iff `g ∘ π` is sc-smooth on
`π⁻¹(W)`. -/
theorem IsImprintedStructure.isScSmoothOn_iff (h : IsImprintedStructure P π Q) {g : Y → Z} {W : Set Y}
    (hW : IsOpen W) : Q.IsScSmoothOn S g W ↔ P.IsScSmoothOn S (g ∘ π) (π ⁻¹' W) := by
  refine ⟨fun hg => IsScSmoothOn.comp hg (h.isScSmoothMap.mono (hW.preimage h.continuous) (subset_univ _))
    fun _ hx => hx, fun hg => IsScSmoothOn.of_locally hW fun y hy => ?_⟩
  obtain ⟨V, H, hyV, hs, hr⟩ := h.exists_section y
  refine ⟨V ∩ W, hs.isOpen.inter hW, ⟨hyV, hy⟩, inter_subset_right,
    (IsScSmoothOn.comp hg (hs.mono (hs.isOpen.inter hW) inter_subset_left) fun z hz => ?_).congr
      fun z hz => ?_⟩
  · change π (H z) ∈ W; rw [hr z hz.1]; exact hz.2
  · simp only [Function.comp_apply, hr z hz.1]

/-- **Theorem 3.2 (b)** (*Notes I*): `g : Y → Z` is sc-smooth iff `g ∘ π` is. -/
theorem IsImprintedStructure.isScSmoothMap_iff (h : IsImprintedStructure P π Q) {g : Y → Z} :
    Q.IsScSmoothMap S g ↔ P.IsScSmoothMap S (g ∘ π) :=
  h.isScSmoothOn_iff isOpen_univ

/-- Every section `H` on `V` with `H ∘ π` sc-smooth is sc-smooth. -/
theorem IsCoretraction.isScSmoothOn_section {V : Set Y} {H : Y → X} (hH : IsCoretraction P π V H)
    (h : IsImprintedStructure P π Q) : Q.IsScSmoothOn P H V :=
  (h.isScSmoothOn_iff hH.isOpen).2 hH.isScSmoothOn

/-- **Remark 3.3** (*Notes I*): `f : Z → Y` is sc-smooth on `U` if near every point of `U` it has an sc-smooth
lift `g`, `f = π ∘ g`. -/
theorem IsImprintedStructure.isScSmoothOn_of_lift (h : IsImprintedStructure P π Q) {f : Z → Y} {U : Set Z}
    (hU : IsOpen U) (hf : ∀ z ∈ U, ∃ (N : Set Z) (g : Z → X), z ∈ N ∧ S.IsScSmoothOn P g N ∧
      ∀ w ∈ N, π (g w) = f w) : S.IsScSmoothOn Q f U := by
  refine IsScSmoothOn.of_locally hU fun z hz => ?_
  obtain ⟨N, g, hzN, hg, hr⟩ := hf z hz
  exact ⟨N ∩ U, hg.isOpen.inter hU, ⟨hzN, hz⟩, inter_subset_right,
    (IsScSmoothOn.comp h.isScSmoothMap (hg.mono (hg.isOpen.inter hU) inter_subset_left)
      (mapsTo_univ _ _)).congr fun w hw => hr w hw.1⟩

/-- **Theorem 3.2 (a)** on open sets: `f : Z → Y` is sc-smooth on the open set `U` iff it is continuous on `U`
and for every `z ∈ U` there is an sc-smooth section `H` on an open `V ∋ f(z)` with `H ∘ f` sc-smooth on
`U ∩ f⁻¹(V)`. -/
theorem IsImprintedStructure.isScSmoothOn_into_iff (h : IsImprintedStructure P π Q) {f : Z → Y} {U : Set Z}
    (hU : IsOpen U) : S.IsScSmoothOn Q f U ↔ ContinuousOn f U ∧ ∀ z ∈ U, ∃ (V : Set Y) (H : Y → X),
      f z ∈ V ∧ Q.IsScSmoothOn P H V ∧ (∀ y ∈ V, π (H y) = y) ∧
        S.IsScSmoothOn P (H ∘ f) (U ∩ f ⁻¹' V) := by
  refine ⟨fun hf => ⟨hf.continuousOn, fun z hz => ?_⟩, fun hf => h.isScSmoothOn_of_lift hU fun z hz => ?_⟩
  · obtain ⟨V, H, hzV, hs, hr⟩ := h.exists_section (f z)
    exact ⟨V, H, hzV, hs, hr, IsScSmoothOn.comp hs
      (hf.mono (hf.continuousOn.isOpen_inter_preimage hU hs.isOpen) inter_subset_left) fun _ hw => hw.2⟩
  · obtain ⟨V, H, hzV, -, hr, hc⟩ := hf.2 z hz
    exact ⟨U ∩ f ⁻¹' V, H ∘ f, ⟨hz, hzV⟩, hc, fun w hw => hr _ hw.2⟩

/-- **Proposition 3.4** (*Notes I*): a map `f : Y → Z` between two spaces with imprinted structures is sc-smooth if
every `x ∈ X` has a neighbourhood `N` with an sc-smooth `g : N → X'` such that `π' ∘ g = f ∘ π`. -/
theorem IsImprintedStructure.isScSmoothMap_of_lift {X' : Type*} [TopologicalSpace X'] [T2Space X']
    [ParacompactSpace X'] {P' : MPolyfold X'} {π' : X' → Z} (h : IsImprintedStructure P π Q)
    (h' : IsImprintedStructure P' π' S) {f : Y → Z} (hf : ∀ x : X, ∃ (N : Set X) (g : X → X'), x ∈ N ∧
      P.IsScSmoothOn P' g N ∧ ∀ w ∈ N, π' (g w) = f (π w)) : Q.IsScSmoothMap S f :=
  h.isScSmoothMap_iff.2 (h'.isScSmoothOn_of_lift isOpen_univ fun x _ => hf x)

/-- **Uniqueness in Theorem 3.2**: two structures on `Y` with the two properties are equal. -/
theorem IsImprintedStructure.atlas_equiv {Q' : MPolyfold Y} (h : IsImprintedStructure P π Q)
    (h' : IsImprintedStructure P π Q') : Q.atlas.Equiv Q'.atlas :=
  atlas_equiv_of_isScSmoothMap_id (h.isScSmoothMap_iff.2 h'.isScSmoothMap)
    (h'.isScSmoothMap_iff.2 h.isScSmoothMap)

/-- **Theorem 3.2** (*Notes I*): if `π : X → Y` is an imprinting, there is a unique M-polyfold structure on `Y` for
which `π` is sc-smooth and every point of `Y` has a neighbourhood with an sc-smooth section of `π`. -/
theorem IsImprinting.theorem_3_2 (h : IsImprinting P π) :
    IsImprintedStructure P π h.toMPolyfold ∧
      ∀ Q : MPolyfold Y, IsImprintedStructure P π Q → h.toMPolyfold.atlas.Equiv Q.atlas :=
  ⟨h.isImprintedStructure, fun _ hQ => h.isImprintedStructure.atlas_equiv hQ⟩

/-! ### Theorem 3.18 -/

/-- **Theorem 3.18** (*Notes I*): if `f : Y → Z` is a map such that `f ∘ π` is submersive, then `f` is
submersive for the imprinted structure.  The retraction is `(y, z) ↦ (π(ρ̄(H(y), z)), z)`. -/
theorem IsImprintedStructure.isSubmersive_of_comp [ParacompactSpace (X × Z)] [ParacompactSpace (Y × Z)]
    (h : IsImprintedStructure P π Q) {f : Y → Z} (hf : IsSubmersive P S (f ∘ π)) : IsSubmersive Q S f := by
  refine IsSubmersive.of_rhoBar (h.isScSmoothMap_iff.2 hf.isScSmoothMap) hf.surjective.of_comp fun y₀ => ?_
  obtain ⟨V, H, hy₀, hs, hr⟩ := h.exists_section y₀
  have hx₀ : f (π (H y₀)) = f y₀ := by rw [hr y₀ hy₀]
  obtain ⟨𝒰, r, ho, hx, hsub, hrs, hm, hpr, hfix⟩ := hf.exists_rhoBar_subset (H y₀)
    ((hs.isOpen.preimage h.continuous).prod isOpen_univ)
    (⟨by change π (H y₀) ∈ V; rw [hr y₀ hy₀]; exact hy₀, mem_univ _⟩ :
      (H y₀, (f ∘ π) (H y₀)) ∈ (π ⁻¹' V) ×ˢ (univ : Set Z))
  -- `𝒜 = {y ∈ V, (H(y), z) ∈ 𝒰}`, `J(y, z) = (H(y), z)`
  have hJV : (Q.prod S).IsScSmoothOn (P.prod S) (fun q : Y × Z => (H q.1, q.2)) (V ×ˢ univ) :=
    IsScSmoothOn.prodMk (IsScSmoothOn.comp hs ((isScSmoothMap_fst Q S).mono (hs.isOpen.prod isOpen_univ)
      (subset_univ _)) fun q hq => hq.1) ((isScSmoothMap_snd Q S).mono (hs.isOpen.prod isOpen_univ)
        (subset_univ _))
  have h𝒜o : IsOpen ((V ×ˢ (univ : Set Z)) ∩ (fun q : Y × Z => (H q.1, q.2)) ⁻¹' 𝒰) :=
    hJV.continuousOn.isOpen_inter_preimage (hs.isOpen.prod isOpen_univ) ho
  have hR : (Q.prod S).IsScSmoothOn P (fun q : Y × Z => r (H q.1, q.2))
      ((V ×ˢ (univ : Set Z)) ∩ (fun q : Y × Z => (H q.1, q.2)) ⁻¹' 𝒰) :=
    IsScSmoothOn.comp hrs (hJV.mono h𝒜o inter_subset_left) fun q hq => hq.2
  have hRV : ∀ q ∈ (V ×ˢ (univ : Set Z)) ∩ (fun q : Y × Z => (H q.1, q.2)) ⁻¹' 𝒰,
      π (r (H q.1, q.2)) ∈ V := fun q hq => (hsub (hm _ hq.2)).1
  -- `δ(y, z) = (π(ρ̄(H(y), z)), z)`
  have hδ : (Q.prod S).IsScSmoothOn (Q.prod S) (fun q : Y × Z => (π (r (H q.1, q.2)), q.2))
      ((V ×ˢ (univ : Set Z)) ∩ (fun q : Y × Z => (H q.1, q.2)) ⁻¹' 𝒰) :=
    IsScSmoothOn.prodMk (IsScSmoothOn.comp h.isScSmoothMap hR (mapsTo_univ _ _))
      ((isScSmoothMap_snd Q S).mono h𝒜o (subset_univ _))
  set 𝒜 := (V ×ˢ (univ : Set Z)) ∩ (fun q : Y × Z => (H q.1, q.2)) ⁻¹' 𝒰 with h𝒜
  have hfr : ∀ q ∈ 𝒜, f (π (r (H q.1, q.2))) = q.2 := fun q hq => hpr _ hq.2
  have hfixY : ∀ y, (y, f y) ∈ 𝒜 → π (r (H y, f y)) = y := fun y hy => by
    have h1 : (H y, f y) ∈ 𝒰 := hy.2
    have h2 : f (π (H y)) = f y := by rw [hr y hy.1.1]
    have h3 := hfix (H y) (by change (H y, f (π (H y))) ∈ 𝒰; rw [h2]; exact h1)
    change r (H y, f (π (H y))) = H y at h3
    rw [h2] at h3
    rw [h3, hr y hy.1.1]
  have h𝒲o : IsOpen (𝒜 ∩ (fun q : Y × Z => (π (r (H q.1, q.2)), q.2)) ⁻¹' 𝒜) :=
    hδ.continuousOn.isOpen_inter_preimage h𝒜o h𝒜o
  have hidem : ∀ q ∈ 𝒜, (π (r (H q.1, q.2)), q.2) ∈ 𝒜 →
      π (r (H (π (r (H q.1, q.2))), q.2)) = π (r (H q.1, q.2)) := fun q hq hq' => by
    have := hfixY (π (r (H q.1, q.2))) (by rw [hfr q hq]; exact hq')
    rwa [hfr q hq] at this
  have h0 : (y₀, f y₀) ∈ 𝒜 := ⟨⟨hy₀, mem_univ _⟩, by
    change (H y₀, f y₀) ∈ 𝒰; rw [← hx₀]; exact hx⟩
  refine ⟨_, fun q => π (r (H q.1, q.2)), h𝒲o, ⟨h0, ?_⟩,
    (IsScSmoothOn.comp h.isScSmoothMap hR (mapsTo_univ _ _)).mono h𝒲o inter_subset_left,
    fun q hq => ⟨hq.2, ?_⟩, fun q hq => hfr q hq.1, fun y hy => hfixY y hy.1⟩
  · change (π (r (H y₀, f y₀)), f y₀) ∈ 𝒜
    rw [hfixY y₀ h0]; exact h0
  · change (π (r (H (π (r (H q.1, q.2))), q.2)), q.2) ∈ 𝒜
    rw [hidem q hq.1 hq.2]; exact hq.2

/-! ### Theorem 3.12 and Corollary 3.13 -/

section Sub

variable {Y' : Set Y}

omit [T2Space Y] [ParacompactSpace Y] in
/-- **Theorem 3.12, Corollary 3.13** (*Notes I*), first part: if `π⁻¹(Y')` is a sub-M-polyfold of `X`, then `π`
restricts to an imprinting `π⁻¹(Y') → Y'`, where `Y' ⊆ Y` has the subspace topology. -/
theorem IsImprinting.restrictPreimage (h : IsImprinting P π) (hX' : P.IsSubMPolyfold (π ⁻¹' Y'))
    [ParacompactSpace (π ⁻¹' Y')] : IsImprinting (subPolyfold hX') (Y'.restrictPreimage π) := by
  classical
  have := h.metrizable
  -- the restriction of a section
  have key : ∀ y : Y', ∃ (V : Set Y') (H' : Y' → π ⁻¹' Y'), IsOpen V ∧ y ∈ V ∧ ContinuousOn H' V ∧
      (∀ y ∈ V, Y'.restrictPreimage π (H' y) = y) ∧
      (subPolyfold hX').IsScSmoothOn (subPolyfold hX') (H' ∘ Y'.restrictPreimage π)
        (Y'.restrictPreimage π ⁻¹' V) := by
    intro y
    obtain ⟨V, H, hy, hH⟩ := h.exists_coretraction y
    have hmem : ∀ y' : Y', (y' : Y) ∈ V → H y' ∈ π ⁻¹' Y' := fun y' hy' => by
      rw [mem_preimage, hH.right_inv _ hy']; exact y'.2
    set H' : Y' → π ⁻¹' Y' := fun y' => if hy' : (y' : Y) ∈ V then ⟨H y', hmem y' hy'⟩ else ⟨H y, hmem y hy⟩
      with hH'
    have hval : ∀ y' : Y', (y' : Y) ∈ V → (H' y' : X) = H y' := fun y' hy' => by
      rw [hH']; dsimp only; rw [dif_pos hy']
    refine ⟨Subtype.val ⁻¹' V, H', hH.isOpen.preimage continuous_subtype_val, hy, ?_, fun y' hy' => ?_, ?_⟩
    · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      exact ((hH.continuousOn h.isQuotientMap).comp continuous_subtype_val.continuousOn
        fun _ hz => hz).congr fun z hz => hval z hz
    · exact Subtype.ext (by
        change π (H' y') = y'
        rw [hval y' hy', hH.right_inv _ hy'])
    · refine isScSmoothOn_subPolyfold_of_val hX' ?_
      have hVo : IsOpen (Y'.restrictPreimage π ⁻¹' (Subtype.val ⁻¹' V)) :=
        (hH.isOpen.preimage h.continuous).preimage continuous_subtype_val
      exact (IsScSmoothOn.comp hH.isScSmoothOn ((subPolyfold_inclusion_isScSmooth hX').mono hVo
        (subset_univ _)) fun x hx => hx).congr fun x hx => (hval _ hx).symm
  refine ⟨isQuotientMap_of_local_sections h.continuous.restrictPreimage fun y => ?_, inferInstance,
    fun y => ?_⟩
  · obtain ⟨V, H', h1, h2, h3, h4, -⟩ := key y
    exact ⟨V, H', h1, h2, h3, h4⟩
  · obtain ⟨V, H', h1, h2, -, h4, h5⟩ := key y
    exact ⟨V, H', h2, h1, h4, h5⟩

/-- **Corollary 3.13** (*Notes I*), second part: if `π⁻¹(Y')` is a sub-M-polyfold of `X`, then `Y'` is a
sub-M-polyfold of `Y`, with the local retraction `π ∘ r ∘ H`. -/
theorem IsImprintedStructure.isSubMPolyfold (h : IsImprintedStructure P π Q)
    (hX' : P.IsSubMPolyfold (π ⁻¹' Y')) : Q.IsSubMPolyfold Y' := by
  intro y₀ hy₀
  obtain ⟨V, H, hyV, hs, hr⟩ := h.exists_section y₀
  have hx₀ : H y₀ ∈ π ⁻¹' Y' := by rw [mem_preimage, hr y₀ hyV]; exact hy₀
  set d := hX'.data hx₀
  have hdV : H y₀ ∈ d.V := hX'.mem_data_V hx₀
  have hW₀ : IsOpen (V ∩ H ⁻¹' d.V) := hs.continuousOn.isOpen_inter_preimage hs.isOpen d.isOpen
  have hR : Q.IsScSmoothOn Q (π ∘ d.r ∘ H) (V ∩ H ⁻¹' d.V) :=
    IsScSmoothOn.comp h.isScSmoothMap (IsScSmoothOn.comp d.isScSmoothOn
      (hs.mono hW₀ inter_subset_left) fun _ hy => hy.2) (mapsTo_univ _ _)
  have hRY : ∀ y ∈ V ∩ H ⁻¹' d.V, (π ∘ d.r ∘ H) y ∈ Y' := fun y hy => d.apply_mem hy.2
  have hfix : ∀ y ∈ V ∩ H ⁻¹' d.V, y ∈ Y' → (π ∘ d.r ∘ H) y = y := fun y hy hyY => by
    simp only [Function.comp_apply]
    rw [d.apply_eq_self ⟨by rw [mem_preimage, hr y hy.1]; exact hyY, hy.2⟩, hr y hy.1]
  have hWo : IsOpen ((V ∩ H ⁻¹' d.V) ∩ (π ∘ d.r ∘ H) ⁻¹' (V ∩ H ⁻¹' d.V)) :=
    hR.continuousOn.isOpen_inter_preimage hW₀ hW₀
  have hidem : ∀ y ∈ (V ∩ H ⁻¹' d.V) ∩ (π ∘ d.r ∘ H) ⁻¹' (V ∩ H ⁻¹' d.V),
      (π ∘ d.r ∘ H) ((π ∘ d.r ∘ H) y) = (π ∘ d.r ∘ H) y := fun y hy => hfix _ hy.2 (hRY y hy.1)
  refine ⟨_, hWo, ⟨⟨hyV, hdV⟩, ?_⟩, π ∘ d.r ∘ H, fun y hy => ⟨hy.2, ?_⟩, hR.mono hWo inter_subset_left,
    hidem, ?_⟩
  · rw [mem_preimage, hfix y₀ ⟨hyV, hdV⟩ hy₀]; exact ⟨hyV, hdV⟩
  · rw [mem_preimage, hidem y hy]; exact hy.2
  · ext y
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact ⟨hRY y' hy'.1, hy'.2, by rw [mem_preimage, hidem y' hy']; exact hy'.2⟩
    · rintro ⟨hyY, hy⟩
      exact ⟨y, hy, hfix y hy.1 hyY⟩

/-- **Corollary 3.13** (*Notes I*), third part: the structure of the sub-M-polyfold `Y'` of `Y` has the two
properties of Theorem 3.2 for `π⁻¹(Y') → Y'`; so it is the structure imprinted by the restriction of `π`. -/
theorem IsImprintedStructure.restrictPreimage (h : IsImprintedStructure P π Q)
    (hX' : P.IsSubMPolyfold (π ⁻¹' Y')) [ParacompactSpace (π ⁻¹' Y')] [ParacompactSpace Y']
    (hY' : Q.IsSubMPolyfold Y') :
    IsImprintedStructure (subPolyfold hX') (Y'.restrictPreimage π) (subPolyfold hY') where
  isScSmoothMap := isScSmoothOn_subPolyfold_of_val hY'
    (IsScSmoothOn.comp (g := π) h.isScSmoothMap (subPolyfold_inclusion_isScSmooth hX')
      (mapsTo_univ _ _))
  exists_section y := by
    classical
    obtain ⟨V, H, hy, hs, hr⟩ := h.exists_section y
    have hmem : ∀ y' : Y', (y' : Y) ∈ V → H y' ∈ π ⁻¹' Y' := fun y' hy' => by
      rw [mem_preimage, hr _ hy']; exact y'.2
    have hval : ∀ y' : Y', (y' : Y) ∈ V → ((if hy' : (y' : Y) ∈ V then (⟨H y', hmem y' hy'⟩ : π ⁻¹' Y')
        else ⟨H y, hmem y hy⟩ : π ⁻¹' Y') : X) = H y' := fun y' hy' => by rw [dif_pos hy']
    refine ⟨Subtype.val ⁻¹' V, fun y' => if hy' : (y' : Y) ∈ V then ⟨H y', hmem y' hy'⟩ else
      ⟨H y, hmem y hy⟩, hy, isScSmoothOn_subPolyfold_of_val hX' ?_, fun y' hy' => Subtype.ext ?_⟩
    · exact (IsScSmoothOn.comp hs ((subPolyfold_inclusion_isScSmooth hY').mono
        (hs.isOpen.preimage continuous_subtype_val) (subset_univ _)) fun _ hz => hz).congr
          fun z hz => (hval z hz).symm
    · change π ((if hy' : (y' : Y) ∈ V then (⟨H y', hmem y' hy'⟩ : π ⁻¹' Y')
        else ⟨H y, hmem y hy⟩ : π ⁻¹' Y') : X) = y'
      rw [hval y' hy', hr _ hy']

/-- **Corollary 3.13** (*Notes I*): let `π : X → Y` be an imprinting and `Y' ⊆ Y` with `π⁻¹(Y')` a sub-M-polyfold of
`X`.  Then `π⁻¹(Y') → Y'` is an imprinting, `Y'` is a sub-M-polyfold of `Y`, and the two structures on `Y'` are
equal. -/
theorem IsImprinting.corollary_3_13 (h : IsImprinting P π) (hX' : P.IsSubMPolyfold (π ⁻¹' Y'))
    [ParacompactSpace (π ⁻¹' Y')] [ParacompactSpace Y'] :
    ∃ (h' : IsImprinting (subPolyfold hX') (Y'.restrictPreimage π))
      (hY' : h.toMPolyfold.IsSubMPolyfold Y'),
      h'.toMPolyfold.atlas.Equiv (subPolyfold hY').atlas :=
  ⟨h.restrictPreimage hX', h.isImprintedStructure.isSubMPolyfold hX',
    (h.restrictPreimage hX').isImprintedStructure.atlas_equiv
      (h.isImprintedStructure.restrictPreimage hX' _)⟩

end Sub

end Structure

/-! ### Examples -/

section Examples

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}

/-- The identity is an imprinting, and imprints the given structure. -/
theorem isImprintedStructure_id : IsImprintedStructure P (id : X → X) P where
  isScSmoothMap := isScSmoothMap_id
  exists_section _ := ⟨univ, id, mem_univ _, isScSmoothMap_id, fun _ _ => rfl⟩

theorem isImprinting_id : IsImprinting P (id : X → X) := isImprintedStructure_id.isImprinting

/-- The projection `X × Y → X` is an imprinting, with the sections `x ↦ (x, y₀)` for a smooth point `y₀`. -/
theorem isImprintedStructure_fst [ParacompactSpace (X × Y)] {y₀ : Y} (hy₀ : y₀ ∈ Q.smoothSet) :
    IsImprintedStructure (P.prod Q) (Prod.fst : X × Y → X) P where
  isScSmoothMap := isScSmoothMap_fst P Q
  exists_section _ := ⟨univ, fun x => (x, y₀), mem_univ _,
    IsScSmoothOn.prodMk isScSmoothMap_id (isScSmoothOn_const hy₀ isOpen_univ), fun _ _ => rfl⟩

theorem isImprinting_fst [ParacompactSpace (X × Y)] [Nonempty Y] :
    IsImprinting (P.prod Q) (Prod.fst : X × Y → X) := by
  obtain ⟨y₀, hy₀⟩ := Q.dense_smoothSet.nonempty
  exact (isImprintedStructure_fst hy₀).isImprinting

variable [ParacompactSpace (X × Y)] {p : X → Y}

/-- Over a smooth point the fibre of a submersive map contains a smooth point. -/
theorem IsSubmersive.exists_mem_smoothSet (h : IsSubmersive P Q p) {y : Y} (hy : y ∈ Q.smoothSet) :
    ∃ x ∈ P.smoothSet, p x = y := by
  obtain ⟨x, rfl⟩ := h.surjective y
  obtain ⟨𝒰, r, ho, hx, hs, -, hpr, -⟩ := h.exists_rhoBar x
  have hVo : IsOpen {x' : X | (x', p x) ∈ 𝒰} := ho.preimage (Continuous.prodMk_left (p x))
  obtain ⟨x', hx', hx's⟩ := P.dense_smoothSet.inter_open_nonempty _ hVo ⟨x, hx⟩
  refine ⟨r (x', p x), ?_, hpr _ hx'⟩
  exact mem_smoothSet_of_isScSmoothOn (IsScSmoothOn.comp hs (IsScSmoothOn.prodMk
    (isScSmoothMap_id.mono hVo (subset_univ _)) (isScSmoothOn_const hy hVo)) fun _ hw => hw) hx' hx's

/-- **Exercise 14** (*Notes I*): a submersive map onto `Y` is an imprinting, and imprints the given structure of
`Y`, if all points of `Y` are smooth (for instance for a finite-dimensional manifold with boundary and
corners).  The tameness of `X` is not needed. -/
theorem IsSubmersive.isImprintedStructure (h : IsSubmersive P Q p) (hQ : Q.smoothSet = univ) :
    IsImprintedStructure P p Q where
  isScSmoothMap := h.isScSmoothMap
  exists_section y := by
    obtain ⟨x, hx, rfl⟩ := h.exists_mem_smoothSet (y := y) (by rw [hQ]; exact mem_univ _)
    obtain ⟨V, ψ, -, hy, hψ, hr, -⟩ := h.exists_section hx
    exact ⟨V, ψ, hy, hψ, hr⟩

theorem IsSubmersive.isImprinting (h : IsSubmersive P Q p) (hQ : Q.smoothSet = univ) :
    IsImprinting P p := (h.isImprintedStructure hQ).isImprinting

end Examples

end SFT

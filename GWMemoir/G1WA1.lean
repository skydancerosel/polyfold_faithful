import Polyfold.Chapter9.DescentPolyfold
import Polyfold.Chapter7.LocalDiffeo

/-!
# The pull-back of an M-polyfold structure along a local homeomorphism

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Chapter 7
(Definition 7.1.3: the source and target maps of an ep-groupoid are local sc-diffeomorphisms).

Let `X` be an M-polyfold and `s : Y → X` a local homeomorphism.  Then `Y` carries exactly one
M-polyfold structure for which `s` is a local sc-diffeomorphism.  This is the companion of
`MPolyfold.descend` (which pushes a structure forward along a local homeomorphism), and it is the
structure used below on the morphism spaces.

## What is formalized (namespace `GWMemoir`)

* `g1wLift P hs`: the M-polyfold structure on `Y`;
* `isLocalScDiffeo_g1wLift`: `s` is a local sc-diffeomorphism for it;
* `isScSmoothOn_into_g1wLift_iff`: a map `g` into `Y` is sc-smooth on an open set iff it is
  continuous there and `s ∘ g` is sc-smooth.
-/

open Set Function Topology Polyfold Polyfold.MPolyfold

noncomputable section

namespace GWMemoir

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)
  {Y : Type v} [TopologicalSpace Y] {s : Y → X}

section Chart

variable [Nonempty Y] {φ : MChart X} {V : Set Y}

omit [T2Space X] [ParacompactSpace X] in
/-- The chart `φ ∘ s` on an open set `V` of `Y` on which `s` is injective. -/
def g1wLiftChart (hs : IsLocalHomeomorph s) (φ : MChart X) {V : Set Y}
    (hV : V ⊆ s ⁻¹' φ.source) (hVo : IsOpen V) (hinj : InjOn s V) : MChart Y where
  model := ⟨φ.model.E, φ.model.C, φ '' (s '' V),
    φ.isScRetract_image (image_subset_iff.2 hV) (hs.isOpenMap V hVo)⟩
  toPartialEquiv :=
    { toFun := φ ∘ s
      invFun := descInv s V ∘ φ.symm
      source := V
      target := φ '' (s '' V)
      map_source' := fun y hy => ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      map_target' := by
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        simp only [Function.comp_apply, φ.symm_apply_apply (hV ha), descInv_apply hinj ha]
        exact ha
      left_inv' := fun y hy => by
        simp only [Function.comp_apply, φ.symm_apply_apply (hV hy), descInv_apply hinj hy]
      right_inv' := by
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        simp only [Function.comp_apply, φ.symm_apply_apply (hV ha), descInv_apply hinj ha] }
  isOpen_source := hVo
  target_eq := rfl
  continuousOn_toFun := φ.continuousOn_toFun.comp hs.continuous.continuousOn hV
  continuousOn_invFun := by
    refine (continuousOn_descInv hs.isOpenMap hVo hinj).comp
      (φ.continuousOn_invFun.mono (φ.image_subset_model (image_subset_iff.2 hV))) ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [φ.symm_apply_apply (hV ha)]
    exact ⟨a, ha, rfl⟩

variable {P}

theorem g1wLiftChart_transition_smooth (hs : IsLocalHomeomorph s) {φ₁ φ₂ : MChart X}
    (hφ₁ : P.IsChart φ₁) (hφ₂ : P.IsChart φ₂) {V₁ V₂ : Set Y} (hV₁ : V₁ ⊆ s ⁻¹' φ₁.source)
    (hV₁o : IsOpen V₁) (hinj₁ : InjOn s V₁) (hV₂ : V₂ ⊆ s ⁻¹' φ₂.source) (hV₂o : IsOpen V₂)
    (hinj₂ : InjOn s V₂) :
    let χ₁ := g1wLiftChart hs φ₁ hV₁ hV₁o hinj₁
    let χ₂ := g1wLiftChart hs φ₂ hV₂ hV₂o hinj₂
    IsScSmoothRetractMap χ₁.model.E χ₁.model.C (χ₁.overlap χ₂) χ₂.model.E χ₂.model.C
      (χ₂.overlap χ₁) (χ₁.transition χ₂) := by
  intro χ₁ χ₂
  have hN : IsOpen (s '' (V₁ ∩ V₂)) := hs.isOpenMap _ (hV₁o.inter hV₂o)
  have hsm := (isScSmoothMap_id (P := P)).smooth φ₁ φ₂ hφ₁ hφ₂ (s '' (V₁ ∩ V₂)) hN
    (by rintro _ ⟨y, hy, rfl⟩; exact ⟨mem_univ _, hV₁ hy.1⟩)
    (by rintro _ ⟨y, hy, rfl⟩; exact hV₂ hy.2)
  have hset : χ₁.overlap χ₂ = φ₁ '' (s '' (V₁ ∩ V₂)) := (image_image φ₁ s (V₁ ∩ V₂)).symm
  rw [hset]
  refine (hsm.mono_target ?_).congr ?_
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change φ₂ (φ₁.symm (φ₁ (s y))) ∈ χ₂.overlap χ₁
    rw [φ₁.symm_apply_apply (hV₁ hy.1)]
    exact ⟨y, ⟨hy.2, hy.1⟩, rfl⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change φ₂ (φ₁.symm (φ₁ (s y))) = φ₂ (s (descInv s V₁ (φ₁.symm (φ₁ (s y)))))
    rw [φ₁.symm_apply_apply (hV₁ hy.1), descInv_apply hinj₁ hy.1]

end Chart

omit [T2Space X] [ParacompactSpace X] in
/-- A local homeomorphism is injective near every point. -/
theorem g1w_locInj (hs : IsLocalHomeomorph s) (y : Y) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ InjOn s V := by
  obtain ⟨e, hy, he⟩ := hs y
  exact ⟨e.source, e.open_source, hy, by rw [he]; exact e.injOn⟩

/-- The atlas of the charts `φ ∘ s`. -/
def g1wLiftAtlas (hs : IsLocalHomeomorph s) : MAtlas Y where
  charts := {χ | ∃ (_ : Nonempty Y) (φ : MChart X) (_ : P.IsChart φ) (V : Set Y)
    (hV : V ⊆ s ⁻¹' φ.source) (hVo : IsOpen V) (hinj : InjOn s V),
    χ = g1wLiftChart hs φ hV hVo hinj}
  compatible := by
    rintro _ ⟨_, φ₁, hφ₁, V₁, hV₁, hV₁o, hinj₁, rfl⟩ _ ⟨_, φ₂, hφ₂, V₂, hV₂, hV₂o, hinj₂, rfl⟩
    exact ⟨g1wLiftChart_transition_smooth hs hφ₁ hφ₂ hV₁ hV₁o hinj₁ hV₂ hV₂o hinj₂,
      g1wLiftChart_transition_smooth hs hφ₂ hφ₁ hV₂ hV₂o hinj₂ hV₁ hV₁o hinj₁⟩
  cover y := by
    obtain ⟨V, hVo, hy, hinj⟩ := g1w_locInj hs y
    obtain ⟨φ, hφ, hyφ⟩ := P.exists_isChart_mem_source (s y)
    have : Nonempty Y := ⟨y⟩
    exact ⟨g1wLiftChart hs φ (inter_subset_right (s := V))
      (hVo.inter (φ.isOpen_source.preimage hs.continuous)) (hinj.mono inter_subset_left),
      ⟨⟨y⟩, φ, hφ, _, _, _, _, rfl⟩, ⟨hy, hyφ⟩⟩

variable [T2Space Y] [ParacompactSpace Y]

/-- **The pull-back of the M-polyfold structure of `X` along the local homeomorphism `s`.** -/
def g1wLift (hs : IsLocalHomeomorph s) : MPolyfold Y := ⟨g1wLiftAtlas P hs⟩

theorem isChart_g1wLiftChart [Nonempty Y] (hs : IsLocalHomeomorph s) {φ : MChart X}
    (hφ : P.IsChart φ) {V : Set Y} (hV : V ⊆ s ⁻¹' φ.source) (hVo : IsOpen V)
    (hinj : InjOn s V) : (g1wLift P hs).IsChart (g1wLiftChart hs φ hV hVo hinj) :=
  (g1wLift P hs).isChart_of_mem ⟨inferInstance, φ, hφ, V, hV, hVo, hinj, rfl⟩

/-- On an open set on which `s` is injective, `s` is an sc-diffeomorphism onto its image. -/
theorem isScDiffeoOn_g1wLift [Nonempty Y] (hs : IsLocalHomeomorph s) {V : Set Y}
    (hVo : IsOpen V) (hinj : InjOn s V) :
    (g1wLift P hs).IsScDiffeoOn P s (descInv s V) V (s '' V) := by
  refine ⟨?_, ?_, fun y hy => mem_image_of_mem _ hy, fun z hz => descInv_mem hz,
    fun y hy => descInv_apply hinj hy, fun z hz => p_descInv hz⟩
  · refine IsScSmoothOn.of_exists_charts hVo hs.continuous.continuousOn fun y hy => ?_
    obtain ⟨φ, hφ, hyφ⟩ := P.exists_isChart_mem_source (s y)
    set V' := V ∩ s ⁻¹' φ.source with hV'
    have hV'o : IsOpen V' := hVo.inter (φ.isOpen_source.preimage hs.continuous)
    have hinj' : InjOn s V' := hinj.mono inter_subset_left
    have hV'φ : V' ⊆ s ⁻¹' φ.source := inter_subset_right
    refine ⟨g1wLiftChart hs φ hV'φ hV'o hinj', φ, V', isChart_g1wLiftChart P hs hφ _ _ _, hφ,
      hV'o, ⟨hy, hyφ⟩, fun w hw => ⟨hw.1, hw⟩, hV'φ, ?_⟩
    have himg : (g1wLiftChart hs φ hV'φ hV'o hinj') '' V' = φ '' (s '' V') :=
      (image_image φ s V').symm
    rw [himg]
    change IsScSmoothRetractMap φ.model.E φ.model.C (φ '' (s '' V')) φ.model.E φ.model.C
      φ.model.O _
    refine ((isScSmoothRetractMap_id _).mono_target
      (φ.image_subset_model (image_subset_iff.2 hV'φ))).congr ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    change φ (s w) = φ (s (descInv s V' (φ.symm (φ (s w)))))
    rw [φ.symm_apply_apply (hV'φ hw), descInv_apply hinj' hw]
  · refine IsScSmoothOn.of_exists_charts (hs.isOpenMap _ hVo)
      (continuousOn_descInv hs.isOpenMap hVo hinj) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨φ, hφ, hyφ⟩ := P.exists_isChart_mem_source (s y)
    set V' := V ∩ s ⁻¹' φ.source with hV'
    have hV'o : IsOpen V' := hVo.inter (φ.isOpen_source.preimage hs.continuous)
    have hinj' : InjOn s V' := hinj.mono inter_subset_left
    have hV'φ : V' ⊆ s ⁻¹' φ.source := inter_subset_right
    refine ⟨φ, g1wLiftChart hs φ hV'φ hV'o hinj', s '' V', hφ, isChart_g1wLiftChart P hs hφ _ _ _,
      hs.isOpenMap _ hV'o, ⟨y, ⟨hy, hyφ⟩, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw.1, rfl⟩, hV'φ hw⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [descInv_apply hinj hw.1]
      exact hw
    · change IsScSmoothRetractMap φ.model.E φ.model.C (φ '' (s '' V')) φ.model.E φ.model.C
        (φ '' (s '' V')) _
      refine (isScSmoothRetractMap_id _).congr ?_
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      change φ (s w) = φ (s (descInv s V (φ.symm (φ (s w)))))
      rw [φ.symm_apply_apply (hV'φ hw), descInv_apply hinj hw.1]

/-- **`s : Y → X` is a local sc-diffeomorphism** for the pulled back structure. -/
theorem isLocalScDiffeo_g1wLift (hs : IsLocalHomeomorph s) :
    (g1wLift P hs).IsLocalScDiffeo P s := fun y => by
  have : Nonempty Y := ⟨y⟩
  obtain ⟨V, hVo, hy, hinj⟩ := g1w_locInj hs y
  exact ⟨V, s '' V, _, hy, isScDiffeoOn_g1wLift P hs hVo hinj⟩

section Into

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {S : MPolyfold Z}

/-- **Maps into the pull-back**: `g` is sc-smooth on the open set `U` iff it is continuous on `U`
and `s ∘ g` is sc-smooth on `U`. -/
theorem isScSmoothOn_into_g1wLift_iff (hs : IsLocalHomeomorph s) {g : Z → Y} {U : Set Z} :
    S.IsScSmoothOn (g1wLift P hs) g U ↔ ContinuousOn g U ∧ S.IsScSmoothOn P (s ∘ g) U := by
  refine ⟨fun h => ⟨h.continuousOn, IsScSmoothOn.comp (isLocalScDiffeo_g1wLift P hs).isScSmoothMap
    h (mapsTo_univ _ _)⟩, fun ⟨hc, h⟩ => IsScSmoothOn.of_locally h.isOpen fun z hz => ?_⟩
  have : Nonempty Y := ⟨g z⟩
  obtain ⟨V, hVo, hy, hinj⟩ := g1w_locInj hs (g z)
  have hU' : IsOpen (U ∩ g ⁻¹' V) := hc.isOpen_inter_preimage h.isOpen hVo
  refine ⟨_, hU', ⟨hz, hy⟩, inter_subset_left, ?_⟩
  exact (IsScSmoothOn.comp (isScDiffeoOn_g1wLift P hs hVo hinj).isScSmoothOn_inv
    (h.mono hU' inter_subset_left) fun w hw => ⟨g w, hw.2, rfl⟩).congr fun w hw =>
      descInv_apply hinj hw.2

theorem isScSmoothMap_into_g1wLift (hs : IsLocalHomeomorph s) {g : Z → Y} (hc : Continuous g)
    (h : S.IsScSmoothMap P (s ∘ g)) : S.IsScSmoothMap (g1wLift P hs) g :=
  (isScSmoothOn_into_g1wLift_iff P hs).2 ⟨hc.continuousOn, h⟩

end Into

end GWMemoir

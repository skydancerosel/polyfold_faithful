import SFT.Orbit.OrbitManifold
import SFT.Orbit.SmoothRetract
import SFT.Orbit.FiniteProduct

/-!
# The M-polyfold `Y(ℝ × Q, γ̄)`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.28 (= 3.67); blueprint 13.4.

* `exists_ambientRetraction`: a smooth `ℛ : ℝᴺ → ℝᴺ` and an open `O₁ ⊇ φ(Q)` with `ℛ(O₁) ⊆ φ(Q)` and `ℛ = id` on `φ(Q)`.
* **`isSubMPolyfold_valSet_range`**: `Σ_φ ⊆ Y(ℝ × ℝᴺ, φ_*γ̄)` is a sub-M-polyfold; the retraction is `ℛ̃_*` on the open set of the elements with
  values in `ℝ × O₁` (`isOpen_valSet`).  **`valSet_range_spec`**: `r̄` is submersive on `Σ_φ`, `Σ_φ` is tame, and its degeneracy index is that of
  `Y(ℝ × ℝᴺ)`.
* The topology of `YQ D o` and **`yqPolyfold D o`**, defined with one chosen proper embedding and the standard cut-off function.
* **`isScDiffeoOn_embQ`**: for *every* proper embedding `φ` and *every* cut-off function `embQ` is an sc-diffeomorphism onto `Σ_φ`;
  `isEmbedding_embQ`; **`yqPolyfold_unique`**.  So the structure does not depend on the choices.
* `isScSmoothOn_into_yq_iff`: a map into `Y(ℝ × Q)` is sc-smooth iff its composition with `embQ` is.
* `isScSmoothMap_mapQ`, `isScSmoothMap_rQ`, `isScSmoothMap_aDecQ`, `isScSmoothMap_coord_aQ`, **`isSubmersive_rQ`**, **`yqPolyfold_isTame`**,
  **`yqPolyfold_degIndex`**, `isScSmoothMap_vadd_yq`, `isScSmoothMap_smul_yq`.
* `range_nodeQ`, `isSubMPolyfold_nodeQ`, `isOpen_range_gluedQ`, `dense_range_gluedQ`: the sets `r = 0` and `r > 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace E' Q']
  {N M : ℕ} {D : DiskPair} {o : WeightedOrbit 𝓘(ℝ, E) Q} {o' : WeightedOrbit 𝓘(ℝ, E') Q'}
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ Q']

/-! ## 1. `Σ_φ` is a sub-M-polyfold -/

section Sub

variable {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {β : ℝ → ℝ} (hβ : IsCutoff β)

variable (o) in
/-- **The retraction of a neighbourhood of `φ(Q)`**, as a map of `(ℝᴺ, φ_*γ̄)`. -/
theorem exists_ambientRetraction : ∃ (F : OrbitMap (o.emb hφ) (o.emb hφ)) (O₁ : Set (RN N)), IsOpen O₁ ∧ range φ ⊆ O₁ ∧
    (∀ x ∈ range φ, F.f x = x) ∧ MapsTo F.f O₁ (range φ) := by
  obtain ⟨ℛ, O₁, h1, h2, h3, h4, h5⟩ := exists_contDiff_retraction hφ
  refine ⟨⟨ℛ, h1, rfl, rfl, rfl, ?_⟩, O₁, h2, h3, ?_, h5⟩
  · obtain ⟨γ, h⟩ := o.nonempty_cls
    exact ⟨φ ∘ γ, o.mem_emb hφ h, by rw [show ℛ ∘ φ ∘ γ = φ ∘ γ from funext fun t => h4 _]; exact o.mem_emb hφ h⟩
  · rintro _ ⟨x, rfl⟩; exact h4 x

lemma exists_loop_emb : ∃ γ₀ ∈ (o.emb hφ).cls, range γ₀ ⊆ range φ := by
  obtain ⟨γ, h⟩ := o.nonempty_cls
  exact ⟨φ ∘ γ, o.mem_emb hφ h, range_comp_subset_range _ _⟩

lemma isOpen_valSet_emb {O₁ : Set (RN N)} (h2 : IsOpen O₁) (h3 : range φ ⊆ O₁) : IsOpen (valSet (D := D) (o := o.emb hφ) hβ O₁) := by
  obtain ⟨γ₀, h, h'⟩ := exists_loop_emb (o := o) hφ
  exact isOpen_valSet hβ h h2 (h'.trans h3)

variable (D o) in
/-- **`Σ_φ` is a sub-M-polyfold of `Y(ℝ × ℝᴺ, φ_*γ̄)`** (Theorem 3.28). -/
theorem isSubMPolyfold_valSet_range : (yPolyfold D (o.emb hφ) hβ).IsSubMPolyfold (valSet hβ (range φ)) := by
  obtain ⟨F, O₁, h2, h3, h4, h5⟩ := exists_ambientRetraction o hφ
  exact isSubMPolyfold_of_retraction (isOpen_valSet_emb hφ hβ h2 h3)
    ((F.isScSmoothMap_mapYD hβ).mono (isOpen_valSet_emb hφ hβ h2 h3) (subset_univ _))
    (fun _ hy => mapYD_mem_valSet hβ F h5 hy) (valSet_mono hβ h3) fun _ hy => mapYD_eq_self hβ F h4 hy

instance (S : Set (YD D (o.emb hφ) hβ)) : ParacompactSpace S := paracompactSpace_of_metrizableSpace _

instance (S : Set (YD D (o.emb hφ) hβ)) : ParacompactSpace (S × Ico (0 : ℝ) 1) := paracompactSpace_of_metrizableSpace _

/-- **`r̄` is submersive on `Σ_φ`, `Σ_φ` is tame, and the degeneracy index is that of `Y(ℝ × ℝᴺ)`.** -/
theorem valSet_range_spec : IsSubmersive (subPolyfold (isSubMPolyfold_valSet_range D o hφ hβ)) icoPolyfold (fun a => rBarY hβ a.1) ∧
    (subPolyfold (isSubMPolyfold_valSet_range D o hφ hβ)).IsTame ∧
    ∀ a : valSet hβ (range φ), (subPolyfold (isSubMPolyfold_valSet_range D o hφ hβ)).degIndex a =
      (yPolyfold D (o.emb hφ) hβ).degIndex a.1 := by
  obtain ⟨F, O₁, h2, h3, h4, h5⟩ := exists_ambientRetraction o hφ
  obtain ⟨γ₀, h, h'⟩ := exists_loop_emb (o := o) hφ
  exact retract_of_isSubmersive (isOpen_valSet_emb hφ hβ h2 h3)
    ((F.isScSmoothMap_mapYD hβ).mono (isOpen_valSet_emb hφ hβ h2 h3) (subset_univ _))
    (fun _ hy => mapYD_mem_valSet hβ F h5 hy) (valSet_mono hβ h3) (fun _ hy => mapYD_eq_self hβ F h4 hy)
    (isSubMPolyfold_valSet_range D o hφ hβ) (yPolyfold_isTame hβ) icoPolyfold_isTame (isSubmersive_rBarY hβ)
    (fun y => by rw [icoPolyfold_degIndex, yPolyfold_degIndex]) (fun y _ => F.rBarY_mapYD hβ y) (exists_mem_valSet hβ h h')

end Sub

/-! ## 2. The structure -/

section Structure

/-- The bijection of `Y(ℝ × Q)` with `Σ_φ`. -/
def embQEquiv {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    YQ D o ≃ valSet (D := D) (o := o.emb hφ) hβ (range φ) :=
  Equiv.ofBijective (fun y => ⟨embQ hφ hβ y, embQ_mem hφ hβ y⟩) ⟨fun _ _ h => embQ_injective hφ hβ (congrArg Subtype.val h), fun a => by
    obtain ⟨y, hy⟩ := (range_embQ hφ hβ).symm.subset a.2
    exact ⟨y, Subtype.ext hy⟩⟩

lemma embQ_symm {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {β : ℝ → ℝ} (hβ : IsCutoff β)
    (a : valSet (D := D) (o := o.emb hφ) hβ (range φ)) : embQ hφ hβ ((embQEquiv hφ hβ).symm a) = a.1 :=
  congrArg Subtype.val ((embQEquiv hφ hβ).apply_symm_apply a)

variable [hQ : HasProperEmbedding E Q] [hQ' : HasProperEmbedding E' Q']

variable (E Q) in
/-- The chosen proper embedding. -/
def chosenEmb : Q → RN (HasProperEmbedding.exists_emb (E := E) (Q := Q)).choose :=
  (HasProperEmbedding.exists_emb (E := E) (Q := Q)).choose_spec.choose

variable (E Q) in
lemma chosenEmb_spec : IsProperEmbedding E (chosenEmb E Q) := (HasProperEmbedding.exists_emb (E := E) (Q := Q)).choose_spec.choose_spec

/-- The topology of `Y(ℝ × Q)`, induced by the chosen embedding; see `isEmbedding_embQ`. -/
instance yqTopology : TopologicalSpace (YQ D o) :=
  .induced (embQ (chosenEmb_spec E Q) isCutoff_stdCutoff) inferInstance

private lemma isEmbedding_chosen : IsEmbedding (embQ (D := D) (o := o) (chosenEmb_spec E Q) isCutoff_stdCutoff) :=
  ⟨⟨rfl⟩, embQ_injective _ _⟩

instance : TopologicalSpace.MetrizableSpace (YQ D o) := isEmbedding_chosen.metrizableSpace

instance : ParacompactSpace (YQ D o) := paracompactSpace_of_metrizableSpace _

/-- The chosen homeomorphism onto `Σ_φ`. -/
private def chosenHomeo : YQ D o ≃ₜ valSet (D := D) (o := o.emb (chosenEmb_spec E Q)) isCutoff_stdCutoff (range (chosenEmb E Q)) :=
  (embQEquiv (chosenEmb_spec E Q) isCutoff_stdCutoff).toHomeomorphOfIsInducing
    (IsInducing.of_comp (isEmbedding_chosen.continuous.subtype_mk _) continuous_subtype_val isEmbedding_chosen.isInducing)

variable (D o) in
/-- **The M-polyfold `Y_D(ℝ × Q, γ̄)`** (Theorem 3.28). -/
def yqPolyfold : MPolyfold (YQ D o) :=
  ofHomeomorph (subPolyfold (isSubMPolyfold_valSet_range D o (chosenEmb_spec E Q) isCutoff_stdCutoff)) chosenHomeo.symm

private lemma isScSmoothMap_chosen : (yqPolyfold D o).IsScSmoothMap (yPolyfold D _ isCutoff_stdCutoff)
    (embQ (chosenEmb_spec E Q) isCutoff_stdCutoff) := by
  have h1 : (yqPolyfold D o).IsScSmoothMap (subPolyfold (isSubMPolyfold_valSet_range D o (chosenEmb_spec E Q) isCutoff_stdCutoff))
      chosenHomeo := isScSmoothMap_ofHomeomorph_symm _ chosenHomeo.symm
  have h2 : (yqPolyfold D o).IsScSmoothMap (yPolyfold D _ isCutoff_stdCutoff) (fun y => (chosenHomeo y).1) :=
    IsScSmoothOn.comp (subPolyfold_inclusion_isScSmooth
      (isSubMPolyfold_valSet_range D o (chosenEmb_spec E Q) isCutoff_stdCutoff)) h1 (mapsTo_univ _ _)
  exact h2

section Into

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {U : Set X} {g : X → YQ D o}

private lemma into_chosen (h : P.IsScSmoothOn (yPolyfold D _ isCutoff_stdCutoff)
    (fun x => embQ (chosenEmb_spec E Q) isCutoff_stdCutoff (g x)) U) : P.IsScSmoothOn (yqPolyfold D o) g U := by
  have h1 : P.IsScSmoothOn (subPolyfold (isSubMPolyfold_valSet_range D o (chosenEmb_spec E Q) isCutoff_stdCutoff))
      (fun x => chosenHomeo (g x)) U := isScSmoothOn_subPolyfold_of_val _ h
  exact (IsScSmoothOn.comp (isScSmoothMap_ofHomeomorph _ chosenHomeo.symm) h1 (mapsTo_univ _ _)).congr
    fun x _ => chosenHomeo.symm_apply_apply (g x)

variable {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **`embQ` is sc-smooth**, for every proper embedding and every cut-off function. -/
theorem isScSmoothMap_embQ : (yqPolyfold D o).IsScSmoothMap (yPolyfold D (o.emb hφ) hβ) (embQ hφ hβ) := by
  have h1 := IsScSmoothOn.comp (((PwMap.id o).ext (chosenEmb_spec E Q) hφ).isScSmoothMap_mapYD (D := D) isCutoff_stdCutoff)
    isScSmoothMap_chosen (mapsTo_univ _ _)
  refine (IsScSmoothOn.comp (isScSmoothMap_cutoffChange isCutoff_stdCutoff hβ) h1 (mapsTo_univ _ _)).congr fun y _ => ?_
  change cutoffChange isCutoff_stdCutoff hβ (((PwMap.id o).ext (chosenEmb_spec E Q) hφ).mapYD D isCutoff_stdCutoff
    (embQ (chosenEmb_spec E Q) isCutoff_stdCutoff y)) = _
  rw [embQ_change, cutoffChange_embQ]

/-- **Maps into `Y(ℝ × Q)`**: `g` is sc-smooth iff `(Id × φ) ∘ g` is. -/
theorem isScSmoothOn_into_yq_iff : P.IsScSmoothOn (yqPolyfold D o) g U ↔
    P.IsScSmoothOn (yPolyfold D (o.emb hφ) hβ) (fun x => embQ hφ hβ (g x)) U := by
  refine ⟨fun h => IsScSmoothOn.comp (isScSmoothMap_embQ hφ hβ) h (mapsTo_univ _ _), fun h => into_chosen ?_⟩
  have h1 := IsScSmoothOn.comp (isScSmoothMap_cutoffChange hβ isCutoff_stdCutoff) h (mapsTo_univ _ _)
  refine (IsScSmoothOn.comp (((PwMap.id o).ext hφ (chosenEmb_spec E Q)).isScSmoothMap_mapYD (D := D) isCutoff_stdCutoff) h1
    (mapsTo_univ _ _)).congr fun x _ => ?_
  change ((PwMap.id o).ext hφ (chosenEmb_spec E Q)).mapYD D isCutoff_stdCutoff (cutoffChange hβ isCutoff_stdCutoff
    (embQ hφ hβ (g x))) = _
  rw [cutoffChange_embQ, embQ_change]

end Into

variable {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The structure does not depend on the proper embedding and the cut-off function**: `(Id × φ)_* : Y(ℝ × Q, γ̄) → Σ_φ` is an
sc-diffeomorphism for all `φ` and `β`. -/
theorem isScDiffeoOn_embQ : (yqPolyfold D o).IsScDiffeoOn (subPolyfold (isSubMPolyfold_valSet_range D o hφ hβ))
    (embQEquiv hφ hβ) (embQEquiv hφ hβ).symm univ univ where
  isScSmoothOn := isScSmoothOn_subPolyfold_of_val _ (isScSmoothMap_embQ hφ hβ)
  isScSmoothOn_inv := (isScSmoothOn_into_yq_iff hφ hβ).2
    ((subPolyfold_inclusion_isScSmooth (isSubMPolyfold_valSet_range D o hφ hβ)).congr fun a _ => (embQ_symm hφ hβ a).symm)
  mapsTo := mapsTo_univ _ _
  mapsTo_inv := mapsTo_univ _ _
  left_inv := fun y _ => (embQEquiv hφ hβ).symm_apply_apply y
  right_inv := fun a _ => (embQEquiv hφ hβ).apply_symm_apply a

/-- `embQ` is a homeomorphism onto its image, for all `φ` and `β`. -/
theorem isEmbedding_embQ : IsEmbedding (embQ (D := D) (o := o) hφ hβ) := by
  have h := isScDiffeoOn_embQ (D := D) (o := o) hφ hβ
  let e : YQ D o ≃ₜ valSet (D := D) (o := o.emb hφ) hβ (range φ) :=
    ⟨embQEquiv hφ hβ, continuousOn_univ.1 h.isScSmoothOn.continuousOn, continuousOn_univ.1 h.isScSmoothOn_inv.continuousOn⟩
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

/-- **Uniqueness**: a structure on `Y(ℝ × Q)` for which `(Id × φ)_* : Y(ℝ × Q) → Σ_φ` is an sc-diffeomorphism, for one `φ` and one `β`, is
`yqPolyfold`. -/
theorem yqPolyfold_unique {R : MPolyfold (YQ D o)} (h : R.IsScDiffeoOn (subPolyfold (isSubMPolyfold_valSet_range D o hφ hβ))
    (embQEquiv hφ hβ) (embQEquiv hφ hβ).symm univ univ) : (yqPolyfold D o).atlas.Equiv R.atlas := by
  have h' := isScDiffeoOn_embQ (D := D) (o := o) hφ hβ
  refine atlas_equiv_of_isScSmoothMap_id ?_ ?_
  · exact (IsScSmoothOn.comp h.isScSmoothOn_inv h'.isScSmoothOn (mapsTo_univ _ _)).congr
      fun y _ => (embQEquiv hφ hβ).symm_apply_apply y
  · exact (IsScSmoothOn.comp h'.isScSmoothOn_inv h.isScSmoothOn (mapsTo_univ _ _)).congr
      fun y _ => (embQEquiv hφ hβ).symm_apply_apply y

/-! ## 3. Properties -/

/-- **A morphism `h : (Q, γ̄) → (Q', γ̄')` induces an sc-smooth map** (Theorem 3.28). -/
theorem isScSmoothMap_mapQ (F : PwMap o o') : (yqPolyfold D o).IsScSmoothMap (yqPolyfold D o') F.mapQ := by
  refine (isScSmoothOn_into_yq_iff (chosenEmb_spec E' Q') isCutoff_stdCutoff).2 ?_
  exact (IsScSmoothOn.comp ((F.ext (chosenEmb_spec E Q) (chosenEmb_spec E' Q')).isScSmoothMap_mapYD isCutoff_stdCutoff)
    (isScSmoothMap_embQ (chosenEmb_spec E Q) isCutoff_stdCutoff) (mapsTo_univ _ _)).congr
      fun y _ => (F.embQ_mapQ (chosenEmb_spec E Q) (chosenEmb_spec E' Q') isCutoff_stdCutoff y).symm

private lemma of_yd {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {f : YQ D o → X}
    {f' : YD D (o.emb (chosenEmb_spec E Q)) isCutoff_stdCutoff → X} (h : (yPolyfold D _ isCutoff_stdCutoff).IsScSmoothMap P f')
    (e : ∀ y, f' (embQ (chosenEmb_spec E Q) isCutoff_stdCutoff y) = f y) : (yqPolyfold D o).IsScSmoothMap P f :=
  (IsScSmoothOn.comp h isScSmoothMap_chosen (mapsTo_univ _ _)).congr fun y _ => e y

/-- `r̄` is sc-smooth. -/
theorem isScSmoothMap_rQ : (yqPolyfold D o).IsScSmoothMap icoPolyfold rQ := of_yd (isScSmoothMap_rBarY _) (rBarY_embQ _ _)

/-- `ā_d` is sc-smooth. -/
theorem isScSmoothMap_aDecQ : (yqPolyfold D o).IsScSmoothMap (decPolyfold D) aDecQ := of_yd (isScSmoothMap_aDecY _) (aDecY_embQ _ _)

/-- `ā` is sc-smooth, in the coordinates of `𝔹_D`. -/
theorem isScSmoothMap_coord_aQ (x₀ : D.X.Dec) (y₀ : D.Y.Dec) :
    (yqPolyfold D o).IsScSmoothMap (scPolyfold (ScBanach.const ℂ)) fun y => GluePar.coord x₀ y₀ (aQ y) :=
  of_yd (isScSmoothMap_coord_aBarY _ x₀ y₀) fun y => by rw [aBarY_embQ]

theorem mk_aDecQ (y : YQ D o) : GluePar.mk (aDecQ y).1 (aDecQ y).2 = aQ y := by
  rw [← aDecY_embQ (chosenEmb_spec E Q) isCutoff_stdCutoff, mk_aDecY, aBarY_embQ]

private lemma isLocalScDiffeo_embQ : (yqPolyfold D o).IsLocalScDiffeo (subPolyfold (isSubMPolyfold_valSet_range D o hφ hβ))
    (embQEquiv hφ hβ) := fun y => ⟨univ, univ, _, mem_univ y, isScDiffeoOn_embQ hφ hβ⟩

instance : ParacompactSpace (YQ D o × Ico (0 : ℝ) 1) := paracompactSpace_of_metrizableSpace _

/-- **`r̄ : Y(ℝ × Q, γ̄) → [0,1)` is submersive** (Theorem 3.67). -/
theorem isSubmersive_rQ : IsSubmersive (yqPolyfold D o) icoPolyfold rQ := by
  have h1 := (valSet_range_spec (D := D) (o := o) (chosenEmb_spec E Q) isCutoff_stdCutoff).1
  have h2 := h1.comp_isLocalScDiffeo (isLocalScDiffeo_embQ (chosenEmb_spec E Q) isCutoff_stdCutoff) fun s => by
    obtain ⟨a, ha⟩ := h1.surjective s
    refine ⟨(embQEquiv _ _).symm a, ?_⟩
    change rBarY isCutoff_stdCutoff (embQEquiv (chosenEmb_spec E Q) isCutoff_stdCutoff ((embQEquiv _ _).symm a)).1 = s
    rw [Equiv.apply_symm_apply]; exact ha
  have e : (fun a : valSet isCutoff_stdCutoff (range (chosenEmb E Q)) => rBarY isCutoff_stdCutoff a.1) ∘
      (embQEquiv (D := D) (o := o) (chosenEmb_spec E Q) isCutoff_stdCutoff) = rQ := funext fun y => rBarY_embQ _ _ y
  rw [← e]; exact h2

/-- **`Y(ℝ × Q, γ̄)` is tame.** -/
theorem yqPolyfold_isTame : (yqPolyfold D o).IsTame :=
  IsLocalScDiffeo.isTame (isLocalScDiffeo_embQ (chosenEmb_spec E Q) isCutoff_stdCutoff) (valSet_range_spec _ _).2.1

/-- **The degeneracy index**: `1` if `r = 0`, and `0` otherwise. -/
theorem yqPolyfold_degIndex (y : YQ D o) : (yqPolyfold D o).degIndex y = if (rQ y : ℝ) = 0 then 1 else 0 := by
  rw [← IsLocalScDiffeo.degIndex_eq (isLocalScDiffeo_embQ (chosenEmb_spec E Q) isCutoff_stdCutoff) y, (valSet_range_spec _ _).2.2,
    yPolyfold_degIndex]
  change (if (rBarY isCutoff_stdCutoff (embQ (chosenEmb_spec E Q) isCutoff_stdCutoff y) : ℝ) = 0 then 1 else 0) = _
  rw [rBarY_embQ]

instance : ParacompactSpace (ℝ × YQ D o) := paracompactSpace_of_metrizableSpace _

/-- **The action of `ℝ` on `Y(ℝ × Q)` is sc-smooth.** -/
theorem isScSmoothMap_vadd_yq : (realPolyfold.prod (yqPolyfold D o)).IsScSmoothMap (yqPolyfold D o)
    (fun x : ℝ × YQ D o => x.1 +ᵥ x.2) := by
  refine (isScSmoothOn_into_yq_iff (chosenEmb_spec E Q) isCutoff_stdCutoff).2 ?_
  have h1 := (isScSmoothMap_fst realPolyfold (yqPolyfold D o)).prodMk
    (IsScSmoothOn.comp isScSmoothMap_chosen (isScSmoothMap_snd realPolyfold (yqPolyfold D o)) (mapsTo_univ _ _))
  exact (IsScSmoothOn.comp (isScSmoothMap_vadd_yd isCutoff_stdCutoff) h1 (mapsTo_univ _ _)).congr
    fun x _ => (embQ_vadd _ _ x.1 x.2).symm

instance : ParacompactSpace (D.Aut × YQ D o) := (autPolyfold D).paracompactSpace_prod (yqPolyfold D o)

/-- **The action of the automorphism group of the disk pair on `Y(ℝ × Q)` is sc-smooth.** -/
theorem isScSmoothMap_smul_yq : ((autPolyfold D).prod (yqPolyfold D o)).IsScSmoothMap (yqPolyfold D o)
    (fun x : D.Aut × YQ D o => x.1 • x.2) := by
  refine (isScSmoothOn_into_yq_iff (chosenEmb_spec E Q) isCutoff_stdCutoff).2 ?_
  have h1 := (isScSmoothMap_fst (autPolyfold D) (yqPolyfold D o)).prodMk
    (IsScSmoothOn.comp isScSmoothMap_chosen (isScSmoothMap_snd (autPolyfold D) (yqPolyfold D o)) (mapsTo_univ _ _))
  exact (IsScSmoothOn.comp (isScSmoothMap_smul_yd isCutoff_stdCutoff) h1 (mapsTo_univ _ _)).congr
    fun x _ => (embQ_smul _ _ x.1 x.2).symm

/-! ## 4. The sets `r = 0` and `r > 0` -/

/-- The points `(0, u)` are the points with `r = 0`. -/
theorem range_nodeQ : range (YQ.node (D := D) (o := o)) = {y | (rQ y : ℝ) = 0} := by
  ext y
  induction y using YQ.ind with
  | h0 u => exact ⟨fun _ => rfl, fun _ => ⟨u, rfl⟩⟩
  | h1 z => exact ⟨fun ⟨_, h⟩ => absurd h Sum.inl_ne_inr, fun h => absurd h z.1.2.1.ne'⟩

/-- The points `(r, (a, w))` are the points with `r > 0`. -/
theorem range_gluedQ : range (YQ.glued (D := D) (o := o)) = {y | 0 < (rQ y : ℝ)} := by
  ext y
  induction y using YQ.ind with
  | h0 u => exact ⟨fun ⟨_, h⟩ => absurd h Sum.inr_ne_inl, fun h => absurd (show (0 : ℝ) < 0 from h) (lt_irrefl _)⟩
  | h1 z => exact ⟨fun _ => z.1.2.1, fun _ => ⟨z, rfl⟩⟩

private lemma continuous_rQ : Continuous (rQ (D := D) (o := o)) := continuousOn_univ.1 isScSmoothMap_rQ.continuousOn

theorem isClosed_range_nodeQ : IsClosed (range (YQ.node (D := D) (o := o))) := by
  rw [range_nodeQ]; exact isClosed_eq (continuous_subtype_val.comp continuous_rQ) continuous_const

theorem isOpen_range_gluedQ : IsOpen (range (YQ.glued (D := D) (o := o))) := by
  rw [range_gluedQ]; exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_rQ)

/-- **The points with `r > 0` are dense.** -/
theorem dense_range_gluedQ : Dense (range (YQ.glued (D := D) (o := o))) := by
  have hφ₀ := chosenEmb_spec E Q
  obtain ⟨F, O₁, h2, h3, h4, h5⟩ := exists_ambientRetraction o hφ₀
  have hβ₀ := isCutoff_stdCutoff
  intro y
  refine (isEmbedding_embQ (D := D) (o := o) hφ₀ hβ₀).isInducing.closure_eq_preimage_closure_image _ |>.symm.subset ?_
  change embQ hφ₀ hβ₀ y ∈ closure _
  have hy := embQ_mem hφ₀ hβ₀ y
  have hc : Continuous (F.mapYD D hβ₀) := continuousOn_univ.1 (F.isScSmoothMap_mapYD hβ₀).continuousOn
  have h6 : embQ hφ₀ hβ₀ y ∈ closure (valSet hβ₀ O₁ ∩ range (YD.glued hβ₀)) :=
    (denseRange_glued (D := D) (o := o.emb hφ₀) hβ₀).open_subset_closure_inter (isOpen_valSet_emb hφ₀ hβ₀ h2 h3) (valSet_mono hβ₀ h3 hy)
  have h7 := map_mem_closure hc h6 (t := embQ hφ₀ hβ₀ '' range (YQ.glued (D := D) (o := o))) ?_
  · rwa [mapYD_eq_self hβ₀ F h4 hy] at h7
  · rintro _ ⟨h8, z, rfl⟩
    obtain ⟨y', hy'⟩ := (range_embQ (D := D) (o := o) hφ₀ hβ₀).symm.subset (mapYD_mem_valSet hβ₀ F h5 h8)
    refine ⟨y', ?_, hy'⟩
    rw [range_gluedQ]
    change 0 < (rQ y' : ℝ)
    rw [← rBarY_embQ hφ₀ hβ₀, hy', F.rBarY_mapYD]
    exact z.1.2.1

/-- **The set `r = 0` is a sub-M-polyfold** of `Y(ℝ × Q, γ̄)`. -/
theorem isSubMPolyfold_nodeQ : (yqPolyfold D o).IsSubMPolyfold (range (YQ.node (D := D) (o := o))) := by
  have hφ₀ := chosenEmb_spec E Q
  obtain ⟨F, O₁, h2, h3, h4, h5⟩ := exists_ambientRetraction o hφ₀
  have hβ₀ := isCutoff_stdCutoff
  obtain ⟨γ₀, hγ₀⟩ := (o.emb hφ₀).nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := (o.emb hφ₀).toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  let g : YQ D o → YD D (o.emb hφ₀) hβ₀ := fun y => YD.node hβ₀ (corK hβ₀ hγ₀ A (embQ hφ₀ hβ₀ y)).2
  have hW : IsOpen (embQ (D := D) (o := o) hφ₀ hβ₀ ⁻¹' wSet hβ₀ hγ₀ A) := (isOpen_wSet hβ₀ hγ₀ A).preimage (isEmbedding_embQ hφ₀ hβ₀).continuous
  have hg : (yqPolyfold D o).IsScSmoothOn (yPolyfold D (o.emb hφ₀) hβ₀) g (embQ hφ₀ hβ₀ ⁻¹' wSet hβ₀ hγ₀ A) :=
    IsScSmoothOn.comp (isScSmoothMap_node hβ₀) (IsScSmoothOn.comp (isScSmoothMap_snd icoPolyfold (zdPolyfold D (o.emb hφ₀)))
      (IsScSmoothOn.comp (isScSmoothOn_corK hβ₀ hγ₀ A) ((isScSmoothMap_embQ hφ₀ hβ₀).mono hW (subset_univ _)) fun _ h => h)
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hV : IsOpen (embQ (D := D) (o := o) hφ₀ hβ₀ ⁻¹' wSet hβ₀ hγ₀ A ∩ g ⁻¹' valSet hβ₀ O₁) :=
    hg.continuousOn.isOpen_inter_preimage hW (isOpen_valSet_emb hφ₀ hβ₀ h2 h3)
  have key : ∀ y ∈ g ⁻¹' valSet hβ₀ O₁, ∃ u : ZQ D o, embQ hφ₀ hβ₀ (YQ.node u) = F.mapYD D hβ₀ (g y) := fun y hy => by
    obtain ⟨y', hy'⟩ := (range_embQ (D := D) (o := o) hφ₀ hβ₀).symm.subset (mapYD_mem_valSet hβ₀ F h5 (show g y ∈ valSet hβ₀ O₁ from hy))
    induction y' using YQ.ind with
    | h0 u => exact ⟨u, hy'⟩
    | h1 z => exact absurd hy'.symm (YD.node_ne_glued hβ₀ _ _)
  classical
  let r : YQ D o → YQ D o := fun y => if h : y ∈ g ⁻¹' valSet hβ₀ O₁ then YQ.node (key y h).choose else y
  have hr : ∀ y ∈ g ⁻¹' valSet hβ₀ O₁, embQ hφ₀ hβ₀ (r y) = F.mapYD D hβ₀ (g y) := fun y h => by
    simp only [r, dif_pos h]; exact (key y h).choose_spec
  have hn : ∀ u : ZQ D o, YQ.node u ∈ embQ (D := D) (o := o) hφ₀ hβ₀ ⁻¹' wSet hβ₀ hγ₀ A ∩ g ⁻¹' valSet hβ₀ O₁ := fun u =>
    ⟨node_mem_wSet hβ₀ hγ₀ A _, valSet_mono hβ₀ h3 (embQ_mem hφ₀ hβ₀ (YQ.node u))⟩
  refine isSubMPolyfold_of_retraction (ρ := r) hV ?_ ?_ ?_ ?_
  · refine (isScSmoothOn_into_yq_iff hφ₀ hβ₀).2 ?_
    exact (IsScSmoothOn.comp (F.isScSmoothMap_mapYD hβ₀) (hg.mono hV inter_subset_left) (mapsTo_univ _ _)).congr
      fun y hy => (hr y hy.2).symm
  · intro y hy
    simp only [r, dif_pos hy.2]; exact ⟨_, rfl⟩
  · rintro _ ⟨u, rfl⟩; exact hn u
  · rintro _ ⟨u, rfl⟩
    exact embQ_injective hφ₀ hβ₀ ((hr _ (hn u).2).trans (mapYD_eq_self hβ₀ F h4 (embQ_mem hφ₀ hβ₀ (YQ.node u))))

end Structure

end SFT

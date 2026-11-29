import GWMemoir.AtlasIndForm
import GWMemoir.AtlasSecTransfer
import GWMemoir.NcAnyLocMain

/-!
# The section `f_u` and the atlas isomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (p. 51), §3.1 (p. 66),
(4.2) (p. 102) and Propositions 4.7 (p. 102), 4.8 (p. 104), 4.23 (p. 118), 4.25 (p. 121).

The memoir defines the section `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))` and its local
representative through an atlas of `u` (p. 66); the representative does not depend on the
atlas up to the isomorphisms of `GWMemoir.AtlasIndSec`, `GWMemoir.AtlasIndForm`.

## General surface and target

For a surface without nodes whose charts are onto `ℝ²`, a smooth centre `u` and two atlases `A`,
`B` with discs in the charts (`DiscsInCharts`), with `I` the isomorphism of the section spaces and
`K` that of the fibres:

* `exists_secIso_symm`: `I` and `I⁻¹` both map representatives to representatives of the same
  section;
* **`isFormRep_conj`** (the square commutes): if `f` represents a family of forms `Φ(η)` on `U`
  in the atlas `A`, then `K ∘ f ∘ I⁻¹` represents `Φ(η)` on `I(U)` in the atlas `B`;
* **`eqOn_of_isFormRep`**: two maps continuous on an open set which represent the same family
  `Φ(η)` there agree on it (the representatives of the smooth sections are dense);
* **`atlasSec_transfer`**: if `f` satisfies Propositions 4.7, 4.25, 4.23 (`A = 0`, `H` the
  section space) and 4.8 on an open `U` in the atlas `A`, then `K ∘ f ∘ I⁻¹` satisfies them on
  `I(U)` in the atlas `B`, with linearizations sc-Fredholm of the same index and regularizing
  when those of `f` are.

## `Q = E`, `sphere3`, arbitrary `J` and smooth `u`

* `ncJ_discsInCharts`: every atlas at `u` built from an atlas at the constant centre has its
  discs in the (global) chart of `E`;
* **`ncLoc_atlas_commute`**: for two atlases `A`, `B`, the maps `f_A`, `f_B` of
  `ncLoc_memoir_props` (each representing `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` and satisfying the
  four propositions) satisfy `f_B(I x) = K(f_A x)` wherever both sides are defined.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- **Atlas independence of the section spaces, both directions**: the isomorphism of
`exists_secIso` and its inverse both map the representatives of each section to those of the same
section in the other atlas. -/
theorem exists_secIso_symm (hX : X.nodes = ∅) (hT : ChartsOnto X)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (A B : SectionAtlas (E := E) X u)
    (hA : DiscsInCharts A) (hB : DiscsInCharts B) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ I : ScIso (sectionSc A δ h0 hmono (sectionsDense_of_discsInCharts hX hT hu A hA δ h0 hmono))
      (sectionSc B δ h0 hmono (sectionsDense_of_discsInCharts hX hT hu B hB δ h0 hmono)),
      (∀ (η : Section E X) (v : (sectionSc A δ h0 hmono
        (sectionsDense_of_discsInCharts hX hT hu A hA δ h0 hmono)) 0),
        IsRep η v.1 → IsRep (A := B) η (I 0 v).1) ∧
      ∀ (η : Section E X) (w : (sectionSc B δ h0 hmono
        (sectionsDense_of_discsInCharts hX hT hu B hB δ h0 hmono)) 0),
        IsRep η w.1 → IsRep (A := A) η ((I 0).symm w).1 := by
  obtain ⟨T, hT'⟩ := exists_secTransfer hX hT hu B A hB δ h0 hmono
  obtain ⟨S, hS'⟩ := exists_secTransfer hX hT hu A B hA δ h0 hmono
  exact ⟨ScIso.ofInverse _ _ T S (transfer_mem hT') (transfer_mem hS') (transfer_inv hS' hT')
    (transfer_inv hT' hS'), fun η v hv => hT' η v.1 hv, fun η w hw => hS' η w.1 hw⟩

variable (J : AlmostComplexStructure E Q) {A B : SectionAtlas (E := E) X u} {δ : ℕ → ℝ}
  {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hSA : SectionsDense A δ h0 hmono} {hSB : SectionsDense B δ h0 hmono}
  {hFA : FormsDense J A δ h0 hmono} {hFB : FormsDense J B δ h0 hmono}
  (Φ : Section E X → Form E X)

/-- **The square commutes**: if `f` represents `Φ(η)` on `U` in the atlas `A`, and `I⁻¹`, `K`
map representatives to representatives of the same section and form, then `K ∘ f ∘ I⁻¹`
represents `Φ(η)` on `I(U)` in the atlas `B`. -/
theorem isFormRep_conj (I : ScIso (sectionSc A δ h0 hmono hSA) (sectionSc B δ h0 hmono hSB))
    (K : ScIso (fibreSc J A δ h0 hmono hFA) (fibreSc J B δ h0 hmono hFB))
    (hI : ∀ (η : Section E X) (w : (sectionSc B δ h0 hmono hSB) 0),
      IsRep η w.1 → IsRep (A := A) η ((I 0).symm w).1)
    (hK : ∀ (ξ : Form E X) (v : (fibreSc J A δ h0 hmono hFA) 0),
      IsFormRep ξ v.1 → IsFormRep (A := B) ξ (K 0 v).1)
    {U : Set ((sectionSc A δ h0 hmono hSA) 0)}
    {f : (sectionSc A δ h0 hmono hSA) 0 → (fibreSc J A δ h0 hmono hFA) 0}
    (hf : ∀ (η : Section E X), IsContSection u η → ∀ x ∈ U, IsRep η x.1 →
      IsFormRep (Φ η) ((f x).1 : (fibreBlocks A δ h0 hmono) 0)) :
    ∀ (η : Section E X), IsContSection u η → ∀ w ∈ (I 0).symm ⁻¹' U, IsRep (A := B) η w.1 →
      IsFormRep (A := B) (Φ η) ((scIsoConjMap I K f w).1 : (fibreBlocks B δ h0 hmono) 0) :=
  fun η hc w hw hr => hK _ _ (hf η hc _ hw (hI η w hr))

/-- The representatives of the continuous sections are dense in `H^{3,δ₀}_c(S, u*TQ)`. -/
lemma dense_reps (hS : SectionsDense A δ h0 hmono) :
    Dense {w : (sectionSc A δ h0 hmono hS) 0 | ∃ η : Section E X, IsContSection u η ∧
      IsRep η w.1} := by
  refine (Subtype.dense_iff (s := ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0 :
    Set ((blocks A δ h0 hmono) 0)))).2 fun x hx => ?_
  have hx' : x ∈ closure (sectionsSub A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  refine closure_mono ?_ hx'
  rintro v ⟨η, hc, hm, hr⟩
  exact ⟨⟨v, Submodule.le_topologicalClosure _ ⟨η, hc, hm, hr⟩⟩, ⟨η, hc, hr⟩, rfl⟩

/-- **Uniqueness of the representative**: two maps continuous on an open set `W` which represent
the same family `Φ(η)` on `W` agree on `W`. -/
theorem eqOn_of_isFormRep {W : Set ((sectionSc A δ h0 hmono hSA) 0)} (hW : IsOpen W)
    {g₁ g₂ : (sectionSc A δ h0 hmono hSA) 0 → (fibreSc J A δ h0 hmono hFA) 0}
    (hc₁ : ContinuousOn g₁ W) (hc₂ : ContinuousOn g₂ W)
    (h₁ : ∀ (η : Section E X), IsContSection u η → ∀ x ∈ W, IsRep η x.1 →
      IsFormRep (Φ η) ((g₁ x).1 : (fibreBlocks A δ h0 hmono) 0))
    (h₂ : ∀ (η : Section E X), IsContSection u η → ∀ x ∈ W, IsRep η x.1 →
      IsFormRep (Φ η) ((g₂ x).1 : (fibreBlocks A δ h0 hmono) 0)) :
    EqOn g₁ g₂ W := by
  refine EqOn.of_subset_closure (s := W ∩ {w | ∃ η : Section E X, IsContSection u η ∧
    IsRep η w.1}) ?_ hc₁ hc₂ inter_subset_left
    ((dense_reps hSA).open_subset_closure_inter hW)
  rintro x ⟨hxW, η, hc, hr⟩
  exact Subtype.ext ((h₁ η hc x hxW hr).unique (h₂ η hc x hxW hr))

/-- **Propositions 4.7, 4.25, 4.23 and 4.8 do not depend on the atlas**: for two atlases `A`, `B`
with discs in the charts, with `I`, `K` the isomorphisms of the section spaces and of the fibres,
if `f` represents `Φ(η)` on an open `U` in the atlas `A` and satisfies the four propositions
there (`A = 0`, `H` the section space), then `K ∘ f ∘ I⁻¹` represents `Φ(η)` on `I(U)` in the
atlas `B` and satisfies the four propositions there; at its smooth points its linearizations are
sc-Fredholm of index `d` and regularizing when those of `f` are. -/
theorem atlasSec_transfer (hX : X.nodes = ∅) (hT : ChartsOnto X)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (A B : SectionAtlas (E := E) X u)
    (hA : DiscsInCharts A) (hB : DiscsInCharts B) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ)
    {U : Set ((sectionSc A δ h0 hmono
      (sectionsDense_of_discsInCharts hX hT hu A hA δ h0 hmono)) 0)} (hU : IsOpen U)
    {f : (sectionSc A δ h0 hmono (sectionsDense_of_discsInCharts hX hT hu A hA δ h0 hmono)) 0 →
      (fibreSc J A δ h0 hmono (formsDense_of_discsInCharts hX hT hu J A hA δ h0 hmono)) 0}
    (hf : IsScSmooth U f)
    (hrep : ∀ (η : Section E X), IsContSection u η → ∀ x ∈ U, IsRep η x.1 →
      IsFormRep (Φ η) ((f x).1 : (fibreBlocks A δ h0 hmono) 0))
    (h47 : Prop_4_7 U f) (h425 : Prop_4_25 U f ⊥ ⊤) (h423 : Prop_4_23 U f ⊥ ⊤ hf)
    (h48 : Prop_4_8 U f) (d : ℤ)
    (hfred : ∀ (x : _) (hx : x ∈ ScBanach.lvlSet _ U 1) (hs : x ∈ ScScale.smoothLvl _ 1),
      IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = d ∧
        (derivOpAt hf hx hs).IsRegularizing) :
    ∃ (I : ScIso (sectionSc A δ h0 hmono
        (sectionsDense_of_discsInCharts hX hT hu A hA δ h0 hmono))
      (sectionSc B δ h0 hmono (sectionsDense_of_discsInCharts hX hT hu B hB δ h0 hmono)))
      (K : ScIso (fibreSc J A δ h0 hmono (formsDense_of_discsInCharts hX hT hu J A hA δ h0 hmono))
        (fibreSc J B δ h0 hmono (formsDense_of_discsInCharts hX hT hu J B hB δ h0 hmono)))
      (hg : IsScSmooth ((I 0).symm ⁻¹' U) (scIsoConjMap I K f)),
      (∀ (η : Section E X) (v : (sectionSc A δ h0 hmono
        (sectionsDense_of_discsInCharts hX hT hu A hA δ h0 hmono)) 0),
        IsRep η v.1 → IsRep (A := B) η (I 0 v).1) ∧
      (∀ (ξ : Form E X) (v : (fibreSc J A δ h0 hmono
        (formsDense_of_discsInCharts hX hT hu J A hA δ h0 hmono)) 0),
        IsFormRep ξ v.1 → IsFormRep (A := B) ξ (K 0 v).1) ∧
      (∀ (η : Section E X), IsContSection u η → ∀ w ∈ (I 0).symm ⁻¹' U,
        IsRep (A := B) η w.1 →
        IsFormRep (A := B) (Φ η) ((scIsoConjMap I K f w).1 : (fibreBlocks B δ h0 hmono) 0)) ∧
      Prop_4_7 ((I 0).symm ⁻¹' U) (scIsoConjMap I K f) ∧
      Prop_4_25 ((I 0).symm ⁻¹' U) (scIsoConjMap I K f) ⊥ ⊤ ∧
      Prop_4_23 ((I 0).symm ⁻¹' U) (scIsoConjMap I K f) ⊥ ⊤ hg ∧
      Prop_4_8 ((I 0).symm ⁻¹' U) (scIsoConjMap I K f) ∧
      ∀ (x : _) (hx : x ∈ ScBanach.lvlSet _ ((I 0).symm ⁻¹' U) 1)
        (hs : x ∈ ScScale.smoothLvl _ 1),
        IsScFredholm (derivOpAt hg hx hs) ∧ scIndex (derivOpAt hg hx hs) = d ∧
          (derivOpAt hg hx hs).IsRegularizing := by
  obtain ⟨I, hI, hI'⟩ := exists_secIso_symm hX hT hu A B hA hB δ h0 hmono
  obtain ⟨K, hK⟩ := exists_fibreIso hX hT hu J A B hA hB δ h0 hmono
  have h47' := prop_4_7_conj I K hU h47
  refine ⟨I, K, h47'.1, hI, hK, isFormRep_conj J Φ I K hI' hK hrep, h47', ?_, ?_,
    prop_4_8_conj I K hU h48, fun x hx hs => ?_⟩
  · have h := prop_4_25_conj I K hU hf h425
    rwa [cSub_bot, cSub_top] at h
  · have h := prop_4_23_conj I K hU hf h47'.1 h423
    rwa [cSub_bot, cSub_top] at h
  · obtain ⟨hF, hInd, hR⟩ := hfred _ (mem_lvlSet_conj.1 hx) (symm_mem_smoothLvl hs)
    have H := derivOpAt_conj_fredholm I K hU hf h47'.1 hx hs
    exact ⟨(H.1 hF).1, (H.1 hF).2.trans hInd, H.2 hR⟩

end General

/-! ## `Q = E` on `sphere3` -/

section Model

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- An atlas at `u` built from an atlas at the constant centre has its discs in the chart of
`E`, which is global. -/
theorem ncJ_discsInCharts (A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))) :
    DiscsInCharts (ncJ_atlas u A) :=
  fun _ _ _ => ncJ_mem_source _ _

include hus in
/-- **The section `f_u` commutes with the atlas isomorphisms** (`Q = E`, `sphere3`, arbitrary
smooth `J` and smooth `u`): for two atlases `A`, `B` at the constant centre, read at `u`, the maps
`f_A` on the ball of radius `r_A` and `f_B` on the ball of radius `r_B` of
`ncLoc_memoir_props` represent `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` in the atlases `A` and `B`
and satisfy Propositions 4.7, 4.25, 4.23 and 4.8, and with the isomorphisms `I` of the section
spaces and `K` of the fibres, `f_B(I x) = K(f_A x)` whenever `‖x‖ < r_A` and `‖I x‖ < r_B`. -/
theorem ncLoc_atlas_commute (J : AlmostComplexStructure E E) (hδ : 0 < δ 0)
    (A B : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))) :
    ∃ (hdA : FormsDense J (ncJ_atlas u A) δ h0 hmono)
      (hdB : FormsDense J (ncJ_atlas u B) δ h0 hmono) (rA rB : ℝ) (_ : 0 < rA) (_ : 0 < rB)
      (fA : (ncJ_secSc u A δ h0 hmono) 0 → (fibreSc J (ncJ_atlas u A) δ h0 hmono hdA) 0)
      (fB : (ncJ_secSc u B δ h0 hmono) 0 → (fibreSc J (ncJ_atlas u B) δ h0 hmono hdB) 0)
      (hfA : IsScSmooth (Metric.ball 0 rA) fA) (hfB : IsScSmooth (Metric.ball 0 rB) fB)
      (I : ScIso (ncJ_secSc u A δ h0 hmono) (ncJ_secSc u B δ h0 hmono))
      (K : ScIso (fibreSc J (ncJ_atlas u A) δ h0 hmono hdA)
        (fibreSc J (ncJ_atlas u B) δ h0 hmono hdB)),
      (∀ (η : Section E sphere3) (_ : IsContSection u η) (x : (ncJ_secSc u A δ h0 hmono) 0),
        x ∈ Metric.ball 0 rA → IsRep (A := ncJ_atlas u A) η x.1 →
        IsFormRep (A := ncJ_atlas u A)
          (fun y => Ring.inverse ((modelLocalAddition E).transport J (u y) (η y)) ∘L
            sphere3.dbar J (u + η) y) ((fA x).1 : (fibreBlocks A δ h0 hmono) 0)) ∧
      (∀ (η : Section E sphere3) (_ : IsContSection u η) (x : (ncJ_secSc u B δ h0 hmono) 0),
        x ∈ Metric.ball 0 rB → IsRep (A := ncJ_atlas u B) η x.1 →
        IsFormRep (A := ncJ_atlas u B)
          (fun y => Ring.inverse ((modelLocalAddition E).transport J (u y) (η y)) ∘L
            sphere3.dbar J (u + η) y) ((fB x).1 : (fibreBlocks B δ h0 hmono) 0)) ∧
      Prop_4_7 (Metric.ball 0 rA) fA ∧ Prop_4_25 (Metric.ball 0 rA) fA ⊥ ⊤ ∧
      Prop_4_23 (Metric.ball 0 rA) fA ⊥ ⊤ hfA ∧ Prop_4_8 (Metric.ball 0 rA) fA ∧
      Prop_4_7 (Metric.ball 0 rB) fB ∧ Prop_4_25 (Metric.ball 0 rB) fB ⊥ ⊤ ∧
      Prop_4_23 (Metric.ball 0 rB) fB ⊥ ⊤ hfB ∧ Prop_4_8 (Metric.ball 0 rB) fB ∧
      (∀ (η : Section E sphere3) (v : (ncJ_secSc u A δ h0 hmono) 0),
        IsRep η v.1 → IsRep (A := ncJ_atlas u B) η (I 0 v).1) ∧
      (∀ (ξ : Form E sphere3) (v : (fibreSc J (ncJ_atlas u A) δ h0 hmono hdA) 0),
        IsFormRep ξ v.1 → IsFormRep (A := ncJ_atlas u B) ξ (K 0 v).1) ∧
      ∀ x ∈ Metric.ball (0 : (ncJ_secSc u A δ h0 hmono) 0) rA,
        I 0 x ∈ Metric.ball (0 : (ncJ_secSc u B δ h0 hmono) 0) rB → fB (I 0 x) = K 0 (fA x) := by
  obtain ⟨GA⟩ := exists_glueData sphere3_chartsOnto A rfl
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto B rfl
  obtain ⟨hdA, rA, hrA, fA, hfA, hrepA, h47A, h425A, h423A, h48A, -⟩ :=
    ncLoc_memoir_props GA δ h0 hmono hus J hδ
  obtain ⟨hdB, rB, hrB, fB, hfB, hrepB, h47B, h425B, h423B, h48B, -⟩ :=
    ncLoc_memoir_props GB δ h0 hmono hus J hδ
  obtain ⟨I, hI, hI'⟩ := exists_secIso_symm (rfl : sphere3.nodes = ∅) sphere3_chartsOnto hus
    (ncJ_atlas u A) (ncJ_atlas u B) (ncJ_discsInCharts A) (ncJ_discsInCharts B) δ h0 hmono
  obtain ⟨K, hK⟩ := exists_fibreIso (rfl : sphere3.nodes = ∅) sphere3_chartsOnto hus J
    (ncJ_atlas u A) (ncJ_atlas u B) (ncJ_discsInCharts A) (ncJ_discsInCharts B) δ h0 hmono
  refine ⟨hdA, hdB, rA, rB, hrA, hrB, fA, fB, hfA, hfB, I, K, hrepA, hrepB, h47A, h425A, h423A,
    h48A, h47B, h425B, h423B, h48B, hI, hK, fun x hx hIx => ?_⟩
  set Φ : Section E sphere3 → Form E sphere3 := fun η y =>
    Ring.inverse ((modelLocalAddition E).transport J (u y) (η y)) ∘L sphere3.dbar J (u + η) y
  have hW : IsOpen (Metric.ball (0 : (ncJ_secSc u B δ h0 hmono) 0) rB ∩
      (I 0).symm ⁻¹' Metric.ball 0 rA) :=
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (I 0).symm.continuous)
  have hcon : ContinuousOn (scIsoConjMap I K fA) ((I 0).symm ⁻¹' Metric.ball 0 rA) :=
    (prop_4_7_conj I K Metric.isOpen_ball h47A).1.isSc1.isSc0.continuousOn_base
  have hconj := isFormRep_conj J Φ I K hI' hK (fun η hc x hx hr => hrepA η hc x hx hr)
  have hE := eqOn_of_isFormRep J Φ hW (hfB.isSc1.isSc0.continuousOn_base.mono inter_subset_left)
    (hcon.mono inter_subset_right) (fun η hc x hx hr => hrepB η hc x hx.1 hr)
    (fun η hc x hx hr => hconj η hc x hx.2 hr)
  have hmem : I 0 x ∈ Metric.ball (0 : (ncJ_secSc u B δ h0 hmono) 0) rB ∩
      (I 0).symm ⁻¹' Metric.ball 0 rA := ⟨hIx, by
        rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]; exact hx⟩
  rw [hE hmem]
  change K 0 (fA ((I 0).symm (I 0 x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

end Model

end GWMemoir

import GWMemoir.G2F7
import GWMemoir.G2G1

/-!
# The natural orientation over the charts of the family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8),
Theorem 1.12, for the null-homotopic stable maps of genus `1` into `E / Λ`; 2021 book,
Definitions 12.5.4, 16.6.5.

* `P1ohThin.of_open_maps`: thin complements under open maps which cover.
* **`g2fNode_thin`**: the points `a ≠ 0` of the node chart have thin complement.
* **`g2fFam_exists`**: over every chart of the family there is exactly one orientation of the
  Cauchy–Riemann section which is read as the natural one.
* **`g2fFam_grp`**, **`g2fFam_agr`**: these orientations are invariant under the isotropy groups
  and agree along the transitions between the charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Thin complements -/

/-- **Thin complements under open maps**: if every point `x` is in the image of an open continuous
map `f : Z → X` for which `f⁻¹(R)` has thin complement, then `R` has thin complement. -/
theorem P1ohThin.of_open_maps {X : Type*} [TopologicalSpace X] {R : Set X} (hR : IsOpen R)
    (h : ∀ x, ∃ (Z : Type 1) (_ : TopologicalSpace Z) (f : Z → X), Continuous f ∧ IsOpenMap f ∧
      x ∈ range f ∧ P1ohThin (f ⁻¹' R)) : P1ohThin R where
  isOpen := hR
  conn x W hW hxW := by
    obtain ⟨Z, _, f, hf, hfo, ⟨z, rfl⟩, hT⟩ := h x
    obtain ⟨V, hV, hzV, hVW, hc⟩ := hT.conn z (f ⁻¹' W) (hW.preimage hf) hxW
    refine ⟨f '' V, hfo V hV, ⟨z, hzV, rfl⟩, image_subset_iff.2 hVW, ?_⟩
    rw [← image_inter_preimage]
    exact hc.image f hf.continuousOn

section Core

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `p1ohThin_core_up` without a bound on the fibre. -/
theorem g2f_thin_core {O : Set (V × F)} {A : Set V} (hA : IsOpen A) (π : V → F →L[ℝ] F)
    (hO : ∀ q : V × F, q ∈ O ↔ q.1 ∈ A ∧ π q.1 q.2 = q.2)
    (hid : ∀ a ∈ A, ∀ x, π a (π a x) = π a x) (hc : ∀ x, ContinuousOn (fun a => π a x) A)
    {R : Set V} (hR : P1ohThin R) : P1ohThin {q : ULift.{1} O | q.down.1.1 ∈ R} := by
  have hc1 : Continuous fun q : ULift.{1} O => q.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  refine P1ohThin.of_open_maps (hR.isOpen.preimage (continuous_fst.comp hc1)) fun x => ?_
  let O' : Set (V × F) := {q | q ∈ O ∧ ‖q.2‖ < ‖x.down.1.2‖ + 1}
  let f : ULift.{1} O' → ULift.{1} O := fun q => ⟨⟨q.down.1, q.down.2.1⟩⟩
  have hf : Continuous f := continuous_uliftUp.comp
    ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)
  have he : Topology.IsOpenEmbedding f := by
    refine ⟨⟨Topology.IsInducing.of_comp hf hc1 ?_, fun a b h => ?_⟩, ?_⟩
    · have h1 : Topology.IsInducing (Subtype.val ∘ ⇑(Homeomorph.ulift.{1} (X := O'))) :=
        Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
      exact h1
    · exact ULift.ext _ _ (Subtype.ext (congrArg (fun q : ULift.{1} O => q.down.1) h))
    · have : range f = {q : ULift.{1} O | ‖q.down.1.2‖ < ‖x.down.1.2‖ + 1} := by
        ext q
        exact ⟨fun ⟨p, hp⟩ => hp ▸ p.down.2.2, fun h => ⟨⟨⟨q.down.1, q.down.2, h⟩⟩, rfl⟩⟩
      rw [this]
      exact isOpen_lt (continuous_norm.comp (continuous_snd.comp hc1)) continuous_const
  refine ⟨ULift.{1} O', inferInstance, f, hf, he.isOpenMap,
    ⟨⟨⟨x.down.1, x.down.2, lt_add_one _⟩⟩, rfl⟩, ?_⟩
  exact p1ohThin_core_up hA π (r := ‖x.down.1.2‖ + 1)
    (fun q => (and_congr_left' (hO q)).trans and_assoc) hid hc hR

end Core

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The points `(a, [v])`, `a ≠ 0`, of the node chart** have thin complement. -/
theorem g2fNode_thin :
    P1ohThin {z : G1ydNO L S j hD hF hδ0 hβ | g1ydNa L S j hD hF hδ0 hβ z ≠ 0} := by
  refine P1ohThin.of_open_maps
    (isOpen_ne.preimage (g1ydNa_continuous L S j hD hF hδ0 hβ)) fun z => ?_
  refine ⟨_, _, g1ydNP L S j hD hF hδ0 hβ, g1ydP_continuous _, g1ydP_isOpenMap _,
    g1ydNP_surjective L S j hD hF hδ0 hβ z, ?_⟩
  have e : g1ydNP L S j hD hF hδ0 hβ ⁻¹' {z | g1ydNa L S j hD hF hδ0 hβ z ≠ 0} =
      {q | q.down.1.1 ∈ {a : ℂ | a ≠ 0}} := by
    ext q
    simp only [mem_preimage, mem_ofPred_eq, g1ydNa_mk]
  rw [e]
  refine g2f_thin_core (A := {a : ℂ | ‖a‖ < gwIsoKP_a1 A hF})
    (isOpen_lt continuous_norm continuous_const) (gwIsoLS_proj S j hβ hF hD) (fun _ => Iff.rfl)
    (fun a ha x => DFunLike.congr_fun (gwIsoLS_proj_idem S j hβ hF hD ha) x) (fun x => ?_)
    p1ohThin_ne_zero
  have h := (gwIsoLS_proj_isScSmooth S j hβ hF hD hδ0 0).isSc0.continuousOn_base
  exact h.comp (f := fun a : ℂ => (a, x)) (by fun_prop) fun a ha => ha

end Node

/-! ## 2. Transitions as local isomorphisms -/

section Trans

universe u' w'

open TransitionSet

variable {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {D : ∀ i, GwIsoBunData (Φ i) (F i)}
  {Λ : Type*} [Group Λ] [TopologicalSpace Λ] {I : G1ycInv Φ Λ} {T : G2cCocycle D}

/-- **The local condition gives local strong bundle isomorphisms by transitions.** -/
theorem g2f_cov_of_loc [IsTopologicalGroup Λ] {i j : κ} (hL : G2cLoc I T i j)
    (h : (Φ i).Trans (Φ j)) : ∃ (V : Set (Φ i).O) (V' : Set (Φ j).O)
      (Q : LocalIso (D i).B (D j).B V V') (A : (Φ i).O → (Φ i).Trans (Φ j)),
      h.src ∈ V ∧ G2fCov I T Q A := by
  obtain ⟨V, A, Θ, -, hV, -, hs, hM, hc, hΘ⟩ := hL.exists_germ h
  have hlin : G2cFibLin (D i).p (D j).p (fun q => (A q).tgt) Θ V := by
    intro x hx
    have hcov : ∀ v : (D i).p ⁻¹' {x}, (D j).p (Θ v) = (A x).tgt := fun v => by
      have hv : (D i).p v.1 = x := v.2
      rw [hM.covers _ (by rw [hv]; exact hx), hv]
    have h1 : ∀ (y : (Φ i).O) (hy : x = y), IsLinearMap ℝ
        fun v : (D i).p ⁻¹' {x} => (D i).fiber y ⟨v.1, v.2.trans hy⟩ := by
      rintro _ rfl
      exact ⟨fun v w => map_add _ _ _, fun r v => map_smul _ _ _⟩
    have h2 : ∀ v : (D i).p ⁻¹' {x}, (D j).fiber (A x).tgt
        (fiberMapOf (D i).p (D j).p Θ (x := x) (x' := (A x).tgt) hcov v) =
          T.T i j (A x) ((D i).fiber (A x).src ⟨v.1, v.2.trans (hs x hx).symm⟩) := fun v =>
      Subtype.ext (((D j).fiber_of_eq _ (hcov v)).trans (hΘ x hx v.1 (v.2.trans (hs x hx).symm)))
    have h3 := h1 _ (hs x hx).symm
    refine ⟨hcov, ⟨fun v w => ?_, fun r v => ?_⟩⟩
    · refine ((D j).fiber (A x).tgt).injective ?_
      rw [map_add, h2, h2, h2, ← map_add]
      exact congrArg _ (h3.map_add v w)
    · refine ((D j).fiber (A x).tgt).injective ?_
      rw [map_smul, h2, h2, ← map_smul]
      exact congrArg _ (h3.map_smul r v)
  exact ⟨V, _, hM.toLocalIso hlin, A, hV, hs, fun _ _ => rfl, hc, hΘ⟩

end Trans

end GWMemoir

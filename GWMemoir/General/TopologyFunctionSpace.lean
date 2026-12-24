import GWMemoir.General.TopologyTargetCoordinates
import GWMemoir.General.FormsStructureChange
import GWMemoir.General.FormSectionScales
import GWMemoir.P1Hi12
import GWMemoir.P1NMark

/-!
# The separable space of the functions of class `(3, δ₀)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.4, Lemma 3.34 (the separability of the
function spaces).

* `ptClass_frame_iff`: the class `(k, δ)` of a function on `S` does not change if the almost complex structure is
  changed away from the nodal points and other marked points are chosen.
* `ClassSpace X δ₀ F`: a separable Banach space whose points are the functions `S → F` of class `(3, δ₀)` with equal
  values at the nodal pairs, with evaluation continuous on `V × S`; **`nonempty_classSpace`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. The class and the complex structure -/

section Frame

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ} {X : NodalSurface m} {k : ℕ} {δ : ℝ}
  {f : X.S → F} {y : X.S}

/-- **The class of a function depends only on the structure near the nodal points.** -/
theorem ptClass_frame_iff {κ : AlmostComplexStructure E2 X.S} {z : Fin n → X.S} (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) (hκ : y ∈ nodalPts X → ∀ᶠ z in 𝓝 y, κ.J z = X.j.J z) :
    PtClass (X := (withJ X κ).setMarked z hz hzn) k δ f y ↔ PtClass (X := X) k δ f y := by
  constructor
  · intro h
    refine ⟨h.1, fun hy => ?_⟩
    obtain ⟨φ, hφ, hs, h0, he⟩ := h.2 hy
    obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 (hκ hy)
    have hsrc : (φ.restrOpen U hUo).source = φ.source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
    have h1 : P1soHolChart (withJ X κ) φ := ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
    exact ⟨φ.restrOpen U hUo, holChart_withJ (X := withJ X κ) (k := X.j)
      (SmallDiskStructure.P1soHolChart_restrOpen h1 hUo) fun z hz => (hU z (hsrc ▸ hz).2).symm,
      by rw [hsrc]; exact ⟨hs, hyU⟩, h0, he⟩
  · intro h
    refine ⟨h.1, fun hy => ?_⟩
    obtain ⟨φ, hφ, hs, h0, he⟩ := h.2 hy
    obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 (hκ hy)
    have hsrc : (φ.restrOpen U hUo).source = φ.source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
    have h1 : P1soHolChart (withJ X κ) (φ.restrOpen U hUo) :=
      holChart_withJ (SmallDiskStructure.P1soHolChart_restrOpen hφ hUo) fun z hz => hU z (hsrc ▸ hz).2
    exact ⟨φ.restrOpen U hUo, ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, by rw [hsrc]; exact ⟨hs, hyU⟩, h0, he⟩

end Frame

/-! ## 2. The space of the functions -/

/-- **A separable Banach space of the functions of class `(3, δ₀)`** on `S` with values in `F` and equal values at the
nodal pairs. -/
structure ClassSpace {m : ℕ} (X : NodalSurface m) (δ₀ : ℝ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  V : Type
  [group : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [complete : CompleteSpace V]
  [second : SecondCountableTopology V]
  fn : V →ₗ[ℝ] (X.S → F)
  continuous_fn : Continuous fun p : V × X.S => fn p.1 p.2
  cls : ∀ v y, PtClass (X := X) 3 δ₀ (fn v) y
  exists_eq : ∀ f : X.S → F, (∀ y, PtClass (X := X) 3 δ₀ f y) → (∀ x y, s(x, y) ∈ X.nodes → f x = f y) →
    ∃ v, fn v = f

attribute [instance] ClassSpace.group ClassSpace.space ClassSpace.complete ClassSpace.second

private lemma rd_refl {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (q v : E) :
    HolAtlas.rd (E := E) (OpenPartialHomeomorph.refl E) q v = v :=
  congrArg (fun T : E →L[ℝ] E => T v) (dAt_id (V := E) q)

/-- **Such a space exists**: the sections along a constant map. -/
theorem nonempty_classSpace {m : ℕ} (X : NodalSurface m) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    Nonempty (ClassSpace X (δ 0) F) := by
  let E := EuclideanSpace ℝ (Fin (finrank ℝ F))
  let K : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  let c : X.S → E := fun _ => 0
  obtain ⟨A, hA, -⟩ := HolAtlas.exists_tight (E := E) (X := X) (u := c) continuous_const fun _ _ _ => rfl
  have hc : IsCentre A δ := ⟨contMDiff_const, fun _ _ _ => rfl, hA, h0, hmono, hlt⟩
  have hψ : OpenPartialHomeomorph.refl E ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (0 : E)
    rwa [chartAt_self_eq] at this
  let f : hc.sections 0 →ₗ[ℝ] (X.S → F) :=
    { toFun := fun v y => K (hc.sec v y)
      map_add' := fun v w => funext fun y => by
        rw [map_add]; exact map_add K _ _
      map_smul' := fun a v => funext fun y => by
        rw [map_smul]; exact map_smul K a _ }
  have : SecondCountableTopology (hc.sections 0) := p1hi_secondCountable _
  have : CompleteSpace (hc.sections 0) := inferInstance
  refine ⟨{ V := hc.sections 0, fn := f, continuous_fn := ?_, cls := fun v y => ?_, exists_eq := fun g hg hn => ?_ }⟩
  · refine continuous_iff_continuousAt.2 fun p => K.continuous.continuousAt.comp ?_
    have h1 := HolAtlas.continuousAt_readSec (h0 := hc.pos.le) (hmono := hc.mono) hc.smooth.continuous hψ p.1
      (y₀ := p.2) (mem_univ _)
    simp only [rd_refl] at h1
    exact h1
  · have h1 := (hc.secClass_sec v).read le_rfl (hc.regular.cls 0) hψ (y := y) (mem_univ _)
    simp only [rd_refl] at h1
    exact h1.clm K.toContinuousLinearMap
  · obtain ⟨v, hv⟩ := hc.exists_sec_eq (η := fun y => (K.symm (g y) : E))
      (fun x y h => by change K.symm (g x) = K.symm (g y); rw [hn x y h])
      (fun y => ⟨_, hψ, mem_univ _, by simp only [rd_refl]; exact (hg y).clm K.symm.toContinuousLinearMap⟩)
    refine ⟨v, funext fun y => ?_⟩
    change K (hc.sec v y) = g y
    rw [hv]; exact K.apply_symm_apply _

end GWMemoir.General

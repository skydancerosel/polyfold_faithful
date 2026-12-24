import GWMemoir.General.EveryStableMap
import GWMemoir.General.ArithmeticGenus
import GWMemoir.P1Hs2

/-!
# Stable maps on isomorphic surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.4 (the choice of representatives in the
countable covering of the space `Z` of stable maps).

If `(S, j, M, D, u)` is a stable map and `f : (S, j, M, D) → (S', j', M', D')` an isomorphism, then
`(S', j', M', D', u ∘ f⁻¹)` is a stable map, isomorphic to the first one.

* `IsUnstableWith.map`, `isUnstableComponent_iso_iff`: the unstable components correspond to each other.
* **`StableMap.onSurface`**, `StableMap.isoOnSurface`.
* `IsStabilization.map`: isomorphisms carry stabilizations to stabilizations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X Y : NodalSurface m}

lemma isoMap_mem_special_iff (f : X.Iso Y) (x : X.S) : f.φ x ∈ Y.special ↔ x ∈ X.special := by
  have h1 : f.φ x ∈ range Y.marked ↔ x ∈ range X.marked := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, f.φ.injective ((f.marked i).trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (f.marked i).symm⟩
  exact or_congr h1 (isoMap_mem_nodalPts_iff f)

private lemma simplyConnected_homeo {C C' : Type} [TopologicalSpace C] [TopologicalSpace C'] (e : C ≃ₜ C')
    (h : SimplyConnectedSpace C) : SimplyConnectedSpace C' :=
  e.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The components which are unstable for `P` correspond to those which are unstable for `f(P)`. -/
theorem IsUnstableWith.map (f : X.Iso Y) {P : Set X.S} {x : X.S} (h : IsUnstableWith X P x) :
    IsUnstableWith Y (f.φ '' P) (f.φ x) := by
  have himg : f.φ '' ((P ∪ X.nodalPts) ∩ connectedComponent x) =
      (f.φ '' P ∪ Y.nodalPts) ∩ connectedComponent (f.φ x) := by
    ext y
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1.imp (fun h => mem_image_of_mem _ h) (isoMap_mem_nodalPts_iff f).2,
        by rwa [← preimage_component_iso f x] at h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨f.φ.symm y, ⟨?_, ?_⟩, f.φ.apply_symm_apply y⟩
      · rcases h1 with ⟨z, hz, rfl⟩ | h1
        · left
          have e : f.φ.symm (f.φ z) = z := f.φ.symm_apply_apply z
          rwa [e]
        · right
          refine (isoMap_mem_nodalPts_iff f).1 ?_
          have e : f.φ (f.φ.symm y) = y := f.φ.apply_symm_apply y
          rwa [e]
      · rw [← preimage_component_iso f x, mem_preimage, f.φ.apply_symm_apply]; exact h2
  let e : connectedComponent x ≃ₜ connectedComponent (f.φ x) := compHomeo f mem_connectedComponent
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨simplyConnected_homeo e h1, ?_⟩
    rw [← himg]; exact (ncard_image_of_injective _ f.φ.injective).trans_le h2
  · refine Or.inr ⟨fun y a b => ?_, by rw [← himg, h2, image_empty]⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
    let g : FundamentalGroup (connectedComponent x) z ≃* FundamentalGroup (connectedComponent (f.φ x)) (e z) :=
      E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk z)
    apply g.symm.injective
    rw [map_mul, map_mul, h1]

private lemma isUnstableComponent_iso (f : X.Iso Y) (x : X.S) (h : X.IsUnstableComponent x) :
    Y.IsUnstableComponent (f.φ x) := by
  have h1 := IsUnstableWith.map f ((isUnstableWith_range_marked X x).2 h)
  have h2 : f.φ '' range X.marked = range Y.marked := by
    rw [← range_comp]; exact congrArg range (funext f.marked)
  rw [h2] at h1
  exact (isUnstableWith_range_marked Y _).1 h1

/-- **The unstable components correspond to each other under an isomorphism.** -/
theorem isUnstableComponent_iso_iff (f : X.Iso Y) (x : X.S) :
    Y.IsUnstableComponent (f.φ x) ↔ X.IsUnstableComponent x := by
  refine ⟨fun h => ?_, isUnstableComponent_iso f x⟩
  have h1 := isUnstableComponent_iso f.symm _ h
  have h2 : f.symm.φ (f.φ x) = x := f.φ.symm_apply_apply x
  rwa [h2] at h1

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [CompactSpace Q] [T2Space Q]
  {om : SymplecticForm E Q} {δ : ℕ → ℝ}

/-- **The area of the components is preserved by isomorphisms.**  For smooth maps this is the transformation
formula; the map of a stable map has the same areas as a smooth map near it. -/
theorem area_comp_iso_symm (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (α : StableMap om m 3 (δ 0)) (f : α.dom.Iso Y) (x : α.dom.S) :
    Y.area om (fun y => α.u (f.φ.symm y)) (f.φ x) = α.dom.area om α.u x := by
  classical
  obtain ⟨g, -⟩ := exists_metric_isFlatOver (E := E) (Q := Q) ∅ (fun q => chartAt E q)
    (by simp) (by simp) (by simp) 1
  obtain ⟨L, -⟩ := exists_localAddition (E := E) (Q := Q) ∅ (fun q => chartAt E q)
    (by simp) (by simp) (by simp) g 1 1
  obtain ⟨ε₀, hε₀, hρ⟩ := exists_expRadius L g
  obtain ⟨ρ, -⟩ := hρ ε₀ hε₀ le_rfl
  have : LocallyCompactSpace Q := inferInstance
  obtain ⟨A, hA, hT⟩ := HolAtlas.exists_tight (E := E) α.continuous α.matching
  obtain ⟨u', hcl, hm, η, hη, hO, he, hs, -⟩ := exists_smooth_stableMap ρ h0 hmono hlt α hA hT one_pos
    isOpen_univ (fun _ => mem_univ _)
  have h1 : α.dom.area om α.u x = α.dom.area om u' x := by
    rw [← he]; exact area_expMap le_rfl h0 (hlt 0).le hcl hη hO x
  let η' : Section E Y := pullSec E f.symm.φ η
  have h2 : (fun y => α.u (f.φ.symm y)) = expMap L (fun y => u' (f.φ.symm y)) η' := by
    funext y
    rw [← he]; rfl
  have h4 : Y.area om (expMap L (fun y => u' (f.φ.symm y)) η') (f.φ x) =
      Y.area om (fun y => u' (f.φ.symm y)) (f.φ x) :=
    area_expMap le_rfl h0 (hlt 0).le (hcl.comp_iso f.symm) (hη.comp_iso f.symm)
      (fun y => hO (f.φ.symm y)) (f.φ x)
  rw [h1, h2, h4]
  have h3 := p1hs_area_iso (φ := f.φ) om f.holo (u := fun y => u' (f.φ.symm y)) x
    fun y _ => ((hs.comp f.φ.symm.contMDiff).contMDiffAt).of_le (by simp)
  rw [← h3]
  congr 1
  funext z
  exact congrArg u' (f.φ.symm_apply_apply z)

namespace StableMap

/-- **The stable map `(S', j', M', D', u ∘ f⁻¹)`** for an isomorphism `f : (S, j, M, D) → (S', j', M', D')`. -/
def onSurface (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (α : StableMap om m 3 (δ 0)) (f : α.dom.Iso Y) : StableMap om m 3 (δ 0) :=
  have hcl : MapClass (E := E) 3 (δ 0) (fun y => α.u (f.φ.symm y)) :=
    (StableMap.mapClass le_rfl h0.le α).comp_iso f.symm
  { dom := Y
    u := fun y => α.u (f.φ.symm y)
    continuous := hcl.continuous
    nodal := ((mapClass_iff le_rfl h0.le).1 hcl).2.1
    regular := ((mapClass_iff le_rfl h0.le).1 hcl).2.2
    matching := fun x y h => α.matching _ _ (by
      have h' : s(x, y) ∈ Sym2.map f.φ '' α.dom.nodes := by rw [f.nodes]; exact h
      obtain ⟨p, hp, hpe⟩ := h'
      induction p using Sym2.ind with
      | _ a b =>
        have : s(f.φ.symm x, f.φ.symm y) = s(a, b) := by
          have e := congrArg (Sym2.map f.φ.symm) hpe
          simp only [Sym2.map_mk] at e
          rw [← e]
          exact congrArg₂ (fun a b => s(a, b)) (f.φ.symm_apply_apply a) (f.φ.symm_apply_apply b)
        rw [this]; exact hp)
    area_nonneg := fun y => by
      have h := area_comp_iso_symm h0 hmono hlt α f (f.φ.symm y)
      have e : f.φ (f.φ.symm y) = y := f.φ.apply_symm_apply y
      rw [e] at h; rw [h]; exact α.area_nonneg _
    stable := fun y hy => by
      have h := area_comp_iso_symm h0 hmono hlt α f (f.φ.symm y)
      have e : f.φ (f.φ.symm y) = y := f.φ.apply_symm_apply y
      rw [e] at h; rw [h]
      refine α.stable _ ((isUnstableComponent_iso_iff f _).1 ?_)
      rw [e]; exact hy }

/-- The isomorphism `f` from `(S, j, M, D, u)` to `(S', j', M', D', u ∘ f⁻¹)`. -/
def isoOnSurface (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (α : StableMap om m 3 (δ 0)) (f : α.dom.Iso Y) : StableMap.Iso α (onSurface h0 hmono hlt α f) :=
  ⟨f, fun x => congrArg α.u (f.φ.symm_apply_apply x)⟩

end StableMap

/-- **An isomorphism of stable maps carries stabilizations to stabilizations.** -/
theorem IsStabilization.map {α β : StableMap om m 3 (δ 0)} (F : StableMap.Iso α β) {A : Set α.dom.S}
    (h : IsStabilization α A) : IsStabilization β (F.φ.φ '' A) := by
  have hc : ∀ g : StableMap.Iso β β, ∀ x, g.φ.φ (F.φ.φ x) =
      F.φ.φ (((F.trans g).trans F.symm).φ.φ x) := fun g x => (F.φ.φ.apply_symm_apply _).symm
  have hmem : ∀ g : StableMap.Iso β β, ∀ y ∈ F.φ.φ '' A, g.φ.φ y ∈ F.φ.φ '' A := by
    rintro g _ ⟨x, hx, rfl⟩
    rw [hc]; exact mem_image_of_mem _ (h.apply_mem _ hx)
  have hsp : ∀ x, F.φ.φ x ∈ β.dom.special → x ∈ α.dom.special := fun x => (isoMap_mem_special_iff F.φ x).1
  refine { finite := h.finite.image _, disjoint_special := ?_, invariant := fun g => ?_, one_orbit := ?_,
           disjoint_image := ?_, symplectic := ?_, stable := fun x hx => ?_ }
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hs
    exact h.notMem_special hx (hsp x hs)
  · refine Subset.antisymm (image_subset_iff.2 (hmem g)) fun y hy => ⟨g⁻¹.φ.φ y, hmem g⁻¹ y hy, aut_apply_inv_self g y⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ he
    rw [F.comm, F.comm] at he
    obtain ⟨g, rfl⟩ := h.one_orbit x hx x' hx' he
    refine ⟨(F.symm.trans g).trans F, ?_⟩
    exact congrArg (fun p => F.φ.φ (g.φ.φ p)) (F.φ.φ.symm_apply_apply x)
  · refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, he⟩
    rw [F.comm] at he
    have hy' : F.φ.φ (F.φ.φ.symm y) = y := F.φ.φ.apply_symm_apply y
    refine disjoint_left.1 h.disjoint_image (mem_image_of_mem _ hx) ⟨F.φ.φ.symm y, hsp _ (by rwa [hy']), ?_⟩
    rw [← F.comm, hy', he]
  · rintro _ ⟨x, hx, rfl⟩
    refine (h.symplectic x hx).map F.φ.φ (fun _ v => F.φ.holo_apply rfl v) F.comm
      ((StableMap.contMDiffAt le_rfl β fun hn => h.notMem_nodalPts hx
        ((isoMap_mem_nodalPts_iff F.φ).1 hn)).mdifferentiableAt one_ne_zero)
  · have h1 := IsUnstableWith.map F.symm.φ hx
    refine h.stable (F.symm.φ.φ x) ?_
    have h2 : F.symm.φ.φ '' (range β.dom.marked ∪ F.φ.φ '' A) = range α.dom.marked ∪ A := by
      rw [image_union, ← range_comp, ← image_comp]
      congr 1
      · exact congrArg range (funext F.symm.φ.marked)
      · have : F.symm.φ.φ ∘ F.φ.φ = id := funext fun x => F.φ.φ.symm_apply_apply x
        rw [this, image_id]
    rwa [h2] at h1

end GWMemoir.General

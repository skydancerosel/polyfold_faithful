import SFT.Building.BuildingIso
import GWMemoir.General.FiniteAut

/-!
# The components of a surface, and finiteness of symmetries on a stable component

* `NodedSurface.comp X p`: the component of `p` as a closed connected Riemann surface without nodal pairs.
* `NodedSurface.restr`: the restriction of an automorphism which maps the component of `p` into itself.
* `NodedSurface.IsUnstableFor X P p`: the component of `p` with the points of `P` on it is not stable, `2g + #(P ∩ C) ≤ 2`; the reading
  is that of `BuildingData.IsUnstable`.
* **`NodedSurface.finite_restr`**: on a component which is stable with the points of `P`, the restrictions of the automorphisms
  which map the component and `P` into themselves are finitely many. This is the classical theorem,
  `GWMemoir.General.finiteAutOfStableComponents`, for one component.
* **`NodedSurface.finite_of_restr`**: a set of automorphisms, closed under `f⁻¹ g`, is finite if on every component the restrictions
  of its elements which preserve all components are finitely many.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-- The derivative of the restriction of a map to an open subset which it preserves. -/
theorem mfderiv_opens_restrict {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {U : Opens S}
    {f : S → S} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f) {g : U → U} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    (h : ∀ x, (g x).1 = f x.1) (x : U) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x : E2 →L[ℝ] E2) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x.1 := by
  have h3 := mfderiv_comp x ((contMDiff_subtype_val (n := ∞) (g x)).mdifferentiableAt (by simp))
    ((hg x).mdifferentiableAt (by simp))
  have h4 := mfderiv_comp x ((hf x.1).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ, E2)) (n := ∞) x).mdifferentiableAt (by simp))
  have e1 : (Subtype.val ∘ g : U → S) = f ∘ Subtype.val := funext h
  rw [e1] at h3
  have h6 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Subtype.val : U → S) (g x) : E2 →L[ℝ] E2).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x : E2 →L[ℝ] E2) = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x.1 : E2 →L[ℝ] E2).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Subtype.val : U → S) x : E2 →L[ℝ] E2) := h3.symm.trans h4
  rw [mfderiv_opens_val, mfderiv_opens_val] at h6
  exact h6

namespace NodedSurface

variable (X : NodedSurface) (p : X.S)

/-- The component of `p`, an open subset. -/
def compSet : Opens X.S := ⟨connectedComponent p, isOpen_connectedComponent⟩

theorem mem_compSet {x : X.S} : x ∈ X.compSet p ↔ x ∈ connectedComponent p := Iff.rfl

/-- **The component of `p`** as a closed Riemann surface. -/
def comp : NodalSurface 0 where
  S := X.compSet p
  cpt := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  j := opensACS X.j (X.compSet p)
  marked := ⟨Fin.elim0, fun i => i.elim0⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag _ h := h.elim
  disjoint _ h := h.elim
  marked_not_nodal i := i.elim0
  connected := by
    have h1 : ConnectedSpace (X.compSet p) := isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := p))
    exact Quot.mk_surjective.connectedSpace continuous_quot_mk

variable {X p}

/-- The restriction of an automorphism to a component which it maps into itself. -/
def restr (f : X.Iso X) (hf : f.φ p ∈ connectedComponent p) : (X.comp p).unmarked.Iso (X.comp p).unmarked :=
  have h1 : ∀ x ∈ connectedComponent p, f.φ x ∈ connectedComponent p := fun x hx => by
    have h2 : x ∈ f.φ ⁻¹' connectedComponent (f.φ p) := by rwa [preimage_connectedComponent]
    rwa [mem_preimage, ← connectedComponent_eq hf] at h2
  have h2 : ∀ x ∈ connectedComponent p, f.symm.φ x ∈ connectedComponent p := fun x hx => by
    have h3 : f.φ (f.symm.φ x) ∈ connectedComponent (f.φ p) := by
      rwa [f.φ_symm_apply, ← connectedComponent_eq hf]
    have h4 : f.symm.φ x ∈ f.φ ⁻¹' connectedComponent (f.φ p) := h3
    rwa [preimage_connectedComponent] at h4
  { φ :=
      { toFun := fun x : X.compSet p => ⟨f.φ x.1, h1 x.1 x.2⟩
        invFun := fun x : X.compSet p => ⟨f.symm.φ x.1, h2 x.1 x.2⟩
        left_inv := fun x => Subtype.ext (f.symm_φ_apply x.1)
        right_inv := fun x => Subtype.ext (f.φ_symm_apply x.1)
        contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (X.compSet p) _).1 (f.φ.contMDiff.comp contMDiff_subtype_val)
        contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (X.compSet p) _).1 (f.symm.φ.contMDiff.comp contMDiff_subtype_val) }
    holo := fun x => by
      set g : X.compSet p → X.compSet p := fun x => ⟨f.φ x.1, h1 x.1 x.2⟩ with hg
      have hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g :=
        (ContMDiff.subtypeVal_comp_iff (X.compSet p) _).1 (f.φ.contMDiff.comp contMDiff_subtype_val)
      have h5 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x : E2 →L[ℝ] E2) = f.D x.1 :=
        mfderiv_opens_restrict f.φ.contMDiff hgs (fun _ => rfl) x
      refine ContinuousLinearMap.ext fun v => ?_
      have h9 : ∀ w, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x : E2 →L[ℝ] E2) w = f.D x.1 w := fun w => congrArg (fun T : E2 →L[ℝ] E2 => T w) h5
      exact ((h9 _).trans (f.D_J x.1 v)).trans (congrArg (X.j.J (f.φ x.1)) (h9 v).symm)
    marked := fun i => i.elim0
    nodes := image_empty _ }

theorem restr_apply (f : X.Iso X) (hf : f.φ p ∈ connectedComponent p) (x : X.compSet p) :
    (show X.compSet p from autMap (X := X.comp p) (restr f hf) x).1 = f.φ x.1 := rfl

/-! ## 2. Stable components -/

variable (X) in
/-- The component of `x` with the points of `P` is not stable. -/
def IsUnstableFor (P : Set X.S) (x : X.S) : Prop :=
  (SimplyConnectedSpace (connectedComponent x) ∧ (P ∩ connectedComponent x).ncard ≤ 2) ∨
    ((∀ (y : connectedComponent x) (a b : FundamentalGroup (connectedComponent x) y), a * b = b * a) ∧
      P ∩ connectedComponent x = ∅)

/-- A component with at least three points of `P` is stable. -/
theorem not_isUnstableFor {P : Set X.S} {x : X.S} (h : 2 < (P ∩ connectedComponent x).ncard) : ¬ X.IsUnstableFor P x := by
  rintro (⟨-, h1⟩ | ⟨-, h1⟩)
  · omega
  · rw [h1, ncard_empty] at h; omega

theorem hasStableComponents_comp {P : Set X.S} (h : ¬ X.IsUnstableFor P p) :
    HasStableComponents (X.comp p) (Subtype.val ⁻¹' P : Set (X.compSet p)) := by
  intro y hy
  have hc : ConnectedSpace (X.compSet p) := isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := p))
  have hu : connectedComponent (show X.compSet p from y) = univ := PreconnectedSpace.connectedComponent_eq_univ _
  let e : connectedComponent (show X.compSet p from y) ≃ₜ connectedComponent p :=
    (Homeomorph.setCongr hu).trans (Homeomorph.Set.univ (X.compSet p))
  have hn : (X.comp p).nodalPts = ∅ := by
    ext z; simp only [NodalSurface.nodalPts, mem_empty_iff_false, iff_false]
    rintro ⟨_, h, -⟩; exact h
  have hP : ∀ D : Set (X.compSet p), D = ∅ → ∀ C : Set (X.compSet p), C = univ →
      ((Subtype.val ⁻¹' P : Set (X.compSet p)) ∪ D) ∩ C = Subtype.val ⁻¹' P := by
    rintro _ rfl _ rfl; rw [union_empty, inter_univ]
  have hP' := hP _ hn _ hu
  have him : (Subtype.val '' (Subtype.val ⁻¹' P : Set (X.compSet p)) : Set X.S) = P ∩ connectedComponent p :=
    Subtype.image_preimage_coe _ _ |>.trans (inter_comm _ _)
  refine h ?_
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨?_, ?_⟩
    · have : SimplyConnectedSpace (connectedComponent (show X.compSet p from y)) := h1
      exact e.symm.toHomotopyEquiv.simplyConnectedSpace
    · rw [← him, ncard_image_of_injective _ Subtype.val_injective]
      exact (congrArg Set.ncard hP').symm.trans_le h2
  · refine Or.inr ⟨loops_comm e h1, ?_⟩
    rw [← him, show (Subtype.val ⁻¹' P : Set (X.compSet p)) = ∅ from hP'.symm.trans h2, image_empty]

/-- **Finiteness on a stable component.** -/
theorem finite_restr {P : Set X.S} (hP : P.Finite) (hst : ¬ X.IsUnstableFor P p) {ι : Type*} (F : ι → X.Iso X)
    (hC : ∀ i, (F i).φ p ∈ connectedComponent p) (hF : ∀ i, ∀ x ∈ P ∩ connectedComponent p, (F i).φ x ∈ P) :
    (range fun i => (connectedComponent p).domRestrict (F i).φ).Finite := by
  have h1 : (Subtype.val ⁻¹' P : Set (X.compSet p)).Finite := hP.preimage Subtype.val_injective.injOn
  have h2 : Finite (markedAut (X.comp p) (Subtype.val ⁻¹' P : Set (X.compSet p))) := by
    refine finite_markedAut finiteAutOfStableComponents (X.comp p) h1 ?_ (hasStableComponents_comp hst)
    refine disjoint_left.2 fun z _ hz => ?_
    obtain ⟨_, h, -⟩ := hz
    exact h
  have h3 : ∀ i, restr (F i) (hC i) ∈ markedAut (X.comp p) (Subtype.val ⁻¹' P : Set (X.compSet p)) := fun i => by
    refine mem_markedAut.2 ?_
    have h4 : (autMap (X := X.comp p) (restr (F i) (hC i))) '' (Subtype.val ⁻¹' P : Set (X.compSet p)) ⊆
        (Subtype.val ⁻¹' P : Set (X.compSet p)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact hF i x.1 ⟨hx, x.2⟩
    exact Set.eq_of_subset_of_ncard_le h4 (ncard_image_of_injective _ (autMap_injective _)).ge h1
  let G : ι → markedAut (X.comp p) (Subtype.val ⁻¹' P : Set (X.compSet p)) := fun i => ⟨restr (F i) (hC i), h3 i⟩
  let R : markedAut (X.comp p) (Subtype.val ⁻¹' P : Set (X.compSet p)) → connectedComponent p → X.S := fun g x =>
    (show X.compSet p from autMap (X := X.comp p) g.1 (show X.compSet p from x)).1
  refine ((toFinite (range G)).image R).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨G i, mem_range_self i, rfl⟩

/-! ## 3. From the components to the surface -/

/-- **Finiteness from finiteness on the components.** Let `A` be a set of automorphisms with `f⁻¹ g ∈ A` for `f, g ∈ A`. If for every
`p` the elements of `A` which preserve the component of `p` have finitely many restrictions to it, then `A` is finite. -/
theorem finite_of_restr {A : Set (X.Iso X)} (hA : ∀ f ∈ A, ∀ g ∈ A, g.trans f.symm ∈ A)
    (h : ∀ p : X.S, ((fun f : X.Iso X => (connectedComponent p).domRestrict f.φ) ''
      {f ∈ A | f.φ p ∈ connectedComponent p}).Finite) : A.Finite := by
  classical
  have : Finite (ConnectedComponents X.S) := inferInstance
  choose r hr using fun c : ConnectedComponents X.S => ConnectedComponents.surjective_coe c
  -- the elements which preserve all components
  set A₀ : Set (X.Iso X) := {f ∈ A | ∀ p : X.S, f.φ p ∈ connectedComponent p} with hA₀
  have h0 : A₀.Finite := by
    let R : X.Iso X → ∀ c : ConnectedComponents X.S, connectedComponent (r c) → X.S := fun f c =>
      (connectedComponent (r c)).domRestrict f.φ
    refine Set.Finite.of_finite_image (f := R) ((Set.Finite.pi fun c => h (r c)).subset ?_) fun f _ g _ hfg => ?_
    · rintro _ ⟨f, hf, rfl⟩ c -
      exact ⟨f, ⟨hf.1, hf.2 _⟩, rfl⟩
    · refine Iso.ext fun x => ?_
      have h1 : x ∈ connectedComponent (r (ConnectedComponents.mk x)) := by
        rw [← ConnectedComponents.coe_eq_coe']; exact (hr _).symm
      exact congrFun (congrFun hfg (ConnectedComponents.mk x)) ⟨x, h1⟩
  -- the permutation of the components has finitely many values
  let σ : X.Iso X → ConnectedComponents X.S → ConnectedComponents X.S := fun f c => ConnectedComponents.mk (f.φ (r c))
  refine Finite.of_finite_fibers σ (toFinite _) ?_
  rintro _ ⟨f, hf, rfl⟩
  refine (h0.preimage (f := fun g : X.Iso X => g.trans f.symm) fun g _ g' _ h => ?_).subset ?_
  · refine Iso.ext fun x => ?_
    have h1 : f.symm.φ (g.φ x) = f.symm.φ (g'.φ x) := congrArg (fun k : X.Iso X => k.φ x) h
    exact f.symm.injective h1
  · rintro g ⟨hg, hgf⟩
    refine ⟨hA f hf g hg, fun p => ?_⟩
    have h1 : p ∈ connectedComponent (r (ConnectedComponents.mk p)) := by
      rw [← ConnectedComponents.coe_eq_coe']; exact (hr _).symm
    have h2 : ∀ k : X.Iso X, k.φ p ∈ connectedComponent (k.φ (r (ConnectedComponents.mk p))) := fun k => by
      rw [← mem_preimage, preimage_connectedComponent]; exact h1
    have h3 : g.φ (r (ConnectedComponents.mk p)) ∈ connectedComponent (f.φ (r (ConnectedComponents.mk p))) :=
      ConnectedComponents.coe_eq_coe'.1 (congrFun hgf (ConnectedComponents.mk p))
    have h4 : g.φ p ∈ connectedComponent (f.φ p) := by
      have h5 := h2 g
      rw [← connectedComponent_eq h3, connectedComponent_eq (h2 f)] at h5
      exact h5
    change f.symm.φ (g.φ p) ∈ _
    rw [← preimage_connectedComponent f, mem_preimage, f.φ_symm_apply]
    exact h4

end NodedSurface

end SFT

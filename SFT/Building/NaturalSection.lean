import SFT.Building.NaturalPull
import SFT.Building.ComponentSurface

/-!
# Natural sections of `Ω^{0,1} → H¹`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Proposition 2.7.

A good deformation of a stable noded surface `α` is made from an equivariant section `s` of `Ω^{0,1}(α) → H¹(α)`. Here the sections of all surfaces are chosen at the same time, so that they agree under all
holomorphic open embeddings.

* `piece β C`: the component `C` of `β`, a surface without nodal pairs, with the points of `Z` on it as marked points.
* `natSec α`: for surfaces `α` with marked points without order, a section which commutes with isomorphisms (`natSec_iso`): one surface in each class of isomorphic surfaces has an equivariant section, and the
  others have the transported one.
* **`natS β`**: the section with `ι_C^* s(e) = s_C(ι_C^* e)` for the inclusion `ι_C` of every component.
* **`natS_pull`**: `f^* s_β(e) = s_{β'}(f^* e)` for every holomorphic open embedding `f : β' → β` with `f⁻¹(Z_β) = Z_{β'}`.
* **`exists_nhds_natS`, `mk_natS`**: if the components of `β` are stable, then `s_β` is a section with values in the forms which vanish near `Z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Complex
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface

noncomputable section

namespace SFT

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']
  {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'}

/-! ## 1. Embeddings which are onto -/

namespace HolEmb

variable (e : HolEmb k' k)

/-- An embedding which is onto as a diffeomorphism. -/
def toDiffeo (hs : Surjective e.f) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M' M ∞ where
  toFun := e.f
  invFun := e.g
  left_inv := e.left
  right_inv x := by obtain ⟨y, rfl⟩ := hs x; rw [e.left]
  contMDiff_toFun := e.smooth
  contMDiff_invFun x := by obtain ⟨y, rfl⟩ := hs x; exact e.smooth_g y

theorem isHolDiffeo_toDiffeo (hs : Surjective e.f) : IsHolDiffeo (e.toDiffeo hs) k' k := fun p => ContinuousLinearMap.ext fun v => e.holo p v

/-- `f^* A` determines `A` on the image. -/
theorem val_eq_of_pull {A B : Omega01 k} (h : e.pullΩ A = e.pullΩ B) (y : M') : A.val (e.f y) = B.val (e.f y) := by
  ext1 v
  have h1 := e.tf_pullΩ A y (tf e.g (e.f y) v)
  have h2 := e.tf_pullΩ B y (tf e.g (e.f y) v)
  rw [e.tf_tg] at h1 h2
  rw [← h1, ← h2, h]

/-- An embedding with values in an open set `U` as an embedding into `U`. -/
def corestr (U : Opens M) (h : ∀ y, e.f y ∈ U) : HolEmb k' (opensACS k U) where
  f y := ⟨e.f y, h y⟩
  g x := e.g x.1
  emb := IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal e.emb
  smooth := (ContMDiff.subtypeVal_comp_iff U _).1 e.smooth
  smooth_g y := (e.smooth_g y).comp (⟨e.f y, h y⟩ : U) (contMDiff_subtype_val _)
  left := e.left
  holo y v := by
    have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => (⟨e.f y, h y⟩ : U)) := (ContMDiff.subtypeVal_comp_iff U _).1 e.smooth
    have h1 : ∀ v, tf (fun y => (⟨e.f y, h y⟩ : U)) y v = tf e.f y v := fun v => by
      have h2 := tf_comp (f := (Subtype.val : U → M)) (h := fun y => (⟨e.f y, h y⟩ : U)) (y := y) ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)) ((hs y).mdifferentiableAt (by simp)) v
      have h3 : tf (Subtype.val : U → M) ⟨e.f y, h y⟩ = ContinuousLinearMap.id ℝ E2 := mfderiv_opens_val _
      rw [h3] at h2
      exact h2.symm
    rw [h1, h1, e.holo]; rfl

end HolEmb

/-- **`∂̄` of an extension by zero.** -/
theorem HolEmb.isDbar_ext {X X' : NodalSurface 0} {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 X'.S} (e : HolEmb k' k) (hc : IsClosed (range e.f)) {ξ : X'.S → E2} {η : X.S → E2}
    (hη : SmoothVectorField η) (h1 : ∀ y, η (e.f y) = tf e.f y (ξ y)) (h2 : ∀ x ∉ range e.f, η x = 0) {A : Omega01 k'} (h : IsDbar k' ξ A.val) : IsDbar k η (e.extΩ hc A).val := by
  refine isDbar_of_charts hη fun x => ?_
  by_cases hx : x ∈ range e.f
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨ψ, a1, a2⟩ := exists_holChart X k (e.f y)
    obtain ⟨φ, b1, b2, b3, b4⟩ := e.holChart_comp a1 a2
    obtain ⟨c1, c2⟩ := e.dbar_read hη a1 b3 (fun z hz => (b4 z).1 hz) b2
    have h3 : e.pullV η = ξ := funext fun z => by rw [HolEmb.pullV, h1, e.tg_tf]
    refine ⟨ψ, a1, a2, fun v => ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, tf e.f y w = v := ⟨_, e.tf_tg y v⟩
    rw [e.extΩ_apply hc, ← e.holo, ← c1, ← c2, ← c2, h3]
    exact h φ b1 y b2 w
  · obtain ⟨ψ, a1, a2⟩ := exists_holChart X k x
    refine ⟨ψ, a1, a2, fun v => ?_⟩
    have h3 : readVF ψ η =ᶠ[𝓝 x] readVF ψ fun _ => 0 := by
      filter_upwards [hc.isOpen_compl.mem_nhds hx] with z hz
      simp only [readVF, h2 z hz]
    rw [dC_congr h3, e.extΩ_off hc A hx]
    exact isDbar_zero (k := k) ψ a1 x a2 v

/-- An isomorphism as an embedding. -/
abbrev isoEmb {L : Type} {α β : MarkedSurface L} (g : MarkedSurface.Iso α β) : HolEmb α.X.j β.X.j := HolEmb.ofDiffeo g.holo

/-- An embedding which is onto, between surfaces without nodal pairs, as an isomorphism. -/
def isoOfEmb {L : Type} {α β : MarkedSurface L} (e : HolEmb α.X.j β.X.j) (hs : Surjective e.f) (hP : ∀ l, e.f ⁻¹' β.P l = α.P l) (hα : α.X.nodes = ∅) (hβ : β.X.nodes = ∅) :
    MarkedSurface.Iso α β :=
  ⟨{ φ := e.toDiffeo hs
     holo := e.isHolDiffeo_toDiffeo hs
     marked := fun i => i.elim0
     nodes := by rw [hα, hβ, image_empty] }, fun l => by
    change e.f '' α.P l = β.P l
    rw [← hP l, image_preimage_eq _ hs]⟩

/-! ## 2. Natural sections, up to isomorphism -/

/-- Isomorphic surfaces. -/
def markedSetoid : Setoid (MarkedSurface Unit) :=
  ⟨fun α β => Nonempty (MarkedSurface.Iso α β), fun _ => ⟨MarkedSurface.Iso.refl _⟩, fun ⟨g⟩ => ⟨g.symm⟩, fun ⟨g⟩ ⟨h⟩ => ⟨g.trans h⟩⟩

/-- The surface which is chosen in a class. -/
def markedRep (q : Quotient markedSetoid) : MarkedSurface Unit := q.out

theorem nonempty_iso_rep (α : MarkedSurface Unit) : Nonempty (MarkedSurface.Iso α (markedRep (Quotient.mk markedSetoid α))) :=
  (Quotient.exact (Quotient.out_eq (Quotient.mk markedSetoid α)) : markedSetoid.r _ _).elim fun g => ⟨g.symm⟩

open Classical in
/-- An equivariant section, if the surface is stable, and `0` if not. -/
def repSec (R : MarkedSurface Unit) : R.H1 →ₗ[ℂ] Omega01 R.X.j :=
  if h : R.Admissible ∧ Finite R.Aut then haveI := h.2; (exists_equivariant_section h.1).choose else 0

theorem repSec_spec {R : MarkedSurface Unit} (h1 : R.Admissible) (h2 : R.IsStable) :
    ∃ U : Set R.X.S, IsOpen U ∧ R.Z ⊆ U ∧ (∀ e, H1.mk _ _ (repSec R e) = e) ∧ ∀ e, ∀ x ∈ U, (repSec R e).val x = 0 := by
  have h : R.Admissible ∧ Finite R.Aut := ⟨h1, h2⟩
  have := h.2
  obtain ⟨U, a1, a2, a3, a4, -⟩ := (exists_equivariant_section h.1).choose_spec
  rw [repSec, dif_pos h]
  exact ⟨U, a1, a2, a3, a4⟩

theorem repSec_act {R : MarkedSurface Unit} (g : R.Aut) (e : R.H1) : repSec R (R.act g e) = pushAut g (repSec R e) := by
  by_cases h : R.Admissible ∧ Finite R.Aut
  · have := h.2
    obtain ⟨U, -, -, -, -, a5⟩ := (exists_equivariant_section h.1).choose_spec
    rw [repSec, dif_pos h]
    exact a5 g e
  · rw [repSec, dif_neg h]; exact (map_zero (pushAut g)).symm

theorem repSec_iso {R : MarkedSurface Unit} (g : MarkedSurface.Iso R R) (e : R.H1) :
    repSec R ((isoEmb g).pullH g.mapsTo_Z e) = (isoEmb g).pullΩ (repSec R e) := by
  have h1 := repSec_act g.symm.aut e
  have h2 : R.act g.symm.aut e = (isoEmb g).pullH g.mapsTo_Z e :=
    (HolEmb.map_eq_pull (autIso g.symm.aut).holo (autIso g.symm.aut).symm.mapsTo_Z e).trans (HolEmb.pullH_congr (fun _ => rfl) _ _ e)
  rw [h2] at h1
  exact h1.trans ((HolEmb.push_eq_pull (autIso g.symm.aut).holo _).trans (HolEmb.pullΩ_congr (fun _ => rfl) _))

section Via

variable {α β : MarkedSurface Unit}

/-- The section transported by `u : α → R`. -/
def secVia (R : MarkedSurface Unit) (u : MarkedSurface.Iso α R) : α.H1 →ₗ[ℂ] Omega01 α.X.j :=
  (isoEmb u).pullΩ ∘ₗ repSec R ∘ₗ (isoEmb u.symm).pullH u.symm.mapsTo_Z

theorem secVia_iso (R : MarkedSurface Unit) (u : MarkedSurface.Iso α R) (v : MarkedSurface.Iso β R) (f : MarkedSurface.Iso α β) (e : β.H1) :
    (isoEmb f).pullΩ (secVia R v e) = secVia R u ((isoEmb f).pullH f.mapsTo_Z e) := by
  let g : MarkedSurface.Iso R R := (u.symm.trans f).trans v
  set e₀ := (isoEmb v.symm).pullH v.symm.mapsTo_Z e with he₀
  have h1 : (isoEmb u.symm).pullH u.symm.mapsTo_Z ((isoEmb f).pullH f.mapsTo_Z e) = (isoEmb g).pullH g.mapsTo_Z e₀ := by
    rw [he₀, ← HolEmb.pullH_comp (isoEmb f) (isoEmb u.symm) f.mapsTo_Z u.symm.mapsTo_Z (u.symm.trans f).mapsTo_Z,
      ← HolEmb.pullH_comp (isoEmb v.symm) (isoEmb g) v.symm.mapsTo_Z g.mapsTo_Z (g.trans v.symm).mapsTo_Z]
    exact HolEmb.pullH_congr (fun y => (v.symm_apply_apply (f.φ (u.symm.φ y))).symm) _ _ e
  change (isoEmb f).pullΩ ((isoEmb v).pullΩ (repSec R e₀)) = (isoEmb u).pullΩ (repSec R ((isoEmb u.symm).pullH u.symm.mapsTo_Z ((isoEmb f).pullH f.mapsTo_Z e)))
  rw [h1, repSec_iso, ← HolEmb.pullΩ_comp, ← HolEmb.pullΩ_comp]
  refine HolEmb.pullΩ_congr (fun y => ?_) _
  change v.φ (f.φ y) = v.φ (f.φ (u.symm.φ (u.φ y)))
  rw [u.symm_apply_apply]

/-- **The natural section on surfaces with marked points without order.** -/
def natSec (α : MarkedSurface Unit) : α.H1 →ₗ[ℂ] Omega01 α.X.j := secVia (markedRep (Quotient.mk markedSetoid α)) (nonempty_iso_rep α).some

theorem isoEmb_refl_pullΩ (A : Omega01 α.X.j) : (isoEmb (MarkedSurface.Iso.refl α)).pullΩ A = A := Omega01.ext fun y v => by
  have h : ∀ v, tf (isoEmb (MarkedSurface.Iso.refl α)).f y v = v := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_id (I := 𝓘(ℝ, E2)) (x := y))
  have h1 := (isoEmb (MarkedSurface.Iso.refl α)).tf_pullΩ A y v
  rw [h, h] at h1
  exact h1

theorem isoEmb_refl_pullH (hZ : MapsTo (isoEmb (MarkedSurface.Iso.refl α)).f α.Z α.Z) (a : α.H1) : (isoEmb (MarkedSurface.Iso.refl α)).pullH hZ a = a := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
  exact congrArg (H1.mk _ _) (isoEmb_refl_pullΩ A)

theorem natSec_eq {q : Quotient markedSetoid} (hq : q = Quotient.mk markedSetoid β) (v : MarkedSurface.Iso β (markedRep q)) (e : β.H1) : natSec β e = secVia (markedRep q) v e := by
  subst hq
  have h := secVia_iso _ v (nonempty_iso_rep β).some (MarkedSurface.Iso.refl β) e
  exact ((isoEmb_refl_pullΩ _).symm.trans h).trans (congrArg _ (isoEmb_refl_pullH _ e))

/-- **The natural section commutes with isomorphisms.** -/
theorem natSec_iso (f : MarkedSurface.Iso α β) (e : β.H1) : (isoEmb f).pullΩ (natSec β e) = natSec α ((isoEmb f).pullH f.mapsTo_Z e) := by
  have hq : Quotient.mk markedSetoid α = Quotient.mk markedSetoid β := Quotient.sound (s := markedSetoid) ⟨f⟩
  let u := (nonempty_iso_rep α).some
  rw [natSec_eq hq (f.symm.trans u) e]
  exact secVia_iso _ u _ f e

theorem secVia_spec {R : MarkedSurface Unit} (u : MarkedSurface.Iso α R) (h1 : α.Admissible) (h2 : α.IsStable) :
    ∃ U : Set α.X.S, IsOpen U ∧ α.Z ⊆ U ∧ (∀ e, H1.mk _ _ (secVia R u e) = e) ∧ ∀ e, ∀ x ∈ U, (secVia R u e).val x = 0 := by
  have hR : R.Admissible := by
    refine ⟨u.image_marks ▸ h1.finite.image _, fun l l' h => (h (Subsingleton.elim l l')).elim, disjoint_left.2 fun x hx hn => ?_⟩
    rw [← u.image_marks] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have h3 := (nodalMap u.symm.1 ⟨u.φ y, hn⟩).2
    change u.symm.φ (u.φ y) ∈ _ at h3
    rw [u.symm_apply_apply] at h3
    exact disjoint_left.1 h1.off_nodes hy h3
  obtain ⟨U, a1, a2, a3, a4⟩ := repSec_spec hR (h2.of_iso u)
  refine ⟨u.φ ⁻¹' U, a1.preimage u.φ.continuous, fun x hx => a2 (u.mapsTo_Z hx), fun e => ?_, fun e x hx => ?_⟩
  · have e1 : H1.mk _ α.Z (secVia R u e) = (isoEmb u).pullH u.mapsTo_Z (H1.mk _ _ (repSec R ((isoEmb u.symm).pullH u.symm.mapsTo_Z e))) := rfl
    rw [e1, a3, ← HolEmb.pullH_comp _ _ _ _ (u.trans u.symm).mapsTo_Z]
    exact Eq.trans (HolEmb.pullH_congr (e' := isoEmb (MarkedSurface.Iso.refl α)) (fun y => u.symm_apply_apply y) _ (MarkedSurface.Iso.refl α).mapsTo_Z e) (isoEmb_refl_pullH _ e)
  · exact HolEmb.pullΩ_eq_zero (isoEmb u) (a4 _ _ hx)

theorem natSec_spec (h1 : α.Admissible) (h2 : α.IsStable) :
    ∃ U : Set α.X.S, IsOpen U ∧ α.Z ⊆ U ∧ (∀ e, H1.mk _ _ (natSec α e) = e) ∧ ∀ e, ∀ x ∈ U, (natSec α e).val x = 0 := secVia_spec _ h1 h2

end Via

/-! ## 3. The components -/

section Pieces

variable (X : NodalSurface 0) (C : ConnectedComponents X.S)

/-- The component `C`, an open set. -/
def compO : Opens X.S := ⟨connectedComponent (Quotient.out C : X.S), haveI : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S; isOpen_connectedComponent⟩

variable {X C}

theorem mem_compO {x : X.S} : x ∈ compO X C ↔ ConnectedComponents.mk x = C := by
  have h : ConnectedComponents.mk (Quotient.out C : X.S) = C := Quotient.out_eq C
  change x ∈ connectedComponent (Quotient.out C : X.S) ↔ _
  rw [← ConnectedComponents.coe_eq_coe', h]

variable (X C)

/-- The component as a closed surface without nodal pairs. -/
def compX : NodalSurface 0 where
  S := compO X C
  cpt := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  j := opensACS X.j (compO X C)
  marked := ⟨Fin.elim0, fun i => i.elim0⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag _ h := h.elim
  disjoint _ h := h.elim
  marked_not_nodal i := i.elim0
  connected := by
    have h1 : ConnectedSpace (compO X C) := isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := (Quotient.out C : X.S)))
    exact Quot.mk_surjective.connectedSpace continuous_quot_mk

/-- The inclusion of the component. -/
def compι : HolEmb (compX X C).j X.j := HolEmb.ofOpens X.j (compO X C) ⟨Quotient.out C, mem_connectedComponent⟩

variable {X C}

theorem mem_range_compι {x : X.S} : x ∈ range (compι X C).f ↔ ConnectedComponents.mk x = C := by
  rw [← mem_compO]
  exact ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

theorem mk_compι (y : (compX X C).S) : ConnectedComponents.mk ((compι X C).f y) = C := mem_range_compι.1 ⟨y, rfl⟩

theorem isClosed_range_compι : IsClosed (range (compι X C).f) := by
  have h : range (compι X C).f = connectedComponent (Quotient.out C : X.S) := by
    ext x; rw [mem_range_compι, ← mem_compO]; rfl
  rw [h]; exact isClosed_connectedComponent

instance : ConnectedSpace (compX X C).S := isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := (Quotient.out C : X.S)))

/-- A form is given by its restrictions to the components. -/
theorem omega_ext_comp {A B : Omega01 X.j} (h : ∀ C, (compι X C).pullΩ A = (compι X C).pullΩ B) : A = B := Omega01.ext fun x v => by
  obtain ⟨y, hy⟩ := mem_range_compι.2 (rfl : ConnectedComponents.mk x = ConnectedComponents.mk x)
  have h1 := (compι X _).val_eq_of_pull (h (ConnectedComponents.mk x)) y
  rw [hy] at h1
  rw [h1]

theorem pull_patchΩ (A : ConnectedComponents X.S → Omega01 X.j) (C : ConnectedComponents X.S) : (compι X C).pullΩ (patchΩ A) = (compι X C).pullΩ (A C) := Omega01.ext fun y v => by
  refine (compι X C).tf_inj y ?_
  rw [HolEmb.tf_pullΩ, HolEmb.tf_pullΩ, patchΩ_val, mk_compι]

end Pieces

section Natural

variable {L L' : Type} (β : MarkedSurface L)

/-- **The component `C` with the points of `Z` on it.** -/
abbrev piece (C : ConnectedComponents β.X.S) : MarkedSurface Unit := ⟨compX β.X C, fun _ => (compι β.X C).f ⁻¹' β.Z⟩

theorem piece_marks (C : ConnectedComponents β.X.S) : (piece β C).marks = (compι β.X C).f ⁻¹' β.Z := iUnion_const _

theorem piece_nodal (C : ConnectedComponents β.X.S) : nodalPts (piece β C).X = ∅ := by
  ext z; simp only [mem_empty_iff_false, iff_false]
  rintro ⟨_, h, -⟩; exact h

theorem piece_Z (C : ConnectedComponents β.X.S) : (piece β C).Z = (compι β.X C).f ⁻¹' β.Z := by
  rw [MarkedSurface.Z, piece_marks, piece_nodal, union_empty]

theorem mapsTo_piece (C : ConnectedComponents β.X.S) : MapsTo (compι β.X C).f (piece β C).Z β.Z := fun x hx => by rwa [piece_Z] at hx

variable {β}

theorem admissible_piece (h : β.Admissible) (C : ConnectedComponents β.X.S) : (piece β C).Admissible where
  finite := by rw [piece_marks]; exact (finite_Z h).preimage (compι β.X C).inj.injOn
  disjoint l l' h := (h (Subsingleton.elim l l')).elim
  off_nodes := by rw [piece_nodal]; exact disjoint_empty _

/-- The components are stable, if this is so in the sense of the genus and the number of special points. -/
theorem isStable_piece (h : β.Admissible) (hst : HasStableComponents β.X β.marks) (C : ConnectedComponents β.X.S) : (piece β C).IsStable := by
  refine isStable_of_components (admissible_piece h C) ?_
  rw [piece_marks]
  exact NodedSurface.hasStableComponents_comp (X := NodedSurface.ofNodal β.X) (p := (Quotient.out C : β.X.S)) (P := β.Z) (hst (Quotient.out C))

variable (β)

/-- **The natural section of `Ω^{0,1}(β) → H¹(β)`**: on the component `C` it is `natSec` of `C`. -/
def natS : β.H1 →ₗ[ℂ] Omega01 β.X.j where
  toFun e := patchΩ fun C => (compι β.X C).extΩ isClosed_range_compι (natSec (piece β C) ((compι β.X C).pullH (mapsTo_piece β C) e))
  map_add' e e' := omega_ext_comp fun C => by
    rw [map_add, pull_patchΩ, pull_patchΩ, pull_patchΩ, HolEmb.pull_extΩ, HolEmb.pull_extΩ, HolEmb.pull_extΩ, map_add, map_add]
  map_smul' z e := omega_ext_comp fun C => by
    rw [RingHom.id_apply, map_smul, pull_patchΩ, pull_patchΩ, HolEmb.pull_extΩ, HolEmb.pull_extΩ, map_smul, map_smul]

/-- **The characterization of the natural section.** -/
theorem compι_natS (C : ConnectedComponents β.X.S) (e : β.H1) : (compι β.X C).pullΩ (natS β e) = natSec (piece β C) ((compι β.X C).pullH (mapsTo_piece β C) e) := by
  change (compι β.X C).pullΩ (patchΩ fun C => (compι β.X C).extΩ isClosed_range_compι (natSec (piece β C) ((compι β.X C).pullH (mapsTo_piece β C) e))) = _
  rw [pull_patchΩ, HolEmb.pull_extΩ]

variable {β}

/-- **It is a section.** -/
theorem mk_natS (h : β.Admissible) (hst : ∀ C, (piece β C).IsStable) (e : β.H1) : H1.mk _ _ (natS β e) = e := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ e
  have h1 : ∀ C, ∃ ξ ∈ Gamma0 (piece β C).Z, IsDbar (piece β C).X.j ξ (natSec (piece β C) (H1.mk _ _ ((compι β.X C).pullΩ A)) - (compι β.X C).pullΩ A).val := fun C => by
    obtain ⟨U, -, -, a, -⟩ := natSec_spec (admissible_piece h C) (hst C)
    exact H1.mk_eq_zero.1 ((map_sub (imDbar _ _).mkQ _ _).trans (sub_eq_zero.2 (a _)))
  choose ξ hξ hd using h1
  have h2 : ∀ C, ∃ η ∈ Gamma0 β.Z, (∀ y, η ((compι β.X C).f y) = tf (compι β.X C).f y (ξ C y)) ∧ ∀ x ∉ range (compι β.X C).f, η x = 0 := fun C =>
    (compι β.X C).exists_extV isClosed_range_compι (by rw [← piece_Z]; exact hξ C)
  choose η hη hη1 hη2 using h2
  have h3 : natS β (H1.mk _ _ A) - A = patchΩ fun C => (compι β.X C).extΩ isClosed_range_compι (natSec (piece β C) (H1.mk _ _ ((compι β.X C).pullΩ A)) - (compι β.X C).pullΩ A) :=
    omega_ext_comp fun C => by
      rw [map_sub, compι_natS, pull_patchΩ, HolEmb.pull_extΩ]; rfl
  have h4 : H1.mk _ β.Z (natS β (H1.mk _ _ A) - A) = 0 := H1.mk_eq_zero.2 ⟨patchV η, patchV_mem hη, h3 ▸ isDbar_patch fun C =>
    (compι β.X C).isDbar_ext isClosed_range_compι (hη C).1 (hη1 C) (hη2 C) (hd C)⟩
  exact sub_eq_zero.1 ((map_sub (imDbar _ β.Z).mkQ _ _).symm.trans h4)

/-- **Its values vanish near `Z`.** -/
theorem exists_nhds_natS (h : β.Admissible) (hst : ∀ C, (piece β C).IsStable) : ∃ U : Set β.X.S, IsOpen U ∧ β.Z ⊆ U ∧ ∀ e, ∀ x ∈ U, (natS β e).val x = 0 := by
  choose U a1 a2 a3 a4 using fun C => natSec_spec (admissible_piece h C) (hst C)
  refine ⟨⋃ C, (compι β.X C).f '' U C, isOpen_iUnion fun C => (compι β.X C).emb.isOpenMap _ (a1 C), fun x hx => ?_, fun e x hx => ?_⟩
  · obtain ⟨y, hy⟩ := mem_range_compι.2 (rfl : ConnectedComponents.mk x = ConnectedComponents.mk x)
    exact mem_iUnion.2 ⟨_, y, a2 _ (by rw [piece_Z, mem_preimage, hy]; exact hx), hy⟩
  · obtain ⟨C, y, hy, rfl⟩ := mem_iUnion.1 hx
    ext1 v
    have h1 := (compι β.X C).tf_pullΩ (natS β e) y (tf (compι β.X C).g ((compι β.X C).f y) v)
    rw [HolEmb.tf_tg, compι_natS] at h1
    rw [← h1, a4 C _ y hy]
    exact map_zero _

/-- **The components of the source of a holomorphic open embedding are isomorphic to components of the target.** -/
theorem exists_piece_iso {β' : MarkedSurface L'} (f : HolEmb β'.X.j β.X.j) (hZ : f.f ⁻¹' β.Z = β'.Z) (C' : ConnectedComponents β'.X.S) :
    ∃ (C : ConnectedComponents β.X.S) (g : MarkedSurface.Iso (piece β' C') (piece β C)), ∀ y, (compι β.X C).f (g.φ y) = f.f ((compι β'.X C').f y) := by
  obtain ⟨y₀⟩ : Nonempty (compX β'.X C').S := inferInstance
  let q := f.comp (compι β'.X C')
  have h1 : ∀ y, q.f y ∈ compO β.X (ConnectedComponents.mk (q.f y₀)) := fun y => mem_compO.2 (ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_range q.smooth.continuous).subset_connectedComponent ⟨y₀, rfl⟩ ⟨y, rfl⟩))
  let g : HolEmb (compX β'.X C').j (compX β.X (ConnectedComponents.mk (q.f y₀))).j := q.corestr _ h1
  have hs : Surjective g.f := by
    have h2 : IsClopen (range g.f) := ⟨(isCompact_range g.smooth.continuous).isClosed, g.emb.isOpen_range⟩
    exact range_eq_univ.1 (h2.eq_univ ⟨_, y₀, rfl⟩)
  refine ⟨_, isoOfEmb (α := piece β' C') (β := piece β _) g hs (fun _ => ?_) rfl rfl, fun y => rfl⟩
  change (fun y => f.f ((compι β'.X C').f y)) ⁻¹' β.Z = (compι β'.X C').f ⁻¹' β'.Z
  rw [← hZ]; rfl

/-- **The sections of all surfaces agree under holomorphic open embeddings** `f` with `f⁻¹(Z_β) = Z_{β'}`. -/
theorem natS_pull {β' : MarkedSurface L'} (f : HolEmb β'.X.j β.X.j) (hZ : f.f ⁻¹' β.Z = β'.Z) (hZ' : MapsTo f.f β'.Z β.Z) (e : β.H1) :
    f.pullΩ (natS β e) = natS β' (f.pullH hZ' e) := omega_ext_comp fun C' => by
  obtain ⟨C, g, hg⟩ := exists_piece_iso f hZ C'
  have h0 : MapsTo ((compι β.X C).comp (isoEmb g)).f (piece β' C').Z β.Z := (mapsTo_piece β C).comp g.mapsTo_Z
  have h0' : MapsTo (f.comp (compι β'.X C')).f (piece β' C').Z β.Z := hZ'.comp (mapsTo_piece β' C')
  calc (compι β'.X C').pullΩ (f.pullΩ (natS β e)) = (f.comp (compι β'.X C')).pullΩ (natS β e) := (HolEmb.pullΩ_comp _ _ _).symm
    _ = ((compι β.X C).comp (isoEmb g)).pullΩ (natS β e) := HolEmb.pullΩ_congr (fun y => (hg y).symm) _
    _ = (isoEmb g).pullΩ (natSec (piece β C) ((compι β.X C).pullH (mapsTo_piece β C) e)) := by rw [HolEmb.pullΩ_comp, compι_natS]
    _ = natSec (piece β' C') ((isoEmb g).pullH g.mapsTo_Z ((compι β.X C).pullH (mapsTo_piece β C) e)) := natSec_iso g _
    _ = natSec (piece β' C') ((compι β'.X C').pullH (mapsTo_piece β' C') (f.pullH hZ' e)) := by
      refine congrArg (natSec (piece β' C')) ?_
      rw [← HolEmb.pullH_comp _ _ _ _ h0, ← HolEmb.pullH_comp _ _ _ _ h0']
      exact HolEmb.pullH_congr hg _ _ e
    _ = _ := (compι_natS β' C' _).symm

end Natural

end SFT

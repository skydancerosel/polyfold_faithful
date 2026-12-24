import GWMemoir.General.FiniteAutRigid
import GWMemoir.General.FiniteAutFlat

/-!
# A noded Riemann surface with stable components has a finite automorphism group

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definition 1.3 (p. 3), and the use of the finiteness in Definition 3.1 and Lemma 3.2
(pp. 61, 62).  The theorem is classical: Hurwitz for genus at least two, and the cases of genus one
with a special point and of genus zero with three special points.

The proof does not use the genus.  A component `C` is a sphere, or it carries a holomorphic
`1`-form `α ≠ 0` (`form_or_sphere`).

* On a sphere an automorphism with three fixed points is the identity.
* If `α ≠ 0`, the automorphisms are equicontinuous, so among infinitely many of them there are two
  whose quotient `h ≠ id` is close to the identity (`exists_close_pair`).  Then `∫_x^{h(x)} α` is a
  constant, and `h = id` if `h` has a fixed point or if `α` has a zero (`exists_rigid_cover`).
* If `α` has no zeros, `C` is a closed flat surface and `π₁(C)` is abelian
  (`FlatAtlas.fundamentalGroup_comm`); so `C` has a special point if it is stable.

## Main results

* `comm_of_no_zeros`: a component with a holomorphic form without zeros has an abelian fundamental
  group.
* **`finite_restrictions`**: on a stable component the automorphisms which preserve the component
  and fix its special points have finitely many restrictions.
* **`finiteAutOfStableComponents`**: `FiniteAutOfStableComponents`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {p : X.S} {P : X.S → X.S → ℂ}

/-! ## 1. Forms without zeros -/

/-- The chart of a component given by a primitive which is injective near the point. -/
theorem exists_flatChart (hP : LocalForm X p P) (y : connectedComponent p)
    (hi : LocInj (P y) y.1) : ∃ e : OpenPartialHomeomorph (connectedComponent p) ℂ,
      y ∈ e.source ∧ (∀ x, e x = P y x.1) ∧ ∀ x ∈ e.source, IsPrimAt P y x.1 := by
  classical
  obtain ⟨U₀, hU₀, hinj⟩ := hi
  obtain ⟨U, hUs, hUo, hyU⟩ := mem_nhds_iff.1 (inter_mem hU₀ (hP.co y.1 y.2))
  set V : Set (connectedComponent p) := Subtype.val ⁻¹' U with hV
  have hVo : IsOpen V := hUo.preimage continuous_subtype_val
  set f : connectedComponent p → ℂ := fun x => P y x.1 with hf
  have hhol : ∀ x ∈ V, P1uaHolAt X (P y) x.1 := fun x hx => (hUs hx).2.hol hP x.2
  have hfi : InjOn f V := fun a ha b hb hab => Subtype.ext (hinj (hUs ha).1 (hUs hb).1 hab)
  have hfc : ContinuousOn f V := fun x hx =>
    ((hhol x hx).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
  have hopen : ∀ x ∈ V, 𝓝 (f x) ≤ map f (𝓝 x) := by
    intro x hx
    obtain ⟨φ, hφ, hxφ, ha⟩ := hhol x hx
    rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      have h1 : LocInj (P y) x.1 := ⟨U, hUo.mem_nhds hx, fun a ha b hb hab =>
        hinj (hUs ha).1 (hUs hb).1 hab⟩
      refine h1.not_locConst ?_
      filter_upwards [φ.open_source.mem_nhds hxφ, (φ.continuousAt hxφ).eventually h] with z hz hz1
      rwa [φ.left_inv hz, φ.left_inv hxφ] at hz1
    · rw [φ.left_inv hxφ] at h
      intro B hB
      refine h ?_
      have h2 := φ.continuousAt_symm (φ.map_source hxφ)
      rw [ContinuousAt, φ.left_inv hxφ] at h2
      have h3 : ∀ᶠ z in 𝓝 x.1, P y z ∈ B := by
        have h4 : f ⁻¹' B ∈ 𝓝 x := hB
        rw [nhds_subtype_eq_comap, mem_comap] at h4
        obtain ⟨B', hB', h5⟩ := h4
        filter_upwards [hB', (p1ut_isOpen_comp X p).mem_nhds x.2] with z h6 h7
        exact h5 (show (⟨z, h7⟩ : connectedComponent p) ∈ Subtype.val ⁻¹' B' from h6)
      exact h2.eventually h3
  have hom : IsOpenMap fun z : V => f z.1 := IsOpenMap.of_nhds_le fun x => by
    rw [show (fun z : V => f z.1) = f ∘ Subtype.val from rfl, ← map_map,
      map_nhds_subtype_coe_eq_nhds x.2 (hVo.mem_nhds x.2)]
    exact hopen x.1 x.2
  let e : OpenPartialHomeomorph (connectedComponent p) ℂ :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hfi.toPartialEquiv f V) hfc hom hVo
  exact ⟨e, hyU, fun x => rfl, fun x hx => (hUs hx).2⟩

/-- **A component with a holomorphic form without zeros has an abelian fundamental group.** -/
theorem comm_of_no_zeros (hP : LocalForm X p P)
    (hi : ∀ y ∈ connectedComponent p, LocInj (P y) y) (y : connectedComponent p)
    (a b : FundamentalGroup (connectedComponent p) y) : a * b = b * a := by
  choose e hmem he hprim using fun y : connectedComponent p => exists_flatChart hP y (hi y.1 y.2)
  let A : FlatAtlas (connectedComponent p) :=
    { e := e
      mem := hmem
      trans := fun q q' z hz hz' => by
        obtain ⟨c, hc⟩ := hprim q z hz
        obtain ⟨c', hc'⟩ := hprim q' z hz'
        refine ⟨c - c', continuous_subtype_val.continuousAt.eventually
          (p := fun w => P q w = P q' w + (c - c')) ?_ |>.mono fun w hw => ?_⟩
        · filter_upwards [hc, hc'] with w h1 h2
          rw [h1, h2]; ring
        · rw [he, he]; exact hw }
  exact A.fundamentalGroup_comm y a b

/-! ## 2. One component -/

theorem isCompMap_iso (f : X.Iso X) (hf : f.φ p ∈ connectedComponent p) : IsCompMap X p f.φ :=
  ⟨isHolSelfMap_iso f, mapsTo_component f.φ.continuous hf⟩

lemma inv_mem_component (f : X.Iso X) (hf : f.φ p ∈ connectedComponent p) :
    f⁻¹.φ p ∈ connectedComponent p := by
  have h1 := f⁻¹.φ.continuous.mapsTo_connectedComponent (f.φ p)
  rw [iso_inv_apply_self, ← connectedComponent_eq hf] at h1
  have h2 := h1 mem_connectedComponent
  exact h2

/-- **On a stable component the automorphisms which preserve the component and fix its special
points have finitely many restrictions.** -/
theorem finite_restrictions (hst : ¬ X.IsUnstableComponent p) {ι : Type*} (F : ι → X.Iso X)
    (hC : ∀ i, (F i).φ p ∈ connectedComponent p)
    (hfix : ∀ i, ∀ x ∈ X.special ∩ connectedComponent p, (F i).φ x = x) :
    (range fun i => (connectedComponent p).domRestrict (F i).φ).Finite := by
  rcases form_or_sphere X p with ⟨P, hP, hne⟩ | ⟨g, hg⟩
  · by_contra hinf
    -- a fixed point or a zero of the form
    obtain ⟨z₀, hz₀, hz⟩ : ∃ z₀ ∈ connectedComponent p,
        (∀ i, (F i).φ z₀ = z₀) ∨ ¬ LocInj (P z₀) z₀ := by
      by_contra hcon
      push Not at hcon
      refine hst (Or.inr ⟨comm_of_no_zeros hP fun y hy => (hcon y hy).2, ?_⟩)
      refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨i, hi⟩ := (hcon x hx.2).1
      exact hi (hfix i x hx)
    obtain ⟨W, hW, hrig⟩ := exists_rigid_cover hP hne hz₀
    obtain ⟨i, j, ⟨x, hx, hxij⟩, hcl⟩ := exists_close_pair hP hne hW (fun i => (F i).φ)
      (fun i => isCompMap_iso (F i) (hC i)) hinf
    have hinv := isCompMap_iso _ (inv_mem_component (F i) (hC i))
    have hh : (F j * (F i)⁻¹).φ p ∈ connectedComponent p :=
      (isCompMap_iso (F j) (hC j)).maps (hinv.maps mem_connectedComponent)
    have key := hrig (F j * (F i)⁻¹).φ (isCompMap_iso _ hh) (fun y hy => ?_) ?_ ((F i).φ x)
      ((isCompMap_iso (F i) (hC i)).maps hx)
    · rw [iso_mul_apply, iso_inv_apply_self] at key
      exact hxij key.symm
    · obtain ⟨q, hq, h1, h2⟩ := hcl _ (hinv.maps hy)
      rw [iso_apply_inv_self] at h1
      exact ⟨q, hq, h1, h2⟩
    · refine hz.imp_left fun h => ?_
      have h1 : (F i)⁻¹.φ z₀ = z₀ := by
        conv_lhs => rw [← h i]
        exact iso_inv_apply_self _ _
      rw [iso_mul_apply, h1, h j]
  · have hsc := simplyConnected_of_par hg
    have h3 : 2 < (X.special ∩ connectedComponent p).ncard := by
      by_contra hcon
      exact hst (Or.inl ⟨hsc, not_lt.1 hcon⟩)
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      (two_lt_ncard_iff (X.special_finite.subset inter_subset_left)).1 h3
    have hCa : connectedComponent p = connectedComponent a := connectedComponent_eq ha.2
    refine (finite_singleton ((connectedComponent p).domRestrict id)).subset ?_
    rintro _ ⟨i, rfl⟩
    refine mem_singleton_iff.2 (funext fun x => ?_)
    refine eqOn_id_of_three_fixed (p := a) (a := b) (b := c) ?_ (F i) (hfix i a ha)
      (hCa ▸ hb.2) (hCa ▸ hc.2) hab.symm hac.symm hbc (hfix i b hb) (hfix i c hc) x.1 (hCa ▸ x.2)
    rw [← hCa]; exact hsc

/-! ## 3. The theorem -/

theorem aut_mem_special (f : X.Iso X) {x : X.S} (hx : x ∈ X.special) : f.φ x ∈ X.special := by
  rcases hx with ⟨i, rfl⟩ | ⟨q, hq, hxq⟩
  · exact Or.inl ⟨i, (f.marked i).symm⟩
  · refine Or.inr ⟨Sym2.map f.φ q, ?_, Sym2.mem_map.2 ⟨x, hxq, rfl⟩⟩
    have h1 : Sym2.map f.φ q ∈ Sym2.map f.φ '' X.nodes := mem_image_of_mem _ hq
    rwa [f.nodes] at h1

/-- **The automorphism group of a noded Riemann surface with stable components is finite.** -/
theorem isStable_of_stable_components (X : NodalSurface m)
    (hst : ∀ x, ¬ X.IsUnstableComponent x) : X.IsStable := by
  classical
  have hloc : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hfc : Finite (ConnectedComponents X.S) := inferInstance
  have := X.special_finite.to_subtype
  -- the action on the components and on the special points
  let R : X.Iso X → (ConnectedComponents X.S → ConnectedComponents X.S) ×
      (X.special → X.special) := fun f =>
    (f.φ.continuous.connectedComponentsMap, fun x => ⟨f.φ x.1, aut_mem_special f x.2⟩)
  refine finite_univ_iff.1 (Finite.of_finite_fibers R (toFinite _) ?_)
  rintro _ ⟨f₀, -, rfl⟩
  -- the quotients by `f₀` preserve the components and fix the special points
  let ι := (univ ∩ R ⁻¹' {R f₀} : Set (X.Iso X))
  let F : ι → X.Iso X := fun f => f₀⁻¹ * f.1
  have hR : ∀ f : ι, R f.1 = R f₀ := fun f => f.2.2
  have hsp : ∀ (f : ι), ∀ x ∈ X.special, (F f).φ x = x := fun f x hx => by
    have h1 : f.1.φ x = f₀.φ x :=
      congrArg Subtype.val (congrFun (congrArg Prod.snd (hR f)) ⟨x, hx⟩)
    change (f₀⁻¹ * f.1).φ x = x
    rw [iso_mul_apply, h1, iso_inv_apply_self]
  have hcomp : ∀ (f : ι) (x : X.S), (F f).φ x ∈ connectedComponent x := fun f x => by
    have h1 : (ConnectedComponents.mk (f.1.φ x)) = ConnectedComponents.mk (f₀.φ x) :=
      congrFun (congrArg Prod.fst (hR f)) (ConnectedComponents.mk x)
    have h2 : connectedComponent (f.1.φ x) = connectedComponent (f₀.φ x) :=
      ConnectedComponents.coe_eq_coe.1 h1
    have h3 := f₀⁻¹.φ.continuous.mapsTo_connectedComponent (f₀.φ x)
    rw [iso_inv_apply_self] at h3
    exact h3 (h2 ▸ mem_connectedComponent)
  -- an automorphism is determined by its restrictions to the components
  have hfin : ∀ c : ConnectedComponents X.S, Finite (range fun f : ι =>
      (connectedComponent c.out).domRestrict (F f).φ) := fun c =>
    (finite_restrictions (hst c.out) F (fun f => hcomp f c.out)
      fun f x hx => hsp f x hx.1).to_subtype
  refine finite_coe_iff.1 (Finite.of_injective
    (fun (f : ι) (c : ConnectedComponents X.S) => (⟨_, mem_range_self f⟩ : range fun f : ι =>
      (connectedComponent c.out).domRestrict (F f).φ)) fun f g hfg => ?_)
  have h1 : F f = F g := NodalSurface.Iso.ext fun x => by
    have h2 := congrArg Subtype.val (congrFun hfg (ConnectedComponents.mk x))
    have hx : x ∈ connectedComponent (Quotient.out (ConnectedComponents.mk x)) := by
      rw [p1so_out_comp]; exact mem_connectedComponent
    exact congrFun h2 ⟨x, hx⟩
  exact Subtype.ext (mul_left_cancel h1)

/-- **The classical finiteness theorem** (Hurwitz for genus at least two): a noded Riemann surface
all of whose components are stable has a finite automorphism group. -/
theorem finiteAutOfStableComponents : FiniteAutOfStableComponents :=
  fun _ X hst => isStable_of_stable_components X hst

end GWMemoir.General

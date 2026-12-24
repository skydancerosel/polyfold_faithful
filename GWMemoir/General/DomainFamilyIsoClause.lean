import GWMemoir.General.ArithmeticGenus
import GWMemoir.General.DomainFamilyStableComponents
import GWMemoir.General.DomainFamilyUniqueness
import GWMemoir.General.IsomorphismsNearCentre
import GWMemoir.General.DomainFamilyFixedType

/-!
# The isomorphisms between the surfaces of a family

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Theorem 2.13, the statement about isomorphisms: for `(a, v)`, `(a', v')` in a small neighbourhood `O` of `0` every
isomorphism `α_{(a, v)} → α_{(a', v')}` is the canonical isomorphism `g_a` of an element `g` of the group `G` of
automorphisms of `α`, and `(a', v') = g ∗ (a, v)`.

Isomorphisms `φ_i : α_{o_i} → α_{o'_i}` with `o_i, o'_i → 0` converge along an ultrafilter to an element `g` of `G`; as the marked
points are not ordered, one passes to indices for which the permutations of the marked points are the same.  Then
`φ_i ∘ (g_{a_i})⁻¹ : α_{g ∗ o_i} → α_{o'_i}` is close to the identity, and is the identity by uniqueness.

## Main results

* `convergentMarkedFamily`; **`exists_limit_aut_marked`**: the limits of isomorphisms of marked surfaces.
* `GluingData.eventually_isoCanonical`, **`GluingData.exists_nhds_isoCanonical`**, `LocalFamily.iso_of_subset`: the isomorphisms are
  canonical over a neighbourhood `N` of `0`, and for every family with `O ⊆ N`.
* `GluingData.exists_invariant_subset`; **`exists_family_iso`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure MarkedSurface GWMemoir.NodalSurface

variable {L : Type} {α : MarkedSurface L} {𝒟 : SmallDiskStructure α.X} {ι : Type}

/-! ## 1. Limits of isomorphisms of marked surfaces -/

section Limit

variable {n : ℕ} {z : Fin n → α.X.S} {c c' : ι → PlumbingPar α.X} {k k' : ι → AlmostComplexStructure E2 α.X.S}
  {hk : ∀ i, 𝒟.AgreesOn (k i)} {hk' : ∀ i, 𝒟.AgreesOn (k' i)}

/-- The family `(S_{c_i}, k_i)` with the ordered marked points `z`, which converges to `(S, j)`. -/
def convergentMarkedFamily {l : Filter ι} (hz : Injective z) (hzn : ∀ i, ∀ p ∈ α.X.nodes, z i ∉ p) (hzo : ∀ i, z i ∉ 𝒟.union)
    (hst : ∀ x, ¬ IsUnstableWith α.X (range z) x) (hc : Tendsto c l (𝓝 0)) (hk : ∀ i, 𝒟.AgreesOn (k i))
    (hkt : Tendsto k l (𝓝 α.X.j)) : ConvergentFamily l (𝒟.withMarks z hz hzn hzo) Unit where
  c := (0 : PlumbingPar α.X)
  cc := c
  tendsto_c := hc
  k := α.X.j
  kk := k
  agrees := agreesOn_j
  agrees' := hk
  tendsto_k := hkt
  u := fun _ => ()
  U := fun _ _ => ()
  cont := continuous_const
  core _ _ _ := tendsto_const_nhds
  neck _ _ _ hV := ⟨1, one_pos, Eventually.of_forall fun _ _ _ => mem_of_mem_nhds hV⟩
  stable := StableWith.of_iso (X := α.X.setMarked z hz hzn)
    (glueZeroIso (𝒟 := 𝒟.withMarks z hz hzn hzo) agreesOn_j) (u := fun _ => ()) (fun x hx => absurd hx (hst x)) fun _ => rfl

/-- The limit of the isomorphisms if the permutations of the marked points are constant. -/
private lemma exists_limit_aut_of_perm (𝒰 : Ultrafilter ι) (hz : Injective z) (hzr : range z = α.marks)
    (hzn : ∀ i, ∀ p ∈ α.X.nodes, z i ∉ p) (hzo : ∀ i, z i ∉ 𝒟.union)
    (hst : HasStableComponents α.X α.marks) (hfin : ∀ l, (α.P l).Finite) (hc : Tendsto c 𝒰 (𝓝 0)) (hc' : Tendsto c' 𝒰 (𝓝 0))
    (hkt : Tendsto k 𝒰 (𝓝 α.X.j)) (hkt' : Tendsto k' 𝒰 (𝓝 α.X.j))
    (φ : ∀ i, (𝒟.glueC (c i) (k i) (hk i)).Iso (𝒟.glueC (c' i) (k' i) (hk' i))) {τ : Fin n → Fin n} (hτ : Injective τ)
    (hτP : ∀ a l, z a ∈ α.P l → z (τ a) ∈ α.P l)
    (hφ : ∀ i a, (φ i).φ (𝒟.proj (c i) (z a)) = 𝒟.proj (c' i) (z (τ a))) :
    ∃ g : α.Aut, ∀ p ∉ nodalPts α.X, ∀ V ∈ 𝓝 (g.1.φ p), ∃ W ∈ 𝓝 p, ∀ᶠ i in 𝒰, ∀ y ∈ W, ∃ y' ∈ V,
      (φ i).φ (𝒟.proj (c i) y) = 𝒟.proj (c' i) y' := by
  have hst1 : ∀ x, ¬ IsUnstableWith α.X (range z) x := by rw [hzr]; exact hst
  have hr : range (z ∘ τ) = range z := by
    rw [range_comp, (Finite.injective_iff_surjective.1 hτ).range_eq, image_univ]
  have hst2 : ∀ x, ¬ IsUnstableWith α.X (range (z ∘ τ)) x := by rw [hr]; exact hst1
  let A := convergentMarkedFamily (𝒟 := 𝒟) hz hzn hzo hst1 hc hk hkt
  let A' := convergentMarkedFamily (𝒟 := 𝒟) (hz.comp hτ) (fun i => hzn (τ i)) (fun i => hzo (τ i)) hst2 hc' hk' hkt'
  let Φ : ∀ i, (A.surfs i).Iso (A'.surfs i) := fun i =>
    ⟨(φ i).φ, (φ i).holo, fun a => hφ i a, (φ i).nodes⟩
  obtain ⟨φ₀, -, h2⟩ := A.exists_limit A' Φ (Eventually.of_forall fun _ _ => rfl)
  let φ₁ : (𝒟.glueC 0 α.X.j agreesOn_j).Iso (𝒟.glueC 0 α.X.j agreesOn_j) := ⟨φ₀.φ, φ₀.holo, fun i => i.elim0, φ₀.nodes⟩
  let e : α.X.Iso (𝒟.glueC 0 α.X.j agreesOn_j) := glueZeroIso agreesOn_j
  let g : α.X.Iso α.X := (e.trans φ₁).trans e.symm
  have hg : ∀ p, 𝒟.proj 0 (g.φ p) = φ₀.φ (𝒟.proj 0 p) := fun p => e.φ.apply_symm_apply _
  have hd : ∀ p, p ∈ 𝒟.dom (0 : PlumbingPar α.X) := fun p x hx => absurd rfl hx
  have hi : ∀ p q, 𝒟.proj 0 p = 𝒟.proj 0 q → p = q := fun p q h =>
    ((proj_eq_iff (hd _) (hd _)).1 h).resolve_right fun ⟨y, h⟩ => h.1 rfl
  have hgz : ∀ a, g.φ (z a) = z (τ a) := fun a => hi _ _ ((hg _).trans (φ₀.marked a))
  have hgP : ∀ l, g.φ '' α.P l = α.P l := fun l => by
    refine eq_of_subset_of_ncard_le ?_ (ncard_image_of_injective _ g.φ.injective).ge (hfin l)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, rfl⟩ : p ∈ range z := by rw [hzr]; exact mem_iUnion_of_mem l hp
    rw [hgz]; exact hτP a l hp
  refine ⟨⟨g, hgP⟩, fun p hp V hV => ?_⟩
  exact h2.core p (hd p) hp (g.φ p) (hd _) (fun h => hp ((mem_nodalPts_iso g).1 h)) (hg p) V hV

/-- **Limits of isomorphisms of marked surfaces** (Lemma 3.4 without maps).  Let `α = (S, j, M, D)` be stable, `c_i, c'_i → 0`
and `k_i, k'_i → j`.  Isomorphisms `φ_i : (S_{c_i}, k_i, M, D) → (S_{c'_i}, k'_i, M, D)` converge along an ultrafilter to an
element `g` of the group `G` of automorphisms of `α`, locally uniformly away from the nodal points. -/
theorem exists_limit_aut_marked (hα : α.Admissible) (hstα : α.IsStable) (hoff : Disjoint 𝒟.union α.marks) (𝒰 : Ultrafilter ι)
    (hc : Tendsto c 𝒰 (𝓝 0)) (hc' : Tendsto c' 𝒰 (𝓝 0)) (hkt : Tendsto k 𝒰 (𝓝 α.X.j)) (hkt' : Tendsto k' 𝒰 (𝓝 α.X.j))
    (φ : ∀ i, MarkedSurface.Iso (α.glue 𝒟 (c i) (k i) (hk i)) (α.glue 𝒟 (c' i) (k' i) (hk' i))) :
    ∃ g : α.Aut, ∀ p ∉ nodalPts α.X, ∀ V ∈ 𝓝 (g.1.φ p), ∃ W ∈ 𝓝 p, ∀ᶠ i in 𝒰, ∀ y ∈ W, ∃ y' ∈ V,
      (φ i).φ (𝒟.proj (c i) y) = 𝒟.proj (c' i) y' := by
  classical
  have := hα.finite.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α.marks
  set z : Fin n → α.X.S := fun i => (e.symm i : α.X.S) with hz
  have hzi : Injective z := Subtype.val_injective.comp e.symm.injective
  have hzr : range z = α.marks := by
    rw [hz, range_comp' Subtype.val e.symm, e.symm.range_eq_univ, image_univ, Subtype.range_coe]
  have hzm : ∀ i, z i ∈ α.marks := fun i => (e.symm i).2
  have hzn : ∀ i, ∀ p ∈ α.X.nodes, z i ∉ p := fun i p hp hzp =>
    disjoint_left.1 hα.off_nodes (hzm i) ⟨p, hp, hzp⟩
  have hzo : ∀ i, z i ∉ 𝒟.union := fun i h => disjoint_left.1 hoff h (hzm i)
  have hfin : ∀ l, (α.P l).Finite := fun l => hα.finite.subset (subset_iUnion α.P l)
  -- the permutations of the marked points
  have h1 : ∀ i a, ∃ b, (φ i).φ (𝒟.proj (c i) (z a)) = 𝒟.proj (c' i) (z b) ∧ ∀ l, z a ∈ α.P l → z b ∈ α.P l := by
    intro i a
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hzm a)
    have h2 : (φ i).φ (𝒟.proj (c i) (z a)) ∈ 𝒟.proj (c' i) '' α.P l := by
      have h3 : (φ i).φ '' (𝒟.proj (c i) '' α.P l) = 𝒟.proj (c' i) '' α.P l := (φ i).2 l
      rw [← h3]
      exact mem_image_of_mem _ (mem_image_of_mem _ hl)
    obtain ⟨q, hq, hqe⟩ := h2
    obtain ⟨b, rfl⟩ : q ∈ range z := by rw [hzr]; exact mem_iUnion_of_mem l hq
    refine ⟨b, hqe.symm, fun l' hl' => ?_⟩
    have : l' = l := by
      by_contra hne
      exact disjoint_left.1 (hα.disjoint l' l hne) hl' hl
    exact this ▸ hq
  choose σ hσ hσP using h1
  have hσi : ∀ i, Injective (σ i) := fun i a b hab => hzi (injOn_marks (c := c i) hoff (hzm a) (hzm b)
    ((φ i).φ.injective ((hσ i a).trans
      ((congrArg (fun b => 𝒟.proj (c' i) (z b)) hab).trans (hσ i b).symm))))
  obtain ⟨τ, hτ⟩ := (𝒰.map σ).eq_pure_of_finite
  have hτ' : ∀ᶠ i in 𝒰, σ i = τ := by
    have h2 : {τ} ∈ 𝒰.map σ := by rw [hτ]; exact Ultrafilter.mem_pure.2 rfl
    exact h2
  -- the indices with the permutation `τ`
  let s : {i // σ i = τ} → ι := Subtype.val
  have hsr : range s ∈ 𝒰 := by
    filter_upwards [hτ'] with i hi using ⟨⟨i, hi⟩, rfl⟩
  let 𝒱 := 𝒰.comap Subtype.val_injective hsr
  have hs : Tendsto s 𝒱 𝒰 := tendsto_comap
  obtain ⟨i₀, hi₀⟩ := hτ'.exists
  obtain ⟨g, hg⟩ := exists_limit_aut_of_perm (𝒟 := 𝒟) (hk := fun i => hk (s i)) (hk' := fun i => hk' (s i)) 𝒱 hzi hzr hzn
    hzo (hasStableComponents_of_isStable hα hstα) hfin (hc.comp hs) (hc'.comp hs) (hkt.comp hs) (hkt'.comp hs)
    (fun i => (φ (s i)).1) (hi₀ ▸ hσi i₀) (fun a l h => hi₀ ▸ hσP i₀ a l h) fun i a =>
      (hσ i.1 a).trans (congrArg (fun σ' : Fin n → Fin n => 𝒟.proj (c' i.1) (z (σ' a))) i.2)
  refine ⟨g, fun p hp V hV => ?_⟩
  obtain ⟨W, hW, h2⟩ := hg p hp V hV
  refine ⟨W, hW, ?_⟩
  filter_upwards [eventually_comap.1 h2, hτ'] with i h3 h4 using h3 ⟨i, h4⟩ rfl

end Limit

/-! ## 2. The isomorphisms between members of the family -/

namespace GluingData

variable (G : GluingData α)

/-- The conclusion of the clause about isomorphisms for a pair of parameters. -/
def IsoCanonical (κ : GluingProfile) (o o' : G.family.O) : Prop :=
  ∀ φ : MarkedSurface.Iso (G.family.surf κ o) (G.family.surf κ o'), ∃ g : α.Aut, o' = g • o ∧
    ∀ p ∈ G.𝒟.dom (G.family.c κ o), φ.φ (G.𝒟.proj (G.family.c κ o) p) = G.𝒟.proj (G.family.c κ o') (g.1.φ p)

/-- **Isomorphisms between members of the family near the centre are canonical**, in the form with ultrafilters. -/
theorem eventually_isoCanonical (hα : α.Admissible) (hst : α.IsStable) (κ : GluingProfile) (𝒰 : Ultrafilter ι)
    {o o' : ι → G.family.O} (ho : Tendsto o 𝒰 (𝓝 0)) (ho' : Tendsto o' 𝒰 (𝓝 0))
    (φ : ∀ i, MarkedSurface.Iso (G.family.surf κ (o i)) (G.family.surf κ (o' i))) :
    ∀ᶠ i in 𝒰, ∃ g : α.Aut, o' i = g • o i ∧ ∀ p ∈ G.𝒟.dom (G.family.c κ (o i)),
      (φ i).φ (G.𝒟.proj (G.family.c κ (o i)) p) = G.𝒟.proj (G.family.c κ (o' i)) (g.1.φ p) := by
  classical
  let F : LocalFamily α := G.family
  have hc0 : F.c κ 0 = 0 := κ.par_zero
  have hcT : ∀ {w : ι → F.O}, Tendsto w 𝒰 (𝓝 0) → Tendsto (fun i => F.c κ (w i)) 𝒰 (𝓝 0) := fun hw => by
    have := ((F.continuous_c κ).tendsto 0).comp hw
    rwa [hc0] at this
  have hvT : ∀ {w : ι → F.O}, Tendsto w 𝒰 (𝓝 0) → Tendsto (fun i => (w i).1.2) 𝒰 (𝓝 0) := fun hw =>
    ((continuous_snd.comp continuous_subtype_val).tendsto (0 : F.O)).comp hw
  have hjc : ContinuousAt G.𝔡.j 0 := (G.𝔡.smooth 0 G.𝔡.zero_mem).continuousAt
  have hkT : ∀ {w : ι → F.O}, Tendsto w 𝒰 (𝓝 0) → Tendsto (fun i => G.𝔡.j (w i).1.2) 𝒰 (𝓝 α.X.j) := fun hw => by
    have := hjc.tendsto.comp (hvT hw)
    rwa [G.𝔡.j_zero] at this
  obtain ⟨g, hg⟩ := exists_limit_aut_marked (hk := fun i => F.agreesOn (o i)) (hk' := fun i => F.agreesOn (o' i)) hα hst
    G.off_marks 𝒰 (hcT ho) (hcT ho') (hkT ho) (hkT ho') φ
  -- the composition with the inverse of the canonical isomorphism
  have hgo : Tendsto (fun i => g • o i) 𝒰 (𝓝 0) := by
    have := ((F.continuous_smul g).tendsto 0).comp ho
    rwa [F.smul_zero'] at this
  let ψ : ∀ i, MarkedSurface.Iso (F.surf κ (g • o i)) (F.surf κ (o' i)) := fun i => (F.canon κ g (o i)).symm.trans (φ i)
  have hψ : ∀ i, ∀ p ∈ G.𝒟.dom (F.c κ (o i)), (ψ i).φ (G.𝒟.proj (F.c κ (g • o i)) (g.1.φ p)) =
      (φ i).φ (G.𝒟.proj (F.c κ (o i)) p) := fun i p hp => by
    have h1 := F.canon_proj κ g (o i) hp
    have h2 := (F.canon κ g (o i)).symm_apply_apply (G.𝒟.proj (F.c κ (o i)) p)
    rw [← h2]
    exact congrArg (fun ζ => (φ i).φ ((F.canon κ g (o i)).symm.φ ζ)) h1.symm
  have hd0 : ∀ {w : ι → F.O}, Tendsto w 𝒰 (𝓝 0) → ∀ {p}, p ∉ nodalPts α.X →
      ∀ᶠ z : ι × α.X.S in (𝒰 : Filter ι) ×ˢ 𝓝 p, z.2 ∈ G.𝒟.dom (F.c κ (w z.1)) := fun hw p hp =>
    IsoSeq.NearId.eventually_dom (𝒟 := G.𝒟) (hcT hw) hp
  have hnear : ∀ p, p ∉ nodalPts α.X → ∀ U ∈ 𝓝 p, ∀ᶠ z : ι × α.X.S in (𝒰 : Filter ι) ×ˢ 𝓝 p,
      ∃ q ∈ U, q ∈ G.𝒟.dom (F.c κ (o' z.1)) ∧
        (ψ z.1).φ (G.𝒟.proj (F.c κ (g • o z.1)) z.2) = G.𝒟.proj (F.c κ (o' z.1)) q := by
    intro p hp U hU
    set p' := g.1.φ.symm p with hp'
    have hgp : g.1.φ p' = p := g.1.φ.apply_symm_apply p
    have hpn : p' ∉ nodalPts α.X := fun h => hp (by rw [← hgp]; exact (mem_nodalPts_iso g.1).2 h)
    obtain ⟨A, hA, V, hV, hAV⟩ := mem_prod_iff.1 (hd0 ho' hp)
    obtain ⟨W, hW, h1⟩ := hg p' hpn (U ∩ V) (by rw [hgp]; exact inter_mem hU hV)
    have h2 : Tendsto (fun z : ι × α.X.S => (z.1, g.1.φ.symm z.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 p) ((𝒰 : Filter ι) ×ˢ 𝓝 p') :=
      tendsto_id.prodMap (g.1.φ.symm.continuous.tendsto p)
    filter_upwards [tendsto_fst.eventually h1, tendsto_fst.eventually hA, h2.eventually (hd0 ho hpn),
      (tendsto_snd.comp h2).eventually hW] with z a1 a2 a3 a4
    obtain ⟨q, hq, hqe⟩ := a1 _ a4
    refine ⟨q, hq.1, hAV (mk_mem_prod a2 hq.2), ?_⟩
    have h3 := hψ z.1 _ a3
    rw [show g.1.φ (g.1.φ.symm z.2) = z.2 from g.1.φ.apply_symm_apply z.2] at h3
    exact h3.trans hqe
  -- the marked points
  have hfix : ∀ z ∈ α.Z, z ∉ nodalPts α.X → ∀ᶠ i in 𝒰,
      (ψ i).φ (G.𝒟.proj (F.c κ (g • o i)) z) = G.𝒟.proj (F.c κ (o' i)) z := by
    intro z hz hn
    have hzm : z ∈ α.marks := hz.resolve_right hn
    obtain ⟨l, hl⟩ := mem_iUnion.1 hzm
    have hU : ((α.marks \ {z})ᶜ : Set α.X.S) ∈ 𝓝 z :=
      (hα.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have h1 : Tendsto (fun i : ι => (i, z)) 𝒰 ((𝒰 : Filter ι) ×ˢ 𝓝 z) := tendsto_id.prodMk tendsto_const_nhds
    filter_upwards [h1.eventually (hnear z hn _ hU)] with i a1
    obtain ⟨q, hq, hqd, hqe⟩ := a1
    have h2 : (ψ i).φ (G.𝒟.proj (F.c κ (g • o i)) z) ∈ G.𝒟.proj (F.c κ (o' i)) '' α.P l := by
      have h3 : (ψ i).φ '' (G.𝒟.proj (F.c κ (g • o i)) '' α.P l) = G.𝒟.proj (F.c κ (o' i)) '' α.P l := (ψ i).2 l
      rw [← h3]
      exact mem_image_of_mem _ (mem_image_of_mem _ hl)
    obtain ⟨z', hz', hze⟩ := h2
    have hzm' : z' ∈ α.marks := mem_iUnion_of_mem l hz'
    have h4 : q = z' := by
      rcases (proj_eq_iff hqd (marks_subset_dom G.off_marks hzm')).1 (hqe.symm.trans hze.symm) with h | ⟨x, h⟩
      · exact h
      · exact absurd hzm' (disjoint_left.1 G.off_marks (mem_union.2 ⟨_, disk_subset_cdisk _ _ h.2.2.1⟩))
    have h5 : z' = z := by
      by_contra hne
      exact hq (h4 ▸ ⟨hzm', hne⟩)
    rw [← hze, h5]
  have hJ : ∀ᶠ v in 𝓝 (0 : G.𝔡.E), SmoothJ G.𝔡.j v :=
    (show ∀ᶠ v in 𝓝 (0 : G.𝔡.E), v ∈ G.𝔡.V from G.𝔡.isOpen_V.mem_nhds G.𝔡.zero_mem).mono fun v hv => G.𝔡.smooth v hv
  have hrep : Represents α.Z (ksHalf G.𝔡.j hJ.self_of_nhds) := represents_ksHalf
    (fun V hV hd => dbar_injective hα (hasStableComponents_of_isStable hα hst) _ hV hd) _ (G.𝔡.effective 0 G.𝔡.zero_mem)
  have key := uniqueness_near_identity (𝒟 := G.𝒟) (Z := α.Z) G.𝔡.j G.𝔡.j_zero hJ hrep 𝒰
    (fun i => (g • o i).1.2) (fun i => (o' i).1.2) (fun i => F.c κ (g • o i)) (fun i => F.c κ (o' i))
    (fun i => F.agreesOn (g • o i)) (fun i => F.agreesOn (o' i)) (fun i => (ψ i).1) (hvT hgo) (hvT ho') (hcT hgo) (hcT ho')
    hfix hnear
  filter_upwards [key] with i ⟨a1, a2, a3⟩
  have h1 : g • o i = o' i := by
    refine Subtype.ext (Prod.ext ?_ a1)
    exact congrArg Subtype.val (κ.par_injective a2)
  refine ⟨g, h1.symm, fun p hp => ?_⟩
  have h2 : g.1.φ p ∈ G.𝒟.dom (F.c κ (g • o i)) := ((F.transports κ g (o i)).mem_dom_iff (F.mapsDisks g) p).2 hp
  exact (hψ i p hp).symm.trans (a3 _ h2)

/-- **The isomorphisms between the members of the family near the centre are the canonical isomorphisms.** -/
theorem exists_nhds_isoCanonical (hα : α.Admissible) (hst : α.IsStable) (κ : GluingProfile) :
    ∃ N : Set G.Param, IsOpen N ∧ (0 : G.Param) ∈ N ∧
      ∀ o o' : G.family.O, o.1 ∈ N → o'.1 ∈ N → G.IsoCanonical κ o o' := by
  have key : ∀ᶠ w : G.family.O × G.family.O in 𝓝 (0, 0), G.IsoCanonical κ w.1 w.2 := by
    by_contra hcon
    set s : Set (G.family.O × G.family.O) := {w | ¬ G.IsoCanonical κ w.1 w.2} with hs
    have h1 : NeBot (comap (Subtype.val : s → _) (𝓝 (0, 0))) :=
      comap_neBot_iff_frequently.2 ((not_eventually.1 hcon).mono fun w hw => ⟨⟨w, hw⟩, rfl⟩)
    let 𝒰 : Ultrafilter s := Ultrafilter.of (comap (Subtype.val : s → _) (𝓝 (0, 0)))
    have h2 : Tendsto (Subtype.val : s → _) 𝒰 (𝓝 (0, 0)) := tendsto_comap.mono_left (Ultrafilter.of_le _)
    have h3 : ∀ w : s, ∃ φ : MarkedSurface.Iso (G.family.surf κ w.1.1) (G.family.surf κ w.1.2),
        ¬ ∃ g : α.Aut, w.1.2 = g • w.1.1 ∧ ∀ p ∈ G.𝒟.dom (G.family.c κ w.1.1),
          φ.φ (G.𝒟.proj (G.family.c κ w.1.1) p) = G.𝒟.proj (G.family.c κ w.1.2) (g.1.φ p) := fun w => by
      have : ¬ G.IsoCanonical κ w.1.1 w.1.2 := w.2
      rw [IsoCanonical, not_forall] at this
      exact this
    choose φ hφ using h3
    obtain ⟨w, hw⟩ := (G.eventually_isoCanonical hα hst κ 𝒰 ((continuous_fst.tendsto _).comp h2)
      ((continuous_snd.tendsto _).comp h2) φ).exists
    exact hφ w hw
  rw [nhds_prod_eq] at key
  obtain ⟨A, hA, hAA⟩ := mem_prod_self_iff.1 key
  obtain ⟨M, hM, hMA⟩ := mem_nhds_subtype _ _ _ |>.1 hA
  obtain ⟨N, hN, hNo, h0⟩ := _root_.mem_nhds_iff.1 hM
  exact ⟨N, hNo, h0, fun o o' h h' => hAA (mk_mem_prod (hMA (hN h)) (hMA (hN h')))⟩

end GluingData

namespace LocalFamily

/-- The clause about isomorphisms holds for the families over small sets `O`. -/
theorem iso_of_subset (F : LocalFamily α) {κ : GluingProfile} {N : Set F.Param}
    (hN : ∀ o o' : F.toGluingData.family.O, o.1 ∈ N → o'.1 ∈ N → F.toGluingData.IsoCanonical κ o o') (hO : F.O ⊆ N)
    (o o' : F.O) (φ : MarkedSurface.Iso (F.surf κ o) (F.surf κ o')) : ∃ g : α.Aut, o' = g • o ∧
      ∀ p ∈ F.𝒟.dom (F.c κ o), φ.φ (F.𝒟.proj (F.c κ o) p) = F.𝒟.proj (F.c κ o') (g.1.φ p) := by
  obtain ⟨g, h1, h2⟩ := hN ⟨o.1, F.subset o.2⟩ ⟨o'.1, F.subset o'.2⟩ (hO o.2) (hO o'.2) φ
  exact ⟨g, Subtype.ext (a1 := o') (a2 := g • o)
    (congrArg (fun w : F.toGluingData.family.O => w.1) h1), h2⟩

end LocalFamily

/-- **An open set of parameters which contains `0` contains an open set which contains `0` and is invariant under `G`.** -/
theorem GluingData.exists_invariant_subset (G : GluingData α) (hst : α.IsStable) {N : Set G.Param} (hN : IsOpen N)
    (h0 : (0 : G.Param) ∈ N) : ∃ O : Set G.Param, IsOpen O ∧ (0 : G.Param) ∈ O ∧ O ⊆ G.maxO ∧
      (∀ g, ∀ o ∈ O, G.act g o ∈ O) ∧ O ⊆ N := by
  have : Finite α.Aut := hst
  refine ⟨G.maxO ∩ ⋂ g : α.Aut, G.act g ⁻¹' N, G.isOpen_maxO.inter (isOpen_iInter_of_finite fun g =>
    hN.preimage (G.continuous_act g)), ⟨G.zero_mem_maxO, mem_iInter.2 fun g => ?_⟩, inter_subset_left, fun g o ho =>
      ⟨G.act_mem_maxO g ho.1, mem_iInter.2 fun f => ?_⟩, fun o ho => ?_⟩
  · rw [mem_preimage, G.act_zero]; exact h0
  · rw [mem_preimage, ← G.act_mul]; exact mem_iInter.1 ho.2 (f * g)
  · have := mem_iInter.1 ho.2 1
    rwa [mem_preimage, G.act_one] at this

/-- **The clause about isomorphisms of Theorem 2.13**: for a small invariant open `O` every isomorphism
`α_{(a, v)} → α_{(a', v')}`, `(a, v), (a', v') ∈ O`, is a canonical isomorphism `g_a`, with `(a', v') = g ∗ (a, v)`.
In particular the surfaces `α_{(a, v)}` are stable, see `stable_of_iso`. -/
theorem exists_family_iso (hα : α.Admissible) (hst : α.IsStable) (G : GluingData α) (κ : GluingProfile) :
    ∃ F : LocalFamily α, F.toGluingData = G ∧
      ∀ (o o' : F.O) (φ : MarkedSurface.Iso (F.surf κ o) (F.surf κ o')), ∃ g : α.Aut, o' = g • o ∧
        ∀ p ∈ F.𝒟.dom (F.c κ o), φ.φ (F.𝒟.proj (F.c κ o) p) = F.𝒟.proj (F.c κ o') (g.1.φ p) := by
  obtain ⟨N, hN, h0, h⟩ := G.exists_nhds_isoCanonical hα hst κ
  obtain ⟨O, h1, h2, h3, h4, h5⟩ := G.exists_invariant_subset hst hN h0
  exact ⟨⟨G, O, h1, h2, h3, h4⟩, rfl, LocalFamily.iso_of_subset _ h h5⟩

end GWMemoir.General

import GWMemoir.General.DomainFamilyUniformizing
import GWMemoir.General.DomainFamilyIsoClause
import GWMemoir.General.DeformationStable
import GWMemoir.General.GenusFamily
import GWMemoir.General.StableCurvesCategory
import GWMemoir.General.TopologyAssemblyFamilies

/-!
# The topology of the space of stable noded Riemann surfaces

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.2, 2.13, 2.19, and Lemma 3.4.

Let `α` and `β` be stable, and let surfaces `(S_{c_i}, k_i)` near `α` be isomorphic to surfaces `(S'_{c'_i}, k'_i)` near
`β`, with `c_i, c'_i → 0`, `k_i → j` and `k'_i → j'`.  Then the isomorphisms converge to an isomorphism `α → β`.  Since the
uniformizing families of Theorem 2.13 define neighbourhoods of `[α]` and `[β]`, two different classes have disjoint
neighbourhoods.

These are the parts of Theorem 2.2 which are used for the smooth structure of the space `M̄_{g,m}`: the space of the
isomorphism classes is Hausdorff and second countable, and the sets of the classes of a given type are open.  Compactness and
connectedness are not considered here.

## Main results

* **`hasUniversalFamilies`**: every stable surface is the centre of a uniformizing family with the universal property, for
  both gluing profiles.
* **`exists_limit_iso_marked`**: the limits of isomorphisms between surfaces near `α` and near `β`.
* **`t2Space_moduli`**: the space of isomorphism classes is a Hausdorff space.
* `secondCountable_moduli`: it is second countable, for finitely many labels.
* `isOpen_typeSet_moduli`, `isClosed_typeSet_moduli`: the sets `N_{g,m}` are open and closed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure MarkedSurface GWMemoir.NodalSurface

/-- **Every stable surface is the centre of a uniformizing family with the universal property** (Proposition 2.7, Theorems
2.13 and 2.19), for both gluing profiles. -/
theorem hasUniversalFamilies (L : Type) (κ : GluingProfile) : HasUniversalFamilies L κ :=
  hasUniversalFamilies_of_strongly (prop_2_7 L) fun _ hα hst G hG => theorem_2_13_of_isStronglyComplex κ hα hst G hG

variable {L : Type} {α β : MarkedSurface L} {𝒟 : SmallDiskStructure α.X} {𝒟' : SmallDiskStructure β.X} {ι : Type}

/-! ## 1. Limits of isomorphisms -/

section Limit

variable {n : ℕ} {z : Fin n → α.X.S} {w : Fin n → β.X.S} {c : ι → PlumbingPar α.X} {c' : ι → PlumbingPar β.X}
  {k : ι → AlmostComplexStructure E2 α.X.S} {k' : ι → AlmostComplexStructure E2 β.X.S}
  {hk : ∀ i, 𝒟.AgreesOn (k i)} {hk' : ∀ i, 𝒟'.AgreesOn (k' i)}

/-- The limit of the isomorphisms if the marked points correspond in a fixed way. -/
private lemma exists_limit_iso_of_points (𝒰 : Ultrafilter ι) (hz : Injective z) (hzr : range z = α.marks)
    (hzn : ∀ i, ∀ p ∈ α.X.nodes, z i ∉ p) (hzo : ∀ i, z i ∉ 𝒟.union) (hw : Injective w) (hwr : range w = β.marks)
    (hwn : ∀ i, ∀ p ∈ β.X.nodes, w i ∉ p) (hwo : ∀ i, w i ∉ 𝒟'.union)
    (hst : HasStableComponents α.X α.marks) (hst' : HasStableComponents β.X β.marks)
    (hc : Tendsto c 𝒰 (𝓝 0)) (hc' : Tendsto c' 𝒰 (𝓝 0)) (hkt : Tendsto k 𝒰 (𝓝 α.X.j)) (hkt' : Tendsto k' 𝒰 (𝓝 β.X.j))
    (φ : ∀ i, (𝒟.glueC (c i) (k i) (hk i)).Iso (𝒟'.glueC (c' i) (k' i) (hk' i)))
    (hφ : ∀ i a, (φ i).φ (𝒟.proj (c i) (z a)) = 𝒟'.proj (c' i) (w a)) :
    ∃ g : α.X.Iso β.X, ∀ a, g.φ (z a) = w a := by
  have hst1 : ∀ x, ¬ IsUnstableWith α.X (range z) x := by rw [hzr]; exact hst
  have hst2 : ∀ x, ¬ IsUnstableWith β.X (range w) x := by rw [hwr]; exact hst'
  let A := convergentMarkedFamily (𝒟 := 𝒟) hz hzn hzo hst1 hc hk hkt
  let A' := convergentMarkedFamily (𝒟 := 𝒟') hw hwn hwo hst2 hc' hk' hkt'
  let Φ : ∀ i, (A.surfs i).Iso (A'.surfs i) := fun i =>
    ⟨(φ i).φ, (φ i).holo, fun a => hφ i a, (φ i).nodes⟩
  obtain ⟨φ₀, -, -⟩ := A.exists_limit A' Φ (Eventually.of_forall fun _ _ => rfl)
  let φ₁ : (𝒟.glueC 0 α.X.j agreesOn_j).Iso (𝒟'.glueC 0 β.X.j agreesOn_j) :=
    ⟨φ₀.φ, φ₀.holo, fun i => i.elim0, φ₀.nodes⟩
  let e : α.X.Iso (𝒟.glueC 0 α.X.j agreesOn_j) := glueZeroIso agreesOn_j
  let e' : β.X.Iso (𝒟'.glueC 0 β.X.j agreesOn_j) := glueZeroIso agreesOn_j
  let g : α.X.Iso β.X := (e.trans φ₁).trans e'.symm
  have hg : ∀ p, 𝒟'.proj 0 (g.φ p) = φ₀.φ (𝒟.proj 0 p) := fun p => e'.φ.apply_symm_apply _
  have hd : ∀ p, p ∈ 𝒟'.dom (0 : PlumbingPar β.X) := fun p x hx => absurd rfl hx
  have hi : ∀ p q, 𝒟'.proj 0 p = 𝒟'.proj 0 q → p = q := fun p q h =>
    ((proj_eq_iff (hd _) (hd _)).1 h).resolve_right fun ⟨y, h⟩ => h.1 rfl
  exact ⟨g, fun a => hi _ _ ((hg _).trans (φ₀.marked a))⟩

/-- **Limits of isomorphisms** (Lemma 3.4 without maps).  Let `α` and `β` be stable, `c_i, c'_i → 0`, `k_i → j` and
`k'_i → j'`.  If the surfaces `(S_{c_i}, k_i)` and `(S'_{c'_i}, k'_i)` are isomorphic, then `α` and `β` are isomorphic. -/
theorem exists_limit_iso_marked (hα : α.Admissible) (hstα : α.IsStable) (hoff : Disjoint 𝒟.union α.marks)
    (hβ : β.Admissible) (hstβ : β.IsStable) (hoff' : Disjoint 𝒟'.union β.marks) (𝒰 : Ultrafilter ι)
    (hc : Tendsto c 𝒰 (𝓝 0)) (hc' : Tendsto c' 𝒰 (𝓝 0)) (hkt : Tendsto k 𝒰 (𝓝 α.X.j)) (hkt' : Tendsto k' 𝒰 (𝓝 β.X.j))
    (φ : ∀ i, MarkedSurface.Iso (α.glue 𝒟 (c i) (k i) (hk i)) (β.glue 𝒟' (c' i) (k' i) (hk' i))) :
    Nonempty (MarkedSurface.Iso α β) := by
  classical
  have := hα.finite.to_subtype
  have := hβ.finite.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α.marks
  set z : Fin n → α.X.S := fun i => (e.symm i : α.X.S) with hz
  have hzi : Injective z := Subtype.val_injective.comp e.symm.injective
  have hzr : range z = α.marks := by
    rw [hz, range_comp' Subtype.val e.symm, e.symm.range_eq_univ, image_univ, Subtype.range_coe]
  have hzm : ∀ i, z i ∈ α.marks := fun i => (e.symm i).2
  -- the images of the marked points
  have h1 : ∀ i a, ∃ b : β.marks, (φ i).φ (𝒟.proj (c i) (z a)) = 𝒟'.proj (c' i) b ∧ ∀ l, z a ∈ α.P l → b.1 ∈ β.P l := by
    intro i a
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hzm a)
    have h2 : (φ i).φ (𝒟.proj (c i) (z a)) ∈ 𝒟'.proj (c' i) '' β.P l := by
      have h3 : (φ i).φ '' (𝒟.proj (c i) '' α.P l) = 𝒟'.proj (c' i) '' β.P l := (φ i).2 l
      rw [← h3]
      exact mem_image_of_mem _ (mem_image_of_mem _ hl)
    obtain ⟨q, hq, hqe⟩ := h2
    refine ⟨⟨q, mem_iUnion_of_mem l hq⟩, hqe.symm, fun l' hl' => ?_⟩
    have : l' = l := by
      by_contra hne
      exact disjoint_left.1 (hα.disjoint l' l hne) hl' hl
    exact this ▸ hq
  choose σ hσ hσP using h1
  have hσi : ∀ i, Injective (σ i) := fun i a b hab => hzi (injOn_marks (c := c i) hoff (hzm a) (hzm b)
    ((φ i).φ.injective ((hσ i a).trans
      ((congrArg (fun b : β.marks => 𝒟'.proj (c' i) b) hab).trans (hσ i b).symm))))
  have hσs : ∀ i, Surjective (σ i) := fun i q => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 q.2
    have h3 : (φ i).φ '' (𝒟.proj (c i) '' α.P l) = 𝒟'.proj (c' i) '' β.P l := (φ i).2 l
    have h2 : 𝒟'.proj (c' i) q.1 ∈ (φ i).φ '' (𝒟.proj (c i) '' α.P l) := by rw [h3]; exact mem_image_of_mem _ hl
    obtain ⟨_, ⟨p, hp, rfl⟩, hpe⟩ := h2
    obtain ⟨a, rfl⟩ : p ∈ range z := by rw [hzr]; exact mem_iUnion_of_mem l hp
    exact ⟨a, Subtype.ext (injOn_marks (c := c' i) hoff' (σ i a).2 q.2 ((hσ i a).symm.trans hpe))⟩
  obtain ⟨τ, hτ⟩ := (𝒰.map σ).eq_pure_of_finite
  have hτ' : ∀ᶠ i in 𝒰, σ i = τ := by
    have h2 : {τ} ∈ 𝒰.map σ := by rw [hτ]; exact Ultrafilter.mem_pure.2 rfl
    exact h2
  -- the indices with the correspondence `τ`
  let s : {i // σ i = τ} → ι := Subtype.val
  have hsr : range s ∈ 𝒰 := by
    filter_upwards [hτ'] with i hi using ⟨⟨i, hi⟩, rfl⟩
  let 𝒱 := 𝒰.comap Subtype.val_injective hsr
  have hs : Tendsto s 𝒱 𝒰 := tendsto_comap
  obtain ⟨i₀, hi₀⟩ := hτ'.exists
  let w : Fin n → β.X.S := fun a => (τ a).1
  have hwP : ∀ a l, z a ∈ α.P l → w a ∈ β.P l := fun a l h => by
    have := hσP i₀ a l h
    rwa [hi₀] at this
  have hwr : range w = β.marks := by
    have h2 : Surjective τ := hi₀ ▸ hσs i₀
    rw [show w = Subtype.val ∘ τ from rfl, h2.range_comp, Subtype.range_coe]
  obtain ⟨g, hg⟩ := exists_limit_iso_of_points (𝒟 := 𝒟) (𝒟' := 𝒟') (hk := fun i => hk (s i)) (hk' := fun i => hk' (s i))
    (w := w) 𝒱 hzi hzr
    (fun i p hp hzp => disjoint_left.1 hα.off_nodes (hzm i) ⟨p, hp, hzp⟩)
    (fun i h => disjoint_left.1 hoff h (hzm i)) (Subtype.val_injective.comp (hi₀ ▸ hσi i₀)) hwr
    (fun i p hp hzp => disjoint_left.1 hβ.off_nodes (τ i).2 ⟨p, hp, hzp⟩)
    (fun i h => disjoint_left.1 hoff' h (τ i).2)
    (hasStableComponents_of_isStable hα hstα) (hasStableComponents_of_isStable hβ hstβ)
    (hc.comp hs) (hc'.comp hs) (hkt.comp hs) (hkt'.comp hs) (fun i => (φ (s i)).1) fun i a =>
      (hσ i.1 a).trans (congrArg (fun σ' : Fin n → β.marks => 𝒟'.proj (c' i.1) (σ' a).1) i.2)
  refine ⟨⟨g, fun l => Subset.antisymm ?_ fun q hq => ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, rfl⟩ : p ∈ range z := by rw [hzr]; exact mem_iUnion_of_mem l hp
    rw [hg]; exact hwP a l hp
  · obtain ⟨a, rfl⟩ : q ∈ range w := by rw [hwr]; exact mem_iUnion_of_mem l hq
    obtain ⟨l', hl'⟩ := mem_iUnion.1 (hzm a)
    have : l' = l := by
      by_contra hne
      exact disjoint_left.1 (hβ.disjoint l' l hne) (hwP a l' hl') hq
    exact ⟨z a, this ▸ hl', hg a⟩

end Limit

/-! ## 2. The topology of the space of isomorphism classes -/

/-- **The space of isomorphism classes of stable noded surfaces is a Hausdorff space** (a part of Theorem 2.2). -/
theorem t2Space_moduli (L : Type) : T2Space (Moduli L) := by
  refine t2Space_iff_disjoint_nhds.2 fun x y hne => ?_
  by_contra hd
  obtain ⟨α, hα, hst, rfl⟩ := x.exists_rep
  obtain ⟨β, hβ, hst', rfl⟩ := y.exists_rep
  obtain ⟨F, hF⟩ := hasUniversalFamilies L .exponential α hα hst
  obtain ⟨F', hF'⟩ := hasUniversalFamilies L .exponential β hβ hst'
  have h := hF.toIsUniformizing
  have h' := hF'.toIsUniformizing
  -- the pairs of parameters with isomorphic surfaces
  let ι : Type := {o : F.O × F'.O // F.cls .exponential h.adm h.stable o.1 = F'.cls .exponential h'.adm h'.stable o.2}
  let l : Filter ι := comap Subtype.val (𝓝 (0 : F.O) ×ˢ 𝓝 (0 : F'.O))
  have hl : l.NeBot := by
    refine comap_neBot fun t ht => ?_
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 ht
    have h1 := h.isOpenMap.image_mem_nhds hU
    have h2 := h'.isOpenMap.image_mem_nhds hV
    rw [h.cls_zero] at h1
    rw [h'.cls_zero] at h2
    have h3 : ¬ Disjoint (F.cls .exponential h.adm h.stable '' U) (F'.cls .exponential h'.adm h'.stable '' V) :=
      fun h4 => hd (Filter.disjoint_iff.2 ⟨_, h1, _, h2, h4⟩)
    obtain ⟨_, ⟨o, ho, rfl⟩, ⟨o', ho', he⟩⟩ := not_disjoint_iff.1 h3
    exact ⟨⟨(o, o'), he.symm⟩, hUV ⟨ho, ho'⟩⟩
  let 𝒰 : Ultrafilter ι := Ultrafilter.of l
  have h0 : Tendsto (fun i : ι => i.1) 𝒰 (𝓝 (0 : F.O) ×ˢ 𝓝 (0 : F'.O)) := tendsto_comap.mono_left (Ultrafilter.of_le l)
  have hcT : ∀ {α : MarkedSurface L} (F : LocalFamily α) {w : ι → F.O}, Tendsto w 𝒰 (𝓝 0) →
      Tendsto (fun i => F.c .exponential (w i)) 𝒰 (𝓝 0) ∧ Tendsto (fun i => F.𝔡.j (w i).1.2) 𝒰 (𝓝 α.X.j) := by
    intro α F w hw
    have hc0 : F.c .exponential 0 = 0 := GluingProfile.exponential.par_zero
    refine ⟨?_, ?_⟩
    · have := ((F.continuous_c .exponential).tendsto 0).comp hw
      rwa [hc0] at this
    · have hv : Tendsto (fun i => (w i).1.2) 𝒰 (𝓝 0) :=
        ((continuous_snd.comp continuous_subtype_val).tendsto (0 : F.O)).comp hw
      have := (F.𝔡.smooth 0 F.𝔡.zero_mem).continuousAt.tendsto.comp hv
      rwa [F.𝔡.j_zero] at this
  obtain ⟨a1, a2⟩ := hcT F (tendsto_fst.comp h0)
  obtain ⟨b1, b2⟩ := hcT F' (tendsto_snd.comp h0)
  exact hne (Moduli.mk_eq_iff.2 (exists_limit_iso_marked (hk := fun i : ι => F.agreesOn i.1.1)
    (hk' := fun i : ι => F'.agreesOn i.1.2) hα hst F.off_marks hβ hst' F'.off_marks 𝒰 a1 b1 a2 b2
    fun i => (Moduli.mk_eq_iff.1 i.2).some))

/-- **The space of isomorphism classes is second countable** (a part of Theorem 2.2), for finitely many labels. -/
theorem secondCountable_moduli (L : Type) [Finite L] : SecondCountableTopology (Moduli L) :=
  secondCountableTopology_moduli (theorem_2_13 L)

/-- **The set `N_{g,m}` of the classes of a given type is open** (a part of Theorem 2.2). -/
theorem isOpen_typeSet_moduli (g : ℤ) (m : L → ℕ) : IsOpen (typeSet (L := L) g m) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨α, hα, hst, rfl, hg, hm⟩
  obtain ⟨F, hF⟩ := hasUniversalFamilies L .exponential α hα hst
  have h := hF.toIsUniformizing
  have h1 := h.isOpenMap.image_mem_nhds (univ_mem (f := 𝓝 (0 : F.O)))
  rw [h.cls_zero] at h1
  refine mem_of_superset h1 ?_
  rintro _ ⟨o, -, rfl⟩
  refine ⟨F.surf .exponential o, _, _, rfl, (F.arithGenus_of_surf .exponential o).trans hg, fun l => ?_⟩
  exact ((injOn_marks (c := F.c .exponential o) F.off_marks).mono (subset_iUnion α.P l)).ncard_image.trans (hm l)

/-- The set `N_{g,m}` is closed. -/
theorem isClosed_typeSet_moduli (g : ℤ) (m : L → ℕ) : IsClosed (typeSet (L := L) g m) := by
  have : (typeSet (L := L) g m)ᶜ = ⋃ p : {p : ℤ × (L → ℕ) // p ≠ (g, m)}, typeSet p.1.1 p.1.2 := by
    ext q
    constructor
    · intro hq
      obtain ⟨α, hα, hst, rfl⟩ := q.exists_rep
      refine mem_iUnion.2 ⟨⟨(α.X.arithGenus, fun l => (α.P l).ncard), fun he => hq ?_⟩, α, hα, hst, rfl, rfl, fun _ => rfl⟩
      exact ⟨α, hα, hst, rfl, congrArg Prod.fst he, fun l => congrFun (congrArg Prod.snd he) l⟩
    · rintro h ⟨α, hα, hst, rfl, h1, h2⟩
      obtain ⟨⟨⟨g', m'⟩, hne⟩, β, hβ, hst', he, h3, h4⟩ := mem_iUnion.1 h
      obtain ⟨φ⟩ := Moduli.mk_eq_iff.1 he
      refine hne (Prod.ext ?_ (funext fun l => ?_))
      · exact h3.symm.trans ((arithGenus_iso φ.1).symm.trans h1)
      · refine (h4 l).symm.trans (Eq.trans ?_ (h2 l))
        have h5 : φ.1.φ '' α.P l = β.P l := φ.2 l
        rw [← h5]
        exact ncard_image_of_injective _ φ.1.φ.injective
  rw [← isOpen_compl_iff, this]
  exact isOpen_iUnion fun p => isOpen_typeSet_moduli _ _

end GWMemoir.General

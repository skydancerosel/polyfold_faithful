import GWMemoir.Skeleton

/-!
# Gluing a manifold to itself along a partial involution

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 12–14: the glued
surface `S_a` is obtained from a noded Riemann surface `S` by removing closed discs at the nodal
points and identifying the remaining annuli in pairs.  This file contains the part of that
construction which has nothing to do with surfaces.

A **gluing relation** `G : GluingRel E M` on a smooth manifold `M` consists of an open non-empty
set `G.dom ⊆ M` and a symmetric relation `G.rel` on it such that

* a point is related to at most one other point, and never to itself;
* `G.rel` is closed in `G.dom × G.dom`;
* near related points `p, q` the relation is the graph of a smooth map `τ` with `τ p = q`
  (the *deck germ* at `(p, q)`).

The quotient `G.Space` of `G.dom` by `p ∼ q ↔ p = q ∨ G.rel p q` is a Hausdorff smooth manifold,
and the projection, written as a map `G.proj : M → G.Space` (with an arbitrary value outside of
`G.dom`), is a local diffeomorphism on `G.dom`.

## Main results

* `GluingRel`, `GluingRel.Space`, `GluingRel.proj`; `proj_eq_iff`, `exists_rep`.
* `GluingRel.isOpen_iff`, `isOpen_image`, `isLocalHomeomorphOn`, `T2Space G.Space`.
* `GluingRel.loc`: `proj` as an `OpenPartialHomeomorph` near a point of `G.dom`.
* `ChartedSpace E G.Space`, `IsManifold 𝓘(ℝ, E) ∞ G.Space`; `contMDiffAt_proj`,
  `contMDiffAt_loc_symm`, `contMDiffAt_iff_comp_proj` (smoothness is tested on `M`).
* `GluingRel.lift`: maps out of `G.Space`.
* `GluingRel.mfderiv_proj_bijective`.
* `GluingRel.descend`: an almost complex structure on `M` that is invariant under the deck germs
  (`GluingRel.Invariant`) descends to `G.Space`; `descend_proj`: the projection is holomorphic.
* `GluingRel.Carries`, `Carries.diffeo`, `Carries.diffeo_holo`: a diffeomorphism of the manifolds
  which carries one gluing relation to another induces a (holomorphic) diffeomorphism of the glued
  spaces; `projDiffeo`: the case where nothing is glued.
* `GluingRel.compactSpace_of`: `G.Space` is compact if a compact subset of `G.dom` meets every
  class.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-! ## 1. Gluing relations and the quotient set -/

variable (E M) in
/-- **A gluing relation** on `M`: an open set `dom` and a symmetric relation `rel` on it, whose
classes have at most two points, which is closed in `dom × dom`, and which near related points is
the graph of a smooth map. -/
structure GluingRel where
  dom : Set M
  isOpen_dom : IsOpen dom
  nonempty_dom : dom.Nonempty
  rel : M → M → Prop
  mem_dom : ∀ {p q}, rel p q → p ∈ dom
  symm : ∀ {p q}, rel p q → rel q p
  irrefl : ∀ p, ¬ rel p p
  unique : ∀ {p q r}, rel p q → rel q r → p = r
  closed : ∀ p ∈ dom, ∀ q ∈ dom, (∃ᶠ z in 𝓝 (p, q), rel z.1 z.2) → rel p q
  deck : ∀ {p q}, rel p q → ∃ τ : M → M, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ τ p ∧ τ p = q ∧
    ∀ᶠ p' in 𝓝 p, rel p' (τ p')

namespace GluingRel

variable (G : GluingRel E M)

lemma mem_dom_right {p q : M} (h : G.rel p q) : q ∈ G.dom := G.mem_dom (G.symm h)

lemma ne_of_rel {p q : M} (h : G.rel p q) : p ≠ q := by
  rintro rfl; exact G.irrefl p h

/-- The equivalence relation `p = q ∨ rel p q` on `dom`. -/
def setoid : Setoid G.dom where
  r p q := p = q ∨ G.rel p q
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr (G.symm h)
      trans := by
        rintro p q r (rfl | h) (rfl | h')
        · exact Or.inl rfl
        · exact Or.inr h'
        · exact Or.inr h
        · exact Or.inl (Subtype.ext (G.unique h h')) }

/-- **The glued space**: the quotient of `dom` by the relation. -/
def Space : Type := Quotient G.setoid

instance : TopologicalSpace G.Space := inferInstanceAs (TopologicalSpace (Quotient G.setoid))

instance : Nonempty G.Space := ⟨Quotient.mk G.setoid ⟨_, G.nonempty_dom.some_mem⟩⟩

open Classical in
/-- **The projection** `dom → G.Space`, as a map on `M` (with an arbitrary value outside of
`dom`). -/
def proj (p : M) : G.Space :=
  if h : p ∈ G.dom then Quotient.mk G.setoid ⟨p, h⟩ else Classical.arbitrary _

variable {G}

lemma proj_of_mem {p : M} (h : p ∈ G.dom) : G.proj p = Quotient.mk G.setoid ⟨p, h⟩ := dif_pos h

lemma proj_eq_iff {p q : M} (hp : p ∈ G.dom) (hq : q ∈ G.dom) :
    G.proj p = G.proj q ↔ p = q ∨ G.rel p q := by
  rw [proj_of_mem hp, proj_of_mem hq]
  refine (Quotient.eq (r := G.setoid)).trans ?_
  change (⟨p, hp⟩ : G.dom) = ⟨q, hq⟩ ∨ G.rel p q ↔ _
  rw [Subtype.mk.injEq]

lemma proj_eq_of_rel {p q : M} (h : G.rel p q) : G.proj p = G.proj q :=
  (proj_eq_iff (G.mem_dom h) (G.mem_dom_right h)).2 (Or.inr h)

/-- Every point of the glued space has a representative in `dom`. -/
lemma exists_rep (x : G.Space) : ∃ p ∈ G.dom, G.proj p = x := by
  induction x using Quotient.inductionOn with
  | h p => exact ⟨p, p.2, proj_of_mem p.2⟩

variable (G) in
/-- A chosen representative of a point of the glued space. -/
def rep (x : G.Space) : M := (exists_rep x).choose

lemma rep_mem (x : G.Space) : G.rep x ∈ G.dom := (exists_rep x).choose_spec.1

@[simp] lemma proj_rep (x : G.Space) : G.proj (G.rep x) = x := (exists_rep x).choose_spec.2

lemma nonempty_carrier (G : GluingRel E M) : Nonempty M := ⟨G.nonempty_dom.some⟩

/-! ## 2. The quotient topology -/

/-- A set is open in the glued space iff its preimage in `dom` is open. -/
lemma isOpen_iff {V : Set G.Space} : IsOpen V ↔ IsOpen (G.dom ∩ G.proj ⁻¹' V) := by
  have h : ((↑) : G.dom → M) '' ((Quotient.mk G.setoid) ⁻¹' V) = G.dom ∩ G.proj ⁻¹' V := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, by rw [mem_preimage, proj_of_mem q.2]; exact hq⟩
    · rintro ⟨hp, hV⟩
      exact ⟨⟨p, hp⟩, by rw [mem_preimage, proj_of_mem hp] at hV; exact hV, rfl⟩
  rw [← h, ← G.isOpen_dom.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
  exact isOpen_coinduced

lemma continuousOn_proj : ContinuousOn G.proj G.dom :=
  (continuousOn_open_iff G.isOpen_dom).2 fun _ hV => isOpen_iff.1 hV

lemma continuousAt_proj {p : M} (hp : p ∈ G.dom) : ContinuousAt G.proj p :=
  continuousOn_proj.continuousAt (G.isOpen_dom.mem_nhds hp)

/-- The deck germ at two points of `dom` with the same image. -/
lemma exists_deck {p q : M} (hp : p ∈ G.dom) (hq : q ∈ G.dom) (h : G.proj p = G.proj q) :
    ∃ τ : M → M, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ τ p ∧ τ p = q ∧
      ∀ᶠ p' in 𝓝 p, τ p' ∈ G.dom ∧ G.proj (τ p') = G.proj p' := by
  rcases (proj_eq_iff hp hq).1 h with rfl | h
  · exact ⟨id, contMDiffAt_id, rfl, by
      filter_upwards [G.isOpen_dom.mem_nhds hp] with p' hp' using ⟨hp', rfl⟩⟩
  · obtain ⟨τ, h1, h2, h3⟩ := G.deck h
    exact ⟨τ, h1, h2, h3.mono fun p' hp' => ⟨G.mem_dom_right hp', (proj_eq_of_rel hp').symm⟩⟩

/-- The projection is open on `dom`. -/
lemma isOpen_image {U : Set M} (hU : IsOpen U) (hUd : U ⊆ G.dom) : IsOpen (G.proj '' U) := by
  rw [isOpen_iff, isOpen_iff_mem_nhds]
  rintro p ⟨hp, q, hq, hqp⟩
  obtain ⟨τ, h1, h2, h3⟩ := exists_deck hp (hUd hq) hqp.symm
  have hU' : ∀ᶠ p' in 𝓝 p, τ p' ∈ U :=
    h1.continuousAt.preimage_mem_nhds (hU.mem_nhds (h2 ▸ hq))
  filter_upwards [G.isOpen_dom.mem_nhds hp, h3, hU'] with p' hp' hτ hτU
  exact ⟨hp', τ p', hτU, hτ.2⟩

lemma image_mem_nhds {U : Set M} {p : M} (hp : p ∈ G.dom) (hU : U ∈ 𝓝 p) :
    G.proj '' U ∈ 𝓝 (G.proj p) := by
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 (inter_mem hU (G.isOpen_dom.mem_nhds hp))
  exact mem_of_superset ((isOpen_image hV fun _ h => (hVU h).2).mem_nhds ⟨p, hpV, rfl⟩)
    (image_mono fun _ h => (hVU h).1)

/-- The projection is injective near every point of `dom`. -/
lemma exists_injOn {p : M} (hp : p ∈ G.dom) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ G.dom ∧ InjOn G.proj U := by
  have h : ¬ ∃ᶠ z in 𝓝 (p, p), G.rel z.1 z.2 := fun h => G.irrefl p (G.closed p hp p hp h)
  rw [not_frequently, nhds_prod_eq] at h
  obtain ⟨t, ht, h⟩ := (eventually_prod_self_iff (r := fun a b => ¬ G.rel a b)).1 h
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 (inter_mem ht (G.isOpen_dom.mem_nhds hp))
  refine ⟨V, hV, hpV, fun _ h => (hVU h).2, fun q hq r hr hqr => ?_⟩
  exact ((proj_eq_iff (hVU hq).2 (hVU hr).2).1 hqr).resolve_right
    (h q (hVU hq).1 r (hVU hr).1)

/-- **The projection as a partial homeomorphism** on an open subset of `dom` on which it is
injective. -/
def locOf (U : Set M) (hU : IsOpen U) (hUd : U ⊆ G.dom) (hinj : InjOn G.proj U) :
    OpenPartialHomeomorph M G.Space :=
  haveI := nonempty_carrier G
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv G.proj U)
    (continuousOn_proj.mono hUd)
    (by
      intro V hV
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
      have : (hinj.toPartialEquiv G.proj U).source.domRestrict (hinj.toPartialEquiv G.proj U) ''
          (Subtype.val ⁻¹' W) = G.proj '' (U ∩ W) := by
        ext x
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q, ⟨q.2, hq⟩, rfl⟩
        · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨q, h1⟩, h2, rfl⟩
      rw [this]
      exact isOpen_image (hU.inter hW) (inter_subset_left.trans hUd))
    hU

@[simp] lemma coe_locOf {U : Set M} (hU : IsOpen U) (hUd : U ⊆ G.dom) (hinj : InjOn G.proj U) :
    (locOf U hU hUd hinj : M → G.Space) = G.proj := rfl

@[simp] lemma locOf_source {U : Set M} (hU : IsOpen U) (hUd : U ⊆ G.dom)
    (hinj : InjOn G.proj U) : (locOf U hU hUd hinj).source = U := rfl

/-- **The projection near a point `p` of `dom`**, as a partial homeomorphism. -/
def loc {p : M} (hp : p ∈ G.dom) : OpenPartialHomeomorph M G.Space :=
  locOf _ (exists_injOn hp).choose_spec.1 (exists_injOn hp).choose_spec.2.2.1
    (exists_injOn hp).choose_spec.2.2.2

@[simp] lemma coe_loc {p : M} (hp : p ∈ G.dom) : (loc hp : M → G.Space) = G.proj := rfl

lemma mem_loc_source {p : M} (hp : p ∈ G.dom) : p ∈ (loc hp).source :=
  (exists_injOn hp).choose_spec.2.1

lemma loc_source_subset {p : M} (hp : p ∈ G.dom) : (loc hp).source ⊆ G.dom :=
  (exists_injOn hp).choose_spec.2.2.1

lemma isLocalHomeomorphOn : IsLocalHomeomorphOn G.proj G.dom := fun _ hp =>
  ⟨loc hp, mem_loc_source hp, (coe_loc hp).symm⟩

lemma map_nhds_proj {p : M} (hp : p ∈ G.dom) : (𝓝 p).map G.proj = 𝓝 (G.proj p) :=
  isLocalHomeomorphOn.map_nhds_eq hp

lemma eventually_nhds_proj {p : M} (hp : p ∈ G.dom) {P : G.Space → Prop} :
    (∀ᶠ x in 𝓝 (G.proj p), P x) ↔ ∀ᶠ q in 𝓝 p, P (G.proj q) := by
  rw [← map_nhds_proj hp, eventually_map]

/-- **The glued space is Hausdorff**, since the relation is closed. -/
instance [T2Space M] : T2Space G.Space := by
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy => ?_
  obtain ⟨p, hp, rfl⟩ := exists_rep x
  obtain ⟨q, hq, rfl⟩ := exists_rep y
  have hne : p ≠ q := by rintro rfl; exact hxy rfl
  have hr : ¬ G.rel p q := fun h => hxy (proj_eq_of_rel h)
  have h1 : ∀ᶠ z in 𝓝 (p, q), ¬ G.rel z.1 z.2 :=
    not_frequently.1 fun h => hr (G.closed p hp q hq h)
  have h2 : ∀ᶠ z in 𝓝 (p, q), z.1 ≠ z.2 :=
    (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne
  have h3 := h1.and h2
  rw [nhds_prod_eq] at h3
  obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.1 h3
  have hU' := inter_mem hU (G.isOpen_dom.mem_nhds hp)
  have hV' := inter_mem hV (G.isOpen_dom.mem_nhds hq)
  refine Filter.disjoint_iff.2 ⟨_, image_mem_nhds hp hU', _, image_mem_nhds hq hV', ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have hz := h (mk_mem_prod ha.1 hb.1)
  exact ((proj_eq_iff ha.2 hb.2).1 hab.symm).elim hz.2 hz.1

/-- `G.Space` is compact if a compact subset of `dom` meets every class. -/
theorem compactSpace_of {K : Set M} (hK : IsCompact K) (hKd : K ⊆ G.dom)
    (h : ∀ p ∈ G.dom, ∃ q ∈ K, G.proj q = G.proj p) : CompactSpace G.Space := by
  refine ⟨?_⟩
  have : (univ : Set G.Space) = G.proj '' K := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨p, hp, rfl⟩ := exists_rep x
    obtain ⟨q, hq, hqp⟩ := h p hp
    exact ⟨q, hq, hqp⟩
  rw [this]
  exact hK.image_of_continuousOn (continuousOn_proj.mono hKd)

/-! ## 3. The smooth structure -/

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A local inverse of the projection, followed after the projection, is a deck germ; in
particular it is smooth. -/
lemma contMDiffAt_symm_comp_proj {e : OpenPartialHomeomorph M G.Space} (he : ⇑e = G.proj)
    (hed : e.source ⊆ G.dom) {p : M} (hp : p ∈ G.dom) (hpe : G.proj p ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e.symm ∘ G.proj) p := by
  have hq : e.symm (G.proj p) ∈ e.source := e.map_target hpe
  have hqp : G.proj (e.symm (G.proj p)) = G.proj p := by rw [← he]; exact e.right_inv (he ▸ hpe)
  obtain ⟨τ, h1, h2, h3⟩ := exists_deck hp (hed hq) hqp.symm
  refine h1.congr_of_eventuallyEq ?_
  have h4 : ∀ᶠ p' in 𝓝 p, τ p' ∈ e.source :=
    h1.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (h2 ▸ hq))
  filter_upwards [h3, h4] with p' hp' hp''
  rw [comp_apply, ← hp'.2, ← he]
  exact e.left_inv hp''

/-- **The smooth structure of the glued space**: the charts of `M` read through the local inverses
of the projection. -/
instance : ChartedSpace E G.Space where
  atlas := {f | ∃ e : OpenPartialHomeomorph M G.Space, ⇑e = G.proj ∧ e.source ⊆ G.dom ∧
    ∃ c ∈ atlas E M, f = e.symm ≫ₕ c}
  chartAt x := (loc (rep_mem x)).symm ≫ₕ chartAt E (G.rep x)
  mem_chart_source x := by
    have h := mem_loc_source (rep_mem x)
    have h1 : (loc (rep_mem x)) (G.rep x) = x := proj_rep x
    have h2 : x ∈ (loc (rep_mem x)).target := by
      have := (loc (rep_mem x)).map_source h
      rwa [h1] at this
    have h3 : (loc (rep_mem x)).symm x = G.rep x := by
      have := (loc (rep_mem x)).left_inv h
      rwa [h1] at this
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨h2, by rw [mem_preimage, h3]; exact mem_chart_source E _⟩
  chart_mem_atlas x := ⟨_, coe_loc _, loc_source_subset _, _, chart_mem_atlas E _, rfl⟩

lemma chartAt_eq (x : G.Space) :
    chartAt E x = (loc (rep_mem x)).symm ≫ₕ chartAt E (G.rep x) := rfl

/-- **The glued space is a smooth manifold.** -/
instance : IsManifold 𝓘(ℝ, E) ∞ G.Space := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨e, he, hed, c, hc, rfl⟩ ⟨e', he', hed', c', hc', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
    preimage_id_eq, id_eq, range_id, inter_univ]
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  simp only [OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_source, mem_inter_iff,
    mem_preimage, OpenPartialHomeomorph.coe_trans, comp_apply] at hz
  obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hz
  have hp := hed hz2
  rw [he] at hz3 hz4
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).contMDiffAt
      (c.open_target.mem_nhds hz1)
  have h2 := contMDiffAt_symm_comp_proj he' hed' hp hz3
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c' (e'.symm (G.proj (c.symm z))) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
      (c'.open_source.mem_nhds hz4)
  have h4 := (h3.comp (c.symm z) h2).comp z h1
  refine contMDiffAt_iff_contDiffAt.1 (h4.congr_of_eventuallyEq ?_)
  refine Eventually.of_forall fun w => ?_
  simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm, comp_apply, he]

/-- The projection is smooth on `dom`. -/
theorem contMDiffAt_proj {p : M} (hp : p ∈ G.dom) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G.proj p := by
  set x := G.proj p with hx
  set e := loc (rep_mem x) with he
  have hxs := mem_chart_source E x
  have hxe : x ∈ e.target := by
    rw [chartAt_eq, OpenPartialHomeomorph.trans_source] at hxs; exact hxs.1
  have hxc : e.symm x ∈ (chartAt E (G.rep x)).source := by
    rw [chartAt_eq, OpenPartialHomeomorph.trans_source] at hxs; exact hxs.2
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x ∘ G.proj) p := by
    have a1 := contMDiffAt_symm_comp_proj (coe_loc (rep_mem x)) (loc_source_subset _) hp hxe
    have a2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E (G.rep x)) ((e.symm ∘ G.proj) p) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
        ((chartAt E (G.rep x)).open_source.mem_nhds hxc)
    exact a2.comp p a1
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x).symm (chartAt E x (G.proj p)) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
      ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source hxs))
  refine (h2.comp p h1).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_proj hp).preimage_mem_nhds
    ((chartAt E x).open_source.mem_nhds hxs)] with q hq
  exact ((chartAt E x).left_inv hq).symm

/-- A local inverse of the projection is smooth. -/
theorem contMDiffAt_symm {e : OpenPartialHomeomorph M G.Space} (he : ⇑e = G.proj)
    (hed : e.source ⊆ G.dom) {x : G.Space} (hx : x ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm x := by
  set e₀ := loc (rep_mem x) with he₀
  set c := chartAt E (G.rep x) with hc
  have hxs := mem_chart_source E x
  have hs := hxs
  rw [chartAt_eq, OpenPartialHomeomorph.trans_source] at hs
  have h0 : e₀.symm x = G.rep x := by
    have h1 : e₀ (G.rep x) = x := proj_rep x
    have := e₀.left_inv (mem_loc_source (rep_mem x))
    rwa [h1] at this
  -- `e₀.symm = c.symm ∘ chartAt x` near `x`
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₀.symm x := by
    have a1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x) x :=
      (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
        ((chartAt E x).open_source.mem_nhds hxs)
    have a2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (chartAt E x x) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hs.2))
    refine (a2.comp x a1).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E x).open_source.mem_nhds hxs] with y hy
    rw [chartAt_eq, OpenPartialHomeomorph.trans_source] at hy
    exact (c.left_inv hy.2).symm
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e.symm ∘ G.proj) (e₀.symm x) := by
    rw [h0]
    exact contMDiffAt_symm_comp_proj he hed (rep_mem x) (by rw [proj_rep]; exact hx)
  refine (h2.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_target.mem_nhds hs.1] with y hy
  have : G.proj (e₀.symm y) = y := e₀.right_inv hy
  simp only [comp_apply, this]

lemma mem_loc_target {p : M} (hp : p ∈ G.dom) : G.proj p ∈ (loc hp).target :=
  (loc hp).map_source (mem_loc_source hp)

@[simp] lemma loc_symm_proj {p : M} (hp : p ∈ G.dom) : (loc hp).symm (G.proj p) = p :=
  (loc hp).left_inv (mem_loc_source hp)

lemma proj_loc_symm {p : M} (hp : p ∈ G.dom) {x : G.Space} (hx : x ∈ (loc hp).target) :
    G.proj ((loc hp).symm x) = x := (loc hp).right_inv hx

theorem contMDiffAt_loc_symm {p : M} (hp : p ∈ G.dom) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (loc hp).symm (G.proj p) :=
  contMDiffAt_symm (coe_loc hp) (loc_source_subset hp) (mem_loc_target hp)

section Test

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type} [TopologicalSpace N]
  [ChartedSpace F N]

/-- **Smoothness of a map on the glued space is tested on `M`.** -/
theorem contMDiffAt_iff_comp_proj {n : ℕ∞} {f : G.Space → N} {p : M} (hp : p ∈ G.dom) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n f (G.proj p) ↔
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n (f ∘ G.proj) p := by
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine ⟨fun h => h.comp p ((contMDiffAt_proj hp).of_le hn), fun h => ?_⟩
  have h' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n (f ∘ G.proj) ((loc hp).symm (G.proj p)) := by
    rwa [loc_symm_proj]
  refine (h'.comp _ ((contMDiffAt_loc_symm hp).of_le hn)).congr_of_eventuallyEq ?_
  filter_upwards [(loc hp).open_target.mem_nhds (mem_loc_target hp)] with y hy
  simp only [comp_apply, proj_loc_symm hp hy]

end Test

/-! ## 4. Maps out of the glued space -/

section Lift

variable {N : Type*}

variable (G) in
/-- The map on the glued space induced by a map on `M`. -/
def lift (f : M → N) : G.Space → N := fun x => f (G.rep x)

/-- A map which takes equal values at related points factors through the projection. -/
lemma lift_proj {f : M → N} (hf : ∀ p q, G.rel p q → f p = f q) {p : M} (hp : p ∈ G.dom) :
    G.lift f (G.proj p) = f p := by
  rcases (proj_eq_iff (rep_mem _) hp).1 (proj_rep (G.proj p)) with h | h
  · exact congrArg f h
  · exact hf _ _ h

lemma lift_comp_proj_eventuallyEq {f : M → N} (hf : ∀ p q, G.rel p q → f p = f q) {p : M}
    (hp : p ∈ G.dom) : G.lift f ∘ G.proj =ᶠ[𝓝 p] f := by
  filter_upwards [G.isOpen_dom.mem_nhds hp] with q hq using lift_proj hf hq

lemma continuousAt_iff_comp_proj [TopologicalSpace N] {f : G.Space → N} {p : M}
    (hp : p ∈ G.dom) : ContinuousAt f (G.proj p) ↔ ContinuousAt (f ∘ G.proj) p := by
  rw [ContinuousAt, ContinuousAt, ← map_nhds_proj hp, tendsto_map'_iff]; rfl

lemma continuousAt_lift [TopologicalSpace N] {f : M → N}
    (hf : ∀ p q, G.rel p q → f p = f q) {p : M} (hp : p ∈ G.dom) (h : ContinuousAt f p) :
    ContinuousAt (G.lift f) (G.proj p) :=
  (continuousAt_iff_comp_proj hp).2 (h.congr (lift_comp_proj_eventuallyEq hf hp).symm)

end Lift

theorem contMDiffAt_lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type}
    [TopologicalSpace N] [ChartedSpace F N] {n : ℕ∞} {f : M → N}
    (hf : ∀ p q, G.rel p q → f p = f q) {p : M} (hp : p ∈ G.dom)
    (h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n f p) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n (G.lift f) (G.proj p) :=
  (contMDiffAt_iff_comp_proj hp).2 (h.congr_of_eventuallyEq (lift_comp_proj_eventuallyEq hf hp))

/-! ## 5. The differential of the projection -/

variable (G) in
/-- The differential of the projection at `p`, as a linear map of the model space. -/
def dproj (p : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G.proj p

lemma mdifferentiableAt_proj {p : M} (hp : p ∈ G.dom) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) G.proj p := (contMDiffAt_proj hp).mdifferentiableAt (by simp)

/-- The differential of the local inverse at `proj p`. -/
def dlocSymm {p : M} (hp : p ∈ G.dom) (x : G.Space) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (loc hp).symm x

lemma dlocSymm_dproj {p q : M} (hp : p ∈ G.dom) (hq : q ∈ (loc hp).source) (v : E) :
    dlocSymm hp (G.proj q) (G.dproj q v) = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (loc hp).symm (G.proj q) :=
    (contMDiffAt_symm (coe_loc hp) (loc_source_subset hp)
      ((loc hp).map_source hq)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp q h1 (mdifferentiableAt_proj (loc_source_subset hp hq))
  have h3 : ((loc hp).symm ∘ G.proj) =ᶠ[𝓝 q] id := by
    filter_upwards [(loc hp).open_source.mem_nhds hq] with r hr using (loc hp).left_inv hr
  rw [h3.mfderiv_eq, mfderiv_id] at h2
  exact (congrArg (fun L => L v) h2).symm

lemma dproj_dlocSymm {p : M} (hp : p ∈ G.dom) {x : G.Space} (hx : x ∈ (loc hp).target) (v : E) :
    G.dproj ((loc hp).symm x) (dlocSymm hp x v) = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (loc hp).symm x :=
    (contMDiffAt_symm (coe_loc hp) (loc_source_subset hp) hx).mdifferentiableAt (by simp)
  have hq := (loc hp).map_target hx
  have h2 := mfderiv_comp x (mdifferentiableAt_proj (loc_source_subset hp hq)) h1
  have h3 : (G.proj ∘ (loc hp).symm) =ᶠ[𝓝 x] id := by
    filter_upwards [(loc hp).open_target.mem_nhds hx] with r hr using (loc hp).right_inv hr
  rw [h3.mfderiv_eq, mfderiv_id] at h2
  exact (congrArg (fun L => L v) h2).symm

/-- **The projection is a local diffeomorphism**: its differential is bijective on `dom`. -/
theorem mfderiv_proj_bijective {p : M} (hp : p ∈ G.dom) : Bijective (G.dproj p) :=
  ⟨fun v w h => by
    rw [← dlocSymm_dproj hp (mem_loc_source hp) v, h, dlocSymm_dproj hp (mem_loc_source hp)],
   fun v => ⟨dlocSymm hp (G.proj p) v, by
    have := dproj_dlocSymm hp (mem_loc_target hp) v
    rwa [loc_symm_proj] at this⟩⟩

/-! ## 6. Almost complex structures -/

variable (G) in
/-- An almost complex structure on `M` is **invariant** if the deck germs are holomorphic. -/
def Invariant (k : AlmostComplexStructure E M) : Prop :=
  ∀ p q, G.rel p q → ∃ τ : M → M, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ τ p ∧ τ p = q ∧
    (∀ᶠ p' in 𝓝 p, G.rel p' (τ p')) ∧
    ∀ v : E, (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) τ p (k.J p v)) =
      k.J q (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) τ p v)

/-- The field of endomorphisms `Tπ ∘ k ∘ Tπ⁻¹` on the glued space. -/
def descendJ (k : AlmostComplexStructure E M) (x : G.Space) : E →L[ℝ] E :=
  (G.dproj (G.rep x)).comp ((k.J (G.rep x)).comp (dlocSymm (rep_mem x) x))

/-- The projection intertwines `k` with the descended field. -/
lemma descendJ_proj {k : AlmostComplexStructure E M} (hk : G.Invariant k) {p : M}
    (hp : p ∈ G.dom) (v : E) :
    descendJ k (G.proj p) (G.dproj p v) = G.dproj p (k.J p v) := by
  set q := G.rep (G.proj p) with hqdef
  have hq : q ∈ G.dom := rep_mem _
  have hqp : G.proj q = G.proj p := proj_rep _
  have hinv : ∀ w, dlocSymm hq (G.proj p) (G.dproj q w) = w := fun w => by
    rw [← hqp]; exact dlocSymm_dproj hq (mem_loc_source hq) w
  change G.dproj q (k.J q (dlocSymm hq (G.proj p) (G.dproj p v))) = _
  rcases (proj_eq_iff hp hq).1 hqp.symm with h | h
  · have e1 : G.dproj p = G.dproj q := congrArg _ h
    have e2 : k.J p = k.J q := congrArg _ h
    rw [e1, e2, hinv]
  · obtain ⟨τ, h1, h2, h3, h4⟩ := hk p q h
    have hd : ∀ w, G.dproj p w = G.dproj q (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) τ p w) := by
      intro w
      have a1 := mfderiv_comp p (by rw [h2]; exact mdifferentiableAt_proj hq)
        (h1.mdifferentiableAt (by simp))
      have a2 : (G.proj ∘ τ) =ᶠ[𝓝 p] G.proj := by
        filter_upwards [h3] with r hr using (proj_eq_of_rel hr).symm
      rw [a2.mfderiv_eq, h2] at a1
      exact congrArg (fun L => L w) a1
    rw [hd v, hinv, hd, h4]

/-- **An invariant almost complex structure descends to the glued space.** -/
def descend (k : AlmostComplexStructure E M) (hk : G.Invariant k) :
    AlmostComplexStructure E G.Space where
  J := descendJ k
  sq x := by
    ext v
    obtain ⟨p, hp, rfl⟩ := exists_rep x
    obtain ⟨w, rfl⟩ := (mfderiv_proj_bijective hp).2 v
    change descendJ k (G.proj p) (descendJ k (G.proj p) (G.dproj p w)) = -(G.dproj p w)
    rw [descendJ_proj hk hp, descendJ_proj hk hp]
    have h := congrArg (fun L => L w) (k.sq p)
    change k.J p (k.J p w) = -w at h
    rw [h, map_neg]
  smooth x₀ := by
    obtain ⟨p₀, hp₀, rfl⟩ := exists_rep x₀
    set s := (loc hp₀).symm with hs
    have hs0 : s (G.proj p₀) = p₀ := loc_symm_proj hp₀
    have hsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s (G.proj p₀) := contMDiffAt_loc_symm hp₀
    have hA : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E)
        s (fun x => G.proj (s x)) (fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G.proj (s x))
        (G.proj p₀)) (G.proj p₀) := by
      refine ContMDiffAt.mfderiv (n := ∞) (fun _ => G.proj) s ?_ hsm (by simp)
      have : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G.proj (s (G.proj p₀)) := by
        rw [hs0]; exact contMDiffAt_proj hp₀
      exact ContMDiffAt.comp (G.proj p₀, s (G.proj p₀)) this contMDiffAt_snd
    have hB : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun x => inTangentCoordinates 𝓘(ℝ, E)
        𝓘(ℝ, E) id id k.J p₀ (s x)) (G.proj p₀) := by
      have := k.smooth p₀
      rw [← hs0] at this
      have h := this.comp (G.proj p₀) hsm
      rw [hs0] at h
      exact h
    have hC := hsm.mfderiv_const (m := ∞) (by simp)
    refine ((hA.clm_comp (hB.clm_comp hC))).congr_of_eventuallyEq ?_
    have hcs : ContinuousAt s (G.proj p₀) := hsm.continuousAt
    filter_upwards [(chartAt E (G.proj p₀)).open_source.mem_nhds (mem_chart_source E _),
      hcs.preimage_mem_nhds ((chartAt E p₀).open_source.mem_nhds
        (by rw [hs0]; exact mem_chart_source E _)),
      (loc hp₀).open_target.mem_nhds (mem_loc_target hp₀)] with x hx hx1 hx2
    have hpx : G.proj (s x) = x := proj_loc_symm hp₀ hx2
    have hsd : s x ∈ G.dom := loc_source_subset hp₀ ((loc hp₀).map_target hx2)
    have e1 := inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) id id (descendJ k)
      (x₀ := G.proj p₀) (x := x) hx hx
    have e2 := inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) s (fun x => G.proj (s x))
      (fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G.proj (s x)) (x₀ := G.proj p₀) (x := x)
        (by rw [hs0]; exact hx1) (by simp only [hpx, hs0]; exact hx)
    have e3 := inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) id id k.J
      (x₀ := p₀) (x := s x) hx1 hx1
    have e4 := inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) id s
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s) (x₀ := G.proj p₀) (x := x) hx (by rw [hs0]; exact hx1)
    refine e1.trans (Eq.trans ?_ (congrArg₂ ContinuousLinearMap.comp e2
      (congrArg₂ ContinuousLinearMap.comp e3 e4)).symm)
    ext v
    simp only [id_eq, ContinuousLinearMap.comp_apply, hs0, hpx]
    have hx1' : s x ∈ (extChartAt 𝓘(ℝ, E) p₀).source := by rw [extChartAt_source]; exact hx1
    have hself := mem_extChartAt_source (I := 𝓘(ℝ, E)) (s x)
    have key : ∀ w : E, tangentCoordChange 𝓘(ℝ, E) p₀ (s x) (s x)
        (tangentCoordChange 𝓘(ℝ, E) (s x) p₀ (s x) w) = w := fun w => by
      rw [tangentCoordChange_comp ⟨⟨hself, hx1'⟩, hself⟩, tangentCoordChange_self hself]
    set w : E := tangentCoordChange 𝓘(ℝ, E) (G.proj p₀) x x v with hw
    change tangentCoordChange 𝓘(ℝ, E) x (G.proj p₀) x (descendJ k x w) =
      tangentCoordChange 𝓘(ℝ, E) x (G.proj p₀) x (G.dproj (s x)
        (tangentCoordChange 𝓘(ℝ, E) p₀ (s x) (s x) (tangentCoordChange 𝓘(ℝ, E) (s x) p₀ (s x)
          (k.J (s x) (tangentCoordChange 𝓘(ℝ, E) p₀ (s x) (s x)
            (tangentCoordChange 𝓘(ℝ, E) (s x) p₀ (s x) (dlocSymm hp₀ x w)))))))
    rw [key, key]
    congr 1
    have := descendJ_proj hk hsd (dlocSymm hp₀ x w)
    rw [dproj_dlocSymm hp₀ hx2, hpx] at this
    exact this

/-- **The projection is holomorphic** from `k` to the descended structure. -/
theorem descend_proj {k : AlmostComplexStructure E M} (hk : G.Invariant k) {p : M}
    (hp : p ∈ G.dom) (v : E) :
    (descend k hk).J (G.proj p) (G.dproj p v) = G.dproj p (k.J p v) :=
  descendJ_proj hk hp v

/-- The descended structure is the only one for which the projection is holomorphic. -/
theorem descend_unique {k : AlmostComplexStructure E M} (hk : G.Invariant k)
    {k' : AlmostComplexStructure E G.Space}
    (h : ∀ p ∈ G.dom, ∀ v, k'.J (G.proj p) (G.dproj p v) = G.dproj p (k.J p v)) (x : G.Space) :
    k'.J x = (descend k hk).J x := by
  obtain ⟨p, hp, rfl⟩ := exists_rep x
  ext v
  obtain ⟨w, rfl⟩ := (mfderiv_proj_bijective hp).2 v
  rw [h p hp, descend_proj hk hp]

/-! ## 7. Diffeomorphisms of glued spaces -/

section Congr

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
  {G' : GluingRel E M'}

/-- A diffeomorphism `φ : M → M'` **carries** `G` to `G'` if it maps `dom` onto `dom'` and related
points to related points. -/
structure Carries (G : GluingRel E M) (G' : GluingRel E M')
    (φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M' ∞) : Prop where
  dom : ∀ p, φ p ∈ G'.dom ↔ p ∈ G.dom
  rel : ∀ p q, G'.rel (φ p) (φ q) ↔ G.rel p q

lemma Carries.symm {φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M' ∞} (h : Carries G G' φ) :
    Carries G' G φ.symm where
  dom p := by rw [← h.dom, φ.apply_symm_apply]
  rel p q := by rw [← h.rel, φ.apply_symm_apply, φ.apply_symm_apply]

variable (G G') in
/-- The map of glued spaces induced by a map `φ : M → M'`. -/
def mapSpace (φ : M → M') : G.Space → G'.Space := G.lift (G'.proj ∘ φ)

lemma Carries.mapSpace_proj {φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M' ∞} (h : Carries G G' φ)
    {p : M} (hp : p ∈ G.dom) : mapSpace G G' φ (G.proj p) = G'.proj (φ p) :=
  lift_proj (f := G'.proj ∘ φ) (fun p q hpq => proj_eq_of_rel ((h.rel p q).2 hpq)) hp

lemma Carries.contMDiff_mapSpace {φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M' ∞}
    (h : Carries G G' φ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (mapSpace G G' φ) := by
  intro x
  obtain ⟨p, hp, rfl⟩ := exists_rep x
  refine contMDiffAt_lift (n := ⊤) (fun p q hpq => proj_eq_of_rel ((h.rel p q).2 hpq)) hp ?_
  exact (contMDiffAt_proj ((h.dom p).2 hp)).comp p (φ.contMDiff p)

/-- **The diffeomorphism of glued spaces** induced by a diffeomorphism carrying `G` to `G'`. -/
def Carries.diffeo {φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M' ∞} (h : Carries G G' φ) :
    Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) G.Space G'.Space ∞ where
  toFun := mapSpace G G' φ
  invFun := mapSpace G' G φ.symm
  left_inv x := by
    obtain ⟨p, hp, rfl⟩ := exists_rep x
    rw [h.mapSpace_proj hp, h.symm.mapSpace_proj ((h.dom p).2 hp), φ.symm_apply_apply]
  right_inv x := by
    obtain ⟨p, hp, rfl⟩ := exists_rep x
    rw [h.symm.mapSpace_proj hp, h.mapSpace_proj ((h.symm.dom p).2 hp), φ.apply_symm_apply]
  contMDiff_toFun := h.contMDiff_mapSpace
  contMDiff_invFun := h.symm.contMDiff_mapSpace

@[simp] lemma Carries.diffeo_proj {φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M' ∞}
    (h : Carries G G' φ) {p : M} (hp : p ∈ G.dom) : h.diffeo (G.proj p) = G'.proj (φ p) :=
  h.mapSpace_proj hp

/-- The induced diffeomorphism is holomorphic if `φ` is holomorphic on `dom`. -/
theorem Carries.diffeo_holo {φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M' ∞} (h : Carries G G' φ)
    {k : AlmostComplexStructure E M} {k' : AlmostComplexStructure E M'} (hk : G.Invariant k)
    (hk' : G'.Invariant k')
    (hφ : ∀ p ∈ G.dom, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p).comp (k.J p) =
      (k'.J (φ p)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p)) (x : G.Space) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h.diffeo x).comp ((descend k hk).J x) =
      ((descend k' hk').J (h.diffeo x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h.diffeo x) := by
  obtain ⟨p, hp, rfl⟩ := exists_rep x
  have hp' := (h.dom p).2 hp
  let dF : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h.diffeo (G.proj p)
  let dφ : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p
  have key : ∀ v, dF (G.dproj p v) = G'.dproj (φ p) (dφ v) := fun v => by
    have a1 := mfderiv_comp p (h.diffeo.contMDiffAt.mdifferentiableAt (by simp))
      (mdifferentiableAt_proj hp)
    have a2 := mfderiv_comp p (mdifferentiableAt_proj hp')
      (φ.contMDiffAt.mdifferentiableAt (by simp))
    have a3 : (h.diffeo ∘ G.proj) =ᶠ[𝓝 p] (G'.proj ∘ φ) := by
      filter_upwards [G.isOpen_dom.mem_nhds hp] with q hq using h.diffeo_proj hq
    rw [a3.mfderiv_eq, a2] at a1
    exact (congrArg (fun L => L v) a1).symm
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (mfderiv_proj_bijective hp).2 v
  change dF ((descend k hk).J (G.proj p) (G.dproj p w)) =
    (descend k' hk').J (h.diffeo (G.proj p)) (dF (G.dproj p w))
  rw [descend_proj hk hp, key, key, h.diffeo_proj hp, descend_proj hk' hp']
  exact congrArg _ (congrArg (fun L => L w) (hφ p hp))

end Congr

/-- If nothing is removed and nothing is identified, the projection is a diffeomorphism. -/
def projDiffeo (hd : G.dom = univ) (hr : ∀ p q, ¬ G.rel p q) :
    Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M G.Space ∞ where
  toFun := G.proj
  invFun := G.rep
  left_inv p := ((proj_eq_iff (rep_mem _) (hd ▸ mem_univ p)).1 (proj_rep _)).resolve_right
    (hr _ _)
  right_inv x := proj_rep x
  contMDiff_toFun p := contMDiffAt_proj (hd ▸ mem_univ p)
  contMDiff_invFun x := by
    obtain ⟨p, hp, rfl⟩ := exists_rep x
    exact contMDiffAt_lift (n := ⊤) (f := id) (fun p q h => (hr p q h).elim) hp contMDiffAt_id

@[simp] lemma projDiffeo_apply (hd : G.dom = univ) (hr : ∀ p q, ¬ G.rel p q) (p : M) :
    G.projDiffeo hd hr p = G.proj p := rfl

end GluingRel

end GWMemoir.General

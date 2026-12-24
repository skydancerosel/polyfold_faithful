import GWMemoir.General.GluedPrimitives
import GWMemoir.General.FiniteAutForms

/-!
# The components of the glued surface and their constituents

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.5 (the stability
condition), §2.1 (the glued surface) and Definition 3.9.

A component `C` of the glued surface `S_a` is glued from the components of `S` contained in
`part 𝒟 c ζ`, its **constituents**.  If `C` is a sphere with at most two special points, then one of
the constituents is a sphere with at most two special points:

* the constituents are spheres, since a holomorphic `1`-form on one of them would extend to a closed
  form on `C`, have a primitive there, and this primitive would be a holomorphic function on the
  constituent (`simplyConnected_of_mem_part`);
* there are at most `n - 1` glued nodes between the `n` constituents, since a locally constant
  function on `S` with arbitrary jumps at the glued nodes exists (`card_glued_lt`);
* so the constituents together have at most `2 + 2(n - 1) = 2n` special points.

**`SmallDiskStructure.exists_unstable_constituent`**: if a component of `S_a` is not stable, one of its
constituents is not stable.  For a component with an abelian fundamental group and without special
points which is not a sphere this is needed only for `m = 0`; it is the additivity of the genus for
closed surfaces glued to a torus, and it is an explicit hypothesis there (`TorusConstituents`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Primitives near a coordinate disc -/

lemma cocycle_eventually {F : X.S → X.S → ℝ} (hF : P1utCo F) (p : X.S) :
    ∀ᶠ z in 𝓝 p, ∀ᶠ w in 𝓝 z, F p w - F z w = F p z - F z z := hF p

/-- **A closed form is exact near a closed coordinate disc.** -/
theorem exists_primitive_near_disc {F : X.S → X.S → ℝ} (hF : P1utCo F)
    (φ : OpenPartialHomeomorph X.S ℂ) (hφ : closedBall 0 1 ⊆ φ.target) :
    ∃ U : Set X.S, IsOpen U ∧ φ.symm '' closedBall 0 1 ⊆ U ∧ ∃ g : X.S → ℝ,
      ∀ p ∈ U, ∀ᶠ q in 𝓝 p, F p q - g q = F p p - g p := by
  classical
  obtain ⟨ε, hε, hεt⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    φ.open_target hφ
  set T := thickening ε (closedBall (0 : ℂ) 1) with hT
  have hTo : IsOpen T := isOpen_thickening
  have hTc : Convex ℝ T := (convex_closedBall _ _).thickening _
  have hTn : T.Nonempty := ⟨0, self_subset_thickening hε _ (mem_closedBall_self zero_le_one)⟩
  have : ContractibleSpace T := hTc.contractibleSpace hTn
  have : LocallyPathConnectedSpace T := hTo.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  have hco : P1utCo fun a b : T => F (φ.symm a) (φ.symm b) := by
    intro a
    have h1 : ∀ b : T, ContinuousAt (fun b : T => φ.symm b.1) b := fun b =>
      ContinuousAt.comp (g := φ.symm) (f := Subtype.val) (φ.continuousAt_symm (hεt b.2))
        continuous_subtype_val.continuousAt
    filter_upwards [(h1 a).eventually (hF (φ.symm a))] with b hb
    exact (h1 b).eventually hb
  obtain ⟨g, hg⟩ := exists_primitive_of_simplyConnected hco
  refine ⟨φ.source ∩ φ ⁻¹' T, φ.isOpen_inter_preimage hTo, ?_,
    fun p => if h : φ p ∈ T then g ⟨φ p, h⟩ else 0, fun p hp => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨φ.map_target (hφ hz), ?_⟩
    change φ (φ.symm z) ∈ T
    rw [φ.right_inv (hφ hz)]; exact self_subset_thickening hε _ hz
  · have h1 := hg ⟨φ p, hp.2⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [(φ.continuousAt hp.1).eventually h1,
      (φ.isOpen_inter_preimage hTo).mem_nhds hp] with q h2 h3
    have h4 := h2 ⟨φ q, h3.2⟩ rfl
    simp only [id, φ.left_inv hp.1, φ.left_inv h3.1] at h4
    have h5 : φ p ∈ T := hp.2
    have h6 : φ q ∈ T := h3.2
    rw [dif_pos h5, dif_pos h6]
    linear_combination -h4

/-- Finitely many disjoint compact sets have pairwise disjoint neighbourhoods. -/
lemma exists_disjoint_nhds {ι Y : Type*} [Finite ι] [TopologicalSpace Y] [T2Space Y]
    {K : ι → Set Y} (hK : ∀ i, IsCompact (K i)) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    ∃ U : ι → Set Y, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  classical
  have h (i j : ι) : ∃ V W : Set Y, IsOpen V ∧ IsOpen W ∧ K i ⊆ V ∧ K j ⊆ W ∧
      (i ≠ j → Disjoint V W) := by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => absurd hij h⟩
    · obtain ⟨V, W, h1, h2, h3, h4, h5⟩ := SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd i j hij)
      exact ⟨V, W, h1, h2, h3, h4, fun _ => h5⟩
  choose V W h1 h2 h3 h4 h5 using h
  refine ⟨fun i => ⋂ j, V i j ∩ W j i, fun i => isOpen_iInter_of_finite fun j =>
    (h1 i j).inter (h2 j i), fun i => subset_iInter fun j => subset_inter (h3 i j) (h4 j i),
    fun i j hij => ?_⟩
  exact (h5 i j hij).mono ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {x y : nodalPts X} {p q : X.S}
  {h : X.S → X.S → ℝ} {J : nodalPts X → ℝ} {β : ℝ → ℝ}

/-- A function which is a primitive of the closed form near all the discs. -/
lemma exists_primitive_near_discs (𝒟 : SmallDiskStructure X) (hh : P1utCo h) :
    ∃ B : X.S → ℝ, ∀ x, ∀ p ∈ 𝒟.cdisk x 1, ∀ᶠ q in 𝓝 p, h p q - B q = h p p - B p := by
  classical
  choose U hU hKU g hg using fun x => exists_primitive_near_disc hh (𝒟.chart x) (𝒟.target x)
  obtain ⟨V, hV, hKV, hVd⟩ := exists_disjoint_nhds (K := fun x => 𝒟.cdisk x 1)
    (fun x => isCompact_cdisk x le_rfl) fun x y hxy => by
      rw [cdisk_eq_image le_rfl, cdisk_eq_image le_rfl]; exact 𝒟.disjoint x y hxy
  refine ⟨fun p => if H : ∃ x, p ∈ V x then g H.choose p else 0, fun x p hp => ?_⟩
  have hB : ∀ q ∈ V x, (if H : ∃ x, q ∈ V x then g H.choose q else 0) = g x q := fun q hq => by
    have H : ∃ x, q ∈ V x := ⟨x, hq⟩
    have hx : H.choose = x := by
      by_contra hne; exact (hVd _ _ hne).le_bot ⟨H.choose_spec, hq⟩
    rw [dif_pos H, hx]
  have hpU : p ∈ U x := hKU x (by rw [cdisk_eq_image le_rfl] at hp; exact hp)
  filter_upwards [hg x p hpU, (hV x).mem_nhds (hKV x hp)] with q h1 h2
  rw [hB q h2, hB p (hKV x hp), h1]

section Part

variable (hβ : IsCutoff β) (hc : LongNecks c)

include hβ hc

/-- **A closed form on `S` is exact on the constituents of a simply connected component** of the
glued surface. -/
theorem exists_primitive_on_part (hh : P1utCo h) (ζ : 𝒟.Glued c)
    [SimplyConnectedSpace (connectedComponent ζ)] :
    ∃ G : X.S → ℝ, ∀ p ∈ 𝒟.part c ζ, ∀ᶠ q in 𝓝 p, G q - h p q = G p - h p p := by
  obtain ⟨B, hB⟩ := exists_primitive_near_discs 𝒟 hh
  obtain ⟨G, hG, -⟩ := exists_primitive_with_jumps (𝒟 := 𝒟) (h := fun p q => h p q - B q)
    (J := fun _ => 0) hβ hc (fun p => by
      filter_upwards [hh p] with z hz
      filter_upwards [hz] with w hw
      linear_combination hw) (fun x _ p hp => hB x p hp) (fun _ => by simp) ζ
  refine ⟨fun p => G p + B p, fun p hp => ?_⟩
  filter_upwards [hG p hp] with q hq
  linear_combination hq

/-- **The constituents of a sphere are spheres.** -/
theorem simplyConnected_of_mem_part (ζ : 𝒟.Glued c) [SimplyConnectedSpace (connectedComponent ζ)]
    (hp : p ∈ 𝒟.part c ζ) : SimplyConnectedSpace (connectedComponent p) := by
  classical
  rcases form_or_sphere X p with ⟨P, hP, hne⟩ | ⟨g, hg⟩
  swap
  · exact simplyConnected_of_par hg
  exfalso
  have hCo := p1ut_isOpen_comp X p
  have hCW : connectedComponent p ⊆ 𝒟.part c ζ :=
    (isClopen_part ζ).connectedComponent_subset hp
  have hco (ρ : ℂ →+ ℝ) :
      P1utCo fun y w => if y ∈ connectedComponent p then ρ (P y w) else 0 := by
    intro y
    by_cases hy : y ∈ connectedComponent p
    · filter_upwards [hP.co y hy, hCo.mem_nhds hy] with z h1 h2
      obtain ⟨k, hk⟩ := h1
      filter_upwards [hk] with w hw
      simp only [if_pos hy, if_pos h2]
      rw [hw, hk.self_of_nhds, map_add, map_add]; ring
    · have h1 : (connectedComponent p)ᶜ ∈ 𝓝 y := isClosed_connectedComponent.isOpen_compl.mem_nhds hy
      filter_upwards [h1] with z hz
      exact Eventually.of_forall fun w => by simp only [if_neg hy, if_neg hz]
  obtain ⟨G₁, h₁⟩ := exists_primitive_on_part (𝒟 := 𝒟) hβ hc (hco Complex.reAddGroupHom) ζ
  obtain ⟨G₂, h₂⟩ := exists_primitive_on_part (𝒟 := 𝒟) hβ hc (hco Complex.imAddGroupHom) ζ
  set f : X.S → ℂ := fun q => ⟨G₁ q, G₂ q⟩ with hf
  have hloc : ∀ y ∈ connectedComponent p, ∀ᶠ w in 𝓝 y, f w = P y w + (f y - P y y) := by
    intro y hy
    filter_upwards [h₁ y (hCW hy), h₂ y (hCW hy)] with w a b
    simp only [if_pos hy, Complex.coe_reAddGroupHom, Complex.coe_imAddGroupHom] at a b
    apply Complex.ext
    · simp only [hf, Complex.add_re, Complex.sub_re]; linear_combination a
    · simp only [hf, Complex.add_im, Complex.sub_im]; linear_combination b
  have hhol : ∀ y ∈ connectedComponent p, P1uaHolAt X f y := fun y hy =>
    ((hP.hol y hy).add (P1uaHolAt.const _ y)).congr
      ((hloc y hy).mono fun w hw => hw.symm)
  have hconst := hol_const_on_component hhol
  refine hne p mem_connectedComponent ?_
  filter_upwards [hloc p mem_connectedComponent, hCo.mem_nhds mem_connectedComponent] with w a b
  rw [hconst w b] at a
  linear_combination -a

omit hβ hc in
lemma mem_part_congr {ζ : 𝒟.Glued c} (h : p ∈ connectedComponent q) :
    p ∈ 𝒟.part c ζ ↔ q ∈ 𝒟.part c ζ :=
  ⟨fun hp => (isClopen_part ζ).connectedComponent_subset hp
      (by rw [← connectedComponent_eq h]; exact mem_connectedComponent),
    fun hq => (isClopen_part ζ).connectedComponent_subset hq h⟩

omit hβ hc in
lemma mem_part_of_mk_eq {ζ : 𝒟.Glued c} (h : p1soK X p = p1soK X q) :
    p ∈ 𝒟.part c ζ ↔ q ∈ 𝒟.part c ζ := mem_part_congr (p1soK_eq.1 h)

omit hβ hc in
/-- The two points of a glued nodal pair lie in the same part. -/
lemma partner_mem_part {ζ : 𝒟.Glued c} (h0 : c.at' x ≠ 0) (hx : x.1 ∈ 𝒟.part c ζ) :
    (partner x).1 ∈ 𝒟.part c ζ := by
  obtain ⟨p, q, hr⟩ := exists_relAt (𝒟 := 𝒟) h0
  exact (isPreconnected_cdisk (partner x)).subset_isClopen (isClopen_part ζ)
    ⟨q, disk_subset_cdisk _ _ hr.2.2.1,
      mem_part_of_relAt hr (cdisk_subset_part ζ hx (disk_subset_cdisk _ _ hr.2.1))⟩
    (self_mem_cdisk _ zero_le_one)

omit hβ hc in
lemma part_nonempty (ζ : 𝒟.Glued c) : (𝒟.part c ζ).Nonempty := by
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
  exact ⟨p, (mem_part_iff hp).2 mem_connectedComponent⟩

/-- **Between the `n` constituents of a sphere there are at most `n - 1` glued nodes**; `r` chooses a
point of every nodal pair. -/
theorem card_glued_lt (ζ : 𝒟.Glued c) [SimplyConnectedSpace (connectedComponent ζ)]
    (r : X.nodes → nodalPts X) (hr : ∀ e, nodeOf (r e) = e) :
    Nat.card {e : X.nodes // c.at' (r e) ≠ 0 ∧ (r e).1 ∈ 𝒟.part c ζ} + 1 ≤
      Nat.card {C : ConnectedComponents X.S // C.out ∈ 𝒟.part c ζ} := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  set N := {e : X.nodes // c.at' (r e) ≠ 0 ∧ (r e).1 ∈ 𝒟.part c ζ}
  set A := {C : ConnectedComponents X.S // C.out ∈ 𝒟.part c ζ}
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype N := Fintype.ofFinite N
  have hK : ∀ p : X.S, p ∈ 𝒟.part c ζ → (p1soK X p).out ∈ 𝒟.part c ζ := fun p hp =>
    (mem_part_of_mk_eq (p1soK_out _)).2 hp
  let T : (A → ℝ) →ₗ[ℝ] (N → ℝ) :=
    { toFun := fun g e => g ⟨_, hK _ (partner_mem_part e.2.1 e.2.2)⟩ - g ⟨_, hK _ e.2.2⟩
      map_add' := fun g g' => funext fun e => by simp only [Pi.add_apply]; ring
      map_smul' := fun k g => funext fun e => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hsurj : Surjective T := by
    intro t
    set τ : X.nodes → ℝ := fun e =>
      if h : c.at' (r e) ≠ 0 ∧ (r e).1 ∈ 𝒟.part c ζ then t ⟨e, h⟩ else 0 with hτ
    set J : nodalPts X → ℝ := fun x => if x = r (nodeOf x) then τ (nodeOf x) else -τ (nodeOf x)
      with hJ
    have hJp : ∀ x, J (partner x) = -J x := by
      intro x
      simp only [hJ, nodeOf_partner]
      rcases nodeOf_eq_iff.1 (hr (nodeOf x)).symm with h1 | h1
      · rw [h1, if_neg (partner_ne x), if_pos rfl]
      · rw [h1, if_pos rfl, if_neg (partner_ne x).symm, neg_neg]
    obtain ⟨G, hG, hGJ⟩ := exists_primitive_with_jumps (𝒟 := 𝒟) (h := fun _ _ => 0) (J := J) hβ hc
      (fun p => Eventually.of_forall fun z => Eventually.of_forall fun w => rfl)
      (fun _ _ _ _ => Eventually.of_forall fun _ => rfl) hJp ζ
    have hGc : ∀ p ∈ 𝒟.part c ζ, G (p1soK X p).out = G p := by
      intro p hp
      have h1 : (p1soK X p).out ∈ connectedComponent p := p1soK_eq.1 (p1soK_out _)
      have h2 := const_of_locally_const (X := X) (g := fun q => (G q : ℂ))
        (isPreconnected_connectedComponent (x := p)) (fun z hz => by
          filter_upwards [hG z ((mem_part_congr hz).2 hp)] with w hw
          rw [sub_zero, sub_zero] at hw; rw [hw]) h1 mem_connectedComponent
      exact_mod_cast h2
    refine ⟨fun C => G C.1.out, funext fun e => ?_⟩
    change G (p1soK X _).out - G (p1soK X _).out = t e
    rw [hGc _ (partner_mem_part e.2.1 e.2.2), hGc _ e.2.2, hGJ _ e.2.1 e.2.2]
    simp only [hJ, hr, if_true, hτ]
    rw [dif_pos e.2]
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h1
  obtain ⟨p, hp⟩ := part_nonempty ζ
  have h2 : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨fun _ => 1, ?_⟩, fun h => ?_⟩
    · exact LinearMap.mem_ker.2 (funext fun e => sub_self _)
    · have := congrFun (congrArg Subtype.val h) ⟨_, hK p hp⟩
      exact one_ne_zero this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

end Part

section Special

variable {k : AlmostComplexStructure E2 X.S} {hk : 𝒟.AgreesOn k}

/-- The special points of `S` in the part of `ζ` which are not glued, at most as many as the special
points of the component of `ζ`. -/
lemma ncard_unglued_special_le (ζ : 𝒟.Glued c) :
    {p ∈ X.special ∩ 𝒟.part c ζ | ∀ y : nodalPts X, y.1 = p → c.at' y = 0}.ncard ≤
      ((𝒟.glueC c k hk).special ∩ connectedComponent ζ).ncard := by
  have hcase : ∀ p ∈ {p ∈ X.special ∩ 𝒟.part c ζ | ∀ y : nodalPts X, y.1 = p → c.at' y = 0},
      (∃ i, X.marked i = p) ∨ ∃ y : nodalPts X, c.at' y = 0 ∧ y.1 = p := by
    rintro p ⟨⟨⟨i, hi⟩ | hp, -⟩, h⟩
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨⟨p, hp⟩, h ⟨p, hp⟩ rfl, rfl⟩
  refine ncard_le_ncard_of_injOn (𝒟.proj c) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    ((p1so_special_finite (𝒟.glueC c k hk)).subset inter_subset_left)
  · rcases hcase p hp with ⟨i, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨Or.inl ⟨i, rfl⟩, (mem_part_iff (marked_mem_dom i)).1 hp.1.2⟩
    · exact ⟨Or.inr ((mem_nodalPts_glueC hk).2 ⟨y, hy, rfl⟩),
        (mem_part_iff ((nodal_mem_dom_iff y).2 hy)).1 hp.1.2⟩
  · have hdom : ∀ p ∈ {p ∈ X.special ∩ 𝒟.part c ζ | ∀ y : nodalPts X, y.1 = p → c.at' y = 0},
        p ∈ 𝒟.dom c := fun p hp => by
      rcases hcase p hp with ⟨i, rfl⟩ | ⟨y, hy, rfl⟩
      · exact marked_mem_dom i
      · exact (nodal_mem_dom_iff y).2 hy
    rcases hcase p hp with ⟨i, rfl⟩ | ⟨y, hy, rfl⟩
    · rcases (proj_eq_iff (marked_mem_dom i) (hdom q hq)).1 hpq with h | ⟨x, h⟩
      · exact h
      · exact absurd h (not_relAt_marked i)
    · exact (proj_nodal_eq_iff hy (hdom q hq)).1 hpq

include 𝒟 in
/-- **A sphere with at most two special points has a constituent with at most two special points.** -/
theorem exists_constituent_card_le (hβ : IsCutoff β) (hc : LongNecks c) (ζ : 𝒟.Glued c)
    [SimplyConnectedSpace (connectedComponent ζ)]
    (h2 : ((𝒟.glueC c k hk).special ∩ connectedComponent ζ).ncard ≤ 2) :
    ∃ p ∈ 𝒟.part c ζ, (X.special ∩ connectedComponent p).ncard ≤ 2 := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  by_contra hcon
  push Not at hcon
  choose r hr using exists_nodeOf (X := X)
  have h3 := card_glued_lt (𝒟 := 𝒟) hβ hc ζ r hr
  set N := {e : X.nodes // c.at' (r e) ≠ 0 ∧ (r e).1 ∈ 𝒟.part c ζ} with hN
  set A := {C : ConnectedComponents X.S // C.out ∈ 𝒟.part c ζ} with hA
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype N := Fintype.ofFinite N
  have hfin : (X.special ∩ 𝒟.part c ζ).Finite := (p1so_special_finite X).subset inter_subset_left
  -- at most two unglued points, and two points for every glued node
  have h4 : (X.special ∩ 𝒟.part c ζ).ncard ≤ 2 + 2 * Fintype.card N := by
    have h5 : X.special ∩ 𝒟.part c ζ ⊆
        {p ∈ X.special ∩ 𝒟.part c ζ | ∀ y : nodalPts X, y.1 = p → c.at' y = 0} ∪
          ((Finset.univ : Finset (N × Bool)).image fun z =>
            if z.2 then (r z.1.1).1 else (partner (r z.1.1)).1 : Finset X.S) := by
      intro p hp
      by_cases h : ∀ y : nodalPts X, y.1 = p → c.at' y = 0
      · exact Or.inl ⟨hp, h⟩
      · push Not at h
        obtain ⟨y, rfl, hy⟩ := h
        refine Or.inr ?_
        rw [Finset.coe_image]
        rcases nodeOf_eq_iff.1 (hr (nodeOf y)) with h1 | h1
        · have hmem : c.at' (r (nodeOf y)) ≠ 0 ∧ (r (nodeOf y)).1 ∈ 𝒟.part c ζ := by
            rw [← h1]; exact ⟨hy, hp.2⟩
          exact ⟨(⟨nodeOf y, hmem⟩, true), by simp, by simp [← h1]⟩
        · have h6 : r (nodeOf y) = partner y :=
            (partner_partner _).symm.trans (congrArg partner h1.symm)
          have hmem : c.at' (r (nodeOf y)) ≠ 0 ∧ (r (nodeOf y)).1 ∈ 𝒟.part c ζ := by
            rw [h6]; exact ⟨by rwa [c.at_partner], partner_mem_part hy hp.2⟩
          exact ⟨(⟨nodeOf y, hmem⟩, false), by simp,
            congrArg Subtype.val ((congrArg partner h6).trans (partner_partner y))⟩
    refine (ncard_le_ncard h5 ((hfin.subset (sep_subset _ _)).union (Finset.finite_toSet _))).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add ((ncard_unglued_special_le ζ).trans h2) ?_))
    rw [ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  -- at least three points on every constituent
  have h5 : 3 * Fintype.card A ≤ (X.special ∩ 𝒟.part c ζ).ncard := by
    have hmap : ∀ p ∈ hfin.toFinset, p1soK X p ∈
        (Finset.univ : Finset A).image Subtype.val := fun p hp => by
      rw [Finite.mem_toFinset] at hp
      exact Finset.mem_image.2 ⟨⟨_, (mem_part_of_mk_eq (p1soK_out _)).2 hp.2⟩, Finset.mem_univ _, rfl⟩
    rw [ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise hmap,
      Finset.sum_image fun _ _ _ _ h => Subtype.ext h, mul_comm, ← smul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun C _ => ?_
    refine Nat.succ_le_of_lt (hcon C.1.out C.2) |>.trans ?_
    rw [← ncard_coe_finset]
    refine ncard_le_ncard (fun p hp => ?_) (Finset.finite_toSet _)
    rw [Finset.mem_coe, Finset.mem_filter, Finite.mem_toFinset]
    exact ⟨⟨hp.1, (mem_part_congr hp.2).2 C.2⟩, (p1soK_eq.2 hp.2).trans (p1soK_out _)⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h3
  omega

variable (X) in
/-- **The additivity of the genus for closed surfaces glued to a torus**: if a closed surface without
marked points is glued, at all its nodes, to a surface with abelian fundamental group, then one of
its components is a sphere with at most two special points or a torus without special points.  (With
`g` the genus of the glued surface, `∑_K (2 g_K - 2 + #Σ_K) = 2g - 2 ≤ 0`.)  It is used for `m = 0`
only; for `m ≥ 1` the condition is empty. -/
def TorusConstituents : Prop :=
  m = 0 → ∀ (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) (ζ : 𝒟.Glued c), LongNecks c →
    (∀ x, c.at' x ≠ 0) →
    (∀ (y : connectedComponent ζ) (a b : FundamentalGroup (connectedComponent ζ) y),
      a * b = b * a) → ∃ p ∈ 𝒟.part c ζ, X.IsUnstableComponent p

variable (X) in
lemma torusConstituents_of_ne_zero (hm : m ≠ 0) : TorusConstituents X := fun h => absurd h hm

/-- **If a component of the glued surface is not stable, then one of its constituents is not
stable.** -/
theorem exists_unstable_constituent (hX : TorusConstituents X) (hβ : IsCutoff β) (hc : LongNecks c)
    (ζ : 𝒟.Glued c) (h : (𝒟.glueC c k hk).IsUnstableComponent ζ) :
    ∃ p ∈ 𝒟.part c ζ, X.IsUnstableComponent p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : SimplyConnectedSpace (connectedComponent ζ) := h1
    obtain ⟨p, hp, h3⟩ := exists_constituent_card_le (𝒟 := 𝒟) hβ hc ζ h2
    exact ⟨p, hp, Or.inl ⟨simplyConnected_of_mem_part (𝒟 := 𝒟) hβ hc ζ hp, h3⟩⟩
  · -- without special points the component is the whole surface
    have h3 : ∀ z : (𝒟.glueC c k hk).S, z ∈ connectedComponent ζ := by
      intro z
      by_contra hz
      obtain ⟨x, y, h4, h5, -⟩ := p1so_cross (𝒟.glueC c k hk) {p1soK (𝒟.glueC c k hk) ζ}
        (mem_singleton _) (C' := p1soK (𝒟.glueC c k hk) z) (fun h => hz (p1soK_eq.1 h))
      have h6 : x ∈ (𝒟.glueC c k hk).special ∩ connectedComponent ζ :=
        ⟨Or.inr ⟨_, h4, Sym2.mem_mk_left _ _⟩, p1soK_eq.1 h5⟩
      rw [h2] at h6; exact h6
    by_cases hm : m = 0
    · refine hX hm 𝒟 c ζ hc (fun x h0 => ?_) h1
      have h6 : 𝒟.proj c x.1 ∈ (𝒟.glueC c k hk).special ∩ connectedComponent ζ :=
        ⟨Or.inr ((mem_nodalPts_glueC hk).2 ⟨x, h0, rfl⟩), h3 _⟩
      rw [h2] at h6; exact h6
    · exfalso
      have h6 : (𝒟.glueC c k hk).marked ⟨0, Nat.pos_of_ne_zero hm⟩ ∈
          (𝒟.glueC c k hk).special ∩ connectedComponent ζ := ⟨Or.inl ⟨_, rfl⟩, h3 _⟩
      rw [h2] at h6; exact h6

end Special

end SmallDiskStructure

end GWMemoir.General
